import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 55528894308389) (lf 98967321215016) (lf 55528894308389) (lf 55528894308389)) (lf 12819325111) (lf 53332690051153)) (node (node (lf 110512261111941) (lf 3506473) (lf 110512261111941) (lf 110512261111941)) (lf 792726454291169416) (lf 57729796874309) (lf 66527500754985)) (node (node (lf 29139004465171) (lf 3244363) (lf 29139004465171) (lf 29139004465171)) (lf 11216124826914795126800) (lf 53331750412305) (lf 132507191861423)) (node (node (lf 87421711769747) (lf 3441009) (lf 87421711769747) (lf 87421711769747)) (lf 855784546461073558) (lf 1843401) (lf 16577781975))) (node (node (node (lf 4630814725) (lf 3178765) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 109963377180726) (lf 125905692565637) (lf 125905692565637)) (lf 17181425840) (lf 6913040483)) (node (node (lf 918828892453707908) (lf 3309873) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288702989) (lf 1794253) (lf 136905372803303)) (node (node (lf 10537312389) (lf 3359063) (lf 10537312389) (lf 10537312389)) (lf 16174686353) (lf 132505178579089) (lf 141303419363561)) (node (node (lf 51129505521677) (lf 3219847) (lf 51129505521677) (lf 51129505521677)) (lf 8254906427) (lf 16846119067) (lf 8255135803))) (node (node (node (lf 2617368583) (lf 3326229) (lf 2617368583) (lf 2617368583)) (node (lf 10847144907794660253702) (lf 1638472) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 125907571875973) (lf 130307497435301)) (node (node (lf 1187857) (lf 3391803) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 14027432077) (lf 1941613)) (node (node (lf 47832447049751) (lf 3408225) (lf 47832447049751) (lf 47832447049751)) (lf 837769598330101906) (lf 1744981) (lf 811091)) (node (node (lf 18144022454295) (lf 109960827043856) (lf 18144022454295) (lf 18144022454295)) (lf 33538661785629) (lf 51132995575837) (lf 14020102025499227422780))) (node (node (node (lf 22541129293831) (lf 3293473) (lf 22541129293831) (lf 22541129293831)) (node (lf 22542605918217) (lf 1835104) (lf 22542605918217) (lf 22542605918217)) (lf 12027736546106405347334) (lf 127008828350631)) (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (lf 11879702671) (lf 100949364644900102929432590) (lf 139104396091565)) (node (node (lf 118209782210711) (lf 3359079) (lf 118209782210711) (lf 118209782210711)) (lf 1098981675319574692) (lf 1540278906820018198) (lf 1859795)) (node (node (lf 999886538786652302) (lf 125354795368476) (lf 999886538786652302) (lf 999886538786652302)) (lf 16980091061) (lf 9298167940976811278492) (lf 70926889525345)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 55528894275589) (lf 131952670539816) (lf 55528894275589) (lf 55528894275589)) (lf 12819226783) (lf 53332689952801)) (node (node (lf 7379454313395251101828) (lf 3244331) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1044931881915941000) (lf 12101532530700077023240) (lf 62129454227497)) (node (node (lf 46731190509573) (lf 3359055) (lf 46731190509573) (lf 46731190509573)) (lf 11879702673) (lf 62128917192777) (lf 1974385)) (node (node (lf 120407194820755) (lf 3391859) (lf 120407194820755) (lf 120407194820755)) (lf 1107989974220062870) (lf 1794139) (lf 2039929))) (node (node (node (lf 13221568645) (lf 3326221) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682362613892) (lf 126456051843126) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 55530505183301) (lf 1876069)) (node (node (lf 9961593105863934074886) (lf 3277107) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7315234853) (lf 5436448837) (lf 128108608430249)) (node (node (lf 14295408773) (lf 3539287) (lf 14295408773) (lf 14295408773)) (lf 3959857203) (lf 8855378520966094717072) (lf 141303419314385)) (node (node (lf 85837127537679366701088780) (lf 3375485) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12819341499) (lf 68725987057755) (lf 138555311210682))) (node (node (node (lf 4765048839) (lf 3162395) (lf 4765048839) (lf 4765048839)) (node (lf 127005338443943) (lf 136353669906516) (lf 127005338443943) (lf 127005338443943)) (lf 954875284611965060) (lf 9003056068993060733092)) (node (node (lf 44533509529617) (lf 3277117) (lf 44533509529617) (lf 44533509529617)) (lf 3288719399) (lf 15906611405) (lf 68727060930637)) (node (node (lf 10671546515) (lf 3514795) (lf 10671546515) (lf 10671546515)) (lf 33538661834773) (lf 1531274456545771540) (lf 2023669)) (node (node (lf 52229017165847) (lf 126453501706256) (lf 52229017165847) (lf 52229017165847)) (lf 11658617006051033448476) (lf 121510733455517) (lf 141304224768189))) (node (node (node (lf 40134925950981) (lf 3227941) (lf 40134925950981) (lf 40134925950981)) (node (lf 57727112224777) (lf 138553766936676) (lf 57727112224777) (lf 57727112224777)) (lf 127008023060679) (lf 8781695141208057757862)) (node (node (lf 1812127763) (lf 3162439) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 14027448463) (lf 1080994217999302828)) (node (node (lf 1237129) (lf 3539303) (lf 1237129) (lf 1237129)) (lf 1098981675319459988) (lf 16577716439) (lf 16980582645)) (node (node (lf 18144022470673) (lf 138548935098396) (lf 18144022470673) (lf 18144022470673)) (lf 103915996946589) (lf 53332690034719) (lf 17249050873)))) (node (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 109963242962996) (lf 99517413531813) (lf 99517413531813)) (lf 12819341489) (lf 12986944728738600452128)) (node (node (lf 9887797121270329483268) (lf 3522861) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 163831125229612) (lf 13490495625) (lf 66528037642313)) (node (node (lf 10182981046450943836164) (lf 3293521) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 97318390276241) (lf 101553901350691461298487368) (lf 62129722695729)) (node (node (lf 981886983952621714) (lf 3408249) (lf 981886983952621714) (lf 981886983952621714)) (lf 66524279136297) (lf 6376087635) (lf 206716307046456))) (node (node (node (lf 11074183301) (lf 3293455) (lf 11074183301) (lf 11074183301)) (node (lf 25841275035655) (lf 116561655005256) (lf 25841275035655) (lf 25841275035655)) (lf 55530236715013) (lf 59930430971941)) (node (node (lf 96217938927759) (lf 3424565) (lf 96217938927759) (lf 96217938927759)) (lf 11879686309) (lf 7315497029) (lf 136904835899561)) (node (node (lf 117110136348821) (lf 3277149) (lf 117110136348821) (lf 117110136348821)) (lf 3959840787) (lf 5704933395) (lf 9445818464107210014896)) (node (node (lf 85837127663781805736230924) (lf 3506557) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 16845889723) (lf 68725718605853) (lf 68727732019293))) (node (node (node (lf 10134610055) (lf 3293467) (lf 10134610055) (lf 10134610055)) (node (lf 100617059360903) (lf 131955757547606) (lf 100617059360903) (lf 100617059360903)) (lf 47834058006599) (lf 61029808365639)) (node (node (lf 82209907429036952849072140) (lf 3244351) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4228243495) (lf 5436465223) (lf 68726792233005)) (node (node (lf 12282224791) (lf 3309923) (lf 12282224791) (lf 12282224791)) (lf 11363464596172608782356) (lf 121510330671253) (lf 2007219)) (node (node (lf 34636696838159) (lf 86871887822876) (lf 34636696838159) (lf 34636696838159)) (lf 12685107381) (lf 139103322218653) (lf 9445872513900345131196))) (node (node (node (lf 9740205152082650513412) (lf 3211559) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 89464347826474012186542088) (lf 1884262) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127008023044231) (lf 1908841)) (node (node (lf 10134659219) (lf 3293511) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715618958) (lf 16040845519) (lf 62129856897103)) (node (node (lf 17044376608787) (lf 3309933) (lf 17044376608787) (lf 17044376608787)) (lf 34638307581975) (lf 1761493) (lf 16980549861)) (node (node (lf 1297054836638056464) (lf 109961766567966) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 9298010295745849426076) (lf 52232909938719) (lf 17249018097)))) (node (node (node (node (lf 1409392645) (lf 3178761) (lf 1409392645) (lf 1409392645)) (node (lf 125906229469349) (lf 126455917625396) (lf 125906229469349) (lf 125906229469349)) (lf 12752224432) (lf 17248821469)) (node (node (lf 112710479126669) (lf 3178801) (lf 112710479126669) (lf 112710479126669)) (lf 12483674284) (lf 745549) (lf 132506789404901)) (node (node (lf 14295408787) (lf 3424597) (lf 14295408787) (lf 14295408787)) (lf 132503030833297) (lf 132505178595529) (lf 111225898279995991999184944)) (node (node (lf 51129237069845) (lf 3506553) (lf 51129237069845) (lf 51129237069845)) (lf 4094124083) (lf 14967087323) (lf 1153058410315284712))) (node (node (node (lf 1543577607) (lf 3178773) (lf 1543577607) (lf 1543577607)) (node (lf 56627600613383) (lf 126457259802696) (lf 56627600613383) (lf 56627600613383)) (lf 11953940561512800755716) (lf 13134550210374361710628)) (node (node (lf 113811198828687) (lf 3359031) (lf 113811198828687) (lf 113811198828687)) (lf 12684992677) (lf 7315496973) (lf 136904835670185)) (node (node (lf 47830836371475) (lf 3293535) (lf 47830836371475) (lf 47830836371475)) (lf 12148170899) (lf 14295916691) (lf 9445818463007429755056)) (node (node (lf 990895282651873428) (lf 85771570872336) (lf 990895282651873428) (lf 990895282651873428)) (lf 1548349) (lf 68725987057741) (lf 70926889361469))) (node (node (node (lf 13355901063) (lf 3178785) (lf 13355901063) (lf 13355901063)) (node (lf 1035923583082487942) (lf 126458870415456) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 47833655336967) (lf 13208364209916567371814)) (node (node (lf 7674638247921714299016) (lf 3350935) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449600047) (lf 7449731143) (lf 139104396091621)) (node (node (lf 14429905047) (lf 3424613) (lf 14429905047) (lf 14429905047)) (lf 103915996995749) (lf 47834326425623) (lf 2023603)) (node (node (lf 86441664369572614550798350) (lf 109961632350236) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139100906021045) (lf 139103053652125) (lf 9445872510601273245884))) (node (node (node (lf 13490004103) (lf 3326247) (lf 13490004103) (lf 13490004103)) (node (lf 92919941079177) (lf 138555109113976) (lf 92919941079177) (lf 92919941079177)) (lf 44535120453701) (lf 66528037642343)) (node (node (lf 12013756563) (lf 3457353) (lf 12013756563) (lf 12013756563)) (lf 62125695688721) (lf 1712209) (lf 1648379043718479918)) (node (node (lf 10404368998033204142098) (lf 3285391) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579666835849238) (lf 1843413) (lf 16443547829)) (node (node (lf 1351717) (lf 131951999451166) (lf 1351717) (lf 1351717)) (lf 1432179320012849198) (lf 122610245099679) (lf 3162371))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 155653) (lf 155653)) (node (lf 55528088969221) (lf 109962437656616) (lf 55528088969221) (lf 55528088969221)) (lf 12819325087) (lf 70925010329693)) (node (node (lf 11342585993) (lf 3522857) (lf 11342585993) (lf 11342585993)) (lf 1044931881915957412) (lf 44535120437257) (lf 57731273269289)) (node (node (lf 46731190509587) (lf 3260747) (lf 46731190509587) (lf 46731190509587)) (lf 11879702697) (lf 53331750395977) (lf 131407143362735)) (node (node (lf 102815008792731) (lf 3457393) (lf 102815008792731) (lf 102815008792731)) (lf 1107989974220161190) (lf 2040033) (lf 16577781943))) (node (node (node (lf 78582687194285503361908741) (lf 3244301) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 125906229436549) (lf 116560447045686) (lf 125906229436549) (lf 125906229436549)) (lf 17181409456) (lf 194620404039779)) (node (node (lf 1171471) (lf 3326257) (lf 1171471) (lf 1171471)) (lf 7315267629) (lf 1794255) (lf 132506789404873)) (node (node (lf 12147990677) (lf 3408215) (lf 12147990677) (lf 12147990677)) (lf 8855234388183685070992) (lf 132506252353737) (lf 141303419363537)) (node (node (lf 51131384602653) (lf 3277179) (lf 51131384602653) (lf 51131384602653)) (lf 3959840795) (lf 9224371956933029675162) (lf 1702428837122097210))) (node (node (node (lf 4764852231) (lf 3211543) (lf 4764852231) (lf 4764852231)) (node (lf 10847144912193109417990) (lf 123159530176596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 125908377247941) (lf 9003074085041039229124)) (node (node (lf 26939175854089) (lf 3178813) (lf 26939175854089) (lf 26939175854089)) (lf 15906218125) (lf 14832738501) (lf 68727060930661)) (node (node (lf 47832446984199) (lf 3440993) (lf 47832446984199) (lf 47832446984199)) (lf 1482805) (lf 51132995625029) (lf 811059)) (node (node (lf 52229017165851) (lf 117657408552976) (lf 52229017165851) (lf 52229017165851)) (lf 68723570810925) (lf 68725718556701) (lf 14020088513050138345532))) (node (node (node (lf 40133315338247) (lf 3326241) (lf 40133315338247) (lf 40133315338247)) (node (lf 26940786663433) (lf 126459138850916) (lf 26940786663433) (lf 26940786663433)) (lf 12027736550504854511622) (lf 131407143297191)) (node (node (lf 1543675923) (lf 3260741) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 14027448519) (lf 139104127590605)) (node (node (lf 118209782145159) (lf 3408231) (lf 118209782145159) (lf 118209782145159)) (lf 1098981675319574676) (lf 1540282755446259734) (lf 1859763)) (node (node (lf 999903581552459926) (lf 126454307012636) (lf 999903581552459926) (lf 999903581552459926)) (lf 12684992669) (lf 9298167940976408625308) (lf 70926621089889)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 10773132750418941878276) (lf 136350717116456) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 105015911309471) (lf 70925010329633)) (node (node (lf 24740957921293) (lf 3260715) (lf 24740957921293) (lf 24740957921293)) (lf 385069) (lf 12101532530700077006856) (lf 66527500738633)) (node (node (lf 46732801187861) (lf 3178833) (lf 46732801187861) (lf 46732801187861)) (lf 16174686383) (lf 53331750363153) (lf 62129856946281)) (node (node (lf 981871590655615122) (lf 3539315) (lf 981871590655615122) (lf 981871590655615122)) (lf 9076653868811560468630) (lf 6376104027) (lf 206716776947816))) (node (node (node (lf 10000375941) (lf 3162383) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682631049348) (lf 131953610063926) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 42336097181701) (lf 59930162520133)) (node (node (lf 9961593105864873598982) (lf 3309875) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4094009357) (lf 6241787981) (lf 136905372803301)) (node (node (lf 14295670933) (lf 3359067) (lf 14295670933) (lf 14295670933)) (lf 3557187603) (lf 1728595) (lf 141303419314353)) (node (node (lf 85837127663781805736280084) (lf 3391869) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16845873339) (lf 53332555816989) (lf 2072701))) (node (node (node (lf 9597689991) (lf 3195163) (lf 9597689991) (lf 9597689991)) (node (lf 100616656707719) (lf 138552693194836) (lf 100616656707719) (lf 100616656707719)) (lf 1026932878649892996) (lf 9003074083391570215076)) (node (node (lf 82208726765350394861289480) (lf 3309885) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 4228259887) (lf 14832738445) (lf 68727060930605)) (node (node (lf 12282159251) (lf 3162467) (lf 12282159251) (lf 12282159251)) (lf 29140480991253) (lf 1531270608053633044) (lf 2056437)) (node (node (lf 52231030448159) (lf 131951059927056) (lf 52231030448159) (lf 52231030448159)) (lf 11658900734477227950124) (lf 139103053766813) (lf 141304224653533))) (node (node (node (lf 40134926016521) (lf 3260709) (lf 40134926016521) (lf 40134926016521)) (node (lf 89462576903014139050622984) (lf 1867876) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 127007083520135) (lf 9076843046387410583718)) (node (node (lf 3422740499) (lf 3211591) (lf 3422740499) (lf 3422740499)) (lf 12819226767) (lf 14966972615) (lf 1135039063399170220)) (node (node (lf 1220745) (lf 3178861) (lf 1220745) (lf 1220745)) (lf 1499191) (lf 14430036119) (lf 16712114405)) (node (node (lf 53328528793629) (lf 1277980) (lf 53328528793629) (lf 53328528793629)) (lf 139100905971885) (lf 53332690001999) (lf 17249050865)))) (node (node (node (node (lf 1409359877) (lf 3522821) (lf 1409359877) (lf 1409359877)) (node (lf 95119098552453) (lf 116560312827956) (lf 95119098552453) (lf 95119098552453)) (lf 17248542909) (lf 12987084341976450695200)) (node (node (lf 9887797121271134789636) (lf 3440943) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1433773) (lf 15638012041) (lf 66528037642281)) (node (node (lf 10182981059645083369476) (lf 3342673) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 132503030833321) (lf 101553310987325458780586000) (lf 70926084186161)) (node (node (lf 1286173) (lf 3424633) (lf 1286173) (lf 1286173)) (lf 66524279119913) (lf 8255168603) (lf 1693423836756508728))) (node (node (node (lf 13221666949) (lf 3326223) (lf 13221666949) (lf 13221666949)) (node (lf 56628003282983) (lf 117661166649416) (lf 56628003282983) (lf 56628003282983)) (lf 55531042086981) (lf 59930162274341)) (node (node (lf 113810124972175) (lf 3473717) (lf 113810124972175) (lf 113810124972175)) (lf 12685025453) (lf 5167947789) (lf 128108474212521)) (node (node (lf 117110136283269) (lf 3342685) (lf 117110136283269) (lf 117110136283269)) (lf 11289668611578937106450) (lf 6107619411) (lf 8892402629997261095088)) (node (node (lf 121506572181645) (lf 3539325) (lf 121506572181645) (lf 121506572181645)) (lf 12550824091) (lf 53332555767885) (lf 68727732019261))) (node (node (node (lf 11208351879) (lf 3326235) (lf 11208351879) (lf 11208351879)) (node (lf 127005875364007) (lf 138552827412566) (lf 127005875364007) (lf 127005875364007)) (lf 56630151028807) (lf 56631493189671)) (node (node (lf 82209907429036952849055752) (lf 3277119) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3154436111) (lf 6376005711) (lf 13429734148748914294828)) (node (node (lf 14429708439) (lf 3342691) (lf 14429708439) (lf 14429708439)) (lf 11363446580124630417428) (lf 9003002017000365523092) (lf 2056439)) (node (node (lf 52228882882575) (lf 92369446043676) (lf 52228882882575) (lf 52228882882575)) (lf 12685107357) (lf 139103053717709) (lf 9445872513900345000124))) (node (node (node (lf 9731907719) (lf 3227943) (lf 9731907719) (lf 9731907719)) (node (lf 89464347826477860678582280) (lf 136355548954736) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 963883583378350214) (lf 66527500755045)) (node (node (lf 14161191059) (lf 3342663) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 14966972559) (lf 62129856897071)) (node (node (lf 32437673631771) (lf 3342701) (lf 32437673631771) (lf 32437673631771)) (lf 11437260579666835947558) (lf 1843415) (lf 16980549845)) (node (node (lf 1297089471455674396) (lf 123155906297886) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 1564735) (lf 52232641437727) (lf 17249018081)))) (node (node (node (node (lf 4630618117) (lf 3211529) (lf 4630618117) (lf 4630618117)) (node (lf 125905424130181) (lf 131953475846196) (lf 125905424130181) (lf 125905424130181)) (lf 140750240579760) (lf 17248821457)) (node (node (lf 95118293049477) (lf 3211569) (lf 95118293049477) (lf 95118293049477)) (lf 1417261) (lf 745551) (lf 136904835916005)) (node (node (lf 99516339626131) (lf 3473749) (lf 99516339626131) (lf 99516339626131)) (lf 11879653521) (lf 132506252353743) (lf 111225344864161882050265136)) (node (node (lf 51131384569883) (lf 3539321) (lf 51131384569883) (lf 51131384569883)) (lf 4094124059) (lf 16846135515) (lf 2056315))) (node (node (node (lf 2617319431) (lf 3227925) (lf 2617319431) (lf 2617319431)) (node (lf 56628540203047) (lf 131954818023496) (lf 56628540203047) (lf 56628540203047)) (lf 11953940565911115702276) (lf 13134568226422339960868)) (node (node (lf 927828394321764486) (lf 3506487) (lf 927828394321764486) (lf 927828394321764486)) (lf 11611185293) (lf 14027432133) (lf 9150666052579048063176)) (node (node (lf 47832446984211) (lf 3318163) (lf 47832446984211) (lf 47832446984211)) (lf 12550856883) (lf 14698602707) (lf 1007715)) (node (node (lf 990895282651873420) (lf 86871082516496) (lf 990895282651873420) (lf 990895282651873420)) (lf 33539064504349) (lf 53332555702301) (lf 68726792364093))) (node (node (node (lf 13356032135) (lf 3211553) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981531652230) (lf 131956428636256) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 56629748359175) (lf 13208337187768711561254)) (node (node (lf 936845489248256140) (lf 3547567) (lf 936845489248256140) (lf 936845489248256140)) (lf 91277957943850287122137102) (lf 5302181903) (lf 132507057823949)) (node (node (lf 100615985488019) (lf 3457381) (lf 100615985488019) (lf 100615985488019)) (lf 99517816152213) (lf 52232641372183) (lf 2056419)) (node (node (lf 105014032031895) (lf 116558702215196) (lf 105014032031895) (lf 105014032031895)) (lf 139100906021021) (lf 9298167940976811344076) (lf 2105473))) (node (node (node (lf 110512261111943) (lf 3375401) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318121824393) (lf 2031736) (lf 97318121824393) (lf 97318121824393)) (lf 57729259987013) (lf 62129454243913)) (node (node (lf 14161240211) (lf 3490121) (lf 14161240211) (lf 14161240211)) (lf 26941055115281) (lf 53331750412361) (lf 1648378493358686254)) (node (node (lf 10404369013426501156891) (lf 3309935) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11437260579116744491030) (lf 16711852233) (lf 16443416757)) (node (node (lf 29140078370853) (lf 136350046027806) (lf 29140078370853) (lf 29140078370853)) (lf 1432179320012849182) (lf 122609976598687) (lf 3187075))))) (node (node (node (node (node (lf 155655) (lf 3293443) (lf 155655) (lf 155655)) (node (lf 29140078338053) (lf 125355600674856) (lf 29140078338053) (lf 29140078338053)) (lf 12819292335) (lf 53332690051105)) (node (node (lf 13490069641) (lf 3162411) (lf 13490069641) (lf 13490069641)) (lf 1044928033423917192) (lf 12101532530700077023300) (lf 66528037642341)) (node (node (lf 46732801122323) (lf 3293515) (lf 46732801122323) (lf 46732801122323)) (lf 97318524493969) (lf 62127843418185) (lf 131957436039342)) (node (node (lf 120407194837147) (lf 3482023) (lf 120407194837147) (lf 120407194837147)) (lf 1107989974220161174) (lf 2040009) (lf 16577650871))) (node (node (node (lf 10000343173) (lf 3260685) (lf 10000343173) (lf 10000343173)) (node (lf 810742502202318980) (lf 123157516910646) (lf 810742502202318980) (lf 810742502202318980)) (lf 1613893) (lf 15504023779)) (node (node (lf 25840603766799) (lf 3162419) (lf 25840603766799) (lf 25840603766799)) (lf 4094009381) (lf 14631420108) (lf 132506789404841)) (node (node (lf 14295474325) (lf 3473751) (lf 14295474325) (lf 14295474325)) (lf 1466419) (lf 132505178546321) (lf 141303419363505)) (node (node (lf 33537050976269) (lf 3309947) (lf 33537050976269) (lf 33537050976269)) (lf 8254873627) (lf 1810525) (lf 16980599003))) (node (node (node (lf 2617434119) (lf 3277079) (lf 2617434119) (lf 2617434119)) (node (lf 100617059377319) (lf 125358553464916) (lf 100617059377319) (lf 100617059377319)) (lf 125907840311429) (lf 9003074085041039229092)) (node (node (lf 44533509398543) (lf 3195197) (lf 44533509398543) (lf 44533509398543)) (lf 8707709976289488437388) (lf 15906480325) (lf 62129722662989)) (node (node (lf 10256632915856606773254) (lf 3473761) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 31339638579237) (lf 51132995510293) (lf 679987)) (node (node (lf 18144022421519) (lf 123154966773776) (lf 18144022421519) (lf 18144022421519)) (lf 68723570810909) (lf 105181121531399715726917660) (lf 14020102025498287898684))) (node (node (node (lf 40134925950983) (lf 3178789) (lf 40134925950983) (lf 40134925950983)) (node (lf 31339370061861) (lf 131956697071716) (lf 31339370061861) (lf 31339370061861)) (lf 127007486189767) (lf 9076870068535266394310)) (node (node (lf 1812111379) (lf 3293509) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 14966989007) (lf 139104127590573)) (node (node (lf 7896026205551422750854) (lf 3457383) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1098977826827436180) (lf 14967038163) (lf 1728691)) (node (node (lf 999903581552459918) (lf 131951865233436) (lf 999903581552459918) (lf 999903581552459918)) (lf 16980091053) (lf 1826911) (lf 1729453183732678752)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 10773348923201055662084) (lf 1376296) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 105015642808479) (lf 70925010313249)) (node (node (lf 42333143965709) (lf 3309867) (lf 42333143965709) (lf 42333143965709)) (lf 483373) (lf 13490512009) (lf 66527500738601)) (node (node (lf 46732801122309) (lf 3211601) (lf 46732801122309) (lf 46732801122309)) (lf 132503030849681) (lf 62127843385361) (lf 62129856946257)) (node (node (lf 981886983952629915) (lf 3252619) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339772813353) (lf 8255152219) (lf 1693423836756508728))) (node (node (node (lf 11074117765) (lf 3211535) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 138550679928886) (lf 1368103) (lf 1368103)) (lf 55531042054213) (lf 59930162520101)) (node (node (lf 87420906365063) (lf 3375413) (lf 87420906365063) (lf 87420906365063)) (lf 7315365933) (lf 7315529805) (lf 132506789388489)) (node (node (lf 99516339626117) (lf 3178845) (lf 99516339626117) (lf 99516339626117)) (lf 3959873587) (lf 5839167571) (lf 141303419117745)) (node (node (lf 85837127663781805736280076) (lf 3416479) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12819325107) (lf 68725718605909) (lf 70926889607277))) (node (node (node (lf 11208302727) (lf 3244315) (lf 11208302727) (lf 11208302727)) (node (lf 127005875314855) (lf 1736788) (lf 127005875314855) (lf 127005875314855)) (lf 1026937276964839556) (lf 9003074085041038983332)) (node (node (lf 82209907356971112272592904) (lf 3326269) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3288719375) (lf 15906480269) (lf 68726792429645)) (node (node (lf 14429642899) (lf 3195235) (lf 14429642899) (lf 14429642899)) (lf 33538661720085) (lf 12544200348022960848916) (lf 2007267)) (node (node (lf 17044242358287) (lf 138548129792016) (lf 17044242358287) (lf 17044242358287)) (lf 11658900734477227884572) (lf 123709890928797) (lf 139104127525053))) (node (node (node (lf 9740061023700435124228) (lf 3309861) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 89464347826477860678582308) (lf 131956831289446) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 127008023109831) (lf 9076870068535266164902)) (node (node (lf 3422773267) (lf 3227975) (lf 3422773267) (lf 3422773267)) (lf 16040583343) (lf 16040714439) (lf 1135037413527748780)) (node (node (lf 10067542152) (lf 3244397) (lf 10067542152) (lf 10067542152)) (lf 34638307680279) (lf 9076798001593970114710) (lf 16712114389)) (node (node (lf 53328528793617) (lf 98966650126366) (lf 53328528793617) (lf 53328528793617)) (lf 139100905971869) (lf 53332690001951) (lf 17249050849)))) (node (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 125905692598437) (lf 123157382692916) (lf 125905692598437) (lf 125905692598437)) (lf 17248542897) (lf 12987084341976450596896)) (node (node (lf 86321394720901) (lf 3457327) (lf 86321394720901) (lf 86321394720901)) (lf 1532077) (lf 8560226109437932765320) (lf 62129453998121)) (node (node (lf 10537312403) (lf 3375445) (lf 10537312403) (lf 10537312403)) (lf 11879686289) (lf 101553901283135817486237712) (lf 62129722499121)) (node (node (lf 33537319477275) (lf 3449251) (lf 33537319477275) (lf 33537319477275)) (lf 1531963) (lf 8255135771) (lf 17249018101))) (node (node (node (lf 13221798021) (lf 3522833) (lf 13221798021) (lf 13221798021)) (node (lf 30239321546759) (lf 123158724870216) (lf 30239321546759) (lf 30239321546759)) (lf 55531042021381) (lf 13134568226422340206660)) (node (node (lf 96217938911367) (lf 3506485) (lf 96217938911367) (lf 96217938911367)) (lf 11879686285) (lf 7315628109) (lf 136905372803241)) (node (node (lf 1237015) (lf 3211615) (lf 1237015) (lf 1237015)) (lf 12282405043) (lf 5839151123) (lf 9445818464107209818288)) (node (node (lf 846763051944411276) (lf 3383707) (lf 846763051944411276) (lf 846763051944411276)) (lf 16845856923) (lf 68725987057749) (lf 68727731888189))) (node (node (node (lf 13355835527) (lf 3522845) (lf 13355835527) (lf 13355835527)) (node (lf 127005875298439) (lf 1753174) (lf 127005875298439) (lf 127005875298439)) (lf 43435608825863) (lf 61029808136231)) (node (node (lf 792713258540826760) (lf 3309887) (lf 792713258540826760) (lf 792713258540826760)) (lf 7449468967) (lf 7449747535) (lf 13429788193594314162220)) (node (node (lf 12282159239) (lf 3375461) (lf 12282159239) (lf 12282159239)) (lf 11363464594523139899412) (lf 1761367) (lf 2023651)) (node (node (lf 52231030431767) (lf 98966515908636) (lf 52231030431767) (lf 52231030431767)) (lf 16980091067) (lf 121510330736797) (lf 9445872513899808129212))) (node (node (node (lf 92918464454791) (lf 3260711) (lf 92918464454791) (lf 92918464454791)) (node (lf 89464347826477860678565896) (lf 138554572243056) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1035941177416278150) (lf 57731273498697)) (node (node (lf 10403111059) (lf 3408201) (lf 10403111059) (lf 10403111059)) (lf 26941189333009) (lf 16040714383) (lf 62129856700463)) (node (node (lf 50029859676187) (lf 3211631) (lf 50029859676187) (lf 50029859676187)) (lf 11437260579666835947542) (lf 1761481) (lf 16980549813)) (node (node (lf 1297089471455674384) (lf 125354929586206) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 34638576148511) (lf 12913153249393756454942) (lf 17248952545)))) (node (node (node (node (lf 2483200005) (lf 3227913) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 138550545711156) (lf 99517413499013) (lf 99517413499013)) (lf 17181425852) (lf 1153045214564942032)) (node (node (lf 112711552966797) (lf 3244337) (lf 112711552966797) (lf 112711552966797)) (lf 3288703013) (lf 181425459019852) (lf 128108608659657)) (node (node (lf 117108525670547) (lf 3490133) (lf 117108525670547) (lf 117108525670547)) (lf 16174686377) (lf 132505178595473) (lf 111225898279995991730552880)) (node (node (lf 33537319477269) (lf 3162491) (lf 33537319477269) (lf 33537319477269)) (lf 8254890043) (lf 14832853147) (lf 8389615707))) (node (node (node (lf 4764803079) (lf 3277077) (lf 4764803079) (lf 4764803079)) (node (lf 56628540137479) (lf 136352864600136) (lf 56628540137479) (lf 56628540137479)) (lf 125907840344261) (lf 130307497681061)) (node (node (lf 927837190414786694) (lf 3522871) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906218149) (lf 14832771277) (lf 9150666052579047833768)) (node (node (lf 30238650327047) (lf 3342687) (lf 30238650327047) (lf 30238650327047)) (lf 12282388627) (lf 14430134419) (lf 1007699)) (node (node (lf 990895282651824268) (lf 98965710602256) (lf 990895282651824268) (lf 990895282651824268)) (lf 68723570860085) (lf 68725987057693) (lf 14020102025499227553884))) (node (node (node (lf 7305658333200028598407) (lf 3244321) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1384489) (lf 136354475212896) (lf 1384489) (lf 1384489)) (lf 56630687948871) (lf 13208364209916567142438)) (node (node (lf 936845489248256136) (lf 3178821) (lf 936845489248256136) (lf 936845489248256136)) (lf 11879702695) (lf 7449862223) (lf 132507057823917)) (node (node (lf 118209782145171) (lf 3506533) (lf 118209782145171) (lf 118209782145171)) (lf 103915996881045) (lf 1540282755446358086) (lf 2056403)) (node (node (lf 105014031999119) (lf 117658213859356) (lf 105014031999119) (lf 105014031999119)) (lf 12685058221) (lf 8265136760400524181660) (lf 70926889590897))) (node (node (node (lf 9731907717) (lf 3408169) (lf 9731907717) (lf 9731907717)) (node (lf 128104984289447) (lf 2064508) (lf 128104984289447) (lf 128104984289447)) (lf 40136939708425) (lf 62129454243881)) (node (node (lf 7748434236364146507923) (lf 3162443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695672361) (lf 62127843434569) (lf 132507192058063)) (node (node (lf 10404369013426366930962) (lf 3342703) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 100617327796375) (lf 1745097) (lf 16712130791)) (node (node (lf 55528357437477) (lf 138549069316126) (lf 55528357437477) (lf 55528357437477)) (lf 1432179320012783646) (lf 1008928926708973774) (lf 3195139))))) (node (node (node (node (node (lf 141838207991812) (lf 3326211) (lf 141838207991812) (lf 141838207991812)) (node (lf 55528894341157) (lf 126455112319016) (lf 55528894341157) (lf 55528894341157)) (lf 12819292319) (lf 70925010329681)) (node (node (lf 13490266249) (lf 3195179) (lf 13490266249) (lf 13490266249)) (lf 1044931881915957384) (lf 12101532526851584983048) (lf 62129454227529)) (node (node (lf 29139004465157) (lf 3342667) (lf 29139004465157) (lf 29139004465157)) (lf 132503030849705) (lf 62128917192781) (lf 131407076245678)) (node (node (lf 102814874558611) (lf 3359091) (lf 102814874558611) (lf 102814874558611)) (lf 1107986125593821334) (lf 1117015867253227720) (lf 1117028512710705334))) (node (node (node (lf 11074084997) (lf 3293453) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284316102788) (lf 125356540198966) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 46734412161093) (lf 15436906723)) (node (node (lf 25840603750407) (lf 3227955) (lf 25840603750407) (lf 25840603750407)) (lf 3020201997) (lf 1679437) (lf 136904835915945)) (node (node (lf 12147925125) (lf 3490135) (lf 12147925125) (lf 12147925125)) (lf 3691421747) (lf 8855446076609906966728) (lf 141303419347121)) (node (node (lf 51129237020685) (lf 3342715) (lf 51129237020685) (lf 51129237020685)) (lf 94905178124558541550665754) (lf 53332555817045) (lf 16980598971))) (node (node (node (lf 4764917767) (lf 3326231) (lf 4764917767) (lf 4764917767)) (node (lf 96218610196615) (lf 131955623329876) (lf 96218610196615) (lf 96218610196615)) (lf 125908377182341) (lf 8707908163813707907236)) (node (node (lf 26940249612297) (lf 3244349) (lf 26940249612297) (lf 26940249612297)) (lf 1433647) (lf 13758931085) (lf 62129722662957)) (node (node (lf 10256777031044682629126) (lf 3490145) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 33538661834789) (lf 1531274456545771588) (lf 1666398938913718322)) (node (node (lf 34636831121431) (lf 125353990062096) (lf 34636831121431) (lf 34636831121431)) (lf 68723570745373) (lf 139103053766869) (lf 141304224768221))) (node (node (node (lf 40133315338245) (lf 3195173) (lf 40133315338245) (lf 40133315338245)) (node (lf 26940786647049) (lf 136354743648356) (lf 26940786647049) (lf 26940786647049)) (lf 113812943986823) (lf 9076870068535266394278)) (node (node (lf 3422724115) (lf 3342661) (lf 3422724115) (lf 3422724115)) (lf 11745419407) (lf 16040730831) (lf 139104127393965)) (node (node (lf 1237141) (lf 3506535) (lf 1237141) (lf 1237141)) (lf 9002857884217955877012) (lf 14430134423) (lf 9224480056518695862450)) (node (node (lf 999903581552427150) (lf 136349911810076) (lf 999903581552427150) (lf 999903581552427150)) (lf 16980091037) (lf 53332690034775) (lf 141304224751857)))) (node (node (node (node (lf 9798992004) (lf 3482023) (lf 9798992004) (lf 9798992004)) (node (lf 10773348927599370608644) (lf 100067638165556) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 860289795624386718) (lf 12987084341976450695248)) (node (node (lf 42333143932933) (lf 3326251) (lf 42333143932933) (lf 42333143932933)) (lf 483375) (lf 15638012101) (lf 57731139051561)) (node (node (lf 10182836931262867980292) (lf 3244369) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11879686313) (lf 62128917192721) (lf 62129856946225)) (node (node (lf 981886983818403986) (lf 3375481) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279136309) (lf 6241869851) (lf 206716776947768))) (node (node (node (lf 13221601413) (lf 3244303) (lf 13221601413) (lf 13221601413)) (node (lf 30239724216359) (lf 1490998) (lf 30239724216359) (lf 30239724216359)) (lf 46734143692805) (lf 55531981545509)) (node (node (lf 96216999387271) (lf 3391797) (lf 96216999387271) (lf 96216999387271)) (lf 90673421238059478307602444) (lf 6241755205) (lf 132506789388457)) (node (node (lf 117108525670533) (lf 3244381) (lf 117108525670533) (lf 117108525670533)) (lf 3691405331) (lf 6107603027) (lf 9445818464107210014928)) (node (node (lf 85837127663780156267462668) (lf 3441021) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12819325083) (lf 51133398294557) (lf 70926889607261))) (node (node (node (lf 13355786375) (lf 3277083) (lf 13355786375) (lf 13355786375)) (node (lf 127004935774343) (lf 125358687682646) (lf 127004935774343) (lf 127004935774343)) (lf 1630279) (lf 1892455)) (node (node (lf 82209907429028706310520840) (lf 3211583) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 7449485359) (lf 1695823) (lf 68726792429613)) (node (node (lf 10671546503) (lf 3228003) (lf 10671546503) (lf 10671546503)) (lf 11363464596172608782372) (lf 1531274456545656852) (lf 2007251)) (node (node (lf 52231030431771) (lf 1179664) (lf 52231030431771) (lf 52231030431771)) (lf 11658900734476825231388) (lf 139103322218701) (lf 9445872513900345131228))) (node (node (node (lf 9740205138888510980100) (lf 3326245) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 89464347790445215167578120) (lf 136354877866086) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 118211393151111) (lf 9076870067985174806694)) (node (node (lf 82814444134824463330082835) (lf 3260743) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452239) (lf 13893165199) (lf 1957999)) (node (node (lf 1269787) (lf 3260781) (lf 1269787) (lf 1269787)) (lf 30239992635415) (lf 16711868629) (lf 16712114357)) (node (node (lf 53328528777233) (lf 100066161770526) (lf 53328528777233) (lf 53328528777233)) (lf 139100905906333) (lf 53332689936415) (lf 141303956250849)))) (node (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 99517145063557) (lf 125356405981236) (lf 99517145063557) (lf 99517145063557)) (lf 17248526513) (lf 12987084341976316379168)) (node (node (lf 95118293082253) (lf 3522863) (lf 95118293082253) (lf 95118293082253)) (lf 1532079) (lf 647245) (lf 66527500509225)) (node (node (lf 12147925139) (lf 3391829) (lf 12147925139) (lf 12147925139)) (lf 16174686381) (lf 101553901350691461298487312) (lf 111225898279995991999184976)) (node (node (lf 33537051025429) (lf 3473785) (lf 33537051025429) (lf 33537051025429)) (lf 4228358203) (lf 104576584825608357357961242) (lf 17249018089))) (node (node (node (lf 1105927) (lf 3490067) (lf 1105927) (lf 1105927)) (node (lf 56628540153895) (lf 125357748158536) (lf 56628540153895) (lf 56628540153895)) (lf 11953868503918762827780) (lf 13134568226422340206628)) (node (node (lf 113810124955783) (lf 3522869) (lf 113810124955783) (lf 113810124955783)) (lf 15906250925) (lf 6241755149) (lf 132506789159081)) (node (node (lf 30238650327059) (lf 3277151) (lf 30238650327059) (lf 30238650327059)) (lf 12550840499) (lf 6107586579) (lf 9445818464106941382832)) (node (node (lf 990878240020267148) (lf 3342721) (lf 990878240020267148) (lf 990878240020267148)) (lf 9224227824150620029082) (lf 53332555767837) (lf 70926889492573))) (node (node (node (lf 11208417415) (lf 3522847) (lf 11208417415) (lf 11208417415)) (node (lf 819750800968704134) (lf 125359358771296) (lf 819750800968704134) (lf 819750800968704134)) (lf 56630687899719) (lf 13208364209916567371846)) (node (node (lf 936828446616682632) (lf 3326271) (lf 936828446616682632) (lf 936828446616682632)) (lf 4228243471) (lf 6375989319) (lf 13429788191944442740780)) (node (node (lf 14429642887) (lf 3391845) (lf 14429642887) (lf 14429642887)) (lf 11363464596172608667668) (lf 52232641470535) (lf 2023635)) (node (node (lf 86440483642843358226989070) (lf 100066027552796) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 103916399665309) (lf 139103053717661) (lf 9335178535360133824700))) (node (node (node (lf 11342520455) (lf 3309863) (lf 11342520455) (lf 11342520455)) (node (lf 97318121824421) (lf 1966192) (lf 97318121824421) (lf 97318121824421)) (lf 1646665) (lf 57731273498665)) (node (node (lf 14161207443) (lf 3424585) (lf 14161207443) (lf 14161207443)) (lf 62125695688745) (lf 8781650092566125265038) (lf 1648379043718676558)) (node (node (lf 32437539397651) (lf 3244399) (lf 32437539397651) (lf 32437539397651)) (lf 11437233557518980268054) (lf 2040023) (lf 16443547861)) (node (node (lf 1297089471455658000) (lf 126454441230366) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 34638307647519) (lf 12913148743045081579550) (lf 1157563659344281824)))) (node (node (node (node (lf 4630683653) (lf 3326217) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 1474612) (lf 125906229502117) (lf 125906229502117)) (lf 140750240579760) (lf 1859683)) (node (node (lf 918828891648401540) (lf 3260721) (lf 918828891648401540) (lf 918828891648401540)) (lf 4094042157) (lf 1695949) (lf 128108608659625)) (node (node (lf 117110136283283) (lf 3539285) (lf 117110136283283) (lf 117110136283283)) (lf 132503030800529) (lf 132506252353741) (lf 111225898279994892218925104)) (node (node (lf 51129505521685) (lf 3187075) (lf 51129505521685) (lf 51129505521685)) (lf 4228341787) (lf 14967070875) (lf 8389615675))) (node (node (node (lf 1543626759) (lf 3293461) (lf 1543626759) (lf 1543626759)) (node (lf 10846928735012546469894) (lf 138551887888456) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 125908377215173) (lf 130307766132901)) (node (node (lf 927837191354310790) (lf 3359035) (lf 927837191354310790) (lf 927837191354310790)) (lf 12684992653) (lf 15906513101) (lf 9150666052578913616040)) (node (node (lf 47830836371463) (lf 3375457) (lf 47830836371463) (lf 47830836371463)) (lf 12550824083) (lf 981902380739747986) (lf 1007667)) (node (node (lf 1302559) (lf 100065222246416) (lf 1302559) (lf 1302559)) (lf 68723570860061) (lf 68725718556749) (lf 14020102025499227553852))) (node (node (node (lf 1122313) (lf 3277089) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 138553498501216) (lf 26940786663461) (lf 26940786663461)) (lf 56630687883271) (lf 128108608413863)) (node (node (lf 936845489248239752) (lf 3195205) (lf 936845489248239752) (lf 936845489248239752)) (lf 12819243183) (lf 6375989263) (lf 139104396091597)) (node (node (lf 100615985488007) (lf 3539301) (lf 100615985488007) (lf 100615985488007)) (lf 846776247694688404) (lf 1540282755446358038) (lf 2056371)) (node (node (lf 855771350710796430) (lf 123155772080156) (lf 855771350710796430) (lf 855771350710796430)) (lf 12685058205) (lf 9298167940976811344028) (lf 70926889590881))) (node (node (node (lf 11342520453) (lf 3457321) (lf 11342520453) (lf 11342520453)) (lf 128104447385737) (lf 44535120453641) (lf 66527500755017)) (node (node (lf 1220629) (lf 3195211) (lf 1220629) (lf 1220629)) (lf 62125695639569) (lf 62128917192783) (lf 132507192058031)) (node (node (lf 10404369013426501148690) (lf 3408241) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015642742935) (lf 2040021) (lf 16712130743)) (node (node (lf 29139809902597) (lf 1294366) (lf 29139809902597) (lf 29139809902597)) (lf 1432179319744348190) (lf 1843297) (lf 3227907))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x157253fc4570ab9 0x3a540c45d0bd6 0x1d641c44a8380fa 0x1d441b443818702) (w 0xcd41c2435f86be 0x4b410b835e8713 0x2a16296855e825b 0x2a1e15c82bb0369)) (q (w 0x2a263de873d0a8d 0x203440789af1236 0x1a1c31d895912b6 0x1252545c6c3085a) (w 0x26b44ab4a8d8d52 0x2a46263809e951f 0x1f563ec874b0fa9 0x24823ecc3df06c5))) (q (q (w 0x1d0c1bb4a93936a 0x20444b288bb0cb6 0x158c4928927101e 0x203e22b8683046e) (w 0x26aa54ac9b51171 0x2a664a08a97935a 0x193254dc6130f7a 0x1062323c6470e9a)) (q (w 0xbbc05e464d84f6 0x1d643b18666953b 0x2a863a2855e953f 0x504551c32706e9) (w 0x2a9e2968548954b 0x2aa608b8127001d 0x2aae0a4814f001d 0x2ab629681410ac1)))) (q (q (q (w 0x25fa557c74906c5 0x25e443a497f952e 0x287436c8a1690eb 0x1d4c3e74ab19436) (w 0x100c20482989567 0x2ade3108656956b 0x28c62bf85851461 0x28c451e857d1491)) (q (w 0x16142c18a349463 0x29742c08a3c9573 0x26d448a4a5d9572 0x1fa453e4ab99242) (w 0x2af64d088fe9577 0x4055849d105a 0x25be4bc896e957f 0x1d1a560c9b5127d))) (q (q (w 0x29ea4c3c817130e 0x2a544564ac39576 0x1d0431c4ac586e6 0x2b264d68916958f) (w 0x24fc3084acb9282 0x2b065608920959b 0x251a567c38f06a5 0xe940bf49479292)) (q (w 0xa3c0bf4ad18b2a 0x2b564ca891895a7 0x2b5e520858114c1 0x212a56cc2110531) (w 0x4ac4ed484b9342 0xc3c14c4adb93aa 0xb5c169837295bb 0x2b8618e842295bf))))) (q (q (q (q (w 0xdca571c4cd0fad 0xc9c56748b99172 0x169436087d6959f 0x2b9e36c87d495cb) (w 0x2ba650f812b1499 0x1274446893b1209 0xce41b14aeb8522 0x106a577c11f15db)) (q (w 0x8441af4af1863a 0x2bd61f087d295e7 0x20244474af78eea 0x2b14567488f8522) (w 0x26b44c84ac5871e 0x2b3c3c78af9915e 0x2b161938ac495f7 0x101c57ec24b0701))) (q (q (w 0x2bee1c78afa95ff 0x1f4a580c7430c71 0xa62581c3ed0eea 0x4945094b058f4e) (w 0x211a509cadb0246 0xac414c48479012 0x2c1e4d688ae95b7 0x1b7e2ec86df0fa9)) (q (w 0x2c2648e89491169 0x246a585c54b06a6 0x152c586c95b130a 0xcf40074b0f8c72) (w 0x2c4e1f683629623 0x153258ac2450701 0x154a58bc3550e8a 0x252448e4b198eca)))) (q (q (q (w 0x2c7618e82889637 0x264a58fc6c10fa9 0x2b244c84b21932a 0x25864da89609647) (w 0x2c963ab8765070d 0xa42593c7450a95 0x93c143488d911a 0x2c8c3c54b298d52)) (q (w 0xc3c10882889657 0x2cbe18e8420965b 0x2cc60ab814d001d 0x2c4a599c785070d) (w 0x3a589c3350eea 0x2cde0aa8b358296 0x2ce635b831d050d 0x108a59dcb37145d))) (q (q (w 0x26544d74b3d87ce 0x46608c800e967f 0x1f1c3b341298252 0xb9416e84188f8f) (w 0x2d0e08a800e9683 0x167c2fe4b458242 0x79c0ef84eb0b3f 0x2d2621f8648968f)) (q (w 0x23da5a5c74506a1 0x26343ff4b4d932a 0x2d460038889169f 0x190c32482bd0dd5) (w 0xadc15e828896a7 0x1ea43b34b558dd6 0xf641f5829896af 0x1c5a7890096b3)))))) (q (q (q (q (q (w 0x2a643e04b4f893a 0xd925aec61716b7 0x111c5a94b5f843a 0x2d8e193834e96c3) (w 0x18da5b2c98d1201 0xcd41b24b678e76 0x245c4d688f496d3 0x168a5b6c48516d7)) (q (w 0xdca2d1c1850b96 0xfbc14c4b6f864e 0x202440343ef87b6 0x202619c80fc900f) (w 0x255c2a387410c69 0x190a4abc80b122e 0x249a5b8c547084a 0x2dd645d8b739292))) (q (q (w 0x9b208dc11b15d9 0x2dde3448aed8402 0x15225bcc33b0531 0x185a5bdc5b70216) (w 0x1a3c31c4a999532 0x100420e4b7d8402 0x2e06565861296ff 0x2e0e51386c31455)) (q (w 0x184a5c2c52d0ab9 0xadc3974b8796b6 0x2e2639786ed0e6e 0x23ea5c5cb7506ed) (w 0x220644088fb9292 0x108c21083e31569 0x2ad41e9841c971b 0x151a5c7c30f0532)))) (q (q (q (w 0x1dbc3cc4b91885a 0x2b5656a89ae9727 0x1b0421287bd0a9e 0x15225cac6450c92) (w 0x26bc48e87c10e7a 0x22c445a880d1022 0x20043ff80069023 0x200640b88b88fff)) (q (w 0x1d1440689190a91 0x20443e08351135e 0x205e3b58642901b 0x22c617282dd0835) (w 0x22e61a987450a91 0x1bb2397c4f90e5d 0x24663988737097e 0x78a5cbc4f90e6d))) (q (q (w 0x1b0c51d4b998306 0x10b450b4b9b946e 0x12c43de4b9d9422 0x94c5bc8384973f) (w 0x2e8e19a83609743 0x220a5d2c3b10ecd 0x205445e4883902a 0x2e9e19c800e917b)) (q (w 0xa625d4c363025a 0x1a542444bab8492 0x205445b4bad8a12 0x22de5a88290902b) (w 0xd425a8c21f1745 0x2db42a74baf9022 0x29ac3438509085a 0x12125d8ca4114ee))))) (q (q (q (q (w 0x22241484bb38a12 0x2ed63a183729113 0x1ef25dbcad50a91 0x18d25dcc5490e7a) (w 0x1a3c5324bbb8e76 0x2406480849c977b 0xa625dfc3d10531 0xf5e5d483e907ae)) (q (w 0xda41b18217174d 0x2e9e39e87c087d3 0x202c48b89ab0a8e 0x260e4c289829753) (w 0x2f0621686870909 0x22bc48b8b2706a5 0x2f1647d84849787 0x2f0a5e3c03106c5))) (q (q (w 0xae41b14bc3935a 0x23e64c288f89793 0x152a5e5c0f90681 0x143c4e04bcd96d6) (w 0x2540de4bcf8a12 0x2f4e372864497a3 0x1a5eac5b30a8d 0x21fa3fcc7fb0ff2)) (q (w 0x16dc30947fb930a 0x2e2e5c5856097af 0x275a1ebc3d704ad 0xc9c1bb4bd98b6e) (w 0x2f76223864897b7 0x9c25efc035001d 0x6e25f0c2010d1e 0x1cfc3e04be38302)))) (q (q (q (w 0x26ac5f3c35117cb 0x2122405c80b115e 0x14245204849933e 0x26ae2038b46915f) (w 0x1d9a5f4c31901b5 0x3f25f5c539067a 0x1e625f6c11d0302 0x2aee32f877d1576)) (q (w 0x1e6207dc0fb0a7d 0x1da453e4bef8fd2 0x2fce03e80d697e3 0x6e25fac08301b9) (w 0x2fc455d4bf7830a 0x2fc60438a409577 0x2eba5fcc7f114ed 0x12225fdc3c50216))) (q (q (w 0x20c5064bfd80be 0x300636187bc97ff 0x2f2c3d480fb0ecd 0x3ee5a381e1075e) (w 0x1d9a1a0c34116ad 0x2e921d9c3b50766 0xd041d981e5075a 0x1efa1a0c1490a7e)) (q (w 0x3ea1d6c6cb0786 0x2b0430740fb8682 0x2d5e2f68aad0683 0x14245ab80fb13fd) (w 0x113c51787f114ee 0xd0c3ed87ab0bfe 0x3ee52a8a4d0b6a 0x26ae2ff81511355))))))) (q (q (q (q (q (q (w 0x4d45abc05f02d9 0x2a9c2b18bad01fe 0x265448b892111ee 0x24fc4a189ad136a) (w 0x29dc284860f1282 0x26ac4ff85ed0fe2 0x13bc07d824d141a 0x290423984a309d6)) (q (w 0x15dc2c285b514aa 0x1df43ca857f149a 0x1f6c330805b089e 0x2af449a40fb9576) (w 0x2fca48bc5f7093a 0xb9c05e49ab812a 0x2af60c081e0817b 0xdee1bd8b750ac1))) (q (q (w 0x30025bac73d0ab9 0x3ec50f4ba59362 0x24fc457860e81f7 0x24845c24bcb8b6a) (w 0x2f2e3ed8bcb136a 0x101c20983e904ad 0xf5a1f4c05b05ca 0xecc0c783df1682)) (q (w 0x79c0a481510a7e 0x17b44ff83e903ca 0x2aa42bf844f1796 0x13bc27584a30ede) (w 0x2fe402d858508e6 0xfa61ee8bbe87af 0x3ec33083d714a9 0x293455d85770efa)))) (q (q (q (w 0xc7c5fa40fb8afe 0x27ac0858bb087af 0x2934275c5b5143e 0x13aa330c44f07a6) (w 0xf8c275ca4d089e 0x103a330c6610532 0x108c20e83af171e 0x19842758b450372)) (q (w 0x128c27185db1712 0x15dc2c28473093e 0x2e4c2bf87990ed6 0x197c02d877d04ae) (w 0x2aec3d585ff0cc6 0x1f8454544eb81f6 0x29ac53b8a0d0402 0x16142da8a1f1482))) (q (q (w 0x138c5c48a4d0cc3 0x15dc2c28473093e 0x15fc3cc876b0ede 0x197c02d877d049a) (w 0x3ec55d87ab0cc6 0x2e3e2bf8a4c9713 0x1e643b5876f0cc1 0x161423984e30e6e)) (q (w 0xb741248b8f0aee 0x2aec07d8b8909d6 0x198c32f805b0efa 0x13ae2c18a6081f7) (w 0x1fcc530466181f6 0x1f1456a85469577 0x220c1364b89885a 0x2f2e2e18bfa9763))))) (q (q (q (q (w 0xe125f9c9b512a9 0x1d0c31b4bf582a2 0x2fa601c35317f7 0x2d7c5df4c0585ce) (w 0xac41134b5f86c6 0x301e3a08656977f 0x108420e830907d1 0x302e2e18aa69813)) (q (w 0x18fe3e8863f06c1 0x1f443af82b106c1 0x2c406e4c0d856e 0x30462e18548981f) (w 0x5ce0b9817515d5 0x1df434d86250cd5 0x304e202829882eb 0x2dac2454c158802))) (q (q (w 0xcd45e38ba2982f 0x10b4563854a978f 0x2a1455c85489833 0xf4c1f182989837) (w 0x3076212864a87a7 0x1f0246fc9a111bd 0x89c1b04bb7976e 0xe1a60fc295066e)) (q (w 0xd7a610c05900b6 0x170c5454c2383f2 0x309e2768704984b 0x196a614c2bb0379) (w 0x26544c04c2b8e82 0x2a9c55c85609303 0x196a616c52d08ae 0x249c3a1894912ce)))) (q (q (q (w 0xf142e18b16924f 0x10141e949678216 0x2dfa58bc4210846 0xc5c185829907a6) (w 0x249c1bd4b7f962e 0x2b543e1437b8ac2 0x26544ac49278a9a 0x265623f871c92b3)) (q (w 0x2ad2586cb0d0c69 0x30be20e8423062e 0x287a4b2c98512c9 0x55412c4c318ede) (w 0x30ce1c1838505ba 0x30d6517838d143d 0x259e48d88b312cd 0xd7a61bc98512b5))) (q (q (w 0x1643374c398246 0x1c7c4c088f69877 0x23de035850d0916 0x2ad461ec2dd0841) (w 0x2ad261fc3dd07d2 0x310620e8423062a 0x2ad418480b105e1 0x31041ee83e9187e)) (q (w 0x30fe3af836285e3 0x100420283170531 0xd52621c41d0846 0x2df44a48743116a) (w 0x26142a3895b123a 0x10b44b385c30216 0x94c1c1491d8402 0x1f0459f899292b7)))))) (q (q (q (q (q (w 0x158259fc78b12cf 0x2a4c4c74b7d9856 0x1e2c623c563188b 0x31142af4c4988ae) (w 0x31362968c4b8f16 0x3a627c4010531 0x109431c4c519842 0x94013835e98a7)) (q (w 0x23de36188f6804b 0x60c0dc4c558fba 0x131c266864298af 0x35c35e8c598142) (w 0x1343aa861b0b02 0xcd412c8c3300a6 0x2c8c2a44c5b8646 0x9545544c5d8f16))) (q (q (w 0x48c093822718b6 0xcd45d183630562 0xe445174c5b84ba 0x316c630ca7b18bf) (w 0x2d0420c841d0fea 0x2aa412883e898b7 0x316c53d8391145e 0x1a5c3408a3884a3)) (q (w 0x29ac61289ea98c7 0x29dc5268a4118cb 0x15e4633c58114fa 0x1f6c3fa8b370446) (w 0xfa40fc82dd0842 0x1e2a634c3df07c2 0x261460489970fb6 0x318c137808910fe)))) (q (q (q (w 0x160402f80270f06 0x8b412e816d0712 0x31a40b6804d03f2 0xe44517833506ca) (w 0x21fe62d825114f6 0x5b419a804d04ad 0x15c12b4c5b86c6 0x1f421bfc2e506fe)) (q (w 0x2b6c2114c698db2 0x29da635c3e91746 0x29345208a6b184a 0x294422b8a3a984b) (w 0x29342968a5498db 0xa6410f8c6698df 0x2e8c091812b03f2 0x1fb43fa841318b6))) (q (q (w 0x28bc2008c6b0fb6 0xb941bf8a7b0722 0x2d7a1bfc25d10fe 0xe1c2028b3702ce) (w 0x15e4637487f8706 0xaec06f4b5f8ae6 0x1fb453e4c5b8532 0x319e202840118d6)) (q (w 0x27ac3ed87f51849 0xac410f81230846 0xfa45d1836303f2 0x10042028c670532) (w 0x309619a85810af2 0x10b44da89550c71 0x158453589210c42 0x29c459d84570446))))) (q (q (q (q (w 0x4d41b58a4d1482 0x2482633cc6303f2 0x10b42b0863917e6 0xe02490c62108ae) (w 0x24845334bf398ce 0x29bc00786830446 0x7e45f98a5d1492 0x5540b3814b06ca)) (q (w 0x17fc6128381026a 0xcd45af85810af2 0x1e0c43f4a4986fe 0xdfe1bf83351492) (w 0x19aa43fc2df15b5 0xcdc43f4a49809e 0xda6211836306d2 0x3182537c5e503cd))) (q (q (w 0xdfe2b98a5506fe 0x25fe3de897f0e3d 0x303a56dc66f0d79 0x160c53d4b5f882e) (w 0xd82612cc5f17e7 0x122a630c74d0ec6 0x1d8c1b24c678a1a 0x13243764c6b8e9a)) (q (w 0x201e403800698df 0x6ac0d8808b02e5 0x1e04335408b83d2 0x192a0b9c6250d32) (w 0x1ac2454c71856e 0x31d618583e898e7 0x31de2028c3d0705 0x23da63cc40110fd)))) (q (q (q (w 0x1a3453248f7885a 0x10b462a4c7b8d26 0x2b5c5358a77139e 0xc545268c5598f6) (w 0x108c62184010532 0xcd463b83e9083a 0x301263bc7790e92 0xedc06b818b0946)) (q (w 0xe0c5a082990646 0xb40de8c150832 0x62e19a835f043a 0x29ac53b88f7139d) (w 0xe0c17380dd15ae 0x62c20983e9082e 0x5540b4814b166e 0x1f6c19a825d02a2))) (q (q (w 0x13bc332432398f6 0x36c60283b789ea 0xd7c04482590576 0x1054012804d0532) (w 0xb9420384010826 0xc8c1c3838902da 0x2aa2191c33504ba 0x105462a80dd00a6)) (q (w 0x59c0b583870712 0x1afc52683350646 0x31dc3fa86190c36 0x1d243a5874d0ef2) (w 0x2fcc2bc858106fe 0x30942c1825d0bfe 0x23de12a83868647 0xc8c1bf877514f9)))))))) (q (q (q (q (q (q (q (w 0xf7460943238b06 0xdfe211842107a2 0x2cdc1b2802d01bd 0x301619a816702d2) (w 0x304e53b82ff139d 0x2fcc3c482510701 0xf7c2e189ea84a3 0x29dc535818b1516)) (q (w 0x5443ed825d15ae 0x52c0b4816702aa 0x29343bc874b0e92 0x59e179837f166e) (w 0xbcc0b38c051825 0x36c1db80be82cf 0x9404482270576 0x104c026825906be))) (q (q (w 0xe1c35f8407080a 0x1d243a687790712 0x316406d418b866a 0x22435e825905ce) (w 0xe2402687550f06 0x104c01382270702 0x1f641b1836507ba 0x62e19a816d0316)) (q (w 0x2b5c5748c6514ed 0xede09183430ef2 0x104c1b08c5b1825 0xedc1288401080a) (w 0x17fc0b3818b02d6 0x1e2419a826504ba 0x18643fa87db0b02 0x2fcc2bc837f0c36)))) (q (q (q (w 0x1fb453e832305e6 0x59e19182f306fe 0x14b40c5c45706f5 0x28bc5268a551482) (w 0xc8e05881e684a3 0xd920b3c1671849 0xe0a1bdc7790446 0xb941c343b785d2)) (q (w 0xa6430dc3350712 0x1962602c7530f4e 0x1e0c4ad4c258c42 0x31563c1838892b7) (w 0x31662968b2b1821 0x264a5e4cbc906c9 0x240b249819302 0xee461149938016))) (q (q (w 0xe0417381e69847 0xb741c04c5b881a 0x31de310865a98cb 0xbfc53a4c7d88ae) (w 0x14c06a4c7f939a 0xbfc4e04c81809a 0xbfc4e34c839476 0x2ad42104c8594ca)) (q (w 0x322602b8382990f 0x59e0b38393143d 0x322e1f283d50531 0xfc2646c10b1821) (w 0x29ea647c293052e 0x3194210416782ce 0x14b460d4c65880a 0x324620383809837))))) (q (q (q (q (w 0x59a42bc8db10ad 0xbac64541678b06 0x12745b288e09927 0x28ea64ac43916cb) (w 0x310a64bc6970d26 0x108a1bfc37f18ea 0x192a64cc3dd062e 0x32763e78c9b8eb6)) (q (w 0xda61f083690839 0x1f4a64fc7dd14f9 0x10b45344ca1960a 0xaec1134ca3947e) (w 0x13d454e4ca5805a 0x2a460178a90953b 0xe2205ec0530179 0x1dbc5b44ca78efe))) (q (q (w 0x32a63bf8b9296d3 0x2aba3ecc1230fb1 0x57c57f4aaf8eb2 0x2bfe03d8b2882bf) (w 0x2f4a594c7771691 0x1dfc5fa4b498ee2 0x2f763bb8bdc97a7 0x32725fac67518f9)) (q (w 0xfac6064c7d8ee2 0x2e863c18ba0981b 0x1a5b0c77716c1 0x1ff40034805900a) (w 0x1e40180068ffb 0x3ba011c8130045 0x221414840ef906e 0x204e44382909007)))) (q (q (q (w 0xaba148c88b0521 0x225416d42af9122 0x221644982da906f 0xcca16dc89705b5) (w 0x22a41994887914e 0x224645583329117 0xe9a199c8a50665 0x23041d34893917e)) (q (w 0x225647e849c874f 0x127244bc8ff0939 0x241424e48a59206 0x1276483849c914f) (w 0x165a270c90909c1 0x253c31145979256 0x22ae4a986229153 0x188a45fc94d0c45))) (q (q (w 0x252c31148c192a2 0x23f64c487468c47 0x1e8a3a3c98b0e8d 0x269c3d148ff9346) (w 0x24164d287a29207 0x224a3d1c99d0f45 0x26d42704893936a 0x165e4da859689c3)) (q (w 0x23f21d3c9ad074d 0x261441b48fd935a 0x3be4a480ee906f 0x20d242ac8db10a9) (w 0x236c011483591b6 0xabe46d82ae8047 0x20aa16dc8db05b5 0x267c474482b933e)))))) (q (q (q (q (q (w 0x200e4cf880291b7 0x2252199c99f0665 0x267c3114895933e 0x1e8e4cf87a28c47) (w 0x2312433c9a110cd 0x26843fe48c59342 0x204e4d088128ffb 0x22fa44bc9a1112d)) (q (w 0x263440e48bf9342 0x20ee4c6883a903b 0x21ca434c98d10d1 0x26344704873931a) (w 0x23a64c688ec91c3 0x22a2443c98d110d 0x25e443548a9931a 0x238e4bc88e290d7))) (q (q (w 0x227a412c9791049 0x25e4477489f92f2 0x1e4bc800691db 0x2292148c9790521) (w 0x24ec41348a592f2 0x20c649d8830904f 0x214241fc93b107d 0x24ec43048519276)) (q (w 0x239649d88e490c3 0x2442477c93b11e1 0x24ec49c48f19276 0x201649d8804920f) (w 0x235a453c93b114d 0x236441948d791b2 0x21be46c886e9067 0x21e2429c8d910a5)))) (q (q (q (w 0x236440f487991b2 0x210646c8840903f 0x20a2466c8d91199 0x2364431482991b2) (w 0x228e46c88a290c7 0x303246cc76f178d 0x2e841c049098eea 0x24ae33f8c489223)) (q (w 0x248248ec3c51239 0x80460149218cea 0x1f14360864a9273 0x2526100863a9277) (w 0x252e1008b01069d 0x253634b868d146d 0xd945e48027044d 0x2c1c547894a929f))) (q (q (w 0x25645fd834e9297 0x1efc4d989af102a 0x254610086890d86 0x19aa4a9c14106e9) (w 0x25e612689598f06 0x8aa4c2c8bd06e9 0xd424c4c2850562 0xe3c193878d15f2)) (q (w 0x86419c83649317 0x26763ee8c58931b 0x18e415184b115d5 0x11643ff499f8c6e) (w 0x26862af85630a6a 0x268e2f985f1114d 0x2696535842d1481 0xd924d3c155001d))))) (q (q (q (q (w 0x26ce19a89ad842e 0x1a1453b49b58eea 0x1a145154af994d6 0x1a2c5354ba1944e) (w 0x1a4451b4bc79482 0x1a2c5104c038d0a 0x1a145364c0d944e 0x1a2c50b4c498ce6)) (q (w 0x260438f4c9d9422 0x2606348850d0f16 0x1cec4598c370c6d 0x8043448951069e) (w 0xc546274cab8d86 0x32b6211841d0612 0xc24657c4050841 0x154a658ccad1916))) (q (q (w 0x1cfc6554cb3884a 0x32041c3495192a2 0x352655c78502c6 0xd8265ac2df05d6) (w 0x307c19b8cb78062 0x242416f8299183f 0x32e61b48423083a 0x6f265dc8dd086d)) (q (w 0x1ef265ec35f194a 0x2a3c54b86370e76 0x14c42978b4e997f 0x330e284848a9983) (w 0x1d041af81f90c71 0x33162a7854701fe 0x3312663c2bd0dd1 0x331a662cac9151e)))) (q (q (q (w 0x1f443e983610992 0xd42663c7530eb2 0x2c9e5838ac9164e 0x1f543e982b71609) (w 0x203439f8bae960b 0x8cc11c88b6901b 0xf843ba8cb8975f 0xc415e82269973)) (q (w 0x1f4c3af836106c6 0x307c1b14cc98faa 0xc2414c4c1f866e 0x141c24e4ccb862a) (w 0x3a40bc4ccd89fe 0x333e11b8c2481d3 0x2b9630b8ae50e3d 0x168a668c5e90c25))) (q (q (w 0x168e3d285f90a76 0x17e645389710dad 0xdd2669c4b10a9d 0x101c1c24cd5865e) (w 0x335e3c2833502c2 0x151a3fdc7fb132d 0x90c1364cd98b4e 0x33762d28b1e99b7)) (q (w 0xfee1fd828f07fd 0xffe517840713fd 0x1ba266fc5a719a1 0x261a670c7d10992) (w 0x17c13a4ce38c56 0x25406f4ce583f2 0x33a611a837699cf 0x185a675c4070831))))))) (q (q (q (q (q (q (w 0x230c1e44ced8a0e 0x33c61ce8cef9006 0x32fa679c7f70845 0x234a67ac6c30b6a) (w 0xe5c67bc3fd0522 0x1f1467887bc99f3 0x131c017844a99e3 0x33f63cf87c099f7)) (q (w 0x25ac36a4cff877e 0xa8c2568d01912a 0x341655a841e9a07 0x226618088031131) (w 0x242a683c01f0c75 0x342e28a8d09912a 0x239a686c2a30da9 0x343e00f8437100e))) (q (q (w 0xde2688c33506c5 0xdca689c2cb0592 0xa7c3e24d158596 0x1b3421989569a2f) (w 0x3466023865a92af 0x309616782c91849 0x265a68dc3e106cd 0x18843c88637186e)) (q (w 0x347e26e86569a3b 0x34861f083df13d1 0x348e3ba83e11a21 0x10da68cc0451a31) (w 0x12b46864d258952 0x341668289fe9a4f 0x18d2694c3a107f9 0x80c6834d2b8c42)))) (q (q (q (w 0x1dd41f08ba29a0f 0x28b43f58a2a9a5b 0x12bc25a863a9a5f 0xd9c3af87d29a63) (w 0x25ca699c77507c2 0x34de6868d35911e 0x29f469cc7eb14ed 0x34f625a86349a77)) (q (w 0x18ea69fc6c10f9d 0xa7c3df4d418d9e 0x18b44c34d438d9e 0x2eec3df4d458f62) (w 0x351e31089869777 0x352616582cd03ad 0x2d9e3678b671a85 0x9c26a1c6e1044d))) (q (q (w 0xa8c68b4d4b803a 0x35363c283889a2f 0x26626a7c7fb04e9 0x354e2458d5191f6) (w 0x35564e7832114ed 0x2a226abc965132d 0x1b4a6acc4a9095a 0x1f026adc8a712e2)) (q (w 0x94c3334d5d8f3a 0x101420d4d5f8dfe 0x358e203841a9ac3 0x165a6b2c22d04e1) (w 0x14bc2a34d67832e 0x18dc39d87c29ad3 0x2a3c151829d053e 0x136432d4d6b952e))))) (q (q (q (q (w 0x8dc3108677199e 0x35be3d387d09adb 0xa645ac86e10fa1 0x25a645e89689ae3) (w 0x21ea66cc52f19b1 0x1a545de48019002 0x35ce37d8718977b 0x12926bac6c30e3d)) (q (w 0xbb41f44d778ba6 0xbc662082f11812 0x35e618b830b0531 0x35ee66283b91751) (w 0x95a6bec79d0f79 0x35fe335866505d2 0x1f5a65bccb706c5 0x2c406d4d81857a))) (q (q (w 0x15441b34d83861a 0x32dc6a183608aa3 0x350e3a987590fa2 0x2a2a6c2c4e70e09) (w 0x135c30a4d878b6a 0x347a6c4c4fb090a 0x1b3431a4d1f88a6 0x23944b84d8b8852)) (q (w 0x151a6c6c6d30872 0x2a226c7c95d1636 0x2a5c56486cd0866 0x135426886569b23) (w 0x364e4ba86f889ab 0xe0a6cac5ef0c29 0x1cf459f4d97848a 0x3666590878a967f)))) (q (q (q (w 0x36763098d9b9286 0x177a330c6610ccd 0x26622efc5e30942 0x367e30985e3928e) (w 0x368600388450289 0xac26581b30141 0xae06b80dd056a 0x3a06bc52d18b9)) (q (w 0x1dd41b441b380f2 0x1f3a1b4c7ed056b 0x35e46574da38db2 0x310e62183d51916) (w 0x23da6d2c9910f15 0x1d0449348f78f06 0x2c6c2a649278e76 0x1f0c31a873d12ba))) (q (q (w 0x10b42434da7924e 0x29260268a489b53 0x157a6d5ca8f0c75 0x36726d6c6131582) (w 0x178c30a4daf8b7a 0x28226d9c78b1b63 0x2e1a6daca050d0a 0x198c12c4db78e7a)) (q (w 0x1e2a331c05b05d2 0x1fac6214db98d22 0x1a442848db29887 0x36f622889009b77) (w 0x1c7a67ac7e119e9 0x114c32b4dbf8a1e 0x45c0074dc18de2 0x37166cd8bd69b87)))))) (q (q (q (q (q (w 0x281a6e3c1411509 0x331a6e4ca030cfe 0x1cf46d64cc79a86 0x31ac3244b87970e) (w 0x1fe446e84389a87 0x2a6654c87c49b97 0x37361b28bc9044d 0x373e173878304b1)) (q (w 0x1f5a6e8cac916f5 0x1dec1b14dd38dca 0x30ae6158a7e9bab 0x375e36e821f0c89) (w 0x1e626ecc6911411 0x1a843cc4ddb8efa 0x3ec3334ddd8efa 0x2ae45c840fb8cca))) (q (q (w 0x18943224ddf94fe 0x378e35587989bc3 0x183c39d84810cb5 0x2ea44b2893f0f82) (w 0x248c4928a93152e 0x115c2da852d14fe 0x48403e816c8903 0x1a6c312881692cb)) (q (w 0xeda6f3c6c11bcb 0x9540ba43b785da 0x1dfc6448ca69bd3 0x1f9c6f14c89866a) (w 0x37ae27c87349bc7 0x1df434d862501f5 0x1df434d87989bdb 0x1b645598de29bdf)))) (q (q (q (w 0x10b45874ab38ed6 0x37ce66584189be3 0x2e8a0b7c16f0355 0x2c142114c7998f2) (w 0x37de586854a9beb 0x15226fcc42d0a9d 0x1e3a2c8c58b0b22 0xebc43f4dfb988a)) (q (w 0x263a6fec423083a 0xce45ef4dff952a 0x2f7e2a9835f06c6 0x79a700cb0906a1) (w 0x7ac6d64e0385de 0x381e0a08e058bda 0xd42704c21906bd 0x1de44c64e0b8216))) (q (q (w 0x383615e8224931b 0xd7a707c31d1679 0x175c3eb4dfd9bfa 0x26144944e118ee6) (w 0x261640a895e9253 0xd8a709c08302d9 0x1dc1434e158ede 0x386655a84189c2f)) (q (w 0x1e4270dc31d1c2d 0x1dc46d14e1d8d2e 0x1e346ab86569b47 0x387e19383509aaf) (w 0x3f2710c31d0e71 0x53408b83390a7a 0xe4434687909c47 0xa0c17284209c4b))))) (q (q (q (q (w 0x35be36c8d6e9c4f 0x2bd2714c6250c91 0xc6c2114af58fda 0x31a63b88c689c57) (w 0x11a63c084690cd9 0x1486290809901bd 0x139e39c84e70e61 0x1cc2716c83b118d)) (q (w 0x48c0dc4e2f8e02 0x38ce12782849c63 0x378a71acb2b0a8d 0x31142b04de38ed6) (w 0x18d42d28d3e9c6f 0x38e61a588fc9a7f 0xd9271dc24d070d 0x348a71ec12b0ef6))) (q (q (w 0x16943eb4e3f8256 0xcd43bc83649c83 0x86408b83649c87 0x21cc1214e458ef2) (w 0x392615d82249c8f 0xdda725c2191c85 0xb8c3824e4d9542 0x86419b83609c9f)) (q (w 0x2b761818adc9ca3 0x394e1248307050d 0x1e3a72ac7830705 0x2e0271bc52d1c6e) (w 0x2e062db8b7b03d6 0x199c334878108e5 0x115c13084869caf 0x162c24e4e5997ea)))) (q (q (q (w 0xd41124e5b896a 0x196c16a823e9cbb 0x18944bc4e5f8cae 0x370633d8dc09cc3) (w 0x398e082810d100d 0x20225d4c5b51751 0x63a08fc539023e 0x1a44536418f875e)) (q (w 0xea414c48098cfe 0x1440a880ba9ccb 0x78205dc0bd0702 0xf0c3e0418f831e) (w 0x142c0f686149ccf 0x5b404285869cd3 0xcac0108da09cd7 0x15141a88357064e))) (q (q (w 0x398634f8e609cdb 0x21a40a18ce90419 0x39be4468889100a 0xf0c1a782a90f89) (w 0x1582738ca97160e 0x22f454983770092 0x39ce0a1899b131e 0x248273ac4d108c1)) (q (w 0x10146cb49218a5a 0x39de22b865a9b2f 0x26b63bd81331359 0x26d273cc42d0c71) (w 0x32fc4c849b5824e 0x39f63c586c31cf7 0x173e2e786e90fa1 0x1ba73fc21f1691))))))))) (q (q (q (q (q (q (q (q (w 0x211c6664e81903e 0x3a162d2860e9d07 0x1122743c2110505 0x1f846c34e89898a) (w 0x2a9e2da8aa69b0f 0x10b43458d7b1b49 0x19242628b549b4b 0x138c72b4e8b8c8a)) (q (w 0xf447284e578cd2 0x11e43074e8d8ef2 0x3a4627684729d1f 0x1dc0b64e938cce) (w 0x3a5e38487f69d2b 0x1e3274cce9312f1 0x1e3a74dc7dd0d26 0xe3c3c84e9d8fbe))) (q (q (w 0x3a8619d83829d3f 0x107258fc3b9163d 0xb0c3744ea387ce 0x21c2c34ea5899a) (w 0x16cc6764ea782da 0xc161828c0e99db 0x112266ec3b919b9 0xbcc59e4ea9806a)) (q (w 0x1b7e1f386de9d57 0x349a756c05f0915 0x1fac36f4d278e2a 0x31de3398c768dbf) (w 0x35ba07dc77d01f5 0x1f9c5594d6f8ee2 0x2ace3ba8af48fcf 0x38c257ac6a51ca5)))) (q (q (q (w 0x1de47284e3187be 0x34763398d1c9ca3 0x3642681c7151a05 0x1d246634d918b7e) (w 0x33263ba8cc8998f 0x389a5efc77b17bd 0x1fb46584e278606 0x35c63ba8d709963)) (q (w 0x36ba5b3c29d16cd 0x1d543364daf8fbe 0xce472246698cd2 0x333e33b8cce8cdb) (w 0x35624abc5bf12ad 0x1f8c6dd4d598b7e 0x36763ef8d9c9b77 0x3916340868d14c5))) (q (q (w 0x34b2729c20115f5 0x16cc24e4eaf8422 0x80431c4eb18b4e 0x30fc5814eb38c42) (w 0x1dcc2eb813107da 0x30fe6318dc89607 0x25226e4ce390a95 0x2a3c4a58b9119ba)) (q (w 0xe4c3c889911592 0x3a940de4cdd8d16 0x22da752c7d51c73 0xb2c1cb80e31a32) (w 0xddc1368353069e 0x22f4441881516de 0xd3a75ac237064e 0x205475a826d053e))))) (q (q (q (q (w 0x3ad611b83271106 0x309416c880104d9 0x200666782370cee 0x7c68c80e31009) (w 0x2a541a9863906ee 0x21f443d8b07151e 0x19dc1008621064e 0x4c1a9487b846e)) (q (w 0x21f619388151d6a 0x10dc3ce85310e8d 0x12c43878d0d100a 0x18dc4cf801708fa) (w 0xf443e895f0c72 0x25ac43d827104da 0x35b4446880311ca 0x188411b86770cb6))) (q (q (w 0x333c10083271002 0x1e8429b87469003 0x10dc66087468a6f 0x240468088e10f3e) (w 0x14bc65d487b8962 0x1e8429b87470ff2 0x1c3c151880110f6 0x18e431b847d0962)) (q (w 0x333c6b6887d12be 0x196c138803d04da 0x14de31082370cee 0x27ac3a3c7d9143d) (w 0x8241a948018eb2 0x257e60b854690f7 0x1e624cfc52d085a 0x2c241ab4c178efe)))) (q (q (q (w 0x32ee31387669613 0x23e461b8e590c71 0x2e4448a891b12c2 0x1f52680c6210a5a) (w 0x2a4c7264d0d898a 0x130c7544a95952a 0x1f9c32186451adb 0x398c75847e78db2)) (q (w 0x305a726cb910a96 0x261431c4e598d6a 0x2b54608498586a6 0x3aa639f87450f82) (w 0x3ad61cb839906e5 0xb3c1658bb50cb1 0x14243618a98976b 0x3ae603b800e9d6f))) (q (q (w 0x188475dc4570cad 0x12142958cb29d7b 0x23ec4c78a930aba 0x327c53b4ebf9332) (w 0x1b841f587d49d83 0x31763a08c5c87d7 0x1f6c3f18da314ed 0x1dc12582849d87)) (q (w 0x3b1e56e84229d8b 0x185a764c68d1419 0xdd2765c78b0bc6 0x371c5264ecd9bfe) (w 0x290456b857d0bda 0x17b43fa8a609d9f 0x3b3c23b892b0d76 0x19bc4c78a711526)))))) (q (q (q (q (q (w 0x55c02c878b14aa 0xa1c0b68671026a 0x1dc12382ed13fe 0xd6c0078299156a) (w 0x1e2410c82170422 0xce43b187590fb6 0xd6e19a8a2f066e 0x29dc53e899d14a9)) (q (w 0x26763fa87ed0ae6 0x31742f28e8f0cb5 0x1e2423b85870ada 0x26644a3898f12c2) (w 0x1e2c4c88ac90a9e 0x3b3e2ba8a549d1f 0x16dc74780d71482 0x19c4538899d14c2))) (q (q (w 0x8b4127805700b6 0x3c03b82810512 0x49c0958ae913d6 0xd6c1af80ff0246) (w 0xd0c3ac87650672 0x17d21adc4190fb6 0x3a3e44b899d926a 0x151a768c4570ac1)) (q (w 0x372c769c49d0b5a 0xcbc1bb4ed5900e 0x2e7c2a34ed78276 0x3b6654b8ac90b7e) (w 0x43a76dc2d50df5 0x122276ec7f91072 0x3b7e2288b8509a6 0x145a770c29d041d)))) (q (q (q (w 0x1e42771c2fd05f6 0x1082772ca85188a 0x7bc7654ee795ba 0x2904774c5bd0a16) (w 0x27ac4e78d3b14f6 0x1a94394825b1b06 0x19c43ed87f70e12 0x3b9c20b82810512)) (q (w 0xf7c1f082170012 0xba41404d839326 0x360a775c3e915ba 0xcd44c98ab5066e) (w 0x85c1af83dd135a 0xfa417381e49b07 0x132c2f085990b3a 0xa046c1802f0aa6))) (q (q (w 0x1d943bd8ee7082e 0xcd44c98ab5066e 0xf741f083df135a 0x29840b6821706be) (w 0x1fc2be85710afe 0x17842a949ad8256 0xa1418e86ba8bc3 0x15c02c866f0502)) (q (w 0x1d6419c8eeb001e 0xf443bd836518d6 0x3b9e22585529b07 0x1dec3d484a10b36) (w 0x1d9a2cdc3d107c2 0x1dec352859b0f0e 0x27fc0f58dba9dd7 0x2952776ca7713d6))))) (q (q (q (q (w 0x3bc64ff8eef8bda 0x3bc453d8eed1481 0xd641ef8eeb1ddb 0x3bce2f68dba9dd7) (w 0x3bb277ac3d115b9 0x3bac31383e915ea 0x55402b8ef51c2e 0x360c1ef8571029e)) (q (w 0x26b42be857f02d2 0x16f454c46278256 0x1f8428486c303d6 0x29e44f38a671462) (w 0x28ca4f3c9fb14e6 0x17b45278a511d6e 0x1f7c0f585bd1b3a 0x18dc3a0855e93f7))) (q (q (w 0x26444c78a8f1526 0x27942f686c30f16 0x1f7c4fd89e113ba 0x27e42de8e7c93f7) (w 0x1f7c4fd89f513a2 0x294c0f58ef293f7 0x29d44f489fd147e 0x29943458a3a9463)) (q (w 0x28c44fd8a339806 0x92453149e793ce 0x2904345867f15b2 0x27ee1e88671050e) (w 0xfa44958af513c5 0x36ba4f1c3df13ba 0x1f7c77789e303d6 0x1e1c65d49e393fe)))) (q (q (q (w 0x278a3c3c3e915ea 0x1e1a4f1ca4113f6 0x52c0a489e70b36 0x1dec2a08627001e) (w 0xf7c1f083b90ae2 0x360c1ac81f9026a 0x26b42be857f02d2 0x278c53e43598256)) (q (w 0x53c4f38ef514f6 0x7e41ac8539001e 0x26b409585411b06 0xee42bf85710afa) (w 0x5a409a83df07c2 0x15c56e828086b3 0xd643368219001e 0xd661e889ad02d2))) (q (q (w 0x19b42cdce95001d 0x189e1ac89ad0256 0x1dec1b283390b35 0x3b9a2cdc9ad0256) (w 0x47c0c684a10b3a 0x4ac0b6418d8a72 0x1dec0c6478786b2 0x178622585e0831b)) (q (w 0x380a4f1c3e10fed 0x278c4f3c7330bfa 0x127c21084c9097a 0x278e6a9878a8993) (w 0x131425d89e70fed 0x178424f84c90aa6 0x6340c48ab50842 0x1dc0078539023e))))))) (q (q (q (q (q (q (w 0xfa456e878704fe 0xf7c1ac86270b36 0x1dec1ee83e107a2 0x15c42be89ad0256) (w 0x385c00741898afe 0x4ac3bd83630672 0x91c007418d8606 0x1dec09583630672)) (q (w 0x5941768c3a86b3 0x1aec70c816d0832 0xc0c1ac818d04fe 0x15fc2b8857d135a) (w 0x1d8c3ac8d111c12 0x8443bd83630672 0xa64095818906be 0xd7c1088363066e))) (q (q (w 0x6363bd812b0312 0x35da1acc3371d8d 0xd6c53d44c98b8e 0x15fc3bd812b06c6) (w 0x2b840c4818d063a 0x6265308189031a 0x5b20c6c149001d 0x1f7c53e435b9556)) (q (w 0x26ec0f789d08b37 0x7ac0f689b88bc3 0x142c51d45e18bc2 0x2b0454246278a1e) (w 0x3b723c3c5b50c1e 0x1c724d6c13b0286 0x24e24ddc2c905aa 0xa8c2fc49d1951e)))) (q (q (q (w 0x1e3a4f3c7170e3a 0xafc732496792ce 0x7840db81b905d6 0x1140a341e183c6) (w 0x2baa15fc37506e6 0x18e431b84b10d8e 0x28c6479846093f7 0x154a527c6910f25)) (q (w 0x184a3b0c74d0ec2 0x1ce2528c6150956 0x13ec5754a5389f2 0x1dc125828694cf) (w 0x1a9c3588a6294f3 0x201443b82409583 0x201443b823e9807 0x76211fc0e31a32))) (q (q (w 0x31b45364c3b8152 0x1ae635a86a70d72 0x199a65dca9f070d 0x354e312824d0d3e) (w 0x21b26bbc7f91031 0x28ba6c1c20d100a 0x142438e4e03982e 0x39f647f89869ccb)) (q (w 0x29c26f8c6211be1 0x13445a74eb78efa 0x13ec22884849d8f 0xd5431689269dcf) (w 0x245440a8987124f 0x249a2a6c54d123e 0xe4c70e49278e86 0x36e63ee8db89c3b))))) (q (q (q (q (w 0x3432775c5091929 0x1e942ee4d0d8986 0xd4a776c7d10faa 0x9c1414eef8402) (w 0x1aa43334ef3850e 0x6f277ac7630eb2 0x19a2161c2c30582 0x5641c24ef79756)) (q (w 0x360a77cc7650eae 0x3bee1a78351003a 0x287a110c2210c8d 0x3bf63e0873f06a2) (w 0x2a3c2a5834d0c75 0x1a2c3c589911592 0x398c4554eff885a 0x3b72780c45708b2))) (q (q (w 0x179c4804f0381c6 0x9145bc4f058bd6 0x2de63bf8381070a 0x2c1c2e1810b17cd) (w 0x49c1bd4be7952e 0x3c262138b4e9e0f 0x302c2a381090206 0x3c2e22c84510a5a)) (q (w 0x361a71dc7831c75 0x2b2445c4f0d8402 0x22e64cd8991102a 0x354a787c2570cdd) (w 0x13c2394f118f06 0x3c5610082749e27 0x118278bc69f0c89 0x266a78cc90111d2)))) (q (q (q (w 0x2ec671283911762 0x35a78dc159070d 0x1fec1394f1d8fbe 0x8dc5b747fb8f22) (w 0x30760fc8c1c9e3f 0x9ca790c6cb15d5 0x1212791c391046e 0x201c5184f2588ae)) (q (w 0x191472e86429e4f 0x3cae090816c9e53 0x79a796c13b0abd 0x79a02ac05900aa) (w 0x283202bc05700a6 0x17044804f2f82ce 0x3cc63ff8edd0b5e 0x154a799c1510701))) (q (q (w 0xcd41c14c5398a6 0x3cde2ad83789e6b 0x3ce615282ad0c6d 0x2eba79dc15302d9) (w 0x3aca79ec3290656 0x7fc13a4f3f885a 0x30ae22b8c2a9e83 0x2df26bbcd7700dd)) (q (w 0x22225bec45f0286 0x16b43de4f4390d2 0x5641c04f458f3a 0x1d243ac83609e8f) (w 0x13413d82589e93 0x2a4c4b08c2a84f7 0x11d602d84749857 0x3b427a5c6f315d5)))))) (q (q (q (q (q (w 0x7e41444f4d9526 0x3d460fc83569e9f 0x1ef456acad51721 0x3d56100834e9ea7) (w 0xd427abc0310449 0x35442444f598772 0x3d6e2da8da49aa3 0x122c31c805f1e9d)) (q (w 0x3d76194834e9e9f 0x3d7e21685ad1ad1 0x2fb2684cd090a2d 0x56e29c833d02b6) (w 0x14e610184350c71 0x2fb611c845f18ed 0x140c24584af0c2d 0x222411a87fe9ec3))) (q (q (w 0x1e742c587bc9ec7 0x1e7c1de87be9ecb 0x3da602c84729ecf 0x3dae38e82a30e2d) (w 0x224a7b6c4b50e2d 0xca41d3417982f2 0x3dbe2d98616874f 0x21c20bdc39f02f5)) (q (w 0x10827b8c2411026 0x14b476c4f73880e 0x39de1168e769db3 0x3a9a4afc4f912bd) (w 0x10b44a54f758246 0x3de639d86589eef 0x3caa7bdc2371dad 0x21406e4f2b80fe)))) (q (q (q (w 0x3dfe16c871c9efb 0x2df27c0c1430ffd 0x97c1a74f83847a 0x1c4224f8596de) (w 0xab438f4f87857e 0x188443e82709f13 0x10b4563487d8402 0x3e2e3b2856c958f)) (q (w 0x1ffa7c6c04f0ad9 0x136438e4f8f821a 0xf402482729f23 0x134c38e4f9388c2) (w 0x11c7814f9589ba 0x14b4772855d1f2f 0x3e663c8898f1526 0x3e6e009820304e9))) (q (q (w 0x23cc7c98e751f21 0x3b942ae8047100e 0x2a4c4cd88830a5a 0x1e444cb8983131e) (w 0x3e7626b85609f23 0x151a7cfc143100d 0x1b2438f4fa19b96 0x162c6b44fa39ab2)) (q (w 0x35a6473849d0872 0x117c13980391c6d 0x1e444cd88830472 0x10cc69e85469c6f) (w 0x239c21c8ed29a7b 0x3e962c689869da7 0x3e9e45289310b89 0x15727d4c49b0b89))))) (q (q (q (q (w 0x1e744b34fab9cea 0x11827d7c5ad1f5b 0x3ec6479849d1ebe 0x2d3a7d9c4330a8d) (w 0x28ba7dac2371dae 0x3ede1ff8a7118aa 0x3ee61c4878314e1 0x9c413a82c90485)) (q (w 0x27ac1ef8aae9f77 0x135c44a4fbd8706 0x158409a8fb69f7f 0x9c27e0c4d70be6) (w 0x1fb46644fc38092 0xa344484cc987c2 0xa2c1214fc5841e 0x3eec770820f04e6))) (q (q (w 0x3f2643c8fba9f8f 0x28ba7e5c0e91125 0xfb44f54fcd9a46 0x24144c34fcf95ce) (w 0x21c44368fc6920b 0x9c27e8c7fd100a 0x21b411b8f231dc2 0x9ca7e9c8051e4e)) (q (w 0x33c27eac2711dc2 0x1f7438f82f71a2e 0x5c23e8dca99e3 0xf3414888c89faf) (w 0x3f6640288908523 0x137443886571f75 0x9d41648aeb1026 0x22c41c54fdb84e2)))) (q (q (q (w 0x1f4c20f8753160a 0x370a1c5c7710fda 0x10b456b48b184aa 0x33242c08ca29fbb) (w 0xe1c65b88b09947 0x22c619a8d110f06 0x287c3148ca314c1 0x48c1ef8cbc9947)) (q (w 0x277a7efc9eb197b 0x3f7c50f4fe1997a 0x16946518c0b1fc7 0x2b242a586290a92) (w 0x328e29687911322 0x3f1a7f2c651130d 0x2254480886510e6 0x2c4e0918b129fcf))) (q (q (w 0x3fa64c3836f1fa9 0x22ac43288791f8d 0x16045204feb8c46 0x261c2c68fe69fdb) (w 0x3f9e7e880eb1fd6 0x22ac436858d1fd1 0x194c7e488aa9fd3 0x23bc4604fc984e2)) (q (w 0x126c2c68461130e 0x3fbe107826c91df 0x8dc6e5802104e1 0x2d3a7f8cfd708ae) (w 0x144a7f9c42f08a2 0x20147f4451385fe 0x14b42178ff3100e 0x11c09d8ff11fae)))))))) (q (q (q (q (q (q (q (w 0x1d4c5594fe9895e 0xcd41c38a6114fa 0x3eda7faca1f145e 0x4e421c8a1f08ae) (w 0x219443687f911ca 0x9cc13880211dc2 0x2b5a7fbc047026a 0x3fd41168ff708fa)) (q (w 0x3fde25785a5026a 0x3fe61f087ed0845 0x287c5308ffb94fa 0x8413a8ffd85e6) (w 0x4ec7f48fd71b96 0x12bc4cd88831fee 0x263c549855d008e 0x3fde772852d0f22))) (q (q (w 0xf7c3bc8d11145d 0x287c4f58a6b0246 0x3ffc7f48ad69fff 0x2a4c2ae899b1106) (w 0x3b942968791131e 0x15242a58ff71816 0x14b43c889911592 0x8cc5754ca39946)) (q (w 0x391c4444ff788ba 0x27ac5898a2e9c8f 0x40061ce89869627 0x325442380030289) (w 0x3fa47f348479d62 0x29fc217845108fa 0x11c2578a930a5a 0x169c25788469fcf)))) (q (q (q (w 0x149434e8494908f 0x273c5388a77010a 0x3f8a292ca6b1482 0x3fa62db85a50c52) (w 0x27ac51783350fb1 0x40163ed8422a007 0x7c436b896f10bd 0xbfc17e885f8e2e)) (q (w 0x401430a84231a76 0x134426c827505e6 0x3f5c6e58f190042 0x400c6e3813b1fe2) (w 0x220c6908fdf0ef2 0x260c4cc89471336 0x11c25785a5132e 0x1e444c78a930aba))) (q (q (w 0x16d42d38ee50a5a 0x3fa47f38a1f0b6e 0x15744cd88831dca 0x14b43c8898f1526) (w 0x2b242a4854b1946 0x25be29687911322 0x1694651c5b71fc5 0x3f9e65c8a7c9fc7)) (q (w 0x400a7f4c2550cd5 0x16dc2d28fdf0ef2 0x25bc0b3839114c2 0x400e60a83849fbf) (w 0x31a27efcfdf143d 0x2e8c10f8a77180a 0x3f9c51783e10eea 0x1f8c09a8a1f14fa))))) (q (q (q (q (w 0x35c60d87db0fbe 0x59c1c88a611fbe 0x17045a7496f92de 0x352a2e0c1090b5e) (w 0x7413a4c058026 0x1de46884d4b8026 0x34844f48a2d197a 0x134426c87169fbf)) (q (w 0x28fa802c6c11fcf 0x109c24e50078b02 0x348c1b48a24a013 0x402e17a888886d3) (w 0x5b410e81b30b0d 0xd7c7fc89f31c32 0x1dd41f083630672 0x7ec14f83568367))) (q (q (w 0x403e1518274a01b 0x18ec4a582ad0799 0x1bfc3375011951e 0x40566938274a027) (w 0x405e00f842d1fa1 0x3e644ea8eab1a95 0x115c80b85470b82 0x160402f8a1108a2)) (q (w 0x266c441813502da 0x157402389911592 0x14b43c8898f1526 0x1fb477280e301fe) (w 0x40662c08b9c9d57 0x1b5280dca150c52 0x80449c8357055a 0x407e203841ca03b)))) (q (q (q (w 0x40865138c4314c9 0x11f4811c4571f75 0x409e0688d76a04b 0xa7c155902984ea) (w 0x9cc23e9006a057 0x10641c082f3045a 0x27f651689fd080e 0x28fa816c5af0799)) (q (w 0x5b42c0805f2046 0x7ac6d0502394be 0x2f5e0718bd70212 0x22247fb88731f75) (w 0x29fc64a502f84e2 0x3f7c50e50319502 0x31f436c8a769fbf 0x1c6a819c42514d6))) (q (q (w 0x40d617b827305aa 0x1b5c194888d0fca 0x23042c685ad130e 0x372c22b8ff308f2) (w 0x14b410081fb1fae 0x260c4cd8883131e 0x12bc1c98791132e 0x201c4db8973100a)) (q (w 0x68c0cd81d8a06f 0x22341e682d305a2 0x407479c871316ee 0xca43dc8dcb1272) (w 0xd4c1ab90250e86 0x25cc4638871206e 0x201c3ff87fd100a 0x205442b88831b42)))))) (q (q (q (q (q (w 0x152c2578a8f1336 0x11c4c88ac90a92 0x1e444c78a930aba 0x40de1c98ee50a5a) (w 0x298451783ff0715 0x29ac3b887d30ebe 0xee43dc8a7d0fb6 0x4e41a983510402)) (q (w 0x169409a83930656 0x40bc461902c8717 0x1ee480682c91006 0xd5c13882750652) (w 0x40dc0ff801706a6 0x15741c58047095e 0x15242a5898f1526 0x205429689911592))) (q (q (w 0x3b943c8899b1106 0x40cc53e438b8726 0xca444490351a76 0x16342d689870dae) (w 0x115c7f984791182 0x20147eb8dcb12e6 0x8040fd88070ffe 0x169429681f903fe)) (q (w 0x3fdc7c8502d895e 0xf3417b85af04da 0x3ce43dd86d51112 0x21c48128dcb1272) (w 0x1ffc3fe8973118e 0x12bc5478883100e 0x264456485490a96 0x263c549855d008e)))) (q (q (q (w 0x1d0c1ab8ee50a5a 0x266c40a83530652 0xf327c8c3930f22 0x40bc46185af0b5a) (w 0x9d480682c91006 0xca47c8801704e2 0x220c816835306ae 0x265c4c1899b102a)) (q (w 0x2b242a4854b095e 0x2a4c2ae80471322 0x3b942968791131e 0x10e27c8c38b0726) (w 0x24c444a88e308a2 0x24c625785c5125a 0x188c47184570871 0x261c1e688c31192))) (q (q (w 0x12bc296858d0b5a 0x115c45388c09187 0x117431148c988a2 0x232421c8c9511ba) (w 0x12bc49887b5130e 0x1c5c180827291c7 0x1b5c37d8243019a 0x21e404980ab03e6)) (q (w 0x218444e896d12ee 0x22a445588271062 0x115c23e84791182 0x1bc28880d0904f) (w 0x321a418c2730e32 0x1b9453089ff0fda 0x40b653587710c96 0xbcc81689fd14bd))))) (q (q (q (q (w 0x24c0f986d71062 0x218c4b8890f0156 0x2384415881f1052 0x194c46e88e711ca) (w 0x209c47784390ca2 0x230c4c3828f0c3e 0x238c24d858d0b5a 0xee425784250a5a)) (q (w 0x23244538904903f 0x23044c3482788a2 0x2374472845d0f46 0xeec4138439192a) (w 0x7ec40f8c8d0b5e 0xd4c1a881f90402 0x3e44001832b0272 0x20d440a8883026a))) (q (q (w 0x12bc4cb89831336 0x264456485490a96 0x263c549855d008e 0xe4c772852d0f22) (w 0x1c6a1c5c96f0716 0xa3c24586fb04ce 0x171448184b50956 0x261c3d7858d0fca)) (q (w 0x14b422884571e02 0x26dc4be89330216 0x275a3d1c34b0a8a 0x401c52f47af87ce) (w 0x263c3d18ad6903f 0x265c4c1899911f6 0x20ae73183930f22 0x230e17e82f71111)))) (q (q (q (w 0x1c6c477c4b50dad 0x9b41218edb0516 0x2402482c7e51186 0xd3a487c5bf0b5a) (w 0x243c48283292002 0x115c7808fbb08fe 0x25cc3ff852d08a2 0x21c473189b712fa)) (q (w 0x2416082810d0ffa 0x2b5a17dc2fb2015 0x220c4c7882b120a 0x265c4c1899b102a) (w 0x408a415c3930f22 0x1b043dd83b90faa 0x20ac100863b1296 0x1f6c07f85a50a8a))) (q (q (w 0x2a3c4cd8883026a 0x21c41c987911322 0x41408680470ffa 0x1b6435686469057) (w 0x1b5c81a8888920b 0x261c3ce87a10fca 0x11e478084271202 0x7ec296845108fa)) (q (w 0x220c56b89fd8696 0x1ffc4cb89831336 0x26dc4b9810d020a 0x20ac2a380471cc6) (w 0x3b944c78a930aba 0xe4c3c889911592 0x7dc61d4f918a5a 0x3e448128ad6a017))))))) (q (q (q (q (q (q (w 0x1ff4438899b1106 0x151c082810d008e 0x263c549855d1056 0x1e444c88ac91dca) (w 0x151c7ee852d0726 0x15744c88ac91056 0x14b43c8898f1526 0x20ae1c583931dca)) (q (w 0xbec1648d7704e1 0x3d727c8c7ff1112 0x351c1214f5d877a 0x3eea6a3c28f073a) (w 0x136c0ec502d9aee 0x6660cf81990b82 0x285c513837f14c9 0x1e747858ad6a067))) (q (q (w 0x201c4db87e50f86 0x115c23e9016a06f 0x240c7f2871aa02f 0x125c24c84a91e4e) (w 0x40dc3ee90171b96 0x22441fc81990a8e 0xa3414582a50552 0x2344436820f1dc2)) (q (w 0x368440387ff100a 0x220c071801d1e06 0x2a5c564899b10ae 0x11c4cb89831322) (w 0x1e444c78a930aba 0x28520cccee50a5a 0x408c755c3691d56 0x4242e187fd10e2)))) (q (q (q (w 0x38c09a80ff1ffe 0x1574023899b1106 0x14b43c8898f1526 0x2b5a0ccc1991dca) (w 0x2b240cc8547202e 0x266c44180471322 0x1e444c78a930aba 0x66677280e30a5a)) (q (w 0x3f963cf83bf0f85 0x17042288eab103d 0x38c07f8f030b86 0x263c549855d008e) (w 0x207e3c88ee50a5a 0x1edc755c22d1fe9 0x4c00e8d0704e2 0x3b9409a85a5103e))) (q (q (w 0x2644547899b1106 0x2b5a3dbc1990f22 0x6643db881f9722 0x14b43c889911592) (w 0x29820ccc82b0716 0x6660cc87b782ce 0x402a415c4971f51 0xe84255848b00d6)) (q (w 0x240c1d285c5051e 0x7627d4c9330b1a 0x762811c2d105a6 0x408c13682cd0596) (w 0x30ea81bc8571106 0xfe642b903707f2 0x7dc1fc858f02f9 0xca41a58fbb00d6))))) (q (q (q (q (w 0x3c044878fa9130e 0x215c441845108ae 0x398c2968a930aba 0x2174426882f11a2) (w 0x4343fe88710ffe 0x76261dc5450216 0xbec16682cb03ee 0x3ea60668300859b)) (q (w 0x144c38b45118a22 0x71c06845118a22 0x9cc6bb80a505b6 0x194416688351106) (w 0x2ebc444817d130e 0x217442688571206 0x9ca052c0470ffe 0x7340e08513a04e))) (q (q (w 0x11c4c388930ca6 0x7dc0e280cea04f 0x76406980a8a073 0xe9432c82612072) (w 0x20bc4b090270e76 0x11c79387ff10ba 0x194c13940d3851e 0xe8406889871aee)) (q (w 0x1be406981c703a2 0xa3c0238f270e3e 0x1be417f900a81a7 0x261c32c83a50742) (w 0x224a813c28f12c2 0x224a0e0c1c70382 0x70406681d1039a 0x1cec32887170602)))) (q (q (q (w 0x34c12f8267204e 0x9b2052c0a5051e 0xfe2069cbaf1f22 0x34c15782fb03ee) (w 0x220c194834902fa 0x2174426882f11a2 0x194c13641c18ffe 0xf34481829f130e)) (q (w 0x31c06181d8839b 0x3f243298d7704da 0xe741cb839b130e 0x74681c90228187) (w 0x23ec4cd8c3b15ad 0x4346d083931332 0x2a4c2ae804701c6 0x3134296878b131e))) (q (q (w 0xb340e88272855f 0x261c2ca87a11112 0x3fcc0fd834b0126 0x11e47808427204a) (w 0x3684085852d08fa 0x21c43ff885d1046 0x38c023810d0ffa 0xd343e280a483a3)) (q (w 0x215c44181fb0696 0x2174417897d106a 0x11c79387ff113a 0xf0c0e640a581c6) (w 0x7363ff88c701a6 0x2940e0834f0186 0x12a425884b31e4e 0x7446e584970932)))))) (q (q (q (q (q (w 0x215c44182af0a8e 0x2b244cd8835102a 0x265c4c18991152e 0x4346d08e630726) (w 0x2a4c2ae80e3008e 0x3134296878b131e 0xe5c80540a58216 0x4044035858f051e)) (q (w 0x243c7dd8d310b8a 0x115c2168b911eee 0x2a3c564852d08a2 0x804463885d105e) (w 0x3c9c3dd882a8187 0x15144a48eb31296 0x24cc086810b151e 0x30c56b41c19cc6))) (q (q (w 0x398c49987fd10e2 0x42c0868da10ffe 0x2944cd888310ae 0x2a4c2ae80470726) (w 0xe2c62680e3131e 0x14b40cc878b1322 0x30e2e08546814b 0x7462968451202e)) (q (w 0x334157c7170601 0xe6e133862d059b 0x2b5a1fcc7a1130d 0x220c0718f9903a2) (w 0x11c4c88ac91336 0x1e2c4c78a930aba 0x90a0e8cc4d0a5a 0x114422b849d10f2)))) (q (q (q (w 0x16fc2d68ad70b2b 0x8b416485a51fea 0x746a582710a8e 0xe2c0e88013003e) (w 0x2b244cd8883026a 0x2a4c2ae80471322 0x3134296878b131e 0x2963db80a50332)) (q (w 0x12bc7f988c11f49 0x2b3c2a4854b0402 0x66622b852d064e 0x2dbc0e8c2610915) (w 0x30ee11788888717 0x15242a584af1b95 0x125c4158fa09f4b 0x1e8e10087a29f43))) (q (q (w 0x16347e4c39d1205 0x3c0466e8a7ca017 0x1e8c1a7900b130e 0x266c40a8545121e) (w 0x265c4c1899911f6 0xe443c8898f064e 0x1e8e22887db0a5a 0x8bc14f839d1111)) (q (w 0x9c413a834f130e 0x2e4423e89fd1182 0x115c0cc87a30a8e 0x2b244cd88151106) (w 0xc9c4cb89831322 0x14b41c88791131e 0x26dc4b988050ffe 0xf9c4f547a3900e))))) (q (q (q (q (w 0x50c3d18ad693fb 0x230c13647a38276 0x8bc13650239d6a 0x4340ff8acea04f) (w 0x394c0cc8fa4a073 0x40ee81c88050a5a 0x240c25583a10715 0x24cc2a2858d0b8a)) (q (w 0xb2c139438b8216 0x1e84737822f16de 0x151c23e8427093a 0xc9c29681fb0716) (w 0x11f413a438b88a2 0x402c1e68547053e 0x14b41c5834f073a 0x151a1c5c10b064e))) (q (q (w 0xe2c487879d2012 0x14b41938f01130e 0x9d21c5c451118e 0x349c2454995932a) (w 0x3ad437d899504c6 0xab480886d5051e 0x3ddc4a4890f1a62 0xe2c100842d1722)) (q (w 0x220c45e845108ae 0x260c4cc88fb151e 0x25f44b9852d132e 0x40e43ff88c7100e) (w 0x2644564903b0216 0x4ec0a1899b102a 0x26561c88791131e 0x349e40389331f41)))) (q (q (q (w 0x144a418c0931061 0x20c47bbc4b70956 0x201c4898adf05b2 0x1ff440d87ff1046) (w 0x261c32888309f43 0x39bc05583a11eee 0x208c40389131f42 0x1ff440d87ff105e)) (q (w 0x1442418cf27046e 0x12ac16645118126 0x261c3288511096e 0x99c73780ab0742) (w 0x25844778831176a 0x208c40389731226 0x3c9c11b889d105e 0xb363ff885d03e6))) (q (q (w 0x1c5a25bc2d70155 0xe8418089870ca2 0x2ed41338e6f019a 0x12a425884b30a26) (w 0x7cc16685471b96 0x2174193896103f6 0x3c7c25b8237113a 0x14b40858d271e4e)) (q (w 0x3e42166c7ff105e 0x9b41a7829f1d6a 0x349c7938237059a 0xb36085852d064e) (w 0x1c5c81482631f51 0x3ad41ce89870c56 0x40ac04983cd051e 0x7cc21984d909b6)))))))))) (q (q (w 0xd3c2a38f271cea 0xb3410081c10a6e 0x14b419389611592 0x2174411880711e6) (w 0x42c3ff88c7113a 0x1e7c61d8512859b 0x125c26d89870126 0x20147938e751182)) (w 0x1ffc411880711e6 0xa23 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(17,130868728892618215167950853),(18,103366240837765),(21,8154397711225463095432),(42,999908531435200647),(43,999903582089371783),(69,47189460025189667374672626098035130385),(82,3407744426338601201478374013714473),(93,927845989125062799),(94,113260906021007),(97,6896229739834103759224914049122310),(105,3300651863962442258188312994172551781987434500),(107,38690090808158915922665492),(116,10404368998033204142103),(119,129660319644891343849947155),(125,9187550532977523703905),(140,117107988676740),(141,1098981675319402643),(143,959366236768223379),(148,14295408774),(150,846776247090651269),(173,959367336615452819),(175,100616656642183),(179,15099961385),(183,85839452097665674579779604),(185,8892371100950437871782),(186,1121523316177813670),(188,562193327914918579519153949902667639914514),(189,10404369016175280226331),(196,123159597981865),(197,2109625640725028683870277619466262),(198,87421308944516),(199,549711270947250233615007760526),(204,2531984973261471289368197280818641957864678011047925399558),(217,42041865934182086655944440893349298206),(224,312045946463658063925821593593977225446005462823747590),(230,93413867880043286375140146080215428162525089025037158926483443710868192280580),(232,812120100794327292644841283621),(240,67103500272163014149587092),(272,8707908163811694452869),(287,487301631484059925331918020952225086611460),(296,4340960602211120535966548272398358),(317,1035925232752582793),(328,4575067281746162974748),(343,500946157367882053742148777410810047987728),(346,140754468380820),(351,6288235297788053273067978110517266),(353,1067474069576982676),(358,424773355275647123033712902661703293529018005317885565827266705338967009087082350989338001412),(365,130870278536229392593764366),(376,140749636362385),(381,1783457341564592145),(386,7674633757517367353480),(401,8191210148874180280465),(409,14351828127814722674706),(416,12655042948649678766160),(428,1153024870848028841),(429,87421107634308),(431,103366241058964),(436,1139510221459947574),(445,1031423832416747653),(447,140753663090869),(448,104465886920854),(452,1107989974220185750),(453,6268898577897951655516036869756345516461491010541026880997026626885432706403255074820),(461,151401686852422355768249542273490660006639922327069007199078563852),(467,126035017979635242799374362),(470,114852675792889672456642605),(473,9076897086833086128283),(475,1108016912255041711),(489,12685000861),(491,1085481870748164238),(500,12685058222),(501,9445872508950931742893),(503,139100905914525),(508,15237452007680854417458),(509,174826577117214),(511,12818235422),(564,8781695141207319584934),(570,1035941177416278183),(576,21270183488804078437557643516723036198),(590,224306412503116),(603,9961593115210722435078),(612,139103053717710),(618,13208337187768711651407),(624,124825649582289029129879566),(627,9445818463007429746864),(629,2039904),(648,765221075491297060047485168815939129238127502494260800893013393099483620491444228),(649,1814678264449886429629721034218077748269536200645098389508),(656,8892253978219175354504),(658,59849059699060278362177552),(667,487333532955966191557898434356806246760452),(668,107598235323386772274356229),(678,170161456236156128327495548679529095905300),(680,604181540181999570305777287332),(712,1531276106215890964),(714,1825632288867770111421064421892102),(715,124826092304153396034289690),(717,138547123134561),(719,1008928926440472731),(721,1139531116677685405),(736,28110661603829374198628358),(743,42540427933790804778689814218281549996),(751,1135030266232471708),(752,711654512695975969),(753,3088737),(764,37480722248671019093557292),(781,1107986125795221654),(785,213861857525859),(787,1080973868241920017),(799,5192923331761572817436508843057330),(803,1062977070777794724),(806,855787294636171401),(816,75264709141079201391853767),(817,131404995559591),(820,1071984270166769830),(822,125906229469331),(860,9187528005079620517959),(879,139104395829405),(919,9445818464107210014801),(931,134152365252660),(944,1022438075987951764),(963,316950432568012044034971926550),(977,1438562779252726198798486139014371301199634436),(983,1139514621787815964),(987,6442917929),(995,636377653827673173427274530994),(1002,1153060608667254972),(1004,134152566751389),(1011,5132066197616804108732484799856840),(1020,213856219611140),(1021,36573843218337834285187080),(1022,216055242866692),(1023,218254266122244),(1024,135806061019164),(1025,213858904293420),(1026,222652312633348),(1027,224851335888900),(1028,1080990362527146057),(1029,1032480683002335199981673553940),(1030,316950432383504056055876722708),(1031,255044061059611542803102113814),(1032,93394242494713510052200468),(1033,216057927548972),(1034,3547445),(1035,9187541525778134745284),(1038,3252489),(1039,12544240886467592364114),(1042,3285261),(1043,562167075215788823706925456290903937728562),(1044,3350797),(1045,12839492374438441771036),(1049,3350799),(1050,3547409),(1051,128452426897000134244352014),(1053,3252501),(1055,3318037),(1056,3350805),(1059,136129065544298844013302790117086602649606),(1060,3186971),(1061,3219739),(1064,3318043),(1065,3350811),(1066,3547421),(1067,3547423),(1071,275381985895238079677352570133995093645467893799026704),(1072,3318049),(1073,3350817),(1075,3219749),(1076,3252517),(1077,3285285),(1079,3350821),(1081,3252519),(1082,3285287),(1084,3350823),(1085,93091014604860055328292869),(1086,589428548463727559046509419634745323888678),(1087,105015844151461),(1088,2695465),(1089,3547433),(1090,126941269622481847775969294),(1091,14646976032994075500562),(1092,217707194990636),(1093,14757656497436332810258),(1094,222105241501740),(1095,224854020571180),(1096,14905230450026009223186),(1097,124826092160020613624643610),(1098,213861052039244),(1099,216060075294796),(1100,4132331908230449299472),(1103,3285297),(1105,3350833),(1106,220458121805900),(1107,222657145061452),(1108,218259904036963),(1109,224307217989731),(1111,109958746873937),(1112,9003051542850559189142),(1115,2140029502323630850052),(1116,113944653082425120482689044),(1118,3547447),(1119,216060880781411),(1120,222108194734179),(1121,1783487578738401321),(1122,3219773),(1124,30226798351064124178899015),(1126,3350845),(1131,3350847),(1132,1121499673590669445),(1133,3187015),(1135,3219781),(1136,3252549),(1137,37726126181547741106013351828446088737181460037636),(1138,3318085),(1140,3252551),(1142,3285319),(1143,13429788191944442880044),(1144,3318097),(1147,1040432131183132807),(1148,3481929),(1149,3514697),(1150,1878068121400131634),(1151,1801508028924248122),(1152,217709342736460),(1153,1837536825943212090),(1154,9335137994714801275044),(1155,3318111),(1156,1153060604975915181),(1159,1783494178157273166),(1160,1040435979809554582),(1163,3505286745255513260062),(1164,633901471333153050184327233708),(1166,309515538334606165947242061853),(1168,31133566489239492302766102),(1171,51177813389013529809865595747207389204),(1172,12654745688531666354198),(1173,38690090803656415806824470),(1176,20605062413339159585956242541011763204),(1180,7221300422609028972431230869250068),(1181,63143279274771644503889008554966483004),(1187,3514721),(1188,107598382910851808959569961),(1189,1032473428561865710277509947433),(1190,1026930674324283433),(1191,73752887527039391577047177),(1192,316950433158339364745715818537),(1193,93694961032856553415655455),(1195,15385147564608570695757),(1196,8560329705973257527462),(1197,1040435979809603759),(1199,517490371887182695882136518664),(1200,3383655),(1202,86321730297989),(1203,38690238463192242145689656),(1204,2941239),(1207,3407744426338527382975780057587732),(1212,8560329705973257527465),(1215,2596457951153642108186761668198448),(1216,38690090848700107722194961),(1217,3481969),(1218,2109620692288900960889202582781972),(1219,1860053722890649650),(1220,574473093641759578005508784260),(1221,38690090808141321588875284),(1222,1031423831812767891),(1225,963870386419851397),(1226,1427412406653460887227718353737082109639860247),(1230,14462679751585358790686),(1231,257522056942897136030431387656),(1232,119998505593084561550655492),(1233,1824010081726464031),(1234,125357748035653),(1235,100615448576132),(1237,936835043887792261),(1238,26296165952668867930267652),(1241,9002835366219214913669),(1242,1139511323186765957),(1245,111225898279992691584786471),(1256,8458527408431780868292013197697044),(1265,38690090808152317913235464),(1267,500916914270852575423036924143193675120716),(1277,59152937982236026147248892085931458596),(1278,16980090908),(1289,81919253839900),(1304,15053002574194771812358),(1305,1080989268317249641),(1316,9076843046387410083975),(1319,13872528070709923618872),(1320,12987084341976450572320),(1321,9445818463007429492817),(1326,8053850184),(1331,240187571441019956135555612716),(1335,855771350442295391),(1340,1044935730676441223),(1343,12618036868861838114889),(1344,12618036870511105556559),(1345,80274080735366),(1346,1540282755446382614),(1347,779213455781740692),(1348,940937193274485744606053572676),(1349,316950433158339382339848183844),(1350,69823140833611887920095368),(1351,3416421),(1352,108313439240333),(1353,3383639),(1354,124825059254940277282226198),(1355,3416445),(1356,316950432973853927203907534880),(1357,316950433490412303613394911264),(1358,131401304367238),(1359,1071984270166614182),(1360,1540282755446104086),(1361,11437260579666835972118),(1362,93694961032856553415680031),(1363,12544348973408069525524),(1364,12147925126),(1365,10671546500),(1366,12617964806318856790047),(1367,135802303979668),(1368,8744567407048492089396),(1369,1139548159779504309),(1370,12819202207),(1371,13208364209916567396422),(1372,2810197),(1373,17249017952),(1374,8191070527389523140750),(1375,27203708975703517581926405),(1376,1121524411662123108),(1377,17247993976),(1378,36572293687334791633207316),(1379,107598235323379625314820132),(1380,3416405),(1381,2892117),(1382,15200554017583746646048),(1383,11363739315200122454036),(1384,1270082716897075218),(1385,10404369007379187195922),(1386,14056873898312282554441),(1387,786504),(1388,837769048171552933),(1389,41211057936378048911392574108870181030),(1390,12483698857),(1391,11437233557518980341775),(1392,140753663131817),(1393,76473782561661419192287373),(1394,33618462934173007156589112520428388938270955143200),(1395,9445872508951536042172),(1396,9999908916),(1397,3320765255823988736044),(1398,732891939054749636707565772838),(1399,1098995419684708499),(1400,1153054008510218409),(1401,846776247359185044),(1402,1085494515534733448),(1403,1153060609606779061),(1404,131956697145449),(1405,4722911448664683872276),(1406,855784545856962695),(1407,1040442026653720711),(1408,13134550210372348305444),(1409,1153060607123431581),(1410,77380587606836832189685934),(1411,3416373),(1412,12580949705037439074324),(1413,210474592166826171374978236436),(1414,12581165904211053658180),(1415,257522057164249056065618214932),(1416,100617327526020),(1417,139100368060444),(1418,855784546259771542),(1419,140749770719389),(1420,9003002016999425859732),(1421,3514709),(1422,1085495064887853192),(1423,1153060607592603709),(1424,3449209),(1425,3088725),(1426,116010759012502),(1427,126033652947595385855451156),(1428,8560320698775009566884),(1429,187475323461736),(1430,1044934630963486856),(1431,140753663148201),(1432,14429642884),(1433,968374537145335958),(1434,100615448477828),(1435,12282159236),(1436,1085478022457639048),(1437,10134519862),(1438,140754468339869),(1439,38690238458679296669671484),(1440,12617900199),(1441,86321663099012),(1442,10537312390),(1443,67707742001203571594543246),(1444,9335097462319832473764),(1445,11363568181163262910484),(1446,3449161),(1447,3320765255821304053764),(1448,9003042535651304448173),(1449,623995533130310267332200071364),(1450,76171182140357687318487176),(1451,10067542025),(1452,139100905971886),(1453,13023977845518911635516),(1454,316950433490362761267774980128),(1455,77681158607051135160295560),(1456,623994323909329235074650570885),(1457,11363464596172743024676),(1458,178676679950412),(1459,940942028977764200924332826669),(1460,1121496924677243028),(1461,2793801),(1462,12581147876616525365316),(1463,11437260579666835972134),(1464,6896623451315922887678104405975122),(1465,3514711),(1466,1540298698834763846),(1467,732894659137843769623208861734),(1468,9187334333253415149718),(1469,12544222866021097578525),(1470,886468435123296013547863326727),(1471,140753663090845),(1472,316941969976553742040918384669),(1473,8855464076159572877366),(1474,1540282755446382662),(1475,2596457943597154687253586328682518),(1476,2596457946921958945609750457950268),(1477,215426352397754669868924583958),(1478,140749300818077),(1479,2039892),(1480,12544240884268099321929),(1481,1153058410315186357),(1482,332154142371945100605238879926024466505748),(1483,9445818464106941120593),(1484,8191210155471250104470),(1485,8855464086055177527368),(1486,8412616116498780954676),(1487,114852675792889671047553093),(1488,8855464076159304409142),(1489,1098981675453816996),(1490,129359785628265222553509980),(1491,14020102025497214083132),(1492,126035239624311246548402236),(1493,1040433780048076967),(1494,99136086609449551411879944),(1495,31131979875570177766735876),(1496,299612925304862034143996067876),(1497,99136086640987943144570948),(1498,7261870192367526539034915118637094),(1499,316950433490340239421481648148),(1500,940937193274485744606053572628),(1501,7708197101385844351988185782845500),(1502,1080989261941514281),(1503,1026918033095172228),(1504,99136086627470547662479430),(1505,126033652947593186630729748),(1506,15827774833589406449732),(1507,125357748330601),(1508,1098977826827509908),(1509,38690238296523319187750941),(1510,1481731012152557588),(1511,900799097895395409),(1512,8117414155483744444549),(1513,1121500773102272671),(1514,12544222866021097775172),(1515,58488628203154346335896195871499526150),(1516,6715317457704702353462),(1517,11437233557519181594646),(1518,8560320698775009263749),(1519,66498779337639292866560134),(1520,732891031327367257607480066056),(1521,8117414156583860076691),(1522,14020102025497213894707),(1523,1032480683002303674784281960477),(1524,8892267487367984693388),(1525,75566940623001156706558099),(1526,108203325431501441642864647),(1527,1139547611433173224),(1528,11342520392),(1529,1843320),(1530,13208332683068834390054),(1531,8117553784115361456276),(1532,17249017968),(1533,13134568226422339821604),(1534,12101681162682389569606),(1535,9731907624),(1536,114852675792889672457035868),(1537,30829305680793252013326340),(1538,89464347826474012186419205),(1539,13208364209916567248966),(1540,140750240522385),(1541,12544348967910376710164),(1542,8412616117600708796470),(1543,7674638264415529607304),(1544,12544348966810663755796),(1545,131951059410985),(1546,12819292332),(1547,1153058410180968631),(1548,881516070503235676836121051156),(1549,3468402264857574031380),(1550,9003074083391569174565),(1551,9003038032051945513128),(1552,1107994922022486151),(1553,99515734925349),(1554,13208337187768912715823),(1555,131957435981998),(1556,8117414164280978415764),(1557,124825428261900238379884582),(1558,31133234447846165530722324),(1559,140753663131807),(1560,16712114228),(1561,74357424264358147099336872),(1562,100067638190121),(1563,3481957),(1564,103366241058973),(1566,140750240473255),(1567,1035937876733272169),(1568,140750106124433),(1569,16980517047),(1570,3088727),(1571,1697908742404227094),(1572,1080990362527146085),(1573,38690090808160015434268694),(1574,38690090808160015434293270),(1575,105015642800300),(1576,9076694401208206639236),(1577,59155595265130047685563758155202838564),(1578,1040435979809628310),(1579,8117414171977157157012),(1580,316950433453500795569303691284),(1581,999899734335545494),(1582,38690090808162764548907028),(1583,100063678767145),(1584,124807187701924),(1585,1035937873579024425),(1586,140749770711190),(1587,99136086640974748669059080),(1588,9445872513900143747260),(1589,124806717800596),(1590,8855401035659521876039),(1591,1135037413527888044),(1592,73752924623199418436657316),(1593,99135754491495030840434705),(1594,132503836205233),(1595,13208413748962578186278),(1596,9002871398865464369329),(1597,1080989263015518249),(1598,77380587570812985120686244),(1599,9298239956233342033961),(1600,792725353370058887),(1601,8855337954475728314409),(1602,8855464055267173736489),(1603,140749300924575),(1604,1121500773102297223),(1605,16980091054),(1606,12544348966810663952413),(1607,1135011022027219100),(1608,100616455315606),(1609,139101040255119),(1610,30226466255621554296102916),(1611,1080973869852729385),(1612,140753663074477),(1613,9261364533069014925476),(1614,8412616116501197168692),(1615,138547123134577),(1616,77380587606836832189661356),(1617,68916889042084365114974260),(1618,125355601207437),(1619,1121500773102297238),(1620,1153058409375260853),(1621,64986515114354796263473287),(1622,140750106321041),(1623,140749770719407),(1624,139103321907345),(1625,9003002017000365129797),(1626,860283745827127432),(1627,1098981675319574661),(1628,1153060608130064552),(1629,74357719601440899416244374),(1630,1026941673467609245),(1631,1032480683002407281767987511332),(1632,3136320334185749331972),(1633,99136086640987943144554504),(1634,1032498818955718821412696924228),(1635,77380587620352029118341288),(1636,9335079445721897148584),(1637,12483698833),(1638,1837530776884428881),(1639,13208364209366676987945),(1640,106390194929469984516341791),(1641,12544276913065118244884),(1642,11437260579666835718163),(1643,118209782390943),(1644,1531277205727518788),(1645,402943173672859391873706630938115130556422),(1646,42540427614359049825862208332602187817),(1647,106390194929469434357874719),(1648,5192923331761572848961158693486764),(1649,124826092371712337643085874),(1650,89466598694077210393182249),(1651,7674638254518985359493),(1652,93693817303195486557224967),(1653,103366375375007),(1654,106390195001530326931054624),(1655,2250764014361342476316),(1656,4237642504136567903818450638431290779408605212),(1657,9298276037813631156400),(1658,1032479775865302696979031826468),(1659,283758665448914974),(1660,283760314716356638),(1661,125357748953229),(1662,14020102025497213894715),(1663,14020102025497213886493),(1664,2109625644956638050465994297081897),(1665,4575283472122811891761),(1666,1153024870512427038),(1667,107598382910851807147368453),(1668,33853465129440271045066768),(1669,33853243727977340482420752),(1670,1153060606586691772),(1671,25390246441303524251942918),(1672,1098981675453816980),(1673,11437233557518913232918),(1674,93693817303195487094300710),(1675,14020102025497213804589),(1676,13208337187768711176199),(1677,9335151479123860553876),(1678,4464598511229094789156),(1679,108202698242201286787850313),(1680,103915996545052),(1681,139100503318676),(1682,11953868506667541897220),(1683,3791295480421495988646941484540379647260540932),(1684,1432212305697161246),(1685,13134568226422474448964),(1686,139100503318692),(1687,1157525168114761782),(1688,13134550210374026240036),(1689,9445872497403442266260),(1690,200664764760108),(1691,307042983687456031321362907180),(1692,17249050736),(1693,17247993968),(1694,881516070503235683983752314957),(1695,59155838735760517916455815964602900548),(1696,107599010100150315084259364),(1697,73753035317174659844440212),(1698,1022576255403432186992226877477),(1699,68627358560908428695481114467305316358),(1700,86440004095051986280595478),(1701,89464347826477860678443013),(1702,968378385771700374),(1703,113945095673674101466365960),(1704,13909313449923613081608),(1705,9076870067985376010409),(1706,11879186448),(1707,316949224121852820115484622904),(1708,114860497225889371577262157),(1709,33853944789827131569438764),(1710,14020102025497214148668),(1711,74357830281905344559374511),(1712,1153024870982221999),(1713,1153024870982221983),(1714,89466672332408328242364424),(1715,8376937252090876889603288491859989),(1716,8276064947743246346145998492467204),(1717,126035128849273411609174061),(1718,995412079304810661),(1719,9445872508951535780027),(1720,77380587633869974691815598),(1721,61151911484967872861376903478065365038),(1722,911162559152462532826010091568),(1723,2656412220204165152772),(1724,16174760113),(1725,8458212977707206256561971006185540),(1726,14020102025498287898715),(1727,609136625549358428175966994566),(1728,76473782561661418051313829),(1729,30224768984008543076139012),(1730,131957436063918),(1731,37783101282034714451451940),(1732,7140220307840622786017830919241760),(1733,107599010100150317097787465),(1734,277331515718200808123054522372),(1735,1607835650211070020),(1736,15385161086952324898893),(1737,1765472634030112814),(1738,106390194929463386641268767),(1739,1107986125593895081),(1740,231455788572776),(1741,194072393228392),(1742,37783396443450693290524704),(1743,13909421545661928276000),(1744,1992383480595044417540),(1745,9445872513900143747292),(1746,448172984459766337160885215305),(1747,63140865368410444705342629295335899156),(1748,99135754586077220420763656),(1749,15385071003414905258020),(1750,316941969976585269989035212822),(1751,37783396443450693290033181),(1752,13909421545661928177696),(1753,38690090808161665171456032),(1754,8855464068462723014696),(1755,316950432568012046783616614432),(1756,1693422187489140809),(1757,4464621025928227135520),(1758,14610226678178284904519),(1759,911162558709718157058575302673),(1760,13208377720165357969481),(1761,99515802632324),(1762,316949223900460361084903358493),(1763,12617996332616766644255),(1764,8458606640825314068308624958464037),(1765,30225949719762040749342724),(1766,73752887527039391577047172),(1767,9113515823514512384134),(1768,15385021453372368527389),(1769,76473782561666368001245357),(1770,959370086871089300),(1771,73753367372096930460377261),(1772,8855193826645483528232),(1773,1153058410180968679),(1774,1153058410181042407),(1775,255046176938135870873455444041),(1776,9003074085041173471396),(1777,1139547611433148645),(1778,1121526065091354820),(1779,1121523316177797229),(1780,9187519006128649724039),(1781,9445818464107209556049),(1782,1121527164602982497),(1783,1153058410180960485),(1784,257522661737839327822798422036),(1785,104466222629009),(1786,9445872510600199241902),(1787,267426484283635822124312592404),(1788,12544240884268099248148),(1789,188574835089464),(1790,1153024870847832212),(1791,3088695),(1792,12580949705037439189012),(1793,1153058410180968502),(1794,316941969902775772943858507798),(1795,316941969902775772945469136925),(1796,1031427680908943508),(1797,93090424327065744601137181),(1798,1067452079008948356),(1799,1153060609002381469),(1800,9335178530960543547549),(1801,92918800089233),(1802,1121499673456427156),(1803,1044931881915957383),(1804,103365905580191),(1805,1085495064887869575),(1806,1693419985244168233),(1807,11363464596172743024660),(1808,9445818463007429755049),(1809,118209647952019),(1810,1693419987123232809),(1811,1153049059701104804),(1812,9003056070092773687460),(1813,140750106206353),(1814,2597141),(1815,77380144848956864486310063),(1816,120958427046042),(1817,8560329674634894049415),(1818,38690090808158915788423236),(1819,21270102361643357039912690045493256199),(1820,72544293960510362747117716),(1821,1040432131183288470),(1822,117110136520868),(1823,139102516601013),(1824,9335178535360133562461),(1825,1031424932129833108),(1826,1035953266741813289),(1827,30829748465705265861550086),(1828,810740302977540228),(1829,1031424932129874068),(1830,56494238584414953737772551930726752262),(1831,131957436039345),(1832,1031427681311695017),(1833,38690090794627773793378324),(1834,1040435979809603750),(1835,589329584920792349826102902918),(1836,9445854496203099005097),(1837,1837528577726980174),(1838,887308094182588581),(1839,7261830578286269596025549368918022),(1840,1040457421293019305),(1841,1842018980395655174),(1842,911162558709727164257830248496),(1843,114852675792889671047356461),(1844,106390194929471082820001809),(1845,74961665921338909268279441),(1846,51177164312283063574910517564628197382),(1847,3456751633175545934907302571680848547242196996),(1848,1032480683002335197782448947245),(1849,113944468601473584639393799),(1850,12027736547755672788998),(1851,108205022536460922799185993),(1852,107598235323386772274618404),(1853,933445479859576859776057573412),(1854,1022659369606919502511124987954),(1855,9335097462319832539309),(1856,15089760920264280948740),(1857,1256566424953634897),(1858,12987503193784427724880),(1859,8560104498502420471974),(1860,1067469673342738564),(1861,5111771407403501709985380635541640),(1862,125906632220841),(1863,3542202753600092471326),(1864,1076477972109123718),(1865,4990047236500344315685013342699654),(1866,92918800089223),(1867,1157563659344150641),(1868,40878466961410820634091620507504132230),(1869,13872514559911041368105),(1870,1693422187489009720),(1871,1693419987324559413),(1872,1107989974488637606),(1873,140754468454557),(1874,633901773527669423098173825172),(1875,74961665921338910543364244),(1876,316950432383504056055540981780),(1877,66496454660525851450703911),(1878,12101681162682389569604),(1879,1139511323186798761),(1880,1837521980522930254),(1881,107598235332395619655786537),(1882,11437256077716543168550),(1883,16712130662),(1884,92918531563652),(1885,108202919607636519910301769),(1886,108202919607636520111628361),(1887,513186355233304162831088211282757472034886),(1888,138554572284025),(1889,76473782494107419680907361),(1890,1044935730206638215),(1891,27203819656181702929203204),(1892,92367097765989),(1893,38690090808161665037238304),(1894,13909124285543915864086),(1895,1646678),(1896,12618036865013211799574),(1897,67797524113811187189189567180006031364),(1898,462804790228361884578406481622531705978884),(1899,11437373169657520111635),(1900,126035239624324990578106445),(1901,1648378493358686247),(1902,1918587496001439842308),(1903,846850122625723134857041223688),(1904,10773348927599706152964),(1905,831924723608170158329017245737),(1906,36573843389496063554945046),(1907,99135754568063921825587268),(1908,316950433453500801066056523793),(1909,2292159902540267738383500297412612),(1910,5192923329947888899567644306800796),(1911,93091014604860055328464916),(1912,117658348167263),(1913,1044931881915957381),(1914,8781690621112601616550),(1915,71939646596761015184359593),(1916,118211661512887),(1917,51177306227249357905139280328783970310),(1918,7708078274858219367491010839379988),(1919,2596448043401644631040704001843253),(1920,247617931981227831982626873365),(1921,1918587497101152796676),(1922,1783478785128718412),(1923,125906229543045),(1924,222854899623056136557652131844),(1925,6896328778060003946140430680776733),(1926,309519165702428380786294431785),(1927,4990062091780815668180820811907206),(1928,1071983720276615337),(1929,963883583378350217),(1930,732891939054749636707565772808),(1931,73753182900152593737392292),(1932,30830929165428868883472390),(1933,1108003718115508390),(1934,309521583664748078336131637268),(1935,93695551328666912121331753),(1936,309519165997544756920166334510),(1937,732897077100375133605813624840),(1938,99135754595085519656919108),(1939,30830486416546749686530052),(1940,604186074354943536044875022504),(1941,92919269867653),(1942,12617996332616565317651),(1943,15100870713),(1944,230282539858673816226593030148),(1945,104465886920863),(1946,1107989974220185766),(1947,767551539555204876367980584998),(1948,13134550210374361653293),(1949,118208171507848),(1950,31131795439656287464644612),(1951,881444743842984925567394422825),(1952,732891937394529156525574914053),(1953,161082346160172),(1954,14020102025498287890517),(1955,118210252169382),(1956,135802303979684),(1957,279808000370424894123485380652),(1958,15237474523479968129046),(1959,484616593549198387544603745687694238883908),(1960,11363937476332707291156),(1961,2596457951153457609214229641576521),(1962,93091014622876103306788905),(1963,810742502202318997),(1964,11364045560524539576340),(1965,448172984459766337161220759625),(1966,11363757331797856657444),(1967,12544348975607361216585),(1968,7140220307840622786016731407319048),(1969,143617668984422448746939432964),(1970,14020102025498287923291),(1971,14020102025498287628341),(1972,963883583378350231),(1973,111225898279995991730552877),(1974,911162558709727164257561870413),(1975,106390194929466135487815712),(1976,30829748429675369062522886),(1977,140749770719391),(1978,614085967227608361769584795798),(1980,13208422760010325221414),(1981,93695551441256902805495827),(1982,936859235224002702),(1983,911162558709700129463644586031),(1984,14647106637931078631428),(1985,108211478896886720403791879),(1986,51513831972346115614477536239760580649),(1987,51509329277412895980907786528712867844),(1988,911162558709700129463510368301),(1989,9076798001593164652694),(1990,74357129229057799958372487),(1991,14647097629632178044934),(1992,3300651858811399815833437085958517461230862340),(1993,54172044679000361373051270024059551785),(1994,111225898279992692591681584),(1995,2619671861042086060036),(1996,20106683039604657009821004865397235716),(1997,732891939054749633958316777477),(1998,12618000836216192884758),(1999,15089828495700107870212),(2001,63145794568355564730128085382374989872),(2002,6896266878942124277306173086023684),(2003,37480242601799905253621788),(2004,413828554199545819537453589313121079623688),(2005,6937391252185562132846348513902598),(2006,38690238458672699532607544),(2007,38690238458672149374140472),(2008,67797524113811792242408695652181139462),(2009,12544240884268099321933),(2010,421967250618041714958791783870669967638532),(2011,815234002771689502),(2012,855784546662269030),(2013,49187399129987718734583325122975825926),(2014,57430728755275263724650524),(2015,1751952487889862727),(2016,846805694528101350836764532790),(2017,732891937947944985687117332487),(2018,8194816467083355486296141260275716),(2019,27041058897632974585024688894688022616954728660996),(2020,1837536825943212093),(2021,562193327914918579519153949902667639914519),(2022,139100368830518),(2023,77380587593330983257415708),(2024,3300651863796856661231736431928013291381637124),(2025,1814565272835524118484729905794363322885933106432705609732),(2026,49187358565167906968323662714765377540),(2027,30225949715258441121996806),(2028,17531416866987303042596868),(2029,17979433922698830861566478771212719440588929394773720593137670),(2030,55531780350021),(2031,623988276918683072838372851740),(2032,68917036850270319936274460),(2033,8412471955681509548084),(2034,14020088505352482938909),(2035,111225898279994892218916935),(2036,74357498236005667501957255),(2037,3300651863796856767695184347217052782416674820),(2038,1843272),(2039,402942841365855493884507476487856114155524),(2040,27038940069584979865303311522568955187428822499334),(2041,1825632291587963895034968969199622),(2042,66497045073445196449366068),(2043,2089311044680134223620899460161575),(2044,139103321890992),(2045,123707206271100),(2046,68176163799089),(2047,54979205693468),(2048,15237452002731642806322),(2049,1107986125593870486),(2050,111229919737759704090796103),(2051,138553565610056),(2053,1837536825943236669),(2054,93089354384380423227908116),(2055,732893450322704615037775151112),(2057,74357830277398994273820838),(2058,60485877708498429920215106139610972168),(2059,221502996871613774200054076925481056448246286093795334),(2060,8412728706489465217076),(2061,6641282782880065953844),(2062,4059220239400861961971591082811895098812735508),(2063,140750106321055),(2064,1139536057567313974),(2065,539058782791476240180155407115189854978084),(2066,3300910478727759944180449990833265700547887110),(2067,732891937394538163725232578596),(2068,1814678264449886429629721034218077143806626393330511036420),(2070,27041058641740301744898790703312268470422381576196),(2071,1814552550646313900074974005904629177447382508899510845446),(2072,465523393786770697955626072385921565106180),(2073,9445759848033693384756),(2074,61150491679155904760929236365452058632),(2075,71946574875207005475947354448065716250),(2076,93091752605228492617228293),(2077,309074350567725694410607908932980839195718325555576838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151c328c4b10f89 0x20c63ff890f1daa 0x2dbc489c2cb1111 0x14444c3825f0f3e) (w 0xd34418845d1182 0x1ffc296832703f6 0x144261dc10b100a 0xef41e18f9101a6)) (q (w 0xc9c0f98c3b069e 0x42c3ff885d0a5a 0x136c7c890288a23 0x39d404983bd03e6) (w 0x36441a78e711e4e 0x144410081c10a6e 0x40ec0858995059a 0x1e8c479882310ba))) (q (q (w 0xc9c81c88070ffe 0x22f40a181410276 0x266c41a88151106 0x25844c88a971592) (w 0x1e444cb8983131e 0x1c6c3f241c18722 0x17042a38479059b 0x3b8414582a90df6)) (q (w 0x2644564852d041e 0xe443c889971306 0x21b440389b712fa 0x50c09d880508a2) (w 0x11f4061451188ae 0x1e8424e40c384ea 0x151c1968427130e 0x1f9417b85c11112)))) (q (q (q (w 0x230440389b70ffe 0x14440618457100a 0x7044b78f9908a2 0x26445648a930aba) (w 0x4ec0a1899b1106 0xe447728791131e 0x1f923d1c52d014a 0x144406187a305fa)) (q (w 0x2644564899b1106 0x26dc0e0896f1f32 0x3b9409d8143100e 0x263c549855d08a2) (w 0x14b405283910f22 0x261c3ce8f0a8a23 0x151c23e8fd506de 0x220c46085110b86))) (q (q (w 0x3e644c88ac91336 0x201443681c112de 0x115c77281430276 0x1e444c78a930aba) (w 0x144629680a50722 0x14443d1c5c11721 0x2b240a1813b08a2 0x7044b78f991322)) (q (w 0x1e444c78a930aba 0x2941c88ee50a5a 0x136436b82cc8a23 0x8dc7938e75092e) (w 0x25cc479820f04da 0x20144368807136e 0x3f4a166c1430276 0x266c441813516ae))))) (q (q (q (q (w 0x1e444c78a930aba 0x50c09d80ff0a5a 0x1c6a4cac3911dca 0x1f944ca84d109b2) (w 0x50c40389b70552 0x2a4c2ae82cd0276 0x220c4cb89830a5a 0x3b943c8898f1336)) (q (w 0x240c4c34c3b8722 0xdbc79388c10936 0xa3461d826d046e 0x260c4cd8883059a) (w 0x263c549855d132e 0x2014403852d0f22 0xe4477281430276 0x15740e0896f1ffa))) (q (q (w 0x14b43c8898f1526 0x144405283911dca 0x1f0c37c8f78859b 0x9b410782a50516) (w 0x3f9411b8d7705f6 0x125c2588f271fa6 0x1f742e185471b96 0x2b244cd8883059a)) (q (w 0x3e644b08991152e 0x2a4c2ae81c112de 0x1ffc2968791131e 0x2014436880712fa) (w 0xe4477281430276 0xfe2166c511014a 0x1f943798889065a 0x2ec469e81fd093a)))) (q (q (q (w 0x3c9c11b8ccf0c42 0x201c4db87ff12c2 0xdbc16d888887f3 0x287a1b6c32d06da) (w 0x1e6c53090071566 0x18b42a389870b4a 0x14b46bb82750c66 0x2b244cd8883131e)) (q (w 0x342316c7911322 0x5b2559c1a7033e 0x7044b780ff026a 0x3b944c78a930aba) (w 0x14b405283910f22 0x151c319827500be 0x1b1c1b6862d1566 0x136426d87e50e36))) (q (q (w 0x20d444183f909a2 0x26445478ac91336 0x25bc7cc89971306 0x263c549855d0382) (w 0x26dc3ff852d0f22 0x3b9409d8143100e 0xb3428880a50722 0x3c9c37c8cce86db)) (q (w 0x261a1fcc80712fa 0x2ace1b9862d8742 0x30ee196825f0c5e 0x1e2480381b32035) (w 0x50409a85550a82 0x15740e0896f01fe 0x14b43c8898f1526 0x34f605283911dca)))))) (q (q (q (q (q (w 0x6ce50a81b314bd 0x7044b780ff1a7a 0x1e444c78a930aba 0x3b9409a81410a5a) (w 0x15042aa80a50722 0x34cc50f4d3d8f12 0x151c31d85a503f2 0x1c4c0d990071a7a)) (q (w 0x1e241b682f30fca 0x50409a85550a82 0x3fc4c88a8f1592 0x2a4c2ae81c112de) (w 0x26dc2968791131e 0x3b9409d8143100e 0x14443ed80a50722 0x3f94444436d859a))) (q (q (w 0x9cc0fe8633045e 0x4d4389cb5704ea 0x3fc54b899b1106 0x3b940a1813b0ffe) (w 0x2b247cc85c30a8e 0x14b41c887911322 0x3c9c61283f88fcb 0xc0456981ac87f3)) (q (w 0x338a4dbc1f50122 0xbec1968fe50f3e 0x126c21183b9136e 0x1f941798d6b07f2) (w 0x1f742e189570a8e 0x1f6c28882cd06da 0x2b244cd88550282 0x3e644b08991152e)))) (q (q (q (w 0x2a4c2ae81c112de 0x208c2968791131e 0x1ffc44e885d109a 0xe4477281430276) (w 0x2b440d642cd814a 0x33c1b7898703ea 0x151c23e84791faa 0xa9c14580ab0b82)) (q (w 0x20bc061820f054a 0x21b43ff885d109a 0x7d40d640ab900a 0x222417d829f0542) (w 0xdbc4c38ad10f42 0x109c7f98fd5045e 0x2ac2e0854708fa 0x50422884571182))) (q (q (w 0x266c41a88551106 0x25bc7cc89911592 0x263c549855d0382 0x2174426852d0f22) (w 0x4ec402886d0ffe 0x2941c88ee50286 0x372c24b89948157 0xe4477281430276)) (q (w 0x261c14689028187 0x40a4460836f041e 0x134426d845d0a26 0x69c2d7819f0b82) (w 0x20d444180c30a8e 0x15744c88ac91336 0x14b43c8898f1526 0x201443688071f32))))) (q (q (q (q (w 0xe4477281430276 0xdcc1cf81ac8187 0x31c17d832d1d6a 0x3c9c7e982371aee) (w 0x15146e584970966 0x287a0d3c7ff0722 0x30c17981b31ff6 0x15542a087890156)) (q (w 0x25bc07f8141026a 0x263c549855d0382 0xe44772852d0f22 0x1e746b340ab814a) (w 0x30e2e1852d1f5e 0x20c411b83c71fdd 0x372c0d384971f26 0x170c2a380c31e16))) (q (q (w 0x215444188bd0156 0x264454b8ac91336 0x15740e0896f1f32 0x14b43c8898f1526) (w 0x2014436880711e6 0xe4477281430276 0x1e8a055c2cd014a 0x2ac56b852d08a2)) (q (w 0x15740e0896f1f32 0x2b24296898f1526 0x4ec0a187911322 0x2ae05283911dca) (w 0x1c3c4448c3b1a39 0xfe46678c2505fa 0x1ffc4b083911e4e 0x7d639f87bc8367)))) (q (q (q (w 0x266c4418ffd1a95 0x15740e0896f0156 0x1e44772898f1526 0xa8629680a50722) (w 0x24343cf8ee3111d 0x22a424e8897130e 0x12ac150890f0b5a 0x266447d84510916)) (q (w 0x2b2400f85471a96 0xdbc11b822f1322 0x266c441801304e2 0x7044b780ab003a) (w 0x263c7728a930aba 0x14b405283910f22 0xf3c44942a195ae 0x340c4b9858f119a))) (q (q (w 0x1c5415186d51a6e 0x2bac4298fca854f 0xa9c7af8fb10f76 0x14b42a384510916) (w 0x34c439d8ad70546 0xdbc15085391a0e 0x151c1178371046e 0x746a5810904e2)) (q (w 0x25bc0558013003e 0x2a4c47d855d0382 0x50c4418ac9151e 0x26444c789990282) (w 0xe443c88ee51336 0xd42052c52d014a 0x3fcc19588272002 0x152c055c52d1192))))))) (q (q (q (q (q (q (w 0x169c2d98eb11cc6 0x161a0e0c4510a5a 0x15542ff82a188ee 0x3d02151c5410f12) (w 0x2302153cdcb1fae 0xf341ce89872062 0x239c47281fb119a 0xcac21c835106a6)) (q (w 0x40ba166ca930006 0xd4c13883290592 0xa9c0ff9039201a 0x15141668dcb1fae) (w 0x2dec4cd88151106 0x157402389911592 0x14b43c8898f1526 0x169c15183931dca))) (q (q (w 0x40dc12142a78b66 0xca41a5817d04da 0xe840ec417d9106 0x5f44c38903074a) (w 0xa3c73e417d90ae 0x9cc13a82430696 0x36840be81ed1aee 0x1ffc42680071106)) (q (w 0x5f607187fd10e2 0x185453e8ec314d5 0x24c13080cf03e2 0xe84146834f16de) (w 0x261c3cd89032016 0x23040be83270282 0xe4c54084d109b6 0x169441a8815117a)))) (q (q (q (w 0x1ffc42e8823100a 0x2a4c2ae804701c6 0xd2c17d902c82fb 0x1ff443887ff0652) (w 0x18340f682ae859b 0xa3414781d911de 0x261c48183a50742 0x22744b98da1059a)) (q (w 0x38c40288c10ffe 0x402c1d08f8483b3 0x76419389871206 0x136426d817d1182) (w 0x20147588a8109a2 0x152c071810d1cc6 0x22f42d385b3054e 0x266c40a88571106))) (q (q (w 0x265c4c18999128e 0x11c4c88ac916f6 0x1e444c78a930aba 0xa8c1c98ee50a5a) (w 0x31a41f389d882fb 0x39ac4e641d9920a 0x4d42ff85550f12 0x7660ec8a76854f)) (q (w 0x261c3cd82a72042 0x9d432981f90696 0x36840f68d7704e6 0x266c441898f0a82) (w 0x1e444c88ac916f6 0x3fc023852d0726 0x1f8c3ed810d01c6 0x29044828a76854f))))) (q (q (q (q (w 0xabe0fc8a7d14d6 0x220c153823704da 0x125c79384251336 0x12a4308860f0fc6) (w 0x1574023810d1b96 0x38c151898f1526 0x2b242a38ee50a92 0x26644a3852d1322)) (q (w 0x2940be83930f22 0x27ac58b8a2e854f 0x1e444c88ac916f6 0xbcc3ed852d0726) (w 0x31c1578270859b 0xb340a0823703e2 0x183c30887e3054e 0x217424b84a91e4e))) (q (q (w 0x43421287ff1b96 0x5f42a4854701c6 0x26644a3899b1106 0x11c4c88ac916f6) (w 0x1e444c78a930aba 0xa8c1c98ee50a5a 0x12a4769417d814a 0x183c0868e6309a2)) (q (w 0x16d43ef85490a8e 0x157402382a302fa 0x26645648a93128e 0x1e447728991131e) (w 0x5f6052852d0726 0x3f7c153cb13143d 0x287c6908422855f 0x7413a82f31a76)))) (q (q (q (w 0x4c3c8899b1106 0x217c30a42cd9f32 0x330c78c84d109b2 0xb343f182fd05fe) (w 0x15741578141046e 0x251c4c1827504e2 0x744418a9311f6 0x26644cb80010026)) (q (w 0x3b947cc899b131e 0x169c07f852d0f22 0x5f44b785450b66 0x2942db85b50b4a) (w 0xb341c882ae859b 0x2942d285b50b6e 0xabe0be896f01fe 0x372c0f584a90c21))) (q (q (w 0x7c07190171b42 0xad450f42cd808e 0xa8e15180a486db 0x3f4c30881ef1aed) (w 0xa8c6e584970952 0x7c0238f99059a 0x2a4c4a385470aba 0x266407188831592)) (q (w 0x3b944cd8991131e 0x25bc052852d0f22 0x287a151c2af02fa 0xdfc51642cd9f9a) (w 0x34ec1668a75143a 0x157400f8f96874b 0x263c5648a930a8e 0x14b43c58c4d1322)))))) (q (q (q (q (q (w 0x1f7c3f183a4879f 0xfe607f83cf074b 0x2f5a26dc2cd14f9 0x2a4c4a3855d008e) (w 0x1e2c626898f1332 0xfe41d285118a5a 0x3fc15782a30722 0x5f6052817d12de)) (q (w 0xca43ff88c70799 0x16d421a82ad0656 0x152c49c835306ae 0x8045bd83930a92) (w 0x7c40a08fba8547 0x185438e82ff1aee 0x114415686d50fc6 0x3acc4a584d109b2))) (q (q (w 0x16cc2a28eb11292 0x25cc5bd8999128e 0x21c43ff885d1cc6 0xa8c08681050ffa) (w 0x2a4c2ae8ee5008e 0x2b244cb8983131e 0x14b44cd8883102a 0xe4c3c88991151e)) (q (w 0x2dfc53b42af8402 0x34ec1d2c9eb145e 0x172c2ec84a487f3 0x16be4f28ea50b1f) (w 0x1b7c25285cb17ed 0x29f42d789eb13fe 0xd3c79383b9099e 0xfe419381410a6e)))) (q (q (q (w 0x2dec4b086291a76 0xa8c086810501fe 0x2a4c2ae8ee5008e 0x266c4418815131e) (w 0xabc5c88201151e 0x1e444c88ac9014a 0x14de0be852d0726 0x39d46bb90151a39)) (q (w 0x14dc3f1860f0a1e 0x251c10082af1722 0x23cc082810d1332 0x2a3c1518e6312e6) (w 0x220c40a89911592 0x11c052817d1336 0x1e444c78a930aba 0xabe1c98ee50a5a))) (q (q (w 0x34c24e83bd1f5d 0x183c36784d11cea 0x1f7c6c88cbf1722 0x41447982af0b6a) (w 0x11c151810d1cc6 0x2a3c54989470aba 0x266444188151592 0x3b944cd8991131e)) (q (w 0x14b41c982010f22 0x292151c17d014a 0xa8c0be86291fc6 0x287c15a8a7c855f) (w 0xa8c4b78d3b01fe 0x16be1f4835e8a6f 0x6cc79145c1943e 0x7bc2688e751aee))))) (q (q (q (q (w 0x1f8c28886130c1e 0x3e6440388f30a6e 0xabc5c88547086a 0x25bc071817d014a) (w 0x266c44188bd0546 0x26644a389911592 0x263c549855d008e 0x6ce772852d0f22)) (q (w 0x183c21a80c31d8d 0x1f7c6c88547079e 0x157402381b30b6a 0x38c5648a93128e) (w 0x3b944c8898f1332 0x5f4052852d0f22 0xf3a061c2a312de 0x3fc26d417d8a22))) (q (q (w 0xe44151896f0367 0x1f7c0be42af8186 0x30c1c882af0b6a 0x29605282a312de) (w 0x962055c4590155 0x3d4463e40c380a6 0xa8e36c8ae70772 0xabe21384591fe5)) (q (w 0x12742b0813f1cc5 0x4142968427055e 0x3f0a1e7c5f30be2 0x4fc2b08511807a) (w 0x17cc2f8849d1cc6 0xe413845378a5a 0x14462888561008a 0x29dc53e82a314d5)))) (q (q (q (w 0x15242a585a5084a 0xe92151cd3b0a5a 0xa8e69d82a30216 0x25b2306c0bb03cd) (w 0x10d4195901d0ffe 0x15242a583531a62 0x42c1fc46538402 0x2a4c10085110ca6)) (q (w 0x2a3c4c788830546 0x266c40a89911592 0xa8e29683930f22 0x39221fcc4b10e3d) (w 0xfe424e4653805a 0x4fc2b043f9999a 0xcac64a88070156 0x14b41ab835103fe))) (q (q (w 0x37d236ac49d1526 0xb1c53e8a6b0ee2 0xee41dd83c115d6 0x16942f98fa70daa) (w 0x32c430646d5895e 0x27fc7478151099e 0x179453083ff145e 0x183625786d514fa)) (q (w 0x29f436ac7ed14c1 0x15242a585910c1a 0x3a8c4f5460d8a5a 0xf3c56b46df87fe) (w 0x273a387c10b0dbe 0x298456b8cb118e6 0x151c7d384ab145e 0x1b7c38785f30be2)))))))) (q (q (q (q (q (q (q (w 0x18340858a7d0daa 0x17e2306ca930a5a 0xbcc136871f03f6 0xf9c1c08419045a) (w 0x3bc44f583ff02a2 0x16cc3008a7d145e 0x8b402f82728dbf 0xe040b682f30e1f)) (q (w 0xffc0a883e70832 0x29f45178ef113d6 0x1f8c36f854901fe 0x17b42f585e716f6) (w 0x29429685550c1a 0x266c40a8883131e 0x266447d89911592 0xe4c3c889971306))) (q (q (w 0x194244460d8546 0x7ec1e083568dbf 0x396c19588068f43 0x152c49c8353086a) (w 0x15823d1c2010a92 0x135c3f2c5f31b42 0xd4c3d184350656 0x1e8e100852d0a96)) (q (w 0x1b1c411c32901a5 0x188468e8593130e 0x158426b8f27093a 0x10b421985371b42) (w 0x1e8c7318105021a 0x20544c88ac9151e 0x263c54982010a22 0xe4c3c8899b1106)))) (q (q (q (w 0x3c142e2482f8a5a 0x20bc2a38d310b16 0x41473187ff1266 0x14443d1810b021a) (w 0x14b4151860d0402 0x266c40a8883014a 0x2a4c4c88a8f1592 0xa8e1c98791131e)) (q (w 0x24b42b0813b0ff1 0x183625785c51262 0x2302417c13b01dd 0x8bc4c384dd0cba) (w 0x39bc47f8199093a 0x1c4028fa5100e 0x26641dd819b105e 0x263c81c8961117a))) (q (q (w 0xc9c1a885911ce6 0x14b42a4854b095e 0x2b3c0fd89911592 0xe4c3c8899b102a) (w 0x66e09d85608333 0x3c1464a87ff0156 0x12bc0cc860d0bd6 0x2b242a4854b0b22)) (q (w 0x205481c8a931322 0xc9c739898f1336 0x2ae1c9852d0f22 0xddc0ccc2371e4d) (w 0x17cc1e785610c1b 0x414193852d0282 0x197416c86f8909b 0x3c0446082371e3e))))) (q (q (q (q (w 0x12642c98d69130e 0x14b419389610936 0xe84481485f92fa 0x2dbc32e88ab130e) (w 0x261a44ec32712c2 0x984455834f1f92 0x349c244889d046e 0x17d426b84d309ba)) (q (w 0x192244ec93d064e 0x7e453e8a6b0ee2 0x1bcc1fe8eb5069e 0x8dc78f86bd0cba) (w 0x3c0430f88c10c9e 0x35a44c3870908ee 0x126c24c859310be 0x398c0858961113a))) (q (q (w 0x41400388d3100a 0x14b4193884d084a 0xe2c0cc48ef9526 0x22740a0856106ee) (w 0x42c1938a930a5a 0x20ac08287ff1cc6 0x1e2447785470b16 0x26445648883117a)) (q (w 0x42c4c7899911f6 0x2940558e631266 0x39cc4cd88152072 0xe4c2968791064e) (w 0x156c30641998546 0x29f40ec8a6a8717 0x7e412f871b1a76 0xe8437d834f16de)))) (q (q (q (w 0x1e6c481828f073a 0x25f419388ab130e 0x1c7c17f81f083b3 0xb6437c87e319da) (w 0x76411b8f1f0cba 0x109c25484b10716 0x3c147588547084a 0x6642f685eb0bce)) (q (w 0x1fe43ff897d10b2 0x2ac08581051cc6 0x264456488bd014a 0x260c4cc894712c2) (w 0x266c40a9039132e 0x1e441938e73131e 0x2ae15183930a5a 0x207c698858b0b89))) (q (q (w 0x24cc08582010a5a 0x3ac47d941999cc6 0x1ffc0cc85eb1e0a 0x80456781051cc6) (w 0xc9c81c8e730156 0x2054052852d0546 0x26445478ac91336 0x1b4a055c3930f22)) (q (w 0x1f9424e41999f2a 0xcac6e588071fe6 0x4e42fa41d98a5a 0x127444b8807126a) (w 0x197413084888547 0x258447388ab0872 0xe2e4cc88fb131e 0xe86133826105b5)))))) (q (q (q (q (q (w 0x237431182330cb9 0xfec1d084890872 0x17cc1c588d7111e 0xa8c26984df09ba) (w 0x1ed447189870ac2 0xd4c1a881fb077a 0x266447d896103b2 0x15242df85b5191a)) (q (w 0x2a4c564854b0b22 0x266c40a8991131e 0x76629683930f22 0x9cc17b82f50a2d) (w 0x19448682310912 0x325444b8aeb08b2 0x145e3ed83a48743 0x25c446186d30f7e))) (q (q (w 0x9cc21c88e511c2 0x158401c80450912 0xd1c1d084d709a6 0x14440fd873f0652) (w 0x239446043478726 0x114244865d0872 0x158426984dd0072 0x1ed447183a1130e)) (q (w 0x7ec1a38351077a 0x23ec4b081d90a22 0x16fc2da8c8d1332 0x2b242a585910a92) (w 0x264454b898f1526 0x1e444cd8883102a 0x3f6a0ecc52d0726 0xca41e182c9205e)))) (q (q (q (w 0xd5c13882750e86 0x40ff801706a6 0x152c2c885bf03b2 0x266c40a88830a92) (w 0x2644564898f12c2 0x76629683930f22 0x372c6d090250ac1 0x15143e184b10a6e)) (q (w 0x1ff443883490e7e 0x434296834b0a22 0x36847ce4347820a 0x14443ff8537121e) (w 0x16fc082810d0a5a 0xd2c1a385470693 0x2a4c54b899b1106 0x1e444c88ac9131e))) (q (q (w 0xd1e0ec852d0726 0xabc7808593130d 0x2a4c1e78da10ac2 0xe862968105021a) (w 0x1f6c2e2c7dd0749 0xd3438dc7c50c1b 0xb4c0e480d08fcb 0x1184136806f0ac2)) (q (w 0x22340698f911f76 0x1f941a783bd0786 0x206440283930bea 0x34e3fe88710ff2) (w 0xd341de81cd1e4d 0x1f7c6d088310ac2 0x12c425980d30bda 0x10e424b84990952))))) (q (q (q (q (w 0x239c479893d0742 0x20d440a88831cc6 0x32345498a971336 0x41408689911592) (w 0xe4c3c8898f068e 0x34e0ec85450a5a 0x26720e6c60d1f5d 0x43464a8897079e)) (q (w 0xe862448ad6868f 0x135c26985610072 0xd1e2968a93068e 0x7341a384b10e35) (w 0x32344cc88fb152e 0x14441a689911592 0x34c4cd88831526 0x14b43c8898f0a8a))) (q (q (w 0x2941c980ab03b2 0x25c45d686d2839b 0x3254453845900ca 0x179c3ef87c50962) (w 0x7ec1a681cd0bd6 0x220c2a280d30a22 0x2a4c4c88a971336 0x764086899911f6)) (q (w 0x1e444c780a50156 0x1582069c52d0726 0x211426b85f3028a 0x14b47318007093a) (w 0x121a0e6c105021a 0x5e21a3c45900ca 0xd1c56b417987f6 0x16d42c585bf039a)))) (q (q (q (w 0x2940ec80d30a8e 0x266447d898f1526 0x1e444c88ac90156 0x208a069c52d0726) (w 0x188468e89870d9e 0x126c2c985611e4e 0xd240e68da11722 0x1e8c08681050a6e)) (q (w 0x34c10089570a22 0x205444180a50a5a 0x26445478ac91336 0xe4c3c8898f1526) (w 0x201c1c540d38156 0xa8c09d84d309ba 0x1ed447189870ac2 0x16441a885b50b7e))) (q (q (w 0x2a4c2a4854b159e 0x40e44c88ac9191a 0x39cc4c7899b102a 0xe4c2968791064e) (w 0xa8e11b865c83b3 0x8bc5b782cb0a25 0xc9c0fd80931cde 0xd3a1a4c7f91042)) (q (w 0x261c3cf83490f6a 0x12140f982a31156 0x134c26f84dd0be6 0x15142df890f09ae) (w 0x20d444188bd0b6a 0x32344cc88fb12c2 0x398c4c789911592 0x4143fc88590ffe))))))) (q (q (q (q (q (q (w 0x14b41938e7303b2 0x1e444cd88152072 0xd3481143498726 0x1f744558faf046e) (w 0x22f42c9885f130e 0x1ffc4028ac91106 0x266c40a9039020a 0xc9c73981d91cc6)) (q (w 0x1e444c8852d131e 0x409c446438b8726 0x7c41a683bd05f6 0x1f7c30b8e710f8a) (w 0x12742fa84a90962 0x24f41938a970726 0x35541e9841e8937 0x14de3ed87dd13d6))) (q (q (w 0xfcc29b81990f89 0x98473782db058e 0xe4c1a781fb04ce 0x125c1938815117a) (w 0x9b20ccc4dd09be 0x22341178b6f0596 0x1e7c0cc834d0786 0xa8c03588ab130e)) (q (w 0x134c26e84390912 0xe2c24d849709ae 0x21641a48547109a 0x20143ff88e712e6) (w 0x7640828e630ff2 0x2a5c44188bd014a 0x251c47d89611526 0x32344cb89831332)))) (q (q (q (w 0x40e44c88ac90156 0x39cc4c7899b102a 0xe4c2968791064e 0xb2c5b7419981a6) (w 0x2014446822f15da 0xd3c08283bd0786 0x39cc0cc8201159e 0x2ac06983272072)) (q (w 0x266c45e8883102a 0x2ae29683930f22 0x1584768847d1f8d 0x10e440380eb01a7) (w 0x76659d8ff48333 0xd26138822d0b4a 0x33432a89e70601 0x18143018abf0ac2))) (q (q (w 0xd242f688470c02 0x9d47dd828d051e 0x5c00d889104e2 0x440018021085e) (w 0x21dc45088dd0332 0x229c44a849d10da 0x266c41a88831526 0x12bc2c889971306)) (q (w 0x264456485490a96 0x3eea00dc52d0f22 0x2114010801710ea 0x195c07581451b42) (w 0x135c26e85f30ac2 0x258454987430036 0x2b242a5899b1106 0x6e29687911322))))) (q (q (q (q (w 0x1b7a0ccc86d1f89 0x229c21c84d709a6 0x4288819911ca 0x1644257801b000a) (w 0x2b2447d85490a96 0x266c4c889991106 0x6e549852d0f22 0x2ac2db82a714f9)) (q (w 0xf844d388b0854f 0x296450a8f070ee2 0xa9c52f8a2514ae 0x201c07080eb1da2) (w 0x162c257849d192a 0xc9405580a50a5a 0x12cc0d4434982ce 0x2014448849d0746))) (q (q (w 0x232c1e5438b900e 0x6ac25982ab114e 0xe2c19880ed0352 0x179c3f1860b074a) (w 0x247c3ed885514c2 0x14b41a4854901ae 0xcc60b380ab014a 0xd261d183990355)) (q (w 0x3b40d583b90839 0xffc1d283491fb2 0x17b430187e30c16 0x26443c587db14c2) (w 0x152c48f8ac910aa 0x2ac052852d0662 0xa9c53040ed82ce 0x23c0d4433182ce)))) (q (q (q (w 0x224442888a702fe 0x1f8c30583a50692 0x298442a85ed0bce 0x152406b891f0fb6) (w 0x14b407680030662 0x23e0b380ab014a 0xf2a076c5eb14c1 0x5fc0d481ab0556)) (q (w 0x22444438851118e 0x182c42a83a50692 0x35c48f87db0fc6 0x17b42f382a70a92) (w 0x3b404780050f6e 0x294296801b02ce 0x1e4200dca930156 0x24544c785490662))) (q (q (w 0x3ba00dc52d0036 0x21b2047c1710272 0x12247ea843911ca 0x134c2b08039008a) (w 0x1582076c00109ae 0x11640328fd5008a 0x3b44538c9510da 0x8b40ec40ef8002)) (q (w 0x44010801704e2 0x5c62fa808f100e 0x5c2029c0531b9d 0x225c24e8fa7126a) (w 0x152425780ef0b4a 0x2644564854b0b22 0x2a4c00d899911f6 0x1e444cd8883131e)))))) (q (q (q (q (q (w 0x6e29680a50156 0x4d47e08eab0cb9 0x135c26e8561143e 0x25842a485a50036) (w 0x26444c78ac91526 0x2ac052852d0f22 0xf8420e401b8f6e 0x1f6c0b8c3ff143e)) (q (w 0x17b453e82a701ae 0x6e05580a50036 0x17c42f980ef169d 0x21b443b80d28353) (w 0x3bc64a80d381c6 0x17cc00f81a91346 0x405c2b041ab8be2 0x76600f852d1b42))) (q (q (w 0x33940b642a79b96 0x28bc4ff81511c86 0x29f41b48a1e8557 0x229c06981d88663) (w 0x14b400f842701de 0xd2600f8c9501a7 0x190a1b4c58113b1 0x3fc166438b8eb6)) (q (w 0x2ac0d9801a859b 0x6a4197808e8037 0x3fc4230408f91f6 0x23c4758003085e) (w 0x15840778fa7112e 0x266c44181410be6 0x266447d898f1526 0x15242a584af0b22)))) (q (q (q (w 0x1e444c88ac90a5a 0x1a64321408f8722 0x29dc31286d90747 0xf2e3ba8a6b14e2) (w 0x14a224dc13b19a9 0x1f5462085810dc6 0x29ac4ff83e10c3a 0xa8c1e5870914c2)) (q (w 0x3a3c26784d709ba 0x9c21e5c5e50daa 0x3b5c4038021002e 0x25841e58a1e8a6f) (w 0x10942d28591131e 0x14b42a4854b095e 0xe443c889911592 0x3c9a047ca7d011e))) (q (q (w 0xad21e5c01f055e 0x3fc305ca1f0daa 0x195653e808f811e 0x8d432bc03d1fa9) (w 0x8d432b85608dbf 0x195e43387fd0286 0x14dc46d823708c1 0x10e443788dd0dbe)) (q (w 0xe8a38dc4991ad2 0xa7444c43a38c4a 0xcb44348d1305f6 0x39cc28886df1f26) (w 0x195c47583cb055e 0x266c44188bd0a5a 0x1e8e00f898f1526 0x3e4c19688691185))))) (q (q (q (q (w 0xabc4758e730dbe 0x220c29686570796 0x7c4c78a931336 0x1eac047801a8dbf) (w 0x23e12e80a50156 0x346a3dac32d130d 0xc941b7826d03f2 0xcb455947e58eea)) (q (w 0xbec3f289869043 0x3f546bb88211206 0x21943ff88070f56 0xc0413a47e58ff2) (w 0x83c0d681ef1aee 0x240c568828d073a 0x1f94117836f130e 0x1c42788070f56))) (q (q (w 0x1bea1cec7f910ca 0x1f8c38b871f059e 0x109c25884b3073a 0x22ac24e85610952) (w 0x22f476e88070796 0x17b44cb898310aa 0x29404785e70bd6 0x25d444d854501fe)) (q (w 0x263c549801f0cae 0xe443c8899b1106 0x97405587ab0036 0x1b7c3d142cf8a5a) (w 0x14b416781430ac2 0x1e444c78a930156 0x17ac3d5801b0722 0x974052808f0bce)))) (q (q (q (w 0xe766948986859f 0x23ac47988bf11ae 0x232431688268fcb 0x8bc3f28461084e) (w 0x39c76b849b0ac2 0x287c16780050276 0x266c45e80ab0a5a 0xe443c8898f1526)) (q (w 0x17ac2f687ab0036 0x974052808f0bce 0x1d0c16c8372859f 0x8dc151865b0df2) (w 0xde425b85128c5b 0x1f8c316855b034e 0x12cc6bb81ef0c2e 0x215424e84a9084e))) (q (q (w 0x17b44cc8947106a 0x29404785e70bd6 0x14dc4be8edd0a8a 0x3f542968657105a) (w 0x25845be87f910ca 0x22f476b898f1526 0x220c00f82370156 0x6c1c887911336)) (q (w 0x69e167825d0f56 0x29ac69d8fcf14ed 0x43a167c7ab13ce 0x287a289ced7180a) (w 0xb3e11b8edb059e 0x22544bd88390a26 0x18042d98603114e 0x69c2a385a50b6e))))))))) (q (q (q (q (q (q (q (w 0x220c45e80ab0a5a 0x260c4c88ac91336 0x6c1c88791132e 0x23c2f385eb0f56) (w 0x14da0d3c25d014a 0x3bc758897b059e 0x18042d98603114e 0x15242a585a50b6e)) (q (w 0x22f4055852d034e 0x2644564899b1106 0x266447d898f1526 0xe443c889971306) (w 0x179c2f587ab0036 0x23e12e80a5011e 0x126a0d3c32d2001 0x201c11780e7073a))) (q (q (w 0xb3e46b801f0a6e 0x127478288a901de 0x2a4c2f385eb0bda 0xb3c5188560873b) (w 0x1cec0ce8e73135a 0x3b643e286170e7e 0x109c2588a7d0fbe 0x23c055852d0952)) (q (w 0x97405285eb0bda 0x220c45e801f0a8a 0x2a4c4c88a971336 0x1e444cc8947131e) (w 0x2ac052852d073a 0x220c45e898f04ba 0x1e444cc88fb1336 0x345c1528cda873b)))) (q (q (q (w 0x231443c83c90516 0x158423088eb11e6 0x21ac107462d9e06 0x144408782a5107a) (w 0x1e7c0ce862d000a 0x12c476c87c50c2e 0x34c1a487df0952 0x23ec4a3839d0036)) (q (w 0x26644418a971526 0x1e444cd8991131e 0x17ac2f680ab0a5a 0x151412e80a50bce) (w 0x5440b640d3803e 0x17c1ceca2f1de2 0xa94121865784de 0x21e41e4828b1a2e))) (q (q (w 0x118447588f3118a 0x3fc2aa8f030ac2 0x10406742438bd6 0x345c152806104de) (w 0x232c42e83c903e2 0x14087883f1076 0x1f143cf819d0486 0x12c42598ed90c2e)) (q (w 0x2ac29684a9084e 0x151412e80a50bda 0x20d44418391003e 0x2a4c4c88a971336) (w 0x1e2c4cc8947131e 0xaa410740418fbe 0xa861508c948487 0x34c1c8801b0082))))) (q (q (q (q (w 0x1e242aa8541003e 0x2942f385eb0bfe 0x1f7c71a404184ba 0x10453e80d38b6a) (w 0x400a020c08f0a5a 0x1e0c7838bc9166e 0x29643f2c3350ef2 0x59c5128a57142a)) (q (w 0x261c1cc888a9043 0x90c432886b0c46 0xd242c98f651f5e 0x7c4c88a970036) (w 0x23ec0768511000a 0x220c4c78a931332 0x29405587911336 0x222a121c52d04ba))) (q (q (w 0x261c08786d31fca 0xa74311883f12e6 0x2194436886f10d6 0x15840228fd504e6) (w 0x1444002845900ca 0x6644c348239526 0x10e446e88e50c46 0x1444002801f1046)) (q (w 0x164c1a441999526 0x3b412187dd0332 0x6c05580a50a5a 0x2a5c4cd888304ba) (w 0x23ec4c78a931322 0x6662a287911332 0x15844c3847d1fd5 0x14b40ec80e301ce)))) (q (q (q (w 0x266c441825d0156 0x7c3c8898f1526 0x2374311898683b3 0x76476a843901ce) (w 0x29429683490b26 0x220c12e801b0156 0x2a4c4c88ac91336 0x1e444cc88fb131e)) (q (w 0x36820ecc199003e 0x7647ce824381c6 0x7c54980a50332 0x14b412e8791131e) (w 0x76601c8fd48333 0x3b847c98561008a 0x11842b043498a22 0x23b41a4824308fb))) (q (q (w 0x17d449a893710ce 0x66424b8499084e 0x97405580a50a5a 0x263c549899b1106) (w 0x75a0ccc01f0f22 0x28420cbc197033a 0xb1c2d78a150b02 0x20fc0878fe51006)) (q (w 0x9cc432886d053a 0x158401e80491faa 0x14288813f03f2 0x34214ec0ff1042) (w 0x1ffc7f28d7705f6 0x7240e98f031fa2 0x18b43e240d181c6 0x22fc4c3879f0a2e)))))) (q (q (q (q (q (w 0x40c07388eb19e2 0x3442b083cb08c2 0x109c25884b3053a 0x17cc2f881ab0952) (w 0x14b42a2801f0332 0x20d4441801b014a 0x2a4c4c88a971336 0x260c4cc88fb131e)) (q (w 0x1044108791132e 0x34612e80ab01fe 0x1c5c37d82f70e3d 0x151c2e18ffe8333) (w 0x1e444c88ac901a2 0x2ac296801b1042 0x34602080ff04ba 0x3bc2b084590e35))) (q (q (w 0x2ac052852d0286 0x266c44188bd04ba 0x263c54989911592 0xe443c8899911f6) (w 0xdbc5ab8fd483a7 0x266c44180ab026a 0xa7612e83910f22 0xf1c3e182a9201d)) (q (w 0x3f5c7ea822f111a 0x261c196829d0ac2 0x22ac24e88650b26 0x74c40387f9100a) (w 0x2a4c4c88a97014a 0x1e444cd8883131e 0x14b412e80ab0722 0x4d45ab8ede853b)))) (q (q (q (w 0x135c07685611b96 0x2ac2968103053a 0x220c07f825d014a 0x23ec4c78a931336) (w 0x3441c887911332 0x1b4a14ec01f0a8a 0xe5c4b387c30fba 0x235c4b683fd051a)) (q (w 0x164c4c388ab1152 0x3b5c24d822f1d1e 0x135c0e98edd01ce 0x14b414e89ad0ac2) (w 0x10412e80ab014a 0x264454b899b117a 0xe443c8898f1526 0x29f400f854501a2))) (q (q (w 0xd2416741d3811e 0x24f443388bf11da 0x2a4c2fa8935126e 0x125c24c8427003e) (w 0x2ac052852d03a6 0x22f44c7804104ba 0xe443c8899b1106 0xbf438e41d381a2)) (q (w 0xf7c3fa841c853b 0xbee53089eb14ee 0x287a14ec7dd0539 0xfd4446829d05f6) (w 0x11e476d822f07e6 0x25ec0818ed70936 0x22f44d181a9192a 0x266447d899b1106))))) (q (q (q (q (w 0x17cc00f89971306 0x2ac02086550be2 0x5042b0825d014a 0x1e444c78a9303a6) (w 0x6a629680d10722 0xa7624d83f305f5 0x266c45e87a30206 0x158405285f10be6)) (q (w 0x263c54981d30282 0x14b406883910f22 0xbee12e80ab0082 0x2a5c67881030dbd) (w 0x17cc4cb89831322 0x2a4c0a085610be2 0x6a425884a9131e 0x29402081d30caa))) (q (q (w 0x3441c887910a8a 0x6a6296825d0156 0x2ac0d482fb143d 0x16fc53e41a984ba) (w 0x974052858b1d1e 0x6a42a38041011e 0xe443c889911592 0x2b5a0e9c52d01a2)) (q (w 0x134c0d484850082 0x74c26b899911f6 0xe443c8825d014a 0x3b8c38c41d381a2) (w 0xfd43d8888d0332 0x25ec073849b130e 0xd263cf87b485f7 0x4c6a58ee30915)))) (q (q (q (w 0xe443ee82fa86df 0xbec14e8a1e85f7 0xd24446836f021e 0x3b6c11a822f1e32) (w 0x22a44bd890b0a26 0x243c4d188951076 0x19542b085c30b7e 0x2ac0e981410be6)) (q (w 0x266c44188bd0082 0x266447d898f1526 0x151c2c589971306 0x1e444c88ac90352) (w 0x29429680d10722 0xf1c369404184ba 0x2eb439d87bd0f82 0x115c032896b1a32))) (q (q (w 0x325444a88071da2 0x6743e240d1893a 0x34425484b10c2e 0x2942f385eb0206) (w 0x34c00f85b504ba 0x2a4c4c88a970a5a 0x251c47d898f12c2 0x3463ef878b1332)) (q (w 0x210476880e3021d 0x6a600f849d192a 0xe4400d80d11ffd 0x74e12e80410156) (w 0x144471b886b1dc1 0x14b40878edd107a 0x266c441825d0156 0xa763c8898f1526))))))) (q (q (q (q (q (q (w 0x10640fc82f304d9 0xcd47de42fb86be 0xffc17d8a2f045a 0xee414e8f7b143e) (w 0x3440d484b10f8a 0x16d43ef80d3003e 0x10407f80ab0a5a 0x2942f385eb0bda)) (q (w 0x266c44188bd04ba 0x263c5498991152e 0x23c53e81d30f22 0xaaa0d4c7b701a3) (w 0x1f6c819842105e6 0x2ac17d83b91f5e 0x9743c8899b1106 0x8e415341d387fe))) (q (q (w 0x2ac0528e8f03a6 0x266c44180ff04ba 0x424081898f1526 0x264456485c30a8e) (w 0x15820e9c52d0f22 0x1ff422f823903b2 0x12640e941d990ce 0x76449a80a50bea)) (q (w 0x263c54981030212 0x2ac3c8899b1106 0xbea0e9c52d04ba 0x33fc36583b9175e) (w 0x74c3ee8f651f5e 0x2a5c07f80a50bea 0x76449a85c31322 0x263c54981030212)))) (q (q (q (w 0x2ac3c8899b1106 0x74e12e83ff0a5a 0x135c07682430ac1 0x74c02040ed892e) (w 0x170c2a380ed01a2 0x23ec08489911592 0x220c4c78a931332 0x2ac0d487911336)) (q (w 0x287c296825d014a 0x2b5a076c25d0156 0x2ac07681ab084e 0x220c068825d014a) (w 0x23ec4c78a931336 0x2b242e185471332 0x14b40d487911322 0x27ac1ef8d1081db))) (q (q (w 0x29ac3bc81ab945e 0x1fd41bf41d3943e 0x2ac07681d283b3 0x2b5a076c0ff04ba) (w 0x17c0b681351da2 0x30143fc88651faa 0x3b411b8ed716fa 0x3fc12e80ab0a5a)) (q (w 0x220c45e80d10082 0x263c4b08a931336 0x6a020c1a90f22 0x29406880410caa) (w 0x1e4200dc25d0156 0x16d478e40419e5e 0x3b600d8a6101a3 0x26445648c0b1ffd))))) (q (q (q (q (w 0x2ac0768f2f0f22 0xe82076c01b04ba 0x27aa0d4c16d00be 0x158409a81a90246) (w 0x2a4c74784d709a6 0x16444cc88fb131e 0x152406885bf014a 0x2b24605825d0a5a)) (q (w 0x3b41c887911322 0x73c24d41a98036 0x3c620e7c32f105e 0x14b407782af1fe2) (w 0x220c12e80ab014a 0x23ec4c78a931336 0x73c1c887911332 0x6a40a085f30ac2))) (q (q (w 0x2a4c4cd88bd1332 0x2942c8854b131e 0x2b242a485bf04ba 0x3b41c887911322) (w 0x2ac50f801b0a5a 0x6e0478a7d04ba 0xe041c2805303cd 0x14e19a8151080e)) (q (w 0x3c0a047c7790fb1 0xbd468540ed827e 0x39ac4de40ef85ee 0x32c0fc835f0353) (w 0x4d401f803904de 0x39aa0e7c8351106 0x283c4f689bd02a2 0x9bc06581f906be)))) (q (q (q (w 0x73c2b0803d0086 0x2bac30b823101de 0xee41e3819d034a 0x20d444180ff0aaa) (w 0x3edc0d440438bfe 0x4d401f82db05ea 0x127446b83fb0bfe 0x8c4453897b0dee)) (q (w 0xffc1f48418807f 0xf413782f3143e 0xb1c118803f0ac2 0x18cc36786c315d6) (w 0x3fc2aa80430f8a 0x1ffc5f68cff1106 0x17b42f585e71e0a 0x2584549899b0f12))) (q (q (w 0x2a5c4cc8947131e 0x1f1201fc78b1322 0x3e4a021ccbf1846 0x4fc0cb85610596) (w 0x23a43ff80a717da 0x29e4808e8f15d6 0x2ac2a0803f15ad 0x424081825d014a)) (q (w 0x151c00d8b9112ae 0x1e2c4c8852d1592 0x2644564881e807f 0x29842968f2f0f22) (w 0x97400d803f0fbe 0x3be79c83c8807f 0x3fdc5758c250cad 0x3bc3e286330d9e)))))) (q (q (q (q (w 0x3c6431089870f3e 0x1407180e70ac2 0x258441d88cd021e 0x220c5478a971526) (w 0x26444c78f05093a 0x10d421684331336 0x179c3ef80d30f16 0x2ac29685550bd6)) (q (w 0x3fc00d825d014a 0x30941364197807e 0x135c78c8aeb1fee 0x1b3c2888f030ac2) (w 0x1f043e2879f0c66 0x97405580a51f5e 0x255c54b899b1106 0x2e444c789611526))) (q (q (w 0x26445648547086a 0x6a600d852d0f16 0x261c077c79f01dd 0x140738f190c42) (w 0x20ec4668561021e 0x3a3c480849d01da 0x39c76e41cf9526 0x18cc3158511130e)) (q (w 0x74e54985931eca 0x18cc46580ef0f79 0x43c288883f0c5e 0x17cc2b080e30486) (w 0x6a40e981cf09ae 0x97405280ab0f6e 0x266c4418197007e 0x2a4c4ab8a97151e)))) (q (q (q (w 0x151c21a8b91131e 0x14b43c589911592 0xfe01f860d0036 0x2b244c8804114c1) (w 0x14b401f854901a2 0x3f8450a403f84ba 0xb4c16881d68083 0x336a077cd4904da)) (q (w 0x1ac0fb80ef0602 0x35143108fbb1e32 0x1407380e5130e 0x218c4518561021e) (w 0x1274076883b10e6 0x3cbc2c58e8f1202 0x97431485a50082 0x1b0c36787b11526))) (q (q (w 0x7cc1478fa881cf 0x227c42e83330126 0x20f441d8d45104a 0x43c28882731072) (w 0x38c12180450072 0x134c26f85f30ac2 0x10479780e709ae 0x2a4c12e86290b4a)) (w 0x73c6c30d9e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(13,4464580495180378578985),(17,130868728892618215167950853),(18,103366240837765),(21,8154397711225463095432),(31,309521583664725557589081243689),(32,68917036850263168278495260),(33,69293717044117156709434935969223319644),(41,999899734738272415),(42,999908531435200647),(43,999903582089371783),(69,47189460025189667374672626098035130385),(71,125906229543069),(82,50779349004306307181355049),(83,364671965393537751440103304995714088790131958780911586370095853083004321067868993020886138884),(85,50779349004302458756177961),(93,927845989125062799),(94,113260906021007),(97,1035923583082487951),(104,37783396443450692820705300),(105,37783396443450692686463044),(107,38690090808158915922665492),(115,93410775864049103164918957774191183308901365886888283507386563404588214558724),(116,10404368998033204142103),(125,9187550532977523703905),(140,117107988676740),(141,1098981675319402643),(143,959366236768223379),(148,14295408774),(150,846776247090651269),(173,959367336615452819),(175,100616656642183),(179,15099961385),(183,85839452097665674579779604),(184,1153060596452065310),(185,8892371100950437871782),(186,1121523316177813670),(188,4605536769525058640689924395075151786561208338),(189,10404369016175280226331),(190,174244678546567527706371910663945241133077),(196,123159597981865),(197,2109625640725028683870277619466262),(198,87421308944516),(199,549711270947250233615007760526),(204,61151911484967872861376903478199828521),(205,12617964804669589348371),(211,15237452002731642806327),(213,1098977824813269020),(217,68173345226773),(224,309074350567720246403716528890075214273021181837090822),(230,56826423871573004819561890274923945990),(232,812120100794327292644841283621),(236,132506252140725),(240,67103500272163014149587092),(250,14020102025498287898675),(272,8707908163811694452869),(287,487301631484059925331918020952225086611460),(289,1992383480595245744132),(296,4340960602211120535966548272398358),(317,1035925232752582793),(328,4575067281746162974748),(336,41210611658986023606529497650491334660),(337,108202919607636518030991401),(343,27204041057644087159070738),(346,140754468380820),(351,6288235297788053273067978110517266),(353,1067474069576982676),(358,139091845218325),(359,2531988711965213458875660505338545703296781588434417524742),(376,140749636362385),(386,7674633757517367353480),(401,8191210148874180280465),(408,666600921014648884),(416,12655042948649678766160),(419,99135754523020228232028167),(420,15237573608719084118071),(428,1153024870848028841),(429,87421107634308),(431,103366241058964),(436,123705527697436),(438,140754468110388),(445,1031423832416747653),(448,104465886920854),(452,1107989974220185750),(453,9261364533069216522436),(461,151401686852422355768249542273490660006639922327069007199078563852),(462,7895873071065839951926),(465,9003096605238333579460),(466,140745004990492),(467,126035017979635242799374362),(470,114852675792889672456642605),(473,9076897086833086128283),(475,1108016912255041711),(487,6936819319353608359153615453282325),(489,12685000861),(491,1085481870748164238),(500,12685058222),(501,9445872508950931742893),(503,139100905914525),(508,67798092028711659381631302289832058928),(509,174826577117214),(511,12818235422),(564,8781695141207319584934),(570,1035941177416278183),(574,6937391252185303855909118815682566),(576,21270183488804078437557643516723036198),(589,11437373172956122243091),(590,224306412503116),(603,9961593115210722435078),(612,139103053717710),(618,13208337187768711651407),(621,81372182396980),(624,124825649582289029129879566),(627,9445818463007429746864),(629,2039904),(648,6937316976387409642887842747416583),(651,70926016626716),(656,8892253978219175354504),(658,59849059699060278362177552),(667,556753465871342752221904164399698978062342),(668,107598235323386772274356229),(678,170161456236156128327495548679529095905300),(680,604181540181999570305777287332),(711,139103053660317),(712,1531276106215890964),(714,1825632288867770111421064421892102),(715,124826092304153396034289690),(717,138547123134561),(719,1008928926440472731),(721,1139531116677685405),(736,95668518682676),(738,9445313998818818572316),(743,42540427933790804778689814218281549996),(751,1135030266232471708),(752,711654512695975969),(753,3088737),(764,37480722248671019093557292),(773,139098153812020),(774,581033079528144924),(781,1107986125795221654),(787,1080973868241920017),(799,5192923331761572817436508843057330),(803,1062977070777794724),(806,855787294636171401),(808,114852675792873177366437948),(809,98967322140813),(816,75264709141079201391853767),(817,131404995559591),(820,1071984270166769830),(822,125906229469331),(860,9187528005079620517959),(874,17249050720),(903,89466672481053505231388713),(905,2427757313529580100090913697681327767379086059951366676509),(919,9445818464107210014801),(931,134152365252660),(944,1022438075987951764),(963,316950432568012044034971926550),(976,93089354384378223936118804),(983,1139514621787815964),(995,636377653827673173427274530994),(1002,1153060608667254972),(1004,134152566751389),(1010,1040457420286369940),(1011,5132066197616804108732484799856840),(1020,213856219611140),(1021,36573843218337834285187080),(1022,216055242866692),(1023,218254266122244),(1024,135806061019164),(1025,213858904293420),(1026,222652312633348),(1027,224851335888900),(1028,1080990362527146057),(1029,1032480683002335199981673553940),(1030,316950432383504056055876722708),(1031,255044061059611542803102113814),(1032,93394242494713510052200468),(1033,216057927548972),(1034,3547445),(1035,9187541525778134745284),(1038,3252489),(1042,3285261),(1044,3350797),(1045,12839492374438441771036),(1047,1062178850868946647605405974547),(1049,3350799),(1050,3547409),(1051,128452426897000134244352014),(1053,3252501),(1055,3318037),(1060,3186971),(1061,3219739),(1065,3350811),(1066,3547421),(1067,3547423),(1072,3318049),(1073,3350817),(1076,3252517),(1079,3350821),(1081,3252519),(1084,3350823),(1085,93091014604860055328292869),(1086,589428548463727559046509419634745323888678),(1087,105015844151461),(1088,2695465),(1089,3547433),(1090,126941269622481847775969294),(1092,217707194990636),(1094,222105241501740),(1095,224854020571180),(1097,124826092160020613624643610),(1098,213861052039244),(1099,216060075294796),(1100,4132331908230449299472),(1103,3285297),(1106,220458121805900),(1107,222657145061452),(1108,218259904036963),(1109,224307217989731),(1111,109958746873937),(1115,2140029502323630850052),(1116,113944653082425120482689044),(1118,3547447),(1119,216060880781411),(1120,222108194734179),(1121,1783487578738401321),(1124,30226798351064124178899015),(1126,3350845),(1131,3350847),(1132,1121499673590669445),(1135,3219781),(1136,3252549),(1138,3318085),(1140,3252551),(1144,3318097),(1147,1040432131183132807),(1148,3481929),(1149,3514697),(1150,1878068121400131634),(1152,217709342736460),(1155,3318111),(1156,1153060604975915181),(1159,1783494178157273166),(1160,1040435979809554582),(1161,1783460090947706924),(1163,3505286745255513260062),(1164,633901471333153050184327233708),(1166,309515538334606165947242061853),(1168,31133566489239492302766102),(1171,51177813389013529809865595747207389204),(1172,12654745688531666354198),(1173,38690090803656415806824470),(1180,7221300422609028972431230869250068),(1181,63143279274771644503889008554966483004),(1187,3514721),(1188,107598382910851808959569961),(1189,1032473428561865710277509947433),(1190,1026930674324283433),(1191,73752887527039391577047177),(1192,316950433158339364745715818537),(1193,93694961032856553415655455),(1195,15385147564608570695757),(1196,8560329705973257527462),(1197,1040435979809603759),(1199,517490371887182695882136518664),(1200,3383655),(1202,86321730297989),(1203,38690238463192242145689656),(1204,2941239),(1212,8560329705973257527465),(1215,2596457951153642108186761668198448),(1216,38690090848700107722194961),(1217,3481969),(1218,2109620692288900960889202582781972),(1219,1860053722890649650),(1220,574473093641759578005508784260),(1221,38690090808141321588875284),(1222,1031423831812767891),(1225,963870386419851397),(1231,257522056942897136030431387656),(1232,119998505593084561550655492),(1233,1824010081726464031),(1234,125357748035653),(1237,936835043887792261),(1238,26296165952668867930267652),(1241,9002835366219214913669),(1242,1139511323186765957),(1245,111225898279992691584786471),(1256,8458527408431780868292013197697044),(1265,38690090808152317913235464),(1267,500916914270852575423036924143193675120716),(1277,59152937982236026147248892085931458596),(1278,16980090908),(1289,81919253839900),(1305,1080989268317249641),(1316,9076843046387410083975),(1319,13872528070709923618872),(1320,12987084341976450572320),(1321,9445818463007429492817),(1326,8053850184),(1331,240187571441019956135555612716),(1335,855771350442295391),(1340,1044935730676441223),(1343,12618036868861838114889),(1344,12618036870511105556559),(1345,80274080735366),(1346,1540282755446382614),(1347,779213455781740692),(1348,940937193274485744606053572676),(1349,316950433158339382339848183844),(1350,69823140833611887920095368),(1351,3416421),(1352,108313439240333),(1353,3383639),(1354,124825059254940277282226198),(1355,3416445),(1356,316950432973853927203907534880),(1357,316950433490412303613394911264),(1358,131401304367238),(1359,1071984270166614182),(1360,1540282755446104086),(1361,11437260579666835972118),(1362,93694961032856553415680031),(1363,12544348973408069525524),(1364,12147925126),(1365,10671546500),(1366,12617964806318856790047),(1367,135802303979668),(1368,8744567407048492089396),(1370,12819202207),(1371,13208364209916567396422),(1372,2810197),(1373,17249017952),(1374,8191070527389523140750),(1376,1121524411662123108),(1377,17247993976),(1378,36572293687334791633207316),(1379,107598235323379625314820132),(1380,3416405),(1381,2892117),(1382,15200554017583746646048),(1383,11363739315200122454036),(1386,14056873898312282554441),(1387,786504),(1388,837769048171552933),(1389,41211057936378048911392574108870181030),(1390,12483698857),(1391,11437233557518980341775),(1392,140753663131817),(1393,76473782561661419192287373),(1394,33618462934173007156589112520428388938270955143200),(1395,9445872508951536042172),(1396,9999908916),(1397,3320765255823988736044),(1398,732891939054749636707565772838),(1399,1098995419684708499),(1400,1153054008510218409),(1401,846776247359185044),(1402,1085494515534733448),(1403,1153060609606779061),(1404,131956697145449),(1405,4722911448664683872276),(1406,855784545856962695),(1407,1040442026653720711),(1408,13134550210372348305444),(1409,1153060607123431581),(1410,77380587606836832189685934),(1411,3416373),(1412,12580949705037439074324),(1413,210474592166826171374978236436),(1414,12581165904211053658180),(1415,257522057164249056065618214932),(1416,100617327526020),(1417,139100368060444),(1418,855784546259771542),(1419,140749770719389),(1420,9003002016999425859732),(1421,3514709),(1422,1085495064887853192),(1423,1153060607592603709),(1424,3449209),(1425,3088725),(1426,116010759012502),(1427,126033652947595385855451156),(1428,8560320698775009566884),(1429,187475323461736),(1430,1044934630963486856),(1431,140753663148201),(1432,14429642884),(1433,968374537145335958),(1434,100615448477828),(1435,12282159236),(1436,1085478022457639048),(1437,10134519862),(1438,140754468339869),(1439,38690238458679296669671484),(1440,12617900199),(1441,86321663099012),(1442,10537312390),(1443,67707742001203571594543246),(1444,9335097462319832473764),(1445,11363568181163262910484),(1446,3449161),(1447,3320765255821304053764),(1448,9003042535651304448173),(1449,623995533130310267332200071364),(1450,76171182140357687318487176),(1452,139100905971886),(1453,13023977845518911635516),(1454,316950433490362761267774980128),(1455,77681158607051135160295560),(1456,623994323909329235074650570885),(1457,11363464596172743024676),(1458,178676679950412),(1459,940942028977764200924332826669),(1460,1121496924677243028),(1461,2793801),(1462,12581147876616525365316),(1463,11437260579666835972134),(1464,6896623451315922887678104405975122),(1465,3514711),(1466,1540298698834763846),(1467,732894659137843769623208861734),(1468,9187334333253415149718),(1469,12544222866021097578525),(1471,140753663090845),(1472,316941969976553742040918384669),(1473,8855464076159572877366),(1474,1540282755446382662),(1475,2596457943597154687253586328682518),(1476,2596457946921958945609750457950268),(1477,215426352397754669868924583958),(1478,140749300818077),(1479,2039892),(1480,12544240884268099321929),(1481,1153058410315186357),(1482,332154142371945100605238879926024466505748),(1483,9445818464106941120593),(1484,8191210155471250104470),(1485,8855464086055177527368),(1486,8412616116498780954676),(1487,114852675792889671047553093),(1488,8855464076159304409142),(1489,1098981675453816996),(1490,129359785628265222553509980),(1491,14020102025497214083132),(1492,126035239624311246548402236),(1493,1040433780048076967),(1494,99136086609449551411879944),(1495,31131979875570177766735876),(1496,299612925304862034143996067876),(1497,99136086640987943144570948),(1498,7261870192367526539034915118637094),(1499,316950433490340239421481648148),(1500,940937193274485744606053572628),(1501,7708197101385844351988185782845500),(1502,1080989261941514281),(1503,1026918033095172228),(1504,99136086627470547662479430),(1505,126033652947593186630729748),(1506,15827774833589406449732),(1507,125357748330601),(1509,38690238296523319187750941),(1510,1481731012152557588),(1511,900799097895395409),(1512,8117414155483744444549),(1513,1121500773102272671),(1514,12544222866021097775172),(1516,6715317457704702353462),(1517,11437233557519181594646),(1518,8560320698775009263749),(1519,66498779337639292866560134),(1520,732891031327367257607480066056),(1521,8117414156583860076691),(1522,14020102025497213894707),(1523,1032480683002303674784281960477),(1524,8892267487367984693388),(1525,75566940623001156706558099),(1526,108203325431501441642864647),(1527,1139547611433173224),(1528,11342520392),(1529,1843320),(1530,13208332683068834390054),(1532,17249017968),(1533,13134568226422339821604),(1534,12101681162682389569606),(1535,9731907624),(1536,114852675792889672457035868),(1537,30829305680793252013326340),(1538,89464347826474012186419205),(1539,13208364209916567248966),(1540,140750240522385),(1541,12544348967910376710164),(1542,8412616117600708796470),(1543,7674638264415529607304),(1544,12544348966810663755796),(1545,131951059410985),(1546,12819292332),(1547,1153058410180968631),(1548,881516070503235676836121051156),(1549,3468402264857574031380),(1550,9003074083391569174565),(1551,9003038032051945513128),(1552,1107994922022486151),(1554,13208337187768912715823),(1555,131957435981998),(1556,8117414164280978415764),(1557,124825428261900238379884582),(1558,31133234447846165530722324),(1559,140753663131807),(1560,16712114228),(1561,74357424264358147099336872),(1562,100067638190121),(1563,3481957),(1564,103366241058973),(1566,140750240473255),(1567,1035937876733272169),(1568,140750106124433),(1569,16980517047),(1570,3088727),(1571,1697908742404227094),(1572,1080990362527146085),(1573,38690090808160015434268694),(1574,38690090808160015434293270),(1575,105015642800300),(1576,9076694401208206639236),(1577,59155595265130047685563758155202838564),(1578,1040435979809628310),(1579,8117414171977157157012),(1580,316950433453500795569303691284),(1581,999899734335545494),(1582,38690090808162764548907028),(1583,100063678767145),(1584,124807187701924),(1585,1035937873579024425),(1586,140749770711190),(1587,99136086640974748669059080),(1588,9445872513900143747260),(1589,124806717800596),(1590,8855401035659521876039),(1591,1135037413527888044),(1592,73752924623199418436657316),(1593,99135754491495030840434705),(1594,132503836205233),(1595,13208413748962578186278),(1596,9002871398865464369329),(1597,1080989263015518249),(1599,9298239956233342033961),(1600,792725353370058887),(1601,8855337954475728314409),(1602,8855464055267173736489),(1603,140749300924575),(1604,1121500773102297223),(1605,16980091054),(1606,12544348966810663952413),(1607,1135011022027219100),(1608,100616455315606),(1609,139101040255119),(1610,30226466255621554296102916),(1611,1080973869852729385),(1612,140753663074477),(1613,9261364533069014925476),(1614,8412616116501197168692),(1615,138547123134577),(1616,77380587606836832189661356),(1617,68916889042084365114974260),(1618,125355601207437),(1619,1121500773102297238),(1620,1153058409375260853),(1621,64986515114354796263473287),(1622,140750106321041),(1623,140749770719407),(1625,9003002017000365129797),(1626,860283745827127432),(1627,1098981675319574661),(1628,1153060608130064552),(1629,74357719601440899416244374),(1630,1026941673467609245),(1631,1032480683002407281767987511332),(1632,3136320334185749331972),(1633,99136086640987943144554504),(1634,1032498818955718821412696924228),(1635,77380587620352029118341288),(1636,9335079445721897148584),(1637,12483698833),(1638,1837530776884428881),(1640,106390194929469984516341791),(1641,12544276913065118244884),(1643,118209782390943),(1644,1531277205727518788),(1646,42540427614359049825862208332602187817),(1647,106390194929469434357874719),(1648,5192923331761572848961158693486764),(1651,7674638254518985359493),(1652,93693817303195486557224967),(1653,103366375375007),(1654,106390195001530326931054624),(1655,2250764014361342476316),(1657,9298276037813631156400),(1658,1032479775865302696979031826468),(1659,283758665448914974),(1660,283760314716356638),(1661,125357748953229),(1662,14020102025497213894715),(1663,14020102025497213886493),(1664,2109625644956638050465994297081897),(1666,1153024870512427038),(1667,107598382910851807147368453),(1668,33853465129440271045066768),(1670,1153060606586691772),(1671,25390246441303524251942918),(1672,1098981675453816980),(1673,11437233557518913232918),(1674,93693817303195487094300710),(1675,14020102025497213804589),(1676,13208337187768711176199),(1679,108202698242201286787850313),(1681,139100503318676),(1682,11953868506667541897220),(1685,13134568226422474448964),(1686,139100503318692),(1687,1157525168114761782),(1690,200664764760108),(1692,17249050736),(1693,17247993968),(1695,59155838735760517916455815964602900548),(1696,107599010100150315084259364),(1697,73753035317174659844440212),(1699,68627358560908428695481114467305316358),(1701,89464347826477860678443013),(1702,968378385771700374),(1703,113945095673674101466365960),(1704,13909313449923613081608),(1705,9076870067985376010409),(1706,11879186448),(1707,316949224121852820115484622904),(1708,114860497225889371577262157),(1709,33853944789827131569438764),(1710,14020102025497214148668),(1711,74357830281905344559374511),(1712,1153024870982221999),(1713,1153024870982221983),(1714,89466672332408328242364424),(1718,995412079304810661),(1719,9445872508951535780027),(1720,77380587633869974691815598),(1721,61151911484967872861376903478065365038),(1722,911162559152462532826010091568),(1723,2656412220204165152772),(1724,16174760113),(1725,8458212977707206256561971006185540),(1726,14020102025498287898715),(1727,609136625549358428175966994566),(1728,76473782561661418051313829),(1729,30224768984008543076139012),(1730,131957436063918),(1731,37783101282034714451451940),(1732,7140220307840622786017830919241760),(1733,107599010100150317097787465),(1734,277331515718200808123054522372),(1735,1607835650211070020),(1737,1765472634030112814),(1738,106390194929463386641268767),(1739,1107986125593895081),(1740,231455788572776),(1741,194072393228392),(1742,37783396443450693290524704),(1743,13909421545661928276000),(1744,1992383480595044417540),(1745,9445872513900143747292),(1746,448172984459766337160885215305),(1747,63140865368410444705342629295335899156),(1748,99135754586077220420763656),(1749,15385071003414905258020),(1750,316941969976585269989035212822),(1751,37783396443450693290033181),(1752,13909421545661928177696),(1753,38690090808161665171456032),(1754,8855464068462723014696),(1755,316950432568012046783616614432),(1756,1693422187489140809),(1757,4464621025928227135520),(1758,14610226678178284904519),(1759,911162558709718157058575302673),(1760,13208377720165357969481),(1761,99515802632324),(1762,316949223900460361084903358493),(1763,12617996332616766644255),(1764,8458606640825314068308624958464037),(1765,30225949719762040749342724),(1766,73752887527039391577047172),(1768,15385021453372368527389),(1769,76473782561666368001245357),(1770,959370086871089300),(1771,73753367372096930460377261),(1772,8855193826645483528232),(1773,1153058410180968679),(1774,1153058410181042407),(1775,255046176938135870873455444041),(1776,9003074085041173471396),(1777,1139547611433148645),(1778,1121526065091354820),(1779,1121523316177797229),(1780,9187519006128649724039),(1781,9445818464107209556049),(1782,1121527164602982497),(1783,1153058410180960485),(1784,257522661737839327822798422036),(1785,104466222629009),(1787,267426484283635822124312592404),(1788,12544240884268099248148),(1789,188574835089464),(1790,1153024870847832212),(1791,3088695),(1792,12580949705037439189012),(1793,1153058410180968502),(1794,316941969902775772943858507798),(1795,316941969902775772945469136925),(1796,1031427680908943508),(1797,93090424327065744601137181),(1798,1067452079008948356),(1799,1153060609002381469),(1800,9335178530960543547549),(1801,92918800089233),(1802,1121499673456427156),(1803,1044931881915957383),(1804,103365905580191),(1805,1085495064887869575),(1806,1693419985244168233),(1807,11363464596172743024660),(1808,9445818463007429755049),(1809,118209647952019),(1810,1693419987123232809),(1811,1153049059701104804),(1812,9003056070092773687460),(1813,140750106206353),(1814,2597141),(1815,77380144848956864486310063),(1816,120958427046042),(1817,8560329674634894049415),(1820,72544293960510362747117716),(1821,1040432131183288470),(1822,117110136520868),(1823,139102516601013),(1824,9335178535360133562461),(1826,1035953266741813289),(1827,30829748465705265861550086),(1829,1031424932129874068),(1830,56494238584414953737772551930726752262),(1831,131957436039345),(1832,1031427681311695017),(1833,38690090794627773793378324),(1834,1040435979809603750),(1835,589329584920792349826102902918),(1836,9445854496203099005097),(1838,887308094182588581),(1839,7261830578286269596025549368918022),(1840,1040457421293019305),(1841,1842018980395655174),(1842,911162558709727164257830248496),(1843,114852675792889671047356461),(1844,106390194929471082820001809),(1845,74961665921338909268279441),(1846,51177164312283063574910517564628197382),(1847,3456751633175545934907302571680848547242196996),(1848,1032480683002335197782448947245),(1849,113944468601473584639393799),(1851,108205022536460922799185993),(1852,107598235323386772274618404),(1853,933445479859576859776057573412),(1855,9335097462319832539309),(1856,15089760920264280948740),(1857,1256566424953634897),(1858,12987503193784427724880),(1859,8560104498502420471974),(1860,1067469673342738564),(1861,5111771407403501709985380635541640),(1862,125906632220841),(1863,3542202753600092471326),(1864,1076477972109123718),(1865,4990047236500344315685013342699654),(1866,92918800089223),(1867,1157563659344150641),(1868,40878466961410820634091620507504132230),(1869,13872514559911041368105),(1870,1693422187489009720),(1871,1693419987324559413),(1872,1107989974488637606),(1875,74961665921338910543364244),(1876,316950432383504056055540981780),(1878,12101681162682389569604),(1879,1139511323186798761),(1880,1837521980522930254),(1881,107598235332395619655786537),(1882,11437256077716543168550),(1883,16712130662),(1884,92918531563652),(1885,108202919607636519910301769),(1886,108202919607636520111628361),(1887,513186355233304162831088211282757472034886),(1888,138554572284025),(1890,1044935730206638215),(1892,92367097765989),(1893,38690090808161665037238304),(1894,13909124285543915864086),(1895,1646678),(1896,12618036865013211799574),(1899,11437373169657520111635),(1901,1648378493358686247),(1902,1918587496001439842308),(1906,36573843389496063554945046),(1907,99135754568063921825587268),(1908,316950433453500801066056523793),(1909,2292159902540267738383500297412612),(1910,5192923329947888899567644306800796),(1911,93091014604860055328464916),(1912,117658348167263),(1913,1044931881915957381),(1914,8781690621112601616550),(1915,71939646596761015184359593),(1916,118211661512887),(1917,51177306227249357905139280328783970310),(1918,7708078274858219367491010839379988),(1919,2596448043401644631040704001843253),(1920,247617931981227831982626873365),(1922,1783478785128718412),(1923,125906229543045),(1924,222854899623056136557652131844),(1926,309519165702428380786294431785),(1927,4990062091780815668180820811907206),(1928,1071983720276615337),(1929,963883583378350217),(1930,732891939054749636707565772808),(1931,73753182900152593737392292),(1932,30830929165428868883472390),(1933,1108003718115508390),(1935,93695551328666912121331753),(1936,309519165997544756920166334510),(1938,99135754595085519656919108),(1940,604186074354943536044875022504),(1941,92919269867653),(1942,12617996332616565317651),(1943,15100870713),(1944,230282539858673816226593030148),(1945,104465886920863),(1946,1107989974220185766),(1947,767551539555204876367980584998),(1949,118208171507848),(1950,31131795439656287464644612),(1951,881444743842984925567394422825),(1953,161082346160172),(1954,14020102025498287890517),(1955,118210252169382),(1956,135802303979684),(1957,279808000370424894123485380652),(1958,15237474523479968129046),(1959,484616593549198387544603745687694238883908),(1961,2596457951153457609214229641576521),(1962,93091014622876103306788905),(1963,810742502202318997),(1964,11364045560524539576340),(1965,448172984459766337161220759625),(1966,11363757331797856657444),(1968,7140220307840622786016731407319048),(1969,143617668984422448746939432964),(1970,14020102025498287923291),(1971,14020102025498287628341),(1972,963883583378350231),(1973,111225898279995991730552877),(1974,911162558709727164257561870413),(1975,106390194929466135487815712),(1976,30829748429675369062522886),(1977,140749770719391),(1978,614085967227608361769584795798),(1982,936859235224002702),(1983,911162558709700129463644586031),(1984,14647106637931078631428),(1985,108211478896886720403791879),(1987,51509329277412895980907786528712867844),(1988,911162558709700129463510368301),(1989,9076798001593164652694),(1990,74357129229057799958372487),(1991,14647097629632178044934),(1992,3300651858811399815833437085958517461230862340),(1993,54172044679000361373051270024059551785),(1994,111225898279992692591681584),(1997,732891939054749633958316777477),(1999,15089828495700107870212),(2001,63145794568355564730128085382374989872),(2002,6896266878942124277306173086023684),(2003,37480242601799905253621788),(2005,6937391252185562132846348513902598),(2006,38690238458672699532607544),(2008,67797524113811792242408695652181139462),(2010,421967250618041714958791783870669967638532),(2012,855784546662269030),(2013,49187399129987718734583325122975825926),(2015,1751952487889862727),(2030,55531780350021),(2034,14020088505352482938909),(2035,111225898279994892218916935),(2036,74357498236005667501957255),(2038,1843272),(2044,139103321890992),(2049,1107986125593870486),(2050,111229919737759704090796103),(2053,1837536825943236669),(2057,74357830277398994273820838),(2060,8412728706489465217076),(2063,140750106321055),(2074,61150491679155904760929236365452058632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204c4d188d102f1 0x21c443b88731096 0x1d0c31082c91f76 0x747cd8539180a) (w 0x39c00180010026 0x14b45dd87b10d9e 0x263c2df80a50b16 0x266c41a88571106)) (q (w 0x1e444c88a97151e 0x16d42e180411e5e 0x2ac00d86290b4a 0x601f854504ba) (w 0xe0fb80a903ad 0x9cc06280c903ad 0x351c0018c7300d6 0x218c1e4828f072e))) (q (q (w 0x3a3c4198879119a 0x158426b8fb11e32 0x14b400280e301ca 0x220c2df80a50b16) (w 0x2a4c564899b10ae 0x1d0c4cc88fb131e 0x18ec0fe86350c42 0x264454785450f76)) (q (w 0x170c0208f2f0f22 0x18a401f85a50b6a 0xe00d825d0156 0xe6c022803904e5) (w 0xf240f98561051e 0x137c26e85f30126 0x232c42e84d709a6 0x20ec44a8825113e)))) (q (q (q (w 0x3b7441c883d107e 0x18ec0fe8003021e 0x43dd8d070c6a 0x16fc052858b0a5a) (w 0x2a3c4cd88351106 0x260c4c78a931322 0x1047978791132e 0x18a42d285b50b86)) (q (w 0x151412e80ab0036 0xfc2e1860d007e 0x152c7ee801a8003 0x2644564852d0002) (w 0x170c0208f2f0f22 0x18a401f85a50b6a 0x600d825d0156 0xff431583970f85))) (q (q (w 0x17c42c988d7059e 0x8bc11b8f191f62 0xe440028ed70936 0x266c44188bd131e) (w 0x2e442a48957152e 0x38944c88ac90a8e 0x135c296801b0002 0x9ca001c25d014a)) (q (w 0xcb41bc81fd1226 0x39cc11a8511007a 0xc0878edd1076 0x151c21a89ad0ac2) (w 0x974055852d0a92 0x266c44188bd0722 0x263c54989911592 0xe00d80011c4a))))) (q (q (q (q (w 0xfe57583f51d1d 0x10b401f81fd1a81 0x8bc11b84d71e32 0x4ec76b849b0ac2) (w 0x22f41c8852d000a 0x26444ab8a8f1336 0x4712898f1526 0x2942c585b50036)) (q (w 0x32f41b4409384ba 0x16d42d280412032 0xc12e80ab0c52 0x3a3a020c01b085a) (w 0x974052803f12a6 0x255c4cd88bd0722 0x6c0008e251322 0x3160f980cc8153))) (q (q (w 0x326446889910c2 0x227c42c80c50601 0x224c074884f1092 0x17cc2b083710192) (w 0x2a426b84d309be 0x647cd8c05045e 0x1eec3a18edd0026 0x14443d886cf0d86)) (q (w 0xe44055863b0c72 0x2a3c4cd88351106 0x162c2da898f1526 0xc049825d014a) (w 0x2b2429680410a96 0x6c0008e251322 0x15847df88388033 0x6400e89ad021e)))) (q (q (q (w 0x162c04980410a96 0x2ac052852d0006 0x26444ab8ac904ba 0x4712898f1526) (w 0x8bc5d840038036 0xd2400ccf911112 0x263c1c8862b0d9e 0x1ffc712899b1106)) (q (w 0x220c1c880188083 0x663ff8e251336 0x6439d83c70f85 0x14440208fe50c6e) (w 0x2a3c4cd88830722 0x263c5498991152e 0xd7c80c40199c4a 0x1f0c020c3b914c2))) (q (q (w 0x18a405589010b26 0x2a5c31981f901fe 0x1ffc05289571e0a 0x304408181090032) (w 0x26445648b910a8e 0x97400185c31c4a 0x24e000801b0a5a 0x1cfc1b982cb0e25)) (q (w 0x8bc2e183910f86 0x135c2b081350082 0x1ffc78288890126 0x22f431480a50156) (w 0x2a4c4ab899b1106 0xd240fe81f901fe 0x64319898f0c5e 0x2e4460881030212)))))) (q (q (q (q (q (w 0x14b4564854704ba 0x264454b80030b86 0x10600d80011c4a 0x344c05385f119f1) (w 0x1f0c3de82730fbe 0xde439f84d7007a 0x50c73982350ac2 0x18bc31983490082)) (q (w 0x40c084801903fa 0x170c6088b910a8e 0x974052852d0006 0x215c44188bd0722) (w 0x255c54b8ac91336 0x263c4b08a931322 0x600d80011c4a 0xe3ed87e30749))) (q (q (w 0xc52f8cb91429 0x6cc06b40198fb6 0x18a412e80ab0032 0x660b380010036) (w 0x1062f6817114f9 0x40c06b87db14c2 0x2ac05281670032 0x152200cc00104ba)) (q (w 0x1e444c88ac90366 0x974055852d0032 0xb3406b40198002 0x2ac0208a7d0fb6) (w 0x2984000825d014a 0xf841af404182ce 0x1ffc50f851103f2 0x641988f0514fa)))) (q (q (q (w 0x2ac05284350866 0x220c000801b04ba 0x3fc4c78a931336 0x1e444c88ac90a92) (w 0x2b242a3852d0082 0x14b402087911322 0x4ec7da847c8033 0xb2c4464041800a)) (q (w 0xcb41bc81fd1f26 0x8d42888bed0ac2 0x1043ff81431ce6 0x179c78288a711d2) (w 0x220c45e83910bd6 0x263c4b08a931336 0x1b5465c40419c4a 0x18a412e8a1f14fa))) (q (q (w 0x151c21984350082 0x14b44c88ac91722 0x400c801b1c4a 0x6612e80a50156) (w 0x169431480ab1945 0x10600d825d0032 0x6c3148cc914f9 0x642d2804114c2)) (q (w 0x2ac50f825d0002 0xa94105400184ba 0x2a5c3618cf50f8a 0x6e54b80428033) (w 0x1e2c06b899101fe 0xf7c57040418d86 0x24e1a687c48087 0x1b0c3c5801b1321))))) (q (q (q (q (w 0xe3c739401b8fba 0x24c00c40a5864e 0x6654b86c319ea 0x24e26b84d30909) (w 0x287c053c0a51cc5 0xc7435b8289042e 0x5240a78a77001e 0x21a41ce816d0032)) (q (w 0x2644782849d010e 0x10d421989a501fe 0x1f7c06980d10f16 0x14b42aa85eb0bce) (w 0x660008a0d0c52 0x1fd418e8c99190d 0x29dc76080408153 0x29f40008a0d0152))) (q (q (w 0x36e474f85168083 0x2e4456489910f16 0x14b408585811482 0x3a7c7b98a2e8157) (w 0x1f6c7608991063a 0x2ac2a480d71592 0x645308041143e 0x14b45068a7d13fe)) (q (w 0x2ae476840198002 0x18e41a2854c8083 0x3166d389270f5a 0x3b4448c86a514e1) (w 0x24540a082ed1526 0x2e442108a2f07d2 0xc740ec8ae11932 0x160453b8a410fea)))) (q (q (q (w 0x29f4314852d0036 0xa02064c001141a 0x10841f4835d05ca 0x3b0403b831d15c2) (w 0x49c06b800f0fb6 0x283406480ff022e 0xee406240c98002 0x16043c88423134a)) (q (w 0x30dc4c889b1063a 0x2c6c3ed8ec1102a 0x35c48f891b1592 0x32450f80ab0a92) (w 0x14b45068a7d14c2 0x642f686290002 0x3b2c6768eea8033 0x3163c58999128e))) (q (q (w 0x86435787791a85 0x18e0318488819b 0x218c73182af03e2 0x7c7d183f9192a) (w 0x2832072c1050216 0x109406640e78002 0x3a603b825a819b 0x191a076c2f903e1)) (q (w 0x3be35782150dba 0xee43e284b10541 0x264454b80ef1c32 0x34c3c58425003e) (w 0x17ac2f38ef10fbe 0x14b42aa85410bfe 0x34e535831d0f12 0x59e10c8e2707d1))))))) (q (q (q (q (q (q (w 0x5c64cd88bd1549 0x2e3474f838f13fe 0x287c08589eb074a 0x108421183f302ce) (w 0x1abc0698a610fea 0x34e5358a77063a 0xfa456e84090841 0x2e320bcce8d1c12)) (q (w 0x42c07289eb05e6 0x3143048179143e 0x17ac2f38ef10fee 0x1e242aa85ff0bda) (w 0x2a5c3848a6b01fe 0x265c4c1899911f6 0x26445648547003e 0x29f40698c9f0f16))) (q (q (w 0x316296801901ce 0x382463583b91275 0x29c2072c2190ef2 0xa0c444869f0476) (w 0x1ffc77d822d077a 0xe3c19380a516de 0xfcc1ff829b042a 0x22f453584191c32)) (q (w 0x5e64ff899b102a 0x6e455a86190839 0x5e41878add0306 0xe4244417993fe) (w 0xabc3ff84d30ac2 0x1e7c36588891d1e 0x1f043e282c70b26 0x27ac0bc83b907a6)))) (q (q (q (w 0x287c0858105079e 0x1604520842701ca 0x109400f80c514c2 0x2a5c54988fb0a8e) (w 0x26444c789991592 0x29ac0698c9f0f16 0x429680ff14fa 0x257a062c0e70032)) (q (w 0xa2439c842500be 0xfc410a86dd01de 0x287c74f8a2f16fe 0x108452081670752) (w 0xc7453085810846 0x29ac76080d10d5e 0x2b243ed899114fa 0x39c062854901ae))) (q (q (w 0x222200cc0190a5a 0xa22062c85d01da 0x1062068c44900fe 0x39655a80d395ba) (w 0xce40a78217001d 0x39e1b18ea706be 0x1f8c076cae114ed 0x39c07f80d70fb6)) (q (w 0x15542a0877507c2 0x17fc0008a0d0f12 0xe7405287fe82f3 0x290421980871e0a) (w 0x26445648b910a8e 0x43407f852d0aaa 0x3a7c0014197820a 0x193479940038f16))))) (q (q (q (q (w 0x3bc451783ff073a 0x386410a82888353 0x273c25b80ce8367 0x4d4179831b06ea) (w 0x1acc0b681b30952 0x12cc0388a41010e 0x127440c882d084e 0x29473187f90ffa)) (q (w 0x151c0d4838f064e 0x22f441a8ac914d6 0xc4cd8991032e 0x43408289eb07ce) (w 0x283429680ff0216 0x179c2f585ed0002 0x15547788179143e 0x1c66218a2e8007))) (q (q (w 0x1f8c4c88a771d3e 0xc2a480d71592 0x15547788179143e 0xebc56e40038a5a) (w 0x174459e841d0372 0x182c08589eb07ce 0x33e53086d501fe 0x2c1474687a70b9d)) (q (w 0x2b84181890915ba 0x65e3ba83e11ff2 0x108c20e840115b9 0x322c56e8cae8353) (w 0x74e0d481cf87aa 0x287c74f81d7945e 0x15245648991032e 0xc36a8a61019e)))) (q (q (q (w 0x64000852d141a 0x2dc0c781e68007 0x14b40534019829e 0x2de68c8e5e814f) (w 0x38a20c7c73f069d 0x63c3e041f38d3e 0x8c622c856083ef 0x1f5c04b80990dd1)) (q (w 0x26c0074099837a 0x6e40c181810532 0x50c118409b837a 0xa76361863a851f) (w 0xa863bc821903e5 0x262c1fb83c3007d 0x22f41c780a7154a 0xfe24e878b1336))) (q (q (w 0xa62153c15515f9 0x20ba155c3070626 0x843ff849b02f6 0xc9c05383530a96) (w 0x2664296838f014a 0x2b244cd8815117a 0x26a0bdc8531322 0x60c14c409b87de)) (q (w 0xfbc0de81b9012e 0xb3e6128aea859b 0x12bc49e8e630a95 0xb4e2c58e8f0bea) (w 0x20ac499817b125d 0x14b4052858b05a6 0x83216dc9911592 0xf416942f590ca)))))) (q (q (q (q (q (w 0x2b24049848b090a 0xbe64cc88fb1322 0xbd2118c13f0461 0x39b456787f90786) (w 0xbe42a2842d085e 0x3a7c4cd8815071e 0x16fc2c58e8f09a6 0x1ee4053835085eb)) (q (w 0x162c2f9803f093a 0x266c40a8327071e 0x400a01fc5bf1d3e 0x2cec1af8aaf0422) (w 0x28341ef812d0246 0xc2e189eb0002 0x29e5178a1f066a 0xbe6206840b0531))) (q (q (w 0x2ec0c183d31be5 0x133c0f381e3048a 0x3a3c1ff81511e66 0x2ee51785e513fe) (w 0x113c17dce6114e1 0x1ffc09c85611da2 0x8c423b842f134a 0x36e428b43018a5a)) (q (w 0x7342a543318f16 0x2b2454983010462 0x2b5c1988991131e 0x14b405d85f3121e) (w 0x16fc0008a0d0b16 0xc2e189eb0b6a 0x36aa053c0a7145e 0x1e2c53b89910d86)))) (q (q (q (w 0x1fd453589a503f2 0x37f4704835f0fb6 0x48c71883df0b02 0x4ec17a8ad68177) (w 0x3a3c54984d70ac2 0x3a7c052803f131e 0x169429680bb143e 0x16fc0008a0d0b16)) (q (w 0x170c4f585b514c2 0x34a01fc0a70006 0x27ac0f183e70306 0x3bc42db83ff02a2) (w 0x28bc2f285550bda 0x29c36a81d2814f 0x45068003145e 0x262053c03f14fa))) (q (q (w 0xd8c1af875f0432 0x39a04cc77507da 0x287c3ba83ed0246 0x1e2c4f58f0502f6) (w 0x3bc42db85b31d62 0x17fc2f685eb0c06 0x162c3c485550a82 0x29f40008a0d0006)) (q (w 0x65a05dc0a7007e 0x2834069ca610daa 0x2ec01f8a7d0002 0x33c7ac841c81cf) (w 0xc9c55283f30daa 0x160425f852882f7 0x187462087d5185e 0x133c1a886d50772))))) (q (q (q (q (w 0x27fc16d82d30216 0x22f440a8ac902f6 0x294193899b1322 0x39c50f8e9f071e) (w 0x29f405380bb14c2 0xc2d28a0d007e 0xe000852d0bca 0x3a9a01fc17d01ad)) (q (w 0x15542a080d701fe 0x313409a85ff0f12 0x18bc8058986814f 0xd4c1a8887b100e) (w 0x6040f040bb8a96 0x148c35b873681cf 0x5f6622855c82f7 0xd4c05d80211f49))) (q (q (w 0x23f20cbc54b0a92 0x38ea0e6cf010f3a 0x243c2a341e1867a 0x8c62968451055e) (w 0xc7420d8d61189d 0x29f453b8eaf07c2 0xb4e3ed87df0fc6 0x9f613e82770c91)) (q (w 0x29f453b83e115c1 0x31343ed87df0fc6 0xb6e0008a0d0006 0x29e2da87df014d) (w 0x2c4c16985b7007d 0x287c0008a0d145e 0xb4e2db89ea807f 0x5044ff81791eea)))) (q (q (q (w 0x4d40538a7d007e 0x15542a08a6105b6 0x450680030f12 0x334535403f943e) (w 0x170c06480ff0a8e 0x2b244f589ff1816 0x3b0449180430152 0x14b46268a850fb6)) (q (w 0x10e53e8001141a 0x29c46dc845702f9 0xcd40ec8e3b14ee 0x3c33689a48193) (w 0x1fc03b850d0916 0x384c0b689cf00be 0x31644f540cd88ee 0x23ec06680ff0246))) (q (q (w 0x29dc7608db91332 0x28bc0a089ff0152 0x10c09a8ad70192 0xfc2ff80d314fa) (w 0x2834001852d143e 0x37441d2403f8002 0xe3c3ed87e31246 0x14b47728c4d150a)) (q (w 0x2a0421a8b4e8087 0x2bfc3598a7114d6 0x105409c858714f2 0x11c0af82a713fe) (w 0x152c2ae81a9001e 0x2a4c1f38121022a 0x26444c789eb1592 0x1e2c2d385b70b66)))))))) (q (q (q (q (q (q (q (w 0x310c53b87e301ae 0x3fc0538a7d0a5a 0x298402181351d4e 0x45068003007e) (w 0x2a62a085550f12 0x65c2ae80bb0381 0x20545648a930a92 0x4ec4cd8991131e)) (q (w 0xe3c1938e9f014a 0x3a9c07f80a9145e 0x29840538043026a 0x1e2429685550a82) (w 0xfc0008a0d0006 0x1f6c64685c48087 0x29c0e78a7c814f 0x248c51781a91592))) (q (q (w 0x3134542838f0fb6 0x4506852d1dca 0x26bc5478bba8153 0x1b0c6cc89911dfe) (w 0x1a9453b8ec11b72 0x29ac4d2876312f2 0x115c5388e611c76 0x4506852d089e)) (q (w 0x1e2a05dc7ab08ee 0x2a4c564898f014e 0x28bc05d855d1246 0x2ac0e640a78a5a) (w 0x4343ff890f0462 0x2b2409d80a5064e 0x2a4c2ae84511322 0x14b40538e9f131e)))) (q (q (q (w 0xfc054813515ae 0x2ae02185ff0006 0x152c2a485ad055d 0x2b24549855d0156) (w 0x3a7c09d8991131e 0x4d456b852d014e 0x17fc001803f0152 0x319464540a78086)) (q (w 0x10b46c140ab8352 0xd442a58021054a 0x264440a8ac9159e 0x3a7c052813b1336) (w 0x2ac517838f064e 0x29c53e86d5019e 0x17fc054813515ae 0xc296803f0086))) (q (q (w 0x1c72000c001141a 0x315c14c40038de6 0x1d8c4bc403f87de 0x29e35480439c76) (w 0x126c054c2d10481 0x1d7c57140ab9dae 0xd8c04c8211013e 0x4b43ba835f037a)) (q (w 0x79402881e28133 0x2ee0c180e480a3 0x14605d8ab500a1 0xc3c064c0bb0371) (w 0xc6c04f40cd8832 0x3240da84190996 0xa1a064c0bb156a 0x2b7414440cf8556))))) (q (q (q (q (w 0x34e10c8e8d0d66 0x35e03b814f02d9 0x9ea072c14901cd 0x10640b68245049a) (w 0x39e20381511e66 0x108c0bcc30f1569 0x2b74643417d883a 0x5f60be83e507aa)) (q (w 0x3a0cbc42f1e11 0xe424341c180fe 0x263c54984590ac2 0xa120e6c99911f6) (w 0x354a0e7c24f0d3e 0x7663c18e61184e 0x38ec246833b019d 0x33e35b824d014e))) (q (q (w 0xa62118c2a9069d 0x2e3213dc2f91732 0x243a157c7f5063a 0x151c082810d0ffe) (w 0x1a9402142db8a96 0x1b643b8838a8087 0x383a17acda30d5e 0x28fc51d89d90fd6)) (q (w 0xcc643989008603 0x1212199c5190e0d 0x35e420f43458956 0xda618183d286bb) (w 0x19aa1b7c1a9162e 0x199a1b8c6a71d26 0x7c661437f984e 0xbb4613438b8026)))) (q (q (q (w 0x29c71d8ef50702 0x365c1f440a7849a 0xe8630f866a8737 0xe6a1d7c00114f5) (w 0x3c4c143439b866a 0xa6418980cf0797 0x25e41768c2709da 0x1d8c1c086a7153e)) (q (w 0x33e3bf83870676 0xf3e39d861f1729 0x2d221f8c6a71bb5 0x2bcc06443f9842a) (w 0x199a096c3df025a 0x17c243440b8dfe 0x5042f68a84881b 0xc1c12382868867))) (q (q (w 0x10d605883e8848f 0x2e4223ec7010e69 0x30e2020c52d0082 0x1abc322449987da) (w 0x2d2414c449b8db2 0x12de3548e328957 0x2d647288c610955 0x12ae142828905ba)) (q (w 0x1f02289c13b032d 0x160c1d7451795aa 0x14a675c82888a47 0x4400a84870d72) (w 0x21bc14c820b0566 0x18e4575849d058e 0x1e7c36186cf0d9a 0x145c5c4873b0f3a)))))) (q (q (q (q (q (w 0xd941dc83370672 0x1dbc12e855506be 0x2e4448d8c37075e 0x35ec47a8ee70a5a) (w 0x14a22a6c42d0b6a 0x38ca294c6b50556 0x3c53680770d4e 0xcdc4c386210a52)) (q (w 0x30041dc8361064a 0x26c448a876f0a2e 0x273a28bcb911636 0x93c5364529863e) (w 0xa241428529001e 0x142c22b86b902d6 0x82c00a899f090e 0x127436186cf10de))) (q (q (w 0x1e7431a8d8b0c72 0x45c09385170e76 0xebc12e85550a9a 0x14b45c8891b186e) (w 0x16d46bd88f51dce 0x1fc43cc420b885a 0x188475b8a770d6a 0x82c0fc8a8b0c72)) (q (w 0x16d45c8891b186e 0x1dbc296842d14c2 0x82e2918a41075e 0x29f228bc07f1d71) (w 0x1e5c144420b8416 0x14a610c8a6a8a47 0x13143cc87f10dd5 0x192432287590582)))) (q (q (q (w 0x1dbc7048c6b06ca 0x153653582190d62 0x29c22c9ce890c89 0x1dc0e782851cee) (w 0x25841e78a41001e 0x29842da8549122a 0x49c2c18a6b0d62 0x14b42a680ff022e)) (q (w 0x14a41d7820b0ede 0x3c120e7ca7d0416 0x16140e7420b8ffe 0xd641b041cf875e) (w 0xd663b783e10fd2 0x3b4424285e70a25 0xa3c22b8a7f1502 0x1a9c5f743cf8a5a))) (q (q (w 0x24c0098f308a27 0x2c6c5c284871722 0x25544ae8a9311f6 0x248431c813b0286) (w 0x14b431084571be2 0x363c31c4529885a 0x73c3f482b48a9b 0x144c53845af875e)) (q (w 0x1dbc520852d1be2 0x14b46f88eb68a27 0x16bc07f85131482 0xebc0e7835903f2) (w 0x864255451394d6 0x144c358866d0a2e 0xebc2c281cf075e 0x1214377872e839f))))) (q (q (q (q (w 0x3a22255c4571d7a 0x144e32486450066 0x145e3aa875906ca 0x361424f844d1519) (w 0x11ac33482e31c9e 0x1ee03d824f15fe 0xd8c1af833715b1 0x11363648f2085c7)) (q (w 0x151a0e7c1cf143d 0x262414345af961a 0x2c6c39d8ba48b8b 0x173e36185470b5e) (w 0x27522e8cd3f0a8d 0x26ec60145f187ce 0x2e4455c828e8be7 0x11245a9428f8a5a))) (q (q (w 0x39642c18a5a8beb 0x86428b8b928c07 0xe6c0d445178d62 0x28bc3ed83af0efe) (w 0x1b042d741a9839e 0x258421686210956 0x2e4448d88f9122a 0x16642ee44ab8a5a)) (q (w 0x382463085128b33 0x145e3b785168bbb 0xeba2d7c42d0b5d 0x16dc255460b89d6) (w 0x3adc4008a4114d6 0x145c3b786b51726 0x29da255c5410b0a 0x1f6c2558a7d0fc2)))) (q (q (q (w 0x12ae30583af039e 0x290429481f906b1 0x6a43b783f114e2 0x1f6c25583af0b0a) (w 0x161428b8a6b039e 0x73c1d787db0a82 0x102a0e7ca1f0353 0x2ad21acc2991756)) (q (w 0x12ae3e8841d0dca 0x24844918ac91b91 0x1884216852d1da2 0x152c1a586388a2f) (w 0xd2e5648a8f11fa 0x2a7c27682ab0795 0x93471d80430676 0x33e12680ce8087))) (q (q (w 0xdc2294c459169d 0xbe45bc460d849a 0x1876537855c8c33 0x29c230fc021164d) (w 0x14b46ef4623819e 0x131403f8b548c57 0xa1416e825a8c5b 0x2ff40b6425b8512)) (q (w 0x30b449280ff11f2 0x18be22b852d1da2 0x246c54988f9079d 0x2aec1d743cf922a) (w 0x3340ed81b88c73 0xc3c20b8050819b 0x76e3128e8a80a3 0xc3c20b80bb0375))))))) (q (q (q (q (q (q (w 0x16fc2d68aea8c9b 0x195e21685ce8cab 0xddc35cc2d119f1 0x1c0669a86d28dbf) (w 0x1dac10d81db04b5 0x14241a08a7e83b7 0x65c5b682da84b7 0x14b42f585e70ab6)) (q (w 0x1fc18d8ce685b7 0x16144ec800f1382 0x142428781550296 0x306c3c3810b09f2) (w 0x155409a81511de2 0x1fc29143418b6a 0xcf420c800f0572 0x57c30c8385061e))) (q (q (w 0x15542f68ef107fe 0x188a291c77f06d6 0x1f6c296855504b6 0x161452046198b6a) (w 0x18e41d786190c47 0x73c5fc83410a46 0xd0631c83af0fb6 0x26920edc6b103b5)) (q (w 0x76c53585cf0b0a 0x53c0a4800f00fe 0x16d429685551de2 0x1e1c284862283b7) (w 0x29dc0edc13503b6 0x18e41d787f10682 0x2af400745238fb6 0x35c4f5807f153a)))) (q (q (q (w 0x3fc085816d1c26 0x261c3d983548b9f 0x1b2432288c903f2 0x260c2b087170d82) (w 0x245448d88151526 0x1bbc2e78549123e 0x2b043b58ded0c4a 0x195c3178a6b14e2)) (q (w 0x1f6c0e7852d0a12 0x50c16d45cf8b6a 0x14242e7813b05b7 0x28bc19385851482) (w 0x15542f285e71de2 0x10946f345cf839e 0x1bbc2a386198e2e 0x25146f68ac91306))) (q (q (w 0x183c5358a711282 0x2904284865704b6 0x1f6c29685cf0b0a 0x148c31c85b5075e) (w 0xebc3f8834114ee 0x3a821a0c0011586 0x18d2291cadd082a 0x10b428b80410f62)) (q (w 0x3b444918a8f0c42 0x3eac30740418a5a 0x1524565860e8b9f 0x18363bf860c8c6b) (w 0x18e6358876b182d 0x6da389c14b070d 0x362c19841b7830a 0xcc62f585e7016e))))) (q (q (q (q (w 0x1ac438dc76b0f31 0x3c1410487fe8e5f 0x18ac6c5854d0276 0xa3c21686210082) (w 0x16d45c8891b186e 0x160c52c428f8a5a 0x16d43f086568a9b 0x1ad43538a6c8caf)) (q (w 0x1e8e1e984228f0f 0x369c7a786c114a5 0x27ac08583c5124e 0x29c407d86ff0f46) (w 0xc7475b87990e9a 0x23e448f8815085a 0x2c6c4d8891b186e 0x195c3c385b51722))) (q (q (w 0xd040e78a770a5a 0x14b43058657075e 0x1e1e4398f048caf 0x115c02083310c55) (w 0x73c12e8621051e 0x246c61b891512c2 0x195c2da852d1722 0x1061d786230c16)) (q (w 0xa1a147c77d06e1 0xcc61268979091a 0x1cdc0b484f90c5d 0x27fc17682870282) (w 0x1e8c5c6842105ca 0x20c1444371863a 0x142c1aa89cf03f2 0xf1448f83cf102a)))) (q (q (q (w 0xdc44f5810b16f6 0x1dac7018a71064e 0x1040e7852d14d6 0xebc35a85b5063a) (w 0x1dac53543718682 0xdc4311465787e2 0xebc1a084eb0cae 0x10453543718082)) (q (w 0x41416d862e8083 0x76c12d83cf0a92 0x3adc53b87e10a12 0x1dac31c87991c06) (w 0x73c29680410d62 0x16d41b883af0682 0x29f41d786230c16 0x117c22e8b4e8083))) (q (q (w 0xb6e11e88b683b7 0x2b0a1a0cbcd1985 0x10600080410f56 0xdc6153841514f1) (w 0x12842e5809f0c99 0x2ec0ef84f30bfa 0xc3c18d841500a2 0x14679583e70366)) (q (w 0x832305c9291509 0x117c5c5462f9e86 0x11cc337423d847a 0xf9c1818b048c9b) (w 0xaac7174657967a 0x139a1edc3db07de 0x1b641ed8d6f0556 0xa9414843db8d5e)))))) (q (q (q (q (q (w 0x139e22c848487df 0x180a3d6c5831449 0x14147d346038ed2 0x1da41f8854c8f63) (w 0x23e42738e4c8a9b 0x14b449189251592 0x161451044e7885a 0x180e30187ac8f67)) (q (w 0x1e6c5648a8f0ba1 0x14b476885171246 0x174228bc621085a 0x2b24547834b0f36) (w 0x2adc379823e8697 0x145c1a5896317ea 0x115c296842d0c42 0x160c52b423f821a))) (q (q (w 0x97411f8a2f0c72 0x8fe301854d0ed2 0x258c5e0870d156d 0x18846fb834b11ea) (w 0x18e453545d1885a 0x180c11f85d1145e 0x1da4296854d08ae 0x153608589ea847f)) (q (w 0x4d447a840d02d9 0x188421685170696 0x163a206c4570a5a 0x29721edcda307b6) (w 0xd2a11fc001047e 0x1e1a1a5c621085a 0x121453f80b70a06 0xd2c47a892312c6)))) (q (q (q (w 0x14b43108517085a 0x115c02081cf04ba 0x380c3588a7114d6 0x10411f876907e2) (w 0x74c3d940b7839e 0x184205bc041016e 0x14244e7823f83da 0x195c53b831b0b4a)) (q (w 0x2dec4f583db167a 0x248c5498ac9127e 0x5f44ff8ef1155a 0x14b42aa872f0ea6) (w 0x5f44ff434b8ed2 0x1da428b814107b7 0x10422b834b14d6 0xfc453880b7039e))) (q (q (w 0x13ac31187690082 0x2e340bc841c816f 0x8f60a1823c82f3 0x2c2a1a5c2df1609) (w 0x157228bc201085a 0x1b044a445d196e6 0x11645c546038faa 0xb40da4621846a)) (q (w 0x1ac61008df08c73 0x2a12379c50b18e5 0x1ffc36281351e0a 0x17c032863b02da) (w 0x246c4cf84e7186e 0x29dc5c882010a12 0x1a6c3508a6b134a 0x1742273c4770a5a))))) (q (q (q (q (w 0x1ffc45d84271e0a 0xf3c11e8b6f0a8e 0x14b41938237071a 0x23e45d6423d88ae) (w 0x15744e7892500d6 0xffc51785ed195a 0x378c53b8509047a 0x29c422b840d14d6)) (q (w 0x176425284cf09ce 0xb7c58285a50b96 0xf9c59e841d07e6 0x14b450689eb14c2) (w 0x188c082810d01fe 0x160c3b487990216 0x10360358bac847b 0x27fa11ec0b70479))) (q (q (w 0x10745c58ab50282 0xc9c11b87d1056e 0x30d422b83e7167a 0x3adc50689eb145e) (w 0x188c11e87530efe 0x2dc3b4852d0216 0xee4656423d8686 0x273c28b8355186a)) (q (w 0x247c0358743102a 0x8042a58341161e 0x1a8453589a514ee 0xade23b83430d36) (w 0x2a4c1ff85ed14fd 0x16942a48915079e 0x2cf420e82df160a 0x31044e743418a5a)))) (q (q (q (w 0x29fc2068ef109cf 0x245448d8a9311f2 0x15541a089eb16f6 0xd0628484570a5a) (w 0x30b4517813518c9 0x27ac5bd85b7079e 0x14241a083e71916 0x1ac45358de314ee)) (q (w 0x283453082b714e2 0x1da43cc86230a5a 0xade05b823d0b06 0x108454982e10c39) (w 0x322c1a88ab5115a 0x27fc25583b907ca 0x29ac5c581350282 0x115c3588327046e))) (q (q (w 0x3adc5068a2f186a 0x188c15b87530efe 0x2dc3b4852d047a 0xf8450f423d8686) (w 0xb865578a1e856f 0x18fa1a0ccb9143d 0x242414c87a7066e 0x108c16f8341143e)) (q (w 0xadc3b48799083a 0x28046808a188683 0x11dc6638a17173a 0x8dc0a08250879f) (w 0x283475b8a2f13fe 0xf3c255841d07e6 0x15542a087d30b4a 0x1df43a984770ed2))))))))) (q (q (q (q (q (q (q (q (w 0x188c15b83410efe 0x35fa05bc23d016e 0x1fa405b423d9d22 0x1e9c6708b04816f) (w 0x107c6658309062a 0xd061f2891084a3 0xf3e1ab8b1f1271 0x2fba255c6fd0cd1)) (q (w 0x145e05b86710ed2 0x1f4420d86e11569 0x3adc33a86228ba3 0x1f9a2ecc517016e) (w 0x19ec53b461d8ed2 0x1614535861d0c46 0x2dc33885411d6e 0x2de2ec85170eaa))) (q (q (w 0xeba28bc6fd0e6d 0x2dc53d45d9816e 0x11241f28d0c8c3b 0x190c32280351cba) (w 0x18943b886d90d32 0x18ee03c816c806b 0x1ee08b807b001d 0x88c31fcd0d0891)) (q (w 0x129428c87388d63 0x190c3d28d79087a 0x280c01a894c887b 0x1cbe1c98a0c8e1b) (w 0x280a3c3cc7b1b69 0xcec72a4799992e 0x1ece56e82868f5b 0x31a46b7875b0879)))) (q (q (q (w 0x29aa21ec6d90ee2 0x1ede21e87b59d92 0x29da386c6710e1a 0x1c343dcca0d0d26) (w 0x1cc436c8a6a8e1b 0x322c50686ff0d1a 0x1ee41ea86711af2 0x1a1452b470d8e1a)) (q (w 0x50430547c394b6 0x28bc1f9838f064e 0x2e044f5836f083a 0x14b42aa89ff1de2) (w 0x2b5c0be8a770fc6 0x2fc4143460b95c2 0xf5456e87e79756 0x1504386860b07ca))) (q (q (w 0x176453883430ce2 0x2eac141460b8c3a 0x3a3410c83f915ba 0x1edc52048018c4a) (w 0xf843dc87b78ce2 0x2be2386ca710e1a 0x19c45708a1f1002 0x28440438286903f)) (q (w 0xf541f08add1756 0x1c34538881f07ca 0x176433885410c16 0xf84358460b8c3a) (w 0x1b6401a86450c86 0x282450287710c4a 0x190a01ac671187e 0x126c36c821b0c7e))))) (q (q (q (q (w 0x19c45e387710c4a 0x202224dc54114ee 0x1a2c01a849b15c2 0x150423b86970d22) (w 0x3bdc27183ca8937 0xc7464586ff0e6e 0xf2e1ea83e51756 0x126c538855514ee)) (q (w 0x1a5c348868b006a 0x19c42a0860b08ee 0x1ee201ac61d0bb2 0xd430e85d90fd6) (w 0x110410d81f28937 0x1460a7805083e7 0x190409a8e411b59 0x26fc24a805d03da))) (q (q (w 0x361438284f50ea6 0x19ac18d830313de 0x93c57f80510cd2 0x1f6c2aa84b708d6) (w 0x18943b887ed0fd6 0x2b245b84441810e 0x6e449185a50f96 0x3a9c09a80f5150a)) (q (w 0x14b42aa8541022a 0x3bc46e344b78ee2 0x2d0a27ac55513fe 0x1463f680c900a2) (w 0x11041c78dfb09e9 0x3bc425b800f06e2 0x1f6c296855500a2 0x1dc40f980870fda)))) (q (q (q (w 0x29a028c62507f2 0x1e3c1c78a2f1676 0x27ac5bd8ac91322 0x2be43b881f300a2) (w 0x14b436a8a41143e 0x1fac3ed8671016e 0x32dc03d836280a3 0x1eca03dca330ce2)) (q (w 0x2cb403d83371756 0x1dd44008a33010e 0x1fac30e854100a2 0x1764338849b006a) (w 0x105c1ea87e680a3 0x126c538805107ca 0x14601a85d90ce2 0xd402886911a75))) (q (q (w 0xd63d585d90c3a 0x280c504843d1409 0x34ec000867101da 0x434086790ce6) (w 0x14601a87ab0c3a 0x1cc203dc15118c9 0x1b64053c7b305d2 0x278456e80871916)) (q (w 0x1eac4e989e50602 0x295a05bc3e707aa 0xba40bd87310db2 0x289a076c0870f66) (w 0x7e43988acf0db2 0x1ecc14482e9048a 0x6c4046808a82f7 0x21c2f089c113e2)))))) (q (q (q (q (q (w 0x2a4c540817b0106 0x247c48a881510aa 0x19c429685b716f6 0xb1c08580010ce6) (w 0x22c0768a408117 0x19c46bc8a0d02fa 0x29dc00086730d02 0xf9c1ea83b91916)) (q (w 0x14405b80010cf2 0x19cc33c86810ce2 0x22e01a861d0002 0x21c6458add014d) (w 0x28445008a1b1562 0xf841ea87ab0116 0x19e4340867100a2 0xd430e80010ce6))) (q (q (w 0x187400086791a76 0x2028c0350f56 0xd4028861d0cfe 0x1461bf866a806b) (w 0xd72045c6ad0879 0x22c520408d956a 0x19e453140a794d6 0x1bfc64540b794ca)) (q (w 0x35bc6bc40ed8e62 0x6c610c85dc82f7 0x387a0f9c4650955 0x146428b4301871e) (w 0xdc637e84a486bb 0x303a1bfc6e10531 0x1e0c65d430d861a 0xba416e8730887b)))) (q (q (q (w 0x1e942e587d68883 0x12ae1168be08937 0x244225bc6991bc1 0x140430a451785f2) (w 0x172e1948aea8a33 0x330a2ecc0651759 0x1bc47a545dd9102 0x18760fd834e8c17)) (q (w 0x9ca090c12117a1 0x50c310463f80ca 0x2d4177864c8c43 0xcd478340b58172) (w 0x7ce35181f28173 0x357a326c6771d65 0x104463c46698f06 0x19de3478f3e8823))) (q (q (w 0x3aa2356c32f105d 0x3400c46b18b86 0xcc635483308033 0x2d20d8c7790361) (w 0x8ec5da40b585ce 0x1c363ef8f5a8dab 0x2aa04cc3ed0131 0x1a940214005800a)) (q (w 0x2ae22c85948087 0x16563ba83ed0235 0x124424782470dd1 0xcdc14c84c50896) (w 0x2f7c00482bd044e 0x1f5c3b285530c82 0x1dd42eb83630ebe 0x91e1f6813106be))))) (q (q (q (q (w 0x3c7a225c6751d79 0x14d4356448f871a 0x19061e28be68923 0x39200cc4a30031) (w 0x1a1400d40e5822a 0x4562168cdc8037 0x2aba356c42d0a95 0x2d3a374c3ed0246)) (q (w 0xdfa3e5c50500d2 0xdfe3e987d50f4e 0x3da23f3c3f3091d 0x3c44730804309da) (w 0xbe4191827a8fdb 0xc8e4b4865a84f7 0x1a5424287cb090d 0x20060c281e28f97))) (q (q (w 0x7cc1ae82dd04ad 0x14244f2435d8d46 0x1dd41ec8c1e903f 0x17762ee827487b3) (w 0x62e11b86830315 0x6f2410c54d143d 0x19cc50348239522 0x29c2412ce45140a)) (q (w 0x20ae50688278d02 0x1e6664b8dd90f31 0xe12416cb230a8d 0x3ca23aac7550ec6) (w 0x20be31284b70572 0x20c6535867314e1 0x2cea419c1510ea9 0x328241ec36b136a)))) (q (q (q (w 0x28e241fc77516b2 0x298a420c68b0ce6 0x21064208a370cfe 0x1bfc57a8f131ded) (w 0x312405b4297852e 0x1d6c3a687d2816f 0x278434289e4908f 0x76617681d89093)) (q (w 0x212e51d86791471 0x8045838a8f079d 0x213658389d0879f 0x213e20f83091609) (w 0x3682428c2530531 0x1a3442648578a22 0x25409781bc90bf 0x218e05981e6825f))) (q (q (w 0x1a76312869d1651 0x2cc0f384e501b9 0x10741a5842290cf 0x183402c89788697) (w 0xaf4115460d8d4e 0xa62435c2831de6 0x189478b42df85be 0x9343c18e9890eb)) (q (w 0x189410d8bdc90ef 0x7660ec8f109103 0x221e1dd83c11119 0x82443d84311601) (w 0x222e19483508413 0x221208ec11d17c5 0x1242b148919376 0x279a449c14306ee))))))) (q (q (q (q (q (q (w 0x13b4252489b9eda 0x2eac221866b0cce 0x1d743d387a50aa6 0x1a7c31287730ea6) (w 0x227e22184a4913b 0x122c24484290a51 0x228602c83808a53 0x36c2451c8dd0875)) (q (w 0x39ba456ca4f0a12 0x28da0fdc20103f6 0x22c65de8a3b0d12 0x18a0fdc32703f5) (w 0x14cc2af40638a1a 0x1fe441c8110916f 0x1ffc09f89a09177 0x22ec00e834e827f))) (q (q (w 0x232e00988ba918b 0x157a46bc5351e59 0x236e45d82430a6a 0x29820f0c14b03c1) (w 0x2a9451748e38af2 0x23be0a18ce891db 0x23ce1008bfb1ea9 0x252c47ac0ff1965)) (q (w 0x244247fc773079e 0x1b840464903982a 0x2363e987d50f4e 0x221c08081071009) (w 0x24163b884b6910f 0x242e01a88e31499 0x322a486c3271ea9 0x244e210842305ca)))) (q (q (q (w 0x21ee0ed810710f5 0x24661ab832b1a1d 0x249653d87e314ed 0x2a521e0c3c119f1) (w 0xfdc7b84927846e 0x1f346f586109253 0x21c59c47cd8b4a 0x1b6434c882e925b)) (q (w 0x11442d58528905f 0x1bcc24486110862 0x24be347806b0a16 0x24c63b985d70119) (w 0x139427180191e1d 0x1f4439a87530eb6 0x107c55a84090dc2 0x29a271c6fd1886))) (q (q (w 0x3a7a339c6730cfe 0x195a0b8c38f02e2 0x50449346578bae 0x21aa493c0710dc3) (w 0x1a945d587310db2 0x18441b88b9690d7 0x24ce2d285c70ba6 0x11e449ac7410ab9)) (q (w 0x29ac10089490c6e 0x1a8c34c86c11482 0xdc43ed89330e6a 0x184427c85d30b8e) (w 0x8b40f944798b4a 0x142c5358a4115da 0x11e41798d5502f6 0x171c2e98611094a))))) (q (q (q (q (w 0x11e638487db0b4a 0x175c23c81eb13d5 0x18467aa8a6a88f3 0x107c63b817b14d5) (w 0x123c1bb83f30ab6 0x310c5178327046e 0x266c4c788bd12c2 0x2834538882b0f22)) (q (w 0x249c4ff49338e5e 0x3bc4538872f141a 0x20ac3c8898f0aaa 0x311c74f49278e5e) (w 0x115c0eb89378282 0x3bc42be8a410cfe 0x249c0ebc9ff0aaa 0x14dc4be492794e2))) (q (q (w 0x181c2f584850df2 0x123c7c18c2b05b2 0x28bc22b82370546 0x1c242be8c431482) (w 0x220c47d89611526 0x266c4c78999117a 0x2834397882b0f22 0x1f6c538892702fa)) (q (w 0x1d5c80142a3924a 0x2a8447f8a2f026a 0x3d543e68325064e 0x35e453586ff03d6) (w 0xf544178c8b13d6 0x1f6c1dc83e707ca 0x155477883430ee6 0x123e3978a0d13fe)))) (q (q (q (w 0x27fc2aa8ef108f1 0x252223cc72f141a 0x1d74426860791ea 0x2b9c3e986c114d6) (w 0x251c24784790faa 0x220c40a8a8f1526 0x266c4c8898f1332 0x15f452086971c3a)) (q (w 0x1cbc50687730fb6 0x21aa23cc2a3124a 0xf941ea8c8b0dfe 0x1f6c23c831d15c2) (w 0x11e615189250686 0xd0c1dc882f0c21 0x3c54535448f8e5e 0xbcc6aa817b00d6))) (q (q (w 0x171c2e984a509c6 0x20542478931011a 0x3874193899b1106 0x310c5208a2f0d2e) (w 0x1c243b987db0afa 0x11e40be872f141a 0xa8e49287db0546 0x11e6295874118a5)) (q (w 0x219c0ef859f03cd 0xa8c53d448f8162 0x3894370898e8547 0x203c05344e38722) (w 0x29e0a0839109c6 0x211c41f87532025 0xfae1f08af707d6 0xf8405381891419)))))) (q (q (q (q (q (w 0x24bc6aa841e814f 0x174c25281f31482 0xdd41f583f30b8e 0x2a8446b822d089e) (w 0x2a5447d89470ac6 0x263c4cc88bd1526 0xf841c88e251336 0x7ce50f8b0313d6)) (q (w 0xa621f5c5ff0311 0x35bc3988e7f0dfe 0x1b64312869902f6 0xfac50681f314d6) (w 0x17fc0a080a714e2 0x2c0c4f581eb07c2 0x38fc51740a7943e 0x3bc44ff80a703e7))) (q (q (w 0x1f6c2aa8a1f124a 0x2902271c7e30546 0x25845fa859f8afa 0x283411b8e25131e) (w 0x184650f83e115e2 0x167a370c21106c1 0x287c1f086731856 0x258463b8f37046e)) (q (w 0x38944cd898f117a 0x1b845068391046e 0x100c2048d710ebe 0x1dcc30883f3156a) (w 0x192a201ca1f07c2 0x106c55a821f0aa2 0x31a40bd875b0ebe 0x100c53586d915ce)))) (q (q (q (w 0x100e50f83e10ee6 0x174455a875f0dc1 0x15461f0831d15e2 0xdc22e8c6291971) (w 0x5ec39885c70ba6 0x29ac36c869915ce 0xf842018a710ba2 0x100e3b98a1f0aa2)) (q (w 0x4cc484817b044d 0x28bc26d8d2d1ac6 0x24941f085510806 0x1dcc3ed87ab143e) (w 0x4ce53d84e30546 0x2832113c12b0569 0x35e464342a3871a 0x138e1648898856b))) (q (q (w 0x227a099c57f0265 0xbd66d182f50f4a 0x2e2c1bb87410645 0x4ce09988e28647) (w 0x15463258f570aa5 0xf546458d7908f9 0x1746095836288fb 0xbd21bfcc8b06fd)) (q (w 0x38bc14c42f58992 0x1d6c3d383f90556 0x322a155c6af0db2 0xaac634831d1c5e) (w 0x115c53842ab85ea 0x1326404884a85eb 0x4ce01a81331499 0x21f2308c31f050d))))) (q (q (q (q (w 0x322a339c883046e 0x175c4f547538616 0xfdc625888708f2 0x4cc3b981710282) (w 0x3d544ff817181fe 0x283434682011ca6 0x22f42aa8ef11126 0x2644547899b102a)) (q (w 0x1cbc3c7898f1526 0x24c223cc133064e 0x140c78247cd87ce 0x67476587ff0c26) (w 0x27ac2d28101020e 0x4cc5208931011a 0x3d5447783b90ee6 0x11e4506868d1ca6))) (q (q (w 0x251c4cd8815117a 0xc9c397878f1332 0x29ac038890b0266 0x3bc405389fe88f3) (w 0x29e38485550806 0x8a0f9ca1f03e6 0x1ffc101843100d2 0x16ac22884591202)) (q (w 0x3afc2dd81a1033e 0x26644a3899b0c1e 0x298423c81f28047 0x100e2dd86168343) (w 0x169430144798a06 0xd452886131a1e 0x1f344ff46038266 0x180c0ce817113d6)))) (q (q (q (w 0x2644547847711ae 0x26644a3898f1526 0x394c100868d0f16 0xd720b8c3b90266) (w 0x171c2e984a50032 0x29c477887cd011a 0x23bc1dc81710bca 0xdac19386731eaa)) (q (w 0x205445e87730aaa 0x1cbc4c789611336 0x1c4099868d0f16 0x29ac0d08a0d03e6) (w 0x13e45e2408d94c2 0x290423e899908ae 0x109421f889f0f1e 0x20bc2a88a711056))) (q (q (w 0x1d743d283e507c2 0x4cc6d18ae70eb6 0x24ca0b8c6d90ee6 0x11f40bd87390d32) (w 0x174c2e386d9094a 0x185c27c8a1f02e2 0x5c42d281330c26 0x29c20d0c999128e)) (q (w 0xdc40f9c41f0fce 0x147439a807108fa 0x12940f789cf1aaa 0x175c36c870913d6) (w 0x22f40b885d30b8e 0x4cc3c981a11336 0x87c14c4071943e 0x35bc0bd8d2d1ac2)))))))) (q (q (q (q (q (w 0xd0c05383e1145e 0x29c441787b682e3 0x5c403886810d2e 0xf8479440718ee6) (w 0x368c573875b07ca 0x1c450641a18db2 0x5c450f4071811a 0x298404680710e5e)) (q (w 0xee44798a6a80e3 0x2644547899b102a 0x1b0409987870f26 0x287a046ca0d143e) (w 0x1d745358a0d11fe 0xee43b9808d0f9e 0x4cc3c387931322 0x27ea046c07107c2))) (q (q (w 0x322c3a18329058e 0x287c53b82011eaa 0x17ac2f383b914d6 0x2644547899b102a) (w 0x215a0b8c1330f26 0xc9c1958aa1020e 0x3d540f583570e8a 0x29ac50f89eb0402)) (q (w 0x266c40a88830772 0x4cc3c9898f1526 0x26644a381710c26 0x28341f081330f26) (w 0x1e1c04685a50bae 0x1cbc15b408d80e2 0x181c1e7408d811a 0x5c654787730e5e)))) (q (q (q (w 0x26440b885d1143d 0x1b043ae875f0f16 0x4cc3ea87d314d6 0x31044ff41718ee6) (w 0x143c194c1eb139e 0x184c3078a7713d6 0x3494080881e86bb 0x127428888e1100e)) (q (w 0x341c25487411e0a 0x80442f89490c6e 0xf3e2f385eb151e 0x29dc778850f09cd) (w 0x6747aa441f8aaa 0x9441ff83271ca6 0x27ac50f81ef139e 0x205420f8ecb14d6))) (q (q (w 0x4cc3c3878b1336 0x1cbc50f42518bda 0x26644a3835d04a2 0x16943b981330f16) (w 0x1e1c50681710bae 0xf3c30b41719972 0x23cc42f819d0c26 0x266c40a88830e5e)) (q (w 0x263c5498991151e 0x9463c58999128e 0x236038808d02e1 0x167a0b8c07114ed) (w 0xf3e099835d915a 0x201c52084790939 0x23bc08381010afa 0x266c45e83271316))))) (q (q (q (q (w 0x107e3c98999128e 0x287c20f807b145d 0x155477883e11916 0x17ac34983b90266) (w 0xf842f8441f8bce 0xf3c20f89fc88fb 0x107e57484da879f 0x1eac1e7872f0722)) (q (w 0x5c65068171006a 0x321a1e7c8d71175 0x7ac4e789ff1996 0xf541f289eb03de) (w 0xd720b8c17107ce 0x273a1eac1330bda 0x136e53b8c131b7e 0x1b043728ab5109e))) (q (q (w 0x8e43ff44e78faa 0x443a085350cb6 0x119c007856114e2 0x1bbc27b844f08ca) (w 0x1e9c3e886c10e32 0xbcc665813501ea 0x2ad468281e703ca 0x27fc4e780b30266)) (q (w 0x1d6c15d864a83cb 0x1b9418a87d101b6 0x273c21f80b303ca 0x143c2f28f051482) (w 0x129427c85070a12 0x171c2e98ecb0c26 0xf544ff84e70b4a 0x2a4c4b089471306)))) (q (q (q (w 0x1e3c4c78999132e 0x1ee43b981330e5e 0x89c50f40db94ee 0x36e50680db03cb) (w 0x213c1f98c1511d9 0x1b0437289ff09b6 0x89e09987d509ce 0x175c4f581ef0651)) (q (w 0x266c45e8773044e 0x1cbc3c789971306 0x28343dc80db03ca 0x234038813302e2) (w 0x2362be89f080e3 0x27e206dc3090841 0x28ac64581eb00f6 0x36a03dc3e713ca))) (q (q (w 0x7ac2f087af182a 0x322c1f283e7037e 0x5c60a88c9081b7 0x17820f2c2551ca9) (w 0xd2c656901f0bae 0x1c453042278ee6 0x154c2be8cfa80e3 0x38e40de8e110eba)) (q (w 0xf9c2eb8773024a 0xca628384028473 0x4e64d08139027d 0x26644a38e850045) (w 0x47 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,911162558709700142109169156143),(2,767611684168205080676144578579),(3,220453289377796),(12,999912927401312391),(13,54709354136824269641654364),(17,18933234708973157169548025100777322548365817283236721556955154),(18,103366240837765),(21,8154397711225463095432),(26,16979255381),(31,76472675441738631336927380),(32,1157518019946799189),(33,72846303991423745291264150),(40,74357793388417197140197542),(41,999899734738272415),(42,999908531435200647),(43,999903582089371783),(49,99136086640974748803276807),(56,77380587516760990008942679),(61,633901773527493723332970725409),(69,9445872508951535886524),(70,117108592148510),(71,125906229543069),(73,12101532538946816909380),(76,76473413518672111051448468),(77,76472675441731484377055366),(82,113945723002602888676941831),(83,5192923329040345520695290395811892),(84,10847144917140509089798),(85,222855504012178968679329153063),(90,609136323133382041685091147919),(91,1080990369707925609),(92,125906363785349),(93,6936750483770103275675),(94,113260906021007),(97,1035923583082487951),(98,980482665408468304117811626012),(100,56825859963044686034272388),(102,66497856815772078137598100),(103,9187518997881305768086),(104,574468258824028433212132106404),(105,1031434827734524040),(107,92919404068999),(109,77380587359071223725432863),(114,999920074226901139),(115,846777346602295444),(116,8486322024707429556361),(118,633901773564598946642567602352),(119,1085493417432424617),(125,9187550532977523703905),(138,5192923292768438699446070352977961),(140,117107988676740),(141,1098981675319402643),(142,8117526762517597233299),(143,959366236768223379),(144,990895282651799685),(148,14295408774),(150,815244451958202516),(151,8117526762517462917253),(153,16979599447),(156,119998505593084561550729220),(173,959367336615452819),(175,100616656642183),(179,9445777926759606821033),(183,85839452097665674579779604),(184,12282282143),(185,8892371100950437871782),(186,1121523316177813670),(188,1153024870042558621),(189,9445872508951535780017),(190,140754468282527),(196,123159597981865),(197,255041945254959779763485745174),(198,87421308944516),(199,11363748325148357730340),(203,27203967239142594794635270),(204,61151911484967872861376903478199828521),(205,12617964804669589348371),(208,633901773675301929082827800744),(211,15237452002731642806327),(212,6678482520200327110708),(213,1098977824813269020),(216,70126147101307335890870441),(217,70126146993207749419196552),(219,8117553768172308562060),(224,92918531563654),(230,113945095813304383760269319),(231,761165517469425716),(232,812120100794327292644841283621),(233,140754468397225),(235,42540427842160571486705919251693887541),(236,8855477612801408032937),(237,31133160660864922755940356),(240,127005875314835),(242,1040435979809603719),(249,767600204095740154101692276777),(250,14020102025498287898675),(251,7708078259142072883400009153159204),(253,421964591512936278575584771057992102723588),(260,7221300421399992346251369870688261),(261,29319956398883712532529156),(272,8707908163811694452869),(275,77380587467207651218956321),(280,93091309770781282659614765),(284,1139542662422634653),(286,40878608940755437874414784485063458950),(287,106389051217826614903824401),(289,1992383480595245744132),(291,139102516584605),(296,1471321446007158335353047043883857813140017940775626416157),(301,2596428234849711257023324615229513),(317,67102135271649454511538321),(318,73752924623199418436624551),(327,616563963369094323334083297414),(328,4575067281746162974748),(331,4888635188481643205678709427503273),(334,107599010140684363212816420),(336,1040457421158785193),(337,92362802389045),(339,104465886945415),(341,633901773564598946642433581225),(343,1085491216597115037),(346,1153054008241651871),(347,16980090932),(351,6288235297788053273067978110517266),(353,1067474069576982676),(358,76472675441731484377055377),(359,59485062437019941876668318301548847148),(361,85768417288277),(365,255033179546521786635035754500),(367,105015844151468),(368,135802303709236),(369,9002857884217687482516),(376,140749636362385),(378,126449676263495),(380,105015642783903),(381,1031433178601300070),(384,11363739317949035880468),(386,7674633757517367353480),(390,8892267488468435869832),(401,2109625640724585885447466298687510),(404,106390195001530326393815069),(408,8523413686082799534249),(409,8892407130296810021038),(416,9335092937277245415574),(418,99135754550044025355288644),(419,99135754523020228232028167),(420,15237573608719084118071),(428,609139345669368582630597296297),(429,87421107634308),(430,527401146826420691168844513312),(431,103366241058964),(436,103915728478365),(438,140754468110388),(439,140749770662045),(440,1085498917339742412),(445,1031423832416747653),(447,9445872510601608790190),(448,104465886920854),(452,1107989974220185750),(453,99136086640987943144169477),(461,1107989424464371881),(462,7895873071065839951926),(464,9076843046385531273315),(465,9003096605238333579460),(466,140745004990492),(467,126035017979635242799374362),(470,114852675792889672456642605),(471,136346421878869),(473,9076897086833086128283),(475,1108016912255041711),(480,2324564502004818493469),(485,5192923329041046992430379384152233),(487,6936816843473492813817582807203844),(489,12685000861),(491,1085481870748164238),(492,1139536062601142440),(493,140754468282398),(500,12685058222),(501,117110136447073),(503,4575067281746162917404),(504,1153058410180960425),(508,9335097462319832473769),(509,174826577117214),(511,12818235422),(517,74357830281905344559308966),(518,99136086609449551411879953),(520,1098983324721258673),(527,68175358509108),(537,12618009843415648755743),(538,851279846046834831),(542,8781695141205171814550),(544,9445818463007429484711),(549,13208364209366677250121),(550,37783101318059662709833774),(564,8781695141207319584934),(570,1035941177416278183),(572,106390194929461736971173917),(574,139100904914972),(576,21270183488804078437557643516723036198),(583,4543789646985258791548028705710216),(584,15827698258648691277843),(588,139100368961693),(589,9335151509363181977757),(590,224306412503116),(597,732910979636485129960335679496),(603,9003096605238333579428),(612,1080990367828877417),(618,13208337187768711651407),(621,911196409776455573437500104745),(624,124825649582289029129879566),(625,4132331908230315040784),(629,2039904),(634,12618284568490610958391),(648,6937316976387409642887842747416583),(649,604184865318429938479321612437),(651,1040432130780553366),(652,106390194929471083222663185),(656,8892253978219175354504),(657,9482734440012236267686),(658,59849059699060278362177552),(660,446467747412962693443273722701300155613188),(667,556753465871342752221904164399698978062342),(668,107598235323386772274356229),(678,85767611654165),(711,139103053660317),(712,1531276106215890964),(713,4949482416688578056022604863799428),(714,139100368904339),(715,124826092304153396034289690),(716,8265145769249046364316),(717,138547123134561),(719,1744968),(721,1139531116677685405),(727,267426484283635825972804730953),(736,95668518682676),(738,70126110063686956488917124),(741,27203708975707367282163756),(743,3925396715387974745961981480838976932835557382),(744,1098995419684708530),(748,99136086609449551411879943),(750,18777455051243149505071527548124692488),(751,1135030266232471708),(752,711654512695975969),(753,3088737),(761,500916914047723784443424059446009968771076),(762,41875631369449486008200261808541991044),(764,37480722248671019093557292),(773,34156250045217882449068076),(774,616563963369094323335022846103),(776,8892375571561427640456),(780,61149538698094953295404762269770973253),(781,1107986125795221654),(782,93089501971846011145265193),(783,1032467684651535479699652378629),(784,215426352508435134311181918215),(785,2039880),(787,1080973868241920017),(789,31133566520768538924982345),(790,76171182140357686848725125),(791,30225285519868054475153412),(794,316941969976585268889523978260),(796,6936718951975306297477),(797,110510986133639),(799,732891938021731965830582026247),(800,126035239624304647532355613),(803,1062977070777794724),(806,13134545706772720951337),(808,114852675792873177366437948),(809,98967322140813),(810,37782363340203724858834988),(811,9445872510599729324189),(816,75264709141079201391853767),(817,131404995559591),(820,8892375605650314944687),(822,125906229469331),(827,107598198429891477224464425),(846,1040457422299799716),(854,12544240880419607224340),(856,38690238296525518076616724),(860,283760314582097950),(874,886458763716739079472035536943),(879,6287702976015152821523105821474838),(880,9002857884217955950761),(884,139104798285981),(889,99135754568056224505733137),(896,33853944789819433645621292),(902,54708505568571484302647369),(903,89466672481053505231388713),(905,1107986125593821331),(909,1153058410315186405),(919,92367097372725),(931,134152365252660),(937,139104395698353),(938,124807321936022),(944,1022438075987951764),(963,1080989266169765993),(972,1080973873006977129),(976,93089354384378223936118804),(977,140749300940957),(982,1040435980078080166),(984,2515298594319336799028898450448412),(985,1044937379474096264),(986,125355600846953),(988,131952670613609),(993,8855464099249048592480),(995,636377653827673173427274530994),(997,54500639962319547246204854383296004102),(1004,134152566751389),(1010,1040457420286369940),(1014,72846304058985437424181417),(1020,213856219611140),(1021,36573843218337834285187080),(1022,216055242866692),(1023,218254266122244),(1024,8191340761509711290518),(1025,213858904293420),(1026,222652312633348),(1027,224851335888900),(1029,1032480683002335199981673553940),(1030,316950432383504056055876722708),(1032,93394242494713510052200468),(1033,216057927548972),(1034,3547445),(1035,9187541525778134745284),(1038,3252489),(1040,98966516178965),(1041,66498188942740944655122576),(1042,1035953269896061033),(1043,126451958226985),(1044,3350797),(1045,126455112474729),(1046,1697907642758479940),(1048,126459139006569),(1049,124807321936031),(1050,3547409),(1051,128452426897000134244352014),(1053,3252501),(1054,1139511323186765975),(1056,1035953272043544681),(1060,8855464061865653248028),(1064,1040433780786299047),(1065,3350811),(1066,3547421),(1072,3318049),(1073,8191286718314182787217),(1076,3252517),(1079,3350821),(1081,3252519),(1082,9003074084491282948260),(1083,574474002033391393988452622470),(1084,3350823),(1085,3434454973692216469516878115993563922149122066),(1087,105015844151461),(1088,8560329707623531487365),(1089,3547433),(1090,126941269622481847775969294),(1092,217707194990636),(1093,11363464597822077575188),(1094,222105241501740),(1095,224854020571180),(1096,571735523511410961714212548309211020648462),(1097,846844682090599971607034609671),(1098,213861052039244),(1099,216060075294796),(1100,4132331908230449299472),(1101,500916914270852575423036924144843613667406),(1102,5132071145447509560596275303620756),(1103,1031444175731146949),(1104,896320791733649543),(1105,14315123807345938309124),(1106,220458121805900),(1107,222657145061452),(1108,218259904036963),(1109,224307217989731),(1110,316949224232501754410870177824),(1111,109958746873937),(1112,1080989268317118505),(1115,1540282755714834454),(1116,113944653082425120482689044),(1117,3099179116718851145732),(1118,3547447),(1119,216060880781411),(1120,222108194734179),(1121,1783487578738401321),(1122,51176981708695699478412488375395303430),(1124,30226798351064124178899015),(1125,3099179116718851170310),(1126,3350845),(1131,1540282755446136851),(1132,1121499673590669445),(1133,56826403581734853093909161257746874372),(1135,3219781),(1136,3252549),(1137,1744992),(1138,3318085),(1140,3252551),(1143,93694961005834405560000519),(1144,3318097),(1145,7221300422609028972433430093930537),(1147,1040432131183132807),(1148,3481929),(1149,3514697),(1150,1878068121400131634),(1152,217709342736460),(1153,127005875339414),(1154,9335137998565105508516),(1155,3318111),(1158,93091014622876103441031209),(1159,1783494178157273166),(1160,1040435979809554582),(1161,140754468339879),(1163,3505286745255513260062),(1164,419241834482193342702911303181565975363590),(1166,309515538334606165947242061853),(1168,31133566489239492302766102),(1170,136355549028449),(1172,2068961777548874065597864459100166),(1173,38690090803656415806824470),(1174,132504641413286),(1178,1540285504695230534),(1179,299612925046751744395705753631),(1180,7221300422609028972431230869250068),(1187,3514721),(1188,107598382910851808959569961),(1189,1032473428561865710277509947433),(1190,1026930674324283433),(1191,73752887527039391577047177),(1192,316950433158339364745715818537),(1195,15385147564608570695757),(1196,8560329705973257527462),(1197,1040435979809603759),(1200,3383655),(1202,86321730297989),(1203,38690238463192242145689656),(1212,8560329705973257527465),(1215,2596457951153642108186761668198448),(1216,38690090848700107722194961),(1217,3481969),(1218,2109620692288900960889202582781972),(1219,1860053722890649650),(1221,38690090808141321588875284),(1222,1031423831812767891),(1225,963870386419851397),(1232,119998505593084561550655492),(1234,125357748035653),(1237,936835043887792261),(1241,9002835366219214913669),(1245,111225898279992691584786471),(1265,38690090808152317913235464),(1267,500916914270852575423036924143193675120716),(1289,81919253839900),(1305,1080989268317249641),(1316,9076843046387410083975),(1319,13872528070709923618872),(1320,12987084341976450572320),(1331,240187571441019956135555612716),(1343,12618036868861838114889),(1344,12618036870511105556559),(1345,80274080735366),(1347,779213455781740692),(1348,940937193274485744606053572676),(1349,316950433158339382339848183844),(1351,3416421),(1353,3383639),(1354,124825059254940277282226198),(1355,3416445),(1356,316950432973853927203907534880),(1357,316950433490412303613394911264),(1359,1071984270166614182),(1360,1540282755446104086),(1361,11437260579666835972118),(1362,93694961032856553415680031),(1363,12544348973408069525524),(1364,12147925126),(1365,10671546500),(1367,135802303979668),(1370,12819202207),(1373,17249017952),(1378,36572293687334791633207316),(1379,107598235323379625314820132),(1380,3416405),(1382,15200554017583746646048),(1383,11363739315200122454036),(1389,41211057936378048911392574108870181030),(1390,12483698857),(1391,11437233557518980341775),(1394,33618462934173007156589112520428388938270955143200),(1395,9445872508951536042172),(1396,9999908916),(1397,3320765255823988736044),(1398,732891939054749636707565772838),(1399,1098995419684708499),(1402,1085494515534733448),(1404,131956697145449),(1405,4722911448664683872276),(1411,3416373),(1412,12580949705037439074324),(1413,210474592166826171374978236436),(1415,257522057164249056065618214932),(1416,100617327526020),(1418,855784546259771542),(1419,140749770719389),(1420,9003002016999425859732),(1421,3514709),(1422,1085495064887853192),(1424,3449209),(1426,116010759012502),(1429,187475323461736),(1430,1044934630963486856),(1431,140753663148201),(1432,14429642884),(1433,968374537145335958),(1434,100615448477828),(1435,12282159236),(1437,10134519862),(1438,140754468339869),(1439,38690238458679296669671484),(1440,12617900199),(1442,10537312390),(1443,67707742001203571594543246),(1445,11363568181163262910484),(1446,3449161),(1448,9003042535651304448173),(1449,623995533130310267332200071364),(1453,13023977845518911635516),(1454,316950433490362761267774980128),(1455,77681158607051135160295560),(1456,623994323909329235074650570885),(1457,11363464596172743024676),(1458,178676679950412),(1459,940942028977764200924332826669),(1460,1121496924677243028),(1461,2793801),(1463,11437260579666835972134),(1466,1540298698834763846),(1467,732894659137843769623208861734),(1469,12544222866021097578525),(1471,140753663090845),(1473,8855464076159572877366),(1474,1540282755446382662),(1475,2596457943597154687253586328682518),(1478,140749300818077),(1479,2039892),(1480,12544240884268099321929),(1481,1153058410315186357),(1485,8855464086055177527368),(1487,114852675792889671047553093),(1488,8855464076159304409142),(1489,1098981675453816996),(1491,14020102025497214083132),(1492,126035239624311246548402236),(1493,1040433780048076967),(1494,99136086609449551411879944),(1495,31131979875570177766735876),(1497,99136086640987943144570948),(1499,316950433490340239421481648148),(1500,940937193274485744606053572628),(1503,1026918033095172228),(1504,99136086627470547662479430),(1505,126033652947593186630729748),(1507,125357748330601),(1509,38690238296523319187750941),(1511,900799097895395409),(1513,1121500773102272671),(1514,12544222866021097775172),(1516,6715317457704702353462),(1517,11437233557519181594646),(1518,8560320698775009263749),(1522,14020102025497213894707),(1524,8892267487367984693388),(1525,75566940623001156706558099),(1529,1843320),(1530,13208332683068834390054),(1532,17249017968),(1535,9731907624),(1537,30829305680793252013326340),(1539,13208364209916567248966),(1540,140750240522385),(1542,8412616117600708796470),(1544,12544348966810663755796),(1545,131951059410985),(1546,12819292332),(1548,881516070503235676836121051156),(1550,9003074083391569174565),(1551,9003038032051945513128),(1552,1107994922022486151),(1554,13208337187768912715823),(1555,131957435981998),(1556,8117414164280978415764),(1557,124825428261900238379884582),(1558,31133234447846165530722324),(1559,140753663131807),(1560,16712114228),(1561,74357424264358147099336872),(1562,100067638190121),(1563,3481957),(1566,140750240473255),(1569,16980517047),(1576,9076694401208206639236),(1578,1040435979809628310),(1581,999899734335545494),(1582,38690090808162764548907028),(1583,100063678767145),(1584,124807187701924),(1585,1035937873579024425),(1586,140749770711190),(1587,99136086640974748669059080),(1588,9445872513900143747260),(1589,124806717800596),(1590,8855401035659521876039),(1591,1135037413527888044),(1592,73752924623199418436657316),(1593,99135754491495030840434705),(1594,132503836205233),(1599,9298239956233342033961),(1600,792725353370058887),(1601,8855337954475728314409),(1602,8855464055267173736489),(1604,1121500773102297223),(1605,16980091054),(1606,12544348966810663952413),(1607,1135011022027219100),(1608,100616455315606),(1609,139101040255119),(1610,30226466255621554296102916),(1611,1080973869852729385),(1612,140753663074477),(1613,9261364533069014925476),(1614,8412616116501197168692),(1618,125355601207437),(1619,1121500773102297238),(1620,1153058409375260853),(1621,64986515114354796263473287),(1622,140750106321041),(1626,860283745827127432),(1627,1098981675319574661),(1630,1026941673467609245),(1631,1032480683002407281767987511332),(1632,3136320334185749331972),(1633,99136086640987943144554504),(1634,1032498818955718821412696924228),(1637,12483698833),(1638,1837530776884428881),(1640,106390194929469984516341791),(1641,12544276913065118244884),(1643,118209782390943),(1644,1531277205727518788),(1647,106390194929469434357874719),(1653,103366375375007),(1654,106390195001530326931054624),(1655,2250764014361342476316),(1657,9298276037813631156400),(1659,283758665448914974),(1660,283760314716356638),(1662,14020102025497213894715),(1663,14020102025497213886493),(1667,107598382910851807147368453),(1668,33853465129440271045066768),(1670,1153060606586691772),(1672,1098981675453816980),(1673,11437233557518913232918),(1674,93693817303195487094300710),(1675,14020102025497213804589),(1676,13208337187768711176199),(1679,108202698242201286787850313),(1681,139100503318676),(1685,13134568226422474448964),(1687,1157525168114761782),(1692,17249050736),(1693,17247993968),(1701,89464347826477860678443013),(1702,968378385771700374),(1703,113945095673674101466365960),(1704,13909313449923613081608),(1706,11879186448),(1707,316949224121852820115484622904),(1708,114860497225889371577262157),(1709,33853944789827131569438764),(1710,14020102025497214148668),(1714,89466672332408328242364424),(1718,995412079304810661),(1721,61151911484967872861376903478065365038),(1722,911162559152462532826010091568),(1723,2656412220204165152772),(1724,16174760113),(1726,14020102025498287898715),(1727,609136625549358428175966994566),(1728,76473782561661418051313829),(1731,37783101282034714451451940),(1732,7140220307840622786017830919241760),(1733,107599010100150317097787465),(1734,277331515718200808123054522372),(1737,1765472634030112814),(1738,106390194929463386641268767),(1739,1107986125593895081),(1741,194072393228392),(1742,37783396443450693290524704),(1743,13909421545661928276000),(1744,1992383480595044417540),(1746,448172984459766337160885215305),(1748,99135754586077220420763656),(1750,316941969976585269989035212822),(1751,37783396443450693290033181),(1753,38690090808161665171456032),(1755,316950432568012046783616614432),(1756,1693422187489140809),(1757,4464621025928227135520),(1758,14610226678178284904519),(1759,911162558709718157058575302673),(1760,13208377720165357969481),(1761,99515802632324),(1762,316949223900460361084903358493),(1765,30225949719762040749342724),(1766,73752887527039391577047172),(1769,76473782561666368001245357),(1770,959370086871089300),(1771,73753367372096930460377261),(1773,1153058410180968679),(1774,1153058410181042407),(1778,1121526065091354820),(1780,9187519006128649724039),(1783,1153058410180960485),(1785,104466222629009),(1788,12544240884268099248148),(1790,1153024870847832212),(1791,3088695),(1792,12580949705037439189012),(1794,316941969902775772943858507798),(1795,316941969902775772945469136925),(1796,1031427680908943508),(1797,93090424327065744601137181),(1798,1067452079008948356),(1800,9335178530960543547549),(1801,92918800089233),(1802,1121499673456427156),(1803,1044931881915957383),(1804,103365905580191),(1805,1085495064887869575),(1806,1693419985244168233),(1807,11363464596172743024660),(1808,9445818463007429755049),(1809,118209647952019),(1813,140750106206353),(1814,2597141),(1816,120958427046042),(1821,1040432131183288470),(1822,117110136520868),(1824,9335178535360133562461),(1827,30829748465705265861550086),(1829,1031424932129874068),(1831,131957436039345),(1833,38690090794627773793378324),(1834,1040435979809603750),(1835,589329584920792349826102902918),(1840,1040457421293019305),(1841,1842018980395655174),(1842,911162558709727164257830248496),(1843,114852675792889671047356461),(1844,106390194929471082820001809),(1845,74961665921338909268279441),(1848,1032480683002335197782448947245),(1849,113944468601473584639393799),(1852,107598235323386772274618404),(1853,933445479859576859776057573412),(1856,15089760920264280948740),(1857,1256566424953634897),(1859,8560104498502420471974),(1862,125906632220841),(1866,92918800089223),(1867,1157563659344150641),(1869,13872514559911041368105),(1870,1693422187489009720),(1871,1693419987324559413),(1875,74961665921338910543364244),(1878,12101681162682389569604),(1880,1837521980522930254),(1882,11437256077716543168550),(1883,16712130662),(1885,108202919607636519910301769),(1887,513186355233304162831088211282757472034886),(1890,1044935730206638215),(1893,38690090808161665037238304),(1894,13909124285543915864086),(1895,1646678),(1896,12618036865013211799574),(1899,11437373169657520111635),(1901,1648378493358686247),(1907,99135754568063921825587268),(1908,316950433453500801066056523793),(1910,5192923329947888899567644306800796),(1911,93091014604860055328464916),(1912,117658348167263),(1916,118211661512887),(1917,51177306227249357905139280328783970310),(1918,7708078274858219367491010839379988),(1922,1783478785128718412),(1926,309519165702428380786294431785),(1928,1071983720276615337),(1929,963883583378350217),(1930,732891939054749636707565772808),(1932,30830929165428868883472390),(1933,1108003718115508390),(1938,99135754595085519656919108),(1940,604186074354943536044875022504),(1941,92919269867653),(1943,15100870713),(1945,104465886920863),(1946,1107989974220185766),(1949,118208171507848),(1950,31131795439656287464644612),(1954,14020102025498287890517),(1955,118210252169382),(1956,135802303979684),(1958,15237474523479968129046),(1961,2596457951153457609214229641576521),(1962,93091014622876103306788905),(1966,11363757331797856657444),(1968,7140220307840622786016731407319048),(1969,143617668984422448746939432964),(1970,14020102025498287923291),(1971,14020102025498287628341),(1973,111225898279995991730552877),(1975,106390194929466135487815712),(1982,936859235224002702),(1983,911162558709700129463644586031),(1984,14647106637931078631428),(1985,108211478896886720403791879),(1987,51509329277412895980907786528712867844),(1988,911162558709700129463510368301),(1989,9076798001593164652694),(1990,74357129229057799958372487),(1991,14647097629632178044934),(1994,111225898279992692591681584),(1999,15089828495700107870212),(2006,38690238458672699532607544),(2012,855784546662269030),(2035,111225898279994892218916935),(2036,74357498236005667501957255),(2038,1843272),(2049,1107986125593870486),(2050,111229919737759704090796103),(2074,61150491679155904760929236365452058632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fe2ff87eb00e1 0x17fc038835d1a71 0x34e4038434b8266 0x67c1ab435d8bfe) (w 0x24644a543d58346 0x3a0a201c2011eaa 0xcac55081450b2e 0x3bbc729873f0e8a)) (q (w 0xec201819d032a 0x142438a8aed04ea 0xf5430782510a0e 0x266c40a88830402) (w 0x251c4c78a931322 0x7ac0c987931332 0x2ba446b8022832b 0x1eac4c78a93083e))) (q (q (w 0x4cc3c38773006a 0x1f5c15e8e188047 0x654011859e87ab 0xd4506834b06ba) (w 0x4cc09f87870f26 0x8c284859e8047 0xa546f9402386ba 0x8e0118a6a832b)) (q (w 0x3d5416386c70b95 0xd761dc8c8b11e6 0x106411682f316ed 0x28bc1ff81510702) (w 0x41c47787fe8807 0x119e72983270202 0x119c778835d0805 0x220c45e85551202)))) (q (q (q (w 0x2644547899b102a 0x179c2f581330f26 0xd763d58d3b0bda 0x2b942d282f307a9) (w 0xd7c284875f0c2e 0x287c1f0859f0ba2 0xd42aa8ef115d2 0xca41ae87730266)) (q (w 0x265c4c18999128e 0x1eac69d81330f26 0xd74362825087ab 0x34ec0c98133006a) (w 0x1c41ea86050f56 0x1cc0b642518bfe 0x87409a800f06bb 0x37cc1f98ab506ea))) (q (q (w 0xf641af83250672 0x107c4e783e10ba2 0x1eac7788ae9143e 0x9443b980350aaa) (w 0x22f450683d503de 0x4fc3c387931336 0x17fc03880230266 0x8e44f5402394d6)) (q (w 0x8e011813f04a3 0x224a09fc8d71f3d 0x22f4403813f1542 0x263c54988d71336) (w 0x141c2dd860e827f 0x100e29a856087ab 0x2eb424280690875 0xa2c2fc44678a12))))) (q (q (q (q (w 0x119c22b81990df6 0x225444b88dd12ea 0x167c233c50913ce 0x23ec4cb89831a76) (w 0x119a273c7931332 0x265c4c1899911f6 0x179c27344678f26 0xd43d5834b0bd6)) (q (w 0x8c31485ff00e2 0x37ca1a5c133141a 0x27ac26d83ff07ce 0x204c3fe83951dae) (w 0x98c22b819912ea 0x3d84242834700d2 0xca438485ed092e 0x1c7c17e82f7095e))) (q (q (w 0x34ec2838617096a 0x167c09987ab14a2 0x23ec4a389830696 0x266c4cc8997117a) (w 0x17fc03881330f26 0x15f43cc4329941a 0xca43498d3a868f 0x17fc03887ab141a)) (q (w 0x101c0ca89108653 0x1d141a88ae8832b 0x119c228855d1d7e 0xf542d581a3033e) (w 0x263c549899b102a 0x251c284860f0b4a 0x25da1a5c7931332 0x330c0cc80691342)))) (q (q (q (w 0x154c2338425096a 0x2a4c29585330ab2 0x265c4c188fb131e 0x169475f845708a2) (w 0x26644a385090c1e 0x22fc42d44e78f26 0x50419381f111fa 0x13dc4818a2e89ef)) (q (w 0x29c44f580c1012e 0x307413a44f7826a 0x136c0358c730d82 0x90a26dcc13139e) (w 0x1a41a98139027e 0x330c4be897704ce 0x1b0425781990e3e 0x1e6c2c687d708ce))) (q (q (w 0x157c26d84f70e7e 0x115c538862509ce 0x3afc50f845108b2 0xf9c0928247037a) (w 0xd43d5834b13d6 0x220c4c886290ee6 0x263c549899b102a 0x16944cb898311f6)) (q (w 0x26644a385090c1e 0x1af209cc1330f26 0x7e432586470c4a 0x1c7c13a84250d82) (w 0x11dc17f806b18e6 0x8c09c8d38827f 0x1c43f58a0d0652 0x196c0cc41398bfe)))))) (q (q (q (q (q (w 0x1ff438f897504c6 0x121403480650962 0x1d0429a8557175a 0xf842e842478bd6) (w 0x4043378a1f0eb2 0x14dc0bb8491045a 0x25d44be88130ffa 0x66481a82fd0dde)) (q (w 0x12c4215871f0e2e 0x23ec3b981331986 0xf041a7417794e2 0xdd41bb822f04c2) (w 0xd2e40a88bd064e 0xcdc1ba83f31be5 0x287c1f085d1064a 0x26643b981770696))) (q (q (w 0x260c4cd8883117a 0x5de0998793132e 0xffc0a883410329 0x11643128177145e) (w 0x3b442b08a71089e 0x4cc3c9898f1526 0xd3c08981ae82ef 0xcb475a8373073e)) (q (w 0x1fe43ff88391186 0xd4a089c71f0276 0x107c1218da101d6 0x1c7c13382630226) (w 0x1a403284b30962 0x5dc2ad8bad090a 0x266c42a8815117a 0x91c2aa8ef10bda)))) (q (q (q (w 0x18a42f585e708ce 0x265c4c187ab006a 0x263c4b0899911f6 0x172075c1330f26) (w 0x1cc0a7805500ae 0xb3400784090162 0xf9c092812f01ca 0x273c07589eb0bae)) (q (w 0x18147788d3b027e 0x1fac09c85e50c12 0x1e243b985550f56 0xca401185ff00e2) (w 0x266447d899b1106 0x4cc3c989971306 0xd1a011c59f141a 0x8c2ff80710fd6))) (q (q (w 0x156039800e8047 0xe4439787ab083d 0x8e01a8023141a 0x15e39b86ff06fd) (w 0x15a02ec1ef139d 0x185430984f90b4a 0x1fac0eb40578fd6 0x1fac011817d0046)) (q (w 0x29e3f580a680e3 0x27fa038c07114e1 0x5f402b80e583d6 0x3ae03886a513d6) (w 0x2cf43b98133014e 0x251c01187eb063a 0x44e09987931332 0x27aa097c8ad14ed))))) (q (q (q (q (w 0x4e60be80e581ca 0x24da097c133025d 0x29c44ff85ab10f6 0x20540be8a6b13d6) (w 0x263c54988d71336 0x8e409c861314a2 0x26644a380230226 0x5de19381330f26)) (q (w 0x27ac26885ab1e31 0x5dc4ff864f126e 0x266c45e83271126 0x184c528898f1526) (w 0x4e430a812f02fa 0x1e4c4cc89470472 0x287c01181130266 0x4e601185ff0312))) (q (q (w 0x183c0d1819f1315 0x26644a388ad0a12 0x287c2cf81778f26 0x1eac09c8d3b04a2) (w 0x17fc0c481130266 0x41c10441398046 0x1dcc09980ea835f 0x8c3f5831d167a)) (q (w 0x4cc3c98999128e 0x3ac6218a0e81d7 0x4e401185ff0312 0x75e097859e81d7) (w 0x914104cc8b0831 0x27fc4e78f330636 0x28bc0f581ef07fe 0x75e01181d704a2)))) (q (q (q (w 0x3742118c930841 0x89a11cc31b0106 0x27ba03dca2b00f6 0x36e06d817d03a6) (w 0x5f406d8e2b0bc1 0x20c247820881b7 0x54420381d38636 0x7ac0f789f91396)) (q (w 0x17fc3d589e51a5e 0x157402381448413 0x1d141958aa1108a 0x67c2d58351114a) (w 0x11e1ea81eb0346 0x3ae09c80eb03ad 0x262a09cc01d1175 0x20f47094145918a))) (q (q (w 0x28bc4e78a1f15d2 0x89e1c588ba83af 0x1c1a121c7eb1c41 0x20c1eb83050166) (w 0x5dc53b42478e66 0x92464541778266 0x287a131c1b3050e 0x8c2ff818902ee)) (q (w 0x34ec32b41778226 0x99e3b987ab13ca 0x99c284889b0c1d 0x90443c897d0df6) (w 0xb44299845708a2 0x2a842b183750092 0x1eac0a08a950abe 0x18a4549825d0266))))))) (q (q (q (q (q (q (w 0x474795800e8483 0xc1606680d7023b 0x27e42eb812507ce 0xc121a0c9e50653) (w 0xee44ff89eb024a 0x89c30783010b4a 0x205401a83410a12 0x44c12088d711f6)) (q (w 0x265c4c180eb02ee 0x224c0118999128e 0x22f44c78a93064e 0x89e09987931336) (w 0x35c2eb80cd0239 0x11f470489d513da 0x90401a82271426 0x260c07581770226))) (q (q (w 0x22f44cc8947132e 0x4cc3c9898f1336 0x13e412141138046 0x1e4c4cc89470c2a) (w 0x47636c86af0266 0x4740bbc7eb01b5 0x64c08980eb0046 0x36e10480da844f)) (q (w 0x1d142ae8451008d 0x2a4c4cd881506a2 0x183c0d1819f131e 0x1e4c4cc89470a12) (w 0x8c01a81d6808f 0x4bc0f780db008e 0x8c2aa8193044e 0x29c2023c1130266)))) (q (q (q (w 0x5da021ca2f0086 0x36e3f5831d167a 0x8c0758113023a 0x11c1338022823b) (w 0xbec517411d823a 0x93c07a8164825f 0x398407389f681eb 0x113c22b812e81cf)) (q (w 0x5960928ebf025f 0x142430785a513d6 0x11c0758773023a 0x1e4c4cc89470226) (w 0x11e2cf81330046 0x17fc0c480a71435 0x36ec023838f0046 0x310c11c89be814f))) (q (q (w 0x3ae28584f90fd6 0x3ac4e58d3b0471 0x8c28584f90f56 0x36ec4cc89470c2a) (w 0x29e05381330f16 0x17fc075c189143d 0x11c089c023071e 0x29c01180db023b)) (q (w 0x5dc0f5825082ef 0x82403d419f814e 0x74c61589c880f7 0x544799822d049a) (w 0x27fc2ff8555080e 0x263c08e81a3945e 0x67c09980230f16 0x5dc12880a703de))))) (q (q (q (q (w 0x1abc3f582aa823b 0x91a0cfc0230db2 0xc6c13141d3863e 0x99a0ebc69f0106) (w 0x5dc01180a703d6 0x27ac2eb816482ef 0x7ac3c581770a12 0x44c01187730266)) (q (w 0x596023811d014e 0x1ee06d832900f5 0x26a06dc1ef0345 0x27bc05d80d70526) (w 0x6e4227845701ce 0x27ac09283e71d7e 0x142430785a501b6 0x263c4cc894700f6))) (q (q (w 0x1dcc09985550f16 0x47405381130046 0x11e2cf8165008e 0x1ffa03dc13b1f01) (w 0x262c08085290076 0xddc1ba82d10782 0x17ac23c8f0500f6 0x6bc19385ed0bce)) (q (w 0x2a3c4cd8815117a 0x26644a388fb1322 0x1fac1ed409b8f16 0x155477840a78046) (w 0x1eac69d817c8177 0xe3c04d8a6a81b7 0x36c28482510266 0x11c2f680a70176)))) (q (q (q (w 0x8c2ff80eb0046 0x225c16a8d928137 0x26a053c44b17ea 0x5c21d40bb833e) (w 0xdda06dc489090a 0x36c2ad84571db6 0x225c470897513ce 0x14242f385eb1e0a)) (q (w 0xf9c066816c81cf 0x17c4f585a5024a 0x14247b084790c2e 0x1eac7788a7701ce) (w 0x18a409980350aaa 0x23ec4a389830176 0x266c4cc8997117a 0x8c74f8327071e))) (q (q (w 0x1e4a04dc09b008e 0x26c07540bb8bc6 0x29c204dc0230bfe 0x3ccc116824d17ea) (w 0x3bc45178a6b07fe 0x15543c5898f12c2 0x11c2f680230266 0x3c12089c09b019b)) (q (w 0x121425780db11c2 0x1e2c4cc88fb1d96 0x142c0e989ce823b 0x10c22b811d09f2) (w 0xd435786d90fda 0x54431484770266 0x10e2aa8ef1145e 0x10c08e850914ed)))))) (q (q (q (q (q (w 0x4bc3148133006a 0x11c011809b0226 0x1ffc03d84028087 0x121421884291e0a) (w 0x258454984571f06 0x26e4cc88fb131e 0x206c3fe85350335 0x1214244801700da)) (q (w 0x262a089c4571f06 0xb4460183c10202 0x156c22c837706ea 0xdda08ec38f064e) (w 0x207403d806d0076 0x121424484291e0a 0x9440f781af023a 0x974099817d0fd6))) (q (q (w 0x155477885ed0046 0x205445e838f064e 0x23ec4c88a8f1336 0x3a7c535809b1332) (w 0xee02380430c12 0x122406384b11301 0x2a4c22b8113090a 0x266447d898f12c2)) (q (w 0xf9c064406d9d3e 0x273c0f789eb024a 0x1a7c0eb83f91102 0x39c0368a710c4a) (w 0xd43d5817d1a76 0x1824011825d0266 0x11c2aa8ef10086 0x266c45e838f064e)))) (q (q (q (w 0x265c4c1899911f6 0x3ac01d86291d3e 0x9f201dc0230bfe 0x12144198419084a) (w 0x4bc1ff8c911916 0x18242f68773019a 0x4cc3c5899911f6 0x3bc42f2815118b6)) (q (w 0xec0238a2f0aaa 0xee2cf80430046 0x4b2021c3270289 0x27fc4f58a1f0262) (w 0x287c0388a76808f 0x1b601d86790c9e 0x28bc038c38f0f1d 0x15c4a18b21143e))) (q (q (w 0x1fac0be8ef114e2 0x1dcc0998555063a 0x29dc011803b0ce2 0x1a442cf405780da) (w 0x290202bc03b00ae 0x1a44510409b8d22 0x12ec32140cd9456 0x8a073c527097e)) (q (w 0x15e02b811387d6 0x1b6089806d14e1 0xc743f583cb0845 0xec33885550afa) (w 0x2be4089c06d0046 0x26c53b411d8076 0x272c0eb89f88137 0x27040eb89f0825f))))) (q (q (q (q (w 0x7ac0f7812f0d22 0x276434889e4825f 0x6cc07a82868263 0x27c041831b02da) (w 0x6f40dc8e110dc6 0x175c09283e7113a 0xfe42be812f0262 0x1b408e86251102)) (q (w 0xec33880230aaa 0x290201dc11300ae 0x284202bca710cfe 0x1eb207aca190cfe) (w 0xa9a097c7b30802 0x13b42be847303b2 0x1b408e8f111cc2 0x1554011803b0226))) (q (q (w 0x3aea01dc57914c2 0x1e0c79a406d8e76 0x38c45d4113849a 0x111c58c837a823b) (w 0xec2bf8a7a8263 0x5962ce85da828b 0x10b44c28745161d 0x2c920bbc2010d1e)) (q (w 0x1a046ab417d8ace 0x67e295856c8337 0x3d8a0d1cb4b0a91 0x16c445d41af845e) (w 0x6ce3ff8901121e 0x2420dcc6951cc9 0x12c436940918972 0x1354269893483a7)))) (q (q (q (w 0x1b0c344871883af 0x199402d82568413 0x3804646405b8cce 0xb9461e42278216) (w 0x9062bc8a4c8473 0x2b6a121c42d1a55 0x19ba123c44f0dde 0x2952128c62510a2)) (q (w 0x2dba12bca4d006a 0x264474f42639bfe 0x3b3474f4267960e 0x191a13ec327071e) (w 0x3c92153c43f0d66 0xcec56e42ab8cf6 0x1a6c33242fb870e 0x2ad2182c77d0c4a))) (q (q (w 0xf0c30e432987ca 0xd1e1e788da8683 0xee41a5c6c10f89 0x31ac1af864b0b4a) (w 0x1dec11184470262 0x250c590878e8263 0xe2e286813e86ff 0x10f21cfc69b0c91)) (q (w 0xa4c129891105da 0xf563ce844c8797 0xf5e2de8cff0f82 0x10721eac79f07a9) (w 0x3b140e043db87a6 0x7060f0824d050a 0x30520f0c6b51639 0x353419a839b0dc2)))))))) (q (q (q (q (q (q (q (w 0x192470688168737 0x1c6a1f5c6ab0ed6 0x1b6448243f98d56 0x14cc2c5855c8807) (w 0xd162578344883f 0x10a6361871501b5 0xc9c082810d1f0d 0x111e0828f8e8857)) (q (w 0x1e42225c5310a91 0x72c76544678d02 0xee459f41cb8c1e 0x11f659f854888f3) (w 0x2a8a247c5ef0c1d 0x1b245444491871e 0x16a46be44b3884e 0x2b2454b8bb88973))) (q (q (w 0x1f0225dc78f1322 0x16fc25944bf8b5a 0x199417487048967 0x21fc21142e98cd6) (w 0x16d430744d5883a 0xf0c103818e89b7 0xae4614418f875a 0x31c2103c2c30c96)) (q (w 0x93435f42c38562 0x1572273c66f0cca 0x183a27bc5331eca 0x1582283c5090bce) (w 0x1a5453945298e7a 0x151c5b582aa8a6f 0x1cec2d742ab8a5a 0x4ac6ea45518e7a)))) (q (q (q (w 0x1cfc3a28bb68aaf 0x3d522b3c81106aa 0x16365838a9717ca 0x7de5838a9703ed) (w 0x29f4113c3c5044d 0x29f22cbc0350a5a 0x23ec01189991d3a 0x1a5c0008489149a)) (q (w 0x142c2cf402384ba 0x20a40bf81ad0122 0x185c256849d10a6 0x33fc4cc894710aa) (w 0x7dc15487c10f3a 0x3bf408081070f8a 0x2a5c4cd8815078a 0xd0c3ef8e9d1322))) (q (q (w 0x2462f581bf0b7a 0x9cc327870b0ded 0x283412c805f110a 0x384c1ce822d0146) (w 0xffc0a8838103ce 0xdc0528a2f07f6 0x233c4ba82c70ffe 0x155444b8aeb1e0a)) (q (w 0x6fc4cd88831642 0x35da051c5eb0bca 0x196c139845f08ae 0x29c4506882b175e) (w 0x20c357828882ff 0x35543bb84b702fe 0x1b343648a6b14ee 0x263c4b088830146))))) (q (q (q (q (w 0x1e7439e873b19fe 0x7dc15481f90f82 0x40408387c50d82 0x266c40a83c51dfa) (w 0x1f7c74e8991152e 0x7bc4e785bd0686 0x346476840918122 0xa9c77d8a4100ae)) (q (w 0x2a4c4cd88150c52 0x29c412e898f12c2 0x20c436682ce8147 0x29c454080a314d6) (w 0x33fc4c789611526 0x1cec39f8641149a 0x7e43e0879d0e7a 0x1f1436081f70552))) (q (q (w 0x20541e28efd0202 0x3a744c88a971336 0x5fe2de83430fbe 0x1b2430781cd0415) (w 0x29dc3dc8509084a 0x189425b8a410c96 0x26644a387df0d3a 0x167a0d6c7770d82)) (q (w 0x20ac5d7865b08ae 0x80453581ad14e2 0x1cec4c78961141a 0xaa40fc87c10e7a) (w 0x1f7c4c88a970f8a 0x15740488ef0835b 0x5fc53586cd03b6 0x2a4c2aa8a710146)))) (q (q (q (w 0x1cf439d873f131e 0xaa40fc87c10f3a 0x4040d687c50d82 0x205477e80ff020e) (w 0x29340fb83431336 0x2a5c3ef8cff0c82 0x3a742de83c51322 0x23ac77385ce8123)) (q (w 0x1ffc3fe89011e0a 0x1a940e08a2f1ce6 0x1b0c31986cd14ee 0x23ec4c78a930c62) (w 0x193c0fc8999128e 0x29ac3bb88748147 0x4040d680910146 0x1e740fc86c1020e))) (q (q (w 0x1f1477e873f0e7a 0x33fc3e08a4d03ee 0xd0c2de8641078a 0x2a5c4cd88150fbe) (w 0x29f2048ce9d1322 0xd8a051c0350b6a 0x5fe3ba875f0f92 0x2b245478ac70a8d)) (q (w 0x73622888a6835b 0x76e28185b90c2d 0x2f6a105cb8f14f5 0x13a406a42a7846e) (w 0x1fc41fc42cf81be 0xf4a228c77f07f3 0x115c191445f8612 0xda40bc4323846e)))))) (q (q (q (q (q (w 0x238421b4179971a 0x99e1338ace86d3 0x29c221bc5711499 0xb3c252417382e6) (w 0x1292167c5d50b92 0x273a2d5c5d50b92 0x1e141cd40d981b2 0x29f42eb81bc8737)) (q (w 0x8ac1dc83c3005a 0x27ac023812d16c6 0x1ae44ff829b03f2 0x3672023c37506ee) (w 0x18944ac45af9de2 0x173441185528b63 0xc7429187f70eae 0xdbc20c831b04ee))) (q (q (w 0x16740c84277982a 0x8ac3bb82768a47 0x9de0de802d0576 0x20ac3da821f1205) (w 0x16761de81ae8aa7 0x16ee1e386cb0f89 0x1ee4520843f0745 0x9743bb882b0d2e)) (q (w 0x145221fca0d0f6a 0x145630b861309a6 0x39a22e3cd4f0f19 0x2cec0b645cb9de2) (w 0x273c04180de8b9b 0x251c3078e6909f2 0xac415d878b1332 0xac6520822b178e)))) (q (q (q (w 0x8b43c58c2b131d 0xe0453880570577 0xac410a8c151206 0x29042f68a2f1676) (w 0x13e406f89ce8563 0x1b0c3078e691aaa 0x26444cc8cbf128e 0x86c5358bc70f16)) (q (w 0x7e41588027005a 0xac652085ed0fbe 0x5a44958af514e1 0xf4c2098b15026a) (w 0x4941b787f704ee 0xac42d285bd13d6 0x6243c4857d1482 0x28bc01d8a7d0fbe))) (q (q (w 0x46213bca610bda 0x3ccc13c816d0062 0x27fc1ff815f02a2 0x287c1c78a2f04ee) (w 0x82c52685790312 0x273a018c43714aa 0xef449441199cd2 0x24ac54a88930786)) (q (w 0x3bc41938b63154a 0x97455585cd13fe 0x266c40a88bd0fbe 0x295474e898f1526) (w 0xdac13b415f826a 0x9de52a89ff1326 0x2d8a158c6df06e9 0x5445178327008e))))) (q (q (q (q (w 0x57c10d8277037e 0x22f40fc813502d2 0x15f4520899b102a 0x287c04889eb024a) (w 0xec53e8e9d0312 0x322023ca6114aa 0x28bc5438b630772 0x3260fc8c910302)) (q (w 0x273c06485cb13fd 0x9e403b8083001e 0x29040238f2b02da 0x251c4f581250afa) (w 0x266c4cc8091102a 0x6243ef8e9d143e 0x29f4018824114c2 0x293421b8a550076))) (q (q (w 0x142444c40318416 0x15f41de81ed1482 0xb240fb86130c1e 0x6f42e382710b4a) (w 0xa6c15e82b9087e 0x244329822513d6 0x1f7c50681f90686 0x266c441899113fe)) (q (w 0x29f474e8999128e 0x7ac30940478076 0x1f64064c9eb0b7a 0x1cc007811f01f2) (w 0x15f45208e69139e 0x251c0238a1f0ef6 0x29f43ef8e9d1332 0x3e602f89ff0076)))) (q (q (q (w 0x6ac2de81eb0b5d 0x287c517877b0aa6 0xec53e872f0722 0x47e4ff8a55141a) (w 0x3bc408f80f902d9 0x29541058a4d0062 0xe8c17a40f9886e 0x1bcc28584250046)) (q (w 0x1cc52089cf1826 0x6042e3800f00f2 0x1ddc15e8a87087e 0x244114822513d6) (w 0x1f7c50681f90686 0x3a744cc88fb00be 0x19ba011c03b14fa 0x3c524804f0e42))) (q (q (w 0x2abc3b187f714e2 0x1f645c682370236 0x8b44f581ab07be 0x46e3ef8ee880f3) (w 0x273c44c8e9705e1 0x16f467f8d170236 0x9c417982c900f2 0x15f452086970b8e)) (q (w 0x2a5c0118a1f0ef6 0x3a744cd89911106 0x1f7c506878903f2 0x5b402f803b14fa) (w 0x179415d402394c2 0x154c7dc83811482 0x28bc1ff857d00a6 0x8c3978391143e))))))) (q (q (q (q (q (q (w 0xc450680f9037e 0x293401d8a7d0fbe 0x10dc52a820b14c2 0x8c013816c8047) (w 0xe4c04889ea8047 0xec53e8ae9024a 0x82c526843714aa 0x232a029c031141a)) (q (w 0xc9c02388d711de 0x2aac59d8ef115f6 0x1f7c0188a0d03f2 0x2a4c4cd88bd00a6) (w 0x29f40488e9d131e 0x293421b8a550076 0x6fc35c40478416 0x264c1a0837506ee))) (q (q (w 0x4d41b5832716c6 0x116429a88ba80f3 0x158c2af8a4106a6 0x1e41ce857d1542) (w 0x2440238011004e 0x14c0188a0d03f2 0x266c40a88bd026a 0x29f474e898f1526)) (q (w 0x293421b8a550076 0x11e42af40118416 0x6ac1ce8d110b7a 0x11e52a87df145e) (w 0x355406a84351c31 0x16f408d801b139e 0x2466bc87f680f3 0xf7c20c8c1f083a)))) (q (q (q (w 0x264c55a807913d6 0x15f4520804706d6 0x8740988a6b0f6a 0x1f7c3c48027005a) (w 0x2954530803b14fa 0x242023c77b026a 0x1f6420c841d066e 0xdd41f980c907be)) (q (w 0x2cec4ff8ef11542 0x287c3bd80471556 0x2a5c54989470022 0x26444c78999117a) (w 0xc43c48e9d1336 0x293401d8a7d0fbe 0x4d421b8a550416 0x4653080530046))) (q (q (w 0x1ed42de8b3f1c09 0x2e40d589ff0772 0x2cec3bd81511a22 0x1cbc1c88a1f145e) (w 0x283401181350022 0xec53e87df0062 0x10dc52a820b149a 0x461208a6100a6)) (q (w 0x8e48081b31ab9 0x1ec2018c4a90875 0x18941cf404789fa 0xc7414140538ed6) (w 0x32609289ea80f3 0xc1207cc1670361 0x47e3128eb70cc2 0x16d46ac837f0c2d))))) (q (q (q (q (w 0x57e17682988263 0x15ac1e58c270879 0x1cdc160815e82cf 0x19220afc3a90e72) (w 0x62610d86450c5a 0x361c2a8826512fd 0x1f8428486950b6a 0x1ec78241ab8d86)) (q (w 0x8a65ad860e8417 0x3d4a120c32d035d 0xc2c1e942658aa2 0x1c7a13bcb8d185e) (w 0x37ba13cc69505fa 0x117c656429b8ed6 0x16843d442bb962e 0x5ea164c3b30ece))) (q (q (w 0x3f20bdc30b1916 0x1b6c1d14305867e 0x28443488a1a8617 0x2ee05d8616865b) (w 0x1d1429881af06ed 0x3fc213854e867f 0xdfe595847c86df 0x15b20bdc7eb02f5)) (q (w 0x152a1cec76506fa 0xe7e107842f003a 0x118a209c42717a9 0x10d6242848b007a) (w 0x1e1419e815d070d 0x16417d82868877 0x1e0c3128e611492 0x10fe2f48aea85f7)))) (q (q (q (w 0x6da22fc32101bd 0xf4c20c41b78b92 0x11e627d8d9488c7 0x1c1205fc2eb017d) (w 0x131c22442eb85da 0x367c3c7402f805e 0x13440eb447d8fbe 0xea415982de83af)) (q (w 0xb7e04186108567 0xa3c00480770b89 0x1df46ed8b930e9a 0xa3e35385850aee) (w 0x11ae3c1846b1fd1 0x3152254c3a91a21 0x1de407984a901ee 0x34440788c5481e7))) (q (q (w 0x3cc3b383ab0762 0x1de419a86250f06 0x19141608ba281e7 0x18941298299043e) (w 0xe1a07bc0f30ef2 0x1e0c07b833501e2 0x191416083668757 0xa62160c779043e)) (q (w 0x199c1d582c1076e 0x18943c180f301ee 0x1a5c52040f3866a 0x2562160ca0d01ef) (w 0x18943c182551842 0x2e4079800f066a 0xd9e3bc8dd681e7 0x3fa21d5c5410021)))))) (q (q (q (q (q (w 0x3a254c78308e2 0x1c4c62845518876 0x3cc32f83350172 0xedc12840f38f06) (w 0x1ea4251870484a3 0x30541f48b508aa7 0x55447b45a18ef2 0x7941db85a082ab)) (q (w 0x1e0c12a866f066a 0x16820f2c0f30c4a 0x17163c18c550c36 0xf441f483dd04a1) (w 0x1714078800f196e 0xcd43c187e503ca 0x192a078c0f30ef2 0x42c35840f3805e))) (q (q (w 0x14dc51e41e59796 0x3792128c7991416 0x21fa263c4cd098e 0x12842fe45378676) (w 0x35b420145c5893e 0x47a1d1c6d90746 0x53c1ae411f8d36 0x18542d48a6686bb)) (q (w 0xdda201ca510c26 0x47a054c3750152 0x1dec577411f8c9e 0x172e2028b148b93) (w 0xb7a0d4c3430351 0x10142d042df8d6a 0x22e3f5808a8b43 0x57a2e6c68b1b51)))) (q (q (q (w 0xf140f2415f8566 0xace3f188ac83cb 0x6520d0c7eb0341 0x10b40d6419582a2) (w 0xa5e1498296835b 0xc8a273c78309cd 0x1f7c09843238d06 0x7ee1c681fa8263)) (q (w 0x10a21ebc7e107ad 0x9741c544298e22 0x4fe34a813e8717 0x19b410c8ec5001d) (w 0x2b7474345cf8172 0x9340898401182a 0x17442d088308ba3 0x70460645d38ce2))) (q (q (w 0xa6464e82b9071e 0xea428d829707d2 0xc74210842302be 0x16044208a330fea) (w 0x3ba0e0cf2f0ce2 0x28a2068c21501a2 0xe3c60a8a210cfe 0x34414c829701ea)) (q (w 0x57c1d4851b0a3e 0x1fd418e84210846 0x3be0e08f2f0ce2 0x33412682fb10ed) (w 0x1324312832d071e 0x704797867101de 0xa0c12484c881df 0x3e456e83e90fea))))) (q (q (q (q (w 0x3bc10c8e8d0362 0x16040e08f2f0ce2 0x3be00085410aaa 0x8647468bab00f1) (w 0x16a03cc62506ce 0x16e399866705ba 0x27ac2a483c51611 0x3d653e8a1f1042)) (q (w 0x164a07cc03514f9 0x18943bc82a10432 0xa8604d80008383 0xa8400086711c35) (w 0x4160824f0b02 0x2f1c00042b98b02 0x34414c42c18b02 0xea428d851f052e))) (q (q (w 0xc74211842102be 0x1f6c5208697141a 0xabc4ff40d18ce2 0xfcc0f28aa513d6) (w 0x1e418e8421143e 0x283443b8a2f0fea 0x22f431282b90ce2 0xb04068878f1336)) (q (w 0x15542a085810542 0x2904000869701de 0x15c01a8a7d0b02 0x259a03cc0010b02) (w 0x1fc45c940d18b6a 0x7962818f6e81df 0x9b214bcc150705 0xe5c1ba42a19a2a)))) (q (q (q (w 0x49c1af42af8732 0x1b6464d8c688573 0x36ca160c7710fd6 0xb7628781ed0bda) (w 0xbee16882d90cb9 0x3062196c68f1e29 0xba21b3cac9151e 0x1d0c587439988e6)) (q (w 0x2b7414143a99616 0x3c4a28dc2191d1a 0x1ecc276833102ce 0xcec54f897915ba) (w 0x2d1a198c24d0ec6 0x2d4176847300b2 0x17d205acc2709da 0xba46bf849f0012))) (q (q (w 0x101c5e9451f8c4a 0x18940c481c08b03 0x17162e281e68b27 0xcd4093811718a1) (w 0x14bc29881968bab 0x2cca2ebc54f0a92 0x7bc05d45db866a 0x180e77886128be3)) (q (w 0x153c35684b51981 0x14e46604607885a 0x16b42df8d088a73 0x1d046c585388b5b) (w 0x1d045c845398d1e 0x4be126812e8b7f 0x1e74364860b1d75 0x182e3e087c50e76))))))))) (q (q (q (q (q (q (q (q (w 0x6d2308c5ef15d5 0x11ec5c2461b8996 0x24fc5648a930a8e 0x11ee296860f1282) (w 0x2fa230ec777096d 0x1dc46e9462d812e 0x18de27d86148c63 0x1ef2325c1d70939)) (q (w 0x194e2dc860f095a 0x195e00b80210b8d 0x3b2a13cc6cb04f1 0x113c0cf465d8a12) (w 0x26445648bc10d5a 0x1e3a0cfc99911f6 0x2d7c1f4465f905a 0x149c27280188cc3))) (q (q (w 0x1cc06e80d50982 0x45c70a4019815a 0x130405044e58672 0xa4c1848cb501ba) (w 0x107463a84208143 0x307c6bc43098fe2 0xc741f0877502f6 0x305459b83888983)) (q (w 0x22f444182a08713 0xf1418042a1845e 0x19961f48a1e8a4f 0x287a131c2631d3d) (w 0x12bc5cf466d9d1a 0x19ce01d8a7c895f 0x2ad41f4821f06bd 0x16dc52544098812)))) (q (q (q (w 0x9340ec8e548d07 0x906197824083b3 0x3732344c3351c79 0x1304211469d9b86) (w 0x16d42a443e187c2 0x1ab60e9854e8983 0xcce39c83330e61 0x1ac61de879f12cd)) (q (w 0xdd415782d107dd 0x12c46c646c586ee 0x7dc3e286330dbf 0x43432f8a971ce2) (w 0x1e3c406873d1322 0xc9c1c785b501a2 0x843198d8c8dc3 0x2b2457d84bb0a9e))) (q (q (w 0x1bde1c7878f1322 0x12441bb82d105b5 0x63216dc327071e 0xd7c10b8ea701ae) (w 0x636098851481af 0x2da069c08701a5 0x2de33887870ba2 0x13ce0f184f303bd)) (q (w 0x295437dc0791499 0x1c2e1e2837e8e0f 0x54428b83170831 0x87415c4517880e) (w 0x16d42de89da843b 0x225c36888128e23 0x196c26c86f912ea 0x33fc39d879d0cb2))))) (q (q (q (q (w 0x2a5c4b087c50f82 0x1e2c2de8991131e 0x29f44f58a710fbe 0xb1c4ad82451056) (w 0xcd411683e9182a 0xf741ef83b914c2 0x38140f58db68cb3 0x29540a88ef113fe)) (q (w 0x16f41c08785026a 0x27ac60a82970fbe 0xf7c1ee865914fa 0x196653083350772) (w 0x16862d085d30f69 0x2e8a2e9c0010021 0x1b4652680110ef6 0x19c441885cf1055))) (q (q (w 0x44c07887b48b9f 0x3b3a089c5a10b9e 0x196436881130002 0x44e50f8fed1482) (w 0x287c08987eb07c1 0x4cc52a411394ee 0x16866218a768267 0x1baa2e7c7f10e09)) (q (w 0x1dac02986450886 0x110e112869b0c4a 0x142434a86191985 0x1a6c31280fb0dde) (w 0x9544508de88c33 0x33e30680ce84ab 0x1dac3be855317d5 0x110c14a82930c4a)))) (q (q (q (w 0x1bac794444381e2 0x59e33181668c1b 0x3a32cc451145d 0x127c6f48b610886) (w 0x1a6c31285cf184e 0x11ca221c29b0fd2 0x1c0c176817504aa 0x15bc2bd844304a6)) (q (w 0x1a6c19881d882eb 0x2c2c285f483b3 0x154c3b385770a7e 0x127c251860d052a) (w 0x3c43be83b70b9e 0x189407d81d902ea 0x1dac34d829b0fd2 0x127c00483988017))) (q (q (w 0x14c5a982bd044a 0x18943b5877d1bca 0xdf40b642558d36 0x18341498c270cd6) (w 0x1df422280330052 0x189407d80f10ed6 0x76414d87e90d36 0x127c1e587048067)) (q (w 0x95401985f5166e 0x7640ba80f10b0a 0xa6c3f4862501f6 0xce005876b0d36) (w 0x19ac17484f10739 0x764005803302ce 0x18943be80fb0cb2 0xa6a005ca2f0d36)))))) (q (q (q (q (q (w 0x33a005c00b1576 0xe043b189790ad6 0x1a9c126877d0706 0x33e0b4812e8067) (w 0x309c4bc87631c76 0x161401986a705da 0x10f435380ce8067 0x28bc353824d0066)) (q (w 0x1b0c34382648067 0x3c603585dc819f 0x3ee3ce85e71535 0x33e3f085b5019d) (w 0x256a097c06b0659 0x16fc73c4167880a 0x2c6c4598c370b6a 0x59c1f44175916a))) (q (q (w 0x29320ecc33511b2 0x270a0a2c035028a 0x2cf415d82f301e2 0x5dc3a083a881e3) (w 0x3c44ee810b02ef 0x10b453e80350fd2 0x22c45c782011e1a 0x51453e40f19482)) (q (w 0x5140d58b8e828b 0x29dc2bb8a4101e2 0x15dc52a8a2f0016 0x2952078c00b14d6) (w 0x161407841458aee 0x1a72078c033141a 0xcd43b7815503b2 0x7663f08a7c8357)))) (q (q (q (w 0x2c07881ab143d 0xce2758a2f0066 0xa3a078c52d1239 0x6ae517800b049a) (w 0xe9452a80f11419 0x2c526862314d6 0x28bc6548a1f0e12 0x29f401986a10356)) (q (w 0x2e2bb87690eda 0x10b4347820102ed 0xcc0058ddc81e3 0x29aa005c0330fe2) (w 0x29dc06780338b26 0x14b401a8a7d0a82 0x29542c287f11482 0x1a9c3be8b930ede))) (q (q (w 0x29dc343803282ef 0x6a40bb8a610fde 0x15043be876f1726 0x161452086a7006a) (w 0x7bc0b7403394aa 0x20c00789cf01fa 0x7840b4807f02d6 0x20841e2835503f2)) (q (w 0x287c18e87a313d6 0x29dc48f881510aa 0x1d3c3a880cf1722 0xfc45358249049e) (w 0x29f4296829b051e 0x29840518327006a 0x16145208a1f0b06 0x4d405440fd8016))))) (q (q (q (q (w 0x127c05a82e88153 0x47c77881890bea 0x1424535847b0c4a 0x1043f88a77019e) (w 0x28c07e87db0f2a 0x2904019858314c2 0x14b42a0877d0b0a 0x1a9c52a803514fa)) (q (w 0xc2c1b8811e8067 0x2d4a07ec425134a 0x1094312869b07f2 0x1df45c8854714d6) (w 0x147a0b7c0350a5a 0x189434d811f016a 0x33c3078a6b1de2 0x1df453b81d90a12))) (q (q (w 0x29f42a0800b06d6 0x1dbc019852d006a 0x298405185851482 0x3ba05aca550b06) (w 0x362077c77d0d42 0x131c0738e4f05de 0x13b46138f1300d6 0x47c28f861902de)) (q (w 0x2d344c186250d36 0x250c4a28a6b1592 0x2d40ec80cf1282 0x16145308a410146) (w 0x2c1b5877d0b06 0x14b401a8a7d0a82 0x1dbc0198a0d14aa 0x29f205ac0ef14ee)))) (q (q (q (w 0x6d2067c035154e 0x13140de80d982ca 0x14c3228513005e 0xd4c1a881f90772) (w 0x2984260891f102a 0x1dac312869b0b06 0x165c07889eb14d6 0x14b42a085851482)) (q (w 0x30d452a803514fa 0xc9c1b58033141a 0x14e00580b5143e 0x39e22483eb0be9) (w 0x247c1a082a11111 0x8045c881751eba 0x36f2077c3270d1e 0x2a4c4c38b850f3a))) (q (q (w 0x59601a8a7d0a5a 0x151c21280fd04a9 0x12847828165122a 0x398c32788ab094e) (w 0x111c0778a6b0ed6 0x290402983270c42 0x287c1b58c350146 0x14b40198a0d016a)) (q (w 0x2c52a803514fa 0x8f400480e681fb 0x47c3b580fd0d36 0x111c0778a6b0c4a) (w 0x15043be8a410c42 0x30d4296803514fa 0xc9c1b58033141a 0x14c00580b5143e))))))) (q (q (q (q (q (q (w 0x13ac2c28a550146 0x179c45b400b8aee 0x2e0058b8e8067 0x14e0a184590ac5) (w 0x8a205ac0050221 0x10aa073c5a90f3a 0xc9c1ba8373008a 0xdd4120837881df)) (q (w 0x47e1e1859c81fb 0x272a0b2ce15143d 0x1fc413b416f8c4e 0x5de44a88a282eb) (w 0x6261e182310f7d 0x6a629685b50a8d 0x36a0d5c3df143d 0x175a0ecc6c30d92))) (q (q (w 0x1b3448041e19b82 0x41c73987ff1df6 0x1f1439e879d0202 0xf1473889670602) (w 0x2a5c4cd8815064e 0x17ac30742299322 0x17b423e423189fe 0x2dd211ec5bd03d6)) (q (w 0xf14114896709a2 0x1382120c98f1526 0x724248425588a6 0x344c7bf42658396) (w 0xa3e65b8a1e84ef 0x1072149c6a308d1 0x153a14dc4210ea6 0xe8c0d042e98c66)))) (q (q (q (w 0xbbe2f586368343 0x287a091c123143d 0xce450f430b994e 0x3b4400f820a865b) (w 0x2a4c0d48aa70826 0x14b44a0893f1592 0xcc63a58c9a8417 0xce625785050915)) (q (w 0x287a1b8cadf106d 0xd8450f42118422 0xd961b28a1e86c3 0x287a1b1c363143d) (w 0xf7450f437987a2 0x4ae0958a1e86fb 0x287a1afc35f143d 0x49c50f4117822e))) (q (q (w 0xe0e3ba8a1e824f 0x287a1ccc77b143d 0x85c50f439d8ef2 0xcd619a8a1e842f) (w 0x287a19bc337143d 0x87c50f42198432 0x88e1118a1e843f 0x8aa112c3430449)) (q (w 0xfb450f422b8686 0xede5968a1e8753 0x287a1e5cba3143d 0x326450f43d196d2) (w 0x960128a1e87bb 0x287a1bdc37b143d 0x318450f43df9812 0xfae6358a1e87d3))))) (q (q (q (q (w 0x287a1f6c343191d 0x331450f43f1983e 0x104e4c68a1e87f3 0x287a215c94f143d) (w 0x348c50f443d9a9a 0x11166888a1e8887 0x287a234ccd7143d 0x322450f42f185e2)) (q (w 0x11ee7048a1e88e7 0x287a24fcdfd143d 0x388c50f44118822 0x13165548a1e895f) (w 0x287a263ce3d143d 0x392c50f44e19c62 0x13fe6d28a1e89db 0x287a282cf49143d))) (q (q (w 0x1c3450f40b98172 0x14fe65e8a1e8a3f 0x287a00dc01b143d 0x26450f408f811e) (w 0x4b60968a1e8133 0x287a24cc499143d 0x6c450f42e385c6 0x154e3748a1e8363)) (q (w 0x287a2b1c595143d 0x155c50f43d987b2 0xe6e1cd8a1e8aaf 0x287a0bfc17f143d) (w 0xd0c07a456f8b92 0xd0e2e88a1e81eb 0x287a0e0c1c1143d 0x146c50f457b8bb6)))) (q (q (q (w 0xae615c8a1e8a37 0x287a2c9c9b3143d 0x1a2450f45958baa 0x35e06b8a1e8b2f) (w 0x287a1f0c3e1143d 0x2dc50f43098612 0x16763308a1e816f 0x287a204c409143d)) (q (w 0x1a7450f421d843a 0xe261c48a1e8b7f 0x287a272c4e5143d 0xf141a740d381a6) (w 0x190c323839d03f2 0x2fe0ee80be8b93 0x171a0eec3271c15 0x1c2a2e7c69305fe))) (q (q (w 0x115440245d18b86 0xf5438a888d0912 0x17563e087c50f3e 0x51c1fa83f71119) (w 0x176e0038805108a 0x177608681ff15f5 0xd5a1edcc6507b5 0x20544c8810d0c3e)) (q (w 0x1d44161460d9336 0x240c1f18419070a 0x191a161c6250f06 0x12243a6822d048e) (w 0x10940fc86c10e3a 0x2604286838b04e6 0xbfc0358c670b9e 0x1a4423b87090f12)))))) (q (q (q (q (q (w 0x266447d899b1106 0x97452789971306 0xbfe2e1837e848f 0x1f7c1c7822900e1) (w 0x90430742298b7a 0x26644a382290bd6 0xe3c3ef85bd1d3a 0x6bc31f88048453)) (q (w 0x1e340fb89908483 0xdda0fbc3c50726 0x1bda1f1c327071e 0x143656484bb19a6) (w 0x68e5838ac90345 0x186611a813d06ed 0x3a614480e90505 0x2c6058858f0599))) (q (q (w 0x30ba166c4b50da5 0xa6e3f5829b0652 0xca61d4812306c5 0xe0462d80c303cd) (w 0x19c414440c382a2 0xb5416c82628753 0xbdc38e82d9871e 0xcb41b144b58d26)) (q (w 0x3d9c10082cc8c3f 0x266c40a828d1eba 0x259a166c991152e 0xec52a46218b7a) (w 0xe17b80028c4f 0x18de1e285bd1015 0x15722cdc59b14c1 0x11745498961180e)))) (q (q (q (w 0x201a22ec5eb0de2 0x5441ed403d807a 0x2bac32a8fac8cb3 0x136e28484da8cab) (w 0x1986039815702d9 0x15b2331c0370bad 0x1a1e3c2853d02ba 0x1a265b780450921)) (q (w 0x362347c73f1ce1 0x3662ef802f0986 0x11a223c4470bad 0x13442e640478a12) (w 0x1a5c31f44c38916 0x17362b9870689a3 0x3b422efc21706bd 0xfd4552463f8a6a))) (q (q (w 0x35405681908d2b 0x17b431a41bb8376 0x91a31ac52d0b6a 0x9743c4813f0e92) (w 0x12fe3ce84be827f 0x100e2018479087d 0xf221fc6750485 0xf624584850026)) (q (w 0x146a34dc5b50975 0x146e34f866d1756 0x1a0e388868313d1 0x288a34ecf671119) (w 0x3640de46a197b2 0x143c0f7861681b3 0x264454b87bc8d47 0x1a9e32f878f0e7a))))) (q (q (q (q (w 0x2f627980bd03bd 0x2952368c1a31321 0x39ec74d46e98ae2 0x2832375c6c30fba) (w 0x130c29c42898512 0x1a5c4d28a6b0a8e 0x14e62b98a608987 0x1fac1b646ef94aa)) (q (w 0xe0c15b83628def 0x1d343b183628e07 0x1c2e2da8a4c8e0b 0x29044e7811b13d5) (w 0x9403e81ab0e1b 0x226408485d480fb 0x199467f82ff058e 0x23c1b189eb0772))) (q (q (w 0x147c68b8a6b073a 0x2904070832d0b6a 0xbfe3ef800f149a 0x2a5c02f80890182) (w 0x1e344cc88fb1322 0x15c403e816b0fbe 0x3e2a0b5ca0d0722 0x183c04785e50eb2)) (q (w 0x46c28584c313d6 0x293452089cf0b6a 0x5ac01b8073009e 0x2b2402f857102d2) (w 0x251c47d8991151e 0x28341c8878d1332 0x1bbc52a85750fbe 0x80c1bf8a4482d7)))) (q (q (q (w 0x1e7c15481af1a96 0xe7438887c10f8a 0xd7c1b283b90356 0x38408b832d0ae2) (w 0x264454b899b1106 0x7e43ef83910f1a 0x6ac1af40e1801e 0xd9638682038246)) (q (w 0x1f41b2807301c1 0x171c13981f90aea 0x1e344cd888302d6 0x17c37787df14aa) (w 0x112203eca0d0722 0x192436d80290ae2 0x318c1ce8625096e 0x1a4c53b8671129a))) (q (q (w 0x12ba014ca0d0aea 0x3c196853d0592 0xe7431287811492 0x9c2ba894d18c6) (w 0x295403e86710052 0x2882013c7ab141a 0xa634986970226 0x17040fc82ff04dd)) (q (w 0x264454b899b1106 0x1f7c3c5899911f6 0x45c007407d8052 0x155c04480c100fa) (w 0x1014116837d004a 0x5642bd843d182a 0x17c5068a2f066a 0x1342bd8a2e80fb)))))))) (q (q (q (q (q (q (w 0x9c2ba807d02ae 0x872013c6ef14aa 0xe44014404d86fa 0x250c590878b0f1e) (w 0x37e427d8d5a80fb 0x14bc52080e189b6 0x12b41568ac90a92 0xe443c584bb1322)) (q (w 0x1f7c1bf85e50c1e 0x12b4070416b81fe 0x10f451740e18c1e 0x55c4f581eb07fe) (w 0x184c07b816b098a 0x29542f28ae900fa 0x1c4476787df141a 0x5ae37781230256))) (q (q (w 0x14ac4c88ac90981 0x1e142ca856d0f16 0x8760ab80ff0fbe 0x74c1fd82f71121) (w 0x22340f584df09ba 0x3b2c307896b11a6 0x1fe400388050f7a 0x10bc39e853109f6)) (q (w 0x153c2a48df90bae 0x2c845648a971306 0xf1c1df8991132e 0x275c3c587df06fe) (w 0x1f7c52a8037043a 0x48c095871101fe 0x131410e8a210dde 0x1f7c03e8a550052)))) (q (q (q (w 0xabc19f40298dde 0x1c2f78845028e 0x290421780e10bae 0x14c4297854f006e) (w 0x1f400782ad0a92 0x1cf43e0899b117a 0x264454b8ac90a92 0x1f7c1c884bb0f1e)) (q (w 0x49c07f80290dde 0x48c0958711022e 0x10540f340078dde 0x2ba2014c0ad0032) (w 0x3b3c506816b000e 0x29940f5865c800f 0x1c3203ec9e113ea 0xc941ba83f307be))) (q (q (w 0x22f42da807d06f6 0x1f7c1c8878f1336 0x1eac3fb851f0d2e 0x18e203ec7890bfe) (w 0x1f40d58203093e 0x1eac3c485ff0fee 0x8b411b817280fb 0x29ac1bd832506ee)) (q (w 0x22f428f800f00fa 0x28341c8878f1336 0x55c2b58a410fbe 0x5b409a8153029a) (w 0x2f3c0b7407d886e 0x51e0ac816c81c3 0x3b3c003807d145e 0x1e3778a55004e))))) (q (q (q (q (w 0x16dc4ec836713c1 0x3843c58ecb1322 0x7e42118c430fb6 0x11141e5841101fe) (w 0xe0c52a8159087a 0x17840038a7d056e 0x16dc4dc40278dde 0x264421683f90de6)) (q (w 0x290403ec99911f6 0x28bc1c8879114d6 0x29f415b8a0d004e 0x17c2013c6ef000e) (w 0x27040a6c3910b6e 0x271a0b5ca2113b2 0x1f451389e1029a 0x2494070878b02d6))) (q (q (w 0x295401384690536 0x29f415b8a0d0f12 0x222013c6ef000e 0x3cec2fd80251f1a) (w 0x163c0da852302a6 0x154c29f8765194a 0x48c2b183290932 0xe0c52a83d9004e)) (q (w 0x9e0038a7d056e 0x1f5c0de86e3013d 0x15b42f2860f0b4a 0x26640b68947009e) (w 0x384007878b02ae 0x1d94111821f0fb6 0x154c1b686f702fe 0x48c2b183290932)))) (q (q (q (w 0x279203ec2b70706 0x16dc1c889b9048e 0x15b42f2860f0d42 0x55c4a3816d009e) (w 0x88c3c5800f1332 0xb840b58765065a 0xadc221870306be 0x1e24492807d0a82)) (q (w 0x4fc4f2404f81c2 0x1a842db83911372 0x23ec4a389830c1e 0x266c4cc89971106) (w 0x15a41c4816b0f16 0x1f42a08a0d0bca 0x29540038a7d004e 0x1bbc0708789124a))) (q (q (w 0x53660a843c8113 0x275c03583910b9d 0x3b2a0b7c9b913ca 0x5ac0b785b700ba) (w 0x24940fc821f029a 0x390202ec0e10f12 0x1794044860f0dca 0x266423889470ada)) (q (w 0x1d7c3b2878b0d7a 0xfa428283610a26 0x45c007815700ba 0xadc1c18a0d024e) (w 0x29f4013807d0a82 0x1e244928a55000e 0x283402786ef01c2 0x1bbc0038a7d004e)))))) (q (q (q (q (w 0x1fac1f0402794aa 0x1c53e8027009f 0x29dc457871e804f 0x332c1d887d10d82) (w 0xe0c1ef842305e6 0x1e2c4cb8983056e 0x1763c4804f124a 0x3b2a03ec8af1a75)) (q (w 0x249403ec07d01ca 0x9c02e8789009e 0x226377800714fa 0x53608b832d0e05) (w 0x16620b5c2230571 0x2b4014802b097a 0x17fc2d2808902a6 0x3c33080730a82))) (q (q (w 0x13c0a682b702d6 0x1c53e802700ba 0x1f5a015ca550dde 0xed41d983610c7a) (w 0x77c2b28569066e 0x2b401484151996 0x3c0ab83830032 0x13c0a682b702d6)) (q (w 0xa416980888053 0x1bbc2ff805d0056 0x9c52a800714fa 0x329465585be8053) (w 0xae19a83cb051e 0x6420780af0141 0xa62004c00900e6 0xae4016805d996a)))) (q (q (q (w 0x240078025009a 0xf6466584190056 0x1bbc2ff8a550052 0x13c0a682b70706) (w 0xa60038a7d004e 0x134016805d0831 0xcdc0078ccb004a 0x48c19484990cc2)) (q (w 0xe0c52a80270052 0x1c53e814d056e 0xa621b8a54804f 0x253464b81a118c5) (w 0xa42ba80270ce2 0x29f42b88383141a 0x28ca003ca55000e 0x2c843c586710362))) (q (q (w 0x9e07086171286 0x3b2c264851b1465 0x9e070802706fa 0x29ac5268b911481) (w 0x1c445958029967e 0x80c1dc86710d5e 0x49c10b85df163a 0xae3ef85ff01d6)) (q (w 0x17652684ff14d5 0x1ce52087110fbe 0x29542ba8b1d0d5e 0x1bbc2ff800701d6) (w 0x113 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,911162558709700142109169147945),(2,767611684168205080676144578579),(3,92367097610292),(4,39881383628532442946336431815068360839),(5,2040039),(8,1351764),(12,594278926082371301625245606023),(13,44734867556757390949580852),(17,539070410129024247484041126153253589925892),(18,103363288014900),(19,326706300842889613185136534942368408174624),(20,56496814735195584850179927401671917628),(21,4888555941577900716434856876974132),(23,116561655931021),(24,11953940565911451246596),(25,1540284404982276118),(26,16979255381),(29,139102516093015),(30,1012734087889932559898323886098),(31,76472675441738631336927380),(32,1157518019946799189),(33,3434489005252262499127488766702194032705159174),(35,37480869791098411579678748),(38,11610923060),(39,16980516916),(40,74357793388417197140197542),(41,12617996332615961337863),(42,80274080735364),(43,126457259958377),(45,40878649520431437027892218338399928488),(46,564564735705502480049954693172),(49,99136086640974748803276807),(54,108203399250004584214224969),(56,1693423836756107317),(57,564564738361973240453548220468),(60,123703179010133),(61,1787976884513071108),(62,42705506237747357995189724418572820572),(68,596736670650154201571840933940),(69,1139543212245459132),(70,117108592148510),(71,125906028044340),(72,9482761497347282649265),(73,12101532538946816909380),(76,76473413518665513176301620),(77,131954818097257),(81,53332555784277),(82,113945723002602888676941831),(83,7261379967809664439706084396597321),(84,6288274931515830713500395735678982),(85,222855504012178968679329153063),(88,76472158865342325983420559),(90,3457015723696180486357195690514553264350076932),(91,8855464076709060223028),(92,125906363392052),(93,316949223900460359985056383008),(94,7010514936568910889104),(95,927846536733384838),(97,8486502177489556930719),(98,980482665408468304117811626012),(100,14295408668),(102,8855337975369738035254),(103,1531277205459083284),(104,316950433490470850407946485816),(105,125907571646516),(107,5030592243528567731141636172972084),(108,5111721881338268821715183434104972),(109,6653432566578965862614287772098630),(112,1080973871396167761),(114,86871888371745),(115,38690238350587407987507260),(116,70126183859674299409703076),(117,123159597883444),(118,633901773564598946642567602352),(119,6287759928510736232138759754465301),(120,30528513220555479965835284),(121,604186074244249553108496318605),(122,623968931301380389701591408676),(123,109959283810345),(124,8322211925),(125,316950432973853927204645953568),(126,767541564773422855616647577604),(137,824225259779063860),(138,5192923292768438699446070352977961),(139,10000425012),(140,106390785364894680651210783),(141,37783396443450691880722449),(142,3099179117818564100100),(143,309503447969474753250602401796),(144,990895282651799685),(145,10537312308),(147,10000310324),(148,14295408774),(149,14295408692),(150,761195758737326132),(151,732891031327367257607949852689),(152,7708157486397745231605784581177376),(153,16980295809),(156,3099219652963989602310),(159,33618195383757530060133399687558825459987138289681),(162,2039894),(163,118209782120584),(166,16979746868),(170,127005875388551),(173,959367336615452819),(175,9445818460806795747517),(178,1121499673254854708),(179,127005875388591),(181,125906698936372),(184,12282282143),(186,136905372197021),(187,30226466282644251840389124),(188,140748831056029),(189,139104396026033),(190,118211661455526),(196,7708078259142073018505798749667373),(197,255041945254959779763485745174),(198,2329656650847893882072601484083364648641913908378833518608),(199,7708078259142072977998141316309037),(202,1040434880297820305),(203,27203967239142594794635270),(204,61151911484967872861376903478199828521),(205,316949224121848313765199020073),(207,513186687580872880632311902328255880437780),(209,126033911278573611454472212),(211,15237452002731642806327),(212,12544348973408069525572),(213,12684861492),(214,126034354072506568654004260),(215,17531453724441157293981700),(217,309513120224685469469543284740),(219,8080633258427125235852),(220,911162558709727160407928733737),(221,299484708166864559184963482734792453193863),(224,574474002144062851230515363892),(229,7139725129709288449589417509117983),(230,14942268071505056833607),(231,761165517469425716),(232,812120100794327292644841283621),(233,13429734148748914237484),(235,108211478896886720404004943),(236,54504919637412299927881258994663759942),(237,106390195055573521922596896),(238,93090424327065744735379485),(240,59489849110445809214716743188366917638),(242,106390194929466135286456352),(249,767600204095740154101692276777),(250,14020102025498287898675),(251,2596457950851078539804142595244061),(253,51509349549918677013035279974718914564),(257,11007139892),(259,604183958513357732669514031252),(260,911162559152462536124544712745),(261,7160000106232279956038904447574071),(264,95119098552372),(267,92919806599220),(268,125905424130100),(271,125905692565556),(272,8707908163811694452869),(274,774711505958502453),(275,37782068178775651660480541),(276,309521583406448604964677025821),(277,1026915284114505781),(280,106390195001530327400898639),(284,17181302951),(286,37783396411919995790155805),(287,106389051217826614903824401),(288,4516303814306330282024668053373694130427936772),(289,107598382910852910686052425),(291,4990039777726394477137792743055377),(296,1117024662406365289),(298,1022571721710216170903888797710),(299,16980295892),(301,2596428234849711257023324615229513),(305,36573843245363831035568166),(306,32156492811030314993635532364693820954376344444959),(307,4464580470439084851220),(315,500947154288886318859477827660242649210902),(316,911162559152462519629991223337),(317,67102135271649454511538321),(318,4464580474287509905430),(324,1044931881580167208),(328,4575067281746162974748),(329,8892402627247341117606),(331,1107986125593870502),(334,107599010140684363212816420),(336,1072087508158732360147104243748),(337,92362802389045),(339,93695551301644764466978838),(341,279805582112943788293202976836),(343,11437256077716543168534),(344,767541262541967955258090176534),(345,36574175444404036694376480),(346,1153054008241651871),(347,16980090932),(349,140749770563729),(351,6288235297788053273067978110517266),(352,9335137994714465665188),(353,69823915574340586665386134),(358,62647252415410322840036071766701285417),(359,66801010639403517983424648),(361,85768417288277),(364,4464612022574645682223),(365,51510039263260711473697133034555457540),(366,316949224232533281258468532241),(367,1121528809709158545),(368,135802303709236),(369,9002857880369061068852),(372,102762716512365694136131604),(373,131957436039359),(375,106390194929467234932301856),(376,140748159852596),(378,126449676263495),(380,105015642783903),(381,13208337187766832455727),(384,11363739317949035880468),(386,7748474768760792842387),(388,136905372450868),(389,1121500773102043188),(390,8892267488468435869832),(401,255041944922841821394422276118),(406,12013690932),(408,1130533264211607716),(409,633898146602654646517913485486),(410,12282388532),(411,12550823988),(412,63144982747083935201264715520419635208),(415,51509309046997378479049155285493137412),(416,93091900048575593386975273),(417,1044962119425269812),(418,12101532537847171063878),(419,6936816843473492701227592122941444),(420,15237573608719084118071),(421,14020592919508079575100),(428,609139345669368582630597296297),(429,87421107634308),(430,87421107708039),(431,103365100077108),(433,1098981675118002228),(436,14647093138680357363716),(439,12544457057050213064777),(440,70621525095416336825116922681294708774),(444,12685107252),(446,12684992564),(447,316950433453500798318083014676),(448,104465886920854),(449,16980549684),(453,275400256583752577782928669643222150028196821372051473),(460,16443416628),(461,9002979482506802413620),(462,16443547700),(463,6896742252450792412416171626037285),(464,9076843046385531273315),(465,626471413245770012429454573768),(466,140745004990492),(467,126035017979635242799374362),(468,792726454156722281),(469,1745061),(470,114852675792889672456642605),(471,136346421878869),(475,1044930232648269876),(480,2324564502004818493469),(487,6936816843473492813817582807203844),(488,1121496923536261172),(489,12685000861),(490,4612240023311276949550),(491,7707625168553632337382071972773917),(493,1153025970493694102),(494,140753663008820),(495,140750240227380),(497,11437526291494960676886),(500,124807187562548),(501,124805576818740),(502,1135011021691519029),(503,4575067281746162917404),(504,9003038032051945406516),(511,12818235422),(513,479138842808155299006762133490416990027807),(516,1031429328699818036),(517,74357830281905344559308966),(518,99136086609449551411879953),(521,1031417233333706804),(527,1540282205959020614),(532,54504919637412299927791182603600052273),(533,73752887513523093794529332),(537,12618009843415648755743),(538,6653437518339196800118881595760708),(539,1761364),(541,118209782268051),(543,13134568225872584286281),(544,9445818463007429484711),(547,983027153281842940166491512838),(549,1531274456545263635),(550,37783101318059662709833774),(552,136905372770487),(558,124825760307802113252712527),(559,1085481869137510536),(561,104465417224349),(563,1693419987257458729),(565,8560329705973458854023),(569,1121500773101920308),(570,1035941177416278183),(572,106390194929462836482801695),(573,1031427680103465012),(574,37783396411923846496976928),(576,21270183488804078437557643516723036198),(583,106390194929469983778529311),(584,11437526295343385714710),(589,9335151509363181977757),(590,224306412503116),(591,1153024869102944308),(596,8560329705974398378119),(597,732910979636485129960335679496),(599,118207835955252),(601,940937193274485747354362814537),(602,7464243683368047141184363859140649),(604,14020102025498287939675),(607,14020102025497146990652),(608,12544348973407935283220),(611,117109935079476),(612,1080990367828877417),(616,732897075956465328004574527495),(618,140750106345637),(621,871548477895330360180477698121),(624,120956816408628),(625,4132331908230315040784),(626,136901815328820),(627,5030631864864080937448332884230327),(629,2039904),(630,1031424931324395572),(633,932349587141902486),(634,12618284568490610958391),(635,940937797737395551920573833286),(643,871548477452536442068430151753),(646,38091813840790653571327755091448397134566951059476),(648,6937316976387409642887842747416583),(650,58492847021109628928119240171479891984),(651,1085494516407263391),(652,106390194929471083222663185),(653,1040457419548074036),(656,8892253978219175354504),(657,995397782834733202),(658,59849059699060278362177552),(659,93091900341310668878880788),(660,1540298698364862486),(667,860288146155643045),(668,1761376),(671,1026941672595103796),(678,85767611654165),(680,968374536339767428),(683,117110606282804),(691,316950432383504056055675256852),(695,117110606028852),(704,136901480038559),(710,8458081755155462143760583826513961),(711,139103053660317),(712,1531276106215890964),(713,9002835359620735737908),(715,117110270623796),(717,138553498542201),(718,77681158607042338127675444),(719,1744968),(720,16980041840),(721,1139531116677685405),(725,121510330744989),(726,309518863286488021993932832784),(727,529886093996248546672640753696),(728,8560329707622524969126),(733,114852675792884723244965917),(738,67707742028225169358766222),(739,316949223900275688208460972040),(740,51180065060859120471417104012459524125),(741,100617059377302),(742,15101231225),(744,316950433453500794467644579860),(745,90717830316119),(747,102762089251001896586608646),(748,99136086609449551411879943),(749,212944729368084356829397696516),(750,38690090722570179755450373),(751,846769648611401780),(752,711654512695975969),(753,3088737),(761,500916914047723784443424059446009968771076),(762,41875631369449486008200261808541991044),(764,37480722248671019093557292),(769,106393368044190031441264672),(771,6896289166698645400124815182970884),(773,34714655894244824632004290148389011606706175033388),(774,13909227870534435774469),(776,240189082930335859501653393439),(780,93693817303195486557298695),(781,8154384221867863130260),(782,8892393620049025999012),(783,1098981673104728116),(784,316950433490470850406268731421),(785,2039880),(787,139102583955577),(789,31133566520768538924982345),(790,8892267487368790024334),(791,30225285519868054475153412),(792,9335178527112722612397),(794,316950432567980517737732759572),(795,1032480683002357715780585627668),(797,110510986133639),(799,12618036865012607402003),(800,126035239624304647532355613),(803,1062977070777794724),(805,8276109586725004828985677803298892),(806,13134545706772720951337),(808,114852675792873177366437948),(809,940940820051944596190494703693),(810,174245343505336668029150214767072457900076),(811,316949223900334239402133102597),(812,1153025970493710493),(815,38690090754111871767838776),(816,118207433285767),(817,102763675702521281626316820),(818,12685000756),(820,8892375605650314944687),(822,125906632122420),(825,117106310848599),(827,107598198429891477224464425),(833,1135023664799686749),(835,999917328065290387),(836,93696215411453565665189895),(839,1032480683002474829162308083757),(842,93694961019345754533568543),(845,316950433453518815465371533332),(846,1000370404418380144090341031980),(849,106390195001530327400423441),(851,316950433453518812716592562232),(854,7383638928809866882731962423148564),(856,38690238458672697385091125),(860,283760314582097950),(866,6287854004699945637916643044851734),(872,113944653082427319707410452),(874,886458763716739079472035536943),(879,33853944789817235360546820),(880,21270183533374453434326338367801188405),(884,1744982),(885,2535600816101957646814681428729892),(887,786518),(889,99135754568056224505733137),(893,123709286195287),(896,33853944789819433645621292),(898,124807187431476),(899,123709421158521),(901,116556621946973),(902,60452047013469530054525025),(903,89466672481053505231388713),(904,954848891298914397),(931,134152365252660),(938,124807321936022),(944,1022438075987951764),(976,93089354384378223936118804),(977,140749300940957),(986,125355600846953),(993,8855464099249048592480),(995,636377653827673173427274530994),(997,54500639962319547246204854383296004102),(1020,213856219611140),(1021,36573843218337834285187080),(1022,216055242866692),(1023,218254266122244),(1024,8191340761509711290518),(1025,213858904293420),(1026,222652312633348),(1027,224851335888900),(1034,3547445),(1042,1035953269896061033),(1043,126451958226985),(1045,126455112474729),(1048,126459139006569),(1050,3547409),(1053,3252501),(1056,1035953272043544681),(1060,8855464061865653248028),(1072,3318049),(1073,8191286718314182787217),(1076,3252517),(1079,3350821),(1081,3252519),(1087,105015844151461),(1089,3547433),(1090,126941269622481847775969294),(1092,217707194990636),(1093,11363464597822077575188),(1094,222105241501740),(1095,224854020571180),(1097,846844682090599971607034609671),(1100,4132331908230449299472),(1103,1031444175731146949),(1107,222657145061452),(1108,218259904036963),(1116,113944653082425120482689044),(1117,3099179116718851145732),(1118,3547447),(1120,222108194734179),(1124,30226798351064124178899015),(1126,3350845),(1131,1540282755446136851),(1135,3219781),(1136,3252549),(1137,1744992),(1138,3318085),(1140,3252551),(1143,93694961005834405560000519),(1144,3318097),(1148,3481929),(1149,3514697),(1150,1878068121400131634),(1152,217709342736460),(1153,127005875339414),(1155,3318111),(1158,93091014622876103441031209),(1161,140754468339879),(1163,3505286745255513260062),(1168,31133566489239492302766102),(1170,136355549028449),(1173,38690090803656415806824470),(1174,132504641413286),(1179,299612925046751744395705753631),(1180,7221300422609028972431230869250068),(1187,3514721),(1188,107598382910851808959569961),(1189,1032473428561865710277509947433),(1192,316950433158339364745715818537),(1195,15385147564608570695757),(1197,1040435979809603759),(1200,3383655),(1202,86321730297989),(1203,38690238463192242145689656),(1217,3481969),(1221,38690090808141321588875284),(1234,125357748035653),(1237,936835043887792261),(1245,111225898279992691584786471),(1265,38690090808152317913235464),(1305,1080989268317249641),(1343,12618036868861838114889),(1344,12618036870511105556559),(1345,80274080735366),(1349,316950433158339382339848183844),(1351,3416421),(1353,3383639),(1354,124825059254940277282226198),(1355,3416445),(1356,316950432973853927203907534880),(1359,1071984270166614182),(1362,93694961032856553415680031),(1365,10671546500),(1370,12819202207),(1378,36572293687334791633207316),(1379,107598235323379625314820132),(1380,3416405),(1382,15200554017583746646048),(1383,11363739315200122454036),(1390,12483698857),(1391,11437233557518980341775),(1395,9445872508951536042172),(1396,9999908916),(1397,3320765255823988736044),(1398,732891939054749636707565772838),(1405,4722911448664683872276),(1416,100617327526020),(1419,140749770719389),(1421,3514709),(1422,1085495064887853192),(1424,3449209),(1426,116010759012502),(1431,140753663148201),(1432,14429642884),(1434,100615448477828),(1435,12282159236),(1438,140754468339869),(1439,38690238458679296669671484),(1440,12617900199),(1442,10537312390),(1454,316950433490362761267774980128),(1457,11363464596172743024676),(1458,178676679950412),(1459,940942028977764200924332826669),(1463,11437260579666835972134),(1469,12544222866021097578525),(1471,140753663090845),(1473,8855464076159572877366),(1475,2596457943597154687253586328682518),(1478,140749300818077),(1479,2039892),(1485,8855464086055177527368),(1488,8855464076159304409142),(1491,14020102025497214083132),(1492,126035239624311246548402236),(1494,99136086609449551411879944),(1497,99136086640987943144570948),(1503,1026918033095172228),(1504,99136086627470547662479430),(1505,126033652947593186630729748),(1507,125357748330601),(1518,8560320698775009263749),(1529,1843320),(1530,13208332683068834390054),(1532,17249017968),(1535,9731907624),(1537,30829305680793252013326340),(1544,12544348966810663755796),(1546,12819292332),(1554,13208337187768912715823),(1558,31133234447846165530722324),(1559,140753663131807),(1560,16712114228),(1561,74357424264358147099336872),(1563,3481957),(1569,16980517047),(1582,38690090808162764548907028),(1583,100063678767145),(1590,8855401035659521876039),(1591,1135037413527888044),(1599,9298239956233342033961),(1600,792725353370058887),(1601,8855337954475728314409),(1602,8855464055267173736489),(1605,16980091054),(1610,30226466255621554296102916),(1618,125355601207437),(1631,1032480683002407281767987511332),(1632,3136320334185749331972),(1633,99136086640987943144554504),(1638,1837530776884428881),(1640,106390194929469984516341791),(1644,1531277205727518788),(1647,106390194929469434357874719),(1653,103366375375007),(1654,106390195001530326931054624),(1655,2250764014361342476316),(1657,9298276037813631156400),(1659,283758665448914974),(1660,283760314716356638),(1662,14020102025497213894715),(1663,14020102025497213886493),(1667,107598382910851807147368453),(1670,1153060606586691772),(1675,14020102025497213804589),(1679,108202698242201286787850313),(1693,17247993968),(1701,89464347826477860678443013),(1704,13909313449923613081608),(1706,11879186448),(1708,114860497225889371577262157),(1709,33853944789827131569438764),(1714,89466672332408328242364424),(1721,61151911484967872861376903478065365038),(1722,911162559152462532826010091568),(1724,16174760113),(1727,609136625549358428175966994566),(1728,76473782561661418051313829),(1732,7140220307840622786017830919241760),(1739,1107986125593895081),(1741,194072393228392),(1750,316941969976585269989035212822),(1751,37783396443450693290033181),(1756,1693422187489140809),(1757,4464621025928227135520),(1759,911162558709718157058575302673),(1762,316949223900460361084903358493),(1765,30225949719762040749342724),(1788,12544240884268099248148),(1795,316941969902775772945469136925),(1803,1044931881915957383),(1804,103365905580191),(1806,1693419985244168233),(1807,11363464596172743024660),(1813,140750106206353),(1814,2597141),(1827,30829748465705265861550086),(1831,131957436039345),(1833,38690090794627773793378324),(1834,1040435979809603750),(1835,589329584920792349826102902918),(1841,1842018980395655174),(1842,911162558709727164257830248496),(1843,114852675792889671047356461),(1844,106390194929471082820001809),(1845,74961665921338909268279441),(1848,1032480683002335197782448947245),(1852,107598235323386772274618404),(1856,15089760920264280948740),(1866,92918800089223),(1870,1693422187489009720),(1871,1693419987324559413),(1875,74961665921338910543364244),(1878,12101681162682389569604),(1880,1837521980522930254),(1882,11437256077716543168550),(1885,108202919607636519910301769),(1893,38690090808161665037238304),(1899,11437373169657520111635),(1910,5192923329947888899567644306800796),(1912,117658348167263),(1916,118211661512887),(1922,1783478785128718412),(1929,963883583378350217),(1933,1108003718115508390),(1949,118208171507848),(1950,31131795439656287464644612),(1954,14020102025498287890517),(1955,118210252169382),(1958,15237474523479968129046),(1962,93091014622876103306788905),(1966,11363757331797856657444),(1971,14020102025498287628341),(1973,111225898279995991730552877),(1982,936859235224002702),(1985,108211478896886720403791879),(1988,911162558709700129463510368301),(1994,111225898279992692591681584),(2035,111225898279994892218916935),(2049,1107986125593870486),(2050,111229919737759704090796103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15d4044821900e5 0x1c52a85ff01d6 0x2cc40b640898dde 0x15d401580890246) (w 0xae52a80070dde 0xae015804f14f9 0x17fc075857500e5 0x6f2039c1170826)) (q (w 0x1ccc63786ed099a 0xbb44208ecb09f2 0x84413f829906b2 0x61c3a4874d0832) (w 0x1cc3a381ab0406 0x45c19684af0826 0x1dc2ba831d001e 0x2954003802b00fe))) (q (q (w 0x29f437785ff0b36 0x286091812c8113 0x1dc0508073001d 0x7b44fa407380fe) (w 0x290452681ad139e 0xd64420878b1322 0x1c140fc821104fe 0x6ac101818705c2)) (q (w 0x178408b84af0826 0x166c0448073001e 0x17fc075857514fa 0xac041807f00ee) (w 0x13c52a86ef000e 0x1ce3858a7c8057 0x1c075802b009e 0x1382015c6ef0bfe)))) (q (q (q (w 0x1a0c09181ab093e 0x13e2d285ff0fee 0x3a52041c1230131 0xadc2ef800f02ae) (w 0xb4c5264089829a 0xa0412786ba8133 0x1dc70c8211076e 0x169404180988143)) (q (w 0x1e242ff80eb009e 0x1e244928026809f 0x48c2f085ff01d6 0x19b4519807c804f) (w 0xc6c20c84230012 0x1eac3c48925004e 0x3c09185ff056e 0xb12004c14d024e))) (q (q (w 0x84437283e901e6 0xadc1c18e190142 0x29344d2854e804f 0x28cc3c589911592) (w 0x240138add0cda 0x49c00781570736 0x5342ba808901fe 0x24942ff80eb0706)) (q (w 0x172004c04f0f12 0x19b45208789124a 0x2453e804f15ba 0x108a013c5ff01d6) (w 0x264456480290772 0x1e244928a330f16 0x100a014c5ff01d6 0xbc452089ff01ca))))) (q (q (q (q (w 0x1c343cf86c90d96 0x251c3e087c514ee 0x1e2c4c88999152e 0x1e242ff87f7124a) (w 0x199428d82c70992 0x80c21183b906fa 0x13c01380290432 0x29f43c485ff0fee)) (q (w 0x1c01585750012 0x29ea003c6ef14aa 0x1e52a80070aee 0x108c20e833710fd) (w 0x9e101808f0013 0x9aa014c1170c3d 0x245c309402b803a 0x6a407c404f83ca))) (q (q (w 0x1f60a7863a80bb 0x20e2aa800f0b0e 0x134003832d0756 0x20c2ab835f1c32) (w 0x20e1af8007177e 0x1c2aa80eb01ad 0x1fdc01d85868113 0x386420e83371af2)) (q (w 0xe7410f840906c6 0xd7c00385550106 0x15bc2c340838112 0x20c03e800e811f) (w 0x20e0008a4c80fb 0x33ac6bf80a1904a 0x5b45df848d0926 0xa40a4808f073a)))) (q (q (q (w 0x155403e800d0ade 0x1c14170835f000e 0x16c05040298112 0x1cb439587250e4e) (w 0x107400383830fee 0x35e412b87f680b7 0x15542be805b07e2 0x24202dc41d000e)) (q (w 0x161c1cc803b07e2 0x5b420e815100b6 0x5ac0128ab51c32 0x1c2aa8029009a) (w 0x29ec044870505c2 0x291c341801a8053 0x27d2026ca43148a 0x1a0c7038a770036))) (q (q (w 0x2dc3e188491742 0x6e026852d0002 0x1360da85230a7d 0x11f202dc3910479) (w 0x3e4008407d8722 0x381a044c35f000e 0x27ac051852d0fc2 0x28bc0088a6113fe)) (q (w 0x2241af800714ee 0xcd40b28a7a811f 0xfc426a408f811e 0xd7c00d839901d6) (w 0x23c3c487f70b36 0x6e00380890f56 0x11ec50686930ba5 0x1c0478a770036)))))) (q (q (q (q (q (w 0x38ac04f401b86be 0x6d40168ca50996 0x135424f829509c2 0x385a013c35f004e) (w 0x2b740078b410f2e 0x30c401385df05c6 0x2260b2833709ca 0x1361af8ca50099)) (q (w 0x12840c8861b09c1 0x16142bf87970bea 0xcdc044804d02d6 0x1fdc618816509ca) (w 0x6e00d80270e0a 0x1c00d80350021 0x1bec53d401b86be 0x160c026c007004f))) (q (q (w 0x6e00d80898af2 0x23e0b285570099 0x5942ab80270051 0x132013c01b000e) (w 0x9c19b84d50fe6 0x2902026c57906be 0x2462da8a771516 0x24452c89211469)) (q (w 0x940b6813514d6 0x29f43ed81f902d6 0x2c19b84d50fd2 0xa401385850022) (w 0x1c1af804d0036 0x10242e285f4804b 0x27c0488a6a813f 0x53c0b6804b14c2)))) (q (q (q (w 0x1e5c0088025001e 0x1fa453e85850afe 0x13543ed804d0052 0x9c3a88337065a) (w 0x1c1400385550036 0x161a00dc35f03f2 0x1fc400440258756 0x1c2aa802502ca)) (q (w 0x29c2004c01b06be 0x13bc05f40258316 0x106424a8f7d00b2 0x109427c8e6b010a) (w 0x6a430789cf1aaa 0x36b4564893f03da 0x14b433889231526 0x40a084330a82))) (q (q (w 0x444ff80a30b36 0x29847788a7b145e 0x1c384835f0aaa 0x6c00485850052) (w 0x44c53d40278f56 0x11dc38480270053 0x9e00d80090b0a 0x9c07c857d1499)) (q (w 0x23a004c0070012 0x243fa84d5066e 0x2b32004c35f0036 0x271200dca930a16) (w 0x17844f989df03d2 0x1f1411883d6804f 0x1a4c765404b8b7a 0x143c0f78a7b0fc2))))) (q (q (q (q (w 0x273c15b8a7d0b7a 0x3ac2bf8a0d13d6 0x13653081ab149a 0x298202cc6930001) (w 0x1ec6d640858112 0x33c00f88890bd6 0x2ea43cf83d50d96 0x25045ae8a991592)) (q (w 0x273c351850f03de 0x16d43f08a2f13d6 0x1c026852d010a 0xadc53e81ab0772) (w 0x2433282c70112 0x27ac70389fe809b 0x16d43f0808f945e 0x29ea048ca610a5a))) (q (q (w 0x9444f580e51b5e 0x6ac5c78a4d0afa 0xbc477882b714fa 0x27e00385550e12) (w 0x298404f80eb1499 0x1c02682f10122 0x2415b8a7d0356 0xb7c2c3404d8112)) (q (w 0x1c2aa892d01d6 0x29ec2de807c8123 0x15fc51789eb01ca 0x3bc40488a0d149a) (w 0xbc411c8a7714c2 0x6ac00385550cca 0x22400482b714fa 0x94311407d809a)))) (q (q (q (w 0x381c3ef8a7b0016 0x27ac4ff85b50282 0x28342968a2f14c2 0xfcc20782390122) (w 0x6ac53b83210842 0x2415b8a7d06f2 0x1c03e804d0112 0xad453b402585e2)) (q (w 0x134004837906fa 0x16f40a08b86809b 0x3bc451789eb13fe 0x6ac1dc80070aaa) (w 0x298415b859b14fa 0x224012804d004e 0x1f653d80090356 0x273c4ff801b0865))) (q (q (w 0x3bc43888a2f149a 0x188c2bf8a610aaa 0x94026802700fa 0xadc53e81ab000e) (w 0x1fda00dc0890012 0x6c04487090afe 0x23a012c009056e 0x943888a4d0a5a)) (q (w 0x1f6c15b8a7d0356 0x1c04280090036 0x29dc3f88a7a804b 0x27fa012c01b004a) (w 0x13651789eb00b6 0x1c4409a80e5170d 0x13450680eb1d4e 0x21477880250f12))))))) (q (q (q (q (q (q (w 0x6ac1dc80070aaa 0x1f6c04482b714fa 0x1c42012c0090036 0x19ec0e7404d8afe) (w 0x29345388a771482 0x1c00587f10b0a 0x1fc10b83a880b7 0x3a9c5268aab039e)) (q (w 0x1c2aa80eb00b6 0x2400d84170112 0xd2c2e4405b804a 0x1cfc2128815152e) (w 0x197c312899b1322 0xe444158e9d01a2 0x28bc4f58a7b0f6a 0x14b450681ab0772))) (q (q (w 0x19c400382b714fa 0x16c004801b0fb6 0x29f43888007075e 0x293400481ab056e) (w 0x1ca43918e5680fb 0x8dc386859d14e2 0xddc2be8169045a 0xc940d58135029e)) (q (w 0x22f42a08011098e 0x29f41c88e9d1336 0xd74541408f856e 0x23c0b6857d0e1a) (w 0x28340128a7d0356 0x2243fb8a2f00b6 0xfac00482b70036 0x150400884c7065a)))) (q (q (q (w 0x19143da402580fa 0x1f1436080250ce2 0xfac74e8991152e 0x16f451780110722) (w 0x2415b8a7d0772 0x16c506801b0fb6 0x27ac03e83990a82 0x9653d80090356)) (q (w 0x3c144d4807b1e99 0x82c213842f0096 0x290428484810556 0x8dc29682c70b0a) (w 0x27ac5268a770cca 0x1342bf8a71145e 0x2834012800b0fe2 0x6ac1dc800700b6))) (q (q (w 0x6c3ed82b714fa 0x6e0448a610012 0x2a6453586c314ed 0x1f6c2c2802701c2) (w 0xb9c184842101aa 0x10ac14b8c33194a 0x30c42c0877f07a2 0x30540d587110772)) (q (w 0xcd4332816706fa 0x2415b8a7d0036 0x2cd2012ca7b14c2 0x2e453d830b08e6) (w 0x241be8c15004a 0x164c59b40258036 0x946cb85cb0e92 0x6c19a80090cca))))) (q (q (q (q (w 0x210423b81128013 0x19c405b83430e12 0x6c00384ed0106 0x16434b8112804b) (w 0x945068a4d0002 0x2600d80070012 0x24012c3ab0b2d 0x9400d40098036)) (q (w 0x965f980088037 0x9403c801b1499 0xa2004c0070012 0x188c53d401b8c46) (w 0x1a04000402588ee 0x29345068007004a 0x22013c0090256 0x20c40e7402995d2))) (q (q (w 0x193c0038029004a 0x2012c02701a6 0xf7c4df40278cf2 0x28341ff840d08e6) (w 0x10bc48081cf00f6 0x117447c85e7084e 0x96c1558c2d0c6a 0x1c4428489151236)) (q (w 0x115c07c852d019e 0x48c07f8a610cf6 0x22400380290256 0x240938117001e) (w 0x16e4a086a2809b 0x136012804d1481 0x3e402687e114c1 0x13604480070052)))) (q (q (q (w 0x9e40018cff111d 0x26c4213849d141a 0x179c2f580411306 0x19ec48d8b1b0556) (w 0x2904067850904b6 0x1f6c53089eb0146 0x3fc02680f90a5a 0x9404480090246)) (q (w 0x2ad2026c0070052 0x27fc53b830907ba 0x24545498a7f0bda 0x2407f8085019e) (w 0x188c00380290a5a 0x1360268bf9009a 0x1f653d80570001 0x1c01280290c9e))) (q (q (w 0x93c5314025809a 0xc7458e82870432 0x28ca014c077004a 0x283401484c90382) (w 0x11dc3458697001e 0x2408b812b024e 0x16c4e340298ce2 0x16dc608831b1592)) (q (w 0x93c4f08a571c2e 0x2409180ff0a36 0x3e43ee80790a5a 0x1645068077076e) (w 0x34c531404d800e 0x1a14506804d0992 0x49c0078a7700b2 0x19c40128009022e)))))) (q (q (q (q (q (w 0x94538404d800e 0x16e127892c80b3 0x2b244c88c5f0f1d 0x283407c80cf0fbe) (w 0x166c4c8878e810b 0x289460883911592 0x16c506808513be 0x3e4004812301fe)) (q (w 0x1c2400d852d006a 0x13402c800700f2 0x1dc506401b8052 0x155400d85868053) (w 0x1c03c80090256 0x2408b8127001e 0x293400383af14f6 0x29c2003c0090256))) (q (q (w 0x1e01280070016 0xc9c50682a30645 0x3bc41ff86588013 0x29c42aa825b0bda) (w 0x1f842da852d0016 0x290427583a5145e 0x30a00dc58513d6 0x17b4778804107fe)) (q (w 0x290412d867b0bca 0x15545388a2f0b0a 0x2c00d87db0a5a 0x6c3f88a770b6a) (w 0x6e00d87f314c2 0x19d405386cd0485 0x29fc22885e714d6 0x30dc4b0862314ee)))) (q (q (q (w 0x29c45408a2f1236 0x2dec48a8a930016 0x13ac29680070036 0x290433d860a804b) (w 0x1f842dd8cff0b0a 0x25844d88a71004a 0x13ac5bd89151636 0x2c00d83c50b86)) (q (w 0x153200dc52d000e 0x24616804102f2 0x109c217890100f6 0x179c2f58ef10556) (w 0x1c12d867b0a12 0x6c311852d0aaa 0x2c53887e10b6a 0x273c27c823e804b))) (q (q (w 0x2cbc21182df02be 0xc742a687a30472 0x24616893f0d56 0x18ac0a08a9314d6) (w 0x1c77889ff14fe 0x2c538852d0aaa 0x7e407440098fe2 0x205435a831d06aa)) (q (w 0x2dec113891f0546 0x27ac2a683b907da 0x1fc40048175185e 0x16d4012862314ee) (w 0xdac29687ab0016 0x13ac003801b064e 0x15d45204009828a 0x2407c81448037))))) (q (q (q (q (w 0x16f43e24009949a 0x15fc0044025878a 0xa14506400994f6 0x10640a8ace806b) (w 0x13f401885590f95 0x47c25a88dd07c6 0x7fc10081fb0ff2 0x265c4c1899911f6)) (q (w 0x38744cd88bd11de 0x14d43ee838f064e 0x121a018c3bd0a66 0x1a400f8339039a) (w 0x2b3c15088bb111a 0x14cc02183bd0062 0x2a5c34b873d0a6a 0x23bc4cc88fb1322))) (q (q (w 0x266c40a8341117a 0x1f741c783271c3a 0x23f41ea8d728063 0x3b5c454897d04be) (w 0xc9c0fd8889111e 0x2322021c20103fe 0x259c1a386c90b16 0x1a547b383490602)) (q (w 0x2a5c40a83bd0f3e 0x23bc4c78a931322 0xc9c70e899b117a 0x1fea026c7dd071e) (w 0x12d411782f708fe 0x1a5c22b804d0086 0x265c4c188bd1322 0x38744cd88150682)))) (q (q (q (w 0xc43ee838f064e 0x2a52021c20103fe 0xc5c162404d8282 0x16e00e811c80b3) (w 0x1f5a03bc0ad03bd 0x1a242eb40798662 0x181c21f408581de 0x23e35b8a0c8113)) (q (w 0xe8a048c38d1219 0x19f4001409f8ee2 0x2e00584e68007 0xb72050c7df01a1) (w 0x16d42d640ad8fc6 0x2de3ef86e0815f 0x1baa05cc5a901f5 0x7fc0fd40bf8d0a))) (q (q (w 0x34636484288187 0x2832069c30f1419 0xc4c50640d58622 0x3a61098a0c81af) (w 0x2832075c3031419 0xc7450640f38636 0x44e3578a0c81f7 0x283208bc69f1419)) (q (w 0x1a94506411d8d66 0x49e3548a0c8247 0x2832095c31f1419 0x21c506412d860e) (w 0x1fe03f8a0c810f 0x283203ac0751419 0x9245064145848a 0x5361268a0c8293)))))))) (q (q (q (q (q (q (q (w 0x28320a7c2151419 0x20450641578436 0x57e1258a0c8103 0x28320b2c2831419) (w 0xa1c50641698502 0x5be12e825882d7 0x1afa0b9c25d0449 0x97435e417584ba)) (q (w 0x3600681ba82f3 0x4fa0bfc7090715 0x16a4668413f8e12 0x190c15e81728317) (w 0x3ec0b541918c92 0x6a60a6866a8343 0x2d8a0d5cc1508c5 0x1e2a0d8c99b102a))) (q (q (w 0x6d63ef850b1aa2 0x37e201cc0390bb5 0x2b240d68ba9069a 0x6a20ddc42d0b6a) (w 0x1f7c34d41a98f06 0x9c45b384e28383 0x5141e941cd84ea 0x58420383810832)) (q (w 0x1f7c25c8916839f 0x3f9c17e86d683bf 0x15420f4c4d90e3a 0x3a460a41fb80fe) (w 0x3c6a101c0351caa 0x114c044420b8f0a 0x35c09682988113 0x4b63f08d7481af)))) (q (q (q (w 0x592016c02d02e5 0x58c1c0417382ae 0x61c182416382be 0x8460438288830f) (w 0x45c312815717b9 0xa6419d82028427 0xd406980eb0456 0x80e093814d02d6)) (q (w 0x82c0b5833b01ad 0x7ee0a681fa81af 0x10ec1c282e502dd 0x5aa0aec33d02ba) (w 0x8561c083870a6e 0x5aa10bcbff02d9 0x2bb210cc14d0246 0x82617b820905aa))) (q (q (w 0x86e010801f159d 0x1b0c0c78f6719ed 0x387c1de80c2831f 0x266c40a88bd15f6) (w 0xef4445421d80e2 0x158426b855e843f 0x53408b85b08447 0x85610a8034844b)) (q (w 0x119a113c0fb1679 0x1e4211bc3930da2 0x1a3408585b71172 0x3a7a11cc2010726) (w 0x108a0d8c38f0362 0x7e4108423f87ca 0xe3c1318ac5178e 0x59403f822a8423))))) (q (q (q (q (w 0x846108822d02d6 0x22e573808b013d 0x1e4204fc6d901da 0x5244c88293178e) (w 0xee464581a30dfe 0x27c10883f30836 0x27ac2a0854d0b6e 0x28bc1c78123044e)) (q (w 0x3b607d823f000e 0x3ec008891302c9 0xa40fd42118246 0x3ec10880ed0432) (w 0x29ac21282c081db 0x68c6fc854f0772 0x3a7c0fc89911592 0xe3c02b8a4104ce))) (q (q (w 0x1b6422083328423 0xa240fc82671062 0x844047808702d6 0x3ec003854d0b6e) (w 0x28bc21b822713d6 0x27aa047c0ed0b42 0x3b61dc83e703ba 0x15040bd808b03e5)) (q (w 0xe4c40a80ed117a 0x2b1c08a408b800e 0x29ac00d81158402 0x266c4c88a8f0116) (w 0x10dc0038a2f1d3e 0x1f8c2cd8133011e 0x27a00dc7db14c2 0x1a345388a6b02f6)))) (q (q (q (w 0x150400d86710d02 0x166c099808f086e 0x6e3ed8a610fc6 0x27e0bd8699013d) (w 0x7e47768d0d0581 0x119c11b88b90772 0x1b643b8809f14e2 0x8e42db810b14d6)) (q (w 0x6a04fc3930a82 0x166c53087e30b42 0x48c0a4840a8037 0x1f8c00d8a768267) (w 0x5262e6801b94c2 0x6e0a485790035 0xb120a4c22d07c5 0x3560a7809701aa))) (q (q (w 0xa6014807f001d 0x1d40b4407f867a 0x151401e407582be 0x54661403d820a) (w 0x4dc0bdc807032e 0x262c57d86c5027a 0x11e42db8eb1007a 0xe3c00d8ecb19be)) (q (w 0x23ec4cd88bd064e 0x142474f8999128e 0x3dac378849c827b 0xb6c2d385b3007a) (w 0x6c0e383f50396 0x26644a388fb117a 0x183428489971306 0x20541808105071e)))))) (q (q (q (q (q (w 0x9520f9ce9f1336 0x183c75882118de2 0x1a240e281c91cc6 0x6c18081f30922) (w 0x205445e898f071e 0x3a7c4cc89471336 0xa7c7c441f38a12 0xfd41fb82908433)) (q (w 0x169c0bd8eb08457 0x5ec01e8bc282f7 0x169c1088eb1032e 0x7140e481370c1e) (w 0x86411584910d12 0x6c09e81eb03e6 0x22f44c78991071e 0x26644a388fb1336))) (q (q (w 0x142474f89971306 0x266c45e826482f7 0x3b2c74f8999128e 0x11c24541978036) (w 0x153c2a580150a5e 0x6c086821b15f6 0x2644564899b102a 0x11e74f899911f6)) (q (w 0x153c1dc80ff01b1 0x2b24212802f1752 0x13ec24740d98b6a 0x7260cb860e838b) (w 0x17420b2c22d02c9 0x183a0f9c01b0216 0x84662e84fb1a3e 0x330c00a801304cd)))) (q (q (q (w 0x39c428640158436 0x1c44c88327071e 0x1b9406a422b8036 0x2a5c5d384c081ab) (w 0x72211bc5b51592 0x3cc20c41c98036 0x87c1e1862e847f 0xe3c00d898b15f6)) (q (w 0x5640fd82148487 0x45c31284a9029a 0x5428485f283f7 0x266447d899b102a) (w 0x6c03889971306 0x98c0e3813c848b 0x22f4193838f06ee 0x92600d80711336))) (q (q (w 0x71e0e381d508f9 0xfdc02988d71805 0x2a4c55285ed009a 0x14e22c8062809b) (w 0x6c0ed8f050565 0x834062812c80c7 0x262c10f886d054a 0x235c1a3880515f6)) (q (w 0x2a4c4cd8815071e 0x1c44cb8983131e 0x90a0eac2290036 0x12440888277031e) (w 0x20ec439807b000a 0x266c40a88bd071e 0x265c4c18991152e 0x1762002c01b00e2))))) (q (q (q (q (w 0x111c480411188b6 0x12cc08881c50bd2 0x112a0c7c5b509b6 0xef41d34105820a) (w 0x9cc17b844d07aa 0x6640328bad0092 0x229c480897b088e 0x7140e585e90386)) (q (w 0x260c47d899b1106 0x2a5c56484b3132e 0x26644a384db1322 0xe4c28480bb0f26) (w 0x9b2024c01b0d26 0x66635c8cf905ee 0x1222024c5b50091 0x19627e806508aa))) (q (q (w 0xc041a7854503a1 0x266447d899b102a 0xc9c1c9801b0f26 0x7fc2848dca8387) (w 0x153c08281c919da 0x16dc0f5823915f6 0x251c4c88ac90216 0x266c45e86191332)) (q (w 0xe4c00d86930f26 0xf04131410b864e 0x260c28481af096a 0x6c3498793132e) (w 0x17720e8c3bb0726 0x1e7c050421f8036 0xfdc1b840a1877a 0x265c11782d905ee)))) (q (q (q (w 0x1a4c3c9899b117a 0x8e619383930036 0x4143ff86b11111 0x150c24242438036) (w 0x69e46081e9034e 0x5d473c844f0741 0x69c31482011782 0x1ffc402896b1202)) (q (w 0xa4415781370ff2 0x8b40e185a70432 0x11dc28482490392 0x2a3c4c7864f0f12) (w 0x260c4cc894711f6 0x186410f8991132e 0x1a4c3c9899b117a 0x42c19383930036))) (q (q (w 0x135c0cd41758472 0x1b243a089170de2 0x2b240e084c10b22 0x6c34987931322) (w 0x69e1798cf28337 0x3f41fa83f71111 0xef42f380e681fb 0x14244dd8e470156)) (q (w 0x3f9a055c45908ae 0x6c423081c90f76 0x30c01888e9199a 0x235c2af8889111e) (w 0x8f401982a7126e 0x5042f682390d2a 0x251c4c78a930d26 0x23bc4cb89831332))))))) (q (q (q (q (q (q (w 0x266c40a8341117a 0xc9c1c9801b0f1e 0x23bc45d821c8187 0x1e3c4cd88bd064e) (w 0x229a073c01b0726 0x70e66f81e508f2 0x2a5c5d481d30f89 0x87c01c41d38b6a)) (q (w 0xd044c88ac9020a 0x1e3c4cd8815064e 0x8aa0f4c01b0722 0x9ac34b80b7069a) (w 0x6bc1f181e904e6 0xc9c05081050682 0x205444188bd043e 0x26442da8ac91336))) (q (q (w 0x7a600d83910f1e 0x200c437839f0541 0x1e7c4b589730dbe 0x1f1459f8d4b0e7e) (w 0xdfc3e08ba903a6 0x16d4564899b1106 0xe443c78991152e 0x70c21c41d38036)) (q (w 0x356446e81eb0cbe 0x200c4468cef067e 0x22f41fb81c70396 0x26644a38ac91336) (w 0x1e3c4c88a970b6a 0x70e1cb801b0722 0x8ae2da86ad0381 0x90409880610a29)))) (q (q (q (w 0x8ac081819d0ff2 0x23c44b988c70792 0x2194436886f10d2 0x1ae413687fb041e) (w 0x2b244cd88830386 0x2a5c2da8999128e 0x6c1c8878f1322 0x153a030c1d3072e)) (q (w 0x266c44186571a96 0x6c3c789911592 0x2064280806e8387 0x200c32a82350396) (w 0xa8413685c719ee 0x1cfc3cf842d0c66 0x220c3e08ba90f8a 0x2a5c4cc89471336))) (q (q (w 0x26444ab85b50386 0x1be00d83910f1e 0x7ac0c586111b89 0xe5c00d83f719de) (w 0x16d417481c08317 0xcbc071837683a7 0xf24716810e81c7 0x245c3198cd8821f)) (q (w 0x371405d84d303be 0x74c071810f033a 0xe5c0c586b904da 0x22f4030895700de) (w 0x251c564899b1106 0x1e3c4c88a971332 0x16d40e181e90036 0x140474040618722))))) (q (q (q (q (w 0x120c21c8c9511ce 0x16d44cc89470396 0x185a037c01b0f1e 0x2ee241806b03e2) (w 0x1ff443084390206 0xff446788d511be 0x9b42e3823500de 0x12fc3e284b10552)) (q (w 0x266c441837f1752 0x26644a38991152e 0x16d40e1801b0f1e 0x40e145828d0722) (w 0x2b240e58d5900dd 0x26644a38991152e 0x1be2da801b0f1e 0x125c6ac85f70c1d))) (q (q (w 0x218448380bb0872 0xff446788d511be 0x3d14353823500de 0xf1c156826d0b8e) (w 0x266c4418103054a 0x251c4c88a971592 0x70c00d878f1332 0xa2c14683910b6a)) (q (w 0x7f43678cbe80df 0x1e3c4c8806100de 0x1862da801b0722 0x2ea43e2801f0dbd) (w 0x7e2da8a97046e 0x7ac32f81310871 0x3f4677833f11c2 0x266c45e83f7038e)))) (q (q (q (w 0x264454b85b51592 0xe5c00d83910f1e 0x674065818c80df 0x231c11583c9034a) (w 0x21bc43488f112e6 0x6c134820f10da 0x32e34686970b6a 0x16d40e086df0a9d)) (q (w 0x197c36f81f481fb 0x38c01c833f06ee 0xb5c065826b01fa 0x22f403786b919ee) (w 0x2b244cd88351106 0x2a5c2da8999128e 0x1a3400f839703d2 0x1e3c4c880610d2e))) (q (q (w 0x8aa01cc01b0722 0x200c677896b0212 0x8400b826a80df 0x153c009802a8043) (w 0xe4037822f0042 0x266c441801f072e 0x1e3c4c885b51592 0x1a5c0f4801b0722)) (q (w 0x6ba009c0610d1a 0xe4413180a1020a 0x1e2c4c885b51592 0xc9c1a040218036) (w 0xe61de8cfc8057 0xb2c1f181c719ed 0x2840828021035e 0x2b244cd88bd043e)))))) (q (q (q (q (q (w 0x264454b85b51a2e 0x1861c8801b0f1e 0xf8c16581c719f1 0x1e3c4cd88bd16de) (w 0x239406d406f8036 0x4740ab82888143 0xf1431040818102 0x356c7b340cb8036)) (q (w 0x19440240e3851a 0x33fc1eb8101111a 0xf142de8637004a 0x18c460a4065952e) (w 0x11d40cf8f4714d6 0x564758856d007a 0x27fc51784790f0a 0x23ec29d84a3149a))) (q (q (w 0x251c28486170b4a 0xf9c2d187a51332 0x1e2c6dd8a7d0bca 0x27fa07eca770036) (w 0x40e5268a7102f6 0x29dc08185a314f9 0x1c2c30b40fd81fa 0x1e2c4cc89470a12)) (q (w 0x3f4084ca770036 0xa46c0816881fb 0x82c21d80d30ea2 0x28bc0ac814d1206) (w 0xf9c2d189ff027a 0x29f452687a50b1e 0x3f607e8a770946 0x6c52685b51d95)))) (q (q (q (w 0x3f608480fc821f 0x6c28480991d95 0x3f607e810994ee 0x11bc0af817d0ad9) (w 0x113c34341318f0a 0x55e02f80290912 0x55c0b681311689 0x245c0bd8a2f02b2)) (q (w 0x293453885b50b66 0x179428484cf0aaa 0x1e2c4cc88fb0b16 0x6c6dd8ecb0036) (w 0x7ec51741318a12 0x23a421a813d134a 0x16cc47d8901122e 0x36ec76589990b16))) (q (q (w 0x14242aa801b0f16 0x19ba0bec7810c9e 0x2c943b1856d09e2 0x1e040ac814d0416) (w 0x43c0be418b88da 0x133c0988509149a 0x3f4252810914ee 0x1d7c10540fd9482)) (q (w 0x1dc4371815f0fae 0x67c0b68a6b168a 0x28bc3c2815902ae 0x3ac409e803d07ce) (w 0x16d453e85a508f2 0x23ec284801b0c2e 0x73c517410f9332 0x25cc437820d04ce))))) (q (q (q (q (w 0x151438b8f6b0dae 0x1374179842f085a 0x27fc48b8f951b12 0x265c47d8983021e) (w 0x129c2aa878b1332 0x185c2da85a70bca 0x1e2c2f185090036 0x3f45268dbb0036)) (q (w 0x43e203816281fb 0x42452080fd14ed 0x34ec11340fd9482 0x3b2c2da8a7d0213) (w 0xa2098c7090036 0x48c0a680d70876 0xdc5a2816c81af 0x4f62f48901088e))) (q (q (w 0x13c05985890949 0x254598813d13fe 0x4ac29080df01ba 0x13ec30089cf17fe) (w 0x155409884f90a16 0x251c0f289911592 0x13e00d878b1332 0x37653e87090211)) (q (w 0x184c28584fb015e 0x26644a3804f0c2a 0x1c2400d8a4d0f16 0xfbc4c5404f81fa) (w 0x2902057c01b04ce 0x1fac047404f809e 0x27ac0f9808f94fa 0x293402780fd0e12)))) (q (q (q (w 0x51c1b7813c809f 0x65c517815902ae 0x23ec4c88ac90bca 0x43c5a240df9332) (w 0x2d1207ec157028e 0x3cec084c0ff0cc6 0xfcc0f181810052 0x3f4517838f010a)) (q (w 0x155406f89ff02a6 0x2b244cd88bd0bca 0x1e2c4cc88fb1322 0x35470c40858036) (w 0x31c3fb89cf07ce 0x27fc24489a5171a 0x71426b809305e6 0x251c4c180851f2a))) (q (q (w 0x1e2c4cc899711f6 0x17fc00d878914ee 0x22e2049c6090c0a 0x3cec0fc838f01fe) (w 0x3f402f8289145e 0x29ac4ff84890226 0x2140dd81c509ae 0x23ec4a380dd01f6)) (q (w 0x24c3c589911332 0x6c2f286050c12 0x343a8849a810b 0x1d404b82bd0416) (w 0x2ffc60a840102be 0x361f3823f01e6 0x5ec13e81370489 0xdc0068a2f0492))))))))) (q (q (q (q (q (q (q (q (w 0x2cc41f9816d168a 0x273c5ff8121047e 0xf9c2d28a7703da 0xfa006c5b514fa) (w 0x43c06980eb168a 0x22421a4037839e 0x3ad42168bc1008a 0x8641e686c5041a)) (q (w 0x23a401e898b04ce 0x3ac4480886f119a 0xe3c2d985a70a12 0x22f42da8047064e) (w 0x26445478ac91336 0x265c4c1899911f6 0xb1201fc01b0f16 0xf9c70c809d0dce))) (q (q (w 0x1bd41ca8290808b 0x34c0758e650532 0x8640fc804505e6 0x64c00d898b04ce) (w 0x3ab479d40458a12 0x129402280ff0a8a 0x23ec4c1803f099e 0x28bc3c58999132e)) (q (w 0x344ff85a3006e 0x6c2d285b514fa 0x29dc28481930aaa 0x346cd860e801b) (w 0x3600d8a770a12 0x117c0b680951661 0x13ec4e7810917fe 0x251c30784f90a16)))) (q (q (q (w 0x16d44c889991592 0x21400680dd0f16 0x1ff2006c04f0036 0x3bc421854f0436) (w 0xc9c1c78689057e 0x345204037820a 0xfe0a78288801b 0x322a006c00d1499)) (q (w 0x3cc7a38419028a 0x7bc53e89cf07fe 0x27ac51781f303d6 0x8fa022c04f001a) (w 0xdc4e783b907e6 0x2640f581ef03ba 0x22f41c7855513d6 0x2644564899b102a))) (q (q (w 0x34027801b00e2 0x7ea006ca4d008a 0x15c5178bc70f02 0x14f40c34045801a) (w 0x5ac20781090052 0x4d411681bf038a 0xfcc2488373006e 0x16d409983d30832)) (q (w 0x1e0406e80fb0c4a 0x290402b809b178e 0xe3c1b586710aaa 0x266c40a88bd064e) (w 0x26644a389911592 0x2f201bc01b00e2 0xdc00640478306 0x19040474037808a))))) (q (q (q (q (w 0x29044f5809b0d22 0x1c44c8838f001a 0x293401b801b008a 0x151c01e854a801b) (w 0x114c0348cc1093a 0x3364242848b094e 0x5ba01bc4250892 0x101420a80971902)) (q (w 0x1d8c3aa9003070e 0xaec4b280370322 0x2644564878502b2 0x444284878902f2) (w 0x1e4c4cc88fb14e2 0xe4c53b8247139e 0x28bc00d8a410f0a 0x4340cd4037801a))) (q (q (w 0x63c26d82790486 0xdc3b88a7d0b6a 0x29c428481110006 0x2a5c5648a4114ee) (w 0x26644a388fb1322 0xe4c3c989971306 0xe2aa801b001a 0x2904538867714d5)) (q (w 0x1e4c4c88a8f0006 0xe00d800d0726 0x29c462e811103c1 0x290404c854d14ee) (w 0x263c4b089911592 0xe4c3c9899911f6 0xe00680030036 0xc940de81551689)))) (q (q (q (w 0x7e445c83530b4a 0xc543728097058a 0x56440a83e71206 0x260c3b8817f139e) (w 0x266447d8a77132e 0x266c44187891482 0xde1c9801b0f26 0x6f429e833d0f8d)) (q (w 0x25943308097001e 0x3fc1f389030576 0x18943c08159006e 0x260c3b8817f139e) (w 0x266447d8a77132e 0x266c44187891482 0x28bc1c9801b0f26 0x5841ff83da806f))) (q (q (w 0x29f43fb804913fe 0x193c00685ff0f12 0x290453b8a2f0006 0x3fc02f8146808b) (w 0x29ac4d280f11986 0x28bc53b8045006e 0x1e4c4cc88fb1482 0xc00d800d0726)) (q (w 0x3941dc8194806f 0x1a8c30b81a3139e 0x27ac04c854d145e 0x26644a389910036) (w 0x341c987930a12 0x29dc01b80030036 0xffc77c40039482 0x113c2f281ed0ada)))))) (q (q (q (q (q (w 0x142c0da860f0c2e 0x5643c2801b00d6 0x5740074037945e 0x84408440458f0a) (w 0x2594022866101fe 0x6c5388037139e 0xde2da8a2f02b2 0x5b421d805f1ac9)) (q (w 0x12a40fc8b45001e 0x1a6436e82210c8e 0x29ac01b89030c4a 0x310c69d81bb01b2) (w 0x220c2ff8159074a 0x25844c88ac91336 0x1e4c4cc8947131e 0xc51781930e12))) (q (q (w 0xde006801b0726 0xbc103802d00f1 0x1dc43eb81bd0eb6 0xbe10081ac805b) (w 0x27a01bc0371481 0x27ac0f98a7d1a76 0xdc022c7090bfe 0x5d2001c00d0006)) (q (w 0xc0df81030f02 0x17e201bca77001a 0x2eb40dc871f09b2 0x86475a826104be) (w 0x22f44c58267015e 0x12d44cc88fb1336 0x1e4c4cb89830a12 0x3ac2024c01b0726)))) (q (q (q (w 0xf40168bb3200a 0x29ac02480ff0a8a 0x265c4c1899911f6 0x16cc2d385a50326) (w 0x266c40a80ed0a12 0x29f41c9801b0f26 0x1b1c0cc402d8b6a 0x394c4a4809101de)) (q (w 0x220c45e8201085a 0x2644547899b102a 0xb400d83930f26 0xc2aa8a77006e) (w 0xb600685b30b6a 0x4540768ae714d5 0x1c241c98a7d1a76 0x20542d285b5005a))) (q (q (w 0x1e4c4c88a8f1336 0xc00d800d0726 0x16442138048805b 0x26440178ac90a9e) (w 0x26644a385090c1e 0xde00d83930f26 0x54c0f388630161 0xdc07f80ef07e6)) (q (w 0x64c45e855514fa 0xbc535813f139e 0x220c4cb89831322 0x7244ff88fb1336) (w 0x29dc284860f0bca 0xe4c3c98999128e 0x33dc01040378036 0x12d401b80390056))))) (q (q (q (q (w 0x205453b85090392 0x251c4c88a971336 0x1e4c4cb89831332 0xde10f801b0726) (w 0x1c2453e8d3b0115 0x1840098020807b 0xdc384803d0056 0x266c40a855514d6)) (q (w 0x1e4c4c8802f043e 0x34016801b0726 0x60c27940138006 0x4e0098a408043) (w 0x42c0e8402d8132 0x1143d081dd14ee 0x266c40a89eb0a9a 0x87c00d83930f26))) (q (q (w 0x2644564802d020a 0xc00d83930f26 0xe5208013001a 0x11b40078e4f02e5) (w 0x6a4254843b0cce 0x45c3c28625029a 0x2c5c0698c148027 0xef41e18888805b)) (q (w 0xde36e8058805f 0xf4a01ec11d007d 0x189434c85170cd2 0x256c0408b10807f) (w 0x11ac028840501d6 0x1e0c0a681270c4a 0x1262328494808b 0x18940a681170ccd)))) (q (q (q (w 0x94c54f8166809f 0x2d92028c3d30dfe 0x1c7c38e81d90de2 0x186014816c80b3) (w 0xb63fb802d0839 0xc8404b8c150831 0xc840238d7880d3 0x101c0a883810832)) (q (w 0xe1c03f8214808f 0x1d63c18123029a 0x4940a8815b00c1 0xd4409c8b6280c3) (w 0x17ac0534079864e 0x1e0c027407f8bce 0x1b24062871e809f 0x181478280391ce2))) (q (q (w 0x21740f8805303aa 0x54114804d000a 0x22f44c78509064e 0x264454b899b102a) (w 0x265c4c1899911f6 0x14e004801b0f16 0x1584158804316c5 0x39c018813b0446)) (q (w 0x30c00a84b500ca 0x205445e8991064e 0x23ec4c78a931336 0x142413c83931332) (w 0x6c3c589971306 0x16a428340318012 0x3445b3869c8087 0x1640bb88e1184a))))))) (q (q (q (q (q (q (w 0x2400d8901114e 0x295200bc489002e 0x245268a610006 0x16606b8a548007) (w 0x262c4cd82a50081 0x106004801b0f1a 0x6cc75d84dd14fd 0x8141a2873b0e7a)) (q (w 0x6c409d8e710312 0xc9c1c78f830082 0x2a5c4cd881508ae 0x263c4b08a931322) (w 0x19fc3c5899911f6 0x1061e180090036 0x140c2dc86510909 0x104294818880cb))) (q (q (w 0x266c40a8457064e 0x263c5498991152e 0x2400d867f0f16 0x36c27b864a8083) (w 0x264454b80010e02 0x23ec4c789611526 0x2400d878b1332 0x20644788e708ae)) (q (w 0x183c1e285ed0175 0x16e403284850912 0x223443080810a06 0x251c47d8991152e) (w 0x6c34b878b1332 0x282042c4570012 0xb346ad897103ae 0xe47b38345083e)))) (q (q (q (w 0x264454b80010726 0x23ec4c789611526 0x6c34b878b1332 0x1b2044c4570012) (w 0xd144be87c10df2 0x224040888f092e 0x263c4b08991152e 0x1a5c3c5899911f6)) (q (w 0x1b622b80090036 0x2fd47aa84311e79 0x20541c9806d0c9a 0x25844c88a8f1336) (w 0x6c34b878b131e 0x1a3c733406d8012 0x20654b80090036 0x6c1a0873f0759))) (q (q (w 0x15e438340898012 0x22e29c800914c2 0x5a423880e9001d 0xbac01480d30016) (w 0x3d1c21d89030ec6 0x5642ba818b0416 0xa401a400b829a 0x53403a80110296)) (q (w 0xd42014ca2f0246 0xa2201ac34f00b6 0x52202dcbff01e6 0x3cc0b68169026a) (w 0x1ba203ac00917fe 0x18a047c0090ce6 0x1a442848053000a 0x1341148999128e))))) (q (q (q (q (w 0x266c45e898f071e 0x2400d808b00e2 0x20ec43980b4800b 0xe3c0a18034809b) (w 0xf3a029c3270012 0x263c54988bd1126 0xc9c1a8834f003a 0x1c44cd8815071e)) (q (w 0xe2031c0090036 0x17b478283fd0b72 0x12441f182d100c6 0x7402688d100a6) (w 0xc9c1c7834f06a2 0x2a5c4cd8815117a 0x8a400d80711322 0x5200ec08b0012))) (q (q (w 0x266c40a80050d22 0x22c038899911f6 0x278a002c0090036 0x2400d850b00ce) (w 0x440b28372802b 0x48c07d841907e6 0x29dc0028a40809b 0x22f4193838f009a)) (q (w 0xee400d80711336 0x15043748009003a 0x162be808f0c9e 0xa400ec02d145d) (w 0x142a085ff0f12 0xb6004803b0116 0x3ac51787f7162d 0x1e24014802d07a6)))) (q (q (q (w 0x142a0808b0bfe 0xd6a016c0090076 0x645c181290426 0x2ffc07989ef004a) (w 0x26444df81eb152e 0x14246dc811b1d96 0x6c5108a2b019a 0x22c2de80090bfe)) (q (w 0x26c07285ae8033 0xa400c814d02e2 0x150401689eb0b7a 0x240458555000a) (w 0x2401d8a7d0afa 0x2954009800a8033 0x1400c8a2f00b2 0x243c48586800b))) (q (q (w 0x2e002808b0bfe 0x1ff40b688710151 0x29408280ff021a 0x295429680a3019e) (w 0x22f4193838f149a 0x1c44c88ac91336 0x6c002864f0116 0x2e00580870012)) (q (w 0x2c009c5750019 0x2e00480050116 0x13c0d086fd1e25 0x5345e3809b044a) (w 0x68402240198ce2 0x19c400c80870406 0x29545178001029a 0x2c0048005149a)))))) (q (q (q (q (q (w 0x2404580050026 0xb6417d8884800b 0xe3c11d8adf0daa 0x266c45e8b21064e) (w 0x6c038898f12c2 0x14538400b8012 0x14c31f80788027 0x3e0c4cd8815071e)) (q (w 0x263c54989610cfe 0x66004801b00e2 0xa600485ed126d 0x86c03a8015139d) (w 0xac403d80110192 0x10400c802f0052 0xe3c33f84570016 0x266c40a88bd064e))) (q (q (w 0x1504009801b00e2 0x29f452080090452 0x295404580090076 0x4e517800b8afa) (w 0x39a409a8217139d 0x1844ff8ef11256 0x2984004801b024a 0x660028a710af2)) (q (w 0x44c53f807f14d5 0xf1402d8065167e 0x2a5c4f5870d0b7a 0x263c4b08a931322) (w 0x6c3c5899911f6 0x290422b87090012 0x290400c800514e2 0x251c53085410022)))) (q (q (q (w 0x4c2bc878b1332 0x27aa009c0090036 0x19401283b9003a 0x11745d980170d92) (w 0x29dc22b80430a12 0x260c0098a711482 0x2a5c4b088fb128e 0x263c4cc8997151e)) (q (w 0x6c3c4878b1322 0xec0058541000a 0x15c004857914c2 0xec53e80050012) (w 0x2e52a857d0012 0x1e24009c07d1499 0x5e00480050016 0x2a4c01e8e1909e9))) (q (q (w 0x2dc4c780fb0772 0x2984038883114ee 0x28bc00080f9004e 0x6c526870714e2) (w 0x11dc00480050016 0x159a00bc017010e 0x7e42a689eb078a 0x51401e82890356)) (q (w 0x29dc03981a101f6 0x298404386711062 0x4c00080f9004e 0x293412b870714e2) (w 0x14005801b0f12 0x1652a80170012 0x15c4006400b8aea 0x14e400480050016))))) (q (q (q (q (w 0x15d40014005800a 0x3dc2aa85730ae2 0xe00480050aea 0x24001862714f9) (w 0x10c428888ba8017 0x252c1ab87450656 0x220c4c882011eaa 0x263c549899b102a)) (q (w 0x6c00283930f1a 0xc52a400d8012 0x124434480348027 0x22f400480050726) (w 0x146200bc327102a 0x194c44c8aeb03da 0x6bc39e821d1a96 0xf8c019855f11ae))) (q (q (w 0x1a542f680c307ee 0x220c45e8aa50282 0x263c5498991152e 0x20540158999128e) (w 0x141c9878d1336 0x226200cc0090036 0x87410d8d4b002a 0xbc158813b00f6)) (q (w 0xc9c44188bd077a 0x1e344cd88150056 0x2400d80050726 0xe42dc80e2802b) (w 0x18c0198cf70bd6 0x2a5c00a8053002e 0xac4c78a931322 0xe4c3c6899b102a)))) (q (q (q (w 0x64004801b000a 0x1b4c05c849c802f 0x1ac0f881db05de 0xb2c4b988590ff6) (w 0x98c0ff88070ff2 0x5c11782a11dae 0x20540158999128e 0x266c45e832711de)) (q (w 0x6c00283930f1a 0x5200bc0190012 0x205410080910542 0x141c9878d1336) (w 0x5619380090036 0x12b4032855b0c1d 0x6bc4b983e30da6 0x4040838039100e))) (q (q (w 0x149c2de83c5004a 0x2a5c2cf8015002e 0x26644a388fb1322 0xc9c47788150056) (w 0xe4c3c6899b117a 0x64004801b000a 0x167a00ac5410026 0x4c00280150062)) (q (w 0xf1402540158a82 0x251c4c88a970036 0x8a00bc0091332 0x663ff80090036) (w 0x28bc005801511c5 0x7612b8a7c802b 0x2400a80830025 0x8e3fb82ba802b)))))))) (q (q (q (w 0x18b417c80210531 0x3a010c0b30a3a 0x25c04a82f900ee 0x3e0ad8185036e) (w 0x227c13d8761040d 0x3c3bb85ab0bfa 0xc344d58054801f 0x3c28e80210166)) (q (w 0xc4ff815102b6 0x34ec5bf400f824a 0x4c01d801514ea 0x17b408c40218012) (w 0xe4c3c68999128e 0x24009801b000a 0xfc17a8488804f 0x273c4ff850b00d6))) (q (q (w 0x1e344cc88fb002a 0x4c00d80050726 0xb0c53640298012 0x1ac244842518da) (w 0x3841ff81510de6 0xc01489f91396 0x266447d801506d6 0x6c00283930f1a)) (w 0x15f42cf80270012 0x2994c2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,66527433515093),(1,1761333),(2,434216),(3,52),(4,120),(5,14295203893),(6,257522056758416177896041652252),(7,4888627758725750311976878614159390),(8,1351764),(9,704565),(10,12214665269),(11,933444572722440742090175791133),(12,7707625157974313763980676750688260),(13,1056889),(14,14363033724),(15,69288605738236870723005197246792171564),(16,7859020108719004123189),(17,76171477301769266097528977),(18,114852675792881974801506333),(19,5313130720920810725407),(20,567044245697622704851702841397),(23,1783494176009527342),(27,8892362071208375910540),(28,14020102025497213886517),(29,139102516093015),(31,8892371100948290068637),(35,1085470876571525277),(36,70126220870273081382830216),(40,8892375605647831916701),(46,1531277205459083332),(52,8892177420873800753293),(54,20771459319056864424069302102176137257),(55,170161290001527009543890547077605895798822),(57,138552692973661),(64,15385147558008480768045),(66,1393949038524383453655435465969826847628034089),(68,940927521757194291344950272041),(70,117108592148510),(85,275381985906388451279554875811200428612611666128240679),(86,36574175475930884292730897),(91,2535600815799467865425403315675189),(95,309521583996807486059332313124),(101,37783433413500031824470045),(103,1531277205459083284),(122,623968931301380389701591408676),(123,109959283810345),(130,1531274456545533971),(143,309503447969474753250602401796),(150,911161652015335430038917611568),(151,732891031327367257607949852689),(184,12282282143),(191,33618195383758859592615394661762724853777923645457),(211,9298276037813631156273),(230,284382280271215619081494020018362703340778794818600968),(251,2596457950851078539804142595244061),(260,500944828139923408538611804109724145016873),(271,4464494902046164852741),(280,106390195001530327400898639),(334,107599010140684363212816420),(344,767541262541967955258090176534),(349,140749770563729),(359,66801010639403517983424648),(416,93091900048575593386975273),(436,14647093138680357363716),(489,12685000861),(518,99136086609449551411879953),(537,12618009843415648755743),(597,732910979636485129960335679496),(616,732897075956465328004574527495),(658,59849059699060278362177552),(678,85767611654165),(710,8458081755155462143760583826513961),(719,1744968),(769,106393368044190031441264672),(782,8892393620049025999012),(795,1032480683002357715780585627668),(899,123709421158521),(903,89466672481053505231388713),(1024,8191340761509711290518),(1034,3547445),(1043,126451958226985),(1089,3547433),(1118,3547447),(1143,93694961005834405560000519),(1149,3514697),(1180,7221300422609028972431230869250068),(1187,3514721),(1192,316950433158339364745715818537),(1200,3383655),(1217,3481969),(1245,111225898279992691584786471),(1343,12618036868861838114889),(1351,3416421),(1353,3383639),(1355,3416445),(1380,3416405),(1463,11437260579666835972134),(1485,8855464086055177527368),(1546,12819292332),(1599,9298239956233342033961),(1601,8855337954475728314409),(1602,8855464055267173736489),(1667,107598382910851807147368453),(1693,17247993968),(1706,11879186448),(1708,114860497225889371577262157),(1759,911162558709718157058575302673),(1765,30225949719762040749342724),(1912,117658348167263),(1966,11363757331797856657444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2570404 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x106403480371829 0x29fc3a283408057 0x2a4c4cd881500da 0xe4c009878d131e) (w 0xb6004801b000a 0xb4538869900a1 0xac1dc83d3058e 0x400a80111aaa)) (q (w 0x29dc06080090026 0x17b40078a768023 0x84014859f0022 0x3e5308013002a) (w 0x5440b8870f02d9 0x270464180ad011a 0x1e344cd8883002a 0x6c00283930026))) (q (q (w 0x4638481250012 0x1e24008817f139d 0x266447d899b1106 0x1e344cb89830eee) (w 0x2400d80050726 0x1e2401140118afa 0x4c01d8021802a 0x3c00887090012)) (q (w 0x15f451f400f94c2 0x11c1dc800c8023 0x4c00089ff14d6 0x5c2011c0150012) (w 0x272c4fc806b0956 0x167c013802314ca 0x1e344cd8883002a 0x14004801b0726)))) (q (q (q (w 0xc6416781bc8047 0x34ec15d4027812e 0x3052014c0150046 0x73420c805f004e) (w 0x8040068f5d0772 0x220c000832114d6 0x49454b899b102a 0x4c3c68991151e)) (q (w 0x14004801b0726 0xa453b80150182 0x3c53080230b3e 0xbc2dc8368801b) (w 0xa7405f89391a0e 0x2e6c10089510412 0x4008857d146e 0x260c4cd88151106))) (q (q (w 0x2644547803b132e 0x6c1c980130f1a 0x4638480050012 0x31fc4e6812f14d1) (w 0x8e00480050726 0x1ac36480ab04e5 0x271c6428dbf081a 0x23ec441801506d6)) (q (w 0x1c244cb89831332 0x2a5c4cd88150112 0x6c009878d1322 0x5600480050726) (w 0x254409683b9034d 0x220c3c48023002a 0x1e344cb89831336 0x2400d80050726))))) (q (q (q (q (w 0x5653085090e12 0x4400a80210011 0xec007800d0e12 0x27ac004801314c2) (w 0x8cc32d400d8af2 0x62007c457010a 0x1b244dd82f709a2 0x4628480170462)) (q (w 0x1e344c78961001d 0x6c00283930026 0x1874538400f8012 0x7e401286c114d6) (w 0x32c39d800f03ee 0x16f42c680810072 0x264454b800d078a 0x6c00283930f1a))) (q (q (w 0x29842cf800b0012 0x41c080801114ee 0xf142de8637004a 0x220c530859f0016) (w 0x251c4c88a971336 0x1e344cb89831332 0x4c00d80050726 0x29342bc800d0012)) (q (w 0x600480130002 0x2400086970b3d 0xc00e800b800a 0x144138000801b) (w 0x13a4024400f8012 0x179440081e7094a 0xfcc135860f00be 0x2dbc03784a71ab2)))) (q (q (q (w 0x10946e5834d026a 0x23bc4ff82b1023e 0x15340408105064e 0x2dc10f805d019e) (w 0x29340398a2f0866 0x2a4c4a3800f0026 0x22f44418ac9152e 0x266c4c8898f1332)) (q (w 0x19c41c9801b0f1e 0x434686930d2e 0x1eac004800b000a 0x1c1c530400f801a) (w 0x2c001800f0023 0x3dc000400f8012 0x3e0078009000a 0x149200ac00b1499))) (q (q (w 0x180c0f6855d089e 0x3d401f89ff1de2 0x109400f834d14e2 0x33c02e8a770102) (w 0x4c00a852d0b6a 0x26645648a93128e 0x6c3c78991131e 0x1a3434986970726)) (q (w 0x2400280010d02 0x343d5800f0006 0xc004800b0022 0x14000868d14d6) (w 0x70012 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h32 h44 h58 h59 h63 h80 h92 h108 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u76 := (R (R (R Z3939 u12 12) u63 63) u127 127)
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u96 := (R (R (R Z4078 u32 32) u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3322,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z898,Z4017,Z898,Z898⟩,(R u96 Z1580 96),Z2437⟩,⟨⟨Z183,Z3514,Z183,Z183⟩,(R Z1036 u92 92),Z1830,Z2656⟩,⟨⟨Z465,Z3665,Z465,Z465⟩,(R Z1206 u32 32),Z2020,Z2842⟩,⟨⟨Z645,Z3828,Z645,Z645⟩,(R Z1388 u92 92),(R u108 (R u76 Z2267 76) 108),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3372,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z928,Z4053,Z928,Z928⟩,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u57 Z2490 57)⟩,⟨⟨(R Z298 u69 69),Z3550,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1079 21),(R u101 Z1891 101),Z2678⟩,⟨⟨(R u76 Z496 76),Z3716,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u96 Z1228 96),Z2053,Z2890⟩,⟨⟨Z686,Z3868,Z686,Z686⟩,(R u21 Z1462 21),(R u101 Z2322 101),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3420,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z959 u17 17),(R (R Z4113 u63 63) u127 127),(R Z959 u17 17),(R Z959 u17 17)⟩,Z1754,Z2586⟩,⟨⟨Z353,Z3591,Z353,Z353⟩,(R u85 Z1111 85),(R u101 Z1935 101),Z2753⟩,⟨⟨Z531,Z3759,Z531,Z531⟩,(R Z1282 u81 81),Z2117,(R u57 Z2926 57)⟩,⟨⟨Z725,Z3906,Z725,Z725⟩,Z1517,Z2347,(R Z3181 u58 58)⟩⟩,⟨⟨⟨Z147,Z3473,Z147,Z147⟩,⟨Z992,(R (R Z4140 u63 63) u127 127),Z992,Z992⟩,(R Z1788 u33 33),Z2636⟩,⟨⟨Z406,Z3635,Z406,Z406⟩,(R u85 Z1158 85),Z1983,Z2794⟩,⟨⟨Z557,Z3784,Z557,Z557⟩,(R Z1336 u92 92),(R (R Z2194 u44 44) u59 59),(R u121 Z2942 121)⟩,⟨⟨(R Z772 u80 80),Z3953,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u96 Z1539 96),Z2379,Z3278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z903,Z4030,Z903,Z903⟩,(R u96 Z1587 96),Z2444⟩,⟨⟨Z190,Z3521,Z190,Z190⟩,(R Z1041 u92 92),(R Z1843 u44 44),Z2660⟩,⟨⟨Z477,Z3680,Z477,Z477⟩,(R u96 Z1216 96),Z2028,Z2859⟩,⟨⟨Z657,Z3835,Z657,Z657⟩,(R Z1392 u92 92),Z2276,Z3052⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3380,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z933 u81 81),Z4058,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1724,Z2541⟩,⟨⟨(R Z323 u5 5),Z3559,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1083 21),(R u37 Z1906 37),Z2683⟩,⟨⟨(R u76 Z500 76),Z3724,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u57 Z1242 57),Z2060,Z2902⟩,⟨⟨Z693,Z3873,Z693,Z693⟩,(R u85 Z1475 85),Z2332,(R (R Z3155 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3441,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z969,Z4121,Z969,Z969⟩,(R Z1760 u97 97),Z2591⟩,⟨⟨Z373,Z3602,Z373,Z373⟩,(R u21 Z1130 21),(R u101 Z1939 101),Z2767⟩,⟨⟨(R u76 Z539 76),Z3763,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1294,(R (R Z2140 u44 44) u58 58),(R u121 Z2930 121)⟩,⟨⟨Z731,Z3911,Z731,Z731⟩,(R Z1521 u32 32),Z2362,Z3188⟩⟩,⟨⟨⟨Z157,Z3491,Z157,Z157⟩,⟨Z1005,Z4146,Z1005,Z1005⟩,Z1799,Z2643⟩,⟨⟨(R u1 Z417 1),Z3642,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1168 85),(R u101 Z1988 101),(R Z2802 u117 117)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z3792,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,(R Z1340 u92 92),(R u108 Z2202 108),(R u121 Z2973 121)⟩,⟨⟨Z779,Z3959,Z779,Z779⟩,Z1543,Z2386,(R u96 Z3303 96)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3337,Z35,Z35⟩,⟨Z920,Z4038,Z920,Z920⟩,(R u96 Z1634 96),(R Z2457 u44 44)⟩,⟨⟨(R Z270 u5 5),Z3534,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u108 Z1859 108),Z2664⟩,⟨⟨(R Z481 u12 12),Z3694,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1220,Z2032,Z2872⟩,⟨⟨(R Z670 u69 69),Z3859,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1403,(R u37 Z2287 37),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3388,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z942,Z4103,Z942,Z942⟩,Z1728,Z2554⟩,⟨⟨Z334,Z3566,Z334,Z334⟩,(R u85 Z1103 85),(R u37 Z1911 37),Z2688⟩,⟨⟨Z504,Z3746,Z504,Z504⟩,(R u57 Z1254 57),(R u57 Z2074 57),Z2907⟩,⟨⟨Z697,Z3878,Z697,Z697⟩,(R u85 Z1488 85),Z2339,Z3166⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3447,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z979,Z4129,Z979,Z979⟩,Z1770,Z2606⟩,⟨⟨Z377,Z3609,Z377,Z377⟩,(R u21 Z1140 21),(R u37 Z1959 37),Z2773⟩,⟨⟨(R u76 Z544 76),Z3773,(R u76 Z544 76),(R u76 Z544 76)⟩,(R Z1311 u58 58),Z2161,(R u121 Z2934 121)⟩,⟨⟨Z741,Z3940,Z741,Z741⟩,(R u96 Z1527 96),Z2371,Z3206⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3500,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1013,(R (R Z4153 u63 63) u127 127),Z1013,Z1013⟩,Z1811,Z2647⟩,⟨⟨(R u65 Z434 65),Z3649,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1180,(R u101 Z1998 101),Z2812⟩,⟨⟨Z619,Z3816,Z619,Z619⟩,Z1358,(R u108 (R u76 Z2253 76) 108),(R u121 Z2977 121)⟩,⟨⟨(R (R Z798 u12 12) u32 32),Z3969,(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,Z1551,Z2395,(R u96 Z3308 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3351,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z924,Z4043,Z924,Z924⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u108 Z2473 108)⟩,⟨⟨Z288,Z3545,Z288,Z288⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1875 37),Z2674⟩,⟨⟨(R u76 Z489 76),Z3710,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1224,Z2043,Z2881⟩,⟨⟨Z678,Z3863,Z678,Z678⟩,(R u21 Z1452 21),(R u101 Z2304 101),(R Z3100 u92 92)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3412,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z946,Z4107,Z946,Z946⟩,(R Z1735 u33 33),(R Z2565 u58 58)⟩,⟨⟨Z346,Z3572,Z346,Z346⟩,(R u85 Z1107 85),(R u37 Z1915 37),Z2693⟩,⟨⟨Z525,Z3755,Z525,Z525⟩,(R u121 Z1271 121),(R u121 Z2100 121),Z2911⟩,⟨⟨(R Z720 u80 80),Z3896,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1500,Z2343,Z3174⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3469,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z985 u81 81),Z4134,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1774,(R Z2616 u59 59)⟩,⟨⟨Z402,Z3613,Z402,Z402⟩,(R u21 Z1144 21),(R u37 Z1970 37),Z2790⟩,⟨⟨(R u76 Z548 76),Z3778,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1319,Z2185,(R u121 Z2938 121)⟩,⟨⟨Z748,Z3949,Z748,Z748⟩,Z1533,Z2375,Z3210⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3506,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1018,Z4165,Z1018,Z1018⟩,Z1819,Z2652⟩,⟨⟨(R u65 Z449 65),Z3656,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1192,Z2011,(R (R Z2830 u53 53) u63 63)⟩,⟨⟨(R Z640 u5 5),Z3823,(R Z640 u5 5),(R Z640 u5 5)⟩,(R Z1366 u59 59),(R u108 (R u76 Z2262 76) 108),(R u121 Z2981 121)⟩,⟨⟨Z883,Z3977,Z883,Z883⟩,(R (R Z1575 u32 32) u63 63),Z2421,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,Z4022,Z899,Z899⟩,(R u96 Z1582 96),Z2438⟩,⟨⟨(R u76 Z184 76),Z3515,(R u76 Z184 76),(R u76 Z184 76)⟩,(R Z1037 u92 92),Z1831,Z2657⟩,⟨⟨Z466,Z3666,Z466,Z466⟩,(R u96 Z1213 96),Z2022,Z2851⟩,⟨⟨Z647,Z3829,Z647,Z647⟩,(R Z1389 u92 92),(R u108 (R u76 Z2268 76) 108),(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z61,Z3375,Z61,Z61⟩,⟨Z929,Z4054,Z929,Z929⟩,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z300,Z3551,Z300,Z300⟩,(R u21 Z1080 21),(R u101 Z1895 101),Z2679⟩,⟨⟨(R u76 Z497 76),Z3718,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1231,Z2054,Z2893⟩,⟨⟨Z687,Z3870,Z687,Z687⟩,(R u21 Z1464 21),Z2325,(R (R Z3129 u53 53) u63 63)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3424,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z962 u17 17),Z4115,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1755,Z2588⟩,⟨⟨Z359,Z3598,Z359,Z359⟩,(R u85 Z1112 85),(R u101 Z1936 101),Z2764⟩,⟨⟨Z532,Z3760,Z532,Z532⟩,Z1288,Z2122,(R u57 Z2927 57)⟩,⟨⟨Z728,Z3908,Z728,Z728⟩,Z1518,Z2348,(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z148,Z3475,Z148,Z148⟩,⟨Z995,Z4141,Z995,Z995⟩,(R Z1791 u33 33),Z2639⟩,⟨⟨(R u1 Z408 1),Z3637,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1159 85),(R u101 Z1985 101),Z2796⟩,⟨⟨Z558,Z3786,Z558,Z558⟩,(R Z1337 u92 92),(R (R Z2195 u44 44) u59 59),(R u121 Z2943 121)⟩,⟨⟨(R Z773 u80 80),Z3954,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u96 Z1540 96),Z2381,Z3281⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z904 u17 17),Z4031,(R Z904 u17 17),(R Z904 u17 17)⟩,Z1591,Z2445⟩,⟨⟨Z261,Z3522,Z261,Z261⟩,(R u21 Z1044 21),(R Z1844 u44 44),Z2661⟩,⟨⟨Z478,Z3689,Z478,Z478⟩,(R u96 Z1217 96),Z2029,Z2860⟩,⟨⟨(R Z666 u69 69),Z3841,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1393,(R u37 Z2278 37),(R (R (R Z3073 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3382,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z934 u81 81),Z4061,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1725,Z2547⟩,⟨⟨(R Z326 u5 5),Z3560,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1084 21),(R u37 Z1907 37),Z2684⟩,⟨⟨(R u76 Z501 76),Z3733,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u57 Z1245 57),Z2064,Z2903⟩,⟨⟨Z694,Z3874,Z694,Z694⟩,(R u85 Z1482 85),Z2333,Z3158⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3443,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z970,Z4122,Z970,Z970⟩,(R Z1761 u97 97),Z2592⟩,⟨⟨Z374,Z3603,Z374,Z374⟩,(R u21 Z1131 21),(R u101 Z1940 101),Z2768⟩,⟨⟨(R u76 Z541 76),Z3765,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1296,(R (R Z2141 u44 44) u58 58),(R u121 Z2931 121)⟩,⟨⟨Z734,Z3914,Z734,Z734⟩,(R Z1522 u32 32),Z2365,Z3198⟩⟩,⟨⟨⟨Z160,Z3493,Z160,Z160⟩,⟨Z1010,(R (R Z4147 u63 63) u127 127),Z1010,Z1010⟩,Z1801,Z2644⟩,⟨⟨(R u1 Z420 1),Z3644,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1169 85),(R u101 Z1995 101),(R Z2803 u117 117)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z3810,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,Z1341,(R u108 Z2205 108),(R u121 Z2974 121)⟩,⟨⟨Z781,(R (R Z3960 u63 63) u127 127),Z781,Z781⟩,Z1544,Z2387,(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3338,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z921,Z4039,Z921,Z921⟩,(R u96 Z1636 96),(R Z2458 u44 44)⟩,⟨⟨(R Z272 u5 5),Z3539,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1060 85),(R u108 Z1864 108),Z2665⟩,⟨⟨(R Z483 u12 12),Z3696,(R Z483 u12 12),(R Z483 u12 12)⟩,Z1221,Z2033,Z2874⟩,⟨⟨Z671,Z3860,Z671,Z671⟩,Z1409,(R u37 Z2290 37),(R (R Z3078 u44 44) u58 58)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3390,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,Z4104,Z943,Z943⟩,Z1729,Z2560⟩,⟨⟨Z335,Z3568,Z335,Z335⟩,(R u85 Z1104 85),(R u37 Z1912 37),Z2689⟩,⟨⟨Z505,Z3749,Z505,Z505⟩,(R Z1256 u17 17),(R u57 Z2076 57),Z2908⟩,⟨⟨Z715,Z3879,Z715,Z715⟩,(R u85 Z1490 85),Z2340,Z3167⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3449,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z980,Z4131,Z980,Z980⟩,Z1771,Z2610⟩,⟨⟨Z379,Z3610,Z379,Z379⟩,(R u21 Z1141 21),(R u37 Z1960 37),(R Z2776 u53 53)⟩,⟨⟨(R u76 Z545 76),Z3774,(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1312 u58 58),Z2168,(R u121 Z2935 121)⟩,⟨⟨Z742,Z3943,Z742,Z742⟩,(R u96 Z1529 96),Z2372,Z3207⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3501,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1014,Z4162,Z1014,Z1014⟩,(R Z1813 u97 97),Z2649⟩,⟨⟨(R u65 Z441 65),Z3651,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1182,(R u101 Z1999 101),Z2813⟩,⟨⟨Z621,Z3817,Z621,Z621⟩,(R Z1363 u59 59),(R u108 (R u76 Z2256 76) 108),(R u121 Z2978 121)⟩,⟨⟨(R (R Z800 u12 12) u32 32),Z3972,(R (R Z800 u12 12) u32 32),(R (R Z800 u12 12) u32 32)⟩,Z1553,Z2400,(R u96 Z3309 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3352,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z925,Z4046,Z925,Z925⟩,(R u96 (R Z1654 u92 92) 96),(R u108 Z2478 108)⟩,⟨⟨Z290,Z3546,Z290,Z290⟩,Z1076,(R u37 Z1879 37),Z2675⟩,⟨⟨Z491,Z3712,Z491,Z491⟩,(R u96 Z1225 96),Z2045,Z2882⟩,⟨⟨Z681,Z3864,Z681,Z681⟩,(R u21 Z1455 21),(R u101 Z2310 101),Z3105⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3415,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z954,Z4110,Z954,Z954⟩,(R Z1737 u33 33),(R Z2567 u58 58)⟩,⟨⟨(R Z348 u69 69),Z3578,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1108 85),(R u101 Z1932 101),Z2694⟩,⟨⟨Z528,Z3756,Z528,Z528⟩,(R u121 Z1274 121),(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨⟨(R Z721 u80 80),Z3897,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1506,Z2344,Z3178⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3470,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z988 u81 81),Z4137,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1775,(R Z2618 u59 59)⟩,⟨⟨(R Z403 u80 80),Z3620,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1154,(R u37 Z1971 37),Z2791⟩,⟨⟨Z550,Z3780,Z550,Z550⟩,Z1322,Z2188,(R u121 Z2939 121)⟩,⟨⟨Z762,Z3950,Z762,Z762⟩,Z1536,Z2376,Z3264⟩⟩,⟨⟨⟨Z177,Z3508,Z177,Z177⟩,⟨Z1021,(R (R Z4166 u63 63) u127 127),Z1021,Z1021⟩,Z1821,Z2653⟩,⟨⟨(R u65 Z450 65),Z3658,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1194,Z2016,(R (R Z2832 u53 53) u63 63)⟩,⟨⟨(R Z642 u5 5),Z3824,(R Z642 u5 5),(R Z642 u5 5)⟩,(R Z1367 u59 59),(R u108 Z2263 108),(R u121 Z2982 121)⟩,⟨⟨Z894,Z3978,Z894,Z894⟩,(R (R Z1576 u32 32) u63 63),Z2426,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z900,Z4026,Z900,Z900⟩,(R u96 Z1584 96),Z2439⟩,⟨⟨(R u76 Z185 76),Z3517,(R u76 Z185 76),(R u76 Z185 76)⟩,(R Z1039 u92 92),(R Z1839 u44 44),Z2658⟩,⟨⟨Z469,Z3668,Z469,Z469⟩,Z1214,Z2023,(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z648,Z3830,Z648,Z648⟩,(R Z1390 u92 92),(R u108 (R u76 Z2269 76) 108),(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3376,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z930 u81 81),Z4056,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1712,(R u121 Z2516 121)⟩,⟨⟨Z308,Z3553,Z308,Z308⟩,(R u21 Z1081 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2680⟩,⟨⟨(R u76 Z498 76),Z3721,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1235,Z2056,Z2894⟩,⟨⟨Z688,Z3871,Z688,Z688⟩,(R u21 Z1467 21),Z2329,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3427,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z967,Z4116,Z967,Z967⟩,Z1757,Z2589⟩,⟨⟨Z363,Z3599,Z363,Z363⟩,Z1128,(R u101 Z1937 101),Z2765⟩,⟨⟨(R Z533 u12 12),Z3761,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1290,Z2135,(R u57 Z2928 57)⟩,⟨⟨Z729,Z3909,Z729,Z729⟩,Z1519,Z2353,(R Z3184 u58 58)⟩⟩,⟨⟨⟨Z151,Z3488,Z151,Z151⟩,⟨Z1000,Z4144,Z1000,Z1000⟩,Z1797,Z2641⟩,⟨⟨(R u1 Z411 1),Z3639,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1166 85),(R u101 Z1986 101),Z2797⟩,⟨⟨Z564,Z3789,Z564,Z564⟩,(R Z1338 u92 92),(R u108 Z2197 108),(R u121 Z2944 121)⟩,⟨⟨(R Z774 u80 80),Z3957,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u96 Z1541 96),Z2382,(R (R Z3288 u32 32) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3333,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z906 u17 17),(R (R Z4033 u63 63) u127 127),(R Z906 u17 17),(R Z906 u17 17)⟩,Z1596,Z2451⟩,⟨⟨Z262,Z3524,Z262,Z262⟩,(R u21 Z1046 21),(R u108 Z1853 108),Z2662⟩,⟨⟨Z479,Z3690,Z479,Z479⟩,Z1218,Z2030,Z2862⟩,⟨⟨(R Z668 u69 69),Z3854,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1396,(R u37 Z2284 37),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3384,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,Z4063,Z936,Z936⟩,Z1726,Z2548⟩,⟨⟨Z331,Z3563,Z331,Z331⟩,(R u21 Z1085 21),(R u37 Z1908 37),Z2685⟩,⟨⟨Z502,Z3742,Z502,Z502⟩,(R u57 Z1248 57),(R u57 Z2067 57),Z2905⟩,⟨⟨Z695,Z3875,Z695,Z695⟩,(R u85 Z1484 85),Z2335,Z3160⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3445,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z971,(R (R Z4123 u63 63) u127 127),Z971,Z971⟩,(R Z1763 u97 97),Z2593⟩,⟨⟨Z375,Z3604,Z375,Z375⟩,(R u21 Z1132 21),(R u101 Z1941 101),Z2770⟩,⟨⟨(R u76 Z542 76),Z3767,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1305,(R Z2142 u58 58),(R u121 Z2932 121)⟩,⟨⟨Z735,Z3916,Z735,Z735⟩,(R Z1524 u32 32),Z2368,Z3204⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3495,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1011,Z4150,Z1011,Z1011⟩,Z1808,Z2645⟩,⟨⟨(R u1 Z423 1),Z3645,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u85 Z1170 85),(R u101 Z1996 101),(R Z2804 u117 117)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z3813,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1353,Z2222,(R u121 Z2975 121)⟩,⟨⟨Z786,Z3964,Z786,Z786⟩,Z1545,Z2389,(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3339,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,Z4041,Z922,Z922⟩,(R u96 Z1641 96),(R Z2460 u44 44)⟩,⟨⟨Z284,Z3540,Z284,Z284⟩,(R u85 Z1062 85),Z1867,Z2666⟩,⟨⟨(R u76 Z486 76),Z3707,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u96 Z1222 96),Z2034,Z2875⟩,⟨⟨Z674,Z3861,Z674,Z674⟩,Z1447,(R u37 Z2296 37),(R u108 Z3090 108)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3399,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z944,Z4105,Z944,Z944⟩,Z1732,(R Z2562 u58 58)⟩,⟨⟨Z343,Z3569,Z343,Z343⟩,(R u85 Z1105 85),(R u37 Z1913 37),Z2691⟩,⟨⟨Z512,Z3752,Z512,Z512⟩,(R u121 Z1265 121),(R u57 Z2080 57),Z2909⟩,⟨⟨(R Z718 u80 80),Z3881,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u85 Z1493 85),Z2341,Z3168⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3458,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z982,(R (R Z4132 u63 63) u127 127),Z982,Z982⟩,Z1772,Z2613⟩,⟨⟨(R Z400 u80 80),Z3611,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u21 Z1142 21),(R u37 Z1961 37),(R Z2777 u53 53)⟩,⟨⟨(R u76 Z546 76),Z3775,(R u76 Z546 76),(R u76 Z546 76)⟩,(R Z1313 u58 58),Z2170,(R u121 Z2936 121)⟩,⟨⟨Z743,Z3944,Z743,Z743⟩,(R u96 Z1530 96),Z2373,Z3208⟩⟩,⟨⟨⟨Z173,Z3503,Z173,Z173⟩,⟨Z1015,Z4163,Z1015,Z1015⟩,(R Z1814 u97 97),Z2650⟩,⟨⟨(R u65 Z443 65),Z3653,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1188,(R u101 Z2000 101),Z2816⟩,⟨⟨Z622,Z3820,Z622,Z622⟩,(R Z1364 u59 59),(R u108 (R u76 Z2258 76) 108),(R u121 Z2979 121)⟩,⟨⟨(R (R Z802 u12 12) u32 32),Z3973,(R (R Z802 u12 12) u32 32),(R (R Z802 u12 12) u32 32)⟩,Z1565,(R Z2406 u63 63),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3353,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,Z4048,Z926,Z926⟩,(R u96 (R (R Z1655 u80 80) u92 92) 96),(R Z2485 u80 80)⟩,⟨⟨Z293,Z3547,Z293,Z293⟩,(R u21 Z1077 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2676⟩,⟨⟨Z492,Z3713,Z492,Z492⟩,(R u96 Z1226 96),Z2047,Z2884⟩,⟨⟨Z683,Z3865,Z683,Z683⟩,(R u21 Z1456 21),(R u101 Z2311 101),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3417,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z956,Z4111,Z956,Z956⟩,Z1750,Z2574⟩,⟨⟨(R Z349 u69 69),Z3579,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1109 85),(R u101 Z1933 101),Z2698⟩,⟨⟨Z529,Z3757,Z529,Z529⟩,(R u121 Z1277 121),(R u121 Z2106 121),(R u57 Z2924 57)⟩,⟨⟨(R Z723 u80 80),Z3901,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1507,Z2345,(R Z3179 u58 58)⟩⟩,⟨⟨⟨Z139,Z3471,Z139,Z139⟩,⟨Z989,Z4138,Z989,Z989⟩,Z1782,(R Z2619 u59 59)⟩,⟨⟨(R Z404 u80 80),Z3632,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u85 Z1156 85),(R u37 Z1972 37),Z2792⟩,⟨⟨Z554,Z3782,Z554,Z554⟩,Z1331,(R (R Z2191 u44 44) u59 59),(R u121 Z2940 121)⟩,⟨⟨Z767,Z3951,Z767,Z767⟩,(R u96 Z1537 96),Z2377,Z3275⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3509,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1022,(R (R Z4167 u63 63) u127 127),Z1022,Z1022⟩,Z1822,Z2654⟩,⟨⟨Z455,Z3661,Z455,Z455⟩,Z1195,Z2017,Z2838⟩,⟨⟨(R Z643 u5 5),Z3825,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1381,(R u108 (R u76 Z2264 76) 108),(R u121 Z3027 121)⟩,⟨⟨Z896,Z3979,Z896,Z896⟩,(R (R Z1577 u32 32) u63 63),(R Z2429 u127 127),Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3327,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z901,Z4027,Z901,Z901⟩,(R u96 Z1585 96),Z2443⟩,⟨⟨(R u76 Z187 76),Z3519,(R u76 Z187 76),(R u76 Z187 76)⟩,(R Z1040 u92 92),(R Z1842 u44 44),Z2659⟩,⟨⟨Z476,Z3670,Z476,Z476⟩,Z1215,Z2025,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z650,Z3833,Z650,Z650⟩,(R Z1391 u92 92),(R u108 Z2270 108),(R Z3050 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z932 u81 81),Z4057,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1723,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z317,Z3557,Z317,Z317⟩,(R u21 Z1082 21),Z1905,Z2682⟩,⟨⟨(R u76 Z499 76),Z3722,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u57 Z1239 57),Z2058,Z2900⟩,⟨⟨Z689,Z3872,Z689,Z689⟩,Z1470,Z2330,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3430,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z968,Z4120,Z968,Z968⟩,Z1758,Z2590⟩,⟨⟨Z370,Z3601,Z370,Z370⟩,Z1129,(R u101 Z1938 101),Z2766⟩,⟨⟨(R Z534 u12 12),Z3762,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1293,(R (R Z2138 u44 44) u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z730,Z3910,Z730,Z730⟩,Z1520,Z2361,Z3187⟩⟩,⟨⟨⟨Z154,Z3489,Z154,Z154⟩,⟨Z1001,Z4145,Z1001,Z1001⟩,Z1798,Z2642⟩,⟨⟨(R u1 Z414 1),Z3641,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1167 85),(R u101 Z1987 101),Z2799⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z3791,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,Z1339,(R u108 Z2200 108),(R u121 Z2945 121)⟩,⟨⟨(R Z775 u80 80),Z3958,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u96 Z1542 96),Z2383,Z3301⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3335,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z908 u17 17),Z4034,(R Z908 u17 17),(R Z908 u17 17)⟩,(R Z1605 u127 127),(R Z2456 u44 44)⟩,⟨⟨Z265,Z3525,Z265,Z265⟩,(R u21 Z1050 21),(R u108 Z1858 108),Z2663⟩,⟨⟨(R Z480 u12 12),Z3691,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u96 Z1219 96),Z2031,Z2863⟩,⟨⟨(R Z669 u69 69),Z3858,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1398,(R u37 Z2285 37),(R (R (R Z3075 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3385,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z941,(R (R Z4064 u63 63) u127 127),Z941,Z941⟩,Z1727,Z2551⟩,⟨⟨Z332,Z3564,Z332,Z332⟩,Z1102,(R u37 Z1910 37),Z2686⟩,⟨⟨Z503,Z3745,Z503,Z503⟩,(R u57 Z1251 57),(R u57 Z2070 57),Z2906⟩,⟨⟨Z696,Z3876,Z696,Z696⟩,(R u85 Z1487 85),Z2336,Z3161⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3446,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z972,Z4125,Z972,Z972⟩,Z1765,Z2594⟩,⟨⟨Z376,Z3608,Z376,Z376⟩,(R u21 Z1133 21),Z1958,Z2771⟩,⟨⟨(R u76 Z543 76),Z3769,(R u76 Z543 76),(R u76 Z543 76)⟩,(R Z1310 u58 58),(R (R Z2143 u44 44) u58 58),(R u121 Z2933 121)⟩,⟨⟨Z740,(R (R Z3917 u63 63) u127 127),Z740,Z740⟩,(R Z1526 u32 32),Z2369,Z3205⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3496,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1012,Z4151,Z1012,Z1012⟩,Z1809,Z2646⟩,⟨⟨Z429,Z3647,Z429,Z429⟩,(R u85 Z1171 85),(R u101 Z1997 101),Z2806⟩,⟨⟨Z618,Z3814,Z618,Z618⟩,Z1355,(R u108 Z2252 108),(R u121 Z2976 121)⟩,⟨⟨Z792,Z3965,Z792,Z792⟩,Z1546,Z2391,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3341,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z923,Z4042,Z923,Z923⟩,(R u96 Z1647 96),(R Z2461 u44 44)⟩,⟨⟨Z287,Z3543,Z287,Z287⟩,(R u85 Z1066 85),(R u37 Z1873 37),Z2667⟩,⟨⟨(R u76 Z488 76),Z3708,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u96 Z1223 96),Z2035,Z2880⟩,⟨⟨Z677,Z3862,Z677,Z677⟩,(R u21 Z1449 21),Z2299,(R u108 Z3095 108)⟩⟩,⟨⟨⟨Z88,Z3408,Z88,Z88⟩,⟨Z945,Z4106,Z945,Z945⟩,(R Z1734 u33 33),(R Z2563 u58 58)⟩,⟨⟨Z344,Z3570,Z344,Z344⟩,(R u85 Z1106 85),(R u37 Z1914 37),Z2692⟩,⟨⟨Z524,Z3754,Z524,Z524⟩,(R u121 Z1268 121),(R u57 Z2083 57),Z2910⟩,⟨⟨(R Z719 u80 80),Z3892,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1496,Z2342,Z3172⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3467,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z983 u81 81),Z4133,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1773,(R Z2615 u59 59)⟩,⟨⟨(R Z401 u80 80),Z3612,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u21 Z1143 21),(R u37 Z1969 37),(R Z2778 u53 53)⟩,⟨⟨(R u76 Z547 76),Z3776,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1314 u58 58),Z2181,(R u121 Z2937 121)⟩,⟨⟨Z745,Z3945,Z745,Z745⟩,Z1532,Z2374,Z3209⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3505,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1016,(R (R Z4164 u63 63) u127 127),Z1016,Z1016⟩,Z1818,Z2651⟩,⟨⟨(R u65 Z447 65),Z3654,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1189,Z2009,(R (R Z2827 u53 53) u63 63)⟩,⟨⟨Z624,Z3821,Z624,Z624⟩,(R Z1365 u59 59),(R u108 (R u76 Z2259 76) 108),(R u121 Z2980 121)⟩,⟨⟨(R (R Z803 u12 12) u32 32),Z3974,(R (R Z803 u12 12) u32 32),(R (R Z803 u12 12) u32 32)⟩,Z1570,(R Z2408 u63 63),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3359,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,(R (R Z4049 u63 63) u127 127),Z927,Z927⟩,(R u96 (R Z1656 u80 80) 96),Z2488⟩,⟨⟨(R Z296 u69 69),Z3548,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1078 21),(R u101 Z1889 101),Z2677⟩,⟨⟨Z495,Z3715,Z495,Z495⟩,Z1227,Z2051,Z2885⟩,⟨⟨Z684,Z3866,Z684,Z684⟩,(R u21 Z1461 21),(R u101 Z2317 101),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3418,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z957 u17 17),Z4112,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1752,Z2580⟩,⟨⟨(R Z352 u69 69),Z3589,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1110 85),(R u101 Z1934 101),Z2699⟩,⟨⟨Z530,Z3758,Z530,Z530⟩,(R u121 Z1280 121),(R Z2112 u97 97),(R u57 Z2925 57)⟩,⟨⟨Z724,Z3902,Z724,Z724⟩,Z1510,Z2346,(R Z3180 u58 58)⟩⟩,⟨⟨⟨Z141,Z3472,Z141,Z141⟩,⟨Z990,Z4139,Z990,Z990⟩,Z1785,Z2630⟩,⟨⟨(R Z405 u80 80),Z3633,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u85 Z1157 85),(R u37 Z1973 37),Z2793⟩,⟨⟨Z555,Z3783,Z555,Z555⟩,(R Z1335 u92 92),(R (R Z2193 u44 44) u59 59),(R u121 Z2941 121)⟩,⟨⟨(R Z771 u80 80),Z3952,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u96 Z1538 96),Z2378,Z3276⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3512,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1031,Z1825,Z2655⟩,⟨⟨Z459,Z3663,Z459,Z459⟩,Z1201,Z2019,Z2839⟩,⟨⟨(R Z644 u5 5),Z3827,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1384,(R u108 (R u76 Z2265 76) 108),(R u121 Z3029 121)⟩,⟨⟨Z897,(R (R Z3980 u63 63) u127 127),Z897,Z897⟩,(R (R Z1578 u32 32) u63 63),Z2435,Z3321⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
