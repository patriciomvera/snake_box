import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2566788 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125354795368476) (lf 155653) (lf 155653)) (lf 55528894341157) (lf 1728707) (lf 8523800631)) (node (node (lf 9887797121271134789636) (lf 11275165736) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906218125) (lf 14027448463) (lf 3375385)) (node (node (lf 47830836371463) (lf 125357748158536) (lf 47830836371463) (lf 47830836371463)) (lf 93091568025198314593337364) (lf 69825498701903) (lf 3424585)) (node (lf 122608365609119) (lf 139101174472877) (lf 909419) (lf 3539315))) (node (node (node (lf 2483200005) (lf 123155906297886) (lf 2483200005) (lf 2483200005)) (lf 10846928735012479320070) (lf 1035937878814244998) (lf 69827243663455)) (node (node (lf 6493974569610265067656) (lf 131953475846196) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226767) (lf 123709085573265) (lf 3178789)) (node (node (lf 13745439023113) (lf 15436873824) (lf 13745439023113) (lf 13745439023113)) (lf 93696104703966975552176150) (lf 53332690051105) (lf 3473749)) (node (lf 53330676293663) (lf 69823350956079) (lf 139104127590573) (lf 86871082516496))) (node (node (node (lf 10134560903) (lf 1597475) (lf 10134560903) (lf 10134560903)) (lf 10920724719606218145828) (lf 1695949) (lf 70926084087873)) (node (node (lf 1677893651) (lf 12885450816) (lf 1677893651) (lf 1677893651)) (lf 106114751783057) (lf 1843401) (lf 3375413)) (node (node (lf 10268876937) (lf 17047535742) (lf 10268876937) (lf 10268876937)) (lf 35737953542185) (lf 13060772240729089523746) (lf 3318163)) (node (lf 106113677910169) (lf 140200551866551) (lf 70926084202605) (lf 85772107743256))) (node (node (node (lf 40134925950981) (lf 16107044899) (lf 40134925950981) (lf 40134925950981)) (lf 1925295) (lf 15906513101) (lf 3178761)) (node (node (lf 86321931657349) (lf 15033172035) (lf 86321931657349) (lf 86321931657349)) (lf 3691405331) (lf 6510321693) (lf 3350935)) (node (lf 85837127663781805736230924) (lf 35738222026781) (lf 15504007335) (lf 3309933)) (node (lf 8265006124671624773776) (lf 96718788228421268288241712) (lf 1007735) (lf 15771828248)))) (node (node (node (node (lf 1335429) (lf 131951865233436) (lf 1335429) (lf 1335429)) (lf 99517145063557) (lf 6778593349) (lf 8523833403)) (node (node (lf 918828892453707908) (lf 139649252048936) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 62127843434569) (lf 3490073)) (node (node (lf 84023517438318590189256710) (lf 131954818023496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103915996881045) (lf 69825364451359) (lf 3162443)) (node (lf 122608365592719) (lf 139100905971869) (lf 1958123) (lf 3219847))) (node (node (node (lf 10000343173) (lf 15771877406) (lf 10000343173) (lf 10000343173)) (lf 100617059360903) (lf 44535120453641) (lf 115457138711704186634747966)) (node (node (lf 7674638256168252850312) (lf 12214362166) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 119860928987282) (lf 3375401)) (node (node (lf 18143619751945) (lf 16913268832) (lf 18143619751945) (lf 18143619751945)) (lf 105015642742935) (lf 12987084341976450695248) (lf 3408215)) (node (lf 53328528777233) (lf 69823216672815) (lf 69826572574799) (lf 100065222246416))) (node (node (node (lf 11208351879) (lf 13423108168) (lf 11208351879) (lf 11208351879)) (lf 10920724719606218129416) (lf 1695939) (lf 3227907)) (node (node (lf 29139004497941) (lf 123158187999296) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766673) (lf 1794139) (lf 3522869)) (node (node (lf 50029859676187) (lf 2064619) (lf 50029859676187) (lf 50029859676187)) (lf 11511056563710617518104) (lf 59930162520133) (lf 3473761)) (node (lf 123708011454623) (lf 140200551833759) (lf 62129722499121) (lf 92369177608216))) (node (node (node (lf 40134926082057) (lf 17046683683) (lf 40134926082057) (lf 40134926082057)) (lf 3288703013) (lf 1695823) (lf 3211535)) (node (node (lf 702645114753925252) (lf 1884227) (lf 702645114753925252) (lf 702645114753925252)) (lf 12550856883) (lf 139103053766813) (lf 3473729)) (node (lf 8117288054694580748428) (lf 33538661785629) (lf 1892581) (lf 3342703)) (node (lf 417827) (lf 96718788228420168508112928) (lf 1007667) (lf 86871887822876)))) (node (node (node (node (lf 1597575) (lf 10940039198) (lf 1597575) (lf 1597575)) (lf 125906229436549) (lf 6778560517) (lf 16980598971)) (node (node (lf 96217938927759) (lf 13087703092) (lf 96217938927759) (lf 96217938927759)) (lf 7449468943) (lf 62127843418185) (lf 3293467)) (node (node (lf 100615582834823) (lf 15301640278) (lf 100615582834823) (lf 100615582834823)) (lf 846776247694688404) (lf 123710025195679) (lf 3293515)) (node (lf 1318945) (lf 1564735) (lf 62129722662989) (lf 3383707))) (node (node (node (lf 1105927) (lf 11274616867) (lf 1105927) (lf 1105927)) (lf 8486322024707362447522) (lf 1477224663142154248) (lf 115457101795695841518534718)) (node (node (lf 1812111379) (lf 123157516910646) (lf 1812111379) (lf 1812111379)) (lf 35737416605737) (lf 186924762103828) (lf 3506473)) (node (node (lf 10330428900450345598996) (lf 15772450916) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 104465886920854) (lf 12987084341976450596896) (lf 3539287)) (node (lf 53330676293657) (lf 140200686117051) (lf 140203907735783) (lf 123154966773776))) (node (node (node (lf 7305658333200028598407) (lf 15033720928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 483375) (lf 1925339) (lf 3318163)) (node (node (lf 29139004465157) (lf 15772155968) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607889) (lf 12765696389844770185242) (lf 3473719)) (node (node (lf 87421711769747) (lf 139654083887216) (lf 87421711769747) (lf 87421711769747)) (lf 12819341499) (lf 13134604257418382426180) (lf 3309923)) (node (lf 106113677893777) (lf 9371806279240076607646) (lf 13577380161132323012656) (lf 10201096216))) (node (node (node (lf 84122371432583) (lf 105564391079976) (lf 84122371432583) (lf 84122371432583)) (lf 11879686309) (lf 5436465167) (lf 3391763)) (node (node (lf 47830433718291) (lf 16107044931) (lf 47830433718291) (lf 47830433718291)) (lf 33538661834789) (lf 139103053652125) (lf 3178821)) (node (lf 1302559) (lf 139101174472891) (lf 1974501) (lf 3457393)) (node (lf 1466531) (lf 106115624304800) (lf 2056371) (lf 98966515908636)))) (node (node (node (node (lf 1089541) (lf 105563719991326) (lf 1089541) (lf 1089541)) (lf 30239724216359) (lf 47833655336967) (lf 139104999932092)) (node (node (lf 26939175854089) (lf 125356405981236) (lf 26939175854089) (lf 26939175854089)) (lf 16040468655) (lf 62127843385361) (lf 3440927)) (node (node (lf 819742003801809042) (lf 16107044950) (lf 819742003801809042) (lf 819742003801809042)) (lf 34638307581975) (lf 140202699514015) (lf 3342673)) (node (lf 18144022437905) (lf 35738356211759) (lf 139104396091621) (lf 3506559))) (node (node (node (lf 1543626759) (lf 12214255651) (lf 1543626759) (lf 1543626759)) (lf 22542605918217) (lf 647245) (lf 140203706269886)) (node (node (lf 10403094675) (lf 15772074038) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 1540295950055694406) (lf 3260715)) (node (node (lf 84122774184073) (lf 1884267) (lf 84122774184073) (lf 84122774184073)) (lf 31339772813337) (lf 15101305041) (lf 3277149)) (node (lf 88521357631633) (lf 106115691307167) (lf 140203773452463) (lf 15771762704))) (node (node (node (lf 40134925950983) (lf 1884323) (lf 40134925950983) (lf 40134925950983)) (lf 1532077) (lf 6241787981) (lf 3449251)) (node (node (lf 83417800140907063963435012) (lf 13422362691) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691421747) (lf 1810525) (lf 3391803)) (node (lf 1286173) (lf 16845889723) (lf 15906676963) (lf 3457381)) (node (lf 123708011454617) (lf 70922862583865) (lf 16175177905) (lf 123155503644696))) (node (node (node (lf 92919001391241) (lf 11274993704) (lf 92919001391241) (lf 92919001391241)) (lf 11611185293) (lf 7449862223) (lf 3162391)) (node (node (lf 47832447000599) (lf 17046683715) (lf 47832447000599) (lf 47832447000599)) (lf 31339638464533) (lf 69825498701915) (lf 3227975)) (node (lf 86441664369572614550765582) (lf 106115557138605) (lf 1974441) (lf 3359091)) (node (lf 55528357437477) (lf 565315) (lf 958565) (lf 13087506460))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436316700) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 1859779) (lf 7986667575)) (node (node (lf 86321394720901) (lf 15771959336) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 16040845519) (lf 3408153)) (node (node (lf 47832447049751) (lf 15436677192) (lf 47832447049751) (lf 47832447049751)) (lf 93091568007182266614972436) (lf 69825498701855) (lf 3457353)) (node (lf 122606218076311) (lf 139101174472861) (lf 876643) (lf 3252619))) (node (node (node (lf 4630683653) (lf 125354929586206) (lf 4630683653) (lf 4630683653)) (lf 100617059377319) (lf 1646665) (lf 69827243532351)) (node (node (lf 7674566190327676371080) (lf 16912908340) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040583343) (lf 123709085556881) (lf 3309861)) (node (node (lf 31337759301653) (lf 15033262176) (lf 31337759301653) (lf 31337759301653)) (lf 93696104730989123407757334) (lf 53332689952801) (lf 3490133)) (node (lf 18143888220177) (lf 69823350956063) (lf 139104127393965) (lf 9663963152))) (node (node (node (lf 11208302727) (lf 1335363) (lf 11208302727) (lf 11208302727)) (lf 10920688686960707141640) (lf 1679555) (lf 3162371)) (node (node (lf 29139004465171) (lf 13087801408) (lf 29139004465171) (lf 29139004465171)) (lf 132504104607919) (lf 1843353) (lf 3391797)) (node (node (lf 720660063086346376) (lf 16107044971) (lf 720660063086346376) (lf 720660063086346376)) (lf 35737953542169) (lf 15504023779) (lf 3375457)) (node (lf 123705863954585) (lf 140200551866527) (lf 62129856946257) (lf 86871619387416))) (node (node (node (lf 22541666230281) (lf 16107462768) (lf 22541666230281) (lf 22541666230281)) (lf 1532067) (lf 14027432077) (lf 3293449)) (node (node (lf 99516339658901) (lf 15033983072) (lf 99516339658901) (lf 99516339658901)) (lf 12282405043) (lf 6241755165) (lf 3375425)) (node (lf 121506840682645) (lf 35738221977645) (lf 16040911015) (lf 3211631)) (node (lf 1335331) (lf 96718788228421268288241696) (lf 974947) (lf 131951596797976)))) (node (node (node (node (lf 1597573) (lf 16912711708) (lf 1597573) (lf 1597573)) (lf 125906229469349) (lf 4899512325) (lf 13946306040904549089338)) (node (node (lf 1171471) (lf 100067638165556) (lf 1171471) (lf 1171471)) (lf 4228243495) (lf 62128917192783) (lf 3522841)) (node (node (lf 100615582834835) (lf 16913072200) (lf 100615582834835) (lf 100615582834835)) (lf 103366241173668) (lf 69825364418639) (lf 3195211)) (node (lf 7010483411371519295630) (lf 139100905906333) (lf 1925347) (lf 3309947))) (node (node (node (lf 11074084997) (lf 131951999451166) (lf 11074084997) (lf 11074084997)) (lf 127005875364007) (lf 1477224663142154308) (lf 115457138711704186634616894)) (node (node (lf 7674638256168252833928) (lf 13087719478) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622121) (lf 6241689621) (lf 3408169)) (node (node (lf 31337759285257) (lf 139653010145376) (lf 31337759285257) (lf 31337759285257)) (lf 104465887019174) (lf 12986944728738600452128) (lf 3424599)) (node (lf 53330676293661) (lf 69823216672799) (lf 69826572574767) (lf 105562780467216))) (node (node (node (lf 11208417415) (lf 704547) (lf 11208417415) (lf 11208417415)) (lf 11879653543) (lf 1794255) (lf 3252619)) (node (node (lf 1946361877) (lf 125357211287616) (lf 1946361877) (lf 1946361877)) (lf 132504104607917) (lf 6376104027) (lf 3359031)) (node (node (lf 10404224882845128286226) (lf 17046683755) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228358203) (lf 59930162520101) (lf 3490145)) (node (lf 88521223381137) (lf 140200551768223) (lf 13577380161132323242064) (lf 98966247473176))) (node (node (node (lf 79790579942186610048679940) (lf 17046986878) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315267629) (lf 5436465223) (lf 3326223)) (node (node (lf 810731505810817156) (lf 1884355) (lf 810731505810817156) (lf 810731505810817156)) (lf 12282388627) (lf 139103322218701) (lf 3506497)) (node (lf 8117414157133615939732) (lf 11658630518499585654812) (lf 1974503) (lf 3375473)) (node (lf 811043) (lf 106115691421873) (lf 811059) (lf 10469269532)))) (node (node (node (node (lf 1335443) (lf 92369580261406) (lf 1335443) (lf 1335443)) (lf 8412490009117514285188) (lf 97926681079912863791333380) (lf 17114816699)) (node (node (lf 113810124972175) (lf 109963242962996) (lf 113810124972175) (lf 113810124972175)) (lf 91277957943850287122137102) (lf 62128917192781) (lf 3326235)) (node (node (lf 100615985488019) (lf 1884246) (lf 100615985488019) (lf 100615985488019)) (lf 103366241058964) (lf 123710025097375) (lf 3342667)) (node (lf 18144022470681) (lf 35738356244535) (lf 62129722662957) (lf 3408255))) (node (node (node (lf 1543577607) (lf 11275624488) (lf 1543577607) (lf 1543577607)) (lf 8486285992611741450374) (lf 1477224663142137864) (lf 140204511707358)) (node (node (lf 1812127763) (lf 125356540198966) (lf 1812127763) (lf 1812127763)) (lf 62125695672361) (lf 186924761907220) (lf 3522857)) (node (node (lf 10330428896601853558792) (lf 131956697071716) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 855784546461073558) (lf 12987084341976316379168) (lf 3359067)) (node (lf 53330676293649) (lf 106115691372719) (lf 140203907735759) (lf 125353990062096))) (node (node (node (lf 1122313) (lf 15301640227) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 3326211)) (node (node (lf 1946329093) (lf 131954281152576) (lf 1946329093) (lf 1946329093)) (lf 8855301943827497320616) (lf 14967087323) (lf 3506487)) (node (node (lf 102815008792731) (lf 17047715966) (lf 102815008792731) (lf 102815008792731)) (lf 12685107379) (lf 13134604257418382426148) (lf 3342691)) (node (lf 123705863938193) (lf 1581121) (lf 13577380161132188794928) (lf 13087473688))) (node (node (node (lf 92919001325703) (lf 11274838056) (lf 92919001325703) (lf 92919001325703)) (lf 12685025453) (lf 6375989319) (lf 3490067)) (node (node (lf 47830836387863) (lf 16107724912) (lf 47830836387863) (lf 47830836387863)) (lf 33538661834773) (lf 1008927827197264028) (lf 3227973)) (node (lf 52231030448159) (lf 103916399665309) (lf 1876169) (lf 3482023)) (node (lf 1859747) (lf 869299194305052832) (lf 1859763) (lf 100066027552796)))) (node (node (node (node (lf 1409359877) (lf 13087522846) (lf 1409359877) (lf 1409359877)) (lf 30239321546759) (lf 12027628456416746422278) (lf 1139548160517701820)) (node (node (lf 44531361898505) (lf 15436513332) (lf 44531361898505) (lf 44531361898505)) (lf 12819226791) (lf 62128917192721) (lf 3490079)) (node (node (lf 819742003734659206) (lf 2064470) (lf 819742003734659206) (lf 819742003734659206)) (lf 93694038668630720082395158) (lf 1144037465621479630) (lf 3375445)) (node (lf 35736342749209) (lf 35738356211743) (lf 139104396091597) (lf 3539327))) (node (node (node (lf 2617434119) (lf 12215148598) (lf 2617434119) (lf 2617434119)) (lf 31338833158153) (lf 745549) (lf 70927023743073)) (node (node (lf 14161191059) (lf 131953610063926) (lf 14161191059) (lf 14161191059)) (lf 62125695639569) (lf 1540282755446259734) (lf 3309867)) (node (node (lf 10268893333) (lf 1925350) (lf 10268893333) (lf 10268893333)) (lf 35737953558569) (lf 15101304993) (lf 3293533)) (node (lf 106113677910173) (lf 140200686117039) (lf 8855513644349823500462) (lf 131951059927056))) (node (node (node (lf 40133315338245) (lf 1925155) (lf 40133315338245) (lf 40133315338245)) (lf 1925293) (lf 6241755205) (lf 3514795)) (node (node (lf 86321931657363) (lf 13423370312) (lf 86321931657363) (lf 86321931657363)) (lf 3959857203) (lf 6510321755) (lf 3178813)) (node (lf 51129237069845) (lf 9224227824150620029082) (lf 15369789605) (lf 3506533)) (node (lf 123708011454609) (lf 35738356162593) (lf 974965) (lf 125354526933016))) (node (node (node (lf 7379454313395251101828) (lf 123156577386536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906218149) (lf 7449731087) (lf 3211543)) (node (node (lf 30238650327059) (lf 17047249022) (lf 30238650327059) (lf 30238650327059)) (lf 33538661720085) (lf 53332690001999) (lf 3342663)) (node (lf 122606352326811) (lf 106115557138589) (lf 1646761) (lf 3391859)) (node (lf 29139809902597) (lf 581699) (lf 7852564533) (lf 109961632350236))))) (node (node (node (node (node (lf 1106053) (lf 10469859356) (lf 1106053) (lf 1106053)) (lf 88255274378863047984037892) (lf 1613893) (lf 2056315)) (node (node (lf 95118293082253) (lf 131952670539816) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 1712209) (lf 3424537)) (node (node (lf 47832446984199) (lf 13422649416) (lf 47832446984199) (lf 47832446984199)) (lf 93091568025196665124454420) (lf 69825364451415) (lf 3490121)) (node (lf 122606218076303) (lf 103915996946589) (lf 1007723) (lf 3449251))) (node (node (node (lf 4630814725) (lf 15436333086) (lf 4630814725) (lf 4630814725)) (lf 100616656707719) (lf 44535120453701) (lf 69826438225983)) (node (node (lf 7674638247921714299016) (lf 139650057355316) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452239) (lf 123709085524113) (lf 3211559)) (node (node (lf 18143619768329) (lf 15772418144) (lf 18143619768329) (lf 18143619768329)) (lf 93696104730988573316399126) (lf 53332555735073) (lf 3539285)) (node (lf 35736342732825) (lf 69823216705591) (lf 8855504637150434525356) (lf 92368640737296))) (node (node (node (lf 13355786375) (lf 1597603) (lf 13355786375) (lf 13355786375)) (lf 10920724715757726105608) (lf 1794253) (lf 3187075)) (node (node (lf 1946329107) (lf 109964048269376) (lf 1946329107) (lf 1946329107)) (lf 132503030849681) (lf 1646745) (lf 3473717)) (node (node (lf 1269787) (lf 16108052592) (lf 1269787) (lf 1269787)) (lf 31339638497305) (lf 8634112179769926238370) (lf 3408225)) (node (lf 106113677910161) (lf 105015642808479) (lf 62129856946225) (lf 10200834072))) (node (node (node (lf 40133852274697) (lf 2064419) (lf 40133852274697) (lf 40133852274697)) (lf 1053944579064430754) (lf 15906611405) (lf 3326217)) (node (node (lf 99516071190661) (lf 15301640259) (lf 99516071190661) (lf 99516071190661)) (lf 12550840499) (lf 12839366271999406604316) (lf 3408193)) (node (lf 103914386137229) (lf 35738221977629) (lf 15503777959) (lf 3285391)) (node (lf 303139) (lf 96718788228421268288176160) (lf 974899) (lf 16912678936)))) (node (node (node (node (lf 1204359) (lf 139648446742556) (lf 1204359) (lf 1204359)) (lf 99517413499013) (lf 55530236715013) (lf 17114833147)) (node (node (lf 9961593105863934074886) (lf 105565196386356) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449468967) (lf 53331750412305) (lf 3244315)) (node (node (lf 87421443301511) (lf 139651399532616) (lf 87421443301511) (lf 87421443301511)) (lf 103366241173652) (lf 69825364418591) (lf 3244363)) (node (lf 8191075032088930599054) (lf 7084401006900703232156) (lf 2056427) (lf 3416479))) (node (node (node (lf 11074117765) (lf 16912728094) (lf 11074117765) (lf 11074117765)) (lf 127005875298439) (lf 12101424440460528091144) (lf 115457138711704186097745982)) (node (node (lf 1204243) (lf 109963377180726) (lf 1204243) (lf 1204243)) (lf 62125695688745) (lf 186924762103876) (lf 3424553)) (node (node (lf 84626873552489231146975240) (lf 15436906596) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 104465887019158) (lf 12987084341976450695200) (lf 3473751)) (node (lf 35736342700049) (lf 106115691405495) (lf 13503521126143666798638) (lf 109960827043856))) (node (node (node (lf 13355901063) (lf 1335382) (lf 13355901063) (lf 13355901063)) (lf 11879653513) (lf 1925327) (lf 3260675)) (node (node (lf 1677893637) (lf 15436611648) (lf 1677893637) (lf 1677893637)) (lf 106114751733905) (lf 6241869851) (lf 3408183)) (node (node (lf 10404369013426501156891) (lf 17047576702) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8254890043) (lf 55531981545509) (lf 3514795)) (node (lf 106113677893785) (lf 7084410014100092207262) (lf 13577380161132323242032) (lf 100065759117336))) (node (node (node (lf 79791760533807327459983364) (lf 98967321215016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094009381) (lf 6376005711) (lf 3457297)) (node (node (lf 1237015) (lf 1925187) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 123709890863261) (lf 3522881)) (node (lf 8117414155484147122316) (lf 106115557187765) (lf 1892553) (lf 3408241)) (node (lf 1351843) (lf 869299194305052832) (lf 13651140118578578866226) (lf 10940022812)))) (node (node (node (node (lf 1597587) (lf 98966650126366) (lf 1597587) (lf 1597587)) (lf 8412526037914533249156) (lf 1630279) (lf 139105000063196)) (node (node (lf 113810124955783) (lf 12080300084) (lf 113810124955783) (lf 113810124955783)) (lf 11879702695) (lf 62128917192777) (lf 3522845)) (node (node (lf 100615985488007) (lf 876630) (lf 100615985488007) (lf 100615985488007)) (lf 1499191) (lf 140202833862815) (lf 3359055)) (node (lf 35736342749213) (lf 35738356244511) (lf 13429734148749316948012) (lf 3441023))) (node (node (node (lf 2617319431) (lf 12080021539) (lf 2617319431) (lf 2617319431)) (lf 8486322024707295297670) (lf 1646791) (lf 140204511707326)) (node (node (lf 10109040946669330530323) (lf 15436529718) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 62126769446957) (lf 1531287651154952212) (lf 3195179)) (node (node (lf 10330428900450345598984) (lf 16913301604) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35737953558581) (lf 15101321437) (lf 3440987)) (node (lf 87045020344130017658339344) (lf 106115691372703) (lf 140203907735727) (lf 15436218384))) (node (node (node (lf 22541666164743) (lf 15302156388) (lf 22541666164743) (lf 22541666164743)) (lf 1433773) (lf 1679437) (lf 3350935)) (node (node (lf 3557007381) (lf 16913006656) (lf 3557007381) (lf 3557007381)) (lf 8855234388183685070992) (lf 14967070931) (lf 3522871)) (node (lf 981886983818403986) (lf 16845873339) (lf 13134604253569890156580) (lf 3375461)) (node (lf 123708011454621) (lf 35738356260913) (lf 16175194349) (lf 109961363914776))) (node (node (node (lf 84122371432581) (lf 13087604776) (lf 84122371432581) (lf 84122371432581)) (lf 15906250925) (lf 7449731143) (lf 3522835)) (node (node (lf 30238247673863) (lf 2064451) (lf 30238247673863) (lf 30238247673863)) (lf 29140480991253) (lf 1826911) (lf 3260741)) (node (lf 86441664369572614550798358) (lf 139100906021045) (lf 1876137) (lf 3506545)) (node (lf 1351717) (lf 106115624206496) (lf 1728691) (lf 105563585773596)))) (node (node (node (node (lf 2483101701) (lf 109961766567966) (lf 2483101701) (lf 2483101701)) (lf 10846892702916925472774) (lf 12027664488512300269574) (lf 139104060407996)) (node (node (lf 26939175837705) (lf 12080472116) (lf 26939175837705) (lf 26939175837705)) (lf 11745419407) (lf 101553310987325458780586000) (lf 3522847)) (node (node (lf 1253401) (lf 17046683734) (lf 1253401) (lf 1253401)) (lf 93696104730989123407855654) (lf 1008928926708908190) (lf 3391829)) (node (lf 53328528793625) (lf 69823350956087) (lf 139104396091565) (lf 83572547584016))) (node (node (node (lf 4764917767) (lf 12885426211) (lf 4764917767) (lf 4764917767)) (lf 31339370061833) (lf 745551) (lf 70927023743041)) (node (node (lf 14161207443) (lf 16912924726) (lf 14161207443) (lf 14161207443)) (lf 62126769446929) (lf 1540295950055694358) (lf 3326251)) (node (node (lf 10805780631) (lf 16108011632) (lf 10805780631) (lf 10805780631)) (lf 35737953558553) (lf 1013431976714698912) (lf 3342685)) (node (lf 123705863954589) (lf 140200686117023) (lf 9372026984762365821102) (lf 16912613392))) (node (node (node (lf 22541666164741) (lf 1335403) (lf 22541666164741) (lf 22541666164741)) (lf 1433763) (lf 7315497029) (lf 3547567)) (node (node (lf 99516071190675) (lf 704579) (lf 99516071190675) (lf 99516071190675)) (lf 3557187603) (lf 6241869853) (lf 3277117)) (node (lf 33537319477269) (lf 1548349) (lf 15906676901) (lf 3539301)) (node (lf 8264866511433774596240) (lf 35738221944865) (lf 1007733) (lf 15436283928))) (node (node (node (lf 7379454317793297612932) (lf 125355600674856) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12684992653) (lf 100949364644900102929432590) (lf 3227927)) (node (node (lf 47830836371475) (lf 13422477384) (lf 47830836371475) (lf 47830836371475)) (lf 93089501971846011145191444) (lf 69825498701911) (lf 3375433)) (node (lf 105014166282391) (lf 139101174472885) (lf 1080990369708572840) (lf 3424627)) (node (lf 55528894308389) (lf 811075) (lf 958517) (lf 10469687324))))) (node (node (node (node (node (lf 1204357) (lf 15771861020) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 5167980613) (lf 8523833435)) (node (node (lf 112710479126669) (lf 16912810024) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 53331750412361) (lf 3473689)) (node (node (lf 84022336846697872777953286) (lf 15772221512) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 93091568025198314593222676) (lf 52232909938719) (lf 3539273)) (node (lf 122608365592731) (lf 139100905971885) (lf 1941739) (lf 3187075))) (node (node (node (lf 9463472261) (lf 10604077086) (lf 9463472261) (lf 9463472261)) (lf 127005875314855) (lf 40136939708425) (lf 115457138711704186634747998)) (node (node (lf 7674638256168252850316) (lf 105565330604086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8781505959783715618958) (lf 8855446076609906966728) (lf 3309863)) (node (node (lf 31337759301641) (lf 131956428636256) (lf 31337759301641) (lf 31337759301641)) (lf 100617327796375) (lf 70925010313249) (lf 3359063)) (node (lf 53328528777241) (lf 69823216705567) (lf 1957999) (lf 98965710602256))) (node (node (node (lf 10134610055) (lf 13422362659) (lf 10134610055) (lf 10134610055)) (lf 10920724719606218145800) (lf 1925325) (lf 3195139)) (node (node (lf 3556941843) (lf 12885606464) (lf 3556941843) (lf 3556941843)) (lf 106114751766697) (lf 15034024088) (lf 3506485)) (node (node (lf 17044376608787) (lf 2064491) (lf 17044376608787) (lf 17044376608787)) (lf 35737953443865) (lf 1876069) (lf 3440993)) (node (lf 123705863954577) (lf 140200551833775) (lf 62129856716849) (lf 10939990040))) (node (node (node (lf 40134926016521) (lf 2064547) (lf 40134926016521) (lf 40134926016521)) (lf 1417261) (lf 15906480269) (lf 3178765)) (node (node (lf 99516339626117) (lf 15302418532) (lf 99516339626117) (lf 99516339626117)) (lf 12148170899) (lf 139103322218715) (lf 3440961)) (node (lf 121508719730829) (lf 35738221912093) (lf 1071983720075411622) (lf 3309935)) (node (lf 319523) (lf 96718788228421268019740704) (lf 1007715) (lf 139648178307096)))) (node (node (node (node (lf 1335431) (lf 10603487262) (lf 1335431) (lf 1335431)) (lf 125906229502117) (lf 6778626117) (lf 16980599003)) (node (node (lf 9961593105864873598982) (lf 12080144436) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7449600047) (lf 53331750395977) (lf 3277083)) (node (node (lf 100615985504407) (lf 15033172054) (lf 100615985504407) (lf 100615985504407)) (lf 99517749035156) (lf 105784551419033653416149022) (lf 3260747)) (node (lf 8191210140627843072142) (lf 9298023808194401632412) (lf 1941613) (lf 3359103))) (node (node (node (lf 11074183301) (lf 139648580960286) (lf 11074183301) (lf 11074183301)) (lf 6715398561535624495238) (lf 1477220814650114056) (lf 115457138711701987074490430)) (node (node (lf 1543675923) (lf 12214517814) (lf 1543675923) (lf 1543675923)) (lf 62126769446959) (lf 186923151294484) (lf 3457321)) (node (node (lf 10330320810210796666888) (lf 15301697636) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 100617260679318) (lf 106390194929471084095471648) (lf 3490135)) (node (lf 53328528744465) (lf 106115691405471) (lf 13503584176538449985582) (lf 9664380944))) (node (node (node (lf 13356032135) (lf 15033172003) (lf 13356032135) (lf 13356032135)) (lf 792726454291169416) (lf 1794243) (lf 3293443)) (node (node (lf 3556974613) (lf 12885778496) (lf 3556974613) (lf 3556974613)) (lf 132504104607913) (lf 6376087579) (lf 3424567)) (node (node (lf 10404369013426366930962) (lf 16913399920) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 94905178124558541550665754) (lf 59930162274341) (lf 3539297)) (node (lf 123705863938201) (lf 9371810785588751483038) (lf 13577312605488510795824) (lf 105563317338136))) (node (node (node (lf 79791760605864921497911300) (lf 100066832859176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315365933) (lf 7449747535) (lf 3358995)) (node (node (lf 30238247673875) (lf 1925315) (lf 30238247673875) (lf 30238247673875)) (lf 31339638579221) (lf 139103322218653) (lf 3547567)) (node (lf 8117414157133615890572) (lf 106115557187741) (lf 1892521) (lf 3441009)) (node (lf 1368227) (lf 106115624304816) (lf 2056419) (lf 92369446043676)))) (node (node (node (node (lf 873787397950718084) (lf 100066161770526) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 47834058006599) (lf 139105000063164)) (node (node (lf 927837191354310790) (lf 123157382692916) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819243183) (lf 53331750363153) (lf 3359007)) (node (node (lf 711652314142883974) (lf 1925206) (lf 711652314142883974) (lf 711652314142883974)) (lf 34638307680295) (lf 140202699612319) (lf 3293521)) (node (lf 53328528793629) (lf 69823350956091) (lf 13429720636300764741676) (lf 3473791))) (node (node (node (lf 4764803079) (lf 12080930868) (lf 4764803079) (lf 4764803079)) (lf 1384489) (lf 1712329) (lf 140204511576254)) (node (node (lf 10134659219) (lf 12214689846) (lf 10134659219) (lf 10134659219)) (lf 35737416572945) (lf 52232641372183) (lf 3244331)) (node (node (lf 10330428900450345582600) (lf 139653278580836) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 31339772813353) (lf 15101321377) (lf 3178845)) (node (lf 88521357631641) (lf 140200686117047) (lf 140203773452495) (lf 9664552976))) (node (node (node (lf 40133852209159) (lf 1884195) (lf 40133852209159) (lf 40133852209159)) (lf 1417379) (lf 5436448837) (lf 3416479)) (node (node (lf 3556941829) (lf 139650862661696) (lf 3556941829) (lf 3556941829)) (lf 1466419) (lf 14967070875) (lf 3211577)) (node (lf 981886983952621714) (lf 12819325107) (lf 13134604257418382180388) (lf 3391845)) (node (lf 106113677861009) (lf 35738356260897) (lf 132507192107185) (lf 10201251864))) (node (node (node (lf 92919001325701) (lf 109962437656616) (lf 92919001325701) (lf 92919001325701)) (lf 12684992677) (lf 5302181903) (lf 3178773)) (node (node (lf 47830433718279) (lf 2064579) (lf 47830433718279) (lf 47830433718279)) (lf 33538930286613) (lf 53332690034775) (lf 3211591)) (node (lf 86441664369572614550798350) (lf 139100906021021) (lf 1974473) (lf 3539313)) (node (lf 29140078370853) (lf 106115489988768) (lf 137454121795762) (lf 10469531676)))) (node (node (node (node (lf 4630585349) (lf 10603905054) (lf 4630585349) (lf 4630585349)) (lf 10846928731713944436742) (lf 927851487757353094) (lf 2089087)) (node (node (lf 82209907429036952849072140) (lf 15772057652) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16040452263) (lf 132506252353743) (lf 3326241)) (node (node (lf 18143619768341) (lf 125359358771296) (lf 18143619768341) (lf 18143619768341)) (lf 93696104730989123407855638) (lf 1843297) (lf 3424597)) (node (lf 53328528793617) (lf 35738356146207) (lf 139104127590605) (lf 85771570872336))) (node (node (node (lf 4765048839) (lf 12886237248) (lf 4765048839) (lf 4765048839)) (lf 89462576903014139050622984) (lf 12175328519692063703106) (lf 70927023611969)) (node (node (lf 1220629) (lf 139650191573046) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 1540295949585793046) (lf 3522863)) (node (node (lf 10805780629) (lf 2064614) (lf 10805780629) (lf 10805780629)) (lf 31339772715033) (lf 1859683) (lf 3211615)) (node (lf 88521357598865) (lf 105015911309471) (lf 1974385) (lf 139647641436176))) (node (node (node (lf 40133852209157) (lf 1925283) (lf 40133852209157) (lf 40133852209157)) (lf 1532079) (lf 7315628109) (lf 3383707)) (node (node (lf 99516339626131) (lf 1597526) (lf 99516339626131) (lf 99516339626131)) (lf 3959873587) (lf 6510321741) (lf 3326269)) (node (lf 51131384602653) (lf 35738222026805) (lf 1062975421309026468) (lf 3178861)) (node (lf 8265006124671624773784) (lf 96716463925156082222497824) (lf 958515) (lf 10201423896))) (node (node (node (lf 1155085) (lf 15436415016) (lf 1155085) (lf 1155085)) (lf 15906349229) (lf 14966989007) (lf 3293463)) (node (node (lf 47832446984211) (lf 123158724870216) (lf 47832446984211) (lf 47832446984211)) (lf 93091568025198314593337380) (lf 53332690001951) (lf 3408201)) (node (lf 122606352326807) (lf 106115557073053) (lf 893035) (lf 3506547)) (node (lf 55528088969221) (lf 1630403) (lf 8523800663) (lf 123155772080156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x182a21bc437094d 0x1e143a3460b8b0a 0xcb24abc68512ab 0xeec132495985c6) (w 0x1e343ab495b8762 0x197c39384ba92bb 0xc024afc1350d02 0x258616c85fd019e)) (q (w 0x1c9a4b1c37b0619 0x259e37e89658f22 0x1a044b4c7910d95 0x33c16c8131063e) (w 0xea410c831c92d7 0x1a8435b820504a6 0x190c32486450c96 0x4c2350c6010006))) (q (q (w 0x2594340496d81f2 0xc7a4b8c4bd12df 0x1e54369862b0bd2 0x1cac39786590cb6) (w 0x25ce2f284bc8cb3 0x25d608182d9063d 0x1e3a4bbc60d0c29 0x196425e49798f22)) (q (w 0x1804081850d12f7 0x228c4bb88a492fb 0xebc1dc826492ff 0x260e30286309303) (w 0x261626284c311fd 0x26143ea84c10fb1 0x26263068618930f 0x262e39387910e35)))) (q (q (q (w 0x1c2a4c6c78d0dc9 0xdf44c4498f8f12 0x264e3c887429323 0x265e29889958f1e) (w 0x17b24ccc98b0965 0x1cb232fc65f0ef2 0x25a436047798ee6 0x26761e483309337)) (q (w 0x1c724cfc3c90659 0x268e3a289a18f1a 0x1f6a4d2c52b095e 0x1f9a4d3c7d50ae6) (w 0x264c39349a9933e 0x1d2a4d5c4b91327 0x26b6375874b8e9a 0x26c61f289af8a62))) (q (q (w 0x1f324c6c98d0d85 0x267c45349a99352 0x1e1438f49b391ae 0x26d630686168e3f) (w 0x1b8a4dbc39d0c55 0x7343f449b98f22 0x26f633d81069377 0x9924dfc9690dc5)) (q (w 0xb1c13249c1840e 0x271626288929387 0xbf24e3c2cf07ed 0x1daa17ec3070bbe) (w 0x179c2aa43078f22 0x1946328867e9393 0x14c233fc5f10c2d 0x1d0438849cb8e86))))) (q (q (q (q (w 0x2736129843f0d76 0x12e24e7c2e70619 0xdf430c49d188ee 0x7041de83f493a7) (w 0x94c32a86bc93ab 0x275e1de818e8d7b 0xdf4103895b07dd 0x276e2f5855493b3)) (q (w 0x9924eec3890c31 0x277e1e083c70b3a 0xf9a4f0c61104c9 0x1e0c33e49e38722) (w 0x27960db88128cfb 0x14c44f3c9ad07cd 0x27ae138826493d3 0x18724f6c78d0d85))) (q (q (w 0x1b1a2cdc4f10b36 0x27c639189ef8e9a 0x27d625989f38606 0x27de2fe82d9066a) (w 0x9924fcc4c511f9 0x1dcc39049fb878e 0x155425989fd8eb2 0x28064d1853293ff)) (q (w 0xcc2501c3890619 0xf041324a058446 0x28264dc878e940f 0x1c8a505c98d07d1) (w 0x17f44fa4a0d8e9a 0x225c0ec888c941f 0x73c0db88209423 0x284e2c7861c839f)))) (q (q (q (w 0xcba50ac6070c55 0x136430c4a178bea 0x1aee35d82529433 0x2772183c3070f1d) (w 0x14544eb4a1b89de 0x206c00b49d78392 0xb8c50148119022 0x44408580169037)) (q (w 0xfda50ec8fb117e 0xbf250fc1cd0706 0x282e0fe82b91416 0x1aaa510c39d0639) (w 0x28963618a238f1a 0x7f415c82ff0482 0x1ab43c286e6944f 0x28ae26b851a9453))) (q (q (w 0x12e2516c1a10f85 0x1caa32dc65b0e5e 0x28c63ca8a2f8f0a 0x28ce0d083a307cd) (w 0x1d1c51ac7850e01 0x28e63068632946f 0x1b3e3ca87850d9d 0x192251dc0670f39)) (q (w 0xc35b8a3d8f06 0x29061c38264947f 0x2902521c7850d59 0x29161868a4186ea) (w 0x10fc0018a3d0e19 0x27064e0830e947b 0x1c32523c2d905fd 0xb8c1874a498f06)))))) (q (q (q (q (q (w 0x17fc27e84b89497 0x1c743c686fe949b 0x294616c831c949f 0x992529c601066a) (w 0x18aa1bbc3770716 0x140c2988a55932a 0x19543294a578746 0x195c38e84ac8ca7)) (q (w 0xefc13b82648cab 0xb8c4ac830f061a 0x296e06f801694b3 0x1e6452ec74b0a51) (w 0x1cbe3a6872e94bf 0x37c4e74a618da6 0x298e06f881a939f 0x29961c886050c55))) (q (q (w 0x992533c1fd0481 0x39c40d4a6985d2 0x294e1ce8a5294d7 0x17f427080d50961) (w 0x29be0fe855494db 0x23124d5c9ab0a59 0x14b2538c8cb0812 0x180c25c4a739346)) (q (w 0x29de4c683e294eb 0x264c2964a798602 0x25d6301897494f7 0x184c1324a7d8672) (w 0x2986530832094ff 0x1ac4382c74d0e09 0x1a2e32e868a9503 0xdfc4c04a83826e)))) (q (q (q (w 0x2a160dd83f707ea 0x12b2543c49b0a61 0x32c3f84a898812 0x2a360dd83f09517) (w 0x192e32586490005 0xfba511ca230e39 0x12c2547c29b052a 0x18c09a4a918e3a)) (q (w 0x2a56034842e9527 0x2a5e44984091131 0x22b254cc6bd0ed1 0xcb254dc8b30812) (w 0x2a760f7822b14d2 0x1ab254fc2e30615 0xd642fb46ad92aa 0x99454e82e912ab))) (q (q (w 0x227a550c22b03de 0x19743594aa385c6 0x1b5632e86d48d67 0x33c19c82d90605) (w 0x1b2632e86c8954b 0x2a7a51fca3f04a5 0x12542154aa7841e 0x1ade35b82529553)) (q (w 0x992555c70d087d 0xdcc1324aad86da 0x23443fa8373870a 0x17c41aa89c0955f) (w 0x1dcc3b849c18b1a 0x174c558c7490ee3 0x10242154ab38a66 0x1b0c3c68682956b))))) (q (q (q (q (w 0x2ade4ae86fe8d87 0x1fea55cc2b914cd 0x25743554abb8196 0x174c32e8776957b) (w 0xbc186465d8dda 0x2b06015807c957f 0xc0a561c2770619 0x1c0a562c5fd019e)) (q (w 0x2b263438ac78ee6 0x12ca545c0cf1515 0x20c0b74acb949e 0x2b3e25380aa959b) (w 0x1a0a568c5e90c55 0x2b562598ad39342 0xa56bc4df0959 0x2a42321c6450c86))) (q (q (w 0x1b941f446458cae 0x202c27084b08caf 0xc340178a5a9523 0x296e1718373153e) (w 0x1a1c56cc7730d5d 0x25b44b784be95b7 0x12fa4b7c60301f2 0x1b245624add94c2)) (q (w 0x29fe2c68a7e95bf 0x2b862588ad30261 0x4d2571cad30961 0xd1c43740f581ea) (w 0xcfc4384ae5914e 0x1b32572cae5067a 0x1e143424ae78c8a 0x4c4574c6e70d0b)))) (q (q (q (w 0x13f453d8a4c95d7 0x2bb62fc84b094f7 0xc6a577c60d0c69 0x205a18dc3230bca) (w 0xe5c54c432381e6 0x189c315828f0b5a 0x26e64dc8726851f 0x7bc11782e31489)) (q (w 0x2a660fe8244948b 0x27be34489ef0601 0x2bc625d89930a61 0x2bce43c84fd1111) (w 0x2bd643c8341118d 0x202a57bc6fd1569 0x1d6c2ab4af989c2 0x1d40514afb8e9a))) (q (q (w 0x2bfe25485f695fb 0x1b2c580c7910d51 0x2c0e1d189b08d97 0x2b724bec3ab12f9) (w 0x28045364add8c06 0x2e40c64b0589c2 0x63653b82fe8173 0x3b453bc0530285)) (q (w 0x10fc4c7873e960f 0x20e0418afc8e7f 0xe3a4c7c3791559 0x2f42544aad84ee) (w 0x189c18385cc95fb 0x2c2e4cd83009613 0x1d52575caeb07d1 0xe8c3154b0d8f22))))))) (q (q (q (q (q (q (w 0x43c1964b0f8a1a 0xc0c2f585529623 0x91c56d81369627 0x1a41234b1580d2) (w 0x39c1388212962f 0xdec186830b07ee 0xdf445e4b1983aa 0xfbc0e483d09637)) (q (w 0x9c412a825907ee 0x2c76186802f0426 0x3cc19883b51029 0xd4c1324b1f81da) (w 0xfc419582c10592 0xd1444d4b2187ea 0x83c58c80e89647 0xc3454f802f016e))) (q (q (w 0x2c96171898f04ca 0x162c4778afd0bed 0x45a57ec58d08a2 0x2c94593c013001e) (w 0xed41d683b315fa 0xcac4668afd85c6 0x8dc59182e3065e 0xb044c74b25823a)) (q (w 0x1fca594c3f507e2 0x15741854b2b8196 0x2dc0744b2d8c2e 0x2cc62d0895a965f) (w 0x18341be861707e2 0xfdc164895a9667 0x9c41854b3587e2 0x2cde13a86170be2)))) (q (q (q (w 0x2ce61f883f71302 0x2c9619f8b251169 0x1e3a252c4a50149 0xc1c2e8478f961a) (w 0x2c36569812e860f 0xb8c59dcafd0655 0x2843d387ab167b 0x2cfe08e81910332)) (q (w 0x1eaa5a0c2e301d5 0x1a403188c5094a 0x1c9c3c88681025e 0x17fc0768b3f097a) (w 0x11c02080bf0a1a 0x3ac5a0832b15fa 0x2dc08c8117000a 0x129611b811d02e2))) (q (q (w 0xa5c1e7825905a5 0x95412c83ce9687 0x2a7c0b280e8968b 0x2d0c2528b450426) (w 0xcac0758afd0ad6 0x45c00780051682 0x47411b80b70232 0x2b92007c61f02e2)) (q (w 0x4620b2c88d1496 0x1296525830f05ce 0x2c841d683b304c9 0x126454587a703aa) (w 0x1bf438d84330966 0x17e403487270f22 0x228444984bd152e 0x129444f888b1132))))) (q (q (q (q (w 0x8dc2b581650982 0x3b419f8345023a 0x1c00281169687 0xb9c1718118968f) (w 0x8541098277061a 0x5ba10acb47164e 0x1e9c0ea837f010a 0x12b424c8a8b09b2)) (q (w 0x1bf438d84330966 0x17e403487270f22 0x130444984bd152e 0x59425288a11132) (w 0x85407683450ad6 0x8545a18237023a 0x15a41a28237001e 0x17fc08e8171164e))) (q (q (w 0x2d04195400f8a1a 0x9de5a380b70232 0xba431a85b904c9 0x22941db832b0be2) (w 0x594252889f1116 0x235a5a0c11d164e 0x2bf41a888d113f6 0x9dc08c80eb153e)) (q (w 0x2c9c1098b41016e 0x4ba4fdc11d168e 0x1c7459f878d0d06 0x2a7c259827104f2) (w 0xe1453885f900d2 0x232c26080e9118a 0x3ac020804715fa 0x2dc13b8119022e)))) (q (q (q (w 0x2d1c0768237017e 0xfc2075c11d02e2 0x18dc29b83f504e6 0x22941db832b0be2) (w 0x8540b284a51116 0x5c400789fb01d6 0xcfc1a2811d046e 0x2cf440c400f8ad2)) (q (w 0xb52075c817102a 0xfd41f8829904e6 0x22340e48b210233 0x17cc1718567113e) (w 0x10ca13bc32b03e2 0x2c6c1f849fb8dfe 0x9dc4458ae50392 0x15ac19f8345046e))) (q (q (w 0x293e527843284ef 0x2fc24c8b218966 0x17e403483130f52 0x22b454d82710592) (w 0x26041bc84c107ee 0x2b9445c88b31176 0xd1411b883b1116 0xe1c46a4b3d867e)) (q (w 0x5c132820d153e 0x230c41f888d11a2 0x44c08a83bf078a 0x9dc0be8b3d076a) (w 0x3c07585690ad6 0x8dc08e8345067e 0x2b940e48b3c801f 0xb8c44640eb846e)))))) (q (q (q (q (q (w 0x9dc07583b5065e 0xd14007856b0ad2 0x7541bf816a82fb 0x12b405f8a8b09b2) (w 0x1c9c3c8871b0966 0x12f40ab8a970bf2 0x16f42ff850d0896 0xa8c1db8265114a)) (q (w 0x2c7c44c88150ada 0xba42b3889f111a 0x7c42f982eb05c6 0x15ac2b48331065e) (w 0x83658684b282d7 0xc4c3d480bf0332 0x22f213bc2710592 0xfdc586c53b1312))) (q (q (w 0x9944c783d104ee 0x17cc1ab85670546 0x205c07988b91076 0x64c065820c967b) (w 0x2c6459e83f0841b 0x8343f981d506f6 0x22b454d85f900d2 0x22cc40b80f30982)) (q (w 0x5ac41d888b15ca 0xd1411b800f02fa 0xcba007c569067e 0x5f6171816b9676) (w 0x22bc08e88c7112a 0x2cee11b8345067e 0x4ba592cb25001e 0x64c06587730d0e)))) (q (q (q (w 0xdec12187fd0d5e 0x2dc252830d03ea 0x3b408e881f022e 0xfc414a898e967b) (w 0xca459e81c907ea 0xb8c0f782170096 0x130447e8069122e 0x14ec30e891a967b)) (q (w 0x2a7c13d827107ee 0xa6c1d6898f04ca 0x7bc48b8b3d12b2 0xb8c55f8a9e967b) (w 0x225459e88c6957f 0x12ca59fcb25068a 0x2d0e2fc8b418812 0x2d261fb82710625))) (q (q (w 0x12c2580cb010e4d 0x1eb25a5c4bd1316 0x1fa25a6c06900c6 0x17fc25e80cb0a1a) (w 0x1a1c396812f12a6 0x2d3412186af0ee6 0x18e405b84a503ea 0x76c29b80ed022e)) (q (w 0xdf41bd81910392 0xa6c54783f5065a 0x85c08e829f052a 0x12a2252c4c105c6) (w 0x114447785f70176 0x2a7c525898f0b1a 0x25244c748ef85c6 0x3cc4164b4f86fa))))) (q (q (q (q (w 0x64429d812f0c3a 0x9ec4ac83f7076a 0x3a410980b704e2 0x32c5a78abf061a) (w 0x2d461718b19023a 0x263c25980bf0619 0x200440385f90812 0x1dcc390868716a2)) (q (w 0x85c03482430d5e 0x7d417185691632 0x8dc119856111de 0x4ba5a8c1ef094a) (w 0x2d34079824315b6 0xed40c881db103a 0x2dc138895907ee 0x2afc18680e90426))) (q (q (w 0x241c3fd898f0196 0x130410b811d16a2 0x7d417185691632 0x8dc119856111de) (w 0x2bfa252c1ef094a 0x156c132858d08a2 0xc340748b19041e 0x2bfa2adc2e3153e)) (q (w 0x263c2c684510b16 0x8a44ac83ad0ab6 0x3400280110096 0x47411b82e3094a) (w 0xe0445144a583de 0x226a477c2650ab7 0x23ba57fc345045a 0x1fc2477c89f075a)))) (q (q (q (w 0x17e4106826506fe 0x2264034840906aa 0x15842b488930bee 0xd5644f81ef0ada) (w 0x2c661b7837f04c9 0x5c408b80bd06a9 0x7bc11b8233023a 0x145431b435581da)) (q (w 0x9941b888a296a3 0x20540e483f504e6 0x227c477832d06aa 0x2a821aac4a503de) (w 0x17cc2fa83270ab6 0x8dc57f823306aa 0xd14252889f03de 0xc9c115889a864f))) (q (q (w 0x1e9a193c4a5068a 0xfdc21982c90932 0x1fc43c881d50dfa 0x17e425e820d0e4e) (w 0x224c44c80690812 0x15ac2b685691142 0x99407985ff0a1a 0xedc1d68815114a)) (q (w 0x8321aac89f076a 0x224c44c84090bf2 0x156e079856d0ad2 0x156a2facae3025d) (w 0x1fc440a87a700c6 0xfc40ea81c903b6 0xc9c5478b2306aa 0xd560f78345094a)))))))) (q (q (q (q (q (q (q (w 0x232c53885f90965 0x23be4d988188ab7 0x156c571c5691199 0x90c35787730e42) (w 0x7d426088c500d2 0xb8c18680bf153e 0x2cfc1aa888d042e 0x2332357c345164a)) (q (w 0xdd41c382650456 0x2bfe46a88d103de 0x2d4e1a28355111a 0x23325aaca4111a9) (w 0x3cc4774b578ad6 0x2d4c35748ef81da 0x2a3a357cb25167e 0x222c0f782311636))) (q (q (w 0xcfc11b8ae5068a 0xb94109830a967f 0x3ac1e84b5384b2 0x754074831296b3) (w 0x2d641f783f104e2 0x340028b5304ca 0x15a458d8a8f045e 0x47430f8b3f0ad6)) (q (w 0xd1444588b903de 0x2cfe19f823715ca 0x9dc3f981d507ed 0x99440b80f3041a) (w 0x2a6c5a989d70bf2 0x1402580491166 0x2a3c118822f0ad2 0x2c6c26088b903de)))) (q (q (q (w 0x22fc26088ad00d2 0x222c57288af167e 0xd1411b8b250d5e 0x2c6c4454231867e) (w 0x2cf213bc33f068a 0x47411b816b064e 0x45a0b5c27705c6 0x17c4175804d16a2)) (q (w 0x22541aa832b0662 0x9dc0b588a5076e 0x5ae1188345023a 0x2d1c175804d002d) (w 0xd540e4832b0662 0x22941db889507e2 0xffc1a2811d106e 0x2cf213bc16b0462))) (q (q (w 0x47411b817d094a 0x4ba13bc277064f 0x2fc0cc84311592 0xc4c3d480f30932) (w 0x9c416488171176 0xfdc4ad83bd0596 0x22b40348b0d07e2 0x22e445788bf086a)) (q (w 0x5ac13b883b1116 0x8c420a833f068a 0x9de58e830a82d7 0x12963818779097d) (w 0x2a6c40b842f01e6 0x22d42b5856901d6 0x105421a88ad00d2 0x22bc2ff833f115e))))) (q (q (q (q (w 0x186445e40eb867e 0x9dc1f885f10a76 0x3ac45a85691636 0xd1411b883b1116) (w 0xcba075c61f067e 0x3aa027c04d009e 0x9de118816b064e 0x129421743279646)) (q (w 0x2c7c44c8409086b 0x105444a83550ad2 0x9dc118816b01d6 0x17fc0348327068a) (w 0xc9c44a856d1126 0x3ae1a2816b04ee 0x10d20b5c967085d 0xcbc076842314e2))) (q (q (w 0x15a4572888d05c6 0x8dc1a2841500d2 0x2dc10a816484ef 0x235c1e481170ad2) (w 0x13c08e82770bfe 0xcbc19584c1118a 0x2b941a2888d05c6 0x15940b2cb3b046e)) (q (w 0x108213bc23101d6 0x1dba193c3ff0982 0x9dc19343558f0a 0x223457282e3009e) (w 0x8dc1a2823101d6 0x3ae3b585d0809f 0x2c62118c37d0fc9 0x9de1fa83f70766)))) (q (q (q (w 0x185a193c9fd0aa1 0x1cb425c44218b1e 0xfdc1658980886b 0x2a5c25944a587e2) (w 0xcdc45245658846 0xcdc44c46af917e 0x130c3ee47039166 0x159a3bcc04f0edf)) (q (w 0x275e10b85a7082a 0x126412185cf085a 0x158c195442d80ce 0x20b2564c3b70c6a) (w 0x2c7648d89530a1a 0x9da57dcafb0e45 0x18c258fc2650592 0x1d622e0c62b0b82))) (q (q (w 0xd445564b238ee6 0xc4a556c30f061a 0xd543804b2581c6 0x19c24c84330ba6) (w 0x1c0614a83f486ab 0x2cee1bc898f1302 0xfc41fb82c91301 0xb0404882a6967b)) (q (w 0xde44c78b3b1302 0xb241fb42a7967a 0x2ca41dd895b131e 0x17c41864b3b83b6) (w 0x136405f8619167f 0x155a5acc4ad0966 0xc340fa85f10842 0x9d41fb44218626)))))) (q (q (q (q (q (w 0x1864232853b0b4a 0x14ec1fb4b5b8c2e 0x84c2c782710c3a 0xc2c0fa802f0aae) (w 0x1d6c2108b5b0be2 0xdf45ac87230e9a 0x1f6c20485f90fca 0x147c2b589870ad2)) (q (w 0x2d763f087c7046e 0x1d6c28685c10aad 0x1e343a687c30f26 0x1c743918391076a) (w 0x136429d84ad07e2 0x2c7a2e0c5ff0bf2 0x76c3e083f10766 0x10b4259879d01aa))) (q (q (w 0x1aac37f876d0e42 0x1d5c3ac878d0ee6 0x170430e858f0aae 0x1814308860d0fce) (w 0x1f843e38b5b0bde 0x7f42fc84090fc6 0x1f5c2b487e50fb6 0x1f2c28f856b130e)) (q (w 0xb2c132442d96ba 0xfc41fb83ad0766 0xcdc21687cc8b83 0xc12216cb5d0f96) (w 0x8ac19547578d8e 0xb5c3a687568eb3 0x8ac259832b0e46 0x1f0413280d50766)))) (q (q (q (w 0x1f941c0838306e2 0x1f6c2fc81fd0812 0x10b41ae89870ad2 0x2d743e583370f9a) (w 0x130c3e387e10f9e 0x10b6027851f0ef2 0x3430c84ef01d1 0xeb41324757800a)) (q (w 0x54e0a9835a8ef3 0xc4a1adc3b70655 0x256258fc0290056 0x8ba5aec017016e) (w 0x8be14d83290096 0x16342c386171291 0xfdc138826516bf 0x27aa5b0cb4f153e))) (q (q (w 0xc4c17289eb852e 0x10ca5b1c3f7061a 0x194c0014b658932 0x2d9e03384328ca7) (w 0x1c061d987010655 0x20aa5b4c22d065d 0x2c3a5b5c8bb0206 0xd441e74b0f8bfe)) (q (w 0x281e1e38a0696db 0x5d25b7c211061d 0x1a6425984ad02b6 0x1cac3c887850e36) (w 0x17e420484bd0e4e 0x1c9e14f832a8d33 0x1cae30683c70c6a 0xb8c4ac829b065d))))) (q (q (q (q (w 0x18445b9c26516e3 0x2dde5a2895896eb 0x2db64ac8b7116d9 0x46a561cac3061d) (w 0x22b208dc007000a 0x15c42bb88b30d32 0x2dee565842e96f3 0xcc2376c6ef0dd9)) (q (w 0x281c4ac4b7d852a 0x2e060ca869896ff 0x2db25c1c27105a5 0xb8c1868b7114b2) (w 0x1e7415d87e2970b 0x2e261db8958970f 0x2bfc4668165001d 0x59646384c30f9e))) (q (q (w 0x2bfe171872b1481 0x2334025804d001d 0x2afc18680b7002e 0x1f3c46188c702ca) (w 0x253a007c2e30986 0x1ed2026c7bd0576 0x1320b2c93d0576 0x2dc18782150ae2)) (q (w 0x12c0e481db022e 0xdf40be8afd07ea 0x130c21682a9046e 0xfba10ac00f05c6) (w 0xaa411b821515fa 0x3e00784c3085a 0x10e02180490141 0x1264688b7116a9)))) (q (q (q (w 0x5c10ac0bb0bed 0xd64466822d0a86 0x230c5a283cf0426 0x12144fd4afd8c3e) (w 0x1f438e80ab0f1a 0x83c0218a710ab6 0xefc0e3826504f2 0x234c15d87ab15fa)) (q (w 0xc2c26088c516ae 0x2e1405f8049157e 0x8f415482370c3e 0x256446884c3085a) (w 0x3c5b882e3065e 0x27ee4688b548093 0x1fd452d822d1199 0x232c53885f9041a))) (q (q (w 0x23bc4fd830b041e 0x2dfc40c88c70982 0x2dc402488d71366 0x1f3c46188d1065e) (w 0xc54261842d047a 0x1eca024c00f05c6 0x13211ec9330576 0x15a4109827b0c3a)) (q (w 0x3a400682330ad6 0xfdc0ea81db0a76 0x2d3c55f830d0616 0x3c024817d16e2) (w 0x10b4154823705c6 0x2b943e7400f8986 0x5f62b587dc8093 0x8c41fb81db170e))))))) (q (q (q (q (q (q (w 0x2de445d42318552 0x3cc15d850d0bfe 0x1fcc40b87a9117e 0x7540e481db161a) (w 0xfbc1fb83910322 0xcfc45782a91636 0x10b400780490462 0x1f8a007c4c3046e)) (q (w 0xd1c26182b902fa 0x2e043ed4049801e 0x1f741c485690f82 0x14345b680ed0fca) (w 0xf4c30f85ff0746 0x1407442318f86 0x12c19549b3801a 0x1f9c57f87e494b7))) (q (q (w 0x147c4c387e10462 0x3c1a3833b0f9a 0x8ac3ee42318986 0x1f8452083c50656) (w 0x158c1194afd85c6 0x14541958639053e 0x26a43f381150792 0x2bf43f249a98f9a)) (q (w 0x130c19d87cd0462 0x2d72118c00f068e 0x2d145bb832b0096 0x187c3ee85690426) (w 0x2a7c55f87d307a6 0x169257ec2e3061a 0x262413d855d08ca 0x1f8457e87e7136a)))) (q (q (q (w 0x5f411b87e5153e 0xd1c19d87cd0462 0x5a57ec4c3001e 0xa586c113022a) (w 0x90c20c864900c2 0x10ac3868783042e 0x170c282850b087e 0x155c31586290b22)) (q (w 0x1bfc3c9875b0c0a 0x1e343a685f70d56 0x1c7439180ad0176 0x8b42b084b3002e) (w 0x1f6c2be84090bf2 0xe441df8265041e 0x2c345b88959065e 0x2bf44d485ff0c7a))) (q (q (w 0x2a7c18681f5017e 0x5f43f18231157e 0x8dc28f84c1130e 0x1f843ef87d10fa6) (w 0xcec3e682e30f8a 0x12400783470986 0x8c624c879c8093 0x3c1a380490fad)) (q (w 0xdf4433400f8986 0x20fc0f681f10616 0x130c3e34049801e 0x3c02483470487) (w 0x12614c8a7e801f 0x15861c0837104c9 0x19262b0829915dd 0xfd2386c5f10c69))))) (q (q (q (q (w 0x10c238ec3b316fa 0x1bbc34e472392ce 0x26a657d84ac8d3b 0x228457dc56b1135) (w 0x76c3d382bb15fb 0x3c1a3888d009e 0xecc2b088a2961b 0x222c44f83f507ee)) (q (w 0x223402782a9067e 0x3c26187cb068e 0x3c26187cb161a 0x13c1a2817c809f) (w 0x10b40ed8b870986 0x13c1a283410f9e 0x15843f2417d8986 0x5f41fa83f70766))) (q (q (w 0x1f3421682a90fc2 0xd141a087cf066e 0x90a027c04f0986 0x3c0278837068a) (w 0x18dc2da8a7e801f 0x2924379404f8c72 0x267a0bec413087e 0x22f2121c2e3021e)) (q (w 0x18da216c82d0206 0x1bce53f82650786 0x2d8c2f885870c2d 0x29261be83f1061a) (w 0x2c3641281031169 0x2c6e59b89e10c31 0x2d5648584091269 0x9e601682790425)))) (q (q (q (w 0x9e2117c1ef045d 0x16242dd427983da 0x151620185448b77 0x12a21ffc3ff083d) (w 0x7bc11a441f8802 0x8ce0f78232846b 0x1692254c5890b79 0x7b410945a58b0e)) (q (w 0x16f60f689ea8427 0x165a4b1c0e312c5 0x15fc2ca45978afe 0x87e0f3821e8b2b) (w 0x872110c1e70441 0xfe4209421d83ce 0x10761fd841c8827 0x16ba20dc3fb0835))) (q (q (w 0x16042d645af8b02 0x15062c185408b5b 0x2582102c1e50409 0x21ac50e49618672) (w 0x28762fe8aa493d7 0x20a552c83f155d 0x18044db40838396 0x28863008a20936f)) (q (w 0x29ba557c3411571 0xe1c59b4a6f8bf6 0x196630086589573 0x2d4a477c0f911dd) (w 0x71459e4b3784c6 0x25ae19c896a967b 0x282a4e8c50b13a1 0xd045134a0b8682)))))) (q (q (q (q (q (w 0x295e31f8a56944f 0xa9a15dc2bb06a9 0x7b44ec42a7838a 0x27665b88a5886ab) (w 0xa350c1e50d41 0x191c001464f8c9e 0xe32680028c8f 0x2d2326c66f0169)) (q (w 0x19cc05a466f8ce2 0x2d633a80b48ce3 0x94a339c6b504a5 0x1afc14942538d72) (w 0xd3e36c834e8527 0x10fa33ac709087d 0x1c3c21f46b58e16 0x1afe388843e8d73))) (q (q (w 0x11f221fc713087d 0x1ccc268447d8e2a 0x134639a84d08db3 0x1502384c7530a81) (w 0x1dec2f645418ea2 0x1c3e3be85ec8e17 0x17b2388c7810bd9 0x1e2c30545ed8efe)) (q (w 0x1a5e3c886968c17 0x11f2326c7910c99 0x1e4436c447d8f22 0x19be3c6866e8db3) (w 0x1c2a1a7c78d069d 0x1dcc336470b8f1a 0x1c3e3c2870e8cdb 0x1a6a344c74d0d11)))) (q (q (q (w 0x1d34338469b8e9a 0x1a5637786948ce3 0xa4a05ac6ef0169 0x1e1c33c42938dde) (w 0x19d63c386748cf3 0x19ca323c7890c8d 0x1e2435a46738f12 0x1bbe3c186f88d6b)) (q (w 0xa37ac7650de9 0x1d9412940038eca 0x1ae63b286b884a7 0x1a42331c7410cc5) (w 0x1d0438b46918e82 0x1c4e3a0873a8df3 0x1afa327c7410c9d 0x1b8433546bf8e82))) (q (q (w 0x1a4e37086928cd7 0x1b7a332c6e10cc9 0x1b8434f46df8dc2 0x112622480168d3f) (w 0x5a200c401002d 0x100c00b46e19082 0x110e22180168807 0x5a227c44f002d)) (q (w 0x239c00b471590ea 0x1cce46d80168e2f 0x5a39ac8c3002d 0x23ec00b473b91ee) (w 0x1d3647980168e83 0x5a3a8c8df002d 0x23ac00b47539156 0x1dce3e980168ecb))))) (q (q (q (q (w 0x5a3bdc8e3002d 0x1fe400b477d9122 0x5600a8452802f 0x114a3bfc84508a5) (w 0x44229400b8016 0x114e42f877e8023 0x1b822a2c1f30a89 0x7cc20146e183c6)) (q (w 0x1c260f587088807 0x1c522a0c1eb0a81 0x215438b47159066 0x1cce42487328e2f) (w 0x1cea39ac83f0e69 0x21ac3a0473b90ce 0x1d36431874c8e83 0x1d4a3a8c84d0ea1))) (q (q (w 0x21643b247539076 0x1dce3e387728ecb 0x1df23bdc8510ef5 0x1fb400b477d906e) (w 0x1dfe54e8330802f 0x289a3c0c5ff13a1 0x68452b47838bf6 0x19261f586488f0b)) (q (w 0x1cd23c3c1fd1625 0x155a3c4c1110216 0x276c17f478b83fa 0xb6c51f478d83fa) (w 0xc040fd879185ba 0xac10947d385fa 0x1e323fcc30f1586 0x1e362fd89ed12ba)))) (q (q (q (w 0x21061cd8103063d 0x1862422c6d5063d 0xc3242fc5a504fe 0x17c43098ac3071e) (w 0x184e503832c871f 0x15fc135845d1399 0xf32135c5530aaa 0x183451c86370546)) (q (w 0x24dc204890c90eb 0xb8c104830e9123 0x285c11284009157 0x217e42f86149187) (w 0x236e40e839b1159 0x193616e81470c99 0xcd416c8b0b12e9 0x9cc02448df8736))) (q (q (w 0x1261f886370c72 0x238e3628b230aa5 0x1924473c3bb07e9 0xb243bc48eb8ac2) (w 0x1de61fb83f10582 0xb04479c3b307e9 0xfc247bc7790ac2 0xd741f448fb91d6)) (q (w 0xa5c15080a093a3 0x285e017830a93b7 0x994513cb3705ca 0xfdc1f88ab9052e) (w 0x9e40b74a3f9492 0x32c2574a578626 0x2a7624a843294b3 0x1692585c5f90959))))))))) (q (q (q (q (q (q (q (q (w 0x26845854b1384f6 0x2cde2328b129617 0x27825a9c9a10965 0x278630e861904ea) (w 0x28fa5aec60d0c6d 0x9ec1094a3f86fa 0x17c4185830d005e 0xc325b1c61d0c32)) (q (w 0x992513c2e5144e 0x2aa5bbc2c90582 0x2df61248b7980a6 0x10fa50ac4f91429) (w 0x186a5c5c48b0926 0x21c18885a50be2 0x2e360b78279010a 0x91a0a9c2e502a5))) (q (q (w 0x14c25c7c1350632 0xfa25c8c5d10c4a 0x16042e64b938572 0x7941204b958afe) (w 0x136c21f4b9783ce 0x22e441d8b769733 0x1a2c5c74b9b8f52 0x1ddc5c84b8f8d66)) (q (w 0x164451e4b918e9e 0x1d842cb4a3d83fe 0x148425847618d7e 0x28544ca852c973b) (w 0xc7a5cfc4db09f2 0x3be0778ba185c2 0x1c2a5d1c3b50659 0x13e42964ba58a92)))) (q (q (q (w 0x13645094ba789b6 0x22fc1de88169753 0xed41db882e9757 0x19143a24bab9756) (w 0x13645d6c52d0c8b 0x2ec604980a6975f 0x2ece3d581b90fe9 0x1cd25dac4650c31)) (q (w 0x2ede0058011002a 0x27322a7c54f0ba5 0x14a42d4860909be 0x2ee650a862f0c56) (w 0x2eee03484090865 0x1d025dec21b0641 0x2efe4a6800b0022 0x1425e0c4d90961))) (q (q (w 0x124c29940518086 0xe9e1d3862a8927 0x7940f5855310a5 0x2f1603481349787) (w 0x18a25e3c1f5153d 0x1652143c2870512 0x2f262bf86750ebe 0x2d725e5c2e30619)) (q (w 0x8ac5204bcd8792 0x2f462c18552979f 0x7bc4a68bcf1281 0x79c0f28244979f) (w 0x174066813697a7 0xdf41bd880a97ab 0x2f661be8bca97af 0x2a7a5edc5eb063d))))) (q (q (q (q (w 0x3043254bdd86fa 0x17c430c4bdf9556 0x189a5f1c31117c3 0x252a5f2c5850b02) (w 0x2f9e4a388cf1322 0x15425f4c5eb0aa1 0x163c30a4beb88be 0x14c4237862697db)) (q (w 0x15fc5e84bef8a02 0x2fc6115833297a3 0x1c5a07ac05501e9 0x1c5e00580150022) (w 0x2fce0ff805d0491 0x2fd609b8adb0491 0x2fde1be8867169d 0x2eda5fcc3910c55))) (q (q (w 0x7d42ab4bb791a2 0x2ff622b865497f7 0x2ffe2bf85830aa1 0x26d2600c6090c51) (w 0x992601c3870b3a 0xac435d4c05944e 0x443a842ab8556 0x301e48b80150016)) (q (w 0x10ca04bc0970149 0x30262988a37946e 0x2b02605c5ad0c59 0x303613c80ab0086) (w 0x28a61f38a29048d 0x302a607c2170489 0x27343b183970c12 0x29046024c0b8d6a)))) (q (q (q (w 0x30465748136980b 0x178631785e10c59 0x26da316c3e71412 0x25a44bc831f0bd2) (w 0x13e4ad804e8c5f 0x28263438ac70865 0x2a7a609c9790c55 0x305653583890426)) (q (w 0x305e54f8abf0425 0x185a60ccc1107cd 0x306e1328a410b3a 0x25645b68b45182d) (w 0x140427c86be96db 0x13840658bac89f3 0x2f4c55e8554983b 0x2efa55ec1e503d6))) (q (q (w 0x166a5dfc94d002a 0x2fc40d459b8712 0x186426c8654983f 0xa8c4c74c218c1a) (w 0x71459e82a71652 0xb2c1618264854f 0x263e607832e8587 0x303e2c686331299)) (q (w 0x308e0f881ed0615 0x256a607c589181d 0x58c0744c259806 0x17c459b8616984f) (w 0x30ae3a2852a9853 0x308251bca370a51 0xb441fb4c218bf2 0x1fb41bd8c22985b)))))) (q (q (q (q (q (w 0x24c415387b2985f 0x54008874c9863 0x18043174c33928a 0x162c2a2462f873a) (w 0x18bc37183e68a8b 0xe24074458b873a 0xc32317ca4b153e 0x9ec30d4a17942e)) (q (w 0x30de320894e986b 0xa8c2dd4c3991aa 0x2ed65da89b49877 0x136427089dd0fe5) (w 0x14b44ca8626987b 0x47428f84c6932b 0xb1404880a6987f 0x16d41e58634858b))) (q (q (w 0x310e57f8c169883 0x2a7a622c3c50eb1 0x2bfc621861704f6 0xe8c3164c438c1a) (w 0x15b44894c478a06 0x312e2bb84c69893 0x30fa626c51f023a 0x28342564c3f9892)) (q (w 0x10ac46c4c498eb6 0x29a627c3fb07f2 0xcaa628c0a9004e 0x2f420f4c538446) (w 0x315e27f887898ab 0xcc262cc1030979 0x38c1864c5b81da 0x317e19a886e98bb)))) (q (q (q (w 0x31861dc83c510e2 0x18d2631c56d10fd 0x317c4364c658b76 0x319e1be888698bf) (w 0x9942cc83590c2d 0xfdc14b8ab905aa 0x31a6419888306fa 0x2d264ad83791691)) (q (w 0x18445b883cf0659 0x17fc34c4c6b85c6 0x107c2fb4c6d8a1a 0xe8c286869898df) (w 0xedc47d4c71832a 0x158416188f291f7 0x1742639c5c106e2 0x264c25e4c758ee2))) (q (q (w 0x26d263cc52d18ef 0x16d42b083ef0bae 0x13845d645d795de 0x6440db87ef01aa) (w 0x10246044c7b8bfa 0xaf424d8ab298fb 0x21e45798c7898ff 0x190c37884129903)) (q (w 0xc3c56182128de3 0x32161c187ee9907 0x11d42d586091399 0x25e425c85e10c56) (w 0x278413b4c8792ca 0x73441988830766 0xe0c0e683f10706 0xe0c0e683f09913))))) (q (q (q (q (w 0x17fc304862a9917 0xd2436b88790ce6 0x1d0c4bc85e10b56 0x140c133863b0a52) (w 0xedc40982651112 0xe441da83b3075a 0x220c64484d91916 0x47441988811062)) (q (w 0x21dc24a831507a6 0xd26261887b098a 0x21b45ec813f16c1 0x20cc1d983ad14da) (w 0x65c29887451342 0xed44098503092a 0x1b5e1db88890c76 0x304a644c5dd0c55))) (q (q (w 0x23ec4444c138bba 0x14a4295863b0322 0x2562645c8331106 0x2bca646cbd90276) (w 0x1d1464584f516ba 0x32344368a6d1342 0xd243f786d709c2 0x21ec2628877092a)) (q (w 0x27521a4c8870986 0x13fc02788130596 0x20cc44184f515e6 0x10244d242cb90f2) (w 0x138406a849710fa 0x1fbc3d2857110da 0x4fc0e681d717b2 0xb2c4438c730322)))) (q (q (q (w 0xd2444288331106 0x130c43d84c510ee 0xef402489d48597 0x21e427f88130382) (w 0x13d4261887b1066 0x126261887b15e6 0x11fc0038089014d 0x135c28d81550882)) (q (w 0x2604048818f0316 0x23ac44341558582 0x14aa1a4c8331106 0x5543d284970352) (w 0x3b408187451026 0x3545368b4b1342 0xdc41c187ef09c2 0xd2444383810ac2))) (q (q (w 0x21b443c86030bfa 0x21ec419888318ce 0x21bc26288770986 0x2d2a0aac0490596) (w 0x40c2fe84e101aa 0x21bc261887b10f2 0x7343f780490596 0x21b21a4c1c11026)) (q (w 0x21e226bc34918ce 0x135c0aa451b8c06 0x556165886f0a36 0xc4a26bc3bd07e1) (w 0x185c599855d027e 0x27f421046d78c1a 0x17e4204813f095a 0x221c36b887d147e))))))) (q (q (q (q (q (q (w 0x131443b88331106 0x28fc44348eb82aa 0x12f408188130382 0x1024256871b12ca) (w 0x20cc44185470bf2 0x22140eb8c2c93ab 0x30b624b84950f4a 0x1fbc31d81971901)) (q (w 0xb440718103110a 0x2cf41fb8a491026 0x2224419888303ae 0x31a41f84c8190f2) (w 0x322e4b284bc98d3 0x14ac40987430206 0x320463481910382 0x21e44ea887d110e))) (q (q (w 0xb2c437851b0092 0x21dc0aa8c2d11d6 0x23ae261887b098a 0x17c427089630fdd) (w 0x23ac44384d90c32 0x23ae0aa84c310f6 0x181431d8a5f0c55 0x22144da86171112)) (q (w 0x136413282c304ea 0xb0e441883313c2 0x18ec43e85991109 0x1d0c25685290812) (w 0x12f439489651342 0x204c30b88890206 0xb0c1d783590762 0xe4414b89e109b2)))) (q (q (q (w 0x221c61683f107ee 0x21b41a488790bfa 0x12428d815511d6 0x20cc44182cb10de) (w 0x131443b84c310f6 0x10cc05f8a768093 0x17e420484950966 0x15a42b5887d110a)) (q (w 0x28d425e80ed10fe 0x1e4c3ca89a1145e 0x222431f85ff0c56 0x19520aac6050c1a) (w 0x21f4161c5f90812 0xb2e3a2887f0ad2 0x20c07182130625 0x99463082a110da))) (q (q (w 0x1fbc409859d0b32 0x6ac0d087a5110a 0x14b42428497092a 0x21ec41988830a52) (w 0x21c426288770986 0x15ac43f40838092 0x19041d7c8850693 0x186426c82cb0106)) (q (w 0x21ec43c81550c2e 0x21c426288770986 0x317a041c3910092 0x16641df83b1944e) (w 0x12540d088851026 0x130c43d85290a5a 0x12443884c510ee 0xf042cc83b08a37))))) (q (q (q (q (w 0x18fc3208889110a 0x186426c82cb0a36 0x21ec04183590c2e 0x21c426288770986) (w 0x175431a40838092 0x22240aa8885136a 0x21ec31f83d90c82 0x21c426288770986)) (q (w 0xec643c80830092 0xb2c2948495075d 0x21ba165c61909b2 0xe8c1ce88131622) (w 0x17c430681551112 0x21ec43c83b10596 0x21c426288770986 0xf3a041c0830092))) (q (q (w 0xb2c308860d18f6 0x22144ef89b482ab 0x55431f86411112 0xcb4197886d0536) (w 0x21c44198883061a 0xa6e5038aee82ab 0x2224442859d0baa 0x185c165863f0c82)) (q (w 0x20cc44181550be2 0x10244d4415590e2 0x136443e85f90597 0x185c30c855d0b1e) (w 0xc3418985f103ea 0x554437833510da 0x21ec041813f027a 0x21c426288770986)))) (q (q (q (w 0x19543b640838092 0x21f42e585f90812 0x22142d08641092a 0x13642d385d504ca) (w 0x18cc2c783c30796 0x26d431b88130c32 0x21e457984ff0c1a 0x20c27a88331106)) (q (w 0x131443b84c310f6 0x2c12041c04910e2 0xbe42aa41558356 0x6844e543b18966) (w 0x43c25e881312ca 0x25741d843c181da 0x14c21d8c5f91342 0x2c421ecc1a109fe))) (q (q (w 0x17e4544451b878a 0x204c1e586368b33 0x13d457984ff0c1a 0x23ae2b4887e8cab) (w 0xf1444487851025 0xf0443f877f078e 0xec443785e30bce 0xe2c4368655066a)) (q (w 0x13843f7838906ee 0x23ac43e84090b32 0x20c41988831342 0x125402488710c82) (w 0x130c43d84c510ee 0x21bc087877e8763 0xe2c4368c61066a 0x13843f7838906ee)))))) (q (q (q (q (q (w 0x20cc441852910fe 0x1d141ec88130106 0x131443b84950762 0x21ec02488710c82) (w 0x5543f743b18986 0x1954520837710da 0x220c32084950762 0x21c443b887b1066)) (q (w 0x130c26280830092 0x50a024c879075e 0x221a041c0e100ea 0xa8c39340498092) (w 0x27405087a4875f 0x28606f8714813b 0xa5c1f281df0139 0xf4c1c883c50542))) (q (q (w 0x21fa03fc07f00a6 0x58403f832b0456 0x1bb43458695025e 0x32c296807f8e9e) (w 0x206c3f781b10a3e 0x29045b880ed06ba 0x221c44182e3061a 0x21b41e98ae51066)) (q (w 0x138402487c90686 0x2b9404ec81b0fde 0x1f241a1886d07a6 0x1fa0b0c8870092) (w 0x13845b8852d01da 0x2afc3f7835d1482 0x147c419888314d6 0xf4c57282e30362)))) (q (q (q (w 0x21b40b080bf110e 0x1fe02487c90686 0x21f410785431541 0x12bc2b688770812) (w 0x2a7c29687451342 0x1fbc520823309c2 0x37c05d8b71065e 0x2fc03f8715016e)) (q (w 0x6c4419888302c2 0x21b41e98ae505c6 0x221c02487c90686 0x23ac576887c80ff) (w 0x6c429687451342 0x58602487c9017e 0x77e1718a5b12b1 0x58426c88eb16c5))) (q (q (w 0xd0c436862f0612 0x1f2444383d315ca 0x1fc00680050092 0x21b41e98ae5013a) (w 0x221c02487c90686 0x183457f861880ff 0x17fc63b8530813b 0x22142b88c4282c3)) (q (w 0x18fc3208889110e 0xd0c572886d00fe 0x1f24419888307a6 0x120c2dd407f8092) (w 0x175c5ae872b0ac6 0xec61ad83b715de 0x192404480a503b9 0x10dc4c483810706))))) (q (q (q (q (w 0x11c020844509a6 0x5fc08b8b470a3a 0xa7c2b185ba808f 0xbac02383310783) (w 0x2d7424185d70762 0xedc4438aef11f6 0x147c02488331106 0xb52023c07f10e2)) (q (w 0xfbc14c827516ee 0xec6419888315de 0x1458f8437012d 0x13cc0ee80e90896) (w 0xa041898a3f02c6 0x256c13d85a11572 0xb9c1d883bb077a 0x124419888305ca))) (q (q (w 0x2c4a04bc99106fa 0x2ed404b830b0aba 0x221c306837d136a 0x30942eb40978a3e) (w 0xb9e2048a5883bb 0x21b404b81dd110d 0x220c023886f0672 0x21c402487c91066)) (q (w 0x1c341ad404780fe 0x8ca04bc22b0b72 0x2ddc54243b18096 0x12c38a436f86de) (w 0x10de196832b016e 0x28da2a1ca550a59 0x125420484af0256 0x15b42b58877110a)))) (q (q (q (w 0x2684475887d10fe 0x1243e4852d0e8a 0x21e42ff84bc8257 0x30243a1812712ca) (w 0x1243e484950a62 0x21ba257c0471112 0xfbc13283390766 0x17642ce861110da)) (q (w 0xe0c30e861916c6 0x220c27088870fde 0x136402487c91066 0x12bc442807f10e2) (w 0xfba095c5470256 0x1e0423e44af84ea 0x11f64b285a9082e 0x21f2095c4090255))) (q (q (w 0xfda095c12b11d6 0x21da324c1d116ee 0x4ae095865598c6 0x15dc28f8049098d) (w 0x11c444863b110a 0x17fc5a540478256 0xdbe1b78b3c8257 0x6bc3d281a70fde)) (q (w 0x1f24023819d1026 0x21c444188330092 0x1fe62b804780fe 0x18e431b83af14fd) (w 0x158c11943af940e 0xf2431c81df0656 0xebc12a807f1026 0x11c27a88331106)))))))) (q (q (q (q (q (q (q (w 0x21c41a1886d05c6 0x2bcc02487c915ca 0x2ddc1f6407f808e 0x2bcc02343ed838a) (w 0xef45ae88868d2b 0x13d443c84ff1026 0x11e34a807f008e 0x2f2a03fc991110d)) (q (w 0x1a561718a17086e 0x21bc097860312e1 0xedc05f80f30332 0x14541f88b491026) (w 0x19463384f50a6e 0x2cec3d280490f92 0x11c43d88331106 0x185c5988b5a8e1b))) (q (q (w 0x221c30681dd16ba 0x21dc41988830e1a 0x21ec63388790982 0x7241fb470d808e) (w 0x95412c8ab907a2 0x194065812e87a3 0x76c0ea87a50fde 0x21ec02487c90322)) (q (w 0x22c0bc4727808e 0x1fbc03e80a30326 0x13bc3ab8a170112 0xd641ab84eb0a72) (w 0x31a414b8b771636 0x1c9c5248a3f07ee 0x12f4398868b0d3a 0xf444c088130a1a)))) (q (q (q (w 0x319c41988830722 0x22242ff84c110ee 0x21e407c83150e1a 0x1243e4804710f6) (w 0x1a042868c8a80fb 0x21ec0e487271026 0x2c82045c5ff008e 0x21fc2b4887d0812)) (q (w 0xfc403e888686af 0x1243e480f90116 0x21e4260887718ce 0x1c34444804710f6) (w 0x3cc04583f680fb 0xed41d688130b7a 0x1f44378a9f0d2a 0x220c260887910ee))) (q (q (w 0x11c43d80490f92 0x1f6386888918ce 0x1874308827b16e5 0x16f2045ca9f0c32) (w 0x10c21e8ca9f075a 0xc9c25946958dfa 0x10bc09384be8e1b 0x1c6c3908965158e)) (q (w 0x76c47b47278966 0x19424c83568eaf 0x21dc44287570f4a 0x33c44384c10692) (w 0x21b419c886f0bfa 0x1f24419888300fa 0x1f6023887b0092 0x2d6406583890fdd))))) (q (q (q (q (w 0x221c37f89a10966 0x12642fc84090866 0x15ac2b4888510fa 0x21b4260887700ca) (w 0x21c4023887b0686 0x21fc02487c900fa 0x18ac3038c8686af 0x10bc21984b70922)) (q (w 0x2b1c13385ff0c7a 0x1c84132888912f2 0xe441df83c90e36 0x25645b888130966) (w 0x3b40798123024e 0x220443988311106 0x15ac44288791066 0x15a443e84090bf2))) (q (q (w 0x21b4260887710fe 0x2b94023887b0686 0x1243e4807d10e2 0x221c5208a9e8247) (w 0x20cc441855503ea 0x12cc3908b2304aa 0x10241718ac3017e 0x21f42fc84c110ee)) (q (w 0xd0c436887f0ad2 0x21c4572804710f6 0x49e02487c900fa 0x2a7c5b185391819) (w 0x20cc4418a411572 0x1e94023887b0982 0x2b9443f856906ae 0x1f4438834310da)))) (q (q (q (w 0x221c12a80490f92 0x21ec1ab87a5038e 0x310c4434357808e 0x220c197835716da) (w 0xb8c43f85691066 0x21c4572834310da 0xd5e02487c900fa 0x310c444863d0c51)) (q (w 0x8bc2b385a7110e 0x1c9c1ab853f082a 0x25e409385e30bce 0x2b0c05f84b30e36) (w 0x21e417188331106 0x10242fc856b110a 0x21dc43f856910fa 0x21ec1a1886d0982))) (q (q (w 0x1f44388ae5008e 0x49e1c880490f92 0x1a644438c150fdd 0xf14409819b0a1a) (w 0xd4444482650bfe 0xe440938c17140e 0x21dc43c88331106 0x21f4023887b0982)) (q (w 0x21b4572887f0ad2 0x1f2403e88710686 0x10da023c1230092 0x220c5208a45157e) (w 0xcac11581df1066 0xd0c43682e3008e 0x1f2403e8ae510e2 0x11e443887f0092)))))) (q (q (q (q (q (w 0x5a2024c0e70141 0x12c203ec17f0306 0x7a418e40a18996 0x3e425f412383ce) (w 0x5fe08e84c6824f 0x4c20c1c0c90261 0x12ca117c33d0362 0x23a21abc0cf0bfa)) (q (w 0x1254393c8f10ad6 0x2b1c1fc83fb0856 0x180c1fd81268f03 0x13840d5852c91ef) (w 0xc024d4c4fd0c7e 0x259452649cb93e2 0x13fc0cb8c7893ab 0x18ca52ac10313bf))) (q (q (w 0x3541804a598b62 0x297e1c1861c94b7 0x168430683810c2d 0x2a163068a1a94ef) (w 0x3102544c8450e61 0xf2c5a84aa18c1a 0x32c4b74aed8c1a 0x197c360830092df)) (q (w 0x6fc03c814295e7 0x2c4e355824880f3 0x266258dca9510e5 0xfe446e88f7019e) (w 0xfe41fd8aa89333 0x2c7e0d083e69553 0x15b446c87810869 0x2d6221ac60307f6)))) (q (q (q (w 0x12cc06587f70712 0x23d41fc8999111e 0x1f4447b87291342 0xd5a3c0c8e10986) (w 0x2adc537435787f2 0x23c443988e51552 0xfe42b5856f0ad2 0x30ec31b499987fa)) (q (w 0x275438d4ab78c66 0x2c8616c830093ab 0x4c2598c19b07c5 0x12ca56ac3f915aa) (w 0x27b418049cb9396 0x2d261ce831e9677 0x217a5b9c35d12c1 0x15d458d4c0d89ce))) (q (q (w 0x2b1c3c085f911ca 0x236430181270e5a 0x130c26088dd0fa2 0x22a41fc83fb0a3e) (w 0x1e0455488e08f03 0x15b44744b1b958e 0x2c6e58d88d9185b 0x28e42dc8a411841)) (q (w 0x293427a88f911ea 0x313c46e86ff086a 0x210c1fd88e50afa 0x16fc45483f911da) (w 0x236424a8b1b0e5a 0x8dc3c088e1185a 0x210e2b488e8886b 0x26644744435886a))))) (q (q (q (q (w 0x30b446c8435111e 0x23a221ac78111c2 0x10d621a88730ade 0x17823c0c2b90ba1) (w 0x18fc32c48a9932e 0x1c9a32cc4fd073a 0x2b4c0994435886a 0x265e27f852c91db)) (q (w 0x23e24ccc39107c1 0x293426c858f12ee 0x25744b285990aa2 0x1bfc37e88f51342) (w 0xff41fc83fb1552 0x236247cc8e50bf2 0x210e42188f9098a 0x15462a884d917d9))) (q (q (w 0xcc2393c8430e4d 0x1c9c46e4843876e 0x1c9c26188e08e4f 0x2386113832e8e4f) (w 0x292a47cc2d70601 0x33c4b649778416 0x54e1e181529553 0x2c6e276808702d1)) (q (w 0xc2a254c2990951 0x270a5f6c20b05ca 0x65c53949c3857e 0x10fa616c4e114da) (w 0x223261dc45f0996 0x32c06787f513ba 0x2a1e31d8a86989f 0x2a7a62bc3890fe9)))) (q (q (q (w 0x183457f86170aba 0x28b60d88a2c98bf 0x31862ef85db063d 0x319e06380d70ca5) (w 0x2c00880150ee5 0x2dc05c4c698fc2 0x180c4b9831e8173 0x31de4b2896901f2)) (q (w 0x185413f835104c9 0x58c1fb4c7b8c32 0x2c6194c818626 0x64c0c14c33928a) (w 0xbc014824e8307 0x1e463c883008053 0x185a645c0e51585 0x1c02646c5ef0706))) (q (q (w 0x11ac20d4c8f8be2 0xc8407c884a9923 0xae45cb86a912d2 0x7a40f3857710c2) (w 0x13143e2884b0c06 0x32562b488569927 0x203c05f81bf0285 0xc8442084b301da)) (q (w 0x1d6c3d186d5141a 0x155402980670eba 0x214c20485f9157a 0x7940f481e7192a) (w 0x12f255ec84b03d6 0x32663698c978e5e 0x326e30189750206 0x17fc27e8c970bd9))))))) (q (q (q (q (q (w 0x2e1264bc1eb03d2 0x1faa64ec85b03c6 0x6c44d48131183e 0x25943a187310d16) (w 0x307e2ff84fd097a 0x274c05f84d91695 0x219460f883d17b2 0x17fc27e8c970c0a)) (q (w 0x1c3c3ca862a992f 0x9ec30d86050e1f 0x29ac53183890c5e 0x307426c87eb10ca) (w 0x20f40d8863f175a 0x27641da8265017e 0x2dc44078391077e 0x325c07680f312b2))) (q (q (w 0x216c0f181e90bf2 0x13f42ff811d03d6 0x3272317c8531096 0x4dc09a80bf01da) (w 0x2a7c1c3886494c7 0x203c1df8265041e 0x3b4079895916e2 0x18bc60f885b03c6)) (q (w 0x2dc370462f90ca 0x88c5208abf061a 0x78c4ac81df0656 0x215a60fc2e310b6) (w 0x3945b74c978ade 0x44408586e116df 0x290c5cb4c9d85c6 0x66c1a383e70dce)))) (q (q (q (w 0x18f415c8c9d0f8a 0x30fa64fc57110c2 0x211a317c3470c5e 0x31b6260884b18da) (w 0x1e8c24b84c5108d 0x292c3fc802d014a 0x1b840b080e5090a 0x1f14088810b1096)) (q (w 0x213c31f85030c5e 0x30543f5819518da 0x325c4188c9f10a6 0x20f4076880f10d2) (w 0xf141508297078e 0xb8c12a83b316e2 0x325c5134c158722 0x1b8408a83d3079e))) (q (q (w 0x2afc171830d016e 0x78c42d8c151482 0x58c5b14c6d8c3e 0xf441fb80e9192e) (w 0x1b840888c6d107a 0x2afc171830d016e 0x78c42d8c151482 0x281c1038c4287a3)) (q (w 0x216c60a8a410616 0x852636c2e303c6 0x1b842a2821586b2 0x81c112822704ca) (w 0xd66171885b03c6 0x213c281863b1839 0x22c2b5853b10c2 0x5c40c98c6b07ee))))) (q (q (q (w 0xd641198c0504e2 0x31b443483d1065e 0x1f1406f87eb0616 0x2afc37085f901ba) (w 0x216c60a8a41061a 0x307642982e303c6 0x211c43082b91629 0x18bc42784c10ad6)) (q (w 0x31ae0f381a5068e 0xed430b8c1d101d 0x1fac3e28c6b107a 0x8cc37080df01ba) (w 0x301413d8831017e 0x21a41e8832f06b2 0xc2c55f830d18da 0x78c42d8c151482))) (q (q (w 0x4fc6134c1d85c6 0x216c0f183f70116 0x31ae171830d157e 0xb8c1868abf01d1) (w 0x2eb427e884a993f 0x18fc0d584e10bf2 0x1fac64f84c3109e 0x31ac41e8853017e)) (q (w 0x30141388c1d001a 0x21a41e8832f06b2 0x29041868abf0616 0xb8c0f1885b182a) (w 0xc9f98da 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(5,1053962173398220933),(7,15099961385),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(20,792726454291046533),(33,6494006103054195196039),(35,11274756136),(36,6678478045741919027240),(38,1135039057156775977),(39,77077913385040509440196770),(40,4016352904779426658705620790739079),(60,6235715653377287422097),(62,67405731727066671241920652),(63,9408830375624912994344),(65,5903665252851260727429),(69,626468390156264044685287506070),(75,9408879915221418172591),(78,77078356106897178286792866),(80,1531287651356467220),(90,15975105562108967944211),(92,8191075032088595030158),(117,15200693639618763554864),(119,93696104730989123407650835),(122,84626873656080819340648455),(140,72544367589844176610787472),(141,100066162565253),(145,11437512784544570728483),(147,12618104419006816903193),(149,38387674840778525259251732),(169,77078245219249011094184093),(170,4722803376018327773213),(176,316951037030921851349223342102),(178,1080990364070191145),(181,1544774809060671496),(190,2150183033198643116711202311913476),(191,15034023961),(193,84626873647068122326442006),(198,21270000853023623231395072899421601824),(231,725165861937872926),(238,77078356138430072930869410),(239,104465887043719),(258,10773348923201055662084),(262,35061357665645803610488840),(265,1026915284316102788),(266,8338788611661828890771),(270,1324083581899038726),(271,1324087979945549830),(272,1324087980348203014),(279,84628386334138555909193748),(280,5608458778881888428056),(281,1035923583082487942),(282,1035927981531652230),(286,8855464055267173736489),(289,1148518522441425049),(297,14794766160564486242338),(309,3969690553140193580418909177543755855099625506),(315,70729281714923758312226973),(316,125355601207437),(323,115457138711704186634248239),(327,4259616578595181719771503529446580129372667938),(329,130870278536229392593764366),(333,77078356124919273377595554),(339,8633945520740827914385),(341,122105418783587037975224354),(349,38689795678257688443428881),(353,229254953140297),(354,72845455265533977341075596),(357,4280131069391883804708),(371,12544240884267293581337),(382,11363464596172608667668),(387,14130782483343609561136),(397,11437260579666835849238),(401,6715326459403781218327),(403,12581201935207095877700),(420,16174612520),(423,126035017979635242799349786),(426,631425893227580086235621040293),(427,186921473450009),(428,310369257662424387902049120538337679015971),(429,1148524020133937318),(439,8633945510295266107537),(441,8633927506343123763357),(443,9335106447525364908189),(455,77078319289954831235776660),(467,945824880326280696910781571103),(471,77077655076558840494653602),(472,1035923583082487959),(480,131957436039335),(488,626466575697600947366709420067),(492,106390194929467234999345183),(502,579414276066963901515499298961),(511,113263121064070),(512,950348591616016516),(513,124804368744580),(521,11953940561512800755716),(525,1468216364308684806),(526,1468220762757849094),(527,14631461010),(528,881489779466072385642467991620),(534,1135007172259405847),(538,1491011),(539,57430728741758966143418408),(543,15053020595190753755202),(545,923326993851793540),(548,932334193106534532),(551,986377388634980484),(553,119860593524899),(574,1022576860013884418400430186569),(585,106390195001530327400816672),(594,72846414577305996894666911),(596,1144046262788145329),(599,1067459227311112365),(616,15495814512753783824410),(619,1148524020469334175),(636,122408425186410819356295234),(653,824256600089026713),(672,222108060508226),(673,2596462902913983667603504900849696),(674,15436906723),(679,911162558709686618665165127717),(680,881489781753175890966942031940),(685,12544812900801583775764),(688,9335106449725394895010),(690,102767107193252800906035220),(709,2596462894449547390760259313467414),(714,1639371844329504812),(715,1639370194458083372),(716,186923755470921),(717,1139543210634682525),(722,1080994217999302828),(726,1648379043718479918),(727,1648386740299874350),(733,1080995317645164718),(734,1053947328648847525),(736,72846414577305998303969440),(747,77078356138430072930943138),(752,14093889002892771967038),(758,15790962431128886853682),(762,35062243113862742071738376),(773,1819523526945357882),(777,77077654900915705845399702),(790,2596462899286320620911296640319520),(791,453140762957696622206195621913),(801,14351864145614343290884),(802,194071587684372),(803,14499438098204019703812),(804,70729281737447254007193745),(805,14647012050793696116740),(806,124823546369709808344530963),(807,14942159955973048942596),(808,3318039),(809,15089733908562725355524),(810,11274879016),(811,125733007899171268701061152),(812,849265253923603832262216835094),(813,1932109117636927558),(814,11843386218203490943024),(815,15237560108917600305202),(817,3318025),(818,3350793),(821,3350799),(822,3481873),(823,15384809751750262292499),(824,15827531609519291531283),(825,14499618255385133416482),(826,14352044320389790793794),(828,3186967),(830,3252503),(831,139104060145843),(834,3449113),(836,3514649),(837,3547417),(840,3318043),(841,3350811),(842,1855527031841275912),(843,3383583),(844,19608161693956502159775958209858347030),(845,3514655),(846,3547423),(847,3350817),(848,231981141728482844655400983932343267865469223761395716),(854,2892073),(855,9371765743541136334889),(857,3547433),(858,14499618272979467206722),(859,14610298719827390726178),(860,14794766178158820032578),(861,14905446625006743552034),(862,15089914065743839068194),(863,14942340130748496445506),(865,2531609),(868,3547445),(869,2548009),(871,3137847),(874,3547447),(875,5172640917321664286065308053291161),(876,15237560095721850101786),(879,3350845),(880,80273342496803),(886,3547457),(887,3252551),(888,2028429149014349121198275170451460),(889,77077655076553892289593503),(890,3285317),(892,3318097),(896,869295345343258784),(897,8412535051706494820393),(898,3514697),(900,224307083763778),(901,15385134061507276718130),(902,4280131069392286416916),(903,2596462902913983753174096978362418),(904,15938536383718563266610),(905,3318109),(906,756685010740740136),(907,8634103167071704154212),(910,869295345141809302),(911,3449173),(913,1544778657552711688),(915,1253443),(917,1148557005482770607),(919,3514711),(921,900800198816596040),(922,864771401797632064),(925,138548264091780),(927,12950091770787864870978),(928,1143994578694602878),(933,3514721),(934,1080944183911415920),(936,80273342496854),(937,819735405523927094),(939,76473192180267822683013265),(940,1040435979809603759),(944,269902968788186869195566759980),(946,126453636186244),(951,15436881944),(952,3481969),(953,684627416702812184),(956,70729281737445604739776657),(957,1008886589873487968),(958,810728206269186100),(959,8634116662475879710870),(960,111225898279995990119817257),(961,279804976653788186214161260582),(962,38387896309796549140422687),(963,7221300425027028185613078895075348),(964,7084373967159050666048),(965,107598678076771386821877801),(966,126034243243405744561102889),(967,3137893),(968,28135200106132086874089517689335148245979349696516),(1001,28135200106132086874089517689335148249828580032518),(1020,8412530547011919970441),(1032,711649014467035166),(1037,1139511323186667668),(1056,767558490878640635589368889375),(1057,1148524020133838998),(1058,130870573684138970530070550),(1071,9335178533160573698252),(1082,77078356052838589796892830),(1096,1144039663100477509),(1108,316951037510550711912844738592),(1109,824258248953725061),(1121,63777589254200074196631684),(1133,7379517371482253041727),(1135,287228385649131817761157406740),(1136,1040432131183288470),(1137,11400610314489684574244),(1139,1148524019664150688),(1141,15369306152),(1142,12580931673594418855944),(1143,58035006949893827085934615),(1145,869295345209041056),(1147,1540278905813262361),(1148,93093892567155380354195476),(1149,77078356106882334879662240),(1194,1017928977325973682),(1195,2892057),(1196,104465887043734),(1197,9408893426020367302818),(1198,3416421),(1199,232759024105024499357919133704),(1200,1387141674270367769),(1201,869294245831483545),(1202,3383639),(1203,2810185),(1204,3383607),(1205,35665599322623819349434390),(1206,84628017358724685541613588),(1207,26296719373020321737318425),(1208,1265576372786094102),(1209,1540282755446104086),(1210,93694961032856553415680031),(1211,1031424932129874068),(1212,3383679),(1213,2596462901704172359219746791940118),(1214,4722938487854835621919),(1215,1062970470419120180),(1216,8633945526239057166495),(1217,115461676610744119624187966),(1218,10268442696),(1219,6443040792),(1220,140204712886460),(1221,2810197),(1222,2629941),(1223,732915818180908952998807633928),(1224,1148557007965921461),(1225,2892119),(1226,2596462902913983726151949458571296),(1227,106390194929469984247906335),(1228,96721112801902981483528240),(1229,2548021),(1230,1148518521434792086),(1231,1148518522240098454),(1232,3416405),(1233,2892117),(1234,29319919527915765629190164),(1235,83569595187224),(1236,12987079838376353341469),(1237,316948316947827721182829396000),(1238,2892097),(1239,11843386209406458396704),(1240,2596388618047743710802222395031584),(1241,85772108734599),(1242,140204713017532),(1243,115457138711704185023766583),(1244,2810177),(1245,7121168378863580069916),(1246,118476722705714804257079302),(1247,2629943),(1248,75867068865325044331724948),(1249,8633945523490613698722),(1250,98966314745908),(1251,1085473625686220960),(1252,13134635787013820284964),(1253,35061357796265038090485780),(1254,2150158270771006118241827568320546),(1255,103366241001619),(1256,96721039014926686376820768),(1257,1139548159443738805),(1258,1535797298431975494),(1259,1040455766186188839),(1260,70728912771027388083650708),(1261,7047444454062500708488),(1262,1139548159443640477),(1263,316948316947818711231037153302),(1264,76473192157747075364536482),(1265,96721112801902981215027232),(1266,6198831174628346757150),(1267,106692426240241958711066656),(1268,2596388618047743710802222126596128),(1269,9371635123209427206198),(1270,3416373),(1271,84931318742799567664070676),(1272,2793781),(1273,103065206019002957306298388),(1274,35061357778248990112120852),(1275,2509049958240404930580),(1276,10268360776),(1277,7084401004151521427520),(1278,2924885),(1279,4280099542543613853716),(1280,12581255972354706243616),(1281,1139510223473713300),(1282,855784546259771542),(1283,9408893424920318804130),(1284,1265555480655724552),(1285,2596428234244067602451461721817108),(1286,3514709),(1287,2509009424744045641748),(1288,6641553030194527731764),(1289,139102986403949),(1290,115457138711701986202050622),(1291,103366241173637),(1292,139104999669853),(1293,1139548159779184797),(1294,1387138925356941337),(1295,1139516820409262233),(1296,93696436785893249061896230),(1297,2793769),(1298,2531625),(1299,1026924081684324520),(1300,2596309380212937369259317381038088),(1301,1144037465621381275),(1302,711652310518341665),(1303,3449175),(1304,3137879),(1305,792320315454780923692997541919),(1306,3449161),(1307,316941969976585266140140830728),(1308,140204713033950),(1309,5608458756888971116553),(1310,1260140484443277427039725808427555305501638662),(1311,626468390451434466762393141408),(1312,9335106447525834768546),(1313,3449129),(1314,626468388717354948293882445958),(1315,93091568025198314727579684),(1316,9334921795541790883988),(1317,100617461989524),(1318,1540300898059345990),(1319,1535771458297954312),(1320,93696104730989123407880230),(1321,11437553318590417379366),(1322,316948316947818711232647782429),(1323,564567155771003225575670390932),(1324,1148555360108077278),(1325,93091568025198314593337373),(1326,15827882929327721644112),(1327,1139540462862344349),(1328,103669742715787666243502102),(1329,46528132059935673195727900063236825096),(1330,115461676898979994475085918),(1331,89464237146016167670128678),(1332,8633900483645847994530),(1333,1139511323186667653),(1334,186923486715933),(1335,13134536697924198768681),(1336,1026930679088717888),(1337,12581255972354840559648),(1338,1540282755446259767),(1339,1148557008569901229),(1340,21270000853023623231395072899421569044),(1341,38690312137562603045568544),(1342,93694961032856003525468185),(1343,1148555905367113890),(1344,2695465),(1345,15975132587005468377096),(1346,1148557008301367453),(1347,106390158108042180115562513),(1348,103669742742809814099181590),(1349,98966515687445),(1350,869299194304913565),(1351,106115489980583),(1352,12544920962998284853268),(1353,84626873593025476285349905),(1354,12101392913613734617113),(1355,1026930678283411508),(1356,89464237146016167200342024),(1357,1026930678417629238),(1358,12101573072442572177416),(1359,103366375415972),(1360,1148557009375060127),(1361,129204898652212),(1362,7084401004151520624668),(1363,1031427681043259565),(1364,84628017358724686950957081),(1365,14610298737421724516418),(1366,76169411045732989051043988),(1367,89464680070542517336350758),(1368,3023201),(1369,316946806196395083316383318048),(1370,1477236208484032582),(1371,9408965509455546138830),(1372,139100369068205),(1373,900805692213108757),(1374,378845318026522395207176364067),(1375,103366375415941),(1376,7379454324941129851014),(1377,99517749108884),(1378,11363446580124630417433),(1379,3481929),(1380,9408965504505260466354),(1381,180877447954452),(1382,66497856775238581375606917),(1383,39881383643391652943156546327947608200),(1384,115457138711701986000486451),(1385,2793753),(1386,35061320884749296143089684),(1387,1531287651490570308),(1388,3481897),(1389,2433305),(1390,26296719373020322945351702),(1391,15975132598552018321433),(1392,35062243221952981620670484),(1393,15369502784),(1394,864791195288018969),(1395,170981843501076),(1396,2629913),(1397,2596309379608474459447054118862868),(1398,1148557008301318303),(1399,140204713033918),(1400,316941969976562748141802356758),(1401,2474746160557239742375901513793556),(1402,864783493203697717),(1403,1855538577183154246),(1404,138548934877277),(1405,16174710836),(1406,12080513076),(1407,77078356106880135856562338),(1408,2810153),(1409,21270224038767098058501290139312193567),(1410,4722803376017522294813),(1411,720660062951104521),(1412,2596462902913983739669896105803824),(1413,229254953140292),(1414,1035927980457254935),(1415,115457138711704184554004511),(1416,855784546461016217),(1417,15347943297296510517256),(1418,180756172468212224497425784852),(1419,89463204128345290686382105),(1420,8633945525139679756445),(1421,68009641239055374371422353),(1422,139654889455711),(1423,792320314347832162433081147423),(1424,93091568025198314727579668),(1425,3481957),(1426,846776246755106969),(1427,89620802109591),(1428,70729281746451704482889873),(1429,819740897712480277),(1430,9335178527110575071410),(1431,702645114888167556),(1432,792320313167227029817275965465),(1433,631425893227742222419611631776),(1434,77077654945957199006138513),(1435,1080994217999442085),(1436,626468389160139863604185006239),(1437,126034796609696959604080660),(1438,8633945524589118611601),(1439,138001327235220),(1440,1531287651758972948),(1441,186923755315220),(1442,1144019871287582878),(1443,86871620378757),(1444,767561212105432901075004178454),(1445,35667591746645609616162836),(1446,900799093062967305),(1447,869298644079460514),(1448,1148555359033999519),(1449,229255959576596),(1450,138553767559237),(1451,16174809152),(1452,12544925484194460500036),(1453,626473226597619456475192107196),(1454,140204712902846),(1455,1925308),(1456,58337533809459526922158240),(1457,9335079442970970595496),(1458,12101573059248096681992),(1459,12101424440460393652241),(1460,1040432131183132807),(1461,8855256897381701705751),(1462,628942455813065196065067876502),(1463,1031423832416788613),(1464,100617462079638),(1465,1387212592770359321),(1466,626473528607483721824894992534),(1467,8633945523490613641361),(1468,7674638256168252833801),(1469,4279973426360884559880),(1470,49185655021042703056313800303269191716),(1471,77077654900917355112841366),(1472,19608161693956502159789485501414875158),(1473,8855301943827497287845),(1474,628944269201794618008427217044),(1475,8855121781692070961176),(1476,1148524020133961878),(1477,123314603042287727034376258),(1478,344405636788797412577180640848649682845841),(1479,8782439355753114084132037842903048),(1480,8762317899815142854313869935247392),(1481,792320314938127971692275114016),(1482,1657395039200698416),(1483,1333096279248805923),(1484,123314344747336098625716290),(1485,7121280982050014674960),(1486,12544308441011959635988),(1487,38690312232140944267788320),(1488,93696104730989123407626259),(1489,869295345343127702),(1490,1032478869355459474338089574450),(1491,12987084358469326430240),(1492,139100838273117),(1493,869299739899117598),(1494,38689906309194081282293780),(1495,66797874422662020945149972),(1496,62871780364728738858016908),(1497,7084274891259944075280),(1498,1148557009979285692),(1499,981897982156210240),(1500,2341916595807593856818469320878953530625492139188869759010),(1501,12101519019901194674201),(1502,767558489734897463723628347399),(1503,1144034165945630846),(1504,186931808731156),(1505,1603406819454976035),(1506,84627500849882925092773910),(1507,103366375415845),(1508,33853944744784538091667500),(1509,103366375415956),(1510,1148557008100057247),(1511,76776124449311196661997694),(1512,1603345246199783460),(1513,1333096278778994696),(1514,10330428905398617710597),(1515,106115557138460),(1516,1139516820879220884),(1517,93696104897625608222597142),(1518,1139516820879220900),(1519,17614096554156082120528953502209196036),(1520,139102986404019),(1521,9335043396581295685780),(1522,14093889002893308944478),(1523,990891432280416320),(1524,13134604257418382180403),(1525,107598678045244541840760900),(1526,1031427681311695017),(1527,7748752017072907259828267026866208),(1528,8523251546600273993878),(1529,89464237146013418421166085),(1530,138663793022593127563430887432),(1531,106115557138606),(1532,115459463005963822713192542),(1533,13134824938198639878212),(1534,1878064822462586957),(1535,1603345246199783492),(1536,115457138711701987074228283),(1537,1148557009375109293),(1538,626468390451380419718842482850),(1539,119860593524822),(1540,316941969976531219095985848328),(1541,285858029665075747798547987225455432566445403292401698),(1542,76473782543651420071747788),(1543,15772401790),(1544,11843061914494528815112),(1545,124826313813715363648225342),(1546,9334912789443322961955),(1547,8412562074958963245224),(1548,2596309380212937369254368706199560),(1549,626473226634512921529914081442),(1550,76472970666211053145210915),(1551,9334908285843695542307),(1552,15385733114479583731780),(1553,12617949347),(1554,631425893486019157450353451170),(1555,8154186043692512592004),(1556,76473413554722899578216613),(1557,15348127970173423058976),(1558,4722803383714103681053),(1559,106115020120092),(1560,68915892976486918512214032),(1561,1080983771162443888),(1562,9335178522162772680869),(1563,1135039056150536257),(1564,1135039060378656865),(1565,123314455468334038047637570),(1566,76473782282416794570039350),(1567,6510264345),(1568,1148555360107618463),(1569,631425893227737713322426171554),(1570,1040432131183337631),(1571,2596462899286431301372439825743903),(1572,196270610939972),(1573,16175071384),(1574,16174030873),(1575,76473782453559625508921365),(1576,7674638256168252850309),(1577,855784546461147305),(1578,14631461015),(1579,9334917296341484306460),(1580,12618104422856248451103),(1581,104465886920727),(1582,846776247694631065),(1583,77078356106902126089117858),(1584,11437508280944943357974),(1585,13490257960),(1586,77078245453459832895422638),(1587,15089733919009159684102),(1588,981897982155882520),(1589,5131927531405302619511614189223971),(1590,77078356079859637603967011),(1591,1126024166287753362),(1592,2576158204041620501122898236514326),(1593,76473450475217251263070368),(1594,15680308985535211896880),(1595,124825059254943575884357657),(1596,316948316947827721182829084694),(1597,76473782516625421978943650),(1598,316943179013094352410827292680),(1599,316946806196395083315376554001),(1600,66800272823696961349910685),(1601,8412530547011919970436),(1602,9334921799940239065116),(1603,309054983652800006856400870547644104096213527242833954),(1604,115457138711701987544252478),(1605,815249400700018821),(1606,1139540463332106397),(1607,1130509621624430752),(1608,1468218013576126470),(1609,7415883882397035733027),(1610,1876003),(1611,1384483),(1612,1400684361607208982),(1613,28412966773666577981546527),(1614,8449433044006854647843),(1615,76472970666211053145391139)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566788,get4 s2566788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18bc42784ef0115 0x20f464f80e30f8a 0x9c460e800d18d6 0xcbc1ac8831180a) (w 0x2afc636886907a2 0x3054520830b061a 0x325417181e310b6 0xae41a38aea8117)) (q (w 0x1fac41e81a50c7a 0x2afc535835d06fa 0x77c05f80b70dc2 0x218460f883101da) (w 0x256464e87c50ae2 0x8ac42b43598116 0x216c1ac83d1948a 0x307c171832b03be))) (q (q (w 0x317c43443598116 0xd6642d81e306b2 0x213a052c4850149 0x131426087c50c5e) (w 0xd6462188691062 0x22c60f885b03c6 0x2f4c56d8a628c5f 0x310c418834700d2)) (q (w 0x307c42d81e306b2 0x20f431788470116 0x77c1e84359834a 0x307c42d82e30656) (w 0xd6441e43d18116 0x2afc535837d0fd6 0x2dc09d86e10f8a 0x22c4ac81df07a2)))) (q (q (q (w 0xa613980288117 0x30621acc3b318a5 0xade1a38063056e 0x1552045c08b10c9) (w 0x7ac0f283d18812 0x1b8607288aa8c5f 0x29164ae858f1785 0x138428181971759)) (q (w 0x2b6e031813694c7 0x2bae423862f10a5 0x2f4e27585a50c2d 0xc8260ac56d10ad) (w 0x25a4425860301f2 0x211c03482450d52 0x7a40f3833f182a 0x1f14045883903ca))) (q (q (w 0x325c4184c198986 0x298425e4c199832 0x305660a884694c3 0x1b4456c824500d2) (w 0x79c19f80f90642 0x325c41881e503d2 0x307604588390c06 0x40c27f809902f1)) (q (w 0x7040eb880f0f46 0xfbc1fb83910322 0x213c045883906fa 0x215a04cc2a91832) (w 0xae443087a38ad6 0x9145cb8099107a 0x1b443698ad90d36 0x325c41881e503ce))))) (q (q (q (q (w 0x211a04ccc1d0f8a 0xfc234dcc93157a 0x20f41be88478382 0x40c1c8880f0d36) (w 0x79c04c83210246 0x180c64b883103d2 0x30743e2808b1072 0x78c0e08b388133)) (q (w 0x3012091c37d10b6 0x183431a86d70532 0xeac1f788691572 0xdf442d81e30722) (w 0xcec41e8123101e 0x20c404588390132 0x1a6e60e87c5192e 0x13fc34d8c990649))) (q (q (w 0x20f4091880f0206 0x30743e280990676 0x20e40f481e70c06 0x20c460c884f0116) (w 0x2bba045c84b192e 0xdb45f640998b62 0x22e04588648247 0x284a192c19d132d)) (q (w 0xa042d2436d86ba 0x137c24945b188ce 0x15b42b48aea8927 0x181432f875510ae) (w 0x20d42fe81eb03d2 0x32545e141eb8116 0x1b5e4fe85988d37 0x35430c83830fd5)))) (q (q (q (w 0x28342cc84b309b2 0x17f431784090eb6 0x214a317c08b106a 0x21940f5862f192a) (w 0x163c34d462f982a 0x257417f835d0c2e 0x7ac5cb86ab13da 0xd043d188610572)) (q (w 0x18bc41e8c971062 0x20d42fe81e503d2 0x18620f2c8650116 0x181c38541eb89de) (w 0x1a6e2358a4c8c5f 0xedc4da80970ac1 0x16923d1c85b03c6 0x2ed42b487c584ea))) (q (q (w 0x2642b087a307de 0x25c42d81e30c1a 0x21a43018839076e 0x21940f288570bfe) (w 0x1aac52289b483c7 0x1e0c557835d10ca 0x15a42b788531062 0x22c41a81e903ce)) (q (w 0x21840f1883d0bb6 0x215c2ff88690ad6 0x2e441f3408b83ca 0x7960eb83f683c7) (w 0x212a0f3c35d05fd 0x1c9c3e8408b8116 0x15061fe854083d3 0x7a21fec3fd0e11)))))) (q (q (q (q (q (w 0xd5c0f4470991ee 0x74e0e98b1a86af 0x1932393c57f1875 0x180c420464d8186) (w 0x1e2e2fd878a8f47 0x3d21c7c60d071d 0x18345da40f5867e 0x49e30181268fa3)) (q (w 0x2d4a3f5c3391551 0x15fc3b0480f8bfa 0x20c62fc8bfc8ec3 0x311a41ac8551861) (w 0x2b540f448398342 0xade0d682b6907b 0x1e1a420c37b1901 0x142c23e47878bf6))) (q (q (w 0x212e31d8b9088fb 0x582427c33f171d 0x1164418416189fa 0x20e631f88389063) (w 0x11f204bc3c7012d 0x18fc0b0447d8912 0x214e1038bdc82c3 0x215e002800d184d)) (q (w 0x1646338b990959 0x10ac217848f090e 0x137c21f485b8116 0x28ec3ea486189b6) (w 0x16c40b74865969a 0xff432f45b18c3a 0x23de101830290d3 0x10244cbca4f0959)))) (q (q (q (w 0x1bc604586f09427 0x12c451dc9f105f9 0x185430b84d906ba 0x1c0de8156948b) (w 0x9e4109816d02de 0x280e2f88a02949f 0x2aa630784e913b9 0x16642598c6710c1)) (q (w 0x4c255ec08b0bfa 0x3943c44ad592e2 0x2c6e07c813295d7 0x17da38bc9310e2d) (w 0x13ac38b4b398c1a 0x13bc2d84b8f89ce 0x90c4164b918706 0x228c3f288bd12a6))) (q (q (w 0x2e5e14685ae8487 0x22c321867701b1 0x29d4236843081b3 0x13fc48e4431882e) (w 0x13f441746778a06 0x12f233bc677103e 0x24225ccc1030a1a 0x3625dac49b092e)) (q (w 0x2f0e07c80ff020a 0x2fb6142828d0ba1 0x1e1a5fec3bd16a1 0x30563648c0592ba) (w 0xc7c18e803b0211 0xc1e18385e09833 0x154c22e85931399 0x106a22ec08b0aaa))))) (q (q (q (q (w 0x12840054c1d8df6 0x66c09a4c1f8946 0x11642964c2781e6 0x22c1474c318a62) (w 0x2ee60458bb8851f 0x28f23e9c08b0fa5 0x22c1354a3d8116 0x190e045864284d7)) (q (w 0x191a001c08b0005 0x22c32946478116 0x192e045864a8ca7 0x1aea327c08b0c9d) (w 0x22c35e46bb8116 0x1ade04586b68d7b 0x94a339c08b0ce5 0x22c60542538116))) (q (q (w 0x273604589cc9817 0x2f7a155c08b0555 0x22c6434bdf8116 0x1e4604587909877) (w 0x1472045c08b18cd 0xe8c5984c4789a6 0x2b462f28ad09663 0x11bc35a87630b59)) (q (w 0x16042988c310b8e 0x14ba3b1c28903d2 0x171c2d486bd10c2 0xa242c0863f056a) (w 0x317e2ba892c8a5f 0x1d8c1f24c678ade 0x1b1c4f6874b0dca 0x140c50a85e10342)))) (q (q (q (w 0x2eb23b1c3a30c7e 0x16a449e4c6b90c2 0x15e42b78c6b18db 0x160414482690d7a) (w 0xc140f486090bc2 0xd0c1a080470ec6 0x177456881a114f2 0xe8c31f85030c56)) (q (w 0x24f424a890284d3 0x15bc2bd863f1362 0xd0402382690af2 0x177456881a114f2) (w 0xe8c31f85030c56 0x193c353821c84d3 0x2cc44c682fe8ec7 0xe43294b318686))) (q (q (w 0x56c061817502ee 0xe40bb40c381a2 0x22c01cc14f02ea 0x10fc34980c3018e) (w 0x14b42988c3108de 0x1d2c37186970b02 0xd0402340c38dd6 0x2bc058817481a3)) (q (w 0x15e42b7893c8163 0x1a4401c864e82b7 0xad43a786bb0d3a 0x31c06b815b0a5e) (w 0x28542c081a101aa 0xa240f4862b0c12 0x18fc28183a30bc2 0x7a406880c307ca))))))) (q (q (q (q (q (q (w 0x2b440d08b31031a 0x18242ee8a150bc2 0xe8c31f85030c56 0x26841ab403984d2) (w 0xbe41f186e50186 0x18ac30482690072 0xe8c2f081a1142a 0x244a01cc63f0a06)) (q (w 0xe42ff80c38ade 0xa2606787cc84d3 0x15a448881fd10f1 0x9a4068818d1226) (w 0x2b4401c85db0bfe 0x684281863f0746 0x14c424a893c8073 0x15e43cc874b0a06))) (q (q (w 0x1bb41f180d10ade 0x6841d180390f36 0x15ec2b789030c7e 0x1e6c37683e301a2) (w 0x18fc0d083a30072 0xb40ab816c8073 0x1982017c007005e 0x1be03781578c86)) (q (w 0x636102864f0d45 0x81645f8a391179 0xc1a134c50b0bc1 0x12542e842f9892a) (w 0x13dc26d8bac87c7 0x176e27e85e08a5f 0x198630180f915a9 0x19044a846938196)))) (q (q (q (w 0x18fc49346a39256 0x1dea351c6a30c7a 0x249400a800b0022 0x31ae329843e9663) (w 0x103c057803d08d6 0x12e425e85290046 0x28bc3a584b1095a 0x1e4c3ca87991342)) (q (w 0x32062ff84fd0bf2 0x321e24384170855 0x324e269848318d1 0x2644232804f15de) (w 0x1f1c612837d136a 0x2d72027cc030fc2 0x26442328aef1926 0x13ca612c37d136a))) (q (q (w 0x18341be884116b6 0x9d4027899108ca 0x29dc1be89b504f6 0x30943f087c712b6) (w 0x2d2c05f8312809f 0x139c3ec84ff0bf2 0x13643018103009e 0x9ec1db87cd1322)) (q (w 0xef43e1837d136a 0x30944ad8a770fb6 0x13e3eb87e10f8e 0x5b60b6817b02dd) (w 0x185c30e860f09e5 0x2d6e0fe830282f7 0x8c63f182310fa9 0x3096140827f02dd))))) (q (q (q (q (w 0x324e20c808b07f9 0x2b524dec6471379 0xe3264ac19b01e6 0x36212fc25504be) (w 0x13dc555438d815e 0x88c5344c9789f6 0x3276198832d14d3 0x29a61988a690c25)) (q (w 0x296e2fe836514b5 0xc7a64fc40718d5 0xb64301833901f2 0x161c2c686169943) (w 0x10cc54082489947 0x11602283fe994b 0xc7a1ffc1fd0491 0x106a583c249160e))) (q (q (w 0x2d7a377caab0dde 0x33c09943eb87d6 0x329e345813296bf 0xcb2654ca5d0ee9) (w 0x328a1d8c32b0762 0x32ae130894917ee 0xcaa656c38309e5 0x92410b81fd1546)) (q (w 0x32ac44f4aa3848e 0x24ec2b78883068a 0x201c06482fc995f 0x227c1ae838303fa) (w 0x27b44a48cab1946 0xaa46578aa30d56 0x11442b4871707d6 0x220c034844d088e)))) (q (q (q (w 0x326483893b0ade 0xb641248a2505fd 0xd741f5c5fb03fa 0x25246558ca3113e) (w 0x1a406488b9067e 0x15a42b787171106 0x114422684470552 0x24ec2b689071276)) (q (w 0x28963298c1c8193 0x113422380c918d1 0x163430a40c988a2 0x25246518cad0b0e) (w 0x32422884470986 0x307607081428193 0x11a656c0ff0979 0x3e42c54caf801e))) (q (q (w 0xb4a2c5c4fd0362 0x324130825b0ad6 0x26341f040c98ade 0xb4e08783ce84c3) (w 0x1b24c6c6530df5 0x6c44f4415782ae 0x6c41f34cb1868e 0x326064893a9967)) (q (w 0x1da265ac0690491 0x2ec20f4cb78d7a 0x2c5e1a38b169973 0x2b7a48bc4fd122d) (w 0x14b44ca874f0bd2 0x32ee2c88ab2932b 0x13ca65ec64f0d4d 0x32fe22884470a3e)))))) (q (q (q (q (q (w 0x249426182e70fc1 0x1364173ca0d197e 0x130c2794cbf900e 0x1b1a228c451088e) (w 0x7f406a82fd05ce 0x15b44418931120e 0x201c26c856f0ad2 0xdf41ae889f1276)) (q (w 0x163465186150706 0x1f82173c9490b0e 0xe0c44f8451068a 0x25246558ca30c2a) (w 0x220c17385870b1a 0x14a2173c93b0ade 0x24ea228c49509fa 0x24ea441c8830ade))) (q (q (w 0x24ea4a2c9450ad6 0x13d46584cab8ada 0x25245778a390722 0x125432082b90b12) (w 0xb9c4688883128a 0x2a8a660ccab120e 0x32c41c8884b0d66 0xae42c584fd1172)) (q (w 0x1a41a384950c82 0x1ba40f1484b8362 0x78e3208ad90d66 0x212e483884b187d) (w 0x24c4551c5691275 0x220c660894d1096 0x251465582e711a2 0xbe01782129097)))) (q (q (q (w 0x18540c48167014d 0x16345778a39136a 0x252406485870b12 0x6ac3dc8829100e) (w 0x6260c881b30342 0xe4427a835d1361 0x16245778a39136a 0x190444182b90b0e)) (q (w 0x241c24a82e711a2 0x6244a489451956 0x16fc2238cab094e 0x2344226851f128a) (w 0x2abc44f418985ce 0x43c1988959042e 0xe741d188b91052 0x220c17388d10722))) (q (q (w 0x253442587e1128a 0x245c4f445898312 0x78c32089310b12 0x241c24a8189129a) (w 0x251444182b91956 0x16220f1c2e711a2 0x14c44d8874f0d66 0x241c24a86410572)) (q (w 0xd7449889451956 0x22e41a0889f182e 0x24ec2b481e30676 0x8dc12d82e711a2) (w 0x6244a689171106 0x164c2c889cc8313 0x17e45bc8a1283c7 0x328c30a84d902ce))))) (q (q (q (q (w 0x129c06485870b1a 0x113428f85bf088e 0x25146558907092a 0x201c0d987b90322) (w 0xb9c46881890356 0x32655189311292 0x13bc1f48cbf0dd5 0x1634651861506ba)) (q (w 0x23444a282b90b0e 0x3244928caf05ce 0x241c4a48883046e 0x18520c4c9311956) (w 0x18f44a48c0f0a6a 0x23442c3858d0312 0x324492894505ce 0x30441f441899546))) (q (q (w 0x1634277861484b7 0x69440389490b0e 0x249417388d10312 0x130c3f041898192) (w 0x32606489250312 0x6260fe85fb05fd 0xb9e0678409101d 0xac60fc82b10491)) (q (w 0x111e07880c10265 0x11360ff84110aa9 0x174a2c3c3971801 0x12e22c4c5911062) (w 0x16a42e8458d88d6 0x1adc10d864a8f73 0x3c407b86528fc3 0x20a602e864a900f)))) (q (q (q (w 0x174a425c6730d49 0xe5c35d488388b2 0xed41fa489f8742 0x23462778a5e9173) (w 0x1e8a03bc0771839 0x13fc483c10312e6 0x24962458860922f 0xe641eb84931399)) (q (w 0x24ee10d864e9263 0x4ca4a2c1f90d75 0x17424a4c05501ee 0x2f32236c47908da) (w 0x5741f0494d8a2a 0x26364c68c9082bb 0x25024f4c89f04d1 0x2484401893f150a))) (q (q (w 0x103c5f584ac94bf 0x1ae439c84e49547 0x10fc20784ac8d73 0xdf462b4b7990c2) (w 0x20b41da895897d7 0x882600c8bd11aa 0xa161228249050a 0x912607c80710c1)) (q (w 0x15425f8c11807e 0xdf45b14c1d81ee 0x32461de8b5c98af 0x2082651c6050c4d) (w 0x1bc2655c1bb03aa 0x5f2658c01f084e 0x4cc239801f084e 0x116c25e80a1097e)))))))) (q (q (q (q (q (q (q (w 0x22920bec4b10966 0x20544518897129a 0x32fe1b282fc884f 0x94e1b582530db9) (w 0xbf236ec40f15ad 0x2b4256bc3630402 0x2a143f24ad187ae 0x1f2c3ec87e70f82)) (q (w 0xcbc0f78b7e950b 0x1dea660c0c905c6 0x2b0c661c22d01ba 0xb8c660832f1916) (w 0x295a660c9211256 0x106a662c0e306f6 0x38c40d441b887a 0x102c20b8c6a998f))) (q (q (w 0x332e1be83f69993 0x33364068cc7117d 0x1f9a1a6c34d0cbd 0x13e3e587e5009e) (w 0x331640581cd1989 0x22f2667c3b70659 0x2dd2668c9531712 0x29941f84b758192)) (q (w 0x2fe41964a658c32 0x7bc1324cd38c0a 0xcb419783ad0766 0x163c5fd4cd58192) (w 0x31aa5fdc61d17c6 0x335e06984dd09c6 0x336600d80210491 0x197a66dc2e3065d)))) (q (q (q (w 0x1f9a66ec5850b06 0x11d42e54ccd999a 0x308c5244cdf88d6 0xdf43e688b103b2) (w 0xd8c17e4ce197b2 0x18241d34ce383ee 0x11d4303843e874f 0xdaa672c5e10c56)) (q (w 0x155c3c68ce784de 0x181c32f4ce992ba 0x10242038cc91926 0x21542e04c93818e) (w 0x170606488b31266 0x24ca675c3b507e1 0x324459885518e6 0xb640fb86a099db))) (q (q (w 0x2f643e646a183fa 0xd2c3154cef8f96 0x11ac2984cf18c12 0x91c14685ce99e7) (w 0x25344114cf5855a 0x33de459891f126e 0x19d437a84170825 0x116c27287370e72)) (q (w 0x15062a0865e8827 0x1bd63f98383114d 0x2bbc14d83b7107d 0xab435b47378192) (w 0x117c2cb42ad8566 0x247c27788008567 0x23fc27787fa8b2f 0xe541cf86b68e73))))) (q (q (q (q (w 0x223466d88a6872b 0x12cc22d86f099b7 0xe0c1f84cf98962 0x2f9e5f3889c99f7) (w 0x232a18cc31907c1 0x2f6445f4ced99da 0x13c46194cfd914a 0x33fe40485b109d2)) (q (w 0x201267eccfd12a5 0x3322680c92309de 0x1fa2681c4070832 0xdc60841c38386) (w 0x34165e6882a9823 0x12fc01d80330489 0x117c441403b9822 0xd744cc445f8d72))) (q (q (w 0x11b4265845e9107 0x11b61db8b5c88bf 0x197a4ccc8b31196 0x7bc19542f185e2) (w 0xda417e4c1183e2 0x3fc25f4d0783ee 0xc7c31188689a13 0x21a61db86368c47)) (q (w 0x342e20c8059085d 0x19c2686c1110ef5 0x150207ec14701fa 0x44439d45418c42) (w 0x222c236888c8c43 0x31466b4671914a 0x343e2dc8a3899af 0x28925d0c0ff1741)))) (q (q (q (w 0x256a688c0231a06 0x324132495b8192 0x2606064898084cb 0x1dfa1aac0c906a9) (w 0x3244ec477f8192 0xdde064837693b3 0x2c621b9c0c906e5 0x3245994b198192)) (q (w 0x9de06482769667 0x16f2252c0c90949 0x32450345bd8192 0x2cf60648b3c940f) (w 0x29022b0c0c90ac1 0x3243794a418192 0x2e160648b848de7 0x2dfa57fc0c915fd))) (q (q (w 0x3245944b7f8192 0x184e06486129653 0x28fa005c0c90015 0x3243bc4a3f8192) (w 0x2cd60648b348ef3 0x2dda4f0c0c913c1 0x3240084b778192 0x5606480148023)) (q (w 0x77260dc0c91835 0x3242eb41dd8192 0xa9e06482a68baf 0x272621c0c91885) (w 0x324639409d8192 0x23ee06488fa98e7 0xfb21d7c0c9075d 0x3241b743ed8192)))))) (q (q (q (q (q (w 0x1d5e064875686df 0x31ea324c0c90c91 0x32414d4c7b8192 0x270e06489c28537) (w 0x327260fc0c9183d 0x3245344c9d8192 0x223464888a48193 0xb7c1a64a69902a)) (q (w 0x32460858d0c869b 0x26f60f480af1379 0x344e0e681d90ffd 0xcc23bec00b0ef9) (w 0x4041c64d15822a 0xae42e94d1783d2 0x346e1cc86ba9a33 0x33864948ce1112d))) (q (q (w 0x28fa534ca691145 0x19c44514d1d9846 0x348606e87349a3f 0x348e16b81f50615) (w 0x349666381b7102d 0x1d4a693c2b9129d 0x1cea3a9c00b002a 0x193c4a24d29802a)) (q (w 0x540088764928b 0x6ec4044d2b8016 0x6ec3cf4d2d91a6 0x256a5d9cbb3038a) (w 0x34be1fa83f706f2 0x2d3c698c95b07e1 0x34be69782bf058e 0x444453822519b5)))) (q (q (q (w 0x7243f44cdb914e 0x2d3a655ccab0ffe 0x443be4d338446 0xb1c4ad477d802a) (w 0x204a69ac3f107ee 0x3546894d3792ea 0x25d44584a119422 0x267c2f886369a73)) (q (w 0x2a3269dc10f0792 0x1fcc5d588170dea 0x34f66178a48951b 0xc341aa82e51385) (w 0xd561be8c230626 0x1c5269fc3711385 0xfd238ac00b002a 0x7044dd4d419386))) (q (q (w 0x48c3088bd29377 0xafc55c89c313c2 0x48e1be8ccb138e 0xfdc1f883ad1385) (w 0x15844e188f2938f 0x992479c9c706e2 0x2bfc5e54bd38796 0xa26144888a9a87)) (q (w 0x35163e180cf1029 0x174a6a3c037097d 0x34a26a4c2b50b26 0x1aea694c00b0022) (w 0x225a6a5c35f06c6 0x31a26a6c7d9019e 0x16e42db8c7b09d6 0x18343e38a3916ba))))) (q (q (q (q (w 0x354620c84be9a9f 0x354e0f881ed061d 0x22826aac3cb16b9 0x1f2a6abc7e3019e) (w 0x356654587c101aa 0x356e44c80cf0fb5 0x1ffa6a8c1051aa1 0x1e7a0e1c1cf0386)) (q (w 0x1e823cfc1b7037e 0x1e863cf87e90396 0x21c24f2c9e50fdd 0x32445bf407f80fe) (w 0x324642882070412 0xe145528a0718a5 0xcba552c83f05c6 0x26226aec1ef164e))) (q (q (w 0x3cc0c14d5f86ee 0x26ec0db88189ac3 0x21bc4a688129ac7 0x11b44384d65910e) (w 0x2a7a6b3c88710de 0xefc132420b8416 0xe0c4e343bf878a 0x34fc45c4d6983aa)) (q (w 0x13e02787ce9173 0x26f2477cb8911dd 0x350c44649bd81ae 0x34fe46a88a7107e) (w 0x34fa668ccd11145 0x336e66d888d1a42 0x2d7457784830a39 0x32650380c89a43)))) (q (q (q (w 0x21b269fc4e9176d 0x35ae43787ef198e 0x186a6b6c207153d 0x4400b4c25984a) (w 0x31926b7c00b002a 0x34ec2f882270a32 0x31961e4899f133a 0x23ba595cb2b0f99)) (q (w 0x20ea477c0ed05c6 0x35c60f881ef065e 0x1f0406f80e70ee5 0x32441c3830a9ae7) (w 0xe1e42882e316fe 0x35d640e85991045 0x1b8418780b71a19 0xe1e1718c91070e))) (q (q (w 0x22f2648c515102d 0x137468146218c42 0xd8c10082fe9a1b 0x106020824e9aef) (w 0x16bc5cb839914a1 0x1c560088714972f 0x6323a9c0110ea5 0x9920c6c02506c6)) (q (w 0x10446354d79875a 0x32c40d880c9af7 0xb8c4704d7d817e 0x1f3c67787e491c3) (w 0x201c235843e99df 0x3342988ba71862 0x30c61fd84fd023e 0x35fe0f68bdd10cd))))))) (q (q (q (q (q (q (w 0x271a68ac2251a29 0x2cfc4e948b99172 0xefc50249d386fa 0x14c1274d819482) (w 0x22e60e488b89b07 0x1ce039810d0285 0x992086c58f0aad 0xb1c4c04d858c22)) (q (w 0x361e42383f7058f 0x48a6bcc3b31af1 0xa3410e4d899846 0x327e2058c9e9b17) (w 0x360408981150ef5 0x21444558bcb1586 0x3343294d8185c6 0x44c3b94d8d8182))) (q (q (w 0x29041df8d15140a 0x1f944558bcb1586 0x200a3b9c2e30f8e 0x1f0a455c93f1036) (w 0x16ac3144d8f8ee6 0x18be1fe862e9b23 0x364e28885130ef9 0x17ac5e483690609)) (q (w 0x1c9436489ff0aae 0xda625987211646 0x233449f88591171 0x3540e181429173) (w 0x127c29e4bc9817e 0xa1e14383e0893f 0x30926cac5ab0b99 0xccc1e283bf06ee)))) (q (q (q (w 0xfc22f7c5ef0be6 0xe0c6754c258ac2 0x36660d187aa9b2f 0x366e40181cd18e5) (w 0x362e5288d8b0bc1 0x102464f86530c5d 0x1534378462f8816 0x12cc181845b004a)) (q (w 0x9dc15f8b189b3b 0x36860e68d9f938e 0x368e0f68a4b106d 0x2b0c1b983bf18a5) (w 0x226a6d2c2e3061a 0x368c6d28da78ade 0x205440d882c9b53 0x36066c089289b57))) (q (q (w 0x5a6d4cda91b55 0x25643b981130196 0xefc1048d151622 0x2fc1718ac3061e) (w 0x34562618d588ee7 0x1fa426180cb1b1d 0x2fc6d18d150ee6 0x225c6c088208ee7)) (q (w 0x13f42868da90ee6 0xebc4a94773817e 0x3606171881b1586 0x183427783c718f5) (w 0x360445288a316ba 0x19dc4954d819b46 0xdcc111832b078e 0x36a61718da5061a))))) (q (q (q (q (w 0x228a558cab10ba1 0x13fc40a83c916ba 0x36046d488a5112e 0x281a6c0c4f51b46) (w 0x93e195824f04e6 0x36a640680cb0fcd 0x2fc18a8b8513d6 0x2b0c10483af1b5b)) (q (w 0xf4c05f82e31496 0x34ec40a43af89ea 0x345444b8d3b89fe 0x36041d788a51ab2) (w 0x2fc6d184f50ee6 0x15542bd8b54875f 0xe4431589350bce 0x206c1b982230656))) (q (q (w 0xc344bb85ff1b46 0x2fc52581f505c6 0x24d45aa85548ee7 0x31542228c0c9a2b) (w 0x15e42b785450bee 0xb8c30285e71a2a 0x5c08987e8981b 0x363c1c880cb03be)) (q (w 0x130c6068b0f0c56 0x8240fa89770af6 0x1cbc3cc87731496 0x3b425e872912ba) (w 0x2fc6d1861f170a 0x24a2606c5ff07a6 0x208262ac80b1352 0x5a68ac7e91352)))) (q (q (q (w 0x444085877b1352 0x1ffc06587d89b03 0x20242e383e49b1f 0x363c4d48a2d07b2) (w 0xf142f08d151b02 0x2904111832b0722 0x1dcc6068c550af2 0x1bb44ae87430f32)) (q (w 0x1cc439489650e5e 0x8241ae80ed097a 0xb8c525830d170a 0xebc1e980bf1b46) (w 0xebe6d385ff0c3e 0x1d2c25e8c310971 0x254a2e3c5ff0e5e 0xdcc111832b078e))) (q (q (w 0xf1e171881b061a 0x15142fb80bd0801 0x77c19582270ee7 0x36b41c78b7f140e) (w 0xf1c5258ac30412 0xf4c05f82e312ee 0x2fc6d183af1b4e 0xcac6998734871f)) (q (w 0xb8c08a83bf0226 0x1fa406587c2875f 0x206c1bd88d4945b 0x1cea606c2e3061a) (w 0x1e24088810b17b2 0x2b0c66a8b849863 0x8246184c5585c6 0x2f5c3fa4c319496)))))) (q (q (q (q (q (w 0x31546188cef0196 0xc54171830d181a 0x30c630f80bf1b46 0x369a677c1d51b3d) (w 0x2a9446b4c319862 0x1f3a552c15906f6 0x1fd45bf80cb0f12 0xd645a7478991ae)) (q (w 0x824552878906b3 0xb8c525830d1586 0x13d469d4789817e 0x30c43c48da6954b) (w 0xe3e05f8da3071e 0x35b23c4c45b0d71 0x30c61e283bf06e6 0x19164d484e10c89))) (q (q (w 0x9ae23d85e704d5 0x8245b8810b0c41 0x31746d18a4b06e6 0xb8c18a80e3198e) (w 0x1784266826a98bb 0x5d40bc8b0f074e 0x1a744ae879907ca 0x1cc4394872f0dda)) (q (w 0x36ac5a584bd0336 0x1f9449a88f5163a 0xa0c111832b0722 0x36940fa835d06e6) (w 0x25dc40d8a4b061a 0x187c62e82e31b46 0x10408b426b8bfe 0x88c1958c31052e)))) (q (q (q (w 0x219c020c2e306e6 0x2c7606f83890612 0xcac2fb82231b09 0xefc201873b0802) (w 0x16a422e4d33822a 0x17842f386070b56 0x25743cc8b0f074e 0x1f8c25e87290e5e)) (q (w 0x1f6c3e185790a1a 0x2321d3c5ff03d2 0x1ae433581610136 0x11ec1fc845b087e) (w 0x12cc2f084cd0522 0x1e64097817502f2 0x1cbc345869d1342 0x2d2c25e87310e52))) (q (q (w 0x2362ff850d0336 0x23404dc56f1049 0xc40ef8391074e 0x7d41038d33022e) (w 0x2c7454f820b1846 0x3b413580df01ce 0x31740ac82e3071e 0x230c201895484d7)) (q (w 0x30c406f80e7079e 0xcbc0f7822518aa 0x187c135895916e2 0xf1a135c3d305c6) (w 0xc2402043c79b46 0x88c53f404181be 0x100c200832b0bee 0x117608a83bf0e82))))) (q (q (q (q (w 0x281c335c56f1281 0x45c58ec1df1187 0x10454f820708ba 0x117607380df05c6) (w 0x21ac59383c91821 0x81c5bf445d88ba 0x8941b98741153e 0x11745b8832f03de)) (q (w 0x9ac1e380df01ce 0x1dea135c2e318ba 0x130c408801714c6 0x824087810b0222) (w 0x28c425e43c79496 0x1814412850d161e 0x25dc2ff85450bee 0x45c05e856f05c6))) (q (q (w 0xfe463540bd81da 0x178400f814708f6 0x4bc0ba81790966 0x1a2c34e89a10f32) (w 0x137439887290e5e 0x2345a584bd09c6 0x15bc412850d0336 0xefc1d380bd0062)) (q (w 0x25dc07685ff0722 0x292c0fa82e31586 0x2361c7826b078e 0x88c11389c10ee5) (w 0x2340ef832b017b 0x25dc525830d0412 0xa41df408d85c6 0x290449f40298652)))) (q (q (q (w 0x89e1118227028f 0x2afc5a380290656 0x23405b813b01d2 0x3a2046c26b05c6) (w 0x98c6a98c1105a6 0x234009800904ba 0x23630f826b07a6 0x112432284c31661)) (q (w 0x37400b844f0886 0x327c259401781ca 0x2ec5ba85f684bb 0x82c07482070a8a) (w 0x24fc5208abf153e 0x7bc1128c55002e 0x2344708b71065e 0x9ac171838f0c3e))) (q (q (w 0x2b0c461832a802f 0xc344bb80bd05c6 0x2c74525820905c6 0x2361718da31586) (w 0x39409c824f0e81 0x2f618480b705c6 0x2f40748029022d 0x81c50340bd816e)) (q (w 0x2f455f8a9f0e82 0x89c05b82e30656 0x2f61358017011a 0x100c2008b390e75) (w 0xb8c05e8abf0e82 0x2f600b808d016e 0x2dc002811101d1 0x89e09d80e88273))))))))) (q (q (q (q (q (q (q (q (w 0x2dc09c80bd0012 0x2f600b826b011a 0x93e1868a411559 0xcbc0f788e1028d) (w 0x1d020a3c2e316e2 0x15140648265042a 0x2afc54f820b040e 0x7bc112824f028e)) (q (w 0x23844ac8b71065e 0xf4c1358017017a 0x81c6bc401785c6 0x51e2bd855a817b) (w 0x143425e87291342 0x1cd408a82159032 0x45a131c5ff01da 0x98c6bc81df1a66))) (q (q (w 0x82c22e820705c6 0x37c0718041153e 0x30bc41f404181ce 0x2a7c05e873484c7) (w 0x2dc41978373044a 0x39c131804112b2 0xe3c0ac8c0d01be 0x852020c01705c6)) (q (w 0x2b0c10485ff075e 0x25dc525808d061a 0x27ea046c0ed05c6 0x2afc014832b0446) (w 0x2dc09c811701d2 0xa6171808d15d6 0x2b0c5a78d7918a5 0xd62046c2e3061a)))) (q (q (q (w 0x2afc11340bd85c6 0xa404680b7017a 0x241138d528053 0x992014c0290026) (w 0x81c2a280bb12aa 0x2afc54f820b0e6a 0x2564470824f13f6 0xcbc11281ef16e2)) (q (w 0x35b466a40bb85c6 0xcbc0f780bb017a 0xb8c00b80410052 0x319a00bcda7071e) (w 0x27fa00bc0170bf2 0xc2c18681f5017e 0x10647684b28053 0x2ee1328a7f02a5))) (q (q (w 0x37e2598ad312d9 0x39e27f81a118f1 0x103c35c41398206 0x826289849e82a7) (w 0x82e2cc84951401 0x26844ae8aa319c9 0x34c3a285e70ca6 0x13f46408a7b0c56)) (q (w 0xe7432289a9173e 0x12f210ac1ab09c2 0x5f2111c4fd0cb2 0x1b4c4d086890e5e) (w 0x105c34a42258d9a 0xe24592424f88fa 0x9ae2d0826484c7 0x29020ecc1d90245))))) (q (q (q (q (w 0x211a169c3131aaa 0x15bc49f43299302 0x232c41a882286b3 0xe3e0d581a9032e) (w 0x82a1d3c64b192d 0x23341d7c4e10356 0x240c1e3c93d1006 0xebc45d44019242)) (q (w 0x22b43f988b1114e 0x354c16988748807 0xb4e189837506fa 0x15e4200c56f0801) (w 0x130c189837d04c6 0xb944e183f688f7 0xdf4611830b027e 0xc2e13185790802))) (q (q (w 0xc2a1e3c3c71241 0xc2e633847b0986 0x2d62200c56f1169 0x11ee2fc842113fa) (w 0x10241e3849f8712 0x138c1be847a89c7 0x26d2271c3590812 0x155232cc7d10b4a)) (q (w 0x295234ac5f91892 0x138c48147358c06 0x1662271c5790986 0x13844d487739346) (w 0x352241ac80911a6 0x1d544ae8c3b0eda 0x230e4d18450908f 0x15bc27148e18b32)))) (q (q (q (w 0x24f4270845089c7 0x25564a088031242 0x12cc4d087450ade 0x25de2bc85f90812) (w 0x1cd446283291039 0x1fec47f84e10c8a 0x100432c8977121a 0xc2426185f90af2)) (q (w 0x7b427180bf01c6 0x5c1ac830b040e 0x11444c98a4c83db 0x15d40f68c66840f) (w 0x2fa418f41ed8af6 0x1945638b648613 0x1943da430b8e42 0x3e40c881db025e))) (q (q (w 0x4be42c87dd1a5e 0x10fa194c5f90e19 0x17ac42244e39b1a 0xfc512470d8e4a) (w 0x17c2d587628e6b 0x25e40998d510c52 0x1c9438d868b12ca 0x1cc2422c0f90c06)) (q (w 0x69406f4977994e 0x36224c9c0cb067a 0x268e466837d0392 0x32c23d83891005) (w 0x17a442249c1817e 0xe74077831f0636 0x1b5407c8603067a 0x20944d180ef8e4a)))))) (q (q (q (q (q (w 0x259430182371732 0x264c46648458e36 0x21144a08a5f025e 0x270425987250d16) (w 0x17e43ee8579127a 0x10d42b7851f0812 0x100426381ed002e 0x5e1ac81ed002e)) (q (w 0x240a097ca031435 0x14ec4c841ed8ade 0x5c0f648459b12 0x41463c401798ce) (w 0x138406281ab042a 0x7b627e85f90c06 0x30ea4d1c56f0fb9 0x15ec00b49fb913e))) (q (q (w 0xc9e19384ac802f 0x27f640a83bd0c6d 0x321a00bc0171b4d 0x12b2500c47d0dfa) (w 0x35422a8c5f90aa2 0x15524c5c5991316 0x1c362fc84ad0e1a 0x180c6a8841902d5)) (q (w 0x5ae0b581269407 0xc22504ca090269 0x25fc3aa86d50b1e 0x12f44bd8c770e62) (w 0xc262fc80f90c06 0x29562bc84c3124d 0x298e2df84c30d45 0x130c45883871251)))) (q (q (q (w 0x271e09f89c6870f 0x23244948ce106fa 0x22f2551c4c310a2 0x20ec45888a703b2) (w 0x29541c38a631546 0x76600b856f0fba 0x186407480b716e9 0x35a41718bcb142e)) (q (w 0x24f21c3c37d10a6 0x214e2bc856f0c7a 0x350c59c84e71971 0xb8c49f8941013a) (w 0x131c2b785750a8a 0x276429811d0af6 0x354c074845d065d 0x274009800903de))) (q (q (w 0x276171811d10a6 0x2334091853b070d 0x15bc08e84c7127e 0x35fc41f43878af6) (w 0x100404e838708bb 0x24f204ec01703b2 0x15bc2bc81d98c82 0x235c3708cda870f)) (q (w 0x23405e89c68dc3 0x117449e863b0dc2 0x15e42bd84c7070e 0x274200856f0a3e) (w 0x38c24f408d802e 0x2f62618920813b 0x214c00b43878ade 0x1f744c98a5e88bb))))) (q (q (q (q (w 0x15bc62f85f90812 0x11742b78903070e 0x131a22ec4c1011a 0xe1c22e849f8af6) (w 0x14341d5869888bb 0x7540e48803104a 0x216407c81230322 0x240c3ee892d119a)) (q (w 0x15bc26085750c06 0x2341c3856f1242 0xd52091c35908ba 0x23241aacd2f027e) (w 0x1b8626188511256 0x17e4032c0650419 0x2244406882f0f7e 0x76c29d8991126e))) (q (q (w 0xdf46c481d50392 0x214e2ba856f119a 0x2314486837d1089 0x3e42bd84c710a6) (w 0xd6409186e1009e 0x56a046c08d08ba 0x5c046866b0c76 0x23341be8c2306aa)) (q (w 0xd642b7857903b2 0x147c24f8017011a 0x13fc4fe4017811a 0x5140ba408d89ea) (w 0x2a2c2708ae08247 0x5c6d341458fe2 0x5d610189f6802f 0x12fc28580370ddd)))) (q (q (q (w 0x1a0c3948133097a 0x1e441d0828683b3 0x1b2417e8ad70406 0x203c37287930e4a) (w 0x3652101c5fd0966 0x2fc1944287855e 0x3dc02b813288bb 0x102417382030d06)) (q (w 0xbc438d40578686 0xb9e2fe84b313fe 0x327a178c807087d 0x28340be46e18a16) (w 0x1b0436389650d12 0x1e461df8c9c82fb 0x12f419084730e69 0x15ec4814735897e))) (q (q (w 0x26b41f448458ade 0x6cc15e853310a7 0x17f406a8644938f 0x280c01a8adc93fb) (w 0x27c452d4a558832 0x2a8e16c833514da 0x271a03bc1b700ed 0x24f448187b5092a)) (q (w 0x44c08a873a938f 0x2ab61cd8c9a8227 0x21842564aeb89fe 0x2bae19a8aea963b) (w 0x3282592c5a91399 0x16a45124b278daa 0x14c402d81b49673 0x26845638745153a))))))) (q (q (q (q (q (q (w 0x22c32984b30e42 0x136c4308cc90d3e 0x7a42fe84e109be 0x29ca02dc417092a) (w 0x6d653684e1034e 0x319234fc5fd1395 0xcca064c0c904aa 0x6a458249cb878a)) (q (w 0x5cc36a8a7c8353 0x12c45a58ae10e4a 0x5ce07980cf0bfa 0x258434f840902f9) (w 0xb6430180cf0bfa 0x66c0984a7381f2 0x2a0e541872494fb 0x2f225acc6031169))) (q (q (w 0x17a402b4b7580a6 0x17fc1a180cf0d3e 0x1c941eb8b2680af 0x102453984b301be) (w 0x37e1a180cf0bfa 0x34d2593c4ff1929 0x2c641fb4b7f9632 0x7345bf4b99839a)) (q (w 0xeec15f83f496ff 0x33bc40142bf96fe 0x1f6a5bfc56f10b2 0x2f2e48f8bc98986) (w 0x22b25f4ccab07e1 0xafa606c8b10982 0x106455e42bf839a 0x30c66438c2f956a)))) (q (q (q (w 0x18aa565cacb1539 0xa446054c498bce 0x1e640bc85e108e2 0x1164398872f0d3a) (w 0x13f40b080e7097a 0x17fc1d181a1173e 0x33e401284b281cf 0x17f44f689a10606)) (q (w 0x13fc64c87a282f3 0x12b43058ba488e3 0x14841af86bf0ba6 0xf9c1f085890a46) (w 0x1dc437189a10bfa 0xb6418f86d112d2 0x1b744e64523866a 0x35dc29183930732))) (q (q (w 0xb642fe89ed1342 0xaf41f34523866a 0x40c23842bd8366 0x162632e83e088e3) (w 0x1d8c3cb877117d9 0x1a941ce8a531b16 0xf5c298460b8c8e 0x1b243a1831f0602)) (q (w 0x12f439889650daa 0x340a32ec2d90bfa 0x54c25846dd89b6 0x27b44d08a5b0966) (w 0x103c6bd41538bfa 0x1db45cb85ca8ec7 0x16442078b0b0d9a 0x1da44308b8b087e))))) (q (q (q (q (w 0x5d620881748b97 0xc7a3d1c7710ba5 0xd7c36a87451262 0x1a7c39289a106c6) (w 0x24c616c85fd0966 0xaf2529ca890979 0xaf624d81b3135e 0x80a544cb8b0a61)) (q (w 0x80e2f585e905ce 0xa1a173c2dd0ec6 0x192c21f86b70b22 0xd7c36488f70ca6) (w 0x12cc34f872506c6 0x4ca3b1c7630bfa 0x3dc34187291a8e 0x12cc3c484b0972f))) (q (q (w 0x302e327889e974b 0x17f4180818d1589 0xbc20c6c343019e 0x10ac217849100be) (w 0x327c2598721158e 0x124c1d3405f81e2 0x12c42088c0e85e3 0x1c4c4f443a78966)) (q (w 0x1c4e3c484e50b52 0x1be417e849d0a9d 0x18ac44f83d707b6 0x103c389843d0c0e) (w 0x1e6456b84b30812 0x6b436489a10ee2 0x1ca4396872f034a 0x12f40958ad50e62)))) (q (q (q (w 0x5c1a180cf0bfa 0x54c3b6876287b7 0xad41f4415385ce 0x29e44f6889f0dca) (w 0x13941b281a514b6 0x1044403864f0e7a 0x33c2fe84b30962 0xad607b80f10686)) (q (w 0x163413483d50ba1 0x25944bc87710602 0x1c9438d87210d92 0x16a421c85fd056a) (w 0xf6c07880f702a6 0xad600b80cf0686 0x11dc10f82af0525 0x2b5c25c86bb113e))) (q (q (w 0x193c3648a2f0d4a 0x10443cd87950c8e 0x17a416d82030c4e 0x8dc0a985a9056a) (w 0x3e400b8343019e 0x87e1ed80f701e2 0x2b5c6ce889f0e1d 0x104432784090962)) (q (w 0x12e2149c5fd0966 0xa4c36089650836 0x102420888070df6 0xd0c06785fd0966) (w 0xa4e30380f701e2 0x2b5c47b8c0b0c55 0x1c9438d86c912f2 0xd0c06785fd0526)))))) (q (q (q (q (q (w 0xa4e30380f701e2 0x18b418381ad0939 0x1aec44f82af0b56 0x8042c988e2856b) (w 0x193c38c82b515ae 0x80c2048411100e 0x10ec14985eb05b6 0x3c407b821f087a)) (q (w 0xd0c06785fd07b6 0x33cc526421f802e 0x27fc2f583048527 0x12cc4f882b58bfa) (w 0xb6419a8b4887ab 0xe41b180e687b7 0x106e045886081cf 0x2a1a21cc64118fd))) (q (q (w 0x1a5c0bb443b833e 0x182a0a7c14f0dc6 0x2e2c2d482690d9e 0x5c11b84db10c2) (w 0x5de329839d0c7e 0x2bba134c3931a35 0x350221ec5b90796 0x361c1c083711302)) (q (w 0x13bc6af44778382 0x153e2d089b489cb 0x13a42c6ca071a41 0x191e4da86190b42) (w 0x325210fc63d043d 0x1e2234bc5ff0a1a 0x1b244b046cf88e6 0x12f452983d70e62)))) (q (q (q (w 0x180c1a180cf0cc2 0x1faa1ebc0f905b2 0xd0c0d28a5b0d86 0xd8c4b046c385b2) (w 0xe4c1cc89ed0d7a 0x25ac570868310c2 0x1bee0d8822f09f6 0x2b82129c26d04a5)) (q (w 0x2d4a387c4e1034e 0x4c457086830f12 0x1c660d98a868e27 0x43c03c856f0f69) (w 0x1cf43a187188e7b 0x26f401e84b912ca 0x1cf605f85ff02e2 0x1aec2d582af1071))) (q (q (w 0xd8c1af82f70c9e 0x26a157c0390202 0x1e43d4409b8e7a 0x3b405f809b102e) (w 0x12e44b287430e32 0x26e2ff89bd007a 0x102c305817715cd 0x29d402d845082ef)) (q (w 0x1c6c4d089650e8a 0x321c430852880b7 0x7456387450ca6 0x27dc56587211342) (w 0x3fc08285fd0966 0xcd430184950cba 0x11f41ab825c85ef 0x14c43a287431342))))) (q (q (q (q (w 0x9762fe852f092a 0xe1a297c4c30f99 0x5c06789a309fa 0x19761c389a28c17) (w 0x30ba39ec017019e 0x1ca439689a1158e 0xabc04d47638812 0x10245008763097a)) (q (w 0x35c0638575125a 0x182c00b80cf03d2 0x56c39e84950ade 0x1e43da409b8bfe) (w 0x88c15e80ed161a 0x26c18a8335073a 0x182c05f85ff002e 0x15bc0ad873d0c7e))) (q (q (w 0x1e62bd856f1206 0x147c04dc423098d 0xabc2bd87d4855f 0x5c06780790e7a) (w 0x182e32983fc80f3 0x1a7c579840b0812 0x15ec456473d8bfa 0x1f8c26289089303)) (q (w 0x4c41ee85d293d3 0x14f4078858f090a 0x13bc0de81530c3a 0x200c3458771172e) (w 0xd9439287211342 0x102402b84b306ba 0x24b44748921104a 0xd642fe85750ade)))) (q (q (q (w 0x56c31e80790bfe 0x142c27a80170686 0x54e286865d0a0a 0x15bc49688e9043d) (w 0x19740ad85ff0aea 0x99c4fd415382a6 0x137c26d87910d7e 0xf6422880ed104a)) (q (w 0x26843b18745097a 0x10242598a010e36 0x216445a8575125a 0x5c2fe81e90ade) (w 0x54c24a84fd00f2 0x87e2ff815b0c7a 0x2b5407880f704b9 0x13f410f83430362))) (q (q (w 0x1e42ff801702a6 0x87e422815b0c7a 0xbdc08280ff02ed 0x54c27e84950446) (w 0x1e42ff85fd046e 0x5c19a815b0c7a 0x211410f8315086a 0x26844ae855080f3)) (q (w 0x141c0c1871282a7 0x253441280f30336 0x15bc4a088e91242 0x5de1a180cf0bfa) (w 0x31ec27384eb0ea5 0x18345ae85b71a1e 0x20ec4588205116a 0x1a2c0bb4183917e)))))))) (q (q (q (q (q (q (q (w 0x2adc25984690e4a 0x24b44a084090c1a 0x16fc0c185750ade 0x13d406785fd02b6) (w 0x5c1ac80790cba 0x8160798a7c82ef 0x248410fc94d1049 0x60a12ec56f1282)) (q (w 0x97445f88b11922 0x634266866e84bb 0x102c20484190826 0x259452d84b30976) (w 0x1a0c34089ed1342 0x81441e8ae10bca 0x17f4079819b192a 0x9740c6c343019e))) (q (q (w 0x5c11b865d02ee 0x3220bbc07906b2 0x11142c640c9821e 0x1364610885f0716) (w 0x6841ec820b0e8a 0x125430680c9104a 0x216440184090c82 0x24b40ad87dd1282)) (q (w 0x147c2bc85750ade 0x56432083c68193 0x15bc064892d02b6 0x147c1e985790aea) (w 0x147c211817f0802 0x211403c835902ee 0x145c28c87528193 0x5fe26187e682ef)))) (q (q (q (w 0x35346ac87c709c9 0x1f0c27a8aac84bb 0x353412e8aed1a1e 0x31ea1a1c33505da) (w 0x2d746a78d0f09ce 0x2a721e3c7c70c1a 0x1bfc13a827b1b06 0x8d461086170cb2)) (q (w 0x10242a3860d06ee 0x1dc3b242358ade 0x119c0b4807d02a2 0x6dc039861510be) (w 0x271c25380a680ef 0x1dc26c84f102ce 0xd7428c82a50532 0xf2c32c8b5d15de))) (q (q (w 0x6dc039823504aa 0x216440188250c82 0x147c2bc856f02b6 0x319c2a384230c1a) (w 0x1ce28f8423098e 0x194a03bc0bf108a 0xc449885cb01fe 0xbdc3b284fb09ee)) (q (w 0x5d420480e101b6 0x56c63388030c82 0x108c03984c70ade 0x19ac03b851f086a) (w 0x2a8c16c860308e2 0xc5419a80790cba 0x211400b83590192 0x37c2ba89368063))))) (q (q (q (q (w 0xc5421a84c1121a 0x180c2fe86fa80e7 0x33c18a8435066a 0x24aa03bc0f907ae) (w 0x49a039c07700e6 0x12cc25880a10d9e 0x1b3436989a10e5e 0x1cc5ae83911942)) (q (w 0xf5c36184f500ee 0xc5421a8031019e 0x5c2fe80790192 0x644582403186b2) (w 0x23cc31d84951006 0x233442c815b1b42 0x16ea039c56f116a 0x18d409e8483140a))) (q (q (w 0xedc47d846d0c1a 0x22d44a088cd10b2 0x108c26380730af2 0x5c32e851f0ade) (w 0x26845da8c2a80e7 0x138453687ad09fe 0x1fec0c881d7103a 0x21246d088f308ee)) (q (w 0x15e42bd84c7118a 0x197428f80731302 0x13c469f4073802e 0x1ed421d893c80ef) (w 0x287c4a082cd059e 0x1d0c5368803057e 0x12f439489651342 0x11dc586882509fe)))) (q (q (q (w 0x15bc00b88cd10b2 0x1f740398603062a 0x18444e140738ade 0xe0c0ea81eb07ee) (w 0x268c039838680f3 0xfc42ba814680e7 0x1b244d0896106ba 0x64439887290722)) (q (w 0x33c56a84bd14a6 0x28619c80f905b2 0x127a064c2c707e1 0x2dca06fc11d0a3e) (w 0x136439886190d92 0x33c2fe8b4b097a 0x148457341478c06 0x18dc1c8896b1942))) (q (q (w 0x17f4306814709ea 0xfda0adc603019e 0x2502064c1c90192 0x5d626c81679312) (w 0x32441281730a1a 0x13044818a7306ba 0x10d4466892110b2 0xc5430183390142)) (q (w 0x15bc00b807301be 0x3cc20480648143 0x1d5c4128c670f6a 0x22d442288b916fe) (w 0x127c2b788cd10b2 0x1cc2fe80a1023a 0x7ec3504017802e 0x1ce14b89e080cb)))))) (q (q (q (q (q (w 0x2863e484c310f5 0x17f40fe840913e9 0x5ce2b4891e8193 0x15a43ee42359242) (w 0x8d426187db054b 0x28419b82d90192 0xb1e1c181ea857f 0x25d412480ed16e9)) (q (w 0x1c9436a86b3063e 0xaa426c8391095a 0x287c2b585b107e2 0x151c0fe84090706) (w 0x130c49082350ffe 0xb642fe82ed1422 0xb3606a80bf066e 0x13bc2b585690b61))) (q (q (w 0x35643ee81d50706 0xafc05f82cd1a9a 0x16a15fc2ed0142 0x354425e8abd01fe) (w 0x12544be8a010ec6 0x21f444284090c76 0x21fc02385690ad6 0x16e27e85ff03d2)) (q (w 0x181c4b28d031499 0xc0434f873d0d82 0x12ca166c5ff0bfa 0x283452684b10dba) (w 0xb3e36086c712ca 0x1c6c36a834d00c9 0x17b219ac3370e4a 0x136c3048d030cb6)))) (q (q (q (w 0x29b425884b306d6 0x190c1fe86db066a 0xc0c13681fb0ca6 0x3fc08282cd059e) (w 0x32427e85ff0bfa 0xc0a167c2d9066e 0x1cc4364830104a6 0x12f427083a50752)) (q (w 0x17f41678b4b14a6 0xcdc27e82d90bfe 0x10c46498b1c84a7 0x25945638a0d149a) (w 0x17f436086c50d8e 0xb3e04582d90bfe 0x324c21f848f0865 0x2b1c52684310c0e))) (q (q (w 0x1c6c39089650cbe 0x22c16c85ff0bfa 0x200c2b48800869b 0x18ec10c85ac870f) (w 0x181c50a831d0c62 0x18bc64f86cd0f26 0xc763b48861095a 0x105c24387230971)) (q (w 0xd341f88391063a 0x17f44dd814300a6 0xcdc27e82d90bfe 0x3b406380d5017e) (w 0x131c082808b0206 0x108c1fe83870706 0x41404580d50a3e 0x10c455e431d83d2))))) (q (q (q (q (w 0x1ac44d089650e0a 0xaa412486ab0d52 0xb3c17f835d07ee 0x17f44dd814300a6) (w 0x35405f833705b2 0x41418e840903fa 0x131c0f480ed0206 0x79a167c4230a3e)) (q (w 0x1b5436483f100ca 0xeac398821b1376 0x12f45308391074a 0x31c26382cf14a6) (w 0x16c19b825301aa 0x108c15f851f09fa 0x17fc2fe81e9002e 0x27cc258405b85b2))) (q (q (w 0x79e2b6887680cb 0xe1c3638a0d14d9 0x17f41ae83830602 0x7ec305833484a7) (w 0x1c9436483010606 0x9220fdc33705b2 0x7c01283f70552 0x29b467c84b31376)) (q (w 0x5e4355825303f6 0x9619b82d90bfa 0x5e63fd856d1005 0xfc430c83911305) (w 0x1bbc23a81790706 0x26ec26c84db09be 0x28345268a6d0962 0x1b04363896512f2)))) (q (q (q (w 0x17f401281fd0606 0xcdc27e82d90bfe 0x96082810301fe 0x1f540fdc56d0fb9) (w 0x26ec67d817884a7 0x294c27083910756 0x17fc2fe80251696 0x9619b84fd05b2)) (q (w 0x7f429486ad0491 0x1eb4480863b176a 0x2cf426c85691212 0x240c40e89e1094a) (w 0x50c26280531092 0xa5c52980ed0206 0x7341f882a90722 0x3540bc8383143e))) (q (q (w 0xcdc1298025017e 0x16c4c384fd0caa 0xb642ff81e9002e 0x16e2c7878a804b) (w 0xb3e26c84ab0c3a 0xc7610d841915b9 0xe9439486db19d1 0xc7452984bd0c86)) (q (w 0xcdc16c85ff0bfa 0x7f406380d701aa 0x18ec2d6431d8812 0x9441d28cf10c62) (w 0xbfc3c5826f06d6 0x11a436489791646 0x1c9438d87210bce 0x13a42cc8695176e))))))) (q (q (q (w 0xb642fe84d909e2 0x10240fe87f5066e 0xcd62b585b084a3 0x1b1c6438a0d1579) (w 0xd743c682ff0dfe 0x1da436d8251066a 0x4146b1808b0c86 0x7f4204831d0206)) (q (w 0xb642ff85fd0a8e 0x231400b8871066e 0x35c05f88cd0ada 0x13f406a87f5018e) (w 0x3242b488ca84a3 0x15b4462833705b2 0x944465431d919a 0xc7426185691192))) (q (w 0x1f3c00b8871119a 0x3292012c1e9004a 0x1d5c4328b870462 0x131c0fe8409001e) (w 0x15a42b5856d0fb6 0x8c63e387dd04a6 0x128c7c90f9a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(7,15099961385),(8,119860593524871),(10,119860593524883),(11,1139503621571534912),(18,626436047184276775557323464728),(20,56826192044946766194032708),(23,37887460549781589250162963966414012573),(24,92915846799425),(28,4685909879624235917343),(29,846840451735675035942041976839),(32,35061357778233595070152712),(33,6494006103054195196039),(34,113263121064073),(35,11274756136),(36,6678478045741919027240),(38,1135039057156775977),(39,684616416888258584),(40,4016352904779426658705620790739079),(43,1427420573762675400741461739356934848674963481),(45,13135149189122788597801),(47,10597147007047442291377476846619353500346220707846),(50,35062243221964528170598420),(55,178283314408939000453610389508),(57,9335043398231032996002),(59,9335047910077265846336),(60,9335065917327406284957),(62,67405731727066671241920652),(63,9408830369026969960488),(65,5903665252851260727429),(69,1842008535035191302),(70,631424985020523768239476105268),(75,1148544911525994671),(76,1148557009375518910),(77,15033630793),(78,9334867739151518441540),(80,92365419511832),(82,6493907013966452818001),(88,86441664369572614550757395),(90,15975105562108967944211),(92,8191075032088595030158),(93,631406246227570903356657623197),(94,15436292192),(97,1384534),(100,30528070422134867802529812),(104,92363339276341),(108,163423802254450952530827460612),(111,11342192665),(115,174245675629845927049706891439414073090070),(117,15200693639618763554864),(119,3802451302025121326919517501518510583019937812),(122,10330424401798990340103),(126,129660504112334830194294803),(134,13135149197371340521508),(137,1135007722082852996),(140,72544367589844176610787472),(141,100066162565253),(145,86443915016481287933517846),(147,1540278906014588953),(149,38387674840778525259251732),(151,1139534412930850964),(156,316948316947818711233319067679),(162,3651220001011985404360988060491798),(163,626473221210508062687479668758),(167,436969416320105756062311413913323630116878),(169,15385724105625223053380),(170,4722803376018327773213),(171,178283313818643190094904737796),(173,631425888172694759201214504982),(174,6490688005465923810244328287346709),(176,38386973832971928358617110),(178,1080990364070191145),(179,1139537164327420030),(181,26296830116542307146866696),(182,67405731857672160349945996),(185,127008626212960),(186,1139537162179428445),(187,9408843892471176093750),(188,10469572636),(189,9335115473968086614172),(190,420608613980239755888134136838882647523348),(191,139653077254168),(193,9335052400478323998774),(196,93091014622876103306788905),(198,17614218288231110092081650227539599385),(212,4722803376017522270225),(218,4722803383714103664665),(225,725163659088871452),(231,725165861937872926),(233,8301958157414907936913),(236,38000458828554473851124686926495657249370154385428),(238,9408979020801700700322),(239,104465887043719),(241,2292182188181463838263381710028846),(242,869298093987930257),(243,127004867887144),(244,548888),(245,1139548159779242141),(246,174245675508139090027404015092981708333077),(253,13490126872),(257,11693429356598221546517820833705244617288299216902),(258,84628017399257631876653076),(259,316951037621231175256060272710),(260,8892344074404334141599),(261,38689795646745686802243616),(262,35061357665645803610488840),(265,1026915284316102788),(266,95792573289266243035187719449676721268377063434371078),(270,1324083581899038726),(271,9408979014756534247454),(272,1324087980348203014),(273,314472436869225420590152081430),(274,423330872915607263595841133698336793214996),(275,702644564998111364),(279,84628386334138555909193748),(280,76471679358080045436706840),(281,1035923583082487942),(282,15033204832),(286,8855464055267173736489),(289,9297726496392966553624),(295,38387564128782288004128776),(296,76471679290526051093356568),(297,10201137176),(301,2596309379608474459447054118846472),(302,631425891235246141933780926485),(303,864795044384989340),(304,93394242224481038057799728),(305,1139510222534189209),(306,102266259734690),(308,14905446628856175190060),(309,9335119980315284979874),(315,7121267467951591915677),(316,125355601207437),(322,732949361370965351162374586374),(323,111225898343048036049494063),(324,819754098428919829),(327,519972726879294643526794864434396988448812),(329,7140254970162571326901166010916896),(333,9408979019151762096290),(338,15369175064),(339,869294244757758097),(341,14905446628855839596585),(342,14610330271413866733609),(343,10201342025),(344,89464237186550213382578184),(345,1639370194458222636),(346,93091014658907099348893716),(347,38688024583643434395533329),(349,38689795678257688443428881),(350,316946805790553188051276202001),(351,344397826357125032400550621052179619160088),(353,229254953140297),(354,72845455265533977341075596),(355,1139548159779283101),(357,4280131069391883804708),(358,11601851317853579236825861824372302835383898619910),(359,881489779465712067431480238101),(361,77078356052833091903062164),(371,95792573289252630909520230991857207013088068831969286),(376,3925105398290748809472586265226674593064861700),(379,11693273235046782696525702418740399454542400757780),(380,2596462900193605425565408629866544),(382,11363464596172608667668),(387,316951037621289723150257864752),(388,2453326996412248309950269456146960132633690137),(389,12581188405164545089553),(396,6490688005465850023271882746552343),(397,11437260579666835849238),(401,6715326459403781218327),(402,106390194929469984247898137),(403,4280131069392286613572),(404,486444291670442004),(417,347130055780336911930031002998210883158037),(420,16174612520),(423,126035017979635242799349786),(426,77078355922228152148181145),(427,22817562677),(428,2064553),(429,1148524020133937318),(436,1293595684798485779431213025532915366123249684),(438,139102985756733),(439,869283799195951249),(441,851279847053607069),(443,1139514621251829917),(451,10469802012),(454,163423802254450953630540414980),(455,8412530504126200815645),(458,14610298723676822274079),(467,462803294968600702785020493504156537118740),(471,38689795646745685527109661),(472,8486358058452854882472),(479,860288145685758111),(480,131957436039335),(483,77078356093389130800758808),(488,13134604253569890197540),(490,35062575317404898962997268),(491,3468379734762796261401),(492,106390194929467234999345183),(493,93696437024588977114882070),(497,111225898279995991260733488),(501,250082023889224098342498541576),(502,58337681405932862709162129),(511,89464237146016167670128648),(513,4868332962467376102307160998584374),(525,262472608211071987804453117958),(526,1468220762757849094),(527,14631461010),(528,881489779466072385642467991620),(531,6752319048186298007582),(534,1135007172259405847),(538,1491011),(539,57430728741758966143418408),(540,34156139337732941200752657),(541,106390158108042180115554321),(542,1148557008703971487),(543,15053020595190753755202),(545,923326993851793540),(547,10330568525232933593096),(548,932334193106534532),(550,13134604253569889935365),(551,986377388634980484),(552,871548477969117336475181703241),(553,119860593524899),(558,671095724884901956),(559,61147084234341886522307875069946626076),(566,1148557008100139191),(568,292183168932501633224937979935),(573,9334899277542714024004),(574,15237582624165011775561),(585,12987084350772744921120),(596,1144046262788145329),(599,1067459227311112365),(616,15495814512753783824410),(619,1148524020469334175),(625,262470492037476332790977044486),(626,9408979012004332454045),(636,122408425186410819356295234),(653,824256600089026713),(657,171550278625378826858124064208505285701291517061339326531770908694),(663,123707272380440),(672,8377635460247631199196791406583858),(673,2596462902913983667603504900849696),(674,15436906723),(679,1148557008569860269),(685,12544812900801583775764),(688,1139516821281816738),(690,102767107193252800906035220),(707,115457138711701987074252859),(708,2596428236360241211622221278543920),(709,2596462895357053452743421286809625),(714,1639371844329504812),(715,9335079443514820132892),(716,186923755470921),(717,1139543210634682525),(722,1080994217999302828),(727,1648386740299874350),(728,626470203840285489743847989396),(733,1080995317645164718),(734,105015844151461),(736,68915893008011013238063158),(739,8701470671003929588632694439485461),(741,2501128515175076026667287700589763307918878724397266821173),(747,9408979020801700774050),(749,115457138711697588155506750),(752,14093889002892771967038),(758,15790962431128886853682),(759,344403476630953371046973670445647983198356),(762,35062243113862742071738376),(777,9408663734191759048854),(784,9297848146915528572982),(785,4605659275829549645173563697722836802270019606),(790,2596462899286320620911296640319520),(802,38387674854286573885956116),(803,42374274434313156232277306038837035165),(804,7121289991447286882449),(805,1787965337157812228),(806,15237249312708716838931),(807,1823994134176776196),(808,3318039),(809,1842008532686258180),(810,11274879016),(811,125733007899171268701061152),(812,9408979020254293754028),(816,28412966746644428917776404),(817,3318025),(818,3350793),(822,3481873),(824,76472749255711228795732020),(825,1769972931565568044),(826,14352044320389790793794),(827,139648580722783),(828,3186967),(830,3252503),(831,139104060145843),(834,3449113),(836,3514649),(837,3547417),(840,3318043),(841,28412966746644428917809177),(842,454917444608753700),(843,38386604798998065944141844),(844,19608161693956502159775958209858347030),(845,12618144956902162440271),(846,3547423),(849,1144046261780881473),(855,9371765743541136334889),(857,3547433),(858,14499618272979467206722),(859,1783483730447679532),(860,262472305979671133941301526556),(861,1819512527466643500),(862,1842030525603495980),(863,14942340130748496445506),(865,3210026233041367834649),(868,3547445),(869,2548009),(874,3547447),(875,196269604307017),(876,15237560095721850101786),(879,3350845),(880,21103644603739338064638726413691797510),(886,3547457),(887,262470492037476336092599304198),(888,247610980104290664207699984388),(889,9408839372378203242655),(890,9334903781686459678748),(892,3318097),(896,869295345343258784),(897,8412535051706494820393),(898,3514697),(900,188022327369783),(901,15385134061507276718130),(902,59153039386853682979863839950181269526),(903,35062427689392069448744980),(904,15938536383718563266610),(906,981897982156013608),(907,1026940575633997924),(908,106390158108042180115832849),(910,869295345141809302),(911,3449173),(915,15053034108739421585474),(917,1148557005482770607),(919,3514711),(921,900800198816596040),(922,3813849398691596206643644229195585451200757764),(923,9408979019151762096192),(924,9335047906772287815708),(925,138548264091780),(927,12950091770787864870978),(928,1143994578694602878),(933,3514721),(934,1080944183911415920),(936,80273342496854),(937,981897982156128310),(939,9335065917328345809041),(940,1040435979809603759),(944,32946918338680239438708780),(945,56992800504789462724681936086770401333),(946,126453636186244),(951,15436881944),(952,3481969),(953,194070581051465),(956,7121289989798019465361),(957,1008886589873487968),(958,981897982156111924),(959,1040435979809554582),(960,111225898279995990119817257),(961,279804976653788186214161260582),(962,38387896309796549140422687),(963,881506399244252696448139075604),(964,262472305979671133940831764508),(965,13134568224770857803817),(966,126034243243405744561102889),(967,3137893),(975,725166961448943632),(976,725163654659670032),(977,15680308985535077679152),(988,111225898343048034170560560),(994,1080994217999302833),(1000,140204712763580),(1001,3434472669205577010997255577311419464090288134),(1008,17613609726801645310645872814238875652),(1013,10330568524685056933913),(1020,8412530547011919970441),(1027,15089828501747556081668),(1031,229252738228244),(1032,711649014467035166),(1037,1139511323186667668),(1044,119988322751631005075972102),(1048,229254953050189),(1050,4868253721004279430196851724968009),(1052,38387453493345594139607071),(1056,8154330174825319137437),(1057,1148524020133838998),(1059,2188499424929778551895366339431402896601815800320453255230),(1061,1328620168083259436),(1063,1072075116632156291904443719688),(1065,106692426240240859199438880),(1067,995384038536683655),(1069,3791573153491562319806836388427504412919144469),(1071,9335178533160573698252),(1072,15053020599040051101762),(1074,900803498021822473),(1076,1148555358832697527),(1082,77078356052838589796892830),(1089,96721113076657193704947760),(1096,1144039663100477509),(1103,14905541226988472623148),(1108,316951037510550711912844738592),(1109,1035928531757072412),(1121,844313797104838970427400970313),(1128,1139540463197888669),(1133,7379517371482253041727),(1135,287228385649131817761157406740),(1136,316951037621249192403684483145),(1137,11400610314489684574244),(1139,1148524019664150688),(1141,15369306152),(1142,12580931673594418855944),(1143,631404735070080165552253509655),(1147,762606126775057607192802918405),(1148,93093892567155380354195476),(1149,9408978994412750389408),(1155,846844682090599976554904084511),(1163,846844682201280440997161394207),(1170,123314603042287727235702850),(1181,122406174453919455710953476),(1186,17614319630945720442027993338986151940),(1188,84628017358716988490416135),(1194,7140037126569380650452825112502345),(1195,2892057),(1196,104465887043734),(1197,1148524020670759074),(1198,3416421),(1199,232759024105024499357919133704),(1200,1387141674270367769),(1201,869294245831483545),(1202,3383639),(1203,2810185),(1204,3383607),(1206,84628017358724685541613588),(1207,26296719373020321737318425),(1208,1265576372786094102),(1209,1540282755446104086),(1210,93694961032856553415680031),(1211,12654718649889257062408),(1212,3383679),(1213,2596462901704172359219746791940118),(1214,4722938487854835621919),(1215,1062970470419120180),(1218,10268442696),(1219,6443040792),(1220,140204712886460),(1221,35667038335313449356550151),(1222,24483404498134713598263300),(1223,732915818180908952998807633928),(1224,1148557007965921461),(1225,35062058808573584008781849),(1226,1427420575756699960870416945405716208610967577),(1227,4280059000251698675720),(1228,77078356079876674463203382),(1229,2548021),(1230,1148518521434792086),(1231,1148518522240098454),(1232,3416405),(1234,29319919527915765629190164),(1235,83569595187224),(1236,12987079838376353341469),(1237,316948316947827721182829396000),(1238,2892097),(1239,11843386209406458396704),(1240,2596388618047743710802222395031584),(1241,85772108734599),(1242,140204713017532),(1243,115457138711704185023766583),(1244,2810177),(1246,16322454054790491575328774),(1247,2629943),(1248,76473044408106264148779029),(1250,98966314745908),(1252,13134635787013820284964),(1253,6752310067929776644246),(1254,262470492037476332793191841836),(1255,103366241001619),(1256,96721039014926686376820768),(1257,1139531664957284500),(1258,1535797298431975494),(1259,1040455766186188839),(1260,6752323571581363339412),(1261,7047444454062500708488),(1262,1139548159443640477),(1263,316948316947818711231037153302),(1264,9335043396581027332258),(1265,96721112801902981215027232),(1266,6198831172421740118044),(1267,106692426240241958711066656),(1268,131948912115736),(1269,9371635123209427206198),(1270,3416373),(1271,84931318742799567664070676),(1272,2793781),(1276,10268360776),(1278,4685909891719199367197),(1279,4280099542543613853716),(1280,38387564173822132568531012),(1281,3210062268985346424839),(1283,1148522920622260386),(1284,198092471690878224163793977352),(1285,2596428234244067602451461721817108),(1286,3514709),(1287,2509009424744045641748),(1289,4280099539245884579848),(1290,115457138711701986202050622),(1291,103366241173637),(1292,139104999669853),(1293,1139548159779184797),(1294,1387138925356941337),(1295,1139516820409262233),(1296,93696436785893249061896230),(1297,2793769),(1298,23576710133423741717233668),(1299,1026924081684324520),(1300,2596309380212937369259317381038088),(1301,1144037465621381275),(1302,711654513232298005),(1303,3449175),(1304,3137879),(1305,792320315454780923692997541919),(1306,3449161),(1307,316941969976585266140140830728),(1308,140204713033950),(1309,12580949705037439074324),(1310,153825742729892264042935279349066809622534),(1311,76472970675217152016138400),(1312,1139514621721690274),(1313,3449129),(1314,626473226449513984559941976084),(1315,93091568025198314727579684),(1316,9334921795541790883988),(1317,100617461989524),(1318,1540300898059345990),(1319,310374907631947240924395466014091417723028),(1320,93696104730989123407880230),(1321,292182262238123411454174838806),(1322,215423632240873560658443157511),(1323,564567155771003225575670390932),(1324,1148555360108077278),(1325,11363487114170745634845),(1326,15827882929327721644112),(1327,1035927428554031132),(1328,292182262238096389306319159318),(1329,1143998426649600065),(1330,63475768793111411696834190628694704222),(1331,89464237146016167670128678),(1332,8191165085933495549982),(1333,1139511323186667653),(1334,186923486715933),(1335,13134536697924198768681),(1336,1026930679088717888),(1338,1540282755446259767),(1339,1148557008569901229),(1341,38690312137562603045568544),(1343,1148555905367113890),(1344,2695465),(1345,12580931677442910879752),(1346,5608377704740800397336),(1347,106390158108042180115562513),(1348,67797767510158001028691497628478226464),(1349,98966515687445),(1350,626455997264381156527958114332),(1351,106115489980583),(1352,12544920962998284853268),(1353,84626873593025476285349905),(1354,12101392913613734617113),(1355,1026930678283411508),(1356,89464237146016167200342024),(1357,1026930678417629238),(1358,12101573072442572177416),(1359,103366375415972),(1360,1148557009375060127),(1361,436884901674262557),(1362,631404735033308280094412431412),(1363,1031427681043259565),(1364,139102919237789),(1365,14610298737421724516418),(1367,89464680070542517336350758),(1368,13023977838921036464176),(1369,316946806196395083316383318048),(1370,1477236208484032582),(1371,9408965509455546138830),(1372,139100369068205),(1373,900805692213108757),(1374,56494340006370118940270084416973742086),(1375,103366375415941),(1376,7379454324941129851014),(1377,99517749108884),(1379,3481929),(1380,9408965504505260466354),(1381,35063018169874205018062856),(1382,66497856775238581375606917),(1383,39881383643391652943156546327947608200),(1384,945824880326154566981942403105),(1385,2793753),(1386,292182262238096376660257587220),(1388,3481897),(1389,84626873593025476285333521),(1391,15975132598552018321433),(1392,35062243221952981620670484),(1393,15369502784),(1394,864791195288018969),(1396,2629913),(1397,3579060199205053571103),(1398,1148557008301318303),(1399,140204713033918),(1400,316941969976562748141802356758),(1402,864783493203697717),(1403,1855538577183154246),(1404,138548934877277),(1405,16174710836),(1406,12080513076),(1407,9408978992213727289506),(1408,2810153),(1409,21270224038767098058501290139312193567),(1411,28319894951381765889330137982946429107243674050596),(1412,2596462902913983739669896105803824),(1413,229254953140292),(1414,1035927980457254935),(1415,115457138711704184554004511),(1416,855784546461016217),(1417,15347943297296510517256),(1418,180756172468212224497425784852),(1419,89463204168877687332716569),(1420,869298643609600157),(1421,84628017358724685071810568),(1423,792320314347832162433081147423),(1424,93091568025198314727579668),(1425,3481957),(1426,21103786620225480697436294949256937516),(1427,292183168932501633223327162388),(1428,7121298995897762578577),(1429,819740904289386517),(1430,9335178527110575071410),(1431,702645114888167556),(1432,1008926177124515936),(1433,77078356084364336608592032),(1434,9408708775684919787665),(1435,1080994217999442085),(1436,2576145827662988785027860523958276),(1437,126034796609696959604080660),(1438,869298093048455313),(1439,138001327235220),(1440,1531287651758972948),(1441,186923755315220),(1442,1144019871287582878),(1443,86871620378757),(1445,35667591746645609616162836),(1446,900799093062967305),(1447,869298644079460514),(1448,1148555359033999519),(1450,138553767559237),(1451,16174809152),(1452,126456051982423),(1453,762606126775057607192803090452),(1454,140204712902846),(1455,10330428911995217690632),(1456,58337533809459526922158240),(1457,9335079442970970595496),(1458,12101573059248096681992),(1459,12101424440460393652241),(1460,1040432131183132807),(1461,8855256897381701705751),(1462,628942455813065196065067876502),(1463,1031423832416788613),(1464,100617462079638),(1467,869296994543485073),(1468,8276064952579355525042177139392578),(1469,4279973426360884559880),(1470,49185655021042703056313800303269191716),(1472,19608161693956502159789485501414875158),(1473,8855301943827497287845),(1474,76773873919511505545642132),(1476,1148524020133961878),(1477,123314603042287727034376258),(1478,344405636788797412577180640848649682845841),(1479,9335079445721964462180),(1480,626470203840308010490763911316),(1481,792320314938127971692275114016),(1482,1657395039200698416),(1483,125732639063366785208320007),(1484,7121235941654688669849),(1485,7121280982050014674960),(1486,12544308441011959635988),(1487,38690312232140944267788320),(1488,93696104843582412694151187),(1489,869295345343127702),(1490,6896306499370758552382519243931668),(1491,12987084358469326430240),(1492,139100838273117),(1493,869299739899117598),(1494,38689906309194081282293780),(1495,66797874422662020945149972),(1496,62871780364728738858016908),(1497,725166955476254736),(1498,1080973868241920017),(1500,285878490699169171974910805771356632156432145897078828),(1501,12101519019901194674201),(1502,767558489734897463723628347399),(1503,1144034165945630846),(1504,186931808731156),(1505,215421516141055859897210675204),(1506,84627500849882925092773910),(1507,103366375415845),(1508,125359425880088),(1509,125351037239320),(1510,1148557008100057247),(1511,76776124449311196661997694),(1512,1603345246199783460),(1513,9408699767386824523935),(1514,10330428905398617710597),(1515,106115557138460),(1516,1139516820879220884),(1517,93696104897625608222597142),(1518,1139516820879220900),(1519,2150158270771006118223683948429316),(1520,139102986404019),(1521,9335043396581295685780),(1522,14093889002893308944478),(1523,990861194435231796),(1524,7121298999741623025692),(1525,1139514621720789020),(1526,13577380161130309476391),(1527,7748752017072907259828267026866208),(1528,8523251546600273993878),(1529,89464237146013418421166085),(1530,138663793022593127563430887432),(1531,106115557138606),(1532,115459463005963822713192542),(1533,7221164283057729943153544014897220),(1534,1148555359034024095),(1535,1603345246199783492),(1536,9297974247149835567134),(1537,1148557009375109293),(1538,1032535084037069089985832230932),(1539,119860593524822),(1540,316941969976531219095985848328),(1542,100062001168438),(1544,12752183459),(1545,124826313813715363648225342),(1546,1072182108522785757427614949396),(1547,8412562074958963245224),(1548,421996328048354498179238603032272612556818),(1549,76473782548131927001776290),(1550,6937316980618649894437207874412551),(1551,1013429776952729733),(1552,15385733114479583731780),(1553,12617949347),(1554,9334921800490398531744),(1555,84628017399257631876653064),(1556,76473413554722899578216613),(1557,15348127970173423058976),(1558,4722803383714103681053),(1560,462838519510489003055652453402304397721653),(1561,1080983771162443888),(1562,9335178522162772680869),(1563,1135039056150536257),(1564,1135039060378656865),(1565,37726438434179688336962996893022961925807315337260),(1566,76473782282416794570039350),(1567,6510264345),(1568,1148555360107618463),(1569,77078356079855239423131810),(1570,1040432131183337631),(1571,1008928926910234782),(1572,115457138711701986336292926),(1573,16175071384),(1574,16174030873),(1575,76473782453559625508921365),(1576,7674638256168252850309),(1578,9371770247692936200340),(1579,9335079442971306139816),(1580,12618104422856248451103),(1581,104465886920727),(1584,11437508280944943357974),(1585,13490257960),(1588,981897982155882520),(1589,262470492037476332790507159556),(1590,1080990362929848399),(1591,1126024166287753362),(1592,2576158204041620501122898236514326),(1593,9335137974922383736992),(1594,15680308985535211896880),(1595,124825059254943575884357657),(1596,316948316947827721182829084694),(1597,9335178522162974015650),(1598,316943179013094352410827292680),(1601,8412530547011919970436),(1602,9334921799940239065116),(1603,12101501009351378804804),(1604,115457138711701987544252478),(1605,815249400700018821),(1606,1139540463332106397),(1607,1130509621624430752),(1609,309054892208591596859185397079228137818890710513000454),(1610,292182262238136922251446132756),(1611,119687567288493311217205314),(1613,28412966773666577981546527),(1615,262470492037462823644113813510),(1616,11437373172956055117849),(1617,115461676615252667590885470),(1620,13614273640482575450192),(1622,12618104422856248451091),(1623,15100870713),(1624,247610980067397176060280905734),(1625,792320314347832162433081147417),(1626,89463204128345290686365721),(1627,1652879341253935148),(1629,2596428234245248338202213032001568),(1630,1328598175166021636),(1631,93089686439286747301126164),(1632,67706598221985866740383840),(1633,4685791270896170439204197865914464),(1634,623990696688986379089479933980),(1635,1139511323186667673),(1637,1139516820744962208),(1638,76776124413251055037677592),(1639,1148524020133937302),(1640,9298028290349524762676),(1641,7748501969809583326715696068345950),(1642,869295345343234198),(1643,32039965665502439871258630),(1644,10920724719606218006533),(1646,1860051525075558450),(1647,13577380161132188786759),(1649,93089686439286747905204244),(1650,555404296048233203809773628726184908439614),(1651,11658833182132286210076),(1653,869298094457749663),(1654,76472970526560426597548086),(1656,115457138711701986000478267),(1657,106390194929471083222982688),(1658,7464659628803210922287283873062920),(1659,76472970373431441928667166),(1662,9371815265544851341364),(1663,5132043909859102223147538257412124),(1664,1139532208941039644),(1665,262470492369504218070599090194),(1666,77078356133919875562078238),(1667,93089354384378223936118804),(1668,12618104419006816903187),(1669,12101455965657785245703),(1670,2150165701131214266715997141704722),(1671,1148557008704356527),(1672,17614096576439607475200695029022736390),(1673,869283249036984348),(1674,871577493332679891421682475038),(1675,215417284015135404566960578564),(1676,111225898279994890608189481),(1678,76472970675221001179300000),(1679,8191165085933495566388),(1680,9408979011457529659550),(1681,103366240133157),(1682,76471236537145840095379486),(1683,1135039051855175721),(1684,138553096519884),(1685,126458468614348),(1686,8855162322339282550812),(1688,9408708775685590892704),(1691,6287962972740997606696658781249576),(1692,6288101629279284640961838589583391),(1694,9334921795541656567836),(1698,810734804546076693),(1701,14905446628856040955950),(1704,12618104419007018229767),(1705,12148039828),(1707,1080962876816883733),(1708,98966516727829),(1709,1026919681288339477),(1710,824256599283712152),(1712,84628017358723585962909721),(1714,9408852879870630625310),(1715,9408839369072419717160),(1717,76470756885714495001133084),(1719,981897982155915292),(1720,10939973686),(1721,6678405983748827086872),(1722,12544812900799302303774),(1723,762606126775098141238918266925),(1724,869299743725289634),(1726,76776124422288495693996053),(1727,106115154485411),(1734,1842008533156143110),(1735,1008892088639291413),(1736,945824880326280696912056664111),(1737,8302039248048468779060),(1738,111225898343048036049354799),(1739,9334921796641168285853),(1740,7084198277837396090905),(1741,626470506145405769757395984412),(1745,100616253898804),(1748,1144000077460652053),(1750,5152207463617644572101041091231765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7645a856d1159 0x31e4183803d1671 0x2ed40cf863b1356 0x31cc26c87ad1212) (w 0x212440e89e10ef2 0xa5c18e83b5098a 0x73415483f10722 0x17fc0bc8383143e)) (q (w 0x1dcc294433589fa 0x12541b5c4d9069b 0x73445d85b10c76 0x22d43f986f50ad6) (w 0x21646cd43ab8a8e 0x1d1422843dd8ad6 0x2af404589a110c2 0x28043b18a4d0832))) (q (q (w 0xff6204863b092a 0x1eec24b80671425 0x7342d8877909b2 0xff440488630706) (w 0x17f42a383ab07ba 0x31c19a84fd017e 0x22ca1d5c0d501ae 0x3442200c8b50ad2)) (q (w 0x16a420c8997173e 0xc1c1038067033e 0x18ec24a84d90f66 0x208c67685b10ef2) (w 0x2fc2ff81e910aa 0xfc41da839109fa 0x10144cb44138706 0x13640338c8d0abe)))) (q (q (q (w 0x278424a87b50b42 0x216449e87791af2 0xeb42de84130ad2 0xfc414b840107ba) (w 0xe0c50f81cd0552 0xcd42fe83ab070e 0x94406a80d7018e 0xeae0f48025002e)) (q (w 0x15ac43e83fd1109 0xcd41d5887f0ad2 0x9400b825103d2 0xcd606380d701aa) (w 0x1ec403384991425 0x16c4493877909b2 0x15a42b5838311fe 0x214445882350ada))) (q (q (w 0x28468989210ffe 0x2fc06a84c3066a 0x9400b82510bfa 0x20740cf8bae866b) (w 0xa5c1da87ad13c2 0x287c0e683f10ef2 0x30921d5c8490706 0x6441da84058e3a)) (q (w 0x2d2c5d6881d01da 0xeac3fd84e1185a 0x240c2b589090c76 0x17f418e84c51092) (w 0x2d921d5c4fd0bfe 0x1ea445d841380ce 0x22d43f986490ad6 0x125c5b344319076))))) (q (q (q (q (w 0x202432487ba88ef 0xcbc1ee863b03de 0x18442f8843119a6 0x2e6c0f2443188ee) (w 0x19e408341e58f52 0x1b643af80b30292 0x334c31d83690b2a 0x5640bd845503ca)) (q (w 0x184426c84770862 0xd7430b861d0be2 0xad42c7826f0bce 0x7a40fe878b14de) (w 0x25e439286c90a3e 0x1c845918ac70e36 0x3b42fe84090966 0x6446428a64820f))) (q (q (w 0x114429884d909c2 0x15ac442863b092a 0x321c20c810710fe 0x2b1c3a28a4d097a) (w 0x1c844d0896512f2 0x17f420484b30e36 0x41e1d584fd0bfe 0x17040a4c5691279)) (q (w 0x18ec46184b082f7 0x1e5c2c787a283cb 0x79426c8a650c3a 0xaa40bd863b092a) (w 0xf741c18a1f039a 0x100427e85ff070e 0x15ac2b8892c82f7 0x5260a4893286d3)))) (q (q (q (w 0x5ec27081e506d2 0x41e2fe83ab020e 0x104c3d881d70ef1 0x1b24563830506ba) (w 0x27fc39287210bd6 0x22c420481fd0966 0x23fc48f892710a2 0x15b42b4856b0986)) (q (w 0xcd408380a1017a 0x5c01282510bfa 0x232c1fe88d2804b 0x339a083c5690ad6) (w 0xad43c586df19e2 0x2c8c23e84e110c2 0x18ec0f286c912f2 0x7f4392871b0e42))) (q (q (w 0x232c538855b11a6 0x23342b4856b020e 0x232427e84c5118a 0x943e788710986) (w 0x17f40f480170bfe 0x1f3430182be804b 0x131c28f87c90462 0x41e00b82530846)) (q (w 0x24344ad82751369 0x73426283f11092 0x5ee0bc8383143e 0x12f2118c1cd1a61) (w 0x192c2c880ed192e 0x14c02c85570286 0x284c3b18b230bc6 0x7f424a87210d2a)))))) (q (q (q (q (q (w 0x24dc44889510b32 0x108c2fe85690ad6 0x13c45df84691282 0xa5c4f084d909d2) (w 0xe0c50f81cd07e2 0x2224435880d1256 0x5ec06380d7017e 0x1e2a128c4c301aa)) (q (w 0x163c26c82b58dae 0xafe20489b51312 0x15844ad85b90c69 0xe0c40187ed066b) (w 0x19621d5c60d0702 0x15ac1eeca1f04ea 0x10c64da887f0fde 0xafc1b483dd070d))) (q (q (w 0x8c21eec9b50862 0x151c2b4838710b2 0xeac4da83dd0b42 0x20042ec8a1e8463) (w 0x7c463743ab8afa 0xfc44ad83dd8026 0x262430681cd09d2 0x256c2698b5c8863)) (q (w 0x156421887ed09e6 0x1f444c483ab14ee 0x9421d5c4c3136a 0x5c06a817b0462) (w 0xcdc434831c84a3 0x163c279878709a6 0x18344da87d11312 0x10c41c083348863)))) (q (q (q (w 0x130c48185691202 0x10c630684c51092 0x134c31985d5156d 0x1f444c484f30896) (w 0x10c222ac60d136a 0x1c9439086c91646 0x261443b890d14da 0x10c60bd8159098a)) (q (w 0x75c357835d0ef1 0x1b243df80c9060a 0x27fc39280670bd6 0x25440fe84b31596) (w 0x15a42b589371122 0x21ac21185fd05da 0x10c4444892b1282 0x25d441143058986))) (q (q (w 0xbb415f87031332 0x359a24fc60d10d2 0x1b5424f80471a6e 0x18dc3928391077a) (w 0x13642b484d30962 0x1f444c4845509e6 0xf5224fc60d0bfa 0xf562fe840903fa)) (q (w 0x183449688550669 0x64429544a58702 0x2d7414c84f507ea 0x15844ad84950c6a) (w 0x1d142b48859127a 0x29b427089a1094a 0xe043068369046a 0x21fc41983348533))))) (q (q (q (q (w 0xd741c0829907aa 0x130c1188159093e 0x151c2be42318c1a 0x56450f83ab0bb2) (w 0xa6626189b508aa 0x94421882310609 0x940f48107002e 0x232c53882b4820f)) (q (w 0x120c5ae4251918a 0x94215ac60d0c6a 0x18642c784d915c6 0x21c4262860d136a) (w 0xcdc64d4251802e 0x20641c884f5114e 0x10f431a8a390e6e 0xddc466860d0b72))) (q (q (w 0x3543fa82510716 0x94641f801710e2 0xd74591805b1369 0x29c42ad83d50e42) (w 0x131457188c51196 0x1f3c43888d704a2 0x9600b8025020e 0x169402dc56b1205)) (q (w 0x185c2ae846504f6 0x274c189830d0be2 0x41e26289c506fa 0x240a128c37d1135) (w 0x212451f83058ad2 0x41c26289c5027e 0x41e012801704a6 0x29244e9853b098d)))) (q (q (q (w 0x2382129c7c70f96 0x7342d843358c76 0xcd426c84e10fe2 0xeae44b88991142) (w 0x274c1898c290619 0x102423d43ab8756 0x15ac1b4889b07ab 0xeae26183ab0863)) (q (w 0xc4c186855d0cfd 0xeac2b4889b093f 0xf5424f89368757 0x2bf21d5c3ab114a) (w 0x129644b8899066a 0x138425285691135 0xdf43f888a5112e 0x130c1d584a78706))) (q (q (w 0x2d8a129c42304a6 0xeae1be8a3f0a76 0x1f1c21184c7054a 0x13644f044bb8f96) (w 0x34744528837094a 0x12961fb83f1052e 0x99430882e51659 0x226c172cc231572)) (q (w 0xfdc14b84a50ad2 0x130c09f84a707e2 0x5c08382530976 0x4fc1694107804a) (w 0x196468e84d304f6 0x1f442b484f31886 0xdf40ee8455136a 0x271442481591322))))))) (q (q (q (q (q (q (w 0x1314261861f02f6 0x13fc081869882f7 0x225c44c87f10c06 0x134c1898d1f14d2) (w 0x13cc0c8813f0722 0x9ec50f83f707de 0x15a42b5865904ea 0x26d43e889890532)) (q (w 0x5ec26284c30c3e 0x18d42dc889a82f7 0xdf441b856112b6 0x1834027817b0702) (w 0x9400b81070c3e 0x41e2b688cc809f 0xcd404e84e10fe9 0x23342b488cb14e2))) (q (q (w 0x23244628b5711a6 0x112c56742538986 0x13cc09f82750502 0x1f4430c83d50cb2) (w 0x316209fc60d136a 0x10f451c881909ea 0x1eac09f8a410b72 0x1c6c029806712ca)) (q (w 0x180c27084ad132e 0x17e404e88a70fea 0x232c538857d1886 0x232424a883f10e2) (w 0x2d5c46988c50986 0x2ada129c25311ae 0x38c279844b09a6 0x18343e88619093e)))) (q (q (q (w 0x2b8c12942998ad2 0x13c3e7888d020e 0x4aa012c017004a 0x13f407c86610a4e) (w 0x2a4a027c0cf0bfa 0x67456a4253835e 0x328c30c42d381e6 0x4ac39784d90f32)) (q (w 0x14a2252c5ff097a 0x1d1412487870b92 0x268435986c91646 0x12c409287250e42) (w 0x33c2fe863b132a 0x30543c944a783fa 0x18142c786270f36 0x129c26c86190c3a))) (q (q (w 0x18ec27e85ff094a 0x1e9a252c0cf0bfa 0x1cc40e8868b04a6 0x3e434984bd0fe2) (w 0x21f2253c1911116 0x287425982390a9a 0x1a2c36489a10266 0x1cc4394872f0bda)) (q (w 0x51c25e8a610c0a 0x33c2fe80f905b2 0x13362b684c68977 0x141e28f8025023a) (w 0x21641c18b7707e5 0x18441c888030f6a 0x25ec3878191035e 0xce40278661028e))))) (q (q (q (q (w 0x17f427e85ff01f2 0x6bc56d404f819e 0x51e0d78a8712ae 0x94283804f1169) (w 0xce631d893c809f 0x20ac4048d2d1b2d 0x200c1b787b487e7 0x6d40a38859104a)) (q (w 0x17fc27e80cf05a6 0xe0c0dd8cea86df 0xfcc1b787ef1026 0x6d406785ff05a6) (w 0x11a0dac4fd0672 0x15dc0da836f868a 0x47400b804f098e 0x13e283851f004a))) (q (q (w 0x136463c80f91169 0x15cc68e8b630322 0xce444d837d098e 0x13f4626851f023a) (w 0x2dc19741b58bfe 0x95407483398466 0x2afc5b1816310ae 0xb8c5ec8a3f182e)) (q (w 0x226c1f9c37d1846 0x13c0da84c70ae6 0x47400b851f0a0e 0x17ac4ff404f804a) (w 0x22b40fe81b58192 0x12ec283c8b31536 0x12ca293c0cf0bfa 0x27b450681d9081e)))) (q (q (q (w 0x28720ecca1d0d8e 0x1b3411289ed03fa 0x33c2fe80f91942 0x7f406481d88a9b) (w 0x3e406785fd0bfe 0x1af431140c985b2 0x287409981f70d02 0x2404112817d00d2)) (q (w 0x15341d283a90192 0x17f42ff80f905b2 0x17f42838505019e 0x212a0ecc435019e) (w 0xe941d4821d0402 0x1b246508321143a 0x12cc52a87250daa 0x33c2fe85ff0812))) (q (q (w 0x4ca100c2d901f2 0x1cc450e868b0472 0xb6425e817d14c2 0x87606785fd01f2) (w 0x1a02283c9770979 0x8e435e81330c46 0xea41908a1d03ee 0x1534112817d074a)) (q (w 0x17f42ff80f905b2 0x12dc02f417d819e 0x15a40ec852680bf 0x21f20ecc5ff0ada) (w 0x21dc10081f78ad2 0x76443d886f0982 0x2d34424875683b3 0xe043bf420180d2)))))) (q (q (q (q (q (w 0x8961da81c907e2 0x17f40fe84090369 0x89440e8823036b 0x89606780ed01e6) (w 0x2c52142cc1d0509 0x1ecc11e82210346 0x1d5c20c842519ea 0x24cc42a89010ec2)) (q (w 0x341c352828503fa 0x12fc22d87890d6a 0x1dc41ab84b30962 0x27b44d0896515b2) (w 0x1a04343850b0a0a 0x89409985070d06 0x33c2fe85ff0402 0xc2c2594225862a))) (q (q (w 0x21f43ab84090f4a 0x894419888510ee 0x15b42b4856b098e 0x33c2fe811d03b2) (w 0x5f410e41d986de 0x896260892082fb 0x6d4481423d83b2 0x5f62ff817c850b)) (q (w 0x33c11e8285116a 0x21fc21a81d906de 0xdc45bb423d83b2 0xed40e2877907ea) (w 0x3cc2868506850b 0x724639430b8bfe 0x15f4424881d0643 0x10121b8c547036a)))) (q (q (q (w 0x20941d4c3b50392 0xc84411440590b2 0x2072190c57d10aa 0x30921d4c8490752) (w 0x3b420245279822 0x101618585ff0a0e 0x59416e85410b9d 0x24f43ab8d03084a)) (q (w 0x17f42ff88591206 0x341c3af82b30a0a 0x116c3c486750d7e 0xd5c25984b1097e) (w 0x27b44d089650ee2 0x4cc34186810d0e 0x33c10085fd0bfe 0x327a0b2c5050a16))) (q (q (w 0x12dc1d48b7b07f2 0x59407680f701e2 0x15c4202850b0a0a 0x80418583710642) (w 0x17f408e8225098e 0x8f40ec836f019e 0x24820b2c1d910fe 0x2a2a0ecc4c10ada)) (q (w 0x32c05f8d3d1722 0x75462b8a8a847b 0x15a42b5823d0a76 0x1a44768564847b) (w 0x151c445889301f2 0x308c1d542b38bf2 0x151c159832186fa 0xea62b4889886e3))))) (q (q (q (q (w 0xdf461185690755 0x101611e83710752 0x308c524853b13a5 0x150605f889b06fa) (w 0x76c66582c105c9 0xee417241db86fa 0xdf40e48ccb07e2 0x76c432830b104a)) (q (w 0x226c1be8c230756 0x76426384050a82 0xeaa0e4c165023a 0x21b4419887b11d6) (w 0x22c20e4c1650392 0x7240238caf067e 0x15b42b983f28393 0x104a0ecc897098e))) (q (q (w 0x12cc3d38721158e 0x2a5c45087570bf2 0xc8441b88931132 0x130411e856b0ad2) (w 0x33544688b2e83b7 0xfcc55f820f0aba 0xdf41718bd917ba 0x8f608e81db1136)) (q (w 0x2afc21b820f1af1 0xb8c5ec8bdd0756 0x8f4436883306fa 0x13c0b281c903b2) (w 0x13e012811d002e 0x5f425d85050191 0x1faa064c36f0bfe 0x1b1c3448a0d173a)))) (q (q (q (w 0x56c49b81fd143a 0x17f430180f90976 0x1e1a0b2c36f019e 0x1c9439086c91646) (w 0x136437a89888393 0x163c0e48a6d0962 0x22cc30681fd148a 0xec211ec5fd117e)) (q (w 0xb4a172c32b151e 0x1c3c40642d389fe 0xc8630689408617 0x7241f783b7126d) (w 0x163c2d284b104ea 0x186430b84d908ca 0x29b440143b98bfa 0x7f4522858f0392))) (q (q (w 0xee41c1892d0bfa 0x131c2bb856d0642 0x13c08e8165047a 0x941b780cf0a3e) (w 0x15cc263423d802e 0x147c08e823d0643 0x3e40ad423d804a 0x8f463184c682b7)) (q (w 0x147c012811d002e 0x22941be830c847b 0x129a202c5f10c1a 0xc4c1fb88a5011a) (w 0x15dc2d2827b04ea 0x186430b8465098e 0xc5428f8025023a 0x8f405f84050c06)))))))) (q (q (q (q (q (q (q (w 0xdf45454405809e 0x101601284050706 0x28fc2fc81bb0615 0x22944358937105e) (w 0x22642fc8b4a8617 0x210422a408d811a 0x131c13d82750ada 0x234625865908cb)) (q (w 0x147c4da898909b2 0x138404644a78c1a 0x129c1c1837d0fe2 0x1014169830b0c1a) (w 0x8f4027811d002e 0x23601280f90c06 0x256c27482b50ef9 0xc2e45288371516))) (q (q (w 0x9408e83210119 0xedc257408d8a3e 0x26d43e8888b0616 0xc2e05f8cfd1312) (w 0xc4c202c27b0cb1 0x33f44da830b1896 0x13ca185c11d017e 0xedc2698d210376)) (q (w 0x19c43e8898911f6 0x6ee45288371116 0x115416981591519 0x15b41f988bf16b2) (w 0x47418581bb098e 0x316c0a2430b8a3e 0x281c39b85f9053e 0x222c44c81a70ac2)))) (q (q (q (w 0xdf43f888a5106e 0xc8418583810706 0x9408e8017011a 0x23611e851f009e) (w 0x115413d81630625 0xfcc45f89b50cb2 0x6ec6118a3f16c6 0x131c2b685730aee)) (q (w 0xcfc263856d04a2 0x9408e8017011a 0x23611e851f009e 0x26d419084650b49) (w 0xdf462581458fa2 0x234436888900fe 0x9408e8017047a 0x243203fc51f009e))) (q (q (w 0x24ac49b81b50982 0x12ec27a8b5d011b 0x58e301836f019e 0x2d740ddc5691281) (w 0x58c2a3821d09ea 0x180c21a854d0722 0xdbc03f804f062a 0x165a0b1c017004a)) (q (w 0x7243458cf71ac2 0x163c26c84b10e4a 0x33c2fe89b51312 0x13040da88ac843b) (w 0x248211ec8b11166 0x158447d80970a6e 0x8f423683b71822 0x236067808d043a))))) (q (q (q (q (w 0x256c27382b50ea5 0x2cc210ec83b1162 0xedc26982b50a6a 0x1f444c4821d08da) (w 0x14dc60888fa843b 0x131c200846d076e 0x2342a381bb0ae6 0x47400b836f02c6)) (q (w 0x23603f804f004a 0x21ac49583ab1149 0x8f62b6889a82c7 0x22641638a8b06e2) (w 0x9463068315112e 0x26d432c853b08c9 0x308c5b181dd147e 0x4740b1825106fa))) (q (q (w 0x64c27a869284a3 0x256c40a87f116ba 0x225c41b8bfd058e 0x14ec599430b8c1a) (w 0xdf461189910642 0x9440dd8a770616 0x13c012811d002e 0x22c2128c08d00fe)) (q (w 0xeac44541d983b2 0x175c2be430b9076 0xc2c1db81db1822 0x23ea0b1c4c102c6) (w 0xdf423688370a6e 0x6ec53b821d0802 0x9440ec81630a8e 0x13c012811d002e)))) (q (q (q (w 0x7620b1c08d00fe 0x2340b18caf067e 0x1fc012811d002e 0x21bc16b872a811b) (w 0xd742b089610602 0x17f425884d91312 0x1a0c4d089ed1066 0x32c02381930262)) (q (w 0x204c07982c70fde 0x58e43d860d17fa 0x264429d8b330755 0x20cc43d816310da) (w 0x13c03f808d1112 0x1e1a027c025002e 0x1874364895d0b1e 0x12f426c87310e52))) (q (q (w 0x1fe2ff85fd0256 0x2312046c1c90961 0x21c40da812b820e 0x94067801706de) (w 0x2b8c4654163809e 0x58e02781630327 0x1cc40ecc6c905f9 0x17fc03f84bd06ba)) (q (w 0xdb43c3407f83fa 0x15b446241db85fa 0x2d5c46984d9066a 0x9ec5d9802e843b) (w 0x2f8c30e85b10c22 0xbe5548beb13ba 0x151c017821d1199 0x32c3fa80bf16ae)))))) (q (q (q (q (q (w 0x1cc434582530326 0x21c401284fd097a 0x13c0b1888d002e 0x2cfc50d402f8bfe) (w 0x1fd45f580bf1192 0x58c44680250196 0x17e40c9421d809e 0xbe017821c8327)) (q (w 0x141c095c0690255 0x23b210ec5ff09fa 0x1304462855b00d2 0x8744648ae304a3) (w 0x5c4388025005e 0x4ac122402f809e 0x17e425887250d66 0x83c30e88cb09b2))) (q (q (w 0x290454f81f504f6 0x2dc41df80bf042e 0xb8c4ac89d9065e 0x3e407988a71032) (w 0x21c4012802f01da 0x58c446883f002e 0x16dc466402f809e 0x9641e685191472)) (q (w 0x5c621865904aa 0x58c4468b57107e 0x22345f58ae3009e 0x1fd403b82b502c6) (w 0x943068c4f0196 0x4ae027802f11ae 0x180c5d08a25024d 0xf24034805d114e)))) (q (q (q (w 0x259440c89490266 0x6741c886d50d16 0x11a415a87250e36 0x136403b84b115c2) (w 0x230438787f513ba 0x153c37940778c1a 0x8765ae83cb1482 0x94095819300ed)) (q (w 0x58c446801710e2 0x1de027802f11ae 0x1fd4065825110e1 0x2b8c30688c91436) (w 0x223400b802500ee 0x13c01788d702c6 0x3e447788a680ef 0x9401788d700ee))) (q (q (w 0xbe0278163111a 0xbc6578107098d 0x13c00b8025023a 0x1542458bde802f) (w 0x4d42988493174e 0x1d0c398868b019a 0x13f42ff84bd12ca 0x18ec2b58942804b)) (q (w 0x1cbc3cc8be51272 0xbe2ff84fd097a 0x26d41f8827512b5 0x13e1c181cd143e) (w 0x35449c856f0461 0x13c40284c5120a 0x13e00b885d119e 0x22741be835502f5))))) (q (q (q (q (w 0xbc4a58077809e 0xbe00b88cf10ba 0x2f9431d8c4b1285 0x13f425e872f0f32) (w 0xee2083c51f0bfe 0xe0c2eb84c70ae6 0x220445b8805076e 0x33c06f815b0e1e)) (q (w 0x1f7c28f885d0bfa 0xbc083894b0c1a 0x512095c017119e 0x22745f3837d03ba) (w 0xbc083894b0256 0x147c00b88cf10ba 0x1c2c17a8248805f 0x22043cd87930d66))) (q (q (w 0xe44029824d0c62 0x287c1f881430552 0x3544028383039a 0x160c2c08585017e) (w 0x15a449c41078bfa 0x51620483288257 0x58e095815b925e 0x15fc2628905020e)) (q (w 0x41e27e85ff0b06 0x131c2bb81471285 0x209c44082850f6e 0x3cc06780df116e) (w 0x217408387df01f2 0x3b428f8017119e 0x1172083c4fd005e 0x4ac49783d50812)))) (q (q (q (w 0x22da0bdc5830afe 0x15cc3ef83f301f2 0x24142bd84c50ada 0x41c44e837d02f6) (w 0x41e0178017119e 0xf020c9c29f0b75 0x267431a82b50bae 0x3cc45b88271756)) (q (w 0x1834076885d01f2 0x1dc3ef41dd9296 0xbc083894b03ba 0xbe00b88cf10ba) (w 0x15fc26081631209 0x130c3ef80cf0b06 0x32c68089d280ef 0x13044828163017e))) (q (q (w 0x130c3ef85830afe 0x1dc44e41079246 0x233c0178923020e 0x37c1b7402f802e) (w 0xbbc66e875480ef 0x24bc204814517fe 0x24144a5812b0bfe 0x1dc3ef84c5009e)) (q (w 0xbc2c1857f0bfa 0x5ec482404f802e 0x13c44e837d098a 0x22da03bc017119e) (w 0x15b444083f3067e 0x1f7c26383210af6 0x147c027889d00ee 0x13e00b88cf005e))))))) (q (q (q (q (q (q (w 0x201449780cb0289 0x1e42ba87df120a 0x248c65784c30982 0x21742bf802f009e) (w 0x5e00b88cf0b06 0xbe3e484c510ed 0x13e217896714e9 0x1de082821b14c1)) (q (w 0x33aa03cccdf0ddd 0x126c61540df8382 0x2fd2083c4ff1342 0x1e1a0b1c0630346) (w 0x26844ae84b11752 0x1cca0bdc5fd13da 0x77600a800b0022 0x25742cc84d917f5))) (q (q (w 0x8c620485f91342 0x1ce425883651475 0xf0c132424d89b2 0x26d404c843d0b3a) (w 0xd5c67983a68133 0x28343a58a4d17ca 0x1b04363896512f2 0x7f406782fd15aa)) (q (w 0x18fc27e85ff0bf2 0x53a128c3410362 0x1a3c41c8a330522 0x193c00182ab0d76) (w 0xd8c1af8b9f0202 0xe8c01c81a101ce 0x35c4fe84fd0682 0xf45124003818e)))) (q (q (q (w 0x15ac2bb890281cf 0x24840f588028203 0xe2c2da829a829f 0x894481425386ee) (w 0xa1626287dc844b 0x1b2148c5d50535 0x13a430d406d8366 0x1674148429f8c1e)) (q (w 0xd040da83688523 0xa42163c0170557 0xbbe2b589b510b2 0x7c42fb84d5083d) (w 0x17541488a390026 0x13a41ee42918c1a 0xa4430a880304a6 0x3544a0860d05de))) (q (q (w 0x94e2b58545058e 0xa462fe81fd0595 0xb1e2c784d906d2 0xc41283bf1621) (w 0x17fc42c89390fba 0xb2e06781e90c7e 0x167416386190be2 0x94c155856b0b7e)) (q (w 0x25e45fc42c7802e 0x166412a871b0762 0x13f42ff892d0596 0x13642f886050c7e) (w 0x16fc163861d0c2e 0x5c12982ab0ad6 0x14c10b8a98858f 0x1e340a183310d56))))) (q (q (q (q (w 0xddc0db810f078a 0x1f7440188250812 0xe41ae892d10b2 0x2fc06782c706ba) (w 0xd0412989fd0556 0x15ac44d856b002e 0x26449642538202 0x20044118c4106ee)) (q (w 0x22cc3068aa315d6 0xd040da8855126e 0x5d41484099802e 0xb1e1e18bd282eb) (w 0x5d62c781751259 0x5d60ba89b51281 0xbfc55e82d9116d 0x1b245068c871a16))) (q (q (w 0x1e343ae875b0dfe 0x10d40fe84090aae 0x2a8441142cb8bfa 0x22cc4008aeb06ee) (w 0xbfa177c855126e 0x218436486950bd6 0x342c55e86530e4a 0x1e342bf86ff190e)) (q (w 0x10d40fe84090596 0xb2e06380d70bfa 0x5c1a0835d05de 0x5d204cc09901aa) (w 0xa3a04cc0990ad6 0x33743828605190e 0x1d543ad861912f2 0x17f4148855709b2)))) (q (q (q (w 0x5c31f84fd0bfe 0x26da0bac40903fa 0x166445a871b12f2 0x187430b84d90c0a) (w 0xbcc1b181750b1e 0x18fc27e83410596 0x15ac1558369002e 0x26604c85bf002e)) (q (w 0x216a0bac2cb0369 0x1ca439689a1158e 0x12ac4308417149a 0x3fc166808b0bfa) (w 0x17fc1a080770446 0xda2155c4fd05b2 0xd0404c835d02ea 0x4041298afb002e))) (q (q (w 0x94e05e87dc8133 0x6d406782cb8ad6 0x2a0a166c0170682 0x3dc37042ef834a) (w 0x340c2ff84bf0972 0x27b44b2830105ba 0x137409b86830d02 0xda2179c5fd034a)) (q (w 0x15ac49042cd859a 0xc2e2b5876e85eb 0x2bec04c82cd0201 0x2af204cc3490ae2) (w 0x1c145068c871a16 0x338c3e941018812 0xca60e48936859b 0x28e42db81c90e2d)))))) (q (q (q (q (q (w 0x15b448643298652 0xca42c789b50693 0xd562b688fe8653 0x12e427a832909fa) (w 0x232194c71b12ca 0x15b4480408d8bfa 0x26d42c7808d06e3 0x2b445d643b98692)) (q (w 0x12c438d897909fa 0xbf403283550783 0x12c439286c903fa 0x5c30f86a30bfa) (w 0x1cca1dcc3b906e2 0x2c00a80110ada 0xae43208b1e8787 0xf162b68909103a))) (q (q (w 0x259425c80e70979 0x14644c383c50dc6 0x16dc1c88a3909ea 0x7a400b8349056a) (w 0xd40ab40e788d2 0x1acc0abcaaf0492 0x12e453d87310366 0xae427e81fd03d2)) (q (w 0x299c58084bc87bb 0xf74512803f007a 0xfe27e81e90572 0xd521eec56d1211) (w 0x1a8c1b883dd007e 0xf0c23480e70c3e 0x5c06780d7018e 0x10be0fe837087e7)))) (q (q (q (w 0x1c941ae86c905fa 0x17f41f984b10772 0x26d42c785528773 0x7f403285eb1282) (w 0x17f425887211646 0x208c28c8bcc87e7 0xfcc38b89371166 0x5c068816505a6)) (q (w 0x240426287da82cb 0x5c068816507e6 0xbf41e0806482cb 0x17f425887250d92) (w 0x7f449643c18c7e 0x3440b283c108ab 0xbf20b2c921002e 0x1b240b2835d08aa))) (q (q (w 0x3442fe84b10e4a 0xa144814165802e 0x15f222ec0cf08ab 0x11740b24465898a) (w 0x136427484f10772 0x59604c801701a2 0xee614d85b906ed 0x7f44598855126e)) (q (w 0xe2c18082fd05b2 0xdb417e446d86ba 0x1b241b881fd011a 0xdb62fe84b10e4a) (w 0x1864253c60d0691 0x282c2928d18895f 0x163c1ee84bb8c82 0xd741a4860d0c2a))))) (q (q (q (q (w 0x2082269c017095e 0x24ac1bb8205087a 0x1a242698851130e 0x11b436286c70ee2) (w 0xdc42fe8017095e 0x1bbc19483a6895f 0x250c4788c3308d2 0xe9a194c0f70bfa)) (q (w 0x7242c085a906ae 0x2fc21d3c5fd094a 0xca42d18265077e 0xe9c431882b1176) (w 0xb4c56a83d701da 0x13f42c780170362 0x29345ca807885a7 0x1ca43b680798076))) (q (q (w 0xf7415c817b0d56 0x137c26d82d303d2 0x7f400b861f0d46 0x183c30883550b1e) (w 0x34430e86190be2 0x14943dc42d3802e 0xf415c8a0b0dde 0x293425e8be507ba)) (q (w 0x103c1aa84fd09b6 0x1dc450683570966 0x1b14363896512f2 0xb4c1ae82fd0d82) (w 0x1a8c06885fd03fa 0xdc401ec0170c3e 0x34404c836d095e 0x762169c165002e)))) (q (q (q (w 0x12c41f9872506ba 0x24f20ecc1fd0bfa 0x183430a858f0976 0x1b143b881d91282) (w 0xca60fe80d105fa 0x5c0b3835d1242 0x1e21b6c92d02cf 0x1aac394876d06ae)) (q (w 0x24f415c817b0392 0x7f400b84df09b6 0x18742c7808d1242 0x1e600b861f0d46) (w 0x34642e88c6d03c5 0xf8429283970742 0x2f944f482b91416 0x25e427e84db04a2))) (q (q (w 0x1b9436287710d82 0x2834258835713da 0x17f40fe82fd0d8e 0x1a8c03c835d1242) (w 0x2c2203cc0170c3e 0x187430c858f0c0a 0xdb403c892c811b 0x5c068809905a6)) (q (w 0x6040b4425182ca 0x2bbc51c851d030e 0x7c40f98c6e8303 0x16e41bb81878026) (w 0x217c22284670302 0xd2430686190c2a 0xea073c0bf01ce 0x1d5404586b312ca))))))))) (q (q (q (q (q (q (q (q (w 0xfc16788610eba 0x13f404685810b52 0x33c0f480c701ae 0x5c31e82b903fa) (w 0x16a465485d0811b 0x18f415c803f0916 0xe744de403f89fa 0x1ca41f0803b097a)) (q (w 0x12ac3c686e50d56 0x2341ae8039007e 0x39c31e835509fa 0xdc41ee81fd0572) (w 0x31c06b80cf002e 0x3440b2825108ba 0x19201fc099002e 0x1962fe84d9085e))) (q (q (w 0x22ea046c5b90535 0xe2c43189510772 0x163c253861481cf 0xc0c3628b230aa6) (w 0xee20b2c5fd03fa 0x22cc30686190716 0x1940b28855126e 0x18641ae832880cb)) (q (w 0x25040ec860d09b2 0x344032892d1242 0x180c2f185e5002e 0x290c0ab40658bfe) (w 0x146415e83c50dce 0xad451c839109ea 0x7a406380d70b6e 0x7f432082b9019e)))) (q (q (q (w 0x13a427883c282af 0x163c47182fe82cb 0x59430c861506ba 0xd240fe860d02ae) (w 0x1f720abc5fd06e2 0x27a44c3815708ca 0x178c2ff8065019e 0x34404c803f0bca)) (q (w 0x163c0e4403f802e 0xd741b2880d136a 0x1c9436481fd05fa 0xd940d583e880cb) (w 0x247c40082b90c82 0x1c9437680651266 0x29b42b687fa82af 0x59600b815706aa))) (q (q (w 0x76648f8a6d1001 0x1c943ff86c9197d 0x7ce2fe84b10782 0x7f40f984d90079) (w 0xdc400b85ff01a2 0x5c068809902ca 0x13640b3403d807e 0x17f40ab84b103b2)) (q (w 0x1e20abc01701a2 0x3440fe81f309b2 0x1e600b81570bfe 0x1e448f89fd1001) (w 0x26400b803d02ae 0x3540bc403d807e 0x25d201ec03f007a 0x236c40e88ad12d2))))) (q (q (q (q (w 0x2bb42dc829b0d82 0x2624272838b08da 0x13bc2608849121a 0x1e628f8224807f) (w 0x5c2fe80d1007e 0x1a9c37c849c807f 0x12c422c80630b52 0x2abc12485cd0442)) (q (w 0x2e5c0e48d951a32 0x5ec2c786ab0eda 0xae42ff85fd0c3a 0x55e0fe80170c7a) (w 0x12c4092845f00fd 0x2b643b88a0d0492 0x282c17e86c50d8e 0x17f4064815706ba))) (q (q (w 0x5c31e82b901a2 0x2424480898703fa 0x147c260890511b2 0x26401f84ef02b2) (w 0x3f44c6403f807a 0x17ac2f184b90b9e 0x13d42d3881d006a 0x2d4455782490aa6)) (q (w 0x2c8c3b88b5d15de 0x1b1c63d896515b2 0x97c2c786c10d8a 0x186430a82fd0822) (w 0x18341b2824d0966 0x1fec15c81fd00ca 0x23644848901121a 0x5c1e984c11092)))) (q (q (q (w 0x2bba032c51f0bfa 0x344032407f8b76 0x6944c34065802e 0x1fec31e83651416) (w 0x147c26089091202 0x5c04c803f00ca 0x33c4c3403f807a 0xf601e851f007e)) (q (w 0x195201fc4c110f5 0xefc3bf403d807a 0x2f943c78bd080cb 0xd8c61d86e28193) (w 0x17fc01c8a330746 0x288c259403989fa 0x294207ec41117e6 0xe6410c8aaf0d96))) (q (q (w 0x1b9418c84bc824b 0x1e0c36089ed12ca 0x1dc3278d4b05fe 0xb640fe82b90bfa) (w 0x2aba0abc603024a 0x41410d85230d56 0x13ec27b85cb0116 0x31c06b860302ae)) (q (w 0x5c15c80cf03d2 0x16a463a872c82cb 0x26f44308b8b097a 0x17fc06781e90116) (w 0xea0b3c4db09fa 0xea0bdc6ab0e52 0x1e6c3ca86b3145e 0x189c2d58b248077)))))) (q (q (q (q (q (w 0xd8c1af85e70076 0x5ec4ae878d0aaa 0x137c26d803902ce 0x3240ab82b90956) (w 0x13f42fe85ff03fa 0x35c06380cf03d2 0x1e3437283e08077 0x193c21f8d4b081e)) (q (w 0x7a406380d70116 0x1b2c55740c9819e 0x324082821b07b6 0xae42ff839d024a) (w 0x13d427f8d048193 0x1d145ea82f082cf 0x268407b80f10d16 0x7262588ae10e4a))) (q (q (w 0x2bba0ecc61104d5 0x26742b485190326 0x7ce0878bcd0792 0xc12126c60d0c8d) (w 0x13c430a42518ae6 0x94401e425f8b3e 0xfec4ea8356807b 0x3dc02a850684a3)) (q (w 0x163c3b88d1884d7 0xbc64d08ba485a7 0x198217ec5691169 0x201c49243298362) (w 0x4c45ea852d0a62 0x1b9c37586850e96 0xd5602a81348263 0xf601e823d1125)))) (q (q (q (w 0x227c1368221047d 0xfa432783a10d4e 0x1ac407b812107ce 0x30406680250dd6) (w 0xae40d885c70b16 0x48627e80170c7a 0x12c20a4c1b50291 0x1b244d0846d1432)) (q (w 0x8f62fe87770eda 0x11b426c8a5d0d8d 0x174c2c789b50c2a 0x24dc400860d047a) (w 0x55415c81b50bfa 0x15a400b8641092a 0x15f211ec01701a2 0xd74590426d8846))) (q (q (w 0x18340f98619116a 0xf6426c8941104a 0x1b244d0874b0962 0x5c3bb876d0eea) (w 0x68441243578bfa 0xddc1c883cb1362 0x21644da8aef06ba 0x163c2d389411006)) (q (w 0x9b41ab85d30ba2 0xae40aa82af047a 0x3440a484950c82 0xc540ba4149802e) (w 0x24cc15f835d01ce 0x202449e89510ad2 0x32f411040e781aa 0x2abc1248bed00b2))))) (q (q (q (q (w 0x59408086b10eea 0x35c49b894b03fa 0x125406781e9018e 0x59600b82b90c82) (w 0x321c2948b950835 0x1bfc3a2876d1a16 0x102415f835d0f1a 0x190424a80cf03d2)) (q (w 0xdda0bac0170572 0x208c2d8823d887a 0x14a41ec819109b2 0x2bba136c8550a62) (w 0x163c2d389b51106 0x1dc42e985d106af 0x9b43a787490dda 0x2fc0b281751002))) (q (q (w 0xae4320849501aa 0x24b2136c569002e 0x344136894102ea 0xd744294175802e) (w 0x209412681a107b2 0x7ce42c851f03e6 0x163c26c8ca90ba5 0x93630689b50c32)) (q (w 0x2d7415a85171a55 0x209412683770796 0x97c0f988b515d6 0x250440188590c1a) (w 0xae41368175055e 0x35407384950c82 0x39e00b80d10292 0xafc4da85a11265)))) (q (q (q (w 0x2a8c37988090716 0x20ac5ae88bb0796 0x5c431895102ce 0x24da0a4c4ff09ea) (w 0x2e741f341678ad2 0x1ddc3b686ed1342 0x2d742d383910f02 0x6d40b381759472)) (q (w 0x125415c84f50bfa 0x7ce00b81490c82 0x5240b2854702cd 0x1684379416583e6) (w 0x327c42e892f104e 0x12b44da824900b2 0x14841ae82fb0b32 0x1acc4d083e707c2))) (q (q (w 0x1e043bb876d0dda 0x169c2dc839104db 0x7a40b28a3916ba 0x17f40f980cf018e) (w 0x13fc27b84fb09ea 0x52415c8641092a 0x5d44a04165802e 0x125427a80d10bfa)) (q (w 0x5d600b82b90c82 0x169c1c882a304d9 0x7a44a08a3916ba 0x5940ba80cf018e) (w 0x52424a86410572 0x13d427d84f709fe 0x5c06885fd01ce 0x204c11e861881cf))))))) (q (q (q (q (q (q (w 0x20cc29483d909b2 0x102461841498c1a 0x28d43a289a1092a 0x5240fb81658e8e) (w 0x5543f788731102 0x21fc00b8641092a 0x1c542db887e8293 0xddc63d87d109d2)) (q (w 0x13d451c8b5d0546 0x18340aa87ef0292 0x221444484950c82 0x39e00b80e71066) (w 0x52634185e51675 0x59a0aac5691265 0x59e00b80d1036a 0x24ac0b380cf02fd))) (q (q (w 0x237c459416781ce 0x16e41ae88230536 0x13940f5825515da 0x34320bac8550c1a) (w 0x2b84106895f0c9a 0x1a410280f30d02 0x130c67b87db032a 0x247c2fe8017062a)) (q (w 0x5fe0da892f11ca 0x12c426c8aed18f5 0x208c3638b51141a 0x22cc16c88df14b6) (w 0x5d4400836502fe 0x17f400b891f10aa 0x3442b481b50c1a 0xe4469c4175802e)))) (q (q (q (w 0x1b34577829b1042 0xe2c3c685b9087a 0x102415f835d06ee 0x9720bfc91f10a2) (w 0x23626187c7011a 0x23426183430511 0x5c0bf81eb0716 0x1ffa046c0cf0c1a)) (q (w 0x3540468d590986 0x39c06881750ad2 0x31ea0bac167002e 0x5fe48f8855171e) (w 0x31ec27384eb1add 0x35404687ff0fda 0x15a4306817f036a 0x28e45ae85b70b72))) (q (q (w 0x3440b3817509ea 0x1872046c0e7002e 0x59e1bb861903b2 0x8120bac08d1281) (w 0x5262fe8c950292 0x139457687dd104a 0x7ac1ae801710b2 0x61c27241d98c1a)) (q (w 0x2d7455b82a30896 0x130c0ec84f51472 0x5c068860d1242 0x22d40a4821e830f) (w 0x1f7440183d706ca 0xad403f4149802e 0x76626c8c7a80ff 0x52649080bd0291))))) (q (q (q (q (w 0x69409b8ae907bd 0x200c3ee836500d2 0x13d45ae8391017a 0x61c49e82b90292) (w 0x1f720a4c01701a2 0x24840c3c4c3019e 0x39c04681750292 0xa6c46f886e811b)) (q (w 0x2bb42dc835d1026 0x20cc27281eb04aa 0x343c0ec41498c1a 0x5d627a8ae116ba) (w 0x6946b2818d01e6 0x20cc44080d10d86 0x21ec0a487ef0c1a 0x1f220a4c0170bfa))) (q (q (w 0x21ec0a4818d8986 0x23444480e710fe 0x524067818c8293 0x236073808d10f6) (w 0x22cc58886c911f1 0x346415583910eee 0x18642c7835d0b12 0x208c26c84950c2a)) (q (w 0x24bc12884df0072 0x17f40f284db0572 0x1872073c1b5002e 0x334c1bb879705a6) (w 0x5262f8810f188a 0xc1c07f85a9193d 0xe7411182f700ee 0x39c0a488b305b2)))) (q (q (q (w 0x137c26d80391046 0x79424a82b909b2 0x5c49788551266 0x13f40da85ff0bfa) (w 0x26c2b4880104a2 0x27f430f86a3036a 0x338c4e640e7802e 0x1dac1cb86c908fa)) (q (w 0xd7468c85890eee 0xae430a86190b1e 0x3fc205864e8293 0x88c17b80771a96) (w 0x146c45a82d90556 0xa0c41281490be2 0x24e442c81670072 0xae426c84df09b6))) (q (q (w 0x17f449e81e5092a 0x24b415782510bfe 0x200c00b81b509fa 0x5c35189fd01ce) (w 0x6d404682350c3e 0x19201cc01701a2 0x13bc30a861904fe 0xe4415b40e790aa)) (q (w 0x128424087b3031e 0x18720a4c5130a7a 0x6361bb82650b46 0x1c5c0c6822b1395) (w 0x17c430786110292 0x6f442a84ef01ce 0x142c28282f081cf 0x3b409985070d06)))))) (q (q (q (q (q (w 0x5f441188b301ce 0x23943ed80690d2e 0x6d42ff85fd125e 0x5c31e81590a3e) (w 0x6d404681550ad2 0x130c01c801701a2 0x69412d40e78072 0x18f45e4814980d2)) (q (w 0x200449983650572 0x203c17984b082ab 0x69409b86831342 0x20243f1836500d2) (w 0x5f62fe894311e2 0x234073856902a9 0xe400b80d1036a 0x5560da892c81cf))) (q (q (w 0x12e468c84250965 0x1b1c4b28771141a 0x163c16686c10d8a 0x5c0a7861506ba) (w 0x53e49c88e90bfa 0x1ed43b28c1f18a1 0x2c540c581ad02a2 0x85c14e82950452)) (q (w 0x53c2f8860f0666 0x209407681bd077e 0x147c2ff826b0a0e 0x1a5c15c84ef02b2) (w 0x5c31e806910b2 0xf5c45a828304aa 0x17c099414f802e 0x1c944d0868b172e)))) (q (q (q (w 0xfe45bd405f974a 0x142c282805f07f6 0x1a442c8167029e 0x13bc0ac851f0bfa) (w 0x24f43ee85ff1272 0x52202fc4c302aa 0x18f440187dd06ca 0x2f400b817d0572)) (q (w 0xe428f80e700be 0xe6046801701a2 0xd74147846919fd 0x17ac2f382ff1aee) (w 0x1e64363875b0aaa 0x6dc0fe84090202 0xc2b4882b1266 0x17f44a1892709fa))) (q (q (w 0x7a406a80bf0bfe 0x187c00b86a3019e 0xee01d83348007 0x12f464982d91379) (w 0x26844b28a33095a 0x1d143a184190dda 0x17f422882070e9e 0x13f406781e90bfe)) (q (w 0x342c4b38a4c80bf 0x280421f808b0832 0x17c25584df09b6 0x7a401d892f00bf) (w 0x134205ec2b9019e 0x10fc346814b0a0a 0x2c3c045864b06be 0x1b244bc817b05fe))))) (q (q (q (q (w 0x16442f585e708d2 0x1c9438d89a10e3e 0x166414886951662 0x17f426c84f109d2) (w 0x31c06b80d50bfe 0x7f449180cf03d2 0x5c05e891f0812 0x16441ca8ce481cf)) (q (w 0x22c32589bd0b26 0x5ec25c84bd0f16 0x26844b289791646 0x7f42ff871b0e42) (w 0x7a406b81570812 0x2bda080c0c7019e 0x52e20b848908fa 0x25743c6835d059d))) (q (q (w 0x3b40e58142829f 0x104c25e80530f62 0x1aac37f87290492 0x17fc0808599029e) (w 0x7f449182b9017e 0x5c05e891f0812 0x556087806482a3 0x3242d888b10716)) (q (w 0x14342828821039e 0x247c073814b02a2 0x2fc05e88511246 0xc30f80170d46) (w 0x202401d88008007 0x26c2b480030ffe 0x1a8c01c80d501a2 0xe046861f002e)))) (q (q (q (w 0x24e406781e900bd 0x24f449080170572 0x5c06886a30006 0xe01c808d0c3e) (w 0x10a43538bed0441 0x2abc12484b90c9e 0x1aac394876d02f6 0x55c0808599029e)) (q (w 0x7a406380d70bfe 0x5c31e82b9019e 0x174201dc40903fa 0x1b943b683e10c4a) (w 0x16c4242835d0f1a 0x14346a281bd0a7a 0x356c204803b09ea 0xae406787df017e))) (q (q (w 0x13bc00b8d570c7a 0x5c06885691ab2 0x130c0018039011a 0xe400181870006) (w 0x12f4267814c8007 0x1a4432780f1016a 0x163c47b82871a96 0x1dc45cb861d0406)) (q (w 0xd741af86c912ca 0x1c9438d87211342 0x17f420484b300ae 0x5c34b863d0bfe) (w 0x22040ac84ef03ee 0x26c06887c910e6 0x5c0468003110a 0x7dc20480568073)))))))) (q (q (w 0x1f2401c87ef06ca 0x221431e88731102 0xe600b808d0006 0xb9c36488f700d5) (w 0x12f401987250cca 0x2b2c259871910c2 0x10240b2814b0ec6 0x125427e863d0bfe)) (q (w 0x7dc2fe81e509b6 0x21cc44080d110f6 0xe4261811d110a 0x21fc00b808d0006) (w 0x338006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,626470202069163815955931242537),(5,119860593524869),(7,15099961385),(8,119860593524871),(10,119860593524883),(11,16979255360),(18,11693429349792574127016454870991806264442297171989),(20,56826192044946766194032708),(23,92363808899096),(24,92915846799425),(25,626470202069163815955931242516),(30,1139509673046237256),(31,110512193667112),(32,35061357778233595070152712),(33,6494006103054195196039),(34,113263121064073),(35,11274756136),(36,6678478045741919027240),(38,1135039057156775977),(39,28412966823213871336448008),(40,4016352904779426658705620790739079),(45,16174874696),(50,8523220015354494574742),(54,5354796317494725334120294602817540),(55,178283314408939000453610389508),(57,9335043398231032996002),(59,292182262238096389306319183879),(60,15436881992),(62,67405731727066671241920652),(63,9408979020254427988142),(65,5903665252851260727429),(69,1842008535035191302),(70,626470202069163837397347672117),(75,1148544911525994671),(76,1139543208956854359),(77,15033630793),(78,9334867739151518441540),(80,92365419511832),(82,6493907013966452818001),(88,86441664369572614550757395),(92,8191075032088595030158),(93,631406246227570903356657623197),(97,1384534),(108,163423802254450952530827460612),(111,869298094457741465),(117,15200693639618763554864),(119,3802451302025121326919517501518510583019937812),(122,10330424401798990340103),(126,287232616557405024742507970565),(131,844309262526116190051662815249),(134,13135149197371340521508),(137,1135007722082852996),(140,72544367589844176610787472),(141,100066162565253),(144,344386859110597568385045865574296822423573),(145,86443915016481287933517846),(146,2393604138207550880198691016532009),(147,1540278906014588953),(149,1876075),(151,1139534412930850964),(152,29322804000469189843177311441270657254291365109780),(156,316948316947818711233319067679),(159,190836766440962778467814689807359223736521949992230985),(162,486444291670482964),(163,2576145823432560005548163796729873),(164,21269128709410061599047047867854430228),(165,4685981957011295297609),(169,15385724105625223053380),(170,8523220015354494574745),(173,8412201745201760903188),(174,6490688005465923810244328287346709),(176,38386973832971928358617110),(177,138663793022593125914163445777),(181,26296830116542307146866696),(182,67405731857672160349945996),(185,127008626212960),(186,2843689420111038946295528661342915981444562964),(187,9408843892471176093750),(188,10469572636),(189,125732639063366786282192903),(191,626473226154771477572208066656),(192,42374274404601083984714829197982466188),(193,9335052400478323998774),(196,93091014622876103306788905),(201,1080995317645164711),(212,4722803376017522270225),(218,3726571096452010156052),(221,17047527550),(225,725163659088871452),(228,95791568451125102252924856928923738224213407146647572),(231,725165861937872926),(233,8301958157414907936913),(237,59156893421050835583685747247709192212),(238,981897982156275784),(239,104465887043719),(241,2292182188181463838263381710028846),(243,127004867887144),(244,548888),(246,174245675508139090027404015092981708333077),(251,127004868116520),(253,13490126872),(256,626465669335322666810002841609),(258,84628017399257631876653076),(260,8892344074404334141599),(261,38689795646745686802243616),(265,1026915284316102788),(266,95792573289266243035187719449676721268377063434371078),(270,77078356084380279527194783),(272,1324087980348203014),(273,314472436869225420590152081430),(274,15435825224),(275,702644564998111364),(279,84628386334138555909193748),(280,126039851594102634177142857),(281,1035923583082487942),(289,9297726496392966553624),(294,5172640903415290757856179406897200),(295,38387564128782288004128776),(297,15435825176),(303,1139548160047816861),(304,93394242224481038057799728),(305,1139510222534189209),(306,102266259734690),(308,14905446628856175190060),(309,292182262238096381608059895815),(315,7121267467951591915677),(316,125355601207437),(322,15436685336),(329,7140254970162571326901166010916896),(332,631425893449103168347026399385),(333,9408979019151762096290),(335,1139540462795194525),(338,15369175064),(339,869294244757758097),(342,14610330271413866733609),(344,89464237186550213382578184),(345,33234391738859704156280202251737440276),(346,140204712779966),(347,38688024583643434395533329),(349,38689795678257688443428881),(350,316946805790553188051276202001),(353,229254953140297),(354,72845455265533977341075596),(355,1148522919883980959),(357,16174022680),(370,69520355926840925008314536),(375,103063324451094243114647560),(378,16175071328),(380,2596462900193605425565408629866544),(382,15369420854),(386,15369568328),(387,316951037621289723150257864752),(388,2453326996412248309950269456146960132633690137),(389,16175079448),(396,6490688005465850023271882746552343),(397,11437260579666835849238),(398,12214403126),(400,15369765016),(401,6715326459403781218327),(402,106390194929469984247898137),(403,4280131069392286613572),(404,240188780588150950707293528084),(410,38387564191842029508681801),(412,569507732995346904683079950470),(420,139653479907400),(422,38689352906871869996138569),(423,126035017979635242799349786),(426,84626873593025476285349895),(427,6491002499057851036670970294632496),(428,2064553),(429,1148524020133937318),(436,1974372),(437,66797874355108026534985801),(439,92362802372633),(441,851279847053607069),(443,1139514621251829917),(451,10469802012),(454,163423802254450953630540414980),(455,8412530504126200815645),(468,127005673422900),(469,76472970819338938034225314),(471,38689795646745685527109661),(472,8486358058452854882472),(479,860288145685758111),(483,77078356093389130800758808),(488,13134604253569890197540),(490,9334899277542714024009),(492,106390194929467234999345183),(493,93696437024588977114882070),(494,131956898398280),(497,111225898279995991260733488),(501,250082023889224098342498541576),(502,58337681405932862709162129),(510,21103786607844569405611934390459736085),(511,89464237146016167670128648),(512,12214632502),(513,4868332962467376102307160998584374),(514,77078356133928124919808165),(521,12101573059248096878609),(525,262472608211071987804453117958),(526,1468220762757849094),(527,14631461010),(528,881489779466072385642467991620),(531,6752319048186298007582),(534,1135007172259405847),(536,9335137972171255128116),(538,1491011),(539,57430728741758966143418408),(540,34156139337732941200752657),(541,106390158108042180115554321),(542,1148557008703971487),(543,15053020595190753755202),(545,923326993851793540),(547,10330568525232933593096),(548,932334193106534532),(550,13134604253569889935365),(551,986377388634980484),(552,871548477969117336475181703241),(553,119860593524899),(554,15435628568),(559,61147084234341886522307875069946626076),(568,292183168932501633224937979935),(571,12101501001654058950673),(573,9334899277542714024004),(574,15237582624165011775561),(585,12987084350772744921120),(591,1139536612424065172),(596,1144046262788145329),(614,15503982744),(619,1148524020469334175),(625,262470492037476332790977044486),(626,9408979012004332454045),(636,122408425186410819356295234),(643,292182262238096372811765547016),(653,824256600089026713),(659,9334921800491002609824),(663,123707272380440),(673,2596462902913983667603504900849696),(674,15436906723),(679,1148557008569860269),(688,1139516821281816738),(690,102767107193252800906035220),(707,115457138711701987074252859),(716,186923755470921),(717,1139543210634682525),(727,1648386740299874350),(728,626470203840285489743847989396),(734,105015844151461),(749,115457138711697588155506750),(752,14093889002892771967038),(759,344403476630953371046973670445647983198356),(762,35062243113862742071738376),(777,9408663734191759048854),(784,9297848146915528572982),(790,2596462899286320620911296640319520),(802,38387674854286573885956116),(804,7121289991447286882449),(805,1787965337157812228),(807,1823994134176776196),(808,3318039),(809,1842008532686258180),(810,11274879016),(811,125733007899171268701061152),(812,9408979020254293754028),(816,28412966746644428917776404),(817,3318025),(822,3481873),(825,1769972931565568044),(826,14352044320389790793794),(827,139648580722783),(830,3252503),(836,3514649),(837,3547417),(841,28412966746644428917809177),(843,38386604798998065944141844),(844,19608161693956502159775958209858347030),(845,12618144956902162440271),(846,3547423),(849,1144046261780881473),(857,3547433),(858,14499618272979467206722),(859,1783483730447679532),(860,262472305979671133941301526556),(861,1819512527466643500),(862,1842030525603495980),(863,14942340130748496445506),(868,3547445),(874,3547447),(886,3547457),(887,262470492037476336092599304198),(888,247610980104290664207699984388),(889,9408839372378203242655),(896,869295345343258784),(898,3514697),(900,188022327369783),(902,59153039386853682979863839950181269526),(904,15938536383718563266610),(915,15053034108739421585474),(917,1148557005482770607),(919,3514711),(921,900800198816596040),(922,3813849398691596206643644229195585451200757764),(924,9335047906772287815708),(925,138548264091780),(927,12950091770787864870978),(928,1143994578694602878),(933,3514721),(934,1080944183911415920),(936,80273342496854),(937,981897982156128310),(939,9335065917328345809041),(940,1040435979809603759),(944,32946918338680239438708780),(946,126453636186244),(951,15436881944),(952,3481969),(956,7121289989798019465361),(957,1008886589873487968),(959,1040435979809554582),(960,111225898279995990119817257),(962,38387896309796549140422687),(966,126034243243405744561102889),(975,725166961448943632),(976,725163654659670032),(994,1080994217999302833),(1000,140204712763580),(1008,17613609726801645310645872814238875652),(1020,8412530547011919970441),(1027,15089828501747556081668),(1032,711649014467035166),(1037,1139511323186667668),(1044,119988322751631005075972102),(1048,229254953050189),(1050,4868253721004279430196851724968009),(1057,1148524020133838998),(1059,2188499424929778551895366339431402896601815800320453255230),(1063,1072075116632156291904443719688),(1071,9335178533160573698252),(1072,15053020599040051101762),(1074,900803498021822473),(1076,1148555358832697527),(1082,77078356052838589796892830),(1096,1144039663100477509),(1103,14905541226988472623148),(1108,316951037510550711912844738592),(1109,1035928531757072412),(1139,1148524019664150688),(1141,15369306152),(1147,762606126775057607192802918405),(1149,9408978994412750389408),(1155,846844682090599976554904084511),(1163,846844682201280440997161394207),(1181,122406174453919455710953476),(1186,17614319630945720442027993338986151940),(1194,7140037126569380650452825112502345),(1196,104465887043734),(1198,3416421),(1201,869294245831483545),(1202,3383639),(1204,3383607),(1206,84628017358724685541613588),(1207,26296719373020321737318425),(1208,1265576372786094102),(1209,1540282755446104086),(1210,93694961032856553415680031),(1212,3383679),(1213,2596462901704172359219746791940118),(1214,4722938487854835621919),(1215,1062970470419120180),(1218,10268442696),(1219,6443040792),(1221,35667038335313449356550151),(1223,732915818180908952998807633928),(1224,1148557007965921461),(1225,35062058808573584008781849),(1229,2548021),(1230,1148518521434792086),(1231,1148518522240098454),(1232,3416405),(1234,29319919527915765629190164),(1235,83569595187224),(1236,12987079838376353341469),(1238,2892097),(1239,11843386209406458396704),(1240,2596388618047743710802222395031584),(1241,85772108734599),(1242,140204713017532),(1243,115457138711704185023766583),(1244,2810177),(1247,2629943),(1248,76473044408106264148779029),(1252,13134635787013820284964),(1254,262470492037476332793191841836),(1255,103366241001619),(1256,96721039014926686376820768),(1259,1040455766186188839),(1260,6752323571581363339412),(1261,7047444454062500708488),(1262,1139548159443640477),(1263,316948316947818711231037153302),(1264,9335043396581027332258),(1265,96721112801902981215027232),(1266,6198831172421740118044),(1267,106692426240241958711066656),(1269,9371635123209427206198),(1270,3416373),(1271,84931318742799567664070676),(1272,2793781),(1276,10268360776),(1279,4280099542543613853716),(1280,38387564173822132568531012),(1281,3210062268985346424839),(1283,1148522920622260386),(1284,198092471690878224163793977352),(1286,3514709),(1287,2509009424744045641748),(1289,4280099539245884579848),(1290,115457138711701986202050622),(1291,103366241173637),(1293,1139548159779184797),(1294,1387138925356941337),(1295,1139516820409262233),(1296,93696436785893249061896230),(1298,23576710133423741717233668),(1299,1026924081684324520),(1300,2596309380212937369259317381038088),(1301,1144037465621381275),(1302,711654513232298005),(1303,3449175),(1304,3137879),(1305,792320315454780923692997541919),(1307,316941969976585266140140830728),(1308,140204713033950),(1310,153825742729892264042935279349066809622534),(1312,1139514621721690274),(1313,3449129),(1315,93091568025198314727579684),(1317,100617461989524),(1318,1540300898059345990),(1319,310374907631947240924395466014091417723028),(1321,292182262238123411454174838806),(1323,564567155771003225575670390932),(1324,1148555360108077278),(1327,1035927428554031132),(1328,292182262238096389306319159318),(1329,1143998426649600065),(1331,89464237146016167670128678),(1333,1139511323186667653),(1334,186923486715933),(1338,1540282755446259767),(1343,1148555905367113890),(1344,2695465),(1346,5608377704740800397336),(1347,106390158108042180115562513),(1348,67797767510158001028691497628478226464),(1349,98966515687445),(1351,106115489980583),(1352,12544920962998284853268),(1354,12101392913613734617113),(1355,1026930678283411508),(1357,1026930678417629238),(1358,12101573072442572177416),(1359,103366375415972),(1360,1148557009375060127),(1362,631404735033308280094412431412),(1363,1031427681043259565),(1364,139102919237789),(1365,14610298737421724516418),(1367,89464680070542517336350758),(1368,13023977838921036464176),(1369,316946806196395083316383318048),(1370,1477236208484032582),(1373,900805692213108757),(1375,103366375415941),(1376,7379454324941129851014),(1377,99517749108884),(1379,3481929),(1380,9408965504505260466354),(1381,35063018169874205018062856),(1382,66497856775238581375606917),(1385,2793753),(1386,292182262238096376660257587220),(1388,3481897),(1391,15975132598552018321433),(1392,35062243221952981620670484),(1394,864791195288018969),(1398,1148557008301318303),(1399,140204713033918),(1400,316941969976562748141802356758),(1402,864783493203697717),(1404,138548934877277),(1407,9408978992213727289506),(1409,21270224038767098058501290139312193567),(1411,28319894951381765889330137982946429107243674050596),(1413,229254953140292),(1414,1035927980457254935),(1416,855784546461016217),(1417,15347943297296510517256),(1419,89463204168877687332716569),(1420,869298643609600157),(1421,84628017358724685071810568),(1425,3481957),(1427,292183168932501633223327162388),(1428,7121298995897762578577),(1429,819740904289386517),(1431,702645114888167556),(1432,1008926177124515936),(1434,9408708775684919787665),(1435,1080994217999442085),(1438,869298093048455313),(1440,1531287651758972948),(1441,186923755315220),(1442,1144019871287582878),(1443,86871620378757),(1447,869298644079460514),(1448,1148555359033999519),(1450,138553767559237),(1452,126456051982423),(1453,762606126775057607192803090452),(1454,140204712902846),(1455,10330428911995217690632),(1456,58337533809459526922158240),(1457,9335079442970970595496),(1460,1040432131183132807),(1461,8855256897381701705751),(1462,628942455813065196065067876502),(1463,1031423832416788613),(1464,100617462079638),(1467,869296994543485073),(1468,8276064952579355525042177139392578),(1469,4279973426360884559880),(1470,49185655021042703056313800303269191716),(1472,19608161693956502159789485501414875158),(1473,8855301943827497287845),(1474,76773873919511505545642132),(1476,1148524020133961878),(1477,123314603042287727034376258),(1478,344405636788797412577180640848649682845841),(1481,792320314938127971692275114016),(1484,7121235941654688669849),(1487,38690312232140944267788320),(1488,93696104843582412694151187),(1489,869295345343127702),(1494,38689906309194081282293780),(1496,62871780364728738858016908),(1497,725166955476254736),(1500,285878490699169171974910805771356632156432145897078828),(1501,12101519019901194674201),(1502,767558489734897463723628347399),(1504,186931808731156),(1505,215421516141055859897210675204),(1506,84627500849882925092773910),(1507,103366375415845),(1509,125351037239320),(1511,76776124449311196661997694),(1514,10330428905398617710597),(1515,106115557138460),(1516,1139516820879220884),(1517,93696104897625608222597142),(1520,139102986404019),(1521,9335043396581295685780),(1522,14093889002893308944478),(1524,7121298999741623025692),(1527,7748752017072907259828267026866208),(1530,138663793022593127563430887432),(1531,106115557138606),(1533,7221164283057729943153544014897220),(1536,9297974247149835567134),(1537,1148557009375109293),(1538,1032535084037069089985832230932),(1539,119860593524822),(1540,316941969976531219095985848328),(1542,100062001168438),(1545,124826313813715363648225342),(1547,8412562074958963245224),(1548,421996328048354498179238603032272612556818),(1549,76473782548131927001776290),(1552,15385733114479583731780),(1553,12617949347),(1555,84628017399257631876653064),(1558,4722803383714103681053),(1561,1080983771162443888),(1562,9335178522162772680869),(1563,1135039056150536257),(1564,1135039060378656865),(1565,37726438434179688336962996893022961925807315337260),(1566,76473782282416794570039350),(1567,6510264345),(1568,1148555360107618463),(1569,77078356079855239423131810),(1570,1040432131183337631),(1571,1008928926910234782),(1572,115457138711701986336292926),(1573,16175071384),(1578,9371770247692936200340),(1579,9335079442971306139816),(1584,11437508280944943357974),(1588,981897982155882520),(1589,262470492037476332790507159556),(1592,2576158204041620501122898236514326),(1595,124825059254943575884357657),(1596,316948316947827721182829084694),(1597,9335178522162974015650),(1598,316943179013094352410827292680),(1601,8412530547011919970436),(1603,12101501009351378804804),(1604,115457138711701987544252478),(1605,815249400700018821),(1607,1130509621624430752),(1622,12618104422856248451091),(1623,15100870713),(1624,247610980067397176060280905734),(1625,792320314347832162433081147417),(1626,89463204128345290686365721),(1627,1652879341253935148),(1629,2596428234245248338202213032001568),(1632,67706598221985866740383840),(1633,4685791270896170439204197865914464),(1634,623990696688986379089479933980),(1635,1139511323186667673),(1638,76776124413251055037677592),(1639,1148524020133937302),(1640,9298028290349524762676),(1641,7748501969809583326715696068345950),(1642,869295345343234198),(1643,32039965665502439871258630),(1644,10920724719606218006533),(1650,555404296048233203809773628726184908439614),(1665,262470492369504218070599090194),(1668,12618104419006816903187),(1669,12101455965657785245703),(1671,1148557008704356527),(1674,871577493332679891421682475038),(1675,215417284015135404566960578564),(1676,111225898279994890608189481),(1680,9408979011457529659550),(1681,103366240133157),(1682,76471236537145840095379486),(1683,1135039051855175721),(1684,138553096519884),(1701,14905446628856040955950),(1704,12618104419007018229767),(1705,12148039828),(1708,98966516727829),(1710,824256599283712152),(1717,76470756885714495001133084),(1720,10939973686),(1721,6678405983748827086872),(1722,12544812900799302303774),(1724,869299743725289634),(1726,76776124422288495693996053),(1727,106115154485411),(1734,1842008533156143110),(1735,1008892088639291413),(1736,945824880326280696912056664111),(1737,8302039248048468779060),(1740,7084198277837396090905),(1745,100616253898804),(1748,1144000077460652053),(1750,5152207463617644572101041091231765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2566788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220443d83fd03ed 0x1f24261888510e6 0xc019887f019e 0xba45884003811a) (w 0x3aa019c3bf04ca 0xe6244847d0b52 0x1dc43c083571a31 0xae439287210dda)) (q (w 0x151c2fc85648077 0xddc0d587f080af 0x190441b824d0a62 0x15a402b889880bf) (w 0x5c32084950076 0x17c21e881480d7 0x15c4d0874507b2 0x222c2b48aa51132))) (q (q (w 0x226c035833b098e 0x108c28f84950c82 0x17e45280170572 0x5c1598205084d) (w 0x23626187ca80d7 0x15c392868b00d6 0x226c1d488970846 0x228402f8897195e)) (q (w 0x26401e800310da 0xddc2dc818080bf 0x1fc4220844508ce 0x13844bf861910be) (w 0x15a444c859909b2 0x229430688370076 0x226c32084950a3e 0x2672035c0171142)))) (q (q (q (w 0xf240878aef0ac6 0x2574086897e816b 0x30243a284d90476 0x20540d083d90416) (w 0x226454b85f9016a 0x131c4458569154a 0x190444d806b0676 0x108c00b851f092a)) (q (w 0x1a02035c8a51142 0x309c1c8888b18ee 0x205427a8aef0536 0x9545768d0f0b72) (w 0x1f2c6ac806909ca 0x54a05ac837002e 0x12f452987290bd6 0x2d205ec6030812))) (q (q (w 0x225c657889b0986 0x229402f80bf00d6 0xf404c800310da 0x164c44f8bb880bf) (w 0x1d141f18d190b56 0x268435f89790ee2 0x137c26d871b0e42 0x223c44e833500ae)) (q (w 0x18f415c80390bfe 0xea4035c49509fa 0x2d6450889b002e 0x1f2c41b81551115) (w 0x28cc4d683d88193 0x2a7461d86fc81a3 0x50c1338053113e 0x227444580c9021e))))) (q (q (q (q (w 0x13f431e85ff111e 0x2a0454e40c98f96 0x2f0c00d8cd901cf 0x1afc0db80c90446) (w 0x138426f84db0fe2 0x223c44e8409066a 0x1f2c05f80390bfe 0x18f424a80d1102a)) (q (w 0x2d409083a90572 0x226c00b888f113a 0x6dc06440b59142 0x18468b40c98f96) (w 0x20540d081611812 0x2fc3f886bf0192 0x1ac27084df09b6 0x15a444c8a97066a))) (q (q (w 0x226c05a833b068e 0x227421184fd092a 0x18f415c8039111e 0x3392035c0171142) (w 0x12dc4038491113e 0x2a5415884470c9e 0x1a407e80411776 0x17e431e85ff0572)) (q (w 0x23405ac4091a16 0x1a2c3598979158e 0x15c392871b0e42 0xea400b888f113a) (w 0x1ac44b8caf1142 0x12f202bc00310da 0x1dd41f4845f023e 0x1bf438286ed12ca)))) (q (q (q (w 0xae45dd8a130e0e 0x32606580690bf2 0x17bc445839d0611 0x11425482950ace) (w 0x21c03e80a3014e 0x13d46c985130122 0x121424c853d0f4e 0x16c41ae83770192)) (q (w 0x227441b8423037a 0x18f42ff861f111e 0x151c05f80171142 0x225c54584ef0812) (w 0x3cc4b88c26808b 0x1a402288150a1a 0x3362022c5ff002e 0x335c383838d0d66))) (q (q (w 0x10242fc8a130866 0x225c022808c8147 0x32bc02b83a900d6 0xc436806b112e) (w 0xf4001805f1136 0x26bc1f440038132 0x15e0708acc808b 0x2e8202fc2e316dd)) (q (w 0x18041ed406b8c06 0x2660f480d8811b 0x1bc206cc5fb11ed 0x18ec22840eb87f2) (w 0x40631f8a3281fb 0x2892086c1e90719 0xfec658411f87f6 0x53e2fc844c829b)))))) (q (q (q (q (q (w 0x2ea0a8c1f11ab9 0x180c6a840bb86e6 0x556281843a82a7 0x284a0abcd5313b1) (w 0xfec37741618bf2 0x59e1fd8d0282cb 0x262a0bec1b30871 0x190415e41818c06)) (q (w 0x6362bf81e2830f 0x2e120eccd7f16c1 0x17e44ff41e39aa6 0x7ae31d82f883cb) (w 0xc9a0f9c5f119a5 0x122412742038bf2 0x81e3018a60840b 0x4e2106c60314a5))) (q (q (w 0x180c03b41398c06 0x87e2bf8a3c80ef 0x25ea11ac3fb19c9 0x1c2439a423b8bfe) (w 0x3be31e80ee847b 0x532126c389139d 0x17fc111414d806e 0x93e30184708447)) (q (w 0x8f211acbe50469 0x15ac1ee423d8c06 0xcbc08a83ce84a3 0x1d0412a822d03be) (w 0xb8c5138c43182e 0xe24611824d14d6 0x7245d6425b8ad2 0x15a462183488393)))) (q (q (q (w 0x9742b6884884bb 0x6940348bf484bb 0xebc660426d868e 0x1f9c2618a6313d6) (w 0x254440682b904da 0x308c0fa8c43126e 0xb8c18a8a17153e 0x25444318c4284ff)) (q (w 0xf7c65786a28507 0x20bc376819507ca 0x12cc62283910e4a 0x22442fc8a410656) (w 0x24dc435880d179e 0x35c2143c35d05c6 0x4c0048da3044e 0xa0c15c82871886))) (q (q (w 0x15ac18a82ed04fe 0x15a421183d304b6 0x20cc2b48c428013 0x5c12e80091112) (w 0x136457040098006 0x22dc2fc81c88027 0x29020e4c4351166 0x10144da4227887a)) (q (w 0x278a12ec38904c6 0x1c945ae827f8dda 0x13845d684b109ea 0x190412e87fb0356) (w 0x131c47f833b0bf2 0x16fc2b688ad1202 0x1a4a141c0170572 0x5c07c81a502ea))))) (q (q (q (q (w 0x130c3ea41758c1a 0x24043fd85f902ea 0x130450d88ad1092 0x18341288283001e) (w 0x4a128c5690692 0x79a009cc7b18c2 0x1a458d41e784a2 0xebc04e880c84a3)) (q (w 0x2544351892b0507 0x9443f3856b0986 0x17e425987250d16 0x79c21189371122) (w 0xa1e00b88bf0676 0xa1a144c4e10a65 0x286c26342878ad2 0x15ac45d428f8846))) (q (q (w 0x202463081748523 0x2d7452c839110c6 0x141c34084f512d2 0x183403480f904a2) (w 0x1f8a0bac603001e 0x131c14881750ad6 0x5d63068423051e 0x11ec09fc141027d)) (q (w 0x20ac3dd843d1482 0x2594563891708ee 0x1c9438d87210daa 0x10242fc833b0966) (w 0x24cc45d8863124e 0x5d42b584c304ba 0x1020a0c423002e 0x17e403485150646)))) (q (q (q (w 0x22cc54d87cd0306 0x5d6007851f0846 0xe440bf8c611681 0x28e45ae8d0f0b6e) (w 0x1a0427a89a112d2 0x3e412885070d06 0x3c28f860d00d2 0x40c05e417f8c06)) (q (w 0x13d428a87c30736 0x5d40bf83c70fb6 0x183400b809b001e 0x22c43208402817b) (w 0x5d62df83d31166 0x163c41182271369 0xe3c2708ab30272 0xec5a188551002))) (q (q (w 0xcec15c84950c82 0x4fc210417f802e 0x102412e84c30846 0x13d4483413f8bf2) (w 0x290421e88751042 0x104c3d8813f06ea 0x1b544b28ac71646 0x2d0c392871b0e42)) (q (w 0x5fc48f88510812 0x130c12e81750676 0xf4c0a085bf017a 0xa1c2b48423002e) (w 0x286c43d40bd83ce 0x3e44c9822f0fde 0x19041d7413f802e 0x27405087ef0283))))))) (q (q (q (q (q (q (w 0x15ac442813f0f92 0x17e45a187250d16 0x7dc30680170812 0x79c05e886f1112) (w 0xcb2004c0030012 0x83c07483bf016e 0xb8c54f8abf061a 0x4fe0768b70817b)) (q (w 0x368c6b8813b02a1 0x153c503413b862a 0xf2409d8c4315fe 0xb8c176872b0762) (w 0x2400189410277 0x4c44e887d082a3 0x72410e84f502ee 0x22ec15c8641187a))) (q (q (w 0x6c459388170aee 0x20ec3068435002e 0xa8c0094131916e 0x28e45ae89690722) (w 0x6c411784f50d02 0x5c49088590652 0x21d2009c0f90c1a 0x27743e04177843a)) (q (w 0x4c20bfc4d909c2 0x22b43e68c0d068e 0x1e40094131802e 0x4c43ee80170676) (w 0x5444a0887f16b2 0x1fea03cc0030012 0x4c626c84e113ba 0x2403c84c51205)))) (q (q (q (w 0x318426c85f480f3 0x6941c882a318f6 0x25a452f8a3916ba 0x1a0442c851f09ea) (w 0x3e412880130a0e 0xcec3068b5900d2 0x306a009c017116a 0x20946208a41144e)) (q (w 0x1c6c36a8965122e 0x24b42be8b430e4a 0x2164211860d002e 0x1bac3a582888307) (w 0xe2440181ab07d2 0xae4320849506ba 0x60c2b8893d0532 0xcec3ee84c31242))) (q (q (w 0x250445a8013002e 0x13d410e88128027 0x4c43f41838272 0xc004815100f2) (w 0x14c4235811e8013 0x28bc3a58bd5149a 0x1e6c3ca87990d16 0x30d460b401389fa)) (q (w 0x17745d6856909b2 0x2a7c00981f30c56 0xcbc1c881ef1482 0x3b40788b7112b2) (w 0xd1c0d8826b15aa 0x18fc27e82e30bfe 0x4545a24079802e 0x35cc11681df065e))))) (q (q (q (q (w 0x1f041c4881b182e 0xf4c3ed85f90c8a 0x191208ac2e30c3e 0x24040bc81518bf2) (w 0x4542b68cc70393 0x1e600b80790ad2 0x7743d680930171 0x1ce429d816301d2)) (q (w 0x14d427784e709d6 0x2afc1868b6303ea 0xae46228a41153e 0x15b44248909103a) (w 0x4742b582e3099a 0xd1c34b8569068e 0x1e44c38079002e 0x7ca03cc0030012))) (q (q (w 0xa7c20f85f70026 0x13f42a28c1704f6 0x18fc2ff81b1068e 0x3a40f78a41153e) (w 0xf4c0f1811d001a 0x8cc002861f002e 0x4e5b882e3065e 0x4c10783bf1049)) (q (w 0x25640f78a41153e 0x3b40788b71065e 0x6c4593826b15aa 0x13f417185ff068e) (w 0x2d8a009c455002e 0xce205cc38909de 0x305c0748255001a 0x361718abf061a)))) (q (q (q (w 0x1872009c0130449 0xe242778a9f0aba 0xc03c801282c7 0x47c09340138012) (w 0x77e26586b880f3 0xcec07c82231241 0xc742b680170982 0x166c10481dc83cf)) (q (w 0x772104c1bd1552 0x13d429e84610942 0x18f415b823b0f5a 0x6f430e82091212) (w 0x1fec39c83891552 0x23fc34b881d073a 0x5c19d80f90446 0x86c22d8164837b))) (q (q (w 0x318418d899315c2 0x11cc340850512d2 0x6944b7896d0cc2 0x3e40f38905037a) (w 0x5c18e839d0676 0x24b40a88802837b 0x15b414241519242 0xc0048013037a)) (q (w 0x1cca02dc05b03bb 0x50c03a81e780e2 0x38c12681b70f5a 0x88c0e4818701da) (w 0x130c2b488ff09fa 0x18f44be881d073a 0x6f43ea8903002e 0x5c19d805b1212)))))) (q (q (q (q (q (w 0xc0048013063a 0x8b4024401383ba 0x17e4322887f0fde 0xefc54f820f10fa) (w 0x78c19789591482 0x6c456a80ed16e2 0xb8c260887b09fa 0x11c2ff861f07a6)) (q (w 0x88c01f40499066 0x204c024886f01f2 0xbc02380170d2e 0x24001801310ee) (w 0xfe08e809a8027 0x17e4520813f0081 0x15ac1b488590812 0x15ac2b880b9001a))) (q (q (w 0x15ac45a400d823a 0x5c1a3803f001a 0xbbc5a1400d80d2 0x16e49988090093) (w 0x25e45638be50169 0xfec25b868b0d66 0x2dec392871b0e42 0x10242fc8b430082)) (q (w 0x10603483470bfe 0x31141368a41178d 0xb8c42a88231002 0x2d431e8040816b) (w 0x15a405c805b0572 0x5c1a3869700d2 0x52202dc00d007e 0x20941c380bd06ba)))) (q (q (q (w 0x151c1a3811d10b2 0x58c49e82b90c7a 0x1a5c211805b0afa 0x3401f8017068e) (w 0x18f40208400807f 0x5c006803f1176 0x59c095892e801b 0x1ac63081270966)) (q (w 0x26844b489651686 0x141c34186810a0a 0x341ce80f904a2 0x17fc00b834700d2) (w 0x131c6638150801b 0x15ac2118571002e 0x249a01fc56b116a 0x322c6614041906a))) (q (q (w 0x43c03281e3065e 0x1f6202dc85105c6 0x290430d40b5822a 0x3b428d858f03e6) (w 0x1fb43f484d91a32 0xcd40808495097a 0xb8c2ff84fd075e 0x2f600b82b9198e)) (q (w 0x208408ac0ed18e1 0x2f43ff805b16da 0x25944bc87710082 0x1c9438d87210dda) (w 0x1a8c2ff83d31686 0x3405a8cc70c3e 0x278c58840bd802e 0x3443a788230dda))))) (q (q (q (q (w 0x125415c81ab1352 0x2f448f89331002 0x1a8c00680b5198e 0x15f417180170c3e) (w 0x1d3a05ec5690846 0x255458881ab04fe 0x125406888251006 0x4ae49e861f0d46)) (q (w 0x146c1df8a41154d 0x4ac129413f9622 0x1f74663893d0572 0x3401f82e3017a) (w 0x136419a40bd802e 0x38c2b488b314ae 0x22c445a83891a4a 0xbf40ba412b9176))) (q (q (w 0x125415c80d10256 0x2f43e688b11176 0x187c00b803f0d46 0x2df205ec00d0846) (w 0x7d413c8b830a72 0x71c5208a9f16c6 0x1f0a068c2e3188a 0x1e740688b6d022a)) (q (w 0x1c843598ac70826 0x1f042048b430e4a 0xf4c2b480b90fb6 0xae43e385ff0c3e) (w 0x3428f82cb0fc6 0x94c00b80bd0986 0x14bc05e851f001a 0x10c205ec00d017a)))) (q (q (q (w 0x346176838901c6 0x26c2b8856b02a2 0x1843294115802e 0xcd4565814990c2) (w 0x1f6c0a8c4090bf2 0xe408280ff054a 0x1f643f182230572 0x187c35181e90fbe)) (q (w 0xe241ea893282c7 0x9ec30b416781c6 0x1e840a1802b0426 0x13f4111818701da) (w 0x2c1a015c017073a 0x2d0c39286d50d66 0xae4015891f0386 0x7d416b85f102ce))) (q (q (w 0xe240718263061a 0x25f41ce85ff02b2 0x5c0b1861f0d46 0xae00680bd022a) (w 0x26a2020c0411265 0x59e40081ab13ce 0x41407f858102a2 0xe7427e822303d6)) (q (w 0x5120dec2b90072 0x179c3038145831a 0x25e42f0862b0b56 0x31aa0e1cb430e36) (w 0x2ad45bd849100c2 0x1c8456385f90812 0x348c18f41c79686 0x14140e384b70e1a)))))))) (q (q (q (q (q (q (q (w 0xd741b0815f0386 0xf841f3806b02a6 0x1bb436a89651646 0x2d0c392871b0e42) (w 0x248c48f87ff0812 0x10415c8039037a 0x7a42ff83d30056 0x45430f86a3073a)) (q (w 0x15a400b800d017a 0x41407f81508057 0x24e44908223125a 0xae430f86a30072) (w 0x1c43b24151927a 0x98c12681430422 0x6ac4f3415f81c6 0x6fc0af880312aa))) (q (q (w 0x61c41280ed0f6a 0x25f41ce84fd0446 0x24f415c861f0d46 0x544490815f802e) (w 0x7a408a81630056 0xae00b80bd001a 0x53c0f282191289 0x17a42f386091442)) (q (w 0x34185802a822b 0x17ac16f8144829f 0x14140e384b7063e 0x45431489b70b56) (w 0x25e4591806b02a6 0x1c6c39086d512ca 0xe42048b430e4a 0x1f8c3ed82b90c7a)))) (q (q (q (w 0xe740f485ff0fbe 0x2f400680170986 0x1dbc2b4814f0056 0x1f32015c00d0056) (w 0xd9c3b040b5816a 0x13845cf89b11566 0x200424a80390356 0x101c663891f1266)) (q (w 0x108c2ff8a9b0812 0x2f600b861f0d46 0x70c0fa82630081 0x105c2f3860903ca) (w 0x25944bc84b90c56 0x17fc1e98b430e36 0x45600b861f0d46 0x20040d584e11349))) (q (q (w 0x247c4998cc7092a 0x5c05e81151166 0x22c402d8820817b 0x16e30f84fd0a1a) (w 0x3b44ac812b0805 0x2d0c38d8965097a 0x1a8c21185ff07a6 0x32bc30f833b007e)) (q (w 0x5c1d183910056 0x208c1718b10828b 0xe441d181451166 0x32bc00680b500b6) (w 0x5c1e9802b0676 0x22ec6638040829f 0x16c0a780bd0572 0x340f483d3016a))))) (q (q (q (q (w 0xac19d8caf007e 0x51408a405b802e 0x94c27e892d0812 0x340f4805b0fba) (w 0xac657833b007e 0x2d62b4805b802e 0x200c3a18c130c89 0x94c45a8cc712aa)) (q (w 0x5c30f86a30bfe 0x2084171813e817b 0x13f428688b110a2 0xb8c5888824827f) (w 0x2f445a83910746 0x16c05a87dd027e 0xac19d8caf007e 0x7da006c017001a))) (q (q (w 0x21ec04d8d6b075e 0x5c2b588850c7a 0x18a42e283e68057 0x10dc2f385570722) (w 0x1bb44bc8b2303ea 0x2a7c55f83d50052 0x1c9438d8721034a 0x17e45a187ef1482)) (q (w 0x21f405c8c450812 0x28434b85691026 0x221431e802b0a3e 0x17fc17680170ad6) (w 0x21bc1718833008e 0xa6006887f001a 0x15a443e84090229 0x13f419487c90ad6)))) (q (q (q (w 0x34439804710f6 0xae00b8029073a 0x21cc0778b4303ed 0xa400b856b110a) (w 0xac28f80a1001a 0x4c006887f001a 0xc2004c0030012 0x2400b857b120a)) (q (w 0x15fc2c1815a801b 0x2400685750062 0x1f141fb4009802e 0x32dc2d7400d8c2e) (w 0x9bc1c98399082e 0xf9c53a83e31a32 0x1bb44b2877107d2 0x14c43a787430e92))) (q (q (w 0x4e24a86410572 0x20143f783470049 0x35f406588090fee 0x9605f881b002e) (w 0x17fc27e84e118f1 0x206c01287e70f82 0x6c43e04025817e 0x1a8c6c780250356)) (q (w 0x31542bb881b01da 0x5c00480bf1b46 0x96211803d05da 0x1fcc4068bc30445) (w 0xa606580cd086a 0x22dc43781211175 0xf4c5728435117e 0x25745fd402b802e)))))) (q (q (q (q (q (w 0x31e439484d90956 0xfe2fc80bf097a 0x8f4123831707cd 0x25a44b28ad90dd6) (w 0x4d434086870d12 0x32ec21f405b81f2 0x16a050c8611716 0x28402dcd8d00aa)) (q (w 0x33401f84fb09ee 0x3e430180c10362 0x108c49b80170572 0xbb40148389086a) (w 0x88c4a888891296 0xf4c572802b01f2 0x3e411181bb002e 0x1a8c1e98ae50056))) (q (q (w 0xa60fd80170aee 0x4a411f821b023d 0x1cbc371812707ce 0x1b44369896915b2) (w 0xc4c16b81f5063e 0xe7411d850b061a 0x180c07c83890572 0x249c0668ae50182)) (q (w 0x30346c7887b1256 0x15dc35180290fb2 0x5c01e83d3004a 0x962118009017e) (w 0x259426d87431511 0x282014c4bd18f2 0xae01484fb09ee 0x3040d880cd00b6)))) (q (q (q (w 0xf615c80f90c06 0x1cc46c6868b01e9 0x3e430184bd0052 0x9601284c68053) (w 0x24ec6a5403f898a 0x16e19b8125155e 0x25943a189a91155 0x15ac4a085ff097a)) (q (w 0x5c1e981e301da 0xebc02f89368143 0x24344a88ccd1b5a 0x331c1e98315023a) (w 0x202205ac0bf1aa6 0x34541ec87fb092a 0x12f44b287431352 0x28435180b50bfe))) (q (q (w 0x43c0768cc70cee 0x2fc00b83d303c6 0xe8c34c891e8143 0x17fc0ca805f0a1a) (w 0x24ac3ff877b1042 0x44408780a111fe 0x331c0f180ed0216 0x2fc00b800307a6)) (q (w 0x17e012803f0012 0x24da050c56b1281 0x254448688910506 0x1a8c0dd80170142) (w 0x272050c0170142 0x34408689010822 0x15c4176811d02b2 0x7b4496409d820a))))) (q (q (q (q (w 0x22d404e89391006 0x5c31f811d03d2 0x88a04ec5710ad6 0x2d600b88b50676) (w 0x2d4023822310dd 0x27600b856b013a 0xe8c3c288471391 0x4ac26d84df03ea)) (q (w 0x100c19a849504c6 0x22cc54d88bb0bf2 0x4740f488ad116e 0x18fc27e85ff07a6) (w 0x273c0f340b5802e 0x5e40a180190712 0x8543d6879f021a 0x240448485f9030e))) (q (q (w 0x7a405f8905103a 0x25f42ff82ed023a 0x8ec08280af01da 0xcec27e863f073a) (w 0x1c402840bd802e 0x2dac3dd879f012a 0x125424b8c330e9a 0xa7c26c84f1146e)) (q (w 0x9c413d84150c36 0x1842f88213009e 0xc3413c80190816 0xe2413189cf021a) (w 0xbb408e80bf02b2 0x432027c10501da 0x7a41d780a300c2 0x16040b382b9092a)))) (q (q (q (w 0x125415c83070072 0xf4c08e804f0082 0xe7411d810505da 0x5c19d84fd0c7e) (w 0x10604e80b5017a 0x1fbc3d283891719 0xebc4f2818709b2 0x21f44be839d066a)) (q (w 0x21dc023888510de 0x18fc27e80bf0082 0x57a020c09d002e 0xbf419d83050ad2) (w 0x27402088eb002e 0x336404c40418142 0x2c2c36686ab00d6 0x73c52b84d90302))) (q (q (w 0x47405f81590712 0x102400b833b05da 0x1460ae83e6809f 0x26840a98cd70b31) (w 0x14437186e512ca 0x7a448f804f0ffe 0x5c19d8923023a 0x151c0b9404f90f6)) (q (w 0xe4027806b9242 0x249c35182b912fa 0x22c41ce833b05ea 0x10447f887b1256) (w 0xfc00b800300be 0x2042012c009004a 0x2c00a80110de6 0x28e42d985b508a6))))))) (q (q (q (q (q (q (w 0x2ec28c84528017 0x300c0b88aa10016 0x3aa008c59b1552 0xc4422b81f50aa6) (w 0x17ac07a84ad0a56 0x1d0c3aa82d70bbe 0x31dc10686810e36 0x13d427f800a802b)) (q (w 0xfe003841e8017 0xb5c18885f70426 0x34841c8800b041a 0xe24554859b0022) (w 0x1fb2005cc030c1a 0x200a008c7c70196 0x2ec2020c7dd0196 0x12143d483cd0372))) (q (q (w 0xae4559817d056a 0x22ec3a981b10c82 0x9d41408c430f9a 0x163c12a825704b2) (w 0x26d43e8865909b2 0x18341c48aa913ba 0x44621404f87a6 0x2c4a027c04f1656)) (q (w 0x8400d82b91842 0x2f0c3ed87e30046 0x10d400b833b01f2 0x3d403c401b862a) (w 0x1f7406681b10182 0x13ec36986890e5e 0x1fc1c8820d063e 0xcec30184230ada)))) (q (q (q (w 0xb5c00d84c7002e 0x196412a827b0622 0x2fc0ac8389136a 0x5c625804f05da) (w 0x2acc2648b8a8037 0x1f4430c858f09e6 0x1f72010c60d136a 0x194c0108a41087a)) (q (w 0x34c0d586410572 0x5fc3e087e30f86 0x3e408181050fbe 0x10d400b860d015e) (w 0xf2011c011062a 0x201440088090c82 0xc5421a833b0196 0xc6c4df8050807b))) (q (q (w 0x194c5ae821b0722 0xae463c802b09ea 0x34c06281ab0c82 0x5fc3ed87c10fc6) (w 0xcec301860d0fbe 0xae18a8435002e 0x1a420484951411 0x32c01e88011012)) (q (w 0x6c011802b0362 0x5c625804f0676 0x205c27a821c8037 0x1bac3a583250a5a) (w 0xae415a839107ce 0x20ec45d87530c82 0x277426c825f1552 0x8e1a381b10c1a))))) (q (q (q (q (w 0xae30f825b0275 0xf4c01580230f99 0xae266813a8047 0x5c00480231655) (w 0x87441540238006 0xe4400a84f509fe 0xcec6198863056a 0x277426c825f1552)) (q (w 0xe244da858f0c1a 0x5607c80170362 0xf9c37487710b99 0x2d7451c83910b4e) (w 0x190415c8c7909ea 0x3e40d8833b0c06 0xf404d8014807b 0x15c405f80cd0182))) (q (q (w 0x18344ee84d9002e 0x561c489b50b1e 0x4e43e185190439 0x1f1c3f18c690c82) (w 0x277412f84d9002a 0x15c400b860d1552 0x13fc10e8a2c802b 0xa201ec01109ea)) (q (w 0x32c40288090c82 0x4c4d340298362 0x1f7c3e087e30356 0xcec00a803d0052) (w 0x15c401584350046 0x5c004801b0a8e 0x56012861f0006 0xfa00dc375144d)))) (q (q (q (w 0xc3c2fb821309aa 0xe44586820d05ae 0x16d443a863509ea 0x151419d8c1b1542) (w 0x1834601856b116a 0x354c621801707a6 0x22ea011c01b017e 0x194c010402982ea)) (q (w 0x10f406981ab1482 0x20743fd86410572 0x183448281311212 0x2dac11383d48043) (w 0xc4a01ecd531266 0x290413289b504f6 0x13846ba403f9aa6 0x190424a803b0fd2))) (q (q (w 0x40c0828021007a 0xcec05f8d53015e 0x14aa010c0170052 0x6ac27081e1014a) (w 0x6408d80990286 0xc6c13c82130436 0x1b543a1830f0ff2 0x1cc44b282d705c2)) (q (w 0xa5c15084bd041a 0x18d427a80210722 0x95421e85b910ea 0xa4301833b007e) (w 0x6c011825d0afa 0x5c1e9860d1886 0x354c08e81e905da 0x4a010c4c5017e)))))) (q (q (q (q (q (w 0x24e4401893d0356 0x240c00b833b0c3e 0x2bfc0bb84f5116a 0x127c2b483750712) (w 0x354c26280210ae2 0xf4c00480bf002a 0x4e0128003002e 0xe2400585f30619)) (q (w 0x190410586548017 0x5c43e800b110a 0x277426c886f008e 0x60c63c400b8c1a) (w 0x2c2b888850c82 0x180c3f789dd09b2 0x21bc0d880cb01f2 0x2405f802b0f92))) (q (q (w 0x9400180170c1a 0x15f2005c0131066 0x245c4098aa1087a 0x1c9438d86d512ca) (w 0xe243f784e10b32 0x6c43783d5007e 0x11c00b8c4310fa 0x131401788eb1066)) (q (w 0x2fc009800b023a 0x2e01280030012 0xf9a009c0e70491 0xe6c08189731372) (w 0x5612784ff0342 0x2482010c2d70619 0xf3428c8a390b6e 0x2cc412a8259056a)))) (q (q (q (w 0xe2455487d10cb2 0x8e4288c431b1e 0xe44014c1031701 0x28e431a882109ea) (w 0x1ffc2be85b9087a 0x9742628985007e 0x180c17a80230036 0x2fc48f8c431162)) (q (w 0x2c428860d0012 0x5c1e980250006 0x2702005c00b00d6 0x240c129892d0812) (w 0x84c1328b47188a 0x130462a801b1586 0x2fc1718a4b1b46 0xbb4005851f0012))) (q (q (w 0x9ec527401b8006 0x2aa430e8be30c22 0x8e2778a1b0712 0xc011801b1655) (w 0x6e00480bf0016 0x80a012cabb0fa9 0x13642c786cd17b6 0x102430c86170462)) (q (w 0x86416f86b68057 0x1aac18d831f0562 0x164501402f8d9a 0x8c41ae80c88077) (w 0x141421f802f0922 0xec11d8d8d0c96 0x2024204863d040a 0x3e403488051002))))) (q (q (q (q (w 0x2fc06680cb0182 0xe7418a84350c06 0xb0c372402f802e 0xec0a5805119ae) (w 0x1f8c204863d0572 0xbc3ef87db0f82 0x10d4657851f0ad6 0x9400b839d062a)) (q (w 0x2fc01184c30982 0x1f2406587ee805f 0x8c261802f0077 0x6c6d48041017e) (w 0x2405f80230986 0xe1a00dc0030016 0x4bc2b482530196 0x242a3851f017e))) (q (q (w 0x6e00d80030016 0x2bb41c88a410055 0xf7a017c60d16a2 0xac344835d0dd6) (w 0x28b41cd819b184e 0x200440482b9005e 0x2fc06580f900d2 0x183450d8011002e)) (q (w 0xe6c014402b8c06 0xf1c27a8515145a 0x15ac0158bcb150a 0x187c17680170a3e) (w 0x104301860d1436 0x310c59584c1004a 0x32bc26180110076 0x1f72008c60d1436)))) (q (q (q (w 0x147c2b48a5f0196 0x6c26180110c3e 0xe00580090006 0x25744bc8c490aa9) (w 0x1b8a004c6ab0d52 0xc2005ccb318ee 0xc00b856f1272 0x27b44ae81da8007)) (q (w 0x3c456a401183fa 0x6e4f68c04802f 0x19cc35280350441 0x961af83630516) (w 0xcba014cab10a61 0xae03281f103de 0x24c0c7847f0151 0xfc403983f6805f))) (q (q (w 0xd614b82648063 0x47a01dc5fb16b5 0x3dc1aa4037806e 0xfe28f8be8807b) (w 0x12f425f84fb006d 0x1104222851c806f 0x125415c80448083 0x13e0828bbc808b)) (q (w 0x622028cd790efd 0x28ac0c7405f84c2 0xbe048802f0316 0x1552032c337008d) (w 0x309a035c1ff081a 0x155a039cc770d02 0x23200ec01d003e 0x184124407981f2))))))))) (q (q (q (q (q (q (q (q (w 0x10ac4eb83e280ff 0x1aac37f876d14ce 0x1e3432b4091892a 0x18241d2862a8127) (w 0x7f420481e4812b 0x26e10c87e08133 0x27ba04ec0031129 0x3b4195812d05ae)) (q (w 0x30a050c0510456 0x28448940a38006 0x225454581a30bfa 0xdf42b08d790ffa) (w 0x21341ae83810706 0x14ec5f040a18006 0xecc54783f10656 0x149c29d89e0814b))) (q (q (w 0x244205ac0a507de 0x4630e80110b42 0x442d08c571129 0x4643c8caf0c3a) (w 0x2f040ec85fd1129 0x1a0c4d080110a76 0x35e41d680a5026e 0x1d5c3d780a1016a)) (q (w 0x1f5c43c84c10402 0xc42680a3195e 0x33c5ec88948023 0x1f5c0088003017e) (w 0xed401f40118006 0x6640d180a1103e 0x13043ab82010f5e 0x21343eb88790022)))) (q (q (q (w 0x130c0518caf0006 0x18ec2d485e08023 0xc457403f8a02 0x29fc1a98ac88143) (w 0xfd41f8827304ca 0x64a04bc3b7012e 0x2dda051c6350906 0x2fc0ab40a585d2)) (q (w 0x2d609a813701da 0x2ee426800310cd 0x2d0a05ec73f0a1d 0x27c450e40c3819e) (w 0x20a2062c1fd0186 0xb7416d82ad00aa 0x7f401d8a67048a 0x3460348b5e8193))) (q (q (w 0xedc43485f10659 0x301c001873a81a7 0x2ec22784430892 0x9445698b4281cf) (w 0x3461a280d081df 0xb8c5c4804b06b5 0x42c08887508097 0x1d4038875081e3)) (q (w 0x3d61608b1880e3 0x40e27d848715e1 0x18d204ec09d1145 0x3b4504410d8232) (w 0x46624a8780822b 0x2ad454e80590839 0x239c5cc411b892a 0x3d43bc411f839a))))) (q (q (q (q (w 0x6bc54340f584ee 0x48e34e81228243 0x13f429889650d35 0xd441398034824f) (w 0x30640578302806b 0xb6436886c5011a 0x3aa046c601073a 0x3ae25984b108b6)) (q (w 0xb8c561861303c5 0xb8c0fa898e8253 0x4b600187d68257 0x24a2097c00310f1) (w 0x253c443890b0232 0x29d451889b68233 0x15e0e580568263 0x25209cc6031959))) (q (q (w 0x180c02740958c02 0x4ee2fc83d0809f 0x94209fcd5318a9 0xcdc0924145867e) (w 0x52e19b83ea824b 0x3ba081c4170205 0x354c09440ef867e 0x17e1a0805e8253)) (q (w 0x112005c33d0015 0x364435d40458c82 0x1f9406788a2829f 0x54e001891082a3) (w 0x55e0d880f918f1 0x56e47e80031215 0x4ca0aec37b07e1 0x1b202ec05d019a)))) (q (q (q (w 0x15a449a406d8362 0x1e603c891a82bf 0x13d430080f90979 0x228c03c86d30e5e) (w 0x2e8c41640798fca 0x59e1ac888682c7 0x1ce1cd806900e5 0x1cc0b8c4c30fc9)) (q (w 0x59c0078515105a 0x18f41f0417389ea 0x29c16282a9129e 0x5b40c2835d06e6) (w 0x128c04381d309da 0x69469487bd1016 0x144c05f8191035a 0x20b40a281350a22))) (q (q (w 0x31dc03986e30d02 0x1f9403c80f900d2 0x5cc4a9839d0986 0x59c007886709ea) (w 0x16644c981de80e7 0x251c49a8b550bf2 0x4ea03cc42311ea 0xac40fc86ab12ba)) (q (w 0xc6c2f582df0136 0x116403c40a7863e 0x1cbc2cc8bbb097a 0x1b4436989a1158e) (w 0x30420b80a70d9a 0x2d54077816b019a 0x1a449f8569126a 0xe7426187e501f2)))))) (q (q (q (q (q (w 0x3c28f88f5128e 0x516211860302ce 0x12f420b883100f1 0x3e4034816b1776) (w 0x268420485470c06 0x1cbc3688ac70d9a 0x59c28f81710da6 0x99c2dc8a7e80f3)) (q (w 0x9a40b6c6370c72 0x29c20c864f0722 0x5ac06680c1127e 0x1f9407c806901de) (w 0x251c20480790986 0x59c007886711ea 0x5144a980730c06 0x1e62b4893e80e7))) (q (q (w 0x1ce03980a7926a 0x25c380823306b5 0x17ac50740978222 0x1cc48d41118132) (w 0x57a039c4c11216 0x16f418940c5818a 0x7540ae83f7144e 0x2fc065880b17ae)) (q (w 0x2742b4893501de 0x1304485891b018a 0x8dc03988d5127e 0x1ce26187e502ce) (w 0x4a408b8c45127d 0x1c0028bd706e6 0x32c641830d1016 0xb8c3f28867017e)))) (q (q (q (w 0x349c58b4005813a 0xcbc600856b042e 0x4cc07680f3127e 0x2d0c392868b0d66) (w 0x3c11b8935000a 0x1f940b3890b00d2 0x274171891b0986 0x1603c8073117a)) (q (w 0x24d45aa81fd0221 0x3c00280cf00f2 0x242c26187e502ce 0x1c942f58ade800b) (w 0x33c0fe80c30132 0x1ce35983fe801f 0x26650785eb03c9 0x30e07680f302c5))) (q (q (w 0x20b2002c4c10009 0x3161c883a31622 0x1a04345874f024d 0x1cc43a7829281df) (w 0xec451411189fa 0x7c075806f12b2 0x17a42ee83910966 0x1cbc3cc8bef0bb6)) (q (w 0x1234243871b149a 0x14c4093846b08de 0x1b2427e85ff11ea 0x2d6c443401f8222) (w 0x5344ac856f1146 0xe442f485dd0966 0x11d449f88a90c4e 0x25944bc8a4d08d6))))) (q (q (q (q (w 0x7c3a287431342 0x13f42ff81110d92 0x3b407c8cd0803f 0xf424984e280df) (w 0x13dc27d81b1045e 0x7c09b403d8676 0x3dc076801701de 0x24a427e85ff15aa)) (q (w 0x44c5d14017800a 0x3ae2b5893e803f 0x280443040ef929e 0x1254507808b069a) (w 0x23d44a3890b16aa 0x14494863b09fa 0x24d40fe84c5126a 0x13f403b893f0ad2))) (q (q (w 0xb6444380051252 0x8e450e40f780ca 0x1cc434586c90266 0x3e4088c4bd040e) (w 0x13f407b87e502a2 0x180c44380051252 0x3de45182d900ca 0x180c07c80cf0221)) (q (w 0x7f40af411185b2 0x25d44164113910e 0x7341f88391077a 0x202c053805b11aa) (w 0x29b41ae80d7018e 0x1b244d082ff0606 0x1cc439486d50d66 0x17f430188f5128e)))) (q (q (q (w 0x19408887e505b2 0x44c0028929110e 0x2352053c93f12a6 0xd7402d812789ae) (w 0x4ce4a988f5128e 0x50c15480530295 0xc64557411f823e 0x47c46a8c390572)) (q (w 0x4cc52389ed0dca 0x3b44a985bf10ce 0x4946a5411f836e 0xbfc1ae8127026f) (w 0x6dc08f86ab13da 0x35406b880b0c9e 0x17f447a8947017e 0x2d5208fc95305b2))) (q (q (w 0x151c08f8a0f0ada 0x4e4216815f05b2 0x1f9408980a7097a 0x1449480770222) (w 0x1943018315110e 0x8f203bc93f05b2 0x22c08f88610b32 0x26844b48965009e)) (q (w 0x6dc09986ab0d52 0x35406b80c71016 0x28740c4803b0fca 0x19430188f5128e) (w 0x13fc41684fb05b2 0x24d40fe80051252 0x221c49f80770ad2 0x166420d8b42809f))))))) (q (q (q (q (q (q (w 0x194c0b28d08814f 0x22c5078411081e 0x29c5bc82d90c06 0x27b44b28a0d02f6) (w 0x7f402786c10d8e 0x13ec27b8569126a 0x251c49f80f700ee 0x221c002892911ea)) (q (w 0x228c03285fd0c06 0x26c510404f81de 0x1cc42f486090daa 0x88c07f8a4d0262) (w 0x25e411a40778676 0x16641a6871b091e 0x194c03b841710c2 0xe7430181ff03f2))) (q (q (w 0xcec11180ff020a 0x1543298a8880ef 0x213c06680c10e86 0x1984398896509b6) (w 0x180c25e81570016 0x6c407c82b90676 0x1a2c3a1803c8017 0xf607c873112ca)) (q (w 0x4d45e280c1006d 0xcec301805d045e 0x273201bc1b101f2 0xd2c1c8839902da) (w 0x1d3c5c98cb30926 0xdc344868b0dd6 0x13d427d84f7007a 0xae419d81b10016)))) (q (q (q (w 0xb1c6458c828017 0xde31986390be2 0x1db458584d914ad 0x169c2dc811906e6) (w 0x24d44948c3710ce 0x1f40a1403d96aa 0x1ef42f880870ff2 0x11416381b30c6a)) (q (w 0x136452b835d070a 0x145c28c834d1a52 0x6dc01e803709ea 0x12540a0880b01c6) (w 0x15b42b4890b126a 0x23d44a3800b0fca 0x20b449f804f10ce 0xcec4a782b9002a))) (q (q (w 0x24a40758c37110e 0x524124400b800a 0x17e403b834d0012 0x15a401c893516aa) (w 0x242c08280ff092a 0x15b427e8223073a 0xcec15c800b12a6 0x24a447a8947186e)) (q (w 0x24fc3018887000a 0x3312004c0eb129e 0x2fda005c4d909c2 0x254c5948b350776) (w 0x1d143de80fd03ae 0x16640b089a100ce 0x24d448584950016 0x23542b4856d098e))))) (q (q (q (q (w 0x1449488670012 0x253c49f804f110e 0x12541a6400981d6 0x2fc0718a908017) (w 0x2e2409e8096802b 0x41c536403785c6 0x202c41687bd09c2 0x6440e681c103ae)) (q (w 0xb5201cc0051252 0xfc4139810d191e 0x333a01ec3b707ea 0xf45bb82e9012e) (w 0xdc451803907ea 0x22f41db894f10ce 0xd1457040378012 0x69c06180458bfa))) (q (q (w 0x356417488a309c2 0x3d45bb8b291016 0x24a443383f5007a 0x22f41db8887000a) (w 0x13e01b87e50012 0x45c2b980b71905 0xb8c0258b47098e 0x32c022809d19a2)) (q (w 0x20b440580f309c2 0x1449481c503a2 0x187c00488bd110e 0x17d2022c1910fca) (w 0x2f5c2fc84e10196 0x15b42b982e5126a 0x27403782e3098e 0x2445e80051252)))) (q (q (q (w 0xc8449a404b8fca 0xd140678bf503fa 0x1ef402680630096 0x1f940278191008a) (w 0x1430f83b7006e 0x2445e88d5110e 0x3cc5d9882c806f 0x2eb456a814709c2)) (q (w 0x17fc2fe8345019e 0x14494863b09fa 0x4843de40458322 0x2594405874303a2) (w 0x30c63c84bd09c2 0x644022809d05c6 0x235400488bd110e 0x254c31d84fd0bfe))) (q (q (w 0x14494894f006e 0x12e07a880a808b 0x24a44338c7909c2 0x2afc00f404d800a) (w 0x69c0ce8bd7105a 0x1d0c09087bd009a 0xb8c06184bd12ca 0x18ec27e85ff013a)) (q (w 0x7e0028929129e 0x85c06485731269 0x253c47a89470656 0x1b2435983b5068a) (w 0xd741f6404d8e62 0x13416b82e90602 0x1a2c36480d11216 0x17fc43384bd0e62)))))) (q (q (q (q (q (w 0x33c0a387bd0bfa 0x253c00f834509fa 0x67441683b5110e 0x2445e80051252) (w 0xdfc015893e809b 0x3b406182e907da 0x202c41683b5009a 0x1ef443381a7033a)) (q (w 0x24a427e80cf028e 0x22f400f8345000a 0xae443894f0012 0x2c6400c82290e75) (w 0xed41f688070662 0x20b417582e910c2 0x3cc061880b002e 0x2b5427084df01da))) (q (q (w 0x51c3de802b175a 0x7c2fe8345019e 0x219c47a8947008a 0x2445e88d5110e) (w 0x254c31d84fd0bfe 0x14494894f006e 0xbc03a873a802f 0x3f448540198452)) (q (w 0x8cc4d0856d0e8a 0x202c02184e114da 0x640198b1904fa 0x24a41da833107da) (w 0x2ddc1758953000a 0x219c00488bd05d2 0x20b4616804a8033 0x2445e88670032)))) (q (q (q (w 0x253c4a9863b09fa 0x57a00cc0051252 0x131426c890b0016 0x1cec11980db02de) (w 0x20c042837f0086 0xecc1648c2d1016 0xcb466a832f105a 0x2445e80191746)) (q (w 0x253c4a9863b09fa 0x1ea00cc0051252 0x1c06d8143098a 0x24d41b5816e800f) (w 0x24fc028856906fe 0x50c26280271216 0x18ec27e886701c2 0x1cea00fc0051252))) (q (q (w 0x67c6044007800e 0xed42b4882d16aa 0x19c49f822d0662 0x2445e88871216) (w 0x24a424d863b09fa 0x1a013c4c5000a 0x126c00488bd003e 0x1e00289290f7a)) (q (w 0x9c00381a91015 0x18ec00c87bd0936 0x14494894f12a6 0x55407a87bc800f) (w 0x259461687431016 0x3b408784bd105a 0x2445e8867000e 0x254c31d84fd0bfe))))) (q (q (q (q (w 0x1e0028929129e 0x5200cc3b51621 0x26844bc83911912 0x1d143a18959027e) (w 0x65c4ef852d01da 0x202c2708019105a 0x17fc04e82e312c6 0x14494895309fa)) (q (w 0x5401c8006802b 0x254c31d80170fca 0x14494894f006e 0x3ac46a8009117a) (w 0x1cc40d08122800f 0xb425e882d02d2 0x43c0858621027a 0x38c0948a4b01da))) (q (q (w 0x24a426c84e11016 0x22f400383d3000a 0x136402b40158012 0x1640398706802f) (w 0x14fc09d40199a16 0x1c844d08b230122 0x46200fc40903fa 0x1dd45338d4b051a)) (q (w 0x1bfc38286b30f1a 0x7c0538c870e0e 0x35c06380190c9e 0x108c204857d0132) (w 0xf4c61c88f5128e 0x253c15c80051252 0x7f4003834101d6 0x24fa00cc887126a)))) (q (q (q (w 0x1e400c890b0ada 0x38c57c8bac8033 0x3cc09487e5017e 0xf4c0758c3901da) (w 0x13fc00488bd013a 0x1449480070342 0x2c41cf85ae804f 0x1afc3298b430ece)) (q (w 0x164030869d1342 0x1d1426d84df10c2 0x302401481030e9e 0x68401383d90016) (w 0x30e447a894709fe 0x1c44382b907a6 0x24fc2b489350bf2 0x253c0028929092a))) (q (q (w 0x1a408a402781d6 0x90c4cf83470362 0x2d5424a8027105a 0x24fc2b4856d1216) (w 0x254c00c809d05c6 0x22f444380051252 0x3ac4a780070012 0x2c0628014804f)) (q (w 0x15b449a890b098e 0x17fc61c894f0ad2 0x274171892909fa 0xf4c0138009117a) (w 0x24fc00280eb000e 0x1e49f856f0032 0x17c405140099236 0xedc0698ccf1086)))))))) (q (q (q (w 0xf405280968017 0x15a4005813d07ea 0x25a005c3b70aea 0xedc09e83f50496) (w 0x564268ccf06b6 0x7040208c4710bd 0x130c48d848311f6 0x542f888690c6a)) (q (w 0xedc2df884d0016 0x5602488c68017 0x22542a380b91235 0x4742638caf001e) (w 0x1ff200cc2370846 0x213400c83ab002a 0x3c44a80690a8e 0x4742638237195e))) (w 0xac91b0846 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2072663),(2,2064609),(3,2064471),(4,252),(5,9408708772935536353366),(6,626473226597592421681140826272),(7,3726571096452010156057),(8,139103321989303),(9,2292152467645665339068346926399496),(10,3726629652592209371156),(11,6936682920978659975261),(13,126034501646439364973371412),(14,13134604257418381697029),(15,464183532534966587855121314586421797191721),(16,103366240927795),(17,76472970819332340091953300),(18,262462935697633858557747453961),(24,9335043399330544500896),(26,105016045478050),(29,93091014604860055328464916),(31,14093884491595690663998),(35,11274756136),(40,8523265057398753345686),(45,27039096188413661461428653334690322376466584715268),(47,2596398512802681696328759917281321),(50,92362802389045),(53,107598678045244540498288645),(54,653661659850430338636724617220),(56,689131017068421206),(63,89463204128345290686365701),(70,4728136397184355595121840490419240109806436376),(73,21269696624308115386415706311793909792),(74,14093889002891697938487),(77,2150098843603716459575852614696964),(78,1474612),(80,16980033590),(90,693301737034497781040335233032),(92,9335079445719279796381),(93,163),(94,2150173131189928875084353894891550),(108,93091014604860055328292869),(111,869298094457741465),(115,9798992004),(120,824242854582845526),(128,96718751479049957943935007),(141,54504960172517319068111210542736637993),(146,292188005152288925255614193705),(148,864791745917010068),(149,732915818291657023113528680456),(150,16979787800),(151,16979918888),(155,67128407391277971618003082524045516841),(160,4169419077551936512029),(167,549959778177498189603728262064559811412012),(169,16980410468),(173,1638472),(198,279807395833728110513388732462),(218,3726571096452010156052),(271,18777556473199826381419965279472074758),(294,139100368904339),(316,125355601207437),(339,869294244757758097),(349,38689795678257688443428881),(353,229254953140297),(422,38689352906871869996138569),(423,126035017979635242799349786),(439,92362802372633),(443,1139514621251829917),(497,111225898279995991260733488),(521,12101573059248096878609),(542,1148557008703971487),(636,122408425186410819356295234),(673,2596462902913983667603504900849696),(707,115457138711701987074252859),(790,2596462899286320620911296640319520),(804,7121289991447286882449),(805,1787965337157812228),(807,1823994134176776196),(808,3318039),(817,3318025),(822,3481873),(826,14352044320389790793794),(827,139648580722783),(830,3252503),(836,3514649),(858,14499618272979467206722),(859,1783483730447679532),(861,1819512527466643500),(862,1842030525603495980),(863,14942340130748496445506),(868,3547445),(874,3547447),(886,3547457),(904,15938536383718563266610),(915,15053034108739421585474),(940,1040435979809603759),(952,3481969),(956,7121289989798019465361),(976,725163654659670032),(1074,900803498021822473),(1198,3416421),(1201,869294245831483545),(1204,3383607),(1212,3383679),(1224,1148557007965921461),(1229,2548021),(1232,3416405),(1239,11843386209406458396704),(1241,85772108734599),(1242,140204713017532),(1254,262470492037476332793191841836),(1261,7047444454062500708488),(1276,10268360776),(1290,115457138711701986202050622),(1295,1139516820409262233),(1296,93696436785893249061896230),(1300,2596309380212937369259317381038088),(1307,316941969976585266140140830728),(1312,1139514621721690274),(1313,3449129),(1323,564567155771003225575670390932),(1359,103366375415972),(1365,14610298737421724516418),(1367,89464680070542517336350758),(1375,103366375415941),(1376,7379454324941129851014),(1388,3481897),(1402,864783493203697717),(1409,21270224038767098058501290139312193567),(1425,3481957),(1428,7121298995897762578577),(1431,702645114888167556),(1434,9408708775684919787665),(1435,1080994217999442085),(1438,869298093048455313),(1441,186923755315220),(1443,86871620378757),(1447,869298644079460514),(1457,9335079442970970595496),(1460,1040432131183132807),(1462,628942455813065196065067876502),(1464,100617462079638),(1481,792320314938127971692275114016),(1494,38689906309194081282293780),(1539,119860593524822),(1547,8412562074958963245224),(1548,421996328048354498179238603032272612556818),(1552,15385733114479583731780),(1567,6510264345),(1569,77078356079855239423131810),(1570,1040432131183337631),(1598,316943179013094352410827292680),(1601,8412530547011919970436),(1623,15100870713),(1626,89463204128345290686365721),(1644,10920724719606218006533),(1676,111225898279994890608189481),(1701,14905446628856040955950),(1736,945824880326280696912056664111),(1740,7084198277837396090905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2566788 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x30fc48780231235 0x225405f8547046e 0x6606587fd019e 0x3e11b836f001d) (w 0xa9a00ac0190029 0x118c0444019909a 0xd415089db0152 0x2eb2011cb4f06f2)) (q (w 0x180431d85430bba 0x22bc48e86771232 0xfdc3bc8b3505a2 0x1c40118391017e) (w 0x138442681d701ba 0x39400c881f032e 0x130c07187fd121e 0x6642681d71652))) (q (q (w 0x8e27384eb180d 0xc7c66c80af00b5 0x1b9c4b4801b1486 0xcec15c86e30dca) (w 0x6e16c839d0c02 0x86c00e849500d9 0x1dc412082491a32 0x4040468ad91646)) (q (w 0xcec46e801b07ce 0x194433181fd0bf6 0xae416c805f1a96 0x18040928915073a) (w 0xc7c057803a8037 0x28543cd86d50d92 0x1b41f185a9031a 0x352c331835f00b6)))) (q (q (q (w 0x4941ce82d900be 0x90410d82490c02 0x7619d81fd0572 0x336460c899b01b1) (w 0x2b643b8801d0002 0xcec46e81a1011a 0x352c32881fd0bf6 0xe7415c82d900be)) (q (w 0x6c3008125122a 0x25e450a818c803b 0xf9c31686e30b52 0x6c2c884f9003a) (w 0x49402f835f1a96 0xae446e891505b2 0x6e1ce86010676 0x1ebc00ec0710285))) (q (q (w 0x20407181b7013e 0x2cc1a783610ffa 0x306404780ad0002 0x2542e185030cee) (w 0x3b40c686090b0e 0x288418f821b0432 0x25a437285930c3e 0x30fc3eb86e90cda)) (q (w 0x199c35a867b0cd2 0x23743008a150cea 0x1b8c4bc803f122a 0xcec1ce82b907ce) (w 0xb7c0a740018b22 0xfc35f80010bd2 0x180446e8915142a 0x1b8c4bc85930b22))))) (q (q (q (q (w 0xcec1ce82b907ce 0x193c02c8a288003 0x130447e806b0136 0xb8416f8d910d76) (w 0x24542ef85e90bd6 0x25e42c9860111ba 0xf9c372895d0dc6 0x9e19d839d0572)) (q (w 0x32d408480af0969 0x19f4388854b0a92 0x1c9c4e685090bf2 0x2374315862908f2) (w 0x1b8c4bc86ed0b22 0x1b9c52186e51342 0x164c48a86b70d7a 0x63423480228053))) (q (q (w 0xa430286070c2a 0x130447e858f11ba 0x1fc32540239236 0x2aac05e80fb043e) (w 0xa62c888dd122a 0xd8430e84ef0ff9 0xa4267834f06ba 0x18242c380950b52)) (q (w 0x86426088fd0046 0x9c510831f0436 0x1b9448d858f0a3e 0x290c371897912d2) (w 0xe7415c83e70dce 0x17a011c33b0c02 0x1afc04e82d9026e 0x243c50a803f0002)))) (q (q (q (w 0xf9c37189790046 0xcec15c88dd122a 0x62c8839d0c02 0x306407680ad0039) (w 0x1f5c0718969063e 0x23f4204811a8047 0x244c01186fd0ada 0x19ec37b8191121e)) (q (w 0x180446e89150d6a 0x6842c8833b073a 0x6ac3fe81b30f5e 0x40d8801b013a) (w 0x93400e4023921e 0x1e6c36a831f01da 0xfc011401d81c6 0x180419d801d142a))) (q (q (w 0x1f5c0c8891b073a 0x6cc3d781ab0ffa 0x40d8801b013a 0x38c1c48021121e) (w 0x1f5c00d87fd013a 0x448d81b10356 0xc0034001921e 0x22010c919003b)) (q (w 0xc4944023825a 0x4b40034027921e 0x264459b8312800f 0x22f2014c37d136a) (w 0xc46a402b8142 0x14494402d918e 0xce001890e805f 0x39a01ac0670025)))))) (q (q (q (q (q (w 0x39406e80f116d2 0x3c47e403785c6 0x1304001809d0073 0x4b409780031222) (w 0x14261856f0ad2 0xf600187fc8077 0x15bc2b4803b0172 0x6946cc403b800a)) (q (w 0x4ac3588689016a 0x2dc0558b6d10ca 0x14e44d980e91582 0x305c13c82710a76) (w 0x2a7c55f8b63061a 0xb8c0ac8011195e 0x46261812d025e 0x31145a38b2f1905))) (q (q (w 0x310c0088a4116e2 0x56426084c305c6 0x4bc01c812c8023 0x4404e800302a6) (w 0x15bc05d85690076 0x14260802b0986 0x466218008800b 0x221a01cc3b30eb1)) (q (w 0x24d201dc8790006 0x92201fc9110006 0x2e4c1f38aaf004a 0xae40fe86e50d56) (w 0x140c4d78100804b 0x2afc01c8b4e8083 0x15a401f403985c6 0x3e0ad800f0087)))) (q (q (q (w 0x24c161835d002d 0x3c440f81a1004a 0x1ff40e58143021e 0x2d0c3d780bf01aa) (w 0x4c00f805300ce 0x231c57a86410572 0x24001812d122a 0x56c01f81fd0812)) (q (w 0x15bc0158021001e 0x19c51b40138ad2 0x37c26c87af0cee 0x246c1c080310ef2) (w 0x1f5c24a80510812 0x1ff200bc91d0c76 0x136427080310706 0x19dc24a891b069a))) (q (q (w 0x18ec3eb8017021e 0x19c63e4017923a 0x7040eb86770f5e 0x247431d80170322) (w 0x2ec00e87d70016 0xac007815b092a 0x15a401f80130042 0x2e2b7803b0ada)) (q (w 0x1f5c00a856d11f9 0xb8c01c8c83006e 0x684581400f9222 0x43c24a881f0cee) (w 0xc3409488fd06ba 0xae43eb80370ada 0x18ec00788c7187e 0xec00e82e3123a))))) (q (q (q (q (w 0x42007c09d0176 0x2c04e800f0176 0x84015856f0ad2 0x162b58005004e) (w 0xca005c01d1239 0x3e017812d0986 0x1ebc03281fd0069 0x18444b18649013a)) (q (w 0xc4278800d0be2 0x73450f83830552 0x3648c8911109a 0x4603280d50369) (w 0x14a43d78b3d0ced 0xb0c37f87450826 0x187c2048495109a 0x643d740138c76))) (q (q (w 0x1bfc00584130052 0xdf427082c30026 0x3401e8011013a 0x27e448889190812) (w 0xc2b5812f0ad2 0x3c2b780050012 0x1f5c003800d805a 0xcec0234007801a)) (q (w 0x18fc0d08040801b 0x163c3b68d188027 0xb0a00bc9b51842 0x1e840718a5709b2) (w 0x4c01e83890eda 0x50404e8d190576 0xae400d8001092a 0x18fc2a3800d0a3e)))) (q (q (q (w 0x2462000c409025e 0x10c47e80010ad6 0x1c002856f0012 0x60048003001e) (w 0x24c21e81a1103d 0x125400b835d06ee 0x15ac48c86410572 0x2ec0078011007a)) (q (w 0x2c0028007001a 0x15bc004812f0002 0x7447e80430812 0x5c1c4803c800b) (w 0x246432084950282 0x1024002809d0ad6 0x4005801d11fa 0x3c2b78009025e))) (q (w 0x15b40118043000e 0x542b788788003 0x4017800311fa 0x15a4013803f0982) (w 0x1461f8000800b 0x7448980090006 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h41 h42 h51 h62 h92 h107 h122 h123 h124 h128
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2566788 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3953,(R u1 Z5 1),(R u1 Z5 1)⟩,Z901,(R u101 (R u65 Z1703 65) 101),(R u57 Z3012 57)⟩,⟨⟨(R Z272 u5 5),Z4028,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1112 85),(R u101 Z1988 101),Z3432⟩,⟨⟨Z530,Z4106,Z530,Z530⟩,Z1311,Z2390,Z3654⟩,⟨Z760,Z1541,(R u37 (R u21 Z2716 21) 37),Z3841⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3972,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z962 u51 51),(R Z1815 u107 107),Z3225⟩,⟨⟨Z400,Z4046,Z400,Z400⟩,(R u85 Z1169 85),Z2046,Z3488⟩,⟨⟨Z567,(R Z4134 u51 51),Z567,Z567⟩,Z1365,Z2439,Z3712⟩,⟨Z787,Z1562,Z2797,Z3897⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3990,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1011 u52 52),(R u101 Z1889 101),Z3284⟩,⟨⟨(R u42 Z463 42),Z4065,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1216,(R u124 (R u108 Z2266 108) 124),Z3563⟩,⟨⟨(R u108 Z606 108),(R Z4153 u51 51),(R u108 Z606 108),(R u108 Z606 108)⟩,Z1405,(R Z2511 u51 51),Z3756⟩,⟨Z809,Z1592,Z2861,Z3918⟩⟩,⟨⟨⟨Z157,Z4009,Z157,Z157⟩,(R u85 Z1068 85),(R u101 Z1934 101),Z3351⟩,⟨⟨Z496,Z4085,Z496,Z496⟩,(R u57 Z1251 57),(R u42 Z2342 42),Z3613⟩,⟨Z697,Z1503,(R u116 Z2624 116),Z3816⟩,⟨Z827,Z1628,(R u57 Z2919 57),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3957,(R u65 Z22 65),(R u65 Z22 65)⟩,Z923,(R u42 Z1726 42),(R u57 Z3118 57)⟩,⟨⟨(R Z298 u69 69),Z4033,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1133 21),Z2017,Z3437⟩,⟨⟨Z534,Z4110,Z534,Z534⟩,Z1331,Z2398,Z3661⟩,⟨Z770,Z1545,(R u101 (R u85 Z2742 85) 101),Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3976,(R u65 Z63 65),(R u65 Z63 65)⟩,Z979,Z1825,Z3233⟩,⟨⟨Z404,Z4051,Z404,Z404⟩,Z1182,(R (R Z2112 u106 106) u107 107),Z3508⟩,⟨⟨Z576,(R Z4139 u62 62),Z576,Z576⟩,Z1384,(R Z2456 u44 44),Z3718⟩,⟨Z792,Z1571,Z2814,Z3902⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3994,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1015 u52 52),(R u101 Z1894 101),Z3321⟩,⟨⟨Z471,Z4070,Z471,Z471⟩,Z1222,Z2276,Z3570⟩,⟨⟨Z622,(R Z4159 u62 62),Z622,Z622⟩,(R Z1419 u60 60),Z2547,Z3761⟩,⟨Z813,Z1598,Z2875,Z3922⟩⟩,⟨⟨⟨Z161,Z4015,Z161,Z161⟩,(R u21 Z1077 21),Z1958,Z3384⟩,⟨⟨(R Z507 u106 106),(R Z4089 u51 51),(R Z507 u106 106),(R Z507 u106 106)⟩,(R u121 Z1274 121),Z2365,Z3617⟩,⟨Z719,Z1517,(R u124 (R u116 Z2675 116) 124),Z3825⟩,⟨(R u21 (R u1 Z847 1) 21),Z1632,(R u57 Z2925 57),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3962,(R u65 Z27 65),(R u65 Z27 65)⟩,Z929,(R u42 Z1732 42),(R u121 Z3138 121)⟩,⟨⟨Z334,Z4037,Z334,Z334⟩,(R u21 Z1145 21),Z2023,Z3447⟩,⟨⟨Z546,(R Z4125 u107 107),Z546,Z546⟩,(R Z1339 u122 122),Z2412,Z3668⟩,⟨Z777,Z1553,Z2765,Z3881⟩⟩,⟨⟨⟨Z88,Z3981,Z88,Z88⟩,Z984,(R (R Z1843 u44 44) u52 52),Z3237⟩,⟨⟨(R u1 Z411 1),Z4056,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1193,(R (R u42 (R Z2140 u41 41) 42) u44 44),Z3514⟩,⟨⟨(R Z588 u44 44),Z4143,(R Z588 u44 44),(R Z588 u44 44)⟩,(R (R Z1392 u92 92) u123 123),(R Z2460 u44 44),Z3724⟩,⟨Z796,Z1583,Z2837,Z3909⟩⟩,⟨⟨⟨Z139,Z4000,Z139,Z139⟩,(R u21 Z1050 21),(R u101 Z1901 101),Z3326⟩,⟨⟨Z476,Z4074,Z476,Z476⟩,Z1228,(R Z2299 u41 41),Z3577⟩,⟨⟨Z645,Z4164,Z645,Z645⟩,(R u85 Z1475 85),(R Z2562 u52 52),Z3773⟩,⟨Z817,Z1605,(R Z2884 u52 52),Z3926⟩⟩,⟨⟨⟨Z172,Z4019,Z172,Z172⟩,(R u85 Z1103 85),(R u37 Z1962 37),Z3403⟩,⟨⟨Z516,Z4095,Z516,Z516⟩,Z1293,Z2375,Z3632⟩,⟨Z724,Z1530,(R u124 (R u116 Z2684 116) 124),Z3829⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1655 u92 92) u128 128),(R u121 Z2941 121),Z3944⟩⟩⟩,⟨⟨⟨⟨Z35,Z3966,Z35,Z35⟩,Z941,Z1774,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z359,Z4042,Z359,Z359⟩,(R u85 Z1159 85),Z2030,Z3463⟩,⟨⟨(R Z561 u107 107),(R Z4129 u107 107),(R Z561 u107 107),(R Z561 u107 107)⟩,Z1358,Z2428,Z3696⟩,⟨Z782,Z1558,Z2790,Z3885⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3985,(R u1 Z99 1),(R u1 Z99 1)⟩,Z992,(R u37 Z1873 37),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4060,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1200,(R (R Z2191 u41 41) u44 44),Z3522⟩,⟨⟨Z593,(R Z4148 u51 51),Z593,Z593⟩,Z1397,(R u108 Z2472 108),Z3746⟩,⟨Z805,Z1587,Z2850,Z3913⟩⟩,⟨⟨⟨Z151,(R Z4004 u51 51),Z151,Z151⟩,(R u85 Z1062 85),(R u37 Z1907 37),Z3333⟩,⟨⟨Z480,Z4079,Z480,Z480⟩,(R u57 Z1239 57),Z2329,Z3591⟩,⟨Z671,(R u85 Z1488 85),(R u116 Z2568 116),Z3780⟩,⟨Z822,Z1613,(R u116 Z2898 116),Z3931⟩⟩,⟨⟨⟨Z184,(R Z4024 u107 107),Z184,Z184⟩,(R u85 Z1108 85),(R u37 Z1972 37),Z3422⟩,⟨⟨Z522,Z4101,Z522,Z522⟩,Z1302,Z2385,Z3645⟩,⟨Z749,Z1537,(R u124 (R u116 Z2691 116) 124),Z3833⟩,⟨Z896,(R u37 (R u1 Z1666 1) 37),(R u57 (R u42 Z2954 42) 57),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3954 u51 51),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z903,(R u101 (R u65 Z1704 65) 101),(R u57 Z3015 57)⟩,⟨⟨Z284,Z4029,Z284,Z284⟩,Z1129,(R u101 Z1998 101),Z3433⟩,⟨⟨Z531,(R Z4107 u51 51),Z531,Z531⟩,Z1312,Z2392,Z3656⟩,⟨Z763,Z1542,(R u37 (R u21 Z2719 21) 37),Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3973,(R u1 Z44 1),(R u1 Z44 1)⟩,Z967,Z1818,Z3227⟩,⟨⟨Z401,(R Z4048 u62 62),Z401,Z401⟩,(R u85 Z1170 85),Z2052,Z3495⟩,⟨⟨Z568,Z4135,Z568,Z568⟩,Z1366,Z2444,Z3713⟩,⟨Z788,Z1563,Z2799,Z3898⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3991,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1012 u52 52),(R u101 Z1890 101),Z3317⟩,⟨⟨Z465,Z4066,Z465,Z465⟩,Z1217,(R u124 (R u108 Z2268 108) 124),Z3564⟩,⟨⟨(R Z612 u92 92),Z4154,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1406,(R u121 Z2516 121),Z3758⟩,⟨Z810,Z1595,Z2862,Z3919⟩⟩,⟨⟨⟨Z158,Z4010,Z158,Z158⟩,(R u85 Z1069 85),(R u101 Z1935 101),Z3357⟩,⟨⟨Z497,Z4086,Z497,Z497⟩,(R u121 Z1265 121),(R u42 Z2347 42),Z3614⟩,⟨Z710,Z1511,(R u116 Z2627 116),Z3820⟩,⟨Z830,Z1629,(R u57 Z2920 57),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3959 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,Z924,(R u42 Z1727 42),(R Z3129 u62 62)⟩,⟨⟨Z300,Z4034,Z300,Z300⟩,(R u21 Z1140 21),Z2019,Z3439⟩,⟨⟨Z541,(R Z4112 u62 62),Z541,Z541⟩,(R (R Z1336 u92 92) u122 122),Z2399,Z3663⟩,⟨Z771,Z1546,(R u101 (R u85 Z2745 85) 101),Z3871⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3977,(R u65 Z64 65),(R u65 Z64 65)⟩,Z980,(R (R Z1839 u44 44) u52 52),Z3234⟩,⟨⟨Z405,Z4052,Z405,Z405⟩,Z1187,(R u42 Z2135 42),Z3509⟩,⟨⟨Z579,Z4140,Z579,Z579⟩,(R (R Z1389 u92 92) u123 123),(R Z2457 u44 44),Z3719⟩,⟨Z793,Z1572,Z2815,Z3903⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3997 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u116 Z1022 116),(R u101 Z1895 101),Z3322⟩,⟨⟨(R u42 Z472 42),Z4071,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1223,(R u37 Z2278 37),Z3572⟩,⟨⟨(R Z639 u5 5),Z4160,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u21 Z1449 21),Z2548,Z3762⟩,⟨Z814,Z1599,(R Z2880 u52 52),Z3923⟩⟩,⟨⟨⟨Z162,Z4016,Z162,Z162⟩,(R u21 Z1080 21),(R u37 Z1959 37),Z3390⟩,⟨⟨(R Z509 u106 106),(R Z4090 u51 51),(R Z509 u106 106),(R Z509 u106 106)⟩,(R u121 Z1277 121),Z2369,Z3618⟩,⟨Z720,(R Z1524 u62 62),(R u124 (R u116 Z2678 116) 124),Z3826⟩,⟨(R u21 (R u1 Z849 1) 21),Z1634,(R u57 Z2927 57),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3963,(R u65 Z31 65),(R u65 Z31 65)⟩,Z932,Z1735,(R u121 Z3144 121)⟩,⟨⟨Z335,Z4038,Z335,Z335⟩,Z1154,Z2025,Z3449⟩,⟨⟨Z550,(R (R Z4126 u51 51) u107 107),Z550,Z550⟩,(R (R Z1340 u92 92) u122 122),Z2417,Z3670⟩,⟨Z778,Z1554,Z2766,Z3882⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3982,(R u1 Z90 1),(R u1 Z90 1)⟩,Z985,(R (R Z1844 u44 44) u52 52),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4057,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1195,(R (R u42 (R Z2141 u41 41) 42) u44 44),Z3515⟩,⟨⟨(R Z589 u44 44),Z4144,(R Z589 u44 44),(R Z589 u44 44)⟩,(R Z1393 u123 123),(R Z2461 u44 44),Z3733⟩,⟨Z797,Z1584,Z2840,Z3910⟩⟩,⟨⟨⟨Z141,Z4001,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),Z3327⟩,⟨⟨(R u42 Z477 42),Z4075,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1230,(R u101 Z2304 101),Z3578⟩,⟨⟨Z647,(R Z4167 u62 62),Z647,Z647⟩,(R u85 Z1478 85),(R Z2563 u52 52),Z3774⟩,⟨Z818,Z1606,(R Z2885 u52 52),Z3927⟩⟩,⟨⟨⟨Z175,Z4020,Z175,Z175⟩,(R u85 Z1104 85),(R u37 Z1969 37),Z3408⟩,⟨⟨Z519,Z4096,Z519,Z519⟩,Z1294,(R Z2377 u106 106),Z3635⟩,⟨Z734,Z1532,(R u124 (R u116 Z2687 116) 124),Z3830⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1656 u128 128),(R u121 Z2943 121),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3968,(R u1 Z37 1),(R u1 Z37 1)⟩,Z944,(R Z1788 u51 51),(R Z3209 u122 122)⟩,⟨⟨Z360,(R Z4043 u51 51),Z360,Z360⟩,(R u85 Z1166 85),Z2031,Z3465⟩,⟨⟨(R Z564 u107 107),(R (R Z4131 u62 62) u107 107),(R Z564 u107 107),(R Z564 u107 107)⟩,Z1362,(R Z2429 u107 107),Z3707⟩,⟨Z783,Z1559,Z2793,Z3886⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3986,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1003,(R u37 Z1875 37),Z3272⟩,⟨⟨(R u65 Z441 65),Z4061,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1201,(R (R Z2192 u41 41) u44 44),Z3524⟩,⟨⟨(R u108 Z595 108),(R Z4149 u51 51),(R u108 Z595 108),(R u108 Z595 108)⟩,Z1399,(R u108 Z2474 108),Z3747⟩,⟨Z806,Z1588,Z2855,Z3914⟩⟩,⟨⟨⟨Z154,Z4006,Z154,Z154⟩,(R u85 Z1064 85),(R u37 Z1910 37),Z3337⟩,⟨⟨Z486,Z4080,Z486,Z486⟩,(R u57 Z1242 57),(R u42 Z2330 42),Z3598⟩,⟨Z678,Z1496,(R u116 Z2571 116),Z3782⟩,⟨Z823,Z1614,(R u57 Z2914 57),Z3932⟩⟩,⟨⟨⟨Z190,Z4025,Z190,Z190⟩,(R u85 Z1109 85),(R u37 Z1974 37),Z3424⟩,⟨⟨Z524,Z4102,Z524,Z524⟩,Z1305,Z2387,Z3651⟩,⟨Z754,Z1538,(R u124 (R u116 Z2693 116) 124),Z3835⟩,⟨Z897,(R u37 (R u1 Z1672 1) 37),(R u57 Z2955 57),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3955,(R u65 Z19 65),(R u65 Z19 65)⟩,Z906,Z1712,Z3105⟩,⟨⟨Z287,Z4030,Z287,Z287⟩,(R u21 Z1130 21),Z2011,Z3434⟩,⟨⟨Z532,Z4108,Z532,Z532⟩,Z1313,Z2394,Z3658⟩,⟨Z765,Z1543,(R u37 (R u21 Z2720 21) 37),Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3974 u51 51),(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,Z1819,Z3231⟩,⟨⟨Z402,Z4049,Z402,Z402⟩,(R u85 Z1171 85),Z2055,Z3500⟩,⟨⟨Z570,Z4136,Z570,Z570⟩,Z1367,Z2450,Z3715⟩,⟨Z789,Z1566,Z2802,Z3900⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3992,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1013 u52 52),(R u101 Z1891 101),Z3318⟩,⟨⟨(R u42 Z466 42),Z4067,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1218,(R u124 (R u108 Z2269 108) 124),Z3568⟩,⟨⟨Z618,Z4155,Z618,Z618⟩,Z1408,Z2537,Z3759⟩,⟨Z811,Z1596,Z2863,Z3920⟩⟩,⟨⟨⟨Z159,(R Z4013 u62 62),Z159,Z159⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),Z3359⟩,⟨⟨Z499,Z4087,Z499,Z499⟩,(R u121 Z1268 121),(R Z2353 u62 62),Z3615⟩,⟨Z714,Z1512,(R u116 Z2630 116),Z3823⟩,⟨(R u21 (R u1 Z836 1) 21),Z1630,(R u57 Z2922 57),(R Z3938 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3960,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,Z1728,(R u121 Z3132 121)⟩,⟨⟨(R Z323 u5 5),Z4035,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1142 21),Z2020,Z3445⟩,⟨⟨Z543,Z4113,Z543,Z543⟩,(R (R Z1337 u92 92) u122 122),Z2401,Z3665⟩,⟨Z772,Z1547,(R u101 (R u85 Z2746 85) 101),Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3979 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,Z982,(R Z1841 u52 52),Z3235⟩,⟨⟨Z406,Z4053,Z406,Z406⟩,Z1189,(R (R u42 (R Z2138 u41 41) 42) u44 44),Z3510⟩,⟨⟨Z586,(R Z4141 u51 51),Z586,Z586⟩,(R (R Z1390 u92 92) u123 123),(R Z2458 u44 44),Z3721⟩,⟨Z794,Z1580,(R Z2829 u51 51),Z3906⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3998 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u116 Z1034 116),(R u101 Z1896 101),Z3323⟩,⟨⟨(R u42 Z474 42),(R Z4072 u51 51),(R u42 Z474 42),(R u42 Z474 42)⟩,Z1225,(R u37 Z2285 37),Z3574⟩,⟨⟨(R Z642 u5 5),Z4161,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u21 Z1456 21),Z2551,Z3763⟩,⟨Z815,Z1600,(R Z2881 u52 52),Z3924⟩⟩,⟨⟨⟨Z163,Z4017,Z163,Z163⟩,(R u21 Z1081 21),(R u37 Z1960 37),Z3395⟩,⟨⟨Z512,Z4092,Z512,Z512⟩,Z1288,Z2370,Z3619⟩,⟨Z722,Z1527,(R u124 (R u116 Z2681 116) 124),Z3827⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1653 u92 92),(R u57 (R Z2929 u41 41) 57),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3964,(R u65 Z32 65),(R u65 Z32 65)⟩,Z933,Z1765,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z344,(R Z4040 u107 107),Z344,Z344⟩,(R u85 Z1156 85),Z2028,Z3458⟩,⟨⟨Z555,(R Z4127 u107 107),Z555,Z555⟩,Z1341,Z2418,Z3680⟩,⟨Z780,Z1556,(R Z2777 u62 62),Z3883⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3983,(R u1 Z91 1),(R u1 Z91 1)⟩,Z988,(R u116 (R u108 Z1852 108) 116),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R Z429 u41 41),(R Z4058 u51 51),(R Z429 u41 41),(R Z429 u41 41)⟩,Z1197,(R u42 (R Z2142 u41 41) 42),Z3519⟩,⟨⟨(R Z590 u44 44),(R Z4146 u62 62),(R Z590 u44 44),(R Z590 u44 44)⟩,Z1395,(R u108 Z2462 108),Z3737⟩,⟨Z798,Z1585,Z2841,(R Z3911 u51 51)⟩⟩,⟨⟨⟨Z149,Z4002,Z149,Z149⟩,(R u85 Z1060 85),Z1905,Z3328⟩,⟨⟨(R u42 Z478 42),(R Z4077 u62 62),(R u42 Z478 42),(R u42 Z478 42)⟩,Z1231,(R u101 Z2313 101),Z3579⟩,⟨(R Z669 u69 69),(R u85 Z1482 85),(R Z2565 u52 52),Z3775⟩,⟨Z819,Z1608,(R u116 Z2886 116),Z3928⟩⟩,⟨⟨⟨Z178,Z4021,Z178,Z178⟩,(R u85 Z1106 85),(R u37 Z1970 37),Z3410⟩,⟨⟨Z520,(R Z4099 u62 62),Z520,Z520⟩,Z1296,Z2382,Z3637⟩,⟨Z747,Z1533,(R u124 (R u116 Z2688 116) 124),Z3831⟩,⟨Z883,(R (R Z1657 u92 92) u128 128),(R u121 Z2944 121),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3969,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z959 u51 51),(R Z1791 u51 51),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z365,Z4044,Z365,Z365⟩,(R u85 Z1167 85),Z2033,Z3467⟩,⟨⟨Z565,(R Z4132 u107 107),Z565,Z565⟩,Z1363,(R Z2430 u107 107),Z3708⟩,⟨Z784,Z1560,Z2794,Z3895⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3987,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1006,(R u37 Z1879 37),Z3273⟩,⟨⟨(R u65 Z447 65),(R Z4063 u62 62),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1202,(R (R Z2193 u41 41) u44 44),Z3525⟩,⟨⟨(R u108 Z598 108),(R Z4150 u51 51),(R u108 Z598 108),(R u108 Z598 108)⟩,Z1400,(R Z2485 u128 128),Z3749⟩,⟨Z807,Z1589,Z2856,(R Z3916 u62 62)⟩⟩,⟨⟨⟨Z155,Z4007,Z155,Z155⟩,(R u85 Z1065 85),(R u37 Z1911 37),Z3339⟩,⟨⟨Z488,(R Z4083 u107 107),Z488,Z488⟩,(R u57 Z1245 57),(R u42 Z2336 42),Z3602⟩,⟨Z683,Z1500,(R u116 Z2580 116),Z3783⟩,⟨Z825,Z1620,(R u57 Z2915 57),(R Z3933 u51 51)⟩⟩,⟨⟨⟨Z191,Z4026,Z191,Z191⟩,(R u85 Z1110 85),Z1983,Z3425⟩,⟨⟨Z525,(R Z4104 u107 107),Z525,Z525⟩,Z1309,Z2388,Z3652⟩,⟨Z756,Z1539,(R u116 Z2696 116),Z3837⟩,⟨Z898,(R u37 (R u1 Z1678 1) 37),(R u57 (R u42 Z2956 42) 57),(R Z3951 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3956,(R u65 Z21 65),(R u65 Z21 65)⟩,Z920,(R u42 Z1723 42),(R u57 Z3117 57)⟩,⟨⟨Z288,(R Z4032 u62 62),Z288,Z288⟩,(R u21 Z1131 21),Z2016,Z3436⟩,⟨⟨Z533,Z4109,Z533,Z533⟩,Z1314,Z2395,Z3660⟩,⟨Z766,Z1544,(R u101 (R u85 Z2736 85) 101),Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3975,(R u65 Z62 65),(R u65 Z62 65)⟩,Z971,Z1822,Z3232⟩,⟨⟨Z403,Z4050,Z403,Z403⟩,Z1180,Z2058,Z3505⟩,⟨⟨Z573,Z4137,Z573,Z573⟩,Z1381,Z2451,Z3716⟩,⟨Z790,Z1569,Z2806,Z3901⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3993,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1014 u52 52),(R u101 Z1892 101),Z3319⟩,⟨⟨(R u42 Z469 42),(R Z4069 u107 107),(R u42 Z469 42),(R u42 Z469 42)⟩,Z1219,(R u108 (R (R Z2271 u106 106) u107 107) 108),Z3569⟩,⟨⟨Z619,(R Z4158 u62 62),Z619,Z619⟩,Z1411,Z2541,Z3760⟩,⟨Z812,Z1597,Z2869,Z3921⟩⟩,⟨⟨⟨Z160,(R Z4014 u62 62),Z160,Z160⟩,Z1076,(R u101 Z1941 101),Z3372⟩,⟨⟨Z502,Z4088,Z502,Z502⟩,(R u121 Z1271 121),Z2358,Z3616⟩,⟨Z717,Z1514,(R Z2646 u123 123),Z3824⟩,⟨(R u21 (R u1 Z842 1) 21),Z1631,(R u57 Z2923 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3961,(R u65 Z26 65),(R u65 Z26 65)⟩,Z927,(R u42 Z1729 42),(R u121 Z3137 121)⟩,⟨⟨(R Z326 u5 5),Z4036,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1144 21),Z2022,Z3446⟩,⟨⟨Z544,(R Z4124 u107 107),Z544,Z544⟩,(R (R Z1338 u92 92) u122 122),Z2404,Z3666⟩,⟨Z775,Z1550,Z2753,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3980,(R u65 Z69 65),(R u65 Z69 65)⟩,Z983,(R (R Z1842 u44 44) u52 52),Z3236⟩,⟨⟨(R u1 Z408 1),(R Z4055 u107 107),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1191,(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3512⟩,⟨⟨(R Z587 u44 44),Z4142,(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R Z1391 u92 92) u123 123),Z2459,Z3722⟩,⟨Z795,Z1582,(R Z2832 u51 51),(R Z3908 u107 107)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3999,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1036 u92 92),(R u101 Z1898 101),Z3325⟩,⟨⟨(R u42 Z475 42),Z4073,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1226,(R u37 Z2291 37),Z3575⟩,⟨⟨(R Z643 u5 5),(R Z4163 u62 62),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1470,Z2560,Z3764⟩,⟨Z816,Z1603,(R Z2882 u52 52),Z3925⟩⟩,⟨⟨⟨Z164,Z4018,Z164,Z164⟩,(R u21 Z1085 21),(R u37 Z1961 37),Z3401⟩,⟨⟨Z515,Z4094,Z515,Z515⟩,Z1291,Z2371,Z3620⟩,⟨Z723,Z1529,(R u124 (R u116 Z2682 116) 124),Z3828⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1654 u92 92) u128 128),(R u121 Z2939 121),Z3943⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3965,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z936,Z1770,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z352 u69 69),Z4041,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1157 85),Z2029,Z3460⟩,⟨⟨(R Z560 u107 107),(R Z4128 u107 107),(R Z560 u107 107),(R Z560 u107 107)⟩,Z1352,Z2424,Z3694⟩,⟨Z781,Z1557,(R Z2778 u62 62),Z3884⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3984,(R u1 Z92 1),(R u1 Z92 1)⟩,Z989,(R u116 (R u108 Z1861 108) 116),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4059,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1199,Z2188,Z3521⟩,⟨⟨(R Z591 u44 44),Z4147,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1396,(R u108 Z2468 108),Z3742⟩,⟨Z804,Z1586,Z2849,Z3912⟩⟩,⟨⟨⟨Z150,(R Z4003 u51 51),Z150,Z150⟩,(R u85 Z1061 85),(R u37 Z1906 37),Z3331⟩,⟨⟨(R u42 Z479 42),Z4078,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1235,(R u101 Z2317 101),Z3582⟩,⟨(R Z670 u69 69),(R u85 Z1484 85),(R Z2567 u52 52),Z3776⟩,⟨Z820,Z1609,Z2889,(R Z3930 u107 107)⟩⟩,⟨⟨⟨Z181,Z4022,Z181,Z181⟩,(R u85 Z1107 85),(R u37 Z1971 37),Z3412⟩,⟨⟨Z521,(R Z4100 u62 62),Z521,Z521⟩,Z1300,Z2383,Z3644⟩,⟨Z748,Z1536,(R u124 (R u116 Z2690 116) 124),Z3832⟩,⟨Z894,(R (R Z1658 u92 92) u128 128),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3971 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z960 u51 51),(R Z1813 u107 107),Z3211⟩,⟨⟨Z377,Z4045,Z377,Z377⟩,(R u85 Z1168 85),Z2045,Z3475⟩,⟨⟨Z566,Z4133,Z566,Z566⟩,Z1364,Z2435,Z3710⟩,⟨Z786,Z1561,Z2796,Z3896⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3988,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1010,(R u37 (R Z1888 u5 5) 37),Z3274⟩,⟨⟨Z459,Z4064,Z459,Z459⟩,Z1213,(R (R Z2194 u41 41) u44 44),Z3543⟩,⟨⟨(R u108 Z604 108),(R (R Z4152 u51 51) u62 62),(R u108 Z604 108),(R u108 Z604 108)⟩,Z1402,Z2488,Z3752⟩,⟨Z808,Z1591,Z2859,Z3917⟩⟩,⟨⟨⟨Z156,Z4008,Z156,Z156⟩,(R u85 Z1066 85),(R u37 Z1913 37),Z3341⟩,⟨⟨Z491,(R Z4084 u107 107),Z491,Z491⟩,(R u57 Z1248 57),(R u42 Z2340 42),Z3604⟩,⟨Z687,Z1501,(R Z2592 u122 122),Z3810⟩,⟨Z826,Z1627,(R u57 Z2918 57),Z3934⟩⟩,⟨⟨⟨Z247,(R Z4027 u51 51),Z247,Z247⟩,(R u85 Z1111 85),(R u101 Z1986 101),Z3428⟩,⟨⟨Z528,Z4105,Z528,Z528⟩,Z1310,Z2389,Z3653⟩,⟨Z757,Z1540,(R u37 (R u21 Z2710 21) 37),Z3840⟩,⟨Z899,(R u101 (R u65 Z1698 65) 101),(R u57 Z3011 57),Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
