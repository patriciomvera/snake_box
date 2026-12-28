import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2754795 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3293521) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10805813401) (lf 745551) (lf 1925227)) (node (node (lf 95118293082253) (lf 86871082516496) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 132506252353737) (lf 2007219)) (node (node (lf 1237015) (lf 1335363) (lf 1237015) (lf 1237015)) (lf 16711622837) (lf 14967070931) (lf 1720444884026638398)) (node (node (lf 981886983952629915) (lf 139651399532616) (lf 981886983952629915) (lf 981886983952629915)) (lf 17248526521) (lf 8265145767599913156766) (lf 3244315))) (node (node (node (lf 4630683653) (lf 3293535) (lf 4630683653) (lf 4630683653)) (lf 1466531) (lf 14027432133) (lf 139104396091597)) (node (node (lf 927837190414786694) (lf 10939990040) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 981902380672499858) (lf 16712130791)) (node (node (lf 118207768879251) (lf 16107462768) (lf 118207768879251) (lf 118207768879251)) (lf 16845856923) (lf 8389369933) (lf 141304358969585)) (node (node (lf 8117414155484147122316) (lf 138553498501216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 680003) (lf 141302345441489) (lf 3457321))) (node (node (node (lf 4765048839) (lf 3211631) (lf 4765048839) (lf 4765048839)) (lf 127005338427527) (lf 100949364644900102929432590) (lf 140203907735759)) (node (node (lf 10403094675) (lf 10469269532) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 119311441649815) (lf 2056315)) (node (node (lf 1261025489527685128) (lf 136351522422836) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 139100906021021) (lf 69825498701915) (lf 9482770506747171700960)) (node (node (lf 122606218076311) (lf 16108052592) (lf 122606218076311) (lf 122606218076311)) (lf 47834058006599) (lf 59930162274341) (lf 3506487))) (node (node (node (lf 4899086345) (lf 3187075) (lf 4899086345) (lf 4899086345)) (lf 1925295) (lf 62128917192777) (lf 1153054011731837136)) (node (node (lf 1677893637) (lf 10940039198) (lf 1677893637) (lf 1677893637)) (lf 103915996995749) (lf 136904298930377) (lf 14020088513050138345532)) (node (node (lf 32437673631771) (lf 16107724912) (lf 32437673631771) (lf 32437673631771)) (lf 8523341871) (lf 140202833862875) (lf 3178765)) (node (lf 18143888220177) (lf 40136939708425) (lf 6913040457) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (lf 15100813469) (lf 1794253) (lf 1007723)) (node (node (lf 1171471) (lf 13087408144) (lf 1171471) (lf 1171471)) (lf 4228259887) (lf 8265082710607389065360) (lf 2023603)) (node (node (lf 17044108140551) (lf 14362001443) (lf 17044108140551) (lf 17044108140551)) (lf 1531963) (lf 16846119067) (lf 140204578824415)) (node (node (lf 33537051025429) (lf 14362173526) (lf 33537051025429) (lf 33537051025429)) (lf 12416589985) (lf 1843297) (lf 3490077))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (lf 6778363941) (lf 15906480325) (lf 1080994218401956012)) (node (node (lf 6493974569610265067656) (lf 109961363914776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1450033) (lf 186922480205844) (lf 16577781975)) (node (node (lf 118208171532435) (lf 16912769148) (lf 118208171532435) (lf 118208171532435)) (lf 68723570860085) (lf 139103053766813) (lf 17249067249)) (node (node (lf 52231030448159) (lf 1925220) (lf 52231030448159) (lf 52231030448159)) (lf 1728707) (lf 9445746397716005191840) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3359091) (lf 13355786375) (lf 13355786375)) (lf 2617548809) (lf 14966972615) (lf 140203773452463)) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550840499) (lf 9076798002144061571270) (lf 8523833435)) (node (node (lf 119309428007063) (lf 13423370312) (lf 119309428007063) (lf 119309428007063)) (lf 12684992669) (lf 53332690001951) (lf 3227907)) (node (node (lf 8191075032088930599054) (lf 16913358972) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 98531217785703672605851654) (lf 61029808365639) (lf 3244349))) (node (node (node (lf 110511187370119) (lf 3416479) (lf 110511187370119) (lf 110511187370119)) (lf 4094042157) (lf 123709085573321) (lf 1153054011731607728)) (node (node (lf 3556941829) (lf 109961766567966) (lf 3556941829) (lf 3556941829)) (lf 9002857885867424759956) (lf 1117015867454570696) (lf 139104127525053)) (node (node (lf 10404369013426501156891) (lf 16913031292) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 17114325179) (lf 123710025162911) (lf 3358995)) (node (lf 10625473221738958618640) (lf 114912455614661) (lf 925799) (lf 3227975)))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (lf 15100813457) (lf 1053962173398220994) (lf 2056427)) (node (node (lf 9961593105864873598982) (lf 9664495632) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7449600047) (lf 712787) (lf 1859795)) (node (node (lf 47830433718279) (lf 819235) (lf 47830433718279) (lf 47830433718279)) (lf 94905178124558541550665754) (lf 68725987057755) (lf 9445881521099733975230)) (node (node (lf 85837127663781805736280084) (lf 138552827412566) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1153025970829459632) (lf 1585320401457348640) (lf 3522847))) (node (node (node (lf 13221601413) (lf 3228003) (lf 13221601413) (lf 13221601413)) (lf 55528894275589) (lf 8707854109071898083468) (lf 69826572574799)) (node (node (lf 7674638256168252850312) (lf 126454038577176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849681) (lf 1540282755446358086) (lf 141303956283577)) (node (node (lf 963857191877664902) (lf 13087703092) (lf 963857191877664902) (lf 963857191877664902)) (lf 68723570745373) (lf 139103053652125) (lf 17249050873)) (node (node (lf 86441664369572614550798358) (lf 17046683748) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 6778593349) (lf 1859683) (lf 3375413))) (node (node (node (lf 11208417415) (lf 3539315) (lf 11208417415) (lf 11208417415)) (lf 303113) (lf 14966972559) (lf 1974385)) (node (node (lf 1677893651) (lf 10469802012) (lf 1677893651) (lf 1677893651)) (lf 1482805) (lf 9076798002144061472918) (lf 16980598971)) (node (node (lf 6789122479188201341064) (lf 15033983072) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139100905971885) (lf 69825364451415) (lf 3326211)) (node (node (lf 8191210140077751713934) (lf 138554572243056) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 118210990497927) (lf 1108016365720846534) (lf 3211583))) (node (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (lf 7315365933) (lf 123709085573265) (lf 1007667)) (node (node (lf 99516339626131) (lf 126454441230366) (lf 99516339626131) (lf 99516339626131)) (lf 4228276263) (lf 6376104027) (lf 9445872513899808129212)) (node (node (lf 120407194837147) (lf 123158724870216) (lf 120407194837147) (lf 120407194837147)) (lf 140200551866527) (lf 140202699612375) (lf 3277079)) (node (lf 10805829789) (lf 972891882211819716) (lf 7584129097) (lf 3457353)))) (node (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (lf 417827) (lf 7315529805) (lf 68727060930605)) (node (node (lf 96217938911367) (lf 139647641436176) (lf 96217938911367) (lf 96217938911367)) (lf 16040468655) (lf 5839151123) (lf 16980582645)) (node (node (lf 5838725143) (lf 1925155) (lf 5838725143) (lf 5838725143)) (lf 12819325107) (lf 8389402717) (lf 141304359002361)) (node (node (lf 121506840682651) (lf 15033262176) (lf 121506840682651) (lf 121506840682651)) (lf 1153024871049330848) (lf 141302345490653) (lf 3227941))) (node (node (node (lf 7231862348606289805445) (lf 3244397) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368103) (lf 7449747535) (lf 110620845065368920025317422)) (node (node (lf 1812111379) (lf 136349643374616) (lf 1812111379) (lf 1812111379)) (lf 16174686353) (lf 12617996332616565440534) (lf 9445854497302812229816)) (node (node (lf 13745439023113) (lf 12080414772) (lf 13745439023113) (lf 13745439023113)) (lf 12685107357) (lf 1135028616763637916) (lf 141303956250849)) (node (node (lf 122606352326811) (lf 136354877866086) (lf 122606352326811) (lf 122606352326811)) (lf 97926681079912863791333380) (lf 59930162520133) (lf 3522869))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 62128917192783) (lf 132507192107185)) (node (node (lf 15944596496389) (lf 136349911810076) (lf 15944596496389) (lf 15944596496389)) (lf 1387141674136125460) (lf 123709622509721) (lf 2072701)) (node (node (lf 7969822190145161576584) (lf 15436636262) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228341791) (lf 105784551419033653416149022) (lf 3457285)) (node (node (lf 53328528793629) (lf 139654889193596) (lf 53328528793629) (lf 53328528793629)) (lf 7896134315035445444742) (lf 1108016365720617126) (lf 3350935))) (node (node (node (lf 24740152582149) (lf 3506559) (lf 24740152582149) (lf 24740152582149)) (lf 12684992677) (lf 114912724066449) (lf 2023669)) (node (node (lf 99516339626117) (lf 138549069316126) (lf 99516339626117) (lf 99516339626117)) (lf 170427658059798) (lf 8255135771) (lf 69827243532351)) (node (node (lf 120407194820755) (lf 15772221512) (lf 120407194820755) (lf 120407194820755)) (lf 12819308721) (lf 122609976598687) (lf 3473689)) (node (lf 10805829777) (lf 972891882211819656) (lf 827465) (lf 3293515))))) (node (node (node (node (node (lf 1106053) (lf 3375445) (lf 1106053) (lf 1106053)) (lf 123705863938201) (lf 12175328519692063703106) (lf 893035)) (node (node (lf 112710479126669) (lf 10939924496) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 123709085524113) (lf 2056439)) (node (node (lf 17044108140563) (lf 1597603) (lf 17044108140563) (lf 17044108140563)) (lf 136901614280857) (lf 16846151899) (lf 14093884496544365527102)) (node (node (lf 981886983818403986) (lf 123159664394326) (lf 981886983818403986) (lf 981886983818403986)) (lf 12685025441) (lf 9371954918371161129118) (lf 3277083))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (lf 1859747) (lf 14832771277) (lf 139104396091565)) (node (node (lf 927837191354318991) (lf 98966247473176) (lf 927837191354318991) (lf 927837191354318991)) (lf 16040583343) (lf 186923151409220) (lf 16712130775)) (node (node (lf 87421443301511) (lf 16643981347) (lf 87421443301511) (lf 87421443301511)) (lf 9224227824150620029082) (lf 8389369885) (lf 141304358969569)) (node (node (lf 8117414157133615890572) (lf 139653010145376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 811075) (lf 141302345441441) (lf 3522857))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (lf 95668720124038) (lf 14027448519) (lf 140203907735727)) (node (node (lf 10403111059) (lf 10940022812) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 122609976631447) (lf 8523849851)) (node (node (lf 1261025489527668744) (lf 138550545711156) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12685058221) (lf 53332690034719) (lf 3162371)) (node (node (lf 105014032031887) (lf 16643981419) (lf 105014032031887) (lf 105014032031887)) (lf 56630687899719) (lf 13134568224772871192612) (lf 3522871))) (node (node (node (lf 4899151881) (lf 3219847) (lf 4899151881) (lf 4899151881)) (lf 1532067) (lf 53331750363153) (lf 1153054011731837104)) (node (node (lf 3556974613) (lf 98966650126366) (lf 3556974613) (lf 3556974613)) (lf 134702859460773) (lf 123709622395033) (lf 1711436585126035516)) (node (node (lf 50029859676187) (lf 16643981379) (lf 50029859676187) (lf 50029859676187)) (lf 8523341855) (lf 123710025195679) (lf 3211535)) (node (lf 53328528777241) (lf 5436416071) (lf 843877) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (lf 10805780625) (lf 1925325) (lf 1941739)) (node (node (lf 17043571204103) (lf 109960827043856) (lf 17043571204103) (lf 17043571204103)) (lf 4228243495) (lf 8855446076609906933904) (lf 2056419)) (node (node (lf 2080579607) (lf 14362632278) (lf 2080579607) (lf 2080579607)) (lf 4228358203) (lf 9224371956933029675162) (lf 140203773386943)) (node (node (lf 51131384569883) (lf 15772336214) (lf 51131384569883) (lf 51131384569883)) (lf 17248493745) (lf 53332690051105) (lf 3408159))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (lf 3557072901) (lf 15906611405) (lf 1135037413930401964)) (node (node (lf 7674566190327676371080) (lf 117657945423896) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288702993) (lf 1531274456344330260) (lf 2039929)) (node (node (lf 118208171532423) (lf 17046683683) (lf 118208171532423) (lf 118208171532423)) (lf 68723570860061) (lf 139103322218701) (lf 17249067233)) (node (node (lf 34636696870935) (lf 16107044964) (lf 34636696870935) (lf 34636696870935)) (lf 1859779) (lf 9445746397716005126304) (lf 3260715))) (node (node (node (lf 10134610055) (lf 3391859) (lf 10134610055) (lf 10134610055)) (lf 319525) (lf 16040714439) (lf 8855513644349823500462)) (node (node (lf 1220629) (lf 109961632350236) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 8191327264458147414166) (lf 8523833403)) (node (node (lf 88520954912905) (lf 14362001475) (lf 88520954912905) (lf 88520954912905)) (lf 16980091053) (lf 69825498701903) (lf 3252619)) (node (node (lf 8191210140627843104918) (lf 17046683755) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 118211393167559) (lf 61029808136231) (lf 3277117))) (node (node (node (lf 84122371432581) (lf 3441021) (lf 84122371432581) (lf 84122371432581)) (lf 7315267629) (lf 132505178595529) (lf 1153054011597390000)) (node (node (lf 83417800140907063963435012) (lf 117658348077086) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 9002839869819446395028) (lf 1008925627905540248) (lf 9445872513900345131228)) (node (node (lf 10404369013426501148690) (lf 17046683715) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12819226783) (lf 140202833862863) (lf 3522835)) (node (lf 10625756950164884652048) (lf 119311039013063) (lf 991335) (lf 3260743)))) (node (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (lf 1335331) (lf 1679437) (lf 1941613)) (node (node (lf 87420906365063) (lf 126453501706256) (lf 87420906365063) (lf 87420906365063)) (lf 11879702695) (lf 745555) (lf 1859763)) (node (node (lf 5838675991) (lf 1335396) (lf 5838675991) (lf 5838675991)) (lf 12819341499) (lf 53332555816989) (lf 9445881521099197104318)) (node (node (lf 85837127663781805736230924) (lf 139652339056726) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1153025970829459616) (lf 12986944728738600452128) (lf 3211553))) (node (node (node (lf 11074183301) (lf 3342691) (lf 11074183301) (lf 11074183301)) (lf 88255274414894044026257412) (lf 1695823) (lf 69826572574767)) (node (node (lf 7674638256168252833928) (lf 10201423896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686289) (lf 1540282755446358038) (lf 141303956054201)) (node (node (lf 963857191810515078) (lf 109963242962996) (lf 963857191810515078) (lf 963857191810515078)) (lf 11658617006051033448476) (lf 1135030266232520908) (lf 141304224686305)) (node (node (lf 86441664369572614550765582) (lf 15435915366) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 4899512325) (lf 106993846205060452603936802) (lf 3391797))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (lf 1333091880531165192) (lf 16040714383) (lf 62129856946257)) (node (node (lf 29139004465171) (lf 126454307012636) (lf 29139004465171) (lf 29139004465171)) (lf 33538661834773) (lf 9076798001593970114710) (lf 17114816731)) (node (node (lf 7969714099905612644488) (lf 819267) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100905971869) (lf 69825364418639) (lf 3350935)) (node (node (lf 1318945) (lf 139654083887216) (lf 1318945) (lf 1318945)) (lf 127007083520135) (lf 1108016365720846502) (lf 3244351))) (node (node (node (lf 684626317392527492) (lf 3383707) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879686309) (lf 132505178595473) (lf 811091)) (node (node (lf 86321931657349) (lf 10604077086) (lf 86321931657349) (lf 86321931657349)) (lf 4228276247) (lf 6241869851) (lf 9335178535360133824700)) (node (node (lf 102814874558611) (lf 13422592072) (lf 102814874558611) (lf 102814874558611)) (lf 140200551768223) (lf 122610245099679) (lf 3375385)) (node (lf 123705863954589) (lf 7969930299079227113608) (lf 925797) (lf 3162443)))) (node (node (node (node (lf 2483101701) (lf 3440987) (lf 2483101701) (lf 2483101701)) (lf 811043) (lf 6241755205) (lf 68726792429645)) (node (node (lf 113810124955783) (lf 85772107743256) (lf 113810124955783) (lf 113810124955783)) (lf 12819226791) (lf 14698602707) (lf 16712114357)) (node (node (lf 5838659591) (lf 1335403) (lf 5838659591) (lf 5838659591)) (lf 12819325083) (lf 6510321693) (lf 141304359002353)) (node (node (lf 6936696433977169445004) (lf 15772418144) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1597507) (lf 123710025212065) (lf 3309861))) (node (node (node (lf 1543577607) (lf 3309933) (lf 1543577607) (lf 1543577607)) (lf 385063) (lf 6375989319) (lf 140203907735783)) (node (node (lf 1812127763) (lf 138548666662936) (lf 1812127763) (lf 1812127763)) (lf 1080961229026328720) (lf 119311441748167) (lf 1121531563521802424)) (node (node (lf 10330320810210796666888) (lf 126455917625396) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16980091067) (lf 1135030266232406172) (lf 17249018097)) (node (node (lf 88521357582479) (lf 138553901154406) (lf 88521357582479) (lf 88521357582479)) (lf 112713432342661) (lf 55531981545509) (lf 3359031))) (node (node (node (lf 1677795335) (lf 3449251) (lf 1677795335) (lf 1677795335)) (lf 1433773) (lf 53331750412305) (lf 141303419363505)) (node (node (lf 29139004497941) (lf 138548935098396) (lf 29139004497941) (lf 29139004497941)) (lf 1387137825643986964) (lf 136903762043081) (lf 1711436586065690716)) (node (node (lf 7969822190145161560200) (lf 1925187) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8523341883) (lf 105785658228184424664121374) (lf 3514795)) (node (lf 18144022437905) (lf 8486430125394151096454) (lf 9076870067985174806694) (lf 3547567))) (node (node (node (lf 24740957921293) (lf 3539327) (lf 24740957921293) (lf 24740957921293)) (lf 11611185293) (lf 132506252353741) (lf 2056437)) (node (node (lf 702645114753925252) (lf 139648580960286) (lf 702645114753925252) (lf 702645114753925252)) (lf 170428463366166) (lf 104576584825608357357961242) (lf 1720444884832075870)) (node (node (lf 120409073901723) (lf 131954818023496) (lf 120409073901723) (lf 120409073901723)) (lf 12819308705) (lf 140202699579551) (lf 3490073)) (node (lf 123705863954577) (lf 972891882211803272) (lf 991345) (lf 3342667))))) (node (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (lf 10805813393) (lf 1695949) (lf 909419)) (node (node (lf 112711552868493) (lf 98965710602256) (lf 112711552868493) (lf 112711552868493)) (lf 8707709976289488437388) (lf 132505178546321) (lf 2023651)) (node (node (lf 1677910035) (lf 13422362659) (lf 1677910035) (lf 1677910035)) (lf 16711622809) (lf 14967070875) (lf 141304358985951)) (node (node (lf 981886983952621714) (lf 14362116182) (lf 981886983952621714) (lf 981886983952621714)) (lf 17248526513) (lf 9371954918370892693662) (lf 3293467))) (node (node (node (lf 78582687194285503361908741) (lf 3375457) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1351717) (lf 15906513101) (lf 132507057627309)) (node (node (lf 927837191354310790) (lf 10201096216) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040452239) (lf 1531274456344330260) (lf 17114783975)) (node (node (lf 118208171548823) (lf 16644333688) (lf 118208171548823) (lf 118208171548823)) (lf 1548349) (lf 139103322218715) (lf 17249067257)) (node (node (lf 1302559) (lf 15435874404) (lf 1302559) (lf 1302559)) (lf 1614019) (lf 9445746397716005191888) (lf 3162411))) (node (node (node (lf 10134560903) (lf 3342703) (lf 10134560903) (lf 10134560903)) (lf 126455515504802) (lf 14966989007) (lf 132507191861423)) (node (node (lf 12013756563) (lf 98966515908636) (lf 12013756563) (lf 12013756563)) (lf 483379) (lf 118211661586583) (lf 8389615707)) (node (node (lf 88520954929289) (lf 139650057355316) (lf 88520954929289) (lf 88520954929289)) (lf 12685058205) (lf 53332690001999) (lf 3187075)) (node (node (lf 105014031999119) (lf 16644923512) (lf 105014031999119) (lf 105014031999119)) (lf 47833655336967) (lf 1892455) (lf 3522875))) (node (node (node (lf 84122371432583) (lf 3375485) (lf 84122371432583) (lf 84122371432583)) (lf 1053944579064430754) (lf 62128917192721) (lf 1085498367919390896)) (node (node (lf 1946329093) (lf 10603749406) (lf 1946329093) (lf 1946329093)) (lf 6936804533563976614036) (lf 136904298930329) (lf 139105067180253)) (node (node (lf 10404224882845128286226) (lf 16644595832) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11732696719070832476190) (lf 123710025162959) (lf 3457297)) (node (lf 53328528777233) (lf 44535120437257) (lf 8121098343) (lf 3342661)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (lf 123705863905425) (lf 1695939) (lf 1958123)) (node (node (lf 25840603766799) (lf 117657408552976) (lf 25840603766799) (lf 25840603766799)) (lf 7449468967) (lf 8855446076609772716176) (lf 2056403)) (node (node (lf 47830836387863) (lf 15033172003) (lf 47830836387863) (lf 47830836387863)) (lf 4094124083) (lf 1810525) (lf 9445881521099734106334)) (node (node (lf 33537319477269) (lf 131955757547606) (lf 33537319477269) (lf 33537319477269)) (lf 17248493729) (lf 1585320401457348688) (lf 3440927))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (lf 6778429477) (lf 14832738445) (lf 1957999)) (node (node (lf 7674638247921714299016) (lf 123155503644696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702673) (lf 186923151294484) (lf 3080313)) (node (node (lf 711652314142883974) (lf 17046986878) (lf 711652314142883974) (lf 711652314142883974)) (lf 68723570810925) (lf 123709890863261) (lf 141304224751857)) (node (node (lf 52231030431771) (lf 16643981412) (lf 52231030431771) (lf 52231030431771)) (lf 1613893) (lf 9445746397715736690848) (lf 3309867))) (node (node (node (lf 11208351879) (lf 3424627) (lf 11208351879) (lf 11208351879)) (lf 401447) (lf 13893165199) (lf 9372026984762365821102)) (node (node (lf 15944596496403) (lf 117658213859356) (lf 15944596496403) (lf 15944596496403)) (lf 12550824083) (lf 9076798002144061571222) (lf 17114833147)) (node (node (lf 119307817394325) (lf 14362894422) (lf 119307817394325) (lf 119307817394325)) (lf 16980091037) (lf 53332689936415) (lf 3260675)) (node (node (lf 8191210140627843104910) (lf 17047576702) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 127007486189767) (lf 127008828350631) (lf 3309885))) (node (node (node (lf 110510650499205) (lf 3506557) (lf 110510650499205) (lf 110510650499205)) (lf 4094009381) (lf 114912858284177) (lf 1007715)) (node (node (lf 86321931657363) (lf 123155906297886) (lf 86321931657363) (lf 86321931657363)) (lf 9002857884217955877012) (lf 1117015867454570648) (lf 9445872513900345131196)) (node (node (lf 87421711769747) (lf 17047249022) (lf 87421711769747) (lf 87421711769747)) (lf 17114325167) (lf 123710025097375) (lf 3178773)) (node (lf 88521357631641) (lf 114912455614601) (lf 843849) (lf 3342663)))) (node (node (node (node (lf 873787397950718084) (lf 3490135) (lf 873787397950718084) (lf 873787397950718084)) (lf 303139) (lf 5436448837) (lf 68727060930661)) (node (node (lf 96217938927759) (lf 131951059927056) (lf 96217938927759) (lf 96217938927759)) (lf 12819243183) (lf 679955) (lf 1728691)) (node (node (lf 5838659603) (lf 15435874339) (lf 5838659603) (lf 5838659603)) (lf 12685107355) (lf 8389369947) (lf 9445881518900173848766)) (node (node (lf 88521223397525) (lf 15033204832) (lf 88521223397525) (lf 88521223397525)) (lf 1153025970829394080) (lf 1585320401457250336) (lf 3244321))) (node (node (node (lf 13221666949) (lf 3424613) (lf 13221666949) (lf 13221666949)) (lf 99517413499013) (lf 5436465223) (lf 69826438291535)) (node (node (lf 1204243) (lf 15771828248) (lf 1204243) (lf 1204243)) (lf 16174686381) (lf 1540278906820018198) (lf 1153058410315284696)) (node (node (lf 1253401) (lf 117659824472116) (lf 1253401) (lf 1253401)) (lf 11658900734477227884572) (lf 1008927827197264028) (lf 17249050865)) (node (node (lf 88521357615255) (lf 15772467302) (lf 88521357615255) (lf 88521357615255)) (lf 6778626117) (lf 1053968771877191842) (lf 3424565))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (lf 385069) (lf 8781650092566125265038) (lf 7584211025)) (node (node (lf 1946329107) (lf 10469859356) (lf 1946329107) (lf 1946329107)) (lf 33538661720085) (lf 123709622509769) (lf 17114816699)) (node (node (lf 7969822190145161576596) (lf 1597540) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 139100905906333) (lf 69825364418591) (lf 3416479)) (node (node (lf 18144022470681) (lf 138555109113976) (lf 18144022470681) (lf 18144022470681)) (lf 127008023109831) (lf 1071983720075411622) (lf 3277119))) (node (node (node (lf 900799099506311300) (lf 3408255) (lf 900799099506311300) (lf 900799099506311300)) (lf 12685025453) (lf 123709085556937) (lf 679987)) (node (node (lf 99516339658901) (lf 131951999451166) (lf 99516339658901) (lf 99516339658901)) (lf 170428463464486) (lf 6376087635) (lf 9445872510601273245884)) (node (node (lf 120407060603027) (lf 126457259802696) (lf 120407060603027) (lf 120407060603027)) (lf 1144019321196232862) (lf 140202699612319) (lf 3408153)) (node (lf 10805829785) (lf 936859236700815496) (lf 8121000009) (lf 3195211)))) (node (node (node (node (lf 4630585349) (lf 3490139) (lf 4630585349) (lf 4630585349)) (lf 1351843) (lf 7315497029) (lf 68726792429613)) (node (node (lf 113811198828687) (lf 86871619387416) (lf 113811198828687) (lf 113811198828687)) (lf 11745419407) (lf 14430134419) (lf 16980549813)) (node (node (lf 84023517438318590189256710) (lf 1925283) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16845889723) (lf 68725987057741) (lf 141304359002337)) (node (node (lf 8117414157133615939732) (lf 131956428636256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 565315) (lf 123710025179345) (lf 3326245))) (node (node (node (lf 4764803079) (lf 3342701) (lf 4764803079) (lf 4764803079)) (lf 319495) (lf 7449731143) (lf 132507192058063)) (node (node (lf 82814444134824463330082835) (lf 139648178307096) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1466419) (lf 122610110881991) (lf 1153058410315055288)) (node (node (lf 1261025489527685140) (lf 12080472116) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 103916399665309) (lf 1826911) (lf 17249018081)) (node (node (lf 105014166282391) (lf 139653412798566) (lf 105014166282391) (lf 105014166282391)) (lf 112163408068740) (lf 7315693637) (lf 3408183))) (node (node (node (lf 1677795333) (lf 3506553) (lf 1677795333) (lf 1677795333)) (lf 1532077) (lf 62128917192781) (lf 141303419347121)) (node (node (lf 1946361877) (lf 139648446742556) (lf 1946361877) (lf 1946361877)) (lf 11363464594523139899412) (lf 119311441666201) (lf 1711436586065690684)) (node (node (lf 1269787) (lf 1597547) (lf 1269787) (lf 1269787)) (lf 69823216705567) (lf 105785658223678075989245982) (lf 3547567)) (node (lf 53328528793625) (lf 8486466157489704943750) (lf 7584145509) (lf 3178821))) (node (node (node (lf 9887797121270329483268) (lf 83572547584016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906218149) (lf 123709085556881) (lf 2007267)) (node (node (lf 810731505810817156) (lf 12080021539) (lf 810731505810817156) (lf 810731505810817156)) (lf 1396149972701069334) (lf 14967087323) (lf 1720444884832075838)) (node (node (lf 837756402579759250) (lf 136352864600136) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685090993) (lf 140202699514015) (lf 3522841)) (node (lf 15100813471) (lf 647245) (lf 925769) (lf 3359055))))) (node (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (lf 123705863938193) (lf 1679555) (lf 876643)) (node (node (lf 918828892453707908) (lf 9664225296) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433647) (lf 132506252353681) (lf 2023635)) (node (node (lf 47830433718291) (lf 13423108168) (lf 47830433718291) (lf 47830433718291)) (lf 136351858458776) (lf 14698569883) (lf 141304358887647)) (node (node (lf 1286173) (lf 126458199326806) (lf 1286173) (lf 1286173)) (lf 17248526497) (lf 9371950412022486253726) (lf 3440925))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (lf 3557138469) (lf 14832738501) (lf 139104127393965)) (node (node (lf 82208726765350394861289480) (lf 13087473688) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 8781505959783715618958) (lf 186923151409172) (lf 17114783959)) (node (node (lf 118207768879239) (lf 16912449571) (lf 118207768879239) (lf 118207768879239)) (lf 33539064504349) (lf 123709890977949) (lf 141304358904033)) (node (node (lf 34636831121431) (lf 876644) (lf 34636831121431) (lf 34636831121431)) (lf 1630403) (lf 8302034753247350751392) (lf 3195179))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (lf 126455045701766) (lf 16040730831) (lf 140203773452495)) (node (node (lf 14161240211) (lf 10469531676) (lf 14161240211) (lf 14161240211)) (lf 417811) (lf 122609976533143) (lf 8389615675)) (node (node (lf 119307817394327) (lf 13422362691) (lf 119307817394327) (lf 119307817394327)) (lf 16980091061) (lf 69825498701911) (lf 3195139)) (node (node (lf 7010483411371519295630) (lf 16912449643) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 56630687883271) (lf 7449927751) (lf 3178813))) (node (node (node (lf 110510650499207) (lf 3391869) (lf 110510650499207) (lf 110510650499207)) (lf 1417261) (lf 101553901283135817486237712) (lf 9445818464107209818288)) (node (node (lf 3557007381) (lf 13087522846) (lf 3557007381) (lf 3557007381)) (lf 9002857885867424759972) (lf 136903761928345) (lf 139104664527069)) (node (node (lf 10404368998033204142098) (lf 16912449603) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819325087) (lf 140202833862871) (lf 3522833)) (node (lf 53328528744465) (lf 12101424440460528091144) (lf 7584145481) (lf 3211591)))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (lf 15100813465) (lf 1794255) (lf 1925347)) (node (node (lf 43432789811215) (lf 123154966773776) (lf 43432789811215) (lf 43432789811215)) (lf 4228243471) (lf 1728595) (lf 2056371)) (node (node (lf 1677910023) (lf 15033720928) (lf 1677910023) (lf 1677910023)) (lf 8254873627) (lf 6510321755) (lf 9445881521099734106302)) (node (node (lf 33537050976269) (lf 136353804124246) (lf 33537050976269) (lf 33537050976269)) (lf 855787295642878112) (lf 12986944728738600452128) (lf 3490079))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (lf 6778298373) (lf 15906480269) (lf 69826572574823)) (node (node (lf 7674638256168252850316) (lf 10201366552) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16174686383) (lf 1761367) (lf 141303956283609)) (node (node (lf 963857191877664914) (lf 12080144436) (lf 963857191877664914) (lf 963857191877664914)) (lf 68723570810909) (lf 139103322218653) (lf 141304224751841)) (node (node (lf 52231030431767) (lf 16912449636) (lf 52231030431767) (lf 52231030431767)) (lf 5167980613) (lf 9445746396616225063072) (lf 3326251))) (node (node (node (lf 13355835527) (lf 3506547) (lf 13355835527) (lf 13355835527)) (lf 319497) (lf 16040845519) (lf 9372022478413690945710)) (node (node (lf 29138736029715) (lf 123155772080156) (lf 29138736029715) (lf 29138736029715)) (lf 837768498751226002) (lf 9076770979996205891734) (lf 16980599003)) (node (node (lf 119309428072601) (lf 15033172035) (lf 119309428072601) (lf 119309428072601)) (lf 103915996946589) (lf 69825498701855) (lf 3293443)) (node (node (lf 8191210140627843072142) (lf 136355548954736) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 127008023060679) (lf 131407143297191) (lf 3162431))) (node (node (node (lf 110511187370117) (lf 3539325) (lf 110511187370117) (lf 110511187370117)) (lf 7315234853) (lf 132506252353743) (lf 1007699)) (node (node (lf 99516071190675) (lf 10604019742) (lf 99516071190675) (lf 99516071190675)) (lf 9002857885867424645268) (lf 1117012018962432152) (lf 9445872513900345000124)) (node (node (lf 102815008792731) (lf 117661166649416) (lf 102815008792731) (lf 102815008792731)) (lf 17114325151) (lf 140202833862815) (lf 3227925)) (node (lf 88521357631633) (lf 119310502125705) (lf 8121098341) (lf 3408201)))) (node (node (node (node (lf 872488965) (lf 3539287) (lf 872488965) (lf 872488965)) (lf 319523) (lf 6241787981) (lf 68727060930637)) (node (node (lf 113810124972175) (lf 136349106503696) (lf 113810124972175) (lf 113810124972175)) (lf 11879702671) (lf 6107619411) (lf 9224480056518695862450)) (node (node (lf 2080563207) (lf 15436374118) (lf 2080563207) (lf 2080563207)) (lf 16845873339) (lf 6510321741) (lf 9408965512754617893054)) (node (node (lf 103914654638235) (lf 126458870415456) (lf 103914654638235) (lf 103914654638235)) (lf 1153025970560958624) (lf 1585320401323032608) (lf 3293473))) (node (node (node (lf 13221798021) (lf 3178861) (lf 13221798021) (lf 13221798021)) (lf 94569074278532) (lf 6376005711) (lf 69826438291503)) (node (node (lf 1543675923) (lf 131951596797976) (lf 1543675923) (lf 1543675923)) (lf 132503030833297) (lf 1540282755446259734) (lf 1153058410315284664)) (node (node (lf 18143619768341) (lf 123157382692916) (lf 18143619768341) (lf 18143619768341)) (lf 12685107381) (lf 1135030266232520860) (lf 17249050849)) (node (node (lf 105014166282395) (lf 131956831289446) (lf 105014166282395) (lf 105014166282395)) (lf 6778560517) (lf 7315693667) (lf 3506485))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 483373) (lf 1712209) (lf 132507192107217)) (node (node (lf 3556941843) (lf 131951865233436) (lf 3556941843) (lf 3556941843)) (lf 1387141674136125476) (lf 136904298930391) (lf 9372081034554964132026)) (node (node (lf 7969822186296669536392) (lf 15435874371) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1564735) (lf 69825364353055) (lf 3449251)) (node (node (lf 18144022470673) (lf 139654620758136) (lf 18144022470673) (lf 18144022470673)) (lf 127008023044231) (lf 1108012517094375590) (lf 3309887))) (node (node (node (lf 15944059559941) (lf 3441023) (lf 15944059559941) (lf 15944059559941)) (lf 15906250925) (lf 132505178579145) (lf 1666398938913718322)) (node (node (lf 99516071190661) (lf 136350046027806) (lf 99516071190661) (lf 99516071190661)) (lf 170428463464470) (lf 6376087579) (lf 2089087)) (node (node (lf 102815008776339) (lf 13422649416) (lf 102815008776339) (lf 102815008776339)) (lf 12819341497) (lf 140202699579599) (lf 3424537)) (node (lf 123705863954585) (lf 972888033719779464) (lf 991333) (lf 3244363)))) (node (node (node (node (lf 2483200005) (lf 3211615) (lf 2483200005) (lf 2483200005)) (lf 1368227) (lf 5167947789) (lf 110016382146554406048989228)) (node (node (lf 927828394321764486) (lf 10200834072) (lf 927828394321764486) (lf 927828394321764486)) (lf 16040452263) (lf 14698569875) (lf 17114800375)) (node (node (lf 87421443301523) (lf 16107044899) (lf 87421443301523) (lf 87421443301523)) (lf 12550824091) (lf 68725987057693) (lf 17249067261)) (node (node (lf 8117414157133615939724) (lf 136354475212896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 581699) (lf 123709890961569) (lf 3408169))) (node (node (node (lf 4764917767) (lf 3162479) (lf 4764917767) (lf 4764917767)) (lf 843815) (lf 7449862223) (lf 132507192058031)) (node (node (lf 10134659219) (lf 86871887822876) (lf 10134659219) (lf 10134659219)) (lf 434227) (lf 122610110881943) (lf 1153058410180837560)) (node (node (lf 1261021641035644936) (lf 131953475846196) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139100906021045) (lf 53332690034775) (lf 17248952545)) (node (node (lf 105014032031895) (lf 16107044971) (lf 105014032031895) (lf 105014032031895)) (lf 1630279) (lf 6778560549) (lf 3424567))) (node (node (node (lf 1677860873) (lf 3539321) (lf 1677860873) (lf 1677860873)) (lf 1532079) (lf 53331750395921) (lf 141303419117745)) (node (node (lf 29138736029701) (lf 10603487262) (lf 29138736029701) (lf 29138736029701)) (lf 1387141674136010772) (lf 136903762043033) (lf 1711436586065559612)) (node (node (lf 17044376608787) (lf 16107044931) (lf 17044376608787) (lf 17044376608787)) (lf 4228243487) (lf 123710025195735) (lf 3383707)) (node (lf 53328528793617) (lf 1646665) (lf 8121016421) (lf 3195205))) (node (node (node (lf 86321394720901) (lf 85771570872336) (lf 86321394720901) (lf 86321394720901)) (lf 12684992653) (lf 132505178579089) (lf 2007251)) (node (node (lf 810733704834072708) (lf 12080930868) (lf 810733704834072708) (lf 810733704834072708)) (lf 12416622745) (lf 14832853147) (lf 1720444884831944766)) (node (node (lf 981871590655615122) (lf 138551887888456) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685090977) (lf 9371954918371161194702) (lf 3195163)) (node (lf 88521223381137) (lf 745549) (lf 991305) (lf 3178833))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a24edc3c30961 0xbba4eec77710b6 0x1bfa172c2e50d02 0x27861b189df8d86) (w 0x128a4f1c4910965 0x9924f2c6db0cde 0x16ba4f3c36906da 0x19ec37849e98e56)) (q (w 0x152425b46f18dea 0x27ae07182d88deb 0x15dc26449ed857e 0x21cc40649ef8d4e) (w 0x27ce43987ba93e3 0x4f417b89f58ee6 0x27824fbc0e3057e 0x21a443349f98a9e))) (q (q (w 0x1b6c4fec82713f7 0x1474500c59113ff 0x8ec17a4a038c36 0x1d2c3d4825906c2) (w 0x282502c0010e92 0x44c09e40a1854a 0x1a1c346870c940f 0x654060817c9413)) (q (w 0x282e4f88772832b 0x283637f867105ed 0x1d5c3ad88770f82 0x12ca507c811102a) (w 0xafc17b4a118cea 0x129a50ac1191427 0x1a9c2664a178922 0x21c250dc1251433)))) (q (q (q (w 0x287e4328a1d90e6 0x1554510c6df0dfe 0x48c00a4a238d86 0x46425a4a25823e) (w 0x283c2594a278922 0x28a624881190aaa 0x132e265868709a1 0xb62268c5650796)) (q (w 0x43437a4a2b81b6 0x1a6c34e89d48deb 0x1cc439e89a0945b 0x28c634186ea945f) (w 0x28ce1b3836b04c9 0x25c251ac1f502b1 0x25f251bc4e709ca 0x28de51b899f09c6))) (q (q (w 0x22e445484e11159 0x21cc42a4a39946e 0x1bba51dc6ad10e2 0x200a51ec6cd0e3e) (w 0x23da51fc80d10e6 0x1e1a520c99f03fa 0x2762521c7b510b6 0x1af2522c7250e62)) (q (w 0x1fd2523c6bf0cf2 0x7d44764a4990c6 0x1b343774a4b841e 0xd1c34e8a3c949b) (w 0x29464398824949f 0x28fc254487190e2 0x295624884b114a7 0x295e3af88490ced))))) (q (q (q (q (w 0x16a252cc6990d69 0x216c3da4a5b8e56 0x297e1e8805694bb 0x275a530c36f0e21) (w 0x298e52289d50e3e 0x2012532c9f30f61 0x29a64138a6790d2 0x2032535c8250b1d)) (q (w 0x290c16e4a5194a2 0x29442584a6d8326 0x29c6416882a94df 0xc3e27c830f02d5) (w 0x13e63aa87b305b5 0x1ae2539c3cf099d 0x216c4034a758d32 0x64c255878714ef))) (q (q (w 0x29ee2b484cc94f3 0x1f1a53ec66f0df5 0x12442524a7f90c2 0x2a0636686ec894b) (w 0x2932541c3d10995 0x218c3bf4a4d8e3a 0x13dc279858e8eff 0x2a1634482e889e7)) (q (w 0x2a1e49984e71281 0xb6a544c4810b5d 0x1a8c4c94a8b857e 0x1a644a14a8d8d3e) (w 0x1d6c3c44a8f8d36 0x1ab43ad885c8f13 0x208c3fc482b9056 0x2a4612c84030f5a)))) (q (q (q (w 0x25bc549c6a30d71 0x1a644a04a9592fa 0x1a6c4994a978d3a 0xf4400a4a9992fa) (w 0x2a761a386ee9537 0xdbc1cb4a9f8d3a 0x1d4c3d74aa183ea 0x19fc26747af84b2)) (q (w 0x1ecc43488569547 0x2a9e5458aa58d5a 0x1bba554c36f039d 0x992555c3530d3a) (w 0x15ec50d4aad8da2 0x164c43889e09437 0xfdc21083f8955f 0x2ac613982648843))) (q (q (w 0x52559c8690f65 0x1bba4b2c92512ca 0x18843784ab58cfe 0x20b43db4ab78a62) (w 0x2aee16d8ab99012 0x139c4c74abd8952 0x137c4b74abf89ba 0x165a55fcabf12fa)) (q (w 0x17bc4574ac194d2 0x18544574ac3916e 0x2b0656084ac958b 0x1ada563c82d1011) (w 0x2a6a564c69f0e32 0x299c42b4a9b874e 0x2b3613b82649597 0x1bfa567c36b06ce)))))) (q (q (q (q (q (w 0x1b3c2854ad18d92 0x2b5629585a495a7 0x12a256bc5290821 0x1eb412c4ad98cea) (w 0x2b6e34f86b88f5b 0x2b760fb856f0b59 0x2aaa56fc4ff0b51 0x109c2084ae18a5e)) (q (w 0x16b42d7844909fa 0x127c0ba850a95c7 0x7f42b78aa8893f 0x80407a815a9553) (w 0x2384473801495cb 0x494093812111cf 0x253451288ea95cf 0x64a512cae71216))) (q (q (w 0xd341cc4ae78a3e 0xf344b74ae98402 0x97c1674aeb87aa 0x87c1808aed8486) (w 0x2bc652e886a95df 0x147c19786df05b2 0x216c4354af381b6 0x2bde57886de95eb)) (q (w 0x264257cc51f0dbd 0x1aea57dc32f0e62 0x7942c94afd860a 0x2c06038815895ff) (w 0x1b7a581ca1f0db9 0xafc16b4b058a32 0xa6c149838e960f 0x3cc07680149613)))) (q (q (q (w 0x2c36079815a9617 0x1124587c5050afd 0x205a588c1cf038e 0x2c4e3e184b90eba) (w 0xcbc28f8af705ad 0x2c5e33a82d8962b 0x18e42018a491081 0x2c6642d88109083)) (q (w 0x1b343864b1b90ee 0x1efe42d87be963b 0x1bfc17a8b1f90ee 0x21f6030887c9643) (w 0x1ea4591c8530e91 0x1b5c34b4b258002 0xcfc1a88264964f 0x459187f69653))) (q (q (w 0x219436d4b238806 0x27fc2c64b2b8ebe 0x1d5443386de93ff 0x2cbe4fe86de965b) (w 0x214c3fb4b318b2e 0x2cd62a384b09667 0x1fbe40288690fdd 0x2cde0b885290a15)) (q (w 0x99259cc2bf05e9 0x2b5a1a0c34106aa 0x21c437f43558a62 0x1d463a9875095af) (w 0x2bbc34b85090dad 0x30c26084c50d76 0x131602a81cd039e 0x153c43c8a710b19))))) (q (q (q (q (w 0x17f445b475393f2 0x209c2c84aef8e76 0x27c44324b3b8eaa 0x1b6c32986fa967b) (w 0x209443288770b1a 0x2034408875f0eae 0x1b0c28c8b3f8962 0x1cc445e88bb0a8e)) (q (w 0x20525a0c4910e4a 0x2d163e08b43905a 0xf3c4558b41116d 0x1cec1df8aef1152) (w 0x2d0636186da95df 0x2d1e28d80e7094d 0x1b44208862704c9 0xd0437886ef0d9e))) (q (q (w 0x7c444e462786aa 0xbd41ca83631693 0xa6c14982bf069a 0x22d411c821f0c4e) (w 0x2b1433088b68c4f 0x146436186db0c26 0xf341f586271176 0x1a841d386b509d6)) (q (w 0x12bc57785cf0b12 0x20543ad87c110ca 0x1d7c4018b471136 0xefc2a384b1101a) (w 0x16e433b46278922 0x1b6c25384a305a6 0x22bc28c86c30dbe 0x200c31386991176)))) (q (q (q (w 0x212c406875f10ca 0x151c258880f0eaa 0x1ada2dcc491077e 0x2d2e34d86278602) (w 0x2bbc35085b91146 0x13160f884c48b73 0x1b0c2a783631641 0x2d3e2fc88ae969b)) (q (w 0x22ac1e78b519152 0x165a2dcc8bd0b72 0xa4c12149fd93fa 0x90a5aac66316a7) (w 0x2d663878b578536 0x15410f8b5b8cf6 0x2d7e5ab871496bb 0x2d765ae86b5097a))) (q (q (w 0x15410f84911156 0x20345628b2a96c3 0xfac33484b1116e 0x12f436083d91156) (w 0x1c54387853d0892 0xe9c121829b0526 0x146402a821f077e 0x1ad42e785b916c2)) (q (w 0x90a562caef0d42 0x2d8602a8b2b843e 0x2d6c5624b638536 0x173c02a821f0d42) (w 0x2d62562c5b915de 0x15410f8b5b8d9a 0x2d9456288ba96cb 0x173c3508aef0b72))))))) (q (q (q (q (q (q (w 0x29be53785908b73 0x2cea562ca690b21 0xb6c44687b303ce 0x38c28c86750922) (w 0x7c450388cc95df 0x90c149839503a6 0xc9419780e3043e 0x1dd43db82bf05b2)) (q (w 0x201440487550eb6 0x2c259dc0e3094e 0xa4c1168aef03f2 0x12444c28243053a) (w 0x2bbe28c821f1676 0x2cee0e983250729 0x209443285910dbe 0x1244258880d0ebe))) (q (q (w 0x2d9628c8301126a 0x2d925b3c4910961 0x160457782430526 0x12f427583ef07d6) (w 0x1b0436986b50d6e 0x11245b1870f0cf6 0x162435083bf0a7a 0x16e42e78055043e)) (q (w 0x2bbe230859687d7 0x87c35083eb16bd 0x16421f5c5cf00aa 0x9dc3304b5f965e) (w 0x29442c84b658cd2 0x2dae0ee86f516d3 0x19ec5b6c4bd0e19 0x1ad25b7c6b7148e)))) (q (q (q (w 0x1c3c25e8b718cf6 0x2d943154b738e2a 0x1b541324b758cc2 0x2de65a282f896ef) (w 0x2dee08982bf096e 0x50c3bec75d0ef9 0x28ca5bfc86f16fb 0x7c41cc83970692)) (q (w 0x2e0e23285949703 0x23125c2c3b10945 0x29dc4354b8781ba 0x1b7c33784a69713) (w 0x1d5c3ad886b1012 0xe4a5c5c7b50f6e 0x1d240004b8d83e2 0x8b44d84b8f8e96))) (q (q (w 0x1d5c40384a69723 0x1b7c16c886b0cea 0xec44d84b939716 0x12444c983cf1302) (w 0x1d6c40484ad094e 0xafc5c882db0f6e 0x1fbc1f34b9181c6 0x14645c847ef895a)) (q (w 0x2d525c8c5b907d6 0x26125aac055043e 0x21ac36d8615166a 0x201c3af8757101a) (w 0x1b0c28c84a71006 0x2e5e30a8984972b 0xb6c5ccc22d1309 0x1b6c43587570f6a))))) (q (q (q (q (w 0x14645ca8491172e 0x28fc59a4b958d86 0x26325cdc491094e 0x1b6c3098b55172a) (w 0xb6c3da875710d6 0x173c1e782bf1732 0x146436183bf1736 0x1b6c0e98b7e8f6b)) (q (w 0xa4c3318613072a 0x2d5c1ca4b558536 0x2e5633a84a696ff 0x2e763d9880505b6) (w 0x94c0e982a916fd 0x2dfe11c821f0286 0x2e7e14d82930729 0x232c44582050486))) (q (q (w 0x1e7c5bf805f00c6 0x87c5ce87550eea 0x2e4c197832500aa 0x2e443da85190d86) (w 0x26aa3cfc5b901c6 0x1d5c414859708c2 0x18c5aa81430eee 0x90c5cf81d30a32)) (q (w 0x1ed43cf822d12e6 0x15410f8b93064a 0x16e407185190b9e 0x18aa3cfcb910d86) (w 0x1ed63318669084a 0x2d562fc83011271 0x2d525bfc16f0395 0x17e449c4b558f3e)))) (q (q (q (w 0x2d5435b869b1723 0x1b6a5aac79f0d42 0x21945d0c4a30b7a 0x2cd4406875f1006) (w 0xf3c36189350922 0x1a6c54c89451272 0x2e8e28c83bf0d56 0x2e7c5d2c3250dbd)) (q (w 0x1d7c0f888650486 0x37440688e3118a 0x151c5cd8b3516d6 0x24cc1e789350922) (w 0x146402a821f077e 0x18544bd4b6b8d86 0xc045b54ba792e6 0x1e7c5aa8ba30d6e))) (q (q (w 0x2dae35085b907d6 0x2dac5d4c3011289 0x1e7c5aa8ba30d6e 0x5021f5c6a107d6) (w 0xec449c479f80be 0x1ebc4224b559266 0x2e8e20e86da96d7 0x1e8a18ec31d0d2d)) (q (w 0x1d743e147a38eba 0x185439d893e9757 0x5bc0cf4bad9272 0x2ec60718a8a975f) (w 0x19da3aec75d0f71 0x1fba3dcc3a10746 0x26ac4b9802308c2 0x1ee4000801b0462)))))) (q (q (q (q (q (w 0x9643d4874b0e92 0x43c0828603042a 0xbe436d8bb106c2 0x212443587b705ea) (w 0x1d7c3ab875b0f76 0xafc40188071012 0x1b0c5c98329065a 0x25ca3a4c51901c6)) (q (w 0x90a3a5c3b70766 0x20260f887b99612 0x24fa424cb2504b1 0x2ece39d8b258be2) (w 0x24ca5dac9331272 0x1cec3a44bb39766 0x38c28c8239095a 0x2bc45d847499766))) (q (q (w 0x25ec30a822d0db6 0x14643a483b10e76 0xefc1f586c31766 0x17f44d547498b72) (w 0xf3c3a489730e76 0x184c36d474987d6 0x2ede0718b9c9767 0x26c25c5cb8b05b1)) (q (w 0x2ee64c089d30be2 0x9625ddc73b0e4a 0x2e2425347a98f52 0x19bc36d4bbd8db6) (w 0x200c4328bbf894e 0x19c433a8bbc9783 0x2f161e78bba9787 0x2f1e2fe85f91355)))) (q (q (q (w 0x2f262fe83b11355 0x21ac36d8bc7174d 0x201e28c88070eae 0x25ea3fbc7f70805) (w 0x2f245e5c9730be6 0x14643618807095a 0x2f2619b8264900f 0xf3c5e2873b100d)) (q (w 0x17c4465480787d6 0x23d25e6c8d111ae 0x2d344744bcf969a 0x11843a988ee97a3) (w 0x13145e78bd10be2 0x90c130829d0536 0xd1417482bd0592 0xc0435d84bd179a))) (q (q (w 0x1b6402a8239043e 0x131634d86f70a32 0x2f3e1a7833d04c9 0x1a843a4873b0989) (w 0x32c1f583cf0b9a 0x13162dc880701ba 0x128c3a4c66f0dbd 0x201e3aa880510ce)) (q (w 0x26c25e8c73b13a5 0x2f564c08bd38bf2 0x13161f584c51789 0x2f1638c872113a1) (w 0x2f144ec872d13a5 0x1b345b686b4978b 0x2db64c0897f0d32 0x2f5e10f8b530cd1))))) (q (q (q (q (w 0x1a845b68b5d17a5 0xf3c2e78055043e 0x21a43ba4a45948a 0x3744654b5d8f66) (w 0x9e613c82e896db 0x27da5e9c0e305b5 0x1fc25ecc10b06c6 0x38c5c347f1908e)) (q (w 0x2f6e06282ce970f 0x12b25eec07f0345 0x23a25efc755100a 0x2f860e981dd039e) (w 0x146c0a189dd0b2d 0x222c465805f08ca 0x23a40e781f903e2 0xa7414d8be117b2))) (q (q (w 0xc04499824301c6 0x1ad435b84bd0982 0x1a6402a821f0e62 0x2f9608582fa97c7) (w 0xf3c35085fd17c5 0x2f8e2dc84c5148a 0x2f6c5ec81d111d1 0x1b3c34b83011266)) (q (w 0x2f8433186210822 0x97c14e829b0526 0x1cb435b821f0486 0x130425d89790d32) (w 0x25ec39686b5097a 0x173c02a86a1074e 0x1a641ea83cf0b9a 0x1a8439886b697c3)))) (q (q (q (w 0x8ac5024be78d32 0xc9c082810f044e 0x235c17c8bd305b2 0x1d540f887bb0f66) (w 0x1dcc3ba81cf0ebe 0x257c5ec814311ea 0xafc071891f137e 0x7740e788f48f67)) (q (w 0xc0449f87b303a6 0x2f6447747b380c6 0x18c3f783b116aa 0xd545cf8b8703a6) (w 0x142c0e8850d0dd2 0xefc1d3830117b6 0xa6c14e826104be 0x1b3c02a821f0486))) (q (q (w 0x188420886cf0d2e 0x1ecc5eb866308ae 0xe9c25e84c10d66 0xf3c2e782390d42) (w 0xa74130869907aa 0x87c12182930536 0x2f8c5f08be700aa 0x17342dc84c5148a)) (q (w 0xd564fa814083a3 0x74425ec7310d69 0x12f20e8c6990d42 0x1a8434c81d10976) (w 0x12ee533877483a3 0x13063a287430001 0x90c12d82930f69 0x27242e78055043e)))))))) (q (q (q (q (q (q (q (w 0x2f923a1c9d10e76 0x17f44bf474586c6 0x1d0e3a183cf0f67 0x2a3c522c22d135d) (w 0x13140e8874297af 0x1d5440284a683a3 0x1d0e28d84a6898b 0x78c46d83450f71)) (q (w 0x236a402c21f03a6 0x3741748be1868a 0xc04402813d0196 0x1dcc3e082f9057a) (w 0x203440a875f0eb6 0x8e41df8113096a 0x26442dc849100aa 0x27c43d8480583a2))) (q (q (w 0x44c5d884b517c7 0x211c3d04be78922 0x2f9e1df8be68f43 0x44c5038a0b0969) (w 0x29145f34be98922 0x20144a181d11322 0x78c2c848058b72 0x2f9e5bc84b4948b)) (q (w 0x2a3c5f5c113057e 0xefc4c88491100a 0x20160e885b90472 0x23aa5f6c75d17a5) (w 0x264c4668b4d1012 0x2e2c392832515f6 0x87c49a80e3057e 0x1a6c28c80550472)))) (q (q (q (w 0x12445f548098d62 0x19c45d686da97df 0x1d6c43287c105f2 0x12d440688150ebe) (w 0x20242488bef0226 0x146411c83bf0d36 0x2dde3088b769013 0x2eb625384bb0279)) (q (w 0xba25f8c4bb094d 0x32c15e8671174a 0x21943e084a705f2 0x20543af875b1006) (w 0xc0408984b5101a 0x202411c8725128a 0x2fce1df85190922 0x18e41998a7f107d))) (q (q (w 0x180c14884390ca6 0x277c37d82710616 0x21dc2c686df0db6 0x1d7c3ab882510ca) (w 0x2cd406e880d1022 0x2fcc36185471736 0x124428c85c5077e 0x1d5e11c83bf17de)) (q (w 0x4043aa87bd05f1 0xa6c5cc8b11176e 0x8e410f8243053a 0x23ac0f882bf00aa) (w 0x2bec46682bf169a 0x1c944c986c31726 0x146411c858901c6 0x16e40e883eb0eae))))) (q (q (q (q (w 0x50c02f888c907f 0x40458881d303f2 0x23ac3aa82f90eea 0x1d7c5a688670f76) (w 0x2e5c5e08bc30db6 0x1cec4c9898d0d86 0x90c14e829b0e4a 0x15411c821f0b12)) (q (w 0x20141f587570a32 0x23aa53fc5b903a2 0x2c244c981f1169a 0x8e417482bd0e4a) (w 0x43c0a04afb868a 0x2cac1808afa972f 0x29fc06580dd119a 0x20243ab883f126a))) (q (q (w 0xfac0e885b900aa 0x1d5e39883eb900a 0x20160718b991739 0x2cd23bbc85b0eed) (w 0x1c3a404c54716d2 0x87c5a9483f8d9a 0x2bee2488b3494ff 0xbec1ab883f1751)) (q (w 0x12d440a875b0f82 0x1d6e248811317d6 0x87c3ad8b5b1325 0x1d6e34c86b70472) (w 0x2d4e1a681f1173d 0x2d4c5c387431189 0x200c507836311c6 0x151c5bd880d0ebe)))) (q (q (q (w 0x8e4248811315f6 0x73c0fc888c8e87 0x1644080805f0a7a 0x1dd4413813d0286) (w 0x20145ec875511d6 0x2016071851b03c6 0x2e7c47581d317b1 0x2014466834d16a6)) (q (w 0xa7414d8743126a 0x1adc10f83010486 0xfac3ab875b0d32 0x15435083bf03a2) (w 0xb6a0e8c5b90b9e 0xafc17c43eb96ba 0x1d0e230898c8b73 0x1b6a3abc34505d1))) (q (q (w 0xbe23aac75510ce 0x42c3adc75f0f76 0x1eee04080ae8ebf 0x201616c86710dbd) (w 0x1d0e1ea874315d5 0x112438285030afd 0x1c165be882e8a07 0x2bae43687b71009)) (q (w 0x27425adc30503a1 0x139c39887b30e76 0x7443508b5b0d76 0x1ada5ceca8f16fb) (w 0x1a845ce8ba9860a 0x12825ceca8f03a2 0x146c5cd4bb7818e 0x2fbe28d88da9787)))))) (q (q (q (q (q (w 0x2f0a5f9c06b0155 0x137c57e4bc381ce 0x2fde396866897eb 0x2ea2514c3631451) (w 0x2fe60e886a10e62 0x23e25fdc4e715f9 0x11245f381cf0232 0xf6414e829b0922)) (q (w 0x53c0a482431322 0x1adc35a84df09ce 0x8e45fc82bf16fa 0xe9c1df86a1043e) (w 0x5265ce81d100aa 0x40408c8b1111f1 0xa7414d870f17ce 0xefc10f82390486))) (q (q (w 0x1a844c882bf00aa 0x2e7433d85890b9e 0x52434c89910922 0x2d1c10088da829f) (w 0x2bec40688731006 0x2d644ec4b7d8922 0x87c4c8814f16fa 0x173c02a83bf0d42)) (q (w 0x1a6433d8b9d03a2 0xc14523414f8292 0x7440a784df16b3 0x2fe62fc89ae829f) (w 0xf3c34c8bfd92fe 0x40417c4bff8292 0x2d1c46d8b0b02aa 0x21cc41688030f82)))) (q (q (q (w 0x2bec5be880d102a 0x2644248872513b2 0x53c35886af17fe 0x2e740a48699057e) (w 0xe9c1df821f0472 0x5520a4c1d100aa 0x2e2a0a7cb0b03da 0x237246dc32f01ce)) (q (w 0x5525bec8fb029e 0x2e6c40480cb03a6 0x40408c88db16fa 0xefc10f823917ce) (w 0x146415f8055074e 0x2df635786b10922 0x1bc5cec5f912dd 0x7b40a7815b144a))) (q (q (w 0x2d3446688eb1616 0x2df44c9898511b6 0xe9c10f82390a32 0x1ac40a481d100aa) (w 0x90a0f6c2bf0d5e 0x1bfc1ab81c7053a 0x219c060886910ea 0xa45828bbb002a)) (q (w 0x28d45e68155065e 0x1abc0a7873b03ea 0x87c1d380550d62 0x53c3618bba829f) (w 0x19fc09284cd0a7a 0x17c44e9414f8d5e 0xa764d889810e76 0x1abe15f82391699))))) (q (q (q (q (w 0x23a439d85f111e9 0x53c14e86af11de 0x74435081ed079e 0x7645af414f8292) (w 0x185436d41ed865e 0x1b5c5db8696853b 0x2c440e4831b17b6 0x11340fa81c9874e)) (q (w 0x139c4c583d9081e 0x1541d3821f09be 0x2bf416886d90b12 0x1abc5fa88ea8d5f) (w 0x1734350853d0a8e 0x1ac60a4814f03a2 0x1abc2248bfb07b1 0x1541d38bf511d6))) (q (q (w 0x18e410d8b6a8d5f 0xb4c21c82910cee 0x180c13886530652 0x1b7c2c686fb13be) (w 0x209443b884f0db6 0x21cc42d882d10ca 0x2e6c4068811102a 0x1464361849115f6)) (q (w 0x204627383d88daf 0x171435886d70d5d 0x7442e683bf0d42 0x2c9a357c149029e) (w 0xc7c34b42cf859e 0xc6418e46b18642 0x128416786b1039a 0x151c36b42cf823e)))) (q (q (q (w 0xc6416788ea8633 0x51c1ec840f089a 0xc1435d84df09ce 0xefc35085c5043e) (w 0x7442e68055074e 0x53c16881490db2 0x2bb434b41478d5e 0x15fc2c28501023e)) (q (w 0x87c26384490a06 0x139c35d431d80aa 0x51c13082428a07 0x1a8410f86af063a) (w 0x7442c485cd00aa 0x7420a3c14f05a2 0x1d4a18ec6a117f6 0x46428c873b0e86))) (q (q (w 0x21ec3ed87c305fa 0xf6415f89e106c6 0x1541d38239063a 0x51c2a7814f0292) (w 0x53c0e886a117ea 0xe9c16781c8828f 0x289c528858c8393 0x7d40e442cf8a92)) (q (w 0x274c23082cf11f6 0x16241df821f0e76 0x14644e682d10db2 0x103c224844d1326) (w 0x137c273898107b2 0x53c0a38b5b0d76 0x173402a83a70d42 0x207a0a3c14903a2))))))) (q (q (q (q (q (q (w 0x15740a7c4031492 0xb3e03f8bf28393 0xc7617e8b450969 0x1aea0a3c725028d) (w 0x2ed42c2c3030d36 0x74435083cf09be 0x151c59f46af828e 0x1cec4a2893f0d86)) (q (w 0x24d428c84910e4a 0x1abc0a38149077e 0x26045d38b40828f 0x2194412858d08c2) (w 0x2d9a36bc6510a32 0x1b5e36b8873101a 0x60c1a28b091655 0x73c08f84a10d62))) (q (q (w 0x12860fa8b63039a 0x1b5c2a3854911f6 0x1124207869b077e 0x161427383d9089a) (w 0x1ee2358c055074e 0x21cc43286df064a 0x2cd4404880d03a6 0x12443588bd10d86)) (q (w 0x146402a821f077e 0x1d4c25088ea8d63 0x128634d83a700aa 0x128236bc3431791) (w 0x1ac44c9873b0e86 0x11242078b5b0b9a 0x161427383d9089a 0xe9c0e886a1028e)))) (q (q (q (w 0x52428c80550d5e 0x17c44c241478e4a 0x173655f84a1931a 0x2a1c357c5fd127d) (w 0x1aac2e285cd0632 0x139c5dc84df077e 0x112440886b48b9b 0x2dcc38787150cf6)) (q (w 0x1a6c2e646b1874e 0x110c33483050d6e 0x1a8426f84e707b2 0xa6c3588b59074e) (w 0x51c5b0829300aa 0x52435085cf03a2 0x5262728b58828f 0x2d5c35841d19346))) (q (q (w 0x74602a821f03a2 0x260c5bd8301126d 0x1ad41ec84e1115a 0x1c5433d853d0892) (w 0x90c14d8b730e1e 0xe9c1df821f0472 0x299416c45cd80aa 0x173c35085cc8d63)) (q (w 0x2dec49b45cd828e 0xf7c2708a391306 0x1c3429e844907b2 0x1af45b7867b0d36) (w 0x1aac11c85cd0d6e 0x1541d383bf0d42 0x25122e6c1470b9e 0x1ad434d849117d6))))) (q (q (q (q (w 0x1a841e784e11326 0x22f44d18bd5077e 0x51c0e885cd0472 0x169a0e8c6a10b9e) (w 0x1cf44d145cd8ad2 0x236a2e7c1d1028e 0x15ec26646bd8a46 0xa1630982848e87)) (q (w 0x7460e887250b9d 0x173e1b181190639 0x1d4e33484250cc5 0x1ee61ea83cd09d5) (w 0xe5c1c982ad0dad 0x20462918a168f87 0xacc4f3481581ba 0x2a4a433c3930732))) (q (q (w 0x9cc17348db89ae 0x289613b86ed0d1e 0x129a524c0950161 0x58c5484a938a46) (w 0x1ce435b416382c2 0x9d415d4aed8d42 0x2bf61cb83930532 0x1a6c582c73d11b5)) (q (w 0x2c2e2b284c89613 0x2c4624d855f0991 0xb92593c49d099d 0x222a59fc39904e6) (w 0x129a5abc06300be 0x203429188731006 0x231424889e3170e 0xce41a48264901b)))) (q (q (q (w 0x2d6e2b787108673 0xb9a3efc8630fbd 0x2d8612e82c9046e 0x2a425b1c2090731) (w 0x56231ac6350c6e 0xac1754637808e 0x27825b5c0f702b6 0xabc1cb4b6f8aaa)) (q (w 0x14ac23a85ae96e7 0x12ac5c486e096f7 0x20d642d883496fb 0xe4c1cc82b51465) (w 0x12445aa84a8974f 0x15a42d64b5587be 0x11bc2b285ac976b 0x2eee29685ae976f))) (q (q (w 0x2f262af85270b51 0x58a586c06f1619 0x2344244bcd811a 0x6cc0b0815f0116) (w 0x1c0a045c1d70362 0x185436e41618ce2 0x2f4655c84aa9093 0x2fae0ac802902a9)) (q (w 0x28cc5f9c293072d 0x28ca5fac3430dae 0x2fee1c983990566 0x28cc1568095054d) (w 0x2fec1a186d717ea 0x1bbc34782e897eb 0x128c254850d0196 0x8e41df85d697ff)))))) (q (q (q (q (q (w 0x1b7c57a88589803 0x2bd64f8885490b3 0x278a601c16f0645 0xac1724b1b9636) (w 0x17ac4ba4c058052 0x2bc03a4c078bfe 0x302e1d889ac9813 0x90e14d80510485)) (q (w 0x2ac2570c73715c1 0x2c6c5b74ab1852a 0x2362606c1190aaa 0x303e06580f51526) (w 0x2ac2608c0490bad 0xe6417482ef0592 0x29261c28a4885df 0x278a609c5f31359))) (q (q (w 0x155460aca17147e 0x3066345870e982f 0x306e33e869305d5 0x288a60ec2990e1d) (w 0x1d440004c1f86c6 0x64c03d81628ea3 0x174a610c1d70322 0xa8c3334c238d4a)) (q (w 0x132a612c2af072e 0xcc46104c278ace 0x6c4047808d02c6 0x75c3c3878d0366) (w 0xc941ab8392811b 0x17ec2fb89aa82c7 0x30a608c88f49843 0xbaa615c0930161)))) (q (q (q (w 0x159c50c427984f2 0x140018132985b 0x30c601781a2985f 0x1c3a619c59d0e19) (w 0x12041fc4c3596ee 0x11c02680a8986f 0x4c4005812e9873 0x7f45198396825f)) (q (w 0x30ee1f084a88263 0x30f61a5833b04c9 0x1e4261fc0e71525 0x2c0c4ef47918fb6) (w 0x31062708a469607 0x2dda61bc3d3186d 0x310e38a87110c86 0xee42018b330fc1))) (q (q (w 0x17fc2fd897a9667 0xd0c15a8398988b 0x9941b88710988f 0x182c3764c4996ee) (w 0xe4c17482ef0d1e 0x1a0c38a42ef868e 0xec44d747138e26 0xb2c099471592fe)) (q (w 0xbc13d82369897 0x28622980a084f7 0x9ea121c21f0485 0x87c123427b843a) (w 0x91610f8244848f 0xf72327c60d0c9d 0x183432543dd874e 0xf6e1d383da8c97))))) (q (q (q (q (w 0xf622dac3ab0b69 0xe941de43d9874e 0x134626a84d0877b 0x18a2326c60d0c99) (w 0x182c31546298c16 0x8de10e82368c57 0x2f6a5ebc69917ad 0x8745584bdb863e)) (q (w 0x313639c8c409563 0xee230fc6030c3d 0xe7c1e443b9873a 0x18e630286388793) (w 0x8ca2d9c6070b65 0xbfc5724233842a 0xb3e0ff82ce95cb 0x2b8a512c3511449))) (q (q (w 0x98c5b04ae3874a 0x2fee0fc8bfa96c3 0x18d20f6c51f03d9 0x7e45fa46358c0a) (w 0x203634d880c97eb 0x28125ffc69d17fd 0x1d3c0004a05842a 0x1d1e3a380008e9f)) (q (w 0x92000c74d0001 0x1da405e40258eb2 0x2f63b580bc8e9b 0x9623acc7a504b1) (w 0x1eac12c47698f4e 0xc463e2831084b3 0x100a3b5c7f30805 0x1fe420147a58fea)))) (q (q (q (w 0x100e3fd84028f4f 0x13ea220c7fd0881 0x207427d47ab9032 0x13ee40d84fa8f8b) (w 0x16ca3f9c8310b65 0x212c33b45b39066 0x1fe642686768feb 0x19da3fdc8510ced)) (q (w 0x21cc3a64677909e 0x110643984408e9b 0x1fd23d5c8690f55 0x211c3b247f590d2) (w 0x9642380248ecb 0x1dea3fcc85b0ff1 0x20b43c7477b905a 0x1f1641687c48f1f))) (q (q (w 0x2f23b3c7db0ecd 0x1f6c18840bd8fb6 0x1f3e43087ce8623 0x1daa3acc8610eb1) (w 0x218c3a3476b90c2 0x1da643187688e8f 0x1dba3d2c8630f49 0x214c3cc476f90a6)) (q (w 0x1f6e42987e08f33 0x1fca3f0c8530fd1 0x210c3f547e990a6 0x642180008fd7) (w 0x1e1212cc84304b1 0x208c3cb47859046 0x1f8e41187e28f2f 0x20823f9c8231001))))))))) (q (q (q (q (q (q (q (q (w 0x208c3a747fd9046 0x1e9e41187a68e9f 0x523cec7d90f39 0xea400a440d881a) (w 0xe961d280148753 0x523ecc95d0029 0xe9c00a439b8736 0xeae1d58014874f)) (q (w 0x52203c4070029 0x252400a480192aa 0x206e4b480149033 0x5240ec96d0029) (w 0x253400a482192c2 0x20b64ac80149047 0x52418c8a70029 0x24c400a483392a2))) (q (q (w 0x211e44480149087 0x104200ac8c90029 0x240c20840138026 0x2600484109097) (w 0x212a007c00f0821 0x88c2da4411923a 0x212e1108bda8b6b 0xe6a3ecc91b0fb1)) (q (w 0x88c1d5439b9202 0x16ce10d85b28757 0x20023f4c21b0fd1 0x241c40c48019226) (w 0x206e494881a9033 0x208240ec92d1039 0x242c41148219242 0x20b648b882c9047)))) (q (q (q (w 0x20ca418c8a11061 0x23fc4214833921e 0x211e44188469087 0x289200ac8c30029) (w 0x2034547484d8d3a 0x213e0348c36901b 0x21462ff85f712e5 0xbac13c802b046d)) (q (w 0x3c009896490a7 0xbda42dc9c50012 0x218e43d88619756 0x21a62b0856b001d) (w 0x21ce31482810ddd 0x6c4424818b0db5 0x21ec43a879113f6 0x1b0c2aa836316de))) (q (q (w 0xf145c7418b8c2a 0x220e25984b70932 0x222649f85ef1271 0x229e4d885ef13a5) (w 0x23264c085f51361 0x240e47785f511d1 0x1d32439c8730dd5 0x6ca0afc2c302be)) (q (w 0x6cc04781b1179a 0xafc3588a148587 0x247650789e29237 0x2ca494c36d072d) (w 0xcc17349318506 0x25365b082c91293 0xe4c426829504ca 0x68a426c2ef0732))))) (q (q (q (q (w 0x2556172895184f6 0x256624a84931645 0x2b024aec0dd0959 0x12b24b0c51b01ba) (w 0x25b60a189698976 0x18a2512c51b01ba 0xb9c5b0c42b04fa 0x1a0c34486ed0dde)) (q (w 0x2f3629e84d296df 0x2acc5338ad905b1 0x1bbc13b8aac95b3 0x19c45c54aad8de2) (w 0x1b343884b8b9726 0xd1c34e884c9727 0xcc13e823697b7 0x1bbc34782e705d2))) (q (q (w 0x253417440338de2 0xab4132494d8592 0x4145c74c378566 0x31461ab838e989f) (w 0x100a568c54115a1 0x1bca629c45908ba 0x20c17686290d1e 0x31560d1827b0102)) (q (w 0x1a342674c578d3a 0x36606c814298b3 0x300a2a1c5430b21 0xe5461b86d10592) (w 0x15cc24d8b3698b7 0x4a40644b378d9e 0x3c40b682cb093a 0x271461b889698bb)))) (q (q (q (w 0x7e44484c5f924a 0x10742564c6191de 0x344087875098c7 0x31960a1814101c2) (w 0x319e08280d10279 0x319402e805b0ea1 0x21c42c84c6598ce 0x31a6287854115a2)) (q (w 0x414635c2c705ed 0x304e2fd8c1298db 0x31be28785410b21 0x150a638c6a71725) (w 0x40c09e4c738a1e 0x10ac314410381a2 0x15c442d4c758dda 0x20fc638844f18ef))) (q (q (w 0x19d417b4c798d4e 0x1dcc53389f3094e 0x31ee085813d0eea 0x1c7c2bd836f18e1) (w 0x9ce139823698fb 0x4f263fc10b0281 0x1bba066c105019a 0x2a0463c8c818856)) (q (w 0xf2c4f74c798d9a 0x15e42b9885a9907 0x321e11e82f8990b 0x322603f806d0165) (w 0xe52033c0671855 0x2040544c2b86de 0x117622e85969917 0x17407083b70049)))))) (q (q (q (q (q (w 0x4240a04025845e 0x43c627410980b6 0x313e0318140845f 0x323646583cf11a5) (w 0x6c2647c10b05ed 0x28745064c918f22 0x283641788251756 0x2122649c5190b2d)) (q (w 0x1f1c1994c958d86 0x1f5264cc76b192f 0x326e185836504b2 0x132a64ec6090db5) (w 0x1b1c36f4c9f8af2 0x19c4b2432b8656 0xe742514ca19912 0x1c7c5404ca38742))) (q (q (w 0x329e6328402994b 0x1ffa615c7291855 0x13223ffc4670ed6 0x2c72654c6a9079e) (w 0x180c64e4cab8e36 0x9a613486e2993b 0x30aa656c1f91855 0x3840a14c2b83e2)) (q (w 0xed44ac4caf80ba 0x32c665184a7095a 0x2f82591c0d11645 0x1df442f4be1868e) (w 0x32d631d86689967 0x1bba65bc6231465 0x1a741a382ed0d1e 0x182430286fa9973)))) (q (q (q (w 0x143c28b84029977 0x32fe31d8712997b 0xe92660c3cf0ba1 0x188c11b4cc3806e) (w 0x2e5e02d8b96998b 0x24009800f1001 0x9a61358268998f 0x1762135c24905f1)) (q (w 0x612664c6a70c76 0x6840d1800503e2 0x1b44367827b046e 0x1bc45558cb90c46) (w 0x81462b4ccb8e6a 0x330a62bcccb112a 0x152c37f4cc3843a 0x333e18582f6999b))) (q (q (w 0x334644c82b913a5 0xbe2669c6cb0df9 0x188c5404cd58216 0x9921a8c69d06a2) (w 0xf5422a4cd7929a 0x15e404b84730c7a 0x336600983a688e7 0x279620a841913c9)) (q (w 0x7c462182b50729 0x187a66dc72906de 0x18e266ec7a71076 0x19c4004cdf908a) (w 0x134a670c4851912 0x992671c7170486 0x188c40085d70482 0x3e4078868b0da2))))) (q (q (q (q (w 0x1cd46658aab0de2 0x146c4d78be111a2 0x9064d489130a32 0x338c2b8800f1655) (w 0x1a2c348846b04b6 0x174433487530f6a 0x1ca4664863b149e 0x1c3a665c3cf0d52)) (q (w 0x174415a868b13ce 0x1aa4394863b1996 0x315c4684ccb879e 0x12b41a380cb01ba) (w 0x279422f8415135e 0x165c21b8c650806 0x27ec5388c6f0b22 0x215c42e877d14ce))) (q (q (w 0x332c4d886ad10be 0x269c4d489130482 0xf3c35489531222 0xd443a985328483) (w 0x1c344f384fd056a 0x18ec2e8868b0e1e 0x32dc33545338e52 0x1cd415c8c57872a)) (q (w 0x26bc4488c61068e 0x319420189e508be 0x10dc2a7845711de 0x29c463785910b2e) (w 0x21743be8a6713f6 0x26c4356885f10ae 0x1624120850d0a66 0x26a44898c211826)))) (q (q (q (w 0x1aa44a98911134e 0x17dc2f589a5079e 0xae4670424190a2 0x2344477889118ba) (w 0x74c0f181dd03ce 0x308442885f70482 0x2400788228483 0x2612299c98b0026)) (q (w 0x90612088238bee 0x3174630c1ef1941 0x134c34885d0996f 0x100a665c3cf0c76) (w 0x1a2c38b4ce18c36 0x332466585d10486 0x90e1e786a90c76 0x335a665c4930945))) (q (q (w 0x279c6214cd79652 0x17e44d64ce38e52 0x904673c97d19cb 0xabc4f38c3499d3) (w 0x25f261ac729056a 0x287437f4ceb8bf2 0x315e0fc8c5699db 0x26e21aac35505f5)) (q (w 0x90e1218cef8bc6 0x14f44e7898f13ae 0x1b6c3a88ce099e3 0x209c3be89fb019a) (w 0x1b3c42d40cd905e 0x28cc31180850dda 0x27545168735072a 0x7e415c89c5124a))))))) (q (q (q (q (q (q (w 0x16c441a85c2810b 0x1aa41e785d710d6 0x10644dc84150db6 0x165c2f182510ffe) (w 0x2143618519019a 0x25404b8b2b0dae 0x2cc05888d90126 0xae424281f9196e)) (q (w 0x17402d805f112e 0x270c491892500b2 0x273c4d68963138a 0x186c653408587be) (w 0x209c3be89fb0db6 0x258c4e18923105e 0xedc070896c819b 0x248c082810f171e))) (q (q (w 0x11ac22a45c392c6 0x216c322809d0796 0x188c36886cf04ca 0x249437886ef0c42) (w 0x7e41ca409d938a 0x1cd404e461b8572 0x14644ea8a2d068e 0xd6c17b409d8a1a)) (q (w 0x289425183330cea 0x1b7c36d861d0b7a 0x1dcc53389fb13e6 0x170c3e38c650eea) (w 0x248c3fb876b0806 0x191636189631386 0x225c46c82b9196d 0x19141da845f144a)))) (q (q (q (w 0x1b0c066859708ae 0x2562066c09d05a2 0x16c405387f500f2 0x8f417885d70122) (w 0xaac11482530472 0xd6c37c83610f5a 0x1eb403c80248123 0x8ec11e8b8f058a)) (q (w 0x24417d8c6d05ee 0x315a012c7a10eca 0x1e639a82b9090a 0x1dcc3bc89f30049) (w 0x170c3b18c650eea 0x1fdc3d284030f4e 0x1aa44b189c31246 0x13453f4025879e))) (q (q (w 0x18f433485d908aa 0x236459b885b08d6 0x9420983b5144a 0xd1c39a8079112e) (w 0xf3c04e80cd13aa 0x2142f189b90d52 0x152c2a0854f11ee 0x2714492853d19e2)) (q (w 0x9044e7898f135a 0x273a012cce91826 0x18ec3a940858486 0x246394863b186a) (w 0x15c42bb885b19de 0x24944eb86a7010a 0x273c4c789ad138a 0x2166748c130482))))) (q (q (q (q (w 0xd6c04ec3610f59 0x1b6c37f874f0c3a 0x27ec50e8c67019b 0x20bc41388250efa) (w 0x275436185190b22 0x258c4e189230e6a 0xd401b82ec8453 0x188413283bd0592)) (q (w 0x19ac1fa863f0c46 0x2b2121c3cf0cd2 0x134c09680b30376 0x126c00280030062) (w 0x18f4214885b077a 0xfd411486690cd6 0x178c4dc86a9079e 0x17c44b82b9090a))) (q (q (w 0x4d402c805d00b6 0x9404289cf135a 0x304c120898f19d2 0x2b628c89d48063) (w 0x16420ddc7350b22 0x27d43a242ab8a32 0x32bc11445b18282 0x6ec417877d172e)) (q (w 0x319c65780cc8377 0x1df44fd8a1d172e 0xaac4178827104a 0x270c49186c30a32) (w 0xa7c13240cd92c6 0x1a2c36885d70ba2 0x8a637886ef0c46 0x14c42e8863d10b5)))) (q (q (q (w 0x134c46c86910936 0x5040a1810101ba 0x31ec47b45c38d52 0xc8c06e83571466) (w 0x14a427f82c911b2 0x18f431f885b04ca 0x19a431186210dca 0xd1c4e289250cd6)) (q (w 0x115c2c746458a1a 0x16c608585b08dcb 0x176422a804d1655 0x13fc310865910b6) (w 0x1b4416483230dda 0xabc66b826506f2 0x163c22b8645056a 0x14342e187771052))) (q (q (w 0x275451683470452 0x1aa41e781bb019a 0x249401885e31372 0x273c4c789ad138a) (w 0x946748c130482 0xf3c1fc4031810a 0x28b41a38242809b 0x26e40dd80cd13aa)) (q (w 0x225c15c84850bc6 0x2714492805900be 0x33a40128085135a 0x9044c78c13139e) (w 0x11ac23b885a8487 0x23dc11c85b088ab 0x188432c8c850bb2 0xabc13286d10dda)))))) (q (q (q (q (q (w 0x13f422a8645056a 0x275451683470452 0x1aa41e781bb019a 0x90c67789c5124a) (w 0x33a40128031135a 0x9044c78c13139e 0x2c7c4fc4025810a 0x3282042c7450063)) (q (w 0x317415c8ce7090a 0x79c46c88f7112e 0x940e981e303ba 0x304c120898f139e) (w 0x33618b894c804b 0x6ee53389fb1741 0x99459486230dd9 0x1324029812c8483))) (q (q (w 0x40c6578b8e8487 0x1b0c5af41038212 0x1c3434585d28213 0x174218bc7210c76) (w 0x18ec0a3870d0d16 0x310a18bc721062e 0xd3e1a78bcf06e6 0x170e2a585410f4d)) (q (w 0x19162a585410fed 0x1d8e4c0857b11d1 0x1d964b5857b11c9 0x1f043b5c77b0275) (w 0x1e8638c8a808ef3 0x1b5a3e3c0dd18f5 0x2fec5fa87c30546 0xabc13247ff83f2)))) (q (q (q (w 0x8741734829856a 0x1d7c3b948358442 0x25b628c89ba8ebf 0xbaa1a8c35113cd) (w 0xd1417249f58d1e 0x2e865e38bca9653 0x222a5e5c0250e76 0x241c4bc88e90ffe)) (q (w 0x230c1a28834979f 0x27043ff889497eb 0x1a6c5e5862698af 0x33625e5c0250d46) (w 0x208262ec3cb07a2 0x31964e08013001e 0xfea629cc530b2d 0x132a1ddc4790776))) (q (q (w 0x15e42644c67879e 0xef41fb4ca18796 0xa7c5954ca78842 0x165265bc5d70ba2) (w 0x1b41dd4cd7941a 0xeee53484ac80db 0xfc22dac60f0b69 0xfc266cc3f9005a)) (q (w 0x29a42534ce1877a 0x25241744ce98b22 0x33be151864a9293 0x1e82678cc71163a) (w 0x90c50c4c819902 0x33ce24e83a88487 0x1644438c8710df5 0x33de1de83f299eb))))) (q (q (q (q (w 0x1aea67cc6c30df5 0x136c351869b0602 0x1ad25e5c0251796 0xbb267dc69f0e42) (w 0x261a67ec27b0596 0x1a6c35b86a10bc6 0x941808bcb130a 0x340608588ea99ff)) (q (w 0x96012873b19fd 0x1bb44a48cc505cd 0x1932662c6830d12 0x17cc4c64cff888e) (w 0x965e58985004a 0x20ea5e5c5bd0945 0x1f8e30f83b90fc6 0x20ee25382710042))) (q (q (w 0x340e0588027015d 0x1742682c5710991 0x3842564d078c76 0x7442e94d09876e) (w 0x74634f86f70ba2 0xf62685c44b07b5 0x34360298449098e 0xe52687c0c30309)) (q (w 0x279c13287130532 0x1ae2308c6d50c22 0x14da688c6a309be 0x217229bc53b0812) (w 0x291a29dc59114e2 0x9c0434d138e76 0x16b2043c0af0162 0x345e2b68d1588d2)))) (q (q (q (w 0x2b6a53ac72f14e9 0x4640c54d198e46 0xf7622483dc8317 0x346e03780f702b5) (w 0x1cac4f38343167d 0xbbe34e82ee967f 0x14f42584d1d8e6e 0x3fc00580749a3f)) (q (w 0x34865f5815502b2 0x19b6336867316f9 0x19ce352863b1869 0x11ec007800900e9) (w 0x11c6084b7d890e 0x2b6e3928ada9823 0x30d62c88a510965 0x30f41c886591949))) (q (q (w 0x7b2691c83f0c86 0x21d20f6c54f0d86 0x1c7c41f4d25965a 0x1a6439886b89a4f) (w 0xe4c56786ec9a53 0xea2567cb81069a 0x48c0ac4d2b80d2 0x34be14c82ba9a5b)) (q (w 0x34c662389e70725 0x2dba699c11913c5 0x1140ad4cc5998a 0x19bc61a4d3582aa) (w 0x1f741dc4d3796be 0x27f43714d398982 0xbac13c823693fb 0x34ee36586fe84f3)))))))) (q (q (q (q (q (q (q (w 0x2f3269ec6a10d6d 0x51c2e94bcd891e 0x28fc5c24d3f8ba2 0xd446914d4193b6) (w 0x25761d8895c9a47 0x291a56bcad70b21 0xa6419c4d4389d6 0x7c41b783930e26)) (q (w 0x1a7c5c94d459702 0x352626d86ba9a8f 0x352e0fc8c37071d 0x1c426a6c15d0321) (w 0x12043354d4f8e4a 0x354e24b8c349aa3 0x28ee3618a3b0df9 0x129a6aac4810b59))) (q (q (w 0x12d2278c4f109ea 0x2bd435644f58226 0x2b2e56586ac95eb 0xe641c9831b1561) (w 0x35662fb89529aaf 0x28926adc9f310a9 0x135c4a3894f00c6 0x239426681d509b6)) (q (w 0x127c0bc80c3118e 0x14142838509073a 0x254a0bcc6a309fe 0x136c24fc9470bf2) (w 0x253c51785a89abb 0x4f44f681e3065e 0x12a4405877d0eba 0x357e06d839d0742)))) (q (q (q (w 0x231a6b0c73d0b51 0x4b40da81711abe 0x5e46ae84cd0202 0x14142838305114a) (w 0x24ba0bcc6a309fe 0x5e60bc8d5f8602 0x4f2512c1e31449 0x78c28d896992d2)) (q (w 0x35844a74d6381ba 0x6d40b888c71ac6 0x4041ce8135025a 0x1a8c28284cd0186) (w 0x35826b1c50709fe 0x13fc2828d65841e 0x1e441b181b09acf 0x35a64fc854f10f6))) (q (q (w 0x24ba6b5c725148d 0x231c15f806b15ca 0x77c0ec87f5110e 0x27e43618d6910ea) (w 0x34a44b38d6b12d6 0x4944728d67129e 0x30c1cd8d63114a 0xe846ae84cd0202)) (q (w 0x1414283815d0746 0x328a0bcc1790d46 0x27b449745078a32 0x1bbc1808d63864a) (w 0x259c34c87311a52 0x13fc28484eb0a0e 0x299c40b875d026a 0xe7c1d084f5101e))))) (q (q (q (q (w 0x330a6b3c5891296 0x35b617282e90596 0x78c463817111c9 0x115c1f34d6f83ba) (w 0x74c03185a71ae3 0x13fc282839d189e 0x1fc440b877d0226 0xe7c1d084f51026)) (q (w 0x18c6b885aa9ae7 0xe7c3598c4f03a6 0x1cf42d546b3873a 0xe741cf83e708ae) (w 0xf9c2d186b687cf 0x1a6c6b986b300c6 0x1df408984ff0a0a 0x13d440987f1102e))) (q (q (w 0xf9e4a7839f0742 0x24bc2d1c0e30951 0x203c5338d6707ce 0xe841cf894709ea) (w 0x35821f3c94b073a 0x3582359c4e103a6 0x1fc628284ff09c2 0x204e2aa8a0f0971)) (q (w 0x82446380dd17d1 0x14141cf86b30fe2 0x146c25646b389fe 0x2aac6b147f181ba) (w 0x231c34c87310dde 0x299c28387f112ce 0x13d440b880f0eba 0xe7c1f386b3129e)))) (q (q (q (w 0x13fc284839d0742 0x1a645d443e79296 0x25ac53088e48d67 0x27c425a8b350232) (w 0x1acc4b385071006 0x141428483a1073e 0x5e41f388a51296 0x2cd4392896a8d67)) (q (w 0xe7c283880313e2 0x1cc44b34a618742 0x253c359c6b314c2 0xf9c452894b09ca) (w 0x1acc4a54a6182f2 0x35944a746b382f2 0xf9c4528a610d66 0xf9e0bc84ff0a0a))) (q (q (w 0x1ace1d0839f09e9 0xe741d080dd0951 0xc0407c875694c3 0xe6c1b18a15125e) (w 0x231c0b8817511ca 0x203c5d58a6714c2 0x328a0bac6b3102e 0x1cc454e47578a46)) (q (w 0x313e2728d6494c3 0xd344978bc3118d 0x259c39886ef14c2 0x2cd44078a670a0e) (w 0x5d44528c4f129e 0x19e4344869f12d6 0xe7c0bc894b07ce 0x13fc28285090742)))))) (q (q (q (q (q (w 0x5e655c82d882eb 0x73a1f3c6430e25 0x30d2627c713054a 0x358e08c854903b2) (w 0x359652b88550d59 0x359e24084d50b49 0x258a6b8c4f51295 0x5d60ba8d739ab2)) (q (w 0x35d6352863b0e19 0x5fa648cc91102d 0x33026bbc20303ee 0xe7c4094cc18d52) (w 0x12e2409c1190742 0x32461d0839f1922 0x35e600980090735 0x8b44a94d7b88de))) (q (q (w 0x35fe56584a29afb 0x1bc26c0c6a9099d 0x7d40aa4d83869a 0x29ce3548a729b0b) (w 0xb926bdc47b1af5 0x15f43894d579aae 0x33646704d878c82 0x120426a862119c3)) (q (w 0x218440b4d899aa2 0x4642a48c9090c3 0x200c4f88afa9923 0xe7c26f84a31296) (w 0x295a6c5c39d0742 0x36361d183a10d82 0xc0407c81991aad 0x1a64347884b153a)))) (q (q (q (w 0x2522425c34d0e62 0x1a0c35b4d8f8602 0xe4c18d8185159e 0x1a644ad89010332) (w 0x2ab26c8c34d0e62 0x7c45c08393052a 0x364437786d1030a 0x1cc434c895b1202)) (q (w 0x200c2544d91869a 0xe741d080e31b1a 0x35f45e94d8d857e 0x38c254880b0eba) (w 0xafc6c88305114a 0xd344258d8f125e 0x5d41ce83a112b6 0x35644b1839b0d32))) (q (q (w 0x364623885ac9097 0x202c3ae8d7d05b5 0xe741d080e70956 0x35f615f850d118e) (w 0x24ba6c9ca0b0279 0xc846c786ef1afa 0x212c0c1831f062a 0x1a640ba839b0e62)) (q (w 0x133a18fcd5912c6 0x1124267484b8796 0xe744b44d7d899a 0x25a606e810b03aa) (w 0x2294182820f0725 0x2394463853512d2 0x1cc418d817702e6 0x5520b9c42b0a1a))))) (q (q (q (q (w 0x25a618284e5041e 0xe4c1cc82951599 0x602566c95b1202 0xc14566820103ea) (w 0x6040fe85349b2b 0x2b362158acd0332 0x36c3598bdf101d 0x2fa25efc50d073a)) (q (w 0x23944a781dd01c6 0x2f7c463816d0a5e 0x35746be4bdf873e 0x24bc5ef894b0d46) (w 0x36544528acd0602 0x1bb4215801302e6 0x1a644ad87310dde 0xba20b9c0c3018e))) (q (q (w 0x290c0c84acd8606 0x1ec416c4bdf85b2 0x364c25c4be994ae 0x24bc08981e301b6) (w 0xe7c1828301114a 0x2f0c4974d938742 0xe7c2a38d9305d2 0xc041744d938d32)) (q (w 0x36366c688a49b2b 0x25ac6c9894f12d2 0x1a646ca892f0d9a 0x29ee26b8a7a92d3) (w 0x1a0c69483051b19 0x364c26f8d8c9b27 0x30c46389691296 0x3040628d95125e)))) (q (q (q (w 0xafc64749698d32 0x364e1828d109b1b 0x22946c687f50f79 0x1a641d183a11b26) (w 0x203a6cbc2bf0e62 0x4642aa84b90fea 0x23941b18d971296 0x24bc15f896902da)) (q (w 0x1b04366896b1b2a 0xe8c1d0839f02e6 0x31606280c10d32 0x5442738c3700e9) (w 0x28cc0fa8155072e 0xd341a583050302 0xc544ad89010e62 0x25a638c8d4682e7))) (q (q (w 0xb626a3c6a10d69 0xe741d080e717a2 0x304002817297a3 0x203a0b9c0c50186) (w 0x36c1ce86b315b2 0x253c28d8bd095b3 0x2b644a586a314f6 0x231c0c0892f057e)) (q (w 0x5cc452834d068e 0x30c0628325062a 0x258c0ba831f018e 0x36c5ef40c59ab2) (w 0x255a0b9c2bf065e 0x2b664a3831f8bda 0x286426984db07aa 0xc7a5efc6a30aee))))))) (q (q (q (q (q (q (w 0x23942bc84d307aa 0x141c4018a1d13f2 0xc7e5ef896b0d46 0xc7c4a384db1095) (w 0x77c443431f8d46 0x11442228d69059e 0x23940bf812d12d6 0xf2c6508c830992)) (q (w 0x259c0ba815d09b6 0x35644b186a3018a 0xb3e061839b0202 0x25ac0e089f911c9) (w 0x363a0e0c9ef0992 0xafc192892f0d36 0x1b0c52b86df057a 0x255a228c3a30742))) (q (q (w 0x1904323895f0bce 0x11444b587250e26 0x137c25f812d037e 0x200c061839b0a32) (w 0x251c2838ac710da 0x35644b1831f059e 0x12fe0628967129e 0x90c39281bf0e25)) (q (w 0x1c5a121c0c30d46 0x286c0c283210636 0x258c35181750486 0x25aa121c0c31ab2) (w 0x3434225824308a2 0x287443684bf0382 0xb3c2838803158e 0x146418f80c30736)))) (q (q (q (w 0x1a8c0628967129e 0x363a0e0cd5912c6 0x1b7c4978243864a 0x2b1c52b886d057e) (w 0xb3e36185071006 0x61218fc31b1a9d 0x1c94388831b06de 0x127434686a30aee)) (q (w 0x1144167896a88a3 0x19fc34a849d0752 0xe8c1d089010382 0x14646ac896302ea) (w 0x252c0628967129e 0x90e34d82428383 0x90c1cd80c11b29 0xafc192892f0d36))) (q (q (w 0x1b0c52b86df057a 0x200c4b383a30742 0x257a060cac710da 0xc8418f424395de) (w 0x1b218fc183059f 0x11944a3888709b6 0x136c633406d88c2 0x17c42ee894712ae)) (q (w 0x178c4a9445192a6 0xc5c425c957097f 0x1a8c228895f1437 0x30dc1ca4451929e) (w 0x79c44387250692 0x286c4af806d0b2e 0x1b6351895b1202 0x353c3608ba50c21))))) (q (q (q (q (w 0x1a8c4b389010e4a 0xc7a036c18300da 0x2294004806d02de 0x4940da81bf0736) (w 0x3044b584510186 0x252c351851912b6 0x2b1c4368a67104e 0x1b64b3894f0a0e)) (q (w 0x90a167c6a3059d 0x251c1ed81dd062e 0x134c26f84db114a 0x61468780c71432) (w 0x23944fc896b059e 0x252c351851900da 0x299c4138803143a 0x1b64b3894f0a0e))) (q (q (w 0x31e182820102a9 0x137c121c72516b1 0x22940ee8590859f 0x14644728583059e) (w 0x253c2838a67104e 0x1d92167c53d12ce 0x1b416781a50182 0x259c4a785190a0e)) (q (w 0xf3c210406d9296 0xb3e34d8acc8183 0x258c0ba81c100d9 0x251a036c0c51ab2) (w 0x1a7c50d41c18bfa 0xe6e2f98952863f 0x14f418f845192be 0x27c457d896b16ce)))) (q (q (q (w 0xe7c4b385071006 0x1d962fe895e8c23 0x253c6ac861112c5 0x35ea036c06d018a) (w 0xc6c388461192b6 0x1cf45234a1b8642 0x2e962728305159b 0x2f7e0368d5912c6)) (q (w 0x357a633c2bf0fe9 0x66428688c702e6 0x5742d685a503a6 0x44c25c41738e72) (w 0x343626b8d708333 0x343e52384e10381 0x34361d0839f1a19 0x6661d0839f0331))) (q (q (w 0x23946b4c3631b19 0x2eac0cc894b0ad2 0xafc33b87fb1686 0x14f436183a30742) (w 0x31345768ad89ae3 0x35c4497869b0602 0x16aa56cc39b12be 0x231c2868d7b8412)) (q (w 0x257c30887571946 0x19da687c73d1a1e 0x1b0c1d183a1057e 0x299c1808d0e9b1f) (w 0x2d0c6c7892f101e 0x5ce30881729a1f 0x365e5a18d8f1abd 0x1142687cad91a1d)))))) (q (q (w 0x343439e8a4702e6 0x258c0ba8ad91a1e 0x1b406289671ab2 0x4b2062cbdf114a) (w 0x159c0618711037e 0x294c3594173985a 0x19fc07181731296 0xe741d086b50cf6)) (q (w 0x1c8c34f8bdf114a 0x258c03680c512d6 0x38c52941739ab2 0xe8426b894b0d66) (w 0x24bc0b98175873a 0x258c0368bdf114a 0x1739ab2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(18,99512312578073),(24,1400689311489990687),(25,77380587606836832189743285),(38,8523368657784785150088),(51,62871559003799854343397511),(54,123155705282627),(60,626470506293015753892870480017),(66,4686035998004511760409),(67,515044718053547161499015979150),(69,3189150858733221330172583010611119795462086660),(70,314292731255246468189317730161955249549109068986220561),(72,77078097884013043547480226),(78,122106193731488467881656354),(80,131401304367238),(86,1135043453593067613),(94,130869245464505973024653331),(96,8523368657784583823496),(98,85221144780867),(99,9187451412548800397460),(102,1130537659439448245),(108,10330320812410021150725),(129,119996218070689492190355481),(132,38388006895683750760775712),(151,117658348617879),(152,633896030576425748824373608607),(163,1121523314164293729),(164,140754200305817),(167,12950091770787864870978),(175,1022563257384520706310814203923),(176,14093884489946221756467),(177,1153022670414536765),(185,98966449471555),(186,9187491977925023408153),(188,1535760461839351828),(197,314474553079768619037713752093),(202,837758051981418645),(204,1540282755446235161),(221,15385147574504175403090),(224,13422698563),(228,2555846082063747991168796903096350),(232,1148554810150936802),(246,4686035998005518393373),(276,348491185552484634634873119233963940348066),(279,14647012050794166018052),(281,10773348927599370608644),(283,11544076420),(288,42540427933790804815610302520303665314),(289,140204444418201),(290,15436464295),(291,15436406918),(300,14794766160564486242338),(308,1711436584051941421),(309,1396143374758756361),(313,11879620740),(316,9002839869819446263940),(317,1351821),(322,6936768500367971418221),(334,14020088513050473963612),(341,1585335794821480480),(353,26125523834744210752942738446213621525698821931025),(359,9187325324955051303060),(370,846777897163456660),(375,77380587336599412325744788),(391,1270082716897075218),(392,130870721258093759498174490),(395,77078208586999332232478817),(396,38388006918203397829607477),(398,26297162157932335048474646),(399,9408961006405136687171),(405,1711436584052023325),(412,1053946228331790493),(416,9335106447525364908189),(423,348491517859476151107542537548082288255133),(424,633902378470253130821148254370),(426,2287567419519688425480),(461,925763),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(476,11953940561512800755716),(477,194069976875028),(478,13691822212),(484,12027736546106405347334),(492,963883583378350214),(493,1035941177416278150),(494,1035950524204638342),(499,9445881516150320775343),(501,1265540635704983572),(513,15053020595190753755202),(515,923326993851793540),(518,932334193106534532),(520,119860593524899),(528,972890232944377992),(544,124825649582289029129879566),(552,1966147),(554,9150670547930928717944),(558,12987016787981905797152),(569,8892371093253319286929),(591,1638467),(592,131955757334601),(594,1531274456679874580),(605,2793753),(606,1139547611433173208),(607,843843),(608,14351864145614343290884),(610,229254349078548),(613,999917878962077846),(616,1013428127551529110),(632,186923352809492),(633,12986944727088527310875),(634,1540278906820018201),(636,1878030185027371028),(637,126941712488478997090025498),(641,9187586568369598824601),(643,186925366124611),(665,981902380337037398),(667,138553499295900),(669,1697910392141611040),(673,12986944727639021322271),(706,1121531561642467481),(721,1531268957846544409),(728,4685644149102332813320),(729,1837524729771876418),(730,1884387),(732,170427859386390),(737,122408425186410819356295234),(742,68010194893611054251901087),(743,38386604875566957466009631),(776,8892344073304956518467),(781,9445818437715709124753),(783,13429734148748914294828),(787,1153058410315284661),(788,131957301805228),(789,138554371571884),(794,2576140873485644109582156943425570),(795,65288783413198209519108231),(796,13503521126143398363182),(802,119688342092277903713206338),(805,1080995317645164718),(806,1144046262788145326),(807,1144045712428351662),(822,37782916805584028181168148),(825,9408924973760431661218),(827,1927607717301207090),(855,131953475526708),(856,1400652473018236948),(857,188022327369753),(862,68723033915421),(875,1053946228801650850),(882,12987449133546267705376),(888,1153060608667254972),(890,12618009843414641926169),(898,1589788262325714952),(905,1153061708313116862),(906,138551887888453),(929,77078097771412606093090966),(930,1396185706023608345),(931,14499438098204019703812),(932,1711436584052219964),(933,13422338053),(934,124824616366432827151122451),(935,14942159955973048942596),(936,15089733908562725355524),(937,1153054011731583152),(938,1878069772278399068),(939,186925365878813),(940,14352044302795457003554),(941,227052506890262),(942,3547445),(943,1265538985632194585),(945,8228216240753963761694),(946,16106725443),(947,3547409),(948,14499618255385133416482),(949,15827450544176243048456),(951,3252501),(955,3449113),(956,11474018942780788867080),(957,3514649),(958,3547417),(959,3219739),(962,3318043),(964,3514653),(967,3514655),(968,3547423),(971,3318049),(972,3252517),(974,3350821),(975,1261025489527685137),(976,9408979025203170214076),(977,3547433),(978,14499618272979467206722),(979,14942340130748496445506),(980,14610298719827390726178),(981,126035018123768025208995866),(982,14905446625006743552034),(983,15089914065743839068194),(985,138551887888497),(986,77380550699847784580120748),(988,8523404687681248616600),(989,62870636653085369849487502),(991,3449143),(993,633896029285153666412812959889),(994,129661795582611912733114394),(995,3394480150333721124889),(999,3187007),(1004,80273342496875),(1005,3252549),(1007,3219781),(1008,3252551),(1009,277331515718200808123054522372),(1012,1787985133870800962),(1013,3285319),(1015,27808245658989524815085576),(1016,1531277204183556121),(1017,3318097),(1018,1878068121400131634),(1019,14610298737421724516418),(1020,1896082519909613618),(1021,1945622115810689074),(1022,3318111),(1023,77379886360324611362775185),(1024,80273342496868),(1026,114859316620739711664037908),(1027,1878069770264805436),(1028,38386973855493775927328800),(1030,616568192026378310131313221654),(1032,1531292598621413396),(1033,572004985928663071),(1034,1531292598621413401),(1036,900800198816596040),(1037,1134987379439861884),(1038,1143994578694602878),(1040,1080944183911415920),(1041,14362288214),(1044,1085496165540438178),(1045,2891897),(1046,1035908187637710950),(1048,684627416702812184),(1049,1008886589873487968),(1050,1098981675520925859),(1053,56494461720635688689772794329711550525),(1055,9445881522749001547966),(1056,2271904730338006202848682145497134),(1057,810728206269186100),(1059,657604719426961424),(1060,14020088513050473963580),(1061,1884227),(1062,5192923329947814950446368176750752),(1063,72846304040972138493190279),(1064,1638521),(1065,9002839869819446263945),(1068,1697925787183448124),(1069,1117012568181407864),(1072,188570405322774),(1073,210560637878294),(1075,633902377769038137750197633169),(1076,9408893443614701092999),(1080,1589840495638331486),(1081,77380587633871627583455436),(1086,684626313096658953),(1089,8052963392049551181626759792738308),(1092,131953475919924),(1107,139654083887225),(1124,139651399532665),(1133,9445854496202025525432),(1139,711649014467035166),(1153,109961766969374),(1165,3210012724991264808980),(1166,572008835561537558),(1172,9445881484811152253088),(1176,71636529450430094686429320),(1188,9002857885867424759941),(1190,1098981675722277045),(1192,8117414159882596360340),(1194,66497856883338167377436820),(1196,262468376417292007190525165572),(1198,12544240884267293581337),(1200,3579028675655385718809),(1202,1116972980930379896),(1204,1148557009912316094),(1206,1135033556780458077),(1261,12618036868861838114889),(1262,2892057),(1263,1720444885033271358),(1264,1720444885033271327),(1265,188022797295638),(1266,14021056788618216611917),(1267,1148546560659128482),(1268,9408852908468805959840),(1269,1387141674136125465),(1270,169328817643545),(1271,9408812373322977894598),(1272,3383639),(1273,3383607),(1274,9261364504478491115668),(1275,279252316102795286),(1276,1720444885033295903),(1277,3416445),(1278,37782916796576829731733536),(1279,37783433354953239219109968),(1280,37783433354953239219109920),(1281,37783433323428041827393568),(1282,421971238626495623837598853285389619216388),(1283,1261055726567235604),(1284,1153061708313116883),(1285,2810137),(1286,1589840493758890006),(1287,1544804497485185046),(1288,1540282755446104086),(1289,170428463489046),(1290,1396163717401845791),(1291,186923151450132),(1292,9408839395470833500310),(1293,9445881518899099820187),(1294,3383679),(1295,3137917),(1296,38388007008273741445054524),(1297,38388006873161902319960095),(1298,436886549196644360),(1299,188022327394335),(1300,8523538463),(1301,11363464594523139842073),(1302,134702322122872),(1303,141303955292256),(1304,9445872512251077689564),(1305,1053947327709200543),(1306,7969822189595405762696),(1307,977365239832772680),(1308,977347096280104984),(1309,572025880273862718),(1310,1148557009576755388),(1311,2810197),(1312,1116981226327769118),(1313,2531613),(1314,12986944728738600034329),(1315,140754200232120),(1316,636364051308962899783836639368),(1317,88520954478622),(1318,9408979022453115945148),(1319,140204712886453),(1320,2892119),(1322,423386198426812436),(1323,1860053722890649650),(1324,1153060609539883224),(1325,9408852909568586088608),(1326,3449141),(1327,64987179143083960426365063),(1328,9335178538109449765045),(1329,141295700902008),(1330,2548021),(1331,3416405),(1332,2892117),(1333,15200554017583746646048),(1334,1866130252360779871084523250941964),(1335,29319919527919614859722784),(1336,3514721),(1337,8523368657784919367830),(1338,9335174032859279851704),(1339,3449173),(1340,227805752716839498075793948684),(1341,75264709082523058977366166),(1342,1720444884026638419),(1343,11879637126),(1344,9445881522748867313852),(1345,8191327264457543041159),(1346,9113790554088039424148),(1347,8006697660043565269044),(1348,77380144799410672119652512),(1349,169328347742228),(1350,136905774579798),(1351,136905640345652),(1352,2150158270771006118241827568320546),(1353,1531292598285869076),(1354,633899052559005454059132600392),(1355,139104663568436),(1356,1103491867922202676),(1357,7933005284632488460420),(1358,9445872513900345000117),(1359,1153060609606779061),(1360,9445881484811152122009),(1361,9076901584935490994326),(1362,2531449),(1363,66524010545172),(1364,1148541610709139598),(1365,9445872513898734067869),(1366,5192923329947815094563755007525026),(1367,314474552489441286233616810015),(1368,1053947328648847525),(1369,3416373),(1370,9445872513898734313660),(1371,9445872508949925167261),(1372,2793781),(1373,1535756613347213332),(1374,3025572302003441532948),(1375,977365239832690760),(1376,3579082725450399875092),(1377,131951596871704),(1378,1535780805556273184),(1379,3514709),(1380,1148557009912496312),(1381,2793593),(1382,136904298922168),(1383,42540427933790804557130692311452475549),(1384,1720444883154198590),(1385,9335052421375286984858),(1386,77380587521269540660576461),(1387,38387896215219308503482400),(1389,1148554810553467064),(1390,77380661308242536426627225),(1391,77379554490088964775739547),(1392,1139548159779184797),(1393,633896030576569881606447734944),(1394,972877035851686024),(1395,703187724824897537175839735820),(1396,9445872477611897364633),(1397,15790975927630359339028),(1398,9187577559523090243768),(1399,12987016787981905764384),(1400,3121461),(1401,37783433305389451108917273),(1402,2809977),(1403,1391681012522254396),(1404,14020088513049399885853),(1405,1540300898059345990),(1406,77380107968956424661500048),(1407,106389051217826614903808017),(1408,65289410679057909309161617),(1409,38388007008281438160666684),(1410,1121530462735098040),(1411,169328817643556),(1412,1121520016703291573),(1413,74357239914028594649227462),(1414,65289410679057909577621637),(1415,9371954918370892693659),(1416,9076811514592278274246),(1417,11474298200046573240342),(1418,37783433305389451108974621),(1419,1387154318989631508),(1420,3449175),(1421,210562785665046),(1422,9445881522749001547998),(1423,3137847),(1424,4686022485557972975654),(1425,17614096554156082120528953502209196036),(1426,1080962873394012212),(1427,9076770979995400192147),(1428,828761848245624980),(1429,11678310534),(1430,1878069772278267964),(1431,1589839396126556220),(1432,37783433305410893599178784),(1433,2150183033198643116711202311913476),(1434,12618144956902162448454),(1435,1139531116677685405),(1436,170428463489062),(1437,1153025970023145505),(1438,3121495),(1439,5172593872878686354396098105442452),(1440,1711437685778645084),(1441,3514711),(1442,2810167),(1443,1531277205123276829),(1444,725165861870223384),(1445,140754200477877),(1446,4686035998005317124127),(1447,10201145368),(1448,13423018008),(1449,9445872472663491076253),(1450,12544596665889076969492),(1451,109960826658825),(1452,140754200232089),(1453,77380661420849020926410911),(1454,2531609),(1455,37783433305411993916112928),(1456,131957301944485),(1457,9445746379021891272861),(1458,1153054011731607725),(1459,188022797295686),(1460,1544788004811014176),(1461,604180027954741832651149353093),(1462,900805692213108757),(1463,633901773785995908719261974709),(1464,1153059510028255448),(1465,9445818437715440820384),(1466,77380550699847784580382924),(1467,1148555905367113890),(1468,188569599918102),(1469,77380587521266241387438240),(1470,596757829398017481108954349705),(1471,67102393593621030745907350),(1472,77379886360321862583705757),(1473,12987016787982039646225),(1474,1531279404817858633),(1475,98966515687445),(1476,3121493),(1477,563000534983155732),(1478,9445588753034933166237),(1479,14647012050793696116740),(1480,12080193588),(1481,9445881522749001416894),(1482,186923151155220),(1483,153933775577095),(1484,117653515968549),(1485,4685909894469454970900),(1486,117661166772310),(1487,1153024870445277344),(1488,1966280),(1489,14020088513049064480837),(1490,16711950489),(1491,633898146528669486548086161567),(1492,1153058410315284633),(1493,3547447),(1494,3394570222325865824276),(1495,66497856896837421320347788),(1496,169328347742233),(1497,1711498158918287452),(1498,77379554463065167451390111),(1499,77380144799408473029337248),(1500,139654084493438),(1501,77379554463061318959366301),(1502,4612235516961729691668),(1503,14021056788619290443796),(1504,1855551773201891348),(1505,4685909891719534911517),(1506,1157562001888608368),(1507,1966153),(1508,77379554476576516559077533),(1509,1531283803468431442),(1510,9076766467046702309459),(1511,77378631981727593072410640),(1512,3394502683726497333277),(1513,1387137825643986969),(1514,17047289982),(1515,136905640345637),(1516,571986291881926681),(1517,77380587561781044236796064),(1518,66497856775238581375606917),(1520,103915996545052),(1521,2810165),(1522,1396149971895705625),(1523,3210102802481169088534),(1524,36875853429412795251048468),(1525,7969822190145161576581),(1526,1950087779065298969),(1527,1134992876326625373),(1528,154487558389780),(1529,9445588750835305996448),(1530,1098979476296196124),(1531,9335174030111373131952),(1532,16912449609),(1533,77379886378340659139698833),(1534,16913072252),(1535,841876607301413202392781570116),(1536,1108012517093335079),(1537,75564874335441879278280861),(1538,846777897163235461),(1539,15436677241),(1540,4219236426773901261026380756336772),(1541,136347495505989),(1542,69827377684511),(1543,841874186793285181288087486546),(1544,1108012517093875847),(1545,2031729),(1546,423388948346355732),(1547,4685887373718780559380),(1548,9445881518900173889726),(1549,1022418282630906004),(1550,77380661420849018577494191),(1551,4686035995259021262879),(1552,1966201),(1553,1148548762367180966),(1554,77380144848943668803264672),(1555,9408852906269715513494),(1556,1080950779504418839),(1557,9408924948467973087389),(1559,117658348609669),(1560,66497856797758229383905413),(1561,633902378359595186578333049041),(1562,29319919527919614859411478),(1563,1053944579265675409),(1564,6494006103054195196039),(1565,12544155305428878786569),(1566,1139539361270186146),(1567,1531292598286065693),(1568,1153058408905646264),(1569,633902378211998707192077582498),(1570,16107765881),(1571,9445818434416704594080),(1572,5192928282312435154891671529078943),(1573,7896021713497137275014),(1574,1121528813467541688),(1575,633902377326325282232486584470),(1576,846777896827879487),(1577,8276094662233603991440655548694560),(1578,42041784868918972202018689185681146001),(1579,633897842452508638227616104464),(1580,9261373529272213880982),(1581,348491185308962005846587477529895787274385),(1582,579421832775745762476176982148),(1583,1116994974048518160),(1584,5030552625516973389041000359534712),(1585,1531283802864328724),(1586,8855419053362740494448),(1587,1878068121400131637),(1588,572010485097414688),(1589,170428463235091),(1590,170428463259667),(1591,1585336894333083680),(1592,9445881522747390746814),(1593,1585320401255530527),(1594,633901773896676373163733909676),(1595,77078171589914098054824056),(1596,5192928284428571947153069450952824),(1597,3394480150333721092116),(1598,140204712845471),(1599,1261025489930362888),(1600,633902378470293671467688763580),(1601,9408812373322977894601),(1602,9150589481488032718968),(1603,170427657928711),(1604,62871559003799854209179781),(1605,53199119357155448965939336),(1606,7932996253789706584092),(1607,1396149972701011993),(1608,29319661160898844990627866),(1609,1585335794821365792),(1610,14020097521898996146236),(1611,14314948152665208881180),(1612,17614096554156082120650568836170743836),(1613,311992928758700115104102629406),(1614,208915598762076),(1615,7969961827575153287318),(1616,74356907868128919269482655),(1617,22817767491),(1618,1148557009576886460),(1619,972888033719287940),(1620,8523395679932775022793),(1621,9408979023553701462238),(1622,9408924948467973087377),(1623,153933775577093),(1624,6896281739058667942238757245206532),(1625,3088665),(1626,9445881516150924902576),(1627,1108012517094375558),(1628,9445872497403442266260),(1629,210015244607582),(1630,15053020599040051101762),(1631,9445881516150925017278),(1632,1071983720075550921),(1633,108312969494662),(1634,77380587620360825211388085),(1635,1053962173398220900),(1636,9408924972110090649766),(1637,186923151482948),(1638,14093884496543492988990),(1639,1396149423549333526),(1640,1144011620587798544),(1641,1720444884026376251),(1642,1396143374825938969),(1643,38386973864497125548883990),(1644,972891882211819653),(1645,631423777865780785903043862685),(1646,2271899778577775274351287710793772),(1647,15053047628335000698926),(1648,972891882413170886),(1649,77078097884013042943230114),(1650,16643981385),(1651,16644636792),(1652,3579091739247663906836),(1653,136352864600165),(1654,1860056473280430142),(1655,1080995317645164735),(1656,5192928284428498142170624588177614),(1657,968389929234120836),(1658,38387896273767753061204000),(1659,65289669023569476798447748),(1660,1720444885033402462),(1661,1148554810553671896),(1662,9002857884215942471821),(1663,1144046262788169902),(1664,963857187447447575),(1665,7674638256168252850309),(1666,77078097784923955066978502),(1667,9408947495606859612358),(1668,1531279404817391621),(1669,1076486768202145926),(1672,9445854496201354182809),(1673,136905372663992),(1674,77379554490087314904653984),(1675,77379554463060768935116959),(1676,9408961008054606430392),(1677,65289410679069454651039877),(1678,76472859954220312709824660),(1679,1540353673946349638),(1680,4381495706021704214483755957665936),(1681,42540468506038256928285255406917689506),(1682,1724947384947671100),(1683,1148557009711120574),(1684,1139547611432943800),(1685,63778253305456582278062212),(1686,65288783381672462371586183),(1687,1080995314088116368),(1688,5192928280801277727256495892218016),(1689,188022797295647),(1690,7969822190145161560199),(1691,309514329740872988338164072470),(1692,2028429149014349121198275170451460),(1693,1720444882952634427),(1694,1153058410180960440),(1695,9187586565073077551201),(1696,31133566520768538924957769),(1697,77380439942808952236343448),(1698,633902377769191260137528221853),(1699,1153058410180960472),(1700,9187586568370538487992),(1701,579413369298803205950013694097),(1702,85839452097665674579779604),(1703,9408965514404422205630),(1704,9445818463006959935664),(1705,29319919527921814218211350),(1706,77380144799411771631280288),(1707,633896029211366690117840494740),(1708,991299),(1709,3088695),(1710,136903762042947),(1711,136901613346868),(1712,9187491980684071469216),(1713,3579082729299630088221),(1714,549505681570021426),(1715,77380144799411771899830473),(1716,1396185707030241305),(1717,140204444418232),(1718,73751743860435318383739014),(1719,8080372015557836546073),(1720,68010305173205642186760217),(1721,2031683),(1722,9445881521099398504670),(1723,8302016706409154158738),(1724,8634058124478225891395),(1725,9445746397716005126301),(1726,9076770979996205965462),(1727,66526628167748),(1728,8523368657784919343254),(1729,1153060608667254941),(1730,7969822189595405762708),(1731,9445881516149314142367),(1732,633901773564549397698804498608),(1733,75263638847059224557224003),(1734,1396149972902338585),(1735,1927610467892092981),(1736,77379554490087314904318097),(1737,1153058410180829337),(1738,9187577530382676279444),(1739,12655587932585317081155)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754795,get4 s2754795 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754795 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ad427085f9128d 0x254c34d87230d3e 0x1b4062896b02e6 0x1332036cd5912c6) (w 0x8da062c4c900a6 0xc14694417384ba 0x2b662f6894694a7 0x1f025efc73d129d)) (q (w 0x1cb42284c2d8f1e 0x1a8c6ae86b49a1b 0x3a686cd0d0d32 0x133c26584450936) (w 0x1a8c26d83f90842 0x127c687c04700a2 0x134a6aec3d712b6 0x1bec472853d0256))) (q (q (w 0x14640dd887513f2 0x1ad2095c6c30742 0x6ee35184d70e72 0x25ac0dd812b129d) (w 0x19f434889530c5a 0x35742eb85d91992 0x1a8c686896708a2 0x1cec35a412b87ae)) (q (w 0x12fc095895688a3 0x144267412b80da 0x33262f8895e897f 0x16bc23a847b128e) (w 0x4bc0bf852d1aee 0x256c282856f10d2 0x34364a9806d0016 0x5f427f82030b51)))) (q (q (q (w 0x3a097c12f030a 0x1c4c27f8423088e 0x6d40df85a90b5a 0x256c6868a1b025e) (w 0x1a84095806d0016 0x26c554412f8e46 0x7cc2d4852d001e 0x286c005895b0306)) (q (w 0x16a204dc6a10e46 0x142427f8711036e 0x26e39186a10136 0x5f427f82090b51) (w 0x2c50d809b030a 0x26e39186a100da 0x16bc23e82bb0729 0xc6c387863b0412))) (q (q (w 0x97412f83150642 0x21a40c2817f0a5a 0x2c4ad85050ade 0x26a0bfc7230d42) (w 0x26e036817f025e 0x4be3508b710e21 0xc14433417f86de 0x229444386490672)) (q (w 0x74c6b781df0e1a 0x6140be8c910a12 0x4bc0bf835711ca 0x256c48087251436) (w 0x252c036800b02ba 0x26c4a786a10256 0x5fe51f8506825f 0xe7c34c896716ce))))) (q (q (q (q (w 0x60c39286b48307 0x26c4a7812f0a7a 0x26e350812b1296 0xc044b38d8f125d) (w 0x60c35d8b430e62 0xe7c57d85470d42 0x329a097c96b17be 0xf4c35a867d1822)) (q (w 0x16a20dbc6a10006 0x143429e88e503e6 0x128c5b38a27118e 0x253c5638b430eae) (w 0x24bc4b383191b1e 0x4bc35a869b0d32 0xe841cf809b12d6 0x1714095894b073a))) (q (q (w 0x5d4452409b8d42 0x4be18c894f09ca 0x1a6c34c892f12ce 0xe7c09741bf873e) (w 0x32c1808278825f 0x299c3fa84a9057a 0x139445286b3101e 0x6fc1d1839d0742)) (q (w 0x1714097892f0d86 0x13ac28c8d8a825f 0x4be4a5812f129e 0x1a842c48ba909d5) (w 0xaee4a585c5037e 0x2aac1a9868f1b29 0x32c06e850d118e 0x5d449784a90946)))) (q (q (q (w 0x299c4b3839d0742 0x139445286b3101e 0x6fc09782bb129e 0x168a097c94b0b8a) (w 0x357c0bac39d0742 0x1acc4078a670577 0x4bc27386b7114a 0x17144a58003037e)) (q (w 0x1a84313412f8d42 0x18ec66441bf8d36 0x2ea433e81d112a6 0xc6e35084e7128e) (w 0x13d44078a6702e9 0x6fc497831b114a 0xe841cf812f12d6 0x1cec3b2412f9296))) (q (q (w 0x26c036812b025e 0x13d40bf89668637 0x251c27388a50e62 0x252c1d0839f0636) (w 0x1b4095809b025e 0x1b404d812f17be 0x33bc388406d8256 0x4ae34f809b8e1a)) (q (w 0x254a097c69b1b29 0xc7a0bfc95f0bba 0xc6e67d81830a7a 0xe841cf8d9709e9) (w 0x1b6036884a863f 0xbdc190cd5b0d59 0x1b46b943538ce2 0xe8415f8d6480db)))))) (q (q (q (q (q (w 0x28cc1c7447d8746 0x189e3468ab48b47 0x3123b2c6590729 0xbda434c6830d1a) (w 0x16a20d8c1b1185a 0xb62480c737041e 0x141456f4a1b857e 0x2aa623a85a6944f)) (q (w 0x231c10483450339 0x143406580dd125e 0xe8465184a902ea 0x3c3084ab5873a) (w 0x2b7e5338ab48c23 0x3225b8c20f0b5d 0x48407782cb093a 0x2f7e0078d789753))) (q (q (w 0x1846237895b0c21 0x2b4a5efc95b17bd 0x15945ef4ad38abe 0x111c3894c2d8abe) (w 0xcbc5e84c91888a 0x259c651c8c717a3 0x3326286852b0a5a 0x33be35483cf0bb1)) (q (w 0x343639e820f0b59 0x2f464b382bf17a1 0x252c2588a3f0ead 0x24bc34d830311b6) (w 0x16644b388c717a2 0xe7c286852b0a5a 0x1666686853d0742 0x16662cc873d16e1)))) (q (q (q (w 0x42c6c6805f0ef1 0x34641bf8a4c8eaf 0x36c3ab836312d6 0x82444388e5118e) (w 0x16bc0e9821103fa 0x166445286990a56 0x1d5e6ac89630e7a 0x252c0cc8adf101d)) (q (w 0x14f46b8896b0ace 0x33242d2896700da 0x229415f873d0eae 0x6666ac89630b32) (w 0x7f446d8d190b0d 0x236a3abc69b0602 0x27c4359894b0602 0x231c06e84ab1006))) (q (q (w 0x16bc255c50d0a5a 0x10141ce83a10eae 0x1a6c2cc88a50812 0x1cf44b147578e7a) (w 0x12ac2d248db9ab2 0x24bc34d875711b6 0xe842cc88a50332 0x6666ac8963073a)) (q (w 0x12ae28685271945 0x158c381836311c9 0x21dc25585a50a7a 0x2f7c4b586c30ff2) (w 0xafc316863d0c76 0x1a64497896716ea 0x256c35086b50d36 0x28522ccc3a30742))))) (q (q (q (q (w 0x23941b181191626 0x15842b1875792d6 0x1fe629e83a1073e 0x2f7c2b6856b0ead) (w 0x14f41d0839f0ff2 0x1d5e6af8c2d1296 0x17c66a810b0ef1 0x231c44388e501b6)) (q (w 0x82411f821103fa 0x229449782bf03a6 0xc046ac8963060a 0x16644ab87570b5a) (w 0x258c0cc839b12be 0x313456c47579ab2 0x257c2cc89570eae 0x6646ac89630736))) (q (q (w 0x6666ac89630e7a 0x1666533806d1569 0x258c3abc73d0d69 0x7044af47f99ab2) (w 0x18465ef861108d2 0x255c56c848102fd 0x6646ac89630d42 0x24bc15f84aa82ff)) (q (w 0x19ec33f869b0a16 0x1b4308817f0ff2 0x5fe0cc8d5912c6 0x5fc4b3872f14b1) (w 0x1842255cd5912c6 0x1842036c06d0a16 0x1a0c343806d0a4a 0x6640bf89670956)))) (q (q (q (w 0x23941b1881280db 0x2f7c2b0856312d6 0x1b461684451296 0x11d40e0406d8332) (w 0x664036847b12be 0x13d42cc880e80db 0x135c4a5839f0742 0x258c03684e5114a)) (q (w 0x136c35c406d9ab2 0xd1c662417f8d46 0x139c5ac41998d72 0x141c51f86b28383) (w 0x127453944ab914a 0x32dc68785d68b33 0xbda308c3cf0d46 0x11444af46878202))) (q (q (w 0x184442544518736 0x1a8c4ad84510cfa 0x139c255445189b6 0x11444a5806d129e) (w 0x1a6415d86b68957 0x299c1cd895f0e76 0x11444a586b3101e 0x259c255831a8577)) (q (w 0x1b44a7869f0576 0x11444a5839b12be 0x12ac18f8a468637 0x257c39d84511296) (w 0xc7e18d896b0736 0x365428680cb0949 0x24bc4638a61068a 0x1a0c34481750fe2))))))) (q (q (q (q (q (q (w 0x60c18f89670576 0x299c18d896b0a8e 0x253c1ce86b3101e 0x1b6228894b00da) (w 0x1cec03681c11149 0x2d62036c39b12be 0x1b424f41758e76 0x20e04180b280db)) (q (w 0x19a20c1c4bb027d 0x11141f941c188d6 0xaee09384cb00d2 0x13220a9c06902a5) (w 0x1b46b9431b87b6 0xc7e24d84cc80db 0x5621cdc48107f5 0x1cb435b445180d2))) (q (q (w 0x10242c1449f8d32 0x12ae0bb8322894b 0xfc466c84290779 0x1fe60718a068d67) (w 0x33ca409ca1105f1 0x1aa426584cd07ae 0x221e14c864c9097 0x229635084e71a51)) (q (w 0x176246dc6a50ba1 0x2a42472c63b0d4a 0x28024a5c35b06c2 0x33d24abc5190d86) (w 0x5fa4b3c5190d86 0x1cd4378417f8d36 0x3a43a8496b869a 0x14644034a0181ae)))) (q (q (q (w 0x3c0098830900f 0x2b4a503c8b50012 0x3a51fc5250936 0xbda530c46908ea) (w 0x27c44f981131422 0x27040048c64956b 0x1a9c24d8d0495a7 0x1b0c1978af895b3)) (q (w 0x2be619686de95bf 0x5440aa807109d1 0x2dc608d8c869627 0x1b8a5e8c7ad0e9e) (w 0x114c3254bdf84de 0x2f7c16b464b854a 0x2f7e4fd8ab3065a 0x27c417c80410969))) (q (q (w 0x46c42f88551756 0x319621a83c8985b 0x1f04643cb4313c5 0x295c412858c9947) (w 0x118424885470a32 0x139c26f89051212 0x3326361821b0432 0x12442a38c870ced)) (q (w 0x3462643c21b0432 0x139468c4cf389c2 0x343633f80c89a0b 0x1992659ccb30285) (w 0x29f42594d0f8902 0x346602f814294fb 0xd1c39b820f1099 0x1a7448c821305fe))))) (q (q (q (q (w 0x35662fb8910909b 0xc726adc69505d5 0x241424883570786 0x167c27081130726) (w 0x291c54e8909122a 0xc0434186a30d42 0x86410b83471696 0x1cdc426889f0d3a)) (q (w 0xbe218ecd591246 0x2de44f1484d8226 0x139c44f8113153b 0x24542a385ed120a) (w 0x1a8c350892b1212 0x85c52386b70d3e 0x1a741808d5d8432 0x227a18ec31d121a))) (q (q (w 0x35644914d5f804a 0x20fa18ec31d1ab3 0x248a6b2c63b0d4a 0x1cd4398891f0bf6) (w 0xc0c688431d863a 0x137c6af49238d36 0x1a6c18086bb095e 0x2c144864d118d46)) (q (w 0x2c1634d83011a22 0x138448a85e71209 0x1cf435b8a470d42 0x203c27a4d118d36) (w 0x24ac36184910fea 0x2e9435b889f0d3e 0xc74493821b0432 0x313448283c30e7a)))) (q (q (q (w 0x344448f8aed122a 0x344658289090d36 0x86c10c84910fe9 0x34461808d109abf) (w 0x35be36185470df5 0x321a6b8c7251695 0x332444f81130d86 0x249c34d83010d76)) (q (w 0x24345828909063a 0x17a448a431d9a22 0x35c218ec31d0d42 0xc744958b058d3e) (w 0x247c39d8d5c863b 0x34444868301063a 0x146450b431d8d36 0xc7618e8d58990f))) (q (q (w 0x2dca2d1c1f50b45 0x34c462386d713ce 0x174c22583d896e7 0x70632081c087b3) (w 0x243446f81ed1181 0x23f410781f50402 0x85c42641ed863a 0x19542c6484d8432)) (q (w 0x21d441385471ade 0x17c448246558a32 0x1c9452384e71222 0x243432a8cc99256) (w 0x1b0c6644655974a 0x195618286551abe 0x24ac664c63b03a1 0x295c2f086c3122a)))))) (q (q (q (q (q (w 0x24444828b851006 0x1adc523867d09ce 0x1464248821b0432 0x195448f873b060a) (w 0x1b7c1928ba69a23 0x237c432830503da 0x24ac3618c0d14ae 0x86428c8d110d3e)) (q (w 0x124410d89190426 0x7b632a891f0e76 0x35640f68ba51219 0x2ec4532884c83db) (w 0x85618e88fd042a 0x1ad20f6c1ed113e 0x138c544421b89c2 0x10bc14186288cab))) (q (q (w 0x1172426c6f10346 0x7d4567445d8a2e 0x173c5e188df1182 0x139c48689050786) (w 0x1a84495891509ca 0x1adc52386830d3e 0x24641098219042e 0x1a64248831d11fa)) (q (w 0x227c0f689271ab2 0x85444f8305042a 0x249c6ac87311ab2 0x14bc37741ed83da) (w 0x8563218c3c8427 0x18a210bc4450b5d 0x19f40e8421984ee 0x746390863b0d6e)))) (q (q (q (w 0x241218ecab9094d 0x242426d89110bf2 0x178c48a45cf83da 0x24442fc89050c22) (w 0x24642e786b50cfa 0x1cec0f689090d46 0x173e28c8b8a83db 0x7b448f85f31221)) (q (w 0x4842cc41ed9ab2 0x227e2438bb48b33 0x2306310847b0cd5 0x16b246fc4dd14e5) (w 0x2ada47ec20d090e 0xe8c3f44905869a 0xe8e1d185b28fd3 0x35922d9c6990f41))) (q (q (w 0x1a940e8471b8e36 0x166626e859883a3 0x213a3d0c7351209 0xae4656484f89c6) (w 0xc5e3528316920b 0x3522484c6a11a7d 0x136c060490d8d42 0x24463518a7a8183)) (q (w 0x57a48ac69f1a9d 0x1b3464040d381a6 0x246633c8b6e82bf 0x2df2048c6a50121) (w 0x1a9c678491f88de 0x24ae33c8cc4924f 0xca53dc92118ad 0x1ca45b940338d3a))))) (q (q (q (q (w 0xd4639483509513 0x9024b0c1e312c1 0x1ca469142418d3a 0x2ae63998d88956f) (w 0x122a567c1f118b5 0x1762245c48d080a 0x57a246c5d50d0a 0x102c048415f8e32)) (q (w 0x102e240891e8123 0x2ada2eac52113c9 0xd3456745d98d3a 0xfdc01a8ca68d0b) (w 0x17ac2fb89a4806b 0x2fe05f8b26923f 0x22a24f2c22d154d 0x1fa243ecb5710fa))) (q (q (w 0xa4418587a90c6a 0x1b6c4ef86fb04e2 0x1fd43d58879193a 0x278c4078b4313f6) (w 0x1b416381150172 0x1ea205cc1ed0922 0x1bec13882910616 0x21e464e86db13be)) (q (w 0x12d44078b4313f6 0x1dbc26083c50236 0x1dbe0f6806d0eda 0x277c138830b0139) (w 0x27ec43c8c9d0db6 0x2760f6880f1686 0x32ec36d82710f51 0x1fd452b887510ca)))) (q (q (q (w 0x7b4179830b06c2 0x3ac0c487c48fd3 0x1fd464e82d30806 0x1bfc43a887913f6) (w 0xf041e183a30fd2 0x1d3c3a8809d0962 0x1b408d8113171e 0x592169c1ed0ede)) (q (w 0x18c43d384fb0312 0xd843ac88370c3e 0x277c37d82710616 0x21e43c28c9d0db6) (w 0x2d0c58c809d13f6 0x2e416989e3101e 0xec4606849100da 0x2760f683af0766))) (q (q (w 0x1d4405cc3a314ad 0xf141e1811505e6 0x287425884b313be 0x5960f6806d13e2) (w 0x200c36f809d094d 0xec41d9816510ca 0x185431c409d8922 0x19dc3d788450746)) (q (w 0xbcc185836104e2 0x1b6c36f83c10786 0x12cc4ef86fb1976 0x27c450e886d0962) (w 0x2742518803158e 0xb6a04ec1ed0922 0x7b469c41658462 0xb4e38e8b1c8463)))))))) (q (q (q (q (q (q (q (w 0xbce36785291555 0x204a1d1c4290de1 0x13ba214c9f313e2 0x13be2d485ab0902) (w 0x4f431cca0b13c5 0x1b7c5c48a928edf 0x4fa3d3c6710cea 0x26a466347c58226)) (q (w 0xd34297884c8fd3 0x2c00180fe908b 0x1e9440f855a9417 0x100c28a84a28ab7) (w 0x1e960f687510462 0x207e08a82c705f1 0x299c2908ba30945 0x1db40754aab93f6))) (q (q (w 0x552075c1ed0982 0x264a3b6c12101de 0x23ea55bc54f0a92 0x2ade55b88eb0a8e) (w 0x2b3e44081e5117d 0x2b3c0ec81df10fd 0x85e10b85a890ff 0x14642c68a5113c5)) (q (w 0x1a9c2b384d294a3 0x11ec29685aa959f 0x2d5e1b78b5a964f 0x132a42cc8590d59) (w 0x2c425b7c0450092 0xbea5b9c6a9079e 0xf225bec3630232 0xb044f54bc38fda)))) (q (q (q (w 0x165420b859093d7 0x1a8c3968a58882f 0x22e0f6808a94b3 0x18d2046c1ed0119) (w 0x7b4260463583da 0x60f680008983 0x25623a3c1ed0e8d 0x7b43a8495983da)) (q (w 0x2e3e0f68b8e8ea3 0x1eb23a7c1ed0e9d 0x7b416147ad83da 0x1ebe0f687ae8587) (w 0x1d623d4c1ed0f51 0x7b43b4475983da 0x9660f682588ed3 0x32c2441c1ed1105))) (q (q (w 0x7b45484c5783da 0x40e0f681029523 0x326a591c1ed1645 0x7b41174c5b83da) (w 0x252e0f6894a845f 0x2f42500c1ed1401 0x13f42c041ed83da 0x3b4079896497a3)) (q (w 0x326e3a787ac9903 0x29d2653c5530e01 0x1a844de4a7589ae 0x44c3b74cad8d3e) (w 0x20ca662c0dd1963 0x266c0098009001e 0x33c63a88402998f 0x34462988529140d))))) (q (q (q (q (w 0x22c25b1c33916c5 0xd4438d8d238bc6 0xd4645788a1116a 0x22bc58285ef1171) (w 0x68a1a8c351116e 0xe8a0d0c1a10372 0x8b416d41b9884e 0x349a45ac2bf0747)) (q (w 0x13642d74215842a 0xa040d14d31841e 0x9dc1ca4d398506 0xbfc68d4d3f8502) (w 0x148c07388049a93 0x33c2402c9fb1566 0x1a4c1914d4f875e 0x44c17b4d598d16))) (q (q (w 0x2cac2ed4d5d857e 0x27142fb89a89abf 0x174c02a85d09acb 0xf226b8c60f0c1a) (w 0x2726b9c7f70fc2 0x2f926bbc6c30a8e 0x76c0a04d79847e 0x362e071813e9b13)) (q (w 0x2a426c6c77d027d 0x1a7c3874d8f8c32 0x178c4d44d958e4a 0x366609081549b2f) (w 0x2ec24d4c5dd1351 0x8442d74d9b9566 0x174c6b88a7e9b3b 0x26d4350860f0c1a)))) (q (q (q (w 0x1a943874d979b2e 0x368608984289b3f 0x35926d1c113096d 0x1d445e14d659b2e) (w 0x35c66b88b2a9787 0x5426cbccc112f1 0x1a946934da581e6 0x35c66b885d29a4f)) (q (w 0x18da6d3c0511655 0x4940a8463780a2 0x36ae1488a909b53 0x1fb218dc0c50635) (w 0x145436d4dad8ea2 0x1a241734daf8d8a 0x15425f4db18cf2 0x26d43508d70897f))) (q (q (w 0x270430782610bd2 0x182c3068d650cc6 0x35c636186dc84c3 0x35ba4d4c9a91369) (w 0x18bc2a381131636 0x266c48489a89637 0x2704307860d0e7a 0x13aa130c2610e76)) (q (w 0x36ce01289a9895e 0x218a6dac5470b19 0x2e12431ca0f1422 0x2e1636d8a0f9712) (w 0xb5a5c4cca31ab9 0x13c1ed4db7845a 0x36ee11787a89b73 0xb5a6d1c5471b45)))))) (q (q (q (q (q (w 0x14546654dbd8582 0x37063ac88369b7f 0x17326e1c22f0279 0x8f45c745cd89aa) (w 0x4443a84dc58f52 0x147c5224107820e 0x2aae2488aaa948b 0x360e39b852f1b05)) (q (w 0x17fc4e08d0f12f1 0x3594305860d0bf6 0x25e64cd8261138a 0x2e3a4cdc0710161) (w 0x3a45c74d0f8236 0xfc21e87a49b8f 0x2cd46b780b70042 0x27c450e84a3094e))) (q (q (w 0x209c4128a671556 0x14642a3858d14a2 0x1ca44e489cd0d86 0x199433184570e6a) (w 0x17ec2fb85ff1382 0x256c30586010c1a 0x9844e289791aca 0x26d2300c98b0922)) (q (w 0x18342f585ff1b2e 0x180413089c50c1e 0x16c088813e84c3 0x182e6d68c648c03) (w 0x2e4a306c11b0ea1 0x10f467c460f8e3a 0x12c24adc5530962 0x1b1442c497998ca)))) (q (q (q (w 0x1b34570498b8a2a 0x270602d813e936b 0xca4e2c7d106c9 0x1bea4e4c3470e6e) (w 0x82447649cd8d82 0x19646974a5183e2 0xe54389868504ee 0xdbc34e871f194a)) (q (w 0x23bc4d889af03e2 0x9845f088d11226 0x741f08b328d0b 0x13c425a813f0876) (w 0x129c254841b13c6 0x9541b243e18922 0x1d3c3e887cd0666 0x9643e547cd8e8e))) (q (q (w 0xd246214259866a 0x162c3fc433599b6 0x12041f847cb894e 0x3d41a2895497c3) (w 0xf04678495585fe 0xd4445e43c18766 0x25521a8c8a31176 0x181c52b49558402)) (q (w 0xd6c69d4cdb8c12 0xafc1138a0499e3 0x34be1018654940b 0x34ee29085150fed) (w 0x35964ca852f11a1 0x1b6a6cbc3291b79 0x36f617a8dad8ce2 0x24fc471836f0e35))))) (q (q (q (q (w 0xbfc1724dc99276 0xebc1e283c09b97 0xf062718d54875f 0x2e21e2c52f1a5d) (w 0xbe417b823f0df2 0x1be631d8d9e8173 0x2f0a635c11518d5 0xe4a1d7c021075e)) (q (w 0x98417f820f167e 0x279e13089e6967f 0x2b8a132c26104c9 0x9845194ae384c2) (w 0x2e061308b809467 0xd023dac2610f69 0x98436b434184c2 0xce613083388daf))) (q (q (w 0x2e9a5bac26116e9 0x9845584ba784c2 0x2fee1308bfa9563 0x30f2098c2610261) (w 0x9846244c3d84c2 0x1f0e13087c29893 0x2f6a004c2610011 0x9844334bdb84c2)) (q (w 0x2ab61308aac90cf 0x3a61bc261186d 0x984009400f84c2 0x1e613080788027) (w 0x902114c2610451 0x984671424184c2 0xd3e130834e99c7 0x1762205c2610815)))) (q (q (q (w 0x9843ff45d984c2 0x20a613088288fff 0x19ca544c2611511 0x98462e467384c2) (w 0x352e1308d4a98bb 0x35126abc2611aad 0x9843084d4584c2 0x29861308a608c23)) (q (w 0x2d8a2d1c2610b45 0x98410a4b6384c2 0x9860f28596842b 0x22724e3cc9d138d) (w 0x373652588ad03fa 0x325a6e7c0091085 0xd642ad4c978eb2 0x1b722adc94b1522))) (q (q (w 0x20d45ed4dd18ce2 0x37561a3869d1ba7 0x30b240dc0131035 0xd0c4f34c2d857e) (w 0x37660f888d09baf 0x294446781fd117d 0x373e0078dce94a3 0x2fd41774ddb8026)) (q (w 0xdcc1f34bf58d3a 0x2a1633c8a8487cf 0xb5a6eec03d0969 0x3c40d4ddf8ce2) (w 0x38c49b481b8012 0x377c36f4de1915a 0x88410e82ea9bbf 0xdce1b98c4e8443))))))) (q (q (q (q (q (q (w 0x2e1c44d80e71145 0x3b40798832989f 0x2040b782649bc7 0x68e1a081a3033a) (w 0x16026f2c4650b19 0x379e5c9883f089e 0x1eaa6f4c0ed02a9 0x10d420147ab8d8a)) (q (w 0x16546378417020e 0xe7c2a3813701c2 0x4de2718152820f 0x1d420a9c3b31a9d) (w 0x1bf21d9c0d101c2 0x9bc16b44038c66 0xf661ec85d6882f 0x353e46c80dd1171))) (q (q (w 0x37ae46e80dd1179 0x29c44f181070961 0x325a083c4911686 0x192c0e64ded84e2) (w 0x84e39782128c97 0x37be08f812312c9 0x216a6f8c63f0ba5 0x14b442d4df38a4e)) (q (w 0x278a6fac56b0ac2 0xba26fbc1190a92 0xb2c078816d1a1a 0x15b62b6885a9a1b) (w 0xf826fcc57510b5 0x1f04533877b1686 0x283c36f4dfb8f7a 0x35de28c8d76941f)))) (q (q (q (w 0x205a020c0411785 0x27c427a4d8d9b1a 0x37fe28c8bac9bfb 0x30d2700c7251379) (w 0x185c6c74e0383ba 0x149c29680129b1f 0x24561b789149c0b 0x15247014e0791c6)) (q (w 0x2b2634c8ac89c07 0x1b6a704c28d0df9 0x119444b4e0b90da 0x383e24689b89c1b) (w 0x384634f87230d69 0xb4a60bc10d182d 0x37ca709c6470d4a 0x15ac42d4df38a5a))) (q (q (w 0x15f46fc4e158ac2 0x37e627e85348afb 0x385e4ce8d0513a5 0x305270cc1e11759) (w 0x1ed270dcab70196 0xce41a48e1d8c86 0x14f42a48e069c3f 0x149c7028dce9c0f)) (q (w 0x154c01e8d729b9f 0x203c09f89e3096a 0x4fa01ec4910eea 0x38863bd855380b2) (w 0x216a711c62d0919 0x2b1c1f04e2588ea 0x1ec43db89f10ef6 0xbe421d804087c3))))) (q (q (q (q (w 0x10624884b513c6 0x4f259ecb3d13c5 0x12446a04e2796ba 0x38a61458c5a9a83) (w 0x2ef26e0cdc10c3d 0x12443618d6f0ca6 0x2874413858d0a32 0x1244253880314ce)) (q (w 0x165a329c5470a32 0x2b12715c1e708ca 0x2b165a3851b03c6 0x16321b8c37116fd) (w 0x1a94325497992f2 0x129c534858c8c97 0x38b619289ec94d3 0x2d5a717c4770cd5))) (q (q (w 0x216c3698a270c96 0x16a42d684231922 0xdbc2b7871303fa 0x289e2b0885a8c97) (w 0x3552718c52d140d 0x2d744f64d5589c2 0x38d6291889a9c67 0x38de10083390731)) (q (w 0x38e64ca8ba5115d 0x278a711c3bf1c45 0x151c4cf486190c2 0x38ee36c8a630e6e) (w 0x1dd44078ddd027d 0x2fb44054ddd8222 0x1494295885a97db 0x345c292885a9c7b)))) (q (q (q (w 0x25f451c8b7b0b52 0x25f451c8b7a9c7f 0x158c42d4e41933e 0x7dc71f4e439a2e) (w 0x390a71fc99f1172 0x25f451c8e3f1c82 0x38fe4cf88b903ee 0x2eb2721c26d04b1)) (q (w 0x1ef2722c51b03c6 0x28cc1c944c5898a 0x1bbc31a89cc9c8f 0x27b45d8832504da) (w 0x205c5a1875d10f2 0xd6c286850f0a2e 0x151c4308c150966 0x18d615f80e30922))) (q (q (w 0x205c377875d1c59 0x124460a84b30a1a 0x162c26249cd81c6 0x1c441ab89f71aba) (w 0x1b3434f89cd0a7a 0x131607186990922 0x12ca502c22b1409 0xec455e4b7996f2)) (q (w 0xd341094e2d845a 0x8b455d84a69c93 0x1d7445a88ae9c97 0x14243dc8a069c9b) (w 0x67437787a10452 0x14261a688a1109a 0x174411c83bf17cd 0xbc0cd4be78ba6)))))) (q (q (q (q (q (w 0x393e1a68a3c805f 0x129c5a3850d1136 0x8545bd86289ca3 0x1bac1bb834b06fe) (w 0x14344568a39149a 0x393440584a71ca2 0x228434c86ab0922 0x2b24454869f0d9a)) (q (w 0x279c324870e949b 0xd3446988c3187a 0x2e4a461c6cd0696 0x2b26366870f089e) (w 0xca17ec23f05f9 0x2e4e1a38bdb0b3e 0x2d1a726c11513c5 0x1e7a55dc0e71576))) (q (q (w 0x584647479f83ce 0x1e41ca88e306ae 0x2fdc316863f187a 0x1e7c44282b9090a) (w 0x2d0c5d5877d10f2 0x23fc08989e3102e 0x1dba0b0c5470e62 0x2ab25fbc10d03ba)) (q (w 0xab415986d118ea 0x221263ac395186e 0x8143be8e518f3e 0x33144f188c5102e) (w 0x2ec2662c1d30226 0x1df43ae813f0492 0xafc4f18b79102e 0x394e07184910226)))) (q (q (q (w 0x245c1a68c370729 0x1b441ab88d31126 0x39140e981e70c6a 0x32c403689cd123a) (w 0x38c2a384910226 0x27360f38d188c6b 0x27760f38b8313ba 0x2b1c01e83b50951)) (q (w 0xf65d887b71566 0x37ec559822d1761 0x44c6ae8b838f7a 0x38b401e4d1981c6) (w 0x44c0718491045a 0x92409f403d857e 0x2de440b8bb10efa 0x44c15f89e307c2))) (q (q (w 0x278a716c0e30922 0x2e43b94d8d9b1a 0x89c12487af027e 0xd6c1b082f91762) (w 0xafc68c8dfb07c2 0x38b407184910226 0x54e1ce81528173 0x38b610d8b4b126d)) (q (w 0x34e41328b9f1be1 0x360c34586d1109a 0xd34109852f0412 0x1a6418088ff170e) (w 0x2e1a109c0cb0e62 0x3740658bf5108a 0x8244e48b86908b 0x84c57688450b3e))))) (q (q (q (q (w 0x1a6435a87310d32 0x60c5aa42138e62 0x60e499811300c6 0x20d42cfcb930d71) (w 0x1a640c18301068e 0x84e10981838e62 0x211618083471255 0x4342aa81d50edd)) (q (w 0x211639888449257 0x27262aa836310c1 0x1edc3bd8ac70f95 0x13144d8822d1762) (w 0x38c24881131ca6 0x1f2e2a48bf6898b 0x1b344a28347025d 0xdbc63a4aed8d1e))) (q (q (w 0x23fc6e488e30ca2 0x16422b893096ab 0x5042c7837913ce 0x2d540d281dd1bce) (w 0x1df4412879f110a 0x12cc294881713e2 0x381c47f8b87198a 0x12442578301128a)) (q (w 0x143437681130b12 0x2bb439886990dde 0x1a642e286b70196 0x381c60a49318e62) (w 0x1a6451e850d1696 0x167a576c6cd0e62 0x24b44d189450602 0x39222cfc7310d32)))) (q (q (q (w 0x178c49d4b558d32 0x2e1c71681829727 0x1cc434c893716aa 0x1cc42cf8b4b0d9a) (w 0xafc5c182f88307 0x1164591459f8226 0x165422e8c6f00b6 0x205c3be80e10282)) (q (w 0x151c4f189f1104a 0x167e071859e9647 0x2a041c9827713cd 0x2d561a6820115d2) (w 0x2ec2529c4e514a5 0x1ec43de813f04d6 0xafc66d87f50ee6 0x9ae07186070c12))) (q (q (w 0x391a5c1c1fd0b51 0x18f42464bf583fa 0x344445b87b91a73 0x360e45785090be6) (w 0xd8c458889d03e2 0x2de44308239047e 0x151c2c486b50922 0x1adc1828c4f0196)) (q (w 0x37263988b4b0d32 0x11c6f3c3bd07e9 0x22dc595846b0006 0x34442988147173e) (w 0x22bc2848d830be6 0x1adc18286b50b12 0x22c41a686990e62 0xc142c486b509d6))))))))) (q (q (q (q (q (q (q (q (w 0x7c434c87310d6e 0x51e2f188ae808f 0x372408c889d008e 0x12bc5a580cb189e) (w 0x1cc435b8305057e 0x143411440478d32 0x2cd4253834d077e 0x22dc4f88ac71136)) (q (w 0x17cc3d887b71576 0x228424888b5045a 0x1cc435b8305057e 0x22c445780470d32) (w 0x1a6439886b7060a 0x8a650282da808f 0x1adc1828147008d 0x394a023c6990e62))) (q (q (w 0x24fa023c0470a8e 0x178c2f9893b02c2 0x228c49c8547198a 0x162425786b509d6) (w 0x2d2c34c86b7060a 0x702023c0470e62 0x344445888b70ce6 0x22bc51e85e30be6)) (q (w 0x22f45268c4f069a 0x1a6436c83511142 0x279a0b0c3df0e62 0x13140b043518c46) (w 0x12bc35a84eb008e 0x1a6435b83050b12 0x24c2262c7311696 0x24ec4a280dd1186)))) (q (q (q (w 0x2bb2284c7311696 0x142465881e31186 0x25143668e070226 0x24e2284c7311696) (w 0x131428488c38bc6 0xc14275804702c2 0x1cc45a586b70d6a 0x11e2c48699095e)) (q (w 0x299c5d885bf0951 0x278c40b880f0eba 0x38c0b0c4910226 0x1aac5a78a38898b) (w 0x13142a8803c8a13 0x84a262c06d007b 0x84e49b893b09c2 0x84c262806d0171))) (q (q (w 0xc145a586b50a12 0x1a6402387310d6e 0x13162f68a388427 0x2e449b84e11265) (w 0x13142f1806d0bda 0x2d2c35a86ab0426 0x2e634c80470e62 0x2ec4109cb5d027d)) (q (w 0x38c2cf822d049e 0x11c03681130306 0x92c5d840b98172 0x38c089859f07c2) (w 0x142405c818380da 0x1cc435b86b5060a 0x2e449c80470d32 0xc145a586b50a12))))) (q (q (q (q (w 0x1a6402387310d6e 0x2e62fc8974808f 0x22c41828a4709ce 0x11c2f187310d42) (w 0xf8635089a4849f 0x25ca262c305115d 0x291c2f688af09ce 0x11c1f084c50e62)) (q (w 0x211449d424f849e 0x32b439886990c6a 0xf449d43e18d42 0x138405c403d8602) (w 0xf844cb803d148e 0x11c03686a1195a 0xf62f1824f0e62 0xf40c188451271))) (q (q (w 0x269a01ec047049e 0x26cc27389770bc2 0x1a641828d3d148e 0x44c13540478e62) (w 0x12443508b4b127a 0x26cc2f189a68173 0x1cc402388b30172 0xd44540403d807a)) (q (w 0x18f433440478e36 0x216c22a88290173 0x60e49286cf0da2 0x21844b583570ec9) (w 0x275c42d85470a52 0x12445f3863b0c7a 0x1982127c7a1069a 0x1b9c42d84550c7a)))) (q (q (q (w 0x300c414426b8a52 0x28cc262c39507c3 0x23dc135896b0c46 0x8043d0824f0232) (w 0x124455d88d9069a 0xbfc4a082bf124a 0x93e340867d0cf6 0xf0442d8449196d)) (q (w 0x19542958525109e 0x19f4127899f041e 0xc0348de6849f 0xf342e88cb7088e) (w 0x9ae294853110b6 0x209463a8e0d0b19 0x12cc43089f106ae 0x273c49284910a8e))) (q (q (w 0xd5c29e88608a13 0x275c3238ac9163a 0x20946f245098a12 0x29bc3c989f103d2) (w 0x12445e1874716ce 0x5922dfc54700da 0x16fa18ec0e9063a 0x2de460a80d7047a)) (q (w 0x16fa31ac2bf0922 0x10cc31a811b022a 0x14a4298831d10b6 0xafc55d88d90a1a) (w 0xc7601e8491045a 0x272204cc09904c9 0xf8433444338232 0x188c22a863d1466)))))) (q (q (q (q (q (w 0x24944be831d139e 0x151c21988f71372 0x14c4294885b069a 0x8b415f8abb11b2) (w 0x2de21f0c03d0922 0x1bc208dc11b047a 0x28cc4e78277063a 0x10cc2a388f7174e)) (q (w 0x8041c98ae9124a 0x2aec46c834d1172 0xf4248822d057e 0xe44151866884ef) (w 0x11944e788290482 0xba42c7868f08ae 0x30544f880cb104a 0xd1c492811913c6))) (q (q (w 0x3d417742418a92 0xafc21942ef8402 0x16fe0378da4863b 0x9aa31ac06902a1) (w 0x1bbc1f086890d26 0x1e840c1834d0dda 0x26b41168abb11b2 0x25f424888b9057e)) (q (w 0x93a135c03d1372 0x26b4116826b0cf2 0xf445c897d1372 0x9ae60989ce849f) (w 0x9aa127c03d049e 0xf412783e18e6a 0xf8401e89ad04ee 0xc7447b424f807a)))) (q (q (q (w 0x93c4cf87371c7e 0xd44331424f807a 0x9de339863b0e36 0x298c1a8c9d704d6) (w 0x26e449286d9049e 0xf4672424f807a 0x21162fe89ce8dcf 0x2f6a127c6e7049d)) (q (w 0x253412046e7924a 0xbbc46c851b068e 0x23dc0e9892505fe 0x1b9c105889703ea) (w 0x83c5ed424185fe 0xbfc4928241133e 0x2c4c44b42419172 0x1b9e02885d685df))) (q (q (w 0x250454b83e10481 0x22ba120c03d049e 0xf86120824f8bee 0x129c4bc8a010fd9) (w 0x19f42e848618922 0xe5437786590cf2 0x16541ab86c103a6 0x10f421a8ca70df6)) (q (w 0x145c28786f11ae6 0xefc01f88610a1a 0x28745388b3513c6 0x215442e8a6713e2) (w 0x12442a386ad10ae 0x143e2fb8d64886b 0x207c59c836103d9 0x9b415f824b0456))))) (q (q (q (q (w 0x2eac3ae8a8b05b2 0x143c07384a71016 0x20a455683090a1a 0xc2615f8491055e) (w 0x265451986231aa1 0x16561ca85f711de 0x19542958d170fd1 0x23bc4ca817b09c6)) (q (w 0x1b4434083230bee 0x16541bc88290612 0x345c208417b863a 0x138c32a852b0a4a) (w 0x37340bd890f11c2 0x1b421a806d063a 0x5ee120885107c2 0xc261a685f711a1))) (q (q (w 0x26522cacacb168d 0x19a424086598bee 0x19543748d508df7 0x1bec31f8c3d121e) (w 0xdfc1be83090b2a 0x21441f0849102f6 0xc74477417b8482 0xad42fb899517ea)) (q (w 0xe6410786588dd3 0x23862fb891290c3 0x1b421a86e910c1 0x904470817b07c2) (w 0xc242ca86fa82f7 0xcec61e88290c7e 0x124442888e102f6 0x247c1208c210482)))) (q (q (q (w 0x17dc4d8417b8482 0x238421ac27707c3 0x192469345959842 0x26742f789948dd3) (w 0x16562ca891e9263 0x24e20bdc24102f6 0x272617f89798bee 0x31a45ff843d075d)) (q (w 0x2dc5338a1d0e02 0x33a44138825007e 0x151c61a85911012 0xe441ab88610922) (w 0xcc0e988290a1a 0x25e434e8dd3129a 0x1b412788e11392 0x904610817b0482))) (q (q (w 0xebc1a38978875f 0x9042ca817b0482 0x182a0bdc2410bfe 0x163405b80e5007e) (w 0x29c42538b3513c6 0x215442e8a6713e2 0x146c2a3849110ae 0x1cd46108240875f)) (q (w 0x209c2c6417b82f6 0x270c2fb89a68483 0x1b920bdc17b007a 0x12446b1460b904a) (w 0x1c062f189ac8dcb 0x273a430c03d02f6 0x17ac43049c98bd2 0x1f2c47b417b82f6))))))) (q (q (q (q (q (q (w 0x1f2e10481f1133e 0x218624885471589 0x225c405877d1399 0x23dc52081f9168e) (w 0x12443e588d91256 0xb4418347cb81c6 0x5ec09a803d149b 0xe4c1ab8d189517)) (q (w 0xd444b189c30f96 0x26e4492817b1516 0x13b43594351807a 0x216c3768ae1079a) (w 0xbcc3d084550306 0x267c0f38b228307 0x213463a852f112e 0x32c49289631386))) (q (q (w 0x13b64e781351a9e 0x74c1048b23133d 0x4d46a789631386 0x2ab62a3891c9517) (w 0x13b42978357133e 0x60c4e78a8b109a 0x4d425780cb1a9e 0x143427744ed8226)) (q (w 0x7846c68bad0a7a 0x290403c889700be 0x24ac72288f7133e 0x1244257818311b2) (w 0x13b40898925026a 0x25f4135803d02f6 0xd444a08a971372 0xdec2844183807a)))) (q (q (q (w 0xaf442d899f1592 0x353c17682f3136a 0x9f428686a50196 0x2a04527842b0c52) (w 0x10ec6368bc285e7 0x4fc27a835700ba 0x1df44f88ddd1a7e 0x200c53381d31756)) (q (w 0x129c5d68c151016 0xb92276c1130922 0x44c27680cb05e6 0x1434215862904fa) (w 0x275c52782771502 0x258c0bd81350306 0x250454b89b9124a 0xc1a0c1c03d06a2))) (q (q (w 0x50a13bc135068e 0x317c02f81e11c66 0x23dc5198277072e 0xd2c19287cb1256) (w 0x23645c389250676 0x60c1a38941069a 0x1ba213bc17b007a 0xbce61e834b13ce)) (q (w 0x60c179827713ad 0x60e01e89b9124a 0x9de01e8135060d 0x25c6308cfd015d) (w 0x14c42c6885b08ae 0x1a7462a850d0a52 0x4d40658d4f060f 0x1e7c44b89f1104a))))) (q (q (q (q (w 0x124425988170efa 0x20431486f286a3 0x24c42d80a90d9e 0x2594286846d08f2) (w 0x3e40788c1518c2 0x27c4412869d060e 0x16446c84910966 0xd446588d8d03c6)) (q (w 0x205c3be879f112e 0x44c51484b311ee 0x12441c5838d04ee 0x1cd471d897d02f6) (w 0x298c01e8737133e 0x250213bc6d90306 0xf471d817b1ca6 0x79c6a58896860f))) (q (q (w 0x247459188f706ae 0xba416481131452 0x24944b189c30196 0x44c55643518d3a) (w 0x225c4928d4b06ae 0x5bc0bb80fa8717 0xb24191894905d2 0x23dc1c586d106ce)) (q (w 0x1a7409a8bf713ba 0x38ec13b830706a2 0x1cdc4cf8735139e 0x60c531803d02f6) (w 0x21844a041778db2 0x5dc1a6834711b2 0x60c39b8a63133e 0x5de01e817b0db2)))) (q (q (q (w 0x1c020c1c23f0b3d 0x60a0bbc177007a 0x29520c1c9631386 0x254213bc39f073a) (w 0x143c4688cb90412 0x26aa183c9950bee 0x278a1a8c91f086a 0xc1a1c5c11315ea)) (q (w 0x152434243078bee 0x38c4bc83070a8e 0x17dc36c80cb01ba 0x386428743078a7a) (w 0x1e427788910a1a 0x124425788ef03fa 0x1554183853d026a 0x23841c58547132a))) (q (q (w 0x17dc2fd89ab0bee 0x17dc1a888510226 0x1ab2183c8e10bf6 0x18fc37d4351875e) (w 0xebe48f89ab1052 0x214447085fb0bee 0x9de2f5827706a2 0x151c61e833b075d)) (q (w 0x2e1c184859504ee 0xd341a38c3d10a2 0x17ec47083070676 0x3c40c42778bee) (w 0x24f2183c0130012 0xf413b430998ce 0xe2a13bc17702f6 0x5ec2fd899d0a8e)))))) (q (q (q (q (q (w 0x9dc39b873502ee 0x1cd4453817682f7 0x5de0bd82770e3e 0x5dc2ff803d19ca) (w 0x5de1e68d38807b 0x19aa05cc46b0171 0x188c132417b8c42 0x15e034805684ef)) (q (w 0x86a1a8c2391c45 0x1dd44e6421b8d42 0x10d61df8cb6875f 0x502236cb450965) (w 0x1094439405b80b6 0x13dc0b444258dd6 0x13b651385a888f3 0x67a16bc22705ad))) (q (q (w 0x3cc5ee44ef8506 0xbbe08082ee89ef 0x57a284c4e902a9 0x13545b9415f8d32) (w 0x14c63518a748a1f 0x23022cac72b16ad 0x1ccc1e2459f8e66 0x1a1639c8d54878b)) (q (w 0x3aa374c3a112b1 0xe7411840eb80da 0x1bce1cf8bc28463 0x2cca37dc5230f4d) (w 0xe7c6b9439d873a 0x1f2e3958b3e8f4f 0x38b2426c71f16a9 0x180c6c748618d42)))) (q (q (q (w 0x192e395864a90e7 0xcd204ec6c30139 0x1ca470f433586de 0xb0e0eb82c29183) (w 0x1e923e6c30b0f99 0x1b402047a58dd2 0x201619788048083 0xcd2470c0dd1255)) (q (w 0x43470143358e52 0x23061a688c09257 0x86a24fc6a1093d 0x1f124a8c6990e5e) (w 0xec4254495980c6 0x289e2738a46936b 0x17f62fe85ed136d 0x1bbc37886d104ed))) (q (q (w 0xe621a0c34104ef 0x285210cc6ed0432 0x158c2b64a55963e 0x18c431786f28adb) (w 0x11d423480088c5f 0x1d6e3ad877294eb 0x2e2540c22b05b5 0x13b205cc17714fe)) (q (w 0x15ac68a44ed842e 0x25f472084ed1c7a 0x2532276c99f0e3a 0x22a219fc69d067e) (w 0x11b45be4a8b96da 0x16aa236c5550232 0x39c4994aad83e6 0x39c4694abb9196))))) (q (q (q (q (w 0x2b2607388d0958b 0x2b8610782ff1ba9 0x2ba645880dd11a5 0x265a576c5f711dd) (w 0x171c2584af58bd6 0x244c2ef89168b8f 0x24b431d8c228bbf 0x1bba591c21f0446)) (q (w 0x235a599c68b0cfa 0x2b4a59ac8d10bde 0xbcc51e4b3f8ac2 0x1c160318704947b) (w 0xd341a082af0729 0x2d5621e8daa8683 0x25c0e784450161 0x2c614a8264812f))) (q (q (w 0x154424b86c909f5 0x5a63bf8168852b 0x29f2160c2c105b1 0x28746d1842906a2) (w 0xd462a3811313e2 0xd6c25984990451 0xbe411e806d0a8e 0x2dec50344fb857e)) (q (w 0x16e088805a8d93 0x1b415f822703d9 0x101420485808223 0x1dfe24b84b283db) (w 0x2ce20d1c1ef0345 0x337a0f7c3610476 0xafc6db4b578f5e 0x2d9e55983a296bb)))) (q (q (q (w 0x10a25b6c3051179 0xbcc0234b73847e 0x27c450882d8808f 0x4f43ba87731566) (w 0x2df63bd89cc9423 0x25d25b9c11916e5 0x73a5cfc89308c6 0x25404b81c7161e)) (q (w 0x71e089879e812f 0x2c3e12d825d06e9 0x8561a589e70429 0x8544f386230b65) (w 0x389c1d14bc38d3e 0x2ad25edc0db03c6 0x2acc4f989f109f6 0x151c4ac87750ee6))) (q (q (w 0x332448b44fb8226 0xc040cc4bdd8446 0x2fd62b08d748333 0x361a13bcc3d04ed) (w 0x4345084bf786de 0x27a610789e89423 0x2562358c6b11ab9 0x17a44ba43eb87d6)) (q (w 0x1dca2fec5fd12f6 0x15ac7094bff8852 0x31561578c3c9847 0x31861b181191239) (w 0x21e057827f010d 0x12c213fc2b104c9 0xfca158c39f0742 0x20d447f439f80e2)))))))) (q (q (q (q (q (q (q (w 0x196032815098d3 0x18361588e4d0c19 0x272a06cc05d01b1 0xfc3d34c6d9976) (w 0x352a258c4b10966 0x343a63ac3570592 0x7ec2d54ca7822a 0x1eb41e3874e83f7)) (q (w 0x11ac23b8008878f 0x2cfe2b58b3e9963 0x241a65dcced10a9 0x1ed2662c9130bea) (w 0x135c7084cdf8e52 0x33f639f8d7a99db 0x3582687c67f0991 0x6bc09e4d118412))) (q (q (w 0x33641d241a98352 0x349e58b84a69a33 0x371269cc0e30279 0x107430f4d3f8476) (w 0x34fc11782f89aab 0x359615f80cf01be 0x35ce34186891805 0x148c16c8af10dc1)) (q (w 0x34ca370c32f01ce 0xcdc4144d338aaa 0x311c5d381311af7 0xf460689d48263) (w 0x5e461f4d8391ee 0x15bc6a2417981ce 0x2fce14d8bf2987f 0x1b6c0c48619192d)))) (q (q (q (w 0x145414a86df094e 0x249a0c4c6c30922 0x65c0be42958e3a 0x65e0da80c3062a) (w 0xa0c13e81950071 0xfa41f683a704ba 0x19e426480c50c52 0x6d40cb86ef0de2)) (q (w 0x14945c140398186 0xe4131817c836b 0x149448042638186 0x26342f7898484fb) (w 0x19e421243e9807a 0x12042d48263099a 0x126c51f82090b4a 0x16a4367840907d2))) (q (q (w 0x14942d28481036a 0x132c00583da84c7 0x5f618a819702fa 0x5f437786790635) (w 0x314061812c82fb 0x28fc0be86a9063e 0x6d4367840f0936 0x30e29285a90412)) (q (w 0x30c4c285f512dd 0x5f6131827d007a 0x1a64377837f148d 0x30c4c786cf0a4a) (w 0x5f401e85250b52 0x120434c84248187 0x35a453289ec832f 0x1bbc1928a9f1282))))) (q (q (q (q (w 0xa5426689d70cf2 0x126c51f850f0072 0x249445c88f7131e 0x103c0618481032e) (w 0x16942d486cf0812 0x5f401e81b50a4a 0x1bc201cc5251202 0x24d2061c6230696)) (q (w 0xf44c7417d807a 0x6d61c186f0832f 0x13542d786b31572 0x26e44be8455079e) (w 0x304c2f185f9139e 0x3452131c737135a 0x362213ec4d50aca 0x31745f0431580be))) (q (q (w 0x4c0048ad3074a 0x167a18dc4d5001e 0x2dec4d58621036a 0x17ec2fb831b0a56) (w 0x56a0dac4d50e6e 0x369a07fc0ff00ea 0x1a442ed431b97e6 0x13221f4c6a90992)) (q (w 0x1a9c16943ed8d22 0xc6c1f485fc85a7 0x15942d68443088e 0x48407f8009176e) (w 0x83c39b8d21024e 0x1494297852b09b2 0x110c00783da81ff 0x38f42ff83068637)))) (q (q (q (w 0x1096292852b07d3 0xc142128bb70bf9 0x3fc26c820f0e6e 0x3fc18284248a5f) (w 0x1a440938cb681ff 0x15941ea84c90996 0x136429786a901fe 0x157c5d2826281ff)) (q (w 0x1cdc10784d90b52 0x14be34c8d9284c7 0x3fc131c85104c5 0x1096238842481ff) (w 0x83c2d6856507d1 0x14ac39b852f09b2 0x109407f43e98a4a 0xfa413187370a5e))) (q (q (w 0x15946c840ff84c6 0x1cdc57080fe84c7 0xfa633c8a3081ff 0x343a212c55f0071) (w 0x10440da44718cf2 0x13642128b7b10b6 0x14bc10780ff04fa 0x178c3f440ff8e6e)) (q (w 0x14962b4812c836b 0x13543548a730992 0xfc42408ad28b3f 0x1cdc26a84250bca) (w 0x167e07f859f105a 0x1a8c2648525099d 0xe94206859f10b6 0x13542128c5d01fe)))))) (q (q (q (q (q (w 0x2dbc67b440d8e6e 0x298400785650a4b 0x109462e840d0b3f 0x4b2206c73709aa) (w 0x104413e84d103fa 0x167c1d445f5801a 0x3fc2fa8c5d081a 0x103639b84d5084a)) (q (w 0xf4426a80450841 0x17d63418c588b3f 0x17d41f48aa30dd5 0x14ac1e8859f0d66) (w 0xf4626a873708ea 0x2f4c4f6826d0585 0x1ef43e08ab30f1e 0x32e442182bf1ad2))) (q (q (w 0x5410e810b06c6 0x1f6440e88e7108e 0x3ec1e884071062 0x7f410882090a7a) (w 0x14ac5bd84750b4a 0x1b439b840d0826 0x2400ac4d501fe 0xc096426d8026)) (q (w 0x160a206c01507a3 0x140626584cf0a02 0x3840a1801d0959 0x209c533882f0efa) (w 0x191c1ea88da8b3f 0x121415b80b28c47 0x1a9c2b3860e8c53 0x50c01d8c568c1f)))) (q (q (q (w 0x2502367cd09027a 0x47c42346eb860a 0x1bbe038806f1102 0x12aa3c7c34b1465) (w 0xb5a255c6d10676 0xea426442d7865a 0x1b1443943a9874e 0x147c19586df0d8b)) (q (w 0x1b1636386c48da3 0x2eb2358c2bf0d61 0x207629187d98922 0x175a418cb911265) (w 0x1aa41e7821f0446 0x15c46ed48439216 0x12fc68c48478aee 0x1aa42cc84dd07e2))) (q (q (w 0xd1407d48e7879e 0x87c00683d881f7 0x53c2ac42238446 0xb4e2b382d2829f) (w 0x371a1ecc52d1551 0x1254253455981ae 0x20662f688189203 0x134a518c5e31001)) (q (w 0x1c4c346864107b6 0x289a51fc6a70e22 0x2aa61828a9f8e76 0x23fc1a3869d18d1) (w 0x24842ee88009573 0x22842f589251552 0x2064008800d000e 0x206600680070022))))) (q (q (q (q (w 0x1632570c5f31001 0xd6c66943bb8776 0x2fce1b088729707 0x2ae647f82ff1571) (w 0x215c53389fb177d 0x316628c8bbf8d5a 0x2b82634c345025d 0x32e600680070022)) (q (w 0x2ed2669cbe309e9 0x108c2d44cf783fa 0xbfc07a8b289a1f 0x1322594c21d1142) (w 0x314a68cc6a309ae 0xa7c3264c5398e6 0x92639c5d70ba2 0x18c6c54d21895e))) (q (q (w 0xe4c55883989a8b 0x36260ee8d389b0f 0x291a6c5c5190b19 0x139c56d4d8f89be) (w 0x364e3508cb69b23 0x12444ac84bb1369 0x156e11d855a936b 0x296a6d2c55f0189)) (q (w 0x1c7401c4a5b841e 0x1cfc2438d9c8073 0x36ae085879e9b3b 0x2b826e2c6911211) (w 0x4c6e3cad30012 0x1584530c47514c2 0x1c8c2d482170b5e 0x334c4f64dc989c2)))) (q (q (q (w 0x38c5084dd38922 0x37561e68ce09423 0x377655989fb1bbd 0x19a20bcc32f02f1) (w 0x14644ec4ddf8e76 0x8fc2dc4de5807a 0xfae15f83ea9bcf 0x132a6f8c573063d)) (q (w 0x32da701c44b089e 0xf5458546e78dce 0x13fc0c24b0b8d52 0x13fe1948d3e830b) (w 0x1b8a3d3c43b0f4d 0x119a706c3310c32 0x119e2cb8591086e 0xc7a2c8c5491c51))) (q (q (w 0x1ce42d24e138abe 0x137c2c24e1f88de 0x2f861e78be09c47 0x26b2713c4db14b1) (w 0x1c9c65a4e2d8d32 0x175441585969c67 0x1894717482b8a32 0x4262a381089c5f)) (q (w 0x317662e83cb0011 0x31cc20284471ba9 0x136c25e4c738ba2 0x22244a08a970d46) (w 0x108c6ed44bd82fa 0x2a5e27e84451113 0x27c46d08c01096d 0x17b449d4c018226))))))) (q (q (q (q (q (q (w 0x2e1630a8b849bab 0xa7271dc2a50149 0x287e36189e1143e 0x1ad257ecafd0e1d) (w 0xa8c1324e3d8d46 0x6f60de85ac9c7f 0x250c0be8e270979 0x11fc0bd417d9266)) (q (w 0x12f64ae893882f7 0x376a0becb9102f9 0x1ad24aec46f08f6 0x14b46ed4a8f951e) (w 0x2c9c6e785a89c83 0x157c4ae4dcf976e 0x5f2722c5a90b5e 0x31fa723c8c50a46))) (q (q (w 0x257467b88e303aa 0x1a8c5d288a31c26 0x2e940a088a292bb 0x238c44f88849c27) (w 0x384c0e981d503c2 0x2e94451895d0202 0x39142af8e40913f 0x25761048bb71b9e)) (q (w 0x227c3ba8a670979 0x228c031895d118a 0x12f64ae8e47174a 0x16b46b084431111) (w 0x1b4c68c86b906f6 0x1c4c3868a090cf6 0x3322444c73d0ace 0x2c9444fcd470cfa)))) (q (q (q (w 0x1d5a4aec7231272 0x19441e78c730cfa 0x1abc351893309c2 0x2c962f4893a8eaf) (w 0x257423880c51a15 0x159c4998ced0cfe 0x31626b86a31112 0x222633e86111725)) (q (w 0x238a062c0c51272 0x25761ab836f1af2 0x31626b80c51c21 0x24ea25ec4bd1265) (w 0x17b449948c39186 0x19a41408e3e9727 0x193a140c3130cd6 0x24e2676c661055e))) (q (q (w 0x1b0c41389fb053a 0x151c60a4d0b82fa 0x14642488ce89a33 0xd24433888499d3) (w 0x30d446281d303be 0x279c47181191ac6 0x33a26b0c8ff06de 0x228c4628c4f03c6)) (q (w 0x35845c688e29b9f 0x14644518dcf1256 0x2c9449f4b8d8922 0xdb438786490c86) (w 0x2c9633d87250d3e 0x1c940be8b8d126d 0x24d447f8b250672 0x238c18a8884971b))))) (q (q (q (q (w 0x2e341048c3f10ce 0x1c944f188170efa 0x250447f8b250672 0xc5649a88a30226) (w 0x20a45c6c5f3127d 0x1c4449b836916c6 0x1a7c18a853d1c0e 0x2c9449c867b0e4a)) (q (w 0xc5647f8941126a 0x238c0ef81191869 0x381c28c888506de 0x80449b88670726) (w 0x2c9419c8315174a 0x5f447f867b0922 0xc5649a89410e4a 0x2c9624885191255))) (q (q (w 0x1464597cb2f0b19 0x1a7c18a86b696c7 0x242218ac9410e4a 0xe5260cc69f1832) (w 0x17cc49c4c3f8672 0xb161628d3e9ac3 0x15ac2b08e410b5d 0x15ae27086850902)) (q (w 0x227c3458c331bbd 0x24ec664863b0ce6 0x8242b589330bda 0x2504392869f11fe) (w 0x67a2b5cd61127e 0x1604141837b0a0a 0x198c60c8a97088a 0x337c6ef88c11856)))) (q (q (q (w 0x23fc31d83170ce6 0x24dc392817d0db2 0x1e7c7038bfe8b03 0x11dc6ed88850da6) (w 0x44c4a0846b090a 0xae43218c3e952f 0x1e7c4ae88850e1e 0x10a440b87731756)) (q (w 0x44c47f8e0713c6 0x8fc49b869f0e4a 0x24fc2b585811276 0xc1445189351ac2) (w 0x2dda4aec941062a 0x19a46ed86431c5e 0x1b5436988290382 0x1dcc72846d591fe))) (q (q (w 0x381c4ae8429040a 0x8fc4998a970daa 0x24dc2c0893b0bda 0x44c6b0893f0ad6) (w 0x24d418a83051146 0xcd218ac9410e4a 0x18ec6ea456b8af6 0x18c1aa83570e1e)) (q (w 0x31449b81dd0e4a 0xc542b588e30216 0xd5647f89410d3e 0x136c2c0c89f1185) (w 0xc5439283551266 0x1d4c42343559282 0x23fc31d83170ce6 0x1b5606289370e4a)))))) (q (q (w 0x19ec5c984db19f5 0x1b5449d823f06aa 0x38da1aac941062a 0x1bac6c748479252) (w 0x250439283551146 0x8044234315862a 0x211e6b0893e86ab 0x8941424315862a)) (w 0x24cc26d8a46844b 0xa164a087251722 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,76776124611458376775385220),(18,99512312578073),(23,56825601668094157741260933),(24,1400689311489990687),(25,9445872497403912192181),(26,972888033719394440),(28,9408979012007554146520),(30,2072663),(32,6937351638104046678688929251737604),(35,77380661434358721370972322),(38,8523368657784785150088),(43,60755828093969965861945479),(45,1261055726567235591),(50,55616491349509745386070151),(51,62871559003799854343397511),(54,67),(60,76473450326595713371463825),(65,62871706577752443885592712),(66,4686035998004511760409),(67,515044718533180521813973803150),(69,389300641935207681905832873525591345864708),(70,38365811920806453636391324482660539411576364630033),(72,1148550411634450594),(75,345764107516461582118808967110381446242440),(76,6862963503626974257287),(77,633902378359595187678180262094),(78,4686035996358868656201),(80,131401304367238),(86,1135043453593067613),(88,860289795288826018),(92,9445818460256972906630),(94,130869245464505973024653331),(95,9076770979995400183955),(96,9187518998432538239112),(97,1153060609002799277),(98,9408960997608574582836),(99,9187451412548800397460),(102,1130537659439448245),(105,124824616379946375282081811),(108,1261025489796145157),(117,15717068780756244143063044),(125,6973684494967648698500),(127,139103322169497),(129,14647975838707079176217),(131,1062190941012775684812910567445),(132,38388006895682650913603616),(136,6287809446716622969688732872097796),(141,423386199231971335),(149,633902378359608698477062373582),(151,1121499673456427156),(152,633898146196610077173537308831),(155,68009493665100585403318407),(163,10201391128),(164,140754200305817),(167,2150173131189928875084353894891550),(169,32039854985041848588976134),(175,1148557009912176828),(176,3726665689086615035924),(177,1153022670414536765),(178,11363649242107861958661),(180,14499546197790021615643),(185,12550709380),(186,136905372663961),(187,1085494517682479270),(188,562995036955230237),(189,9445872508949925068945),(190,136901278269492),(191,9445854480257496055989),(193,9150125549145909796889),(194,995397782834733202),(196,4683673777383916682584719414083894590895980590),(197,314474553079768619037713752093),(202,837758051981418645),(203,139104865665144),(204,9445872513350589153461),(208,67405731857672160349945996),(209,626464157218677831915835392145),(212,10330604557878645956628),(216,28412044382406501225152534),(218,119860593524839),(219,9445854489054595850375),(220,1153060606586691772),(221,1121530463808921815),(222,633893310382795284248010154135),(223,140754200354997),(224,9445881516149314232496),(227,1261061227816362001),(228,2555846082063747991168796903096350),(232,1148554810352263352),(246,1008928926440464542),(247,170432825565231),(253,77379554490089513994674321),(265,1391626030229389320),(266,9408979023553701060770),(267,9445746396616225054880),(268,5192923331761572848947962339328160),(269,9445854496202428260553),(272,1098979476296196244),(273,1108012516289085603),(274,6936768500366360551461),(276,422001312835929896857198038918993977425926),(279,1787965337627713540),(280,30225949719762040749342724),(281,10773348927599370608644),(283,11544076420),(288,1873550777609060432),(289,140204444418201),(290,15436464295),(291,15436406918),(295,10201538584),(300,37480611392548597035008028),(304,12986944727638283100177),(305,77379554463065167384281233),(306,102266259734690),(308,1711436584051941421),(309,16644964472),(310,628950012817080541043446350025),(313,11879620740),(315,77380587606848379209236642),(316,9002839869819446263940),(317,1351821),(318,9445746393866841956512),(319,8892168410377017901201),(320,77380144722833533723607202),(322,9408807852678906314804),(330,631425893449107672498691563726),(334,14020088513050473963612),(341,1585335794821480480),(344,188022797295683),(349,534855084371945943980223701127),(352,1387141674538803220),(353,389300641935232441916208542080267184160785),(354,32038969419713175659626500),(359,9187325324955051303060),(361,1148557009174143191),(363,1387177408264028205),(370,846777897163456660),(375,41210611658977563339685249353798311952),(377,1148557008704086178),(382,1396172513494843414),(387,981897982156275784),(388,15385395272484083482706),(391,1270082716897075218),(392,130870721258093759498174490),(394,1148516871563051060),(395,9408961006405741690977),(396,38388006918203397829607477),(397,8486484173537817460935),(398,69824827269151),(399,9076798003793396162710),(400,2547833),(405,1711436584052023325),(410,77078097884006441846825117),(412,103915527094429),(415,139100771778741),(416,5192923329948073348981885446127773),(423,42540468488705584409124457709483319453),(424,15238051006223510855705),(425,67628085788694),(426,77380661123572958384857241),(440,77077212197062438848536726),(441,77380661294709194334920854),(453,66526762426393),(461,8892344072204908527752),(462,262473514794756239832910438404),(463,65289669010057028514816145),(465,1387164214124494868),(466,887298196832829572),(467,896305396087570564),(468,609133602681357510002217107588),(469,124804368744580),(471,1873550772977958929),(473,1842008533156143110),(476,11953940561512800755716),(477,3579091739247529984020),(478,13691822212),(480,77380144799411770624311449),(482,9335137992515777699993),(483,17614360247762339142214889415664353284),(484,12027736546106405347334),(488,711652314142883973),(492,68010268680581851062206621),(493,1035941177416278150),(494,1035950524204638342),(496,17046683769),(499,9445881516150320652447),(500,1153060609405583580),(501,3210062260737734287380),(502,9076820523440800456902),(513,14093884496544566591535),(515,923326993851793540),(517,1085491219885858953),(518,5152358504997413048686683689771154),(520,119860593524899),(523,11363685274753373192237),(528,972890232944377992),(530,9445872500154771898583),(532,1860038328989302806),(537,69824827244575),(538,1108012517093851207),(544,124825649582289029129879566),(552,65289410679057909309161607),(554,9150670547930928717944),(558,1585329197751574560),(563,7140240110045289796707033200984080),(566,572004986935099423),(568,1103503968993730758),(569,8892371093253319286929),(572,10404391531424638009371),(574,67078330015797),(581,1080987069898621072),(582,130857387475110),(591,1139547611097522360),(592,131955757334601),(594,9371954918370355814558),(597,9334908288042517389459),(600,56826647007791321735487001621160362056),(605,2793753),(606,5192913425520474387417703602618420),(607,9076770979996205637767),(608,1751936540138848260),(610,42540367064262750699290301648612876445),(613,999917878962077846),(616,1013428127551529110),(630,5172640921552424890714416912859160),(631,71636972226331059244212378),(632,186923352809492),(633,12986944727088527310875),(634,1540278906820018201),(635,66497856775238581711151237),(636,1878030185027371028),(637,314468810091766581100472901652),(639,2535563663694314068745031096877060),(640,5152341173534668555024111376777366),(641,9187586568369598824601),(643,186925366124611),(644,5030592243528124991264520429289620),(647,1040455223679312073),(658,4503229787095079687060865711923332),(663,1153060609539629209),(664,1139547610023649464),(665,981902380337037398),(667,138553499295900),(669,1697910392141611040),(673,12986944727639021322271),(681,1261083213888143380),(684,1787965339506745350),(685,17614218290707897049534109230584660007),(693,77078097884002593556127901),(694,9150598493085333971064),(702,9408956492908697215096),(704,77380661416342671915909172),(706,1121531561642467481),(712,2555846082668395372912200869314599),(714,1148555360443572383),(716,1040449724912705683),(719,1589821248144351237),(721,56826302716434799616319641),(728,4685644149102332813320),(729,1148557009912430780),(730,1884387),(732,170427859386390),(735,60755311558116503454924933),(737,122408425186410819356295234),(739,12618072902607129206866),(742,68010194889103605864071327),(743,563003283762225172),(746,1711554783766782029),(748,77078356160951918754439330),(751,15436374137),(762,1130522268155822230),(766,16108011720),(768,1261055726097432583),(773,15201058422391413899296),(774,15090976935049859096580),(775,1148557008301646014),(776,1121523315976626377),(781,9445818437715709124753),(783,13429734148748914294828),(785,1148544913740849359),(787,1153060607593439420),(788,72845197002109745213046920),(789,138554371571884),(791,314470926228392185669124931588),(794,60755311558114304230326407),(795,7969822193993922060423),(796,154487692648470),(802,119688342092277903713206338),(805,77078171666480789948981368),(806,1144046262788145326),(807,1144045712428351662),(809,4686036006804564664340),(810,77380144799410671112683673),(812,15033376864),(822,37782916805584028181168148),(825,1148550411634221218),(827,1927607717301207090),(834,9187564039927510933664),(835,170434436251698),(855,131953475526708),(856,3210012724991264759828),(857,1067471872902897862),(862,68723033915421),(866,37783470270965980770877486),(868,42540427871885943911050497455595651096),(871,6896712543703828633560620225208340),(872,63140865380791356107833936900438474781),(874,77078208564475835463401524),(875,103915996954786),(880,4612235516959112183837),(882,436899747228540957),(883,1108012517094375575),(884,3911083585281550499844),(885,833264897378680884),(887,60754167819440540424060944),(888,1153060608667254972),(889,30830486416546749686530052),(890,12618009843414641926169),(892,9445881521099398504638),(893,562982942192934932),(896,16643981415),(898,1589810802783887380),(905,1153061708313116862),(906,138551887888453),(909,1148557009375518910),(929,77078097771412606093090966),(930,1396185706023608345),(931,1769950938648330244),(932,1711436584052219964),(933,13422338053),(934,124824616366432827151122451),(935,1823994134176776196),(936,1842008532686258180),(937,1153054011731583152),(938,1878069772278399068),(939,5152348606011160993127431624597556),(940,1751958533056086060),(941,154484739457046),(942,3547445),(943,1265538985632194585),(945,8228216240753963761694),(946,77380144862470411006738592),(947,3547409),(948,1769972931565568044),(949,15827450544176243048456),(950,65289927187903518518485139),(951,3468379716618840883220),(955,3449113),(956,11474018942780788867080),(957,3514649),(958,3547417),(959,1540282755714834454),(962,3318043),(964,3514653),(967,1139515721770090655),(968,3547423),(971,3318049),(972,3252517),(974,3350821),(975,1261061223655587857),(976,139104395829405),(977,3547433),(978,462804790350093479192495440965841130143748),(979,262474119442187531080121769990),(980,1783483730447679532),(981,126035128804232467466305562),(982,1819512527466643500),(983,1842030525603495980),(985,138551887888497),(986,9445868005352512290988),(988,8523404687681248616600),(989,62870636653085369849487502),(991,3449143),(993,77378263046846124922241169),(994,1261055726097432584),(995,3394480150333721124889),(997,77077322882042025806602388),(998,20936679728645148995786486499189506052),(999,3187007),(1004,3394592740324002676756),(1005,3252549),(1007,3219781),(1008,3252551),(1009,277331515718200808123054522372),(1012,119860593524836),(1013,3285319),(1015,27808245658989524815085576),(1016,1531277204183556121),(1017,3318097),(1018,1878068121400131634),(1019,14610298737421724516418),(1020,1261055727976579097),(1021,1945622115810689074),(1022,3318111),(1023,9445561727587401851025),(1024,80273342496868),(1026,229256563433501),(1027,1878069770600349756),(1028,38386973855493775927328800),(1030,616568192026378310131313221654),(1032,1531292598621413396),(1033,12618969113984703447062),(1034,1531292598621413401),(1036,10939588632),(1037,1135026966690889852),(1038,37782141740557119843909652),(1039,170430141087763),(1040,1080944183911415920),(1041,14362288214),(1044,132503634845858),(1045,114860497212376374477168672),(1046,1035908187637710950),(1048,13423247412),(1049,1008886589873487968),(1050,1098981675520925859),(1053,56494461720635688689772794329711550525),(1055,9445881522749001547966),(1056,2271904730338006202848682145497134),(1057,127007083225174),(1058,136355548954697),(1059,16107601972),(1060,14020088513050473963580),(1061,69823657410009289765077124),(1062,77078356151913381941715097),(1063,8892371098750474723463),(1064,1638521),(1065,9002839869819446263945),(1068,563017031751532604),(1069,1117012568181407864),(1072,77380440032890290698977332),(1073,14130777969297078075414),(1075,77380661141591754940874897),(1076,1130525566757953671),(1080,1589840495638331486),(1081,309519165997544756919495245870),(1086,109961364504585),(1087,711654512695975969),(1089,983027757818548728225922727940),(1091,1144046262788145329),(1092,75264672143991216689422388),(1103,9445881520549642690776),(1106,9335174024611331768473),(1107,139654083887225),(1114,169331569106964),(1120,9408924949017728925853),(1121,15436513332),(1124,139651399532665),(1133,1148548762367180998),(1135,8523364151435908554902),(1136,572004983512473625),(1138,1148550411634393254),(1139,571993285661219343514167689369),(1150,77380144799411771630887057),(1152,186923150901267),(1153,109961766969374),(1154,1148550408748392593),(1156,1121527164602957921),(1158,9187577554024458166456),(1160,9187491976835109216406),(1162,1148555360644874399),(1164,77380587620358626188132533),(1165,3210012724991264808980),(1166,572008835561537558),(1167,1884281),(1169,1153058408234393753),(1171,633902378470248625024578281678),(1173,3579082729299630088217),(1176,131956428709984),(1188,9002857885867424759941),(1189,314468809833471633322033012780),(1190,1098981675722277045),(1192,1139547610426384585),(1194,120958427046041),(1195,4686036004055785652256),(1196,1261055729318699028),(1197,115465033918169381509677135),(1200,436893148883689497),(1202,1116972980930379896),(1203,4686036005155297280032),(1204,1148557009912316094),(1205,1139543212715376797),(1206,1135033556780458077),(1212,12080586804),(1221,68727597654076),(1229,62871559003799853940744334),(1236,1008925626965622871),(1242,454911396019380244),(1248,1261021641035644935),(1250,14462814841979846115358),(1251,208924121587804),(1252,136355548954727),(1254,1261061223655571473),(1261,12618036868861838114889),(1262,4169401061500937994257),(1263,1720444885033271358),(1264,1720444885033271327),(1265,188022797295638),(1266,66527231909908),(1267,140200551743650),(1268,9408852908468805959833),(1269,1387141674538803225),(1270,169328817643545),(1271,9408812373322977894598),(1272,3383639),(1273,3383607),(1274,9261364504478491115668),(1275,279252316102795286),(1276,1720444885033295903),(1277,3416445),(1278,37782916796576829731733536),(1279,37783433354953239219109968),(1280,1842008535035191302),(1281,37783433323428041827393568),(1282,6287861445940965769256792995545094),(1283,981897982155882520),(1284,1153061708313116883),(1285,98966516703367),(1286,1589840493758890006),(1287,37783433323425292242985020),(1288,28412966764657727915679769),(1289,170428463489046),(1290,1396163717401845791),(1291,186923151450132),(1292,9408839395470833500310),(1293,169328817643540),(1294,3383679),(1295,38388006967745193223880735),(1296,38388007008273741445054524),(1297,38388006873161902319960095),(1298,436886549196644360),(1299,1153058407294894233),(1300,8523538463),(1301,11363464594523139842073),(1302,134702322122872),(1303,141303955292256),(1304,80273342496871),(1305,105014904504479),(1306,7969822189595405762696),(1307,977365239832772680),(1308,977347096280104984),(1309,572025880273862718),(1310,9408979022453518598306),(1311,42540468476322859470383818767812706438),(1312,1116981226327769118),(1313,2531613),(1314,12987070831177568067609),(1315,140754200232120),(1316,636364051308962899783836639368),(1317,88520954478622),(1318,136351858229301),(1319,140204712886453),(1320,88517128732700),(1321,1139547611433017497),(1322,1724926490199891999),(1323,1860053722890649650),(1324,1139547611097399511),(1325,9408852909568586088601),(1326,3449141),(1327,64987179143083960426365063),(1328,8855450585157538005193),(1329,141295700902008),(1330,2548021),(1331,3416405),(1332,3579091739247664300052),(1333,15200554017583746646048),(1334,1866130252360779871084523250941964),(1335,29319919527919614859722784),(1336,3514721),(1337,8523368657784919367830),(1338,1013429776953188485),(1339,3449173),(1340,227805752716839498075793948684),(1341,77380107721253495675682832),(1342,115465033918161135642271766),(1343,11879637126),(1344,1387137825643855877),(1345,8191327264457543041159),(1346,1112492474403037332),(1347,8006697660043565269044),(1348,9408924946269285400736),(1349,900805697582202901),(1350,136905774579798),(1351,9445854497300932427828),(1352,262470492037476332793191841836),(1353,1531292598285869076),(1354,633899052559005454059132600392),(1356,1103491867922202676),(1357,7933005284632488460420),(1358,423386197084389398),(1359,1121528811856789657),(1360,9445881484811152122009),(1361,9076901584935490994326),(1362,2531449),(1363,66524010545172),(1364,136905372541081),(1365,1878069772278227021),(1366,77379554490089513994674333),(1367,314474552489441286233616810015),(1368,105015844151461),(1369,3416373),(1370,1860038328989499417),(1371,1144031963700273247),(1372,139099160911924),(1373,900818891990171669),(1374,3025572302003441532948),(1375,977365239832690760),(1376,3579082725450399875092),(1377,131951596871704),(1378,1035913683047718933),(1379,3514709),(1380,85768618287125),(1381,2793593),(1382,136904298922168),(1383,9408852905719624155286),(1384,1720444883154198590),(1385,1080983771162443888),(1386,77380587521269540660576461),(1387,38387896215219308503482400),(1388,1148538315999994054),(1389,1148554810553467064),(1390,77380661308242536426627225),(1391,14020097521897922011165),(1392,80273342496881),(1393,77379554463061318557016224),(1394,972877035851686024),(1395,703187724824897537175839735820),(1396,1035913686403563541),(1397,15790975927630359339028),(1398,10604191774),(1399,12987016787981905764384),(1400,3121461),(1401,37783433305389451108917273),(1402,126458870571104),(1403,1391681012522254396),(1404,14020088513049064284205),(1405,1540300898059345990),(1406,5192928283521803777437659924005008),(1407,106389051217826614903808017),(1408,65289410679057909309161617),(1409,38388007008281438160666684),(1410,17114800309),(1411,169328817643556),(1412,1121520016703291573),(1413,8523409190731657134287),(1414,65289410679057909577621637),(1415,139650795937950),(1416,9076811514592278274246),(1417,5030592243527534587363922174705809),(1418,37783433305389451108974621),(1419,1387154318989631508),(1420,3449175),(1421,38388006967746292936794137),(1422,9445881522749001547998),(1423,3137847),(1424,4686022485557972975654),(1425,132506654630014),(1426,563003285573984281),(1427,77380144799411770892746909),(1428,99516742344728),(1429,11678310534),(1430,1878069772278267964),(1431,37783433305411993916276796),(1432,37783433305410893599178784),(1433,1153060608063275196),(1434,131951865307164),(1435,1139531116677685405),(1436,170428463489062),(1437,1153025970023145505),(1438,209463274037270),(1439,9408920465212465315952),(1440,1711437685778645084),(1441,3514711),(1442,2810167),(1443,1531277205123276829),(1444,725165861870223384),(1445,140754200477877),(1446,4686035998005317124127),(1447,10201145368),(1448,13423018008),(1449,9445872472663491076253),(1450,2251609936497299083896645445173292),(1451,277332120402588641210264829996),(1452,140754200232089),(1453,77380661420849020926410911),(1454,169331569164341),(1455,37783433305411993916112928),(1456,131957301944485),(1457,4612235510914549940284),(1458,1153054011731607725),(1459,1878056573507878932),(1460,1544788004811014176),(1461,604180027954741832651149353093),(1462,1144051206965936152),(1463,999917878961578119),(1464,170430141186055),(1465,1860043277261791263),(1466,9445868005352512553164),(1467,1148555905367113890),(1468,3468379744108309430294),(1469,77380587521266241387438240),(1470,1932097568133775377),(1471,67102393593621030745907350),(1472,9445561724838622781597),(1473,210015244632123),(1474,37783433377473436244918345),(1475,98966515687445),(1476,3468379733113394372630),(1477,563000534983155732),(1478,131953475756084),(1479,1787965337157812228),(1480,12080193588),(1482,186923151155220),(1483,153933775577095),(1484,117653515968549),(1485,4685909894469454970900),(1486,117661166772310),(1487,8486403073003550941265),(1488,1966280),(1489,14020088513049064480837),(1490,16711950489),(1491,77380144632757691073429663),(1492,968373436022988947),(1493,3547447),(1494,3394570222325865824276),(1495,66497856896837421320347788),(1496,169328347742233),(1497,1711498158918287452),(1498,77379554463065167451390111),(1499,77380144799408473029337248),(1500,139654084493438),(1501,77379554463061318959366301),(1502,4612235516961729691668),(1503,563016481123303444),(1504,1855551773201891348),(1505,9408979025202968518818),(1506,1157562001888608368),(1507,1966153),(1508,77379554476576516559077533),(1509,1531283803468431442),(1510,9076766467046702309459),(1511,77378631981727593072410640),(1512,8265145769249180598430),(1513,1387137825643986969),(1514,17047289982),(1515,136905640345637),(1516,571986291881926681),(1517,30528955852337956302037014),(1518,1148554810351706214),(1519,15385147558008279416877),(1520,72846304040972139433107652),(1521,2810165),(1522,1396149971895705625),(1523,609138438938087789090121859094),(1524,36875853429412795251048468),(1525,7969822190145161576581),(1526,1535756613347213337),(1527,1134992876326625373),(1528,154487558389780),(1529,2576175538829759688598220408610874),(1530,77380661420846272550281435),(1531,1153061708514320543),(1532,16912449609),(1533,9445579743635178774673),(1534,16913072252),(1536,124830667713750492433276953),(1537,75564874335441879278280861),(1538,846777897163235461),(1539,15436677241),(1540,4219236426773901261026380756336772),(1541,136347495505989),(1542,69827377684511),(1543,841874186793285181288087486546),(1544,1108012517093875847),(1545,2031729),(1546,423388948346355732),(1547,4685887373718780583956),(1548,77380661416341023655182433),(1549,1022418282630906004),(1550,77380661420849018577494191),(1551,4686035995259021262879),(1552,1966201),(1553,1148557008704381135),(1554,77380144848943668803264672),(1555,9408852906269715513494),(1556,1080950779504418839),(1557,9408924948467973087389),(1558,1697904893777846279),(1559,117658348609669),(1560,66497856797758229383905413),(1562,29319919527919614859411478),(1563,102266460979345),(1564,6494006103054195196039),(1565,12544155305428878786569),(1566,139100905914530),(1568,1153058408905646264),(1569,633902378211998707192077582498),(1570,16107765881),(1571,9445818434416704594080),(1572,633902378211913112409670434975),(1573,7896021713497137275014),(1574,1121528813467541688),(1575,98966516727829),(1576,846777896827879487),(1577,8276094662233603991440653937803295),(1578,1139543209560907938),(1579,841831266974935051541877407748),(1580,563016481123344404),(1581,38085074311364760144543774),(1582,8043748802220925706402),(1583,1116994974048518160),(1584,69825297309727),(1585,1531283802864328724),(1586,12027736547755672788998),(1587,1878068121400131637),(1588,1121495824964231316),(1589,170430141284371),(1590,210023767433310),(1591,1585336894333083680),(1592,9445881522747390746814),(1593,628947897750357090496817995974),(1594,465521072037532844391377543231),(1595,77078171589914098054824056),(1596,5192928284428571947153069450952824),(1597,3394480150333721092116),(1598,140204712845471),(1599,1261025489930362888),(1600,9150292209824074612856),(1601,9408812373322977894601),(1602,9150589481488032718968),(1603,1531292599292977172),(1604,62871559003799854209179781),(1605,53199119357155448965939336),(1606,7932996253789706584092),(1607,1396149972701011993),(1608,1153061706366836926),(1609,1585335794821365792),(1610,14020097521898996146236),(1611,32038784983802034472189980),(1612,17614096554156082120650568836170743836),(1613,262463237744553761983627837444),(1614,208915598762076),(1615,7969961827575153287318),(1616,74356907868128919269482655),(1617,170980367065110),(1618,1148557009576886460),(1619,1787976885251268612),(1620,8523395679932775022793),(1621,9408979023553701462238),(1622,136905774579814),(1623,153933775577093),(1624,1085487370991116421),(1625,1697874653382606856),(1626,9445881516150924902576),(1627,1108012517094375558),(1628,1335409),(1629,1697926886695092286),(1630,15053020599040051101762),(1631,9445881516150925017278),(1632,1071983720075550921),(1633,108312969494662),(1634,13423108217),(1635,1008926177124515936),(1636,1148554810352263394),(1637,186923151482948),(1638,14093884496543492988990),(1639,1396149423549333526),(1640,1144011620587798544),(1641,1391660119116791833),(1642,1396143374825938969),(1643,38386973864497125548883990),(1644,972891882211819653),(1645,227056332455986),(1646,2271899778577775274351287710793772),(1648,972891882413170886),(1649,9408947495606255190178),(1650,16643981385),(1651,16644636792),(1652,4612122919274128080916),(1653,136352864600165),(1654,633902075796053849198806286513),(1655,1071983719337238694),(1656,210015244501051),(1657,9408961008054606307512),(1658,38387896273767753061204000),(1659,9445746394417134698655),(1660,1720444885033402462),(1662,8892344075504718577821),(1663,1144046262788169902),(1664,963857187447447575),(1665,7674638256168252850309),(1666,9408961008054606168217),(1667,9408947495606859612358),(1668,1531279404817391621),(1669,106696890870257491523633204),(1670,56826302738945650591973523),(1671,77379554490087315038904480),(1672,9187491980684071469213),(1673,136905372663992),(1674,77379554490087314904653984),(1675,77379554463060768935116959),(1676,4685909894469454577684),(1677,65289410679069454651039877),(1678,76472859954220312709824660),(1679,1540353673946349638),(1680,118209647484953),(1681,126454038568984),(1682,1724947384947671100),(1683,12545173129389287055380),(1684,1139547611432943800),(1685,63778253305456582278062212),(1686,65288783381672462371586183),(1687,77380144799410671112659097),(1688,9445746396616157954201),(1689,188025011888159),(1690,7969822190145161560199),(1691,309514329740872988338164072470),(1692,1261037034869563414),(1693,14610384314611744227394),(1694,1153058410180960440),(1695,32038969451238373051219972),(1696,3800484194429753286729),(1697,77380439942808952236343448),(1698,1261048031395127318),(1699,1153058410180960472),(1700,7969898762884168753285),(1701,57430913245237297223557265),(1702,85839452097665674579779604),(1703,1116978479696379925),(1704,9445818463006959935664),(1705,29319919527921814218211350),(1706,13429734148748914237484),(1707,77378189259869829949776020),(1708,1022421581635739802),(1709,9002961468658854166676),(1710,1396163717401845785),(1711,74357719596934552016502918),(1713,3579082729299630088221),(1714,8052884167513039545320817406713877),(1715,77380144799411771899830473),(1716,1396185707030241305),(1717,140204444418232),(1718,73751743860435318383739014),(1719,14093884498193632993367),(1720,1711437685778645052),(1721,9113547359708362563741),(1722,9445881521099398504670),(1723,572025878663061577),(1724,1396172513494687769),(1725,1085471426193268898),(1726,9076770979996205965462),(1727,66526628167748),(1728,8523368657784919343254),(1729,1116979577530286167),(1730,7969822189595405762708),(1731,9445579744736166846624),(1732,10330613559580342558742),(1733,1585335794821480528),(1734,3468379712770348843016),(1736,9408961008052995555481),(1737,1121523315976487046),(1738,1148555360645005502),(1739,1387177408666705956),(1740,65289927187891973176590483),(1741,229251731456025),(1742,1085491220020134033),(1743,9445881521099197178046),(1744,1860038328989302809),(1745,12618144956902162350105),(1746,74357239927539943622721671),(1747,11678310551),(1748,64986551926768805078007944),(1749,1261061224058265617),(1750,1711436585126035507),(1751,208915598770267),(1752,1112492474403037348),(1753,67707852686166665206702105),(1754,12987079838376689066064),(1755,1387164214594281522),(1756,1035941177416278159),(1757,262463237744553761984097738756),(1758,114859390407724804742823974),(1759,186925366075460),(1760,277331515939669825596911108140),(1761,119996218070688392208875524),(1762,1121527164602835041),(1763,8855419053362740609158),(1764,77078208559968937636864160),(1765,846776246755074196),(1766,88517128732696),(1768,1711436585125773363),(1769,391851654515171353),(1770,126455917387828),(1771,1148522921024987298),(1772,88521357164572),(1774,15385147558008749203492),(1776,1008905282778824725),(1777,8264848494286016135264),(1778,1143983581094977623),(1779,170431214952470),(1780,65288783381671362860073107),(1781,1144000077460652053),(1782,32947139568993738032529436),(1783,9150301217023463555192),(1784,9076784491345179041942),(1785,9150598491985956544632),(1786,77078171598925696362324088),(1787,188022998622239),(1788,1008928926910218396),(1789,770030744659466982855438155796),(1790,1860034480363323417),(1791,37782510900620224670908436),(1792,1157562008867946598),(1793,1076479072627450006),(1794,1013431426018943123),(1796,14093884496541143916583),(1797,1927609368179474524),(1798,14020088508101261893661),(1799,9150657026134043983974),(1802,9408956494009484279928),(1803,616567892894381771112538046560),(1804,27808319247782693950357521),(1805,628938223318164779278787076118),(1806,77380661429853468113625260),(1807,75264524615086170844102863),(1808,1932119558366347284),(1809,1121531561575358617),(1810,74961702832839809687953528),(1811,1139547611097391305),(1812,38085074311364760010285086),(1813,12987016787981905371153),(1814,139104663568484),(1816,68010231796101449700802584),(1817,9408924972110761820336),(1818,702645113142878232),(1820,136895909330968),(1821,1076473571243581574),(1822,1153058410180837591),(1825,37480611392548597034950684),(1829,3726656679138581430292),(1830,188022797295635),(1831,1148557009576755357),(1833,51682885410841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754795 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc4577845d0461 0x29dc53880d9172e 0x21ac43684950efa 0x147c36d8bbd10de) (w 0x1c141dc40d983c6 0x11643f289611926 0x12540f186e90ea2 0x43c11e875a88bb)) (q (w 0x722382c675172e 0x167c64982ab08b2 0x147c249870508ba 0x2bbc49941c983c6) (w 0x299c266882709b6 0x7246ff84a70202 0x1a3436080d90c2e 0x238c1b7857b0e22))) (q (q (w 0x1a7c37b893d125e 0x78c28f84af0e4a 0xc54627817d118a 0x24dc14283051146) (w 0x3662f98941018a 0x20bc70687af18a5 0xd7c3ba877d13f6 0x42c63d813d06b2)) (q (w 0x24f44978c4f01b2 0xc1445181e30a3e 0x24dc18a88c5050a 0x3164a0817d018a) (w 0x31449f86d51185 0x256449a40c59282 0x2054405877d018a 0x23144a0817d170e)))) (q (q (q (w 0x24cc0628935062a 0x1abc0e88dd481b3 0x24cc06c88a30dd6 0x44c40e40d99282) (w 0x24dc4518c4f03c6 0x5f406c84e109ce 0x24d418a88c51282 0x1c942c040d9818a)) (q (w 0x2eb20e4c0d91282 0x228c49a8491189e 0x11760e486ae850b 0x165447181d50509) (w 0x44c34f8315118a 0x2e9445180c5126a 0x108c29c45819282 0x74c29e8dc90b5a))) (q (q (w 0x1b4c1428c4f182a 0x1b6422e89330b02 0x36418a872502fa 0x31449a81130392) (w 0x148c4a08ba51146 0xc54462894102fa 0x78c14241c9926e 0x35ac18288a30226)) (q (w 0x24d406c81c90a3e 0x5f418a88c5018a 0x2c6440940c59282 0x35bc43d88771756) (w 0xae424286690c5a 0x24fc3b9879f110a 0x24ec11f85e91b42 0x25142a3817d1a8e))))) (q (q (q (q (w 0xc144518113018a 0x1cec42340d99282 0x3664a080d90393 0x5f406c8d771265) (w 0x3664a080c5128a 0x1b6c36f861d192d 0x41c1ad836110da 0x61c28c8c15123a)) (q (w 0x44c06c880d1272 0x5f4361893d0a8e 0x25144a083051146 0xd8464b40d9818a) (w 0x33b4335428586b6 0x24cc44486b4862b 0x24d4351873b1722 0x24e45c6894101b2))) (q (q (w 0x25040e48a4681b3 0x18fc3da40d981b2 0x277a0e4c3390692 0xabc19c445d90c6) (w 0x2e040f88581974e 0x1b7c192861a8b3f 0xd5c0f3886d110a 0x305448e8c35020e)) (q (w 0x124449588e30226 0x146445189350a8e 0x2e444998a8709b6 0x2514361893d0e76) (w 0x3644a0817d018a 0x2cf2357c6af0dab 0x24d436d85470226 0x2a1c26d85191146)))) (q (q (q (w 0x24bc43986af1266 0x3644a0817d0d86 0xd841ad86d5127e 0x622357c0c5128a) (w 0x203c58c886d14ce 0x44c60a89e3020e 0x2a1c26d88a3126a 0x342c2c684611266)) (q (w 0x5f449e85110a82 0x6261b0835b1282 0x33e443c8a711b15 0x5f431884590a96) (w 0x62435744599282 0x36436a893f08b2 0x11720c4c0c5128a 0x228c22cc5470226))) (q (q (w 0x24cc54384db126a 0x3144a281891722 0x36606c894102fa 0x1b7c06e861d0509) (w 0x219460a891d0db6 0x24e433e8c010226 0x1cf4361893d0436 0x3144a288c30d42)) (q (w 0x24dc5d288a302fa 0x24ca0c4c94101b2 0x25140be8189013a 0x24fa0c4c941018a) (w 0xc9419c8849055e 0xd5c5c089fb0726 0x278c48e88e3101e 0x23fc49c811318c2)))))) (q (q (q (q (q (w 0x3144a2873d0d86 0x23141048ba51146 0x25040be81890a46 0x24fa142c0d9126e) (w 0x1b6447f88490392 0x230c39e817d0d86 0x25144a080d9126e 0xdf449c8325018a)) (q (w 0x174c02a8a7e8c3b 0x218441840558ba2 0x24dc39e88c30cfa 0xe5402a894101b2) (w 0x21e467c862d0c3a 0x203c5a1835713f6 0xa1408989e3123a 0x62429188c50412))) (q (q (w 0x2e94451873d02fa 0x36449b88c30d42 0x62606289451282 0xbdc17d82670589) (w 0x12f2142c3571466 0x135c6a3867d0c22 0x36449b88c30e7a 0x1d5c49f44bd9282)) (q (w 0x36449b88c3097a 0x20c225ec941018a 0x155447181fd0d0a 0x12f449a81890a7a) (w 0x25040628945108e 0x285a062c0d9126e 0x31206cc9590976 0x114c71d40c592f2)))) (q (q (q (w 0x125469f82f88313 0x1ca46ba44bb8cea 0x18762a78aae897b 0x111c2218a0913dd) (w 0x137c092831e8c63 0x119457f46af8d46 0x1ab41a98cba8dab 0xe721a9c3630216)) (q (w 0x254043439d8042 0xfda043c2ad03f2 0x159c14a46eb9986 0x1d460378d2a852b) (w 0x12921a9c54f06a5 0x1a9c65544a5880a 0x287a3abc6410aee 0x1a9c671475b8aaa))) (q (q (w 0x1ed61eb8d808f5f 0xab461b8339175d 0x26e369809a8fcb 0x292406c729197d) (w 0x2c5c5a342a18542 0x20bc3ae80e71027 0x1932418c82714ce 0x3d445448478546)) (q (w 0x1ab2424c9331196 0xf3c375453b8a76 0x28d2375c4dd0b32 0x9d40584861824a) (w 0x127409640b18626 0x159c2648c27025b 0x21f409f42758d4e 0x22ac06d88cc90c7))))) (q (q (q (q (w 0x106c1184885926a 0x2082254c4a9094e 0x32e4490482195c2 0x228e01e88aa9113) (w 0x230e35e80e70df5 0x24d44c886bd1199 0x231624881788d7b 0x238e4e888d7131a)) (q (w 0x3114422c84512f9 0x124c28a87aa91ff 0xe9c1d283f68f57 0xe9e1858dec874b) (w 0x15fa131c21104c5 0x1922bfc4050812 0x2c8c49040658246 0x2c8c2ef491d9972))) (q (q (w 0x279c65c89210dee 0x24861ed84ce8bbf 0x24a64ef829119f1 0x22220e6c16f0399) (w 0x1a640cb492b97ba 0x24d63948bf6925f 0x388a297c7310a5d 0x1c8444f49378d46)) (q (w 0x24e61808b08913f 0x1aba01cc5610071 0x7fc27b46af8ae6 0x13de02286ee83ff) (w 0x12aa2e8c6a10ba1 0x126c6d244ab86ce 0x1bbe26a8be08937 0x18c2066c67b0199)))) (q (q (q (w 0x1c7c02346318aee 0x66634c8198808f 0xa0213bc73504ed 0xcbc46140b18162) (w 0xe9e30183a68503 0x13b2461c60516ad 0x1cfc09844ed9472 0x87e10f88e68263)) (q (w 0x220a3f2c2050fc9 0x1cd41a042b18562 0x218e09a88628683 0x31ca40ec0dd1039) (w 0xe8425d48838d42 0x2ac14b80a48743 0x120471940a58166 0x18243038308852f))) (q (q (w 0x22ec07189428613 0xafc6fd82f88977 0x1cfc10783c08c13 0x129c64e839c91cf) (w 0x29442d5439d8946 0x148c2d5c5890e7e 0x15442aa839d0a1a 0x12c249dc4910a7a)) (q (w 0x20ec66544b198da 0xffc28a898b1b5e 0x215c4fd8a670922 0x15433243ff8d5a) (w 0x1c9c3698bf480ab 0x239c27e86548ccb 0x24f639f883b841e 0x24fe29385631559))))))) (q (q (q (q (q (q (w 0x281a2e3c5c719f1 0x332a4a0c8bd0382 0x14546d783ff0b7a 0x1ab442b89fb14ce) (w 0x299c5e58b4087ff 0x14341ce85bd93f6 0x155457681f70b4e 0x256c55584b10a7a)) (q (w 0xf7c24883ff0d86 0x171461084810ca2 0x215c4fd8a67123e 0x1ab442a8a1d13e2) (w 0x26ba0fbc6f709c6 0x347c2d2439d8bee 0x1984359842b077e 0xf8431d872716ea))) (q (q (w 0x93c271839d03ee 0xf4356885513e2 0x247c61084810922 0x169e3398e3283ef) (w 0x24ec2d5850d0b79 0x2aac258853d0aaa 0xffc40a86c312b6 0xf7c248803d073a)) (q (w 0x171461084810ca2 0x27ec53381f7123e 0x215450e89f110ae 0x174a1ffc6f70d5a) (w 0x1a943458b770526 0x12c608989e28527 0x38cc1498d750a7a 0x3084240863b0e4e)))) (q (q (q (w 0x1ab442a89f103ee 0xf8448f83ff123a 0xffc1f041f787fe 0x18ec3938b6487ff) (w 0x120448f81f707fe 0xffe42881f79842 0xcb46b8826f160d 0x215c4fd885f0eba)) (q (w 0x16f628f8a228b57 0x2b72330c51910b1 0x1cec5a5493b8e4e 0x257601e8984928b) (w 0xa720c5c18b1349 0x79444549618d86 0x73c0ae80930322 0x30344d040938396))) (q (q (w 0x4d46e6820f007a 0x262e1978a2a92f3 0x372a186c30d199d 0x2a2c3ec49ef81ee) (w 0x285e45481870a46 0xbe4259843b0ab5 0x27cc4f884f51aba 0x1e9a2adc113057e)) (q (w 0x12cc2908515047e 0x129c5b882f909ea 0x1dcc53389f313e2 0xafc08984910eea) (w 0x34ec62b4a1f81c6 0x1edc3f08973158e 0x92421d8bb10792 0xbe427a84b3047e))))) (q (q (q (q (w 0x12444a389f313e2 0x4fc02e8601057e 0x25dc01e897f143e 0x207a3f0c0e30226) (w 0xe8c25482491bf6 0x1f843d888031762 0x287c300813f00ba 0x251c4bb82bf01c6)) (q (w 0xf44bf81130922 0x13d43d384b28fc3 0x1cf41c947a78226 0x74c511c301068a) (w 0x288a515c3570282 0x24cc515887d040e 0x205c4be877d0fc2 0x25c43d388cb07fe))) (q (q (w 0x146429085150a46 0xf44bf849112ee 0x81e1ab8113026a 0x1a84180873d0d6d) (w 0x44c17c823f12ea 0x25f43f08a991266 0x151c083886c8d6f 0x25cc4c08d1912c2)) (q (w 0xc046898adb12f6 0x13ac01e897f12ee 0x24cc54c86b712e2 0x4d4257897d0fc2) (w 0x2dc417c823f040e 0x81e428811305ee 0x17602e80e1027d 0x1f0c5118a8b10c5)))) (q (q (q (w 0x3861808135120e 0x74c108887d0281 0xffc395897d01c2 0x151c3e64141826a) (w 0x25f41c58859164a 0x32c5458345025e 0x251c6ff8a1700b6 0x1df402e81350922)) (q (w 0xb1c33882bd0226 0x2eac10382bf1266 0x16e01e897f0a32 0x23fc2a389051301) (w 0x260235bc97d0716 0x4bc56d80cb1a32 0xd1435b869b0602 0x7740f188e91196))) (q (q (w 0x14640e3888b00b6 0x25fc257897109d6 0x1df40898135007a 0x81c15f8933057a) (w 0x7f4474405b9756 0x260439e846d01c2 0x16c1ff814112fa 0x44c248835705e2)) (q (w 0x81c15f89330efa 0x31ac142405b9756 0x1df402d805d01c2 0x251c4bb89071756) (w 0x1f84499873d0226 0x16e0fe83ff12fa 0x241c0fe81311741 0x25f43f089330602)))))) (q (q (q (q (q (w 0x28a447440e187fe 0x285c46540e181c2 0x241c54481d30412 0x43409a87e11266) (w 0x218a0a0c97f11d2 0x1dec243819d0196 0x1f0449f852702e2 0x190411f82fb060e)) (q (w 0x2d6c386897506ae 0x15bc0f98b271aea 0x11bc5b242078e4e 0x81c36983070c82) (w 0x7cc1a78c49164e 0x1c9c483856f07ce 0x24cc08989810d3e 0x81e1ff897d0fc2))) (q (q (w 0x81c49983010281 0xffc4be803d0fc2 0x75450b42079302 0x4d401e897f021a) (w 0x43402d88e8821b 0x232c5458a931016 0x25fc2488135040e 0x343c5da405b807a)) (q (w 0x11d41ed410d8ad2 0x10142d288690992 0x1ab2103c68d0d06 0x2cec4f642858b56) (w 0x38c3b987b1027a 0x9c430b8c9885e3 0xd3e36f86db061a 0xafc17b816305b1)))) (q (q (q (w 0xc0e18186b882c7 0x26ea1f3c76b0f6d 0x522236c9af0bc6 0x33820a4c589145e) (w 0x3512237c3f1084e 0xbe42b7c7c10ef6 0x185e2f189ae8b57 0x26443d884911bf9)) (q (w 0x364c3088bb1077e 0x6dc547867d17ae 0x52445d84e10436 0x26ec3508589145e) (w 0x142a0a4cbfd0c2e 0x18a20b8c1710a4e 0xffc4ea450b8102 0xe744ea46298292))) (q (q (w 0x3574582817c8c83 0x44c4f188171756 0x14f460c88bb06ae 0x227c18b863b09ce) (w 0x17e44e88bc512fe 0x18a44d089af0be6 0x18220bec6f70c82 0x11b2304c113047e)) (q (w 0x2f8c1d1417d82fa 0x250c25d81608d6f 0x1cec5548b4b1176 0x26840be89d90a8e) (w 0x1a842fc897f0c52 0x26bc32085e31376 0x17cc4d7416193a2 0x18344f1416182c2))))) (q (q (q (q (w 0x2af43d883b713e2 0x124408d8a010746 0x2e9a0bec22d057e 0x140a1dbc73b060a) (w 0x18ec60c44bb8d42 0x15d438845038e42 0x10b405745758da6 0x18a63948cb48c1b)) (q (w 0x356a320c67b13e9 0x14140c047cd8cfe 0x124c24a815290d3 0x11420a9c4ad094e) (w 0x1fda228c12709ba 0x24dc4ea454d8a9a 0xe760b08991073a 0x24ea13cc2cb04f1))) (q (q (w 0x10bc31547f78902 0x151c494442f8506 0x24a61058b008c57 0x2eea13fc2b704fd) (w 0x18cc43942b783e6 0x163420c86da8c67 0x121403348738a3a 0xfb466040678572)) (q (w 0x26e207809a9267 0x317249dc44d1b71 0x37445b49438822 0x292436b49d991ae) (w 0xb2c077812e93eb 0xe4c6bd83969403 0x25344144a178e76 0x2c52515c3470d3a)))) (q (q (q (w 0xbfc5444a2f8d86 0xcbc50d4a35818a 0x35e44754a4981ce 0x31253fc35706de) (w 0x148c3e346d78dae 0x2a1e24085a68f8f 0x1de602f877914fd 0x31253fcb9d1309)) (q (w 0x106c5d14a8f868e 0xf3c26a8932952f 0x1ccc56a49338d52 0x2a6655289ec8e67) (w 0x15e62bc85730fd1 0x2acc5e082251761 0x2a42112c7bd13e6 0x3334256828d152e))) (q (q (w 0x2874563886f0dfa 0x1b0c3d887b70eba 0x2ab62bb8c76954b 0xb12557c1270f69) (w 0x19bc59842c5858e 0x209c533832f168e 0x260256ac5190b2e 0x2b7618289d3153e)) (q (w 0xc1447a8a9f11d1 0xabc19c8aba953f 0x7d45d38397142e 0x2aee39d8907060a) (w 0x744577c5e312e9 0x2e0257fc30512e6 0x10cc47485818b02 0x232c1008aff15ba)))))))) (q (q (q (q (q (q (q (w 0x584483830502f2 0x1aac55f8491007a 0xafc273897b0e76 0x25ec39d8b4b018a) (w 0x2aec2534aff89ce 0x21ac22b8a770162 0x2e9c19286df16c6 0x1b0c60688e903ea)) (q (w 0x2bfc34f8add0a8e 0x1cec2488907060a 0x58428c84e712f6 0x1aac51b8abf007a) (w 0xc14689897a946f 0x28dc1214abb946e 0x26341df83188487 0x12ec33e86111106))) (q (q (w 0x267418285e3136e 0x2d6439889d10e7a 0x28dc1218add1552 0x1a46964aff9576) (w 0x2aa457f89aa9603 0x47c4104aff9576 0x3bc13c4b099602 0x310213cc69b060a)) (q (w 0x26342de899d0e7a 0x2aa413c882108a2 0xd8c18280c51a36 0x25345588db084f3) (w 0x1cf435c83990726 0x32c68c85bd933a 0x148c2288d35131a 0x1a6c5548a011042)))) (q (q (q (w 0x235a35cc3051a36 0x2aa4192834504f2 0x3d469a4279818a 0x280435c882111ae) (w 0x31468d8aa904f2 0x246213cc101060a 0x1ae669483470e62 0x56413cc279153d)) (q (w 0x90c56e80691602 0x2bfc06286b913a2 0x2aec5548305146e 0x55458482789233) (w 0x346c48c882101de 0x1ae44e8824315ba 0xc1451b8aff018a 0x1b7a13ccabb1552))) (q (q (w 0x1b0c03682c30662 0x187422f83630a9e 0x27ec43d87910a3e 0x263248cc9f910ea) (w 0x235c48c8c29126e 0x8044ce8895153e 0x74c107820b03ea 0x31435c89d104f2)) (q (w 0x26fc51b830515fe 0x90c56e8abb1552 0x22a46d989708487 0x2466070896e84f3) (w 0x260445482791272 0x35e251bc3011512 0x2a5454fc5551946 0x2604474810b146e))))) (q (q (q (q (w 0x34f435588a912ea 0x28cc1ab8a890d36 0xc0439d8c47142e 0x23b408c8a9e946f) (w 0x2b5a54fc983132e 0x2aee0ee86c30a32 0x12c24c8c1611321 0x277c47588771632)) (q (w 0x2a7c55b89911576 0xd1c51583988963 0x32c6348dea9457 0x23ec08c8549182a) (w 0x12c44c989a31bca 0xd5c544869b1a7a 0x1a246238a171466 0xc0439d8a2b1696))) (q (q (w 0x22ac606889c8963 0x28ac4c884b1117a 0x28dc68984e109b6 0x311c50b8a891466) (w 0x882258c3010e76 0x44003883501f6 0x3ee34d83010962 0x235c4ec81e31bfd)) (q (w 0x58424888b70226 0x18ac1d34221807a 0x21e422e86db0dbe 0x151c60a810710da) (w 0x61c58289d30d86 0xf40b085190442 0x136c4ce898d0226 0x22dc4df80c509c2)))) (q (q (q (w 0x117463a812e830f 0x23d40f380cb112a 0x151c5928c35182a 0x44c44483010a32) (w 0x274c2de80250922 0x1ae44e8869b15b6 0x78453d42218602 0x12444708bad11ea)) (q (w 0x24e439e898d0226 0x1b3c4d544b18602 0x21ac21b877d14ee 0x1b7c5988b5f10de) (w 0x148c258899d03c6 0xc941a288d713b2 0x274c4e886c30442 0xc040c38adb0d72))) (q (q (w 0x22dc4df80c50d36 0x8862e58da2830f 0x31407d818712f5 0xf447140fb8486) (w 0x3ec0c3c4af057e 0xf642938ad2886f 0x23d429e8d170b52 0x10dc15f84331ca6)) (q (w 0x1cf412188b701f6 0x2b4a1ecc97b09c2 0x14b42938b3f1a2a 0xf644e98dc9030e) (w 0x25ec270873d01f6 0xf662f189aa830f 0x10de1e7867d196d 0x138439e81b70436)))))) (q (q (q (q (q (w 0xf644db44b18d46 0x25ec0c3898d0962 0xf662b8809a830f 0x26dc0db84371a8d) (w 0x10de35189ab0bc6 0x38c24885191c95 0xafc01e89ab13a2 0x10de45b8437131a)) (q (w 0x1d745d5811302c5 0x164417c41639016 0x35744f682d71a32 0x1d7415f81131ca6) (w 0x1464253880b1756 0x38c01e81610922 0x26fc21b84db131a 0x26aa21bc99d116e))) (q (q (w 0x164615f80e30746 0x170c67c84390b19 0x2a5c24987ad1522 0x12b457c84a70652) (w 0x7bc07185191716 0x28745638a7110de 0x1ec43db875d13e6 0x1b0c4af89bf0b22)) (q (w 0x1cc44e8872513a6 0x164628c84a68873 0x26744bd8439086d 0x3ec12188b7030e) (w 0x264c0f38bd8830f 0x2c0a21bc88d11d6 0x77450844398d86 0xf44c845bd91f6)))) (q (q (q (w 0x184c21b85bd0872 0x28cc1518ab70cc6 0xc4c1ab89e704ca 0x1b0c5b142a3864a) (w 0x151c15f86bc8627 0xc4e4c882d10626 0x264c21cc0e30d61 0x27da2dec35706de)) (q (w 0x1de22e1c3570226 0x23ac4c388850216 0x2adc0e885c3111a 0x163a2e1c87f05a2) (w 0x172e46685191062 0x170c2e583570871 0x264418985bd10fe 0x121415183490696))) (q (q (w 0xe6419280b108ae 0x344c26d873b072e 0x44c55b8b888163 0xd5c1b48367086e) (w 0xc4e07185ce8547 0x26421a4c5e31309 0xe4c192833b0626 0x2c441482b90546)) (q (w 0x2c668984db0e76 0xf40b08163190d 0x136c058890b01c6 0x38a2058c73b1a26) (w 0xbe42598cdb0352 0x44c6ae832d1a32 0x124428c82bf1436 0x202c3ae877d1756))))) (q (q (q (q (w 0x38c643880313e2 0x6a66aa84ac82c7 0x19aa151cb991761 0x19bc15c84851766) (w 0x2734253888d0677 0x1d743bd8ac710de 0x14640b182a30f6e 0x16ca1a5c0e30e76)) (q (w 0x2f0c10a883f0eca 0x1cec4c98a8d042b 0x1e444644379216 0x1dec6b489cd11d6) (w 0x2ec43d887b713e6 0xf448580e31732 0x16404b888c80f3 0x50c4e6810111d6))) (q (q (w 0x78c3bd8d3917b2 0xd3416c88cd0f6e 0xc941be8377187a 0x242c21b86f700f2) (w 0xd2c4c8803d057e 0x85204bc58901c6 0x2c210ac69f0e76 0x90c07d8187012e)) (q (w 0x1a0433d84c4812f 0x193c14186628697 0x28cc1b58b39044a 0x32841a5835706f2) (w 0x2e2c46888ef064a 0x38c28c8281010a 0x8fc2f18913135e 0x26c2112c6f70cfe)))) (q (q (q (w 0x1d7c6d542838bc6 0x224447782bf047e 0x6d221bc2b90bc6 0x15ec21b866b08ee) (w 0x320c33d87110ae2 0x1a8c39d86b50cfe 0x79c4fb41b589b6 0x286408085e31122)) (q (w 0x198c335870b090a 0x19fc0da835706f2 0x136c351873b0d6a 0x4043a188ee886f) (w 0x62221cc2f919aa 0x19a435980b30092 0xae42428905015e 0x27b44e683251122))) (q (q (w 0x1ef43e08ab30ef6 0xafc11f80e30872 0xa0c21b842f0bc6 0x184433f8e27044a) (w 0x1cec26d86b50cfa 0x224a057c0b10d46 0x21bc4e685910676 0x1edc3ae877b158e)) (q (w 0x38c15f85190746 0x389c05789a51376 0x136c35a867d0c22 0x2452057c6a30e76) (w 0x2bc04b40b18af6 0x25e0c380fb0486 0xed457c854b1295 0x1b0c37e8cf90926))))))) (q (q (q (q (q (q (w 0x26043168591095a 0x242450e8ac710de 0x1ec43db875d1992 0x251c2f18bb112ea) (w 0x8b428c80e312ee 0x1a644bf8973015f 0x1dcc0e341898cfa 0x8962a381130852)) (q (w 0xcee4ba85e312e5 0x366c3de4437812e 0x356405744779672 0xe54057c82902de) (w 0xafc57988cb120e 0x11dc1ab808511d2 0x11de39d86c3045a 0x11dc0e4c37d0391))) (q (q (w 0x232c36c890712e6 0x34f415f86c315e6 0x287456844778e76 0xcb419487b1154a) (w 0x38c18985191762 0x23a2249c977128e 0xd5c1b18395015e 0x1cec11681c90926)) (q (w 0x2bcc46586d9120e 0x11dc4b982bf0d86 0x62439d84371a7a 0x2be04b80fb030e) (w 0x6ca21bc63b15dd 0x2a418b80890a7a 0x2044ba81dd0216 0xdbc4f385e311d2)))) (q (q (q (w 0x22615c890706ae 0x36543458cc915dd 0x22621b80590112 0x241c39d88c10729) (w 0x23a40ee8c7e8153 0xae404480a906de 0x25bc3b183348113 0x241c6d581c711d2)) (q (w 0x2f9447440a99302 0x34fc1ca890506ae 0x365c19280cf01be 0x1efc6db83a305ae) (w 0x2243c5878d1566 0x1cec054888b0572 0x1a7c15f8977128e 0x1dd2044c22d1302))) (q (q (w 0x22611680891b36 0xdbc0498317147d 0x1e244b788e90ec6 0x1edc08081130216) (w 0xcbc28f898b17b6 0x25cc04488cb01b6 0xafc39d80af1302 0x22607d8097030e)) (q (w 0x1c0c17b822f0c89 0x129c1ab83b50cde 0x14341ca8d09095a 0x18b431f8277187a) (w 0x1b3c2a5858e8127 0x115c46581e30a36 0x11cc1838669166e 0x23a4445817b0126))))) (q (q (q (q (w 0x2b1c5388d69139a 0x1edc4f98a1d0ef6 0x178c1d189750f62 0x251c39d80e312e6) (w 0x8544c082bf12ee 0x25fc3f0896f120e 0x3ec0c381890112 0x2df43db4089812e)) (q (w 0xae407183a31116 0x25c15f808912e6 0x261a044c18701f6 0x2be2049c6b50d46) (w 0x2a0204bc2d715e2 0x30544058ca70eba 0x46c28c8559190e 0x187a054c2bf0922))) (q (q (w 0x14645348bbd0832 0x2aac20c8240815f 0x1e920bdc5190c3e 0x21ac22d845f14ee) (w 0x255c36d89ff03d2 0x2bc06b80e902f6 0x46c05487951072 0x1b0c2a3831d012e)) (q (w 0xafc248817900da 0x22445740a98a32 0x1a8469140af8486 0xc640db843482f7) (w 0x19f445485e31162 0x62635a86991176 0x62445586111a45 0x62635a867d1152)))) (q (q (q (w 0x62445e889f1a45 0x67a0bdc73b02f6 0x198c27e8505085e 0x74418b81c91282) (w 0x22c431d80910ce6 0xafc0bc889b0bc6 0x22f424888a10e76 0x10f44388db48313)) (q (w 0x178c18c83c918ca 0xafc0be811b0fda 0x1b0c28c849100da 0x26440c4817d8a8e) (w 0x5ec26d88ab1146 0x90c04488a9015e 0x2fa2044c18701f6 0x313c19786e10b6e))) (q (q (w 0x1124503852d1136 0x16bc27e82d108de 0x1b0c45782bf0902 0x1a1445184910292) (w 0x10ac18a40af9156 0x2bc13e84b1140e 0x12042d784fd0dee 0x22c2057c6850e76)) (q (w 0x22f42d3817b828e 0x22a451c8481015e 0x2be35588a1115a 0x2b8c1ee80490735) (w 0x394c4c941898902 0x1a1429e8189113e 0x62624085af08de 0x159c0d9c2831379)))))) (q (q (q (q (q (w 0x16bc2378189079e 0x26520c4c4810d0a 0x9de4cb82418bc6 0x1cec0c489a3113e) (w 0x164285888e8313 0x1fe409f88ed03b6 0x287c467833519c6 0x394c4d081790a7a)) (q (w 0x85407181130922 0x26644d189830d3e 0x62427084db121e 0x16c4b74189857e) (w 0x227c19d405b89ae 0x6244b8898100b6 0x3ec0c38089015e 0x38c60a405b8486))) (q (q (w 0x12042d7850d0a7a 0x44c34284e10e76 0x7846a683228313 0x223433d86810f12) (w 0xdf44148d470f6e 0xcbc4c583790572 0x2334442866b062a 0x2dec296842b0292)) (q (w 0x143462682d1080a 0x138439d84810b5e 0x76c09d42159216 0x1643e0888d0ef6) (w 0x38c0858d690572 0x1124475866907f2 0x8542998d17089e 0x13f415f86f70312)))) (q (q (q (w 0x138439d84810b5e 0x10ac4a141898d0a 0x9f4258846f062a 0x1a142d784fd0312) (w 0x1bdc39d84e10902 0x178c30889968313 0x1a8c35a89950cfa 0x334c1d141db8e76)) (q (w 0x32dc0718491077e 0x351c0db867d132a 0x260c12089970d42 0x76e15f873b03b6) (w 0x1e4c41980b50e8d 0xae424280671912 0x4fc02f888f03d6 0x233c02e87f90c02))) (q (q (w 0x23b44d08179143e 0xc74071803d0922 0x76c26d89830226 0x1b415f81891332) (w 0x3ec0c38089015e 0x24620c4c05b0486 0x3844b841db89ae 0x224057818900b6)) (q (w 0x38607d81870486 0x2f2409d81e11195 0xc1c080888b10fa 0x33dc0868911090e) (w 0x27cc3bd8d6911d2 0x25cc1d187b10f6e 0x38c0dd8bb70cfe 0xafc0ed80e112de))))) (q (q (q (q (w 0x3ec0c380af0e76 0x6244b8805b0486 0xc46b4405b8112 0x1dd45b389728063) (w 0x222c06d89cd0113 0x7f40fc88cb12e2 0x2be02d82bf03e2 0xafc07180891a71)) (q (w 0x74c05788e90216 0x1e44c1408980b6 0x11c4a8837f1326 0x26142f18987093e) (w 0x1a64713803d1216 0x2be30986e080f3 0x4f43ba8309143d 0xb440e980e30922))) (q (q (w 0x2b7c4c140e18226 0x23ac0f881fd119a 0x1a2c6ca40fb9ad2 0x744664863b06f6) (w 0x21bc4c380fb1326 0x1ec43ae85e313e6 0x2e644c282bf17a6 0x1fe466d8a1e81f7)) (q (w 0x1fe43b982bf0922 0x264407080fa830f 0x3ee02d808900f2 0x18744778ad51bb1) (w 0x19ac0da84571362 0xdec1c4873b03a6 0x62628c84db1a26 0x2f643708dd911dd)))) (q (q (q (w 0x6d615f81d30d86 0x23bc4f9810b05e1 0x6d414180b10872 0x8fc2f181890c26) (w 0x1a8c35a867f0cf6 0x344c1bd83890e76 0x23c20c4c2bf09b6 0x2734085889303f2)) (q (w 0xe8c3db877b1a72 0x74c0c489a501c6 0x1a8c35a867d0c22 0x62615f84db0e76) (w 0x1edc085805f0ed5 0x8441d188f11126 0x26944cb80e303fa 0x33520dac2bf03a6))) (q (q (w 0x2344477898b14ca 0x178c4ca820903fa 0x18440c481b5047e 0x1cec35186b50cfa) (w 0x184423682bf09b6 0x1a8c26d86b50cfa 0x22403c873b01f6 0x19f4308407980b6)) (q (w 0x1dd433a84f88113 0x3ee0718d391bfe 0x326a0c4c54719d1 0xcb41948291007e) (w 0x30d406b80e915ae 0x2024361810912ce 0x146424885470312 0x22f40e8817a836b))))))))) (q (q (q (q (q (q (q (q (w 0x22ac4518161036a 0x1aac68984db1472 0x76e45488b300da 0x1524458823f16f1) (w 0x22b444e85030232 0x5e444d820903e2 0x5ea0f0c491057e 0x7ae45e84db113e)) (q (w 0x22ac45181e102c1 0x22b20f0c8bd03d6 0x226a054c8b30152 0x2be1048d51015e) (w 0x2bc456817d0151 0x78436182bf0e76 0x74c0ed838906f6 0x90c02d80791152))) (q (q (w 0x2a445188ba8153 0x2a61218079095e 0x8fc44d8b4d1691 0x184445688b1145e) (w 0x19f436180af045a 0x389c35a88bb115e 0x2a445586a309b6 0xe241bd82bf03c2)) (q (w 0x90c03c88a903b6 0x1e639d805b03a6 0x4240658325025d 0x584054c5190312) (w 0x228c51c88bd0d12 0x344c5828b4b1156 0x1cec35588a902fe 0x15543b740af8602)))) (q (q (q (w 0x32c3ec852314a2 0x233a0bec1d305d2 0x44c0be8345103a 0x31340e980af0152) (w 0x26445a586890d36 0x2a625783010e76 0x5f6089881d11b9 0xd140f88e1b05d1)) (q (w 0x268c28c811302fa 0x74c05789910152 0x1a6c5828c4d095e 0x1cec5a586890602) (w 0x25c2054c0c5007a 0x23a45e781fd044a 0x25c4108887c82fb 0x74c0be80850b62))) (q (q (w 0x2bc0cc823f12fe 0x1a6c69e897503a6 0x305a042c3010e76 0x232c54588e90a46) (w 0xf40b0820903fa 0x74c057808509d6 0x7f40a04085895e 0x241c34f85d909d6)) (q (w 0x12bc0e980af1302 0x16c05480850d7e 0xc0439d869b0486 0x9e2042c079018a) (w 0x1aac4b78a951272 0x2a6180873b0d36 0x5fc62680251305 0xc0405780850152))))) (q (q (q (q (w 0x90c39d8079018a 0x71a042c05b03a6 0x23d444a85490c72 0x37fc4ec81f1040a) (w 0x44c01e849113a2 0x1afa054c8b703a6 0x2a44ce873d09c2 0x90c042897b00b6)) (q (w 0x2672054c69b0602 0x2a44c689391a42 0x2a61218085116e 0x74c01e818713a1) (w 0x90c45b80a9018a 0x351a057c08500b6 0x184433e86bb071a 0x26da0a0c4db0d46))) (q (q (w 0x26ac0a0817d8bc6 0x2144bd80af131a 0x158c0b840af80b6 0xca436388588283) (w 0x2bc61089ce82e3 0x6661908d6882ff 0x71e6b48b1f13c1 0xbdc186828b1c85)) (q (w 0x10743f141db85f2 0x377437185c103c3 0x3a46bf89fb17be 0x1ab45c5866f10ae) (w 0x7ae15f85190cc2 0x12b401185c10fc5 0x215c5338aa7177e 0x15c418f42118d5a)))) (q (q (q (w 0x148c57b42158d4e 0x8963618a49065e 0x346c3b684511041 0x9e669a88208483) (w 0x1f1a145c3ff139d 0x902178c1d506c6 0x119a120c2ff09ba 0x2d8417243079056)) (q (w 0xc261a38ca5149e 0x16ba186c3cf19b1 0x242a18bc5ad09fa 0xffc46641f783ee) (w 0xc862af8d66863f 0xb7a19dc3ff130d 0x8d44f7426f84de 0xb7e01e8986846b))) (q (q (w 0x19321a3c03d1305 0x1eea1bec73b0e4a 0x96c67f864d08a6 0xe360a489a08713) (w 0x24321cdcb69096d 0x17e446840898112 0xfc31743b59196 0x151c57d8d6f13c6)) (q (w 0x10663488a7287bb 0x23a221acb2d101d 0x367a21bc8ef0bf2 0x10e6664863b0d16) (w 0x112618b8e310b5d 0x114e31e83d50919 0x119e01e816302c1 0x1a8435d4473917a)))))) (q (q (q (q (q (w 0x2ee223bc3010d36 0x2512246c47709ce 0x123624684938d42 0x14fc1a786710081) (w 0x278c06e80d10876 0x27c402e8c8709ea 0x2eac3be8a6713f6 0x1b44178827104a)) (q (w 0x44c01e81610922 0x352c1c48a328083 0x1a4c1648be7186e 0x37ac1a2812f057a) (w 0x124449686a10196 0x23ec0fc81130926 0x22f439e89a3164a 0x1a6c69e803d02c2))) (q (q (w 0x5a43f340d18602 0x1b1c37983c9017a 0x17430084f50ce2 0x1df44f8886d069e) (w 0x78c29f85451756 0x30544058803158e 0x226406885911bfe 0x2c941ef80411c56)) (q (w 0x1cf44d184eb1bca 0x272c03685c51a7a 0xb4401e81610922 0x274c18084770d36) (w 0x22f44c981130926 0x14542ad4041891a 0x3643b982270a42 0x12440368d4507d6)))) (q (q (q (w 0x38c089803d02c2 0x120c39e85ac817b 0x4fc0e9805f1132 0x260450f818709c2) (w 0x394c4d1853d017a 0x22f408980e308e6 0x264c01e81611396 0x582020c041018a)) (q (w 0x5fa068c03d190e 0x2db468981698be6 0x26c427383df026a 0x351a020c04117aa) (w 0x1e20c3c6990e5e 0x12c45ea40798ca2 0x1e40b4434f8082 0x2db44d88025018a))) (q (q (w 0x12bc044834f1346 0x1060208bd507be 0xf7203cc53f0efd 0x29dc72684a30042) (w 0x219443589f1143a 0x151c32984910a32 0x2e944c141699aee 0xb742dd866c869f)) (q (w 0x21bc432875d14ae 0x148c073832f0dbe 0x61e26b818685bb 0x38e41c4c5f912e1) (w 0xf761828089174a 0x2652239c1271041 0x12c45a843898712 0x28e21eec3dd115a))))) (q (q (q (q (w 0x2654355848d8bf2 0x13ae2f88994898b 0x2c346f18b09018d 0x31415f82dd119e) (w 0x13ac4b88b010b0a 0x1a844bc8c0d11da 0x18541ee89830922 0x13144ca8d13133a)) (q (w 0x10436188ad060a 0xc142628a470e4a 0xb7656680c7915a 0x22746e48c0d0081) (w 0x11d450381410a4e 0x5e444d82090892 0x19ec15f84910ca2 0x6dc65b83cd0cfe))) (q (q (w 0x1cf410d867d0d42 0x22ac06285f91152 0xf7416e83050602 0x17e405740c7818e) (w 0x38e4355848d018e 0x294c2978346818f 0x22b40c388a28283 0x1a84063838d0282)) (q (w 0xbdc16282fa818f 0x1a6c181414180da 0x86e239884a830f 0xb16036832d09fd) (w 0x86e10d81211095 0x137c68980891741 0x49464f42dd860a 0x1db460282788607)))) (q (q (q (w 0x80457280f5068a 0xd8c0ec8ad684f3 0x35ac02043478a9e 0x127c4528ba087bb) (w 0x112616e83051322 0xb74239c5f91309 0x7446bb8040891b 0x12362468305018e)) (q (w 0x2e8224fcdd70f85 0x219a246c48d09ce 0x1234224449f893e 0x14640b48960891b) (w 0x2bc3288ba0898b 0x1236273848d09d7 0x261227ac5f3015d 0xefc18c84f98be6))) (q (q (w 0x1c9406280411106 0x12ec52385850cfa 0x1a842e280af09d6 0xc1468982dd018e) (w 0x12846bb83dc8633 0xc1468982dd018e 0x31e224848d0632 0x31241ca82b30141)) (q (w 0xce41b781f1039e 0xace0638b4e8143 0xb1606b80e90589 0x136c308867d1a8d) (w 0x2bc2f988ae85bb 0x312063c0c70566 0x106430842b3859e 0x29d466c42cf89b6))))))) (q (q (q (q (q (q (w 0xce60898d008633 0x371a1eec4770189 0x38142938419801e 0x4c20c44498a5a) (w 0xfb437384ca8833 0x37429180d887db 0x191c2bb8b1c81b3 0x26542f9899c88ef)) (q (w 0x6fa246c0c50926 0x6fe062848d0e7a 0x3140df8025018d 0x31c09a89a9091b) (w 0xf7c0df858907ba 0x14fc2898d528927 0x264426d897e8943 0x13f658280c48977))) (q (q (w 0x32c06844ff8082 0x1b7c1d386da8a07 0x21944128a450a32 0x1b0c22c836106a2) (w 0x31c0df84ff0a8e 0x1b6c5f986fc837f 0x1b0c036886d10f2 0x32bc1d98dc289ff)) (q (w 0x13fa1d9c06d172e 0x200c50e8ac71706 0x6fe0df848c89ff 0x6fc25d803d0919) (w 0x13e20dfc3dd0926 0x136c5d043dd807a 0xf76057865107ba 0xf72246c4f51309)))) (q (q (q (w 0x2f62249c03d08e6 0xc9c502450b83ba 0x2d1c24a870513da 0x2acc53389f305b6) (w 0x18c0a187750ee6 0x1b40f185f9134e 0x134a16dc0e3057e 0x37142bc8b531b4e)) (q (w 0x1fa43dc84530c7a 0x234447787a1166e 0x135c06381350d42 0x142c2fc872d0926) (w 0x6fc06383dd05b6 0xc9e2fc899485b7 0x124c26b83dd05b6 0xf7216dc3dd178e))) (q (q (w 0x144e24984d7064e 0x23ba1eec5f907b9 0x78c1ab8c7b18fa 0x14a42b888d112d2) (w 0x1434179815f0fd2 0x38c28983dd147a 0x24ac34c80c7037e 0x10438c84770b8a)) (q (w 0x57e350849305b6 0x57c34c87311a8d 0x34fc11785aa82bf 0xb6e15f806d0f52) (w 0xbce2868bf110c5 0xf76085856f1ad1 0xa7c1be81b7196d 0x111c2e886a10bae))))) (q (q (q (q (w 0x12d21bec5d119c2 0x38c223c4910d6e 0xafc4c189950226 0xf3c0af899102c6) (w 0x123406381bf077e 0xdf61ef837d079e 0x58c23bc5f31329 0xf7c06381bf015e)) (q (w 0xf7c246815f1322 0x1040e388ec891b 0xe346638ad90ae6 0x14f40af81bf018e) (w 0x1df42a983f68927 0x16341dd882f075a 0x10428588f88777 0x146440d8ad90ae6))) (q (q (w 0x111424980e30776 0x3384080853d08ae 0x12341e78a730992 0x57c06381bf0d42) (w 0x38821bec37d0d22 0xb3c06087b70202 0x6fc4c880e31762 0x6fc116815f018e)) (q (w 0xfde1be815f135e 0x124e1ef84f51329 0x6845c385190775 0xa401384570846) (w 0x160c094840719b2 0xe0408080450a7a 0x22406083ed0e4a 0x12341e782dd059e)))) (q (q (q (w 0x1a8405786511112 0xf7c06381bf05a2 0xfdc1be8409080a 0x38427c40458926) (w 0x221c42383948113 0x12446e98be7064a 0x22427c8113057e 0x57c0a480c7037e)) (q (w 0xf7c05786510962 0x6dc65b83cd077e 0x1cf46a3867d0d42 0x11246e44089808a) (w 0xf7c05786510412 0x3861ef84f48183 0xcbc0708dd31309 0x57c0a481bf018e))) (q (q (w 0x6dc65b83bf0962 0x1cf46a3867d0d42 0x111c46840e1808a 0x3045c380e1119a) (w 0xf3404485950672 0x19ec33e8cb7077e 0x1cf42588d47036e 0xafc16886a1008a)) (q (w 0x1e9a022c0c7037e 0x266455e84a70836 0x58c2488b7109e2 0x27cc07182bf1ca6) (w 0x1edc56387b113e2 0xa7405740899762 0x260c28c85910cde 0x1d74563886f0112)))))) (q (q (q (q (q (w 0x17140718bb10f6e 0x12ec26d84e1018e 0x8b41ef815f008a 0x136c4c28089837e) (w 0x58c4ca40c1808a 0x12ec27080c7037e 0x2241ef815f008a 0xc3c57940458182)) (q (w 0x43c00b80010f06 0x2b9c0c8810b020a 0x1dec3c48143027a 0x262c197851f0f6e) (w 0x6fc06d82bf00da 0x31a044c0c703c6 0x57c022897f00c6 0x30438a8a248183))) (q (q (w 0x31c022815f0112 0xe2448884368183 0x42c0bc848f14fe 0x36c022813f0202) (w 0xe344c587b70ef6 0x6fc15f815f0182 0x185405740e1818e 0x19bc370806312e6)) (q (w 0x6fc15f804502f2 0x3041c680e1018e 0x185437040c182be 0x57c0228bfc81c3) (w 0x7c439d85808253 0x125411382da827b 0x2eb407d835906be 0x38c08581dd18f6)))) (q (q (q (w 0xca41d040fb8a32 0x27cc4f682d70b22 0x1dd43b98ab314ce 0x68607182bf1a8a) (w 0x12b20dbc04509d5 0x38c3a5822b17da 0x299c2a58152845b 0x7bc1b087bd1642)) (q (w 0x41408782db1a7e 0x17e44d3822d0342 0x1464189832d0652 0x10436181b701c6) (w 0x6fc09482bf00da 0x2820a9c0c7008a 0x1c4c1b984d307ae 0xdbc2bd81f10d1a))) (q (q (w 0x68447781010162 0xafc350822d01f6 0x171449580c7037e 0x269c02289730e4a) (w 0x54c09488d10a32 0x2842fc81b68143 0x110c3f440a18182 0x15a40868bb50996)) (q (w 0x3ee080810b11de 0x98c10b848f05e5 0x35a402041539616 0x43468888ef0ace) (w 0x27cc0a987e90a5a 0x17e407d8d450ee6 0x31c0df80e3008a 0x82426b873d1792))))) (q (q (q (q (w 0x6dc0228389076a 0x11453f80c10142 0x1d340d684788143 0x8ac08882b10932) (w 0x1eb46b2878507d6 0x35744f8806d0f52 0x44c4f982f90476 0xca44f540c1857e)) (q (w 0x1dcc55982d70182 0x262a060c2bf0eea 0x351207dc0db0426 0x44c03180fb0182) (w 0x28406389a7057e 0x1ecc0db85f9037e 0x2242060c15f008a 0x57c0e4861b0bf2))) (q (q (w 0x350c11180c1015e 0x4d42c486a1008a 0x3ee05084af018e 0x1ea46b28b450561) (w 0x43606f811300da 0x26fc46a873b01f5 0x3040578959021a 0x6fc3cf81290112)) (q (w 0xb5c06380a10226 0x6fc15f87730f62 0xd5c2a383510252 0x28422c836106b6) (w 0x1b72044c0c70252 0x12d207dc32d082e 0x203c563813f1876 0x1fec3fa86770efa)))) (q (q (q (w 0xafc30380e30922 0x31c05081bf0226 0x31c05e80a082a7 0x4a43618153037e) (w 0x30405780410112 0x68621988e88113 0x16240d081530179 0x31c0508045057e)) (q (w 0x4a402086c3037e 0x43427d41538112 0xd8443287b101f6 0x11641a888f306b6) (w 0x1b0c15f85470062 0x28406381bf064e 0x54c04481290082 0x6fa018c0c1015e))) (q (q (w 0x31c050812902c6 0x12242178c388083 0x1d4c331859d088a 0x2cac339837b0cd2) (w 0x12dc1df88e50536 0x14f46ae87c11686 0x1a2c21c8d7506ae 0x227c0e8863b0e42)) (q (w 0x1140af81bf1992 0x1714018892b0226 0x2f2018c0c70142 0x2840208031137e) (w 0x2bc0df80c1018e 0x6f470140318182 0x159c14a82d30c62 0x16b410185388083)))))))) (q (q (q (q (q (q (w 0x11620784050b4a 0x2264f88a1d0b8d 0x26ec34c803d0125 0x146425140938062) (w 0x20440b040a18922 0x1a8c58840c1807a 0x3ee13f8d02818f 0x2a22086c3450189)) (q (w 0xc0406241298602 0x124406e8e1882a7 0x1a7c2b0809a81bb 0xd9c601409b8062) (w 0x14ea0afc3450592 0x58e28f81d90a92 0x20a0d0c1251b09 0x312041c2050572))) (q (q (w 0x20a461541ad9292 0x6f61e58302836f 0xe4a0dfc7ab1521 0x8ba0e4c39718aa) (w 0xf2c15d41d19a12 0x84e2878318840b 0x312111c5651c3d 0xb2c06240f581ea)) (q (w 0x30e39a80c2845b 0x31213fc2ff0189 0xbac062429b85ce 0xac617480c4853b) (w 0x31215dc3370189 0xbb406242cb8686 0xb6e17280c4859f 0x31207ec2d101f9)))) (q (q (q (w 0x3c406240f981f2 0x3be07780c481e3 0x31207bc0f70189 0x1a7406242dd8d36) (w 0xb8617080c485cb 0x312164c2c90189 0xb8c06242e7867a 0xba651680c485c7)) (q (w 0x312175cae50189 0x301406242ed988e 0xbfe60780c485e7 0x312180cb6b0189) (w 0x306c06243038f86 0xcde4a680c4861f 0x31219ccc4b0189 0x293c062433d90a6))) (q (q (w 0x9601280c48687 0x3121a2c5d90189 0xcc06243518ffe 0xd9e68d80c48067) (w 0x312097c12f0189 0x355c06243739ada 0xe065d480c486fb 0x3121ddc9230189)) (q (w 0xb4450543cd8eda 0xfae6a480c487af 0x3121f6cdb10189 0x255406243f78f96) (w 0x105e1688de08813 0x312168c2d1189d 0x3474062441b9a1a 0x10be54280c48847))))) (q (q (q (q (w 0x31219fc33f0189 0x372c06241318262 0x10e649b80c4886f 0x312221cb290189) (w 0x33406244459272 0x111e51180c4819b 0x3121cec39d0189 0x1f3406244798c82)) (q (w 0x90612080c4891b 0x312249ca2b0189 0x27d40624495942e 0x8d611a80c48933) (w 0x312251ca010189 0xc2406240a98152 0x61e0c380c48613 0x31213cc2790189))) (q (q (w 0x4a4062449f893e 0x3160af80c48253 0x275a0afc1c50541 0x27020e2c98f1b06) (w 0x1d7415142a1821e 0x53a151c6ad10be 0x1b0c37e89df087e 0x4fe117813e829f)) (q (w 0x4741ac835f0f59 0x476000874f0ee2 0x3a6074822b154d 0x36ea253c2670281) (w 0x12c615f82f903de 0xd260188349130d 0x12c206fc0df1501 0x8ac1138b3906b6)))) (q (q (q (w 0x9d400185248963 0x11a420280410ace 0x1c7426a82950896 0x2982020c60f05a6) (w 0x1354026427588d2 0x112e10488d8852b 0x12ee073832f1235 0x37cc5e48e250b5d)) (q (w 0x26b2269c27d09aa 0x277c43a89fb192a 0x21e04386d689d7 0x13c61b68383054d) (w 0x33da27ac20f07d5 0x13ee26a84810e7e 0x2c2c268849d0819 0x103626a80ff1846))) (q (q (w 0x1c32289c20b1469 0x149635386d30ae2 0xa720b0c03d02c1 0x11214ec6790d12) (w 0x318c108404588d2 0x2362108ca67177e 0x9fc24f431f863e 0x14ce20488d8893f)) (q (w 0x322a29fc50d0a46 0x154e12e889718be 0x156e5598a671a4d 0xbe22b0c1ab1671) (w 0xbe208bc23d022e 0x85a11ec2bf0ac2 0x85e202840f0a72 0x3b607980ed080d)))))) (q (q (q (q (w 0x1cd40e4878f174d 0x263c2c4834e81e7 0xd3e1a4898e8393 0x56a29cc5ed0109) (w 0x61c34482dd067a 0x1586411834e867b 0xa7623c829d15f9 0x208c4c784730109)) (q (w 0x7f40984473931a 0x158e2f489b88263 0x383a2b7ccb30d59 0x18322b9c239047e) (w 0x1b5c04382ad012a 0x1cac2d641f983f2 0x151c53e42ad9c2a 0x12ca2bcca1d13e2))) (q (q (w 0x125e42084970226 0x7ea2c0c2750b49 0x11846c541fb890e 0x31c24d83da88c3) (w 0xc6a063c6a309ae 0x1a3426485a5040e 0xc420780c6840f 0xc6e3618858818f)) (q (w 0x159c38e80390b01 0x191c20c403989aa 0xe416980410a56 0x1061f089d68073) (w 0x241d442d39c4e 0x1ccc0098411001e 0xb4c35385670eae 0x1cdc26a84250902)))) (q (q (w 0xc445389d685a7 0xb4c01c8283137a 0x4d439b84d5084a 0xb4e01e89928507) (w 0xea60cb803d0691 0xea41edc03d1045 0x1ccc50342838506 0x109401c84810eae)) (w 0x1cdc07f84d50ace 0x73 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,76776124611458376775385220),(18,53332085735449),(23,56825601668094157741260933),(24,2040039),(25,9445872497403912192052),(26,972888033719394440),(28,9408979012007084236824),(30,2072663),(32,17047683198),(34,633901470742785173434081550489),(35,9408979022454189777058),(38,8523368657784785150088),(42,74357830308929691438563536),(43,60755828093969965861945479),(45,136899935993928),(46,153933305790469),(50,55616491376532992417734791),(51,8892235955024707068039),(54,67),(60,1540284404982276118),(65,8892267504960976068744),(66,136905371811912),(67,515044718533117470869434802228),(68,124826276911211769093611602),(69,389300641935207681905832873525591345864708),(70,38365811920806453636391324482660539411576364630033),(72,1148550411634450594),(73,1153058408301035622),(75,4612235508163019161645),(76,6862963503626974257287),(77,9445881520549575532763),(78,4686035996358868656201),(80,1531292599292977220),(82,515045321926098099812703469702),(84,136896714440756),(86,1135043453593067613),(87,16711024712),(88,1148555360644817055),(92,9445818460256972906630),(94,3911142137024307699737),(95,9076770979995400183955),(96,186922815430676),(97,139104395952301),(98,1126002721851416628),(99,1121520016971981000),(102,138001260150836),(104,186923486994452),(105,124824616379946375282081811),(108,562997787076304921),(110,3394592738674735235089),(111,1387137825643896837),(112,37783433377473433627410461),(116,8120606725),(117,15717068780756244143063044),(118,7563894739682481840262),(119,84122639949876),(120,86321663205428),(121,9335137969973172109471),(122,86321931657268),(123,84122639835188),(124,86321663090740),(125,596749969941091719748711989381),(126,684629066775560245),(127,139103322169497),(129,14647975838707079176217),(131,1062190941012775684812910567445),(132,38388006895682650913603616),(134,12684861492),(136,6287809446716622969688732872097796),(139,170427658002439),(141,423386199231971335),(142,17614015394803176750382607231600345092),(148,9408961006401110671412),(149,633902378359608698477062373582),(150,7933050298088102748294),(151,1121499673254854708),(152,8892344054610104934452),(155,68009493665100585403318407),(158,9187564017383495688349),(159,119996218070684543582535684),(160,11437458741348236705796),(163,10201391128),(164,138555177050236),(167,519972560685190730473846523740230540312606),(169,16711622708),(175,927846536733384838),(176,1015895),(177,4612231007314452406301),(178,11363649242107861958661),(180,14056991010046415216727),(184,563016480049291317),(185,12550709380),(186,136905372663961),(187,1085494517682479270),(188,562995036955230237),(189,15436283928),(190,131956831289445),(191,16107044936),(193,9150125549145909796889),(194,995397782834733202),(195,9445854497300932665396),(196,4686035998007800102932),(197,4665268683392963970630505136906269),(202,837758051981418645),(203,139104865665144),(204,572023676686557209),(208,7969961814928152273044),(209,626464157218677831915835392145),(212,901323111426985703458491170836),(214,9002857885867223064628),(216,28412044382406501225152534),(217,17047535742),(218,314474552821496187609552429088),(219,77077913177855133291372701),(220,1153060606586691772),(221,1121530463808921815),(222,7969961827575354613913),(223,567611759361727670658743368465533018406938),(224,9445881516149314232496),(226,1144050659156541560),(227,4686035996356250951705),(228,1013427574171172950),(230,67102393593621030745907342),(232,119998431837636212413374487),(237,767560304968328314635841404950),(240,33853944789817235360546820),(245,37783396479479488832831541),(246,1008928926440464542),(247,170432825565231),(251,1013427577392750713),(252,547232368480356972645986738228),(253,77380144799411771899371665),(255,8117414155484079988869),(258,65289927291497307480203399),(259,348490853245451021248658852777521762197704),(264,8458074326306706440240523735564308),(265,69823768090473734640025733),(266,1148538315999994006),(267,77380550627778094102216860),(268,5192923331761572848947962339328160),(269,594281042514392541241344729220),(271,69823399128566814393819289),(272,846789374361613980964590247961),(273,75264524615085071064031439),(274,69827377405981),(276,422001312835929896857198038918993977425926),(278,12013690932),(279,1787965337627713540),(280,30225949719762040749342724),(281,10773348927599370608644),(282,846771847970201652),(283,11544076420),(286,1396145024093380635),(288,8855405539812126695476),(289,136899466231880),(290,15436464295),(291,15436406918),(295,10201538584),(300,37480611392548597035008028),(304,12986944727638283100177),(305,9445746394417134690449),(306,102266259734690),(308,1711436584051941421),(309,16644964472),(310,628950012817080541043446350025),(311,11363685274753373151252),(313,11879620740),(314,1080987620258488521),(315,15436873824),(316,72543519138692678500425780),(317,1351821),(318,9445746393866841956512),(319,12416393268),(320,8389042205),(321,1139534414272774169),(322,572025880273395757),(325,1117024664083628119),(329,77078282337941328869294242),(330,8523409190181431484552),(331,9408924972110761762992),(333,9002857885867223318580),(334,42540468473834888731434656750294401076),(336,153933305774087),(337,963836846482563097),(341,1585335794821480480),(342,631424381738367772259096199288),(344,9002857885867223187508),(345,9187325323304106098740),(347,77379554463061318959358109),(349,12685107252),(352,1387141674538803220),(353,389300641935232441916208542080267184160785),(354,4612163433526550913045),(356,12550823988),(357,12684992564),(359,9002857882567748780084),(360,85772107948053),(361,139654957023358),(363,1387177408264028205),(365,846777896022474804),(366,16712114228),(367,139103657705574),(368,103915862663220),(369,134702859329588),(370,16980549684),(371,103916399468596),(372,134698496884788),(373,972863841443577908),(374,9445818434416167616564),(375,41210611658977563339685249353798311952),(376,572025874233401369),(377,846777894210412596),(382,1396172513494843414),(383,841874185760249485567367725108),(384,604180027954728311956192665652),(385,77378263046835679427436596),(387,4237620761792448098255678422820682468602150928),(388,77078356151944169743614004),(390,8523368657784785150085),(391,1022418281489924148),(392,130870721258093759498174490),(393,563003283762225177),(394,77380624486822979638526158),(395,9445746396066469249184),(396,8302016736648811298949),(397,572025880273715260),(398,69824827269151),(399,1117016417008582684),(400,77380144799410672321093833),(403,15033172041),(405,1711436584052023325),(410,77078097884006441846825117),(411,1098981675722276916),(412,7896012694752540540980),(413,1035951623715627110),(414,633900563716207901559638622260),(415,139100771778612),(416,626471413245720451389116907677),(417,140204712886324),(418,77078356160951918754283572),(419,4686022487209253527581),(420,16711860310),(421,5192903521998868706160415431975069),(423,14362280022),(424,9445561717141839945780),(425,572023679639347225),(426,77380661123572958384857241),(435,65289410679057909309022260),(440,77077212197062438848536726),(441,73751743860435316169031732),(446,77378189259858284742082612),(448,968358592548855860),(452,15034024032),(453,66526762426393),(454,138555176222816),(461,29319919527919614054105110),(462,138548733771828),(463,65289669010057028514816145),(464,93695662103708045326598148),(465,1387164214124494868),(466,65289410579971019784634500),(467,4021673968383801278492),(468,16980295800),(469,124804368744580),(471,1873550772977958929),(473,1842190519443390489),(474,13423050780),(475,75264524448419995255562393),(476,11953940561512800755716),(477,1153058408234164276),(478,13691822212),(480,77380144799411770624311449),(482,9335137992515777699993),(483,17614360247762339142214889415664353284),(484,12027736546106405347334),(486,65289927187891973176582196),(488,711652314142883973),(491,85771907293237),(492,77380661402831324217827543),(493,16980295801),(494,571997288407490585),(496,17046683769),(499,11400231966485950660616),(500,1153060609405583580),(501,7969898751338826735668),(502,1112492474402897972),(507,77077322882031579842117684),(511,15100485719),(513,14093884496544566591535),(515,923326993851793540),(516,120956816400436),(517,1085491219885858953),(518,76473081499815476664541342),(523,1008889885857587221),(524,131956026753228),(525,56826302639865358808408116),(528,972890232944377992),(529,76472859954209867215044660),(530,9445872500154771898583),(532,1860038328989302806),(535,1112492474402766900),(537,69824827244575),(538,1544803399852851260),(539,846766900167999540),(540,136903627317300),(544,124825649582289029129879566),(545,89620734181400),(546,136904298913844),(547,9187491963087858409524),(548,1080987620459790493),(549,1117016413451517980),(552,7933005276386017091719),(553,1085494518219399334),(554,9150670547930928717944),(556,4686035998007800348697),(558,4686035996358532907030),(560,12987070839973862948937),(563,53332152852505),(566,16913318012),(567,995414278864969926),(568,1103503968993730758),(569,14362214486),(571,15033311328),(572,1130504672546816052),(574,67078330015797),(581,1080987069898621072),(582,950360687451996212),(585,77380587593306240353304628),(586,75264524457439289272434740),(587,3813579893894305767136115211115571867002716185),(588,5213094308322544459683273301360692),(591,77380661024484969885605940),(592,3579078225696647258134),(593,1121499671577124916),(594,1144037465621373086),(595,11437760506713734299652),(596,841829452885139250918633553924),(597,1139513522008613011),(600,767561211662715545255193911321),(605,4612077865683386621981),(606,1148555360108077278),(607,9076770979996205637767),(608,1751936540138848260),(610,4686036006804833181783),(613,999917878962077846),(616,1013428127551529110),(617,633900261816934025358023565432),(629,614056647492547893337650610236),(630,631425893743940267971311108120),(631,71636972226331059244212378),(632,77077802501888243615932558),(633,12986944727088527310875),(634,8302007721199997591604),(635,7416280251396549492752),(636,14362222678),(637,1085491219684466847),(638,17114800180),(639,844313494799597097622094692430),(640,5152341173534668555024111376777366),(641,186926976737367),(643,186925366124611),(644,5030592243528124991264520429289620),(645,572010482547023897),(647,1040455223679312073),(649,9408924934172778307636),(658,1153061708313092311),(663,139104932782233),(664,1139547610023649464),(665,9150575936598652125212),(667,138553499295900),(668,136905371811943),(669,544988887534764064),(671,9150274180030455849012),(673,12986944727639021322271),(678,980480551227337207140613373983),(681,614070551430912195864778702864),(684,1787965339506745350),(685,1878051626175340564),(688,1753174),(689,136354877866097),(693,77078097884002593556127901),(694,9150598493085333971064),(695,544953148775759880),(697,1117023562760126503),(698,9445881518898898518175),(700,15237582622516415488022),(702,9408956492908697215096),(703,1144037465621446861),(712,1531292599292936212),(716,1040449724912705683),(719,9445818434415429410973),(721,56826302716434799616319641),(730,1884387),(732,170427859386390),(735,60755311558116503454924933),(742,68010194889103605864071327),(746,1711554783766782029),(751,140200551743609),(762,1130522268155822230),(766,16108011720),(772,262474421858096359176795267092),(773,15201058422391413899296),(779,16912449639),(781,9445818437715709124753),(785,1148544913740849359),(787,1153060607593439420),(788,1148550411634475184),(789,14093884498192760496175),(792,9445881502405955821775),(793,2576175538829833561149506041954362),(794,60755311558114304230326407),(795,7969822193993922060423),(802,119688342092277903713206338),(805,77078171666480789948981368),(809,4686036006804564664340),(810,77380144799410671112683673),(812,15033376864),(816,563017031751573564),(818,1148550411634614491),(825,1148550411634221218),(835,170434436251698),(855,1121516718168203417),(866,37783470270965980770877486),(868,42540427871885943911050497455595651096),(872,63140865380791356107833936900438474781),(874,106389641527148872808505361),(875,103915527094324),(882,436899747228540957),(884,3911083585281550499844),(885,69823399088010775026008198),(887,8892371098751414640836),(888,1153060608667254972),(890,12618009843414641926169),(892,9445881521099398504638),(893,562982942192934932),(896,16643981415),(905,1153061708313116862),(909,1148557009375518910),(930,1396185706023608345),(932,1711436584052219964),(936,7785431311701242953865),(937,1153054011731583152),(938,1878069772278399068),(940,1751958533056086060),(941,38388006967745193089622047),(942,3547445),(947,3547409),(948,1769972931565568044),(955,3449113),(958,3547417),(964,3514653),(968,3547423),(971,3318049),(972,3252517),(974,3350821),(976,139104395829405),(977,3547433),(980,1783483730447679532),(982,1819512527466643500),(983,9408924967162288111778),(986,8523368657784918950023),(994,1261055726097432584),(999,3187007),(1005,3252549),(1007,3219781),(1010,66497450955877259135819916),(1013,3285319),(1015,27808245658989524815085576),(1016,1531277204183556121),(1017,3318097),(1019,77077913344504814795743385),(1022,3318111),(1024,80273342496868),(1026,229256563433501),(1027,1878069770600349756),(1028,38386973855493775927328800),(1030,1148550411634589886),(1033,102770058298475037694599188),(1034,1531292598621413401),(1036,10939588632),(1039,170430141087763),(1040,131951194325124),(1044,132503634845858),(1045,114860497212376374477168672),(1046,1035908187637710950),(1048,1589823998802698269),(1049,1008886589873487968),(1053,9445818456959243329689),(1056,2271904730338006202848682145497134),(1057,127007083225174),(1058,136355549610104),(1060,7379368705414207340568),(1061,69823657410009289765077124),(1062,77078356151913381941715097),(1063,8892371098750474723463),(1064,1638521),(1069,1117012568181407864),(1072,7969961814928152273032),(1076,1004404982089482395),(1081,114860939934234693262360653),(1087,711654512695975969),(1092,1966243),(1105,139102583455768),(1114,169331569106964),(1121,33854018585804027250196524),(1122,562997785734299677),(1124,139651399532665),(1133,1148548762367180998),(1135,8523364151435908554902),(1138,1148550411634393254),(1139,1085491220154228889),(1150,77380144799411771630887057),(1151,16644964552),(1152,186923150901267),(1153,109961766969374),(1166,15503483006),(1167,1884281),(1168,4990042280206309504228332823298182),(1171,633902378470248625024578281678),(1172,7969898764532966408337),(1175,139104664338552),(1176,131956428709984),(1177,8781690634309627207881),(1178,140203907473567),(1181,126457260597391),(1182,1085491219952902297),(1183,9445746396065931976861),(1195,4686036004055785652256),(1197,115465033918169381509677135),(1198,16980295780),(1202,1116972980930379896),(1203,4686036005155297280032),(1205,1139543212715376797),(1206,1135033556780458077),(1212,725163661169786967),(1221,11363757328498918924313),(1224,16913186940),(1229,62871559003799853940744334),(1242,454911396019380244),(1250,14462814841979846115358),(1251,208924121587804),(1252,136355548954727),(1254,1261061223655571473),(1261,12618036868861838114889),(1262,4169401061500937994257),(1264,1720444885033271327),(1265,188022797295638),(1266,66527231909908),(1267,140200551743650),(1268,9408852908468805959833),(1270,169328817643545),(1272,3383639),(1273,3383607),(1276,1720444885033295903),(1277,3416445),(1278,37782916796576829731733536),(1281,37783433323428041827393568),(1283,981897982155882520),(1284,1153061708313116883),(1286,1589840493758890006),(1287,37783433323425292242985020),(1289,170428463489046),(1290,1396163717401845791),(1293,169328817643540),(1294,3383679),(1296,38388007008273741445054524),(1299,1153058407294894233),(1300,8523538463),(1304,80273342496871),(1305,105014904504479),(1306,9408924934173248135220),(1308,977347096280104984),(1309,572025880273862718),(1312,1116981226327769118),(1313,2531613),(1315,140754200232120),(1316,169333179719709),(1317,88520954478622),(1318,136351858229301),(1322,1724926490199891999),(1324,1139547611097399511),(1325,9408852909568586088601),(1326,3449141),(1327,64987179143083960426365063),(1329,141295700902008),(1330,2548021),(1331,3416405),(1332,3579091739247664300052),(1333,15200554017583746646048),(1334,1866130252360779871084523250941964),(1335,29319919527919614859722784),(1336,3514721),(1337,8523368657784919367830),(1339,3449173),(1340,227805752716839498075793948684),(1345,8191327264457543041159),(1347,9408924972110761762978),(1351,16980090932),(1352,262470492037476332793191841836),(1353,1531292598285869076),(1356,66524480446489),(1357,7933005284632488460420),(1358,423386197084389398),(1360,9445881484811152122009),(1361,9076901584935490994326),(1363,66524010545172),(1364,136905372541081),(1365,1878069772278227021),(1366,9408956492909435781240),(1367,8523368657784918974599),(1368,105015844151461),(1369,3416373),(1370,1860038328989499417),(1371,1144031963700273247),(1372,139099160911924),(1375,977365239832690760),(1376,3579082725450399875092),(1377,131951596871704),(1378,1035913683047718933),(1379,3514709),(1380,85768618287125),(1381,2793593),(1383,9408852905719624155286),(1387,38387896215219308503482400),(1388,1148538315999994054),(1389,1148554810553467064),(1392,80273342496881),(1396,1035913686403563541),(1397,15790975927630359339028),(1398,10604191774),(1399,126457259794504),(1402,126458870571104),(1405,1540300898059345990),(1406,5192928283521803777437659924005008),(1408,65289410679057909711839367),(1411,169328817643556),(1412,4868313155728683744143699696869508),(1414,65289410679057909577621637),(1415,139650795937950),(1417,5030592243527534587363922174705809),(1420,3449175),(1421,38388006967746292936794137),(1423,3137847),(1427,77380144799411770892746909),(1431,37783433305411993916276796),(1432,37783433305410893599178784),(1433,1153060608063275196),(1434,131951865307164),(1436,170428463489062),(1441,3514711),(1443,1531277205123276829),(1446,4686035998005317124127),(1450,2251609936497299083896645445173292),(1454,169331569164341),(1457,4612235510914549940284),(1458,1153054011731607725),(1463,999917878961578119),(1464,170430141186055),(1465,1860043277261791263),(1466,9445868005352512553164),(1468,3468379744108309430294),(1469,77380587521266241387438240),(1471,67102393593621030745907350),(1474,37783433377473436244918345),(1479,1787965337157812228),(1482,186923151155220),(1485,4685909894469454970900),(1486,117661166772310),(1487,8486403073003550941265),(1488,1966280),(1490,16711950489),(1493,3547447),(1496,169328347742233),(1499,77380144799408473029337248),(1502,4612235516961729691668),(1503,563016481123303444),(1508,77379554476576516559077533),(1510,9076766467046702309459),(1512,8265145769249180598430),(1514,17047289982),(1519,15385147558008279416877),(1525,7969822190145161576581),(1527,1134992876326625373),(1532,16912449609),(1533,9445579743635178774673),(1539,15436677241),(1540,4219236426773901261026380756336772),(1541,136347495505989),(1542,69827377684511),(1544,1108012517093875847),(1545,2031729),(1546,423388948346355732),(1550,77380661420849018577494191),(1551,4686035995259021262879),(1552,1966201),(1554,77380144848943668803264672),(1558,1697904893777846279),(1559,117658348609669),(1560,66497856797758229383905413),(1562,29319919527919614859411478),(1563,102266460979345),(1569,633902378211998707192077582498),(1570,16107765881),(1576,846777896827879487),(1579,841831266974935051541877407748),(1580,563016481123344404),(1581,38085074311364760144543774),(1583,1116994974048518160),(1587,1878068121400131637),(1591,1585336894333083680),(1592,9445881522747390746814),(1596,5192928284428571947153069450952824),(1598,140204712845471),(1600,9150292209824074612856),(1601,9408812373322977894601),(1602,9150589481488032718968),(1604,62871559003799854209179781),(1606,7932996253789706584092),(1607,1396149972701011993),(1608,1153061706366836926),(1611,32038784983802034472189980),(1618,1148557009576886460),(1619,1787976885251268612),(1620,8523395679932775022793),(1622,136905774579814),(1624,1085487370991116421),(1627,1108012517094375558),(1630,15053020599040051101762),(1632,1071983720075550921),(1634,13423108217),(1640,1144011620587798544),(1643,38386973864497125548883990),(1646,2271899778577775274351287710793772),(1648,972891882413170886),(1650,16643981385),(1651,16644636792),(1653,136352864600165),(1655,1071983719337238694),(1656,210015244501051),(1657,9408961008054606307512),(1658,38387896273767753061204000),(1659,9445746394417134698655),(1662,8892344075504718577821),(1666,9408961008054606168217),(1667,9408947495606859612358),(1675,77379554463060768935116959),(1676,4685909894469454577684),(1682,1724947384947671100),(1684,1139547611432943800),(1687,77380144799410671112659097),(1688,9445746396616157954201),(1689,188025011888159),(1690,7969822190145161560199),(1691,309514329740872988338164072470),(1692,1261037034869563414),(1695,32038969451238373051219972),(1696,3800484194429753286729),(1701,57430913245237297223557265),(1703,1116978479696379925),(1704,9445818463006959935664),(1711,74357719596934552016502918),(1713,3579082729299630088221),(1714,8052884167513039545320817406713877),(1716,1396185707030241305),(1717,140204444418232),(1719,14093884498193632993367),(1721,9113547359708362563741),(1722,9445881521099398504670),(1723,572025878663061577),(1726,9076770979996205965462),(1727,66526628167748),(1729,1116979577530286167),(1731,9445579744736166846624),(1732,10330613559580342558742),(1734,3468379712770348843016),(1736,9408961008052995555481),(1740,65289927187891973176590483),(1742,1085491220020134033),(1743,9445881521099197178046),(1745,12618144956902162350105),(1748,64986551926768805078007944),(1750,1711436585126035507),(1751,208915598770267),(1755,1387164214594281522),(1758,114859390407724804742823974),(1759,186925366075460),(1760,277331515939669825596911108140),(1768,1711436585125773363),(1778,1143983581094977623),(1779,170431214952470),(1780,65288783381671362860073107),(1783,9150301217023463555192),(1784,9076784491345179041942),(1785,9150598491985956544632),(1786,77078171598925696362324088),(1787,188022998622239),(1788,1008928926910218396),(1792,1157562008867946598),(1796,14093884496541143916583),(1797,1927609368179474524),(1802,9408956494009484279928),(1803,616567892894381771112538046560),(1806,77380661429853468113625260),(1807,75264524615086170844102863),(1811,1139547611097391305),(1812,38085074311364760010285086),(1814,139104663568484),(1817,9408924972110761820336),(1818,702645113142878232),(1822,1153058410180837591),(1831,1148557009576755357),(1833,51682885410841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2754795 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83c276830519e5 0xe41ed892f1146 0xb4a01cc3df0b12 0xa0c01c88bd01fe) (w 0xf41ed81c88073 0x9f436441c99146 0x51a141c4d5084a 0x13220a3c1c901fe)) (q (w 0x1bc4341868d0b36 0xe0c0dc42d38dda 0x1cdc37786211aa2 0x103445c8a071586) (w 0x7f40a388b10062 0x3fc26a84250506 0x304a0a3c7370392 0x18840bf85e90126))) (q (q (w 0x13541ef87370db2 0x1354212826c8127 0x1cc1f941b98e6e 0x98c00a83bd0016) (w 0x6e423483cb0e6e 0x141e8401589aa 0x11a42688cf7002a 0x1bdc39b80930372)) (q (w 0x13540a381350072 0xd8c5328c8e800b 0x2a6415f8a4113da 0x2a3c1bf8531002b) (w 0x9f423882d3064a 0x1cdc2c483cb0aca 0x1426a81470072 0xdfc694801480e7)))) (q (q (q (w 0x1bc41f48325151e 0x1cc0dc852b16f6 0x1cdc2c484d5000a 0x160a380390dee) (w 0x1600283a907b6 0x1ad200ac03102f5 0x25744d686a309ae 0x17e401cce2d0e6e)) (q (w 0x2bba039c00512fa 0xe403985f90062 0x160028851000a 0x17f201cca4d01e5) (w 0x1a6471e40738062 0x3ce105899a8127 0x12bc4be8abf1505 0x382459c4147824e))) (q (q (w 0x5ee1b089f3143a 0x2fba0dccd7702c1 0x7944fe41c98a32 0x9b6232826084c7) (w 0x1ab4337875510ad 0x103c29a42839afe 0x83432a42d3880a 0xea632c899e86ff)) (q (w 0x267c01885e3132d 0xc221e5c9950cb2 0xfca184c2e5068a 0x1c941dd43d19962) (w 0xfa6414839687b7 0x103622285ff19c9 0x1114206885112f9 0x15841e584d909ea))))) (q (q (q (q (w 0x10362fb88008797 0x83c26c83cd12ca 0xac2207c27f088a 0x1962208c2e5151e) (w 0x10961e58561081e 0xeec25183870799 0x20cc212899f09be 0x158413f83cb081e)) (q (w 0x8161de82048777 0x10ac65243cb8006 0xea2207ca8f0686 0xb9420744258872) (w 0x10962128560881f 0x11a633e86930561 0x148c3618d2513c1 0x17fc47489811092))) (q (q (w 0x16bc2158c2488e3 0x13ac4e7873f0816 0x11c447b89d706c6 0x102e22283250dae) (w 0x11c639f82af0731 0x8dc19b83ed1545 0x1cfc23882ed04ca 0x124222800311fe)) (q (w 0x159c2b2800f0816 0x2dbc29e85690abe 0xe7469a812702b2 0x83c07f84d908a2) (w 0x109409a827f001a 0xac21ddc5610776 0x9e2205c67f0d2a 0x4d42218201146a)))) (q (q (q (w 0x206448b427984fe 0x22644fc8880884b 0x3d408684368887 0xf3c1d58cb68937) (w 0x247c1d5c6a90b32 0x1584428806f00d2 0x8d616582348993 0xe92268c53d0a75)) (q (w 0x1bac18743a59086 0x3dc1e786a9196e 0x484093891f074a 0x158426484dd04fe) (w 0x134626884ca861f 0x1342275c4dd079e 0x146427584251536 0x55c43f80f701de))) (q (q (w 0xbac430830f1252 0x158413f813509ba 0xc3e42884c90776 0x124a264c1f51b51) (w 0xd1c4e944938e6a 0x902268c8d711ea 0x90655c827f0926 0x2bb4286854f0a75)) (q (w 0x5fc39a803307c2 0x7d41ef8a8f0bf6 0x214413f824103a6 0x1584187839d0776) (w 0x8d40a6821a8067 0x31c42ef83090432 0xb4c20c8df907b2 0xd0c366840f109a)))))) (q (q (q (q (q (w 0xcc35383450e3e 0xe741728a8f1572 0x16242b0827f061e 0x146c46540338776) (w 0xe4c1648ab08433 0xf344b243098732 0x2cc2187c4dd08a2 0x1ac44b81e508c6)) (q (w 0x26b21e6c51f0992 0x27e447b44eb8066 0x14c626e81a10a57 0x14c44be83cd0a55) (w 0x147c36f8865143a 0x9fc192810d11b2 0xb0a1e6c6c301ee 0x1b7c22f83630662))) (q (q (w 0x27ec5388593112e 0x82c46c81010f22 0x21ec43a887903a6 0x14c41f582eb02ae) (w 0x153c2fc897d157e 0xbcc264851911ee 0x9fc03686c3079a 0xcc4e183bb0ac2)) (q (w 0x115c1fd42c381ee 0xf345068592879b 0x74c46c81010a36 0x137412082eb02ae) (w 0x132447b83630a9e 0xdcc1798ceb04fe 0xb0c1ce82e9151e 0x158413f800301ee)))) (q (q (q (w 0x133a120c0330776 0x24944be8abf1536 0x2b02161c965024e 0xa6a175c3b108c6) (w 0xbac161867f0d2a 0x32c077851b03ca 0x126c1f682db11b2 0xcc2b083bb04fe)) (q (w 0x297c35482448587 0x12941e580a30a02 0x2afc0a38a9b10c2 0x79409382eb12fa) (w 0x3bc46c89650a36 0x162413f80cb01ea 0x225c2b089250776 0x275c120823704b6))) (q (q (w 0x2592051c4eb0066 0x2afa0a3c121024e 0x28c0ab82458bf2 0xb0c2b0814704fe) (w 0xcc4eb8241112e 0x146c29940a389d6 0x21a426642db8a1a 0xbae13f842f0342)) (q (w 0xe0417581f50329 0x1a41008965093a 0x17e44be8abf061e 0xb0c11b825d0146) (w 0x275c120814704fe 0xcc44b84eb0ac2 0x6561878cea8147 0x28744fc88f703ea))))) (q (q (q (q (w 0xe7436186df10ca 0x9fc0518325151e 0x15844eb824105b6 0x28e1dd803309d6) (w 0x352c15c833f0e81 0x9fc1a88a330b46 0x28c10581948587 0x9fc4eb84eb0482)) (q (w 0x812051c0330ac2 0x28a0cac501094a 0x26b2051c5610872 0x158c4e742058bba) (w 0xf6c16589250f5e 0x18dc02182a68483 0xe141c3870702b2 0xefc02b897c8087))) (q (q (w 0x1b4404784410bce 0x209c41289fb0dc6 0x147c03684650daa 0x15c32189ce80af) (w 0xa941cb820b112e 0xa1c3168299053e 0x124278815880af 0x17d425f8a9b1276)) (q (w 0x10c02b870f0d1a 0x1a9c13f8147080e 0x2a3c1ce86d7064a 0x249416589e711b2) (w 0x23dc556853d1372 0x15ec0c0838107b6 0x9042b882bb021a 0x1bc246892080af)))) (q (q (q (w 0x3dc00181570056 0xe1438382a6811f 0x11e404f8a3515fa 0xac0358145048e) (w 0xb2c4f386d704fe 0x27220acc0f70006 0xa6623c870f0c86 0x16d434b870909e1)) (q (w 0xa6417182e1048e 0x56c1058387013e 0x3dc04784c302b2 0x15ec2bb80570006) (w 0x1a9c13f89b90482 0x249416589e70dae 0x1a2c46d405787b6 0x9fc0ad83871b3e))) (q (q (w 0x15c32482cb13ce 0x3dc1ed89250dae 0x27f43098430811f 0x25f451a84630916) (w 0x9c0a288970a6e 0x23c035806f005a 0x24941928589098e 0x2ab4547839d0a3e)) (q (w 0x23642bd88f703b2 0x367a013c3db021a 0x55c1c3802b08f2 0x9fc07b802717d6) (w 0x15c32482cb13ce 0x9e1ed89250dae 0x1ed4021868d1b3d 0xe040138147080e))))))) (q (q (q (q (q (q (w 0x15ec2b88aad0302 0x279c15d810d04fe 0x1b5c02b86490596 0xc02013c3db124a) (w 0x1c4c33d868f070e 0x9c3d7821b0e2e 0x1a9c13f80570c92 0x249416589e70dae)) (q (w 0x179c4dc402787b6 0x9c6728abe805b 0x158405183db0776 0x5cc0c040278066) (w 0xf6c67240438702 0x158401980a3157e 0x14641a1839c80af 0x8d410d406b8a1a))) (q (q (w 0xb4c55689e7124e 0xd0c207834518f2 0x9fc1ce82e914c6 0xf6c49286a70dee) (w 0xf6c135408f84f2 0x27e2b080330146 0x5164138a6705fd 0x51c4b282150085)) (q (w 0x249451a81f504f2 0x131c1e8404387b6 0x1ebc0ab897d0ae2 0x8d4179803719ca) (w 0x249413f84370086 0x3bc4b2403787b6 0xde1ed803701ee 0x25f454d845507f1)))) (q (q (q (w 0x854001800b124a 0x5142c74043824e 0x132c267853d091e 0x18460587ee828b) (w 0x49c2318145077e 0x1a9c0a580430196 0x225c0e98589011e 0x1ac02b80370a26)) (q (w 0x27c51a83bb004e 0x158405183db124a 0x102c26740438066 0x49c02181570092) (w 0x9c02b809f006e 0x158401980a30d4e 0x7c129402784fe 0xde05081608067))) (q (q (w 0x34640e981e505dd 0x12bc28c85890312 0x10f414881be8087 0x209c138835d0356) (w 0x29bc0848a0311ee 0x255c56b8cf5186a 0x270c0e981f50556 0x1b0c248851912c6)) (q (w 0x230a024c9d70a8e 0xc2c21e8291078e 0x29bc084861504e2 0x14644ab8ad719ea) (w 0x15e2a386c30922 0xb0c58984f70931 0x283c1a8845712fa 0x63447b889716c6))))) (q (q (q (q (w 0x12402b81d903ca 0x16244b189251386 0x1b0c24884af0a32 0x10c06a80e50a8e) (w 0x73a024c27f13ae 0x21c07d857f1bde 0xaec0868027095e 0xc0c3a086d7012a)) (q (w 0x2a3c0fa892504fe 0x9c0f2810880c3 0x236428f89d7064a 0x1ae54789d5021a) (w 0x225c0308457165d 0x28cc361851f00d6 0x43416589d511b2 0x16244928325151e))) (q (q (w 0x1864eb80270a8e 0x299c2818def1625 0x8d41ab86ff10ea 0x27542d1838f0d86) (w 0x7d42c487350572 0xd440138547095e 0x1d02035c92504fe 0xd440358087807a)) (q (w 0x9fc4eb8589124a 0x9a035c061004e 0x1a4274408f807a 0x37bc4b2815102aa) (w 0x9c257827f03ea 0x27e0918634812b 0x12bc2068d3509d2 0x28e13f802703ea)))) (q (q (q (w 0x247a07dc11f0a11 0x5440aa83ef196e 0x28c005811f01f6 0x10bc01384af03ea) (w 0x247a005c27f08d2 0x197c32d865d00aa 0x9fc1c982e50e82 0x20a4043405583ea)) (q (w 0xe4c0138055066e 0x28cc2d181f504fe 0x11a4217800b046a 0x2e21b821d04fe) (w 0x236441480cd0189 0x26b41c980490e82 0x7d411a8a330b46 0x9c21b821d04fe))) (q (q (w 0x2c4cf808f073a 0x10c07280568093 0x106c46c89ad03ca 0x12404a8def016a) (w 0x1ac0478897073a 0x2c4e189d7133e 0x2e13f802700da 0x10dc10e8a3504d5)) (q (w 0xac2021c00b03ea 0x23ba024c67b0d1e 0xf7c6b1817f0bde 0x24c46228b350392) (w 0x358c47740558922 0x23442488a3503ea 0x9c0e485f71356 0x304a02bc659043a)))))) (q (q (q (q (q (w 0x12c079406b8566 0x2c4c4be84570672 0x225c62f84610b1a 0x30d44f881df104a) (w 0x23dc08c8df70a92 0x1c944cf80430a32 0xfdc257827f1b0e 0x12440b08437043a)) (q (w 0x1ae03582c9004e 0x236447b85191ac5 0x21e2488161133e 0x279c1328c1d0721) (w 0x7d427e8086811f 0xfdc013806b0402 0x1022035c437043a 0x22a04ac19b030a))) (q (q (w 0x305440b80e50f22 0x99c1ab81191bee 0x270c414808f0722 0x216a045c7290a92) (w 0x1c3c0f68505089e 0x9741b483231886 0x80444b88d90116 0x146451a85130e52)) (q (w 0x267c02188f7139e 0x1b420882b3073a 0x1242178027095e 0x10dc10e83f704fe) (w 0x147c045408f80d6 0xe74100889711b2 0x273c1a28a350a26 0x1b44cf804311ee)))) (q (q (q (w 0x9fc024842f004e 0x1ac21b821d07ee 0x10e27e808f0592 0xd1451a820100ad) (w 0xfdc13f842f0ca2 0x1260218437043a 0x267446b816311e9 0x10c0248c2080af)) (q (w 0x1260b080268087 0x235c361851f09a1 0x62a035c9d3133a 0xc447888d303b2) (w 0x9c04380270bd2 0x21ec5d582fc8117 0x27841b18997057a 0xc409781190aaa))) (q (q (w 0x9c045899f11da 0x23746f286e48117 0x1ac04589a311f6 0x1540248043004e) (w 0x12601380490db2 0x9fc1be827b0335 0x252045c201086e 0xb24100843704f6)) (q (w 0x10c3a0812f0946 0x9c01e80490116 0x12bc1ff81c48093 0xe3a04ac027011f) (w 0xac1398237161e 0x10c21b827f02b6 0x252051c049041e 0x12402180a309ca))))) (q (q (q (q (w 0x10c15980948093 0x138c2d08c08812b 0x3240a881550386 0x25f2051c821023e) (w 0x30441ff89cf005a 0x28c091809f02a2 0x10bc139838f0732 0x19fc01381f508d2)) (q (w 0x12402182b30016 0x10dc13f82b104f6 0x138c1ff8844805b 0x2c01682f302b6) (w 0x10c013827f0566 0x2e12016c04903ea 0x25f436184910a7e 0x9c4e789d7135a))) (q (q (w 0x874211839d07fe 0x361c39e8043004e 0x9fc21b802d0592 0x2082051c04903ea) (w 0x28c04f84e309ea 0x8b402481f504fe 0xd9c41040a3805a 0xc42fe809f09ce)) (q (w 0xb411680a30016 0x10c13f804903ea 0x8741db800a805b 0x1260168043086e) (w 0x240a04fcc0d11d9 0x12bc0e288c9181a 0xe74051c043004e 0xb410e827f0926)))) (q (q (q (w 0xc22024c4370092 0x9fc024812f0e76 0xd1a024c02d086e 0x1b0c47b88d90a3e) (w 0x1240fa80a2816b 0x2b5a051c02702c2 0x17b44de40c58d86 0x2adc0e48ad68193)) (q (w 0xe7406489790d86 0x20a41c88357007a 0x4bc39d80850592 0x8040fa80a30062) (w 0x9c257804903a6 0x10c21b821d04fe 0x268a024c02d0ca2 0x230a042c027013e))) (q (q (w 0x2094185843d0112 0x42440482710522 0x3144ab89670556 0x22628c849103a6) (w 0xfc3d480e5171d 0x9c4148830b074e 0x202461a80b70c06 0x6244ab89670212)) (q (w 0x27e28c8491018a 0x21fc1398c2f0b7d 0x9c257827f0572 0x63401f80ea8147) (w 0x278c57d80b70042 0x2c6406880a10dbe 0x21d443b8a6713f6 0x28c1c783570dfe)))))))) (q (q (q (q (q (q (q (w 0x1b428c8089013e 0x194413f8027026a 0x21455b84370d86 0xb40248aa90016) (w 0xfe01384af0086 0x3cc029844d02bd 0x2c4c038838f07ea 0x110c66883ad08ae)) (q (w 0x74c0ef80a10b1a 0x30d4533882510f2 0x124440789f11686 0x23ec6f281191bee) (w 0x9fc0428ab7007e 0x2c0138651095e 0x10c01680491552 0x252005c02702c2))) (q (q (w 0x1cfc0988d870592 0x874016800b041e 0x161a005c27f086e 0x4cc0088a35042e) (w 0x4345478027095e 0x20ec47384e3041e 0x7dc6f7402d8e7e 0x9fc554802d0262)) (q (w 0x138c27a8027095e 0xe5c139829c805b 0x307c4eb836d0e56 0xc7c1ff88f70a46) (w 0x4341928027095e 0x56c0388a8f073a 0xb444486d71612 0x34d427a800b02aa)))) (q (q (q (w 0xb6271827f041e 0xb401fc73d0679 0xb6107827f09c6 0x83c13f84e5007d) (w 0x71451a88fe807f 0xfc10783ff124a 0x10e0168027095e 0xffc492813111fd)) (q (w 0xfc016827f0086 0x3244244402d804e 0x20a432187530cd2 0x29aa01fc8ff0a26) (w 0x225c021c9f108c6 0x74c10585491bee 0x9c550839711ee 0xac03a404984fe))) (q (q (w 0x30dc69a815b053a 0x279c0248383055e 0x24944be85190dae 0xaec165827f133e) (w 0x13a40058a8f073a 0xae01384af005a 0x177c662803f0dad 0x2c15d82cb0056)) (q (w 0x8646b1402b805a 0x12444b888cb11d2 0xae27e802a807f 0x12613f82dd1b21) (w 0x2a8432482931b3d 0x17ec2f480871372 0x1b5c086827f004e 0x22240bf82cb13ce))))) (q (q (q (q (w 0x1b5a03ac04907be 0x2261658a8f1c3a 0x22204ac91d0849 0xac03a80951052) (w 0xb400582bb026a 0x75c447402b8dee 0x1d643f88ed119e 0x22601885e9132d)) (q (w 0x1b7a04ac02d08ed 0x28e36180a182d2 0x329c61a40c98a32 0x34401087a90a8a) (w 0x201c36386c50c32 0x209c59889fd14ce 0x2264136846503ca 0x146406489cb11ba))) (q (q (w 0x9c0368491012a 0x2a3c1ce810d064a 0x222436b82870056 0x23ea04ac00b0ca2) (w 0x2882064c8dd1ac6 0x146455b80c90d86 0x307a066c491095e 0x268c46788ed0a46)) (q (w 0x3ae1ab80cd819a 0x25410583510606 0x9c13f86511112 0x2a3c1ce810d064a) (w 0x256015802d0016 0x1ac15c80eb072d 0xe74086832504fe 0xac016800b151e)))) (q (q (q (w 0x3ae013820b012a 0x245c018840d1249 0x19400880071032 0x4d410580eb06a2) (w 0x1844cf406584fe 0x5fc51983e880c3 0x3ae2fb85ff1226 0x12544e981b91339)) (q (w 0xc402d84251466 0x16c075806080b7 0xb2c13f8027026a 0xac016800b0576) (w 0x32204ac1f5012a 0x124404285190212 0xe740868325004e 0x25403a802b151e))) (q (q (w 0x2c086802d00ca 0x12bc55b809e8057 0x23ec0218df680cb 0x2adc28c80651132) (w 0xc940664043895e 0x1bdc547839d021a 0x2c01388ed06c6 0x1544cf4065805a)) (q (w 0x1944d187290e4a 0x2c547810d004e 0x15a02ac02b005a 0x2a3c1ce810d0bf6) (w 0xac3948027005a 0x9c39280870016 0x2c015802d021a 0x124405180c880af)))))) (q (q (q (q (q (w 0xe7408683250a32 0x15402b800b151e 0x2d44eb4065804e 0x434032806b0e76) (w 0xb40058a8f073a 0x19602b80550056 0xc6c606851f117d 0x23740b188fa80d7)) (q (w 0x15402b806500d6 0xe740868325004e 0xc6a02ac00b151e 0x2a3c1ce8519064a) (w 0x28402d40578016 0xe1c1658325026a 0x146401580270d86 0x18413f8a8f073a))) (q (q (w 0xb437b805500ae 0xf8403040578016 0xf7c609817e80b7 0xb402d872911fe) (w 0x15c02a800b0056 0x5541b38b0880b7 0x179c4c0406189ce 0x38044e9806100cb)) (q (w 0x16c01887250e76 0xac1c3827f00ae 0x25c202bc0550016 0x2674030805b8bce) (w 0x9fc018873b132e 0x15c02a802b070e 0x268a02ac02d0016 0x148c49887290636)))) (q (q (q (w 0x15c4678055133e 0x434192802d0056 0x2e0058a8f073a 0x274a015c3ff004d) (w 0x17a401589d70a72 0x273c16e8e16805b 0x9fc2f4802d146a 0x83c2c481351032)) (q (w 0x4c4047402d8056 0x9c13f8ba5139e 0x1bdc01581351032 0xac102402d805a) (w 0x2c02015cba5005a 0x7940c4402d83ea 0x19c51a889713ae 0x37dc02ac8f703ea))) (q (q (w 0x2594068880313e2 0x3dc065899f11b2 0x206400580ef01ea 0xf7c0bf8243026a) (w 0x17ac01381610056 0x209c13640578bd2 0x2a4c24f8a671116 0x21244c089710432)) (q (w 0x2c07a80cb0bce 0x12440b081351032 0x186015802700ae 0x18402dc65300b5) (w 0x15c0b0800b0196 0x582030c02b004e 0x1c94032805b80b6 0x10c02d89a280cb))))) (q (q (q (q (w 0x82c0a68adb007e 0x19403081d303ea 0x3d4065827f00da 0x58402b802b0016) (w 0x2e6a01fc2dd004e 0x16e0b080438a32 0x18624a82ed1465 0x276c2aa88ed1496)) (q (w 0x2674060880313e2 0x32c13f805b119e 0x4d440c800b01ea 0x90c1e1802b0922) (w 0x2b6a032c027007e 0x385c4d18129029a 0x4d440c800b04fe 0x19e01f82dd0056))) (q (q (w 0x7d40a68adb156d 0x2c01384af04fe 0x1844e9406b85ba 0x152403584fd11f6) (w 0x34440189f113b6 0x32c13f806500ce 0x124409a88190016 0x18601f8243004e)) (q (w 0x1c944ce804313a5 0x90c1e180610e76 0xac00580cb007e 0x25f2015c02702c2) (w 0xac02b85c5180e 0x2b2c068402b8bda 0xffc00580cb0cb2 0x358c02a403f804e)))) (q (q (q (w 0x12440658c1302fe 0x3bc07b8965124a 0x3d401f88d90a46 0x9c1ef81610016) (w 0x10c51c80348087 0x4d41ef806907a6 0x2c07780f712ca 0xd6015803f1372)) (q (w 0x83c0988a35011d 0x2114492827f004e 0x1632021c03f006a 0x15602d854707c6) (w 0x1ca45508df711ed 0x267c02a89d70ce6 0x27c441388450086 0x25f4060880314ce))) (q (q (w 0x23644dc8523006a 0x32c13f803f124a 0x584015800b01ea 0x18cc27f4035804e) (w 0x256c5de809d0aa2 0x27c429184910656 0x2b1c4368803143a 0xfe0b086c30182)) (q (w 0xb4478875b1349 0x12427380a9137a 0x3bc416827f07be 0xb7c1ce852301ee) (w 0x3d44698027095e 0xac00580350062 0x4c401f89b68087 0x34144de8d3311e2))))))) (q (q (q (q (q (q (w 0x109416e827f00da 0x30440189f1026a 0x234c065804312ea 0x2c07a80350062) (w 0x25d201fc0270056 0xb7c1ce80431aee 0xfc4cb8027095e 0x12601a80310056)) (q (w 0x127c5cf82611125 0x32b44de8187029a 0xfc4cb80491c02 0x10c0608a67104e) (w 0xb7c469839d0a46 0xac01a8031084a 0x12bc00580cb01ea 0x2692005c135004e))) (q (q (w 0x25d2013c0310bf2 0xc140188027144e 0x90c2f4802b8e4a 0xd42f6802a806b) (w 0x5545868b088057 0x23c40658ac509ce 0x303432981d312ea 0x26cc4de81b51aee)) (q (w 0x2c03686510bd2 0xd601583050062 0x12bc55b8d411361 0xfe01881b9137a) (w 0xfc09e817911b9 0xd412181b913a6 0xc421283050a32 0xafc0158491026a)))) (q (q (q (w 0xc40d940358016 0x17a44ce402b8056 0x265c47688cf027a 0x4d40188425060a) (w 0x5e40158433006a 0x2e9400582bf0922 0xd62f989b08057 0x114441080ed1b31)) (q (w 0x10941828201161a 0xfe26f81350062 0x1ef43c4823d0321 0xcbc0ec880515d6) (w 0x23bc28c88d11592 0x10e11f85f3132a 0x10c024c5f31349 0x320c20c803f0087))) (q (q (w 0xf6433d867f0162 0x2c01a872515b6 0x1a8c26f83050062 0x1944355802b069e) (w 0xd46b58980806b 0xac1a784df060a 0x1ca01ac2430d56 0x269202ac2430ca2)) (q (w 0x2fc2f48c8d01c2 0x2fac20c8821007e 0x49435781a1037a 0x137c01881f5005a) (w 0xafc12186510d46 0xd402a86c30016 0x1aac015834f060a 0x20840908de8805b))))) (q (q (q (q (w 0x10c1008b0d08a2 0xc40058055005a 0xac1a784df060a 0x2e9412186510d56) (w 0x14b423d8d30805b 0xd3c26f8174806b 0x1ca015c6ab0056 0xae016802b07be)) (q (w 0xd3c297803108d9 0xae01586ab02c2 0x137425785990749 0x188c34584bc805b) (w 0xc41d4403f8aee 0x15608c84288087 0x15e44683ff112d 0x16e0b680f10339))) (q (q (w 0x2592030c485073d 0x120413a40658bee 0x1a616684aa80cf 0x26a035c4dd0379) (w 0x20540b040758e46 0x21e1048446810b 0x20a047c4e30fed 0xc4095408388fe)) (q (w 0x26e5558160812b 0x370204ec4c502c1 0x1814420409f8c06 0x28e3018cdc8143) (w 0x7e2054c4bb02c1 0x151c08340b1821a 0x2fe0da8160816b 0x582060c1f10695)))) (q (q (q (w 0x8ac08840c981b2 0x366036811c819b 0x150a070c683040d 0x28cc06040eb8a22) (w 0x3be3528d0681db 0x3ce197851f04c5 0x28c4416803100c9 0x17b441640659002)) (q (w 0x259457080af0062 0x21cc21e849681eb 0x151c3158d6f1b46 0x120414a40f78d86) (w 0x18ec3458d5e81f7 0xf9411841079aea 0x5ac20084f318ae 0x2ec01d80010f06))) (q (q (w 0x163c22d807c8003 0x1ba4000864504ae 0x2b1c3f88b47083e 0x2e3c4f687610f6e) (w 0x1dd40a1803b0982 0x2ec07188310ab6 0x64c52189ec8003 0x29e2000c0e30002)) (q (w 0x7400b8a6d0cea 0x297440940178036 0x40c8878714ee 0x156c3ba8143002e) (w 0xac458400181c6 0x135c11140178062 0x1f601882768037 0x5b40b7809901e9)))))) (q (q (q (q (q (w 0x267a04cc1cb039e 0x10e021802b15ea 0xb0205dc7691389 0x10ec25940f58652) (w 0x1a9c2b54109896a 0x1562a480548223 0x24ca08ec36f1019 0xa4a08fc5650c7a)) (q (w 0x18ec719812196ca 0x4a61048b268247 0x4c007800900c9 0x176c0288ace8013) (w 0x18ec50486a5020e 0x3e2b38d750d16 0x2423d86250ccd 0x22007c00f07aa))) (q (q (w 0x83c5db8bc9006a 0x16bc21580088027 0xd626a827d062e 0x842028c5750011) (w 0x1ab442b82bf17be 0x4ae03385cc820f 0x44003800d00c9 0x27ec3a48590800f)) (q (w 0x3622006c51914ce 0x10c45640118216 0x4f623d80088267 0x35d434581230c46) (w 0x48e33287270ace 0x5160d381af0a75 0x1ca4292803f0011 0x38c62c403f8c76)))) (q (q (q (w 0x536164829a8297 0x24020a8c227154d 0x92455340d781ae 0x55e4f289ae82ab) (w 0x56619486c70cc1 0x35c5c781710f51 0x30c4167415b80da 0xd7c3d4415f81f2)) (q (w 0x26ba0b1c14106b2 0x17dc610891f0e36 0x20ac075854c82d3 0x141c0ee81030556) (w 0x40e1ab816881d7 0x3640718063020d 0x299c06b80e90076 0x1d7415f82d710ae))) (q (q (w 0x41a031c6ad10be 0x94c2ff81eb05aa 0xb5c69f85b900c6 0x3a415f815901ae) (w 0x1d743d18bab00da 0x14644e38a6710be 0x1ab442b89fb0db2 0x14640d48c5880c7)) (q (w 0xb1c05b82f881af 0x17542ae858c816f 0x782083c3b907fa 0x3440386e30042) (w 0xee20acc51913f6 0x1f6c0ec8d7f1056 0x5140b18c970742 0x299c42f8bab06be))))) (q (q (q (q (w 0x27ec36c8519138e 0x58e18586ad10ae 0x63c0c680a7060d 0x20f43e480d70666) (w 0x1e6c3ce87990fe6 0x17fc28c82510466 0x78425640a78bee 0x3620b5c51918b2)) (q (w 0x36b201dc03b0272 0xe8417c8d7f03c2 0x94c0b580b70076 0x38a405d828f014e) (w 0x1d9c3d18bab02c6 0x21745388a6710be 0x27ec36c8519138e 0x17dc0ac830b00c6))) (q (q (w 0xee35688570bfe 0x325c41b80e501ad 0x7412940a78eb2 0x64019401d8046) (w 0x29c11d801d095a 0x1e8c0ac830b0076 0x14644e38a6710be 0x1ab442b89fb0db2)) (q (w 0x662fb85ff00c6 0x234c394810d0115 0x33bc428401d9162 0x35400e863b0047) (w 0x45c17c84c10472 0x1f3c1b280eb028a 0x32c20e83b90fba 0x3440386e30ce2)))) (q (q (q (w 0x1b461086f70dbe 0x299c42f877d1756 0x14644e3885d14e2 0x1ab442b89fb0db2) (w 0xce2fb85ff0bd6 0xbe431d82390045 0x30840758145003a 0x299c42f877d1756)) (q (w 0x14644e3885d14e2 0x1ab442b89fb0db2 0x1ff4083401d8bd6 0xd943e887d70fbe) (w 0xa0c6d680cb003a 0xcc41388c591b5e 0x27ec53386f70066 0x1ab442e8a7110ae))) (q (q (w 0x17dc2ff84af0a32 0x201a00ec25504ae 0xa0a006c00d0042 0x341388c590042) (w 0x12bc0318019003a 0x215c61086510dee 0x3608185190d5a 0x23c44698371036d)) (q (w 0x6342c6853d097a 0x40441585d503a6 0x1b045b882f90462 0xc9440f86db1b5a) (w 0x1bdc0ac8e2903c2 0x2eac6108651000e 0x271c42e8a7110be 0x37dc4fd86d90a32))))))))) (q (q (q (q (q (q (q (q (w 0x17fc2f5885513e2 0x34401b80210bee 0x66356885714ce 0x26c1e4867116e1) (w 0x329c1dc8109096a 0x1f543e987df0fd6 0x95c12a83650fa2 0x17fc2fb80210032)) (q (w 0x37dc06880370bd6 0x40c00684730922 0x1b461086510dee 0x215c533885f1756) (w 0x1964356885513e2 0x1be40908296801b 0x7624087270c76 0x30840038123123d))) (q (q (w 0xcec00e896e8047 0x1c2f585ff0046 0xd5c00683ff1842 0xb140238990801b) (w 0x2a9c42883cf0cfa 0x269c47285d3160e 0x1c59c82390496 0x1d745d585f7001a)) (q (w 0x18ec35286ad10be 0x22ba006cc21123e 0x12bc012801d8016 0x24d402840238bee) (w 0x23bc048872906de 0x3401184731bee 0x21544f8891f0d4a 0x194400386590d5a)))) (q (q (q (w 0x2612006c5f71842 0x341ff891f0246 0x3661080070bee 0x6401081e11b79) (w 0x6623980d1006e 0x8a010c13f0f51 0x26140b483571672 0x584356885f1756)) (q (w 0xce006824d0bee 0x16e4144814518b5 0x1ab442f8bab1672 0xdc0118018806f) (w 0x27ec4e3826902b2 0x217c42b8bab14ce 0xcc36c85190d5a 0x17fc61086510dee))) (q (q (w 0x1964006824d0bee 0x18ec332800e8033 0x159c3d7825b0e4e 0x11cc00682a9000e) (w 0x641ff8c210ca2 0xf3c1f8400d923e 0x6600689b0801f 0x8e16b8db7013d)) (q (w 0xce39c8321018d 0x38404a4037827a 0x159c2d280670c62 0x135c018872300ea) (w 0x11e71383888077 0xec2d28e1f006d 0xde26b87230ace 0xee45783dd11dd))))) (q (q (q (q (w 0x2bc5fc8519064d 0x18e28d83b480a3 0x1944057851917f1 0x1d632880af064e) (w 0x1463288a5900a1 0x30c0f88a330681 0x17e401d408b800e 0x11a01dc6990116)) (q (w 0x1944057803b00c6 0x1d402884db0a1a 0x11e39880928077 0xc402384db0bf9) (w 0x14644e840478076 0xc42f4896c80a3 0x3d41968a9080c7 0x18c02840759436))) (q (q (w 0x144044899c80a3 0x234201dc03b008e 0x234a023c9b11c9e 0x11c2f189bd1c9e) (w 0x1a64018850d0a36 0x25b428c8616808f 0x1f401d80470062 0x28cc64280988077)) (q (w 0x8bc0ed40478102 0x27cc4f68bb101be 0xecc3ba87731566 0x162c2a58645197a) (w 0x14615f851b0a2e 0x1f940d1807f01f9 0x352c1c7825f00d2 0x18e00381f1069a)))) (q (q (q (w 0x70c07e80290aa5 0x68c040819f02da 0x225c031836b1466 0x23dc0f8805113ba) (w 0x270c286850b149a 0x22e407186d912c6 0x1c28d88d9069a 0xa601d899f139e)) (q (w 0x30c1a680ed0115 0x142c47b4051800e 0x1434014873500a2 0x267c28d88d91172) (w 0x2ab43d740298076 0x18e00380c30f42 0x9aa008c7750021 0x236401489d700c6))) (q (q (w 0xec4cf850d0a36 0xa601d899f015a 0x2acc43d840300e9 0xd8c2ab87bd1756) (w 0xee36181c71ad2 0x12042d785230895 0x144ea850d09aa 0xa41358ce70e7e)) (q (w 0x1d629188be80d3 0x235c46e88d50075 0x38c29185150a42 0x7f401dc07500da) (w 0x1cf401b84d70b52 0x143400281491c6a 0xea03ac02900d2 0xdc71a80750ad2)))))) (q (q (q (q (q (w 0x1a428680050292 0x19c2fe40378052 0xdc10485af1792 0x1a426b80310e7a) (w 0xed201bc0290a1a 0xf7c00281490a46 0x16bc32880af0412 0x6c019800908f6)) (q (w 0xdc39c84d70a1a 0x91200dc02900d2 0x216a014c01b095e 0xce6be84cd0a0a) (w 0x6c40ff81df112d 0x5740198101028e 0x189c5578c81033a 0x178c4dc86a90052))) (q (q (w 0x23dc1b1854f057e 0x804031805113ae 0x146c46c834d0f42 0x27541358735135a) (w 0x14644cf801b0a1a 0x148c4ea4029933e 0xce014801b01fe 0x9ac26c873f0025)) (q (w 0x6c014803311b2 0x34e2009c01b0056 0x38c2ad80010eea 0x2e541d1400183c6) (w 0x2fea00dcab314ce 0xbda014c007149a 0xce52682bf18a2 0xafc08781050451)))) (q (q (q (w 0x22e44b189c30066 0x225c00d83ae806f 0x41928029135a 0x270c0d28c7d13ae) (w 0x1cd400980e312c6 0x22e44cf828113aa 0x6c008400184d6 0x447b8011935a)) (q (w 0x22e44cf80e30026 0xa66f880088003 0xe600381f10071 0x31bc20a854b0145) (w 0x12b436d82ab0b2e 0x1df453389fb105e 0x11a01dc6c30eea 0xae404180b31912))) (q (q (w 0x40444b8059090a 0x38c69c89cd0286 0xea023c00703e2 0x4c02387750036) (w 0x275c071865112c6 0x1c189832d0222 0x1ea456381d08077 0xcc01b81ef0f6e)) (q (w 0x6c3de89631386 0xae44d688b901c6 0xc9401d81e7112e 0x27541898329065a) (w 0x4440f889d70072 0x22e44cf826b0026 0x1c673800111b2 0x38c00980108003))))) (q (q (q (q (w 0x22e44cf800111ee 0x36c1f38a1a8003 0x1c4f34011865e 0x6e0038a328027) (w 0x20a2019c0070121 0x1c3394037800e 0xee003884a8073 0xd52023c0070669)) (q (w 0x1c3a84051800e 0x1a6003859e80c7 0x30203ac007150d 0x1c0db407d800e) (w 0x206003813080ff 0x42003c0070161 0x29946f340118216 0x2260858a490107))) (q (q (w 0x22402c804d1371 0x275446c81d50022 0x23dc24084d5000a 0x4673826b09f6) (w 0x82426940119172 0x1cfc67380110113 0x84a000c00104d6 0x1c044dc4011879e)) (q (w 0x1ec03b8d3e8117 0x1154031804c80ef 0x13740928df114e6 0x1402026c5990d52) (w 0xbdc11c810108a6 0x22d43d889f305ea 0xafc1b180e7135a 0x23dc35484dd11b2)))) (q (q (q (w 0x22c1e789d7009a 0x1ee000826b19ce 0x2b643488455043d 0x1ec048c0ef11ca) (w 0x1374135808b079e 0x259203dc00119ce 0x22c2cc884f061a 0x339c26e807b0902)) (q (w 0x330203dc00104d6 0x14a44b58b330cae 0xd343d08ce108aa 0x24e1e784dd0e6a) (w 0x5dc5d586870a01 0x2d344fc823910f6 0x2561b183cf0d52 0x266202846b19c1))) (q (q (w 0xafc04a809313a9 0x23dc26e807b13ae 0x339c045826b009a 0x242026c99f0002) (w 0x259203dc3cf09ba 0x134287884f0632 0x16641e7826b00f6 0x40458ce709ba)) (q (w 0x122026c0730003 0x5fc024c5e90062 0x136026800107be 0x194405785ed004d) (w 0x22c2000c001009a 0x5844c740278bda 0x22e203dc001009b 0x246000898f08ce))))))) (q (q (q (q (q (q (w 0x231446c8a4d00d1 0x2754048899f0e7e 0x44c782bf007a 0x60c4c7409384d6) (w 0x2564dc88b90002 0x25403a831d13ad 0x263c04988f719ce 0x2444cf826b0002)) (q (w 0x1b0c21a89e28123 0x24e28c89d70a8e 0x275a04ac001131e 0x26e29e8547023a) (w 0x209436e88730045 0x25a011c8650f62 0x10f405088c30a3a 0x27c42bc8079096e))) (q (q (w 0x11741b0835b0046 0x26b2011c2bf0d86 0x379c3de8ab316ba 0x23dc04d80799372) (w 0x25e000898f0a92 0xdbc019857d1019 0x171401189d70137 0x44c7896300f2)) (q (w 0x2362011c0970ca2 0xdec5e8850509de 0x35d4079801306ee 0x184c36988970df2) (w 0x198c42d8457090a 0xe401986290382 0x28a44eb87290c76 0x1624000898f00f2)))) (q (q (q (w 0x4e01188f719ce 0x44c7823f1539 0x3cc44b4023857e 0x115c242861311b2) (w 0xe4314866300a2 0x14639480910c76 0x25402880231371 0x9ac04b8ce70026)) (q (w 0x33c4066401380f6 0x1d7450e817b160e 0x1b7c43788651756 0x270c2a386c30a32) (w 0x22a011c001131e 0x8c4eb80518136 0x263c08c88f7022a 0x4c03d826b0002))) (q (q (w 0x18ac58f81ee8027 0x1fc6b980468047 0x14f42a488f706de 0x30541628b78808f) (w 0x27c3ae816480f3 0x2ef4653880b08be 0x156468c80d114d2 0x146405f811b03d2)) (q (w 0x4d44b181a50922 0xcbc13586510122 0x1ea415f86c30a8e 0x275c01187ad0f2e) (w 0x270c1968001131e 0x1fe009807b0652 0x23dc1b18a5513f1 0x1ec000898f00fe))))) (q (q (q (q (w 0x46403c407f93ae 0x124428c805111ee 0x236403f8047057e 0xc94135807b065e) (w 0x44c789c30026 0xdc1bc8b7e8027 0x4112804c808f 0x267a026c8d913ae)) (q (w 0x244673801311ce 0x15b439f82b680a3 0x13424084e300a2 0x9ac6738013133e) (w 0x213c05c40518122 0x12e438185c91372 0x2eac6338b4310f6 0x285424887bd0f82))) (q (q (w 0x1cfc2c3811906c6 0x23dc2aa88e7127a 0xf144ea86c300a2 0x267c048826b009a) (w 0x263c4eb8ce70026 0x138c325404d8002 0x4c4cf809119ce 0x1dc0c94051809a)) (q (w 0x27cc069878905f2 0x2a43d887b706b2 0x124407385231492 0x46400289d5065e) (w 0x263c4e18963057e 0x75c009899f0002 0x225c028807791ee 0x13c1f9407991b2)))) (q (q (q (w 0x10b421380a50156 0x1cac4f482ad042e 0x834038848309c6 0x1e410684ed00a2) (w 0x4c4cf8091026a 0x13e0268ce707be 0x138c52d80450891 0x14b44f440458e56)) (q (w 0x138c0228e1508ea 0x4d4027820309da 0x267c0488ce707be 0x1da022c04d0026) (w 0x339c0268045011e 0x2364009899f0122 0xf5c0298136809f 0x10b421380a500c2))) (q (q (w 0x23f427682171c2a 0x225c038820d06fe 0x138c1ef8135009e 0x244673808f0902) (w 0x267c02680450e4e 0x37d41e0404f8026 0x1c9c02782031a5e 0x267c673804d008a)) (q (w 0x22da009c0910026 0xac44d40458056 0x13e000834e809b 0x13a028c02b115d) (w 0x1bec0bc405382c2 0xcbc027849101ce 0x132029c05300c3 0x4466801308ce)))))) (q (q (q (q (q (w 0x20c4c5404d80a6 0x265c15f811302c2 0x4cc4c188cf0062 0x1360098001009a) (w 0x162400980050719 0x13e2026c04d00c2 0x17cc02840538002 0x1862f9860880a3)) (q (w 0x2334015889b05a2 0x4c01888d30002 0x13446b88d5118e 0x1c60b08348809b) (w 0x9e0158031004d 0x182015c46700a5 0x265c4a78999082e 0xc409a80530056))) (q (q (w 0x144009402b8026 0x119c022402b8056 0x2674000898d0026 0x1cc009402b8056) (w 0x16b4293806680c3 0x1cf4729853d0b52 0x18402684e10412 0x144029802b0026)) (q (w 0x17e4304402b8026 0xc44db89bf12be 0x2634009817f01c6 0xac02280010056) (w 0x88421440018026 0xae2a389f10af2 0x13a022c9b30179 0xc4027804508ce)))) (q (q (q (w 0x4c05785ed0026 0x4a022c0010ca2 0x19440578045004e 0x1e02000c0130002) (w 0x15045098167045e 0x1b2c678835b0622 0x7c1a98bab00da 0xb6406780db160e)) (q (w 0x4e00082bf0eba 0x1d743be80f50041 0x866e882d8803f 0x234c478873f00d1) (w 0x18146b78998804f 0x13600689a2808b 0x82009c3290025 0x2010c32d04de))) (q (q (w 0x544000404f8bfe 0x38c4f289a480a3 0x92c25840538002 0x217c5d5875d1762) (w 0x26044bb806d0d5a 0x1860278001001a 0x2a9c0f182510add 0x2f3425440678002)) (q (w 0x964080810519e2 0xb6403389a703b6 0x13c4f28aa70542 0x299c3be83cf0d52) (w 0x7bc42a8a1d10ae 0x217c3ae80df1756 0x38c15f80010d5a 0x2794002899480cf))))) (q (q (q (q (w 0x14c000806701c6 0x279400c405380c2 0x14c030c00101c6 0x14c071805080a7) (w 0x4071815680a3 0xf4151405180a2 0x1f1201ec00100a2 0x44c2dc877d02aa)) (q (w 0x4356885f1756 0x14401e899080a7 0xf42f58000807b 0x4301814a807b) (w 0x217c3ae802080a3 0x26ca010c85713f6 0x1434095850f0bca 0x13ec0bf80e3177e))) (q (q (w 0x25dc30180011312 0x924258406783fa 0x23ca00fcbab003e 0x5ec5d8801f00ce) (w 0x217c42a875d01d2 0x38c356806d0042 0x13c01e86c30002 0x2ec2027c0010332)) (q (w 0x8407481ef003e 0x217c3ae8bab01c6 0x2a9a010c0010d5a 0x7bc361847d003e) (w 0xafc06f82851756 0x4356885f0eba 0x1b44cc8020803f 0x1ea46b2801e8043)))) (q (q (q (w 0xa14010801300a2 0x287442f8bab03de 0x4356806d10aa 0x14a009c03d009e) (w 0x4e030801301c6 0x4e009824f0001 0xa200fc28d0141 0x8626e812500d6)) (q (w 0xb2014c06f0755 0xea014c0290022 0x13740018127032a 0x2001c3cf0d52) (w 0xd8c66b402d923e 0x23bc08081df0a9e 0x14044488019132a 0xc3404c8457090a))) (q (q (w 0x16641e7800300ca 0x1374006802d0d52 0x17ec0bf85f70026 0xa2001c3df0002) (w 0x159401a8315109e 0x83c473873f0902 0x17ec0bf800309ba 0xf7c000800d0026)) (q (w 0x8403184208007 0x1aa42cc83cf11be 0xc09284dd005a 0xe00088510026) (w 0x8c28c8a6702b5 0xa14616804310ae 0xffc07489910d5a 0x25744c289b10922)))))))) (q (q (q (q (q (w 0x342fb8013134e 0x3da000c0030002 0x215c4fd806d0056 0x29c442a8a1d13e2) (w 0x11408986ad10ba 0x1ab442a8a1d0b12 0x400588aa8007 0xe9c05a8e0a8027)) (q (w 0x11640498d1906c2 0x1b0c37b89c30226 0xb9c0a640198002 0x40a940218002) (w 0xa600082ce8047 0xb22015c00105b9 0x4176402d8002 0x960008024806b))) (q (q (w 0x4ba01ec0010359 0x427e40438002 0x13e0008444808b 0x3c2028c001010d) (w 0x408640538002 0x18e00080f880c3 0x1a033c0010101 0x400540078002)) (q (w 0x16e000805a8017 0x57a00ec0010039 0x8c03340018002 0x18e031806480d3) (w 0x53a035cd170011 0x1d12037ca3b0c0a 0x28ec037843f003e 0x7ea00fc6c30dfe)))) (q (q (q (w 0x1cfc243861b000e 0x7cc49f806a800f 0x1be1c689d480d7 0x26e2039c04f1171) (w 0x1c40cb4077809e 0x8c52340719322 0x16c03240798e7a 0x136026899e80b7)) (q (w 0x19645c800d1179 0x8da035c2b700d5 0x860168021007a 0x7201ec05300c5) (w 0x196401280538bee 0x22e4012899e80c7 0x52031c00b00c6 0x9dc01280630016))) (q (q (w 0x5a00ac0630062 0xcc45aa40178bc6 0x31467a839b0616 0x147c2508d371406) (w 0x18e361854703c6 0x22e203dc1610029 0x62029c00b00a6 0x270c4d680630a32)) (q (w 0x14c089800300da 0x2ba001c01500f6 0xe00a80030372 0x7200cc02f046d) (w 0xe2c4d6402f813a 0xc0178547013a 0x2c6c4d24053802a 0xbc0298031013a))))) (q (q (q (q (w 0xe00a800300f6 0x178405740158cb2 0x544cf8031132e 0x11da00ac003132a) (w 0x14001c0150006 0xd8c00f4015935e 0xeb447784131b7e 0x3c08f84fb0012)) (q (w 0x162426a84810a1e 0x269442b8a6712a6 0x2eac42a8a1d0bd6 0x5400186ad10be) (w 0x21444d58985003a 0x2402789ac8013 0xa004c9850006 0x2ba004c00907fe))) (q (q (w 0x26b401889a50bda 0x3e2fb80098012 0x4c007800b00e5 0x1403740138006) (w 0x560018589001e 0x32a401d8b6f0259 0x225c3bb808c803b 0x104c6ce813b0a7a)) (q (w 0x1cfc0448cea803f 0xbe00780090006 0x746a78523003d 0x1bbc1de846f00b2) (w 0x120400883cf01f6 0x178c4be807709aa 0xc08583630bf2 0x7544b189c3026a)))) (w 0x8c8d911ee 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,73752592410659409079017605),(1,1835135),(2,2072801),(3,8892344075502704910481),(4,8523743332),(5,153),(6,2089081),(7,8523817072),(8,41210956462408847331134663092861706265),(9,69826505261080),(10,8523841648),(11,16710934552),(12,56825859945030837280653460),(13,12819202207),(16,9002857887516893479069),(17,2039993),(18,6510264345),(19,72846267147466392243257372),(20,1098981675118133396),(21,2040053),(22,1532083),(23,9150670546278171009136),(24,2040039),(25,140203907670221),(26,1153054008107442336),(27,16174760113),(28,140203907670193),(30,10537312390),(31,1148550411634532556),(32,17047683198),(33,136901815582868),(34,2089209),(35,596754201144634436798754562198),(36,2039921),(38,136354475262048),(39,16711950551),(40,136904298709149),(42,1860039978256744479),(43,1117016417008484368),(45,66497856775239681491124356),(46,153933305790469),(48,1548445),(50,136349643423768),(51,132506252148895),(52,136905372737695),(53,77379554463061318690922653),(56,14362312824),(58,1148550411634614473),(60,16711950552),(62,77380292445404361280184477),(66,186922815430681),(77,9408956502806113804408),(87,16711024712),(100,47833654992921),(110,3394592738674735235089),(148,9445818456959444689053),(160,11437458741348236705796),(187,1085494517682479270),(190,131956831289445),(191,16107044936),(221,1121530463808921815),(230,67102393593621030745907342),(325,1117024664083628119),(376,572025874233401369),(537,69824827244575),(568,8892344056810604716192),(595,11437760506713734299652),(637,1085491219684466847),(697,1117023562760126503),(773,15201058422391413899296),(781,9445818437715709124753),(890,12618009843414641926169),(958,3547417),(1138,1148550411634393254),(1242,454911396019380244),(1265,188022797295638),(1272,3383639),(1370,1860038328989499417),(1396,1035913686403563541),(1441,3514711),(1465,1860043277261791263),(1466,9445868005352512553164),(1486,117661166772310),(1488,1966280),(1493,3547447),(1514,17047289982),(1545,2031729),(1546,423388948346355732),(1651,16644636792),(1653,136352864600165),(1662,8892344075504718577821),(1703,1116978479696379925),(1729,1116979577530286167),(1734,3468379712770348843016),(1785,9150598491985956544632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2754795 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0xbc00884fb19d5 0x5400780130006 0xac0dd40118012 0xdd2008c0030022) (w 0x14423880350042 0x1bdc011820900c2 0x3c4c787390056 0x1aa00ec0110006)) (q (w 0x2e7439c84e10902 0x3c4c78009003a 0x23aa00ec0030022 0x2334009801505e2) (w 0x263c0348011003a 0x460088003001e 0xc007804f139d 0x6a008c011131a))) (q (q (w 0x1e0038357094e 0x4e007800b1171 0x560078d830021 0x37cc00083d300b5) (w 0x6c0bb807d0ae6 0x8fc133862d1372 0x50438182bd0472 0x2eac43c82f705f6)) (q (w 0x1dcc40b8b4300ba 0x44c4e18ab513c6 0x144ea86c30e7e 0x6030800303fa) (w 0x178c4dc863d16e9 0x14f467e81291be6 0x1cfc00980110002 0x3c00a8009000a)))) (q (q (q (w 0xa2000c0030902 0x12c0e640198032 0xf46c6853d008e 0xb40b780190196) (w 0x15c01b82b500be 0x12bc03e861b072a 0x1840fe80670e7e 0xd5c0008cea8033)) (q (w 0x5408980090032 0x4c008800f0006 0x14f402e80068003 0x30545d5877d112e) (w 0x214291880b01ba 0x5400088d91a9e 0xc089800513aa 0x4d400789c30022))) (q (q (w 0x5c00440018026 0xaf402140058002 0x2ba401380610866 0x26d406480230196) (w 0x2409a80310bda 0x440008003015e 0xa2c0014001800a 0x5f2002c0010022)) (q (w 0x2400080050062 0x1e2002cc130003 0x2e84001800509c2 0x2392000c0010ca2) (w 0x1bd411c89b9077e 0x27c42a4805516e6 0x160248c128007 0x1e00080250099))))) (q (q (q (w 0x44d8800d1359 0xf7c32880af0bc6 0x194405780408013 0x182a007c00107be) (w 0x77400180710a32 0x267c00386690a92 0xe431d88f7007e 0x26e404d803300ea)) (q (w 0x24007800d0e52 0xf7c32880af00ca 0x5fa001c0010016 0xe1ef8003000a) (w 0x339a000c00117aa 0x114000800d0006 0x2 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  intro h20 h27 h28 h32 h42 h44 h52 h58 h59 h64 h96 h106 h114
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2754795 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3694,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u96 Z815 96),(R u37 Z1879 37),Z2700⟩,⟨⟨Z287,Z3897,Z287,Z287⟩,(R u85 Z1111 85),Z2054,(R u121 Z2934 121)⟩,⟨⟨Z512,Z3991,Z512,Z512⟩,(R u96 Z1433 96),(R u101 Z2313 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z668 u69 69),Z4113,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u96 Z1645 96),Z2430,Z3445⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3755,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R u65 Z873 65) 85),(R u101 Z1932 101),Z2793⟩,⟨⟨(R Z349 u69 69),Z3921,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),(R Z2112 u106 106),(R u121 Z3027 121)⟩,⟨⟨Z542,Z4010,Z542,Z542⟩,(R u85 Z1493 85),(R u42 Z2346 42),Z3295⟩,⟨⟨Z722,Z4139,Z722,Z722⟩,(R u37 (R u1 Z1677 1) 37),Z2478,Z3512⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3820,(R u1 Z104 1),(R u1 Z104 1)⟩,Z981,Z1983,Z2840⟩,⟨⟨(R u65 Z437 65),Z3941,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1242 57),Z2205,Z3105⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4047,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1536,Z2385,Z3311⟩,⟨⟨Z763,Z4155,Z763,Z763⟩,Z1770,Z2560,Z3578⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3866,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u85 Z1068 85),Z2028,(R Z2906 u116 116)⟩,⟨⟨(R u42 Z474 42),Z3962,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1319,Z2266,(R Z3183 u58 58)⟩,⟨⟨Z621,Z4096,Z621,Z621⟩,(R u27 Z1571 27),Z2411,Z3372⟩,⟨Z788,Z1822,(R u52 Z2650 52),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z819 96),(R u101 Z1891 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z300,Z3905,Z300,Z300⟩,(R u21 Z1131 21),Z2059,(R u121 Z2938 121)⟩,⟨⟨Z517,Z3997,Z517,Z517⟩,Z1447,(R u101 Z2322 101),Z3251⟩,⟨⟨Z677,Z4127,Z677,Z677⟩,(R u96 Z1649 96),Z2435,Z3456⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u20 Z896 20),(R u101 Z1937 101),(R Z2802 u114 114)⟩,⟨⟨Z400,Z3928,Z400,Z400⟩,Z1182,(R (R (R u42 Z2141 42) u44 44) u58 58),(R u121 Z3039 121)⟩,⟨⟨Z551,Z4014,Z551,Z551⟩,Z1507,Z2365,(R u96 Z3299 96)⟩,⟨⟨Z734,(R Z4143 u114 114),Z734,Z734⟩,(R u101 (R u65 Z1703 65) 101),Z2484,Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3833,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u20 Z992 20),(R u101 Z1995 101),Z2850⟩,⟨⟨Z455,Z3948,Z455,Z455⟩,(R u121 Z1268 121),Z2217,(R u57 Z3117 57)⟩,⟨⟨Z601,Z4080,Z601,Z601⟩,(R u96 Z1540 96),Z2389,Z3321⟩,⟨⟨Z772,Z4159,Z772,Z772⟩,Z1788,Z2606,Z3601⟩⟩,⟨⟨⟨Z176,Z3875,Z176,Z176⟩,(R u21 Z1078 21),Z2042,(R Z2910 u116 116)⟩,⟨⟨(R u42 Z479 42),Z3969,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1337,(R Z2270 u106 106),Z3204⟩,⟨⟨(R Z642 u5 5),Z4100,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u96 Z1583 96),Z2415,Z3401⟩,⟨(R Z798 u32 32),Z1845,(R u52 (R u20 Z2654 20) 52),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z823 96),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z326 u5 5),(R Z3910 u114 114),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1144 21),(R u57 (R u42 Z2067 42) 57),(R u121 Z2942 121)⟩,⟨⟨Z521,(R Z4001 u114 114),Z521,Z521⟩,Z1470,Z2332,Z3260⟩,⟨⟨Z694,Z4131,Z694,Z694⟩,(R u96 Z1654 96),(R (R Z2458 u44 44) u64 64),Z3467⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,(R u65 Z68 65),(R u65 Z68 65)⟩,Z903,Z1957,Z2814⟩,⟨⟨Z404,Z3933,Z404,Z404⟩,Z1218,(R (R Z2191 u44 44) u59 59),Z3091⟩,⟨⟨(R Z563 u91 91),Z4037,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1520,Z2375,(R u96 Z3303 96)⟩,⟨⟨Z747,(R Z4147 u114 114),Z747,Z747⟩,(R u42 Z1726 42),Z2488,Z3563⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3841,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u52 (R u20 Z1005 20) 52),(R u101 Z1999 101),Z2859⟩,⟨⟨(R u42 Z463 42),(R Z3953 u114 114),(R u42 Z463 42),(R u42 Z463 42)⟩,Z1288,Z2221,(R u121 Z3138 121)⟩,⟨⟨Z612,Z4086,Z612,Z612⟩,Z1544,Z2394,Z3327⟩,⟨⟨Z776,Z4163,Z776,Z776⟩,Z1800,(R Z2641 u116 116),Z3608⟩⟩,⟨⟨⟨Z185,Z3880,Z185,Z185⟩,(R u21 Z1085 21),Z2046,(R u57 Z2925 57)⟩,⟨⟨Z491,Z3974,Z491,Z491⟩,(R u27 Z1352 27),(R u37 Z2278 37),Z3208⟩,⟨⟨Z648,Z4105,Z648,Z648⟩,Z1595,Z2420,Z3427⟩,⟨(R u96 Z806 96),(R Z1865 u116 116),(R u52 Z2659 52),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R u1 Z847 1) 21),(R u37 Z1908 37),Z2768⟩,⟨⟨Z343,Z3917,Z343,Z343⟩,(R u85 Z1159 85),(R u57 Z2080 57),(R u121 Z2973 121)⟩,⟨⟨(R u27 Z531 27),Z4006,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u85 Z1484 85),(R u42 Z2341 42),Z3291⟩,⟨⟨Z701,Z4135,Z701,Z701⟩,(R u96 Z1658 96),Z2464,Z3491⟩⟩,⟨⟨⟨Z87,Z3813,Z87,Z87⟩,Z936,(R u37 Z1961 37),Z2829⟩,⟨⟨(R u1 Z411 1),Z3937,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u96 Z1228 96),(R Z2196 u59 59),Z3101⟩,⟨⟨Z567,(R Z4042 u114 114),Z567,Z567⟩,(R u96 Z1529 96),(R Z2380 u106 106),Z3307⟩,⟨⟨Z754,Z4151,Z754,Z754⟩,Z1735,Z2547,Z3570⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),Z2019,Z2889⟩,⟨⟨Z470,Z3958,Z470,Z470⟩,(R (R Z1311 u28 28) u58 58),Z2256,Z3158⟩,⟨⟨Z616,Z4090,Z616,Z616⟩,(R u27 Z1565 27),Z2404,Z3334⟩,⟨⟨Z781,Z4167,Z781,Z781⟩,Z1813,(R Z2645 u116 116),Z3613⟩⟩,⟨⟨⟨Z259,Z3885,Z259,Z259⟩,(R u85 Z1107 85),Z2050,(R u121 Z2930 121)⟩,⟨⟨Z502,Z3979,Z502,Z502⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u37 Z2296 37),Z3227⟩,⟨⟨Z657,Z4109,Z657,Z657⟩,(R u96 Z1637 96),Z2426,Z3436⟩,⟨(R u96 Z811 96),(R Z1869 u116 116),(R u52 (R u20 Z2663 20) 52),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R u65 Z19 65),(R u65 Z19 65)⟩,Z816,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z288,Z3899,Z288,Z288⟩,(R u85 Z1112 85),Z2055,(R u121 Z2935 121)⟩,⟨⟨Z513,Z3992,Z513,Z513⟩,Z1436,(R u101 Z2316 101),(R Z3237 u59 59)⟩,⟨⟨(R Z669 u69 69),Z4124,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1646 96),Z2432,Z3446⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R u65 Z875 65) 85),(R u101 Z1933 101),Z2794⟩,⟨⟨(R Z350 u69 69),Z3923,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1170 85),(R (R (R u42 Z2138 42) u44 44) u58 58),(R u121 Z3028 121)⟩,⟨⟨Z543,Z4011,Z543,Z543⟩,Z1496,(R u42 Z2348 42),Z3296⟩,⟨⟨Z723,Z4140,Z723,Z723⟩,(R u37 (R u1 Z1678 1) 37),Z2480,Z3515⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z983 u84 84) u91 91),(R u101 Z1985 101),Z2841⟩,⟨⟨(R u65 Z443 65),Z3942,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1245 57),Z2209,(R u57 Z3106 57)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4048,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u96 Z1537 96),Z2386,Z3317⟩,⟨⟨Z764,Z4156,Z764,Z764⟩,Z1773,(R Z2566 u58 58),Z3579⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3868,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u85 Z1069 85),Z2029,(R Z2907 u116 116)⟩,⟨⟨(R u42 Z475 42),Z3964,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1332,Z2267,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z622,Z4097,Z622,Z622⟩,(R u27 Z1572 27),Z2412,Z3384⟩,⟨Z790,(R u52 Z1824 52),(R u52 (R u20 Z2651 20) 52),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z820 96),(R u101 Z1892 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z305,Z3906,Z305,Z305⟩,(R u21 Z1140 21),Z2062,(R u121 Z2939 121)⟩,⟨⟨(R u27 Z518 27),Z3998,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u21 Z1449 21),Z2325,Z3257⟩,⟨⟨Z681,Z4128,Z681,Z681⟩,(R u96 Z1650 96),Z2439,Z3462⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u20 Z897 20),(R u101 Z1939 101),(R Z2804 u114 114)⟩,⟨⟨Z401,Z3930,Z401,Z401⟩,(R u20 Z1194 20),(R (R u42 Z2142 42) u58 58),Z3052⟩,⟨⟨Z556,Z4015,Z556,Z556⟩,Z1510,Z2369,(R u96 Z3300 96)⟩,⟨⟨Z736,(R Z4144 u114 114),Z736,Z736⟩,(R u101 (R u65 Z1704 65) 101),Z2485,Z3522⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3835,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u52 (R u20 Z993 20) 52),(R u101 Z1996 101),Z2855⟩,⟨⟨Z459,Z3949,Z459,Z459⟩,(R u121 Z1271 121),Z2218,(R u57 Z3118 57)⟩,⟨⟨Z602,Z4083,Z602,Z602⟩,(R u96 Z1541 96),Z2390,Z3322⟩,⟨⟨Z773,Z4160,Z773,Z773⟩,Z1796,Z2613,Z3602⟩⟩,⟨⟨⟨Z178,Z3876,Z178,Z178⟩,(R u21 Z1080 21),Z2043,(R Z2911 u116 116)⟩,⟨⟨Z480,Z3971,Z480,Z480⟩,Z1338,(R Z2271 u106 106),Z3205⟩,⟨⟨(R Z644 u5 5),Z4101,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u96 Z1587 96),Z2416,Z3410⟩,⟨(R Z801 u32 32),Z1849,(R u52 (R u20 Z2656 20) 52),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,Z830,Z1905,Z2753⟩,⟨⟨Z331,Z3911,Z331,Z331⟩,(R u85 Z1156 85),(R u57 (R u42 Z2070 42) 57),(R u121 Z2943 121)⟩,⟨⟨(R u27 Z522 27),(R Z4002 u114 114),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u85 Z1475 85),Z2333,Z3261⟩,⟨⟨Z697,Z4132,Z697,Z697⟩,(R u96 Z1655 96),(R Z2459 u64 64),Z3470⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,(R u65 Z69 65),(R u65 Z69 65)⟩,Z908,Z1958,Z2815⟩,⟨⟨Z405,Z3934,Z405,Z405⟩,(R u96 Z1222 96),(R (R Z2193 u44 44) u59 59),Z3097⟩,⟨⟨(R Z564 u91 91),Z4038,(R Z564 u91 91),(R Z564 u91 91)⟩,(R Z1521 u32 32),(R Z2376 u106 106),Z3304⟩,⟨⟨Z749,Z4148,Z749,Z749⟩,(R u42 Z1727 42),Z2511,Z3564⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R u20 Z1010 20) u28 28),(R u101 Z2000 101),Z2862⟩,⟨⟨Z465,Z3954,Z465,Z465⟩,Z1294,Z2222,(R u121 Z3143 121)⟩,⟨⟨Z613,(R Z4087 u114 114),Z613,Z613⟩,Z1545,Z2399,Z3328⟩,⟨⟨Z777,Z4164,Z777,Z777⟩,Z1801,(R Z2642 u116 116),Z3609⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3881,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u85 Z1103 85),Z2047,(R u57 Z2926 57)⟩,⟨⟨Z496,Z3975,Z496,Z496⟩,(R u27 Z1353 27),(R u37 Z2285 37),Z3209⟩,⟨⟨Z650,(R Z4106 u114 114),Z650,Z650⟩,Z1599,Z2421,Z3432⟩,⟨Z807,Z1866,(R u52 (R u20 Z2660 20) 52),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3737,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R u1 Z849 1) 21),(R u37 Z1910 37),Z2770⟩,⟨⟨Z344,Z3918,Z344,Z344⟩,(R u85 Z1166 85),(R u121 Z2102 121),(R u121 Z2976 121)⟩,⟨⟨(R u27 Z532 27),Z4007,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u85 Z1487 85),(R u42 Z2342 42),Z3292⟩,⟨⟨Z718,Z4136,Z718,Z718⟩,Z1659,Z2465,Z3495⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3816,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u27 (R u20 Z941 20) 27),(R u37 Z1969 37),Z2837⟩,⟨⟨(R u1 Z417 1),Z3938,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1231 u84 84),Z2198,(R Z3102 u116 116)⟩,⟨⟨(R Z586 u28 28),Z4043,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u96 Z1530 96),(R Z2381 u106 106),(R u96 Z3308 96)⟩,⟨⟨Z755,Z4152,Z755,Z755⟩,Z1751,Z2551,Z3572⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3861,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u85 Z1060 85),Z2020,Z2894⟩,⟨⟨Z471,Z3959,Z471,Z471⟩,(R (R Z1312 u28 28) u58 58),Z2257,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z617,Z4092,Z617,Z617⟩,(R u27 Z1566 27),Z2406,Z3337⟩,⟨Z782,Z1814,Z2646,Z3620⟩⟩,⟨⟨⟨Z261,Z3886,Z261,Z261⟩,(R u85 Z1108 85),Z2051,(R u121 Z2931 121)⟩,⟨⟨(R Z507 u106 106),Z3980,(R Z507 u106 106),(R Z507 u106 106)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2299,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z660,Z4110,Z660,Z660⟩,(R u96 Z1638 96),Z2427,Z3437⟩,⟨Z812,(R Z1870 u116 116),(R u52 (R u20 Z2665 20) 52),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z817 96),(R u101 Z1889 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z289,Z3901,Z289,Z289⟩,Z1128,Z2056,(R u121 Z2936 121)⟩,⟨⟨(R u27 Z515 27),Z3993,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u96 Z1439 96),(R u101 Z2317 101),Z3240⟩,⟨⟨(R Z670 u69 69),(R Z4125 u114 114),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 Z1647 96),Z2433,Z3447⟩⟩,⟨⟨⟨Z61,Z3758,Z61,Z61⟩,Z883,(R u101 Z1934 101),Z2795⟩,⟨⟨(R Z352 u69 69),Z3926,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1171 85),(R (R u42 Z2139 42) u44 44),(R u121 Z3036 121)⟩,⟨⟨Z545,Z4012,Z545,Z545⟩,Z1500,Z2358,(R u96 Z3297 96)⟩,⟨⟨Z724,(R Z4141 u114 114),Z724,Z724⟩,(R u101 (R u65 Z1692 65) 101),Z2482,Z3517⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z984 u84 84) u91 91),(R u101 Z1986 101),Z2842⟩,⟨⟨(R u65 Z449 65),Z3944,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2211,(R u57 Z3111 57)⟩,⟨⟨Z596,Z4049,Z596,Z596⟩,(R u96 Z1538 96),Z2387,Z3318⟩,⟨⟨Z767,Z4157,Z767,Z767⟩,Z1774,Z2594,Z3596⟩⟩,⟨⟨⟨Z172,Z3873,Z172,Z172⟩,(R u85 (R Z1075 u69 69) 85),Z2031,(R Z2908 u116 116)⟩,⟨⟨(R u42 Z477 42),Z3967,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1335,Z2268,Z3192⟩,⟨⟨(R Z639 u5 5),Z4098,(R Z639 u5 5),(R Z639 u5 5)⟩,(R Z1577 u32 32),Z2413,Z3395⟩,⟨Z792,Z1831,(R u52 Z2652 52),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,Z821,(R u101 Z1894 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z308,Z3908,Z308,Z308⟩,(R u21 Z1142 21),Z2063,(R u121 Z2940 121)⟩,⟨⟨Z519,Z3999,Z519,Z519⟩,(R u21 Z1452 21),Z2329,Z3258⟩,⟨⟨Z683,Z4129,Z683,Z683⟩,(R u96 Z1651 96),(R (R Z2456 u44 44) u64 64),Z3463⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u20 Z898 20),(R u101 Z1940 101),Z2806⟩,⟨⟨Z402,Z3931,Z402,Z402⟩,(R u96 Z1216 96),(R (R (R u42 Z2143 42) u44 44) u58 58),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z559 u91 91),Z4016,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1518,Z2370,Z3301⟩,⟨⟨Z740,(R Z4145 u114 114),Z740,Z740⟩,Z1712,Z2486,Z3524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3837,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u52 (R u20 Z996 20) 52),(R u101 Z1997 101),Z2856⟩,⟨⟨Z460,Z3951,Z460,Z460⟩,(R u121 Z1280 121),Z2219,(R u121 Z3132 121)⟩,⟨⟨Z604,Z4084,Z604,Z604⟩,(R u96 Z1542 96),Z2391,Z3323⟩,⟨⟨Z774,Z4161,Z774,Z774⟩,Z1797,Z2636,Z3603⟩⟩,⟨⟨⟨Z180,Z3878,Z180,Z180⟩,(R u21 Z1081 21),Z2044,(R u57 Z2923 57)⟩,⟨⟨Z486,Z3972,Z486,Z486⟩,Z1339,(R Z2272 u106 106),Z3206⟩,⟨⟨Z645,Z4102,Z645,Z645⟩,(R u96 Z1588 96),Z2417,Z3412⟩,⟨Z804,Z1851,(R u52 (R u20 Z2657 20) 52),Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3722,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R u1 Z836 1) 21),(R u37 Z1906 37),Z2764⟩,⟨⟨Z334,Z3914,Z334,Z334⟩,(R u85 Z1157 85),(R u57 (R u42 Z2074 42) 57),(R u121 Z2944 121)⟩,⟨⟨(R u27 Z528 27),Z4003,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u85 Z1481 85),(R u42 Z2335 42),Z3262⟩,⟨⟨Z698,(R Z4133 u114 114),Z698,Z698⟩,(R u96 Z1656 96),(R (R Z2460 u44 44) u64 64),Z3471⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3778,(R u65 Z70 65),(R u65 Z70 65)⟩,Z926,(R u37 Z1959 37),Z2823⟩,⟨⟨Z406,Z3935,Z406,Z406⟩,(R u96 Z1223 96),(R (R Z2194 u44 44) u59 59),(R Z3099 u116 116)⟩,⟨⟨Z565,Z4040,Z565,Z565⟩,(R Z1524 u32 32),(R Z2377 u106 106),(R u96 Z3305 96)⟩,⟨⟨Z751,Z4149,Z751,Z751⟩,(R u42 Z1729 42),(R Z2537 u114 114),Z3566⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1044 21),Z2009,(R u52 Z2865 52)⟩,⟨⟨(R u42 Z466 42),Z3955,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1305,Z2254,(R u121 Z3144 121)⟩,⟨⟨Z614,(R Z4088 u114 114),Z614,Z614⟩,Z1546,Z2401,Z3331⟩,⟨⟨Z778,Z4165,Z778,Z778⟩,Z1808,(R Z2643 u116 116),Z3610⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3882,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u85 Z1104 85),Z2048,(R u57 Z2928 57)⟩,⟨⟨Z497,Z3977,Z497,Z497⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u37 Z2287 37),Z3210⟩,⟨⟨Z651,Z4107,Z651,Z651⟩,(R Z1605 u91 91),Z2424,Z3433⟩,⟨(R u96 Z809 96),(R Z1867 u116 116),(R u52 Z2661 52),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3739,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R u65 Z862 65) 85),(R u37 Z1911 37),Z2771⟩,⟨⟨Z346,Z3919,Z346,Z346⟩,(R u85 Z1167 85),(R u121 Z2106 121),(R u121 Z2979 121)⟩,⟨⟨Z534,Z4008,Z534,Z534⟩,(R u85 Z1488 85),Z2343,Z3293⟩,⟨⟨Z720,Z4137,Z720,Z720⟩,(R u37 (R u1 Z1666 1) 37),Z2466,Z3496⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u27 (R u20 Z944 20) 27),(R u37 Z1970 37),Z2838⟩,⟨⟨Z429,Z3939,Z429,Z429⟩,Z1235,Z2201,(R Z3103 u116 116)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4044,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1532,Z2382,(R u96 Z3309 96)⟩,⟨⟨Z756,Z4153,Z756,Z756⟩,(R (R Z1763 u106 106) u114 114),(R u52 Z2553 52),Z3574⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3863,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u85 Z1062 85),Z2025,Z2900⟩,⟨⟨(R u42 Z472 42),Z3960,(R u42 Z472 42),(R u42 Z472 42)⟩,(R Z1313 u58 58),Z2258,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z618,Z4093,Z618,Z618⟩,Z1569,Z2408,Z3339⟩,⟨Z784,Z1817,(R u52 Z2648 52),Z3632⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3895,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1109 85),Z2052,(R u121 Z2932 121)⟩,⟨⟨(R Z509 u106 106),Z3983,(R Z509 u106 106),(R Z509 u106 106)⟩,(R (R u27 Z1367 27) u59 59),(R u101 Z2304 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z665 u69 69),Z4111,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u96 Z1643 96),Z2428,Z3439⟩,⟨(R u96 Z813 96),(R u37 Z1873 37),(R u52 (R u20 Z2666 20) 52),Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,Z818,(R u101 Z1890 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3904,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1129,Z2057,(R u121 Z2937 121)⟩,⟨⟨Z516,Z3994,Z516,Z516⟩,(R (R Z1444 u84 84) u91 91),(R u101 Z2320 101),Z3245⟩,⟨⟨Z671,Z4126,Z671,Z671⟩,(R u96 Z1648 96),Z2434,Z3454⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u20 Z894 20),(R u101 Z1936 101),Z2799⟩,⟨⟨Z374,Z3927,Z374,Z374⟩,Z1180,(R (R (R u42 Z2140 42) u44 44) u58 58),(R u121 Z3037 121)⟩,⟨⟨Z547,Z4013,Z547,Z547⟩,Z1506,Z2359,Z3298⟩,⟨⟨Z730,(R Z4142 u114 114),Z730,Z730⟩,(R u101 (R u65 Z1698 65) 101),Z2483,Z3519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z986 u84 84) u91 91),(R u101 Z1987 101),Z2849⟩,⟨⟨(R u65 Z450 65),Z3947,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2214,(R u57 Z3112 57)⟩,⟨⟨Z598,Z4079,Z598,Z598⟩,(R u96 Z1539 96),Z2388,Z3319⟩,⟨⟨Z771,Z4158,Z771,Z771⟩,Z1785,(R u52 Z2600 52),Z3598⟩⟩,⟨⟨⟨Z174,Z3874,Z174,Z174⟩,Z1076,Z2034,Z2909⟩,⟨⟨(R u42 Z478 42),Z3968,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1336,Z2269,Z3201⟩,⟨⟨(R Z640 u5 5),Z4099,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u96 Z1582 96),Z2414,Z3399⟩,⟨Z795,(R Z1840 u44 44),(R u52 Z2653 52),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z822 96),(R u101 Z1895 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z309,Z3909,Z309,Z309⟩,(R u21 Z1143 21),Z2064,(R u121 Z2941 121)⟩,⟨⟨(R u27 Z520 27),Z4000,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u21 Z1467 21),(R u42 Z2330 42),Z3259⟩,⟨⟨Z688,Z4130,Z688,Z688⟩,(R u96 Z1653 96),(R Z2457 u44 44),Z3465⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u20 Z899 20),(R u101 Z1941 101),Z2811⟩,⟨⟨Z403,(R Z3932 u114 114),Z403,Z403⟩,(R u96 Z1217 96),Z2170,Z3090⟩,⟨⟨(R Z561 u91 91),Z4036,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1519,Z2371,Z3302⟩,⟨⟨Z743,(R Z4146 u114 114),Z743,Z743⟩,(R u42 Z1723 42),Z2487,Z3525⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3840,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u52 (R u20 Z999 20) 52),(R u101 Z1998 101),Z2858⟩,⟨⟨Z462,Z3952,Z462,Z462⟩,(R Z1282 u91 91),Z2220,(R u121 Z3137 121)⟩,⟨⟨Z610,Z4085,Z610,Z610⟩,Z1543,Z2392,Z3325⟩,⟨⟨Z775,Z4162,Z775,Z775⟩,Z1799,Z2639,Z3606⟩⟩,⟨⟨⟨Z182,Z3879,Z182,Z182⟩,(R u21 Z1083 21),Z2045,(R u57 Z2924 57)⟩,⟨⟨Z488,(R Z3973 u114 114),Z488,Z488⟩,Z1340,(R Z2273 u106 106),Z3207⟩,⟨⟨Z647,Z4104,Z647,Z647⟩,(R u96 Z1589 96),Z2418,Z3415⟩,⟨Z805,Z1853,(R u52 Z2658 52),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3724,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 (R u1 Z842 1) 21),(R u37 Z1907 37),Z2767⟩,⟨⟨Z335,Z3915,Z335,Z335⟩,(R u85 Z1158 85),(R u57 Z2076 57),(R u121 Z2945 121)⟩,⟨⟨(R u27 Z529 27),Z4004,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u85 Z1482 85),(R u42 Z2340 42),Z3263⟩,⟨⟨Z700,Z4134,Z700,Z700⟩,(R u96 Z1657 96),(R (R Z2461 u44 44) u64 64),Z3473⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3810,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z932 u84 84) u114 114),(R u37 Z1960 37),Z2824⟩,⟨⟨(R u1 Z408 1),Z3936,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1224,(R (R Z2195 u44 44) u59 59),(R Z3100 u116 116)⟩,⟨⟨Z566,Z4041,Z566,Z566⟩,(R u96 Z1527 96),(R Z2378 u106 106),(R u96 Z3306 96)⟩,⟨⟨Z753,Z4150,Z753,Z753⟩,(R u42 Z1732 42),(R u52 Z2542 52),Z3569⟩⟩,⟨⟨⟨Z139,Z3859,Z139,Z139⟩,(R u21 Z1046 21),Z2011,Z2888⟩,⟨⟨(R u42 Z469 42),Z3957,(R u42 Z469 42),(R u42 Z469 42)⟩,(R (R Z1310 u28 28) u58 58),Z2255,Z3155⟩,⟨⟨Z615,Z4089,Z615,Z615⟩,Z1553,Z2402,Z3333⟩,⟨⟨Z779,Z4166,Z779,Z779⟩,Z1811,(R Z2644 u116 116),Z3611⟩⟩,⟨⟨⟨Z258,Z3883,Z258,Z258⟩,(R u85 Z1106 85),Z2049,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z499,Z3978,Z499,Z499⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u37 Z2291 37),Z3211⟩,⟨⟨Z656,Z4108,Z656,Z656⟩,(R u96 Z1633 96),Z2425,Z3434⟩,⟨Z810,(R Z1868 u116 116),(R u52 (R u20 Z2662 20) 52),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3752,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R u65 Z868 65) 85),(R u37 Z1912 37),Z2776⟩,⟨⟨(R Z348 u69 69),Z3920,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1168 85),(R u121 Z2109 121),(R u121 Z3026 121)⟩,⟨⟨Z539,Z4009,Z539,Z539⟩,(R u85 Z1490 85),Z2345,(R u96 Z3294 96)⟩,⟨⟨Z721,Z4138,Z721,Z721⟩,(R u37 (R u1 Z1672 1) 37),Z2474,Z3509⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3818,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u27 (R u20 Z945 20) 27),(R u37 Z1972 37),Z2839⟩,⟨⟨(R u65 Z434 65),Z3940,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 (R u27 Z1239 27) 57),Z2203,(R Z3104 u116 116)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4046,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1533,Z2383,(R u96 Z3310 96)⟩,⟨⟨Z762,Z4154,Z762,Z762⟩,Z1765,(R u52 Z2557 52),Z3575⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3864,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u85 Z1066 85),Z2026,Z2905⟩,⟨⟨Z473,Z3961,Z473,Z473⟩,(R (R Z1314 u28 28) u58 58),Z2259,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z619,Z4095,Z619,Z619⟩,(R u27 Z1570 27),Z2409,Z3341⟩,⟨Z786,Z1818,(R u52 Z2649 52),Z3633⟩⟩,⟨⟨⟨Z284,Z3896,Z284,Z284⟩,(R u85 Z1110 85),Z2053,(R u121 Z2933 121)⟩,⟨⟨(R Z510 u106 106),Z3984,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u96 Z1432 96),(R u101 Z2311 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z666 u69 69),Z4112,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u96 Z1644 96),Z2429,Z3443⟩,⟨Z814,(R u37 Z1875 37),(R u52 (R u20 Z2667 20) 52),Z3689⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
