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
private def s788477 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 4362592303) (lf 3260715) (lf 141838207991812)) (node (lf 99516071190675) (lf 6376005711) (lf 3539301) (lf 99516071190675)) (node (lf 106113677893785) (lf 794719) (lf 123157382692916) (lf 106113677893785)) (node (lf 106114751766697) (lf 1085498367919587504) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 13221798021) (lf 106115624304816) (lf 3350935) (lf 13221798021)) (node (lf 253975) (lf 62128917192777) (lf 3252619) (lf 253975)) (node (lf 99517145063557) (lf 1013431976714698912) (lf 1966192) (lf 99517145063557)) (node (lf 93091568025198314593337380) (lf 1933500) (lf 93091568025198314593337380) (lf 93091568025198314593337380))) (node (node (lf 40134926082057) (lf 13826056326) (lf 3490121) (lf 40134926082057)) (node (lf 10404369013426366930962) (lf 1531287650886516756) (lf 109960827043856) (lf 10404369013426366930962)) (node (lf 1044931881915941000) (lf 62129454227497) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 3825639449) (lf 3195139) (lf 3825639449) (lf 3825639449))) (node (node (lf 96217938927759) (lf 745551) (lf 3408215) (lf 96217938927759)) (node (lf 53328528777241) (lf 1810525) (lf 123155772080156) (lf 53328528777241)) (node (lf 7449485359) (lf 1639370194458083372) (lf 7449485359) (lf 7449485359)) (node (lf 11658630518499585654812) (lf 3424537) (lf 11658630518499585654812) (lf 11658630518499585654812)))) (node (node (node (lf 9798992004) (lf 516127) (lf 3391797) (lf 9798992004)) (node (lf 99516071190661) (lf 5302181903) (lf 3285391) (lf 99516071190661)) (node (lf 123708011454617) (lf 778319) (lf 125357211287616) (lf 123708011454617)) (node (lf 132504104607913) (lf 1007715) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 1543626759) (lf 1613893) (lf 3506497) (lf 1543626759)) (node (lf 1253401) (lf 123709085573321) (lf 3416479) (lf 1253401)) (node (lf 1026915284316102788) (lf 1876069) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 103915996881045) (lf 8255168575) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 84122371432583) (lf 57729796874311) (lf 3244363) (lf 84122371432583)) (node (lf 33537319477269) (lf 188022394503190) (lf 86871619387416) (lf 33537319477269)) (node (lf 1532077) (lf 132506789388457) (lf 1532077) (lf 1532077)) (node (lf 35737953542185) (lf 3326211) (lf 35737953542185) (lf 35737953542185))) (node (node (lf 1677893651) (lf 1794255) (lf 3539287) (lf 1677893651)) (node (lf 53328528744465) (lf 6510321693) (lf 92369580261406) (lf 53328528744465)) (node (lf 16040583343) (lf 15906676941) (lf 16040583343) (lf 16040583343)) (node (lf 12685107357) (lf 3359007) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 4630585349) (lf 1581121) (lf 3359031) (lf 4630585349)) (node (lf 1237015) (lf 1712209) (lf 3441009) (lf 1237015)) (node (lf 55528357437477) (lf 1843297) (lf 125357748158536) (lf 55528357437477)) (node (lf 483379) (lf 958565) (lf 483379) (lf 483379))) (node (node (lf 13355901063) (lf 6778626117) (lf 3227973) (lf 13355901063)) (node (lf 119307817394325) (lf 132506252353737) (lf 3441023) (lf 119307817394325)) (node (lf 1324083581899038726) (lf 107598678076771388835266596) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 103366241058964) (lf 1720445433782452286) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 92919001325701) (lf 99135754527527676485877768) (lf 3359055) (lf 92919001325701)) (node (lf 1318945) (lf 729113) (lf 109961363914776) (lf 1318945)) (node (lf 11879686309) (lf 16175145161) (lf 11879686309) (lf 11879686309)) (node (lf 4228358203) (lf 3514795) (lf 4228358203) (lf 4228358203))) (node (node (lf 1946361877) (lf 7315628109) (lf 3375457) (lf 1946361877)) (node (lf 88521357631641) (lf 14832853149) (lf 1294366) (lf 88521357631641)) (node (lf 62126769446959) (lf 7584211023) (lf 62126769446959) (lf 62126769446959)) (node (lf 12953559197) (lf 3309861) (lf 12953559197) (lf 12953559197)))) (node (node (node (lf 10000343173) (lf 96718788228421268288241696) (lf 3506487) (lf 10000343173)) (node (lf 2080579607) (lf 53331750395977) (lf 3539313) (lf 2080579607)) (node (lf 55528894341157) (lf 106390194929469984315408416) (lf 1835104) (lf 55528894341157)) (node (lf 33538661834773) (lf 1007707) (lf 33538661834773) (lf 33538661834773))) (node (node (lf 22541666164741) (lf 125358017388676) (lf 3375433) (lf 22541666164741)) (node (lf 972865490711134356) (lf 6241689621) (lf 83572547584016) (lf 972865490711134356)) (node (lf 89464347826474012186542088) (lf 129757943210148) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1396146674166186006) (lf 8657838145) (lf 1396146674166186006) (lf 1396146674166186006))) (node (node (lf 110511187435657) (lf 8560262142083443769480) (lf 3473749) (lf 110511187435657)) (node (lf 53328528793625) (lf 15101272217) (lf 131951596797976) (lf 53328528793625)) (node (lf 15906349229) (lf 1941613) (lf 15906349229) (lf 15906349229)) (node (lf 35738222026781) (lf 3326217) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 1946329093) (lf 15906480325) (lf 3342691) (lf 1946329093)) (node (lf 123705863954585) (lf 1008927827197264028) (lf 123156577386536) (lf 123705863954585)) (node (lf 62126769446929) (lf 111225898279995991999184976) (lf 62126769446929) (lf 62126769446929)) (node (lf 1564735) (lf 3408169) (lf 1564735) (lf 1564735))))) (node (node (node (node (lf 1106053) (lf 4362592287) (lf 3309867) (lf 1106053)) (node (lf 99516339626131) (lf 7449747535) (lf 3178861) (lf 99516339626131)) (node (lf 123705863938201) (lf 6510338079) (lf 1474612) (lf 123705863938201)) (node (lf 132503030833321) (lf 1085498367919390896) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 1543577607) (lf 106115624304800) (lf 3375425) (lf 1543577607)) (node (lf 188423) (lf 62127843385361) (lf 3449251) (lf 188423)) (node (lf 125906229469349) (lf 1013431976446263456) (lf 125906229469349) (lf 125906229469349)) (node (lf 93091568025198314593337364) (lf 1802428) (lf 93091568025198314593337364) (lf 93091568025198314593337364))) (node (node (lf 79790579942186610048679940) (lf 1646665) (lf 3539273) (lf 79790579942186610048679940)) (node (lf 87421711769747) (lf 6375923735) (lf 125353990062096) (lf 87421711769747)) (node (lf 385069) (lf 57731139051561) (lf 385069) (lf 385069)) (node (lf 4362543145) (lf 3227907) (lf 4362543145) (lf 4362543145))) (node (node (lf 1543675923) (lf 181425459019852) (lf 3424599) (lf 1543675923)) (node (lf 35736342732817) (lf 6510321755) (lf 125354795368476) (lf 35736342732817)) (node (lf 7449468967) (lf 16175177957) (lf 7449468967) (lf 7449468967)) (node (lf 106115557187765) (lf 3490073) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 1089541) (lf 106115691405471) (lf 3473717) (lf 1089541)) (node (lf 99516339626117) (lf 7449862223) (lf 3342703) (lf 99516339626117)) (node (lf 8264866511433774596240) (lf 778271) (lf 1572928) (lf 8264866511433774596240)) (node (lf 434227) (lf 1007667) (lf 434227) (lf 434227))) (node (node (lf 2617434119) (lf 5167980613) (lf 3522881) (lf 2617434119)) (node (lf 84628054252200188107210772) (lf 132506252353743) (lf 3359103) (lf 84628054252200188107210772)) (node (lf 1368103) (lf 107598678076773038304280644) (lf 1368103) (lf 1368103)) (node (lf 12617949348) (lf 1720445434587889726) (lf 12617949348) (lf 12617949348))) (node (node (lf 92919001325703) (lf 57729259986953) (lf 3260747) (lf 92919001325703)) (node (lf 121506840682645) (lf 1777753) (lf 92369177608216) (lf 121506840682645)) (node (lf 12483674284) (lf 15638241481) (lf 12483674284) (lf 12483674284)) (node (lf 35737953542169) (lf 3350935) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 29139004465171) (lf 14631420108) (lf 3178845) (lf 29139004465171)) (node (lf 53330676293657) (lf 6241755165) (lf 109961766567966) (lf 53330676293657)) (node (lf 8781505959783715618958) (lf 15906676909) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 106115557138605) (lf 3440927) (lf 106115557138605) (lf 106115557138605)))) (node (node (node (lf 2483200005) (lf 35738356260897) (lf 3408183) (lf 2483200005)) (node (lf 1677910035) (lf 53331750412361) (lf 3457393) (lf 1677910035)) (node (lf 29139809902597) (lf 106390194929471084095537232) (lf 1638472) (lf 29139809902597)) (node (lf 417811) (lf 7852564533) (lf 417811) (lf 417811))) (node (node (lf 13356032135) (lf 6778560517) (lf 3260741) (lf 13356032135)) (node (lf 119307280490633) (lf 123709085524113) (lf 3473791) (lf 119307280490633)) (node (lf 11678310534) (lf 107598678076773038304034852) (lf 11678310534) (lf 11678310534)) (node (lf 4228325399) (lf 1720442135247568958) (lf 4228325399) (lf 4228325399))) (node (node (lf 110511187370117) (lf 99135754527527676485861384) (lf 3342673) (lf 110511187370117)) (node (lf 18144022470681) (lf 6510288969) (lf 123155503644696) (lf 18144022470681)) (node (lf 15906250925) (lf 16175145129) (lf 15906250925) (lf 15906250925)) (node (lf 8254890043) (lf 3547567) (lf 8254890043) (lf 8254890043))) (node (node (lf 1677893637) (lf 14027432133) (lf 3408225) (lf 1677893637)) (node (lf 123705863954589) (lf 15101305037) (lf 98967321215016) (lf 123705863954589)) (node (lf 35737416605737) (lf 7584210991) (lf 35737416605737) (lf 35737416605737)) (node (lf 12685058221) (lf 3211559) (lf 12685058221) (lf 12685058221)))) (node (node (node (lf 11074084997) (lf 96718788228421268288176160) (lf 3522871) (lf 11074084997)) (node (lf 1677910023) (lf 62127843418185) (lf 3359091) (lf 1677910023)) (node (lf 55528894275589) (lf 123709890961569) (lf 131956428636256) (lf 55528894275589)) (node (lf 31339638464533) (lf 1007675) (lf 31339638464533) (lf 31339638464533))) (node (node (lf 40133852209157) (lf 5302198343) (lf 3408201) (lf 40133852209157)) (node (lf 972861642219094152) (lf 1531287651155116100) (lf 85771570872336) (lf 972861642219094152)) (node (lf 89464347826477860678565896) (lf 127558718357668) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1396149973103722518) (lf 70926084087873) (lf 1396149973103722518) (lf 1396149973103722518))) (node (node (lf 110512261177481) (lf 8560262142083443753096) (lf 3490133) (lf 110512261177481)) (node (lf 53328528793617) (lf 14564270233) (lf 86871887822876) (lf 53328528793617)) (node (lf 1433647) (lf 62129722662989) (lf 1433647) (lf 1433647)) (node (lf 35738221977645) (lf 3178773) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 3557007381) (lf 15906611405) (lf 3391845) (lf 3557007381)) (node (lf 106113677910161) (lf 1826911) (lf 1376296) (lf 106113677910161)) (node (lf 106114751783081) (lf 111225898279995991999184944) (lf 106114751783081) (lf 106114751783081)) (node (lf 4362592315) (lf 3506473) (lf 4362592315) (lf 4362592315))))) (node (node (node (node (lf 1204357) (lf 516155) (lf 3326251) (lf 1204357)) (node (lf 86321931657349) (lf 6375989319) (lf 3342701) (lf 86321931657349)) (node (lf 123708011454621) (lf 6510338079) (lf 109964048269376) (lf 123708011454621)) (node (lf 106114751766673) (lf 1007733) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 2617319431) (lf 106115624206496) (lf 3408193) (lf 2617319431)) (node (lf 87421443301511) (lf 62128917192721) (lf 3187075) (lf 87421443301511)) (node (lf 125906229436549) (lf 1013430876934635680) (lf 125906229436549) (lf 125906229436549)) (node (lf 93091568007182266614972436) (lf 15839494332) (lf 93091568007182266614972436) (lf 93091568007182266614972436))) (node (node (lf 79791760533807327459983364) (lf 44535120453701) (lf 3162443) (lf 79791760533807327459983364)) (node (lf 1286173) (lf 188022797303878) (lf 1179664) (lf 1286173)) (node (lf 163831125229612) (lf 62129453998121) (lf 163831125229612) (lf 163831125229612)) (node (lf 4362543129) (lf 3252619) (lf 4362543129) (lf 4362543129))) (node (node (lf 84672462880915) (lf 1695949) (lf 3473751) (lf 84672462880915)) (node (lf 53330676293661) (lf 6241869853) (lf 1277980) (lf 53330676293661)) (node (lf 11879702695) (lf 16175177933) (lf 11879702695) (lf 11879702695)) (node (lf 12953559227) (lf 3522841) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 1409359877) (lf 106115691307167) (lf 3506485) (lf 1409359877)) (node (lf 702645114753925252) (lf 100949364644900102929432590) (lf 3375473) (lf 702645114753925252)) (node (lf 1351717) (lf 123710025097375) (lf 131954281152576) (lf 1351717)) (node (lf 3959857203) (lf 811059) (lf 3959857203) (lf 3959857203))) (node (node (lf 4764917767) (lf 6778593349) (lf 3547567) (lf 4764917767)) (node (lf 84628054252196339615170568) (lf 123709085573265) (lf 3383707) (lf 84628054252196339615170568)) (node (lf 3154452519) (lf 107598678076773038304280612) (lf 3154452519) (lf 3154452519)) (node (lf 12617949332) (lf 1720445434587758654) (lf 12617949332) (lf 12617949332))) (node (node (lf 110511187370119) (lf 99135754527527676485877828) (lf 3293515) (lf 110511187370119)) (node (lf 86441664369572614550798358) (lf 794713) (lf 98966247473176) (lf 86441664369572614550798358)) (node (lf 3288703013) (lf 15638241449) (lf 3288703013) (lf 3288703013)) (node (lf 31339638497305) (lf 3416479) (lf 31339638497305) (lf 31339638497305))) (node (node (lf 1946329107) (lf 6241787981) (lf 3277149) (lf 1946329107)) (node (lf 53330676293649) (lf 12839366271999406604316) (lf 123155906297886) (lf 53330676293649)) (node (lf 1450033) (lf 1080994217999302828) (lf 1450033) (lf 1450033)) (node (lf 12953559221) (lf 3178785) (lf 12953559221) (lf 12953559221)))) (node (node (node (lf 4630683653) (lf 96716463925156082222497824) (lf 3424567) (lf 4630683653)) (node (lf 1677910035) (lf 62127843434569) (lf 3482023) (lf 1677910035)) (node (lf 55528894308389) (lf 106390194929471084095537184) (lf 131954818023496) (lf 55528894308389)) (node (lf 1482805) (lf 958517) (lf 1482805) (lf 1482805))) (node (node (lf 1122313) (lf 11953940561512800755716) (lf 3227975) (lf 1122313)) (node (lf 720660063086346376) (lf 132505178546321) (lf 3506559) (lf 720660063086346376)) (node (lf 1384489) (lf 130307766132901) (lf 1384489) (lf 1384489)) (node (lf 1396149973103820838) (lf 8657969249) (lf 1396149973103820838) (lf 1396149973103820838))) (node (node (lf 110512261111941) (lf 8560226109437932765320) (lf 3375445) (lf 110512261111941)) (node (lf 53328528793629) (lf 15101272265) (lf 125354526933016) (lf 53328528793629)) (node (lf 12684992677) (lf 15638012073) (lf 12684992677) (lf 12684992677)) (node (lf 1548349) (lf 3383707) (lf 1548349) (lf 1548349))) (node (node (lf 3556974613) (lf 15906513101) (lf 3490145) (lf 3556974613)) (node (lf 88521357598865) (lf 15101304989) (lf 105564391079976) (lf 88521357598865)) (node (lf 35737416572945) (lf 1648379043718479918) (lf 35737416572945) (lf 35737416572945)) (node (lf 12685058205) (lf 3309863) (lf 12685058205) (lf 12685058205)))) (node (node (node (lf 11074183301) (lf 96718788228421268019740704) (lf 3178813) (lf 11074183301)) (node (lf 204823) (lf 44535388905489) (lf 3391859) (lf 204823)) (node (lf 10773348923201055662084) (lf 1013431976714764496) (lf 1867876) (lf 10773348923201055662084)) (node (lf 33538661720085) (lf 15906611389) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 40134925950981) (lf 4899528711) (lf 3424585) (lf 40134925950981)) (node (lf 972865490711134344) (lf 1531274456746983444) (lf 86871082516496) (lf 972865490711134344)) (node (lf 128104447385737) (lf 1908841) (lf 128104447385737) (lf 128104447385737)) (node (lf 4362543157) (lf 3162371) (lf 4362543157) (lf 4362543157))) (node (node (lf 110512261243017) (lf 647245) (lf 3539285) (lf 110512261243017)) (node (lf 53330676293663) (lf 123159866572952) (lf 105563585773596) (lf 53330676293663)) (node (lf 3288719399) (lf 62129722662957) (lf 3288719399) (lf 3288719399)) (node (lf 35738221977629) (lf 3375385) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 3556941829) (lf 1695823) (lf 3457381) (lf 3556941829)) (node (lf 123708011454623) (lf 6510338139) (lf 131952670539816) (lf 123708011454623)) (node (lf 132503030849705) (lf 111225898279995991730552880) (lf 132503030849705) (lf 132503030849705)) (node (lf 4362592287) (lf 3522857) (lf 4362592287) (lf 4362592287))))) (node (node (node (node (lf 1204359) (lf 516143) (lf 3375413) (lf 1204359)) (node (lf 99516339658901) (lf 7449731143) (lf 3211631) (lf 99516339658901)) (node (lf 123705863905425) (lf 778331) (lf 123158187999296) (lf 123705863905425)) (node (lf 106114751733905) (lf 958515) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 4764803079) (lf 106115489988768) (lf 3440961) (lf 4764803079)) (node (lf 86871553228934) (lf 101553901283135817486237712) (lf 3219847) (lf 86871553228934)) (node (lf 810742502202318980) (lf 23757357155) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 93091568025198314593222676) (lf 8255299679) (lf 93091568025198314593222676) (lf 93091568025198314593222676))) (node (node (lf 79791760605864921497911300) (lf 40136939708425) (lf 3195211) (lf 79791760605864921497911300)) (node (lf 51129237069845) (lf 188022797303830) (lf 85772107743256) (lf 51129237069845)) (node (lf 1433773) (lf 16175145189) (lf 1433773) (lf 1433773)) (node (lf 3825541145) (lf 3293443) (lf 3825541145) (lf 3825541145))) (node (node (lf 1220629) (lf 1794253) (lf 3490135) (lf 1220629)) (node (lf 35736342700049) (lf 6510321741) (lf 131951865233436) (lf 35736342700049)) (node (lf 12819243183) (lf 16175177901) (lf 12819243183) (lf 12819243183)) (node (lf 12685107381) (lf 3326235) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 2483101701) (lf 105015844126878) (lf 3522869) (lf 2483101701)) (node (lf 810733704834072708) (lf 14027448519) (lf 3408241) (lf 810733704834072708)) (node (lf 29140078370853) (lf 122610177917086) (lf 123158724870216) (lf 29140078370853)) (node (lf 3557187603) (lf 1666398940121808946) (lf 3557187603) (lf 3557187603))) (node (node (lf 4765048839) (lf 4899512325) (lf 3178821) (lf 4765048839)) (node (lf 84628054252200188107194376) (lf 123709085556937) (lf 3408255) (lf 84628054252200188107194376)) (node (lf 2751782919) (lf 107598678058756990325784612) (lf 2751782919) (lf 2751782919)) (node (lf 12148048020) (lf 14093889000143992897598) (lf 12148048020) (lf 12148048020))) (node (node (lf 110512261111943) (lf 99135754527523827993837576) (lf 3342667) (lf 110512261111943)) (node (lf 86441664369572614550798350) (lf 729161) (lf 105563317338136) (lf 86441664369572614550798350)) (node (lf 4094009381) (lf 128108474212521) (lf 4094009381) (lf 4094009381)) (node (lf 35737953443865) (lf 3449251) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 3556941843) (lf 6241755205) (lf 3318163) (lf 3556941843)) (node (lf 87046200935750735069642768) (lf 15101305051) (lf 125354929586206) (lf 87046200935750735069642768)) (node (lf 35737416622121) (lf 1957999) (lf 35737416622121) (lf 35737416622121)) (node (lf 12953559213) (lf 3178789) (lf 12953559213) (lf 12953559213)))) (node (node (node (lf 4630814725) (lf 96718788228421268288241712) (lf 3473719) (lf 4630814725)) (node (lf 2080579607) (lf 62128917192783) (lf 3506545) (lf 2080579607)) (node (lf 55528088969221) (lf 106390194929471083827036192) (lf 125359358771296) (lf 55528088969221)) (node (lf 33538661834789) (lf 1900760) (lf 33538661834789) (lf 33538661834789))) (node (node (lf 40134925950983) (lf 112163609419908) (lf 3342663) (lf 40134925950983)) (node (lf 7969714099905612644488) (lf 132506252353681) (lf 3539327) (lf 7969714099905612644488)) (node (lf 22542605918217) (lf 129757943210180) (lf 22542605918217) (lf 22542605918217)) (node (lf 1396149973103820822) (lf 8657969217) (lf 1396149973103820822) (lf 1396149973103820822))) (node (node (lf 92919001391241) (lf 8560262138234951729288) (lf 3391829) (lf 92919001391241)) (node (lf 35736342749209) (lf 123709622395033) (lf 1245208) (lf 35736342749209)) (node (lf 15906218149) (lf 1080992018976014504) (lf 15906218149) (lf 15906218149)) (node (lf 35738222026805) (lf 3178761) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 29139004465157) (lf 14832738501) (lf 3514795) (lf 29139004465157)) (node (lf 106113677910169) (lf 14832738461) (lf 109962437656616) (lf 106113677910169)) (node (lf 62126769446953) (lf 132507191861423) (lf 62126769446953) (lf 62126769446953)) (node (lf 12684992669) (lf 3375401) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 13221666949) (lf 96718788228420168508112928) (lf 3277117) (lf 13221666949)) (node (lf 188435) (lf 62128917192781) (lf 3506547) (lf 188435)) (node (lf 99517413531813) (lf 1013431976714764448) (lf 131956697071716) (lf 99517413531813)) (node (lf 93089501971846011145191444) (lf 1933532) (lf 93089501971846011145191444) (lf 93089501971846011145191444))) (node (node (lf 22541666230281) (lf 1468216364308684806) (lf 3457353) (lf 22541666230281)) (node (lf 972865490711117960) (lf 1531287651155116052) (lf 92368640737296) (lf 972865490711117960)) (node (lf 1044928033423917192) (lf 62129454227529) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 3825639465) (lf 3187075) (lf 3825639465) (lf 3825639465))) (node (node (lf 7379454313395251101828) (lf 745549) (lf 3359063) (lf 7379454313395251101828)) (node (lf 35736342732825) (lf 6376104027) (lf 109961632350236) (lf 35736342732825)) (node (lf 4228259887) (lf 1639371844329504812) (lf 4228259887) (lf 4228259887)) (node (lf 35738221912093) (lf 3408153) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 83417800140907063963435012) (lf 5436465223) (lf 3506533) (lf 83417800140907063963435012)) (node (lf 88521223381137) (lf 6510338139) (lf 109963242962996) (lf 88521223381137)) (node (lf 106114751783057) (lf 111225898279994892218925104) (lf 106114751783057) (lf 106114751783057)) (node (lf 532543) (lf 3244331) (lf 532543) (lf 532543))))))
set_option maxRecDepth 65536 in
private def p788477 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68a23dc4a908f5 0x148e0c5839500ea 0x10e4292c4ad08bd 0x104625684108a4f) (w 0x62c05581b707ba 0x4b40da452980ea 0xffc08e8145040e 0xf0c1df83c507de)) (q (w 0x2aa295c001077a 0xf72296c09d05a2 0x14c6163852f8a4a 0x10641d6838b036d) (w 0x119c1e783d10962 0x62c0db43cf88c6 0x12b425545338142 0x14de1e782c68a6b))) (q (q (w 0xb3c29cc0a10616 0x14f607c80bc8a77 0x82e105820d0295 0x83616d82d90a1d) (w 0x83426882d509a5 0x15061aa83968a7f 0x1152279c4ff09e6 0x150e22f84ff895a)) (q (w 0x11c22a2c4a90849 0x15262558547895a 0xf561ea849b071d 0x13a224dc411080d) (w 0x115a2a5c4eb0a82 0x153e239854d8952 0x11d22a3c54708bd 0x1546214847588ee)))) (q (q (q (w 0x15142044553862e 0x155e0ff83ac8aab 0xe5a2acc10109b5 0x6040a5455b86a2) (w 0x157e0c482268abb 0x67a158c2b10649 0x11320cfc1a7070e 0x514131840308de)) (q (w 0xa2614482c4834f 0x1012226c1ed0745 0xcba202c1450796 0x7d41d14561871a) (w 0x15962a8821c8ac7 0x96612b827304b1 0xe92139c4a90811 0x10321b2c2f706ca))) (q (q (w 0x694204c45b08ee 0x6f42b4c2c10acf 0x11622b5c3950316 0xb042b6c47d092a) (w 0x153c18c456f865e 0x15c62aa821e8633 0x13b22b9c47708b5 0xe922bac10301e2)) (q (w 0xe641d6457786b2 0x100e20181448af3 0x89a2bdc2f50ac5 0x67a2bec10103e2) (w 0x15c608a81770ae2 0x6d22bfc059016d 0x119c162458183fe 0x128c23143d187a2))))) (q (q (q (q (w 0x1616251843c8b07 0x105625884a30829 0x41ff84a10785 0x79c0f9814a8b0f) (w 0x1626250844883cf 0x10ea2c5c3010589 0xce22c6c4570952 0x62c0da436986d2)) (q (w 0x52a2c8c1bd0b1f 0xf220fbc1e903ee 0x115c15d43c98796 0x11d418943cb879a) (w 0x119e23b84668b27 0x20c0d645958832 0x16460ff85908b2f 0xba42ccc07b057d))) (q (q (w 0x154410c459b872a 0x8b42824551862a 0x155410c459d8a12 0xc522d0c1a30b3f) (w 0x16540dc45a38a8e 0x110623b84408b4b 0xc5a1f2c3d307c9 0x8b415d45a7854a)) (q (w 0xf141e180008b53 0xafc2a1858a8787 0x16ae22b82be878b 0x106a1fec3d307f9) (w 0x62c0d2441b87a6 0x103a2d6c0750382 0x161c0a2440f87a6 0xffe1ff81448b0f)))) (q (q (q (w 0x98a2d7c3430a3d 0x78c0a544498892 0x124e24a84928b63 0x16ce116833f0499) (w 0x10ac1bf83d30931 0x16d60aa81ac87a7 0x25e04b82090a51 0xb0221fc495087d)) (q (w 0xe2c1d645298b1a 0x16e62a683de8b6f 0xef61df83bd0001 0xb221dfc3cd0b55) (w 0xf3604e852d0a5e 0x2aa297c5a50591 0x13d22d5c2bf0b72 0x104a2ddc1c5038e))) (q (q (w 0x128c1f045bd877e 0x2ac2dfc42707c3 0xc042d1858a8b83 0x115e2a284568b47) (w 0xcca032c0c300c9 0x14ea061c47708fe 0xb6c1cb453b8412 0x16407a80bc8a8b)) (q (w 0x167e2cf81a08b87 0x68a2d8c1eb0b61 0x170410f449b8936 0x6941c6832c8b83) (w 0xf3616883cc865b 0x89c11080fd041d 0x4a40a881470292 0x16c20a3c1ad003a)))))) (q (q (q (q (q (w 0x546112822302fe 0xe5c1d083350355 0x17160a983a0841f 0xb022c6c58d04a5) (w 0xafa2e3c391045a 0xb022a1c2c70a86 0x1676284859d0722 0x5260a481290355)) (q (w 0x93a0a3c1470355 0x128c24845c98a4e 0x172e246837c8923 0x22405f801b035d) (w 0xbcc15783248b9b 0x7b41078146855f 0x15b62b6832a828f 0x140a255c4ff0955))) (q (q (w 0x135c16c8147037e 0x51e0e381350a16 0x11f2061c0c308b5 0x6405c445b892a) (w 0x21c0d84019817a 0x10f6248843c8363 0x16c410581650449 0x614105447d83d6)) (q (w 0x5aa248c223044e 0x11f4105817f00c2 0x18624881eb0b62 0x20b5c3630741) (w 0x8440a341eb8792 0xf260f68226828f 0xb0415d80c70199 0x12b4251845507d6)))) (q (q (q (w 0x8b4163845f08c6 0x6ba1f5c391059e 0xc053445f8b6a 0x70c2854005800a) (w 0x14a412740a7828e 0x10ae216842a828f 0x8921c1c39d0705 0xb1a1cec0fd0416)) (q (w 0xbec18f442d859e 0x11f6293825088c7 0x118a061c0c30575 0xb542ad446385c2) (w 0x98c2c48430892b 0x7b40d64431846a 0x13fe05084f08947 0x16b2291c1c10a45))) (q (q (w 0xb342c5455b872a 0x16b60f985c48b13 0xf12106c20d09e5 0x70404b43c5859a) (w 0x124607d8490812f 0x15c2144c3090511 0x3ec03044f38392 0xf1e1e3800080c3)) (q (w 0x512000c3c10001 0x111413141458802 0x100622382628783 0x98a222c44b04c5) (w 0x11441464263889e 0xc9e23c8326851b 0xe3a223c49d071d 0x12b41f4438f893e))))) (q (q (q (q (w 0xa36256828c87d3 0xf8a223c4a9088d 0x12941e043e388ee 0x625380008783) (w 0x10d2200c4a70801 0x122421944358942 0x51624481448867 0xf1a222c4890889)) (q (w 0x10841f343c788de 0xf6621083d887cf 0xcca196c1150659 0x15840d04421822a) (w 0x6342c3444b822a 0x68c089818d831e 0x6c094444f833e 0x112a00dc1af08be))) (q (q (w 0x112e1c9827308f6 0x7f60fe80a1036d 0xe8a228c41b036d 0x6ba0acc36d02b2) (w 0x5641cf446f8246 0x11de00e81aa82b3 0x16b40b3814b0292 0x52625182270446)) (q (w 0xdb20b3c2a104a5 0xe8c0d5827b02ae 0x153416041578742 0x5260f6814888f3) (w 0x5fe0c2817f0295 0x98a0c2c2ff0af1 0xc5214bc297053e 0xb8c17f81850a92)))) (q (q (q (w 0x64e0c981b6853f 0xb8c15d40938126 0x1226170857685ff 0xc541dfc3bf08e5) (w 0x57c0b083aa893b 0xf04241835e82bf 0xe403980ae82c3 0x98412f82a68073)) (q (w 0x112403483c284bf 0xa9e138832a80d3 0x4a212ac2b504a9 0xdd41d742b586ce) (w 0x69c24381fb0736 0x109c10c432b8802 0x16fc05743af87c2 0x6dc1c58556815f))) (q (q (w 0x8721f0c4110a6a 0x7d41b240af815e 0x120e1a285ae86cb 0x1840a881690b61) (w 0x232030c0fb0922 0x184261408d8196 0x96411c825680c3 0x5460ff83e081f7)) (q (w 0x6aa0b4c4770359 0x5a61d08169056a 0x96623f85730575 0xaa618682a90645) (w 0x17a15ac363073d 0xb1a02fc08f000e 0xeb2047c3150a8e 0x149429a82c70366))))))) (q (q (q (q (q (q (w 0x3d405280bc8367 0x5a40ab43e18092 0xef4217823482d3 0xe4411683ca885f) (w 0x30e11680c28797 0x6ce23883850365 0xa3223bc3910b51 0x14941b8823b0512)) (q (w 0xa362b682c08513 0xafa23fc17906f9 0x274164449f85be 0xba407283148943) (w 0x128e16683010772 0x23a252c4090345 0x129e050830301aa 0x6da254c07b0345))) (q (q (w 0x114423444ad83f2 0xb6408480b888a3 0x152607a857e8987 0x68a1e6c0710799) (w 0x2d22b0c3d5080e 0x2e22b6c0f500ae 0xb641cb45718202 0xda411b833a8aef)) (q (w 0x15e6079831e86d3 0xc3a252c4a50581 0x7fc0db430f81f2 0x161e0ea85228aff) (w 0xc040ff83b9079d 0x16a62dc80ac879f 0xc521bbc3770701 0x2040d743818606)))) (q (q (q (w 0x48c0d545af8246 0x5ee0bd855c8b63 0x169a2aec01f0471 0x8409345a7876a) (w 0x55619c833702aa 0x6da2dac1f509b9 0x1f40f54387870e 0x6340d145bf80de)) (q (w 0x17161708542831b 0x2ba1d7c3af0155 0xfe0e7803f02ea 0x2be179836d0741) (w 0x88a2d2c5a5058d 0x9e411b45cf81ee 0x78e0f185b084f3 0xe5a1c0c0d90701))) (q (q (w 0xb5c15845d185aa 0xb5e17a83a28563 0xdb22e9c399088d 0x102415f415382a6) (w 0x86010823686db 0xc8a204c1d50341 0x1572191c107056e 0xe4c210455d84ee)) (q (w 0x11e61ca84788843 0xcb201fc0e7007d 0xc24144432d8726 0x7c07d4289852a) (w 0x1c046425784ae 0xb9c13140038006 0xc9c1ea400785c6 0xe4e08d81a4811b))))) (q (q (q (q (w 0xb3c116858d0575 0x158e17885628b1b 0xcdc19c82770041 0x1a010c363056a) (w 0xe5423b82c10b7e 0x14c629880aa84ef 0x1fa2eac09d0159 0x94203fc3bd07b6)) (q (w 0x94611d82c50502 0xf6e050830b058d 0x175e0ae816306f9 0xc522ecc437047d) (w 0x14722edc31704da 0xb2c1cb45dd869a 0x135c02b84c48bbf 0x3740de85a080af))) (q (q (w 0xc141d683850b6e 0x4c22d0c2030772 0x7aa2f0c3c707ea 0x1ac06680cf0052) (w 0x33a035c077018e 0x16fc06080cd0052 0x98c1f3806b00de 0xc5418b85db0506)) (q (w 0x10a423a842307d2 0x1ae0e484fa8053 0x148203bc1bd0b3d 0x37403b40c186a6) (w 0xc141d683850b6e 0x86203bc2030772 0xb3403b819b0052 0x6141d6839b0b42)))) (q (q (q (w 0xc1410183b101ba 0x1740a040298772 0x6f410c407786aa 0x80c01484b70856) (w 0xf5a014c3b901ba 0xf1c1f840c7877a 0xc241d840cd823a 0xbf4171849c819f)) (q (w 0x66e04e853081bb 0x80e1db83b90a35 0x9fc10cc1eb04c5 0x541188063005a) (w 0xaec16282c70626 0x15342c18475057e 0xe4425784b1096a 0xbc413542838602))) (q (q (w 0x8ec12642f185ee 0x34c04b42fd8526 0x34e16882c6812f 0x6840d180130199) (w 0x6760ce8332819b 0xc1611e85bf064d 0x35e06b80990a61 0x12a203fc06300fd)) (q (w 0x862199c39503ba 0x2740db43e78456 0x8fa1f4c18b0382 0x2b21f8c449086a) (w 0xd2c2e8442987ca 0x11260f585d8886b 0x13ea042c0850169 0xc412040a7814e)))))) (q (q (q (q (q (w 0x12a62aa82168063 0x66a022c0c70089 0x4ac2c840c7838a 0xb4c18083128963) (w 0xd6c0d342d38542 0xcba1aec35d0aab 0x7aa08bc1170466 0xdfa2c1c0950136)) (q (w 0xb8416945a184da 0x21602880848ba3 0xdf2088c1110805 0x85a140c28b0502) (w 0xa9c15d40c98192 0x39c023428b8462 0x111423682ec808f 0xa9e0f685b481cf))) (q (q (w 0x4e21bec583000d 0x91c2184445805e 0xb2405682850022 0xb0413780d3093e) (w 0x51420f4247857e 0x4640cf414583c2 0x84c2db441f83b6 0x11e01380468863)) (q (w 0x127e117823b0431 0x8620e9c1d307a9 0xb9603c82e505d6 0x3600680130275) (w 0x4e13f828706f1 0x67a175c22b04c5 0x98a2dac10f03b6 0xec41d682870732)))) (q (q (q (w 0xc141cc83d4850f 0x1bc116822b093e 0x62c087852a8bb3 0x7441d645db822a) (w 0x9fc18b41d18736 0x10cc11d823484ff 0xbb4235846d0782 0x40c158423584de)) (q (w 0xd86138836085db 0xf0628782f509bd 0xafc160826f085d 0x10ce0f88222885f) (w 0x127a175c2eb0575 0xbb2235c22b047a 0x3e426d42ed85ea 0x1116013844488db))) (q (q (w 0xb2401580230271 0x9c42d04023888a 0xae14082df01ce 0x23209cc19707a9) (w 0x93a046c1b70752 0xb9201bc23d006e 0x27c0c9419780da 0x5423584488327)) (q (w 0x49e1b58126802b 0xdfa0e9c19103a5 0xf1c088428182ee 0x8960bd82248223) (w 0x2ba16fc0f70ab1 0x16b40bd83a303c6 0x2be0f683c90abe 0x85a0f1c0270591))))) (q (q (q (q (w 0x3360d080cd029a 0x5360eb81db0805 0xb9626980750a01 0xea6051823d0591) (w 0xf262ba846d09c1 0x111607880f50975 0x111426d80ff0979 0x5f40c1814a81ff)) (q (w 0x20c04580088297 0x5c217408b898e 0x76c08c81a08307 0x11b6151847e8233) (w 0xabc13540ef81de 0x127e119821888ff 0xbae0cb81eb05d5 0x136e02580a50169))) (q (q (w 0xbae03c806d05d5 0x89c0c0c1810415 0x5ec1ce45018b9e 0x14040bdc1ef03ca) (w 0x4c60b181308ab3 0x174a0b1c22f07cd 0xf2405a43e7864e 0xc822bac06700f6)) (q (w 0x57c10b42ab8556 0xdee1b9837a82bf 0xec22d0c04b0011 0xf9a098c58f0262) (w 0x8bc116816303d6 0x163e16a854087cf 0x16b6270807109a5 0xefa2e9c26f01cd)))) (q (q (q (w 0xb021dfc4a305d2 0x16e429645a98b52 0x5f40a045b98582 0x178e15b832482fb) (w 0xaaa2f2c23101cd 0xdcc2aa42ab861a 0xdfc0ef81d9060e 0x124c10d82c708da)) (q (w 0x116421585250512 0x11dc151845d08aa 0x7660ff817901c6 0x77e23b82a10631) (w 0x153423d828b050d 0x1e4239838903d6 0xc0414185a3075a 0x7fc1df84a3053e))) (q (q (w 0xb1a03cc0e505d2 0x91a10dc301079e 0x10642a683e308ce 0xc1c175428b8826) (w 0xd8c1a483388547 0x6c60fa81b085d7 0x16c2186c109015d 0x4fc0a0816503ce)) (q (w 0x48c02e834f0283 0x37c0ff83ae8633 0x29429e434f838a 0xd4c1cb40a58096) (w 0xebe10585ce86ff 0x13ba0bec35302f9 0x96a030c50900c2 0xcc09942398472)))))))) (q (q (q (q (q (q (q (w 0x4fc0d7816504ae 0xb6c02e835500ee 0x99414782388067 0xd542a2407781f6) (w 0xba407281de8267 0x1484272850b02cb 0xc720efc5190a26 0x99c13a8325061e)) (q (w 0x8e60ac839f04ca 0xf6c00480a509e1 0xb8415f84550a4a 0xe4416c837f0472) (w 0x2cc0be81e6814b 0x7b40ef8353072e 0x22405281b10356 0x14740d780670102))) (q (q (w 0xe4412c832e8113 0x128c2a784768167 0x139c286817d85d2 0x79e2a782d283bf) (w 0x764262425788ee 0x2ec05f8091020e 0x8e4290813d05c2 0x41e16c837f072e)) (q (w 0x1394083817d0a31 0x6b40fa81ed0a16 0xb4a083c0890a26 0x139428c852105d2) (w 0x14141d784ea827b 0x143c17483bf094e 0x7e42e7417d89be 0x129c28583ad09e2)))) (q (q (q (w 0xba41df83010a6a 0x139428c838908aa 0xe44116856f0582 0x2040d480a502fa) (w 0xe440838067010e 0x224090811f021a 0xb4c2a3858a8113 0xb641bf8156814b)) (q (w 0x226044851c820f 0xda208fc1230281 0xd34091811f00a2 0x1682044c1330112) (w 0x1504289414180a2 0x2240bec2cb059e 0x6a620d84ac8113 0x6da0ecc3910519))) (q (q (w 0x11c25042598826 0xf8c23380ab015a 0x11a2023c1c5013a 0x37c2dc40ab8852) (w 0x2ba12dc071038a 0x13c412d850b01fa 0xb0422a852507b6 0x135c2bd84e500e2)) (q (w 0x996044822d0722 0xb9c039823d00d1 0xbfc160824d05fa 0x11942a6843f08ee) (w 0xc0415082c708c2 0x146426b8521013a 0xb741bf822d0722 0x1474289808904ca))))) (q (q (q (q (w 0xce400f827880d3 0xd3409181af0676 0x163c034c069003f 0x1e4051808e80e7) (w 0xe44174806d01ca 0x22426b406d8602 0x11c20c809284cb 0x6b2049c1c503d6)) (q (w 0x19c2d6826783ea 0x2740e2821a84f3 0x31a13cc279051b 0x9e428c830101d6) (w 0x1c415381ac818f 0x1134285427980ce 0x3a4030428f85c2 0xafc04783810722))) (q (q (w 0x149423884610a9a 0x9e404e828f01a6 0x99406385190602 0x1542030c08900e6) (w 0xba425183bf0366 0x7fc07184d30602 0x7b4033808b099e 0x6ac25c846f03aa)) (q (w 0xd3c28340738246 0x20c0ea81ed09c2 0x27423781ab00ce 0x22041c1230012) (w 0xa9c26e808b8b2e 0x31e17082e9089a 0x3a4153808b0975 0xc04047408b81c2)))) (q (q (q (w 0xa34063809d0116 0x16c2c780730106 0x18408f804f00aa 0x156044806906aa) (w 0xb3c269858f09a1 0x22402a82d1059a 0x10e417e40558a06 0x10640dd40618512)) (q (w 0xf340238093005e 0x98c07383d901be 0xb4411882330572 0xbc0dd4047813a) (w 0xea411e85c8805f 0x20e17a857880d3 0x1482044c2d906fd 0xb6428c408b876e))) (q (q (w 0x24e290837f011f 0x1392063c055076e 0x8b41c884d704b6 0xb742bd82cb0a26) (w 0x11a070c51d06fe 0x163c28c4047860e 0x48c17540e181c2 0xedc063852101c2)) (q (w 0x7b428540c780aa 0x31c2c7801f020e 0x8241f540e18a32 0x3f427284f10616) (w 0x27405780d1020a 0x144c26b851d0a16 0x14642c7801f015f 0x6b2063c0c701c2)))))) (q (q (q (q (q (w 0x142c0f6855f0162 0x952070c52106fe 0x9a4085824100b6 0xc2ae82f90416) (w 0x5ac065827b06ce 0x89c11083a1035a 0x62422682dd03da 0xe1a9837f0a16)) (q (w 0xee41da80e10a42 0x140c02a80c70622 0x88c1b5820a80ab 0x3f40bd80c78742) (w 0x38608d856a8197 0xb24184802707e1 0xf7c23080ad01a6 0x634100815e804f))) (q (q (w 0x103c0cf841f0236 0x11e421284af08ba 0xdea074c3950582 0x4e422a410582e2) (w 0x41e1ca82c10ade 0x91a085c58304c5 0x103429283e30ae6 0x1ec1df4139880e)) (q (w 0x94297415f872a 0x212012c23d00d2 0x1c15d406981e2 0x6361ca84a482f7) (w 0x148c0c6822d0271 0x2740c58075072a 0x135409985108367 0x8041a683968403)))) (q (q (q (w 0x163c28842218a7e 0x3bc10e42418a2e 0xef40b8837307da 0x16440c983a90bc2) (w 0x10ac20d85250926 0x117422a845903ba 0x15ac160818d0236 0x7fc0c5822d072a)) (q (w 0x59a077c1bd0a76 0x3c12741678a52 0x75c20d843f0a56 0x63422e845903b6) (w 0x62c1ca856b0582 0xfcc0984171837a 0x420882478a6a 0x15ac0d2822f080e))) (q (q (w 0x7fc0de818b072a 0x10bc00b82c084ab 0xe54139854d034a 0x7f42ca82c684cb) (w 0x5e410e41fd8606 0x2840fe426981da 0x9e61e9821683fb 0x9ee2df829b04c5)) (q (w 0xd8413683a706f1 0x98c15d81db088e 0x540668305090a 0x108c1d482c90b7e) (w 0x1064208849308ce 0xe5409a81b7082e 0xc1c18481ff0316 0x154037854d04e6))))) (q (q (q (q (w 0x93421e8378802b 0x111c138826d074e 0x58c19382630576 0x5405182c30b7e) (w 0xc1c184818b072a 0x5602a806f0a9a 0xb0415f822b01cd 0x1541ca854d002a)) (q (w 0x5c200ac3070612 0xb0c0b1824d04f6 0x11840db81930752 0xc1c00a84130876) (w 0x7fc02a818b0612 0x12cc24985d6802b 0x7fc2c881310bc2 0xc5a066c00107e6))) (q (q (w 0x11c40db81a30426 0x11a4292841b081e 0x8ae0c58395085a 0x68c0d281db0239) (w 0x9c6171846a823b 0xccc16085e5057d 0x9ee1ca82730a9a 0x8d2146c231093d)) (q (w 0xb0415f82c9002e 0x15342338333034a 0x6dc209841904e6 0x38211ac18b072a) (w 0xa0c09840e18466 0xd7c0ce8216851f 0x50c0ae842b08f6 0x4c42f084b7095e)))) (q (q (q (w 0x4d42c8828f05ce 0x16fc24281ff072a 0x86c051800107e6 0x57602a806f00fa) (w 0xaec2c482e7050d 0x106c2a68467096e 0xbfa0cec4130832 0x6740ae81850956)) (q (w 0x28c2df81ff072a 0x162a0aec0550436 0xa0c14381310b2a 0xb1a098c055026a) (w 0x154c134419d88a2 0x91a134c2a501da 0x115408d841b0002 0xe54160856b08ba))) (q (q (w 0x86c04f80a303fe 0xe2c08380e88003 0x3a60c7828d071a 0x98c1ff835b0209) (w 0x103c1c981eb0786 0x63422e81db03ae 0x41e14683950582 0xf7c23081e30159)) (q (w 0x174c15f411b8136 0xec08541db8582 0x10fc126824f0536 0x2540b182c108b2) (w 0xafc119837c8077 0x123c083410b8582 0x1622074c0e904f6 0x9ec12c410784fe))))))) (q (q (q (q (q (q (w 0x62c184830703fe 0xa4412641e3837a 0x62c0de857e8467 0x36e06d85a6848f) (w 0x3b425a825f0b25 0xae4098829f030a 0xee40ae822d0462 0xfd42df845303fe)) (q (w 0x154037807d078e 0x33c20a80cc8263 0xb8c003829706e2 0x7fc1dc8055026a) (w 0x82c11240cf83d6 0x3dc28081ef03ca 0xc1c0ff823481ef 0x7c41d1415d837a))) (q (q (w 0x7dc0a583768417 0xd241b1816b03d2 0x35e18580d68297 0x153423c8183033d) (w 0x148a0c1c39504e6 0x6741098469081e 0x72c03a819b01a6 0x512069c09d0316)) (q (w 0x10c1294145829e 0x11dc015826d02f2 0x10fc249826307ae 0x105c2df83bd0a9a) (w 0x4d412380250826 0x1bc0c583070612 0x1ec00a822d00fa 0x572012c055037a)))) (q (q (q (w 0x5e604e802b83c6 0x16f20e5c0ed0b4d 0x33611780cd019e 0x43420d84b1027d) (w 0xe54160856b08ba 0xbf40038312819f 0x3c21f847303d6 0x15ac0b384590a9a)) (q (w 0x27c05183950582 0x3e0de82a10456 0x135c047c08f072d 0x1d4060c0c103c7) (w 0x13220f4c0550602 0x84e17284c70106 0x93415d829b01cd 0x412073c4550872))) (q (q (w 0x9342f08441092e 0x104414d835b0b22 0x8b42df80e704c6 0x9400a80a30586) (w 0x1bc1ca8135037a 0x15403a807d00f6 0xedc18383090602 0xf0418f401583d2)) (q (w 0x84c09983c90a1e 0xc0418580150a7e 0x1ec03a819505f6 0x194276401580aa) (w 0x12c16c800909c2 0xf242ba80b900a2 0x28426b807b00ce 0x540ff819d0122))))) (q (q (q (q (w 0x15403a81bd0316 0xf041948238804b 0x14fc09982210a1e 0xbdc11b83368097) (w 0x13fc15a836300d2 0x14742ee852109ca 0x86c04880a30262 0x5402a807b037a)) (q (w 0xdfa028c243004a 0x90c02884d905ba 0x94188805500ea 0x1a6099851280a3) (w 0xbc415a40e780a2 0x28c09882010296 0x136426381bd0436 0x1d403d805101ce))) (q (q (w 0x146012801500aa 0x24427f856d0989 0x6f40ff821b04d2 0xee400a806700aa) (w 0x1d426b8051004a 0xa74021401580aa 0xf5c131824f049a 0x9ec1de81eb0876)) (q (w 0x62c0b1817101c2 0x28c04f82c3037a 0x4d418483070056 0x1540bc801500aa) (w 0x7ac1934025802a 0x1584117822d0087 0x302028c395031a 0x9602a802501a6)))) (q (q (q (w 0x24c26c853f06fd 0x5e40694025804a 0x5402a80250183 0xc041168000804b) (w 0x1472000c1bd0772 0x954086852105d6 0x86c051809f0002 0x5402a8135037a)) (q (w 0x39e01283b90602 0x34c034c06909ad 0x9418080e7020b 0x17740f1402580aa) (w 0x15400a813501de 0x1540608025076e 0x27c06640c1802a 0xa8410d800f0146))) (q (q (w 0xe5409a80c10602 0x6f401283b7002a 0x3a4110400f80aa 0xac04e80a3013e) (w 0xedc00a8309060e 0x3c02a81bd004a 0x560078055020a 0x412012c283050d)) (q (w 0x15400780150602 0x131406d8520801f 0x13942be81870312 0x14942a684710b36) (w 0x13c418182c708c2 0x15428580f709fe 0x7c416b401589ae 0xc2c03d85c48183)))))) (q (q (q (q (q (w 0x13fc27884e50472 0xb642ac80c1069a 0x146404781090112 0x5402a83950a16) (w 0xd542ce401589ae 0x43409f8223069a 0x156c095803503aa 0x15340dc80ad0a46)) (q (w 0x7e420d83e5081e 0x674068846908c2 0x62c03a8531058e 0x88a044c1c1013a) (w 0xc0404440cd8302 0xe8c207858681b7 0x150c16382e108d2 0x89a073c075072a))) (q (q (w 0x13c2066c0fd019a 0x6cc0ea80cd0616 0x142c28c858f0a26 0x5406d81c10112) (w 0x44c2ed401580aa 0xe740bf805e80ab 0x2260f781e503e2 0x754066c2e10745)) (q (w 0x36e1ca81a3057e 0x22416b849100bd 0x130c05e801909fe 0x15a200cc09105b2) (w 0x17e1ca8115045a 0x15cc1638463057d 0x226203840d0a4a 0x75422e81a90445)))) (q (q (q (w 0x6404481a301b6 0xe540ca810905b2 0x135c27d81bf0316 0x139200cc2430a32) (w 0x1ec28c80898182 0x11ac2c540198032 0x14420383990a4a 0x1461ca81a3031a)) (q (w 0x162c15f82710581 0x101c20685250ae6 0x106c0e98054817b 0x36e0df845d08aa) (w 0xe6c23583d1071d 0xafc16081e105c6 0xc9c20e80db0b36 0x53c08981eb077a))) (q (q (w 0x28c02880bd034a 0x17c1808395013e 0x692028c18b037e 0x11a420781a3028a) (w 0xb1c1748205040e 0xe540288543033a 0x1460df83010316 0x162c12885d902f5)) (q (w 0x1034292843f0ae6 0x62c1ca84070816 0xa6412940e98b7e 0x9441cc85d904c6) (w 0x14941ea843f0b16 0x62c1ca845508b2 0x4b41ba40ef8b7e 0x6140da83b3076a))))) (q (q (q (q (w 0x58c20984af0732 0x122c00382bb07ce 0xa4c23e82c481fb 0x88c0fc80fd0476) (w 0xb7c05a803501de 0x6fc180818b072a 0x244037807b00ce 0x135c05185bf0142)) (q (w 0x1ec19384e503e2 0x9da077c0a30b7e 0x1534292844104a2 0x4ec1fc83f707f6) (w 0x6840ea822702da 0xb7c05a803501d2 0x19c0df818b072a 0x3bc116811500f6))) (q (q (w 0x135c04880a10146 0x88c02a8408806b 0x4bc16f841b081e 0x7e4102820908d2) (w 0xd40ce82c70b4a 0x14403d806f09ae 0x6418084fb037e 0x660c58395002a)) (q (w 0x45401ac567057d 0x56403d851d05c2 0xabc0448495086a 0x135c28c85130212) (w 0xe5429f84fb037e 0x15cc2cd40518316 0x7c40d184e5081a 0x36a044c39503aa)))) (q (q (q (w 0x68c0d281130086 0x6fc0c5845d081e 0x89c0b6813a8087 0xb0416f8011002e) (w 0x224021859b085e 0x62c1ca826507f2 0x82c2724011837e 0x15cc2cd82bf05c2)) (q (w 0x4408a81a5081a 0x27c0df818b072a 0x1392008c0a30142 0x7e410482df0866) (w 0x442a1819d05d2 0x6fc180818b072a 0x15c416d85128023 0x88c0fc819d0122))) (q (q (w 0x1ec27281f10202 0x6fc26b801100ce 0x64028830109f6 0x46285818b002a) (w 0x5e1da81e7057d 0x140a00cc3470a39 0x5a4281404383da 0x2261a5839680a3)) (q (w 0xed412b40db85b6 0x10c0d6850281d3 0x13c41da84a681df 0x31c28c852109ca) (w 0x21c10782d90162 0xb84028816b0a06 0x3bc26b80430746 0x462858011002a))))))))) (q (q (q (q (q (q (q (q (w 0x5a021c2090a71 0x1461ca807b05d2 0x2c604c80d90a61 0xc0406cc09d01cd) (w 0x3be0e684fa81cf 0x3f602f838d0add 0x15cc01382310581 0x9e2ad840d04e6)) (q (w 0xa2c13981150ab5 0xe5404e83e90826 0x17c013410180ea 0x27403a8395022a) (w 0x4dc05640278316 0x1694234855b07ca 0x2740c582c70272 0xb1a02fc075072a))) (q (q (w 0x2341ee40ab8156 0x43c09b8405015a 0x81410381b90ab6 0x62c080828b0272) (w 0x23603a8395013a 0x3f201dc2c30075 0x3f61ca8115045a 0x146202fc08d00bd)) (q (w 0xc2c055408d85aa 0x39c00840998132 0x66c06880c6820b 0x19c058810f89e2) (w 0x140c0f681ad02d2 0x4400a81c70602 0x2c600a84fb020a 0x17c06c8307004d)))) (q (q (q (w 0xca402f402781de 0x54013801080bf 0x5a2077c01509f6 0x44e281810583da) (w 0x4ae18582090339 0x19c063809909e1 0x6b4020820f0636 0x140c28981ed089a)) (q (w 0x540898519086a 0x71c07780b10022 0x4600a84fb0022 0x1164207845b0659) (w 0x44285401588ba 0x26611681d88023 0xb64186820f0291 0x1282058c1ed0212))) (q (q (w 0xfaa063c0ad0496 0x15f410484e501aa 0x3dc0c484f109fe 0xd0c19f84fb0a42) (w 0xc041cb82db0a26 0x13da06ac33d09ae 0x42077c4cb05b6 0x15dc26b40d581aa)) (q (w 0x4c629f83968227 0x4419e80d503c5 0x82c23885d081ab 0x14416384e50a4a) (w 0x7c07b850309fe 0x14841da834509f6 0xc0406d85130042 0x4419e84d70a3a))))) (q (q (q (q (w 0x4419e81e301aa 0x414001815680a3 0xc44073850303da 0x70406340038152) (w 0x115428183e50a4a 0x13ec16080af08ba 0xb542898343045a 0x3042728071072e)) (q (w 0xcf404e80030a32 0xca402880a90022 0x10c08740038722 0x148427d83b5038e) (w 0x6ac0b580670246 0x39c28181ed035a 0x25c28140af8602 0x13ec065801f09e2))) (q (q (w 0x144c0108521068a 0x146406084e5086a 0xc19e851d015e 0xe285801100a2) (w 0xe5403e836d0725 0x146050812a8023 0x25e051812f0b49 0x142009c01307e1)) (q (w 0x98401240518316 0x1f42df844904ba 0xcdc093833a804b 0xafc244832c815f) (w 0xe54139854d08f6 0x31e143858a8183 0x46409681d10805 0x103c25a85910342)))) (q (q (q (w 0x162c23484670836 0x441e38035004a 0x7fc1dc81150722 0x27c0c58301012e) (w 0x42a008c1c90436 0x15cc23a858b04fe 0x14c4203840d0a4a 0xe4408a8075033e)) (q (w 0x72407583b90602 0x149429a80c6804b 0x3840d281eb080e 0x14dc04f818b072a) (w 0x1272063c30103fe 0x32e1ca807501d6 0x4541ca818b0069 0xb84008851c81ab))) (q (q (w 0x1392070c0030746 0x1ec073c51905ae 0xe8c17080d501ef 0xc070851d0392) (w 0x23428940d58a06 0x19c2a484c4811b 0x167c04880c701da 0x7fc10d82e7012e)) (q (w 0xe5400884f10316 0xa41dc83010392 0xb6c01284d7022a 0xc0ea802509ae) (w 0x1662012c5130a3a 0x15cc15884e505c2 0x135c20680f905da 0x14408081a109e2)))))) (q (q (q (q (q (w 0xe5428c818b03fe 0x147408a80030392 0x3540ea8513004a 0x5540b540258a06) (w 0x9406ac34706c6 0x454061402589f6 0x682061c343072a 0x1c20780b3071a)) (q (w 0xdc13b81eb08ba 0x8b4225843b05fa 0x1f41ca8343022a 0x33406140b380de) (w 0x30c1ac83a08187 0x2cc07e40c38a3a 0x30c0ea851d0686 0x9428180030392))) (q (q (w 0xd0c07b80fc8167 0x1392061c0030392 0x62c0d040cd85ea 0xd642108481081e) (w 0x4541ca80cd073e 0xd0c07e822d00f6 0x75428c80030392 0x147401280b30186)) (q (w 0x9627d80d50a06 0x1272059c5b5089d 0x115429a83010862 0x103c0cf8035057e) (w 0xee41ca82bf08ba 0x460088518806b 0x30e170851d0006 0x5401a83410a35)))) (q (q (q (w 0x561ca82bf022a 0x4e01180130b15 0xf942a68039085d 0x109201cc4b7095e) (w 0x4a06ac21f0306 0x3041fc8461091e 0xb9c17185210682 0xd6400a8519022a)) (q (w 0x4e0018203074a 0x162c163802d018d 0x8c420385250602 0x67c20685730582) (w 0x75428c8395022a 0x147400182030026 0x30c001806b004a 0x4ec0e580448027))) (q (q (w 0xfe423084730046 0xc041d181d50896 0x45403a806f00fa 0x14641a0800302ee) (w 0xc00882b90a42 0x9406180130a3a 0x1392008c00300d6 0x8e426b401380f6)) (q (w 0xc440468027002b 0x8e008802505ea 0x103c0cf81dd09c9 0x4541ca82bf08ba) (w 0xc9415984c4804f 0x77427980d101c6 0xb842728513011a 0xc29083b7004e))))) (q (q (q (q (w 0x94011851d0622 0x46008800300d6 0x139200ac2f50029 0x13ec008807b0046) (w 0x8e21282168023 0x9a40488549097d 0x7f40ff821b09d2 0x25406a40278316)) (q (w 0xe8a022c5c10136 0x41c195408d83aa 0x5bc0b9846108e6 0xe404680450306) (w 0xb9c170839501ba 0x25404d83b90196 0xc0400180eb0a62 0x5dc04680448073))) (q (q (w 0x3ac065803905c2 0xe600183b90602 0x1174016841b00a9 0xafc01a83c50a86) (w 0x7540eb83a305c2 0xb60018301072a 0x7fc05182650045 0xb410d83b90316)) (q (w 0x150a01ac00302ee 0x7541d182e1013e 0x3fc05b40458602 0x72c029801d0122) (w 0x11d419d80af058e 0x101c20682290a4a 0x11401481a3031a 0x135c16d8035031e)))) (q (q (q (w 0x1ac1ca80390a42 0xc0af83010652 0x85a00ec4fb0696 0x27c1328425005a) (w 0x62c0ff821b0146 0x14540bb80030772 0xc035801d09ee 0x1ac02f401d8652)) (q (w 0x62c04b40298006 0x77416b84de805b 0x994212821703aa 0x62c29b8097013e) (w 0x8a01ac00303fe 0x28c26f826503ba 0xbec0ae8083013e 0x1440ff84eb006a))) (q (q (w 0x143c0bb83b70316 0xa429f80890a2a 0x74194800300d6 0x13e2011c0250022) (w 0x7401184f7086a 0x2200ec011004a 0x12ec25e802380ca 0x2dc02c8053009a)) (q (w 0x24426b82db01fe 0x7f40ff821b04d2 0x1ec033806b0332 0xc1dc830100ea) (w 0xec41b8823e8053 0x10dc29285350b16 0x25c10b85bf0846 0xa401ac18b03fe))))))) (q (q (q (q (q (q (w 0xc04035852102ee 0x1642014c0030772 0xdcc09683b1082a 0x7fc04b83c7029a) (w 0xc04037807d0332 0x14540bb80350772 0xee4180806b0052 0x3bc01340298006)) (q (w 0xa427b84fd0996 0xc03583010772 0x144a013c07500ce 0x1d4013853f0112) (w 0x140c0088025003a 0xb6408183248023 0x9e0fb83a2803b 0x69a014c07509ad))) (q (q (w 0x7ec20782890b6a 0xa0413c8499091a 0xe7c1d1835903aa 0x9c0ad8177068a) (w 0xa8417082e705c6 0xc1ca8521002e 0xc101815f09ca 0x5e001806b0a32)) (q (w 0xb1414082450581 0x103429284930ae6 0xd6405984070816 0xc073839f03aa) (w 0x2b201ac345072a 0x15341f2811b0076 0xc2418381db08ba 0xc441ca804101b2)))) (q (q (q (w 0x148426b8345018a 0x9c0ad80348073 0xbec29083b7005a 0xe416c8103063e) (w 0xc4400180c505ea 0x13940c58332806b 0x7740ff84a88073 0x5dc1db84e50072)) (q (w 0x5c01a80398a42 0x176200bc00300d6 0x8f42a682bb0316 0xb4c052847308e2) (w 0x149c2c54035872a 0x98c2df823d006e 0xae417382e300c2 0x148428c8345006a))) (q (q (w 0xd600b80030406 0x53413c8359073d 0xf1c01381ff02b6 0xc7c14882fb005a) (w 0x1f417a8103003a 0xedc0bb82d900de 0x148427283450006 0x5c03d80350052)) (q (w 0x5e27d800300d6 0xa5414483710b95 0x1fc1fe800c803b 0x163412981970886) (w 0x140a006c22d0722 0x460128011002e 0x66a00bc391022d 0xb341df402585a2))))) (q (q (q (q (w 0xa61dd8268804f 0x15ba010c3470041 0xb3410d402d8722 0xde0fa8596806b) (w 0x6b201dc0410ba9 0x9a022c1f5010e 0x144426f80278722 0x104401783f0809b)) (q (w 0xa1411883dd060e 0xf3412d852d004a 0xe4404e81ff01be 0x14e01a8518805f) (w 0x139202ac1c3013a 0x70c2bd851d005e 0xbe00180550006 0xbc21a80550005))) (q (q (w 0xd94155826a805f 0x9aa02ac0f30ac6 0xbec1908275055a 0xedc01f85370982) (w 0x3cc1d280550a2a 0x137c1e081f50ac6 0x143c06b84eb03fe 0xc0e1809d006a)) (q (w 0x4bc13783f0807f 0xe1c0dd825b0b56 0xa141ee83070822 0x37c1e6852d004a) (w 0x70c04e802f007e 0x1392017c00303fe 0x9e28c851d004e 0xd4401fc54509ad)))) (q (q (q (w 0x5a202ac011005e 0x9c001405983ea 0x115c10b405980b2 0xe440bb83b7057e) (w 0xaa202fc51d0a42 0xb8402f406181f2 0xb540b481d50472 0x135c0ff81c300b2)) (q (w 0xd2c01f40598006 0x44017805500b2 0x2442e184c4805f 0xc0401a802905b6) (w 0x146426b852109e2 0xbc289403f83fe 0x1260248008805f 0x13ea02ac3510a89))) (q (q (w 0x11ac160402f805e 0x14940c983870942 0xf74183854d0822 0x27401d80ab07be) (w 0xc0e7804103fe 0x1060ef851a8077 0x8402cc045004d 0x17e121800309ae)) (q (w 0x59c003803d03d5 0x1e116839101d2 0x128a020c0410a3d 0x19627180e50aca) (w 0x862035c35d0131 0x16cc0a3829b007a 0x116421f8391045a 0x27c003406f8b8e)))))) (q (q (q (q (q (w 0x146401a851d0146 0x5dc1018483003a 0x49402440078a42 0x21c0d88037016a) (w 0x4f40728564806f 0x131407a803709ca 0xd401484f10122 0x80c29d81ff0602)) (q (w 0xde001852102ee 0x17c26b80070a32 0x442003c0030076 0x160400b802d025a) (w 0x5e1c583890736 0x2407183e10989 0x2616384ff09ca 0xc7c26280e30199))) (q (q (w 0x20400482fb0646 0x3442e68129035e 0x262bd8003042a 0x3e415b83830bc5) (w 0xecc27f84c506de 0xc8c262402d858e 0x5b40ba802d05f6 0x64c1d480170012)) (q (w 0x106c292853508b6 0x117422a84590856 0xc0ff822d0b8e 0xcf400c81f303aa) (w 0x135c16c8169072e 0x90c010803b000e 0xe340c8806a8013 0xc1c03782c3036e)))) (q (q (q (w 0x5c1d5855706e6 0x14d422d81930752 0x115422c841b0a4a 0x7411685c708ba) (w 0x136426a8177076e 0xe5a00bc48303fe 0xc00b82d906ae 0x24003803b0486)) (q (w 0xe141f382c0802f 0x14d42a683ad0b6e 0x108c21280a3013e 0xedc00e82170a6e) (w 0x8ca00cc1ff0a42 0xb841c3831d0586 0xea40b182bd0582 0x14942a685850326))) (q (q (w 0x108c21284270822 0xc2404582fb042e 0x660ff8019060e 0x75400c81770a41) (w 0xb641cb820f067a 0x1c004801709ae 0xc0e1803b0006 0x1e008802f09f6)) (q (w 0x34a004c33d001d 0x71404e80350056 0x1a400bc0030a06 0xa140234019800e) (w 0x96c1e680250b56 0x714029402581be 0xae2c7809d0006 0xe442bd802509bd))))) (q (q (q (q (w 0xac287801f0482 0x4d404e81c5006a 0x1ca012c00303fe 0x47c18c805b009e) (w 0xc4402c84d68057 0xee418880090056 0x114026402b8006 0x47c2d78140805b)) (q (w 0x2401584d1005a 0x6401281310006 0x6600380030012 0x1494250824b001d) (w 0xe442e385a908aa 0x960e2809d045a 0xae266800109a5 0xcfc28180010125))) (q (q (w 0xc09a80170056 0x1472000c003001e 0x412185210042 0xef41f7811c8057) (w 0x15c05e80cf045e 0x67401480a3013e 0x4d40c581bd072a 0x24281830103fe)) (q (w 0xc00b802b0a32 0x44c00380190002 0xc0038009002e 0x4340d880268003) (w 0xdd40a181610662 0xc4c1738401090e 0xec411d82490712 0xee42c581850aae)))) (q (q (q (w 0x14d41c8822d0602 0x1534239845908b6 0x149400181ff067e 0x135c28c85c708aa) (w 0xc121801f004a 0x7c28e8003001e 0x9426b400f8486 0x3c2bb851d0006)) (q (w 0x90c0048001003e 0x600180070032 0x135a003c2cd0a31 0xbb400a400f85a2) (w 0x5e154847e802b 0xe200cc5df0001 0x29c27d8503002a 0x9e1778238804b))) (q (q (w 0x9200bc0f9002d 0xb44165801906a2 0x4003800f0652 0xae00082cf0a26) (w 0xb6268843509a9 0x641a8834b0049 0xb44015802d0596 0x144c0008007059e)) (q (w 0x200cc001059e 0x54c113400f801e 0x82429940258742 0xabc13582a909e2) (w 0x142c20381090822 0x62c1c88115034a 0x14cc0ea849a8057 0x152c1578209004a)))))))) (q (q (q (q (q (w 0xac27a80170212 0x62c1cb8351004e 0xe44194800f014e 0xb3c16680190a32) (w 0x144c28180010596 0x147200bc001059e 0x5c28985df0696 0x54200bc001059e)) (q (w 0x13c427f84230616 0xedc0bb8061042e 0x9c0ff852104d6 0x10d4165823905e6) (w 0x10d40ab81d509f6 0x144c00380a700aa 0x4142854019859e 0x2c42824025886a))) (q (q (w 0x3c0038019004a 0x3e00082cf002e 0x6007817d0001 0xfa007c09d0069) (w 0x134a00bc1c30086 0x3a00cc2d1059a 0x135c00182110b76 0x5a00cc5190032)) (q (w 0x15410184fb0152 0x1e00380190006 0x5e16682cf0a1d 0x139428e834300d9) (w 0xc1dc80450a26 0x9627d8021002e 0x2c0fa85970091 0x111403f84e5016a)))) (q (q (q (w 0xd0401480790982 0x13ac28885150722 0x10c0ca80a900ce 0x14dc05180630122) (w 0x70c18083b903fe 0x19c133400b8006 0x3401e807e804f 0x1940bb82a102ca)) (q (w 0x9c0208177003a 0x65410880a90906 0xee40ff85370146 0x2c00181c30602) (w 0x2e27d8025002e 0xc0e180370a25 0x9400584fb002e 0x36064821c8017))) (q (q (w 0x5c008800b0a31 0x1e0008019000e 0x2e26b807109c9 0xc5423983cb0a39) (w 0x3e40024017859a 0x117c05f80bb0252 0x1616c801b035e 0x4033857b0016)) (q (w 0x134200cc011000e 0xe1c151401b886a 0x15ec005401d8a6e 0x4400380010017) (w 0x2e407c84f0804b 0x72013c0910142 0x1044292854d0752 0x9f40068423084a))))) (q (q (q (q (w 0x148413583b702ee 0x7fc033802709ca 0xbbc179851309f6 0x1140d78335073e) (w 0xb641cb80db0042 0x40338019004a 0x440018007014e 0x144c1658014801b)) (q (w 0xb4426b82cf05a2 0x4e00985028023 0x3400380010022 0x4400284d68023) (w 0x34168800700ce 0x36c00d40058002 0x1416782d10a26 0x140a002c00d000e))) (q (q (w 0x1e26b800100ea 0x24404284db0045 0x4c278803501e2 0x6f402880670a32) (w 0xc00280070002 0x242bb400d8a06 0x140038003001a 0x83403d804a801b)) (q (w 0xb2c16682cf06fe 0x400380a9001a 0x3a003c005026a 0x146400184d7038a) (w 0x1dc01880fa801b 0xc6405d80330242 0x2428982db00ba 0x1c0008067000a)))) (q (w 0x5a007c00d0006 0xc0427280e505d2 0x7c022808f0772 0x3400780030486) (w 0x140048005000e 0x15dc005400d8006 0x24003800d0002 0x140be80050006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok788477 : (runProg 5 (evenMask 217) (s788477,get4 s788477 0) p788477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h41 h42 h51 h62 h92 h107 h122 h123 h124 h128
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4003 u51 51) u115 115)
  have u81 := (R (R Z4004 u51 51) u115 115)
  have u27 := (R (R (R Z4058 u51 51) u91 91) u115 115)
  have u33 := (R (R Z4089 u51 51) u115 115)
  have u97 := (R (R Z4090 u51 51) u115 115)
  have u43 := (R (R (R Z4126 u51 51) u107 107) u115 115)
  have u53 := (R (R Z4148 u51 51) u115 115)
  have u117 := (R (R Z4149 u51 51) u115 115)
  have u126 := (R (R (R Z4152 u51 51) u62 62) u115 115)
  have u63 := (R (R (R Z4153 u51 51) u115 115) u127 127)
  have good : Claims4 f s788477 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u63 Z1562 63),Z3522,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z488,(R u37 Z1960 37),Z3783,Z488⟩,⟨Z815,(R u63 (R u43 Z2388 43) 63),Z4041,Z815⟩,⟨Z1219,(R Z2907 u128 128),Z1219,Z1219⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1654 u92 92) u128 128),Z3613,(R u65 Z71 65)⟩,⟨(R u43 (R u27 Z531 27) 43),Z2028,Z3854,(R u43 (R u27 Z531 27) 43)⟩,⟨Z923,(R Z2485 u128 128),(R (R Z4150 u51 51) u115 115),Z923⟩,⟨Z1310,(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128),Z1310,Z1310⟩⟩,⟨⟨Z161,(R (R (R Z1817 u97 97) u107 107) u115 115),Z3658,Z161⟩,⟨(R Z643 u5 5),(R u42 (R Z2141 u41 41) 42),Z3906,(R Z643 u5 5)⟩,⟨(R Z1041 u92 92),Z2660,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u27 Z1397 27),Z3319,(R u27 Z1397 27),(R u27 Z1397 27)⟩⟩,⟨⟨Z334,(R u37 Z1879 37),Z3718,Z334⟩,⟨Z790,Z2329,Z3952,Z790⟩,⟨(R u21 Z1133 21),(R (R Z2778 u53 53) u62 62),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R Z1524 u62 62),Z3434,(R Z1524 u62 62),(R Z1524 u62 62)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u63 (R u27 Z1572 27) 63),Z3564,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z499,(R u37 Z1971 37),Z3823,Z499⟩,⟨Z822,(R u63 (R u43 Z2399 43) 63),Z4071,Z822⟩,⟨Z1226,(R u57 Z2923 57),Z1226,Z1226⟩⟩,⟨⟨(R u1 Z99 1),Z1712,Z3618,(R u1 Z99 1)⟩,⟨Z565,Z2042,Z3875,Z565⟩,⟨(R Z932 u81 81),Z2541,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1331,(R u63 Z3227 63),Z1331,Z1331⟩⟩,⟨⟨Z172,Z1824,Z3665,Z172⟩,⟨Z683,(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3919,Z683⟩,⟨(R u85 Z1062 85),Z2686,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1405,Z3327,Z1405,Z1405⟩⟩,⟨⟨(R u42 Z463 42),(R u101 Z1895 101),Z3724,(R u42 Z463 42)⟩,⟨Z795,(R u42 Z2342 42),Z3963,Z795⟩,⟨(R u85 Z1170 85),(R u126 Z2796 126),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u126 Z1536 126),Z3460,(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1606,Z3572,(R u1 Z39 1)⟩,⟨Z512,Z2011,Z3828,Z512⟩,⟨Z896,Z2435,Z4106,Z896⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u57 (R u42 Z2954 42) 57),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u65 Z129 65),(R u42 Z1729 42),Z3635,(R u65 Z129 65)⟩,⟨Z604,Z2054,Z3883,Z604⟩,⟨(R (R Z959 u17 17) u51 51),Z2566,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u63 (R Z3236 u59 59) 63),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z181,Z1843,Z3680,Z181⟩,⟨Z777,(R u43 (R u42 Z2227 42) 43),Z3928,Z777⟩,⟨(R u85 Z1103 85),(R u124 Z2690 124),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u21 Z1449 21),Z3337,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u42 Z472 42),(R u37 Z1913 37),Z3758,(R u42 Z472 42)⟩,⟨Z804,(R u126 Z2365 126),(R (R Z3974 u51 51) u115 115),Z804⟩,⟨Z1191,(R u63 Z2814 63),Z1191,Z1191⟩,⟨(R u126 Z1542 126),Z3495,(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1629,Z3578,(R u65 Z63 65)⟩,⟨(R u43 Z519 43),Z2022,Z3832,(R u43 Z519 43)⟩,⟨Z901,Z2461,(R (R Z4134 u51 51) u115 115),Z901⟩,⟨Z1294,(R u63 (R u57 Z3117 57) 63),Z1294,Z1294⟩⟩,⟨⟨Z155,(R (R Z1763 u97 97) u106 106),Z3652,Z155⟩,⟨(R Z614 u92 92),(R u42 Z2135 42),Z3895,(R Z614 u92 92)⟩,⟨Z1013,(R (R Z2589 u113 113) u122 122),Z1013,Z1013⟩,⟨(R (R u27 Z1365 27) u59 59),(R u63 Z3274 63),(R (R u27 Z1365 27) u59 59),(R (R u27 Z1365 27) u59 59)⟩⟩,⟨⟨Z185,Z1869,Z3712,Z185⟩,⟨Z784,(R u124 Z2268 124),Z3936,Z784⟩,⟨(R u85 Z1111 85),Z2753,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1503,Z3359,Z1503,Z1503⟩⟩,⟨⟨(R u42 Z477 42),(R u101 Z1937 101),Z3774,(R u42 Z477 42)⟩,⟨Z810,(R Z2377 u106 106),Z4025,Z810⟩,⟨Z1202,Z2880,Z1202,Z1202⟩,⟨Z1553,Z3509,Z1553,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z1563 63),Z3524,(R u65 Z19 65)⟩,⟨Z491,(R u37 Z1961 37),Z3810,Z491⟩,⟨Z816,(R u43 Z2389 43),(R (R Z4043 u51 51) u115 115),Z816⟩,⟨Z1221,(R Z2909 u128 128),Z1221,Z1221⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1655 u92 92) u128 128),Z3614,(R u1 Z90 1)⟩,⟨(R u43 (R u27 Z532 27) 43),Z2030,Z3861,(R u43 (R u27 Z532 27) 43)⟩,⟨Z924,(R Z2486 u128 128),Z924,Z924⟩,⟨Z1311,(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128),Z1311,Z1311⟩⟩,⟨⟨Z162,Z1818,Z3660,Z162⟩,⟨Z645,(R u43 Z2188 43),Z3910,Z645⟩,⟨(R u21 Z1044 21),Z2663,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u27 Z1399 27),Z3321,(R u27 Z1399 27),(R u27 Z1399 27)⟩⟩,⟨⟨(R u1 Z408 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3719,(R u1 Z408 1)⟩,⟨Z791,(R u42 Z2330 42),Z3953,Z791⟩,⟨(R u21 Z1142 21),(R u126 Z2790 126),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1527,Z3437,Z1527,Z1527⟩⟩⟩,⟨⟨⟨Z35,Z1582,Z3568,Z35⟩,⟨Z502,(R u37 Z1972 37),Z3825,Z502⟩,⟨Z825,(R u63 (R u43 Z2401 43) 63),(R (R Z4072 u51 51) u115 115),Z825⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u57 Z2925 57),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u1 Z102 1),(R u42 Z1723 42),Z3619,(R u1 Z102 1)⟩,⟨Z588,Z2045,Z3880,Z588⟩,⟨Z936,Z2562,Z936,Z936⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R u63 (R Z3233 u59 59) 63),(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z175,Z1828,Z3666,Z175⟩,⟨Z710,Z2223,Z3922,Z710⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u124 Z2687 124),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1406,Z3328,Z1406,Z1406⟩⟩,⟨⟨Z465,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3742,Z465⟩,⟨Z796,(R u42 Z2347 42),Z3969,Z796⟩,⟨Z1180,(R u126 Z2797 126),Z1180,Z1180⟩,⟨Z1537,Z3463,Z1537,Z1537⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1609,Z3574,(R u1 Z43 1)⟩,⟨(R u27 Z515 27),Z2016,Z3829,(R u27 Z515 27)⟩,⟨Z897,Z2456,(R (R Z4107 u51 51) u115 115),Z897⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u57 Z2955 57),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u65 Z130 65),(R u42 Z1732 42),Z3637,(R u65 Z130 65)⟩,⟨Z606,Z2055,Z3884,Z606⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),Z2567,(R (R (R Z988 u81 81) u91 91) u115 115),(R (R (R Z988 u81 81) u91 91) u115 115)⟩,⟨(R u27 Z1347 27),(R u63 (R Z3237 u59 59) 63),(R u27 Z1347 27),(R u27 Z1347 27)⟩⟩,⟨⟨Z182,Z1844,Z3696,Z182⟩,⟨Z778,(R u43 Z2228 43),Z3931,Z778⟩,⟨(R u85 Z1106 85),(R u124 Z2691 124),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u21 Z1456 21),Z3339,(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩,⟨⟨(R u42 Z474 42),(R u101 Z1932 101),Z3759,(R u42 Z474 42)⟩,⟨Z807,(R u126 Z2369 126),Z4017,Z807⟩,⟨Z1193,(R u63 Z2815 63),Z1193,Z1193⟩,⟨(R u126 Z1544 126),Z3500,(R u126 Z1544 126),(R u126 Z1544 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1630,Z3579,(R u65 Z64 65)⟩,⟨(R u43 Z521 43),Z2023,Z3833,(R u43 Z521 43)⟩,⟨Z903,Z2474,Z4137,Z903⟩,⟨Z1302,(R u63 (R u57 Z3118 57) 63),Z1302,Z1302⟩⟩,⟨⟨Z156,(R u43 Z1770 43),Z3653,Z156⟩,⟨(R Z615 u92 92),(R u42 (R Z2138 u41 41) 42),Z3896,(R Z615 u92 92)⟩,⟨Z1015,(R (R Z2591 u113 113) u122 122),Z1015,Z1015⟩,⟨(R (R u27 Z1366 27) u59 59),Z3284,(R (R u27 Z1366 27) u59 59),(R (R u27 Z1366 27) u59 59)⟩⟩,⟨⟨Z186,Z1870,Z3713,Z186⟩,⟨Z786,(R u124 Z2269 124),Z3940,Z786⟩,⟨Z1129,Z2765,Z1129,Z1129⟩,⟨Z1511,Z3412,Z1511,Z1511⟩⟩,⟨⟨(R u42 Z478 42),(R u101 Z1939 101),Z3776,(R u42 Z478 42)⟩,⟨Z811,Z2382,(R (R Z4027 u51 51) u115 115),Z811⟩,⟨Z1213,Z2881,Z1213,Z1213⟩,⟨(R u63 Z1557 63),Z3514,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 (R u27 Z1566 27) 63),Z3525,(R u65 Z21 65)⟩,⟨Z496,(R u37 Z1969 37),Z3817,Z496⟩,⟨Z819,(R u63 Z2392 63),Z4067,Z819⟩,⟨Z1222,(R u57 Z2915 57),Z1222,Z1222⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1657 u92 92) u128 128),Z3615,(R u1 Z91 1)⟩,⟨Z543,Z2031,Z3866,Z543⟩,⟨Z929,(R Z2487 u128 128),Z929,Z929⟩,⟨Z1312,(R (R u126 (R Z3210 u122 122) 126) u128 128),Z1312,Z1312⟩⟩,⟨⟨Z163,Z1819,Z3661,Z163⟩,⟨Z671,(R (R u43 (R Z2191 u41 41) 43) u59 59),(R (R Z3911 u51 51) u115 115),Z671⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2666,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u27 Z1400 27),Z3322,(R u27 Z1400 27),(R u27 Z1400 27)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u101 Z1889 101),Z3721,(R (R Z455 u89 89) u105 105)⟩,⟨Z793,(R u42 Z2336 42),(R (R Z3954 u51 51) u115 115),Z793⟩,⟨(R u85 Z1156 85),(R u126 Z2793 126),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u126 Z1530 126),Z3439,(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1587,Z3569,(R u1 Z37 1)⟩,⟨(R Z507 u106 106),Z1983,Z3826,(R Z507 u106 106)⟩,⟨Z883,Z2417,Z4075,Z883⟩,⟨(R u57 Z1242 57),(R u57 Z2927 57),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z103 1),(R u42 Z1726 42),Z3620,(R u1 Z103 1)⟩,⟨Z589,Z2046,Z3881,Z589⟩,⟨(R u27 Z941 27),Z2563,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R u63 (R Z3234 u59 59) 63),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z176,Z1839,Z3668,Z176⟩,⟨Z747,(R u43 (R u42 Z2224 42) 43),Z3923,Z747⟩,⟨(R u21 Z1077 21),(R u124 Z2688 124),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1408,Z3331,Z1408,Z1408⟩⟩,⟨⟨(R u42 Z466 42),(R u37 Z1907 37),Z3746,(R u42 Z466 42)⟩,⟨Z797,(R Z2353 u62 62),Z3972,Z797⟩,⟨Z1182,(R Z2802 u117 117),Z1182,Z1182⟩,⟨(R u126 Z1539 126),Z3469,(R u126 Z1539 126),(R u126 Z1539 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1627,Z3575,(R u1 Z44 1)⟩,⟨(R u43 Z516 43),Z2017,Z3830,(R u43 Z516 43)⟩,⟨Z898,Z2458,Z4110,Z898⟩,⟨Z1288,(R u57 (R u42 Z2956 42) 57),Z1288,Z1288⟩⟩,⟨⟨Z141,(R Z1735 u33 33),Z3645,Z141⟩,⟨(R Z612 u92 92),Z2056,Z3885,(R Z612 u92 92)⟩,⟨Z989,Z2580,Z989,Z989⟩,⟨(R (R u27 Z1363 27) u59 59),(R u63 Z3272 63),(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩⟩,⟨⟨Z183,Z1867,Z3707,Z183⟩,⟨Z781,(R u124 Z2266 124),Z3932,Z781⟩,⟨(R u85 Z1107 85),(R u124 Z2693 124),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1500,Z3341,Z1500,Z1500⟩⟩,⟨⟨(R u42 Z475 42),(R u101 Z1934 101),Z3762,(R u42 Z475 42)⟩,⟨Z808,(R u126 Z2371 126),Z4019,Z808⟩,⟨Z1199,(R (R Z2829 u51 51) u53 53),Z1199,Z1199⟩,⟨(R u126 Z1545 126),Z3505,(R u126 Z1545 126),(R u126 Z1545 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1631,Z3598,(R u65 Z69 65)⟩,⟨(R u43 (R u27 Z522 27) 43),Z2024,Z3835,(R u43 (R u27 Z522 27) 43)⟩,⟨(R Z906 u17 17),(R Z2482 u128 128),(R (R Z4141 u51 51) u115 115),(R Z906 u17 17)⟩,⟨Z1305,(R u126 Z3204 126),Z1305,Z1305⟩⟩,⟨⟨Z157,(R u43 Z1774 43),Z3654,Z157⟩,⟨(R Z616 u92 92),(R u42 (R Z2139 u41 41) 42),Z3897,(R Z616 u92 92)⟩,⟨Z1031,Z2647,Z1031,Z1031⟩,⟨(R u27 Z1395 27),Z3317,(R u27 Z1395 27),(R u27 Z1395 27)⟩⟩,⟨⟨Z187,(R u37 Z1873 37),Z3715,Z187⟩,⟨Z787,(R (R Z2271 u106 106) u107 107),Z3946,Z787⟩,⟨(R u21 Z1130 21),Z2766,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1512,Z3432,Z1512,Z1512⟩⟩,⟨⟨(R u42 Z479 42),Z1958,Z3780,(R u42 Z479 42)⟩,⟨Z813,(R u43 Z2383 43),Z4030,Z813⟩,⟨Z1215,Z2884,Z1215,Z1215⟩,⟨(R u27 Z1559 27),Z3515,(R u27 Z1559 27),(R u27 Z1559 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 (R u27 Z1571 27) 63),Z3563,(R u65 Z25 65)⟩,⟨Z497,(R u37 Z1970 37),Z3820,Z497⟩,⟨Z821,(R u63 (R u43 Z2394 43) 63),Z4070,Z821⟩,⟨Z1225,(R u57 Z2918 57),Z1225,Z1225⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1658 u92 92) u128 128),Z3616,(R u1 Z92 1)⟩,⟨(R (R Z564 u91 91) u107 107),Z2034,Z3868,(R (R Z564 u91 91) u107 107)⟩,⟨(R Z930 u81 81),(R (R (R (R Z2511 u17 17) u33 33) u51 51) u53 53),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1314,(R u63 Z3225 63),Z1314,Z1314⟩⟩,⟨⟨Z164,Z1822,Z3663,Z164⟩,⟨Z678,(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3918,Z678⟩,⟨(R u85 Z1060 85),(R u124 Z2684 124),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u27 Z1402 27),Z3325,(R u27 Z1402 27),(R u27 Z1402 27)⟩⟩,⟨⟨Z459,(R u101 Z1891 101),Z3722,Z459⟩,⟨Z794,(R u42 Z2340 42),Z3957,Z794⟩,⟨(R u85 Z1157 85),(R u126 Z2794 126),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u126 Z1533 126),Z3449,(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1605 u91 91) u127 127),Z3570,(R u1 Z38 1)⟩,⟨(R Z510 u106 106),(R u101 Z1985 101),Z3827,(R Z510 u106 106)⟩,⟨Z894,(R (R Z2434 u107 107) u127 127),Z4105,Z894⟩,⟨(R u57 Z1245 57),(R (R u57 (R Z2929 u41 41) 57) u59 59),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z104 1),(R u42 Z1727 42),Z3632,(R u1 Z104 1)⟩,⟨Z591,Z2048,Z3882,Z591⟩,⟨(R u27 Z944 27),Z2565,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R u63 Z3235 63),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z177,Z1842,Z3670,Z177⟩,⟨Z748,(R u43 (R u42 Z2225 42) 43),Z3925,Z748⟩,⟨(R u21 Z1081 21),Z2689,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1411,Z3333,Z1411,Z1411⟩⟩,⟨⟨(R u42 Z469 42),(R u37 Z1910 37),Z3756,(R u42 Z469 42)⟩,⟨Z799,(R u126 Z2358 126),Z3973,Z799⟩,⟨Z1187,Z2806,Z1187,Z1187⟩,⟨(R u126 Z1541 126),Z3488,(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1628,Z3577,(R u1 Z45 1)⟩,⟨(R u27 Z518 27),Z2019,Z3831,(R u27 Z518 27)⟩,⟨Z899,Z2460,Z4133,Z899⟩,⟨Z1293,(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128),Z1293,Z1293⟩⟩,⟨⟨Z151,(R (R Z1760 u97 97) u106 106),Z3651,Z151⟩,⟨Z613,Z2057,Z3886,Z613⟩,⟨Z992,(R (R Z2588 u113 113) u122 122),Z992,Z992⟩,⟨(R (R u27 Z1364 27) u59 59),(R u63 Z3273 63),(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩⟩,⟨⟨Z184,Z1868,Z3708,Z184⟩,⟨Z783,Z2267,(R (R Z3933 u51 51) u115 115),Z783⟩,⟨(R u85 Z1109 85),(R Z2696 u115 115),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1501,Z3351,Z1501,Z1501⟩⟩,⟨⟨Z476,(R u101 Z1936 101),Z3763,Z476⟩,⟨Z809,(R u126 Z2375 126),Z4022,Z809⟩,⟨Z1200,Z2842,Z1200,Z1200⟩,⟨(R u126 Z1546 126),Z3508,(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1632,Z3602,(R u65 Z70 65)⟩,⟨(R u43 (R u27 Z528 27) 43),Z2025,Z3840,(R u43 (R u27 Z528 27) 43)⟩,⟨Z920,(R Z2484 u128 128),Z4144,Z920⟩,⟨Z1309,(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),Z1309,Z1309⟩⟩,⟨⟨Z158,(R (R Z1788 u33 33) u51 51),Z3656,Z158⟩,⟨(R Z617 u92 92),(R u42 (R Z2140 u41 41) 42),Z3900,(R Z617 u92 92)⟩,⟨(R Z1039 u92 92),Z2659,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u27 Z1396 27),Z3318,(R u27 Z1396 27),(R u27 Z1396 27)⟩⟩,⟨⟨Z190,(R u37 Z1875 37),Z3716,Z190⟩,⟨Z789,(R u37 Z2278 37),Z3949,Z789⟩,⟨(R u21 Z1131 21),(R (R Z2777 u53 53) u62 62),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1514,Z3433,Z1514,Z1514⟩⟩,⟨⟨Z480,(R u37 Z1959 37),Z3782,Z480⟩,⟨Z814,(R u63 Z2385 63),Z4038,Z814⟩,⟨Z1216,Z2885,Z1216,Z1216⟩,⟨(R u63 (R u27 Z1560 27) 63),Z3521,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p788477 ok788477)
