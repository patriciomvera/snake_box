import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2517491 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 876579) (lf 155653) (lf 155653)) (lf 1368227) (lf 581699) (lf 13429788191944845393964)) (node (node (lf 84122371432583) (lf 819267) (lf 84122371432583) (lf 84122371432583)) (lf 10994736881380318609442) (lf 3984911095072614285324) (lf 3162371)) (node (lf 10537345173) (lf 12953460905) (lf 423386199232135190) (lf 3342663)) (node (lf 119859250946194) (lf 106115557187741) (lf 1008928926708973774) (lf 117657945423896))) (node (node (node (lf 1335443) (lf 123156577386536) (lf 1335443) (lf 1335443)) (lf 30239724216359) (lf 12027736546106338197510) (lf 9372022478413690945710)) (node (node (lf 42333143965709) (lf 126458199326806) (lf 42333143965709) (lf 42333143965709)) (lf 7315234853) (lf 5302181903) (lf 3277077)) (node (lf 47832446984211) (lf 32988905898004) (lf 4501428942933745877018) (lf 3178845)) (node (lf 52231030448159) (lf 69823216705567) (lf 1153045214430625952) (lf 10469531676))) (node (node (node (lf 13221601413) (lf 876596) (lf 13221601413) (lf 13221601413)) (lf 127005875298439) (lf 14027366537) (lf 811091)) (node (node (lf 26939175854089) (lf 983140) (lf 26939175854089) (lf 26939175854089)) (lf 3154436111) (lf 53331750395921) (lf 3326247)) (node (lf 963870385950048390) (lf 106115288604825) (lf 14832853149) (lf 3252619)) (node (lf 53328528793617) (lf 864796144299327662) (lf 495453140528414758) (lf 12885426206))) (node (node (node (lf 11208302727) (lf 139650191573046) (lf 11208302727) (lf 11208302727)) (lf 101716168335497) (lf 1679555) (lf 2089087)) (node (node (lf 10403111059) (lf 17046683772) (lf 10403111059) (lf 10403111059)) (lf 35737416605737) (lf 6107619411) (lf 3211583)) (node (lf 828750302635278484) (lf 68723839311931) (lf 69825364451415) (lf 9664495632)) (node (lf 106113677893777) (lf 106115691323553) (lf 66527500738601) (lf 12214255651)))) (node (node (node (node (lf 286727) (lf 983075) (lf 286727) (lf 286727)) (lf 29139809902597) (lf 1630403) (lf 69826438291535)) (node (node (lf 11342520455) (lf 876611) (lf 11342520455) (lf 11342520455)) (lf 1925293) (lf 14832738501) (lf 3252619)) (node (lf 1237015) (lf 3959857203) (lf 14899929238) (lf 3260747)) (node (lf 51131384602653) (lf 1564735) (lf 53332690051105) (lf 10201423896))) (node (node (node (lf 1409359877) (lf 15771959336) (lf 1409359877) (lf 1409359877)) (lf 56627600613383) (lf 15503909063) (lf 17248919785)) (node (node (lf 95118293082253) (lf 14362312790) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 14027448519) (lf 3277079)) (node (lf 84022336846697872777953286) (lf 34088551858198) (lf 122060556427418) (lf 3211615)) (node (lf 3468267126628559306774) (lf 69823216607263) (lf 59930430971941) (lf 10469802012))) (node (node (node (lf 7231862348606289805445) (lf 17046683700) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707295297670) (lf 1044949476048404616) (lf 8523849851)) (node (node (lf 6493974569610265067656) (lf 15772467302) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4058562945784431820814) (lf 14027448465) (lf 3260715)) (node (lf 18143619751945) (lf 105565532782744) (lf 14832738461) (lf 85771570872336)) (node (lf 53328528777241) (lf 35738356260913) (lf 128108608413863) (lf 15033171998))) (node (node (node (lf 11208417415) (lf 123158187999296) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123428) (lf 1794255) (lf 69826371108926)) (node (lf 29138736029715) (lf 11215908654132681343016) (lf 14832672917) (lf 3326271)) (node (lf 1269787) (lf 35738221977645) (lf 52232641437727) (lf 9664692240)) (node (lf 123705863905425) (lf 106115557171361) (lf 1908905) (lf 548899)))) (node (node (node (node (lf 9518817198302440767492) (lf 17046683683) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 13758931077) (lf 13503584176538449985582)) (node (node (lf 10268778629) (lf 983107) (lf 10268778629) (lf 10268778629)) (lf 1532067) (lf 8707854109071898083468) (lf 3350935)) (node (lf 17044108140551) (lf 3959840787) (lf 53332287348761) (lf 3211601)) (node (lf 6936696433977169445004) (lf 35738356211759) (lf 436900846807679008) (lf 139648178307096))) (node (node (node (lf 4630683653) (lf 12214255668) (lf 4630683653) (lf 4630683653)) (lf 88859811084653856798556166) (lf 127008023044231) (lf 1153052362330144944)) (node (node (lf 918828891648401540) (lf 15033262176) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906349229) (lf 16040714439) (lf 3326241)) (node (lf 118207768879251) (lf 855785096552431766) (lf 68725718605853) (lf 3244397)) (node (lf 18144022470681) (lf 96114251522628260181950494) (lf 468429893160960036) (lf 10469965852))) (node (node (node (lf 2617319431) (lf 117659958689846) (lf 2617319431) (lf 2617319431)) (lf 26940786663433) (lf 647245) (lf 8523833403)) (node (node (lf 7674638256168252850312) (lf 983147) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11745419407) (lf 1712333) (lf 3211569)) (node (lf 396330512580509704) (lf 4501284810151336230938) (lf 69825498701915) (lf 92368640737296)) (node (lf 35736342700049) (lf 35738289143840) (lf 1071984270166769830) (lf 1925150))) (node (node (node (lf 13745036271623) (lf 15772155968) (lf 13745036271623) (lf 13745036271623)) (lf 8560118009301034107016) (lf 1053962173398220994) (lf 140754602934462)) (node (lf 29138736029701) (lf 11879702697) (lf 1761367) (lf 3227973)) (node (lf 10404368998033204142098) (lf 68723839311917) (lf 105785658228184424664121374) (lf 10200834072)) (node (lf 1008894837687255184) (lf 7121298999747529801888) (lf 876643) (lf 14362001443)))) (node (node (node (node (lf 1597573) (lf 105564391079976) (lf 1597573) (lf 1597573)) (lf 774711505958748292) (lf 56630687948871) (lf 17114718415)) (node (node (lf 11342585993) (lf 17046683715) (lf 11342585993) (lf 11342585993)) (lf 3288703013) (lf 7449747535) (lf 3260685)) (node (lf 47830433718279) (lf 32988906012708) (lf 6376104027) (lf 3227987)) (node (lf 8117414157133615890572) (lf 69823350956079) (lf 1013431976714698912) (lf 92369446043676))) (node (node (node (lf 11074084997) (lf 14362001460) (lf 11074084997) (lf 11074084997)) (lf 100616656707719) (lf 13356277897) (lf 1153051262549885104)) (node (node (lf 9961593105863934074886) (lf 139653010145376) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228259887) (lf 16040714383) (lf 3309861)) (node (lf 118209782145171) (lf 104465886920854) (lf 12839366271999406604316) (lf 3244399)) (node (lf 18144022437905) (lf 140200686117047) (lf 57731273252903) (lf 1335326))) (node (node (node (lf 4764917767) (lf 12214689846) (lf 4764917767) (lf 4764917767)) (lf 468400752277372936) (lf 876623) (lf 68727664902204)) (node (node (lf 5570207763) (lf 17046683755) (lf 5570207763) (lf 5570207763)) (lf 1450033) (lf 1843409) (lf 3178813)) (node (lf 84122774184073) (lf 104466222637210) (lf 53332690001951) (lf 9664225296)) (node (lf 87046201075363972919820304) (lf 141300197744829) (lf 1908841) (lf 11274616867))) (node (node (node (lf 22541666164741) (lf 14362001475) (lf 22541666164741) (lf 22541666164741)) (lf 385059) (lf 7315529805) (lf 17249067201)) (node (lf 86321931657363) (lf 11879686313) (lf 423386749323591750) (lf 3162439)) (node (lf 120409073885339) (lf 68723570810909) (lf 140202833862871) (lf 100065759117336)) (node (lf 319523) (lf 9445602264933327044768) (lf 1941613) (lf 819235))))) (node (node (node (node (node (lf 286725) (lf 1925155) (lf 286725) (lf 286725)) (lf 1351717) (lf 680003) (lf 15906480301)) (node (node (lf 9731907719) (lf 1597540) (lf 9731907719) (lf 9731907719)) (lf 1433773) (lf 14027432133) (lf 3187075)) (node (lf 10268876933) (lf 11879653521) (lf 122609976533143) (lf 3162443)) (node (lf 1286173) (lf 106115557073053) (lf 1144037465621479630) (lf 123155503644696))) (node (node (node (lf 1597587) (lf 11275108392) (lf 1597587) (lf 1597587)) (lf 56628003282983) (lf 14430101703) (lf 16040960233)) (node (node (lf 9887797121271134789636) (lf 14362173526) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315365933) (lf 7449862223) (lf 3293461)) (node (lf 30238650327047) (lf 1499191) (lf 14967087323) (lf 3277149)) (node (lf 52231030431767) (lf 34638307647519) (lf 6913040483) (lf 13087506460))) (node (node (node (lf 11074183301) (lf 1925172) (lf 11074183301) (lf 11074183301)) (lf 6715398561535624495238) (lf 15637979273) (lf 811059)) (node (node (lf 44531361898505) (lf 1015908) (lf 44531361898505) (lf 44531361898505)) (lf 7449468967) (lf 1513254010252525584) (lf 3162411)) (node (lf 1253401) (lf 105565532897448) (lf 15101305037) (lf 3187075)) (node (lf 53330676293663) (lf 1144019871287689390) (lf 468430992672604198) (lf 548894))) (node (node (node (lf 13355786375) (lf 12885450816) (lf 13355786375) (lf 13355786375)) (lf 101716168319113) (lf 1794253) (lf 69827176546398)) (node (lf 84672462880915) (lf 26941055115281) (lf 5839151123) (lf 3244351)) (node (lf 828746454143238280) (lf 33539064504349) (lf 52232909938719) (lf 126453501706256)) (node (lf 123705863938193) (lf 141300197744817) (lf 1908967) (lf 12215148598)))) (node (node (node (node (lf 548871) (lf 1335416) (lf 548871) (lf 548871)) (lf 55528894308389) (lf 1613893) (lf 69826438291503)) (node (node (lf 84122371432581) (lf 1925187) (lf 84122371432581) (lf 84122371432581)) (lf 1433763) (lf 13758931085) (lf 3260675)) (node (lf 17044108140563) (lf 3557187603) (lf 14430027926) (lf 3293515)) (node (lf 51131384569877) (lf 35738356244535) (lf 436900847076180048) (lf 15771828248))) (node (node (node (lf 2483101701) (lf 11275272232) (lf 2483101701) (lf 2483101701)) (lf 56628540203047) (lf 14430036103) (lf 17248886961)) (node (node (lf 112710479126669) (lf 139652339056726) (lf 112710479126669) (lf 112710479126669)) (lf 12684992677) (lf 14966989007) (lf 3195163)) (node (lf 84023517438318590189256710) (lf 30239925518358) (lf 1810525) (lf 3318163)) (node (lf 3468267126628559306766) (lf 96111964126363120197550110) (lf 59930162274341) (lf 126454307012636))) (node (node (node (lf 1105927) (lf 105565330604086) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 127556637982856) (lf 8389615707)) (node (node (lf 7674566190327676371080) (lf 15436021862) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702695) (lf 15101206735) (lf 3309867)) (node (lf 144128933447761928) (lf 4228358203) (lf 1008927827197264028) (lf 9663922192)) (node (lf 35736342732817) (lf 35738221944865) (lf 131407143297191) (lf 819230))) (node (node (node (lf 13355901063) (lf 12885721152) (lf 13355901063) (lf 13355901063)) (lf 8560081976655523119240) (lf 1925327) (lf 140203773386943)) (node (lf 29139004465171) (lf 11215841098488869093392) (lf 1810581) (lf 3350935)) (node (lf 32437673631771) (lf 35738221977629) (lf 69825364418591) (lf 139647641436176)) (node (lf 123708011454617) (lf 106115557105825) (lf 1925227) (lf 1597475)))) (node (node (node (node (lf 1106053) (lf 17046986878) (lf 1106053) (lf 1106053)) (lf 88255274378863047984037892) (lf 1613957) (lf 17114718439)) (node (node (lf 11342520453) (lf 1597560) (lf 11342520453) (lf 11342520453)) (lf 1925307) (lf 1695823) (lf 3178761)) (node (lf 30238650343447) (lf 92484965266054652776169490) (lf 66526426882073) (lf 3244369)) (node (lf 8117288054694580748428) (lf 35738356211743) (lf 436899747296051232) (lf 10469228572))) (node (node (node (lf 4630814725) (lf 12885426228) (lf 4630814725) (lf 4630814725)) (lf 88859811120685952352403462) (lf 8486466157489704943750) (lf 1071986469257216176)) (node (node (lf 918828892453707908) (lf 15772418144) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218125) (lf 13893165199) (lf 3178789)) (node (lf 100615582834823) (lf 104465954168998) (lf 68725987057741) (lf 3309933)) (node (lf 18144022470673) (lf 106115691405495) (lf 486444291670442020) (lf 10469998620))) (node (node (node (lf 4764803079) (lf 123157516910646) (lf 4764803079) (lf 4764803079)) (lf 57727112241161) (lf 876621) (lf 68727732019293)) (node (node (lf 7674638256168252833928) (lf 1925240) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 14027432081) (lf 3260721)) (node (lf 396334361072549896) (lf 12819341499) (lf 53332690034719) (lf 9664102416)) (node (lf 53328528744465) (lf 35738289045536) (lf 127558852591782) (lf 983070))) (node (node (node (lf 22541129293831) (lf 12885884992) (lf 22541129293831) (lf 22541129293831)) (lf 385069) (lf 1679437) (lf 1153061708313116862)) (node (lf 29139004465157) (lf 12953460911) (lf 52232775720983) (lf 3260741)) (node (lf 10404369013426501156891) (lf 68723839311901) (lf 123710025195735) (lf 10939990040)) (node (lf 1008911880453062800) (lf 9445602264933595545776) (lf 1007723) (lf 14362632278)))) (node (node (node (node (lf 1204359) (lf 11274838056) (lf 1204359) (lf 1204359)) (lf 92370051022980) (lf 47834057990151) (lf 17114718383)) (node (node (lf 11342651529) (lf 17047249022) (lf 11342651529) (lf 11342651529)) (lf 4094042157) (lf 5436465167) (lf 3211535)) (node (lf 47832447000599) (lf 32988906012692) (lf 6241869907) (lf 3277139)) (node (lf 18144022454295) (lf 69823350956063) (lf 1153045214564941984) (lf 10469408796))) (node (node (node (lf 13221568645) (lf 15033172020) (lf 13221568645) (lf 13221568645)) (lf 127005875314855) (lf 15638077639) (lf 1007715)) (node (node (lf 113809185431687) (lf 15435874404) (lf 113809185431687) (lf 113809185431687)) (lf 3288719375) (lf 8781650092566125265038) (lf 3211559)) (node (lf 118209782145159) (lf 106115288719529) (lf 12839492372788972978204) (lf 3285391)) (node (lf 35736342749209) (lf 140200686117039) (lf 56631493189671) (lf 11274616862))) (node (node (node (lf 4765048839) (lf 15772074038) (lf 4765048839) (lf 4765048839)) (lf 468400752277356552) (lf 745539) (lf 68727664771132)) (node (node (lf 3025491222364862709779) (lf 17047576702) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 35737416622121) (lf 15101206673) (lf 3244349)) (node (lf 101715631349909) (lf 1548349) (lf 69825498701903) (lf 13087408144)) (node (lf 88521223381137) (lf 106115691389105) (lf 66527500755045) (lf 11275624488))) (node (node (node (lf 22541666230281) (lf 14362894422) (lf 22541666230281) (lf 22541666230281)) (lf 876591) (lf 6241755205) (lf 141304358772929)) (node (lf 10268876947) (lf 12953460909) (lf 423386749323591702) (lf 3211591)) (node (lf 102265051635858) (lf 68723570745373) (lf 140202833862863) (lf 105563317338136)) (node (lf 417827) (lf 9445602263833815416992) (lf 68726792429645) (lf 1335396))))) (node (node (node (node (node (lf 548869) (lf 1335403) (lf 548869) (lf 548869)) (lf 29140078370853) (lf 811075) (lf 130307833036972)) (node (node (lf 92919001325703) (lf 15435874371) (lf 92919001325703) (lf 92919001325703)) (lf 1417379) (lf 14832771277) (lf 3195139)) (node (lf 10537312389) (lf 12953460881) (lf 14899929286) (lf 3195211)) (node (lf 33537319477275) (lf 105565801365676) (lf 1144036915530088654) (lf 10201366552))) (node (node (node (lf 873787397950718084) (lf 126455112319016) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239321546759) (lf 15503843527) (lf 17248936145)) (node (node (lf 86321394720901) (lf 15772336214) (lf 86321394720901) (lf 86321394720901)) (lf 11879686309) (lf 7449731087) (lf 3162391)) (node (lf 47832447049751) (lf 34638307581975) (lf 14832853147) (lf 3293533)) (node (lf 2287540397372235497486) (lf 69823216672815) (lf 106993846205060452603936802) (lf 117658213859356))) (node (node (node (lf 13221666949) (lf 983092) (lf 13221666949) (lf 13221666949)) (lf 8486322024707362447522) (lf 127557309087940) (lf 679987)) (node (node (lf 2951695233922430500872) (lf 17046683748) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 4228243471) (lf 15101206735) (lf 3195179)) (node (lf 18143619768341) (lf 105565532897432) (lf 15101304989) (lf 3219847)) (node (lf 18143888220177) (lf 1144019321196298414) (lf 495453140528185382) (lf 1597470))) (node (node (node (lf 10134610055) (lf 13087801408) (lf 10134610055) (lf 10134610055)) (lf 101716705222793) (lf 1925325) (lf 69827176546366)) (node (lf 1220629) (lf 35737416605713) (lf 12470404365078690807826) (lf 3277119)) (node (lf 828750302635278472) (lf 68723570860085) (lf 69825364451359) (lf 15771762704)) (node (lf 123708011454621) (lf 141300197744801) (lf 15638257833) (lf 12885426211)))) (node (node (node (node (lf 286739) (lf 1015843) (lf 286739) (lf 286739)) (lf 55528088969221) (lf 1459208065340948484) (lf 61029808201775)) (node (node (lf 9731907717) (lf 1597547) (lf 9731907717) (lf 9731907717)) (lf 1532079) (lf 15906611405) (lf 3293443)) (node (lf 30238247673875) (lf 3959873587) (lf 122060220711062) (lf 3342667)) (node (lf 2213753419977885646860) (lf 35738356244511) (lf 436900847076180000) (lf 10201530392))) (node (node (node (lf 4630585349) (lf 11275305000) (lf 4630585349) (lf 4630585349)) (lf 56628540137479) (lf 15503777927) (lf 17248690353)) (node (node (lf 112711552868493) (lf 15033204832) (lf 112711552868493) (lf 112711552868493)) (lf 11611185293) (lf 16040730831) (lf 3244315)) (node (lf 84023517546408279781031942) (lf 34088551759894) (lf 68725987057755) (lf 3228003)) (node (lf 3468267126628559273998) (lf 96114251527134608856891438) (lf 486445941139456068) (lf 10469859356))) (node (node (node (lf 1006706695) (lf 12214362166) (lf 1006706695) (lf 1006706695)) (lf 26940786663461) (lf 127557309087880) (lf 8389615675)) (node (node (lf 7674638247921714299016) (lf 15436054630) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702671) (lf 123709085573265) (lf 3326251)) (node (lf 3246771085906328846344) (lf 8254890043) (lf 1826911) (lf 9663963152)) (node (lf 53328528777233) (lf 292768064666468384) (lf 130857454854342) (lf 15435874334))) (node (node (node (lf 13356032135) (lf 126456722931776) (lf 13356032135) (lf 13356032135)) (lf 8560118005452542083208) (lf 1794243) (lf 140754603065566)) (node (lf 15944596496389) (lf 11215908654132681342992) (lf 1613973) (lf 3178821)) (node (lf 50029859676187) (lf 68723839311925) (lf 69825364353055) (lf 85772107743256)) (node (lf 123708011454609) (lf 106115288670369) (lf 893035) (lf 1335363)))) (node (node (node (node (lf 1204357) (lf 11274715176) (lf 1204357) (lf 1204357)) (lf 95119098552453) (lf 13758931077) (lf 16040911055)) (node (node (lf 92919001391241) (lf 1015875) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064430754) (lf 5436465223) (lf 3211529)) (node (lf 47830836387863) (lf 29140480991253) (lf 66526963769369) (lf 3293521)) (node (lf 8117414157133615939732) (lf 69823350956087) (lf 123710025212065) (lf 10469269532))) (node (node (node (lf 9463472261) (lf 548916) (lf 9463472261) (lf 9463472261)) (lf 100617059377319) (lf 14027382981) (lf 1153052362329948336)) (node (node (lf 1171471) (lf 15033368672) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 16040845519) (lf 3195173)) (node (lf 118207768879239) (lf 104465954168982) (lf 68725987057693) (lf 3342701)) (node (lf 35736342749213) (lf 140200686117051) (lf 486445941139210276) (lf 139648446742556))) (node (node (node (lf 2617368583) (lf 12214632502) (lf 2617368583) (lf 2617368583)) (lf 468400752277372964) (lf 647235) (lf 68726792364093)) (node (node (lf 1204243) (lf 1015915) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 15101206733) (lf 3309873)) (node (lf 396334361072533512) (lf 12685107355) (lf 53332690001999) (lf 100065222246416)) (node (lf 53330676293657) (lf 35738154827808) (lf 1071984270166769830) (lf 1015838))) (node (node (node (lf 22541666164743) (lf 12885917760) (lf 22541666164743) (lf 22541666164743)) (lf 368675) (lf 5436448837) (lf 140203706269886)) (node (lf 10182728842672787832836) (lf 106114751766697) (lf 52232641470535) (lf 3293509)) (node (lf 10404369013426366930962) (lf 33538661785629) (lf 140202833862875) (lf 92369177608216)) (node (lf 1335331) (lf 9445602264933595545760) (lf 1941739) (lf 15033172003)))) (node (node (node (node (lf 1335431) (lf 13087604776) (lf 1335431) (lf 1335431)) (lf 94569074278532) (lf 56630687883271) (lf 140203773452495)) (node (node (lf 6198790635083801870468) (lf 123159664394326) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315267629) (lf 6375989319) (lf 3178773)) (node (lf 30238650327059) (lf 29140413874196) (lf 8255152219) (lf 3293523)) (node (lf 34636831121431) (lf 34638576148511) (lf 9445746397716005126304) (lf 100066027552796))) (node (node (node (lf 10000375941) (lf 819252) (lf 10000375941) (lf 10000375941)) (lf 127004935774343) (lf 14027382921) (lf 1007699)) (node (node (lf 95667176464518) (lf 876644) (lf 95667176464518) (lf 95667176464518)) (lf 7449485359) (lf 1712209) (lf 3227943)) (node (lf 819738705199775878) (lf 106115288719513) (lf 15101305051) (lf 3309935)) (node (lf 53328528793625) (lf 140200551866551) (lf 61029808136231) (lf 426014))) (node (node (node (lf 9597689991) (lf 12214796342) (lf 9597689991) (lf 9597689991)) (lf 92919941079177) (lf 12175328519692063703106) (lf 563017030879117372)) (node (node (lf 10134659219) (lf 1015928) (lf 10134659219) (lf 10134659219)) (lf 26941189333009) (lf 1712273) (lf 3277117)) (node (lf 6789122479188201341064) (lf 35738222026805) (lf 53332689936415) (lf 117657408552976)) (node (lf 106113677893785) (lf 106115691389089) (lf 57731273498665) (lf 426019))) (node (node (node (lf 9739988966106397196292) (lf 15033172035) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 483363) (lf 7315497029) (lf 17248821441)) (node (lf 10537312403) (lf 11879686289) (lf 396364601467912214) (lf 3227975)) (node (lf 119857237680274) (lf 95507501207548606221221916) (lf 140202699612375) (lf 10201096216)) (node (lf 811043) (lf 1597507) (lf 68726792429613) (lf 15435874339))))) (node (node (node (node (node (lf 155655) (lf 1925283) (lf 155655) (lf 155655)) (lf 55528357437477) (lf 1614019) (lf 1957999)) (node (node (lf 10268778631) (lf 15436636262) (lf 10268778631) (lf 10268778631)) (lf 1532077) (lf 15906513101) (lf 3227907)) (node (lf 702645114753925252) (lf 3691421747) (lf 122060220711062) (lf 3244363)) (node (lf 51129505521685) (lf 103916332482716) (lf 1843297) (lf 126454038577176))) (node (node (node (lf 1089541) (lf 11275165736) (lf 1089541) (lf 1089541)) (lf 56628540153895) (lf 13893165191) (lf 16040730801)) (node (node (lf 112709673787525) (lf 14362280022) (lf 112709673787525) (lf 112709673787525)) (lf 11879686285) (lf 4058707078566841466894) (lf 3211543)) (node (lf 47832446984199) (lf 34088551858214) (lf 14967070875) (lf 3342685)) (node (lf 3468132018089646800910) (lf 69823216672799) (lf 59930162520101) (lf 123155772080156))) (node (node (node (lf 13221798021) (lf 1015860) (lf 13221798021) (lf 13221798021)) (lf 8486285992611741450374) (lf 114362498449544) (lf 67076786634802)) (node (node (lf 2951695242168969052168) (lf 15435915366) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 7449600047) (lf 1712335) (lf 3244331)) (node (lf 13745439023113) (lf 101717040758936) (lf 123709890863261) (lf 83572547584016)) (node (lf 35736342732825) (lf 1581121) (lf 495452590436827174) (lf 14362001438))) (node (node (node (lf 11208351879) (lf 117660629778496) (lf 11208351879) (lf 11208351879)) (lf 6789194545579406164104) (lf 1695939) (lf 69827176415294)) (node (lf 15944596496403) (lf 35737416572945) (lf 1810629) (lf 3309887)) (node (lf 828750302635262088) (lf 68723570860061) (lf 69825364418639) (lf 9664659472)) (node (lf 106113677861009) (lf 106115557171377) (lf 15638257833) (lf 12886237248)))) (node (node (node (node (lf 548883) (lf 1335420) (lf 548883) (lf 548883)) (lf 55528894341157) (lf 1679557) (lf 13503516619794991923246)) (node (node (lf 92919001325701) (lf 1925315) (lf 92919001325701) (lf 92919001325701)) (lf 1925295) (lf 15906480269) (lf 3326211)) (node (lf 47830433718291) (lf 3691405331) (lf 66526963769431) (lf 3178833)) (node (lf 88521223348365) (lf 69823350956091) (lf 436900847076114464) (lf 10201563160))) (node (node (node (lf 2483200005) (lf 139649252048936) (lf 2483200005) (lf 2483200005)) (lf 88858040197222780681601030) (lf 127008023109831) (lf 1153052362330144976)) (node (node (lf 112711552966797) (lf 126458870415456) (lf 112711552966797) (lf 112711552966797)) (lf 15906218149) (lf 14966972615) (lf 3293467)) (node (lf 100615582834835) (lf 105015777091735) (lf 53332555816989) (lf 3178861)) (node (lf 1318945) (lf 96114251527134608856825886) (lf 486445941139456036) (lf 15771861020))) (node (node (node (lf 1543577607) (lf 13087719478) (lf 1543577607) (lf 1543577607)) (lf 22542605918217) (lf 127557309071496) (lf 8523833435)) (node (node (lf 7674638256168252850316) (lf 139653412798566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226791) (lf 15101206733) (lf 3178801)) (node (lf 396334361072549908) (lf 4228341811) (lf 53332690034775) (lf 10939924496)) (node (lf 53330676293661) (lf 35738289143856) (lf 130857454854310) (lf 876574))) (node (node (node (lf 1122313) (lf 12885778496) (lf 1122313) (lf 1122313)) (lf 8560118009301034123400) (lf 1925339) (lf 140754603065534)) (node (lf 29139004497941) (lf 106114751783081) (lf 14765555860) (lf 3195205)) (node (lf 10404224882845128286226) (lf 35738221912093) (lf 105784551419033653416149022) (lf 10200793112)) (node (lf 864779649611399312) (lf 141300197695649) (lf 909419) (lf 1597603)))) (node (node (node (node (lf 1335429) (lf 100066832859176) (lf 1335429) (lf 1335429)) (lf 94569275629730) (lf 1630279) (lf 16040911023)) (node (node (lf 10268844169) (lf 1597564) (lf 10268844169) (lf 10268844169)) (lf 1417261) (lf 6376005711) (lf 3244301)) (node (lf 30238247673863) (lf 33538661720085) (lf 1794139) (lf 3342673)) (node (lf 8117414155484147122316) (lf 35738356146207) (lf 1153045214564942032) (lf 10940022812))) (node (node (node (lf 10000343173) (lf 1597492) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 15637995717) (lf 1153052362061512880)) (node (node (lf 17043571204103) (lf 15033401440) (lf 17043571204103) (lf 17043571204103)) (lf 3288719399) (lf 14966972559) (lf 3227941)) (node (lf 118209782161559) (lf 101167352037526) (lf 68725718491165) (lf 3211631)) (node (lf 53328528793629) (lf 106115691372719) (lf 1892455) (lf 286750))) (node (node (node (lf 2617434119) (lf 126456051843126) (lf 2617434119) (lf 2617434119)) (lf 468396903785332744) (lf 745551) (lf 68727664902236)) (node (node (lf 1543675923) (lf 1925244) (lf 1543675923) (lf 1543675923)) (lf 16040452239) (lf 14027432081) (lf 3309875)) (node (lf 88520954929301) (lf 12819325083) (lf 69825498701911) (lf 105562780467216)) (node (lf 53330676293649) (lf 106115691421873) (lf 130857387475110) (lf 17046683678))) (node (node (node (lf 13745036271621) (lf 139650862661696) (lf 13745036271621) (lf 13745036271621)) (lf 483373) (lf 6241787981) (lf 17249067233)) (node (lf 10182836931262867980292) (lf 97318390276241) (lf 52232641372183) (lf 3342661)) (node (lf 120407060603027) (lf 68723570810925) (lf 123710025162959) (lf 10200973336)) (node (lf 303139) (lf 9445602264933595480224) (lf 1958123) (lf 15033720928)))) (node (node (node (node (lf 1597575) (lf 117659019165736) (lf 1597575) (lf 1597575)) (lf 1368103) (lf 12027664488512300269574) (lf 140203773452463)) (node (node (lf 1155085) (lf 14362116182) (lf 1155085) (lf 1155085)) (lf 4094009381) (lf 7449731143) (lf 3227925)) (node (lf 47830836371475) (lf 270245118056103956) (lf 6376087635) (lf 3342675)) (node (lf 52229017165847) (lf 69823216705591) (lf 1153045214564843680) (lf 105563585773596))) (node (node (node (lf 11074117765) (lf 15435874356) (lf 11074117765) (lf 11074117765)) (lf 127005875364007) (lf 15637995657) (lf 1007667)) (node (node (lf 113261375774854) (lf 1925220) (lf 113261375774854) (lf 113261375774854)) (lf 4228243495) (lf 53331750412305) (lf 3309863)) (node (lf 963853893275631750) (lf 101717107875993) (lf 123709890977949) (lf 3342703)) (node (lf 35736342749201) (lf 140200551833775) (lf 495453140528414790) (lf 12214255646))) (node (node (node (lf 10134560903) (lf 12214829110) (lf 10134560903) (lf 10134560903)) (lf 97318121824393) (lf 1695949) (lf 68726725247036)) (node (node (lf 10403094675) (lf 17046683768) (lf 10403094675) (lf 10403094675)) (lf 35737416622097) (lf 15101206673) (lf 3162431)) (node (lf 720660063086346376) (lf 35738222026781) (lf 69825498701855) (lf 123154966773776)) (node (lf 123705863938201) (lf 141300197744825) (lf 66527500754985) (lf 1335348))) (node (node (node (lf 9740061023700435124228) (lf 15033983072) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 876603) (lf 7315628109) (lf 141304291655872)) (node (lf 86321931657349) (lf 106114751733905) (lf 423386749323493398) (lf 3293511)) (node (lf 119859250954395) (lf 95509714830349899919622172) (lf 140202699579599) (lf 13087473688)) (node (lf 1351843) (lf 565315) (lf 13429720636300764741676) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6d4471c39307a1 0x2144287885291cb 0x10642aa84f891cf 0x23ae324866691d3) (w 0xab40c848ed874e 0xeec14a48ef8556 0x18f433343b5876a 0x23ce33d85a091e3)) (q (w 0x13fa245c48b0161 0x141247ac5590a22 0x190c19548f78afe 0x157c47648f98b86) (w 0x23f6299858c91f7 0xa041d28221064d 0x1a2435986c70426 0x4434086870d06))) (q (q (w 0x199c31f832891ff 0x240e32284fa9203 0x494482c3070651 0x2426324865a920f) (w 0x141a485c12509f9 0xc6a486c5770846 0x19141b5890f81de 0x23d608a88f49223)) (q (w 0x1c12489c5a30b7d 0xd0441549158e8a 0x7ac3e4491790e6 0x246e26c85969233) (w 0x164248ec67b0b35 0xcfc425491f8a1e 0xd0440b49219032 0x1dea490c921067a)))) (q (q (q (w 0x24843bc87750676 0x248e214850a9243 0x198a492c9170f19 0x24a627c89278c7a) (w 0x22b2495c3950ccd 0x1d14355492d8bb6 0x24be0ee87928d57 0x24ce0b289318f82)) (q (w 0xc9a094c6a70251 0x13ba160c2c50582 0xc041fd42c5881e 0x24d626c85a08d4f) (w 0x1c2a49bc3070639 0xa0422e86cb0e56 0x128425289289273 0x24a62158024894b))) (q (q (w 0x1b3249dc3890669 0x20ca366c2810d22 0x8e4198493d83ba 0x250632185b0927f) (w 0x20c24a1c1010f35 0x11324a2c815067e 0x92241c44b0906 0x2162449c80b1126)) (q (w 0x142a4a3c827067e 0x3f427749498856 0x17524a5c40f0a92 0x8d4198494d8476) (w 0x25461de8294929f 0x254e41d81eb1065 0x21a2494c4091251 0x1f224aac1df03ba))))) (q (q (q (q (w 0x804136495783be 0x193c333495983fe 0x1b2e365828092b7 0x25761a982cf0789) (w 0x257e2f3823d04dd 0xcda4b0c4b10c41 0x122423849638476 0x167c2d084af0a46)) (q (w 0x25960bb85288913 0x13ea4b3c30107f1 0x1f14012496991e2 0x4d409887c58f72) (w 0xcdc3f1496b8f8e 0x4bc012496d8402 0x143c27f496f8266 0x17a4180826e92e3))) (q (q (w 0x226c4b7886092e7 0x25d61bc865a92df 0xc1c18d49778a6a 0x25ee105832092f3) (w 0x57a4bec5490589 0xe54193497f812e 0x260e1c983ce9303 0x1b0a4c2c0ff02cd)) (q (w 0x3d4140869d0e86 0x103c268844e930f 0x262e18383269313 0xc624c6c54909dd) (w 0x18fc32d498f86f2 0x264e0e1876e9323 0x183c22e89150e6d 0x265e1cd83d2932b)))) (q (q (q (w 0x4436387410d0d 0x266e1b9865a9333 0x16ba4cec3070631 0x155c27c499f8c76) (w 0x268e10585b09343 0x952347c6910d1d 0xe544c546918416 0x269e1d983f4934b)) (q (w 0x26a631b82a90c5d 0xf524d5c62f0c0a 0x46c27f49ad86da 0x3940cb49af8aae) (w 0x26ce08481529363 0x1a1e34486870021 0x1a2616782cb07e5 0x18c431b84870c09))) (q (q (w 0x26de03d8152936b 0x195a4dcc6cd0e7d 0xbfc1f849bb88fa 0x26664cc8280937b) (w 0xc9a363c6c70501 0x18ec2d649bf8c86 0x1c1e383845c9383 0x199a4e1c1130659)) (q (w 0x1a0400849c58c7e 0xe9c4e146818d06 0x271e0e4858c8d07 0x19ba4e4c11b09f9) (w 0x42427f49cb8772 0x273e03d875c939b 0x53a4e8c11702a5 0xe4c19649d381ca)))))) (q (q (q (q (q (w 0x275e08a87be93ab 0xcaa4ecc3070655 0x5524edc4fd0c8a 0x2a406749dd81e2) (w 0x277e4c8831a819f 0x20624f0c64912ed 0xc6a4f1c84b0476 0x22c06549e58c7e)) (q (w 0x27a61c9898a93cf 0x199a4f5c1b70b19 0x245439449ed8736 0x2944f3491588ba) (w 0x27be1aa838493cf 0xf524f8c09b02cd 0xde43cf49f385ce 0x27de31e84f893eb))) (q (q (w 0x13ba4fcc8fb0f79 0x71c1ea49fb8816 0x15ac4f649fd86e6 0xc7432185ae93ff) (w 0x18dc24386309403 0x280e16880be890f 0x2816010801d027d 0x5b60b5816d1271)) (q (w 0xf0a503c4d9088d 0x4fa1e1c283050e 0x1412504c0150026 0x7941c34a0b8aee) (w 0x15cc2824a0d87f2 0x284609c850a941f 0x19c2509c1391125 0xa5250ac3b90af2)))) (q (q (q (w 0x1bba1c0c3810706 0x4543e046ef8e8a 0x1ac0368336942f 0x286e15681989433) (w 0x2876304860b1271 0x91a50fc6410b85 0x1840b24a21859e 0xcd450c8a209447)) (q (w 0x288609b850b066e 0xe02512c56b11d9 0x289e1fc83fb076e 0xbcc14a8381134d) (w 0x16824d3ca2705f6 0x17f432e4a29899e 0x28b6265859e9457 0x25b2515c37b1455))) (q (q (w 0x2886510896d826e 0x28be26585770b3d 0x14fe2b9853f0b35 0x8041658133048d) (w 0x2612518c333066a 0x172419b4a338122 0xdc0b045c98a16 0x14ac2774a3582ca)) (q (w 0xedc17d8294946f 0x28e61fa83fb0766 0x13f251dc23f0665 0x105c2e14a1f943e) (w 0x28fe1dc8332947b 0x113250ac67b1429 0x1a3c0084a41813a 0x25461df89508d1f))))) (q (q (q (q (w 0x1702521c2d30665 0x15e42844a458b46 0x540098140948f 0x292e26f80d29493) (w 0x1132526c5a30b85 0x25b2527c4d90bc6 0xa341c3496d8646 0x19243324a518506)) (q (w 0x29562168a4e94a7 0x19c252bc64913fd 0x296631f83290712 0x296e3ea812510bd) (w 0x86252ec56b11d5 0x122a52fc03f055a 0x19c501448b8082 0x280e0ff8a5e80cf))) (q (q (w 0x1882122c2010489 0x102421946218bee 0x90e10082428867 0x91a124c2010491) (w 0x17d430242478402 0x8660ff82188c0b 0x87210dc1ff0435 0x7fc10b421d83fe)) (q (w 0x25862fb8960842f 0x17fa300c5ed0c01 0x7e411745ff8bda 0x8ce0fc8232845f) (w 0xc4a118c1f90461 0x100c272431383f6 0x107e200841e89cb 0x1842210c4010841)))) (q (q (q (w 0xffc20646118bde 0x183e2f7860e881b 0x84a2d2c5f10b49 0x2244af421383ee) (w 0x25be409896e92bf 0x27524f3c1db13cd 0x101c2444a5f824a 0x12962b384a48913)) (q (w 0x2872530c53513d5 0xc8c5104a1d8bde 0x23fe0fb88fe9443 0x42346c68d0021) (w 0x1a2c00846858d0a 0x1a2e36182808023 0xa02361c6c50501 0x1b5c18942818d92))) (q (q (w 0x1b16381845c8627 0x1172364c70508b9 0x1c2c22e46d78e12 0x1176386845c8e07) (w 0x1392382c71d09c9 0x1c6c27247098e32 0x139638f84e48e17 0x1b7a2d2c72d0b49)) (q (w 0x1d0c35246df8e86 0x1be63a186f88d4b 0x1b12345c7430d15 0x1d1435a46c58e86) (w 0x1a163a286848d6b 0x1b22361c7450d85 0x1d0434f46c98e8a 0x1ade3a086b68d3f))))))) (q (q (q (q (q (q (w 0x1bc235ec7410d79 0x1d0437e46f18e82 0x1c263a087088dfb 0x1bca2d2c7410b49) (w 0x1cec34c46f38e76 0x1b4e39d86d28d33 0xa02008c73b0021 0x1cec36b42818e76)) (q (w 0x1a8e39586a28daf 0x1bd2357c72b0d5d 0x1cac37f46f58e56 0x1c3639587148dff) (w 0x1a3238ac72b0e49 0x1cac381468d8e56 0x1c1639587048e07 0x1b02374c6eb0dd1))) (q (q (w 0x1bac35846c18dd6 0x1bae44780248d63 0x92233c4670049 0x1fac0124407880e) (w 0x1c6e44680248e33 0x921fec3fd0049 0x118401244098812 0x11b6236802488c3)) (q (w 0x9238ec81d0049 0x2194012471f9106 0x1cae44b80248e4b 0x92396c89b0049) (w 0x213c012473b90f6 0x1d0e44380248e83 0x923a2c77f0049 0x20dc012477f90fe)))) (q (q (q (w 0x1d6e3ad80248fd7 0x11c2012c7a30049 0x1fbc23840238046 0x6600c84708f47) (w 0x1e8a00fc01f08e1 0x201c3754471900e 0x1c660fa87188dd7 0xff238dc8050e35)) (q (w 0x7f42d243fd8fda 0x1c763ed871c8b4b 0x1c9238fc7fb0e3d 0x203c39547258fce) (w 0x1cb6409872c8e57 0x1d0239dc7f30e75 0x1ffc3a147418fc6 0x1d163b987448e87))) (q (q (w 0x1faa3bfc7f70efd 0x1d3c3ad47a38fbe 0x963cb80248e9f 0x1c923adc20b1401) (w 0x241a3f5c133025e 0x82c2da47ef8726 0x82c4a08318900f 0x20de0438a54903b)) (q (w 0x213e1b5836d0f65 0x219618583091331 0x21ee190831b0412 0x6400f80231125) (w 0x4bc203487f91a6 0x4bc44948838266 0x49419448878266 0x8ec2e9488d8726))))) (q (q (q (q (w 0x15d42bd801e911f 0x226e152821c912f 0x8f42f3895f04da 0x28061d389069283) (w 0xf42531c9510669 0xdac1ea4a658736 0x13642f4844c94cf 0x29ae1b58a6494d3)) (q (w 0x17b414e847d1271 0x18c2536c5af0b62 0x1c0a537c5e50c26 0x112a2b4c5690ac6) (w 0x4bc09988830812 0xdb41b9879a94e3 0x29d6265859694e7 0x4bc38e4a778af6))) (q (q (w 0xdcc4724a798266 0x4cc09787a294f7 0x29fe1b588e494fb 0xfe2540c23b0b9d) (w 0x1bb42064a838776 0x195a542c6c5041a 0x2662543c5af0c76 0x1a1a544c2230452)) (q (w 0x15444ad4a8b821a 0x2a36076815492b7 0x1632547c2271489 0x44c4804a918aa6) (w 0x7dc12a4a93874e 0x10a42eb4a9583f2 0x2a661878328952f 0xee43eb4a9b821a)))) (q (q (q (w 0x19141944a9d8f7e 0x2a8600886a0953f 0x168c551c2270b85 0xe9c2af8668954b) (w 0x2aa62138446954f 0x1a3247bc42311ed 0x18fc19340e781ce 0x2ab608485089557)) (q (w 0x1cb2557c2250655 0x2ac646d8019003e 0x296052808d01a5 0x199a559c4c901a5) (w 0x16bc3fc4ab58742 0x2a2a55bc1f703fa 0x10a43d54a8b822e 0x2aee09d872c9573))) (q (q (w 0x235255ec1130651 0x2afe2f685f30cb2 0x1b9236cc6d906f9 0x2b061a583af0502) (w 0x1032561c5f30cad 0xc343234ac580f2 0x2b26326865a958f 0x4ec5094acb86ce)) (q (w 0x2b3626e80a49427 0x2b3e15c82bd0cc9 0x2b4615c82bd0cd1 0x17b4362872f0c01) (w 0xadc5558ace95a7 0x1a2c3674aab8572 0xc42da4ad585da 0x130c362870e95af)))))) (q (q (q (q (q (w 0x2b6e214850495b3 0x1bda56ec29d0c01 0xffc018840d0d1e 0x2b862f885ae95bf) (w 0x2b8e09d81390e55 0x2b9615c82b70659 0x2b0a573c2b9064d 0x7dc12b4ac38bda)) (q (w 0xa6c32f4ae983f2 0x2bb61b08ac895d7 0x17ec23a89c10cad 0x169e2d3864688eb) (w 0x170a4e0caa101ed 0xadc5224aa180b2 0x168c2d74aef857a 0x127425185be95e3))) (q (q (w 0x2bd637b840c95e7 0x174a550c0571541 0x18da57bc5e30852 0x168c2d64af98c26) (w 0x2bf60ba81aa95f7 0xbb256bc20d15ad 0xee41f94aff8da2 0x11ec23f85b49603)) (q (w 0x2b7436687349607 0x17bc3314add8bda 0x19443334b058be6 0x19e44704b07871e) (w 0x13743194b0990ea 0x10a42e64b0b8bc6 0x2c3e30985e3161b 0x1122588c5a31541)))) (q (q (q (w 0x1264331444989ba 0x2b82589c55b0b22 0xa6c32c4ae18bda 0xe3c1e84b158bfa) (w 0x194e32985a6962f 0x101a58cc0d71381 0xe341e84b1b808e 0xaec57e4b1d86c2)) (q (w 0x17f44cf8b148577 0x274603a89d095fb 0x2baa58ac02f04ad 0x1e412d4aeb853a) (w 0x157c4754b1f841a 0x2c8e30985d49643 0xfda592c54d11d5 0x90419c4b278cf2))) (q (q (w 0x2c6e0ff8b1a9653 0x1d52595c6790ce1 0x156c3334b2d860a 0x2cc61cb83d2965f) (w 0x2cce2f685f10b59 0xce259ac1130655 0x8c2044b37843e 0x1c0c39985fe9673)) (q (w 0x2cf639f860e9677 0x173a59fc3b50cdd 0x2d0e2f18b418c26 0x1b2a58bc361162d) (w 0xf4a5a2c2db05c2 0x8fc2e74b478732 0x7c39d423f8c2e 0x2d2645280230032))))) (q (q (q (q (w 0xec25a5c1bd0f8d 0x17ec32b43b18dca 0x2d3650985088dcb 0x10ac5a7c13b0a15) (w 0x1344207844696a3 0x142c2be805f10fe 0x2d4e21588f70a0a 0x24e2495c6491255)) (q (w 0x1a6c05c4b55960e 0x19e41da86708173 0x19e417d8b3e8d37 0x2d5e2d185b0967f) (w 0x1774547849f0b85 0x121a5acc2270b46 0x184c59f85e30c26 0xe241f94b5b8cf2))) (q (q (w 0x2d7e214844c96bb 0x26cc2854b618bc6 0x1f542af88e09367 0x266e29a899a96c7) (w 0x1c1a5b2c6550b19 0x17525b3c55b0aa2 0x2da630a85d5884a 0x2ac646d80231561)) (q (w 0x2a925b5c6070cd1 0x13042c94aa58bba 0x2dbe29a858c96db 0x2dc617d82f30529) (w 0x2dce2fb866d11b5 0x2ce25bac30507f5 0x113a59cc4230856 0xb4c1214b778822)))) (q (q (q (w 0x160a5bcc5d30b9a 0x11125bdc523098e 0x9525bec44d0076 0x17c2234b7f844e) (w 0x2e0e3038a449703 0x26aa5c2c6490cc5 0x186c3374b878c32 0x2e2e08987c69713)) (q (w 0x1842598c2df1661 0xf4a4dcc22b1372 0xe4c1944b8d95de 0x2bcc2c84b8f8226) (w 0x2e4602d841e95e7 0x2e4e1c8822b064d 0x2a2c5cac22d0655 0x2e5e36586c70d1a))) (q (q (w 0x2e6624c84950b7d 0xb641374af395e6 0x2e7617283d49737 0x14125cfc2350665) (w 0x178c2e64ba18afa 0x44c4ea4ba38c26 0x2e9631e865a93ab 0x6025d3c36d0cb1)) (q (w 0x19405f4ba981c2 0x10ca5d5c4b700cb 0x153427c4bad895e 0x2ec609b8160975f) (w 0x20b25d9c613167d 0x14225dac7990a6a 0x157c5304bb7826e 0xb4c2e582469773)))))))) (q (q (q (q (q (q (q (w 0x22c0b345cb80da 0x2ef609b850a9777 0x2efe0b0805f02cd 0x162a5e0c4130431) (w 0x15642c84bc38ab2 0xb545214bc58386 0x290e5e084ee85ab 0x129a5e0c069048d)) (q (w 0xb2c12344a5894a 0x18e25e3c331094f 0x153c2c64bc989b2 0x2bac1ea4bcb8a5a) (w 0xfbc2cc4bcd86e2 0x2f3e2bb84c50b2e 0xc9a5e8c4d90b3d 0x27225e9c1f903f6))) (q (q (w 0x22525eac4030802 0x19ec5ebc8990c92 0x26125edc59b17b3 0x3bc0a74bdd811e) (w 0x53a5f0c1c917bf 0x37c1fe4be383aa 0x2f9630d867281bf 0x226206fc10301bd)) (q (w 0x100c32386790c92 0x2f9e41a8307080a 0x184c44285db0b7d 0x192444c866d0c0e) (w 0x101420184010c8e 0x20d41838be99102 0x2f9e293889517ce 0x166a4f5c55913d5)))) (q (q (q (w 0x22425f5c5250a4e 0x2f525f3c84d17ce 0xde44bc4bd58a26 0x41420984ee97db) (w 0x2fc608987c297df 0x2fce324889914b2 0x22645fac6490c8d 0x101420185970cee)) (q (w 0x2fe626c8bf7860e 0x225442685250a4e 0x30405c4bfb906a 0x54c0d283710d86) (w 0xf4c1e88b1d15ca 0x2c44487e908aa 0x2e608981bb0726 0x242e20184011215))) (q (q (w 0x145405cc0b90f85 0x104c1fe4bfd82d2 0x149c277850901c2 0x1f0a5ffc0df0a4a) (w 0x21e4485c50f1216 0x2ff43be8bff1803 0x218c44a8bfb10fa 0x2f9e426889117ce)) (q (w 0x16c25fdc4250b99 0x184c3364bfd8bc2 0x100c20089a097ff 0x2bac15b89869807) (w 0xc6c32681cf0b12 0x262c32383d1079e 0x1fa4201830706da 0x101400780051112))))) (q (q (q (q (w 0x2bae485884c930f 0x100c1a6c34d158d 0x263400c4c05880a 0x222c1fe817d0826) (w 0x301e1b688e4931b 0x152441a87a1112a 0x2634011840f09de 0x37c44588f70f86)) (q (w 0x30261838646931b 0x20d4605c4050806 0x263444c8649181b 0x2bac43c889510c6) (w 0x26365f3884d10fa 0x2fdc1fe85770045 0x222c26c8413081e 0x37c2778835112a))) (q (q (w 0x100c200850095d7 0x20d45fc8894981f 0x1f0c0928c0f0a9a 0xd0a575caeb10f2) (w 0x2fe60af81610136 0x21345f38aeb1319 0x18642bd867295d7 0x5fc0118357181f)) (q (w 0x641fe435782fa 0x304e2658c118046 0x19dc2a1854506ad 0xdcc48443579116) (w 0x14ac2a288950f42 0x263457583571132 0x14221abc86317ce 0x2bae2c6898d8a9a)))) (q (q (q (w 0x21e460ac5590b19 0x6bc0f5887d15d6 0x2d5a575c52b02c2 0x177c4408c178416) (w 0xffc2858429110a 0x143c43c809b1036 0x5840b181eb10fa 0x20d407087c315d6)) (q (w 0x3066048816695d7 0xff460c81dd02f9 0x2f9c1ab80df15d6 0xffc1058bfc95d7) (w 0x2ff64408be7880a 0x2bac1a0881b106a 0x26c0b14aeb86ae 0x206c60ec3411837))) (q (q (w 0x22041fe8be701c2 0x37c27788350826 0x2f6e2bc8bda81bf 0x37e57580df06ad) (w 0x2df21abc4d51825 0x9a2575c42909b2 0x29344424c138bd2 0x3086214844a983f)) (q (w 0x221449180e10279 0x1632611c0df0bb6 0x21f428a8c25837a 0x2fcc3e1854d0af2) (w 0x192432988990cf2 0x16c45ea8879112a 0x191c44083ff0b5a 0x21e46118403080a)))))) (q (q (q (q (q (w 0xc1c06f877d17aa 0x308e4408835109a 0x1d6418081e101a1 0x30c03784bd1036) (w 0x54c2c88227016a 0x44c0de8b35034e 0x19e45f9854d0f86 0xc6a613c6491132)) (q (w 0x243a614c0ef06f2 0x2e3c3e1490f860e 0x30ae41a8307171f 0x37c3be8c2310c6) (w 0xffc4d140df909a 0x108c28549a3880a 0x100c20084fc9847 0x30be1b583d0985b))) (q (q (w 0x30a2618c3071579 0x30c0a94c33860e 0x30de0e1858c986b 0x16fa61cc2e707a5) (w 0x222c1ab4c3b8c0e 0x21e4092850086af 0x100c20085790f86 0x24ac44c4c3d8a9a)) (q (w 0x31062a68c3d187f 0x1f0c621c3a71861 0x37e06f8890988b 0x311e282806b0a11) (w 0x31261c981c307a5 0x142a625c8fb0f85 0x89c4d24c4d80d2 0x31461818636989f)))) (q (q (q (w 0x2242629c36b0635 0x1df2485c84d1216 0x1f0a62ac84d1856 0x218c33c8899074e) (w 0x15340de81a898af 0x315462b8c470f86 0x242c43c80df02d2 0x1df45f8877d109a)) (q (w 0x149c0be41a9909a 0x57c1f7816297e3 0x315609a894887df 0x37c48588790352) (w 0x300462a80de8353 0x162a485c84d1122 0x184c4424c57897a 0x5f41c48c270cde))) (q (q (w 0x192444c87c31862 0xc1c5f48c0b0a4e 0x14540b48835112a 0x2252613c77d0036) (w 0x309c43185150172 0x6a4485877d01be 0x2e642681691122 0x100c2008baf0b35)) (q (w 0x242e0e383d08353 0x4d42158c410a0d 0x1f0c3f78834975f 0x30ac3be8baf10f2) (w 0x37c05c887d112a 0x2fb43d04baf909a 0x309e0728101106a 0x23cc2cd84cf112d))))) (q (q (q (q (w 0x2fac0be854511e7 0x1f0c51288990cf6 0x309c0af813510f2 0x21c0f5801b1116) (w 0x23ce33d88f297d7 0x1494615c67d1235 0x218c00d817d17e2 0x37c05c887d175e)) (q (w 0x2264622883497e3 0x794445854511e6 0x218c5f88beb0efa 0x2e443e8895175e) (w 0xf4205cc0df109a 0x23ce1c980df8376 0x19dc4318c3f1129 0x16642d0854d0cfa))) (q (q (w 0xd5e00f8356975f 0x7ac4318a7b0f85 0x2fae00f8c1094f7 0xd5e265888b06ad) (w 0x222c5f54bf1890a 0x13542a38bae97d7 0x30fe1ca83ce9823 0x7943be8b8f10c5)) (q (w 0x13e443c4c4183be 0x1004294854d0ae6 0x2ebc1ab80b90806 0xc1c6208c110a8a) (w 0x206a1abc84d106a 0x12b43394baf8bd2 0x2f6c43c4c118956 0x3bc3be81eb0352)))) (q (q (q (w 0xc1c44a83790636 0x23943e141a997ae 0x6a45ebc86306d6 0x2f645eb41a99816) (w 0x302c1ab87a10352 0x167a0d4c84d106a 0x1df453d8bf10cee 0xc6c44c80ef0af6)) (q (w 0x22545f583790c92 0x302c0d4853d0a86 0x213418383570f42 0x100c5fa41a9906a) (w 0x4241944357880a 0x15dc3398a470712 0x1f0c472886294f7 0x21e4289877d03d6))) (q (q (w 0x186453d857b0b3e 0xde41ab88990cee 0x150c44a8beb0f42 0x29ee183853d0a8a) (w 0x29ee53d853d17e1 0x77c0f58bd70f41 0xd5c44a4bd7906a 0x144c43c88f71132)) (q (w 0xc1c2cc8bd70efa 0x2f5e41a8a7b0996 0x1f0c44c8a0110f1 0x20d45eb857b0aee) (w 0x2f660f58a2897af 0x1f0c5008c3d1131 0x22525edc84d106a 0x15e43e1889911da))))))) (q (q (q (q (q (q (w 0x21342a68bdb10f2 0x2fac26a8bf697b7 0x29ec5eb8bdb0a52 0x2e442688350352) (w 0xe5419441a9912a 0x22425ebc30714f7 0x3ec1fe41a98352 0x2fc61b6831897b7)) (q (w 0x34a5edc10317b5 0x131c31b40ab8156 0x20d448787a097eb 0x22641dd8b8897ef) (w 0x30f41c08bf6987b 0x218c44587ed06b6 0x15345f94bf7909a 0x14d40e4865b0b1a))) (q (q (w 0x22440d4887d0a2a 0xed41ac4bf3909a 0x3940cb80af052a 0x44c5f5814f0a92) (w 0x1f0c2be857f037a 0x213405c888b0fda 0x22440d4887d0a2a 0x29646064c3d9132)) (q (w 0x1e8461e87c30226 0x21e444c886317e6 0x2134448889517aa 0x1a7c36d4bf397ee) (w 0x296460580f706fa 0x1f0c0de8113029e 0x1e8461e869b052e 0x3c002888b0fda)))) (q (q (q (w 0x2f5443c889910c6 0x14545f98c0517ee 0x213444881a910fa 0x2fcc1bc8834800b) (w 0x65a002c895000a 0x1e8431a80e5091e 0x14ac29a84bd029e 0x16342c8811317d6)) (q (w 0x1f0c2be857f035e 0x186c34d83f70a9a 0x1414182f30776 0x222c3f6889917ee) (w 0x2f5443c88630172 0x22540d4887d0a2a 0x2254625884d1122 0x1642681a910fa))) (q (q (w 0x1433c8c4b1131 0x21f44268863112a 0x20d41838b8f0352 0x73c1e84005909a) (w 0x4d409883fc801f 0x1df4613884c81ef 0xff21bec895000a 0x3dc28580e30856)) (q (w 0x2e6002877d0172 0x29342df820f1371 0xd5c32385b10c9a 0x100c22a84010bb6) (w 0x10141ff88890fd2 0xd5e42683071122 0xd5c44285e31841 0x139c41a80b90122))))) (q (q (q (q (w 0x143c43c837d1102 0x1df444881a910fa 0x315a1bec895000a 0x1b6e56d8b610a9a) (w 0x19e41c4898710c5 0x21f42a68be90cea 0x184c18380050352 0x192444c8357110a)) (q (w 0x261e42688911816 0x1e8433c85491355 0x1f0c61b81b710c6 0x261c2c6858b097a) (w 0x221440d85e50c26 0x21f4445835717ce 0x192444c852b0352 0x2134448837d1816))) (q (q (w 0xff21abc881112a 0xd5c41a437d810e 0x261e21685cc86af 0xd5c27784130171) (w 0x3dc4a483fc8173 0x1df405c810301f6 0x6a443e8c01000a 0xce2002c84d1122)) (q (w 0x40c0b140b98712 0x6a626c844e81ef 0x100427c85590f85 0xdf21abc50f0806) (w 0x5921bec0fb0206 0x26e6099884d810e 0x40c52cc5430589 0x2fa61618610971f)))) (q (q (q (w 0x307a5f5c21f0b85 0x22425f9c21f0476 0x2f9c40d4bf786ae 0xcfc41a88911803) (w 0x26c5104c05800a 0x2d444918bdb02c6 0x22046028005026e 0xcc25fbcbf710f2)) (q (w 0x8ec40d4c0d8772 0x142ed85e1110a 0x308604d844e983f 0x2204448809b1801) (w 0x59c0998bda9803 0x6a2613c00502ca 0x30de5fb887d1802 0x1e8453382e7175d))) (q (q (w 0x7a40ef88630eb2 0x300461381af03d6 0x2ebe61b8bf710fa 0x206c1b685e11039) (w 0xcf419f886317ef 0x224400283ff175e 0x2ebe41a88951102 0x300601d804502c5)) (q (w 0x206a613c0631779 0xffc11c8c1f103a 0x1e841b58337000a 0x26e40f581df10c6) (w 0x1420988831102 0x299a60fcbaf0fda 0x218c3d08c3785ce 0x7ac0ef87591036)))))) (q (q (q (q (q (w 0x58404b809b035e 0x220c60f8bdb02c6 0x143f688350826 0x2ff440d4759975e) (w 0x143ac8835067e 0x2f6c60281628eb3 0x142c5a888810872 0x21f42878879026e)) (q (w 0x1d665d780050eb2 0x2242602c4630b05 0x156427c47598eb2 0x224260fc4030802) (w 0xcfc431883517ee 0x2fde00283ff067a 0x2fca61ecbe71121 0xf3a5f9c0050802))) (q (q (w 0xcc4134838905b2 0xffc2d8820317e6 0x22125f9c005080a 0x17a45f985db12c6) (w 0x1461e881b1122 0x2fce431883517ee 0x5840b2808517b5 0x29843e14bdb83d6)) (q (w 0x306c3ac81010f42 0xd5c43c85090a9a 0x2fdc4488bdb10fa 0x16344c6887894c3) (w 0x14d40d7875906ae 0x7ac43e81dd0f42 0xdf40b2435797e6 0x2fdc448835702c2)))) (q (q (q (w 0x206c5f3883486af 0xdb441a437d94c2 0x218c1be88908eb3 0xd5e44083570eb2) (w 0x22521bec1b514d5 0x104c441435786ae 0x2ebc00287ed06ae 0x1d662bc866c86af)) (q (w 0x38a4c6c6bd0465 0x24c1364a6182ee 0xdb41e84baf8bce 0x236046844697b7) (w 0x19dc22f84cb170d 0x2fce481832a970f 0xcac1c580d71331 0x10ca5fbc3271726))) (q (q (w 0x111422784b100c6 0x11fc28c845c987b 0xe7c1d289389883 0x170c161822e988b) (w 0x70c3a54c4b8b7e 0x7544c94c5783ae 0x7c01187449327 0xca262cc78b0032)) (q (w 0x163262dc11b1206 0x6c45ef4c5d8a1e 0x2196432831a98bf 0x84a630c3770cb5) (w 0x1a3435b8127155e 0x197a631c6cb0d8e 0x31961bb83190542 0x49c195805b09f9))))) (q (q (q (q (w 0x31a624a842098cf 0x2fc2635c11b0655 0x1f82636c1f703f6 0x31be09b87b711f6) (w 0x25a2636cc6d0fb9 0x31c62b585130736 0x107a5cfc3b7173d 0x170c30486c509c2)) (q (w 0x178c37c87fd0b82 0x16c42fd840d0dda 0x7e432387f9156e 0x7dc004800303f6) (w 0x176440087e903fa 0x6d41e84c738c92 0x74c2c84c7586e6 0x31c608a8c7098ef))) (q (q (w 0x53a63cc54d09f5 0x7a40684c7b8a26 0x249c27d4c7d89be 0x31fe26d844e924f) (w 0x105c2148a4d0ff9 0x552640c44d03f2 0x1ec12b4c8380f6 0x321e6138164990b)) (q (w 0x6400f80230e31 0x7ec0fc8c6a9913 0x24061d389009917 0x1c2a646c1130abe) (w 0x177c3fe4c8f8dae 0x324e0f583f89923 0x325632485570cc5 0x26d264bcbd30fc1)))) (q (q (q (w 0x55264cc6790c26 0xde43ca4c9b838a 0x7ec0728101063e 0x103218fc7dd03ee) (w 0xc2d885af0bf6 0x202264ec1fd03ee 0xd044f84c9f8bc2 0x327464f87d91943)) (q (w 0xc7407a86a10de6 0xde43f2879503ba 0x3400181fb06da 0xc7c0a187dd03ee) (w 0x7dc0fd87f90632 0xee44b3431f8fba 0xfcc16c8a948d43 0xee42f486790fb2))) (q (q (w 0x1f942ec8c731022 0x1f7418c835b18da 0x1fe2379c1fb03ee 0x1632377c6ef193a) (w 0x1504644496783a6 0x13bc64fc8030a92 0x102c37686c50926 0x2adc2d885fb193a)) (q (w 0x138440087e90ff2 0x1e5407281fd0c8e 0x7dc0fd831d01de 0x1fa618f87710fba) (w 0x8ec4b98439111d 0x176c2f087fd0fb2 0x2da2400c4ef0ff2 0x17843fe87d90476))))))))) (q (q (q (q (q (q (q (q (w 0x200464f87f90bb6 0x39463687e50fd2 0x7ec18e80ef0f2a 0x202437987dd03ee) (w 0x1fe2379c31f0ee2 0x1bbc57f47e98bc2 0x1ec54a827904ea 0x7e440487e904ae)) (q (w 0x1bcc19d87d903ee 0xc7c3b88c6d0fca 0x9d463587e084eb 0x7ec0fc831f0ee2) (w 0x16cc64f89fa84eb 0x29bc31b85f9098e 0x1fe42ed87fd0c26 0x16ce2ec81fd03ee))) (q (q (w 0x16ca377c1bd1829 0x192440883010cf2 0x7ec18c83790f2a 0x31b43f287dd03ee) (w 0x1bce30c8bf48b67 0x7ec2d980e50639 0x16ce40487dd03ee 0x20063ec87e91011)) (q (w 0x78459345b38b66 0x95c16c807b0e9a 0xee419d87d9152a 0x7dc0fc8c8b0fc2) (w 0xcac09283ae95ff 0x1a743f086df17a6 0x2bfc3b880f5067a 0xc641ad83790f2a)))) (q (q (q (w 0xc0fd81f9063a 0x9f413c81f7001a 0x16cc32488110fba 0xe13a8c6d0fca) (w 0x774006c10902c1 0x2a543ec42798fca 0xee41f882d913e2 0x77413c832b0fc2)) (q (w 0x192440881f90ee2 0xc740728c6d0fca 0xc641bc879506b6 0x16cc3ee81fb03ee) (w 0x1534595427984ea 0x1eda13ec3b909f6 0x322c3f0827d022a 0x204431e82790a26))) (q (q (w 0x202463687e50c92 0x854138427584ea 0xe001827484f3 0x1e5213ac32b0fc1) (w 0x7743fa87b71772 0x3944fd427d83d6 0x1b7e04d815e8b67 0x2c4c24a863d1341)) (q (w 0xe001880c93f7 0x59a57fc1d507a9 0x3222593c341011e 0x4c44914bf59006) (w 0x42409b827498d7 0xc3f881fb03f2 0x18e4256862084eb 0x39460d44ad8c62))))) (q (q (q (q (w 0x1f940ee83f69913 0xe241ad82d90792 0x7a426f859e9917 0x31b6636880c993f) (w 0x328e0f285451269 0xde43ca8c6d0fca 0x20340fd81f70632 0xcec64b4ca58fba)) (q (w 0xc041fb83fb0712 0x1fe264bcc6d0fca 0x137400187f11902 0x1bc03d874d18e6) (w 0x31ce40487e915d2 0x1f84475833b16b9 0xc043db86830abe 0x1f940fc8c730fb2))) (q (q (w 0x7dc18c835b18da 0x20343ee8ca50fea 0xcf44d3468383f6 0x31b43f2880303ea) (w 0x177c49187fc96bb 0x1f845e98c8b152a 0x31bc64b87d916ba 0x1fd4341877104fa)) (q (w 0xd6c1bc8795194a 0x1fc40fb81fb0632 0x20343ee88090006 0x2a5213ecc6d0fca) (w 0xb645d987d91922 0xe241ad83f7192e 0x7d40fd8bd30632 0x1f7440481f71006)))) (q (q (q (w 0x9f44088c6d0fca 0xee409b833483eb 0x7d43f08683867a 0x9f44088c6d0fca) (w 0x1e520fac0030fe2 0x7d40ee8803931e 0x20343ee81f703f6 0x1fe20facc6d0fca)) (q (w 0x184c3fe85c10bb6 0x7f40fc866f0c0e 0x2a56404827d1022 0xee43db8b350fc1) (w 0x200a3dbc1fb03f2 0x1edc54a480383ca 0x9f440881f50ee2 0x1dc20facc6d0fca))) (q (q (w 0x7d44068515063e 0x14f45fa41f59012 0x1fc451789350a86 0x200c0fa87f50006) (w 0x7dc0fd81f50fea 0x31b43f2880d0fba 0x9f663687e483eb 0x127c20f86f90dd9)) (q (w 0x176c5228a4d193a 0x2024001800903f2 0x25cc04987188013 0x1ff4491823b0272) (w 0xcec5a887f90012 0xc7e40680030fe2 0x248c3fc80090ff9 0x42440680030fe2)))))) (q (q (q (q (q (w 0x1f840fd81f90656 0x200413ec27d063e 0x78c26d80a4863f 0x4e43a687950e32) (w 0x1f8403d80ef0276 0x42413a832b0ee2 0xc7457480030fe2 0x7e412a82d903f6)) (q (w 0x7dc13e87d90fba 0x170c21487fc8e33 0x7f40fc850b082e 0xc7c38c80030fe2) (w 0x1e540ed874c83fb 0x57c3f2836b05ce 0x7e412a827507de 0x394574806f0632))) (q (q (w 0x9f43ec81f5063a 0x7d60fb87dd03f6 0x2432a86db0ff9 0x14543fc8ab7101a) (w 0xc6403781f50ee2 0x1fc40fb81fb15d2 0x202413e87d90006 0x1fa40fe87f50fba)) (q (w 0xe404827d0fb2 0x1692004c3570ef9 0x19dc53b41f5880a 0x7e62ed8a4c83ef) (w 0x2c420fdc5db1489 0x2f5400441fd8bb6 0x9f62f68c4084eb 0x2cc218fc5db15e1)))) (q (q (q (w 0x11ac5c34357837e 0x1696009894087df 0x2a3a36dc4770dc9 0x17745ab46e58bba) (w 0x1d3614c8afc8e33 0x2d6a2d2c0890b49 0x11dc23a477188ca 0x177c2f088ba88eb)) (q (w 0x20ac04488928efb 0x1ede06e850a8f2b 0x39a3ecc20b126d 0x305a073c00301da) (w 0x2a844cc40ed8bb6 0xc6415c834b01ae 0x262c1958255063a 0x1f760018227060e))) (q (q (w 0x1f7412a829b0631 0xc723eec227060e 0x1418387dd0052 0x11f420647dd8646) (w 0x95a3f2c02d0fc3 0x89c2ee87e98fba 0x17bc3f8c20b0b46 0x1bc420647f58dca)) (q (w 0x1f723fec7070ff3 0x177412b86e50bde 0x18423eec5a3044e 0x84418e48018e72) (w 0x8a403a82569007 0x2036113832a9013 0x2fca408c70d0e65 0x136c2d04941844e))))) (q (q (q (q (w 0x138c08784fc9333 0xae44df85c0949b 0x46c0a849bf857a 0x54c06b8ade951f) (w 0x13ea54ac00302aa 0x19f46514ab7821e 0x21411c826c95d3 0x4d4098872c95fb)) (q (w 0x2d6e2f0882e9663 0x15c636487290ae1 0xcaa394c89911b2 0x2fca5aec121061e) (w 0x7ac0b34b878236 0x157c2ac88aa97a7 0x1f1c2ab87d697ab 0x24243eb4bd597aa))) (q (q (w 0x15ac1d3896897eb 0x143c27d4969824a 0x1d2c0e687929883 0x6dc0e0874898db) (w 0x147c3854c6d98da 0x2e760e88b9c8e17 0xca419380570255 0x283e2148a0e98df)) (q (w 0x198a046c4130119 0x249a639c64f0ac2 0x13ea640c1150ad6 0x10822b1c1150ac6) (w 0x159c49c4c8b8e02 0x54a648c0030ac2 0x327608a8c978376 0x11de2c884770b19)))) (q (q (q (w 0x28720b6c00302d9 0xc43d4a1d8006 0x2a260018a8890f7 0x1a02536c00314d9) (w 0xc00846818006 0x1a1600186848023 0x1a1a347c0030d1d 0xc34646878006)) (q (w 0x1b2e00186ca8d1b 0x1b1a366c0030d99 0xc34546c78006 0x1b0e00186c28d17) (w 0x2d52140c0030501 0xc49c4b558006 0x2d160018b449273 0x2b7a56ac00315a9))) (q (q (w 0xc4e04adf8006 0x2c660018b189383 0x2b0256ec00315b9 0xc5454ac18006) (w 0x2e5e0018b969517 0x31125fbc00317ed 0xc4324c458006 0xe0018c6290cb)) (q (w 0x37a631c5230b01 0xb9426140df8736 0x328e36489390e22 0x329607c80ff1125) (w 0x8c2653c4130895 0x215a654c68d0d7e 0x1c8a655c8550bb6 0x70c1e846d78dae))))))) (q (q (q (q (q (q (w 0x160a657c39b195b 0x1a343654cb18a46 0x32d634387389967 0x32de44f820b103d) (w 0x18ca65cc09b04e1 0x1a4a65dc2af054a 0x32fe03f8cbd8d02 0x3306109868d0d71)) (q (w 0x1a1c36586ad0575 0x2540b242bb8d1a 0x1af41174cc383b6 0x7c3bf422f8d8e) (w 0x331645980230032 0x2d12663c68f08b9 0x33261e883d50716 0xfda665c1cf16dd))) (q (q (w 0x190c2e04ccd83c2 0x241c3b74ccf8656 0x33461c483b90ef2 0x334e11583a51315) (w 0xc7266ac1390a11 0xe41344cd78416 0x7143c94cd984de 0x7ac2d04cdb8372)) (q (w 0xacc158819899bb 0x1b14390853899bf 0xc6c0178cc08e43 0xaa41fb4cc18632) (w 0xc6c4244ce18562 0x338e32d863f0c92 0x1c1a094c6850251 0x19d2672c5550a9e)))) (q (q (q (w 0x2dcc00c4ce792a2 0x104c08184ee99d3 0x33b601b844699d7 0xca2677c41309de) (w 0x13ea678c3070236 0x33d62b58cf3822a 0x178467bc3011051 0x17dc26c862e99f3)) (q (w 0x2f544754cfb8bea 0x13c41c483b911b6 0x33fe2ab88ea99fb 0x33f442d89070fa1) (w 0xc143b24cfd8712 0xca408489229a03 0x160c56d4d03860e 0x3416237846b0772))) (q (q (w 0x2d246828d0310b5 0x11ac662838919fa 0x340e46b846f08ca 0xf8c68185e319f5) (w 0x33e667c88be99f7 0x1f42681c68b0dd9 0x17dc4c34d0594ba 0x341e10f8326930f)) (q (w 0x108267dccfb1085 0xcda684c7070dfa 0x89c1934d0b826e 0x26e442d4d0d860e) (w 0xf6c67b83891a1a 0x210c67d88c907c2 0x4bc07d81609a1f 0x59406e81669a23))))) (q (q (q (q (w 0x3444686885a9a27 0x343c37583011052 0x23241f083db0712 0x1baa687c84319f6) (w 0x3062688c12f0266 0xf6c1f08d0f0206 0x270e11389c29833 0x33da680c07b1a01)) (q (w 0xee43e8885b1386 0x11bc60c8c590712 0x33ec464846508d6 0x157c5e888b29833) (w 0x236c475854d0fa2 0xf8c1f083891832 0x89c12c43e391ae 0x33de0dc81529833))) (q (q (w 0x344c0b281350dd5 0x343e07d86ea99f7 0x19e42fb83e30cdd 0x59c0818cfa9a2b) (w 0x2edc476885a99f7 0x1f442c188d70abe 0x236c2c3846f08d6 0x3a456f4d179a2a)) (q (w 0x82c680825a9a33 0xb6468b8c591086 0x11bc5a488290bba 0x345e45f846508d6) (w 0x210a68dcd011051 0x347e12d8d1d8416 0x1f644214d218bba 0x59c09b80e510b6)))) (q (q (q (w 0x346c3c581eb02ca 0x348445f882900de 0x20a416c8d171166 0x1194235846f1692) (w 0x346c68f4d17917e 0x22fc41485dd05b2 0x210c11386909a37 0x346c3c5833d10b6)) (q (w 0x22fc2ee82d91a2e 0x2f0419a4d179052 0x340462c4bc18666 0xc742718ade9a03) (w 0x1f442b5890309f6 0x87c11483310212 0x3b418f847d04aa 0x236c2ee83e305b2))) (q (q (w 0x22fc1058d171a2a 0x2f4a68ac8431052 0x347e0488d1b8206 0x26e412383311a22) (w 0x144c459878b03d6 0xf8c1478d150a1e 0xf8e4698d170b6e 0x82c1f18b7f10b5)) (q (w 0x22fc2ee82d91086 0xcf468043e39052 0x95412d822710b6 0x11ac23282d90416) (w 0xf8c41485dd08de 0x59a1f1c843117e 0xc041f14b7f8206 0x340610f833287c7)))))) (q (q (q (q (q (w 0x195a645c68f1915 0x178c4644d158c92 0x105c4e64d1787c6 0x19144e449cd8672) (w 0x17dc2e74d218656 0x22fa1f1c3e31192 0x87c12a8d238416 0xc0441482d907c6)) (q (w 0x191a1f1c8d319f2 0x7d43234cf989c6 0xf8e68b83e283eb 0x13ea68bcd110669) (w 0xf8c4214d258242 0x349e034824287c7 0x2ec2511c0691445 0x295c3e84bb1867a))) (q (q (w 0x34ae46b88db1a53 0x34b609880fb02c5 0x1662697c39b0fa1 0x4dc0b24d318a8a) (w 0x34d60e187d09a67 0x2a0269bc5590fa1 0x27141934a818bee 0x46c54f89c89a73)) (q (w 0x34ee1b688d6953f 0x21c416c8d3d879e 0x40c6874d3f87c6 0x35061c987d09a1f) (w 0x350e1f18d3b10e1 0x35162fb85790ce9 0x22cc6a28d2f11b5 0xf3c1ea83891a6a)))) (q (q (q (w 0xf8c43882d91a86 0xf8c69788709a87 0x236c33b866e9a8f 0x34f42fb83891a8e) (w 0xf8e1f1887105b2 0x236c69ec5810ce9 0xf8c69f83891a8e 0x11bc23585f71a86)) (q (w 0x34fe44687d087c7 0x350e14f82a30b5d 0x22fa1f1c3e31085 0x6ec3e84d478bb6) (w 0x1d662fb87589a93 0x2a226a5c1d107a5 0x1f426a6c3090616 0x27b65db854d13da))) (q (q (w 0x287a03eccbd00f9 0x210a50fc41d024e 0xe243374cbd86da 0x89c69c4d4f8bee) (w 0x354e09b83389aa3 0x9161238b510489 0x15e46a28bb70781 0x31326a2c293051e)) (q (w 0x1b3439f4c4d80da 0x355e32486589aab 0xc626acc52d1439 0x28341f94d5b8416) (w 0x28361f182930512 0x5826aec5570b15 0x102c51b4d5f8202 0x358e2f186309ac3))))) (q (q (q (q (w 0xf8c2fa85f70cf2 0x359e2fb89ca9acb 0x17d42fb85e90c61 0x95a6b4c67907c6) (w 0x22fc3b2807b1a3a 0x18c431a85d909ba 0x89c2fa85f707c6 0x359c42d8d691052)) (q (w 0x34766b288c90cf2 0x359607880e9172d 0x15342ab85071149 0x74c0a985910212) (w 0x1374414876500f6 0x12f431885e90876 0xf8c2fa85f70c6a 0x22cc21dc8d30a2a))) (q (q (w 0x359e4388d1d11b6 0x359a6b4ca8b0d8d 0x17d42fb863509b2 0x162a6b3c78b07c6) (w 0x17ac5b387070a5a 0x4340a74d6b9116 0x16442af87d09adb 0x145426e876503a6)) (q (w 0xf8c31984bd11a6 0x347446d85f50bee 0x35be438867d1166 0x331a6b8c68f09c9) (w 0xc2418c4d7381d2 0x156c30486629aeb 0xc74078840c8ab7 0x35e65678ad49aef)))) (q (q (q (w 0x1e44ee8b1f03a6 0x35dc184830b0d0e 0x236c44585eb0de2 0x234c28a88711a3a) (w 0x14b44b34d778416 0x35ac5b387070986 0x17ec2fe8d770e26 0x82c076831f1012)) (q (w 0x14542ad888b0bd6 0x347446d88d30c92 0x20a4464884310e2 0x17642f485e3117e) (w 0x19f445988d71ade 0x259e3c588711ace 0x1cba58cc0311631 0xe245ed4d1d8d16))) (q (q (w 0x15342fb86751086 0x234c28a81d50b22 0x1364459867f1acf 0x17dc2f48633097a) (w 0x35ae1e383e30bea 0x54c0fe8a9501d9 0x234c421851503aa 0x32f432d4d6f917e)) (q (w 0x1ec56c864b0a5a 0x168c23a8af31ade 0x17ac2ef8d67117e 0x234c28a81d51116) (w 0x12f469b8590997b 0x178c5878633114a 0x145433f8cbd1192 0x17d42fb858703aa)))))))) (q (q (q (q (q (q (q (w 0x20a446983c707c6 0x34bc1e84cbd9ad6 0x7e2697c84306da 0x34ba114c229083a) (w 0x19dc46d878b1a92 0x259c3c58cbd1166 0x359c21d88da997b 0x18d425e84d91166)) (q (w 0x32f41f185f50bee 0x18d221dc78b12ce 0x10ec46b478b89b2 0x259e16186cc8877) (w 0x1a1a26dc4db0b31 0x1a3a65ec6c7044a 0x1962697c10f0232 0x2dca69bc64d06ca))) (q (q (w 0x2dce237846b0b02 0x34826a4c1d517b5 0x348608d805300a2 0x8c46b3c6c30d75) (w 0xe641c786ca9ad7 0x34a669488709adf 0x34126bbca250fa1 0x17f449c4d058712)) (q (w 0x153447687d09af7 0x1bac07d843a9afb 0x34a669488d69aff 0x10ec69489ed1149) (w 0x27b646b88710c92 0x128c28c81870e41 0x24ac4bc866507a2 0x11fc4f6885b072a)))) (q (q (q (w 0x19241b686591212 0x222c2f5887111ae 0x288c6bf488b9086 0x10ec1988a3502c2) (w 0x341433e8a0c9257 0x27b621d833d11ae 0x28d40b08c271afd 0x27b4452813702ca)) (q (w 0x27b621d81eb067a 0x27b442d8d7711ad 0xca41d387d0941b 0xc1c2848d058212) (w 0x28344528d7d1086 0x222c46b89ed10b6 0x178c2e7488b9166 0x2836020819893db))) (q (q (w 0x19dc694c4df0c69 0x17d42fb82e70eca 0x19dc6a74d7787c6 0xdb46bb83cf1a9f) (w 0x1d940df83d09aef 0x34444958cc30712 0xcfc1b681df17ba 0x353c1e84bdd8876)) (q (w 0x20a45ee87af036a 0x1f4446b836d1aee 0x34fa5eec84310e2 0x21c45ee885b060e) (w 0x210c44588db1166 0x17d42fb878a97bb 0x22cc5ee867b07c6 0x35123c5c88b11b6))))) (q (q (q (q (w 0x229421d87590cf6 0x22cc44588db0f16 0x1e2e31d85c08eb3 0x24aa445c4991271) (w 0x24242958ceb1a22 0xf8c1f8835b11ae 0x235a459c43b067a 0x7742c687af0a6a)) (q (w 0x236c21d88b3035e 0x280442d85570eb2 0x234c3ac850f0fa2 0x34ac438884311b6) (w 0x22cc67e88d69167 0x34ac43888430eb2 0x1b1c34f80f49167 0x17dc1c48d3c9257))) (q (q (w 0x161c278846b08de 0xf425eec7591166 0x210c3e881c31a76 0x19e45ee88710eb2) (w 0x1d64278858716e6 0x2c2a459c8b30cc2 0x2c2e1f185f50bee 0x156409289031119)) (q (w 0x2db62998b6c96e7 0x1a1a5eec54f08b9 0xe2c3634cc3824e 0x287e1168a1e99fb) (w 0x344615f82c70b81 0xcd419c833f0489 0x4dc14783891246 0x34ae45988a50876)))) (q (q (q (w 0x1d943d7810112fd 0xf4417381af039e 0x4dc3ac8829079e 0x21c445988a50876) (w 0x40c375497f9a56 0x26c0b18d2d16a2 0x10ec09b897f067e 0xc624bfc8b3114a)) (q (w 0x34f61e7898b049a 0x31be63780110d51 0x216c6a08d3507a1 0x25fe3ac887112fe) (w 0x142c6268429048d 0xa3c09b833d0662 0x25fc45988a50876 0x232428185d69a6b))) (q (q (w 0xcac46d82270cea 0x17dc0848d271a0a 0x341642d8829051e 0x210c1838d230631) (w 0x20a41c48d3510b6 0x39460e843a9a47 0x87c0478266983b 0x4d4098832b0dd6)) (q (w 0x307421d83e30212 0xc1c4bc83190406 0x22cc4528d2b10b6 0x25fc21d8d230682) (w 0x2a5c46442679086 0x262c686821f152f 0x307645988a50bee 0xee446d88eb11ad)))))) (q (q (q (q (q (w 0x25fc60e885b1a6a 0x3076421882904ce 0x10ec1a081031a2d 0xee42c185089a2f) (w 0x161c237846b1a2e 0x10ec1a08c1b0eb2 0x216c64489789a2f 0x210c45988a51a2e)) (q (w 0x25fc21d8c1d0682 0x4dc482885a92ff 0x229421d897f0212 0x99e42182671166) (w 0x17dc10f8227152d 0x2a5e25f893892ff 0x99c4388d3b1085 0x322625e8446983b))) (q (q (w 0x2edc19883b90b05 0x161c237846b067a 0x1fa268bc43b0eb2 0x22fc3f4c20b0b46) (w 0x343e687843a9a47 0x345c42d897f1a45 0xa3c49188c9048a 0x20a44218c1d0bd6)) (q (w 0x3412122c8b3114a 0x216c08483290712 0x216c183843b026e 0x229421d8245026e) (w 0x343a122c8431166 0x10ec1a08c1b1292 0x216e0ee8d5e8bd7 0x91445985eb1149)))) (q (q (q (w 0xde446b45eb983a 0x23c67d81dd0f5e 0x17ac09a81310dd6 0x307442182450682) (w 0x22cc452843b04ce 0x99e0eb8c38848b 0x9142a685f70ce9 0x22cc28488a48bd7)) (q (w 0x236a3d7c2450a9a 0x1f441e0855f0bd6 0x9143ac8293051e 0x13bc0c8854a851f) (w 0x343c67d803b006a 0x17ac1ec83df07ca 0x1bac2af88db19d2 0x4c45d487d1051e))) (q (q (w 0x15343d78137026a 0xa4c45988a5048a 0x10ec237846b08ca 0x261a01ac7590b0e) (w 0x22fa122c0350bb2 0xa3e01a88d30bc2 0x14ac21a8d0f09dd 0x75c2c985cd048a)) (q (w 0x18cc58584bd0eca 0x23241f185f50bee 0x143c01a85d91a8e 0x91645288d30eb2) (w 0x343c00a814102c5 0x26c4af8271043a 0x232454083e30512 0xd42ec88d31a8e))))) (q (q (q (q (w 0x20a412288710682 0x2324586843b051e 0x234c01a85d91a8e 0x4640a840358bee) (w 0x16c12c424580ea 0x53a144c42100a6 0x13f2147c1bb022a 0xa4e697868f083a)) (q (w 0x2e121e0c51d0c8d 0x159c27c83d9893e 0xf8e63484f887bf 0x10ee27e849d0511) (w 0x95a232c5fd0cb1 0x1b841d7446b80b6 0x1476326865888df 0xcb22f5c1e50f91))) (q (q (w 0xdac19045f58b7a 0xa0436e45f78416 0x1b7614d837f86fe 0xc82189c68d0625) (w 0x1192375c369041e 0x1364222475986e2 0x11123d7c5e30ecb 0x2dac2e847d18bc6)) (q (w 0x14761b0851c9053 0x1b1a421c33d1819 0xee419a4871931a 0x9042e948a5867a) (w 0xedc10082949167 0xd419a83370766 0x23260148b14917f 0xbc12d48d3864a)))) (q (q (q (w 0x17c432348d78052 0x178c59148db8be6 0x25fe59988bc92bf 0x23524c3c2dd0d8d) (w 0xc824c6c5ed1a2a 0x2ad2540c20506d2 0x193c22e4ab58ca2 0x2c3614e825a9617)) (q (w 0x82c183820511fd 0x19441a5866691ff 0x2dae14d8254962b 0x582606c1df1269) (w 0x21840f58c1d867a 0x31a63c888771172 0x95a4c3c2e3130d 0x1b1c4c382b700fa))) (q (q (w 0x35d2674c0090d0e 0xe5c3634cfb86ca 0x33a412a4d05871a 0x195a674c0091512) (w 0xc245a24d0f8c7e 0x11ae029846a9a2f 0x13f402b804f04ad 0x804199446b88d6)) (q (w 0x349e03782589a47 0x34ae10283750641 0x19ba69ac12101b5 0x28742e24d3b8c26) (w 0x34fe1dc86708b8b 0x96a6a0c33d147d 0x4cc3954d458542 0x2a660908a989a8f))))))) (q (q (q (q (q (q (w 0xa521dac0350769 0xd42444295806a 0x26d601a89b48913 0x26aa1c0c0350701) (w 0xd451349ab806a 0x254601a8950944f 0x298a51cc0351471 0xd400c4a63806a)) (q (w 0x7e01a801e8033 0x225a011c0350045 0xd459f4897806a 0x1a6e01a869a967f) (w 0x2eca5b8c03516e1 0xd44d34bb3806a 0x2ce601a8b38934f 0x339a64cc0351931))) (q (q (w 0x35c0944035806a 0x193456341298012 0x246648c876e958f 0x339e0ee81eb0f4d) (w 0x1b2a6a7c0190f45 0x35043a04d5f8722 0x1b6634586d89a83 0x1d0a6bac0230e55)) (q (w 0x35de00c8023003e 0x35f604d85e90351 0x353a6bfc5eb0f25 0xed26c0c023003e) (w 0x360e1fa83fb05ea 0x5c00e82011a81 0x8c38e4d418042 0x2a846254d858032)))) (q (q (q (w 0x36261b6865e9b0f 0x26aa6c5c63f0631 0x7c6ba4d8d8c26 0xda43654d758032) (w 0xdcc3cc4d8f86ba 0x364e6c5865a9b23 0x1e4a534c09b14d1 0x76c3a54d9592ae)) (q (w 0x17a45e44d978f26 0x366e048871c9b33 0x28161008a05066d 0x24fa6cec07102a5) (w 0x3fc3bf493f8266 0xbe414a4d9f81f2 0x36862f4826b05e2 0x53a6d1c11518bd))) (q (q (w 0x1e7a6d2c1150362 0x244a6d3c1eb03be 0x7c0124da98c0e 0x18da6d5c0190046) (w 0x217a6d6c4d90bd2 0x83c18c4d479a8e 0x2a7419a4daf86d2 0x285e08a8109142e)) (q (w 0xa526c2c01f1b09 0xafc1184db18766 0x36d65ae8a991b67 0x36b26dbc23b0665) (w 0x36e618085e9187a 0xc626d8c3b71b61 0x19f44d34dbb8542 0x36fe56783ce9b7b))))) (q (q (q (q (w 0xe0236fc1df0dbd 0x1a9e3538a2705de 0x37062678411088d 0x1b6616382a30db1) (w 0x29726e1c41902d9 0x253a6e2c3330712 0x185c2e74dc79b62 0x15d42a3887e9b93)) (q (w 0x46c0a74dcb8af6 0x373e0f083f09b9b 0x13fa6e8c0850e59 0x17f46484dd38832) (w 0x375e16186649bab 0x21fa6ecc0511951 0x26d26edc5750af6 0x186e1c083830c36))) (q (q (w 0x36fa18ac3150b61 0x12a42194dbf8732 0x17426eec44b089e 0x159c6e94ddf8c0e) (w 0x378650c84089ba7 0x9226f1c0510b85 0x12cc22342cb8596 0xcac15f8ac08967)) (q (w 0x17fa6f3ccf11bcb 0x1bcc2194d1d9a3a 0x29a42448d7c9bd3 0xf8c2c54a6989b2) (w 0x37ae268863887c7 0xfea6c1c3811b05 0x360a6f6c1dd0702 0xbbc1fc4d8383ba)))) (q (q (q (w 0xbbe0ee8d830776 0x360e20e8419198d 0x377a6f7c22d1965 0xe2c6af4ddf882e) (w 0x37c603b8d2e9abf 0xdfa6f9c02b0641 0x37de1a58df5853e 0x23fa6fcc5590fa5)) (q (w 0x82c2d748ff8412 0x74c4db4dfb8b46 0x320e0e98c829bfb 0x1a2619986891781) (w 0x18da695cd2b10f5 0x21c4494dff8c2a 0x2d6e5ad88c49c03 0x20524acc09b12b1))) (q (q (w 0x2562701c83d0bc2 0x80c49b4e058682 0x275e08d89d69c0f 0x38026ffc4c71bfd) (w 0x5e42944e018122 0x185630a8bfa9c13 0x2bc25fdc4c71b01 0xe541e84af18bba)) (q (w 0x377e10f8dde9c17 0x199c331838f1439 0x21843ee88ce9c1b 0x12fc2c847dd8416) (w 0x38463468d8e9c1f 0x54a709c7031add 0xc2449c4e1580ea 0x386610283189c2f)))))) (q (q (q (q (q (w 0x24c249fc33f127d 0x178c5b449318306 0x387623d8ade9c37 0x305a57ec33f15f9) (w 0x178c30a4c178bba 0x2b7614e8adc8c2b 0x158a377c5110ddd 0x144c547456389c2)) (q (w 0x30662ef8c18951f 0x322a03ec00900f9 0x14444d74c8b8802 0x34d61878d34935f) (w 0x1a826dec1e51b79 0xcec35346a18cf2 0xbbe1a082ee8d4f 0x360a684c4011a11))) (q (q (w 0x8ac4df4d838802 0x285e1918a16937f 0x37ea6dac0071b69 0x19e430d4dfb8bba) (w 0x34d62718d348c37 0x285a350c33b0d41 0x131400c4a178cc2 0x82418e4e1f899e)) (q (w 0x59c27484469c43 0x28b62bd8a2c9c47 0x353a712c6070dc9 0x353e2ba88970046) (w 0x122c0cc4e278af6 0x38ae2f087ca9c53 0x1df441185db1049 0x20bc2ef88ce9c5b)))) (q (q (q (w 0x34e46ef86689c5f 0x233a69cc5571342 0x20fa718c8c50bb6 0x22ba719c83d0bb6) (w 0x105c2e9492d925a 0x176c3c349a19342 0x176c3ff4e358f0a 0x8c3e24e378ff6)) (q (w 0x8045a088129c73 0x38ee4a883329683 0xc2c18e4e3d8476 0xc8410888649c7f) (w 0x46427d46eb8dd6 0x8ce02882329c83 0x13ba513c1e1144d 0x7b44cc4e438086))) (q (q (w 0x391e1ae8b449c8b 0x1d6a724c49f1915 0xa3c3de4e4b8bc2 0x393e08a87bc9c9b) (w 0x4543dd807b0e95 0x872728c155029e 0x394e1348cd9055e 0x17421d8c2810761)) (q (w 0x198c1c48607139a 0x155c4d0863d11e2 0x223e204888e9343 0xd7e1af836f0d95) (w 0x1584270864f0a41 0xd8c1ba86ca8c9f 0x395601685b0939b 0xc6a0b9c6ab02e5))))) (q (q (q (q (w 0x181c2eb4e578612 0x396627f8927082e 0x32a2726c5131c99 0x236c3614e5b89c6) (w 0x8c465486bb09c6 0xac690829f0696 0xcac5478979057e 0x14183893719e2)) (q (w 0x8c6289811b0646 0x1ef246dcddf124d 0x1e8a6efc51312d2 0x3f44494e5d81fa) (w 0x398608d8bd69cbf 0x2fcc27d83a51cb5 0x46c191800518b6 0xc8414c83d49cb7))) (q (q (w 0xe4c6784e6386d2 0x399e1d38cf09ccb 0x39a6183888d0fa5 0x34e2735c3a70fa5) (w 0x25c269cc55711e2 0x39b6093832b00b6 0x3852737c1d507a1 0x31c43de4e158232)) (q (w 0x39ce4228e719066 0xe10582050005 0x2fcc72d805b09fd 0xe3c5a24e5b8236) (w 0xa73ac3d507a2 0xe1918005060e 0x32a273bc9650045 0xec0654e799a42)))) (q (q (q (w 0x138427d40418082 0x3d273ec5611cf7 0x39fe00486810d3a 0x13ea692c4e31a49) (w 0x4a673f812909c6 0x3a061d282211315 0x3a0e19f812f12c5 0x3a1607d81030efd)) (q (w 0xc82557c127155d 0x16ce105881d0b66 0x1a3259ec6cd1679 0x3a1e4e680eb01e6) (w 0x200a744c3071ab5 0x3a366c18e8b81e6 0x3a3e190830b15bd 0x275e19189d717c1))) (q (q (w 0x35aa748c20f172d 0xc1c4064e938746 0xd041808c12901b 0x2d02609c20103fe) (w 0x26c4b94e958bc6 0xd041f94e978682 0x4944a04e998602 0x3a6e09284fe9283)) (q (w 0xf1274ec11b1bf9 0x1e721e2c283050e 0x1dba74fc84b06d6 0x2b52750c1250236) (w 0x102c4034ea3856e 0x3a9e3f787c89d4b 0x3692754c57517fd 0x25a44294da58a26)))))))))) (q (q (q (q (q (q (w 0x3a9c4294eab8f92 0x3ab62708cc69d4f 0x165a757c0dd020d 0xb646934eb1899e) (w 0x3ace31086349a4f 0x54a580c33b1601 0x89c3f44eb58236 0x29a60f58a688fd3)) (q (w 0x1fa275bc39f0d95 0x235a75cc20b15c2 0x332236ece7f0dba 0xb6c1e9435f86be) (w 0xd7e1af83911993 0x305275dc9690f95 0x27fc3e54ebd8386 0x37fe2f18dfe9d7f))) (q (q (w 0x3312664c3991991 0x6dc3dd4ec1881e 0x73c3c94ec38b1a 0x8cc12a4ec58386) (w 0x25c0694ec784b6 0x3b2e6928e7e9d93 0xfe2766c097089d 0xa767c1e7067a)) (q (w 0x1eea768c0eb01e6 0x1b5c29d4ed393fe 0x356c747881c8daf 0x1e46974e8f8416) (w 0x2a3603c8a8c9dab 0x236276bc07913b9 0xb841ea4ed9960a 0x181c319436f86de)))) (q (q (q (w 0x198c163860e9db7 0x23c631e88f10c1f 0x13e427d80591a11 0x3b7e08084ee9dbb) (w 0x317268bcd170631 0x25e2770c54f0a5e 0x19a20c4c189030e 0xbc73f4ee38752)) (q (w 0x3b9e5b987d69dcb 0x58a774c94313e1 0x330a775c4ef1106 0xe2c36141218242) (w 0x3c4074868e9987 0x3bbe2ac876e9ddb 0x39564ee82111ca9 0x1f2a778c0330b59))) (q (q (w 0x39e40a94ef38bb6 0x2fcc2dc84fe9cf3 0x21b42ed886a9deb 0x1a04444868a9def) (w 0xc2c08c82130d66 0x398c19082b90612 0xf541e8831b029e 0x552359c36b01de)) (q (w 0x3bc3598df39be6 0x18c22246b386d6 0x144c6e64ef9889e 0x1a340908b949b9b) (w 0x4861c58d5f0d8e 0x28d40b280fb1ba1 0x131c26880189ba3 0x46420e84fe9df7))))) (q (q (q (q (w 0x2ade2718ab69dfb 0x1aca26dc1e309b5 0x1f32359c513038e 0x54a77fc85711ca) (w 0xd62780c1150362 0x35c73f4f038766 0x335c7438d5a9e0b 0x3c264a181669e0f)) (q (w 0x199a785c21f0171 0x248a786c651073e 0x15e42824f0f826e 0xee433c8d3a9e23) (w 0x3c565d388409e27 0x21bc2f985ed11aa 0x3c6633b8bfe9e2f 0x3c6e45e820b15c1))) (q (q (w 0x23644638f131e2d 0x179c2e94f1d90b2 0x19ac2e84f1f8852 0x15e456d4f218a1a) (w 0x3c9628a88d09e47 0x16fa07bc09101ed 0x17bc4a38f278bbe 0x17bc79349478be2)) (q (w 0x4dc28584170be2 0x34b4081871a9e53 0x3ca4413809b1836 0x2d442858417128e) (w 0x3c943c4813711a2 0x251e78e88591146 0x235450a8ba710dd 0x22c42f985ed1082)))) (q (q (q (w 0x236442c88a3128e 0x336417c8950928f 0x94c2ec8333104e 0x54c2e385bf043e) (w 0x4242f885ef100a 0x105c50a886f0376 0x3354623871b0a0a 0x216452387cf0af2)) (q (w 0x244c20b850a84a7 0x171e45e85ef0bb6 0x2ccc489805315bd 0x21040a780e902a6) (w 0x1f3c0de88bd0bb6 0x94c45885c70212 0x236445185ef08a6 0x94e46889471e3a))) (q (q (w 0x82c437833b104d 0x17b418f8841174e 0x234446a88bd0be6 0x1e2478e885904a6) (w 0x17cc2f68f1484a7 0x21ba4a3c86f0b8f 0x235409b85c7114a 0x228c42c88d904a6)) (q (w 0x17bc2ef85c084a7 0x108c28245c78be2 0x79450684ee8be3 0x21041bc87ad020a) (w 0x1c6c1cd886f06b6 0x1424295813b0f9e 0x17b432c898d0cca 0x335446a85ef0be6)))))) (q (q (q (w 0x6840d1814e931b 0x228c4c682528347 0xe6c5ed498d90b2 0x2c12599c1bb141b) (w 0x2636129898d0a9a 0x198476c855f0f9d 0x94e129898d1162 0xd424c6c2211979)) (q (w 0x190427c416b82d6 0xcaa65ecb99092e 0x3a4078898d1516 0x1b41214cd9860e) (w 0x53a121c5cf0b9a 0xcec4a74ed98226 0x30de0e58c36929f 0x21dc3eb88e310c1))) (q (w 0x3c762ba8d3e9e2b 0x17c253ac57714e9 0x317c3a54f258aee 0x3ca60a78cdb0e92) (w 0x1eba67bc07b19ed 0x646bb84071672 0x6bbc01f0046 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17614035657403322253988199937570127876),(2,1491011),(4,548888),(6,828750302635261975),(7,436884902144081949),(8,1805979735667294212),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(26,9408911456361258516642),(32,7674732831760427630725),(50,113261375840399),(51,13825794191),(62,885524789128048197636),(70,114362498031749),(82,7674638256169058181253),(85,62871706577752443885592712),(92,100616455241791),(103,62870636653085369849487502),(111,571992890830741529),(115,14942159953224739758086),(118,4464575992129231691817),(123,101165338640517),(144,1182079706313987707294388824990926874981056516),(148,15620214017935771294768764050401705988),(181,36874525164759746403885085),(182,2150128559605231334346751075393563),(185,14499546197790021615643),(196,418865005472260125),(209,3505277725408720265236),(212,127558449922184),(250,14647264289761727758386),(251,140202833838287),(252,544992186539229222),(253,544996034964398118),(254,544992186538844167),(265,10773348923201055662084),(267,11544101029),(268,94569275629700),(269,11275640964),(270,11544076420),(276,4464575992130506661895),(279,262460819745340580137078677510),(280,299612320325443395514253123604),(281,10847144912193109417993),(287,127558852468911),(289,8781695141205104771240),(290,3247018792682128572423),(291,1035923583082487942),(292,1035927981531652230),(297,7181353014),(307,436884902143926289),(314,66526292500535),(316,70124486732196270763475077),(318,15053034108739421585474),(320,1806001728584532012),(324,98531291680769657035685929),(327,3247018805876670799892),(329,8295760570141204126053177307054084),(330,102266259734690),(349,79327204186965461012833467434564999974414723166814212),(352,30239925592079),(354,14765629588),(357,1035927981732978822),(362,131403989049519),(375,77380661164101506740494489),(393,163425616602537183589726994436),(394,31435797993673398306627605),(399,544994935452770340),(422,441397847553171511),(427,35737282273297),(431,122105418783585388170838045),(439,292758717542432797),(446,571992890360979485),(447,307041168638452088749129302044),(448,869298643609600157),(472,311992928758686608703401328670),(474,1148524020670759074),(480,441403896880578610),(481,139650863194285),(482,139650796011693),(492,572025878461669447),(495,4686035993059998187599),(497,6612318099878378303703048291762182),(503,140203303641295),(510,80273342496835),(515,887298196832829572),(516,896305396087570564),(518,178125984538628),(527,1468220762757849094),(528,1468229558850871302),(537,1035945575865442438),(541,54168150451402584844006466966539018262),(548,1044943978355630216),(558,15053020595190753755202),(560,923326993851793540),(562,563017030409093165),(563,932334193106534532),(565,31435318328795581733175303),(566,986377388634980484),(567,118479379190005248588890142),(568,119860593524899),(570,563007134804615245),(571,436900846807654432),(577,127557107761288),(579,1153052362061488304),(580,9445746390018014355616),(581,108313439240333),(594,314470018906910242585411444806),(595,1035925232349929606),(598,77380624464302782478155950),(601,936862535101046920),(621,1013431976714281105),(626,1837518131762454546),(654,68726725025851),(671,9445746396066401747101),(685,572024229798355023),(689,409875950441062425),(692,122407650373614628820762655),(696,2555846082366163931527589801771038),(722,127005942423687),(723,4501496501875354517541),(729,8117035822322813411369),(738,21103604058727170984022080847278866470),(739,544994385696464934),(740,8597223188072423153814),(741,131404995559591),(746,1071984270166843558),(757,869283249305419806),(760,14899929295),(762,4095641094161963606038),(763,3726535066004918345748),(767,1639370194458083372),(768,1639378441399271468),(770,15906472108),(775,110621398517228527652814911),(776,1648386740299874350),(778,1892559),(781,77077581158981454863286429),(784,1144045712428351662),(807,572007736318550042),(809,37782953708079925550268453),(832,1751936540138848260),(833,1148536115432972441),(834,1769950938648330244),(835,1787965337157812228),(836,633894820470041541673427067048),(837,1751958533056086060),(838,1823994134176776196),(839,1842008532686258180),(840,3837377660034230853670),(844,3285261),(845,1148539963723579554),(847,3252501),(848,1148524020133863584),(849,3318037),(850,3186967),(851,77378373722800370482413725),(853,3219739),(855,3318043),(856,3350817),(857,299611715862578624195939508249),(858,3219749),(859,3252517),(862,3252519),(864,3350823),(865,1769972931565568044),(866,14352044320389790793794),(867,1783483730447679532),(868,14499618272979467206722),(869,1819512527466643500),(870,1842030525603495980),(873,3285297),(875,307041169708493860410606764060),(876,2251617368972795316747496375877660),(877,563017030409265229),(878,11327819770378119439552339745835395582526547443718),(879,8301796027828255506580),(882,495452590638030889),(884,3350847),(885,2150185501824687082370019671310342),(887,436899747228540953),(888,3252549),(889,1153061707910340784),(890,3318085),(892,3187015),(894,3252551),(895,3318087),(897,14942340130748496445506),(898,1824007332880343058),(899,14610298737421724516418),(900,1787978535861379090),(901,1801492083522560018),(902,3318097),(906,3318109),(908,463926291520102436),(909,80273342496875),(910,756685010740740136),(911,80273342496868),(912,262472305979671133941301526556),(914,864771401797632064),(916,628911624662493794067850821662),(917,80273342496892),(918,1143994578694602878),(925,963850593599782998),(928,819735405523927094),(929,1035908187637710950),(930,684627416702812184),(934,563007134804353069),(935,657604719426961424),(940,563017030409134125),(941,3984965149811403989012),(946,127558449938628),(952,1148544912331382946),(958,126451958226985),(959,1008886589873487968),(965,554003234286264358),(970,657600871001948200),(977,80273342496820),(983,127008694124740),(987,118210788761747),(994,80273342496798),(1000,127007553274052),(1004,454893802491289620),(1006,76775275867527267179995177),(1008,178128199131140),(1010,178128199131145),(1012,32040371606481295364235305),(1013,7084373967159050666048),(1015,391848905400557599),(1016,3911173669917072728105),(1018,463926290647785513),(1020,218258158952452),(1022,32039854985043497856811012),(1024,1783494729120989230),(1025,454892702778163205),(1027,3984965149812410720297),(1028,3837386660635610390535),(1030,463901001746030614),(1032,2990417),(1038,3837377668281373466665),(1044,70126220825214540153864254),(1051,127008693756039),(1057,9408708772936409096342),(1062,828750302635278471),(1063,85766269542453),(1069,869295893689606294),(1074,2150098844208105591415719610859524),(1080,262474118076966323544475885574),(1085,2150098844208105591415721020260358),(1087,119860593524856),(1089,7268841412844082880644),(1091,824242854582845560),(1093,2251609936497483573855380341899308),(1094,391848905400533023),(1095,574474000446768720772995268740),(1097,80273342496888),(1099,1148541615004549255),(1101,11879620740),(1106,1148524020133732502),(1113,1044962120432017543),(1119,869295895434592406),(1124,468396903785209861),(1129,31434395847454166983286789),(1131,468400752277233669),(1133,4706090994732200541057700115832854),(1137,292766964819165215),(1138,292766964819157021),(1139,8265105215405815439414),(1140,3800466176732373336143),(1141,69827377741886),(1142,572025878461472799),(1143,6383316631413488566420),(1144,13503588675189469765710),(1145,292766964819157017),(1146,436896997308620825),(1147,17114521807),(1148,3837386676579804168214),(1149,572025878662799391),(1150,4612122919274195558432),(1151,21103644531929143198848045331077283846),(1152,572008833413799958),(1153,423386749323337750),(1154,34088551882774),(1155,391847256133115935),(1156,69827377725500),(1157,292768064666312729),(1158,123709488226454),(1159,270246217769000985),(1160,373834506756661273),(1161,495453140528439366),(1162,12950091770787864870978),(1163,833250051756654632),(1164,869283245211238424),(1165,140752589668572),(1166,9408852909568585900192),(1167,4464548966684452061216),(1168,833201119059836952),(1169,15503909014),(1170,833231906056503320),(1171,4685968442364189663254),(1172,968383332164452484),(1173,2150079032935904534211003999731716),(1174,1035951067718557792),(1175,869283249036443676),(1176,725165861937610782),(1177,55616233081574212350754844),(1178,140752589652128),(1179,30240126828564),(1180,262470492037476332793191841836),(1181,101167351906367),(1182,725165861937610804),(1183,855784545856987271),(1184,31133308239327158300123167),(1185,84122639171612),(1186,833250047327371304),(1187,12885925995),(1188,14429634695),(1189,13758603411),(1190,8781695141206178586793),(1191,7121298996998146695318),(1192,1148522920622260386),(1193,725163659089150004),(1194,725165861937872960),(1195,725165861937872926),(1196,1044936279962443929),(1197,69825498669118),(1198,1144019321397624999),(1199,140203236311206),(1200,1144045712428294318),(1201,1040432681274646678),(1202,999920078253432979),(1203,15089936610131060293671),(1204,572005537026596895),(1205,689133764974657566),(1206,968375087236669593),(1207,9371635123209427206198),(1208,4464548966684451979286),(1209,869295894495019144),(1210,563017029805056029),(1211,563017030140600349),(1212,32989040254996),(1213,454896551270359060),(1214,13758603412),(1215,7181500484),(1216,571992890495352870),(1217,292766964819296287),(1218,6789122481387425824901),(1219,14610298719827592028177),(1220,15570935944),(1221,34088551882790),(1222,2150098843603716459575852614696964),(1223,562979093835186205),(1224,68725651243059),(1225,83569393803297),(1226,274854729019115366590001463342),(1227,571992890025443359),(1228,1153045214430232721),(1229,563017030140698653),(1230,32989040255012),(1231,554002134774620196),(1232,574474000446755190729370959959),(1233,468429891080462377),(1234,571992890495377446),(1235,77378373727311666691178653),(1236,1153052362061512877),(1237,1153052362061512908),(1238,562985691106377760),(1239,4685909891719534927897),(1240,8117414155484147056661),(1241,7932991712801985863688),(1242,1153052362061250732),(1243,3246811622151467221009),(1244,828762947488784519),(1245,563017029805252677),(1246,58337681405931763667304593),(1247,468430989786751023),(1248,19949194611137382822494212),(1249,3800308532600386084889),(1250,69825297104947),(1251,3579091739248066535449),(1252,3247018815225137127449),(1253,1153061708312879287),(1254,14905446626656480772125),(1255,7895855029175781105673),(1256,3246874677494522519559),(1257,671084725137514518),(1258,292764214899236889),(1259,29319698144455138075713561),(1260,30240126844950),(1261,3247018808627060588566),(1262,3246865665346995552261),(1263,563000534983155732),(1264,572025878662783005),(1265,8523260544995784310824),(1266,67623992074260),(1267,7674552683927042113669),(1268,292764215905927199),(1269,3579082729849721446429),(1270,15973802150),(1271,105565801250971),(1272,828755250907390100),(1273,292766963879641105),(1274,7084252354570109820981),(1275,553994437119369286),(1276,572025878662799412),(1277,38386973837479377350811680),(1278,562985690770677785),(1279,572024228724351007),(1280,572004985123282975),(1281,11275640973),(1282,963871487609299096),(1283,123708347285640),(1284,117657945956485),(1285,123709488226502),(1286,4686035980413332357151),(1287,127008694296791),(1288,118210789040275),(1289,968374535333118072),(1290,1148541614467588279),(1291,77075810226458299862294551),(1292,109413756493959),(1293,66497856833789775383339156),(1294,314470321470415540720478142508),(1295,3837386686477556441095),(1296,8486470648993630453913),(1297,828754151395762311),(1298,572025877991710751),(1299,633883637574137181230851137681),(1300,1153045214430601376),(1301,4612235513113438691357),(1302,1153061707440578720),(1303,1153045214095073440),(1304,69520245219352135804977305),(1305,828750302903738501),(1306,828750302635278469),(1307,13154549853),(1308,77378373745326616365777056),(1309,1040435979876753583),(1310,896273507364388902),(1311,1148524020201087142),(1312,574467049676703749769207529604),(1313,990886487297138836),(1314,495453140528439334),(1315,140202833797270),(1316,117659959222405),(1317,8301827554674377588872),(1318,396364600662237203),(1319,127008694124680),(1320,12685009052),(1321,69827377872958),(1322,127008693616775),(1323,572025877991792671),(1324,15101173908),(1325,100063880339479),(1326,572025877991768095),(1327,391848905400434719),(1328,986374640124461203),(1329,9408668240540165488790),(1330,571992890830749727),(1331,292763116058705949),(1332,1153045212618367129),(1333,4685765757837211066397),(1334,17282012711237326575327518455906025508),(1335,9445881513402145570985),(1336,70124449775646732236947588),(1337,85770296107069),(1338,1153045214430683343),(1339,1153061707440685263),(1340,6752265019837868179496),(1341,571992890495352854),(1342,824242854582845492),(1343,292764215905869853),(1344,292763115857453076),(1345,77380661164109754017374368),(1346,2150185509078721687470102641188901),(1347,4612172464368527310884),(1348,2150190453584585897409895756611588),(1349,14647012062339038109700),(1350,3246811622151735681029),(1351,4464503909243540373512),(1352,3579082731499056005151),(1353,572008833413799961),(1354,26599172247387013847777286),(1355,17614238560735380151424580822902341649),(1356,47832917008403),(1357,34088551653395),(1358,869299739899117598),(1359,3247018808627530489881),(1360,468430992672219143),(1361,3837386691973973729321),(1362,463926291654434857),(1363,572017632325591071),(1364,936862535100989575),(1365,69822679752751),(1366,14899929111),(1367,391843407506776071),(1368,1144034165945630846),(1369,7637744768020833730696),(1370,69825297080351),(1371,423386749323124755),(1372,968383331761438748),(1373,76774722469722402436710526),(1374,279253416822431769),(1375,876604),(1376,311992928795602618697247981598),(1377,8389484636),(1378,11953832471271372431369),(1379,563003834994483255),(1380,68725651243067),(1381,68725651234845),(1382,792721505884708997),(1383,69827176046639),(1384,69825296998447),(1385,37480722203628425615786028),(1386,32038895664264827462058000),(1387,3984965149810598518789),(1388,32039854998555396720312336),(1389,15503966423),(1390,4575283464424686755886),(1391,342311506240749574),(1392,58830852235300),(1393,968374535333118076),(1394,30239858483222),(1395,247725470584791078),(1396,15101075613),(1397,1044962122244219013),(1398,68725651284027),(1399,468430992873758767),(1400,486445391383175204),(1401,31435871780665638412476448),(1402,224305472905220),(1403,15503909030),(1404,9445881511203122577584),(1405,486445941273698372),(1406,8560113501852780404871),(1407,436884902009765913),(1408,77380661164111953510400169),(1409,468429892825489444),(1410,8523702366),(1411,69825297129531),(1412,141295700901952),(1413,123315119627687931564097602),(1414,4021858607171692167176),(1415,17114652887),(1416,468430992873545735),(1417,4686022487208985485344),(1418,69825297096763),(1419,572025876515348512),(1420,20856405592772658254225414),(1421,108312969494662),(1422,562985691508899871),(1423,3837377657284981891077),(1424,572025878662856735),(1425,1148545463832068262),(1426,122604070346814),(1427,7121204408760111628421),(1428,1040435979809374343),(1429,140202632290494),(1430,869294795519344656),(1431,572024229395554366),(1432,9371914347487110922366),(1433,4686035980413332348953),(1434,247725469846462489),(1435,104465886789671),(1436,8043748802220791185540),(1437,269902968788186869195566759980),(1438,33551602663459632861003820),(1439,1148548759816642722),(1440,127558852305022),(1441,17114652838),(1442,14905446628855839596585),(1443,571992890025566240),(1444,981902380337037398),(1445,963823652342865945),(1446,999917327058239608),(1447,118210789040263),(1448,14429905031),(1449,140202162053240),(1450,21103644601263457654040081686669410348),(1451,468430992873914404),(1452,463926292258414633),(1453,1144006672785547369),(1454,47832447107091),(1455,1044962121573073032),(1456,127008023117960),(1457,139646299021407),(1458,37782953690066077199343648),(1459,119688342092277903713206338),(1460,127558852665510),(1461,3837197511650619736100),(1462,4612122915974922108945),(1463,4612122919274195189789),(1464,106115355779234),(1465,3579064714899979952159),(1466,9445602263833815285905),(1467,1044949476517675141),(1468,8560329690579020873862),(1469,1144037465621504209),(1470,127557309087877),(1471,828750302635163781),(1472,936857587298787463),(1473,1076417492459233318),(1474,69827377872990),(1475,3468384250457051414553),(1476,140754602672303),(1477,963817602948472855),(1478,31435871794158843363450912),(1479,123708816695429),(1480,1468220762757849127),(1481,463906499438460975),(1482,463901001544548359),(1483,144296838723706290810476723457673614475268),(1484,468430992672694351),(1485,8560118005452541853745),(1486,292766964148019217),(1487,869295895434617001),(1488,140202431144134),(1489,17114652870),(1490,68725651431484),(1491,563017030878896181),(1492,119859250946199),(1493,122607224676495),(1494,1035950524204638342),(1495,8523224517305122979973),(1496,7932969247039242313876),(1497,1148544911525945506),(1498,756690505815531560),(1499,122060220588185),(1500,4686035998007867203613),(1501,6789122479188067098757),(1502,118210789040281),(1503,828750302635262087),(1504,8486358059002946240680),(1505,3579082729849721847839),(1506,3579064714900986667039),(1507,569509848836932696514374058118),(1508,1153051262550024368),(1509,4612122917624928198688),(1510,563000535318634528),(1511,8302025743298712838329),(1512,140752589668512),(1513,8301904129062719357064),(1514,139652338819167),(1515,571992890495377430),(1516,9445746396615486742681),(1517,562985691710398496),(1518,1010191112170186332089059213378),(1519,3246865665347264126998),(1520,3579064696205866115094),(1521,3579064702802667421716),(1522,1153061707239112879),(1523,544991084745760809),(1524,1648386740299874343),(1525,752158319288533062),(1526,562980193548083220),(1527,14765236357),(1528,562985691106394148),(1529,3468384250457051414550),(1530,1143983031003349022),(1531,144296838723723621971026709771024144056324),(1532,7084369467407848358036),(1533,119860794851380),(1534,66524950208553),(1535,140754603008222),(1536,887310291930628229),(1537,572010484896292931),(1538,1144037465621381325),(1539,4611978782643293773853),(1540,549493036112338997),(1541,67074706038837),(1542,1153045214430208153),(1543,1153061707440578750),(1544,1153061706366836926),(1545,106114214813849),(1546,3579082729849721454623),(1547,463926291520200745),(1548,4464575966839121977352),(1549,828755250437603476),(1550,7121267459154894831764),(1551,436897548205580319),(1552,1044949475913965721),(1553,14430101654),(1554,3579091739248066551833),(1555,968374535467376775),(1556,562979093835128857),(1557,123709958095041),(1558,48384350642198),(1559,292768064196575261),(1560,279253417023758361),(1561,562980193548083225),(1562,26599356548190716238635023),(1563,292763115588919313),(1564,292768063391268881),(1565,1076417492459208774),(1566,8818588628804915822788),(1567,571992890830938160),(1568,4464548966684452077590),(1569,571987392802840601),(1570,2576128490155799620174094440783916),(1571,14899929223),(1572,436884901674221599),(1573,727940178971584252433408524294),(1574,14429773959),(1575,4685936901221664596009),(1576,9445804950007913455761),(1577,292763116192899092),(1578,14429659271),(1579,79171347292193),(1580,981897982155882520),(1581,3468384250457521315865),(1582,4464548966684787662880),(1583,3246865664797508313110),(1584,563017029805056045),(1585,1008928926910300366),(1586,563000534513369133),(1587,3247018815224130453511),(1588,628918880136012480394736091160),(1589,127008022667411),(1590,85771571437601),(1591,14290539747242876090180290210366013444),(1592,4686017978110256078873),(1593,69826371084375),(1594,562985691710218269),(1595,3579091737048506376209),(1596,1004351101254385686),(1597,4464503896599156670484),(1598,8301827550826086908040),(1599,1044958821762605192),(1600,4685968439065587212313),(1601,3579064689608527872017),(1602,3837107435809445978129),(1603,64986552030352146263359623),(1604,108864805601361),(1605,3763487110841554223108),(1606,572010482681241625),(1607,262470492332655769768214151186),(1608,2576128491667288936085707345477676),(1609,77379554359468630516039833),(1610,572025879535558743),(1611,3246919707992768299016),(1612,9408884439711967740076),(1613,3246757575107312492552),(1614,3247018805876670799880),(1615,1153045214564393105),(1616,869287647553724564),(1617,17614096561584327188230061121174118446),(1618,707149264137011320),(1619,127556637491333),(1620,252559716987521837668862312452),(1621,1035927977974374454),(1622,436884902144081951),(1623,572010483352567839),(1624,1144037465621504206),(1625,262463237744553761983627837444),(1626,1652857348336697348),(1627,963862685005815845),(1628,8560118009301034107033),(1629,1071984268623061157),(1630,31435871735624144110870598),(1631,19948751844240868136501252),(1632,2028404386586195586886435954900998),(1633,118780872779649556926545964),(1634,1008926177124515936),(1635,262470492037476332790507159556),(1636,571992889958408224),(1637,4612122919274195460125),(1638,77378373754336014173970577),(1639,4058752127205888016406),(1640,77076142303916159324823576),(1641,572013781216305199),(1642,122060220588179),(1643,454892702778335252),(1644,65965089389670053909351535265074847765),(1645,85764121763857),(1646,9445746396615688069273),(1647,8744747577974843482260),(1648,9445800424966601416864),(1649,1143983031003349012),(1650,119687567288493311217205314),(1651,869283249036984348),(1652,144297005627654915935194551739055584886788),(1653,14765203589),(1654,936857587298771077),(1655,120960239321221),(1656,391847256133115929),(1657,3468384250458863296537),(1658,4685869359323693703193),(1659,3246811621601711407121),(1660,549493036447842323),(1661,68723436593188),(1662,119687567144360528807575596),(1663,572025878663061566),(1664,104465954168871),(1665,1463728156904374316),(1666,14610298723676822274079),(1667,91813382119474),(1668,32040297760945562395926534),(1669,968375087236694169),(1670,463904850171043881),(1671,68726725247027),(1672,468430992672546863),(1673,828750302635253896),(1674,69827377856604),(1675,1000287590675154024491852832804),(1676,2804215876716876439558),(1677,8301904129062719258757),(1678,32947139744644019507281964),(1679,1013416031379726469),(1680,3247018800378709876743),(1681,104465954168995),(1682,423386749323370515),(1683,797212457570738214),(1684,9445804952208077619345),(1685,2150098844208105591414070947512326),(1686,968375085223272584),(1687,15089828501747556081668),(1688,1013431975908999325),(1689,7932928714642595979400),(1690,391843405895991315),(1691,68726724976693),(1692,574473998380409084658464571447),(1693,140754603008190),(1694,19647332235249081842548777),(1695,1153061707239137463),(1696,1148524018791555126),(1697,468429893160902701),(1698,4021858608821228085256),(1699,5645383810372063952950),(1700,4612122903329531928601),(1701,292768063860973585),(1702,2150190453584401461496005454520324),(1703,9408852910117402279988),(1704,4685936917165052977193),(1705,968378385771577497),(1706,1652879341253935148),(1707,69827377856572),(1708,21104030009139818081447655068085469228),(1709,454896551270432809),(1710,4685909894469522219088),(1711,14905446628856175190060),(1712,9932873797),(1713,1153052362330136752),(1714,144296838723706290810587421937615168020501),(1715,1328620168083259436),(1716,2150098843603716468584700197396484),(1717,262474118076930293647676858374),(1718,3246874672546250391571),(1719,14905541226988472623148),(1720,27204004155144888637243396),(1721,17614096554156082120614521895129235460),(1722,119860593524860),(1723,68010121102126211715580006),(1724,314473646126982841905908645904),(1725,20771398479259925572409339057071931438),(1726,123708212846745),(1727,869283245211238428),(1728,119860593524788),(1729,262474421489161483201370275844),(1730,981897982156013608),(1731,727940178971584252433408524311),(1732,563009333223759925),(1733,67623992074276),(1734,9445881511203122577612),(1735,14905446628856040955950),(1736,6198808639032118452264),(1737,563000534983155748),(1738,725163659088871452),(1739,725163654659670032),(1740,1153051262079860905),(1741,6198795139782940868648),(1742,3246771085906328821767),(1743,8264848494286016135264),(1744,6862949995027451101320),(1745,3247018799279601066009),(1746,4464503896049669316628),(1747,1013398437112578076),(1748,1076417492459233350),(1749,981897982155915292),(1750,1153052361591488681),(1751,454899300049502253),(1752,869299743725289634),(1753,10847144917140509089798),(1754,10847144930335655264275),(1755,1040435979876753577),(1756,633894821650741259777816928425),(1757,490925348289396781),(1758,8301904129064732737693),(1759,572024227247915055),(1760,1013422629388877957),(1761,144296839149681463164869650319338067173403),(1762,55617339958271285253562399),(1763,477900472504155614534926876822),(1764,127558852403366),(1765,9408852910118408527992),(1766,4464503909244010176532),(1767,58337681405931764137042065),(1768,628929156780395609567706390654),(1769,4685936913868196012054),(1770,172884213794315999365151217887529065201710),(1771,572024227046481959),(1772,252559716987521837668862337028),(1773,1148541615004549240),(1774,8560325195776425787526),(1775,4686017978109585162265),(1776,7342632904284024488068),(1777,3837386691973973352455),(1778,20937491027505779936238007667455672342),(1779,1405091241687656415246162025162602923925118998),(1780,633902377695440329134866563206),(1781,1153051262549860528),(1782,633883637574105654933947916441),(1783,17614360195764928077432756408097587204),(1784,123615875086315979421130761),(1785,26598581879519061104295941),(1786,307041168638452088749129244700),(1787,307041168638461097597651427356),(1788,65977208004695),(1789,486445391383273513),(1790,3579064689608527888401),(1791,140752992198832),(1792,84122438541432),(1793,92367097765940),(1794,1044941227764768921),(1795,90713400713236),(1796,999920078253678749),(1797,571992890830938144),(1798,2576168108166656024956687278940204),(1799,3579091737048439324689),(1800,2150098845719558045365482201071620),(1801,2576128490155799620174094575067180),(1802,3247018792682598375431),(1803,2150158270771006118239079124811820),(1804,270245118056177705),(1805,15503843494),(1806,418872699906048006),(1807,123709689569413),(1808,238718270792957957),(1809,66800826271056817103773832),(1810,1076416942568824873),(1811,1148541615004549172),(1812,544753163818933820264635596944),(1813,66527500247070),(1814,126455112474729),(1815,9371981909726180876393),(1816,1144040757646008425),(1817,126451958226996),(1818,1035911485299957784),(1819,126454776930409),(1820,8043708269819782529054),(1821,9408668240540165521570),(1822,77077544224957611994587298),(1823,29139474219027),(1824,3468384250458863247367),(1825,120959433744517),(1826,1153045214430503057),(1827,122105418783588687511167017),(1828,4095636590559383044100),(1829,4464598510126361813012),(1830,4464503914742910492692),(1831,47832245674007),(1832,50780197482472251800625172),(1833,8744801627218759721126),(1834,257522057164262550919165714437),(1835,32989308690452),(1836,69821590973786142039269398),(1837,2576118587844780141161545656901636),(1838,707147064107106356),(1839,707147064107106424),(1840,4685864843627626668057),(1841,292763115857379348),(1842,3210026233041367851033),(1843,4685864838129934131225),(1844,540479788402794549),(1845,69827041943607),(1846,36573585135079029607907335),(1847,436884902144081945),(1848,7084121747983436251161),(1849,864760953282396185),(1850,122106193731489567527477280),(1851,8191345273908451582099),(1852,9318054289202472386064959996529435188079563522052),(1853,423388398658183190),(1854,572007186361409558),(1855,1033125766064871882756),(1856,571987392802971689),(1857,1040432130579177619),(1858,1008890439170834528),(1859,262463237855265752723526688774),(1860,454896551404675113),(1861,454892702778236933),(1862,144296839433669864773165352837227412168722),(1863,31435797894589808457883654),(1864,9683596973179999703731512337621482112832281657348),(1865,17614339905927684190041041413173665798),(1866,15503483006),(1867,106114214838425),(1868,9445602264933595422873),(1869,3468384250458058186783),(1870,29319698144455137270374417),(1871,7084369465202650300469),(1872,83568722632727),(1873,32038895664264827327799312),(1874,7268503610982702424105),(1875,8264961052936457691189),(1876,1153061707843379419),(1877,8264961069979492089943),(1878,2150150844642001512495151921020932),(1879,702645114888167556),(1880,1153045214564942029),(1881,633902075611559374769184178350),(1882,3247018800379179769864),(1883,122106193731488467680346156),(1884,3837386693622234521641),(1885,572012134163734583),(1886,3579082729849721724959),(1887,572024229596946497),(1888,1008926177124458592),(1889,50778463515553673404284957),(1890,85768417058849),(1891,727940178934492593807220351012),(1892,7674638256168789745804),(1893,1906764406486337091359701582528516),(1894,1044949475913834641),(1895,77378373754333265394868369),(1896,17614035657403322253988199937570218005),(1897,6198678032995133693992),(1898,123615875086324775648419849),(1899,3246865670295267778565),(1900,3246874672546653085716),(1901,1062977069368344687),(1902,2150187986168168853756142850523212),(1903,120959433679001),(1904,4464548965035184226333),(1905,572017632124198943),(1906,1365185175439622160390),(1907,76771438561933075606413367),(1908,6789163015433338912796),(1909,544749234625507592137553805444),(1910,15089733919008555704326),(1911,684600476050317336),(1912,3984965149814423855109),(1913,66527500754974),(1914,31738103217549949327040534),(1915,1035933475532513344),(1916,127557309071495),(1917,14631444613),(1918,3800452665933490757639),(1919,8486321985118030757917),(1920,3247018787184838909960),(1921,869298094726373530),(1922,1033125767164584837124),(1923,2150185501824244315472405742198790),(1924,6789122479187261030428),(1925,100615380787239),(1926,69825297080375),(1927,127008022913177),(1928,140202833797318),(1929,140203236270263),(1930,9371810780636921692192),(1931,1572971),(1932,140203236532446),(1933,58830851842089),(1934,9445881507354026451127),(1935,127008022798502),(1936,631419546256445733528854118550),(1937,140203236532439),(1938,15101255887),(1939,4464607518428148318249),(1940,47153420023609672109047828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2517491,get4 s2517491 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2517491 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207c45385e1113d 0x187421785cc9e57 0x4ec09c84069e5b 0x54c014814e9e5f) (w 0x3cc65b6845c8053 0x3cce5e68aed0d8d 0x3cd626e82fd01a5 0x1d4a79bc1ed01a1)) (q (w 0xddc70c4f39812e 0x3cee0e68b6e9c33 0x1172094cecb0251 0x14c2e14f3d8a5a) (w 0x7f60fe815300a2 0x38a79fc2df15b1 0x2b941e94f418272 0xc340288cb295cb))) (q (q (w 0xca4196802902a6 0x1412572ca9b15ca 0xe4c6564f438812 0x3d161b58cae995b) (w 0x4fa657c36d195d 0x23c447413f81ba 0xcfc11d826d15fa 0x8042e9488f9d06)) (q (w 0x360257ec7f30852 0x952741c57f0afa 0x3d1e1038af1053a 0x25b27a4c3950cc9) (w 0xdb43ef4f4b867e 0x3d3e23f87209e9b 0x37522b7c9150add 0xe3c1cc865908fe)))) (q (q (q (w 0x294c3248909170a 0x2bf47a6871f1682 0x7400b80210bc6 0x8439288050fda) (w 0x24563ff801d002e 0x203a6eac5e315f9 0x1ffc4f68607122a 0x17a43ed49158402)) (q (w 0xc8438f820b13db 0x5c01080e50f46 0x82c3ef4f51803a 0x168c2d885e90e3a) (w 0x14ac277871f0816 0x7400b80210cb6 0x356c4f64f538bb2 0x3d4c31f87a30e3e))) (q (q (w 0x203c48a8f4d1ea2 0x7400b80210e4a 0x18fc6ad87a293db 0x26c295871d0cb6) (w 0x3d342788ddd09de 0x245439285b70e3e 0x5c010801d101e 0x1fdc2a281989ea3)) (q (w 0x6bc0e581d70f2e 0xc0c1ea874f0916 0x1f6c04d826b05b2 0xa143d183851ab6) (w 0x3d447a682910402 0x7fc38f880f0e4a 0x122e00e80170042 0x1f6c3a0833f12b1))))) (q (q (q (q (w 0x5c010820b060e 0x122c3ef8797803a 0x168c7a8840b0b62 0x24542db871f1c6e) (w 0x27b400e80170042 0xc6c3cb83208917 0x3947a687a30e3e 0x1c9440789ed0916)) (q (w 0x1dcc00e80170042 0x260c3e2448b9016 0x26c2f4826b05b2 0x8040ff87e90fb6) (w 0x5c2ed8f4d100a 0x35323cbc01d0042 0x356c3a681f90062 0x1c741e78417182e))) (q (q (w 0x4dc7a583890a16 0x8043cb87411aa6 0x176c7a688050fda 0x7401080170e76) (w 0x82c7a587da8f2f 0x844bc83210e82 0x3d343cb801d002e 0x7401080170e76)) (q (w 0x5c3928915101e 0x1f7c3fd801d0042 0x15f42bf84708f2f 0x15be304856e8fd3) (w 0x1e5a3f6c49d1271 0x122e3b9880b0916 0x38da3cbc43f0a15 0x304c3ed47fb8b6e)))) (q (q (q (w 0x245638f8eb9100b 0x25662c581a10b25 0x5c01087fb1229 0x1fee2458773003a) (w 0x24d248ac5431451 0x202a4c1c5430cfa 0x29743e247fb8ff6 0x35044098d230712)) (q (w 0xcf44b687f3101e 0x1dcc00e87410916 0x1f7c3fd80170042 0x25b619e896c8ff7) (w 0x27b62e08b910b7d 0x166a514c54509dd 0x1f125c8c5730a7a 0x841c483d10376))) (q (q (w 0x3902609c01d002e 0x14e434684e10ac2 0x1c5407880ef01d2 0x150c29e84708e2b) (w 0xc1c1d383289a47 0x2edc08487411a83 0x1f126a9c7c50a12 0x354c720c54d11da)) (q (w 0x25ac1d387409aa7 0x28da75cc4f1026e 0x7744f84a3781ca 0x286e1558a1a93e3) (w 0x311a7a5c577188d 0x7ac48e4f518ae6 0x54c58c8154923b 0x391633e8e449633)))))) (q (q (q (q (q (w 0xdec1718d450cb1 0x4bc099873a9a8b 0x3d5607486849ea7 0x168c6888aef0799) (w 0x168c6888b8c9eaf 0x3d664c88d5a971b 0xf527adc1d713e5 0x16327aec2e7037e)) (q (w 0x107403e4f5f97aa 0x38bc54485c304b2 0x233c44c88d9105e 0x20bc10588c480fb) (w 0x360c5ea84f89c5f 0x236446788c50bf6 0x192c31e850f09e2 0x3cc075865f0cb6))) (q (q (w 0x3d8629a837919c6 0x1a1467286fb07c5 0x223c4308c670d0e 0x236440985fb0bca) (w 0x23142db82031132 0x3ac3c88e2f1ec2 0x18fc31e80ef01e6 0x196c6c9865f19c6)) (q (w 0xf8e287853506f2 0x223e2d185dd15e5 0x12b2671c1bd0fad 0x12b614182a5055e) (w 0xc82717c1bb0fad 0x390a7b0c0ef06f2 0x7845594e43808e 0x3d8e1b6899c9567)))) (q (q (q (w 0x3a46544f6590c2 0x3da6101899c9ecf 0x364a7b5c0ef126d 0x3db61018e430a56) (w 0x6255dc1391575 0x3227b7c5490a82 0x37f42c6876b035e 0x390c2a68bab0a56)) (q (w 0xe428a81090a0a 0x85c14182a50852 0x2eae501882f0436 0x15040ee8ba90321) (w 0xde41b687b510ee 0xa1c15588e11b26 0x10c2958849042e 0x2eac3c88b311c86))) (q (q (w 0x282a5d5ca030406 0x14f400c442f885e 0x3dce72185431ee3 0x2eac45c842f0436) (w 0x3dd620587189757 0x3dce10d8f251ee5 0x14546fe8ab30ed5 0x15242a087911562)) (q (w 0x1f743da8877026e 0x4246c9837906da 0x85c15288e10a56 0x20bc46282031092) (w 0x3dcc45c8bab1406 0x1f7610d8e430072 0x1ed45d5c3791b25 0x148c2578ab10a92))))) (q (q (q (q (w 0x14ac285850911c2 0x86c42482031c86 0x14223eec8df0fba 0x148c2844f738ae6) (w 0x233c7188b569eef 0x231410189231ef3 0x3dac3da4f7b8816 0x80c5d48f6b832e)) (q (w 0x1e444098f2f10c2 0x1cb25d4c0471662 0x3dac0708527188e 0xa1c15582ad1752) (w 0x80c2738849043a 0x3cbc4308b310f22 0x2ea67bd80471026 0x237a7b5cf791189))) (q (q (w 0x381c4244f799ef6 0x3947bc8f2f10c2 0x237c40980471752 0x112c12e8f1e9753) (w 0x9762ec8e310852 0x4240728f7709dd 0x14540e9815302aa 0x13642688ab11172)) (q (w 0x32ea703c445098e 0x10f410e828312c2 0x1e443b58e070852 0x1bc01c809b0132) (w 0x38742c94cbb8bd2 0x14540e98937045a 0xd0419d879110c2 0xa94256826f0cfe)))) (q (q (q (w 0x1cb406a8849043a 0x87c45c88cf0406 0x364c4e687b4895b 0x212429585410dea) (w 0x12b40138e43081a 0x170c489847d0586 0x168c47085b10b5e 0x1344467876b1562)) (q (w 0x10a421584bd09ba 0x113c0d484170846 0x23642f48cbb0896 0x2ea412e88c50406) (w 0x2ac212ec8df0fba 0x12b651789151722 0x1f76151829d07a9 0x30724e6c3891209))) (q (q (w 0x3840c84b919ba2 0x50c504419181ba 0x32455980649753 0x19614182a5055a) (w 0x36c410c833b1379 0x1f5c0dc876b00ca 0x5440d7806f1752 0x1ed40848813029e)) (q (w 0x238442485131ec2 0x1c1a032c2031156 0x23d43438591092a 0x1dac0388bd516da) (w 0x7940f081531172 0x158c44c88d9035e 0x32645585130fae 0x6440cc85250301))))))) (q (q (q (q (q (q (w 0xa1c15680c911de 0x3d843da8109043a 0x3a4072820311c2 0x2824424806501e2) (w 0x107470e40658286 0x36dc4678f6b1b26 0xc6418583210676 0x9f432c40c98406)) (q (w 0x11ac34781819b26 0x13f424e80c9105e 0x18fc322830b1206 0x238410188990632) (w 0x212408488ab0a26 0x1941558db106b6 0x974013881311be 0xc2c14988ce8193))) (q (q (w 0x13f424e8181047e 0x18fc32289030702 0x17647b083190f6a 0x226440980270192) (w 0x22ac28988e10406 0x1941ad88490212 0xaac10e88df04ba 0x19646f825d00ca)) (q (w 0x4542c88c350359 0x1f5c5ea83890ed6 0x1a9c1f98a27035e 0x36f445c83011156) (w 0x233a064c33b1026 0x11dc11d80291b06 0x4542b188f5156e 0xf943eb8bd50662)))) (q (q (q (w 0xcec45588d9035e 0x12540618ad88303 0x54c2c88477035a 0x158c2ac81bd11ea) (w 0xfc41c48a9d022a 0x36f445c80c90302 0x226446c88130602 0x1ed419d83231156)) (q (w 0x238442485131ec2 0xe02064c2031156 0xcec06482ab1b8e 0x21247b087b51026) (w 0x85a064c20311c2 0x45467b41818556 0x7843eb876b0323 0x22e437787d6842f))) (q (q (w 0x8fe0cc852b0a8a 0x86650182190086 0x8fa13ecbdd0b19 0x23847b087b5042e) (w 0xfda11fc5130406 0x22e40dc8a9d0cfa 0x20bc03d8c8302aa 0x1bc52588b887cb)) (q (w 0x454481815117aa 0xc741f2876b0fae 0x864152823f01ca 0x20bc5018181042e) (w 0x21247b087b50192 0x22ac28988e10406 0x97446f80650646 0x32623e8ade80cb))))) (q (q (q (q (w 0xcac67182bf1cf1 0x22e449b80e919e2 0x22641bc87b515d2 0x92c183811b0a26) (w 0xddc1b28b9711c2 0x267415f80e901e2 0x2364678832b126e 0xc1c08d88e11132)) (q (w 0x13fa0c0c8490406 0x60445542178342 0x237c032886104ba 0x3c41b2898c8303) (w 0x24dc4ce8e1901d2 0x212410cc3070656 0x2384101889911b2 0x184211fc82f0236))) (q (q (w 0x127468443e5996a 0x60411f88aa8a4b 0x19612e806510c2 0x80c0c0cf631091) (w 0x8fe032887711c2 0x1b4408c8d9d05d5 0xae436586c30d1a 0x1ca2353c3d507a2)) (q (w 0x240c27e849d0a32 0x1a9c0ea81bb028a 0xc241908d9301e2 0x2364424836d0616) (w 0x144c47082031132 0x1ca632288771156 0x23be2f0836d1d1d 0x103415f834f1a05)))) (q (q (q (w 0xd3e12a83cf163e 0x1bb434583110d01 0x38bc0aa4311881a 0x236418880790062) (w 0x22ac289846b1132 0x19443b820304ba 0xd3c16d864511be 0x178432185b111b2)) (q (w 0x80c46f806510ee 0x2c6437a8ac4869f 0x10ea1e5c3cb168a 0x88c0878ab70df2) (w 0x103418883130dda 0xdcc1e58255163e 0x11ac477834f06c2 0x17ec39485e10b62))) (q (q (w 0x80c44c88d90bfa 0x974455851311c2 0x8fc46f806510ee 0x8fe46286450c86) (w 0x18fc11f8ba71091 0x8fe032887711c2 0x130a189c5451485 0xd3e2c9858d092e)) (q (w 0xf2e2a281e30b31 0x8fc21dcbf11091 0x2384101806510ee 0x15a420c84f880cb) (w 0x11fc29886cb1272 0x196432d88cf053a 0x236431f86451b6e 0x1f5c58e843b1132)))))) (q (q (q (q (q (w 0x1e441018861067e 0xf4415c838900ca 0x22ac470837307aa 0xc8c78a423f84ba) (w 0x10ee4708373078e 0x3ec60d423f847e 0x35f40238b1b1106 0x204c1e88389127e)) (q (w 0x1943c88861067e 0x8fc28788b90876 0x97445588e106e6 0x7a4764404791be) (w 0xf5416c82e70ed6 0x8fe41784d91406 0x164c2aa847915b1 0xb9c325865f1996))) (q (q (w 0x143c29a83d50cb6 0x226446c823f1172 0x11c4708373105e 0x97445580650f22) (w 0x2d6c12d404791be 0x8fe037882f05ce 0x80c04b876b0136 0x22e45ea8c5c8877)) (q (w 0x15a6455852b0a8a 0x25bc340c33f12c5 0x143c7b58b7310c2 0x220c7b288488e53) (w 0x1f5c39488b90dbe 0x23844098edf0816 0x22ac10185690202 0xb7c49583208ad3)))) (q (q (q (w 0xf54184830b05ca 0x9c424836d17e2 0x238410188d90ad2 0x237c12e80650f22) (w 0x3db22b4c0470f6a 0x1b7e470884906da 0x21844b7833f02b9 0x1ca40c088e08e53)) (q (w 0x1dac0ed86df0303 0x10ec08082030ad2 0x1943c880470f6a 0x77c50d456991be) (w 0x143c45c85450626 0x220c1a143138202 0x15140b3815f09de 0x1b7e08083c71026))) (q (q (w 0x22e40af8ee712dd 0x40445586df8dbe 0xdc42968a968e53 0x3af45e2847706ae) (w 0x2f543b58f5d163a 0x77c0ed88b90fae 0xd5e455889911b2 0x6641aa82ab0709)) (q (w 0xf1c75e852b0326 0x390a1aac03f0fae 0x1ca41aa88b90a8a 0x15a4417831306ae) (w 0x11c3da81010876 0x22ac032879111c2 0x1f5a023c8df04ba 0xd562a288b90386))))) (q (q (q (q (w 0x6bc36f43579c86 0x22ac1ab83130202 0x8fc04b876a8627 0x1943c882030626) (w 0x8fe02388df04ba 0xc4e3da81b50fad 0x60211fc047047e 0xc4c08081af0406)) (q (w 0x64c4f781988303 0xf1c0c0803f042a 0xd541898101035e 0x6fc3eb403f8626) (w 0x8fc01f80950ed6 0xfe0328791008e 0x2e42021c043164d 0x11e1a0886112de))) (q (q (w 0x21220c0c1eb1941 0x11c0c080e5126e 0x21dc10181eb0086 0x10e0328791007e) (w 0x27c2023cde50651 0x21241f187b50202 0x23841a080431172 0x1e4446f825d1156)) (q (w 0x10e01f887700ca 0x88456041818436 0x34945ae8a990ab2 0xc6470c8aaf1cfe) (w 0x21841f18937060e 0xe40ae833d1092 0x80c46c8181004e 0xfc43b80650f22)))) (q (q (q (w 0x143c4708043105e 0x97445588df1172 0x4041f187b48333 0x97445588e11092) (w 0x8fe032879111be 0x59a189c3231491 0xe41898861067a 0x21dc03287910302)) (q (w 0x66412e823f007e 0x2dba0c0c8b9047e 0x6bc0ee87b517aa 0x238445c850f0302) (w 0x1e4446f825d1156 0xfe01f887700ca 0x15143da83791ed9 0x2124470821b1c86))) (q (q (w 0x2ac201fc043007e 0x24d429e84e91552 0x19f448a808709b2 0x10e0f580fb0e5a) (w 0x196084880d12dd 0xc1c11381250655 0x178c467806518d2 0x2ac425a87d71356)) (q (w 0x136449a8bd10a7a 0x50c2c3867d122a 0x10c0f583c7105e 0x72c1ea40439092) (w 0x20ba0c0c37300cb 0x358440e4199986e 0x86e4628b5b1eb2 0x2384417884906da)))))))) (q (q (q (q (q (q (q (w 0x2ca211fc04310ee 0xb6c1e7807d0712 0xc24185886112de 0x66469582090c86) (w 0xc8418d89790096 0x2a041b6872d0f6a 0x39442480fb0202 0x23840218877047e)) (q (w 0x20bc0a1889911b2 0x1ed42fb88c48087 0x20bc07288490202 0x238410d882e8097) (w 0x2122025c04b1092 0x12e470804b06da 0x12b203ec33d190d 0x12c43b81eb0cfa))) (q (q (w 0x1eba021c0431156 0x102c60b404b8852 0x181c20b89128333 0x8342718eac8437) (w 0x28a211fc5b10c8e 0xa64190425d8202 0xdcc70543138536 0xd5e0df8c3886ab)) (q (w 0x37aa1c2c67715f1 0x36943bb43e38c06 0x1e6c0f587bd01ca 0x103c574893509de) (w 0x3d5c6e1443b8a86 0x29cc793836f031a 0x63c3de85a30f36 0x6bc41e809f01ca)))) (q (q (q (w 0x103c49a849109de 0x211c40a88330a86 0x20d44228d990876 0x176430384731082) (w 0x18d4309883f0c72 0x4d4083409f89aa 0x13bc3db850b0f46 0x636207854319de)) (q (w 0x152a0c7c1310a15 0x196a21dc45f08d2 0x13843258521030a 0x14d467287070b1a) (w 0x2ce42118018895b 0x12ac2428d808ad3 0x14f46c044ab8a46 0x3fc0af46df8996))) (q (q (w 0x1ca616b80be81ff 0x23be09a81310f45 0x24426484b313cd 0x132600981068967) (w 0x3602495c1e116e9 0x26aa49fc4cb09aa 0x144c0c8496f9c4a 0x7b43bb87530f7a)) (q (w 0x15342cf419183d6 0x18bc3038847170a 0x34542958934937b 0x64426c89bd0bf2) (w 0x26f64228847102a 0xc046d686071709 0x211c4de87bd0ad6 0x9b417a821c937b))))) (q (q (q (q (w 0x344c3d1806904de 0x26c4a98d1f02ca 0x161c1e385130eee 0x26f633e89bc93df) (w 0x18be31782f30c41 0x37b24f8c30d1319 0x52a501c1dd1506 0x18bc31c4a1b81ca)) (q (w 0x289e12785b08c5f 0xe041c186171369 0x15140808e288707 0x265a514c38104ba) (w 0x29cc0324997837e 0x103c6c040658f36 0x10bc0258a0f1487 0x74c0a9442f9c66))) (q (q (w 0x2643bb87530a2a 0x4245b0806f0136 0x33ac4774a499246 0x1ddc28a85909497) (w 0x1d4c3de81c11496 0x292425e84dd0956 0x380c56d89230a9a 0x10bc41d4a499c66)) (q (w 0x3a0c284442f9492 0x1ca625c87289493 0x1b7a540c44109dd 0x19e441946df890a) (w 0x164c42481c317fe 0x2edc41887bd11f6 0x20cc0ea85929507 0x2aa633c8bfe952f)))) (q (q (q (w 0x1e6c0e48a830eed 0x1412541c52b0a82 0x164a254c4ab0952 0x12f42548d811506) (w 0x20ec24284ab0a56 0x1ef2254c84709b2 0x12f425488391786 0x12a626c883b0a56)) (q (w 0x12a42878adb1071 0x12a625584d91076 0x2052541c48517f5 0x9243038e971e4e) (w 0x1a6c33c82830cda 0x2392559c83f0fbe 0x157c2c74ac594e6 0x2b144198ab31092))) (q (q (w 0x20fc3de883d0b46 0x105c3cd8bb71062 0x12ac29584bd0856 0x13743a981cd0952) (w 0x2a0c2a0879b108e 0x143c3bb88390a0a 0x20ea0e6c4ab0a2a 0x164a0e6c1cd0dbe)) (q (w 0x13643a9883b0382 0x7343de84bd09ba 0x2a5a0e6c8450a56 0x157c3de44a98a2a) (w 0x1b7e2f48c208957 0x19a2541caa11729 0x164254bc55f0736 0x141a550c55f037a)))))) (q (q (q (q (q (w 0x117c6024ab38ad2 0x13742f48c509633 0x2ca610f81f8964f 0x287259ccda90c6d) (w 0x6f43de4b5b956a 0x2e461828ccc96eb 0x2e12307c60f0ccd 0x24241a586570db2)) (q (w 0x27aa1a5c64911d6 0x7342cd46d98a6a 0x3646474b958b3e 0x19e4310451f8a3e) (w 0x142a5d4c6330c72 0x4e419b4bc38862 0xc1433e8d2897bb 0x38c293856897f7))) (q (q (w 0x1f7c525818f0a12 0x211a5ffc4ef081e 0x2d44602c83111da 0x306e623854d0f7a) (w 0x3944228515029d 0x111c0de81cd09de 0x3a0c788840f1076 0x1ef46238c1b1092)) (q (w 0x1ddc4a4810900be 0x4d428549498856 0x15a24a4c42b1292 0xe6c4754c1b9ee6) (w 0x30d604888ee9843 0x20f428585a31479 0x248c40a883f044e 0x20c42178c350136)))) (q (q (q (w 0x20cc1738064947b 0x28842b4833d0a92 0x28f45db8a110a46 0x211c40a80fb17fe) (w 0x26c04889230f46 0x21143ef89491e72 0x2b143cd4a3d986a 0x15e433d8b94958b)) (q (w 0x79c18280d297ff 0x2a8c36f8814986b 0x105c214883f0b46 0x104c0e6883d088e) (w 0x20c4422842f1496 0x1b7e51e88ef026e 0x2b2c576893d0f35 0x196c32b82a30d86))) (q (q (w 0x1cdc364864b0a5a 0x184642088350c22 0x12642c7852b0589 0x11cc0af81af0c22) (w 0x3ec4a487a28c23 0xb0c42386110206 0x10bc51e891303f2 0x291c41d86611492)) (q (w 0x142c20b85090a9a 0x10a441f46118dbe 0x20f436f850b0c22 0x184460288488c23) (w 0x1b7c284854d0f7a 0x24f62a68c2091df 0x58c08189490811 0x1f7c419833d1a5a))))) (q (q (q (q (w 0x1b7e36f850b147a 0x1b7c3de893d1091 0x18444778bb7108e 0x41472e4611908a) (w 0x15244e3879a8dbf 0x1ef2477c5150a56 0x1ddc28a893d984a 0x14ac2a688450c22)) (q (w 0x28f62a18d80938f 0x148c4e3883b0aee 0x15cc2bb8a42938f 0x16d2521c9c709de) (w 0x24e42fe8659053e 0x163447e8b130a5a 0xb1c3de81bd0742 0x20ec28a88eb170a))) (q (q (w 0x211c41e86491486 0x15344e384ef0816 0x18443bb8841106a 0x1ef22dac845085e) (w 0x1e8c66a8831191a 0x18443bb89490826 0xd2a4e3c83b0b6a 0x157c612434b8392)) (q (w 0x13bc29587bd1487 0x1ddc41d8515138e 0x19924e3c8450c22 0x3c946c04a499a22) (w 0x11b24e3c9c70a7a 0x15a4209852901c2 0x14142848c471497 0x16d43ef89c709de)))) (q (q (q (w 0x23ba162c2c50b6b 0x12ae2a1883b0956 0x18443bb85b5058a 0x12ac3bb42c5908a) (w 0x1b7a255c8450c22 0x23be3cd85b59292 0x7541a549c78a6a 0xeaa1a5c5150b1a)) (q (w 0xb1c58a893906e2 0x1b9c3248667170a 0x271c1a54c058e06 0xb1442085090a9a) (w 0x211441d86110eee 0x2ca419c49c7908e 0xe241d388311653 0x14242a687bd11d6))) (q (q (w 0x634423883f082e 0x271c41e8923099e 0xb144778183108a 0x20fc50e8912938f) (w 0x14c41b3837b082e 0x345432c818d16c2 0x192426a84910bf2 0x11401e8037108e)) (q (w 0x20f42da879b1d5e 0x21142178611106a 0xb144e384ab08e6 0x18445ba8776831b) (w 0xd2e29a834a86cf 0x20ec28a8367029d 0x1ddc4e38109031a 0xb1407288450c22))))))) (q (q (q (q (q (q (w 0xd9e2da82c4831b 0x53a1bdc01b0991 0x14543cd81c9155a 0xd9c42280e50eee) (w 0x211a255c611058a 0x1e6c255854d0696 0x18443bb884106ce 0x15dc6c0434b908a)) (q (w 0x11467643678ae6 0x15a448684c51d5e 0xb1430887df1b02 0x60c0c6834b1076) (w 0xdcc53287bc808b 0x165c0d7867d1066 0x14f40c683670b32 0x211c1a5883b008a))) (q (q (w 0x23bc1a5883b09b2 0x2ffc4244045858a 0x2dd441d418d808a 0x18443bb81af031a) (w 0x1e6c29a8846831b 0x15e433d891a858b 0x292a1a5c0451092 0x141436f84ef081e)) (q (w 0xd9e3ef85091292 0x252420786df09dd 0xb141b38e830957 0x114424834b1076) (w 0x12ac16244c98a56 0x15e441d8e830a56 0x24e2162c0451092 0x12ae57d8b8d0fba)))) (q (q (q (w 0x16d629582c506cd 0xf441c48da90ce9 0x20fc36fc83d14e6 0x141420b8adb108e) (w 0x10bc2da879b038e 0x132441982c5108a 0x11442486110eee 0x21241b386de858b)) (q (w 0x2b6c41f8847008a 0x14f451e45b5885e 0x20cc0e385b48dbf 0x1b7c1b3834b0f36) (w 0x18443bb85151076 0x212447b8505082e 0x248a1a5c845008a 0x32ca1b3c4131e5e))) (q (q (w 0x23be2d18aef03fa 0x32f24a4c0f11ea9 0x27ec2c849c7892a 0xac49b49fb8aae) (w 0x1e9251ec9dd01e2 0x20e4525c78101de 0x2c541638d54955b 0x158463988eb0c1e)) (q (w 0xb42064b158c92 0x13e43208d8696c3 0x4443434bff89fe 0xe34345410b8216) (w 0x15144cc4c25872e 0xc1c59a41e383c6 0x10c44594c51844e 0x22ce0dd87928863))))) (q (q (q (q (w 0x31763af81bf0f91 0xaf425185191329 0x2afc1e786670cca 0x24243248ba708fe) (w 0x40c2334c7386da 0x150c6c24c8781f6 0xb9c0c04ca18a7a 0x101c2f1844a996b)) (q (w 0x11e449c4cbb8812 0xf541e8865f0572 0x276a65ecbcd15da 0x326a4edc05300a2) (w 0x24143ef4c9b81de 0x3a543ff4ccd8226 0x19846668ce38ff6 0xed43f187b90712))) (q (q (w 0x304c3f347e38772 0x1f9c4078f4d0916 0x7e45f489129827 0xca46d9832a97d3) (w 0x2e7e19d8b9e999b 0x19d264bcc971065 0x196231dc63b1876 0x30ee1b883cf053a)) (q (w 0x33b647582c71709 0x340e29e854310fd 0x253a684c1371ea5 0x150c758494f876e) (w 0x29a633e8a689a53 0x1f2695c1351d71 0x144474e407d8266 0x2cf62f78b3c9ac3)))) (q (q (q (w 0x3d1a6bbc4711aed 0x3a471f4da58bba 0x36f613d8f3e9b53 0xc42514c1e51451) (w 0x36f4651431187fe 0x36f65618f329947 0x30120fec5db03f9 0x2b0c65e4c05960a)) (q (w 0x23be2ed88ee997b 0x34c06582cd017d 0x370e77987cc859b 0x371e46685db1185) (w 0x9a26e8c4d90709 0x3c0a6f2c3010676 0x2f426f6c38102f2 0x382e33e8e0783d6))) (q (q (w 0x24d270ec6771d51 0x38960f58e0b0a46 0x19c2714c37115c9 0x304c4a84e2f92a2) (w 0x2ecc1c24c138fc6 0x38fe0b7864e870b 0x1cfc22e85610c1d 0xa844ce4b0b9616)) (q (w 0x1d02721c3771aae 0x22ba72ec409177a 0x196a73cc8ad182e 0x1242741c64b0a32) (w 0x952057c0af0c06 0x4d43bf425595ce 0x149427d4ae78262 0xf62292c11b1392)))))) (q (q (q (q (q (w 0x125c5c243d9893a 0x4ec19c44998932 0xcac56f8a269d2b 0x1494322864101b2) (w 0x2702292c0750236 0x276c014814f1a4a 0x14d42ac81bd02a6 0x10e0218790944f)) (q (w 0x91a74ecc430fa9 0x140c50c83370b92 0x1f543f788748b93 0x3fe04880fe9433) (w 0x1722244c4890351 0x172628588bf0506 0x23e2754c54517dd 0x1da247cc5df044e))) (q (q (w 0x16f44934ead83a6 0x3260648b568b7b 0xfe213cc09304f1 0x482758c3010682) (w 0x28cc6a341219726 0x3b260978d469d73 0x217a773c5e30865 0x13c4ed4ec99d92)) (q (w 0x2674743893693b7 0x2be633c8af89e2b 0x213278fcefb088d 0xe4c1ab484d826a) (w 0x1a340738d6c9e4f 0x39e0e38a8d06be 0x5521afc5db15f5 0x2122546c14f1daa)))) (q (q (q (w 0x14544224d6d808a 0x2fa45c68d549dab 0x141441f8417107a 0x16342a6849715b6) (w 0x10bc2548bcd15da 0x21041628045108a 0x12a676a81d5078e 0x20e45e6c6ef0f79)) (q (w 0x25147754d558952 0x1ef276ac7df1062 0x33ac4a18ed516e6 0x143c423852b0a6a) (w 0x1ef276ac8150136 0x3b562878ed51d7a 0x99a0e6c1cd1501 0x19e441d88331abe))) (q (q (w 0x8a44b7868d0cee 0x83410388351082 0xc8c5bc883f0e32 0x3c2c12c4719902a) (w 0x229441982e706ae 0x1c644188a7d0f7a 0x102c20784430872 0x1bc308883909de)) (q (w 0x20f406a88151e72 0x734422809b1c06 0x24404387a301f6 0x20ec2878ebc8887) (w 0x20cc17380650a8a 0x20c453e87bd114a 0x3ce43088839108e 0x211404d8091102a))))) (q (q (q (q (w 0x2d0a032c4430a56 0x306412c883f043e 0x8341f2425980de 0x95c11486e516b2) (w 0x178c57c43e5844e 0xb7441983e5107e 0x20e441a82d905ce 0x19412c86610c22)) (q (w 0x3ec41e8e03039a 0x3ce440a87a301aa 0x1bc04d8091010e 0x3c9c3de4065908a) (w 0x9660808166839b 0x1ef43a98ac503b6 0x211c4198343039a 0x736191824b00ca))) (q (q (w 0xf96159848f0c09 0x14142cb84230dbd 0x136402288490af2 0x5b432744438cfa) (w 0x33b451585fb143a 0x21243248d15170a 0x1ef456584930af6 0x1e6c29586df0a9a)) (q (w 0x6445748935172a 0x210433e84431072 0x17a440a8847106a 0x123e2f1883f108a) (w 0x193e2fe8d431aad 0x20e2372c55719d9 0x143c3bb87198c22 0x153449e496f8a2a)))) (q (q (q (w 0x259e4b3873e927b 0x1c0c39e8be91675 0x196c32b82a308f2 0x10bc02288351082) (w 0xee455e88309503 0x2a0431f863b0712 0x20fc20b87bd0aa6 0x164c24b8adb0a0a)) (q (w 0x13244b7893d0b1a 0x21243088777085e 0x211c422818d008a 0x24547138b94831b) (w 0x27cc40a442f8cee 0x29cc2078d7d0993 0x15d42bd8d81108e 0x1d4c4a981df035e))) (q (q (w 0x246a2a9c83b03d2 0x14ac76f493d8cee 0x2a060dd87bc93e7 0x2f0220ac41509dd) (w 0x12c44d542d585aa 0x2dde0498b7696b3 0x2de622f86191355 0x3a5cac6110eed)) (q (w 0x8545d74d7d872a 0x389e3ee8d56975f 0x1cf42ab86490c1d 0x20d44208b130e06) (w 0x14cc29686490b6e 0x16344228513108e 0x2dd42ab88450a26 0x29cc485473d9092))))))))) (q (q (q (q (q (q (q (q (w 0x1ef2485c8330f36 0x8ec739833b1b8a 0x64449a4b75908e 0x211441d88150cfa) (w 0x2dd64228b751ce2 0x20ec5ba86150dbd 0x20e239ec8490e7a 0x212439e8b75808a)) (q (w 0x1ef25cacb950e7b 0x211c4248dc594ae 0x3ec4dc87a29ce3 0x1ddc19e8a7d183a) (w 0x254c19e8d1f0e7a 0x2e5441c8e711066 0x347e41d873d0eee 0x20e42ab893b11d5))) (q (q (w 0x212430888471a3e 0x39c639e8777067a 0x25c464a841b1679 0xea427186c70d0e) (w 0x21044758c410742 0x106e4228557106a 0x17f410386410b5d 0x20f4701841b1882)) (q (w 0x42453e80270f7a 0x155c12585b71ce2 0x211c4248d1f1072 0x211439e87770c22) (w 0x20cc4ff87bc840f 0x20e44238649040e 0x1cf43bb88490c22 0xccc1c488ea840f)))) (q (q (q (w 0xc8c4a287190aae 0x205411d873d0eee 0x106e4238849040e 0x205439e86810eed) (w 0x295c4194681840e 0x23c08187bd17a6 0x20e4423868114fa 0x212420d883b172a)) (q (w 0xc8c1038945102a 0x2e6a103c73d0eee 0x6ec64b83d300de 0x1ef428988330712) (w 0x4e441c8a3f1b6e 0x2ebc53e87a30eee 0x4242f385a51c7a 0x81c42287df12c6))) (q (q (w 0x151441d441b8476 0x20e40cb852b1d7a 0x169453986a68b4b 0x210413582ad0556) (w 0xa5c2f3824b106a 0xa458e8c9700de 0x144c41981bb108e 0x1a1a340c8451072)) (q (w 0xf4c3a98d0500e2 0xa434082d905ee 0x1ef428981bb192e 0x4e406e80e11072) (w 0x8ec41a88410212 0x92c19189450eee 0x211420d833b1066 0x32fa038c0d5052e))))) (q (q (q (q (w 0x5a40d280c1009a 0xab415580e50b4a 0x9ac4858029029e 0x54c1e9806f05b2) (w 0x92c41a88391c9e 0x6ec1c488470bce 0x10a4790404d9066 0x20e4289804c8183)) (q (w 0x1c419c87bd0182 0x8ec103884501aa 0x106c4a287770676 0x1362f3824b0646) (w 0x81c11d842d12bd 0x20ec791883880e3 0x30642285150a26 0x1e8c10a80931b41))) (q (q (w 0x1f7c143804d00e2 0x13fc41c404d8476 0x25342a68503082e 0x25143bb80c1006a) (w 0x42412583230836 0x254411d85e70672 0x184c10387df009a 0xa44e0404d840e)) (q (w 0xbde5d1820680e3 0x7542a68f191075 0x144c08c8e1509fe 0x2704726441b908a) (w 0x16964228839106a 0x137431985f90a39 0x27f43a982d9168a 0x210434685a5196a)))) (q (q (q (w 0x211c2f18613106a 0x14760268815040e 0x1e41068d0104ad 0x105c526841b0a3a) (w 0x1ddc1a4851305ee 0x20542f083c7040e 0x1e602688451072 0x12f426c8bc51075)) (q (w 0x38c293867485ef 0x29f43d18d8101f6 0xbdc2278413081e 0x1ef45d18425085a) (w 0x81c30985e300ca 0x19ca032c0791072 0x20ec33b842f0aa6 0xbdc4b7806485ef))) (q (q (w 0x81c309884500f2 0x194789883280cb 0x81a032c83d040e 0x1d4a032c065161e) (w 0x180c04f82fd06ae 0x19dc78c857b1b02 0x5d203cc8391c3a 0x126c0d681ab023e)) (q (w 0x1b2c29686af15b2 0x16345e28ccb08ee 0xf4c17382db163a 0x20ec4b781c30ab2) (w 0x2c3c41c884700f2 0x205414b88351082 0x304c41987bd108a 0x13403283890772)))))) (q (q (q (q (q (w 0x2cdc522404d840e 0x20e46e2884680cb 0x32447064079808a 0x102c58e84aa813f) (w 0x271c4a184ef107a 0x332c23b852b0a5a 0x20d44208ebd178a 0x1564422884712de)) (q (w 0x5d60e186111072 0x1ef40ba85df1da9 0x21143bb86111072 0x1c20bac04d107e) (w 0xa3c20e8ab71996 0x75447a8559022a 0x1c4254883880e3 0x25bc41f8847106a))) (q (q (w 0x32f42c94071908a 0x81e29a83730357 0x5d402680710f79 0x6bc21740719076) (w 0xe2433b867082eb 0x29cc0ba82f787a2 0x1534423893d0a8a 0x5d603c884900e2)) (q (w 0x29cc1f785e90991 0x6bc0ef87530dbe 0x19dc2178c9f127a 0x21242178553108e) (w 0xbf6038858700f2 0x144c41c85790695 0x211417e877706af 0x106e03880791092)))) (q (q (q (w 0x211479286df0b69 0x1ef40dd8505082e 0x1c403c88490af2 0x29cc17b449b8eee) (w 0x211c49e8a810a8a 0x1ddc03880791092 0x12ae0148d8285ef 0x4542b1847309fe)) (q (w 0x15ec3de8d810376 0x20e455b82f70aea 0x20fc42087770936 0x1c403c8849009a) (w 0x1c617e841b02ea 0x1dda0bac0791091 0x216c3cd42f799e6 0x1ddc343833d095a))) (q (q (w 0x13ec0848115023e 0x20fc41a884111d2 0x25bc0388833009a 0x47e42288470ab2) (w 0x66c544865506a1 0x25c40fc858b033a 0x8fc6c189c715e6 0x191431e84e109c6)) (q (w 0x17ec2fe820d023e 0x168c114835f16ae 0x20d4420840b107a 0x177c423855912de) (w 0x47e422804d107e 0x42410f88430eed 0x25c40fc88f51092 0x20fc42284190ab6))))) (q (q (q (q (w 0x15640388833009a 0x212453e88428337 0x24e46418ab50eee 0x17f410f822305da) (w 0x9c2d7825704b6 0x1ff401680330daa 0x210411f870315be 0x25bc0388833106a)) (q (w 0x190432285df0ab2 0x20fc11484e309c2 0x211c31e819b009a 0x11d42c5419b908a) (w 0x15644b7819b0a66 0x13441f85df108e 0x11e432b419b908a 0x3c22106c5330b16))) (q (q (w 0x7040db833d1e72 0x1bbc2c68777035e 0x21144b780711066 0x66c41e42238ab2) (w 0x66c4f982f68337 0x47c11185350f36 0x2114423855912de 0x45455b84aa823f)) (q (w 0x66e2ac81bd11ea 0x66c3bb81dd1dd1 0x14cc29685350f36 0x47c40a833b0446) (w 0x20cc026883f1082 0x2114423896f00e2 0x1340c68838809b 0x1363de80711066)))) (q (q (q (w 0x196434d863d18f1 0x18e408a85f90562 0x7ac49f835b0eee 0x21243508f1d1602) (w 0x1ef42f489bd13de 0x211c3ef833b0602 0x1c4419867d108a 0x10ba08fc04d1076)) (q (w 0x20ec03888330322 0x47c40a8845009a 0x26f4247883c823f 0x1c4419811f1092) (w 0x2dd408fc04d1076 0x18646948d808323 0x20e42bc83b90ce6 0x6444248f1d023e))) (q (q (w 0x20ec03888330cfa 0x45427f404d809a 0x47e1c8868a80e3 0x646016803304b5) (w 0x105c41f821f12bd 0x156427f894117e6 0x21144b78831024a 0x63441c87bd009a)) (q (w 0x88e42488151076 0x89c20b895f107d 0x27045ae8a4d043e 0x39c08d8c7b0052) (w 0x75425489d11072 0x88c41981cd0eee 0x25bc41a88411092 0x2054418883b108a))))))) (q (q (q (q (q (q (w 0x27e441840e7809a 0x20ec07381cd809a 0x73442340e7908e 0x19e475841cd9076) (w 0x20ec5e687768447 0x8fc51387bc847f 0x20c441a87770236 0x2114423896f009a)) (q (w 0x19e4177423f9076 0xbde5b9883285df 0x20c43ef87bd05de 0x2124073896f009a) (w 0x14d43cd823f039a 0xbf642288471076 0x1e6a103c1cf040d 0x25bc3ef82ef13d6))) (q (q (w 0x21140e6884901ce 0x20ec3de82fd047e 0x13441887bd05ee 0x39e41d884512de) (w 0x20e41628d55108d 0x1ddc41d883301ce 0x39c41c883b031a 0xc042f28af8831b)) (q (w 0x20e4308818c839b 0x63621780e781ce 0x77c3de8ac5108d 0x39c0268831031a) (w 0x20ca0bac83302ea 0x316c41c407980f2 0x134418854d0af2 0x39c78c823f81ce)))) (q (q (q (w 0x1e442481750eee 0x20c41c987bc858b 0x30416242ef809a 0x5d43bb883305de) (w 0x1ef2060c0791092 0x20c4113877713aa 0x2054060883f009a 0x38a2060c1751066)) (q (w 0xe2447981130376 0x20d442086710f7a 0x5d43bb804d1062 0x20cc07385790cee) (w 0x39c2bc834b108e 0x246c2078d4e858b 0x1b7c26c85e9187a 0x19dc0608619058a))) (q (q (w 0x352c3a942c581ce 0x1ddc6d68b2705b2 0x19dc17780c102ea 0xb1641982c501ce) (w 0x17d454f42f79ada 0x144c08d884714a6 0x13441888451072 0xb14424839505ee)) (q (w 0x1344198831107e 0xf4a162c1750eee 0x18dc3de82d90376 0x3874309893f05de) (w 0x179403c88490cee 0x5d43bb80c1058a 0x211203cc0e71066 0x39a060c0e706ae))))) (q (q (q (q (w 0x15ec33641758886 0x19f436f8619058b 0x29da177c0e700f2 0xbde07380790cfa) (w 0xbf60738c2b00f1 0x360c6d985251079 0x1a1427084730d76 0x2fcc27f84fb1b02)) (q (w 0x15342ba823f1a4a 0x54c01489db05fa 0x39c41a8841029e 0x20e408d82ef05ee) (w 0x2124060807902ea 0x24d2060c04d1062 0x39c33e80c1035e 0x306424807905de))) (q (q (w 0x15d46c087711c65 0xbbc17b80c1127a 0x1e442480e70fbe 0x377c41840c1908a) (w 0x2dd40608845009a 0x28943de40c18182 0x13441880451072 0x254c0c68849108e)) (q (w 0x39c2c38079078e 0x15a2022c0c10eee 0x3444345404d88e2 0x1804569872f12b6) (w 0x222a03cc5a3063e 0x2ad423b85910536 0x299454b8ad112b6 0x3061cd81c307a6)))) (q (q (q (w 0x1f1a073c22104a9 0x1f1a0bac389157a 0xfe20c6c3891386 0x306211fc33d1462) (w 0x95616c8305139e 0x14f4177c5751239 0x13642f1838485ef 0xd2e26c8db885fb)) (q (w 0x25e21abc47b1375 0x1fcc1c08045155a 0x2d221c2c35b0286 0x2d2220dc5750af6) (w 0x166c2cf853d0996 0x4345cb442f922a 0x3d447a5801e8887 0x123e4b487d488f7))) (q (q (w 0x123a24dc0310ff9 0x12a6454848f8a26 0x57c0b080950685 0xf1c0d781bf0ec2) (w 0x424089878507a2 0x25e407283930646 0x12ae18383930652 0x3d454c839119f9)) (q (w 0x84c35c86b70d46 0x39b409444ad805e 0xdb425587ca8993 0x10a41b3844a8957) (w 0x14761d18dd886cf 0x2f0a292c5430829 0xc3c4f84553826a 0x155c1ef8edc861f)))))) (q (q (q (q (q (w 0x16d603d8ad48b4b 0xe0a189c31315a9 0x51c12b438387ce 0x43408b88ff126e) (w 0x89c4c5880d073e 0x23ac1068c4487cf 0xb222f3c6491c86 0xb04305822b137e)) (q (w 0x28f454545f5874a 0x8ac55582c88c23 0xb061d282c10c16 0x3c41d7836512f1) (w 0x1c0c6c1819b0dce 0x18f42708419041a 0x33c427d8ab712e2 0xc1c08d832b0456))) (q (q (w 0x86610582188593 0x195e0f285450b35 0x14ac32a8ea509dd 0xcac15f8dee8d03) (w 0x1422342c307120a 0x274c27746a38afa 0x111235cc543081e 0x1f8c1ac46df884e)) (q (w 0x14d44c846e7852a 0x322a38ccc2906f2 0x11dc24a80530336 0x15645e588f50b22) (w 0x6f428a802902a6 0x1d4e27085208e7b 0x111a3bbc30b19f1 0x18123cdc06d00c2)))) (q (q (q (w 0x17a45e48b7704f2 0x136433e833b0602 0x1e8e2bc8e2e84f3 0x646e080370a49) (w 0x22fc2bb85730a06 0x205624686048f7b 0x2f2431a85e305a9 0xb5626c867d07d6)) (q (w 0x20c62f1842916f9 0x136479286210c6d 0x18844b08a0a9067 0x108c2bb84ba906b) (w 0x15cc29e85968977 0x18d430184bb0032 0xee41db80bd106a 0x1a240f683e11b62))) (q (q (w 0x5c33e80131472 0x20e613c84d91062 0xac441ac8350c69 0x19f46d883b707ae) (w 0xbcc5e043d789b2 0x19f416a83f89077 0x20543de891a85ab 0xb523dec67d0562)) (q (w 0x1a243de83d71076 0x13644188a15002e 0x20e216ac67d04f2 0x5c50a82d507ae) (w 0x18d216ac4d91062 0x16843108019091a 0xf6c1ee890d1ee6 0x20c433e832f076e))))) (q (q (q (q (w 0x12ec7b843d789b2 0x123467081ed017a 0x1db205ec013102a 0xde46ab47bd86f2) (w 0x180c1ac82949073 0x7941f4801902fa 0x246c5e785a10ae6 0x5c00a8623017a)) (q (w 0x136416a83d70cfa 0x20c433e8833106a 0x151c00c40bd89b2 0x79429f8a2f0b42) (w 0x34a47b8417d8cfa 0x23121acc67d0b2a 0xfa6716882f0eb6 0x1d6a2cac75b1185))) (q (q (w 0x149401e84910bf2 0x20b43d988c301de 0x188e71684110f1e 0x20e43cc875b0f51) (w 0x20ce71683e987d2 0x149241ac0e50a49 0x20cc2fc8491007a 0x20c42088623106a)) (q (w 0x3bc3ad452589b2 0x1e443da882f118a 0x15cc29280188c47 0xcf413c83591236) (w 0x5f452883f7008a 0xf5c33e80bd09b2 0x150c00c40bd85aa 0xfb42cf85a10ae6)))) (q (q (q (w 0x136479282d5017a 0x34a400c40bd8cfa 0x3c9405e85791e3a 0xbec1f140bd8cfa) (w 0x6a47738dc082fb 0x104422f80130122 0x16143b8843285ab 0x118c694854319de)) (q (w 0x5c26c867d08be 0x621acc0bd0026 0x19f41dc8f1d181e 0xdc2f181a887af) (w 0x14f467784ef0866 0x104c00984d90032 0x149621287ae8823 0xf861f083ed178d))) (q (q (w 0x4543118d150fa9 0x22aa311c5131e52 0x1e423d7c8a91a2a 0x1ebc311878f1a2a) (w 0xabc02480e5008a 0x10fc2fc83e50c0a 0xf8431b86350bb2 0x246c0f6852b1412)) (q (w 0x2eb42588e0b0b3e 0xf5c00984d90cfa 0x104429282791d52 0x5b43a940498826) (w 0xe841d485fb1272 0x19244758d151456 0x1e143b78c690ad6 0x1e3c3c487810eda)))))))) (q (q (q (q (q (q (w 0x336c3a4443f8012 0x12c608a8f0102a6 0x2424292c3790089 0x1e4c3eb87d50c47) (w 0x1d4e03785130962 0x22a43d286231155 0x28243a9843e8f5f 0xdc2c38323078e)) (q (w 0x111c29580910f5e 0x124c0248cef011a 0x136475484130822 0x148c2d0404987ae) (w 0xd6402443d78b3e 0x368c0224049817a 0xd6628987c5017b 0xd6462c81eb047d))) (q (q (w 0x36ac17e84070696 0x303c238801f0046 0xd2e33e83b91e3a 0x1f121acc5851c15) (w 0xd6462c85131e02 0x101c204844700de 0x11c400f80231b56 0xd66574834b09b2)) (q (w 0x144c780837917e9 0x34542fc8bfa8823 0x144c3c987b50962 0x10fc2088044887f) (w 0x1f5405e87b28823 0x1364223806f0822 0x24d4295851315d2 0x12d425784e70cfa)))) (q (q (q (w 0x136433e89350b3e 0x10fe2898e508823 0x1d2408a8cf70f31 0x10fc02280ef1afe) (w 0x12c60d785130bd2 0x35fc3a48115136d 0x1d260d785130f32 0x1d2402280ef087d)) (q (w 0x161c57481ed035e 0x1d4e273891a887f 0x36b46ff84b5187a 0x161c258843f0602) (w 0xd6457484d90cfa 0x2ba41a5841103da 0x17f43c2441186b2 0x196c29b85311272))) (q (q (w 0x355c47583a90742 0x149432487890012 0x24643c7876d0ad6 0x124c574858703d6) (w 0xcf43de8044887f 0xe2432d835b07ea 0x3072292c64911d6 0x3b2419e89b9190e)) (q (w 0x1534292878f101e 0x10fc49a859f0a56 0x136433e83230086 0xd7c3c2404395d2) (w 0x30f42fc87870816 0x29a46d68d991bfe 0x104402183010bd2 0xd2c26c867d06b2))))) (q (q (q (q (w 0x8ec6f2404395d2 0x181414182af0c42 0xc042f48dad1b32 0x172c52043598cfa) (w 0x20e43b642418482 0x1d22208c78f0f22 0x1044289814f01de 0x6a427680e30212)) (q (w 0x10b4236809d008a 0x17e430282850ba6 0xf5c0d78ae90b0e 0x26ac120891b0a4e) (w 0x14f4722846906b2 0x90626c867d1c4a 0xfb47818a0516e1 0xd2c1208bc907d6))) (q (q (w 0x13641eb8e2515d2 0x19f429e891b0a4e 0x18bc14186048483 0x19f44d582410c42) (w 0x11a4574834b09b2 0x1b6c05084808483 0x287429b83570bf6 0xe843278b850143)) (q (w 0x1e1c32488eb0b46 0x1e443b687850e8e 0x12c4004876f0f1e 0x153412085d90bc6) (w 0x14f41eb891b1c8a 0xd2c02185171c4a 0x2ba426c867d0b0e 0x178c05088a08087)))) (q (q (q (w 0x35145c286071356 0x3cac03d88eb0742 0x15343e3875d103e 0x391444f83590c92) (w 0x14f43c088ab1236 0x11a428b8e251e3a 0x1e9443c84d90cfa 0x2a12050c8a915d2)) (q (w 0x2bc457d85370a62 0x3d8402242419a2a 0x2ba43d288a90b56 0xd6660b80448697) (w 0x342460e43ed903e 0x7ac19e89b9190e 0x14ac4ba80448823 0x2ba43d2867d126a))) (q (q (w 0x10fe45488ab0c92 0x2282240c4d916b1 0x18444f8e1b07da 0x1114226840b013a) (w 0x104426c867d0902 0x14ac68a40618fe6 0x366425a85f91236 0x19f403083011b5a)) (q (w 0x10fc0f688ab1152 0xfb41a5824080c3 0x178c40f889f1142 0x22ac03085d90bd2) (w 0x1e9443c832304a6 0x1e0424988a915d2 0x303a030c7f30822 0x2845a480610772)))))) (q (q (q (w 0x10e024867d0086 0x4e479784090889 0x101c22240618276 0x3dcc2b4801f0046) (w 0x2842050cf2500c2 0x7a120c1391836 0xd2e09d8f51121a 0xfdc022835b1eb1)) (q (w 0xc144cc83890a56 0x1cb404e88eb03da 0x1c742a68579140e 0x3d0c395871f0812) (w 0x90420385e91cba 0xc8c26c867d0142 0x15cc48d40a18696 0x28479284711a46))) (q (q (w 0x10e024867d0086 0x150c207810709dd 0x286010896d15d2 0x172c31a85f907d1) (w 0x17241f083dd0672 0x1147168a110352 0x118404e80e501ba 0x2d442bc8e4509de)) (w 0x34a42a18915081e 0x28426c867d15d2 0x34b8b6e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17614035657403322253988199937570127876),(2,1491011),(4,548888),(6,828750302635261975),(7,436884902144081949),(8,1805979735667294212),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(20,396334361072549893),(26,9408911456361258516642),(31,17047003262),(32,7674732831760427630725),(33,1013422079297904761),(34,52),(35,2555846072693502838372161886076950),(36,1013416031312453753),(37,127008694264004),(38,981902930092851399),(48,70125630574449525920030852),(50,57430728615626287719702629),(51,13825794191),(56,3468384250458057990169),(60,95044010452833327367622942577706299202300627768410148),(62,7932969247039242313863),(70,114362498031749),(79,1416263395516112242652503687298147957785083948),(80,68010010376618624949706884),(82,7674638256169058181253),(85,62871706577752443885592712),(87,8117504253867792375965),(92,100616455241791),(94,396364598045024281),(96,314468810091798114545074446367),(100,269902364436007042825702227974),(103,62870636653085369849487502),(111,571992890830741529),(115,3837170492802037260324),(118,4464575992129231691817),(123,101165338640517),(127,720662262310944901),(133,14647012049144898576388),(143,117571946960034927953240108),(144,144296839149656702550584573363150118862852),(148,1906764406485414754156016104947716),(159,963853893275656326),(181,36874525164759746403885085),(182,2150128559605231334346751075393563),(185,14499546197790021615643),(186,7896066698359207247897),(190,1153049061714567341),(192,562985690770677777),(196,418865005472260125),(198,64684578469536862205976601),(199,118210788794515),(200,468412297619251205),(204,887265758219247657),(205,2150190462954941789227664126763033),(209,3505277725408720265236),(212,127558449922184),(213,20771155055679036032582681970187141152),(230,1148544912532709545),(241,140752589136017),(250,14647264289761727758386),(251,140202833838287),(252,544992186539229222),(253,544996034964398118),(254,299612623073600807260307791879),(259,309514329593281016402578776093),(262,4612235510914550005837),(265,10773348923201055662084),(267,26599578080277278052573206),(268,2535563674272599466825920662413334),(269,1076469719328677989),(270,11544076420),(273,9408708776784901177497),(276,4464575992130506661895),(279,262460819745340580137078677510),(280,299612320325443395514253123604),(281,10847144912193109417993),(287,633894820470041538923574067353),(288,8302003219251651166355),(289,8781695141205104771240),(290,3247018792682128572423),(291,1035923583082487942),(292,1035927981531652230),(297,7181353014),(298,4340913553536053721442045839876121),(300,828750302903738504),(302,123708212748441),(307,436884902143926289),(314,66526292500535),(316,1013416031312748677),(318,67792777960636872757392821310898847776),(320,1806001728584532012),(324,98531291680769657035685929),(327,3247018805876670799892),(329,8295760570141204126053177307054084),(330,102266259734690),(349,79327204186965461012833467434564999974414723166814212),(352,572013781216280623),(354,1153061708313141455),(356,94295812958372238088659832409040911835305419313946649),(357,1035927981732978822),(358,62871743399174749788635270),(362,1013427577661104261),(375,9408852908469007163545),(379,1148541614736023705),(382,1148544913673560226),(391,262463237633895815541051154436),(392,262466260464953687277568049156),(393,262462633281675482617090310160),(394,31435797993673398306627605),(399,544994935452770340),(421,306289857389603205649433068196404669653095),(422,441397847553171511),(423,101553347930358699658575888),(426,4686035980413466574877),(427,68727664648261),(428,56631627382825),(431,544994935452770372),(435,8560329699924936769672),(439,292758717542432797),(445,85772108734599),(446,571992890360979485),(447,307041168638452088749129302044),(448,869298643609600157),(449,633895426334917409938645205149),(450,64684652643871105590157337),(472,311992928758686608703401328670),(474,1148524020670759074),(480,441403896880578610),(481,139650863194285),(482,139650796011693),(485,1013431975908974737),(491,1153045214363517088),(492,69827377619015),(495,4686035993059998187599),(497,1153049061714428077),(498,1941645),(499,2576128494387962280986937770975257),(503,140203303641295),(510,80273342496835),(515,887298196832829572),(516,896305396087570564),(518,178125984538628),(522,120960037585029),(525,9408852910117939150934),(527,1468220762757849094),(528,1468229558850871302),(535,9445746397715602079830),(536,1044962121572868231),(537,1035945575865442438),(541,123160135065756),(545,144296838723706290810476723457673614516228),(548,1044943978355630216),(558,15053020595190753755202),(560,923326993851793540),(562,563017030409093165),(563,932334193106534532),(565,31435318328795581733175303),(566,986377388634980484),(567,118479379190005248588890142),(568,119860593524899),(570,563007134804615245),(571,436900846807654432),(573,123709488201863),(577,127557107761288),(579,1153052362061488304),(580,77379812758010747136770184),(581,12886237208),(583,4686031507602312454169),(588,69827377635407),(589,32039854985043497856811029),(594,314470018906910242585411444806),(595,1035925232349929606),(596,7895778488878205689881),(597,563004933365227573),(598,144296340689155804304038070802436505927701),(601,7637834838364650610821),(605,8781663607213365256334),(612,1349327129689682042122809008945349451734753284),(621,1013431976714281105),(626,1837518131762454546),(654,16948995741288587545664319651470974980),(655,262472003489930288054682533909),(671,9445746396066401747101),(681,127008022667399),(685,572024229798355023),(689,409875950441062425),(692,981902929958592674),(695,172881887584468717800025651669693069017118),(696,2555846082366163931527589801771038),(714,4575278976217886564372),(722,21104029996760115457125444461397688396),(723,4501496501875354517541),(729,8117035822322813411369),(730,2150093891843337966134717160038409),(734,314467903286725916983751401494),(738,21103604058727170984022080847278866470),(739,544994385696464934),(741,131404995559591),(746,1071984270166843558),(755,172884213733446485517684422509100114829365),(757,869283249305419806),(760,14899929295),(762,4685941425712012869679),(763,3726535066004918345748),(767,1639370194458083372),(768,1639378441399271468),(770,15906472108),(775,13503588686185123004494),(776,982950989995841404960120184855),(778,1892559),(781,77077581158981454863286429),(784,1144045712428351662),(785,69827377725469),(791,633902075611568394063201288385),(797,77077212210552893074104390),(807,4686036001857030864941),(809,37782953708079925550268453),(811,1153045214564720797),(832,366468034397713200557186261033),(833,1148536115432972441),(834,17614360195764928077464281604348329988),(835,1787965337157812228),(836,633894820470041541673427067048),(837,1751958533056086060),(838,1823994134176776196),(839,1842008532686258180),(840,3837377660034230853670),(844,3285261),(845,1148539963723579554),(847,3252501),(848,1148524020133863584),(849,140202431144086),(850,3186967),(851,9683429698535198318474645002675892569377127677956),(853,3219739),(855,3318043),(856,3350817),(857,299611715862578624195939508249),(858,3219749),(859,3252517),(860,8301958119473568489494),(862,3252519),(864,3350823),(865,1769972931565568044),(866,14352044320389790793794),(867,1783483730447679532),(868,14499618272979467206722),(869,1819512527466643500),(870,1842030525603495980),(873,3285297),(875,307041169708493860410606764060),(876,4612122915975593189405),(878,11327819770378119439552339745835395582526547443718),(879,1044949476652384391),(882,572025878663061551),(883,77076142290417460775764122),(884,3350847),(885,2150185501824687082370019671310342),(887,436899747228540953),(888,3252549),(889,1153061707910340784),(890,3318085),(892,3187015),(894,3252551),(895,3318087),(897,14942340130748496445506),(898,1824007332880343058),(899,14610298737421724516418),(900,1787978535861379090),(901,1801492083522560018),(902,3318097),(906,551278537853695001747594760707140239958037),(908,563003283292266521),(909,80273342496875),(910,756685010740740136),(911,80273342496868),(912,262472305979671133941301526556),(914,864771401797632064),(916,16040190086),(917,80273342496892),(918,1143994578694602878),(925,963850593599782998),(926,2535600813986079144988116470906898),(928,819735405523927094),(929,1035908187637710950),(930,684627416702812184),(934,563007134804353069),(935,657604719426961424),(937,140752589668549),(940,563017030409134125),(941,3984965149811403989012),(946,127558449938628),(952,1148544912331382946),(955,549493036447866899),(958,126451958226985),(959,1008886589873487968),(965,554003234286264358),(970,657600871001948200),(971,128107534270601),(973,114362363994247),(977,77380661308241984993198242),(987,118210788761747),(990,5756068766864311230488),(994,80273342496798),(1000,127007553274052),(1004,454893802491289620),(1006,59927746158624),(1008,178128199131140),(1009,140200686117036),(1010,178128199131145),(1012,1148540514956050595),(1013,7084373967159050666048),(1014,2150170653798176453410861072367660),(1015,391848905400557599),(1016,3911173669917072728105),(1018,463926290647785513),(1020,218258158952452),(1021,10939588632),(1022,32039854985043497856811012),(1024,1783494729120989230),(1025,454892702778163205),(1026,106113812078632),(1027,3984965149812410720297),(1028,3837386660635610390535),(1030,463901001746030614),(1032,2990417),(1034,15906611372),(1038,3837377668281373466665),(1044,70126220825214540153864254),(1048,127008023117957),(1051,127008693756039),(1052,572025879400980509),(1057,9408708772936409096342),(1062,968375085693083783),(1063,85766269542453),(1069,869295893689606294),(1074,2150098844208105591415719610859524),(1080,262474118076966323544475885574),(1085,2150098844208105591415721020260358),(1087,119860593524856),(1089,7268841412844082880644),(1091,824242854582845560),(1094,391848905400533023),(1095,31133566534277138246606880),(1097,80273342496888),(1099,1148541615004549255),(1101,11879620740),(1106,1148524020133732502),(1113,702597278212522009),(1119,869295895434592406),(1124,468396903785209861),(1129,31434395847454166983286789),(1131,468400752277233669),(1133,4706090994732200541057700115832854),(1137,292766964819165215),(1138,292766964819157021),(1139,8265105215405815439414),(1140,3800466176732373336143),(1141,69827377741886),(1142,572025878461472799),(1143,11053788212023593901830770188056120536301184368644),(1144,13503588675189469765710),(1146,436896997308620825),(1147,17114521807),(1148,4464575975085928947734),(1149,572025878662799391),(1150,4612122919274195558432),(1151,21103644531929143198848045331077283846),(1152,572008833413799958),(1153,423386749323337750),(1154,34088551882774),(1155,391847256133115935),(1156,69827377725500),(1158,123709488226454),(1159,270246217769000985),(1160,373834506756661273),(1161,495453140528439366),(1162,140752589529248),(1163,833250051756654632),(1164,869283245211238424),(1165,140752589668572),(1167,4464548966684452061216),(1168,833201119059836952),(1169,15503909014),(1170,833231906056503320),(1171,4685968442364189663254),(1172,968383332164452484),(1173,9445602263833815261329),(1174,1035951067718557792),(1175,869283249036443676),(1176,725165861937610782),(1177,55616233081574212350754844),(1178,140752589652128),(1179,30240126828564),(1180,262470492037476332793191841836),(1181,101167351906367),(1182,140202833854684),(1186,833250047327371304),(1187,12885925995),(1188,14499438108649850052614),(1189,13758603411),(1191,869295345141883030),(1192,1148522920622260386),(1194,725165861937872960),(1195,725165861937872926),(1196,3579082729849251946527),(1197,69825498669118),(1198,1144019321397624999),(1199,140203236311206),(1201,1040432681274646678),(1202,999920078253432979),(1203,13540410107939457957927),(1204,572005537026596895),(1205,689133764974657566),(1206,968380035038994585),(1208,4464548966684451979286),(1209,869295894495019144),(1210,563017029805056029),(1211,563017030140600349),(1212,32989040254996),(1213,454896551270359060),(1214,13758603412),(1215,7181500484),(1216,571992890495352870),(1217,123708817023136),(1218,6789122481387425824901),(1219,14610298719827592028177),(1220,15570935944),(1221,34088551882790),(1222,2150098843603716459575852614696964),(1223,562979093835186205),(1225,83569393803297),(1226,274854729019115366590001463342),(1227,571992890025435153),(1229,563017030140698653),(1230,32989040255012),(1231,554002134774620196),(1232,574474000446755190729370959959),(1233,468429891080462377),(1234,571992890495377446),(1235,77378373727311666691178653),(1236,1153052362061512877),(1237,1153052362061512908),(1238,562985691106377760),(1239,4685909891719534927897),(1240,8117414155484147056661),(1241,7932991712801985863688),(1242,1153052362061250732),(1244,828762947488784519),(1250,69825297104947),(1251,3837386686477556654159),(1252,3247018815225137127449),(1253,1153061708312879287),(1254,105007051874326),(1256,3246874677494522519559),(1257,671084725137514518),(1259,29319698144455138075713561),(1260,30240126844950),(1262,3246865665346995552261),(1263,563000534983155732),(1264,572025878662783005),(1265,8523260544995784310824),(1266,67623992074260),(1267,7674552683927042113669),(1268,292764215905927199),(1270,98531513050719486512644174),(1274,7084252354570109820981),(1275,553994437119369286),(1277,4685909892270431789088),(1278,562985690770677785),(1279,572024228724351007),(1280,572004985123282975),(1281,633902376256387104909458383001),(1283,123708347285640),(1285,123709488226502),(1286,4686035980413332357151),(1287,127008694296791),(1288,118210789040275),(1289,968374535333118072),(1290,1148541614467588279),(1291,77075810226458299862294551),(1292,864759304014979125),(1293,671053938342150152),(1294,314470321470415540720478142508),(1295,3837386686477556441095),(1296,8486470648993630453913),(1297,828754151395762311),(1298,572025877991710751),(1300,557131354769459175420096356496),(1302,1153061707440578720),(1303,1153045214095073440),(1305,828750302903738501),(1306,828750302635278469),(1307,13154099221),(1308,77378373745326616365777056),(1309,1040435979876753583),(1310,3246874684091592286213),(1311,1148524020201087142),(1313,4685909894469521760281),(1314,495453140528439334),(1315,140202833797270),(1316,38387896273771601955930159),(1317,7895909108658213396501),(1319,127008694124680),(1320,12685009052),(1321,69827377872958),(1322,127008693616775),(1323,572025877991792671),(1324,15101173908),(1325,100063880339479),(1326,572025877991768095),(1327,391848905400434719),(1328,986374640124461203),(1329,9408668240540165488790),(1330,571992890830749727),(1331,292763116058705949),(1333,4685765757837211066397),(1334,17282012711237326575327518455906025508),(1335,9445881513402145570985),(1336,70124449775646732236947588),(1338,1153045214430683343),(1340,6752265019837868179496),(1341,571992890495352854),(1343,292764215905869853),(1345,3837386691972967055367),(1347,4612172464368527310884),(1348,2150190453584585897409895756611588),(1349,14647012062339038109700),(1350,1012661551713503315652331642900),(1351,4464503909243540373512),(1352,3579082731499056005151),(1353,572008833413799961),(1354,26599172247387013847777286),(1357,34088551653395),(1358,869299739899117598),(1360,4685909892269961633817),(1361,3837386691973973729321),(1362,463926291654434857),(1363,572017632325591071),(1364,140203236507841),(1367,391843407506776071),(1368,1144034165945630846),(1369,8191336271656999207062),(1370,69825297080351),(1371,423386749323124755),(1372,968383331761438748),(1373,9371914363979785339006),(1374,279253416822431769),(1375,876604),(1376,311992928795602618697247981598),(1377,8389484636),(1379,563003834994483255),(1380,68725651243067),(1381,68725651234845),(1382,792721505884708997),(1383,69827176046639),(1385,37480722203628425615786028),(1386,32038895664264827462058000),(1387,3984965149810598518789),(1388,32039854998555396720312336),(1389,15503966423),(1390,4575283464424686755886),(1391,342311506240749574),(1392,58830852235300),(1393,968374535333118076),(1394,17614055959622989180855672228494385174),(1395,8265109703064537825376),(1396,15101075613),(1397,1044962122244219013),(1398,68725651284027),(1399,468430992873758767),(1400,486445391383175204),(1401,31435871780665638412476448),(1402,224305472905220),(1403,15503909030),(1405,486445941273698372),(1406,127558852304982),(1407,436884902009765913),(1408,77380661164111953510400169),(1409,468429892825489444),(1410,8523702366),(1411,69825297129531),(1412,141295700901952),(1413,1010197459362812227416389943362),(1414,4021858607171692167176),(1415,17114652887),(1416,468430992873545735),(1417,4686022487208985485344),(1418,2576175536713881254364135654137900),(1419,572025876515348512),(1420,139653010940109),(1421,108312969494662),(1422,562985691508899871),(1423,3837377657284981891077),(1424,572025878662856735),(1425,1148545463832068262),(1426,122604070346814),(1427,140753461649553),(1428,57430728615632334966530118),(1429,140202632290494),(1430,869294795519344656),(1431,572024229395554366),(1432,9371914347487110922366),(1433,4686035980413332348953),(1434,247725469846462489),(1436,633895425486290574619592925254),(1437,269902968788186869195566759980),(1438,4095636594410358423596),(1439,1148548759816642722),(1440,127558852305022),(1441,17114652838),(1442,14905446628855839596585),(1443,571992890025566240),(1445,963823652342865945),(1446,999917327058239608),(1447,118210789040263),(1448,14429905031),(1449,140202162053240),(1450,21103644601263457654040081686669410348),(1451,468430992873914404),(1453,2576140873485791746590639498035231),(1455,1044962121573073032),(1456,178125984538633),(1457,139646299021407),(1458,37782953690066077199343648),(1459,119688342092277903713206338),(1460,127558852665510),(1461,3837197511650619736100),(1462,4612122915974922108945),(1463,4612122919274195189789),(1464,106115355779234),(1465,3579064714899979952159),(1468,1153061707910349007),(1469,1144037465621504209),(1470,127557309087877),(1471,828750302635163781),(1472,936857587298787463),(1473,1076417492459233318),(1474,69827377872990),(1475,3468384250457051414553),(1476,140754602672303),(1477,963817602948472855),(1478,3837386693622905561120),(1479,123708816695429),(1480,9445602264933595324561),(1481,463906499438460975),(1483,144296838723706290810476723457673614475268),(1484,468430992672694351),(1486,292766964148019217),(1487,106115154436265),(1488,140202431144134),(1489,17114652870),(1490,68725651431484),(1491,563017030878896181),(1492,584377824726676274136057512110),(1493,563000534513254429),(1494,1035950524204638342),(1496,7932969247039242313876),(1497,1148544911525945506),(1498,756690505815531560),(1499,122060220588185),(1500,4686035998007867203613),(1501,6789122479188067098757),(1502,118210789040281),(1503,828750302635262087),(1505,127008022642823),(1506,3579064714900986667039),(1508,1153051262550024368),(1509,4612122917624928198688),(1512,140752589668512),(1514,139652338819167),(1515,571992890495377430),(1516,9445746396615486742681),(1517,562985691710398496),(1518,968375087236694163),(1519,3246865665347264126998),(1520,3579064696205866115094),(1521,3579064702802667421716),(1522,1153061707239112879),(1523,544991084745760809),(1524,906210194384796718875747663942),(1525,752158319288533062),(1526,562980193548083220),(1527,14765236357),(1528,562985691106394148),(1529,3468384250457051414550),(1531,144296838723723621971026709771024144056324),(1532,7084369467407848358036),(1534,66524950208553),(1535,5963285946135070703064830202789928),(1536,887310291930628229),(1537,572010484896292931),(1538,21104029967045927035778136684175474718),(1539,4611978782643293773853),(1540,549493036112338997),(1541,67074706038837),(1542,1153045214430208153),(1543,1153061707440578750),(1544,1153061706366836926),(1545,140200551833772),(1546,3579082729849721454623),(1547,463926291520200745),(1548,4464575966839121977352),(1550,7121267459154894831764),(1551,436897548205580319),(1552,572025878461554719),(1553,14430101654),(1554,14352044306644888551455),(1555,968374535467376775),(1556,562979093835128857),(1558,48384350642198),(1559,292768064196575261),(1560,279253417023758361),(1561,562980193548083225),(1562,7674714813513627435144),(1563,292763115588919313),(1564,292768063391268881),(1565,563017027993190445),(1566,8818588628804915822788),(1567,571992890830938160),(1568,4464548966684452077590),(1569,571987392802840601),(1570,2576128490155799620174094440783916),(1571,14899929223),(1572,436884901674221599),(1573,727940178971584252433408524294),(1574,14429773959),(1575,4685936901221664596009),(1576,3800277006303482863641),(1577,292763116192899092),(1578,14429659271),(1579,79171347292193),(1580,981897982155882520),(1582,1008885487811174433),(1583,3246865664797508313110),(1584,563017029805056045),(1585,1008928926910300366),(1586,563000534513369133),(1587,3247018815224130453511),(1589,127008022667411),(1590,85771571437601),(1591,14290539747242876090180290210366013444),(1592,4686017978110256078873),(1593,38388006918186353922916405),(1594,562985691710218269),(1595,3579091737048506376209),(1598,8301827550826086908040),(1599,1044958821762605192),(1600,4685968439065587212313),(1601,3579064689608527872017),(1602,3837107435809445978129),(1603,932334193576419462),(1604,108864805601361),(1606,572010482681241625),(1607,262470492332655769768214151186),(1608,2576128491667288936085707345477676),(1609,77379554359468630516039833),(1610,572025879535558743),(1612,9408884439711967740076),(1613,3246865663697728184328),(1614,3247018805876670799880),(1615,1153045214564393105),(1616,1013431426019033128),(1617,2150158271677774314969489882955825),(1618,707149264137011320),(1619,127556637491333),(1620,252559716987521837668862312452),(1621,1035927977974374454),(1622,436884902009823263),(1623,4686035998006323879967),(1624,1144037465621504206),(1625,262463237744553761983627837444),(1627,963862685005815845),(1628,8560118009301034107033),(1629,8523125425466923597956),(1631,19948751844240868136501252),(1632,2028404386586195586886435954900998),(1633,118780872779649556926545964),(1634,1008926177124515936),(1635,262470492037476332790507159556),(1636,571992889958408224),(1637,4612122919274195460125),(1638,88859811125191751070040070),(1639,4058752127205888016406),(1640,77076142303916159324823576),(1641,572013781216305199),(1642,122060220588179),(1643,454892702778335252),(1644,65965089389670053909351535265074847765),(1646,9445746396615688069273),(1647,8744747577974843482260),(1649,10939777048),(1650,119687567288493311217205314),(1651,869283249036984348),(1652,144297005627654915935194551739055584886788),(1653,14765203589),(1654,69827377741871),(1656,391847256133115929),(1658,4685869359323693703193),(1659,3246811621601711407121),(1661,68723436593188),(1663,572025878663061566),(1664,104465954168871),(1665,123709890871416),(1666,14610298723676822274079),(1667,91813382119474),(1668,824242854582845526),(1669,968375087236694169),(1670,463904850171043881),(1671,68726725247027),(1672,468430992672546863),(1673,828750302635253896),(1674,69827377856604),(1675,1000287590675154024491852832804),(1676,2804215876716876439558),(1677,8301904129062719258757),(1678,32947139744644019507281964),(1680,3247018800378709876743),(1681,123709890871459),(1682,423386749323370515),(1683,797212457570738214),(1684,140752589668557),(1685,64985408188096690204434495),(1686,968375085223272584),(1687,15089828501747556081668),(1688,1013431975908999325),(1689,7932928714642595979400),(1690,391843405895991315),(1691,68726724976693),(1692,574473998380409084658464571447),(1693,140754603008190),(1694,19647332235249081842548777),(1695,1153061707239137463),(1696,571987392802840598),(1697,468429893160902701),(1699,5645383810372063952950),(1700,4612122903329531928601),(1702,2150190453584401461496005454520324),(1704,4685936917165052977193),(1705,4361096918567867205403475385442357),(1707,69827377856572),(1708,21104030009139818081447655068085469228),(1709,454896551270432809),(1710,4685909894469522219088),(1711,14905446628856175190060),(1712,3579060193706555678737),(1713,1153052362330136752),(1714,144296838723706290810587421937615168020501),(1715,1328620168083259436),(1716,2150098843603716468584700197396484),(1717,262474118076930293647676858374),(1719,14905541226988472623148),(1720,27204004155144888637243396),(1721,17614096554156082120614521895129235460),(1722,119860593524860),(1723,8302016736099391078502),(1724,314473646126982841905908645904),(1725,20771398479259925572409339057071931438),(1726,4685909879624235933725),(1727,869283245211238428),(1729,262474421489161483201370275844),(1730,981897982156013608),(1731,727940178971584252433408524311),(1732,563009333223759925),(1733,67623992074276),(1734,9445881511203122577612),(1735,14905446628856040955950),(1736,6198808639032118452264),(1737,563000534983155748),(1738,725163659088871452),(1739,725163654659670032),(1740,1153051262079860905),(1741,6198795139782940868648),(1742,3246771085906328821767),(1743,8264848494286016135264),(1745,3247018799279601066009),(1746,463926289976598566),(1747,1013398437112578076),(1748,29139474259987),(1749,981897982155915292),(1750,1153052361591488681),(1751,454899300049502253),(1752,869299743725289634),(1754,10847144930335655264275),(1757,490925348289396781),(1758,14610384306913283522592),(1759,572024227247915055),(1761,126451958226974),(1763,126452159684713),(1764,127558852403366),(1765,9408852910118408527992),(1766,4464503909244010176532),(1767,58337681405931764137042065),(1768,1148545463832289456),(1769,4685936913868196012054),(1770,15503482966),(1771,572024227046481959),(1773,1148541615004549240),(1774,8560325195776425787526),(1776,7342632904284024488068),(1777,3837386691973973352455),(1778,8560158545545971155108),(1779,1405091241687656415246162025162602923925118998),(1780,633902377695440329134866563206),(1781,1153051262549860528),(1782,66195809909387146512580765),(1784,123615875086315979421130761),(1785,26598581879519061104295941),(1786,307041168638452088749129244700),(1787,307041168638461097597651427356),(1788,65977208004695),(1789,486445391383273513),(1790,3579064689608527888401),(1791,140752992198832),(1792,84122438541432),(1794,1044941227764768921),(1795,1153045214564720793),(1796,999920078253678749),(1797,123709957873817),(1799,3579091737048439324689),(1800,2150098845719558045365482201071620),(1801,2576128490155799620174094575067180),(1802,3247018792682598375431),(1803,2150158270771006118239079124811820),(1804,562979093835259945),(1805,15503843494),(1806,140203236532443),(1807,123709689569413),(1808,238718270792957957),(1809,66800826271056817103773832),(1811,4686035980413802225696),(1813,66527500247070),(1814,126455112474729),(1815,9445881505702342918306),(1816,1144040757646008425),(1818,1035911485299957784),(1819,126454776930409),(1820,8043708269819782529054),(1821,9408668240540165521570),(1823,5719953972808401096545890828779538),(1824,67403001496340026037870647),(1825,572025875844210733),(1827,122105418783588687511167017),(1828,4095636590559383044100),(1829,4464598510126361813012),(1833,8744801627218759721126),(1834,257522057164262550919165714437),(1835,32989308690452),(1836,69821590973786142039269398),(1837,2576118587844780141161545656901636),(1838,64985740238497216365363254),(1839,707147064107106424),(1840,4685864843627626668057),(1841,292763115857379348),(1842,3210026233041367851033),(1843,4685864838129934131225),(1844,540479788402794549),(1845,69827041943607),(1846,36573585135079029607907335),(1847,436884902144081945),(1850,122106193731489567527477280),(1851,8191345273908451582099),(1852,8486511133004046704681),(1853,423388398658183190),(1854,572007186361409558),(1855,1033125766064871882756),(1856,571987392802971689),(1857,68725852823612),(1858,1008890439170834528),(1859,262463237855265752723526688774),(1860,454896551404675113),(1861,454892702778236933),(1862,144296839433669864773165352837227412168722),(1863,31435797894589808457883654),(1864,9683596973179999703731512337621482112832281657348),(1865,17614339905927684190041041413173665798),(1866,968378385771577479),(1867,106114214838425),(1868,9445602264933595422873),(1869,3468384250458058186783),(1870,572025326088396825),(1871,7084369465202650300469),(1872,83568722632727),(1873,32038895664264827327799312),(1875,8264961052936457691189),(1876,15100780677),(1877,8264961069979492089943),(1878,648586522572103705),(1879,702645114888167556),(1880,9445602264932320280729),(1881,633902075611559374769184178350),(1882,3247018800379179769864),(1883,122106193731488467680346156),(1884,455610297282771299240579661878),(1885,572012134163734583),(1886,3579082729849721724959),(1887,572024229596946497),(1888,1008926177124458592),(1889,50778463515553673404284957),(1890,85768417058849),(1891,727940178934492593807220351012),(1893,1906764406486337091359701582528516),(1894,1044949475913834641),(1895,77378373754333265394868369),(1896,17614035657403322253988199937570218005),(1897,6198678032995133693992),(1899,3246865670295267778565),(1900,3246874672546653085716),(1901,1062977069368344687),(1903,120959433679001),(1904,4464548965035184226333),(1905,572017632124198943),(1906,1365185175439622160390),(1909,544749234625507592137553805444),(1910,15089733919008555704326),(1911,684600476050317336),(1912,3984965149814423855109),(1913,66527500754974),(1914,31738103217549949327040534),(1915,1035933475532513344),(1916,127557309071495),(1917,14631444613),(1918,3800452665933490757639),(1919,8486321985118030757917),(1922,1033125767164584837124),(1923,2150185501824244315472405742198790),(1926,69825297080375),(1927,127008022913177),(1928,140202833797318),(1929,140203236270263),(1930,262463237633904823839481896966),(1931,1572971),(1933,58830851842089),(1935,981893583572369541),(1938,15101255887),(1941,117659019321430),(1942,1148545463832207567),(1943,7932987261437885997188),(1944,67793163348703774077333719437120110609),(1946,779210706197250184),(1947,68009752068149049088393352),(1949,4612122919274195165201),(1950,1010196854899879905402200621122),(1952,968374535534575763),(1953,8191322731717166416004),(1954,4685909879623765975069),(1956,572024230267854903),(1958,89618586804285),(1959,269902968640626434001976442908),(1964,4612140932571314167849),(1965,436884902009708561),(1966,292766963879632913),(1967,9371909813097198190624),(1968,562979092895604761),(1969,562985691240636452),(1971,16948995716527066676862577939511820292),(1972,90713736273973),(1975,121509860581509),(1977,123709756727446),(1978,887265758219149348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2517491 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xedc5b886031d65 0xece22f83b31b62 0x16dc71685951059 0x123427780e50696) (w 0x121c31a84370bf2 0xce450884a70b96 0xecc19a833d008a 0x4e433e84d9148e)) (q (w 0x2842db8b5108c2 0x291c1d983350676 0x16dc5a884610272 0xd2e05084d90cfa) (w 0x17a40be8061117d 0xf7626c867d0676 0x178c31a8a150c41 0xa0c17d83e30c06))) (q (q (w 0x117c26c867d117e 0x3cdc642876287c3 0x87c12384a705a2 0x291c3cb83b30672) (w 0x2d4441287870416 0x19f42ec85e31176 0xf84022833d09b2 0x2ae2168c0a107ba)) (q (w 0x284441c85a103ca 0x18bc23085f9091a 0x13645a888cd119e 0x5f43d1804508be) (w 0x248c050867d05a2 0x4ec09c846085a3 0x286050834b05a2 0x245452c81eb1d5d)))) (q (q (q (w 0x1882168c67d15d2 0x253c6d6817d14c6 0xcec18085e912c6 0x272a1a5c45f0cfa) (w 0x1dc419c824705a6 0x41c1bd80210696 0x29640f585850772 0xb445748d29122a)) (q (w 0x10c22f84630142 0x3072021c67d0092 0xc82024c12f01f6 0xddc6ab80a18542) (w 0xb4e28a8a4285a3 0x11e426188110bfd 0x1dd46fd87848697 0xece23b86d686f7))) (q (q (w 0x320c1f0c47d1a31 0x305c4048af10a2a 0x227c65b87810eba 0x4b40a843e9903e) (w 0x10345b0800101e2 0x1cbc39986a50dea 0x11f47478d430c02 0x82c60b880915e2)) (q (w 0x1eec3e587cd0b46 0x1e1a096ce2d1486 0x202456f437b86f6 0x3bc2d787ab08fa) (w 0x207419086430616 0x2d5a1f6c20b1ab6 0x292208c31f0fca 0x29618284dd03c2))))) (q (q (q (q (w 0x10fe3d587630e86 0x32610580c9063d 0x1ea438f80a50ec1 0x37f403a843f0192) (w 0x14ac5f740c981d2 0x1eec38e82d3087f 0x54c064882f0f32 0x3267168be1029e)) (q (w 0x1e4c3e283051599 0x6bc0de81d30e96 0x1d7a064cbe10192 0x317c67b87a7014a) (w 0x32441087c90efe 0x1a2c30589ec814b 0x3dbc37684930df2 0x1e9c1ab8bef081a))) (q (q (w 0x193c67d8f611cf2 0x192410585a3004e 0x208445688af0efe 0x29428a88b71172) (w 0x305a052ce2d09e2 0xea41d086c70ff2 0x9c2fd85fd11d6 0x1dbc3a2837b0abe)) (q (w 0x1e0c3c887750f0e 0x4e4052878f0f0a 0x13c412981090276 0xc407a40a58646) (w 0xc7460b80d90d3e 0xea41d086470d8e 0x157c2fe898f11d6 0xdec324820b0b46)))) (q (q (q (w 0x1e443ba87870ede 0x3263c787850f06 0x11e655a864f1439 0x95c67d8acf0b69) (w 0x19241058da50d22 0x22e441088ad115e 0x35e2240ce2d116e 0x129e67d874d0c92)) (q (w 0x11fc55a888f00f1 0x2d8c0de8da5063e 0x129c3ea88cd025a 0x1ec34889a304a6) (w 0x38b428a820b04ae 0x1d345778ad480f3 0x1e447088cf19f6 0x82c348825700f6))) (q (q (w 0x95a03cce2d04a6 0x2b6450e807b040a 0x14cc2968b85156a 0xb4c2af8aa10ab6) (w 0x231445d87cb0c92 0x145403c88811186 0x1e671682530902 0x7ec299852d08f1)) (q (w 0x208c169855f0b46 0x20b440d87bb104a 0x94c2408079105e 0x14c20f40799c5a) (w 0x1b1c12b81f90dfa 0x23ac03283a90c12 0x82c2af85fd0612 0x1e1c3b7837b0192)))))) (q (q (q (q (q (w 0x1e143c187910eea 0xce410f80790f1e 0x10c1e38e2d014a 0xc8c2788253008a) (w 0x1e62998d5880cb 0x29636186e10755 0x39d2064c0f11ae5 0x2e9a096ccc91b1e)) (q (w 0x394340437b8c7e 0x11e61058a870eb6 0xc6a1b8c3710d99 0x14ac7ac448186f6) (w 0xedc51d44a78b66 0x82c3408a86876f 0x6bc77785908963 0x122626c84888a4b))) (q (q (w 0x1dba24fc49f1679 0x1844914595995e 0x16ae1058f6080c3 0x39ea158c2b10c09) (w 0x3dbc20a45b58a9e 0xdb44bc44158032 0x172e6da80f48b93 0x14365eb81090a19)) (q (w 0x14194830f0659 0xc1c69e430f8646 0x2abc783460386da 0xc1c191800501ce) (w 0x4044be46818416 0x1b5e47d87c08d4b 0xc6236dc3950c05 0x267c5d346ed8406)))) (q (q (q (w 0xe4c0e18bda8df3 0x1e8e70f8b7c8e93 0x20b23d7c11b1715 0x2ca3f2c8191b22) (w 0x2ce06880cb054e 0x196a065c4170bad 0x14bc2c642a78a5a 0xd746b545d78a9e)) (q (w 0x204654589048ff3 0x1962419c39317b5 0x1b1a41ac3771b76 0x61c18d483b99b2) (w 0xdcc18383551212 0x20f61ca8bda86ab 0x47a41fc1c10b1d 0x104c6ee411f8716))) (q (q (w 0x21162b98d849083 0x63c22381351b35 0x2e6440048478a16 0x244c2c786870456) (w 0x3ac0798a8303f2 0x209471685a312f2 0x14d440d84170852 0x20064118379060e)) (q (w 0x4d438e848519d5 0x2004285818f108e 0x14543ba840f008a 0x1eec6c281b70b1a) (w 0x20b429a854d0afa 0x2734338418f905e 0x142408480451003 0x20ac0c788478cf2))))) (q (q (q (q (w 0x63e41788f7105e 0x1a1c66085fb0e0d 0x192c07580f318ce 0x196c4bc865f0c7a) (w 0x2126183837918ca 0x1b62445c5550b15 0x20b43dd88f38a1e 0x12544fb490b9056)) (q (w 0x24761bc88490cb6 0x63e0c7890b103d 0x3612485c8f71b09 0xc14055493f8d4a) (w 0x3944be40ab83c2 0x14540de8113029e 0x1eec6c2893f0eea 0x1e64423857f0afa))) (q (q (w 0x3dbc67548479056 0x63c423493f91ee 0x20d449c418f905e 0x257c41280450832) (w 0x87c1ce83a3041a 0x2fcc194863d082e 0x240c27d85b512e2 0x209c40d8559024a)) (q (w 0x1eec415882d0a1e 0x63e417818f103e 0x143c55b81150e79 0x40453c81608e7b) (w 0x1dd449081dd19d6 0x1eea423c817078e 0x211c41588270e7a 0x14ac41685350f32)))) (q (q (q (w 0x25042ac87ba9283 0x252c35185689283 0x2fbc38e81391422 0x250440f894396a2) (w 0x14ac41685350f32 0x250a4a0c8170fb6 0x242a4a1c8170fb6 0x242e4a185490a82)) (q (w 0x1a0c3ba87190089 0x205c4858799105a 0x250e2a68ec29217 0x250c4a6c3b91655) (w 0x207c2878941102e 0x1eea4a1c82b1216 0x2eec3a846ef8dde 0x1eec2ac858d0382))) (q (q (w 0x404452850f14f2 0xf1c3ba892103ba 0x20ac40f8941102e 0x1bbc48589430f32) (w 0x63c4a0890b103e 0xd1c1fc418f905e 0x16842bd8ca08ddf 0x15d42cd490b8b3e)) (q (w 0x242c2658ca11b0a 0x19ec0f584cb922a 0x166e0c78821105e 0x15e448d8f251941) (w 0xe2448380449283 0x253e33d8c0f1287 0x246c2ba86b91b09 0x207c289894f1942))))))) (q (q (q (q (q (q (w 0x6bc3dd81131282 0x205c2cd87750996 0x63c410867b0086 0x1eea0c7c82b105e) (w 0x63c40f882d144a 0x166e4158043102e 0xe9c6948b251059 0x20ac0218817031e)) (q (w 0x246a35cc67d0f76 0x19f465086b9108a 0x2d40d246b98b36 0x17ec2fe84bb02da) (w 0x294c68a86070c16 0x2b6c4118825105a 0x1eec1d388271036 0x10c40b818f09b2))) (q (q (w 0x6bc2bb84931056 0x24340848a750a56 0x1ae451781e50f32 0x20b205ac59b0cfa) (w 0x2ed20b6c18f11d6 0x14ac0b683a7108e 0x63c05a88210abe 0x4246a08920834b)) (q (w 0x25c022815f02ce 0x7043cc87510202 0x6942c681af036e 0x20842af8143078e) (w 0x5b225dc18f016a 0x63c05a88210abe 0xe9c5de88168b37 0x143c40f84230b36)))) (q (q (q (w 0x20ac05a88210976 0x1384604459b831e 0x166e2cd87ba8d73 0x265440f85b700c9) (w 0xea439e852d170a 0x205c0b6882d0712 0x32340de8a4308ee 0x1dd428a87bb0abe)) (q (w 0x209c40d84930b36 0x20ac05a88210cc2 0x20c4030459b831e 0x205c25e80650bc6) (w 0x14546468aa10712 0x1f6c0d2816d0286 0x20842af882b0cc2 0x1c72030c18f016a))) (q (q (w 0x1964918c6b026a 0xe9c40b89211441 0x1dd4675806502da 0x2d4410855f078e) (w 0x2d441082d3031e 0x196030818f1056 0x32c45db88fb102d 0x19441682d30eea)) (q (w 0x166c330882b00c2 0x1860c780b51042 0x20b439e84bb0ee9 0x209c030881f0a1e) (w 0x2d4410855f1056 0x31146024061831e 0x1843dd406591d6 0x2d62af80c080c3))))) (q (q (q (q (w 0x1cf2060ce271add 0x3b6c489416d8ab2 0x69620b8437086a 0x239221ac5e31ba1) (w 0x12ee3cc88190fca 0x1122cdc0611031 0x32bc3dd473d86da 0x211e29a89de908b)) (q (w 0xc6a4a0c36d1211 0xf5415c8e631c2e 0x14b42c6494f87a2 0xdac4f2899a92a7) (w 0xcd40ad8a5892c3 0xf441c48b8f14f2 0x239440b84d51216 0x299441786770f32))) (q (q (w 0x20aa485c3c70fca 0x1eec40f828f0a26 0x63c2cb88190af2 0x1a524b1c6610cee) (w 0x3bc731417382e6 0xa646c54695838e 0xda43ee83d5174e 0x25be06e8a468fbb)) (q (w 0x264642887af029d 0x136433e8e231269 0x2a2c0a8499983d6 0xfe4693815c9337) (w 0xe741d186ca82bb 0x4434686a90256 0x1ebc62f80448023 0x21440f287a50f8e)))) (q (q (q (w 0x35ec44f412b8086 0x15b42b2830d08fe 0x355c4768abd0cb6 0xeec45587c70c92) (w 0xd6c4548385056a 0x4ac1fc83fb0712 0x214433e88791146 0x22aa095c3010086)) (q (w 0xe242a6841b11d6 0x3ac44c1842f1152 0x1f1a217c67d03d6 0x1141c486a99862) (w 0x21442178781133f 0x1aa402249a38086 0x10bc3c0804310a2 0x3a4445046a9903e))) (q (q (w 0x1f1c0e6889f073a 0x228c5f2841b09aa 0xad4183867d10f2 0x22842f28382839b) (w 0x22ac721839f172e 0xe1415a86a9039a 0x22a40178a4b01d2 0xfdc1ad899d12f2)) (q (w 0x21e43f988a31346 0x11418383010cfa 0x207c21787810256 0x2642095c04310a2) (w 0x4ac0d781e51496 0x207c2178781008a 0x3c4710412b8086 0x79448a841a839b)))))) (q (q (q (q (q (w 0x321a15ac67b0cae 0xcf460e83311446 0x229c021889c8707 0x7c00c8e38885f) (w 0x14d428788488caf 0x155448e858a8d53 0x14d432d85f30d52 0xde419180050a1e)) (q (w 0x66e288819a8d53 0x3dba1b0c36106e1 0x397a1b8cbef0be2 0x20f443645f197de) (w 0x1f2c6218784907b 0x12ac435867d19ba 0x21262bc893c8957 0x21ac3e58a0d0089))) (q (q (w 0x166433e81af1186 0x212446284d91236 0x10c610886a923b 0x11446084ab10aa) (w 0x24742a687cb1186 0x12ae42484d9118a 0x140c132825f066d 0x181c22784450c66)) (q (w 0x1eec331840f0bd2 0xe6c2fc84a70cae 0x15341b688eb1aae 0x3f4230425f8c92) (w 0x12443cf803d04cb 0x355c4ef85f90a62 0x99232bc0e50fce 0x212443b426597de)))) (q (q (q (w 0xf424885f91072 0x21d42078045099e 0x29643f382650f3e 0x87c2e2491d96a2) (w 0xe842fe83390cae 0x176c47588390712 0x105c214887710da 0x1edc06e896f0a9a)) (q (w 0xde448e846119aa 0x1f0443a82650f3e 0x21ac43188730fce 0x2964267847316a2) (w 0x16ca2e2c40f008a 0x232c1ee882b0bba 0x1141bc80431182 0x1edc2148021002a))) (q (q (w 0x10c46e43dd94b2 0x1ec21eec3dd0caf 0xf764a583dd0086 0x10c4498ea90f61) (w 0x17642d9486396a2 0x230413c81a91056 0x195c431804506f2 0x224c20984ef006e)) (q (w 0x90213ccb510086 0x9e613c802107ba 0x237c3e980df0f19 0x1f2c6e1825e87bb) (w 0x153461085731e4a 0xf441c48b2884bf 0x23143eb88cf036a 0x37c3c746578f6a))))) (q (q (q (q (w 0xf7432b825f0faa 0x17144a580fb109e 0x105c21484cf14b2 0x284409c82410af2) (w 0x9e4010804519aa 0x29ac42488e08483 0x1f5413287b3036a 0x11452c8b51101e)) (q (w 0x120232bc2790b8a 0x1cb401e84910bf2 0x103c022836d01ca 0x1244314859690c7) (w 0xdc01e825f089e 0x195c431840f008a 0x296413c85c51092 0x97e5a88241099e))) (q (q (w 0x11843e280df0915 0x218c022836d04be 0x9e42e288490cae 0x2d4412084cf14b2) (w 0x1246207804a84bf 0x224c6758b330f19 0x97c46f88dd0fa6 0x171402288490922)) (q (w 0x97e120827916a2 0x113c0f7862b0199 0x2fc26c85970b32 0xdc01e817b051a) (w 0x6427785730a52 0x2d447548ceb0826 0x97c12082791e4a 0x15347a68f42807b)))) (q (q (q (w 0x6ec1cd88eb14ca 0x122c72e874484bf 0xa3412f872a851b 0x1f1439288490e5a) (w 0x9e45a88323007a 0x6bc41e403d8482 0x246c2cc88cf0cfa 0x215c2b984d91092)) (q (w 0x114466803d141e 0xe9c3e64241941e 0x23b43e6425f920a 0x97c08485090a9a) (w 0x114466803d10ae 0x97c42488ce84bf 0x3c941208d7684bf 0x103c025825e8483))) (q (q (w 0x2e04285404b8482 0x1e4a12fc42b0483 0x9e6476897906f2 0x9e43ea8c430f1d) (w 0x1e4461987b484f3 0x205a13cc27911c2 0xfb433e862f0bd2 0x20e41bc884b0bf2)) (q (w 0x1de43df81b114d6 0x9e442f88610f3a 0x102213cc5db0b6e 0x50c67580fb0ff6) (w 0xfb6720872a851b 0x2fbc07e87410e5a 0x103c12f8a59007a 0x1182248c849099e)))))))) (q (q (q (q (q (q (q (w 0x50c67580fb0ff6 0x117c01e82788b8b 0x12ac42480e5008a 0x133c207825f0b8a) (w 0x142213cc04b14b2 0x9e407e8491027a 0x103c12f85c5007a 0x9e60258a59099e)) (q (w 0x21742f88c330f61 0xf413c88dd0f1a 0x103c12f85c5008a 0x9e60258a59099e) (w 0x153428480dd0279 0x296412f85c504f2 0x12c01e84cf081e 0x3dcc026850a84bf))) (q (q (w 0x136792847b027a 0x8a09ec25f007a 0x97c06e890d1ee6 0x564503413d827a) (w 0x11ec14684070a16 0x1fec07d8ceb04be 0x4f609e804b0286 0x56673b85730045)) (q (w 0x21243968d530099 0x1cac01e8741008a 0x97c23d8f2502b2 0x13609e84ef0826) (w 0x941bc890f0ff5 0xf43a0872b080e 0x11427784130096 0x13412f813d08f6)))) (q (q (q (w 0x14240708528807b 0x3c9401e80230ae6 0xde44ef403d84be 0xc046cc404b81de) (w 0x15a4505404d8cfa 0x150c29e80230042 0x188c558413d807a 0x35d46d584091e22)) (q (w 0x3c9400f8d230032 0x14f42a18545027a 0x15ba01ec03d0a56 0x242452988eb0a62) (w 0x4f429b8908827b 0x236c27f413d86e6 0x190c551415997e6 0x1344055425f864e))) (q (q (w 0x9e62be866c8157 0x51434384770e0d 0xf4428447b81e2 0x97e113825e8923) (w 0x89611281230655 0x219a195c2051619 0x22ac300836d1e26 0x1cd416182bf0cca)) (q (w 0x353434788a110e2 0x96c348819100a2 0xc2c31f88791146 0x21441908d430612) (w 0x190c2d8847d126e 0x392c2f0820b19ae 0x19e45804191903e 0x28cc68444ab8602))))) (q (q (q (q (w 0x15be1b684a6899f 0x2e9c2b9c47f0bfd 0x24e22e2c36d0cb6 0xbcc1f945ff9626) (w 0x3448246018cf2 0x22a2006c0450712 0x4043d2897906f2 0x3600680e5008a)) (q (w 0x188e16182c71315 0x88e455800d0445 0x3940808bed0f49 0x2764084815c8c53) (w 0x22844bc822701ca 0xfd45d9835b1e56 0x343f9867907f2 0x11411188ab103e))) (q (q (w 0x117c26680b2801b 0x34dc105857282bb 0x2eaa111c27719f6 0x17022b9c5e9196e) (w 0x195e42185a3043e 0x19bc6848607113e 0x22841dc8c6319d6 0x34fc33c86f31e26)) (q (w 0x22a429a80450ae6 0x10c217867907d6 0x219c0ee87a5114e 0xcf474c868887d7) (w 0xfac2ed889e8ae7 0x3c4c2b988a1114e 0xfae43386790772 0x3c4c1f586a1047d)))) (q (q (q (w 0x8fe43386790772 0x22821f5c7f5113d 0x207c33c83eb1a76 0x2b5c2fc8d6287d7) (w 0x32dc66b8f151cfe 0x4741108613113e 0x89419483271142 0xe241ed8f2b1a1a)) (q (w 0xc1c1a0881f07d6 0x21e44518045001a 0x1f1c0a186790cc2 0xa0c121400d90a2) (w 0x2ecc30985e3136a 0x88643386790fe6 0x3c5410282090021 0x276411283a3023a))) (q (q (w 0x89c02283071a1a 0x21e445182211142 0x7743d287c70286 0x214440f8867001a) (w 0x18141578cb88443 0x184c53785e5090e 0x90e18083410cf2 0x262c4ec811d0021)) (q (w 0x394c2d7821f041e 0x2a0c2f486310bf2 0x227c2ed85a31d16 0x50c33c88791146) (w 0xc1c18083410f8e 0x90c45088a7008a 0xc9e43381dd0f4a 0x227c0fd821f1d2d)))))) (q (q (q (q (q (w 0x90c45083270c0e 0x8fc428800d0442 0x2d5a006c867114e 0x176c2d7893707c2) (w 0x71405142218b46 0x2e6425080c7018a 0x1c0417489ed08a2 0x1a1c34786d50d2e)) (q (w 0x1d7439d80d50d1a 0x1bc04980990112 0x80c107821104d6 0x8b42f480450442) (w 0x7ec489821f0456 0x214443c85db0b46 0xc04125800d0f02 0x184c450860710ce))) (q (q (w 0x8fe1c28780818f 0x2272063c0c7113d 0x90e3c085151b5a 0x18dc3ae84bd18ed) (w 0x1642193c5e9164e 0xe162a684bd1696 0x5d4339854d064d 0x4ac44e8045060e)) (q (w 0x92c18080c70486 0x1e0442888670cf2 0x294411f40c7801a 0xd1c1fc83f303c2) (w 0x14b423d423f90a2 0x37f425f88a901d2 0x228c11f875d1906 0x11440f878110f2)))) (q (q (q (w 0x19cc2a685910b1a 0x214440f89d10cf2 0x6bc377423f8f02 0x1e04428899f047e) (w 0x7b4377423f8cf2 0x1f1c3d78cf70eba 0x19e43c08851103e 0x16ba0f6c23f113a)) (q (w 0x1ebc187889f1de2 0x1f8c0ba82970c86 0x214445181ed0712 0x18dc2ec881f0f02) (w 0x5d633c86350bf2 0x296403781b11435 0x106c22387c70f5e 0x6340fc8673082e))) (q (q (w 0x89c1af87a50816 0x227444f88a1056a 0x17e40ba85150bc6 0x214433c86370c6a) (w 0x22720bac81f0f02 0x6363c0851509b2 0xe1444e84d50835 0x19e40c6899f0ce6)) (q (w 0x22820c6c78110a2 0x21443f98bb304aa 0x6340ba41ed903e 0x333a0bac78103da) (w 0x228479582270f5e 0x207c0ba86070c26 0x1e044338851018e 0x1c643d240c7801a))))) (q (q (q (q (w 0x5d63f983811152 0x63640f85df07d1 0x292c0aa82510321 0x227c522818d1722) (w 0x177c0ba83f7035e 0x181c30988a1008a 0x207c28a83b90cf2 0xee433c866f0f02)) (q (w 0x1b9c2938580831b 0x114717861902ea 0x1fcc0c682fb167e 0x2e243c0889d0cf2) (w 0x341dc86790086 0x5d20c6c0c710ce 0x6342558045173e 0x219c0638043113a))) (q (q (w 0x36453800d0f02 0x206441789411059 0x5d631f8658818f 0x6363ce837910bd) (w 0x211a0c8c4850a95 0x8fe46e81ed86f2 0x113c22280870811 0x1ec44f088de8487)) (q (w 0x7c26386de84a3 0x9542688ef884ab 0xa5e756878e84ab 0x396a15ac1b90f91) (w 0x46c5c389af0b7a 0x2e22187c0f10aae 0x385477643278cf2 0x158c0cd4385951a)))) (q (q (q (w 0x155c493419b8a22 0xf8626c8d3087b7 0x166a060c0c107a1 0x1eec28980e5051e) (w 0x2ca1f4c03d103e 0x40408180810176 0xfa43ba8c8703d2 0x206266845f0fb6)) (q (w 0x3b34257862b0b3d 0x5740688041011a 0x12ea020c1e9099a 0x1eec059ca25031e) (w 0x5764168a79102e 0x102059c0b31059 0xa1c01a4041812e 0x38c4a2817f018e))) (q (q (w 0x119c0ae8161183a 0x2cc40b84690fb6 0x31a0aec81f0f76 0xcbc4a2833d0cea) (w 0x574045815f02ce 0x1eec29580b3102e 0x12dc25c80bb0b32 0x133401e881f0082)) (q (w 0xe0a020c1e90102 0xe2440c881714f2 0x192452e89ff144a 0x12dc3dd882f13ce) (w 0x7a402083cb0af6 0xf440f882d0fb6 0x31c42cd4041899a 0xf2c2bd87bb105e))))))) (q (q (q (q (q (q (w 0x20601e881f099a 0x2f2045c1f7105d 0x1dd404087990a26 0x1eec01e881f0082) (w 0x20633b8c0e8083 0x242429b85311c25 0xb941c48081105e 0x1f940e5818107a2)) (q (w 0x124c40d88271032 0x1d4441680610f32 0x192476940418082 0x1514030808b1032) (w 0xf440f882d0082 0x18476988188083 0xf440f882d0c92 0x1dd4080890a8117))) (q (q (w 0x361452c80e512c6 0x136449e85750f76 0x20bc33b84cb035e 0x328403088190116) (w 0x46c1d540418082 0x2c2c27086e909f6 0x12fc175408b932a 0x1b3c05dc9390167)) (q (w 0x254c58e8c250572 0x1f744d683d108ee 0xdb40e180bd978a 0x1eec2cd85590a1e) (w 0x2084416881b104e 0x163a063c0450082 0x84c2a685fb0176 0x205c35b86cf176e)))) (q (q (q (w 0x23941cb8d05184a 0x206c413800f07aa 0x73c29a80c7103e 0x319407980411042) (w 0x14d41b681ed1b26 0x10441087190eea 0x196c31f864b0f76 0x208429a8d891596)) (q (w 0x63c40c836d0082 0x2594623846c801f 0x361405dc5410afa 0x23dc3ba86a5127e) (w 0x10441087db0a2a 0x36120aec0c7103e 0x2edc2bf857d12fa 0x70c1e88393102e))) (q (q (w 0x10441081010f76 0x1eea0bfc0c7103e 0x208a0c0c819163a 0x1c7401480d511de) (w 0x142462388250212 0x206c4138adb06e2 0x328a063c0c7103e 0x254c2c884770166)) (q (w 0x1a2c36780c70a9a 0xf5415c87dd0302 0x5fc3ba81d51a92 0xdb4007879902ba) (w 0x209c417818f1032 0x3e02088211036 0x14b414e8b170bfd 0x7546df83d50a66))))) (q (q (q (q (w 0x19241b68909174e 0x31e2a889528167 0x20620aec55f1569 0x20840078061108a) (w 0x332a007c0450082 0x192c2c98207092e 0x20b2020c5350cb6 0x8ba007c82b001e)) (q (w 0xd7472b406180b6 0x60614c899c82ff 0x63e2b2856d08b9 0x72e56782b70f15) (w 0x15e4c580571209 0x3a0f6c63f18c9 0x4ac45342078682 0x1aec1c88cc28257))) (q (q (w 0x1c06b8ccd120a 0x1a3c57a4007860e 0xa761ce890681af 0xcbe1d28dd71315) (w 0x1dba1a0cb6104b5 0x1e3c1b8c77b14ae 0x18242b384a48707 0xe0c3c843ab8932)) (q (w 0xf2e59087828707 0xfa63c78a5d0f21 0xfa43c0803d0795 0x1e443b7878f0712) (w 0x1cf432d43cb8772 0xfa632483cb0ef6 0x1dea1f5c5b71c69 0xe0c09e44858e7a)))) (q (q (q (w 0x11fc2c48721036a 0x146424283d11aae 0x23ac529860907d2 0x1dec1c487890012) (w 0x11209ec6610796 0x4f43bd800918e6 0xb1209ec3cb0712 0x34c02e80bf0e52)) (q (w 0x137c33b80a9019e 0x6fc16c87830e8e 0xf441e781af1326 0x1cf43b78c750eda) (w 0x1e441df877312a2 0xf2c3bd8389027a 0x33e1ca8c7280bb 0x4f61d28e431d6d))) (q (q (w 0x2992162c52b12e9 0x2d1a1c1c7c7035e 0x11740608361159e 0x75c5b680c70e06) (w 0x318c69f40c18c92 0x3600688aa86c3 0x1ed2138c271001d 0xfa63c9879d11da)) (q (w 0x32ea242c7fb0ffd 0x4d444944a19baa 0x28943e444a58262 0x1d7a257c8530957) (w 0x31b43e487a70366 0x1e745dc87be896f 0x216042800e8973 0x197a25dc54717b1)))))) (q (q (q (q (q (w 0x142a265c3790a6a 0x25b472e44cd9252 0x4d426644d58e82 0x146669684d5003a) (w 0x742a3cd2d0999 0x9b4007454b826a 0x15965f688b684db 0x160610f8973001d)) (q (w 0x142c2ccc10913b1 0x112c2f4800f044e 0x12143a184070812 0x50c696854b0942) (w 0x12822cdc4f1008a 0x2aa2250c4f118d6 0x4dc0f845bd8afe 0x33122ffc3f9066a))) (q (q (w 0x184c13c85bd0ee2 0x1f222dec7f70cf2 0x214c2de889d1286 0x19e4309866f0772) (w 0x18ae0928bf28b7b 0x19ce1c8838b1ad1 0xfda344c20b0df1 0x2cf21dac679076a)) (q (w 0xae443246978946 0xf5402783d10d2a 0x3bc1b58155029e 0x1a560178f04809f) (w 0x1b5648286a180ae 0x4cc012888304b9 0x6d43b746df825e 0x22cc3b646e7838e)))) (q (q (q (w 0x19dc0f146e78dce 0x1ba662b8c5c83c7 0x1bbe3a381d50ebd 0x75e0e881d70f05) (w 0x1be63d881c70f19 0x1c762fd835706bd 0x22e2394c03d0f8d 0xbbc1e2473d807a)) (q (w 0xf43bf42ef8a7a 0x1d043408044878b 0x3c44985e10086 0x1814574804d004a) (w 0x101c142871b0e3e 0x136207803d0e76 0xf439d8a570f71 0x136203804d0fce))) (q (q (w 0x24f40fb857508e1 0xa16207840709ce 0xa14396804d101d 0x203c203404d880e) (w 0x176457e8e36850b 0x1a066ea840689cf 0x1b243a8ce8312a5 0x3d341ea82eb0da2)) (q (w 0x1b2628a81d5171a 0x1174086802f0d1d 0x1454063815302aa 0x19e4249872d018f) (w 0x1d3c31c8ba903a6 0x1bc04c84411506 0xc043a0826b060e 0xff438d80451bca))))) (q (q (q (q (w 0x1d0c14582011636 0x101c2f4804d0efe 0x204c3f485048517 0x1b2416c80c1034a) (w 0x7547a68af307aa 0x17ec207828b0fce 0x2bec150800f0bf2 0x1d0c2d18b5706b2)) (q (w 0x145414284e70d02 0x101c20583fd0e36 0x1cec38f804d0efe 0x3812060c4071016) (w 0x121424587730bca 0x3046ea8484834b 0xf7c58a40c1880e 0x17ec3208ce30b4a))) (q (q (w 0x207440385b10546 0x1784105850f0e56 0x6943ef800f1126 0x101c205871b0ff6) (w 0x30438f804d0efe 0x1cac0b687b8834b 0x1343bf80c10e36 0x101c40581a5080e)) (q (w 0x3062f4800e809b 0x106a0d2c0210e55 0x75c37742858af2 0xa2e0988d2a83af) (w 0x1052148c2911bd9 0x151426d4105820a 0xa8e1dd86008543 0x3472193c3bb064d)))) (q (q (q (w 0x100c28f43598bda 0x105628a8be0880f 0x2cea20dc5ef1329 0xffc3fe44418bda) (w 0xffe1ff849a890b 0x12020e5c2bd0395 0x176c5f442bd86da 0x126e3248dbe8903)) (q (w 0xa1d5c4190755 0x2400840038412 0x7f62d181fc8023 0x129a26dc4571629) (w 0xbd4007447988f2 0xbe617c800e85eb 0x3a10ac215001d 0xc0400742ff85fe))) (q (q (w 0x147e2f2800e8603 0x3a19dc33b001d 0xbc400743038606 0x25604a800e85e3) (w 0x3a04cc099001d 0x23c007409b8136 0x226044800e811f 0x3a19fc33f001d)) (q (w 0x8dc0074235846a 0x8f611e800e846f 0x3a11dc23b001d 0x98400740938126) (w 0x98e131800e84c3 0x3a11cc239001d 0x9bc007426984d2 0x3e135800e84df))))))))) (q (q (q (q (q (q (q (q (w 0x272123c24b048d 0x92c1a4409d8496 0xd1e125834684d7 0x192125c24b0685) (w 0xa6c5724065960a 0x2a421a1c3d307a2 0xc0413743498a5a 0x17a611d85d28bcb)) (q (w 0x26ca300c09b0895 0x1122340c5150812 0x1a02224c0c10132 0x1d3c0e9844b00de) (w 0x331430087450892 0x102402680c10eca 0x1186233846d08c2 0x1c92233c60b1491))) (q (q (w 0x112a236c84b0472 0x2fc2340c09b0182 0x19e42b9437b86f6 0xdb43a087250772) (w 0x176c25387f506b6 0x1d0c38f80450d02 0x1024395804d1746 0x15ce1dc85728d93)) (q (w 0xc04377c2071405 0x2e9429a8e7e8ecb 0x8ac2e040d981b2 0x1fec36446238c46) (w 0x13476f47738286 0xfc416c83408eeb 0x1b2c4ad86f50712 0x82c60b84671272)))) (q (q (q (w 0x1c6c1fe85a30e3a 0x1cac32485df0ab6 0x1c9419e81dd0e3e 0x31841ad836d06ca) (w 0x943ba852b0cb6 0x1dcc396864913c2 0x201424543418e56 0x1024340448b8286)) (q (w 0x32c23b9c04d0916 0x13bc56d8b0f0c2a 0x335c3fa80e50e86 0x1dcc026803d0e3e) (w 0x135639d84d5060e 0x1c7a3bac5e10e3d 0x1e2e392836d094e 0x1dcc3ba872b09aa))) (q (q (w 0x1e66253872a89ab 0x1dcc3ba878b0e55 0x24d42958baa8f17 0x9740f5867d004a) (w 0x82c3c5804d0e56 0x1d023c5c7730e3e 0x1dfc38f87f50682 0x11c21a0c7730f16)) (q (w 0x3572238c2011c36 0x1b24121872d097a 0x14ac2a085e308e2 0x143c0268edf12fa) (w 0x941a087430202 0x1e2c3bf879906f2 0x1c7c26a87750e56 0x1cb2121c0450ee6))))) (q (q (q (q (w 0x224a1a0c3ed0af2 0x139c23042438486 0x10242e643ed89e2 0x102639686131682) (w 0xf43bf85151125 0xd3a238c2430e8a 0x2a54378807b0e26 0x1d0c0768809081a)) (q (w 0x19542c6854d15b6 0x129c23c820b0bf6 0x11c43ba8ed70e3e 0x224c39582430e8a) (w 0x31c20f8480869f 0x2bcc11086fb0e6e 0x1d3c08b894916da 0x168c3a0815502a6))) (q (q (w 0x1d0c19d806f0132 0x2bf438f8269001e 0x3040ff820109ce 0x13c438d83fd08c2) (w 0x1cac121874508e2 0x31e1a783011126 0x190c0ffc6550b5d 0x3a8a100c31d0642)) (q (w 0x135612d82570e9a 0x1f12273c2350701 0x1d1439280c7037a 0x147c20440c78486) (w 0x3a42998cc68813 0x2bcc72a86eb0356 0x10243a185a303fa 0xf5473782b90ea2)))) (q (q (q (w 0xd3c059871f07da 0xff406381d506da 0x224c238872b0e36 0x31e1e282430e8a) (w 0x1cec2898da30f89 0x224c1218745018e 0x277a1a7cae9004a 0x3bc29583c586da)) (q (w 0x1cac083802509de 0x1c941218745009a 0xa3c3e24025869e 0x13bc07288930a26) (w 0xd3c39280250a8a 0x1cec1218745009a 0xcec1fc4025818e 0x11aa083c301009b))) (q (q (w 0xd3e18c8e8f0c8a 0x1d1438d816d0f89 0x31c39d872b0486 0x292012c0250efe) (w 0x9444940c785a2 0x2d141118dbc804b 0x21ec074868d0d0e 0xe1470a8ed70e6a)) (q (w 0x9402243ed86da 0x544015831c87fb 0x147c007446b81e2 0x173618184718476) (w 0xe41318bdd07f9 0x98e19d85e48073 0x59c7b7830303e5 0xcfc675826f0352)))))) (q (q (q (q (q (w 0x9b22f2c2630826 0x2d7a37dc33f0136 0x8546d8471389b2 0x1c6e19d826d0666) (w 0x13a392c33f1a15 0x13e077836b1be6 0x13a395c23907f9 0x225446a872d838e)) (q (w 0xbe417882948e6b 0x117c4058ab285e3 0x10ac5de473b88d2 0x26c09b8163194a) (w 0x4c4204741867e 0x26c060844c8e87 0x23741b683dc8e8b 0x8ec19d8a3e87bb))) (q (q (w 0x27242dd89d88e9b 0x346a2ddc6410236 0x4cc1fe474f811e 0x1b7a3a8cd1302ca) (w 0x40442d81670076 0x1b7e19e81eb04ba 0x8ec72c8109066d 0x1d4404283fc8ee7)) (q (w 0xc6c01782128eeb 0x1b0c1b2830919f6 0x3e41fe46b58d6a 0x7745d88a3500fa) (w 0xff203ec137067a 0x150c62c478b81fa 0x2142a547998a7a 0x1ee607d83fc8f5f)))) (q (q (q (w 0x42409b8d4110a5 0x1f16214850b0f77 0x335a3edcae70a15 0xcac12b8d4d1a32) (w 0x102c23e844700de 0x21f44048e7915e2 0x82c49688af1162 0x20c45be80c1115a)) (q (w 0x284409d83fd004e 0x1e0c62187c88657 0x178458f80d68fbf 0x2d443c584ee81af) (w 0x14c02c81508f17 0x148c06e84ee80b3 0x2240498cc50efe 0x111422584d1098e))) (q (q (w 0x23dc5d08cc48fcb 0x1f2462187e79172 0x104c2078f2f10a6 0x248c56d84290fca) (w 0x1fdc2ec85e1125a 0x14544568513113a 0x1f2447687e68fd3 0x104c2078f2f10a6)) (q (w 0x153421489230fee 0x148c27747e795b6 0x17c04e8cc5006e 0x1f9426884c709ba) (w 0x10a43f384450896 0x2762f1892315b6 0xde422584a70181 0x13bc45b87a7006e))))) (q (q (q (q (w 0x114456852317de 0x24c2d588b6806f 0x22b40828f1f0f4e 0xdc28247e7808a) (w 0x1454289889d0fce 0x214c62887c8806f 0xde42d947e796a2 0x1f9c3bf80fd0f4e)) (q (w 0x27445784eb008a 0x50c289889d116e 0x132275c515115a 0xb0c6b3404d8772) (w 0x244c6c38309041e 0x52c6148f610b86 0x13440d8844f00de 0x1fdc35185690f92))) (q (q (w 0x168c27780e51162 0x22dc3f4809d115e 0x50c289889d008a 0x105c28a87a7115a) (w 0xe245f583388363 0x105c0d888b911d6 0x37466a87b70a9a 0x168c277877f0f16)) (q (w 0x22dc3f4809d115e 0x50c289889d008a 0x37628a8853115a 0x30a448983091439) (w 0x22bc77d84170a2e 0x17ec2fe844f0896 0x1fa441c8093013a 0x21f40a1804501ba)))) (q (q (q (w 0x214c5a880c1115a 0x6c62898515113a 0x6c4295804b0089 0x149c2768f408363) (w 0x14243bf850b0ad2 0x1fdc209840f1e5e 0x6c445c444b96a2 0x2274429844b116e)) (q (w 0x5ea0d8c5150a26 0x181c2948035050e 0x105c77d89130afa 0x540498037089e) (w 0x22bc025852b01ba 0x2d4402287e9013a 0x22b43fb814310a6 0x227447b81830182))) (q (q (w 0x11201ac5150a26 0xd601a80dd9866 0xd601a80dd0361 0x120a06ecf6f17dd) (w 0x2245d08cc50182 0x3743fb877f1252 0x1454289889d11ee 0x22b42f084ea89db)) (q (w 0x3744be894b09da 0x13ae289889d11ee 0x2ee47b80dd0175 0x23dc05d84eb1989) (w 0x13ae3fb8513113a 0x1fdc05d88f71989 0xe2419c885289db 0x25541b683d11066))))))) (q (q (q (q (q (q (w 0x1ac036815f035e 0x65430f838080d7 0x87c43489550b9e 0xc1c3fb89d9111a) (w 0x1ede2de88688c3f 0x424097861f10a5 0x1b24219817701c6 0x1fdc21b843900d6)) (q (w 0x37427688b7113a 0x1f242a08edf008a 0x1ae080897d198a 0xd6c1b689550329) (w 0x26741088684832b 0x22bc1af85fd053a 0x4bc42981951746 0x3540bb80e30212))) (q (q (w 0x38e45688b110fa 0x87c43489e910a5 0x9c40078207067e 0x2d5c10182f10182) (w 0x22b43fb88af1cf2 0x10de11e85d282ef 0xb64429833f04e1 0x6bc4aa83d50fde)) (q (w 0x30426e80b10326 0x5e410181950e8a 0x39e40bb8b57050e 0x21c4568ba3115e) (w 0x102c03580e30efe 0x33142a087c91dbe 0x13b444e88b7008a 0x2c606e810112fa)))) (q (q (q (w 0x17642f084371259 0x1ac071877f0162 0x13b445b889d115a 0x102c3e4804501ba) (w 0x25f466285411dbe 0x81c0b3406b8202 0xff2058c86912aa 0x20cc4298133025e)) (q (w 0x59c0b181af12ae 0x38c19f8ea681c7 0x3772058c09b0162 0x104c78f80c1084a) (w 0x40404d80b10026 0x2c623488b7113a 0x1edc071c5e10add 0x214c19e8a3882ef))) (q (q (w 0x1fdc25387f506b6 0x5e607188690bc2 0x5e221bc33d134d 0x25540bb88af0cf2) (w 0x22b405880e310d2 0x4044be84ed116e 0x297c3e4406b80d6 0x1ac02240b1843e)) (q (w 0x91a0bbc4eb0f06 0x31ac5ee8335077e 0x24404d808707fa 0x9e20bcc13702c6) (w 0x214a1dfc62d0c4e 0x42409b88af11f2 0x2e8435184170852 0x33142bf85068873))))) (q (q (q (q (w 0x13ae35187f70ad2 0x22da0bbc1771169 0x38c45644ed86f2 0x22d43db88b70adf) (w 0x95421984448ba7 0x956662840f09a2 0x22bc4568f750889 0x34fc29185b28c3f)) (q (w 0x19e41bc85dd04aa 0x22dc45780e310d2 0x30445bc4255915a 0x3a2442983b904aa) (w 0x22b407188690cf2 0x1e9c45b83790ba6 0x214a12ac8b502ee 0x105c28188a5154a))) (q (q (w 0x13440be861f0d36 0x22dc07188690cf2 0x95447b8439198a 0x82c2e988af116a) (w 0x146212ac7f7115a 0x4dc19e879701ee 0x38c4348e8910a6 0x1e9c2768255115a)) (q (w 0x22b221cc8b702ee 0x10ec1b045238b66 0x19e474488530a46 0xde445680e310d2) (w 0x5dc3d38439116e 0x11445a82550bb2 0x80c11c86fa84ab 0x3a144bc832110a6)))) (q (q (q (w 0x8f42e8436181ca 0x4bc6f0423d885a 0x257c70d83370bca 0x29fc429823b067e) (w 0x184c11e8e85008a 0x26c3d387f70a3e 0xb6411c826e847b 0x29c40b183d51d0a)) (q (w 0xcfc04d87f70e86 0x8f447288530182 0x1e9c0da88b706e6 0xe4c63a88b6847b) (w 0x13320bcc17910a6 0x34b40bc810315ce 0x239442941798fee 0x5e4022833f09da))) (q (q (w 0x5e63d3823d0136 0x5e211ec4d70199 0x5e60bb87c904aa 0x10e609982391085) (w 0x87c1578b830c61 0x1d0c1378271043a 0xc0406088af125a 0x26c45685bd0cf2)) (q (w 0x21a445a8255040e 0x4d427544cd82f2 0x1f8c1dd824902fa 0xeee33c85bd0772) (w 0x17fc241842b0491 0x294434d857d198a 0xfcc1fc82ab03ce 0x1bcc13782710776)))))) (q (q (q (q (q (w 0x16f43fb809b0182 0xeee10386790602 0xeea241cc4d0491 0x5e4434825502ee) (w 0x147c1b34179899a 0x6460c8844684ab 0x214c1c48c310f91 0x33142be8d3f0ce2)) (q (w 0x11433c80c11312 0xd9e47b88690f06 0x30420b843d1671 0x3b043f2443d915a) (w 0x23dc5d0850b0a0a 0x24b421e84cd8182 0x19e42de8301115e 0x21a40bc8367116a))) (q (q (w 0x13b44bd88ac86cf 0xd9c3d3804501de 0xd9e0bc878302ee 0x5dc3d3844b0069) (w 0x25e442981790f06 0xdac0bc878301de 0x22d40bb87a706ce 0x22d201ac045116e)) (q (w 0xd402288b70ade 0x144c45a403586ce 0xd41b3c89d02ef 0x22da01ac1790f06) (w 0xd445c87c911da 0x5e64298adb0a9a 0x10f60a1809d116d 0x170c0d88d4d1851)))) (q (q (q (w 0xdc06e84170f4e 0xd4458887d004e 0x22b445785a3125a 0x1f245ad8b84806f) (w 0xdc3bf8cd50a9a 0xc8c43e84690a2e 0x168c327844b16a2 0x1924457892d0e3a)) (q (w 0x6c601a88b9115a 0x15a4263832b1845 0x3352195c7f7198a 0x117c01b877f1632) (w 0x22dc32781b10656 0x22e41918b510896 0x168c45a892d006a 0x22e201bc8ad115e))) (q (q (w 0x135e0a180350fbe 0x11421e803710a6 0xa34277403786ce 0x10a4457842b0896) (w 0x1e0c5db84231962 0x4dc2858035006e 0x152a146c0370f06 0x10f619e8013184e)) (q (w 0x1eba275c7bb0f91 0x1f22276c013040e 0x11401a88b90f8a 0x9c228bc0370f06) (w 0x24465345238602 0x166a2a5c0370f06 0xe9c6a882070136 0xa3442980351172))))) (q (q (q (q (w 0x153428b88af10d2 0x1e0c2a58ae70a0e 0x3432283c7c9006e 0x15be3e4854b874e) (w 0x214c01a88b90182 0x145c4578045051a 0xc04683826e8b67 0x1141838d0d040e)) (q (w 0xdc3c1828d10a6 0x16cc28b88af10d2 0x26c2ef825e8b87 0x22d414688530b86) (w 0x145c45780370f06 0x97e2d98507082e 0x97c283c3a70f91 0xd445c828d10a6))) (q (q (w 0x23ac283885284bf 0x17ec6738c910092 0x129c23c8cfb06f2 0x1dfc12d82e305ba) (w 0x2442f0820b0ebe 0x1bc04d8097010e 0x22e402288b110fa 0x22744568035116e)) (q (w 0x1e0c43488b504be 0x12ac45c428d806e 0x97c44e88b7006a 0x24b411d826285bb) (w 0xb8e45685d90bc2 0x9b417a871b0439 0xbd628f823b04de 0x29c411c8e8502c5)))) (q (q (q (w 0x3043a182630957 0xcf43fb82f50a0f 0x97c14682dd10a6 0x97e43480370f06) (w 0xde43d38ce704b1 0xcf4171825f094e 0x22b414682dd10a6 0x1e0c02288b5116e)) (q (w 0xd8201bc869006e 0x14ac6758eeb0182 0xcfc1b687f71212 0xd445c88b701c6) (w 0x22da12fc8ad006e 0x22da146c03701c6 0x11216ec7c914ae 0x30bc6ca425f84be))) (q (q (w 0x314c3d342e3835e 0x1f243e2804486c3 0x145e01a88b9125a 0xd820bcc25f02f1) (w 0x38421b0c0e51b3e 0x6bc17183d1023a 0x17d4084836102be 0x21f41838bd700ae)) (q (w 0x97c42983951162 0x11401a88b9006e 0x4c0138179115e 0x10ac3ed80138a2e) (w 0x6bc5ed88b682f3 0xc1c0bc836102be 0xdc12f8853072a 0x4c57380351172)))))))) (q (q (q (q (q (q (w 0xd5c2d64013808a 0xc341618c910bf6 0x29ec1968c3b0c86 0xe544758a5309e6) (w 0x16a45d341798c92 0x5e4022836d133a 0x4c44e88b70c92 0x21f412f8853115a)) (q (w 0xdc01a88b91162 0x5e65bf87508027 0x1f22009c0131169 0x135c022425f8226) (w 0xc3600982e38f06 0x6c406089890655 0x114456809d01c6 0x214c0098783006e))) (q (q (w 0xd9c45b88b5061a 0x22da009c0130f06 0x6c601b809d86da 0xb9c6358c19115d) (w 0x25c048875f0efe 0x1bc01b82e30136 0x22b2171c8b50026 0x4c04d828d851a)) (q (w 0xa34022430d808a 0xcd41308338851b 0x4e41e882618712 0x24c04c877f03ae) (w 0x114186828d0362 0x4c01b82e310a6 0x21c00941b1916a 0x75c61c428d8362)))) (q (q (q (w 0xa3404480830ebe 0x18c5a78853072a 0xdc01a88b90362 0xb3c12340638026) (w 0x20e09c8bdd066a 0xdc45a80e30089 0x1e0a01bc8b7115a 0x5de031889d02ee)) (q (w 0x5dc01b809b0025 0x9c4165826c8027 0x5de3fa88ac806f 0x12aa0d8c4af116d) (w 0x141a0ebc26f0e86 0x1fdc10381b10136 0xb7443484f10b6e 0x26e402483fc8363))) (q (q (w 0xde46748ce7004e 0x129c327877719f6 0x22b42d182290416 0x22dc32481431162) (w 0xcf402288b50362 0x214a146c2dd10d2 0x6c4146817782ee 0x16dc45a892d008a)) (q (w 0x1f242b587728363 0x6c4457833f0026 0x13fc70c849e851b 0x2e1402280131206) (w 0xa342b58ab519da 0xcd20d8c8b70362 0x29741c481b10212 0xd3a0d8c7c9116e))))) (q (q (q (q (w 0x11fc2f082cb8416 0x19241b6865b174e 0x6c419e8869115a 0x22dc009828d008a) (w 0x6c60098eab116a 0xa3611d851f04dd 0x1a420fdc1fb1159 0x16f445c42cf8bc2)) (q (w 0x7ec45a42dd8362 0x181c33c866e83f7 0x29c20fdc3b903f6 0x26c0b180c10e86) (w 0x10e474282070fee 0xcc018893685c7 0xc36361846e8067 0x24dc4bc83650005))) (q (q (w 0xcb61b28e568657 0xd3e27e849d09f5 0x5dc0d888a51171 0xb7445780450212) (w 0x6c40fd88b882ef 0x22bc0bb880d10a6 0xee4680804505ba 0x5dc4068853067a)) (q (w 0x22bc02281b11172 0xde4376417785ba 0x214c3d38271060e 0xb8c03583010182) (w 0x22d427888b70136 0xb7402281b11172 0x2292035c177040e 0xa340eb4177825e)))) (q (q (q (w 0x13c43fb809b0182 0x26c00741b1867e 0x214c0228f630406 0x1ac43488b70362) (w 0x2c443441d78182 0x6c442981d700d6 0x1ba44d680448163 0xb640358869116e)) (q (w 0x21a2058c0b10606 0x22dc03581b181c6 0x1ae05888ad116a 0x112058c5e11159) (w 0x8e419b406b80d6 0xe643058a5283af 0x2e1468887ec83f7 0x168c50e86651226))) (q (q (w 0x83c2d742dd8c92 0x155c77e42e38bfa 0xc5c32e43618a22 0xd9e320863d0b5e) (w 0x2b52237c1090671 0x2634348825700e6 0xdd41b18f1501d6 0x3a241058cd701ce)) (q (w 0xeea039c3071d16 0xc9c45683811d12 0x1276022835b0fee 0x127624e868310a5) (w 0xcec24fc20b1159 0xcd61dc8321066a 0x12ae3d383270701 0xd6c3fb833501de)))))) (q (q (q (w 0x1f2462f84aa895f 0x4c3fb84af0212 0x12be022849d0f06 0x214c0228c330955) (w 0x1fdc24e8783095e 0x3da4007449d916e 0x1bc5cb80c106ee 0x3b640a9839d01d2)) (q (w 0xafc1fb81af0bd6 0x11ac1c48301043e 0x21f4482880d13b2 0x4c61487a71162) (w 0x16f4457825f060e 0x824464893684bf 0x343470c80118022 0x4740918307044e))) (q (q (w 0x22c43e487650247 0x13c42de88af0fee 0x48c1dd44ab8f06 0x22bc45884ab0f92) (w 0x48e3c184f10b7a 0xe24180820707e5 0x1e0c0918905101a 0x1142de88af04be)) (w 0x247 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2150150837085366486082543937691666),(2,1491011),(3,2150187977402165231815292388286483),(4,548888),(6,117656200593472),(7,8560081975006121230376),(8,9683608103135158432436172662698478708331592695814),(9,15033172057),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,80273342496821),(20,396334361072549893),(25,37936842579973),(26,140202765713497),(27,574473698252265853157117050920),(28,64986515060305552884154408),(30,1843415),(31,17047003262),(32,309514329519394953768709914653),(33,123708011634809),(34,52),(35,2555846072693502838372161886076950),(36,869295344135118995),(37,563000534513197081),(38,77380661164109204261437480),(39,262469887131795120965103624217),(43,34088551882759),(44,396355801549275143),(46,860288144343277592),(48,262464748901864310168371920935),(49,123159731503193),(50,21104029967045927035778136684175392798),(51,13825794191),(53,123155570753623),(56,3468384250458057990169),(57,2150192940043060627783320254881821),(60,2576175538225075449395465035399212),(62,968380035038945433),(64,140202833731774),(65,69521167556555819269013545),(66,84121834545192),(68,9195020328),(69,6378215870500947093125839023945103836222621865464691788333081),(70,114362498031749),(71,84121834528808),(73,9195003944),(74,84122371432488),(76,9731907624),(77,10268778536),(78,1008859097451700277),(79,1416263395516112242652503687298147957785083948),(80,490925348289355796),(82,262462633466165444101101944862),(85,923344037020311688),(87,8117504253867792375965),(88,1008872844031688745),(89,2576175536713696773401053931937817),(90,38387305919405649518141471),(92,100616455241791),(93,1148538315932450973),(94,11419163613188379750834852371817402961977720176671),(96,1908776),(99,172884213733364772104735740640730689028116),(100,2150158270771006118239077379776518),(101,130857387212871),(103,38388006918186353922859061),(107,20106622147804563773335467650491498502),(108,309514329334900468891244347396),(110,13825712261),(111,571992890830741529),(113,4612231009511999447081),(115,3837170492802037260324),(118,4464575992129231691817),(123,101165338640517),(127,720662262310944901),(130,119860593139845),(131,9445602264933259804712),(133,14647012049144898576388),(143,14352044306644888641580),(144,144296839149656702550584573363150118862852),(145,42540468434228363592824539859286491191),(148,1906764406485414754156016104947716),(149,8301998709598333878312),(150,122106193731489567057715232),(158,122106193817080500637327413),(159,963853893275656326),(172,574473998380395573859582402582),(174,69825498406943),(181,36874525164759746403885085),(182,37783396452457892075003929),(185,9777179714920376401947),(186,68726724984883),(187,1148524020133732499),(188,828762947488784520),(190,1153049061714567341),(191,35738087759892),(192,270246217769164845),(196,418865005472260125),(198,819740898182479925),(199,123315119551120690450546719),(200,67708000341193396977893512),(202,4462518872524992528125962727432245),(204,887265758219247657),(205,32040334685963855008620569),(209,3505277725408720265236),(210,89619191332988),(212,127558449922184),(213,20771155055679036032582681970187141152),(216,554655170651422874869273370665),(229,572014334193311791),(230,238718270792998917),(235,828762946817548328),(241,140202833322129),(246,563017579560869933),(250,14647264289761727758386),(251,140202833838287),(252,544992186539229222),(253,572025879065534511),(254,36573806527533659726225415),(255,37782769240641937972109348),(256,37782769240639186508480532),(259,106115288473640),(262,4612235510914550005837),(265,10773348923201055662084),(266,95118829854760),(267,26599578080277278052573206),(268,2535563674272599466825920662413334),(269,1076469719328677989),(270,11544076420),(272,299612623073407133235145809926),(273,13429792686745225437225),(274,247725470047789063),(276,4464575992130506661895),(279,262460819745340580137078677510),(280,299612320325443395514253123604),(281,10847144912193109417993),(282,100617059360808),(283,127005338427432),(284,100616522227752),(285,127005875298344),(286,7563957783479456989320),(287,540485285155414036),(288,968388282383106183),(289,84122438516868),(290,3247018792682128572423),(291,1035923583015108649),(292,1035927981531652230),(293,105565532897321),(296,9371648619713852612661),(297,7181353014),(298,8523364136589884194856),(300,828750302903738504),(302,123708212748441),(304,824241204375314472),(305,8560158545545769582632),(306,8117490719426792824966),(307,436884902143926289),(308,8560118009300832780328),(309,105565532651561),(310,8560118003803140194344),(311,8560118009300832550952),(312,8560118009300698333224),(314,66526292500535),(316,1153061708313092311),(318,67792777960636872757392821310898847776),(320,1806001728584532012),(322,1148541615004549206),(324,98531291680769657035685929),(325,7932789085460082188351),(326,8523224525002375233576),(327,3247018805876670799892),(328,8080543201829485658269),(329,8295760570141204126053177307054084),(330,102266259734690),(331,684626316519809057),(334,391845606865674271),(336,123709957578897),(337,1148524020469530799),(339,563017030140911676),(344,15906472125),(346,1008859095303921681),(349,79327204186965461012833467434564999974414723166814212),(350,563009331411722260),(352,572013781216280623),(354,995364245313331229),(356,94295812958372238088659832409040911835305419313946649),(357,257522056795323178491610308649),(358,62871743399174749788635270),(359,4464566958540355608614),(360,572025875709927444),(361,4686017983609626157081),(362,1013427577661104261),(366,172884213733463819398723349341585698930732),(369,4612154448320548741165),(375,68010157896526919519019161),(376,102266460979240),(378,69822587354720234349068328),(379,1148541614736023705),(380,11879686184),(382,1148544913673560226),(383,106114751537192),(384,12953460776),(385,11879456808),(390,311992928795602617047980539934),(391,2576106206630961520332417897013269),(392,262466260464953687277568049156),(393,262462633281675482617090310160),(394,31435797993673398306627605),(399,544994935452770340),(403,17114341551),(405,2535563670040953260794049395326994),(406,68723436593172),(407,572024226576769071),(410,5172569104406198788799263951724564),(413,106115288719400),(415,101717107744808),(416,68010305569533958764396599),(417,2150153315383665671491170120966166),(419,101717040627753),(420,4612122917624927748127),(421,4021840612566875078672),(422,441397847553171511),(423,396364601467985942),(426,4686035980413466746909),(427,68727664648261),(428,4021840609816753848364),(431,544994935452770372),(432,4685936918815997894663),(435,309517654655852345189554626581),(439,292758717542432797),(440,7084234341275205820440),(445,563009331411722276),(446,571992890360979485),(447,307041168638452088749129302044),(448,869298643609600157),(449,7895931612912455000124),(450,1012661551713503322250005446681),(469,4686036001306402545743),(472,311992928758686608703401328670),(473,168797668231356120405593579677318780289052),(474,77076142290418560287391904),(475,1040437629144195247),(479,1148538315932836017),(480,441403896880578610),(481,139650863194285),(482,563000535318700052),(485,869299743725125656),(491,1153045214363517088),(492,69827377619015),(493,4685968444013457104918),(494,1143997876289413173),(495,4686035993059998187599),(496,123709957603485),(497,1153049061714428077),(498,1941645),(499,2576128494387962280986937770975257),(500,9371765730346929995804),(501,684613670861070360),(502,11419163600937051020917271314082547591075187654681),(503,140203303641295),(510,9798992004),(511,3911115110478942609429),(515,32040039488516880866050069),(516,8523053361275547402280),(518,178125984538628),(520,97927455969281793736343561),(522,4464548944140570927126),(525,33551455035463848864268334),(527,1468220762757849094),(528,1468229558850871302),(535,963876435411075158),(536,1044962121572868231),(537,1035945575865442438),(538,140203236532400),(539,77378373722796522057474201),(540,9408708772935536533544),(541,123160135065756),(542,968380035038912647),(543,10537181277),(544,32946918338680239438708780),(545,144296838723706290810476723457673614516228),(548,108864805675048),(549,1008924527252922464),(558,15053020595190753755202),(560,64985740206965421769695272),(562,563017030409093165),(563,4686022491058282971183),(565,3246865675242600316933),(566,58034601211620937035071528),(567,104465886920727),(568,8523220017553651859496),(570,563007134804615245),(571,436900846807654432),(572,4612172464368526991401),(573,9683530061420486130592402781587626420600043618310),(576,110621361619237330831917126),(577,1035946124010438823),(578,3911115110478942609412),(579,1153052362061488304),(580,9445777924561254482056),(581,10939998248),(583,4686031507602312454169),(584,123707272642614),(588,69827377635407),(589,572025876515356719),(590,9408848402118855860320),(591,1008859096646230053),(592,8523364120095464931460),(594,968358042658701432),(595,4612154448317998604329),(596,7895778488878205689881),(598,144296340689155804304038070802436505927701),(600,366468034545300668343791296553),(601,7637834838364650610821),(603,123155772473377),(604,55011880748642503492304950),(605,9445746388368343933081),(612,1349327129689682042122809008945349451734753284),(613,563009333559205917),(614,9408848402119190642728),(615,55617339931266182043328598),(618,20771337627079353500935763046810386440),(621,314474552821518707808121888812),(626,1837518131762454546),(627,58337644489916271792726056),(629,67707778687504693529935925),(630,968380033025499176),(646,67103315980346163873636405),(652,64986884076245223230963766),(654,16948995741288587545664319651470974980),(655,15638257704),(657,8560158546095391178792),(658,48664872486584780191301656),(671,9445746396066401747101),(675,64986551935772705596440708),(677,4685936895723972141087),(681,127008022667399),(685,572024229798355023),(689,409875950441062425),(690,8264573720826233462804),(692,981902929958592674),(695,67704531835337497878372393),(696,2555846082366163931527589801771038),(697,77380661330747888837779609),(704,869295892279394343),(714,45943867181353914962714648),(716,83016819318822),(717,7932928698148310777911),(722,21104029996760115457125444461397688396),(723,4501496501875354517541),(725,4612140911129562161177),(730,436899197540294678),(733,31133492706767895395737625),(734,1148544913606451296),(738,110016861820443816769265708),(739,544994385696464934),(740,562985691240636436),(741,48854727042712330370368120658547875844),(742,8523220010955307024424),(746,1071984270166843558),(747,3579078226250094084125),(754,4706029114657854370562893027516456),(755,172884213733446485517684422509100114829365),(756,1044962120432017448),(760,990878239684608120),(763,3726535066004918345748),(768,1044943978355695656),(769,4611978786491718869033),(770,15906472108),(775,13503588686185123004494),(776,982950989995841404960120184855),(778,1892559),(781,77077581158981454863286429),(784,1144045712428351662),(785,3837386691972967079983),(788,64683176724174285696327733),(789,3468384250457051414559),(791,633902075611568394063201288385),(797,77077212210552893074104390),(807,4686036001857030864941),(809,37782953708079925550268453),(811,5172492349100341741548924230754405),(825,2150098845719631841347877252292612),(832,108864805740584),(833,1148536115432972441),(834,17614360195764928077464281604348329988),(835,1787965337157812228),(836,37782916828106973918961705),(837,1751958533056086060),(838,1823994134176776196),(839,1842008532686258180),(840,3837377660034230853670),(842,1365185175439756402694),(843,4095636603756207259692),(844,3285261),(845,1148539963723579554),(847,3252501),(848,153521189556928375632842383381),(849,140202431144086),(850,13758603417),(851,9683429698535198318474645002675892569377127677956),(852,309521583406448604964677025821),(853,3219739),(855,3318043),(856,3350817),(857,299611715862578624195939508249),(858,973058653721331985961728704552),(859,3252517),(860,4501446956782230888501),(862,3252519),(864,3350823),(865,1769972931565568044),(866,14352044320389790793794),(867,1783483730447679532),(869,1819512527466643500),(870,1842030525603495980),(873,3285297),(874,18740379584585983353618453),(875,7084121750183130693687),(876,4612122915975593189405),(877,4686035980413466746921),(878,11327819770378119439552339745835395582526547443718),(879,68009198620783145752141852),(882,572025878663061551),(883,85772108046369),(885,2150185501824687082370019671310342),(887,633902376256351068415522447400),(888,3252549),(889,1153061707910340784),(890,3318085),(892,702645112807104545),(893,8560113500203512963112),(894,3252551),(895,3318087),(897,14942340130748496445506),(898,1824007332880343058),(899,14610298737421724516418),(900,1787978535861379090),(901,1801492083522560018),(902,3318097),(905,1044962122244219016),(906,551278537853695001747594760707140239958037),(908,563003283292266521),(911,80273342496868),(912,262472305979671133941301526556),(914,968374536339922984),(916,15100198942),(917,824250550828695592),(918,32039781144017959102160921),(922,4575188882784862314521),(925,999917328668999800),(926,139652406165600),(928,7932924196748847415336),(929,1044961571749560453),(930,114362498097192),(932,4612122903329062166559),(934,1148544911525994536),(935,8301904129062719234088),(936,6789226065828122787972),(937,140752589668549),(940,563017030409134125),(941,3984965149811403989012),(952,1148544912331382946),(953,571983915489628299758756618280),(954,55617339931263982550155304),(955,549493036447866899),(958,126451958226985),(965,8117535774116509098116),(970,657600871001948200),(972,1013431426018902040),(973,114362363994247),(977,1044958823239434373),(987,1148544913605656640),(988,84122639843460),(990,5756068766864311230488),(1000,127007553274052),(1004,454893802491289620),(1006,562985691106353184),(1008,178128199131140),(1013,7084373967159050666048),(1015,391848905400557599),(1016,3911173669917072728105),(1018,463926290647785513),(1020,17614339910880350967769306588158156806),(1024,9445881505693752008726),(1025,454892702778163205),(1027,3984965149812410720297),(1028,3837386660635610390535),(1030,463901001746030614),(1032,119988322846223092274110468),(1034,15906611372),(1044,70126220825214540153864254),(1048,127008023117957),(1049,4611978782643293782047),(1050,563017027187785773),(1051,127008693756039),(1052,572025879400980509),(1053,17613609726801645568909298694829056021),(1055,3579091739247529680913),(1062,968375085693083783),(1063,85766269542453),(1069,869295893689606294),(1074,2150098844208105591415719610859524),(1080,262474118076966323544475885574),(1085,2150098844208105591415721020260358),(1087,119860593524856),(1089,7268841412844082880644),(1091,824242854582845560),(1093,3579082729849721847887),(1094,391848905400533023),(1095,31133566534277138246606880),(1097,80273342496888),(1099,1148541615004549255),(1101,11879620740),(1119,869295895434592406),(1124,468396903785209861),(1129,31434395847454166983286789),(1131,468400752277233669),(1137,292766964819165215),(1138,292766964819157021),(1139,8265105215405815439414),(1140,3800466176732373336143),(1141,69827377741886),(1142,572025878461472799),(1144,13503588675189469765710),(1145,4612231007314452406301),(1146,436896997308620825),(1147,17114521807),(1149,572025878662799391),(1150,4612122919274195558432),(1151,21103644531929143198848045331077283846),(1152,572008833413799958),(1153,423386749323337750),(1154,34088551882774),(1155,391847256133115935),(1156,69827377725500),(1160,373834506756661273),(1161,495453140528439366),(1162,140752589529248),(1163,833250051756654632),(1164,869283245211238424),(1165,140752589668572),(1167,4464548966684452061216),(1168,833201119059836952),(1169,15503909014),(1170,833231906056503320),(1172,968383332164452484),(1173,9445602263833815261329),(1174,1035951067718557792),(1175,869283249036443676),(1176,725165861937610782),(1177,55616233081574212350754844),(1178,140752589652128),(1179,30240126828564),(1180,262470492037476332793191841836),(1181,101167351906367),(1182,140202833854684),(1184,572025878327337013),(1187,12885925995),(1188,14499438108649850052614),(1189,13758603411),(1190,140202632290487),(1191,17614096554156082120668584334258864148),(1193,4612122919274396975136),(1196,3579082729849251946527),(1197,69825498669118),(1198,1144019321397624999),(1200,4612122903328927752212),(1203,13540410107939457957927),(1204,572005537026596895),(1205,689133764974657566),(1208,4464548966684451979286),(1211,563017030140600349),(1212,32989040254996),(1214,13758603412),(1215,7181500484),(1216,571992890495352870),(1217,123708817023136),(1218,6789122481387425824901),(1219,14610298719827592028177),(1220,15570935944),(1221,34088551882790),(1222,2150098843603716459575852614696964),(1223,562979093835186205),(1225,83569393803297),(1227,571992890025435153),(1228,8301926652010738950280),(1229,982950989995841389566151950340),(1230,32989040255012),(1232,574474000446755190729370959959),(1234,571992890495377446),(1236,1153052362061512877),(1237,1153052362061512908),(1238,562985691106377760),(1239,4685909891719534927897),(1240,8117414155484147056661),(1244,828762947488784519),(1250,69825297104947),(1251,3837386686477556654159),(1257,671084725137514518),(1259,29319698144455138075713561),(1260,30240126844950),(1262,3246865665346995552261),(1264,572025878662783005),(1265,8523260544995784310824),(1268,292764215905927199),(1274,7084252354570109820981),(1277,4685909892270431789088),(1278,562985690770677785),(1280,572004985123282975),(1281,633902376256387104909458383001),(1287,127008694296791),(1288,118210789040275),(1289,968374535333118072),(1291,77075810226458299862294551),(1292,864759304014979125),(1294,314470321470415540720478142508),(1295,3837386686477556441095),(1298,572025877991710751),(1300,557131354769459175420096356496),(1302,1153061707440578720),(1303,1153045214095073440),(1305,828750302903738501),(1307,13154099221),(1310,3246874684091592286213),(1313,4685909894469521760281),(1319,127008694124680),(1320,12685009052),(1321,69827377872958),(1322,127008693616775),(1323,572025877991792671),(1324,15101173908),(1325,100063880339479),(1326,572025877991768095),(1328,986374640124461203),(1329,9408668240540165488790),(1331,292763116058705949),(1334,17282012711237326575327518455906025508),(1336,70124449775646732236947588),(1345,3837386691972967055367),(1347,4612172464368527310884),(1348,2150190453584585897409895756611588),(1349,14647012062339038109700),(1351,4464503909243540373512),(1353,572008833413799961),(1357,34088551653395),(1358,869299739899117598),(1360,4685909892269961633817),(1361,3837386691973973729321),(1363,572017632325591071),(1364,140203236507841),(1367,391843407506776071),(1371,423386749323124755),(1372,968383331761438748),(1373,9371914363979785339006),(1374,279253416822431769),(1375,876604),(1376,311992928795602618697247981598),(1377,8389484636),(1379,563003834994483255),(1380,68725651243067),(1381,68725651234845),(1383,69827176046639),(1385,37480722203628425615786028),(1386,32038895664264827462058000),(1388,32039854998555396720312336),(1389,15503966423),(1390,4575283464424686755886),(1391,342311506240749574),(1392,58830852235300),(1393,968374535333118076),(1396,15101075613),(1397,1044962122244219013),(1398,68725651284027),(1399,468430992873758767),(1400,486445391383175204),(1401,31435871780665638412476448),(1403,15503909030),(1407,436884902009765913),(1409,468429892825489444),(1410,8523702366),(1411,69825297129531),(1412,141295700901952),(1415,17114652887),(1416,468430992873545735),(1419,572025876515348512),(1420,139653010940109),(1422,562985691508899871),(1425,1148545463832068262),(1430,869294795519344656),(1431,572024229395554366),(1432,9371914347487110922366),(1433,4686035980413332348953),(1434,247725469846462489),(1438,4095636594410358423596),(1441,17114652838),(1446,999917327058239608),(1448,14429905031),(1449,140202162053240),(1450,21103644601263457654040081686669410348),(1451,468430992873914404),(1456,178125984538633),(1457,139646299021407),(1458,37782953690066077199343648),(1459,119688342092277903713206338),(1460,127558852665510),(1461,3837197511650619736100),(1462,4612122915974922108945),(1463,4612122919274195189789),(1465,3579064714899979952159),(1469,1144037465621504209),(1474,69827377872990),(1478,3837386693622905561120),(1480,9445602264933595324561),(1481,463906499438460975),(1483,144296838723706290810476723457673614475268),(1484,468430992672694351),(1486,292766964148019217),(1489,17114652870),(1491,563017030878896181),(1493,563000534513254429),(1494,1035950524204638342),(1497,1148544911525945506),(1499,122060220588185),(1500,4686035998007867203613),(1503,828750302635262087),(1505,127008022642823),(1506,3579064714900986667039),(1508,1153051262550024368),(1509,4612122917624928198688),(1512,140752589668512),(1514,139652338819167),(1515,571992890495377430),(1517,562985691710398496),(1518,968375087236694163),(1519,3246865665347264126998),(1520,3579064696205866115094),(1521,3579064702802667421716),(1523,544991084745760809),(1525,752158319288533062),(1526,562980193548083220),(1527,14765236357),(1528,562985691106394148),(1529,3468384250457051414550),(1531,144296838723723621971026709771024144056324),(1532,7084369467407848358036),(1534,66524950208553),(1535,5963285946135070703064830202789928),(1536,887310291930628229),(1537,572010484896292931),(1539,4611978782643293773853),(1541,67074706038837),(1542,1153045214430208153),(1545,140200551833772),(1546,3579082729849721454623),(1547,463926291520200745),(1548,4464575966839121977352),(1550,7121267459154894831764),(1551,436897548205580319),(1553,14430101654),(1554,14352044306644888551455),(1556,562979093835128857),(1558,48384350642198),(1560,279253417023758361),(1561,562980193548083225),(1562,7674714813513627435144),(1563,292763115588919313),(1566,8818588628804915822788),(1567,571992890830938160),(1568,4464548966684452077590),(1569,571987392802840601),(1571,14899929223),(1572,436884901674221599),(1573,727940178971584252433408524294),(1575,4685936901221664596009),(1577,292763116192899092),(1578,14429659271),(1584,563017029805056045),(1585,1008928926910300366),(1586,563000534513369133),(1587,3247018815224130453511),(1589,127008022667411),(1590,85771571437601),(1591,14290539747242876090180290210366013444),(1592,4686017978110256078873),(1593,38388006918186353922916405),(1594,562985691710218269),(1598,8301827550826086908040),(1599,1044958821762605192),(1600,4685968439065587212313),(1601,3579064689608527872017),(1604,108864805601361),(1606,572010482681241625),(1607,262470492332655769768214151186),(1609,77379554359468630516039833),(1610,572025879535558743),(1612,9408884439711967740076),(1613,3246865663697728184328),(1614,3247018805876670799880),(1615,1153045214564393105),(1617,2150158271677774314969489882955825),(1620,252559716987521837668862312452),(1621,1035927977974374454),(1622,436884902009823263),(1623,4686035998006323879967),(1624,1144037465621504206),(1625,262463237744553761983627837444),(1631,19948751844240868136501252),(1640,77076142303916159324823576),(1641,572013781216305199),(1642,122060220588179),(1643,454892702778335252),(1647,8744747577974843482260),(1650,119687567288493311217205314),(1651,869283249036984348),(1653,14765203589),(1654,69827377741871),(1656,391847256133115929),(1658,4685869359323693703193),(1659,3246811621601711407121),(1661,68723436593188),(1663,572025878663061566),(1665,123709890871416),(1666,14610298723676822274079),(1668,824242854582845526),(1670,463904850171043881),(1671,68726725247027),(1673,828750302635253896),(1675,1000287590675154024491852832804),(1680,3247018800378709876743),(1682,423386749323370515),(1687,15089828501747556081668),(1689,7932928714642595979400),(1690,391843405895991315),(1691,68726724976693),(1692,574473998380409084658464571447),(1693,140754603008190),(1697,468429893160902701),(1699,5645383810372063952950),(1700,4612122903329531928601),(1707,69827377856572),(1709,454896551270432809),(1711,14905446628856175190060),(1712,3579060193706555678737),(1714,144296838723706290810587421937615168020501),(1717,262474118076930293647676858374),(1719,14905541226988472623148),(1720,27204004155144888637243396),(1722,119860593524860),(1726,4685909879624235933725),(1727,869283245211238428),(1729,262474421489161483201370275844),(1732,563009333223759925),(1734,9445881511203122577612),(1735,14905446628856040955950),(1737,563000534983155748),(1738,725163659088871452),(1739,725163654659670032),(1742,3246771085906328821767),(1745,3247018799279601066009),(1747,1013398437112578076),(1748,29139474259987),(1751,454899300049502253),(1752,869299743725289634),(1761,126451958226974),(1763,126452159684713),(1764,127558852403366),(1765,9408852910118408527992),(1766,4464503909244010176532),(1767,58337681405931764137042065),(1769,4685936913868196012054),(1773,1148541615004549240),(1777,3837386691973973352455),(1779,1405091241687656415246162025162602923925118998),(1780,633902377695440329134866563206),(1781,1153051262549860528),(1784,123615875086315979421130761),(1786,307041168638452088749129244700),(1787,307041168638461097597651427356),(1788,65977208004695),(1789,486445391383273513),(1790,3579064689608527888401),(1791,140752992198832),(1792,84122438541432),(1795,1153045214564720793),(1796,999920078253678749),(1797,123709957873817),(1799,3579091737048439324689),(1802,3247018792682598375431),(1804,562979093835259945),(1805,15503843494),(1806,140203236532443),(1813,66527500247070),(1816,1144040757646008425),(1818,1035911485299957784),(1821,9408668240540165521570),(1823,5719953972808401096545890828779538),(1825,572025875844210733),(1827,122105418783588687511167017),(1828,4095636590559383044100),(1837,2576118587844780141161545656901636),(1838,64985740238497216365363254),(1840,4685864843627626668057),(1841,292763115857379348),(1842,3210026233041367851033),(1843,4685864838129934131225),(1844,540479788402794549),(1845,69827041943607),(1846,36573585135079029607907335),(1852,8486511133004046704681),(1854,572007186361409558),(1855,1033125766064871882756),(1856,571987392802971689),(1859,262463237855265752723526688774),(1860,454896551404675113),(1861,454892702778236933),(1862,144296839433669864773165352837227412168722),(1863,31435797894589808457883654),(1865,17614339905927684190041041413173665798),(1866,968378385771577479),(1869,3468384250458058186783),(1870,572025326088396825),(1871,7084369465202650300469),(1872,83568722632727),(1876,15100780677),(1882,3247018800379179769864),(1884,455610297282771299240579661878),(1885,572012134163734583),(1886,3579082729849721724959),(1887,572024229596946497),(1890,85768417058849),(1891,727940178934492593807220351012),(1893,1906764406486337091359701582528516),(1894,1044949475913834641),(1895,77378373754333265394868369),(1896,17614035657403322253988199937570218005),(1899,3246865670295267778565),(1900,3246874672546653085716),(1903,120959433679001),(1904,4464548965035184226333),(1905,572017632124198943),(1906,1365185175439622160390),(1909,544749234625507592137553805444),(1910,15089733919008555704326),(1913,66527500754974),(1914,31738103217549949327040534),(1915,1035933475532513344),(1916,127557309071495),(1917,14631444613),(1918,3800452665933490757639),(1919,8486321985118030757917),(1926,69825297080375),(1927,127008022913177),(1929,140203236270263),(1930,262463237633904823839481896966),(1931,1572971),(1933,58830851842089),(1935,981893583572369541),(1942,1148545463832207567),(1944,67793163348703774077333719437120110609),(1946,779210706197250184),(1949,4612122919274195165201),(1950,1010196854899879905402200621122),(1952,968374535534575763),(1954,4685909879623765975069),(1956,572024230267854903),(1959,269902968640626434001976442908),(1964,4612140932571314167849),(1965,436884902009708561),(1966,292766963879632913),(1967,9371909813097198190624),(1968,562979092895604761),(1969,562985691240636452),(1971,16948995716527066676862577939511820292),(1975,121509860581509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2517491 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38ec45f8069048d 0xfcc151830105f6 0xc9c123425f8772 0x11bc5ef42478b7a) (w 0xeee1dc8338864f 0xeec3e4810919ed 0xc9c3d38b910ebe 0xcec12387830026)) (q (w 0x16f42b9804504be 0x1d7a123c3b90fee 0x6bc1fb8305056a 0xc9e1dc8e94856b) (w 0xc9c10f849f04ad 0x11412f833b00f6 0x1fdc2de85730f06 0xde40778334864f))) (q (q (w 0x2e44193875e866b 0x91c09d83350f4e 0x15cc3c18045056a 0x127409188530772) (w 0x692091c5bd116e 0x97a09dc017003a 0x85400741a58676 0x24c060869b0602)) (q (w 0x97e1dc8b90848f 0x224060823904c5 0xc9e155821c856b 0xcd656e830919ad) (w 0x184c3b882791ae9 0x2bbc188413b8276 0x35c76b8d4319ae 0x36a40de8e8f15be)))) (q (q (q (w 0xc7c23e87d51012 0x2254022820b01da 0x230c2d185e111aa 0x1fc4341885e8623) (w 0x233418880450f1e 0x235447b88c30276 0x142c20b8aa28277 0xc4611385990b46)) (q (w 0xa8a11ac2350665 0x8dc6e442a394a2 0x3046f542378a3e 0xeee0de8ed8863f) (w 0x1202237c2e71831 0x12060fc891312ce 0xfee10381eb07f5 0x9224ec2071925))) (q (q (w 0x127e00c8023003e 0xd4c1c382ef145a 0x280c1fd849d122a 0x11410381eb0916) (w 0xbdc24f42ef8602 0x167217bc1eb122a 0xff21a9c53d0aea 0x66011801f0032)) (q (w 0x233442f854b0fa9 0x1d3c3ba401f91c2 0x8e0f58049067a 0x28bc29f84bb0031) (w 0x257424e438783d6 0x81c1fd802304d2 0xbda245c51f0602 0x15d400c449d8af6))))) (q (q (q (q (w 0x2f44255c57b093f 0x123400c44af922a 0x123651783d70b42 0xf5c4d584b50b09) (w 0x921ebc9830b3e 0x9c2042c085011e 0x1caa047c2a9055e 0x227210ac337042a)) (q (w 0x44c1a142a980d6 0xd0e19180050726 0x12ee10986b70e61 0xf02221ce630885) (w 0xcfc69943c18a36 0x1e3c39a87b289af 0xd0e0dd834289e7 0x1f3225dc4bb0b89))) (q (q (w 0x9c2283c8c70686 0xe0210aca63042a 0x8d61dc81a5046a 0x1a1228bc1dd1309) (w 0x18440a7453f8212 0xaf22a5c323000a 0xdea15ec32d06b2 0x34141ac86b70426)) (q (w 0x33ea109c7dd163a 0x84c1d8864d0976 0xbac5b682bd01e2 0xf4415c86b50da2) (w 0xdb40ea87dd15fe 0xcfc51987508427 0x31921bdc1df0136 0x362225dc7dd0b12)))) (q (q (q (w 0x2e7468245738bf6 0x166636782ea8af7 0xc1c25684bb0991 0x12b62e48f63005e) (w 0x168c0fe841f1895 0xb60168b568977 0x1e3a264c1cf1dc1 0x373a2cec7d5037a)) (q (w 0x139c137459f85fe 0xcec17f80990b3e 0x53c6f8815489cf 0x16a623b819a8b43) (w 0x26c0bb81370429 0xf9431c42158676 0x7c426e8099019a 0x30418086f3017e))) (q (q (w 0x12244cc40cd8cf2 0x30404d820703d6 0x15c14d87f88913 0xe4c62482b707a2) (w 0xa3215bc9e90386 0x4bc1de808505e2 0x8ec19f83370666 0x184c11d85ce877b)) (q (w 0x3cb400c45ad8a3e 0x16ce309867904f2 0x102604480930811 0x184c28f84870b65) (w 0x1a72243c3010cf2 0xbc07a86d5023e 0x3d61078007800e 0xa40a980e90a39)))))) (q (q (q (q (q (w 0xeec6188113166a 0x391c1e8411f837a 0x6d453343bb87a6 0x93e1278936836b) (w 0xf4e18380e71e29 0x2034113811d0021 0x4618382251a1a 0xc1c5578e7f0655)) (q (w 0x16ce1dc8ece8a3b 0x1a4412d82bf0465 0x19e409142338416 0x16f633b8d3a8247) (w 0x2b222e1c3071c31 0x266c36345cf86ca 0x1f7416d83ec8ba3 0x3d8a1f6c1d515fe))) (q (q (w 0x110c5f145d38daa 0x110e0ea83071726 0x151a2e9c5d30b91 0xcfc09b809b01ee) (w 0x1061b980408a8f 0x110a1b9cc070f4d 0x75451e897906ba 0x5c00e83fc8887)) (q (w 0x1c643ce40178042 0x10543c7401d90a6 0x17433a40218f66 0x230a20acbb70f1e) (w 0x212a2f5c8cd1226 0x17d6002879d009e 0x24e2020c1cf0081 0x18a2ffc72118ca)))) (q (q (q (w 0x71c2fa40638a2a 0xd0c3e445f58f3a 0x15a21a1c8b110a6 0x37405d89291296) (w 0x2392308c01711ee 0x21d43ea87b3109e 0x3b14471461f90be 0x1e7c3ce879306da)) (q (w 0x196c31d8efe8c4f 0xde476283d10712 0x2b2c342462d8a6a 0x25e407980eb18ca) (w 0x212c437886d060e 0x189c1bc85350c5a 0xdcc3e44627800a 0x187c313885310d2))) (q (q (w 0x42420b861106e7 0x1de2313c5090a0a 0x17ac482801d803a 0x19c430381310712) (w 0x184412382791252 0x120c0848569082e 0x30428483e30a0a 0xc0433c869b0506)) (q (w 0x91e56d80170c4e 0x3d8c02080070b91 0x2a2c4ec40078ef6 0x91e123804484f3) (w 0x3bdc6e187491955 0xf8e123892d1b8e 0x142465581091001 0x11412383e30cf2))))) (q (q (q (q (w 0x110469b424795b6 0x8445b427784ee 0x13bc4e9876c8043 0xf8e2c9852b0a6a) (w 0x17420a86250ce1 0x12f45db83e30a2a 0x13633c804c87c7 0x21a43c1804f0f4d)) (q (w 0x1341f1803510fa 0xefc0f884b70042 0x24c22784dd1df6 0x42401286110826) (w 0x1424623850519aa 0xc8c1298bb70182 0xf402284f1048e 0x215c4898854809f))) (q (q (w 0x19c43038389120a 0x18441b986790cda 0x14143be8109082e 0x91e0278adb0a12) (w 0xdce3d480e30f3d 0x1dec1dfc0e30f09 0x25341f1c3730e32 0x141408486110042)) (q (w 0x13c1238bb70a12 0x22b409181b08043 0x22dc56d892d0247 0xf4022804f0042) (w 0x13e08182428043 0x54c074811108f5 0x21d2081c1bd02aa 0x2c2409d41118386)))) (q (q (q (w 0x166209dc66110ea 0x25e43bc41b1984a 0x30404d89888487 0x6220ac78f048f) (w 0x15fc2be8441848e 0x98400e447b8042 0x18443b68c0718ea 0x13444c484450a06)) (q (w 0x1dbc3bd80c1081e 0x642bc841508f6 0x76010857f0afa 0x3dc67585030321) (w 0x151c04d885f0b36 0x1e3c10386a5081e 0x15fc2be80190af2 0x90a0c8c0170042))) (q (q (w 0x1db4072804d06f2 0x26430884ef03e2 0xc7c4c48445102a 0x30420784d102fa) (w 0x64433c830108f6 0x15f400c8579003a 0x16ba00ec0210afe 0xf541cb838d15ba)) (q (w 0x3c3c46685a307a2 0x213c2f0820b0c3e 0x1a9443a87d51186 0x15fc2be801908e6) (w 0xdb44fa417d8042 0xb841ac8d888323 0xf441ea8397071a 0xdcc29a80e30f96))))))) (q (q (q (q (q (q (w 0x64352819108e6 0x5f4010857f0afa 0x90e21487d083e3 0x1e7c10585351755) (w 0x6435281f110d6 0x5f4010857f0afa 0x1dec1df878e82fb 0x217a0bec01d02fa)) (q (w 0x1dc434188cd0622 0x640be801d1186 0x5c010857f0afa 0x9862e1801083e3) (w 0x2afc3e588bb10aa 0x1fd43d54311894e 0xc441bc818d0f52 0x7c435287710d06))) (q (q (w 0x640be801d09e2 0x5c010857f0afa 0x7c43b8877c83e3 0x842bf857d0032) (w 0x7c600b817d003a 0x1db42a481050f15 0x1fc4253877906f2 0x743b887870f0a)) (q (w 0x103c3c7878902fa 0x15fc2be801903e2 0x1e1a188c0170042 0x7c418885df0ee2) (w 0x15f400c801d02fa 0x7600b80210afe 0x57c05380fb0049 0x111c2158503059a)))) (q (q (q (w 0x1a94636809709a6 0x15fc2be8019081e 0x92053c1af0042 0x414285844700be) (w 0x1db426986111296 0x7040db840f0e8e 0x6400e80a70ede 0x114010857f0afa)) (q (w 0x9611d8b22803b 0x55403780c1089d 0x14ac25e84ef01ca 0x18c2a6858d0b22) (w 0x642078579003a 0x17e010857f0afa 0x18441f184f310e9 0x3940a781090a16))) (q (q (w 0x15342c6852b09de 0x742bc80630286 0x15f400c805f081e 0x2b62053c0210afe) (w 0x1eb455c87a9111e 0x4ec38c852d0f42 0x320c084850b0c22 0x14ac27780e5029e)) (q (w 0x11cc2a6858d0b22 0xf1c00e857900c6 0x64207805f014e 0x17e010857f0afa) (w 0x25f413284d30481 0x1d2c20785490c22 0x7240e981bd0f26 0x5c2bf857d0032))))) (q (q (q (q (w 0x18c02f804480c7 0x1d7a00ec021003a 0x1bc04c87a71936 0x13343c189890c22) (w 0x7401a82470182 0x15fc2be80190af2 0x48c45b40358042 0x2c40108579003a)) (q (w 0xd400e80210af2 0x8ec392401d808a 0x24dc6fa89788043 0x17bc7a48252806b) (w 0x7043b7405f8be6 0x1de41e5859f0e8e 0x2712031c77b1242 0x3b8c49c40a78172))) (q (q (w 0x356c1ac40b1943a 0x37dc18e40b99c32 0x3d143e941058636 0x25f443f412391be) (w 0x2d4c47b80bb0be2 0x14ac46f813b802e 0x5f646e85350f62 0x5f40f8ccaf0fa5)) (q (w 0x4043d4417d91ba 0x37c3e442418f0a 0x213468983fc84cb 0x22d2166c09b1466) (w 0x620bec17d007a 0x10fc3d84311881e 0x21745a688dd0a6a 0x22d43c687d31886)))) (q (q (q (w 0x24a45308568863f 0x284c2858b510be2 0x217418f8b1917de 0x1ec429587d31886) (w 0x1e3446e86610a6a 0x69a18fc017116a 0x4ec3d8416982d2 0x14ac45a88dd0a6a)) (q (w 0x69e01e831f11be 0x21fa18fc89b04dd 0xdce61185090a4e 0x59c0b081310109) (w 0xefe0d3817d122e 0x232c67584a51245 0x102c46083bf182e 0x1ec408081dd09de))) (q (q (w 0x14ac45a88dd0a6a 0x5f60be8873034e 0x69e276874f0f71 0xe1a0bec03d02f9) (w 0x30a446e43878cfa 0x3321dfc7b1060e 0x278446f804d0546 0x217419d88dd056a)) (q (w 0x1ec445a8301077e 0x150400c404d8f1a 0xddc36340cd8a92 0xf2e54583bf86ca) (w 0x23dc05d85490031 0x237c05dc0170276 0x1343c687d31886 0x19e424382348277)))))) (q (q (q (q (q (w 0x2d3211ac0170676 0xf8e22f8b1901ba 0x104c23484231e3d 0x3d0220ac0dd0126) (w 0x284c449837301fa 0x8d415a83e3082a 0x136026813b10ba 0x21cc077896111b9)) (q (w 0x4ee3c688b5009a 0x2ec46f894111b9 0x21cc0be813b0f62 0x3bc11f404d809a) (w 0x22d409dc78d0f62 0x17c47a08892846b 0x308c1b98cb101ba 0x8fe5a883e30a12))) (q (q (w 0x131c223806f0295 0x284c06e84130846 0x310c42e823f0212 0x2ec46f87d3037a) (w 0xdce11a88b50f1a 0xb8c67d8a8904ad 0x176403788cb0b46 0x131c2228f1f0486)) (q (w 0x37420984690846 0x310c42e823f1426 0x237c46e820b0fa6 0x224446880bb1182) (w 0x2372121c0e901e2 0xdca0f8c8df03e2 0x1343c682350486 0x8d600b8294809b)))) (q (q (q (w 0x29c2121c0170701 0x5c4414295802e 0xe0600b877086e7 0x15a21f1c0171765) (w 0x5c6d8442b802e 0x113e00b861a887f 0x28a222fc0171dd5 0x5c72e4469802e)) (q (w 0xbf600b82fc88e7 0xed223dc0171251 0x5c10a43b5802e 0xef600b83bc842b) (w 0x1b7a0d2c0170349 0x5c2734483802e 0x129600b86ee890f 0x95221bc017086d))) (q (q (w 0x5c17a4255802e 0xbc600b82f085eb 0x298a230c01708c1 0x5c2a344b7802e) (w 0x13601e804c802f 0x1cea266c0fb0109 0x24ec4e244d18afe 0x3ac0798c6e89a7)) (q (w 0x23943e940f3860e 0x8f2273c7b106d6 0x12dc0f982f9015a 0x2b609b833f09ae) (w 0x21741d388eb11b9 0x1f4c46f81f38abe 0x135e0268017047b 0x8541518b530491))))) (q (q (q (q (w 0xc0404d826f09ae 0x1340a189250182 0x39ac686421590e6 0x85446588df10ba) (w 0x20c44944d7916a 0xcf409b843d01ee 0x854439804d09ae 0x89474744d7916a)) (q (w 0x37ec2ee83790bf6 0x1ec446087d311ba 0x135c341885d060e 0x22d40268873042a) (w 0x3d6446e42159196 0x48c3d844d79182 0x19c056887e8247 0x4dc39284d10d46))) (q (q (w 0x13404d84e710ba 0x22d410a8123078e 0xdac0be84d680cf 0x19e10a80670f62) (w 0x3c3c056c23d1169 0x10a45d1804d00ce 0x212033c03d00ce 0x48e0b2816101f2)) (q (w 0x1f4a0bec6790949 0x85646f88dd11f6 0x19c439807d0159 0x1f603380bb009a) (w 0x70c1c98bdb11b9 0x1d04056c85d0fa6 0x8f645a8067009a 0x313c42e8137047d)))) (q (q (q (w 0x8f4026806711be 0x19c05d807d1196 0x3c3c0f94067807a 0x13403387d311be) (w 0x1e8c449407d916a 0x2c3c03e8a0f106e 0x19c63584290bc6 0x150c00c404d809a)) (q (w 0x1f61b58d7c80cf 0x31fa05dc47d1271 0xf443441f38132 0x8fe65787be847b) (w 0x129642b86db1199 0x1f4a268c5111341 0x33b405244d78ad6 0x139e2b0856311d6))) (q (q (w 0x379a281c67b0ce1 0xbd2282c11b060e 0x2e5a204c33b0812 0xa4411a45438eee) (w 0x136425783d6846b 0x74c6ce42918cfa 0x14cc2fd836687af 0x156477a819b09f6)) (q (w 0x6f408a8511029e 0x1e3446888c111ba 0x13445388cb0fa6 0x7841568f348337) (w 0x1dc1388767043a 0x9c078814d00de 0x2adc09d88fd1b06 0x45446888f50ac6)))))))) (q (q (q (q (q (q (q (w 0x15643c681bd0a22 0x232c18080c10fa6 0x2374439833b114e 0x536026819b10ba) (w 0x57450e837708c9 0x53a0cdc649192a 0xacc55485271362 0x113c43f8631019a)) (q (w 0xe0430986f31932 0x275c46f87b10cf2 0x144408a885d1886 0x3043e9878d037a) (w 0x229c0a688730602 0xab40cb42b3809a 0x334121843f01c2 0xedc199833701fa))) (q (q (w 0x24c3ca8bb90f62 0xa3470d826911be 0xacc19d823b1e26 0x304180814d11ba) (w 0x134453851110e6 0x368a0a6c7d30f1a 0xb5c12141978a22 0x90e1828b910c6a)) (q (w 0x237c6e988fd08b9 0x10fc12186791796 0x34c06880a907ca 0x1d9c26e830503c2) (w 0x54c67b838500de 0x21740cb87b111ba 0x234444888cb101a 0x6f4288811510e6)))) (q (q (q (w 0x229c3e985590f1a 0x3ad2068c14d009a 0x113c495876700f6 0x237c3d8867907c6) (w 0x21741a38c4313ae 0x1e340de851110e6 0x3442f1814d0fa6 0x8d20cbc04d114e)) (q (w 0x2a41f286330c2e 0x2ac24980d310fe 0x117426e830503c2 0x33dc1c2806f0ece) (w 0x2f2c3d888fd02a6 0x65c78988df1772 0x53406885e311ba 0x224428881bd0ab2))) (q (q (w 0x1f4c08a887311a2 0x2ae3c6804d114e 0x1d4a068cc3310b9 0xfcc1dc8621096a) (w 0xac414180d10676 0x237461e840f0c0a 0x18dc5e48ae90f62 0x22d433e84d90602)) (q (w 0x13406088730156 0x8ec13440d18f1a 0xabc733885d0676 0x246c2c284630c0a) (w 0xbf46ff88df1a06 0x3041808bc901a2 0x134453867d0fa6 0x21cc05588b50f1a))))) (q (q (q (q (w 0x2ba446087b10b56 0x21cc05588b511ba 0x3d3c32c40ab8f1a 0x229a068c6491212) (w 0x2582069c04d09ae 0x17dc060414d81de 0x340c1f788c1032f 0x22d426c86770b2e)) (q (w 0x34c46f88dd029a 0x1e3405587b101de 0x37e4453414d8a9a 0x151449e4235809a) (w 0x237c11a88b50487 0x34e2a6814d01a6 0x4640a580530a01 0xf441cc89110dd6))) (q (q (w 0x34c468889111be 0x3bc055836b0df2 0x13445388c10f62 0x3040f940538f1a) (w 0x2ac0cb83ee8297 0x1e3446087b101de 0x53609d88b500a6 0x7bc20785f70295)) (q (w 0x534681891b1bb6 0x23040298677095e 0x1ec4077813b116a 0x14e3c680ab078e) (w 0x229c3e98511051d 0x4ee3c680ab009a 0xcca0a5c3dd0155 0x3be43cd80c104d6)))) (q (q (q (w 0x2bc2f8885d1826 0x1f4c2078a590fde 0x52c2a282431bb6 0x229c09d88b509b2) (w 0x14c05583c7009a 0x4ee11d84d0815f 0x9446588fd1b05 0x13fc4a988d1082e)) (q (w 0x52c07480f10182 0x2bc28881d501a6 0x1f4c732885d022a 0x229c05588dd0f1a) (w 0x125447a4025809a 0x14cc1c2845d0b22 0x254c3e980250b1a 0x2344448851103aa))) (q (q (w 0x1e34069804d114e 0x90a012c0ab11ba 0x9445a8a591bb6 0x14c05780e50296) (w 0x14e180817c804b 0x944055c1dd04b1 0x18c2057c0250136 0xc043098c99011e)) (q (w 0x13a429440d38cf2 0x1b40bd81630d02 0x19ac124801b00d2 0xaac31883f30772) (w 0x1d0c10e8287011e 0x134123887f01a6 0x1bcc04d827104de 0xa8c33c80c10602)))))) (q (q (q (q (q (w 0x245c057802500a6 0x1a646e8873004a 0x216a036c3050b65 0x1ec40ee8a33110e) (w 0x33ac4438656811f 0x19c4303861918c6 0x232c46085dd0cde 0x2be01283b9009a)) (q (w 0xcf40a5ce8910b9 0x23a0a6c8c1004a 0x237c744885d13c2 0x23e012814d1182) (w 0x230474480af10b9 0x3c4c0a540af8cf2 0x1a4460808f015e 0x1a6439858711ba))) (q (q (w 0x5e2047ca010fa5 0x2be19e80491c02 0x1ec40ee821510ba 0x21cc03488dd06f2) (w 0x33466f414b804a 0xf8c64c86310de6 0x1fd446585e30c26 0x217402981011182)) (q (w 0x940ee8679086e 0x23741bc87b10296 0xcda029c87300d2 0x13a034c33f0476) (w 0x7c4029404f81f6 0x2b605680528297 0x5360b181d7009d 0xcfc0608743110e)))) (q (q (q (w 0x2b4026809b077a 0x364a0bdc0250296 0x14c3d8836b0a6a 0x2374460817b0416) (w 0x21fc53083fc82fb 0x221c5d18425085a 0x14ac2ee8ceb1196 0x5ec4608f59094e)) (q (w 0x52c05688dd06da 0x5f4352810100a6 0x19ec2574053804a 0x52e33e8488815b) (w 0x21cc02988b5004a 0x5f630e85d482f7 0x229c42e8e6902f5 0x4bc042417b809a))) (q (q (w 0xcc41e1821c832f 0x52c02782390df6 0x5ec19f8c0102c6 0x22d4012809b0352) (w 0x37a20f8c0c100a6 0x19dc25b81d705f2 0xcfc026806903e2 0x13643a280c102f6)) (q (w 0x75e02988b5004a 0x6a40eb8413110d 0x940bd809b0182 0x229a0bdc053116a) (w 0x327a047c04d011e 0x7a433b89151bb6 0x2bc047885c83af 0x237452b887303d6))))) (q (q (q (q (w 0x14c45a80250fa6 0x23e02688a711be 0x21cc057c1eb0159 0x134453885d0fde) (w 0x23c02988b5004a 0x2041c483cc83e3 0x136433b85971a06 0x21cc173836b0366)) (q (w 0x1ec43e9817b03d6 0x14c45a8025011e 0x56c49d83cc83e7 0x221c1b581b314b2) (w 0x1340f98ddb05aa 0x7ac43982e703e2 0x22d404787d302f6 0x12bc01287b100a6))) (q (q (w 0x14c45a808f0cee 0x1340eb8766809b 0x14c45a808f004a 0x30346e58bd0809b) (w 0x23c33b804d03be 0x960128053116a 0x13618c8e870639 0x14e0f4809502f1)) (q (w 0x173a047c3b30b19 0x16d46c140958a5a 0xc1c08d89af08d6 0x56e2ab8511156e) (w 0x226049808907f9 0x360a0bdc14509fd 0x14442998589156e 0x2a1c18b865e8367)))) (q (q (q (w 0x7c652b87be83af 0x304a0f9c49b10f5 0x85604086191352 0xc1c18d8ee51339) (w 0x1f544b4885e846b 0x9464f0879c8493 0x9662228ef90865 0x9ae012830f0461)) (q (w 0x143638d6b04f1 0x15c6b542798646 0x5c454586ac8507 0xe7c1a88551120a) (w 0xc8c00286511e1a 0x3bc4ce802f191a 0x5c6183831b01d2 0xa1e1968a370b9d))) (q (q (w 0x3194363830d1021 0x1742146c3070b9e 0x1842e042a3865a 0x5d418d40618b7e) (w 0xaae2fa884a82eb 0x294475869714a5 0x6740cf88ea855b 0x11fc38a8732833b)) (q (w 0x5420cfcd370446 0x21820cec155033a 0xe2111c851003a 0xcec13182690862) (w 0xe611d851f0602 0x98e467801d1141 0x9a6470801d1151 0x2334135813b10bd))))))) (q (q (q (q (q (q (w 0x1c2c22b88f08277 0xb1c20d42af8e12 0x2e14475852d0932 0x157c5218aa1041a) (w 0x323c32942b18c92 0xddc2fe8d568567 0x1ce45b3860e858f 0xb4419682ac85ab)) (q (w 0x17bc64a88b085af 0x34dc7a785ce85f3 0xcc6601887c861f 0xd463e3801d0fad) (w 0xd9e43b801d10cd 0xe0644e801d1171 0xe66463816d115d 0x35c41a643b38f6e))) (q (q (w 0x5c21a6ca9b12b6 0xc1c6b243b786ca 0x14b41598276877b 0xc2467d8d370b9e) (w 0x182c1d48a5284ef 0x228c00e88d88567 0x21e400e88988787 0xddc0508174879b)) (q (w 0x89c2e383e68143 0xa7c49b4175804a 0x60461f429f92f2 0x1a84194418186d2) (w 0xf76183839f19f6 0x14c40c78a1d1709 0x19246ab865b0bf6 0x1a844ce418f86f2)))) (q (q (q (w 0xe545eb83550b92 0x162458b43e586da 0x156c2968b551272 0x168c17143e78c92) (w 0xb0c15f8a52885b 0x19240128acf059e 0x262c02b8ca88863 0xc241b1831a886f)) (q (w 0x11162d38318887f 0x102218ac6430629 0xa0c4d2440997ba 0x7444f4283872a) (w 0xf44544463918a 0x94232c5150026 0x124e04c800e8913 0x153442f8a930fa9))) (q (q (w 0x22a443a8adb0072 0xf43e44495919a 0x12de01c8852896b 0x1256012849504d1) (w 0x22da268c0b50fa9 0x125426888a9007a 0x4a24ac02504d2 0x122424a44d7807a)) (q (w 0x198c2a68ada8913 0x17bc46388a30786 0x122601284890be6 0x10a4508808904a9) (w 0x1256002888510f2 0x153441444898912 0xe544d2850d043e 0x123e247802489d3))))) (q (q (q (q (w 0x123c280c04310bd 0x144c09d88b710ea 0x4ee01288cd0a3e 0x4ec247cc710fa9) (w 0xbfc249413b804a 0x267445b8203052e 0x6842a685050a06 0x348402d815309fe)) (q (w 0xe2410f82bf1952 0x33c407880e913b2 0x225446a82310236 0x4ec47085130a3e) (w 0x942448875119a 0xa5c3a6885e852f 0x233409d88e110ea 0xa8445b42978912))) (q (q (w 0x7440ea854d0ed2 0x348402d815309fe 0x3a44ec83911952 0x8c408d8cf101e2) (w 0x144c44a872d0f66 0x217a0e8c02511aa 0xa5c0e882ff8b5a 0x1224466813b11c2)) (q (w 0x214c0de87be83a3 0x53c0a8806f04aa 0xa5e4918109007a 0x248c12a80931575) (w 0x13c474e82688127 0x17a442f4255804a 0x233428f842904aa 0x13fc0d087d48913)))) (q (q (q (w 0x32a4690805b02a6 0x33c407880e913b2 0x225413982310236 0xbfc01288a90a26) (w 0x2334454813b11c2 0x23209dc1d10912 0x37f45508769097a 0x42457188b70faa)) (q (w 0x9a42148923007a 0x95442f802509e2 0x9427888cd08ca 0x39241ed408d8276) (w 0x2abc08d89af039a 0x144c2ab8ab7060e 0xae418941a1804a 0x335c1678309138a))) (q (q (w 0x178c4d088c3043e 0x9428988d51906 0x14ea0e8c8a90aae 0x39f42c684770e4e) (w 0x1d40a381491dda 0x87c10585e104ae 0x3bc2f189a11186 0x155c0d0885f03a2)) (q (w 0x144c44a88cd0276 0x1d6012808d1152 0x46c4ec824f151d 0x12a40124147804a) (w 0x21d403a88b70a02 0x22a42478025011a 0x230a03ac025011a 0x2c241fa41499d12)))))) (q (q (q (q (q (w 0x1ecc0f0814906b6 0xd1c5f083890ed2 0xc8c08d8cf11ac2 0x23445485130276) (w 0x68643a8075004a 0x23340d08f1310bd 0x68643a807511c2 0x1f540f28da30f65)) (q (w 0x22dc0e8c67b095e 0x22a428988750342 0x1d44708025011a 0x3a41b4898c8343) (w 0x2f8c0a489d90716 0x235444a811b19e2 0x9428981d51dae 0x8cc1e48d168293))) (q (q (w 0x36a434686bf0776 0x524461820b0bc2 0x4ec0ea8e151dae 0x22a428988d5112a) (w 0x5260d08025011a 0x1da452c84ab0541 0x4541478cf701ca 0x1ecc0a488b70faa)) (q (w 0x1d447081a10e5a 0x225446a88a90a26 0x1d6012813b011a 0x45c0868a3d1965) (w 0x2f840e4843f053e 0x14012851501de 0x4141a6408d8646 0x141838979006a)))) (q (q (q (w 0x5c201ac08d0646 0x84401a83bd062e 0x168c5418221041e 0xb0419180050bb6) (w 0x12ea01ac025060e 0xef2046c5a315e6 0xc8c002836906ba 0xef2082c3071726)) (q (w 0xf444ce82990716 0x754221810507aa 0xc1c5c98323000a 0x107a082c0250a2a) (w 0x1bfc0308c4b0c12 0x4ee36186bb0d96 0x1640a8805103f1 0x2d5c3f085ae80b3))) (q (q (w 0x168c6c783170dea 0x5c600e873c8293 0x142c20b8beb066d 0x9428a8be10212) (w 0x2fbc57184d28343 0x290c047852b0782 0x167457987d516c6 0x217c19d81a10f66)) (q (w 0x371c46185a3006a 0x235444a85b710ea 0x9403a85150cc2 0x2254268403589e2) (w 0x23e012851511aa 0x35c56f81cb0669 0x20246d48af108fa 0x177c461820b182e))))) (q (q (q (q (w 0x1d444a808f006a 0x16742d44035804a 0x155c047c8d50faa 0x1d428a80351152) (w 0x34d465f4035804a 0x287c0c281c50056 0x24dc4bc8dcd151e 0x140407780250a26)) (q (w 0x22a401288b7112a 0x16dc6e388b7007a 0x1eca06bc875004a 0x22dc43a80d715d2) (w 0x22dc01e88a9091e 0x10c43a40d7804a 0x16dc6e3817510be 0x9445b80d7112a))) (q (q (w 0x1d401e88a9091e 0xd601a88b7004a 0x144c3ea8559011d 0x9403a803504d2) (w 0x144c0e88874811f 0xf4206bc8b7004a 0x5243438cbf0af6 0x3a446181fd171a)) (q (w 0x32740dd828f0052 0x23c06b87d5022a 0x23846e388d5112a 0xd413485130b6e) (w 0x230a0a4c02500ea 0xa3c07284ef0332 0x35c27985450faa 0x144c0a4808f116e)))) (q (q (q (w 0x1d401a826911c2 0x1444ec4035804a 0xcb413c82a31516 0x7d203ac979077e) (w 0x1d40008803055e 0xefc36182810e6e 0x25e418382d1065a 0x9428a8649065e)) (q (w 0x601a84950f9e 0x1f3428a82970f8d 0x1f1a000c0250002 0x276410f87cd15ee) (w 0x390c3e78279022e 0x3c4324832f076e 0x1efa000c0350002 0x1f343e387c10072))) (q (q (w 0xd424a82b10002 0x31a000c0250a2a 0x5ec4fd4075865a 0x23e2ab851507b2) (w 0x23c20d80950115 0x3254475820d00ea 0x5b413585570dca 0x161c0008c0305f2)) (q (w 0x9428a80350c92 0x2cc60184948003 0xd400083c7128e 0x1e92000c0250a2a) (w 0xd42045c7b5003a 0x9e204ac0250002 0x252063c30d00ae 0x9428a8307023e))))))))) (q (q (q (q (q (q (q (q (w 0x8ec2044095892a 0x1d3445540d78676 0xd9c04a822301ae 0x256012800104c6) (w 0x352451e867302a5 0xb6414c827100de 0x3d8c1a28aff0406 0xf1c01285150646)) (q (w 0x35e0ea803506da 0x24a08bc5ad1155 0x35c1118117003a 0x98c1e1851f012a) (w 0x24e0008025092a 0x15642c48ac30519 0x32a46908e6d02a6 0x3c407489d9057e))) (q (q (w 0x8c413a8cf10236 0x2560128515060e 0x1f5c3e0874d0f7d 0x404987cd012a) (w 0x1d3446c40d7806a 0x5b41cc894710b2 0xd42c3809501ae 0x25601280010126)) (q (w 0x28f41c580e90d4d 0x35241b6823104ea 0x7543ee83c7128e 0x1efa06bc0250a2a) (w 0x45e3e687d70b5a 0xf1c4a3816d01ae 0xd40008093012a 0x1fc1514001804a)))) (q (q (q (w 0x176c2d188031506 0xc1c1608323000a 0x74c3e580251c86 0x1a2c36386930a96) (w 0x23ec1918005077a 0xedc72183070582 0x23ec3e780250a2a 0x200c3118b968127)) (q (w 0x7446285db0b46 0xcb4023810d001a 0x141838979053e 0x9404983c30646) (w 0x2b1c29684e4812b 0x2a0c1de828d1dda 0x38c42d182e30c46 0x3a4006801d118a))) (q (q (w 0xc1c2db809501e2 0x24c1e18323000a 0x83c2314095804a 0x8ac1de8377133a) (w 0x2cd455e839d029e 0x145404a81bd0226 0xf0c1918005060e 0x162049c0250126)) (q (w 0x168c233813b1622 0x16dc28a87cb1b86 0x94168832d04a6 0xd400086490126) (w 0x11742fd81d6812b 0x294366807912b6 0x21542d1846700c2 0x942ad85b71956))))) (q (q (q (q (w 0x298421540618c92 0x1184508813901af 0xad43e3841512fa 0x14cc13b410d8f82) (w 0x215416380610b9e 0x3a43c9810d000a 0x94c38c809501ca 0x1924012855b0126)) (q (w 0x7e2002c0350002 0x10040058881045e 0xc0431940618162 0xb1c6ab886b0bf2) (w 0x181c060806106ee 0xd242998b85097a 0xacc2af8aa102ba 0x94c00281bd05a6))) (q (q (w 0x9428a855b0126 0x1601a80010c92 0x252c07e80d71421 0xad420a84611576) (w 0xd9c111800d003a 0x1c6404980050116 0x160128001006a 0x145465787c30165)) (q (w 0x18601283c7128e 0x176c2d18af304ed 0x173c074853308c6 0x941e68515065a) (w 0x84c2ed808c8127 0x1b2c36186ff0d76 0x41415c80610126 0x35244a38aff0fba)))) (q (q (q (w 0x141e3836d03aa 0x9428a8001006a 0xefc2968908800b 0x3c4776868708ba) (w 0x23ac106815b00ea 0x155c059816d156e 0x300c2ad82f90dca 0x14542c3864906c2)) (q (w 0x1a1c3714075804a 0x17cc13f8777075e 0x14cc0648dcc811b 0xb2414685550b12) (w 0x16ec6788275011a 0x8b4183846b0b6a 0x145408d89d90456 0x2b7c4bf408d804a))) (q (q (w 0x114c6e685b9156e 0x5b40de88f50ab2 0x46c4ec822d011a 0x236012851500ea) (w 0x5ba049c5331e79 0x13843258521156e 0x6cc4b840958a9e 0x2c628a85b50b12)) (q (w 0x2ce2aa89c70b21 0xc7427b86431895 0x1c3c261802b0b22 0x1b1436085a11a5e) (w 0x554299852d0126 0x1454059814f0232 0x343c18e40c9804a 0xae03b802b0696)))))) (q (q (q (q (q (w 0xac6978f31197d 0x164c2a784f70902 0x1d405980c90b1a 0x43c08c8155065a) (w 0x3bcc0128515029e 0x11aa015c025011a 0x84410040779206 0x326049868f0f96)) (q (w 0x1aec2df860d0d85 0x10644748bff0c82 0x162477e8ab70192 0x284015832d011a) (w 0xb2064c0250a2a 0x5cc06d402d8422 0xb465f807f0616 0x153c27b84f502a2))) (q (q (w 0xb620e80250a2a 0x130c04a86ab0e21 0xb42c5847515b2 0xcb403a87190902) (w 0xb601285150142 0xb403fcb991115 0x74c06487cb0b46 0x9428a80a10056)) (q (w 0xf5a015c0251de6 0x9428a8eed1a5e 0x24c13e402d81e2 0x9428a8b6d005a) (w 0x19046f18152805b 0x360c77682931a5e 0x3c4299852d0126 0x9428a80b301d2)))) (q (q (q (w 0x2b6423a87ca812b 0x2542c685930a9e 0x9428a80b3005a 0xb60128ef30056) (w 0x12040eb85fb1b05 0x173c07480f10f96 0x7b463040c9804a 0x168c03f80c881af)) (q (w 0x2c406b87cb0bb6 0x3c401681450b6a 0x9428a80750056 0x400280350f86) (w 0xeb40d6402b8f9e 0x32fc4a480c30dc2 0x53c20e8ab70b22 0x9fc13d81530052))) (q (q (w 0x6f447a8c1f0ab2 0x234015816d022a 0x1403a80250a2a 0x84a014c0350002) (w 0x4140ea80950bb6 0x9428a83c7128e 0x100c20286468057 0xcb42e7864d0056)) (q (w 0x41415c83b10612 0x251c57f87dd02da 0xf1c1b681d51a92 0x400280750052) (w 0x219a000c035004a 0x1625a889d0256 0x400287290025 0x22e43a68852800b))))) (q (q (q (q (w 0x1efa014c8af10d2 0x1f24015c7c10086 0x1fe0128231005b 0x3041f082910f3d) (w 0x1440a981af0f92 0x396c4ec8d6b0a9a 0x46c721839f074a 0x9428984f119e2)) (q (w 0x23603f80ef01e2 0x28c17480c503b1 0x1c9c34c86d30d62 0x11fc24b85390e46) (w 0x14140638659061e 0x146c31e84ff106a 0xa34633805b02a6 0xafc654805100aa))) (q (q (w 0x33c408d808d13b2 0x3a4016830704ea 0xd403f80f101de 0x9400285130002) (w 0xe7c235854280ab 0x46c2dd8cd31c86 0x144c183827519e2 0x940168649004a)) (q (w 0x2842828978805b 0x14e4228830e80ff 0x3bb43708727075e 0xa341e0807f1292) (w 0x11ac4ec822d0456 0x33c408d85bb1866 0x94289830704ea 0xd3c2b884fa80ff)))) (q (q (q (w 0x19142988537142e 0x942898c290096 0x21a445c88530676 0x12e012802b10fa) (w 0x2a746bf8679020d 0xac43488b910a6 0xb403f80250096 0x401a800500aa)) (q (w 0xae01e88a2800b 0x2272002c7cf0009 0xb64578869096e 0x1242025c03d10cd) (w 0xb4025c04b0086 0x1400080251886 0x11242a0842a805b 0x3943af897d09de))) (q (q (w 0x63c02c81b90f4e 0x4ec3668b1103fa 0x22b414385a3085a 0x21f42db892d0896) (w 0x310c42982b3113a 0x12a02ac0250026 0xb402a804b9886 0x140008035004a)) (q (w 0xb40b8800c805b 0x22c2016c001004a 0xae000802d0056 0x1cfc346841d0c1d) (w 0xb636686cb07b2 0x2c140388077106a 0x100c27183a10752 0x33d452e856b0c8a))))))) (q (q (q (q (q (q (w 0x9428981150c92 0x1e740f280ac80ab 0x85c0a9405990c2 0x16e08a8d2100b6) (w 0x9413a8f670461 0x6e455b8cbe80ff 0x144c6e68a8f0346 0x1660218058811b)) (q (w 0x21b443b85ad1095 0xa6012802900b2 0x25612c85750621 0x21dc3cf83ef0486) (w 0x28e27884d900b2 0x19e419d844f07e5 0x1e9c42983010772 0x16dc05188691172))) (q (q (w 0xa601280c10052 0x1ea41de85db05c5 0xef2051c0250f5a 0x21bc4358ef705c6) (w 0x16dc01280a315d2 0x9428985bb04ea 0xef417188ac8147 0x16ec05188b1125a)) (q (w 0x16c03f808d0b6e 0xa7459a846b0746 0xa4183827519e2 0x144c08a8da300aa) (w 0xd401280050056 0x46421040058002 0x15842708e7d09f2 0x1d646b7402988ae)))) (q (q (q (w 0x1f0c3e58c730e2a 0x295c32483c7128e 0xdb44848d5708fe 0x14e2015c0250a26) (w 0x1b3438087270052 0x251c015817f0142 0x355c23f849b078e 0x94289836d1212)) (q (w 0x554037847080ab 0xaac16c88850406 0x27f43968f61038e 0x398402a818301de) (w 0x941e38513128e 0x221421a889880ab 0x26b43ee86a705b2 0x251c1b681bb163a))) (q (q (w 0x3c401283c70a26 0xe242de405b81d2 0x45c28387d719e2 0x16e012851300b6) (w 0x16c118828f022d 0xd0a02dc0250a26 0x16c45788b90b5a 0x14012851300aa)) (q (w 0xf0202ac0350002 0x370c06885a3062a 0x251c1b687c30f96 0x102c2db8025078e) (w 0x16e072852b09de 0xdb448483ab14ae 0x1fe07780250a26 0x116c2b08efd10c9))))) (q (q (q (q (w 0x312a046c0250a26 0x23449c8d830016 0xc2c10886bb0bb6 0xc8436183590c86) (w 0x251c0bf80a10636 0xeac73081fb078e 0xdb44848d5708fe 0x2e03f80250a26)) (q (w 0x4543ee8c2d0d4d 0x251c1b681bb163a 0x3c401283c70a26 0x7dc24f407f81d2) (w 0x29642a287d70486 0x3bc03f808d8f26 0x153470440a381ca 0x3c27c801905e2))) (q (q (w 0x113411c8417084e 0x136404483fd1312 0x1e4c75480fd0182 0x1202058c08d0f7e) (w 0x1acc20084550bb6 0x191410180b10e5a 0x28418d83210a56 0x17240bf828f078a)) (q (w 0x144c4a3836d0146 0x1f22051c025078e 0x15400580a300fe 0x1fe01a80050002) (w 0x28c03f828f0f91 0x9428980550016 0x2e01a80050002 0x22ac52c82851279)))) (q (q (q (w 0x15604581710a8a 0x140058b330e51 0x9402a807f806a 0x3bc072800b0002) (w 0xe0459987c880ab 0x401a802500aa 0x19a02ac00b000a 0x1fc13240678a7a)) (q (w 0xd4002836d0002 0x24f41f7806680ff 0x103c14240678182 0xfbc03385ad04b2) (w 0x88c01e80c109b2 0xdb401e88ab12f2 0x15403f8381004a 0x9400080050016))) (q (q (w 0x38c44f4001806a 0x92002c03d004a 0xd400080050096 0x2ba43d240058e52) (w 0x12e2f0886a8017 0x1f22009c5150025 0x1561b680df00c2 0x17ec4ad8b2f0e05)) (q (w 0x11e467d80a50d96 0x19243e5820b0862 0x1f2a030c0251c56 0x2ff4030407f858e) (w 0x15401287c900fe 0xf2c744405584a6 0x1f2c18381cd0432 0x1fe74086491816)))))) (q (q (q (q (q (w 0x1fc78d85e11179 0x15602a807f804a 0x6743218b610b61 0x942f0820b19ae) (w 0x33430a8e788117 0x39407884ef081a 0x17ec3d386f10116 0x129c23c8f61077e)) (q (w 0x112c10585e10862 0x4c6218853115a 0x310c129889d004a 0x3b4158408b80aa) (w 0x40a051c02517ce 0x2204058cad900f6 0x14b4242855f0146 0xb4c29981bd1dae))) (q (q (w 0x22c0128aa10932 0x4c02a8c4304a6 0x256c05d4055804a 0x2942ad8c1715e2) (w 0x10c41638cfb055a 0x2c2045c6490416 0x2a84299852d0932 0x2051c2d30abe)) (q (w 0x1601a800500aa 0xb7202ac0a30049 0x33ec15684e70bf6 0x38c21882c708f2) (w 0x94289820b0bc2 0x2961b681f28147 0x2c642a804310d5 0x16a05dc0a10579)))) (q (q (q (w 0x11fc05d802b0756 0x24245d3849b0e5a 0x192405180b106da 0xae01285870a26) (w 0x20ea02dcbfd0049 0x51c7408e43073e 0x1f3c02d802b19e2 0x1c470c802c8057)) (q (w 0x138c1d083a9160a 0x29742b580771206 0x16c015811519ea 0xae01285130c92) (w 0x144c12280a10149 0xf7c068402d804a 0x2e40a286451cfa 0x67c23f8715025a))) (q (q (w 0xdb44848ba70936 0x3bc01285130c92 0x4015803480b7 0xb74156402b800a) (w 0x1784218875b0bf6 0x1c6012832d0142 0x22b4372807505ad 0xcb401684e700e2)) (q (w 0x144c17c81470142 0x8a4343402d804a 0xb1c67d82ad0d8e 0x16c456820b0862) (w 0x3a4078802505f2 0x106c37e802880b7 0x1d4047820d05aa 0x19243728c950aae))))) (q (q (q (q (w 0x16a014c0250a26 0xbe4016802900fe 0xd5c60b88ac8053 0x38641ec85ff167a) (w 0x240c27f83a10752 0x368c02a85631902 0xa408a8a5d0ad6 0x9428982f90c92)) (q (w 0xac01285130662 0x160008035000a 0x9423185e1094d 0xd40b8800d06da) (w 0x161c01280050002 0xae1a880248053 0x1c1c56c810b1bf9 0x17ec2c685930aba))) (q (q (w 0xd2425384790caa 0xf0c23185e11dae 0xac0de8025079a 0x9401483810026) (w 0x4e0028001006a 0x9428280590f81 0x21dc0f1879e8053 0x86467b80590eae)) (q (w 0x3d841bb8029022a 0x178407184a715c2 0x942898be70416 0x1ea40f187608053) (w 0x4546d18cf7118a 0xa43e580250a26 0x3d6423f82ca8053 0xa401a402b8d12)))) (q (q (q (w 0xa600280130002 0xdb401285e10055 0x22b444083ec8057 0xac1b680250a26) (w 0x4c2898001006a 0xb2a016c029004a 0x17841058f591606 0xb43e04055804a)) (q (w 0x3854343898680b3 0x1ec0e989dd04b6 0x2a745c887c90e96 0x14143c980590cf2) (w 0x1f5c02a835b06ee 0x17847b08da919f6 0x401a8be70416 0x940098513000a))) (q (q (w 0x1f3c3e5802d0052 0x214c1ad825e80b3 0xecc45687f100aa 0x1d7c3d388690cf2) (w 0xd4016816d1172 0x33dc6d18029000a 0x4c2898059022a 0x130a002c001004a)) (q (w 0x6f42c883850e2e 0x114c44488b10ab2 0x45467b800508b2 0x4c289800100b2) (w 0x1e42000c029004a 0x1e0c012801d0b2a 0x1de2002c001007a 0x743c8803911f6)))))))) (q (q (q (q (q (w 0x43b78783004a 0xe8415382dc8027 0x10b46ab88eb0bf6 0x2400987871c6a) (w 0x1dbc2af86490f12 0x9400e87910f06 0x1dec01e80010f0a 0x3d02002c001000a)) (q (w 0x2c4405b80fd02d2 0x121c09d83fd0e8e 0x18c1c483a9056a 0x168c47688eb0ef2) (w 0x1e2400987871c6a 0x10543c2877b0182 0x1e443c1876f0abe 0x40128781003a))) (q (q (w 0xdb41b2837706b6 0x1400083790eda 0x1e3c0008781007a 0x104c1fe40058002) (w 0x30404481a914aa 0xa648c82908027 0x2a404c821d0b99 0x6fc37381930e8e)) (q (w 0x1e6409f80e1035e 0xce41cd836d07a2 0x8ec02e877b1c36 0x1dbc51287790086) (w 0x1e0c00980150036 0x143c7802509e2 0x8ec4d0401b8002 0x1de47508158805b)))) (q (q (q (w 0x6c2ab850f005a 0x400280c1004a 0xc0c4a581ee8037 0x4c1f78019095e) (w 0x387433b82fd086a 0x36bc00340358182 0x43c480090ef6 0xc1c01280050a1e)) (q (w 0x19e46688d3a800f 0x1e0c2d68779000e 0x6c3c88785006a 0x400285b70f1e) (w 0x1e3c0218370800f 0x8d200dc0250002 0xa43bd836d06aa 0x1de41838a251506))) (q (q (w 0x1e3c32487770036 0x1e0c1f587850b46 0x6e012800109e2 0x1e4403383ef0129) (w 0x13c43c184d90036 0x1c3c380c1000a 0xf9c484401b8002 0x43c4800906da)) (q (w 0x7041a4819a806b 0x1dec24387470ede 0x174106876d006a 0x192432789e10dca) (w 0x1e141f5878f0b46 0x1c3c380c10012 0x155c012850f0002 0x179a01ac01b000a))))) (q (q (q (w 0xeac2d187790d72 0x1e3c3c280350c92 0x1e1c3c480090aae 0x6c2878001000e) (w 0x328a01ac025000a 0xd241ea8b1d0a66 0x264c75e8bc50166 0x243bd836d0ede)) (q (w 0xfac00d850f0f12 0x43c780070f0e 0x132a01cc005004a 0x12f43b686390bf2) (w 0xfe40d28525089e 0xe433c83010676 0x143c00380c100ba 0xd43c8878f0036))) (q (q (w 0x16600280250002 0xd245b680b31271 0x1dbc3a381af053a 0x33442278b9107ee) (w 0x1db401c86790602 0x1643bc86a90c46 0xfac3c785a305c6 0x143c01a87910f0a)) (q (w 0x30400387870036 0x1400087890012 0x1ef42534005804a 0x1784071877b15d2) (w 0x943c780050f0a 0x3c0010f06 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,10200981529),(1,2150150837085366486082543937691666),(2,10200981544),(3,10201333813),(4,548888),(5,1013427576855248924),(6,117656200593472),(7,8560081975006121230376),(8,17614380569790557116990148299632926744),(9,127008693698600),(11,118209782161448),(12,14631420108),(14,17114521721),(15,9371981917422627495977),(16,1040449723704746024),(17,1013416031312617512),(18,983093),(20,70125999536358091003248664),(21,37782658501624651365916713),(22,574474000446579533850625105960),(25,37936842579973),(27,574473698252265853157117050920),(30,1843415),(31,17047003262),(32,4612122915974184181789),(33,123708011634809),(34,52),(35,2555846072693502838372161886076950),(36,869295344135118995),(37,864757655955570729),(38,262463237560104336745761579014),(39,10268876934),(41,8301863596116317184040),(42,37782658501624651030372393),(43,34088551882759),(46,860288144343277592),(47,69826169716801),(48,172884213733446477054244301378730292748318),(50,21104029967045927035778136684175392798),(51,140202833854504),(52,1040432129505411112),(53,123155570753623),(54,9445881489759424159889),(57,2150192940043060627783320254881821),(60,2576175538225075449395465035399212),(62,4685909879623900373021),(64,140202833731774),(65,69521167556555819269013545),(66,689131016530862120),(69,172884213733456389943807518447147061420062),(70,1013391288474779676),(73,123315045764145496264917058),(77,10268778536),(78,1008859097451700277),(79,1416263395516112242652503687298147957785083948),(83,6752256010987735072819),(85,869295893689606280),(86,140202833617056),(87,140202833617049),(89,31435871776157090915672096),(90,38387305919405649518141471),(93,37782621554081212985098260),(94,11419163613188379750834852371817402961977720176671),(96,1908776),(101,130857387212871),(102,14832746653),(103,38388006918186353922859061),(105,77077581330120440263278632),(107,68725651185709),(108,309514329334900468891244347396),(110,13825712261),(113,4612231009511999447081),(115,3837170492802037260324),(121,14290539747242876200860757401805168646),(122,144296673280108484984461724082789865947157),(123,101165338640517),(127,720662262310944901),(136,864759304685887519),(144,144296839149656702550584573363150118862852),(145,55616491367525793296457768),(148,1906764406485414754156016104947716),(158,122106193817080500637327413),(165,123708011388968),(166,6789226061979630764072),(172,574473998380395573859582402582),(174,69825498406943),(181,36874525164759746403885085),(184,118205956694112),(187,1148524020133732499),(188,828762947488784520),(190,1148545463832141990),(192,571992890495377453),(196,418865005472260125),(198,819740898182479925),(200,864776898751209525),(202,4462518872524992528125962727432245),(203,6752197464743005823016),(211,68010010322570479605555240),(212,127558449922184),(213,20771155055679036032582681970187141152),(216,2150096369234573811413553359609872),(218,292763116058697757),(248,6715186868708268580918),(255,37782769240641937972109348),(256,37782769240639186508480532),(259,106115288473640),(262,4612235510914550005837),(266,77380661339772681620938935),(269,1076469719328677989),(273,819724409534857270),(274,247725470047789063),(283,15503581224),(285,127005875298344),(286,118210385674304),(287,55010810828463633773019189),(288,81920327385112),(291,13758570536),(292,819724959492014167),(293,105565532897321),(296,55011880748642503492026421),(302,123708212748441),(304,20771337627079958775488805403141333016),(305,1035897191648772182),(307,436884902143926289),(308,69277555040342),(310,8560118003803140194344),(311,8560118009300832550952),(312,8560118009300698333224),(321,21103644621062941758269228964055973928),(324,98531291680769657035685929),(325,7932789085460082188351),(330,8560113493055814828164),(334,391845606865674271),(335,30240126902292),(340,123159664861280),(346,106115154108456),(347,262474119515861905838128300063),(349,79327204186965461012833467434564999974414723166814212),(352,572013781216280623),(354,995364245313331229),(355,572025878931218477),(357,257522056795323178491610308649),(358,7932928701998010933288),(369,4612154448320548741165),(375,77380661308229890298028072),(378,8523265057949247143976),(379,77380661308237037861806133),(380,1008876143908839511),(384,12953460776),(385,11879456808),(399,70124486687155874228633640),(403,12684927108),(405,2535563670040953260794049395326994),(406,68723436593172),(407,572024226576769071),(415,101717107744808),(416,68010305569533958764396599),(419,101717040627753),(420,4612122917624927748127),(421,4021840612566875078672),(424,69277353426974),(425,9445881507354026573984),(428,4021840609816753848364),(431,544994935452770372),(435,864760405808562240),(439,292758717542432797),(441,887309742174822532),(445,1013410532009648168),(446,571992890360979485),(447,307041168638452088749129302044),(448,1008875593884500054),(449,7895931612912455000124),(451,1013428126611644569),(474,9408708775685859410080),(479,14610384314609596538926),(489,2150192929464553828238399742648326),(492,69827377619015),(494,314474551087313074802256969749),(496,123709957603485),(497,140203236270257),(498,4686035980413466746904),(500,9371765730346929995804),(509,77379554359467530467352616),(510,9798992004),(511,3911115110478942609429),(515,32040039488516880866050069),(518,178125984538628),(520,97927455969281793736343561),(535,963876435411075158),(536,4686036000204541780009),(537,1035945575865442438),(539,2068969206398035638029838276771844),(540,9408708772935536533544),(541,123160135065756),(542,968380035038912647),(544,119860593106984),(546,36876259343362904878915634),(558,15053020595190753755202),(559,66497709304866584105386116),(561,69277353541718),(564,68009198580256246663946384),(566,58034601211620937035071528),(567,36573806365385931802943496),(569,7932789082711437377590),(571,436900846807654432),(572,4612172464368526991401),(573,118210855846020),(577,8301904128513232019484),(581,633902075427069407784795840552),(582,9445800442560465469600),(584,123707272642614),(588,69827377635407),(589,572025876515356719),(590,77380661308246383710642229),(592,8523364120095464931460),(594,69519949814697239953973289),(595,4612154448317998604329),(598,93547158577385726305920662905608164003086098938167320),(599,140754602959008),(600,366468034545300668343791296553),(601,7637834838364650610821),(604,55011880748642503492304950),(612,4464548965035184496669),(613,563009333559205917),(614,689132665798303784),(615,55617339931266182043328598),(616,38387970042729648987062337),(618,20771337627079353500935763046810386440),(619,14429192281),(621,314474552821518707808121888812),(628,574474001627490926632710365237),(629,67707778687504693529935925),(630,968380033025499176),(651,7121271961105254645893),(652,64986884076245223230963766),(654,170158797496119206808984392884679925186564),(655,15638257704),(657,8560158546095391178792),(671,25091328610893871687006314351854501892),(681,127008022667399),(685,572024229798355023),(690,8264573720826233462804),(695,67704531835337497878372393),(697,4612140932572455116853),(704,869295892279394343),(722,21104029996760115457125444461397688396),(726,140203236188200),(730,436899197540294678),(737,562980193548214313),(738,110016861820443816769265708),(740,562985691240636436),(741,48854727042712330370368120658547875844),(743,68725651234869),(745,37781330218940160975011864),(747,3579078226250094084125),(754,4706029114657854370562893027516456),(755,172884213733446485517684422509100114829365),(768,1044943978355695656),(769,4611978786491718869033),(778,1892559),(785,3837386691972967079983),(788,64683176724174285696327733),(789,3468384250457051414559),(791,633902075611568394063201288385),(834,17614360195764928077464281604348329988),(835,1787965337157812228),(837,1751958533056086060),(840,3837377660034230853670),(842,1365185175439756402694),(847,3252501),(852,309521583406448604964677025821),(855,3318043),(862,3252519),(865,1769972931565568044),(867,1783483730447679532),(869,1819512527466643500),(870,1842030525603495980),(875,7084121750183130693687),(876,4612122915975593189405),(877,4686035980413466746921),(878,11327819770378119439552339745835395582526547443718),(882,572025878663061551),(888,3252549),(893,8560113500203512963112),(895,3318087),(897,14942340130748496445506),(898,1824007332880343058),(902,3318097),(905,1044962122244219016),(911,80273342496868),(912,262472305979671133941301526556),(929,1044961571749560453),(930,114362498097192),(935,8301904129062719234088),(941,3984965149811403989012),(953,571983915489628299758756618280),(958,126451958226985),(1004,454893802491289620),(1006,562985691106353184),(1013,7084373967159050666048),(1015,391848905400557599),(1016,3911173669917072728105),(1018,463926290647785513),(1027,3984965149812410720297),(1030,463901001746030614),(1048,127008023117957),(1049,4611978782643293782047),(1051,127008693756039),(1052,572025879400980509),(1055,3579091739247529680913),(1063,85766269542453),(1080,262474118076966323544475885574),(1094,391848905400533023),(1099,1148541615004549255),(1124,468396903785209861),(1129,31434395847454166983286789),(1131,468400752277233669),(1139,8265105215405815439414),(1141,69827377741886),(1142,572025878461472799),(1145,4612231007314452406301),(1149,572025878662799391),(1151,21103644531929143198848045331077283846),(1152,572008833413799958),(1154,34088551882774),(1155,391847256133115935),(1156,69827377725500),(1162,140752589529248),(1167,4464548966684452061216),(1168,833201119059836952),(1169,15503909014),(1175,869283249036443676),(1176,725165861937610782),(1177,55616233081574212350754844),(1178,140752589652128),(1179,30240126828564),(1180,262470492037476332793191841836),(1187,12885925995),(1191,17614096554156082120668584334258864148),(1196,3579082729849251946527),(1197,69825498669118),(1204,572005537026596895),(1205,689133764974657566),(1208,4464548966684451979286),(1211,563017030140600349),(1212,32989040254996),(1216,571992890495352870),(1221,34088551882790),(1222,2150098843603716459575852614696964),(1223,562979093835186205),(1227,571992890025435153),(1230,32989040255012),(1237,1153052362061512908),(1238,562985691106377760),(1244,828762947488784519),(1251,3837386686477556654159),(1260,30240126844950),(1264,572025878662783005),(1265,8523260544995784310824),(1280,572004985123282975),(1292,864759304014979125),(1294,314470321470415540720478142508),(1298,572025877991710751),(1302,1153061707440578720),(1305,828750302903738501),(1319,127008694124680),(1321,69827377872958),(1323,572025877991792671),(1324,15101173908),(1325,100063880339479),(1331,292763116058705949),(1334,17282012711237326575327518455906025508),(1345,3837386691972967055367),(1363,572017632325591071),(1367,391843407506776071),(1375,876604),(1376,311992928795602618697247981598),(1385,37480722203628425615786028),(1386,32038895664264827462058000),(1389,15503966423),(1396,15101075613),(1397,1044962122244219013),(1398,68725651284027),(1410,8523702366),(1411,69825297129531),(1419,572025876515348512),(1422,562985691508899871),(1430,869294795519344656),(1432,9371914347487110922366),(1438,4095636594410358423596),(1441,17114652838),(1448,14429905031),(1456,178125984538633),(1458,37782953690066077199343648),(1460,127558852665510),(1461,3837197511650619736100),(1462,4612122915974922108945),(1463,4612122919274195189789),(1465,3579064714899979952159),(1469,1144037465621504209),(1474,69827377872990),(1480,9445602264933595324561),(1481,463906499438460975),(1494,1035950524204638342),(1499,122060220588185),(1503,828750302635262087),(1505,127008022642823),(1506,3579064714900986667039),(1509,4612122917624928198688),(1514,139652338819167),(1515,571992890495377430),(1517,562985691710398496),(1526,562980193548083220),(1528,562985691106394148),(1529,3468384250457051414550),(1531,144296838723723621971026709771024144056324),(1532,7084369467407848358036),(1545,140200551833772),(1546,3579082729849721454623),(1547,463926291520200745),(1550,7121267459154894831764),(1553,14430101654),(1562,7674714813513627435144),(1563,292763115588919313),(1568,4464548966684452077590),(1572,436884901674221599),(1575,4685936901221664596009),(1577,292763116192899092),(1578,14429659271),(1589,127008022667411),(1593,38388006918186353922916405),(1594,562985691710218269),(1598,8301827550826086908040),(1604,108864805601361),(1610,572025879535558743),(1617,2150158271677774314969489882955825),(1621,1035927977974374454),(1622,436884902009823263),(1623,4686035998006323879967),(1624,1144037465621504206),(1640,77076142303916159324823576),(1643,454892702778335252),(1650,119687567288493311217205314),(1651,869283249036984348),(1653,14765203589),(1661,68723436593188),(1663,572025878663061566),(1668,824242854582845526),(1670,463904850171043881),(1682,423386749323370515),(1692,574473998380409084658464571447),(1693,140754603008190),(1699,5645383810372063952950),(1707,69827377856572),(1709,454896551270432809),(1711,14905446628856175190060),(1717,262474118076930293647676858374),(1734,9445881511203122577612),(1738,725163659088871452),(1739,725163654659670032),(1747,1013398437112578076),(1751,454899300049502253),(1763,126452159684713),(1795,1153045214564720793),(1797,123709957873817),(1799,3579091737048439324689),(1806,140203236532443),(1823,5719953972808401096545890828779538),(1825,572025875844210733),(1846,36573585135079029607907335),(1856,571987392802971689),(1860,454896551404675113),(1861,454892702778236933),(1862,144296839433669864773165352837227412168722),(1865,17614339905927684190041041413173665798),(1869,3468384250458058186783),(1871,7084369465202650300469),(1884,455610297282771299240579661878),(1885,572012134163734583),(1887,572024229596946497),(1891,727940178934492593807220351012),(1893,1906764406486337091359701582528516),(1894,1044949475913834641),(1896,17614035657403322253988199937570218005),(1903,120959433679001),(1915,1035933475532513344),(1926,69825297080375),(1927,127008022913177),(1929,140203236270263),(1931,1572971),(1933,58830851842089),(1949,4612122919274195165201),(1952,968374535534575763),(1965,436884902009708561),(1966,292766963879632913),(1967,9371909813097198190624),(1969,562985691240636452),(1975,121509860581509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2517491 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3b1c24c883f05d9 0x1aec34586cf167a 0x33ec16384310d86 0x2e1400087890416) (w 0x142f080070abe 0x4e4053401b804a 0x95c1fe8cd7043e 0x10345b080270062)) (q (w 0x19542af801b182e 0x11e45a880610bf6 0x1c00480e3094e 0x1e2421886cd0dee) (w 0x1784163820b19f6 0x743c880050f0a 0x9e19180250002 0x9c3bc88fb0edd))) (q (q (w 0x1e0400e8791000e 0x43c780250002 0x6c32081fe804f 0xddc10584db0b4a) (w 0x243c4808b00aa 0x155c10685e10056 0x192400380050a1e 0x9400080270f1e)) (q (w 0x13540e08f5e8037 0x1bc400d841100f2 0x1b9464a808b077e 0x13c43c480090cc2) (w 0xddc015820b19f6 0x1c28785e100aa 0x4013878f000a 0xffc403401b804a)))) (q (q (q (w 0x164432a8201097e 0x7045b683490b1a 0x2e443b787470ab2 0x17400d87910cf2) (w 0xd6c10587890646 0xde43b6802b0ef6 0x1c28785e100aa 0x94013878f000a)) (q (w 0x234c094401b8002 0x155c5128cff02b2 0xf8c1f940318a1e 0xc43c88cd10cf2) (w 0x1fc43ec87870bc6 0x1de41a38307155e 0xd6c1bc877b0036 0x1e242f080550056))) (q (q (w 0x1c000878f0a1e 0x1e140128005004e 0x2da42f240018002 0x5e419b8d0902ae) (w 0x1611d833f0136 0x1132003c30318f9 0xff200dc425098a 0x4c409a80850a2e)) (q (w 0xdf43e340278246 0xdec2d687a51156 0xc6000814b10ce 0x33c4558e1d0881) (w 0x6c433803110a2 0x50c004809b0296 0x6e450851f0002 0x1d3c1fd83270915))))) (q (q (q (q (w 0x81c018c3010cfa 0xaa400d88a8806b 0x26c389401b8002 0x3cc62940398a3e) (w 0x40a1800906fa 0x1661ca8057060e 0xe600d80390001 0x233202dc39b0f99)) (q (w 0x50c004805b18e6 0x16e01282630002 0xe402d814b10d9 0x10a427440398002) (w 0x8442983810a3e 0x16e0128001115e 0x10dc29887050279 0x20e40758909088a))) (q (q (w 0x242b283791d16 0xc1c45880010286 0x941c08649065e 0x1e9c67382cc80bb) (w 0x22bc010885300ba 0x402d8869040e 0x6c01c88ad116e 0x8610380268037)) (q (w 0x69c3a78b3102c1 0x2013c20703d6 0x84000403989d6 0x41b980688043) (w 0x4c0d4801503e2 0x1ac28f80010136 0x4a00ac01b0002 0x217c009c069025e)))) (q (q (q (w 0x6c000806b002a 0x4009806a802b 0x16c018884a80b7 0x50c490866100d6) (w 0x5600d80150002 0x40a18009019d 0xc8c52d8bd68063 0x1f02018c01b0062)) (q (w 0x202dc0010296 0x289402d4035806a 0x1ac018803510ea 0x6c00a86610002) (w 0x4e0098000802b 0x184c26c82471355 0x400988610cee 0x2fc00340138a3e))) (q (q (w 0x20cc0df82370ed6 0x6470e88e10fae 0x20dc5278247084a 0x5400980010136) (w 0x1e00d800100d6 0x394080884f12f1 0x19ec17740138002 0x109470e80188063)) (q (w 0x52c527824710ee 0x5400380010136 0x1e00d800100d6 0x40b084cd02c9) (w 0x4045f6879e802b 0x10ca01ac00101ca 0x19c2268215112e 0x136406082470cee)))))) (q (q (q (q (q (w 0x295c467805b8136 0x1c466806b0f9a 0x176000801b09e2 0x215c4668a250f99) (w 0x19c44b8bac80c3 0x91c2268061119e 0x13c400384d90182 0x404d801b00d6)) (q (w 0xc4467405d80ba 0x8c42b87cd144a 0x1c466805d10da 0x1e000801b00d6) (w 0x428f800510a1 0x180420984a0800b 0x147c04d84290aa6 0x1600080050037))) (q (q (w 0x1efc0e185590179 0x50c004885f06da 0x16dc0038f170a1e 0x401283c7000a) (w 0xf547b7884e8063 0xfc16c8ceb02fa 0x1bec13781af052a 0xcfc11d8179066e)) (q (w 0x147c000809b0062 0x2d401687be8063 0x143c78b851f0062 0x40a18009000a) (w 0x941e385b7000e 0x50c35484ac800b 0x942878b730002 0x3d8c35485c901ea)))) (q (q (q (w 0x9400380010286 0xc615b8006805b 0x50c18c86950635 0x14245ea405d8002) (w 0xa0c16186690a9a 0x15c02f805d06ba 0x42403e81811302 0xc1c2db8007120a)) (q (w 0x18600283950cc2 0x18e1b68cad06a1 0x142db80071152 0x1a6000801b004a) (w 0x2dcc78b802d0fa9 0x16dc00380690a1e 0x1a60028025078e 0x143c69c406180c2))) (q (q (w 0x147c034839500c2 0x16dc0038025000a 0x400d800c800b 0x1af42e54061800a) (w 0x49c02e40698d3e 0x39b4765406b860e 0xc6401780010286 0x9428783070636)) (q (w 0xebc29985ce80e3 0xafc038855919ca 0x1b8c035890513b2 0xc6c55f802f00d2) (w 0x40a180090632 0x1c01286a9060e 0x241c74989d880d3 0xc1c2ac8e6d024a))))) (q (q (q (q (w 0x2fe2035c025000e 0x11c49880758212 0x21bc3cf803500d6 0x1aa400083070646) (w 0x1a41b28377000e 0xfc1384077804a 0x1f618080d300f7 0x1ac02381091265)) (q (w 0x1eb2023c3070002 0x1dc10380470156 0x1aa4034837706ca 0x404d8025000e) (w 0x21d4103807c808f 0x18404d851f008e 0x18600285b70002 0x9b41528c130665))) (q (q (w 0x21dc4f1884b04de 0x147c04d81431242 0x248404d851f00fa 0x40a1800500c2) (w 0x24c403a8bf280c3 0x1b94721879f1ad6 0x443a80350d52 0xc1c73689690646)) (q (w 0x155c2878f0d160a 0xfc2034c025000e 0x24bc1c4835b0602 0x155c35488eb00e2) (w 0x81c012850f12d2 0x1a4124806b8002 0x143c03080050646 0x1a601285b7000e)))) (q (q (q (w 0x9428787731095 0x16dc00380610aae 0x50c00280691242 0x2ac25c40758002) (w 0x94287809b05ea 0x24842db800700c2 0x40a1800500d2 0x1dcc42f407580ea)) (q (w 0x155c034892100ea 0x1c00081430a1e 0x9403080050b6e 0x400d886680c3) (w 0x82034c061000a 0x80c291407583ba 0x147c05587a5131e 0x1a4103801b0136))) (q (q (w 0x1a618380610002 0x4034801b1151 0x3c3c425406980c2 0xbd4428407790ce) (w 0x248403b801b0136 0x50c002806100d2 0x24c2b940058002 0x15542a786cd0e06)) (q (w 0x174c038838b1abe 0x2e4c2568daf06da 0xc1c00081430012 0x3a6a00dc0250d52) (w 0x231c01640618ab2 0xb600288cd10da 0x106422e863d0419 0x1843668c410b6a))))))) (q (q (q (q (q (q (w 0x1f0414e8559024a 0x21ac2d1862305c6 0x40a180091dee 0x1a60128f170a1e) (w 0x3c5c03487ef0035 0x9401680050a1e 0x369c33b84ae8037 0x3a2c075868480d3)) (q (w 0xa74092806917da 0x21ac2d182e30f82 0x2443788771dee 0x418380250286) (w 0x35c576853e80d3 0x240d7818917f2 0x3ac19180010286 0x48203bc36d12f2))) (q (q (w 0x1dc1ea8bdb0532 0x3c5c017808d01d6 0x4c4bc87ef133a 0x418381430012) (w 0x14016806906da 0x2864000801b0552 0x1402388cc8037 0x18f41068938808f)) (q (w 0x16d41ce841905c6 0x241c03083a31882 0x176c2d18559024a 0x1aa43d487930f5a) (w 0x40a180090a1e 0x52c1544069804a 0x1f600d800100ef 0x34942eb84771d19)))) (q (q (q (w 0x1ecc2ac8061036e 0x1a446a88c30faa 0x2ac023807d0a1e 0x9400d83c7040e) (w 0x6e000809b060e 0x6bc1c9896b17f1 0x3c16c83d5079e 0x3045fb8743043e)) (q (w 0x17244ce8203005e 0x50c004862906da 0x2a0c451809b0646 0xc1c4338daf0b46) (w 0x98c00084630bb6 0x22a401280050036 0xf1c006400f8036 0x52007c01b001e))) (q (q (w 0x6e0008179032e 0xbe4d680b31945 0x14ac0808ceb08bd 0x15645b7858d0f3e) (w 0x6bc01288750a1e 0xaa2023c00102f2 0x212c3e0804700b6 0x140a188771242)) (q (w 0x186000809b001e 0xd2458e8477005d 0x1efc2ac81c3178a 0x21640a180090a1e) (w 0x1132017c0250002 0x19c26c8897175a 0x304123802f0552 0x1442b8cab10c2))))) (q (q (q (q (w 0x404d8025001e 0x39422f402f80c2 0x14ac2998ceb129e 0x40a180090356) (w 0x6c46cb406786da 0x19c2aa891f097e 0xf443ee8f170572 0x143c0208bcb135a)) (q (w 0x9404d81430012 0xcfc00d81af06da 0x16c03d40678002 0xb6419f809b0182) (w 0x6c0d7836d07aa 0x18403382a9067e 0xbe000802f000a 0x53202dc04f02c5))) (q (q (w 0xcfc04d8743052a 0x1a642f80618182 0x3c0028001005e 0xaa447386d8805f) (w 0x1e740578001004a 0x1ee00088610f7e 0x10ec2c984331911 0xff42098ceb0a56)) (q (w 0x2ac002843902ee 0x6bc01182a90136 0x1f600082070036 0x2f543da8f3b0ed5) (w 0x143c00d81e700fa 0x2ac03d80230552 0xbc007809b040e 0x403480250002)))) (q (q (q (w 0x182011c00f000a 0x3c0118851000a 0x624390400f8002 0x17b423f85670ac2) (w 0x355c48488eb07a2 0xdb400081430012 0x1abc71f4023872a 0x4f42ad807900ca)) (q (w 0x390c69280711e1a 0x50c004802d144a 0x199c64a850f0002 0xb62ab8649004a) (w 0x2c1c16380791211 0x215c425885506da 0x3c5c64a820d005a 0x24287855712ee))) (q (q (w 0x192400280010286 0x8c3e0402d804a 0x8e0078a25005a 0x3c01181f11095) (w 0x143c03584b88047 0x81c0558077004a 0x404d800f0046 0xb650087d48047)) (q (w 0x8e007802310be 0x2dbc3cf80471261 0x9428780670aae 0xcfc00d81af0136) (w 0xc7c37d402f8002 0xa540b180fb08da 0xcfc19180c10e86 0x8c00080050136)))))) (q (q (q (q (q (w 0x17ec298809e808f 0x242416f82e5071e 0x241ea83d11aae 0x1f2c32480010286) (w 0x295c3e787930e96 0xdec0298191008e 0x6bc01780070552 0x8c19f800f0036)) (q (w 0xa5402d40078002 0x26c06082b50e86 0xcfc0028007005f 0x26aa003c0010046) (w 0x30412387450436 0x155c48f867f097a 0x233400786610b0e 0x6bc46180051b8e))) (q (q (w 0xcfc01280070036 0x1f52023c0010046 0xdec3d9805386fa 0x443a80470552) (w 0xbc0038023001e 0x140008023067e 0x11142518406800f 0x25e44758a530bf6)) (q (w 0xc1c1ca889f1aae 0x8e1b686491146 0x214419f83830035 0x3c000836d0046) (w 0x101c222401b800e 0x23b42b689790bf6 0x1e943e383791072 0xc1c04d80ab113e)))) (q (q (q (w 0x81c00786491146 0x4003801b10ce 0x2ac4f087a48047 0x8c428842f0136) (w 0x400d8867040e 0x1c4548007001e 0x215c067886c800f 0x3e00081430012)) (q (w 0x13c4111806306cd 0x13c41348025000e 0x1c0b88025000e 0x212c36b801b804a) (w 0xf943df402390ea 0x40a18009016a 0x13c400d802300be 0x24268402f800e))) (q (q (w 0x8c02f80010286 0xbc00384f10036 0x11e2488852805f 0x15c02e803d0139) (w 0xc1c1ca805917ae 0x8f4023800709e2 0x6c00384f1005e 0x11e36b884a805f)) (q (w 0x40a183e5047d 0x1f5402dc01b0046 0x11fc1af88c280c3 0x1b4417584c10b1e) (w 0xaec50e86c30066 0x157c553811d0582 0x18408880311892 0x15c4ad805d06ba))))) (q (q (q (q (w 0xe5402c818117ae 0x40a18009060e 0x13c400d802300be 0x217c02d8025000e) (w 0x1c01784d700b6 0xe9c2c0898a8037 0x8e000809b040e 0x449780210f25)) (q (w 0x8c3ea4021800e 0x1d4000402f8036 0x23ec0104031800e 0x8600d802f13c2) (w 0x13b401f80c1006d 0x400d82070136 0x14003801d0042 0x52c3e44005804a))) (q (q (w 0xe02010c0010046 0x40028021004e 0x94003801d09e2 0xc412840058036) (w 0x1c00e88610036 0x86002885f004a 0x1d3c00a813108e5 0x6c0f5820709da)) (q (w 0x1c002802110a6 0x5c00040058002 0x1eaa002c007000a 0x143ce879f189e) (w 0x3a7c039886a800f 0x40a1800906d6 0x82c42a4015800a 0x1c00a89790642)))) (q (q (q (w 0x1400081011e36 0x14125816301ca 0x441a840078002 0x233c46c8223053e) (w 0x742788143000e 0x94125816301ca 0x1e4918001000a 0x14436880d1095)) (q (w 0x1efc657801e802b 0x94002801d17ae 0x203411140178212 0x13c400a8017119e) (w 0x4240128005003a 0x33ac5bd8446802b 0x5e2148adb0826 0x4c409a83fd002a))) (q (q (w 0x9400e8001000e 0x11c627823e800f 0x74002801f001e 0xff40008c6b004a) (w 0x40038091010e 0xd9c237876a801f 0x31ac00788cf0446 0x25c048808707fa)) (q (w 0x13c4000800700de 0x1e0128005003a 0x313c01c8923115d 0x1c429838110d2) (w 0x1e012800509e2 0x149c6758f4108f5 0x13c5db85831962 0x142c012801d16a2)))))))) (q (q (q (q (q (q (q (w 0x1c00081371846 0x30dc0024007807a 0x19441b1816a801f 0xca41e9811d11fe) (w 0x2418383a7044a 0x5600280010286 0x2441fe8c6b0105 0x200dc0050002)) (q (w 0x2f0c45d402198aa 0x1401285df0bc2 0x233a011c001026a 0x1401285df094a) (w 0x1c00e8001002e 0x2bac3be4027804a 0x9c00280250bb2 0x40b1813107fa))) (q (q (w 0x1c002824b0046 0xff463588ba804f 0x177c2f080010122 0x8c0138005004a) (w 0x31ac1fe4027800e 0x13c013402f8122 0x8e00080070046 0x9e0178aeb0941)) (q (w 0x248c002877d0049 0x8c0038001026e 0x1402580068047 0x214a003c023004a) (w 0x941c088af0ade 0xe9c3e54023800a 0xc60028d0d0fea 0x308c22380910515)))) (q (q (q (w 0x3344758423098e 0x740008edf003e 0x1efc2af8025000a 0x1e744f0801e806f) (w 0x215460b840b006e 0x94002801d0062 0x8145b5899c8063 0xd441118011044e)) (q (w 0x40a1803111b2 0x94002801d09e2 0xa6c037825a8023 0x267407c837f02be) (w 0x77407f88ff07fa 0x1eac02b8109023a 0x541d38e811202 0x231c2af815d11f6))) (q (q (w 0x443e688cf10ae 0x50c00480230042 0x400383c709e2 0x460128005003a) (w 0x154c017801707f9 0x4008801598d6 0xfa2008c025003a 0x19f42a68935058a)) (q (w 0x9400e83871c16 0x4003801103d6 0x7400f80178c92 0x88a010c005004a) (w 0x23641a888cf04c2 0x13c40a1801f0042 0x40128005003a 0x20dc4188340803f))))) (q (q (q (q (w 0x463580071c16 0x4400f802189b2 0x8c00b885e8047 0x5c0108222802f) (w 0x942788011003e 0x3dc00d85188023 0x1c19e8323087a 0x460088001026e)) (q (w 0x5401280050efa 0x560128001003a 0x12343178837004d 0x382c33e84d90aee) (w 0x442ec801503d6 0x1c012801d0002 0x460398792800f 0xc1c003888d1151))) (q (q (w 0x5642f88750faa 0x5e0038a011151 0x267449b804d0db9 0x15641d18d250006) (w 0x24483850f053a 0x235400280010286 0x5c0068307004a 0xc1c0028007044a)) (q (w 0x217c00a87d5078e 0x1c01688a8802f 0x238405780008037 0x5400b82a90036) (w 0x56003800110be 0x219c1b68e89113d 0x13f200bc005000e 0x276406c824d0512)))) (q (q (q (w 0x82437f8555101a 0x1046af80710d2a 0x180c1b685c917e2 0x170c00081430012) (w 0x143c0028307155e 0xcc2d8401b804a 0x1474001864110d6 0x23cc1d18d251882)) (q (w 0x241c092829d0ab2 0x6c28780010286 0x540028947002e 0x5c00d87c1004a) (w 0x215200dc015128e 0x1c42880050056 0x161c00d88e71096 0x6e0128015000e))) (q (q (w 0xff401d825d0f51 0x3ac6ca8bbf02ce 0xe2c4ce800301aa 0x172400980e30722) (w 0x14301888d06da 0x400382a9004a 0x6547444003860e 0x2efc0a0886b01c2)) (q (w 0x1e7c6d3854502c2 0x1c15480050496 0xf4a009c0350002 0xe8c0098bed1da2) (w 0x50c0048907053a 0x5c0018307155e 0x92c4a3801b0002 0xc3e08015000a)))))) (q (q (q (q (q (w 0x144a3824b002e 0x2152001c01b002a 0x14001884b01c6 0x32001c015004a) (w 0xcb2009c00711f6 0x5e000814307ba 0xf1c00380130f8d 0x25c41ec85e68027)) (q (w 0x1a1c46483250b6a 0x5c69286c70656 0x278467f855705f2 0x40a180091d02) (w 0x2abc28785870b86 0x5e0128005060e 0x2b5449c81c11c1d 0x18f419588d7041a))) (q (q (w 0x16d427d8d25131a 0xa742ac83a313b2 0x50c0048907024a 0x143c00285c30002) (w 0x2d0c3e6401b804a 0x2b044c5821f0fae 0x82c3fa8e8901ce 0x142e183070f96)) (q (w 0xf1c009801b002e 0x2a009c0051e36 0x50c004889f00e6 0x4c15483c7000a) (w 0x2e00388a30002 0x243e58ae90021 0xf1c00280010286 0x400380130552)))) (q (q (q (w 0x28043e7800b1402 0x127446240118016 0x5e000867d1c0e 0xbcc23480ad0f69) (w 0xd6c1fb830505f6 0x5c33e8e8900e6 0x50c00489070712 0xaa40f583c7000a)) (q (w 0x4400580010026 0x2e00380150006 0x1f5c00bca2d05ed 0x6e00081eb0cfa) (w 0x2c46c867b002d 0x4c15481eb0036 0x5400180110002 0x704261400b800e))) (q (q (w 0x25647af870d0932 0x22c67d86550d96 0x82c02a82c708f2 0x33fc2ab820d10aa) (w 0x2415488e70dca 0x9400280010286 0x214442c8003078e 0x192433080070016)) (q (w 0x6342534011802a 0x14008885515d2 0x460058003002a 0x30d2009c00b10a9) (w 0x2cb404b83b50152 0x163425e81c10eaa 0x7743df85590b16 0x11e41ad818d0caa))))) (q (q (q (q (w 0xc00a800500aa 0xaa4008886110a2 0x2c01288e70002 0x5a009c013000e) (w 0x218433c801303d6 0x2c00180010022 0x2e00388a88007 0x2c1b68f5b0009)) (q (w 0x104c25980dc8023 0x25c0af8d090027 0x443ae81db0202 0x1c3d280030002) (w 0xcf42678c1c8023 0x219c001810103ba 0x1c00887a50002 0x4600080070552))) (q (q (w 0x227c01280e30009 0x10bc433800b002b 0x1c00180110b0e 0x2c00380148023) (w 0x2c4f0800c802b 0xc433842f0022 0x1042005c015000e 0x14436388710de2)) (q (w 0x96c1b4835d057e 0xb9c7ad82670d22 0xf1c78b80030646 0x36002820b004a) (w 0x57c09780131a8d 0x76c0808323012e 0x230c00687690023 0x1c3d980030552)))) (q (q (q (w 0x265c470400d8002 0x77c49a87d50cee 0x1417385450002 0xc00680110ed2) (w 0x1d82006c0010f66 0xdb47ad850f0056 0x3401280050016 0x4600080070552)) (q (w 0x4bc09980130e3d 0x14015809702be 0x76c080800b0006 0xaa4006850f0002) (w 0x940058001000e 0xac00240118022 0x443d440158016 0x1c154850f002a))) (q (q (w 0x34012800b0002 0x24541a980188023 0x1f2a00ac677145a 0x38c1b687611eba) (w 0x5e0068005004a 0x231400dc6491d7d 0x77c00b84df002a 0x400880e30f52)) (q (w 0x3400280250016 0x30740248eb8801b 0xc8c43a833d03ba 0x2d9425840118202) (w 0x21ac3ab80550382 0x1564012850f000a 0x28cc1fe40178016 0xcf40808049177e))))))) (q (q (q (q (q (w 0x40400b801d83ba 0x4600080030022 0x4008801d0f81 0x1faa008c00d0006) (w 0x40404b815f0026 0x4001801d03b6 0x1c154800d0022 0x2441fe40118002)) (q (w 0xcf402481791372 0x6bc60a892e8027 0x15423c86550026 0x143c00280030f52) (w 0x1ecc00580010552 0x443cf8025000e 0x149c2c24011801a 0x13641f08615002a))) (q (q (w 0x129c60b819510da 0x161c002800710d6 0x102c2a281011b4e 0x4241887504ba) (w 0x5e00680110006 0x369c00b80130f3d 0xc000800d0022 0x190c1848a6c801b)) (q (w 0x82c1658d5b08a2 0x10453388c305b6 0x24264836b039e 0x3400280010286) (w 0x46012800b0a1e 0xdd40c58ad30eb5 0x11dc29784bf0596 0x1da42ac858d0b22)))) (q (q (q (w 0x4c0d781e70faa 0x50c00488751186 0x3400280030002 0x44012800b0a1e) (w 0x1d8c4e3834a8027 0x34ec2a68f3b0b16 0x19e41dc806d0ce2 0x15406b88c510d6)) (q (w 0xde429a84cb13c2 0x1400180010026 0x94005850f001a 0x400382a90022) (w 0x5402988e08017 0x3c26c876903d2 0x10c000800d10ea 0x3e0058003004a))) (q (q (w 0x61c1b78b1706b1 0x242424d85370176 0x461bc80051072 0x3942ba8a590031) (w 0x171431f8c530ce2 0xb8434580810e5e 0x6d41c68389072e 0x3c5c33b87cb18ea)) (q (w 0x10c4358011118a 0x3c1bc800b094e 0xc0128005001a 0x1784003889e8007) (w 0x2e00280250006 0x1784005850f1d75 0x3600280250006 0x215400e801b10d5))))) (q (q (q (q (w 0x2c4f087a9001a 0x9400085e11186 0x32a006c003000a 0x156431584ff043e) (w 0x184c005850f024a 0x1df42f0800d118a 0x1f2c01280050006 0x1401285e110aa)) (q (w 0xdcc0af400f8006 0x137476681db0826 0x1ea41208761012e 0x21ac1b680411eb6) (w 0x34462800f1e26 0x1764004850f0efa 0x9400185e11186 0x2c0008143000a))) (q (q (w 0x3633b8d8c8013 0x1b6c512802910d5 0x13c52c800d118a 0x17643be883709b2) (w 0x9400185e11186 0xaa40058143000a 0x3e00080070012 0x29640068a571189)) (q (w 0x20dc26c804f0f96 0x2154021886b0efa 0x2c00482a9001e 0x176400380011186) (w 0x1401280030bc2 0x8a 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h58 h59 h64 h79 h100 h106 h108 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2517491 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4005,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1672 1) 37),(R Z2777 u56 56)⟩,⟨⟨Z172,(R Z4087 u114 114),Z172,Z172⟩,(R u21 (R Z1059 u5 5) 21),(R Z1931 u166 166),Z3317⟩,⟨(R u106 Z498 106),(R u120 Z1226 120),(R (R Z2196 u59 59) u171 171),Z3651⟩,⟨(R (R Z670 u69 69) u79 79),Z1529,(R Z2430 u79 79),Z3930⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4025,(R u65 Z31 65),(R u65 Z31 65)⟩,Z941,(R Z1788 u36 36),Z2858⟩,⟨⟨Z262,Z4126,Z262,Z262⟩,(R u21 Z1083 21),(R u37 Z1971 37),Z3417⟩,⟨Z528,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3742⟩,⟨Z734,Z1569,(R Z2487 u108 108),Z3947⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4044 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,Z982,(R u100 Z1857 100),(R u57 Z2926 57)⟩,⟨⟨Z359,(R (R Z4145 u114 114) u124 124),Z359,Z359⟩,(R u21 Z1141 21),Z2026,Z3506⟩,⟨(R Z564 u79 79),Z1437,(R u106 Z2362 106),Z3854⟩,⟨Z786,(R Z1600 u79 79),(R (R Z2616 u59 59) u179 179),(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4064,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1023,(R u101 Z1890 101),Z3211⟩,⟨⟨(R u65 Z443 65),(R Z4167 u126 126),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1193,(R u57 Z2076 57),Z3608⟩,⟨(R Z614 u108 108),Z1504,Z2394,(R Z3910 u114 114)⟩,⟨Z817,Z1640,Z2662,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4011 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,Z897,(R u101 (R u65 Z1698 65) 101),Z2823⟩,⟨⟨(R u100 Z177 100),Z4091,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1064 85),(R u101 Z1936 101),Z3322⟩,⟨Z512,(R u57 Z1242 57),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3666⟩,⟨Z687,Z1553,Z2439,Z3934⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4029,(R u1 Z37 1),(R u1 Z37 1)⟩,Z946,(R u100 Z1799 100),(R u120 Z2896 120)⟩,⟨⟨Z287,(R Z4131 u126 126),Z287,Z287⟩,(R u85 Z1106 85),(R u101 Z1985 101),Z3427⟩,⟨Z533,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2325 u105 105) u125 125),Z3752⟩,⟨(R Z747 u143 143),Z1573,Z2554,(R Z3953 u114 114)⟩⟩,⟨⟨⟨Z87,(R Z4049 u90 90),Z87,Z87⟩,Z988,(R u100 Z1867 100),(R u57 Z3106 57)⟩,⟨⟨Z400,Z4149,Z400,Z400⟩,(R Z1154 u151 151),(R u100 Z2044 100),Z3522⟩,⟨Z576,(R (R Z1446 u90 90) u124 124),(R u106 Z2373 106),Z3896⟩,⟨Z790,Z1608,Z2630,(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4070,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1037,(R u101 Z1895 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z462,(R Z1204 u56 56),(R u106 Z2161 106),Z3612⟩,⟨Z618,Z1511,Z2400,(R Z3916 u126 126)⟩,⟨Z821,Z1644,(R u120 (R u100 Z2692 100) 120),Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4015,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z903,(R u100 Z1751 100),(R Z2830 u56 56)⟩,⟨⟨(R u100 Z182 100),(R Z4097 u124 124),(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1069 85),Z1957,Z3328⟩,⟨Z517,(R u57 Z1254 57),Z2230,Z3690⟩,⟨Z718,Z1558,(R (R Z2460 u64 64) u176 176),Z3939⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4034 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,Z959,Z1811,(R u120 Z2907 120)⟩,⟨⟨(R Z296 u69 69),Z4135,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1996 101),Z3475⟩,⟨Z542,(R Z1388 u89 89),Z2339,Z3813⟩,⟨Z778,Z1579,(R (R Z2565 u58 58) u178 178),(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4055,(R u1 Z91 1),(R u1 Z91 1)⟩,Z995,(R u37 Z1873 37),(R u57 Z3118 57)⟩,⟨⟨Z404,(R Z4156 u124 124),Z404,Z404⟩,(R u85 Z1167 85),(R u120 (R u100 Z2049 100) 120),Z3546⟩,⟨(R (R Z589 u28 28) u140 140),(R Z1470 u157 157),Z2385,Z3900⟩,⟨Z794,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2643 u113 113),(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z146,Z4074,Z146,Z146⟩,Z1041,(R u101 (R Z1904 u69 69) 101),(R (R Z3260 u123 123) u125 125)⟩,⟨Z473,(R u120 Z1215 120),Z2170,Z3635⟩,⟨(R Z640 u5 5),Z1515,Z2406,Z3920⟩,⟨(R Z825 u79 79),Z1653,(R u37 (R u21 Z2719 21) 37),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4019,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z932 u114 114),Z1782,(R u120 Z2840 120)⟩,⟨⟨(R u100 Z186 100),Z4101,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1077 21),(R u37 Z1961 37),Z3376⟩,⟨Z521,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3701⟩,⟨Z723,Z1562,(R Z2483 u108 108),Z3943⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4040 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,(R u100 Z1848 100),(R u120 Z2911 120)⟩,⟨⟨(R Z323 u5 5),Z4140,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1131 21),(R u101 Z2000 101),Z3495⟩,⟨Z554,(R (R Z1393 u89 89) u123 123),(R Z2351 u42 42),Z3821⟩,⟨Z782,Z1586,Z2604,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4059,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1880 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u1 Z415 1),Z4160,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1182,(R u120 (R u100 Z2054 100) 120),Z3598⟩,⟨Z593,(R (R Z1496 u89 89) u125 125),Z2389,Z3904⟩,⟨Z801,Z1636,Z2647,Z3981⟩⟩,⟨⟨⟨Z155,Z4083,Z155,Z155⟩,(R u21 Z1049 21),(R u37 Z1908 37),(R u120 Z3299 120)⟩,⟨Z486,(R u120 Z1221 120),(R (R Z2191 u59 59) u171 171),Z3642⟩,⟨Z654,Z1519,Z2414,Z3924⟩,⟨(R u21 (R u1 Z842 1) 21),Z1657,Z2753,(R Z4001 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4006,(R u1 Z6 1),(R u1 Z6 1)⟩,Z883,(R u37 (R u1 Z1677 1) 37),(R u120 Z2795 120)⟩,⟨⟨(R u100 Z174 100),(R Z4088 u114 114),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1060 85),(R u101 Z1932 101),Z3318⟩,⟨(R u106 Z500 106),(R u120 Z1227 120),Z2214,Z3661⟩,⟨Z671,Z1540,(R Z2432 u79 79),Z3931⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4026 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,Z943,(R u100 Z1796 100),(R u120 Z2886 120)⟩,⟨⟨(R Z272 u5 5),Z4127,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1085 21),(R u37 Z1972 37),Z3418⟩,⟨Z529,Z1341,(R u101 Z2304 101),Z3746⟩,⟨Z743,Z1570,(R u57 Z2490 57),Z3948⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4045 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,Z983,(R u100 Z1860 100),(R u57 Z2927 57)⟩,⟨⟨Z360,(R (R Z4146 u114 114) u126 126),Z360,Z360⟩,(R u21 Z1142 21),(R (R Z2034 u36 36) u56 56),Z3517⟩,⟨Z565,(R (R Z1442 u90 90) u124 124),(R u106 Z2366 106),Z3866⟩,⟨Z787,(R Z1603 u79 79),(R (R Z2618 u59 59) u179 179),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4065,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1029,(R u101 Z1891 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z455 u89 89) u105 105),Z1194,(R u57 Z2080 57),Z3609⟩,⟨(R Z615 u108 108),Z1506,Z2395,Z3911⟩,⟨Z818,Z1641,(R u120 (R u100 Z2679 100) 120),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4012 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,Z898,Z1712,Z2824⟩,⟨⟨Z178,Z4092,Z178,Z178⟩,(R u85 Z1065 85),(R u101 Z1938 101),Z3323⟩,⟨Z513,(R u57 Z1245 57),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3668⟩,⟨Z690,Z1554,(R (R Z2456 u64 64) u176 176),Z3935⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4031 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,Z954,(R u100 Z1800 100),(R u120 Z2903 120)⟩,⟨⟨Z288,Z4132,Z288,Z288⟩,(R u85 Z1107 85),(R u101 Z1986 101),Z3443⟩,⟨Z534,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2329,Z3756⟩,⟨(R Z748 u143 143),Z1574,Z2560,Z3954⟩⟩,⟨⟨⟨Z88,Z4050,Z88,Z88⟩,Z989,(R (R u100 Z1868 100) u108 108),(R u57 Z3111 57)⟩,⟨⟨Z401,(R Z4151 u124 124),Z401,Z401⟩,(R u85 Z1156 85),(R u120 Z2045 120),Z3524⟩,⟨(R (R Z586 u28 28) u140 140),(R u21 Z1449 21),(R Z2379 u126 126),(R Z3897 u79 79)⟩,⟨Z791,Z1620,Z2639,(R (R Z3973 u79 79) u114 114)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4071 u114 114),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1038,(R u101 Z1896 101),Z3257⟩,⟨Z465,(R Z1205 u56 56),(R u122 (R u106 Z2162 106) 122),Z3613⟩,⟨Z621,Z1512,Z2401,Z3917⟩,⟨Z822,Z1646,Z2700,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4016,(R u65 Z19 65),(R u65 Z19 65)⟩,Z906,(R u106 (R u100 Z1753 100) 106),(R u120 Z2837 120)⟩,⟨⟨(R u100 Z183 100),(R Z4098 u124 124),(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1073 85),Z1958,Z3351⟩,⟨Z518,Z1256,Z2233,Z3691⟩,⟨Z719,Z1559,(R (R Z2461 u64 64) u176 176),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4035 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,Z962,Z1817,(R u120 Z2908 120)⟩,⟨⟨(R Z298 u69 69),Z4136,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1112 85),(R u101 Z1997 101),Z3488⟩,⟨Z546,(R (R Z1389 u89 89) u123 123),Z2343,Z3816⟩,⟨Z779,Z1580,(R (R Z2566 u58 58) u178 178),(R Z3959 u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4056,(R u1 Z92 1),(R u1 Z92 1)⟩,Z999,(R u37 Z1876 37),Z3166⟩,⟨⟨Z405,(R Z4157 u124 124),Z405,Z405⟩,(R u85 Z1168 85),(R u100 Z2050 100),Z3548⟩,⟨(R (R Z590 u28 28) u140 140),(R u85 Z1475 85),Z2386,(R Z3901 u90 90)⟩,⟨Z795,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2644 u113 113) u123 123),(R (R Z3978 u79 79) u124 124)⟩⟩,⟨⟨⟨Z147,(R Z4076 u124 124),Z147,Z147⟩,(R u21 Z1044 21),Z1905,(R Z3261 u125 125)⟩,⟨Z476,(R u120 Z1217 120),Z2177,Z3637⟩,⟨(R Z642 u5 5),Z1516,Z2409,Z3921⟩,⟨(R Z827 u79 79),Z1654,(R u37 (R u21 Z2720 21) 37),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4020,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z933 u90 90) u114 114),Z1783,(R u120 Z2841 120)⟩,⟨⟨(R u100 Z187 100),Z4102,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1078 21),(R u37 Z1962 37),Z3384⟩,⟨Z522,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3703⟩,⟨Z725,Z1563,(R Z2484 u108 108),(R Z3944 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4041 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,Z971,(R u100 Z1850 100),(R u57 Z2923 57)⟩,⟨⟨Z333,(R Z4141 u114 114),Z333,Z333⟩,(R u21 Z1132 21),Z2009,Z3500⟩,⟨Z558,Z1425,(R Z2354 u42 42),Z3823⟩,⟨Z783,Z1588,Z2610,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4060,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1882 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z429 u137 137),Z4161,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1187,(R u100 Z2055 100),Z3601⟩,⟨Z603,Z1500,Z2390,Z3905⟩,⟨Z814,Z1637,Z2649,Z3982⟩⟩,⟨⟨⟨Z158,Z4084,Z158,Z158⟩,(R u21 Z1052 21),(R u37 Z1910 37),Z3300⟩,⟨(R u106 Z489 106),(R u120 Z1223 120),(R (R Z2193 u59 59) u171 171),Z3644⟩,⟨(R (R Z665 u69 69) u79 79),Z1520,Z2416,Z3925⟩,⟨(R u21 (R u1 Z847 1) 21),Z1658,Z2770,(R Z4002 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4007,(R u1 Z7 1),(R u1 Z7 1)⟩,Z894,(R u37 (R u1 Z1678 1) 37),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z175,Z4089,Z175,Z175⟩,(R u85 Z1061 85),(R u101 Z1933 101),Z3319⟩,⟨(R u106 Z503 106),(R u120 Z1228 120),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3663⟩,⟨Z674,(R (R Z1548 u90 90) u126 126),(R Z2434 u79 79),(R Z3932 u114 114)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4027,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z944,(R u100 Z1797 100),(R u120 Z2893 120)⟩,⟨⟨Z284,Z4128,Z284,Z284⟩,(R u85 Z1103 85),(R u37 Z1974 37),Z3422⟩,⟨Z531,Z1358,(R u101 Z2311 101),Z3747⟩,⟨(R Z745 u143 143),Z1571,Z2511,Z3951⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4047 u90 90) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,Z984,(R (R u100 Z1865 100) u108 108),(R u57 Z2928 57)⟩,⟨⟨(R Z376 u136 136),(R Z4147 u114 114),(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1143 21),(R u100 Z2042 100),Z3519⟩,⟨Z566,(R (R Z1443 u90 90) u124 124),(R u106 Z2368 106),Z3868⟩,⟨Z788,(R Z1605 u79 79),(R (R Z2619 u59 59) u179 179),(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4066,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1032,(R u101 Z1892 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z459,Z1196,(R Z2086 u42 42),Z3610⟩,⟨(R Z616 u108 108),Z1507,Z2398,Z3913⟩,⟨Z819,Z1642,(R u120 Z2680 120),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4013 u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,Z899,(R (R Z1734 u36 36) u42 42),Z2825⟩,⟨⟨(R u100 Z180 100),Z4093,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1066 85),(R u101 Z1939 101),Z3325⟩,⟨Z515,(R u57 Z1248 57),(R (R Z2222 u105 105) u123 123),Z3670⟩,⟨(R Z692 u142 142),Z1556,(R (R Z2458 u64 64) u176 176),(R Z3937 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4032 u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,Z956,(R u100 Z1801 100),(R u120 Z2905 120)⟩,⟨⟨Z289,(R Z4133 u114 114),Z289,Z289⟩,(R u85 Z1108 85),(R u101 Z1987 101),Z3445⟩,⟨Z538,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2332,Z3769⟩,⟨(R Z749 u143 143),Z1575,(R (R Z2562 u58 58) u178 178),Z3955⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4051,(R u1 Z89 1),(R u1 Z89 1)⟩,Z990,(R (R u100 Z1869 100) u108 108),(R u57 Z3112 57)⟩,⟨⟨Z402,(R Z4152 u126 126),Z402,Z402⟩,(R u85 Z1158 85),Z2046,Z3525⟩,⟨(R Z587 u140 140),(R u21 Z1456 21),Z2382,Z3898⟩,⟨Z792,(R (R Z1627 u28 28) u160 160),(R (R Z2641 u113 113) u123 123),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4072,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1039,(R u101 Z1898 101),(R (R Z3258 u123 123) u125 125)⟩,⟨Z470,(R Z1206 u56 56),(R u122 (R u106 Z2163 106) 122),Z3632⟩,⟨Z622,Z1513,Z2402,Z3918⟩,⟨Z823,Z1649,(R u37 (R u21 Z2710 21) 37),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4017 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,(R u106 Z1756 106),(R u120 Z2838 120)⟩,⟨⟨Z184,(R Z4099 u126 126),Z184,Z184⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1959 37),Z3352⟩,⟨Z519,Z1296,Z2242,Z3694⟩,⟨Z720,Z1560,Z2465,Z3941⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4036 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,Z967,(R u100 Z1845 100),(R u120 Z2909 120)⟩,⟨⟨Z300,(R Z4138 u124 124),Z300,Z300⟩,Z1129,(R u101 Z1998 101),Z3489⟩,⟨Z547,(R (R Z1390 u89 89) u123 123),Z2345,Z3817⟩,⟨Z780,Z1583,(R (R Z2567 u58 58) u178 178),Z3960⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4057 u114 114),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1878 37),Z3178⟩,⟨⟨Z406,(R Z4158 u126 126),Z406,Z406⟩,(R u85 Z1170 85),(R u120 Z2051 120),Z3550⟩,⟨(R (R Z591 u28 28) u140 140),(R u85 Z1481 85),Z2387,Z3902⟩,⟨Z796,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2645 u123 123),(R (R Z3979 u79 79) u126 126)⟩⟩,⟨⟨⟨Z149,(R Z4077 u126 126),Z149,Z149⟩,(R u21 Z1045 21),(R u37 Z1906 37),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z481 u42 42),Z1219,Z2181,Z3639⟩,⟨(R Z643 u5 5),Z1517,Z2411,Z3922⟩,⟨Z830,Z1655,(R u101 (R u85 Z2736 85) 101),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4021,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z934 u90 90) u114 114),Z1785,Z2849⟩,⟨⟨Z188,Z4124,Z188,Z188⟩,(R u21 Z1080 21),(R u37 Z1969 37),Z3412⟩,⟨Z524,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3704⟩,⟨Z730,Z1565,Z2485,Z3945⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4042 u90 90) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,Z972,(R u100 Z1851 100),(R u57 Z2924 57)⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R Z4142 u114 114),(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u21 Z1133 21),Z2011,Z3501⟩,⟨(R Z559 u79 79),Z1426,(R u106 Z2356 106),Z3824⟩,⟨Z784,Z1592,Z2613,(R (R Z3964 u79 79) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4062 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1018,(R u37 (R Z1888 u5 5) 37),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨(R u65 Z434 65),(R (R Z4165 u124 124) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1188,(R u120 (R u100 Z2056 100) 120),Z3602⟩,⟨Z612,Z1501,Z2391,Z3908⟩,⟨Z815,Z1638,Z2651,(R Z3983 u90 90)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4085,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1053 21),(R u37 Z1911 37),(R u120 Z3310 120)⟩,⟨(R u106 Z492 106),(R u120 Z1224 120),(R (R Z2194 u59 59) u171 171),Z3645⟩,⟨(R (R Z666 u69 69) u79 79),Z1521,Z2420,Z3926⟩,⟨(R u21 (R u1 Z849 1) 21),Z1659,Z2771,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4008,(R u1 Z9 1),(R u1 Z9 1)⟩,Z896,(R u101 (R u65 Z1692 65) 101),Z2806⟩,⟨⟨(R u100 Z176 100),Z4090,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1062 85),(R u101 Z1934 101),Z3321⟩,⟨(R Z506 u90 90),(R u57 Z1239 57),(R (R Z2218 u105 105) u108 108),Z3665⟩,⟨Z684,(R (R Z1551 u90 90) u126 126),Z2435,Z3933⟩⟩,⟨⟨⟨Z35,Z4028,Z35,Z35⟩,Z945,(R u100 Z1798 100),(R u120 Z2895 120)⟩,⟨⟨Z286,(R Z4130 u124 124),Z286,Z286⟩,(R u85 Z1105 85),(R Z1983 u167 167),Z3424⟩,⟨Z532,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3749⟩,⟨(R Z746 u143 143),Z1572,Z2548,Z3952⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4048 u90 90) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,Z985,(R (R u100 Z1866 100) u108 108),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z378 u136 136),Z4148,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u21 Z1144 21),(R u120 (R u100 Z2043 100) 120),Z3521⟩,⟨Z567,(R (R Z1444 u90 90) u124 124),Z2370,Z3895⟩,⟨Z789,Z1606,(R (R Z2620 u59 59) u179 179),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4069,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1036,(R u101 Z1894 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z460,Z1199,(R u122 (R u106 Z2160 106) 122),Z3611⟩,⟨(R Z617 u108 108),Z1510,Z2399,(R Z3915 u124 124)⟩,⟨Z820,Z1643,(R u100 Z2683 100),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4014 u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,Z901,(R u106 (R u100 Z1749 100) 106),(R Z2829 u56 56)⟩,⟨⟨Z181,Z4094,Z181,Z181⟩,(R u85 Z1068 85),(R u101 Z1941 101),Z3327⟩,⟨Z516,(R u57 Z1251 57),Z2229,Z3689⟩,⟨Z708,Z1557,(R (R Z2459 u64 64) u176 176),(R Z3938 u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4033,(R u1 Z43 1),(R u1 Z43 1)⟩,Z957,Z1808,(R u120 Z2906 120)⟩,⟨⟨Z293,Z4134,Z293,Z293⟩,(R u85 Z1109 85),(R u101 Z1995 101),Z3447⟩,⟨Z541,Z1373,Z2333,Z3810⟩,⟨Z777,Z1577,(R (R Z2563 u58 58) u178 178),Z3956⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4052,(R u1 Z90 1),(R u1 Z90 1)⟩,Z992,(R (R u100 Z1870 100) u108 108),(R u57 Z3117 57)⟩,⟨⟨Z403,Z4153,Z403,Z403⟩,(R u85 Z1166 85),(R u100 Z2048 100),Z3545⟩,⟨(R (R Z588 u28 28) u140 140),(R u21 Z1458 21),Z2383,Z3899⟩,⟨Z793,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2642 u113 113) u123 123),(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z141,Z4073,Z141,Z141⟩,Z1040,(R u101 Z1901 101),(R (R Z3259 u123 123) u125 125)⟩,⟨Z471,Z1213,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3633⟩,⟨(R Z639 u5 5),Z1514,Z2404,(R Z3919 u79 79)⟩,⟨(R Z824 u79 79),Z1651,(R u37 (R u21 Z2716 21) 37),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z931 u90 90) u114 114),Z1765,(R u120 Z2839 120)⟩,⟨⟨(R u100 Z185 100),(R Z4100 u126 126),(R u100 Z185 100),(R u100 Z185 100)⟩,Z1076,(R u37 Z1960 37),Z3375⟩,⟨Z520,Z1305,Z2276,Z3696⟩,⟨Z722,Z1561,(R Z2482 u108 108),Z3942⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4037 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,(R u100 Z1847 100),(R u120 Z2910 120)⟩,⟨⟨Z305,(R Z4139 u126 126),Z305,Z305⟩,(R u21 Z1130 21),(R u101 Z1999 101),Z3491⟩,⟨Z548,(R (R Z1391 u89 89) u123 123),Z2349,Z3820⟩,⟨Z781,Z1584,Z2594,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4058,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1879 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u1 Z408 1),(R Z4159 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1171 85),(R u120 Z2053 120),Z3560⟩,⟨Z592,(R u85 Z1487 85),Z2388,Z3903⟩,⟨Z797,Z1634,(R (R Z2646 u113 113) u123 123),(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z152,Z4078,Z152,Z152⟩,(R u21 Z1046 21),(R u37 Z1907 37),(R u120 Z3298 120)⟩,⟨(R Z484 u42 42),Z1220,Z2188,Z3641⟩,⟨Z651,Z1518,Z2413,(R Z3923 u90 90)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1656,(R u101 (R u85 Z2742 85) 101),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4024,(R u65 Z27 65),(R u65 Z27 65)⟩,Z936,(R Z1787 u36 36),Z2850⟩,⟨⟨Z247,(R Z4125 u114 114),Z247,Z247⟩,(R u21 Z1081 21),(R u37 Z1970 37),Z3415⟩,⟨Z525,(R (R Z1313 u58 58) u154 154),(R u37 Z2287 37),Z3706⟩,⟨Z731,Z1566,(R Z2486 u108 108),Z3946⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4043 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,Z980,(R u100 Z1854 100),(R u57 Z2925 57)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z4143 u114 114),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1140 21),Z2020,Z3505⟩,⟨(R Z560 u79 79),Z1428,Z2359,Z3825⟩,⟨Z785,Z1597,(R (R Z2615 u59 59) u179 179),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4063 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1021,(R u101 Z1889 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R u65 Z437 65),(R Z4166 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1190,(R u120 Z2057 120),Z3606⟩,⟨(R Z613 u108 108),Z1503,Z2392,Z3909⟩,⟨Z816,Z1639,Z2656,(R Z3984 u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4086,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1057 21),(R u37 Z1913 37),(R (R Z3313 u124 124) u126 126)⟩,⟨Z496,Z1225,(R (R Z2195 u59 59) u171 171),Z3649⟩,⟨(R (R Z668 u69 69) u79 79),Z1524,Z2425,Z3927⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1666 1) 37),(R Z2776 u56 56),Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
