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
private def s2517491 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85772107743256) (lf 155653) (lf 155653)) (lf 10805813401) (lf 106115691372719) (lf 9445746397716005126304)) (node (node (lf 84122371432583) (lf 17046986878) (lf 84122371432583) (lf 84122371432583)) (lf 1384489) (lf 118211393151111) (lf 140203773452495)) (node (node (lf 15944596496403) (lf 1597560) (lf 15944596496403) (lf 15944596496403)) (lf 3154436111) (lf 14966972615) (lf 3293443)) (node (lf 828750302635262088) (lf 104465954168982) (lf 8255168603) (lf 3162439))) (node (node (node (lf 1335443) (lf 10201563160) (lf 1335443) (lf 1335443)) (lf 106113677861009) (lf 35738356260897) (lf 56631493189671)) (node (node (lf 24740957921293) (lf 12885426228) (lf 24740957921293) (lf 24740957921293)) (lf 128105521225897) (lf 630851) (lf 1071986469257216176)) (node (node (lf 10537312389) (lf 15772418144) (lf 10537312389) (lf 10537312389)) (lf 26941189333009) (lf 14027448465) (lf 3277077)) (node (lf 51129505521685) (lf 8254906427) (lf 123709890977949) (lf 3227987))) (node (node (node (lf 13221601413) (lf 10469965852) (lf 13221601413) (lf 13221601413)) (lf 55528088969221) (lf 7121298999747529801888) (lf 66527500738601)) (node (node (lf 11745239183) (lf 123157516910646) (lf 11745239183) (lf 11745239183)) (lf 1433773) (lf 1679437) (lf 114248139091603012690067514)) (node (node (lf 12282175639) (lf 1925240) (lf 12282175639) (lf 12282175639)) (lf 106114751766673) (lf 14832672917) (lf 3162407)) (node (lf 8117414155484147122316) (lf 35738221912093) (lf 12913288357932669026382) (lf 3244397))) (node (node (node (lf 13355786375) (lf 14362632278) (lf 13355786375) (lf 13355786375)) (lf 56628540203047) (lf 13758931077) (lf 13429788191944845393964)) (node (node (lf 6493974569610265067656) (lf 12885884992) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315365933) (lf 15906480269) (lf 140754603065566)) (node (lf 48930482233367) (lf 32988906012708) (lf 14899929286) (lf 3326257)) (node (lf 999903581619568782) (lf 1564735) (lf 17114587351) (lf 9663963152)))) (node (node (node (node (lf 286727) (lf 10200973336) (lf 286727) (lf 286727)) (lf 10805780625) (lf 140200686117039) (lf 106993846205060452603936802)) (node (node (lf 11342520455) (lf 11274838056) (lf 11342520455) (lf 11342520455)) (lf 216195324652584968) (lf 15637995717) (lf 17248936169)) (node (node (lf 29139004497941) (lf 17047249022) (lf 29139004497941) (lf 29139004497941)) (lf 4058562945784431820814) (lf 14966972559) (lf 3211529)) (node (lf 1270064576834273307) (lf 106115288719513) (lf 14967070875) (lf 3342663))) (node (node (node (lf 872488965) (lf 92369446043676) (lf 872488965) (lf 872488965)) (lf 1335331) (lf 35738289143856) (lf 468430992672604198)) (node (node (lf 86321394720901) (lf 15033172020) (lf 86321394720901) (lf 86321394720901)) (lf 8560118005452542083208) (lf 745539) (lf 1007715)) (node (node (lf 47830433718291) (lf 15435874404) (lf 47830433718291) (lf 47830433718291)) (lf 35737416605713) (lf 15101206733) (lf 3277079)) (node (lf 3394471143134332141580) (lf 12819325083) (lf 123709890863261) (lf 3178845))) (node (node (node (lf 7231862348606289805445) (lf 11275624488) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88255274378863047984037892) (lf 9445602264933327044768) (lf 1908905)) (node (node (lf 1187857) (lf 15772074038) (lf 1187857) (lf 1187857)) (lf 1433763) (lf 6241755205) (lf 68726792364093)) (node (node (lf 118209782161559) (lf 17047576702) (lf 118209782161559) (lf 118209782161559)) (lf 12953460905) (lf 1761367) (lf 3309863)) (node (lf 14966595739) (lf 68723570810925) (lf 15101321435) (lf 3244399))) (node (node (node (lf 13355901063) (lf 1335396) (lf 13355901063) (lf 13355901063)) (lf 88859811120685952352403462) (lf 56630687948871) (lf 69826438291535)) (node (node (lf 7674638256168252850312) (lf 14362894422) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906250925) (lf 6376005711) (lf 140203706269886)) (node (lf 396334361072549908) (lf 32988905898004) (lf 122060220711062) (lf 3211583)) (node (lf 18143888220177) (lf 69823350956087) (lf 53332690051153) (lf 100065222246416)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087473688) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15100813457) (lf 17114325179) (lf 486445941139456068)) (node (node (lf 10268778629) (lf 11275108392) (lf 10268778629) (lf 10268778629)) (lf 468400752277356552) (lf 14027366537) (lf 17248936113)) (node (node (lf 10182836929063844724740) (lf 14362173526) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 16040468655) (lf 53331750395921) (lf 3178765)) (node (lf 14698127515) (lf 105565532897432) (lf 53332555816989) (lf 3260747))) (node (node (node (lf 1409392645) (lf 10469531676) (lf 1409392645) (lf 1409392645)) (lf 811043) (lf 35738154827808) (lf 1071984270166769830)) (node (node (lf 95118293049477) (lf 1925172) (lf 95118293049477) (lf 95118293049477)) (lf 368675) (lf 1794253) (lf 811059)) (node (node (lf 47832446984211) (lf 1015908) (lf 47832446984211) (lf 47832446984211)) (lf 11215908654132681342992) (lf 15101206673) (lf 3326235)) (node (lf 121506572230797) (lf 35738222026781) (lf 53332690034775) (lf 3211615))) (node (node (node (lf 4764803079) (lf 12215148598) (lf 4764803079) (lf 4764803079)) (lf 92370051022980) (lf 581699) (lf 876643)) (node (node (lf 2951623176328392572936) (lf 12885450816) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1925307) (lf 14027432133) (lf 68726725247036)) (node (lf 12282159239) (lf 3691421747) (lf 52232641470535) (lf 3244331)) (node (lf 12819062935) (lf 95509714830349899919622172) (lf 140202833862863) (lf 3252619))) (node (node (node (lf 13745036271623) (lf 1925155) (lf 13745036271623) (lf 13745036271623)) (lf 127004935774343) (lf 12027736546106338197510) (lf 13503516619794991923246)) (node (node (lf 3422724115) (lf 1597540) (lf 3422724115) (lf 3422724115)) (lf 15906349229) (lf 5302181903) (lf 17248821441)) (node (lf 84122774184073) (lf 34638307581975) (lf 66526426882073) (lf 3326271)) (node (lf 53328528777233) (lf 11732417495893935570990) (lf 436900847076180000) (lf 117657408552976)))) (node (node (node (node (lf 1597573) (lf 126454038577176) (lf 1597573) (lf 1597573)) (lf 123705863938201) (lf 17114325167) (lf 486445941139210276)) (node (node (lf 11342585993) (lf 11275272232) (lf 11342585993) (lf 11342585993)) (lf 128104984289447) (lf 127556637982856) (lf 17248886961)) (node (node (lf 10537312403) (lf 139652339056726) (lf 10537312403) (lf 10537312403)) (lf 16040583343) (lf 1712335) (lf 3293455)) (node (lf 14698111123) (lf 4228358203) (lf 68725718491165) (lf 3211601))) (node (node (node (lf 11074084997) (lf 10469802012) (lf 11074084997) (lf 11074084997)) (lf 29140078370853) (lf 141300197744817) (lf 1908841)) (node (node (lf 918828892453707908) (lf 105565330604086) (lf 918828892453707908) (lf 918828892453707908)) (lf 876591) (lf 1925327) (lf 8389615707)) (node (node (lf 10268893331) (lf 15436021862) (lf 10268893331) (lf 10268893331)) (lf 12953460911) (lf 5839151123) (lf 3178789)) (node (lf 6936696433977169445004) (lf 68723570860061) (lf 69825498701903) (lf 3195235))) (node (node (node (lf 4765048839) (lf 1597475) (lf 4765048839) (lf 4765048839)) (lf 56628003282983) (lf 1630403) (lf 1941613)) (node (node (lf 114908697059465) (lf 12885721152) (lf 114908697059465) (lf 114908697059465)) (lf 4094042157) (lf 15906480325) (lf 69827176546398)) (node (lf 1253401) (lf 3691405331) (lf 396364601467912214) (lf 3178801)) (node (lf 14966841495) (lf 105565801365676) (lf 14967070935) (lf 3277179))) (node (node (node (lf 22541666164741) (lf 1335416) (lf 22541666164741) (lf 22541666164741)) (lf 6715398561535624495238) (lf 15503909063) (lf 16040911023)) (node (node (lf 10403094675) (lf 1925187) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 14027448519) (lf 3195139)) (node (lf 720660063086346376) (lf 34088551759894) (lf 6241869907) (lf 3227973)) (node (lf 53330676293657) (lf 11732696719070832541742) (lf 141302345474257) (lf 15771762704))))) (node (node (node (node (node (lf 286725) (lf 10200834072) (lf 286725) (lf 286725)) (lf 10805813393) (lf 12953575607) (lf 1153045214564843680)) (node (node (lf 9731907719) (lf 11274715176) (lf 9731907719) (lf 9731907719)) (lf 26940786663461) (lf 127008023044231) (lf 131407143362735)) (node (node (lf 29138736029715) (lf 1015875) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 16040714439) (lf 3326211)) (node (lf 1269787) (lf 101167352037526) (lf 4501428942933745877018) (lf 3211591))) (node (node (node (lf 1597587) (lf 139648178307096) (lf 1597587) (lf 1597587)) (lf 123705863905425) (lf 35738356162593) (lf 61029808136231)) (node (node (lf 42333143965709) (lf 548916) (lf 42333143965709) (lf 42333143965709)) (lf 6789194545579406164104) (lf 745549) (lf 1153052362329948336)) (node (node (lf 702645114753925252) (lf 15033368672) (lf 702645114753925252) (lf 702645114753925252)) (lf 35737416622097) (lf 15101206733) (lf 3293461)) (node (lf 51131384602653) (lf 4501284810151336230938) (lf 14832853149) (lf 3277139))) (node (node (node (lf 11074183301) (lf 10469998620) (lf 11074183301) (lf 11074183301)) (lf 55528894341157) (lf 9445602264933595545776) (lf 1908967)) (node (node (lf 13892722831) (lf 12214632502) (lf 13892722831) (lf 13892722831)) (lf 1417379) (lf 5436448837) (lf 68727732019293)) (node (node (lf 14429659287) (lf 1015915) (lf 14429659287) (lf 14429659287)) (lf 12953460909) (lf 1810581) (lf 3211559)) (node (lf 8117414157133615890572) (lf 68723839311917) (lf 12913288357382577635406) (lf 3309933))) (node (node (node (lf 11208351879) (lf 15033172003) (lf 11208351879) (lf 11208351879)) (lf 56628540137479) (lf 1613957) (lf 15906480301)) (node (node (lf 7674566190327676371080) (lf 12885917760) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686309) (lf 8707854109071898083468) (lf 140754603065534)) (node (lf 18143619751945) (lf 32988906012692) (lf 122060220711062) (lf 3178813)) (node (lf 999903581619536014) (lf 35738356244535) (lf 17114587343) (lf 10939924496)))) (node (node (node (node (lf 548871) (lf 100065759117336) (lf 548871) (lf 548871)) (lf 12953329817) (lf 17114341567) (lf 59930162520101)) (node (node (lf 84122371432581) (lf 13087604776) (lf 84122371432581) (lf 84122371432581)) (lf 468400752277372964) (lf 13356277897) (lf 16040927441)) (node (node (lf 29138736029701) (lf 123159664394326) (lf 29138736029701) (lf 29138736029701)) (lf 11879702695) (lf 8781650092566125265038) (lf 3227913)) (node (lf 1270064576834265106) (lf 101717107875993) (lf 122060556427418) (lf 3162443))) (node (node (node (lf 1409359877) (lf 10469408796) (lf 1409359877) (lf 1409359877)) (lf 303139) (lf 35738289143840) (lf 495452590436827174)) (node (node (lf 112709673787525) (lf 819252) (lf 112709673787525) (lf 112709673787525)) (lf 8560118009301034123400) (lf 12175328519692063703106) (lf 1007699)) (node (node (lf 30238247673863) (lf 876644) (lf 30238247673863) (lf 30238247673863)) (lf 35737416572945) (lf 123709085556881) (lf 3195163)) (node (lf 3394471143134332092428) (lf 104466222637210) (lf 14832738461) (lf 3277149))) (node (node (node (lf 1105927) (lf 426019) (lf 1105927) (lf 1105927)) (lf 95119098552453) (lf 9445602263833815416992) (lf 1925227)) (node (node (lf 26939175837705) (lf 12214796342) (lf 26939175837705) (lf 26939175837705)) (lf 1532079) (lf 7315497029) (lf 68727664902236)) (node (node (lf 12282159251) (lf 1015928) (lf 12282159251) (lf 12282159251)) (lf 11879653521) (lf 52232775721043) (lf 3326247)) (node (lf 10805764239) (lf 68723570810909) (lf 123710025162959) (lf 3285391))) (node (node (node (lf 13356032135) (lf 15435874339) (lf 13356032135) (lf 13356032135)) (lf 100617059377319) (lf 56630151012359) (lf 69826438291503)) (node (node (lf 7674638256168252833928) (lf 15033172035) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992677) (lf 7449747535) (lf 17249067233)) (node (lf 396330512580509704) (lf 1499191) (lf 122060220711062) (lf 3244351)) (node (lf 35736342732825) (lf 69823350956079) (lf 53332690051105) (lf 105562780467216)))) (node (node (node (node (lf 1106053) (lf 117657945423896) (lf 1106053) (lf 1106053)) (lf 15101075617) (lf 12819292335) (lf 486445941139456036)) (node (node (lf 11342520453) (lf 126455112319016) (lf 11342520453) (lf 11342520453)) (lf 92919941079177) (lf 127557309087940) (lf 16040730801)) (node (node (lf 10182836931262867980292) (lf 15772336214) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12819226791) (lf 1513262256791076940) (lf 3244301)) (node (lf 120407060603027) (lf 101717040758936) (lf 68725718605853) (lf 3293515))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (lf 1351843) (lf 106115691389105) (lf 127558852591782)) (node (node (lf 112710479093893) (lf 983092) (lf 112710479093893) (lf 112710479093893)) (lf 483373) (lf 1925325) (lf 679987)) (node (node (lf 47832446984199) (lf 17046683748) (lf 47832446984199) (lf 47832446984199)) (lf 106114751783081) (lf 1712273) (lf 3178785)) (node (lf 88521223348365) (lf 68723839311931) (lf 69825498701915) (lf 3244383))) (node (node (node (lf 2617368583) (lf 12885426211) (lf 2617368583) (lf 2617368583)) (lf 94569074278532) (lf 680003) (lf 1007723)) (node (node (lf 2951695233922430500872) (lf 13087801408) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1053944579064430754) (lf 14832771277) (lf 2089087)) (node (lf 14429642887) (lf 3959857203) (lf 52232641372183) (lf 3260715)) (node (lf 14966546583) (lf 95509714816837451367415836) (lf 15101321423) (lf 3162491))) (node (node (node (lf 22541129293831) (lf 1335403) (lf 22541129293831) (lf 22541129293831)) (lf 100617059360903) (lf 14430101703) (lf 13503584176538449985582)) (node (node (lf 5570207763) (lf 15435874371) (lf 5570207763) (lf 5570207763)) (lf 15906218125) (lf 7449862223) (lf 141304291655872)) (node (lf 101715094462601) (lf 34088551858214) (lf 66526963769369) (lf 3350935)) (node (lf 53330676293661) (lf 11732696719620923932726) (lf 436900847076114464) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 10201423896) (lf 1204359) (lf 1204359)) (lf 106113677893777) (lf 9371810785588751548590) (lf 1892455)) (node (node (lf 11342651529) (lf 11275305000) (lf 11342651529) (lf 11342651529)) (lf 101716168335497) (lf 127557309087880) (lf 15638077617)) (node (node (lf 86321931657349) (lf 15033204832) (lf 86321931657349) (lf 86321931657349)) (lf 8781505959783715618958) (lf 14027448465) (lf 3326223)) (node (lf 981886983818403986) (lf 4094124083) (lf 12839366271999406604316) (lf 3244369))) (node (node (node (lf 13221568645) (lf 126454307012636) (lf 13221568645) (lf 13221568645)) (lf 55528357437477) (lf 106115557171377) (lf 66527500755045)) (node (node (lf 1171471) (lf 12214362166) (lf 1171471) (lf 1171471)) (lf 483363) (lf 1794243) (lf 8389615675)) (node (node (lf 100615582834835) (lf 15436054630) (lf 100615582834835) (lf 100615582834835)) (lf 11879702673) (lf 6107586579) (lf 3195173)) (node (lf 8117288054694580748428) (lf 35738221977645) (lf 69825364451415) (lf 3228003))) (node (node (node (lf 9597689991) (lf 1335363) (lf 9597689991) (lf 9597689991)) (lf 30239321546759) (lf 1613893) (lf 68726792429645)) (node (node (lf 97316510998665) (lf 126456722931776) (lf 97316510998665) (lf 97316510998665)) (lf 7315267629) (lf 13758931085) (lf 69827176546366)) (node (lf 18143619768341) (lf 33538661834789) (lf 423386749323493398) (lf 3211569)) (node (lf 855771900466610318) (lf 105565801365660) (lf 17114587355) (lf 3342715))) (node (node (node (lf 22541666230281) (lf 1015843) (lf 22541666230281) (lf 22541666230281)) (lf 8486322024707362447522) (lf 14430036103) (lf 17114718415)) (node (node (lf 10403111059) (lf 1597547) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 14966989007) (lf 3227907)) (node (lf 828750302635278484) (lf 101717107859607) (lf 8255152219) (lf 3260741)) (node (lf 53330676293649) (lf 106115691405495) (lf 1153045214564942032) (lf 9664659472))))) (node (node (node (node (node (lf 548869) (lf 10939990040) (lf 548869) (lf 548869)) (lf 12953329821) (lf 140200686117047) (lf 1153045214430625952)) (node (node (lf 92919001325703) (lf 100066832859176) (lf 92919001325703) (lf 92919001325703)) (lf 22542605918217) (lf 8486466157489704943750) (lf 140203773255855)) (node (node (lf 29139004465171) (lf 1597564) (lf 29139004465171) (lf 29139004465171)) (lf 4228243471) (lf 13893165199) (lf 3350935)) (node (lf 1270046982634954770) (lf 104465886920854) (lf 14967087323) (lf 3227975))) (node (node (node (lf 873787397950718084) (lf 10469269532) (lf 873787397950718084) (lf 873787397950718084)) (lf 123708011454617) (lf 35738221944865) (lf 495453140528414790)) (node (node (lf 9887797121270329483268) (lf 1597492) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560118009301034123428) (lf 647235) (lf 1153052362061512880)) (node (node (lf 1237015) (lf 15033401440) (lf 1237015) (lf 1237015)) (lf 35737416605737) (lf 1712333) (lf 3326229)) (node (lf 51131384569877) (lf 12819341499) (lf 15101305037) (lf 3293523))) (node (node (node (lf 13221666949) (lf 139648446742556) (lf 13221666949) (lf 13221666949)) (lf 55528894275589) (lf 9445602264933595545760) (lf 15638257833)) (node (node (lf 13892968591) (lf 126456051843126) (lf 13892968591) (lf 13892968591)) (lf 1532077) (lf 6241787981) (lf 68727732019261)) (node (node (lf 100615582834823) (lf 1925244) (lf 100615582834823) (lf 100615582834823)) (lf 11879686289) (lf 1613973) (lf 3227943)) (node (lf 10805797015) (lf 68723839311901) (lf 123710025195735) (lf 3342701))) (node (node (node (lf 13355835527) (lf 15033720928) (lf 13355835527) (lf 13355835527)) (lf 88858040197222780681601030) (lf 13758931077) (lf 130307833036972)) (node (node (lf 7674638247921714299016) (lf 139650862661696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685025453) (lf 1695823) (lf 140754602934462)) (node (lf 48930482233365) (lf 29140413874196) (lf 14899929238) (lf 3277117)) (node (lf 999903581216882830) (lf 69823350956091) (lf 9371954918371161194702) (lf 92368640737296)))) (node (node (node (node (lf 286739) (lf 105563317338136) (lf 286739) (lf 286739)) (lf 15100813465) (lf 12819325111) (lf 59930430971941)) (node (node (lf 9731907717) (lf 117659019165736) (lf 9731907717) (lf 9731907717)) (lf 468396903785332744) (lf 15638077639) (lf 16040927409)) (node (node (lf 29139004465157) (lf 14362116182) (lf 29139004465157) (lf 29139004465157)) (lf 12819243183) (lf 1712209) (lf 3293449)) (node (lf 10537361555) (lf 106115288604825) (lf 1810525) (lf 3195211))) (node (node (node (lf 2483101701) (lf 100066027552796) (lf 2483101701) (lf 2483101701)) (lf 319523) (lf 292768064666468384) (lf 130857454854342)) (node (node (lf 95118293082253) (lf 15435874356) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034107016) (lf 1695949) (lf 1007667)) (node (node (lf 47830433718279) (lf 1925220) (lf 47830433718279) (lf 47830433718279)) (lf 11215908654132681343016) (lf 14027432081) (lf 3244315)) (node (lf 86322065875085) (lf 1548349) (lf 1008927827197264028) (lf 3293533))) (node (node (node (lf 1543577607) (lf 1335348) (lf 1543577607) (lf 1543577607)) (lf 94569275629730) (lf 1597507) (lf 893035)) (node (node (lf 44533509398541) (lf 12214829110) (lf 44533509398541) (lf 44533509398541)) (lf 1925295) (lf 7315628109) (lf 68727664902204)) (node (node (lf 14429642899) (lf 17046683768) (lf 14429642899) (lf 14429642899)) (lf 12953460881) (lf 52232775721031) (lf 3162411)) (node (lf 12819112079) (lf 68723570745373) (lf 140202833862871) (lf 3309935))) (node (node (node (lf 7305658333200028598407) (lf 15436374118) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100616656707719) (lf 56630687883271) (lf 61029808201775)) (node (node (lf 1204243) (lf 15033983072) (lf 1204243) (lf 1204243)) (lf 11611185293) (lf 6375989319) (lf 17249067201)) (node (lf 396334361072549896) (lf 34638307680295) (lf 66526963769431) (lf 3277119)) (node (lf 53328528777241) (lf 69823216705591) (lf 53332689952801) (lf 9664225296)))) (node (node (node (node (lf 1204357) (lf 123155503644696) (lf 1204357) (lf 1204357)) (lf 88521223381137) (lf 140200551833775) (lf 468429893160960036)) (node (node (lf 92919001391241) (lf 11275165736) (lf 92919001391241) (lf 92919001391241)) (lf 101716705222823) (lf 114362498449544) (lf 17248919785)) (node (node (lf 86321931657363) (lf 14362280022) (lf 86321931657363) (lf 86321931657363)) (lf 11745419407) (lf 1513254010252525584) (lf 3260685)) (node (lf 120409073885339) (lf 105565532782744) (lf 68725987057741) (lf 3342667))) (node (node (node (lf 4630683653) (lf 117658213859356) (lf 4630683653) (lf 4630683653)) (lf 1368227) (lf 141300197744825) (lf 1071984270166769830)) (node (node (lf 112711552966797) (lf 1015860) (lf 112711552966797) (lf 112711552966797)) (lf 385059) (lf 1695939) (lf 67076786634802)) (node (node (lf 10256632912558071889926) (lf 15435915366) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 11879702697) (lf 15101206673) (lf 3293473)) (node (lf 121506840682637) (lf 33539064504349) (lf 53332690001999) (lf 3293535))) (node (node (node (lf 2617434119) (lf 12886237248) (lf 2617434119) (lf 2617434119)) (lf 1368103) (lf 811075) (lf 1941739)) (node (node (lf 2951695242168969052172) (lf 117660629778496) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1417261) (lf 15906513101) (lf 69827243532351)) (node (lf 14429905047) (lf 3557187603) (lf 423386749323591750) (lf 3309867)) (node (lf 12819030159) (lf 106115557187741) (lf 17114603743) (lf 3187075))) (node (node (node (lf 22541666164743) (lf 1925283) (lf 22541666164743) (lf 22541666164743)) (lf 127005875364007) (lf 15503843527) (lf 17114718439)) (node (node (lf 3025491222364862709779) (lf 15436636262) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8707709976289488437388) (lf 7449731087) (lf 3162371)) (node (lf 101715631349897) (lf 34088551858198) (lf 1794139) (lf 3178821)) (node (lf 35736342700049) (lf 11732696719620923932718) (lf 436900846807679008) (lf 9664495632)))) (node (node (node (node (lf 1335431) (lf 15771828248) (lf 1335431) (lf 1335431)) (lf 123705863938193) (lf 1581121) (lf 61029942616135)) (node (node (lf 6198790635083801870468) (lf 139649252048936) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101716705222821) (lf 127557309071496) (lf 1153052362330144976)) (node (node (lf 10537345173) (lf 126458870415456) (lf 10537345173) (lf 10537345173)) (lf 1450033) (lf 15101206735) (lf 3178773)) (node (lf 1286173) (lf 4094124059) (lf 12839492372788972978204) (lf 3293521))) (node (node (node (lf 10000375941) (lf 10469859356) (lf 10000375941) (lf 10000375941)) (lf 29139809902597) (lf 141300197728441) (lf 57731273498665)) (node (node (lf 1216014783430647814) (lf 13087719478) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 876603) (lf 1925339) (lf 8523833435)) (node (node (lf 118207768879251) (lf 139653412798566) (lf 118207768879251) (lf 118207768879251)) (lf 106114751766697) (lf 12470404365078690807826) (lf 3227941)) (node (lf 8117414157133615939732) (lf 35738221977629) (lf 69825364418639) (lf 3178861))) (node (node (node (lf 10134560903) (lf 1597603) (lf 10134560903) (lf 10134560903)) (lf 56628540153895) (lf 1459208065340948484) (lf 68726792429613)) (node (node (lf 114908697043081) (lf 12885778496) (lf 114908697043081) (lf 114908697043081)) (lf 4094009381) (lf 15906611405) (lf 69827176415294)) (node (lf 13745439023113) (lf 29140480991253) (lf 423386199232135190) (lf 3260721)) (node (lf 999887088542466190) (lf 103916332482716) (lf 140202699579599) (lf 83572547584016))) (node (node (node (lf 9739988966106397196292) (lf 1335420) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8486285992611741450374) (lf 15503777927) (lf 17114718383)) (node (node (lf 84672462880915) (lf 1925315) (lf 84672462880915) (lf 84672462880915)) (lf 7449485359) (lf 16040730831) (lf 3252619)) (node (lf 828746454143238280) (lf 855785096552431766) (lf 6241869851) (lf 3293509)) (node (lf 10625612834976674545680) (lf 12953575611) (lf 1013431976714698912) (lf 9664692240))))) (node (node (node (node (node (lf 155655) (lf 92369177608216) (lf 155655) (lf 155655)) (lf 15100813469) (lf 12953575599) (lf 6913040483)) (node (node (lf 10268778631) (lf 105564391079976) (lf 10268778631) (lf 10268778631)) (lf 26940786647049) (lf 14027382981) (lf 9372022478413690945710)) (node (node (lf 15944596496389) (lf 17046683715) (lf 15944596496389) (lf 15944596496389)) (lf 7449600047) (lf 16040845519) (lf 3178761)) (node (lf 1270064574820999186) (lf 106115288719529) (lf 14832853147) (lf 3293511))) (node (node (node (lf 1089541) (lf 10940022812) (lf 1089541) (lf 1089541)) (lf 123708011454609) (lf 292768064666468384) (lf 495453140528414758)) (node (node (lf 9887797121271134789636) (lf 14362001460) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8560081976655523119240) (lf 745551) (lf 1153051262549885104)) (node (node (lf 30238247673875) (lf 139653010145376) (lf 30238247673875) (lf 30238247673875)) (lf 26941055115281) (lf 14027432081) (lf 3211543)) (node (lf 2213753419977885646860) (lf 12685107355) (lf 15101304989) (lf 3342675))) (node (node (node (lf 13221798021) (lf 11274616867) (lf 13221798021) (lf 13221798021)) (lf 88253503491431971867082756) (lf 9445602264933595480224) (lf 15638257833)) (node (node (lf 927837190414786694) (lf 12214689846) (lf 927837190414786694) (lf 927837190414786694)) (lf 1925293) (lf 7315529805) (lf 68727731888189)) (node (node (lf 118207768879239) (lf 17046683755) (lf 118207768879239) (lf 118207768879239)) (lf 106114751733905) (lf 14765555860) (lf 3260711)) (node (lf 12819112091) (lf 33538661785629) (lf 140202833862875) (lf 3211631))) (node (node (node (lf 11208417415) (lf 819235) (lf 11208417415) (lf 11208417415)) (lf 88859811084653856798556166) (lf 1630279) (lf 1957999)) (node (node (lf 7674638256168252850316) (lf 14362001475) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686285) (lf 5436465223) (lf 1153061708313116862)) (node (lf 144128933447761928) (lf 270245118056103956) (lf 14430027926) (lf 3162431)) (node (lf 1318945) (lf 35738356211759) (lf 1843297) (lf 9664102416)))) (node (node (node (node (lf 548883) (lf 10201096216) (lf 548883) (lf 548883)) (lf 12953329809) (lf 140200551866551) (lf 59930162274341)) (node (node (lf 92919001325701) (lf 123156577386536) (lf 92919001325701) (lf 92919001325701)) (lf 468400752277372936) (lf 14027382921) (lf 17248936145)) (node (node (lf 10182728842672787832836) (lf 126458199326806) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11879702671) (lf 53331750412305) (lf 3326217)) (node (lf 12550643867) (lf 105565532897448) (lf 68725987057755) (lf 3244363))) (node (node (node (lf 4630585349) (lf 105563585773596) (lf 4630585349) (lf 4630585349)) (lf 417827) (lf 35738289045536) (lf 130857454854310)) (node (node (lf 112710479126669) (lf 876596) (lf 112710479126669) (lf 112710479126669)) (lf 385069) (lf 1679555) (lf 811091)) (node (node (lf 47832447000599) (lf 983140) (lf 47832447000599) (lf 47832447000599)) (lf 11215841098488869093392) (lf 1843409) (lf 3293467)) (node (lf 103914386186381) (lf 35738222026805) (lf 1826911) (lf 3342685))) (node (node (node (lf 2617319431) (lf 12214255651) (lf 2617319431) (lf 2617319431)) (lf 774711505958748292) (lf 565315) (lf 909419)) (node (node (lf 44533509398537) (lf 139650191573046) (lf 44533509398537) (lf 44533509398537)) (lf 1532067) (lf 7315496973) (lf 68727664771132)) (node (node (lf 118209782145171) (lf 17046683772) (lf 118209782145171) (lf 118209782145171)) (lf 7084346957107568115856) (lf 52232775720983) (lf 3195179)) (node (lf 10403111055) (lf 95507501207548606221221916) (lf 15101321431) (lf 3342703))) (node (node (node (lf 1122313) (lf 876579) (lf 1122313) (lf 1122313)) (lf 127005875314855) (lf 12027664488512300269574) (lf 13503584176538450182222)) (node (node (lf 1543675923) (lf 819267) (lf 1543675923) (lf 1543675923)) (lf 15906218149) (lf 7449731143) (lf 141304358772929)) (node (lf 396334361072533512) (lf 34638307680279) (lf 53332287348761) (lf 3309887)) (node (lf 35736342732817) (lf 69823216672815) (lf 436900847076180048) (lf 13087408144)))) (node (node (node (node (lf 1335429) (lf 10201366552) (lf 1335429) (lf 1335429)) (lf 106113677893785) (lf 17114325175) (lf 486444291670442020)) (node (node (lf 10268844169) (lf 15771959336) (lf 10268844169) (lf 10268844169)) (lf 97318121824393) (lf 1044949476048404616) (lf 17248886993)) (node (node (lf 10268876947) (lf 14362312790) (lf 10268876947) (lf 10268876947)) (lf 12819226767) (lf 15101206735) (lf 3326221)) (node (lf 12550627475) (lf 1531963) (lf 68725987057693) (lf 3178833))) (node (node (node (lf 10000343173) (lf 123155772080156) (lf 10000343173) (lf 10000343173)) (lf 1351717) (lf 106115691323553) (lf 130857387475110)) (node (node (lf 918828891648401540) (lf 17046683700) (lf 918828891648401540) (lf 918828891648401540)) (lf 483375) (lf 1794255) (lf 8523849851)) (node (node (lf 10256777027746147745798) (lf 15772467302) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 106114751783057) (lf 6107619411) (lf 3326241)) (node (lf 103914386137229) (lf 68723570860085) (lf 69825498701911) (lf 3318163))) (node (node (node (lf 4764917767) (lf 548899) (lf 4764917767) (lf 4764917767)) (lf 30239724216359) (lf 1614019) (lf 1958123)) (node (node (lf 2951695242168969052168) (lf 123158187999296) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 3288703013) (lf 14832738501) (lf 69826438225983)) (node (lf 118209782145159) (lf 3959873587) (lf 423386749323591702) (lf 3326251)) (node (lf 14966513807) (lf 106115557073053) (lf 140202699612375) (lf 3219847))) (node (node (node (lf 13745036271621) (lf 983075) (lf 13745036271621) (lf 13745036271621)) (lf 127005875298439) (lf 13893165191) (lf 16040911055)) (node (node (lf 10134659219) (lf 876611) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 4058707078566841466894) (lf 3187075)) (node (lf 6789122479188201341064) (lf 30239925518358) (lf 6376104027) (lf 3195205)) (node (lf 53328528744465) (lf 11732696719620923899950) (lf 436899747296051232) (lf 126453501706256)))) (node (node (node (node (lf 1597575) (lf 10201530392) (lf 1597575) (lf 1597575)) (lf 123708011454621) (lf 35738356260913) (lf 57731273252903)) (node (node (lf 15944059559941) (lf 12214255668) (lf 15944059559941) (lf 15944059559941)) (lf 101716168319113) (lf 647245) (lf 1153052362330144944)) (node (node (lf 10268876933) (lf 15033262176) (lf 10268876933) (lf 10268876933)) (lf 35737416622121) (lf 123709085573265) (lf 3227925)) (node (lf 33537319477275) (lf 8254890043) (lf 15101305051) (lf 3162451))) (node (node (node (lf 11074117765) (lf 15771861020) (lf 11074117765) (lf 11074117765)) (lf 55528894308389) (lf 141300197695649) (lf 66527500754985)) (node (node (lf 9731956871) (lf 117659958689846) (lf 9731956871) (lf 9731956871)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 8523833403)) (node (node (lf 10268893319) (lf 983147) (lf 10268893319) (lf 10268893319)) (lf 11879686313) (lf 1810629) (lf 3309861)) (node (lf 8117414157133615939724) (lf 68723839311925) (lf 12913153249393756520526) (lf 3195245))) (node (node (node (lf 11208302727) (lf 14362001443) (lf 11208302727) (lf 11208302727)) (lf 56627600613383) (lf 1679557) (lf 13429720636300764741676)) (node (node (lf 114910844559501) (lf 15772155968) (lf 114910844559501) (lf 114910844559501)) (lf 7315234853) (lf 14832738445) (lf 69826371108926)) (node (lf 18143619768329) (lf 33538661720085) (lf 122609976533143) (lf 3309873)) (node (lf 999903581619568790) (lf 105565801250972) (lf 14967038159) (lf 85771570872336))) (node (node (node (lf 9740061023700435124228) (lf 17046683683) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8486322024707295297670) (lf 127008023109831) (lf 16040714415)) (node (node (lf 1220629) (lf 983107) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 14027448463) (lf 3260675)) (node (lf 828750302635278472) (lf 104465954168998) (lf 6376087635) (lf 3342661)) (node (lf 10625756967207516209168) (lf 140200686117051) (lf 1153045214564941984) (lf 139647641436176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2302360c6530d81 0x15524a8c8bf0ada 0x1b724a9c4690b6a 0xbb40dc49558d6e) (w 0x1024169495785d6 0x1aac36e43ff87fe 0x78c034850a92b3 0xc4618683110ba6)) (q (w 0x158226dc4db016d 0x1ac41bb495b8bba 0x16542f8495d8c52 0xfbc12b837292bf) (w 0x1ce43a88249057e 0x1bd437d86f70dfa 0x172425f49618022 0x1acc2ab49638ba6))) (q (q (w 0x259e1a8837492cb 0x1b3a4b4c1430ac9 0x4fc012496b8d6e 0x11cc2b1496d8272) (w 0x4241b1496f8b96 0x25ce35983bd12e3 0x238a3a3c7cb0e8d 0x5fa4bac9250426)) (q (w 0x101c1694977841a 0x82c0bf43fd87fa 0x25ee303862492f3 0x23824bec38d12f1) (w 0x1e324bfc9230426 0xe3444c49818fae 0x14bc2fd498391c2 0x261e37785fe930b)))) (q (q (q (w 0x1d3a4c4c56d0be9 0x25f446b498b8fae 0x25f60bf820d111e 0xe024c6c41703b5) (w 0xe2c45c498f882e 0xe344424991910e 0x20324c8c9910712 0x26444058807070e)) (q (w 0x23944c788b89323 0x265623c85669327 0x15924cbc983103d 0x1aac36c49998b9e) (w 0x15a24cec5551337 0x267e2f0856988f6 0x246a4d0c3e90db9 0x1f5c39549a38c76))) (q (q (w 0x2696100882e8e57 0x4d24d3c17f12f2 0x8040ed41358e4e 0xc1418083728e4f) (w 0x26a622f85468603 0xd924d5c52f0c09 0xe3444149ad86a2 0x1edc3c949af9142)) (q (w 0x26c615f84ab0eaa 0x13d627884f51339 0x11224cec47b0049 0x1d5a4d9c20b0816) (w 0x22823abc2bf0e0a 0x9b41be49b5842e 0x1ac430a49b78806 0x26ee2f089689373))))) (q (q (q (q (w 0x20aa4dec20102f1 0xe2c44f49bf823a 0x134424d49c19106 0x240401249c38932) (w 0x11ec2b3490190f2 0x16ac08c8546938b 0x9bc31a49c788be 0x272e135837c9393)) (q (w 0x22824e6c40f05a5 0x26724e7c8a9044a 0x85c46b499d88b2 0x8d415449d18432) (w 0x8640bc49d38466 0x275e35e86dc93ab 0xafa4ecc0f903b5 0x175430147558eaa))) (q (q (w 0x9c415549db841a 0x140c34349dd8c8e 0x136626c869c93bf 0x12fa4f0c26f0705) (w 0x1814280858509ae 0x64c2c544d78c06 0x27961a4844893c7 0x25b24f3c9590aad)) (q (w 0x25b60a1886111d2 0x27a611a838310a1 0x27ae0a2813b0049 0xaaa4f6c56d0ab5) (w 0x233a4f7c6490692 0x1b3a4f5c90913d6 0xd8a4f8c5970796 0x8fc1b449f386a2)))) (q (q (q (w 0x27de2d589a893eb 0x5fa4fcc09702f1 0xfa41b949fb812e 0x27fe08d818093fb) (w 0x1404500c5890bc9 0x1d32501c1e303b6 0xafc38e8a058faa 0x28143884a07821e)) (q (w 0x1272388c0a5057e 0xdca502c45f0a4a 0xf2c1b04a0986a2 0x283635686ce9417) (w 0x19c425589810f8d 0x1d443e886fa941f 0xf143674a118022 0x28561a883609427))) (q (q (w 0x155250bc6a90c25 0x1c143814a198b6e 0x1c16046849c8e07 0x282250dc23f0515) (w 0xfec2224a1d87d2 0x1a94174869c943f 0x288e34e86651443 0x156a512c3bf0861)) (q (w 0xff2513c5b7025e 0x814225844907ae 0x28ae092816c9453 0x1bee37e86fb0021) (w 0x1bf6189830b0885 0x1a7c35284d50cc9 0x28be0c781de945b 0x5b2518c3ad0d9d)))))) (q (q (q (q (q (w 0x1d5c3e74a3380f6 0x28de26586ca946b 0xafa508ca11057d 0x1ac41b947518ea2) (w 0x28ee35486109473 0x162a3c7c78f0955 0x28fe2ed8a3d8322 0x42520c6ad0db9)) (q (w 0x17c237ac6f70dea 0x4bc2ac46f783da 0x291620286e29487 0x1ba2523c1250ab5) (w 0x1ec3f84a498bb6 0x2936095816c9497 0x28d2527c0ff02d1 0x1b74183867107ca))) (q (q (w 0xd441bb4a518db2 0x1564359837694a7 0x295e20b86e894ab 0x1ec252cc10b02dd) (w 0x6f24c5c2bf1316 0x2b40734a5b831a 0x297e506836294bb 0x2272530c6b713e1)) (q (w 0x3f2531c88d0b6e 0x299e08c8a65831a 0x29a645c826f110d 0xd8a535c12f14a9) (w 0x22c0714a6d8d5a 0x29be0c881bc8117 0x772538c20102f5 0x26043d84a7381f2)))) (q (q (q (w 0x2a404549818956 0x29d61d383d88117 0x60218ac315018d 0x4942ac4a778136) (w 0x29ee195843094f3 0x263a53ec6ab0aa9 0xb141ef4a7f8282 0x173c2fe43db87b6)) (q (w 0x2a0622d854687bf 0x2a0e1e281eb0861 0x2a161b286b10c25 0x135635284d50d3d) (w 0x2a1e2ac86af0c49 0x3a2544c0c503c1 0x14bc24a4a8b8182 0x2a3e2e58560951b))) (q (q (w 0x2a46224821f07b9 0x159a549c5c50ac1 0xf5c1694a95829e 0x1f5c3bb4a9787aa) (w 0x264e09289928eef 0x2a66034806b0705 0x2a6e334866b1361 0x9f254ec6af0c51)) (q (w 0x17c0bf4a9f8626 0xe0454c8a9e9543 0x2a660a485670706 0x11242258401152d) (w 0xb4c54b8a1e953f 0x287e54f83430672 0x258a54fc5230c09 0xff24b1c8a51162))))) (q (q (q (q (w 0x2a8e222844b0686 0x180a552c51d0c05 0x5244f44aa78b9e 0x9f254cca991553) (w 0xe0411a830b028a 0x2444ff4aab86fe 0x2ab6233863693ff 0x2abe0bf803702f5)) (q (w 0xc6a558c58d0a8d 0xd0c1694ab38182 0x111422583fb0802 0x2ade13a837e956b) (w 0x18a254eca9d0ab1 0x63c1d54ab988ce 0x2aee202837e8757 0x4255ec18f0379))) (q (q (w 0x2fc07447038e06 0x105620a89cc957f 0x15924e6c6070c4d 0x181c3144ac18b9a) (w 0x2b16061850a9587 0x2b1e29786430935 0xf72554c36b1551 0xdf2165c2c10596)) (q (w 0x1adc36d43dd8806 0x2b2e23e8ac69593 0x1ab41ba83e10dc9 0xb4c20886e4959b) (w 0xfc176824e959f 0x136e02084da95a3 0x2b42031c0630629 0x8d413d43158466)))) (q (q (q (w 0x1a1e32b868684f7 0x9e2242c4590909 0x8d413f4279846a 0x9f611a827c84ff) (w 0x93a332c6550cc9 0x8cc128424f8466 0x94e119825284a3 0x277a126c2330499)) (q (w 0x193433049df8cae 0x197e326865e8cc3 0x9a2132c22d04c9 0x8b41334269845a) (w 0x14f6229853c84cf 0x11c2237c45108dd 0x8ac123447188a2 0x19ce3278672848f))) (q (q (w 0x19ba22ec44f08b9 0x193c338466f8c9e 0x182632886088ce3 0x26da124c22b0491) (w 0x54c4cf49b782a2 0x277604489dc933f 0x22a4f5c88113d5 0x115c26b408b842a)) (q (w 0x264e097899289af 0x2a6a27ac5bd09e9 0xc3c1884a9b8c9e 0xc461b58a98861f) (w 0x424b0c22b12c1 0x1be400847018e02 0x4637f80108df3 0xafa37fc74d057d))))))) (q (q (q (q (q (q (w 0x1d4c15f474d8e9e 0x1d3e3c584aa857f 0x12aa3a9c78d0955 0x1e4c255478b8f22) (w 0x12ae3ca84aa8f1b 0x14f23c8c7a50a79 0x1e8c29e47938f42 0x1e863d3853c8f2b)) (q (w 0x182229ec79f0a79 0x1ee4304479f8f76 0x1e8e3ec86c08c13 0x1b023d2c7db0d81) (w 0x1f543b346c18fa6 0x1d063ea87408ecf 0x1bfa3c0c7d50f01 0x1f543a746ff8faa))) (q (q (w 0x14f63ea853c8e9f 0x1cea360c7d50d81 0x1f5c3df473b8fae 0x1be63eb86f88f4f) (w 0x1d4a3a6c7d70e99 0x1f5c30447538fae 0x1c2e3e8870a8c13 0x1cf238fc7d10e3d)) (q (w 0x1f443a2473d8fa2 0x1de63e887788e8b 0x1e4a3c2c7d10f09 0x1f443cf47938fa2) (w 0x1dee3e5877a8f3f 0x1d7238ac7cb0e29 0x1f2c008475d8f96 0xafe3e582be8023)))) (q (q (q (w 0x1c323c5c7cb0f15 0x1edc38c470d8f6e 0x1c8e3db87228e33 0x1cd2397c7b70e5d) (w 0x1edc3be47358f6e 0x1e1e3db87868efb 0x1eb23cec7b70f39 0x1edc3da47ad8f6e)) (q (w 0x1c063db87008f6b 0x1e423c6c7b70f19 0x1dcc3b847918f6e 0x1c6e3b9871a8ee3) (w 0x1d2a398c7730e61 0x1dcc387474b8ee6 0x1c963b987248e1f 0x1cda38bc7730e2d))) (q (q (w 0x1dcc3b047378ee6 0x1dce47e80248ec3 0x9225ac4b50049 0x2164012445788ae) (w 0x1ee647d80248f6f 0x92226c44d0049 0x12bc012445988b2 0x12ee25d8024895f)) (q (w 0x923ddc88b0049 0x234c01247bf91e2 0x1f4648280248f97 0x923e9c9090049) (w 0x22f401247d591d2 0x1f6647a80248faf 0x923edc8110049 0x2294012481191da))))) (q (q (q (q (w 0x1fbe3f7802490b3 0x12fa012c8330049 0x217425f40238046 0x6600c84be9067) (w 0x20ca00fc01f097d 0x21d43b944bf90ea 0x1ede11487b68ee7 0x11323dcc8730f71)) (q (w 0xe1c4db444d90b6 0x182611886089067 0x1eea3cfc2310f3d 0x21a43df47bb9092) (w 0x1f2e42a87ca8f7f 0x1f4a3e8c87d0fa1 0x21843ea47d39102 0x1f5e42887d68fab))) (q (q (w 0x1f6a3ecc86d0fb1 0x219440847db900a 0x216642688589023 0x923f1c7e30fdd) (w 0x8fc5424025904e 0x217611f86188fdf 0x222e11f89b906c1 0x210a452c0871595)) (q (w 0x284245ec3bd077e 0x8f4469c35506a6 0x2402474c36906c6 0x250400c801f0046) (w 0x51409d845691db 0x51409d890091e3 0x23ee137863291eb 0x23f62e385d1003d)))) (q (q (q (w 0x277415482e304a5 0xe02482c2710c8e 0xef42184909882a 0x45c08f87ba936f) (w 0x14bc324849a9373 0xb6c26589b0950b 0x2a6630986150c9a 0x2b4632286750d3d)) (q (w 0x51447884590931 0xf144154ad38276 0x14742fd4ad5877e 0x4ec42c4ad78ba2) (w 0x9bc3174ad9828a 0x112256ec67515b7 0x1aa43654adf8812 0x97c5084ae18c26))) (q (q (w 0xcdc1694ae384b2 0x49c37d43418682 0x275e2d989d695cb 0x2732573c10702dd) (w 0x8ac1454ae984ba 0x53407e4aeb845a 0x2bbe23c863695db 0x49c578c35906e9)) (q (w 0x2bd62d985f095e7 0xfce1f982b707ed 0xfde201840b119d 0x1d9257bc6b306e9) (w 0x1c821e9c3d3057e 0x164457a4af98022 0x1fac101882e95eb 0x2bf60aa856495f7)))))) (q (q (q (q (q (w 0x181c57fc25d0c51 0x256e239895a9603 0x2c0e2ef85d911d9 0x1f2a582c1010e01) (w 0x2c1e00c801f0046 0xdda584c6ad06e5 0x7c3e94b0b84b6 0x3aa586c9490032)) (q (w 0x2afa587c0a9011a 0x102c2234abf8106 0x2c4e28d80ea9623 0x8ac118861310cd) (w 0x2b960958ae4962b 0x15a258bc1570fa5 0x1b344a1456982a6 0xf3a58cc64d0ca6))) (q (q (w 0x73c0dc43cf8ec6 0xafc3b64b1b81c2 0x1b2a58ec39907ea 0x54c4e24b1f8ca6) (w 0x2c8e1ab86b49643 0x1b3a592c5df0ac5 0x2ca61dc8b278d76 0x2cae5878abf1201)) (q (w 0x2cb60a681531201 0x2cbe17d82fd0db5 0x1982598c2051621 0x2cce326874f0f7a) (w 0xbec17c8b09165d 0x2c463768b109613 0xcc459ac6ff0eb1 0x2ce601a8618966f)))) (q (q (q (w 0x2cee28a874f0f2d 0x198259ec4790ac1 0x1c0c3bf466185b6 0x2cfe227803508ba) (w 0x184a559c4131565 0x1ac43144b418ca2 0xbec17c83789687 0x2d1e17d8372968b)) (q (w 0xa3258fc64d163d 0x1b425a4c22d0456 0xecc5934b4b85b2 0x2d3e1078b10969b) (w 0x196c2618a3b0d95 0x182e30586b48987 0x2c4257ccaf90225 0x15c3144b51840a))) (q (q (w 0xbf417c89cc96a7 0x2d5e303861296ab 0x2d6627684f30c49 0x2d4a5adc77f08b9) (w 0xd430a4b5380aa 0x18ca5afc24116bb 0x1a925b0c64308f2 0x181c3084b638cea)) (q (w 0x2ce61208b3896cb 0x14525b3c75b0661 0x110a5b4c4a70946 0x133430c4b6b880a) (w 0x3cc29e4b6d8992 0x1d5c3e2453d8af2 0x1b62330c64d0cc2 0x11725b7c6530c9e))))) (q (q (q (q (w 0x1afc36e4b718efa 0x1bb44a74b7387ca 0x14cc3504b7591c6 0x11e43164b778c86) (w 0x2dee3038b5296f3 0x1b625bec533092d 0x2dfe2dc85f509d6 0x1b325a0c64d1681)) (q (w 0x10aa5c0c65d05b2 0x1b0c3054b8387ca 0x28ee51d86cc970b 0x115a5c3c06b0ac5) (w 0x285c5c04b89808e 0x1d45264b818cba 0x2e2e019828c949b 0x64011801f0f7d))) (q (q (w 0x2d2e16d8b4a971b 0x15925c7c6750dd1 0x1e41484b918bc2 0x19d431a4b938482) (w 0x2e5e3768446972b 0x2c1a5c4c2331711 0x1bb43724b0791be 0x2e6e2dc86dc9733)) (q (w 0x39a5cec6bf0db5 0x1efa5cfc0c30a42 0x9541c24ba182a6 0x2e9601184589747) (w 0x1bb45d3c40b0dc9 0x1e343e1865e9753 0x2eb63e786709757 0x18ba5d7c3ff0dc5)))) (q (q (q (w 0x2ece3218bb18cea 0x1d525c1c3b31705 0x10ba5dac31f064a 0x9d43174bb787d6) (w 0x7c3ea4bb98cf2 0x2eee48980230032 0xfe2595c2031655 0x19d43164bbd8eda)) (q (w 0x55c2b34bbf88f2 0x12525e1c47b1783 0x174476852508be 0x256c2b085670bae) (w 0x1adc4d04bc588f6 0x2f265b989b0978f 0x2f2e5968b030ac5 0xffe37683ff0dc9))) (q (q (w 0x2f363768343175d 0x2efa5e7c6070c29 0x83c2234bbf8c86 0x13bc3144bd1869a) (w 0x974303863d15d2 0x190c33a84d497a7 0x2f563768675179a 0x72e07581cb01c9)) (q (w 0x190c5ebc4790935 0x28ae515856697b3 0x2f6e28c852511d9 0x14842d6820301c5) (w 0x1b925eec4b70186 0x165c5094bdf8832 0x16e42d9878c9427 0x16e42d9878e97c3)))))))) (q (q (q (q (q (q (q (w 0x18d623a863497c7 0x8c5864be58cee 0x16342f84b0d9292 0x2fa635b8a1297cf) (w 0x241a5f5c6670dbd 0x18f45804bed8bc2 0x2fbe28885f69603 0xb4a5f8c5970be1)) (q (w 0x2e925f9c3430672 0x10aa5d2c47308f6 0x118424e4bf5878a 0x11cc2ef856088c3) (w 0x14cc046849a97ef 0x20c299849a97f3 0x126c01d849297f7 0x2ffe1f4842e97fb))) (q (q (w 0x1252600c25d0515 0x1adc36c4c0380ba 0x301e17180e0980b 0x70a604c67b1445) (w 0x19f43714c0b815e 0xcec06080e6981b 0x98451a8672981f 0x30465aa842e946b)) (q (w 0x11ba5accb590be9 0x2cd41974c1380b2 0xf9c1308372966b 0x305e1318376982b) (w 0x1d543a8870115ca 0x13ac27386249833 0x1a825accb591837 0x10c260ec6450cea)))) (q (q (q (w 0x9ac1bf4c1f8652 0x11ac13186289843 0x308e2eb856088d7 0x309633a86430c59) (w 0x1b3a56ec64515b9 0xefc3664c278d56 0x30ae2e98aa49853 0x77c0ee8317018d)) (q (w 0x30b62808484862f 0x30be09c813f0f75 0x5ea618c5af0aa9 0x19d45e64c338292) (w 0x30de0a18998986b 0x184261cc13d0f75 0x159261dc6070cb2 0x3040ed4c3d8292))) (q (q (w 0x31060a48566987f 0x824621c13f02fd 0x1740c04c458102 0x5443dd4c4782f6) (w 0x19c13e4c498296 0x13d627a84f69897 0x17c227bc52f0d4d 0x10c2626c58f0b62)) (q (w 0x180a627c3c31696 0x8bc1b94c518a5e 0x11445214c53845a 0x1adc4814c5588a6) (w 0x31663778c57920e 0x6444184c5b8bfe 0x317e084816898bb 0x7e40b44c6183da))))) (q (q (q (q (w 0x3e607c844c98c7 0x3e2632c67d0dcd 0x1adc48340f9823e 0x115422986b50dda) (w 0x1892633c8a306a2 0x199c33a88f30c76 0x1ad435b89070dc2 0x23bc22a845308a2)) (q (w 0x319c451835118d3 0x22ec47f85891206 0x31562b88c5498cf 0x240c635c3cb13e5) (w 0x151a637c10918db 0x20c2638c12108c6 0x31ce1a88363077a 0xf8c16b82bf0f45))) (q (q (w 0xd8421883e707d2 0x215c1de81f30856 0x31d61a884a911ee 0x1ad262ec1f318b9) (w 0x1bac4838c778d6e 0xd4422a84530bf6 0x161c2c4852f18f3 0x31ee45189031176)) (q (w 0x10ac2e183e71315 0x17c44b58b4d189e 0x6444188597078a 0x215c252857318aa) (w 0x170e62e84a911ee 0x159407d84630899 0x3e42c385890a8e 0x1c4606687109317)))) (q (q (q (w 0x313c215843107ce 0xf142fb81a9169a 0x15b40c888310b2e 0x170c407898b11ce) (w 0x240c63d88eb18ba 0x215c47f8c6711a2 0x22ec250800511ee 0x1c4421845c38306)) (q (w 0xf142fb81a9189e 0x23dc42b859703e6 0x23ca250c4a1000a 0x1144339862b171e) (w 0x1f3c4838455094a 0x215c627862b8eae 0xfa41f383e111ee 0x14b4271471187c6))) (q (q (w 0x196400c85ab08ca 0x1fb436880a90186 0x23e438881fb0842 0x1c461f0820103c6) (w 0xca416980c10fd9 0x18ac47c885b05aa 0x1c442f586c70862 0x8040c681e3089a)) (q (w 0x1ad42508831031e 0x4941b783710b5e 0x114c22885590aaa 0x60c22a88f710ae) (w 0xfa41f383e10ada 0xf040d346c787c6 0x1c7415f81110142 0x1ad463a86c10f46)))))) (q (q (q (q (q (w 0x114c228855906de 0x3c00288f710ae 0xf9c2b684a908aa 0x18aa050c3e307d2) (w 0x44647b88570652 0x1a041b7c4750c59 0x1b0636389028c57 0x1b82363c6410c29)) (q (w 0x114450c47118cea 0x31762b6898b88a6 0x17ac5a582f9140d 0x10a41b186bb03e6) (w 0xefc50486b50856 0x23dc42b845306a2 0x1622a800f000a 0x1b0448185551146))) (q (q (w 0x5642e1845308a2 0x1b062b688d11176 0x1ad2503c39f1645 0x11542298b4b86a2) (w 0x31d635b88a318cf 0x239c48189bb120e 0x1b0645d88eb0d82 0x5e263dc5170bf9)) (q (w 0xe3a63ec5470076 0x31fe0bc817b0136 0x151c231844d01f6 0x3206360820d01f2) (w 0x320e33d85d10dcd 0x321601180190899 0x23e42698c878a3a 0x322e37589da9913)))) (q (q (q (w 0x20c4646c3c512d5 0x241c2c685a71206 0x1b046408c891916 0x78a2e1c8d10b86) (w 0x82c0bd46c189fe 0x2f3a644c0fb1903 0x2440c04c8f847e 0x3224226820b1923)) (q (w 0x1b1a07cc5c301f2 0x1b1e22a844f047e 0x22244518c8991de 0x3e62e180f9071a) (w 0x32022e1c3491365 0x26c0be4c81871a 0x316e2e68c5a9927 0xa92643c529190d))) (q (q (w 0x2b0c4794c958c92 0x326623c8498992f 0x326e33d85e30dcd 0x23cc59e81d31329) (w 0xd245a841d38c76 0x1ad448186b7120e 0x2eba64ec45308aa 0x1adc483867d0dda)) (q (w 0x32741eb8a971206 0x1b1c4448c6f1062 0x114c47c885b0d6a 0xd4407c880f08aa) (w 0x2ebe47788a31176 0x31be08483cb06c5 0xa924b8c35112e1 0x1ba412a86910d12))))) (q (q (q (q (w 0x4940e88377159a 0x8dc4838bed0aca 0x222c1b086b71112 0xd441df81d30d6a) (w 0x113c22988a30722 0x23bc62a88e708aa 0x3e44078baf11a2 0x159a07cc9031176)) (q (w 0x11442ac41d388e6 0x8244fc469188a6 0x2ebe1de842a959b 0x3276104809502ed) (w 0x10ba64fc35118dd 0x23e46434ca18656 0x328e5e38906990f 0x23fa652c5cf11cd))) (q (q (w 0x84430140f981f2 0x32a62408562994f 0x32ae2d78bc717d9 0x159a656c1530ad5) (w 0x81c2ff4caf80ce 0x32ce12e8a1c9963 0x2f1a65ac34b0d49 0x1bb44834cb78b6e)) (q (w 0x28262ec8d118ba 0x3154218842f078a 0x165c59484a08143 0x20c405083231206) (w 0x2b340f382010fda 0x15b4348812502f2 0xd8a050cc55101e 0x31cc45144a1877a)))) (q (q (q (w 0x203c05080ff023a 0x23fc62e818318aa 0x290c40740a19176 0x11442b680a1010e) (w 0x22ec47f80f908a6 0x60e2d785688143 0x3e42b48cab1205 0x317645d80a111ce)) (q (w 0x149422f86390925 0x177c479801f0c52 0x15a41b689950b12 0x241c35b86b502a6) (w 0x114423d89030dda 0x234422a845311f2 0x60e0c1895486db 0x240c0c1899f120d))) (q (q (w 0x239c07c8c5d06da 0x5f2050c8bb0142 0x27120c1c179087e 0x11ec4e1436d828e) (w 0x31761b680f8887f 0x4744518c6d1061 0x31b609f817901fe 0x23cc312863b11dd)) (q (w 0x71c37386670cea 0x241c043845518da 0x11442aa85af1432 0x3174473856d08a6) (w 0x28445d88ff01f2 0x31b628685ee98bb 0x315435b8bed11cd 0x240c1a88c6918ce))))))) (q (q (q (q (q (q (w 0x28462e880f1146 0x17fa050c8bb11fe 0x30c622984511862 0x10aa62ec52f0bf9) (w 0x173c2b44c7383d6 0x27ca65ccc5511ce 0x3fc08e88a315aa 0x5e265dccb9101e)) (q (w 0x21c65d8cbd827e 0x240c65c880f041a 0x3e405088eb11fe 0x1a444734cbb9176) (w 0x228c6358830997f 0x32f4660c0ff023a 0x203a65ec087044a 0x32ec4688cbd1972))) (q (q (w 0x23fc05088eb1206 0x240a050c8bb01f2 0x1bc437588d11946 0x3e62fe86050b5e) (w 0x203a643c01f190d 0x114c2288a43041a 0x321600f8c849947 0x321e28e88f9190d)) (q (w 0x23e46424cb989a6 0x32a60a38ca8990b 0x32fa65dc5d30bf9 0x3e265ec143024a) (w 0x10a265fc5290b52 0x15544734cc387d2 0x162c2d785c5198b 0x321c050845308a2)))) (q (q (q (w 0x81c65f85a701f2 0x192444440f99176 0x13ec27e86e6990f 0x30c462d88e6997f) (w 0xd8c084880f044a 0x315c1a889030796 0x174c2e48c849863 0x203c268820d0bfe)) (q (w 0xd8c07f81090a8e 0xd4461888d1077a 0x328c6524c3198ce 0x30c661886050bf6) (w 0x11442d785cf1989 0x36418b4c5788a6 0x7740bc805b09fe 0x83462b85fd197a))) (q (q (w 0xd8c07f8109101e 0x30c462c88d1077a 0x3e441883510142 0x16e45d88a318ce) (w 0x83465c86eb0c05 0x241c08485d1101e 0x32141e586b706c6 0x16c2cf85a51206)) (q (w 0xd4407c883118ce 0x31da02dc8a31176 0xdd206cc45508a6 0x1b9c56083e1024a) (w 0x276c40740f98b96 0x19ec07c88e70ae2 0x321406c89070dd6 0xd442cf85a51206))))) (q (q (q (q (w 0x3e42cf8cb881f3 0x241c06c890281f3 0x203c2b888e712b6 0x14741a885fd041a) (w 0xc5e2e988a301f2 0x76c1de843511a1 0x12544bb806513e6 0x20c42268087027e)) (q (w 0x47c08e81170c0a 0x26a4291845f01fe 0x28410685c9190a 0x22ec18b88a301f2) (w 0x329402d8571101e 0x32142948c78886b 0x3e418b84350b16 0x28445d88a300b6))) (q (q (w 0x81c2fe405b9206 0xfa41ba40f98b52 0x329a21ac351062f 0x16c47f4c318baa) (w 0x315e08b844c80b7 0x315a62cc3bf06c1 0x2bc0754c57823e 0x14643524c5b8a5a)) (q (w 0x23445f68ba898ef 0x23fc62a88e7120e 0x22ec4818c751176 0x23dc42b8b3497db) (w 0x1a2412a82a4966b 0x2cd437286e90222 0xf9c18e82370486 0x10c41b0890707c2)))) (q (q (q (w 0x1adc35d8cab0856 0xa0445d8351077e 0xe440fc88ef1206 0x239c6338159083a) (w 0x2fb402d88eb18aa 0x1a2645d88ff1146 0x1a2459acc891111 0x126a344c8ff1146)) (q (w 0x7cc2154bed88ea 0xf8420588d118eb 0x51c09e844c98f3 0x203c66088ba990b) (w 0x1132651c9030d12 0x32142b380fd08f6 0x3296344880f0142 0x2b0c31282431469))) (q (q (w 0x36435a86150d76 0x114c25284510c76 0x115422788f710ae 0x36645d835111fe) (w 0x36447986431931 0x14fc4518ca50122 0x15b44738ca311de 0x203c47f805b11d6)) (q (w 0x31b251ac9030d12 0x31b659e8bd90b5e 0xf84002c00511a1 0x16bc63486e90dda) (w 0xd44344805b11d6 0x241c06c88f30cea 0x22ec47f8c670d6e 0x15544dd88e681b3)))))) (q (q (q (q (q (w 0x203c229845101b2 0x319c35b89070d12 0x36648188bb146a 0x23ac1f0840b0009) (w 0x1634488bb00b6 0x5e206cc0d911dd 0x21c2264a358286 0x328e043817898d3)) (q (w 0x329e3448209101d 0x10c41f383710221 0x2ca41e28c790856 0x82c3f6883111a2) (w 0x203c0f38ca70402 0x286448386910d12 0x114c228805b11d6 0x36445141119176))) (q (q (w 0x31e623e862c81b3 0x3642a384631949 0x32144e2844c81b3 0x203c06c811f022e) (w 0x165c41840d98d12 0x140ef81110402 0x1a442aa81250b5e 0x15b463386b7120e)) (q (w 0x240c45180d911ce 0x23ac050845308a2 0x203c45d88ff00b6 0xf841c240058d12) (w 0x2862ec856480b7 0x127206cc11f02f9 0x7cc4db41118a5e 0x45c08f8c688d13)))) (q (q (q (w 0x22ee043817e8d23 0x16944d44c69828a 0x19ca652c11f190b 0x9543144ca78606) (w 0x9541378c969957 0x16dc53f8906992f 0x114c2288555000a 0x32f647f8cb98ada)) (q (w 0x23fc660c6c71111 0x32f4662c38b1146 0x1265ec8ef000a 0x26c1884cc5998a) (w 0x2f0c4ca8c5702fa 0x23bc66280050292 0xdf265eccbd11ce 0x26c24e4cc7880a))) (q (q (w 0x23fc04d8cc09993 0x51462b4cc191de 0x332e002817f0302 0x32f44758cc10221) (w 0x26dc1958c86999b 0x86446887ed1062 0x332c0f382250446 0x333465e88eb1982)) (q (w 0xefc320888a990f 0xe2c4688cbd9112 0x142278c870712 0x228c48188ef11fe) (w 0x33060308c40990f 0x118c478808712ed 0x332e643885b000a 0x20c4666c32b136d))))) (q (q (q (q (w 0x8643f6888911a2 0x25c04d81e7044a 0x332c62b817d02f6 0x216c451846311e2) (w 0x2cd23f6cc87000a 0x143f688a30716 0x315c662817c8fdb 0x159c5e188ef0916)) (q (w 0x23ac2b688e70292 0x23fc64380050fda 0x228c65e88fe8fdb 0x113c1c4838b11a2) (w 0x1b1c47f4b35800a 0x142288c96997b 0xf8418e8428992f 0x8dc64b837d054a))) (q (q (w 0x1422a844f0c2a 0x18ec4f088f2889f 0x222447f8649089e 0x228c59a8005197a) (w 0x20cc62b444f91a2 0x315e59a8c93000a 0x239c64bc5af0ac9 0x2cd43f68cb90be2)) (q (w 0x85c418859703ce 0x113e227822511d6 0x113c0bd869102fd 0x228a227cb3511fe) (w 0x1a4662b88890d8e 0x23fa3f6c3bf1145 0x113c3f688d10d22 0x23c2227c90311de)))) (q (q (q (w 0x1442d844f08c6 0x1d14134444f990e 0x64e0c980fc8d23 0xaa23f6c4170709) (w 0x10aa59ac6470126 0x23424a4c57877e 0x12b428e8c08990f 0x25941bb4c098dd6)) (q (w 0xf8c0778a109973 0x32f61b98c1506ee 0x127428180610909 0x15dc25545038926) (w 0xfbc4d84cc5899a 0xc0c1324ccb87da 0x2b12667c6250c52 0x8c3ed4ac58a36))) (q (q (w 0x334640e8019003e 0xdd2539c0f714e5 0x17c2669c12f12ca 0x1c0c6624cd58ada) (w 0x1b3c1b186cd0066 0x5041be4cd786c2 0x336e031838919b3 0x26f2469c8d306c5)) (q (w 0xf243674cdd827e 0x4cc585824899bf 0x1d543a887010e7a 0x1e962c087a499c3) (w 0xf241b082df0da1 0xddc02c855899c7 0x139c2384ce58266 0xfa42db89e699cf))))))))) (q (q (q (q (q (q (q (q (w 0x33a6097837693cf 0x212c115822f18b1 0x30862008c2099d7 0x39607481b301c9) (w 0x19a43a7853708dd 0x1e0443586270c52 0x196c22e87750c86 0x1ad44338b150c2a)) (q (w 0x24001822f045a 0x21bc42b82310456 0x17d20d9c6b70c72 0x33be2db8ced83ee) (w 0x5a2678c52f0d41 0x88c0744cf38ae2 0x266c2ab4cf58a6a 0x11e4561886a9337))) (q (q (w 0x33de24d822d08ce 0x1eda67cc07b02dd 0x33ee00c801f0046 0x33f6117822d19d1) (w 0x1e5267fc20b0889 0x18fc4354d018f16 0x1adc2db86d89a07 0x341e32f86cc9a0b)) (q (w 0x28b2684cc53109d 0x5ba685c6ed0cea 0xf2c4124d0d83d2 0x8bc07f811d06ce) (w 0x11721b3c84b0456 0xc30a86130cb6 0x21da687c2310456 0xe3453b4d118c82)))) (q (q (q (w 0x343c68888471a27 0xd9408787210ef6 0xf2c4298825042e 0x34001822f077e) (w 0xd9c0ac884b0456 0x8ac117886706c2 0x10144f243679096 0x110c18e8aea8e43)) (q (w 0x101432486ed108e 0x214c31c81b310fe 0x212c1b083ad19d6 0x219a3bdc22f0456) (w 0x17c23bbc7771a1e 0x168c67d49e583ee 0x151c67dc8710b56 0x116c3ba874f09ca))) (q (q (w 0x2c5430a865b1a1e 0x14dc437885710ce 0x209407f82310d6a 0x8ac11783650212) (w 0x215e1b388031096 0x9bc4f7848b11f5 0x18ec320886b108e 0x2f92245c54710ce)) (q (w 0x1904435884704de 0x122c67d88670c76 0x3fc675885310ae 0x8bc1b28109104a) (w 0x21dc3bd884b0456 0x219a245c3671006 0x1ddc5b3477b8c82 0x1ec57582b50562))))) (q (q (q (q (w 0x8b443b877b051a 0x122c1c388470456 0xd9c4018ceb10a6 0xac4674884e8563) (w 0x8bc11683671006 0x185c67d8a808563 0x2b4435286590a32 0x219c31d886b0cea)) (q (w 0x1bb431c82310456 0x209435b887f0692 0x8ac11783610796 0xd9e67588531096) (w 0xd92245c67b18ed 0x8ac117836701fe 0x21da1b3c8771096 0xd9c3bbc8470ef6))) (q (q (w 0x1f8410d8b9686cf 0x2bac146831d00f6 0x213c2028387108e 0x215e115822d19fa) (w 0x213c3b383f518a5 0x200c08783890e3a 0xeb41e5882510ae 0xc117836506c2)) (q (w 0xaec15a822b001a 0xd9c35b887f1096 0xe1588ceb10a6 0x214c10b812502f5) (w 0x29dc5758846801b 0x213c2028441063a 0x200c10b800d06ee 0x214c35b887f045a)))) (q (q (q (w 0xeb41b280ff19d6 0x8ac1b083cb104a 0xac41b3884b045e 0x155c2d78b98801b) (w 0x4941c042b5880a 0x213c20282b50577 0x1aac006857119fa 0x33ac42986b710fe)) (q (w 0xe00182b110ee 0xd92006c377109d 0xac6425822b045e 0x33fa15ac0ff1501) (w 0x16dc2f84367871a 0x16dc0fc8cd48ecf 0x21be1c3884690af 0x2862540c2131355))) (q (q (w 0x2b465bf84e70d56 0x10c2001c00310f5 0x23c0c04b6783f2 0x4f44ca4b97871a) (w 0x4940a4800c9733 0xc42f822f045a 0x1a9c27e8686801b 0x3fc6494c778d3e)) (q (w 0x214c10b844699d3 0xf841d6831d083e 0x33ae675887a99f7 0x33f610f85a71355) (w 0x112c1f083871a11 0x33ac4298349088e 0x217c67b886699ff 0x1f840d985330006)))))) (q (q (q (q (q (w 0x1dec5a4806f00f6 0x81467f41b390ee 0x33ac42981b3108e 0xd841e58825075a) (w 0x8bc43d884b0456 0x8a41c48a1e8367 0x33de675885310e2 0x2bac31f899510d5)) (q (w 0x33dc4278c5319f6 0x82c0a18cff108e 0xf2c41281b31006 0x8ac1178361075a) (w 0x212c43b800310be 0x6ce675885310f6 0x30d44238d0315d5 0xeb42238cff063a))) (q (q (w 0x8bc629836107c2 0x21dc11588710452 0x21fc67588531096 0x5241c04aeb8366) (w 0x213c629c389080a 0x21fc675885315d6 0x33de001885f0366 0x33dc10b8a0b1049)) (q (w 0x21ec425822b045e 0x21ba67bcceb10a6 0x20943138a1f0c7e 0x19d443582b10212) (w 0x213c20286e30cce 0x21c4114822d15d6 0x21fc67588530462 0x21dc67b88030366)))) (q (q (q (w 0x81441241b39096 0x8ac11781b31416 0x33ac429887b1096 0x8a667588528367) (w 0x13bc23787810ee9 0x18ec4e68ac31a1e 0x21dc0018009045a 0x27bc04987b68013)) (q (w 0x21ac4ca826f029e 0xe1c5e188670012 0xac643d800310be 0x2654433800910d5) (w 0x49443d800310be 0x213c117822d06ee 0x1ddc114c2290562 0x8742988b0e8563))) (q (q (w 0x53c3f088250f6e 0x213c03d810902ae 0x49400683771006 0xd945a4800310be) (w 0x8b4145831d045e 0x8ac11488471096 0x18a423c886a8eeb 0x8c4116856708ce)) (q (w 0xac43ba800310be 0x209410a87e08463 0x5e442983bd0656 0x8b4145800d0306) (w 0x3fc5a4806f06c2 0x8a442381b306ca 0x36115884b045e 0x243648c6d10d5))))) (q (q (q (q (w 0x15cc4338b1510f6 0xd84037800d1006 0x217c115822f1692 0x21dc11488470006) (w 0x1dec11888631096 0xe43b8229108e 0x1e7a004c44f101d 0x1154304400d88aa)) (q (w 0x6ce3758ad68307 0x2732114c63b1585 0x18ec5bd422b8c76 0x8be1a68b4e845b) (w 0x3312118cc550011 0x18ec5ab42b18c9a 0x182625c8c08889f 0x32823bac0131209))) (q (q (w 0x18f4574477783ea 0x1e0631e8bce8ef7 0x2f723cfc2d71701 0x2243ba47b7895a) (w 0x1f862598bd48eeb 0x24a2261c4c50985 0x1fea401c63f0c82 0x2402407c8990132)) (q (w 0x159a412c8990112 0x8fc4d6484781ee 0xc0838b049097 0x214e31d8c8e909f) (w 0xe640778b531421 0xa2c1b2836105f6 0x9741a88a0906ee 0xb641b0485f8006)))) (q (q (q (w 0x9741a8885f0516 0x217c015836490bf 0x217e1b5800506a2 0x218e01784cb08b9) (w 0x18f4433c85f0519 0x21ae11f860704ba 0x1172437c77b0c9e 0x217a438c78f0ef2)) (q (w 0x18f4146877b0c9e 0xd9242fc60704ba 0x1d41464877848a 0x9741bb487b84be) (w 0x24163ce87c290ff 0x1562494c5310c09 0xdca508c5390252 0x189a561c3990736))) (q (q (w 0x28e617e82fb1472 0x2e3256bc12f02d5 0x3bc59f4ae9925a 0x2bae001816f02da) (w 0x33f2582c1290aad 0x9b41544b158de2 0x4f43e94b49810a 0x190444e4b4f828e)) (q (w 0x1d4c3d885c09703 0x2f564838947171b 0x78c0f282010335 0x4c41ac837697bb) (w 0x31560978cb89813 0x8940c04cc58ae2 0x4fc09c881099d7 0x33ee333831a99ef))))))) (q (q (q (q (q (q (w 0x33f629485a90c01 0x307a67fc57f0f29 0x10645444c1f83ea 0xdcc02a81369513) (w 0x19c5c3413786ea 0x2a4e23c8a92970f 0x1b62643c463190d 0x11c2681c6bd0b76)) (q (w 0x16f44d84d098f12 0x17c2687c0030b76 0x2942262c5f5098a 0xc54d4a518006) (w 0x23a600188e89537 0x2a62571c00315c5 0xc37a4a998006 0x4600180108deb))) (q (q (w 0x1c0a37cc0030df1 0xc37d47038006 0x1c0600187008df7 0x1d5a3aac0030ea9) (w 0xc3a847578006 0x1bfe00186fe8ea3 0xafa3a6c0030e99 0xc5e442bf8006)) (q (w 0x26c600189b09793 0x2cda5dac0031769 0xc1e94b378006 0x2cfe0018b3e87a7) (w 0x198257cc00315f1 0xc58e46618006 0x2b960018ae4963b 0x32f260cc0031831)))) (q (q (q (w 0xc6654cbd8006 0x234e00188d29997 0x338266bc00319ad 0xca428a40038006) (w 0x33863a989b10f32 0x344608a811b1201 0x99a68ac4630931 0x231268bc7010e92)) (q (w 0x1eaa68cc8c30c76 0x1c043aa4d1b8f16 0x347e37d87c89a3b 0x348617782e30d41) (w 0x1fc691c6f50e0d 0x924380873e9a4b 0x1d443a282649a4f 0x6400f88109a53))) (q (q (w 0x12aa695c9210046 0xf8c5da4d2d8e06 0x2fc2697c42b0862 0x15b450c4d3183e6) (w 0x34d610d84469a67 0x34de1bb86b10c4d 0x34e613083ef1411 0x70a69dc14f0ac9)) (q (w 0xd920e0c1c10392 0x196c4d841c9847e 0x1b3c36886bb0d72 0xaac01c82a49a7b) (w 0xbcc17881c29a7f 0x1d3c3d4859a9a83 0xd8c0198d268f53 0xd8c45b4d2786c2))))) (q (q (q (q (w 0x350e36786ad0d6e 0x1e3a09ac6f90269 0x19c26a2c5b50b62 0x10543744d4785fa) (w 0x118c08f85469a93 0x353601b84949a97 0xdd26a7c4630a8e 0x225a6a8c351025e)) (q (w 0x35563208d538692 0x195432b852f0d39 0x35662db89549aaf 0x356e1f0840b1292) (w 0x26526aec34d0ff1 0x23241a88375024a 0xf846ad8bbb0806 0x12f425984b91a56))) (q (q (w 0x190c6ab4d5b928a 0x24b221cc4391ab6 0x195c63c4d559aaa 0x10e621c88b098f3) (w 0x356e3c7878508e1 0xe0a656c4831959 0x9741b94d5f8292 0x31a44644d6186a2)) (q (w 0x10cc6a983e11ac2 0x22c421c8937086e 0x359608b817a9ac7 0x3dc0c04d678276) (w 0x35844644d6982fe 0x1dcc1a488971ace 0x10dc21983e11ac6 0x358e4588439126e)))) (q (q (q (w 0x359e09d81450ee5 0x10dc6b1811f1921 0x18fc6a944338866 0x324603d8d5c886f) (w 0x100c464825d051e 0x12f42198cd1063a 0x10e449b84b30972 0x24dc21b8349112e)) (q (w 0x97414744338872 0x10ce2198940886f 0x35a40bf81470ee5 0x354e23382288873) (w 0x33126aec1170ee5 0x47c21c4cc584ba 0x40c59f44398302 0x35ae64888969ac7))) (q (q (w 0xe026b6c25d1435 0x3342625c37f1896 0x50440e4c919922 0xa4412a837d1ad6) (w 0x18f4219831d0516 0x22c444b892d047e 0x33ae08f8cea8867 0x30044644d6b8122)) (q (w 0xc74458823f0866 0x10ce44b892d0c7a 0x97446483891921 0xc7411f828b0522) (w 0x18f425e84b90966 0x22c44968433112e 0x300608f81808867 0x2de2219c3490865)))))) (q (q (q (q (q (w 0x195c2b88bbb0c86 0x324625e84b90966 0x18b26b7c25506fd 0x1c0c6844d718cae) (w 0x35ce35b86ca9a13 0x35d62198643126d 0x291e1c28467148d 0x35de1bb86b31485)) (q (w 0x9bc2338a6b1191 0x244c317862d04aa 0x18ba535c65716f2 0x10ce21989370cae) (w 0xa2c6bcc23f1259 0x225c18e843304aa 0x10ce4a08d550692 0x1ad26aac5390d69))) (q (q (w 0x35d4219400d801a 0x35d66b383808867 0x2f726bdc1310aad 0x2f7600d806900ca) (w 0x18c26bec11708b1 0x10cc4584d7f8c86 0x2a860338aa08867 0x35a2619c3891865)) (q (w 0x4442318459041a 0x360643a856d1242 0x360e09e811702f9 0xa546c084791225) (w 0x18bc648881d052e 0x195c321862d18f2 0x118c6be81789b0b 0x360424e822306f6)))) (q (q (q (w 0x15b404b85331242 0xd3c13c84791226 0x18bc63c862d1b0a 0x21d432b82c70c86) (w 0x324440e8433059a 0x169c2fe437b9282 0x35f62d3883e9923 0x295e32b85af14ad)) (q (w 0x78c0f282030335 0x36160fc8bfe9b03 0xa2c6c3c23f1161 0x9544a0892d0c82) (w 0x225c18e86570c5e 0x169c3004d898c86 0x2b6e32b8ada9b17 0xdca6c6c6430c5d))) (q (q (w 0x28244584d8f9482 0x4bc57b8a429b23 0x364e1df894495ef 0x237c18e8d958852) (w 0x1ba44a44d978866 0x366632b83e107d2 0x237c6cc8d971161 0x191c56d4d998866)) (q (w 0x36666c48d991192 0x18b26bfc6571afd 0x362432b8d7f0532 0x357608f8d5c9aff) (w 0x207465c812502fa 0xa5c48985af14d6 0x11e423e8255052a 0x2b6c464837b1b32))))) (q (q (q (q (w 0x18bc6c48d7f0c86 0x25da1bdc6570c86 0xd2c3fc4a6b8282 0x35fe1c58cd895b7) (w 0x237c56dc1f515b5 0x34f26c4c4310866 0x16043d185c10bd6 0x15642ab86b508d2)) (q (w 0xddc13186fb0a72 0xafc3a8860711f2 0x1e8e325874d0f62 0x1e8c09983711979) (w 0xd8c1f18243048a 0x192c214843106c2 0xd4460a831d11f2 0x10cc46f837b126e))) (q (q (w 0x10cc6c988de8f47 0x25242f086e88f63 0x35fc4648d9987d2 0xf8432b81f9103a) (w 0x195c2e686e89b37 0x367e0aa83849b3b 0x25246618da19192 0xf846cd89211b3a)) (q (w 0xc743d884290862 0x36226cdc43311be 0x23246bf881d1b26 0x10cc46f831d07d2) (w 0x1bac3714d8987c2 0x195c1f08d891292 0x10cc46f831d1b2a 0x23246bf881c9b3b)))) (q (q (q (w 0x1ec421887a303f2 0x24846cb83e11b12 0x24b46cd89131b3a 0x1e8e21988df063a) (w 0x10ba3d8c55306f1 0xf846cc4adb95b6 0xb843094d7f8cae 0x1e8c4584d8985ba)) (q (w 0x10cc6bf88de8f47 0x15c404d881c9b2f 0x94c02181809b33 0x34543b94d9b853a) (w 0x4fc09c84851b3b 0x23244f980ff02f2 0x79c6cd82a90716 0x366440e8d930862))) (q (q (w 0x12e416389130ae2 0x22c43d1837b063a 0xdf26ccc43311be 0x365c46481490716) (w 0x237c18e842907c2 0x18ec4964d9b8866 0x36962e78afc9b47 0x207446485731242)) (q (w 0x364c2148d9b1b2e 0x237c45887a3063a 0x1e8e4a08d990866 0x6f26cbc15506f9) (w 0x10ba6ccc1bf007a 0x18f46b64d9b83ea 0x369e04b849a9adb 0x36a61a9835515c5)))))))) (q (q (q (q (q (q (q (w 0x2d0e12e8b4313f9 0x13bc23787030f11 0x13401683590aa6 0x2d0c14583790db6) (w 0xfa45e3843713fa 0x36ae31f86b704ba 0x2fe454a8bfb08ad 0x173c69d4bf98926)) (q (w 0x11ec23187729b5b 0x11ec6d687730e0a 0x36ac464887517f2 0xb1c1a78535128a) (w 0x225c4a08921059a 0x237c1bd89370f46 0x1c1647c831d0866 0x116c4968c8f1161))) (q (q (w 0x24dc6d6c63f1b57 0x12e4242849306f6 0x36ac0884daf86f6 0x14d43828daf0106) (w 0xb34163834f1242 0x24dc3d188970c7e 0x1c16219894106f6 0x34cc114853915c5)) (q (w 0x23226d5c8f90c96 0x1b4092815113ce 0x1d426d7c083017e 0x2b8c37d89cd0cd6) (w 0x36bc236877301da 0x8ec1208dab08ce 0x118c49686070c2a 0xb1c1a788f90c96)))) (q (q (q (w 0x15b42db8b73059a 0xdec49b88970c7e 0x237c38289410f46 0x124a6d5c45b0866) (w 0xb34163834f0a66 0x244c6d584330f46 0x25641f08d809b57 0x1a4699801b017e)) (q (w 0x16dc6d58467090a 0x12e416889130bca 0xb34163834f097a 0x25041bd87a30da6) (w 0x360638285e70866 0x79c6d5c05b085d 0x55421988df063a 0xc740f98daa9b5f))) (q (q (w 0x1dca6d5c43311be 0x45408d8bf908f6 0x10bc0fc881d13f2 0x36ac41f838507c2) (w 0x2d0c46481551b5e 0x225c31f831d10ea 0x237c4a0837b126e 0x1e8c1a785330e0a)) (q (w 0x36041668433058e 0xf841f48da090eb 0x369c40e81f9085e 0x14cc6c0887508ce) (w 0xb34163834f063a 0x1c1421988df0f46 0x14d4375869c8e0b 0x364234ec6550cae))))) (q (q (q (q (w 0x21d621988df1afe 0x4cc03ecd2300f9 0x2fe6217837903f2 0x2a7623681331539) (w 0x1d440fc82dd0861 0xf9c54e86fb00fa 0x15b46048bf907c6 0x23e432588751226)) (q (w 0xdec49b80c9063a 0x21d6016843311be 0x22c25fcc1410709 0x7e42188d23877e) (w 0x232420b8bf9103a 0xc74145828f10ea 0x24dc44b863f128a 0x252434e892106f6))) (q (q (w 0xb1c3d1834f0e0a 0x360621988df059a 0x2cec60d86071259 0x17d42f884c50b1e) (w 0x23e4325857303f2 0x10cc46f837b126e 0x36445fc881c9b23 0x232420b86e90b5e)) (q (w 0x18fc4a28d8104ba 0x225c1bd89370cae 0x252434e89210192 0x10cc3d1834f0e0a) (w 0x1a764a082cd058e 0xa2a382c1f9085d 0x232412e843710ea 0xd3c4a086e3082e)))) (q (q (q (w 0xb3432b82c70502 0xdec49b8433063a 0x1a723d1c69d0c72 0x1e8c44b88758c92) (w 0x1d423d1c69d0d32 0x36061238bf98e7a 0x1b9a6c8c6990d39 0x369e1f08da18baa)) (q (w 0x35f44d54dab8cae 0xc7421781e703d6 0x35f621988df1b56 0x1a6c6be89db1039) (w 0x24846c8869d0d37 0x365c46447a38f46 0x2d0a4edc3e107d2 0x24dc34e863908ce))) (q (q (w 0x237c3d1894906f6 0x21d42b18433112e 0x35f42d78d8e9afb 0x24dc43a889704ba) (w 0x1e8c4a483e906f6 0xde26bec43311be 0x2b6c44b4d9184ba 0x4940a1881d1b22)) (q (w 0xdec49b831d1afa 0x237c3d1894907d2 0x25544a24adb8866 0x5542b285af1afb) (w 0x1e8c4a48adb1192 0x36441f08d9e9b23 0x38a56dcadb1192 0xa841ca4d918152)))))) (q (q (q (q (q (w 0x36561f08d948543 0x22c418e82a106fe 0xa8634e843311be 0x237c458831d1b29) (w 0xa840a083850866 0x2d0c3d88d8e8543 0x21d444b825d07d2 0x1a7431c82a11192)) (q (w 0x10cc46f837b126e 0x2b6c48987a31292 0x20fc64689448543 0x88c302858d0b4e) (w 0x15b42b88921103a 0x1e8e6bc83608d3b 0x5fc550814904fd 0x21d66c984308f63))) (q (q (w 0xd2c3fc88b103ea 0x2b6e21988df063a 0x2d0e13e8bc304f5 0xb342b8891315b6) (w 0x244a56dc2a106f6 0x2fec34c869d1782 0x237c163834f0a66 0x9f4035827b0866)) (q (w 0x9ee150837b059a 0x1ec40f388751161 0x10cc46f831d059a 0x121234ec37b0542) (w 0x15b44908a8500d6 0xa5c1bd84b91226 0xa5434e82a104f6 0x2b6c40e827b052e)))) (q (q (q (w 0xa5c13e427b8542 0x1ac657429780be 0x354c54a8d9c8d3b 0xa64496869d04fe) (w 0xa5c12a89371686 0x1ec6166837b0542 0x2484375869b1aad 0x25243d889130ada)) (q (w 0x36b424a427b84f6 0xb1c1a78533052e 0xa84166827d00d6 0xdec49b88970866) (w 0x8a42338a84869f 0xa84166829704aa 0xd3c496837b126e 0x1ec63ab87ce8d37))) (q (q (w 0xe646c483070ce6 0x1fe40fd8431085e 0x13bc303831d0c96 0x1a6c4908229139a) (w 0x24b46d1843311be 0xa8412a837b126e 0x10b234dc34f0696 0x1b5c54d8b330766)) (q (w 0x17d416f8577099a 0x143430a86110bee 0x7ec24c849b08b6 0xb3414b831d11f2) (w 0x119c334860704f6 0x27341a587f90452 0xa646d1843311be 0x1a6c49682a104aa))))) (q (q (q (q (w 0x9ee1a7837b126e 0x119c13d8a851241 0x9541a7892d0452 0x24dc16682a1052e) (w 0xc74218427b86f6 0x9ee13d89408533 0x1b7a150c6b70d99 0x2a6a1a7c5b707d2)) (q (w 0x8fc1b0437b8b1e 0xb1c5488442885b 0x17ba219c27b05a2 0x4740bd469b8b6e) (w 0x2a161f08cd890eb 0x1a7a548c45b1561 0x195432b86ed0c86 0x195c5224adb84f6))) (q (q (w 0x195c324869e948b 0x2cce376827b0caa 0x1fe403d8d870519 0x1a8c31c8533125a) (w 0x195432b827b0d3e 0x2324599889704ba 0x2b6c49b86ed148a 0x42c0818c18948b)) (q (w 0x16dc2b1891295b7 0x5b42fa81250b5e 0x225c3fc807b03ee 0x1a7c324848d0a66) (w 0x195432b86a30a1a 0x12364a0857304f6 0x237c52289491242 0x2fee57287509667)))) (q (q (q (w 0x195c351852f1665 0x2cce40e827b0caa 0x14cc4898cef0ff1 0x14344a0857308f2) (w 0x195c13d86a11ae2 0x323652289490caa 0x2f8c3c7858f0bdd 0x5a2657c8f90c96)) (q (w 0x1e4c0798cd9824e 0x2f8c49686070d6a 0x17d42c785950b6e 0x14cc3fc81f70bee) (w 0x143435b88f90c96 0x195432b827b0d42 0x22c41a889410ae6 0x323449b8a451292))) (q (q (w 0x16dc57e8912991b 0x1fe40fb85f50b5e 0x14344a085730a66 0x195432b827b0d42) (w 0x29144a48c8d1192 0x237c4a286f11242 0x33be38187a0991b 0xd826a9c1031a59)) (q (w 0x19a436c4d5786a6 0x42c22e4d718b72 0x2cbc59b4d8786ca 0x1e452c8b9303ee) (w 0x361c1a983550df6 0x252447c864b0ef2 0x25042b988df148a 0x163c4f24d87847e))))))) (q (q (q (q (q (q (w 0x32bc5f1878f0a2a 0x196c32e8d870f36 0x8fc429844f10f6 0x15cc6b888f90c96) (w 0x29144a489410d6e 0x225c49b88b111be 0x18e43248643125a 0x1bc44908945191a)) (q (w 0x279640e88df1666 0x2bcc335879f1a39 0x192c1f48ac9085e 0xf7a522cb8311f2) (w 0x1bfc3de4b338b4e 0x8ec1928290991b 0x22c41f08c56995f 0x17d42d786570dd2))) (q (q (w 0x361e4a0857303f2 0x143429789210de6 0x195432b86490d42 0x214a6cac41d04f6) (w 0x7e40b6822d15d6 0x24b44a088b10ae6 0x163c69186ce9b2f 0x365c03d8b3b0d72)) (q (w 0x24b430384c316b2 0x23e4325863f1b0e 0x348e4a0857303f2 0x9e42868a570be9) (w 0x190c63c862f0d42 0x15cc3798d23126e 0xb3432b85e703f2 0x250420e827b0caa)))) (q (q (q (w 0xa3a13ccd95112e 0x192c3808ae3176a 0x8b40778b5f11f2 0x25040b6816f195e) (w 0x276c2154b5f8c0e 0x2d0c4588395077e 0x299a4edc41d059a 0x1dcc05c8caf8296)) (q (w 0x121425982c7190e 0x84407580e9017e 0x29143fc88c913b6 0x1bc03c807500f6) (w 0x9ec25c8b8316be 0x291640e8937112e 0x79c0f58b33107d 0x57c311828e96bf))) (q (q (w 0x1ea42bc85570aaa 0x19a44b586cd0cb6 0x255436c84230842 0x192c2d385fd0b5e) (w 0x20fc0f386b711f2 0x24845af891303d6 0x97c23682288843 0x225c2108a44990f)) (q (w 0x108640e89371242 0x15c44898b5f13b5 0x18e4321892d0842 0x14bc37586a11292) (w 0x195c6ca82791242 0x279440e827b0caa 0x12344a442799282 0x143429789211b0e))))) (q (q (q (q (w 0x9ec32a86570d46 0x9e640e89e504f2 0x2512210c52f0d45 0x1be43ad427984f2) (w 0x20761f28b9c891b 0x17f24edc3030ead 0x96c37d49e58a62 0x4b4381425b8ea2)) (q (w 0xedc3664a458252 0x105c3714b5f8d76 0x315a5cec9490cae 0x165c37b4d2383f2) (w 0x36561c384489b0f 0x295e2db8a571291 0x4bc028804f1aed 0x365e3a687429aef))) (q (q (w 0x99a6cec3e10855 0xf943aa4d979b2e 0x100c6ca4d9f87d6 0x36b603181e29b2b) (w 0x36be3fc81ef0855 0x9e26d8c0b70385 0x2e8c1474db3822e 0x1fe26dac42907c2)) (q (w 0x1bc6da832b159a 0xefc3b98db302f2 0x9e4458820d0282 0x8e44744db5912e) (w 0x36de47c864b06d2 0x5e441f80811b61 0xfac6db80ff0342 0x12cc16384310852)))) (q (q (q (w 0x12ce025858d04f2 0x1fe407f808102f1 0xc94597832b11d2 0x192c6da804b0966) (w 0xefc4b586b711f2 0x225c458820d0282 0x31f26d8c2790716 0x25ac2c68db1023e)) (q (w 0x22c41068141077e 0x2cbc6db4c7d84f2 0x36d407f804b0966 0x1adc44b8aaf02f6) (w 0x50463e820d12d6 0xf6445883bf04f2 0x237c4a282c705a2 0x36cc3b944b39242))) (q (q (w 0x2abc0bd80851b63 0x83463e84b302fe 0xf6446f82790282 0x248416382d1128a) (w 0x15dc0d087a88967 0x27cc36d842b09e6 0x12cc46483e9178e 0xefc366896b099a)) (q (w 0x192c46f89450d6e 0x36c2259c8b111f2 0xdf4557817b1542 0x1bc42194c7d84f2) (w 0x10ce13c83890806 0x60409c808f0ee5 0x225c1c68c81188e 0x27cc1b080ff1af2)))))) (q (q (q (q (q (w 0x22c41a88279044a 0x3372219c4331192 0x10426d87730102 0x151c0de81c3031a) (w 0x9e416385a7023a 0xeb41e5883f0103 0x251413c82250866 0x50c13c44339162)) (q (w 0x248421984b299bb 0x12ce37586a28867 0x36ba6bcc20d04f1 0x1bac35185351b56) (w 0xefc6bc8081107e 0xb1c46f894507b2 0x9ec32a82d10cae 0x22c421989491242))) (q (q (w 0x195432b84208103 0x248404086ef04f6 0x33c2040c4331292 0x248413d86550cae) (w 0x1fe2040c0810c72 0x1434299898903f6 0x1a8c163c0811282 0x10ce16386a08843)) (q (w 0x195432b86f30841 0x25242db85e704f6 0x189a210c41d0102 0x192421946a38d52) (w 0x10ce13d86550cae 0x100c354c1410701 0x33c613c89218712 0x18c26bcc3510f45)))) (q (q (q (w 0x14cc063806317ba 0xb3432b86430d42 0x195425e84b905a2 0x24b2168c27904f6) (w 0x4944f64bdd90de 0xb4427781e31b57 0x17945ee89370ce2 0x152425e84b90bce)) (q (w 0x25040408d050b6e 0x25141e487570f9e 0x237c1f082790416 0x192c4588d790842) (w 0xb464a483ed07de 0x95450c8aad126d 0xb4450489591ac2 0x16dc32b8cf11192))) (q (q (w 0x22c404089490ada 0x225c21088df1282 0x352c6b38c7c85a3 0xeb44a2896b0b1a) (w 0x9e41c4827b0882 0x2ab613c820b0806 0x14cc1f081251b59 0x9543508a0906ee)) (q (w 0x195c04d89ef0c92 0xe3413d86550972 0x2f761a882790416 0x31f63a8871f021d) (w 0x17945568bdd1191 0x152425e84b90bce 0xb4445880811292 0x4d2168c42111be))))) (q (q (q (w 0xda41aa8965006a 0x321c11f885306c2 0x1a843218937125a 0x23e432a8657058e) (w 0x15b413c815904f6 0x25040408a5706d6 0x22c444b8945077e 0x20452b843311be)) (q (w 0x1b4c5ce86ed11be 0x195c5bb42c785a2 0x2fba210c27b0caa 0x35e446444b98b2a) (w 0x12aa25ec8b1058e 0x4cc37d4a578b62 0x2dde1f18750955b 0x225c46f8d930979))) (q (w 0xeb43d144bd9162 0x9e413d820b1622 0x2324458889706a2 0x12f625e82d1058e) (w 0x9ec4d944338866 0x237c1c686ed04f2 0x12f416882790866 0x867))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1182075622925584638699248678375628351238979588),(2,1491011),(4,548888),(6,14647264289761727758386),(8,1805979735667294212),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,702641815212294172),(45,100616455241791),(49,113260906021007),(62,19948161548430509430849540),(64,1925216),(69,7674552683927042113669),(80,14698602646),(108,828746454143139973),(114,62870636581021727692275848),(124,1013431975909367965),(136,127558449922184),(154,19949268380100378662846468),(155,84023517582450822507331602),(193,216060880781411),(201,986374640124461203),(217,140202833838287),(224,8228238752157111845004),(228,454892702778335252),(229,7674638251220450508936),(233,14430101654),(276,544992186539229222),(277,544996034964398118),(278,544992186538844167),(279,140200686092433),(280,66526292500535),(291,10773132750418941878276),(292,10773348923201055662084),(294,11544101029),(295,94569275629700),(296,11275640964),(297,11544076420),(301,17613609726801645310645872814238875652),(306,10846928735012546469894),(307,10847144907794660253702),(308,10847144912193109417990),(316,1925272),(317,1925297),(318,1035923583082487942),(319,1035927981531652230),(331,1035925232752582793),(332,97311141625888),(336,69827377856572),(344,15053034108739421585474),(346,14764515349),(349,104465954168855),(351,1806001728584532012),(355,15772082263),(357,12685009052),(360,17047576663),(384,30239925592079),(391,68009752131199995640807559),(392,8486470648993630453913),(394,11275640973),(395,571992890495352854),(416,8633945523490613641361),(423,4685968444013389815863),(435,9445602264933595422873),(438,14429659271),(439,130857454854351),(445,21104030009139818081447655068085469228),(469,104466222637213),(487,117268165960611931365933084),(489,307041168527758110209454997532),(493,12886450332),(494,869295895434543254),(495,1013430876867526816),(505,1432213955031851062),(507,106115690905654),(510,1053948428495978658),(511,9408893441963420123298),(522,9408893424920318804130),(528,15772475537),(534,454896551270432809),(537,15771353175),(538,571992890495377430),(539,3837386668332997222408),(540,8670938089729182343304),(543,1044953324808372359),(550,80273342496835),(551,544994935452770340),(555,887298196832829572),(556,896305396087570564),(558,178125984538628),(560,1044949476517675141),(565,3837386691974577709063),(567,1468220762757849094),(568,1468229558850871302),(578,1035945575865442438),(581,1153061707910340784),(582,1373634171439726596),(592,292763116192899092),(597,15053020595190753755202),(599,923326993851793540),(601,9408911464060658778288),(602,932334193106534532),(604,4612122915974922108945),(605,986377388634980484),(606,15771959383),(607,119860593524899),(609,563007134804615245),(610,436900846807654432),(618,1153052362061488304),(619,77379886544987041975279776),(620,9445804950007913750725),(621,108313439240333),(634,314470018906910242585411444806),(635,1153051262550024368),(641,8818588628804915822788),(670,1751951388109856789),(692,14899929223),(737,9445881489759491399833),(772,140203303641295),(773,4501496501875354517541),(789,140203303690447),(794,1071984270166843558),(815,1639370194458083372),(816,37480722140567033904218156),(818,15906472108),(823,1648386740300070990),(824,1648378493358686254),(825,1648386740299874350),(835,1144045712428351662),(836,436884901540003869),(840,14647174191377277050886),(845,4685909894469522219088),(846,14429773959),(849,554003234286264358),(852,104465954168985),(864,8191295734861366821014),(867,544991084745760809),(890,1751936540138848260),(891,3579091739248066535449),(892,1769950938648330244),(893,1787965337157812228),(894,9445602263833815408807),(895,1751958533056086060),(896,1823994134176776196),(897,1842008532686258180),(898,436884902143983641),(901,3252489),(902,3318025),(903,3350793),(904,140754603008222),(906,3285261),(907,3350797),(908,3318031),(909,3350799),(911,3252501),(912,77380661164109754487087264),(913,3318037),(914,3350805),(915,7010469897823791005838),(917,3219739),(919,3318043),(920,3350811),(922,3318049),(923,3350817),(925,3219749),(926,3252517),(928,3186983),(930,3252519),(931,3285287),(933,3350823),(934,1769972931565568044),(935,14352044320389790793794),(936,1783483730447679532),(937,14499618272979467206722),(938,1819512527466643500),(939,1842030525603495980),(942,3285297),(944,3350833),(947,4685909894469522219040),(952,3350847),(953,129202415255684),(954,127005942423687),(955,292768063391211537),(956,3252549),(957,495452590638030889),(958,3318085),(960,463926291520102436),(962,3252551),(963,3318087),(965,14794766178158820032578),(966,14942340130748496445506),(967,14610298737421724516418),(968,1824007332880343058),(969,1787978535861379090),(970,1801489334743490578),(974,3318097),(975,563007134804353069),(976,1837518131762454546),(978,15053110685878018891834),(979,3219821),(980,262472305979671133941301526556),(982,3318109),(984,1652879341253935148),(986,3318111),(987,8265136754348713410696),(988,80273342496875),(989,756685010740740136),(991,80273342496868),(997,864771401797632064),(1000,80273342496892),(1001,1143994578694602878),(1002,963850593599782998),(1003,819735405523927094),(1004,1035908187637710950),(1005,684627416702812184),(1008,1148544912331382946),(1009,657604719426961424),(1014,140200014823574),(1015,3984965149811403989012),(1025,126451958226985),(1031,75324599894032),(1032,1008886589873487968),(1038,69826370871355),(1042,657600871001948200),(1049,106115154387079),(1059,118210788761747),(1061,454893802491289620),(1063,14942159953224739758086),(1065,4464575992129231691817),(1067,38387859321730061237231641),(1068,80273342496820),(1070,3984965149812410720297),(1071,3800484172986658922532),(1073,178128199131145),(1075,2150192940648704088677855290245156),(1077,3911173669917072728105),(1079,463926290647785513),(1080,32039854985043497856811012),(1082,828750302903738518),(1083,454892702778163205),(1085,3837386660635610390535),(1087,463901001544704022),(1093,3837377668281373466665),(1106,127008693756039),(1117,828750302635278471),(1118,85766269542453),(1129,2150098844208105591415719610859524),(1140,2150098844208105591415721020260358),(1142,119860593524856),(1144,7268841412844082880644),(1146,824242854582845560),(1149,1044962120432017577),(1150,9408893443614701092999),(1152,80273342496888),(1154,2990417),(1156,77077654905422054251839638),(1168,12953510041),(1172,1153045214430232721),(1192,8265105215405815439414),(1193,3800466176732373336143),(1194,69827377741886),(1195,6383316631413488566420),(1196,69825297276990),(1197,17114521807),(1198,3837386676579804168214),(1199,4612122919274195558432),(1200,1416241616446957777358985134688689933623803908),(1201,123710025072692),(1202,423386749323337750),(1203,34088551882774),(1204,14899929241),(1205,69827377725500),(1206,84122774044758),(1207,123709488226454),(1208,270246217769000985),(1209,373834506756661273),(1210,88519008321600),(1211,1013411081497002120),(1212,869295893421146248),(1213,495453140528439366),(1214,55616233081574214498517032),(1215,88518739886144),(1216,12950091770787864870978),(1217,833250051756654632),(1218,140752589668572),(1219,9408852909568585900192),(1220,4464548966684452061216),(1221,572010484896292931),(1222,9408663724294946341006),(1223,140200082071702),(1224,833201119059836952),(1225,58035228310822711600554007),(1226,15503909014),(1227,833231906056503320),(1228,15101255830),(1229,4685968442364189663254),(1230,968383332164452484),(1231,17114521735),(1232,572024229194113079),(1233,1008872844031746144),(1234,864779649409351708),(1235,6789090952340602093596),(1236,14765629588),(1237,140752589652128),(1238,30240126828564),(1239,833250047998459944),(1240,262470492037476332793191841836),(1241,9445881489759491457177),(1242,725165861937610804),(1243,292763116058705949),(1244,756688860038086696),(1245,17114521753),(1246,707149264204234888),(1247,84122639171612),(1248,833250047327371304),(1249,127557107761288),(1250,14429634695),(1251,13758603411),(1252,8781695141206178586793),(1253,7010591510958125162646),(1254,495453140528439334),(1255,725163659089150004),(1256,725165861937872960),(1257,1044936279962443912),(1258,8301741982433502462088),(1259,69825498669118),(1260,7010483406423381401742),(1261,15089936610131060293671),(1262,1040432680804884615),(1263,1144045712428294318),(1264,1040432681274646678),(1265,999920078253432979),(1266,1013431976714305681),(1267,38386973837479376276873238),(1268,101166009729078),(1269,9371635123209427206198),(1270,4464548966684451979286),(1271,869295894495019144),(1272,563017030140600349),(1273,32989040254996),(1274,454896551270359060),(1275,13758603412),(1276,720660063086346385),(1277,828750302635278481),(1278,571992890495352870),(1279,828750302903738501),(1280,9371954918370892693659),(1281,628941247698974383220416757902),(1282,15570935944),(1283,441397847553171511),(1284,34088551882790),(1285,562979093835186205),(1286,68725651243059),(1287,274854729019115366590001463342),(1288,396364600662237203),(1289,563017030140698653),(1290,32989040255012),(1291,554002134774620196),(1292,4685909892270431813702),(1293,3837377660034230853670),(1294,571992890495377446),(1295,633896029395834131954581897373),(1296,1153052362061512877),(1297,9445804951109036015820),(1298,562985691106377760),(1299,38386973837479376612417561),(1300,77379886400858658216099997),(1301,7932991712801985863688),(1302,9445804951109035753644),(1303,8191210155471317213334),(1304,103912238432348),(1305,3246811622151467221009),(1306,968361891083747464),(1307,563017029805252677),(1308,3837386668333064380454),(1309,4612172464368527114300),(1310,122060556427421),(1311,140202498285725),(1312,69825297104947),(1313,3247018815225137127449),(1314,15089828501747556081668),(1315,60151070112825808654106711),(1316,140203706245310),(1317,7895855029175781105673),(1318,3246874677494522519559),(1319,671084725137514518),(1320,314473646127153998484904353836),(1321,30240126844950),(1322,3247018808627060588566),(1323,1010191112170186332089059213378),(1324,3246865665346995552261),(1325,8117414157133615890579),(1326,62870636653085369849487502),(1327,563000534983155732),(1328,572025878662783005),(1329,9371909852130196578344),(1330,86321730322579),(1331,10537320595),(1332,8523260544995784310824),(1333,1013411083510292616),(1334,67623992074260),(1335,8117553784115428565140),(1336,828748653367836820),(1337,999887088206897294),(1338,105565801250971),(1339,828755250907390100),(1340,680091928083710022),(1341,292766963879641105),(1342,553994437119369286),(1343,140200082071705),(1344,140752589652161),(1345,562985690770677785),(1346,828762947891437631),(1347,33249297426088779860983830),(1348,9408839390520346411162),(1349,7674638264415596716168),(1350,123708347285640),(1351,123709488226502),(1352,9932873797),(1353,127008694296791),(1354,118210789040275),(1355,8633945525139679756445),(1356,17282012711237326575327518455906025508),(1357,314470321470415540720478142508),(1358,31435871735624142365704199),(1359,1153045214430601376),(1360,828754151395762311),(1361,77379886400860857776226464),(1362,1153045214564835488),(1363,1153045214095081632),(1364,968375087236669593),(1365,69520245219352135804977305),(1366,119989097627488584571437060),(1367,828750302635278469),(1368,13154549853),(1369,8781474434586324025489),(1370,633896029395852146904256495776),(1371,1040435979876753583),(1372,896273507364388902),(1373,1148524020201087142),(1374,8117414171977224265876),(1375,936845490254913671),(1376,140202833797270),(1377,33539064520742),(1378,1071978770998018193),(1379,127008694124680),(1380,69827377872958),(1381,127008693616775),(1382,84122707067025),(1383,77380661348778229326250146),(1384,38386973837479377350811680),(1385,70124449775646732236947588),(1386,85770296107069),(1387,3247018800378709966856),(1388,824242854582845492),(1389,144296838723706290810587421937615168020501),(1390,140203236188329),(1391,77380661164109754017374368),(1392,4612172464368527310884),(1393,2150190453584585897409895756611588),(1394,14647012062339038109700),(1395,3246771088105553330181),(1396,119860593524836),(1397,26599172247387013847777286),(1398,118207835963539),(1399,130857387614374),(1400,34088551628819),(1401,34088551653395),(1402,4685909893919765954589),(1403,3247018808627530489881),(1404,19949194611137382822494212),(1405,864779643436367888),(1406,14899929271),(1407,3837386691973973729321),(1408,463926291654434857),(1409,122609976574072),(1410,3468384250458863247379),(1411,981897982156210240),(1412,69822679752751),(1413,247725470047715335),(1414,1144034165945630846),(1415,7674638256169058181253),(1416,1148524020469465248),(1417,7637744768020833730696),(1418,15101075613),(1419,76774722469722402436710526),(1420,876604),(1421,3813528808743168235908076846284936),(1422,38085074315869460290191404),(1423,8389484636),(1424,1761415),(1425,549493036112371767),(1426,118211393142934),(1427,68725651243067),(1428,68725651234845),(1429,7674638254519052542072),(1430,118207634505848),(1431,69827176046639),(1432,9445881489759759892637),(1433,1013428127618302109),(1434,8523224517305122979973),(1435,32038895664264827462058000),(1436,3984965149810598518789),(1437,32039854998555396720312336),(1438,15503966423),(1439,342311506240749574),(1440,58830852235300),(1441,1035946123473518759),(1442,30239858483222),(1443,247725470584791078),(1444,70124486763719268796407943),(1445,549493036112338997),(1446,68725651284027),(1447,9371914347487110922366),(1448,1148524020469465245),(1449,468430992672219143),(1450,468430992873758767),(1451,486445941273698340),(1452,31435871780665638412476448),(1453,224305472905220),(1454,3837377684772437008389),(1455,68726724976693),(1456,15503909030),(1457,9445881511203122577584),(1458,486445941273698372),(1459,436884902009765913),(1460,184724061036560),(1461,77380661164111953577566384),(1462,468429892825489444),(1463,8523702366),(1464,222656205463556),(1465,69825297129531),(1466,141295700901952),(1467,119687567144360528807575596),(1468,130857454854359),(1469,468430992873545735),(1470,1044943978355630216),(1471,4686022487208985485344),(1472,9371702663459204046949),(1473,572025876515348512),(1474,37782953708079925550268453),(1475,122060220457095),(1476,108312969494662),(1477,3837107435808439205893),(1478,311992929976338370547801489474),(1479,140203236507838),(1480,17114521750),(1481,3837377657284981891077),(1482,1148545463832068262),(1483,7121204408760111628421),(1484,127008022667411),(1485,572024229395554366),(1487,932341890627543180),(1488,968356942811529316),(1489,104465886789671),(1490,70730204196258027511496836),(1491,140754602934465),(1492,17114579137),(1493,269902968788186869195566759980),(1494,1837529677708247086),(1495,292768064196575261),(1496,140203303690406),(1497,17114652838),(1498,14905446628855839596585),(1499,571992890025566240),(1500,127558852468911),(1501,981902380337037398),(1502,14757962747159199006766),(1503,17114652887),(1504,118210789040263),(1505,14429905031),(1506,140202162053240),(1507,572025878461554743),(1508,21103644601263457654040081686669410348),(1509,968386083359326328),(1510,9408911462958999412898),(1511,468430992873914404),(1512,1153027620231151761),(1513,463926292258414633),(1514,76771438557433324471173196),(1515,1044962121573073032),(1516,127008023117960),(1517,14631444600),(1519,140754602934447),(1520,122408425186410819356295234),(1521,119688342092277903713206338),(1522,127558852665510),(1523,995348850271780896),(1524,572025878662881309),(1525,131400163115070),(1526,1044962121103302792),(1528,4612122919274195189789),(1529,1053948428160475298),(1530,562985691710226461),(1531,1761487),(1532,1319612968828518444),(1533,2150098843603716468584700197396484),(1534,127557309087877),(1535,571992890495336480),(1536,828750302635163781),(1537,936857587298787463),(1538,69827377872990),(1539,52292129844532700460974216),(1540,47832447107091),(1541,66498484090639526938181777),(1542,140754602672303),(1543,936844940499099788),(1544,31435871794158843363450912),(1545,1468220762757849127),(1546,463906499438460975),(1547,463901001544548359),(1548,144296838723706290810476723457673614475268),(1549,468430992672694351),(1550,9408902454111483855017),(1551,292766964148019217),(1552,869295895434617001),(1553,140202431144134),(1554,17114652870),(1555,68725651431484),(1556,563017030878896181),(1557,140752589545632),(1558,1035950524204638342),(1559,756688860172288040),(1560,1153061707440586897),(1561,7932969247039242313876),(1562,9408893446911222489250),(1563,15101255833),(1564,64985961599428849659052072),(1565,1067410293204492356),(1566,122060220588185),(1567,7010550965915685666961),(1568,118210789040281),(1569,828750302635163783),(1570,101165338599559),(1571,828750302635262087),(1572,824251100920053800),(1573,8486358059002946240680),(1574,4612122917624928198688),(1575,563000535318634528),(1576,140752589668512),(1577,1148536115432972441),(1578,3468384250457051414553),(1579,562985691710398496),(1580,562985691106394148),(1581,7563957791726800871560),(1582,123709958095008),(1583,3246865665347264126998),(1584,3579064696205866115094),(1585,3579064702802667421716),(1586,1153061707239112879),(1587,67074706038837),(1588,828762947488784519),(1589,562980193548083220),(1590,8523364110746998505560),(1591,562979093835128857),(1592,14765236357),(1593,292768064666312729),(1594,436884902144081949),(1595,77380624464302782478155950),(1596,129208187412615),(1597,1013431976714690720),(1598,2150079032935904534211003999731716),(1599,7084369467407848358036),(1600,869287647083937940),(1601,1153061707440578750),(1602,15101173908),(1603,4464575992130506661895),(1604,66524950208553),(1605,140202833739929),(1606,1643872141999194156),(1607,3837386693623106936873),(1608,1013431975908999325),(1609,828755250437603476),(1610,828759099802173604),(1611,14429634655),(1612,1044962121572974728),(1613,140754602811582),(1614,6789163011584847675537),(1615,562980193548083225),(1616,292768063391268881),(1617,720660063086346375),(1618,123708816695429),(1619,1648386740299874343),(1620,999917328669024391),(1621,752158319288533062),(1622,127008492937351),(1623,12282208403),(1624,1153045214564941981),(1625,4685936901221664596009),(1626,9445804950007913455761),(1627,4686035998007800373303),(1628,3468384250457051414550),(1629,1013430876397756576),(1630,144296838723723621971026709771024144056324),(1631,1153061706366836926),(1632,968374535467376775),(1633,571992890830938160),(1634,36573806496007914122453017),(1635,9408708773487305867414),(1636,1044949475913965721),(1637,2576128490155799620174094440783916),(1638,2398315442904628437009),(1639,727940178971584252433408524294),(1640,981897982155882520),(1641,3468384250457521315865),(1642,4464548966684787662880),(1643,170161456337575601869779096912309474443270),(1644,3246874672546250391571),(1645,62266801009150399167463567),(1646,15772344471),(1647,563017029805056045),(1648,17614096561584327188230061121174118446),(1649,563000534513369133),(1650,3247018815224130453511),(1651,1468229559052197894),(1652,828755250437603349),(1653,8301904129062719258757),(1654,3579091737048506376209),(1655,27204004155144888637243396),(1657,4464503896599156670484),(1658,8301827550826086908040),(1659,1008890439305035872),(1660,3246811622151467204625),(1661,7010555477762455486575),(1662,9445746397714998100125),(1663,1801492083522560018),(1664,262470492332655769768214151186),(1665,69826371084375),(1666,572025879535558743),(1667,110016861820443817507520556),(1668,30830486412040401280090116),(1669,77077655121621226054090924),(1670,3246757575107312492552),(1671,2576128491667288936085707345477676),(1672,707149264137011320),(1673,869287647553724564),(1674,127556637491333),(1675,252559716987521837668862312452),(1676,1035927977974374454),(1677,12876304794493026664514),(1678,262463237744553761983627837444),(1679,1652857348336697348),(1680,1071984268623061157),(1681,4612122903329531928601),(1682,19948751844240868136501252),(1683,2028404386586195586886435954900998),(1684,262460819745340580137078677510),(1685,1008926177124515936),(1686,262470492037476332790507159556),(1687,122105418783588137889505312),(1688,4612122919274195460125),(1689,4686017983609291030598),(1690,77378373754336014173970577),(1691,4058752127205888016406),(1692,572013781216305199),(1693,122060220588179),(1694,2535563674273558801107693089439788),(1695,8560118009301034123397),(1696,8744747577974843482260),(1697,1143983031003349012),(1698,119687567288493311217205314),(1699,1648378493358686257),(1700,77077802704576066511798434),(1701,14765203589),(1702,936857587298771077),(1703,120960239321221),(1704,391847256133115929),(1705,17614096554156082120614521895129235460),(1706,549493036447842323),(1707,32989308690468),(1708,572025878663061566),(1709,262474119257666047147430658054),(1710,129202885140614),(1711,968375087236694169),(1712,463904850171043881),(1713,2804215876716876439558),(1714,828750302635278483),(1716,828750302635253896),(1717,1013416031379726469),(1718,3800484172986658979881),(1719,104465954168871),(1720,572024229798355023),(1721,69827377856604),(1722,8670825499740041584772),(1723,3247018800378709876743),(1724,1058378901472321577),(1725,3468384250458863493139),(1726,129201139859518),(1727,1058464114294644791),(1728,262460819671553603842240454660),(1729,968375085223272584),(1730,4685909879623900332057),(1731,4612122919274195165209),(1732,468429893160902701),(1733,9445746397715199426717),(1734,15973802150),(1735,572008833883758630),(1736,62870046285209169761992837),(1737,129196978839605),(1738,9445602261084499419296),(1739,262474118076930293647676858374),(1740,8117414157133615939717),(1741,292768063860973585),(1742,105007723020320),(1743,14905541226988472623148),(1744,1153061708313141438),(1745,129200737296487),(1746,15101255863),(1747,1153061708313141311),(1748,2150190453584401461496005454520324),(1749,5571461699147819311174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2517491,get4 s2517491 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2517491 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9223d1c2631539 0x1d442ca873d1a7a 0x20447c864b1362 0x338c2f58430953b) (w 0xf9c4a28a9d05ae 0x2a76040835107c6 0x4cc098848d065d 0xdd417c82d703f6)) (q (w 0x2a74214842b1412 0x23e41b183610066 0x22c416388c906a2 0x16c42da84bd0502) (w 0x364c04088df0866 0x189a163c8b111be 0x1b9a246c2ff060e 0x16bc163840b0dda))) (q (q (w 0xb1e32b82d10866 0xe041c2838b1685 0x52416683e1132a 0xb46163891304f2) (w 0x1fe441f811d13f1 0x10ac19581e703e6 0x52404088970852 0x237c163891304f2)) (q (w 0x47c3b9443385a2 0x26c0be8d831786 0x9e40a484330716 0xd82219c2c71226) (w 0x12f62148a090506 0x4de09b80110e51 0x1fe40a1811d1599 0x10ac0f981fb107e)))) (q (q (q (w 0x237c21988c91afe 0xb1c489808104f2 0x1a7423c827c8867 0x5241c4837d0ace) (w 0xb1c4898279059a 0x35e445847298866 0x225c1f087291192 0x3fc640827891f3)) (q (w 0x95404782a293f3 0x51c09e83770ee6 0x27e413c827b024a 0xd444f98361046e) (w 0xb1c48982d11192 0x10cc13c88f9071a 0x2bbc49b42d19162 0x28246b0825511f3))) (q (q (w 0x27e616389130cae 0x1ca42028d7d1291 0xb4421989f91192 0x35d2394c8b1112e) (w 0x100c13c838d023e 0x252613c838d1926 0x25244648ce913e5 0x9e4394838d1162)) (q (w 0x259c46444338866 0x9e421981250292 0x22c416882c71226 0x95412e88f885a3) (w 0x364c45844338cae 0xf72394c2d111be 0x219a47cc2790712 0x24b4433c23f0c0e))))) (q (q (q (q (w 0x27e66ae82789293 0x23e446484331291 0xb344ca89371686 0x225c45887290c96) (w 0x244c66e82c71226 0x26c4bc42cd858e 0x21d2219c279071a 0x10cc166464b842e)) (q (w 0xf2c4a244338e52 0x23c21c8217107e 0x10cc0a3813d0ee6 0x1ca445882cd071a) (w 0xb1c489827905a2 0xb460fd8ca0859b 0x16bc16385651225 0xb1c4898143059a))) (q (q (w 0x18e463c42c784f2 0x190449642cd858e 0x151a219c2c71282 0xb342c6848713f2) (w 0x1fe40fd85f70c5a 0x195c35084210a1a 0x368c49b827b0caa 0x2042b682c70c72)) (q (w 0x29da040c9131282 0x9ec4ee89f90416 0xb1c4a08da3126e 0x225c04088df071a) (w 0x24dc5bc82790866 0x250416386391b46 0x4b40b540818cae 0x164147427980ea)))) (q (q (q (w 0x156213dc47100a2 0xb1e522870308da 0x3012166c57b0d69 0x16f42aa842189de) (w 0x10e667385548867 0x1b322bdc6eb1139 0xbe413446558cba 0xa4232bc28d0522)) (q (w 0x164146472980f6 0x1fe63b483f48ee7 0xde241fc6bb0d99 0x263c45b48758c46) (w 0x8fc1de8368912f 0xf4415f87649163 0xda2464c2d90ecb 0x195246fc3bb0486))) (q (q (w 0x14bc24946558786 0x18c2489c64311f3 0xecc41f492d97d6 0x25061c48cc6926f) (w 0xe02348c6910ea1 0x18ca4a2c389080a 0x8d4169494984ee 0xe041c183fb0802)) (q (w 0xac5c549dd8102 0xa4254ec37113f3 0x1ad2577c02b0066 0x2e525a1c6530ca2) (w 0xc843a84b798c86 0x2e5635e84aa9717 0x25825cec2db0521 0x2f7611f83510472)))))) (q (q (q (q (q (w 0x1b725f5c0bf00d9 0x5ea5f7c6bf0732 0xc9c5c54c798712 0xbe403e828c864f) (w 0x2437d8751064e 0x331e1db8d569717 0x245718b8b0515 0x2f618280bc9717)) (q (w 0x2ed2182c6ad0d95 0x1443b94cdd86a6 0x154026828c8ee7 0xda23b9c7730ab2) (w 0x3d2673c239078e 0x19d43714ce98262 0x34f620286e499e3 0x2bc26abc1450fa1))) (q (q (w 0x6842154af18262 0x20416941a5834a 0x135e04084d685a7 0x28a21fec08107f9) (w 0x2045164a298102 0x2a5e0408a96945b 0x2a8a511c0811445 0x20420a4aa38102)) (q (w 0x2ad60408ab4882b 0x2422567c081159d 0x20400c49098102 0xd0604083408033) (w 0x8a00fc081003d 0x20447e40238102 0x2f360408bcc91fb 0x2fca1ffc08107fd)))) (q (q (q (w 0x20461a4bf38102 0x287e0408a1e986b 0x342a5d2c0811749 0x2046a44d0b8102) (w 0x2407781348103 0x5ec09c87d0826b 0x1aec5914d49988e 0x82c10988149647)) (q (w 0x85c11288369abb 0x359e00c88589ac3 0x1d526bac15106f9 0x1bfc1e74d7987ce) (w 0x35f66658b8c879f 0x35fe00c80230fad 0x1f626c9c0230fa1 0x368e00c8023003e))) (q (q (w 0x2bec10782050fbd 0x36561a48d9495f7 0x20da6d6c35119c9 0x2a5a6d7c2050426) (w 0xd243738b510cfa 0x359a6d8c40b0dda 0x17026d9c023003e 0x1102251c49f0946)) (q (w 0x1eea2e0c3fd0692 0xb4a6dac0190046 0x2d4c66744198832 0x36e61df86d09b6f) (w 0x1ffa6ddc6ad06c1 0x19d45114dbd83f6 0x6400f8d929b7f 0xebc1dd87549b27))))) (q (q (q (q (w 0x370e1e288289b83 0x20da6e2cdbb0d9d 0x1f7a6e3c201041a 0x13da6e4c2010412) (w 0x80441444f78c92 0x373604887ba9b97 0x5b26e7c0c101c1 0x46c4084dd180e2)) (q (w 0xcfc1694dd3822a 0x19241538dd5866a 0x37660c782d29baf 0xb4a6edcb551361) (w 0x25ea6eec413081a 0x7c0124ddf8cce 0x1a926f0c0190046 0x23326f1c52f0c92))) (q (q (w 0x90c1b04d579aae 0xfdc1c04de58776 0x36d24c9c1251326 0x7c6bf4db5803e) (w 0xfee1fd82d29aff 0x2bc46f3c2ff04cd 0x9bc1bf4de99812 0x37b610988c09bd7)) (q (w 0xd2432485031bc5 0xfee20083fa9bdf 0x18026f8c2df06c1 0x1bc447146018a3a) (w 0x37d659784289be7 0x37de0a0820d02f5 0x37e60a8814b1201 0xc1c6fdc2e1079d)))) (q (q (q (w 0x272e1fd89ca9bfb 0x37fe09c813f1201 0x23b2700c12f02d1 0x176c4764e038ba6) (w 0x381e09c87d69c0b 0x1efa704c0850fa5 0x7bc3f94e0b8272 0x383e0c681e09c1b)) (q (w 0x2162708c1f70ffd 0x19746874e138272 0x16842d480229c2b 0x385e18186da8b53) (w 0x23b2567cbdf159d 0x38125efc5c70ba2 0x19f45164e058bc6 0x185270cca9707ae))) (q (q (w 0xfac6fa4e1b86ba 0x127427c84849beb 0x199c3184e1d8932 0x381e09f8e069c3f) (w 0x388609f81390fa5 0x9fa711c04f0c51 0xab41548e258616 0x141628284949c4f)) (q (w 0xddc714c2ff1639 0x197a716cd511c57 0x10445174c8d991a 0x38be28e88ec945f) (w 0xe1221cc4390bdd 0x149435344138826 0x32c62ea8cb09c63 0x112a719c1910375))))))) (q (q (q (q (q (q (w 0xa9271ac217152e 0x34b271bc233046a 0x347271cc46d08d2 0x119c70f4e3b84c6) (w 0x38f606180e89c3f 0x35e25fccbf90491 0x1dc5224d7987c6 0x39066ee83849c7f)) (q (w 0x1d92721c02d06d1 0x39161cc876585ba 0x391e09c813f0f95 0x184a5eec23d17b9) (w 0x2f32724c607047e 0x7dc519468d8d1a 0x2f360fb8cf89467 0x1bf61bf86fd1895))) (q (q (w 0x2402625cce711d1 0x2e044994cf9810e 0x274e04d89d29703 0x392e45586411105) (w 0x2a2a726c38d13a5 0x2d44764a8b8676 0x393e0de81c30322 0x162a67cc09119f1)) (q (w 0x19dc1b74195832a 0x394628c8db286df 0x10aa5abc63d16ad 0x95470f4e5387d2) (w 0x1b641f28a9a9c3f 0x104420c4e558dba 0x233c42f893c8823 0x37741c04419847e)))) (q (q (q (w 0x395e28785f490bf 0x396603d81f502dd 0x36d272dc7011b81 0x1e346cf4e5d8bb6) (w 0x398603a816c9cbf 0x104a731c3531361 0x8e41b0441384ea 0xa5e18582969ccb)) (q (w 0x2f92703c1411c0d 0x132459f4be58c86 0x2d261c58b489ccf 0x2a22647c63d191d) (w 0x81c5994a898bc6 0xdbe321836e9667 0x2b5a330c2db0cc1 0x18fc21b4ad78ae2))) (q (q (w 0x1f6004807c886f 0x289a684c4511a11 0xd646744a278ade 0x1c86376872086b3) (w 0x38e2674c4511ab5 0x98451c4d5b88a2 0x264e1b589929473 0x170a2e0c2050b81)) (q (w 0x1c6f445c3871a 0x38e631e8e489bd3 0x294270cc6ed1c31 0x14e41ac4a5196de) (w 0x1c861c3872086b3 0x5fa4c9c6d31325 0x37e2724c2011c0e 0x17247014e698152))))) (q (q (q (q (w 0x39ae043849a9c07 0x77a736c1eb02d1 0x8f41b24e6f8322 0x6042a084949ce3) (w 0x39ce2e88aa48a83 0x39d60b6806f092d 0x359a73bc6071271 0x359e2e388fd0046)) (q (w 0x18ec4494e798ba2 0x24f273dc8031122 0x1b7a73ec89d0c7e 0x16dc50c8d8f1c3e) (w 0x32ee28b8cba9b1f 0x39fe499863b1279 0x3a06455863b1159 0x18ca4d1c9a31239))) (q (q (w 0x1f4a741ca1908ce 0x18ec40c4e8582a2 0x18ec41c4e87902e 0x21a431d886c9d13) (w 0x8d45d888809d17 0x3a3620a837e9763 0x4fc7094e8f84de 0x3a461aa83649c27)) (q (w 0x234a749c12902d1 0x3a5646f8369048a 0x10aa74bc12d0aad 0x52c42c4e999b3e) (w 0x3a7602782689d37 0x2faa74fc51f0bf9 0x9dc23e81510106 0x3a8e02185469d43)))) (q (q (q (w 0x2ed2752c2271251 0x8d41c14ea7875e 0x13be2778d089d53 0x70a684cea910bd) (w 0x78a754c0a90242 0x3ab62e98eab8186 0x30c0f184fb01d1 0x2ef615f8bbc9d5f)) (q (w 0xb4a758cd9d0709 0x153c0b34eb3861a 0x2f9e2db8be69d6b 0xf843338a470c61) (w 0x3a0c35589590db2 0x116447d4a478b6e 0xec41e087549d07 0x14dc35e85829d6f))) (q (q (w 0xf1c3aa46bd8b76 0xbc30a4eb9876a 0x62639581889d77 0x3af61378645148d) (w 0x18da75fc35306c5 0x156c4cd84670cce 0x3b0629c8d168c6f 0x1d0c29c8b430e99)) (q (w 0xb741cc82671a2e 0x27cc17f802d1aee 0x26b46a8837715ae 0x4bc1b5800506a2) (w 0x387c4cd4ec38ae2 0x3b165138cb91c3f 0x296a763c11910b1 0x4644804a5b8232)))))) (q (q (q (q (q (w 0x3b2e09784349d93 0x32e42ab83ef1d81 0x4bc1b5800519a6 0xda416b84309d83) (w 0x4bc7624ecd8776 0x37640f04ec58b6e 0x376627e84fb0636 0x363a71ec0991c79)) (q (w 0x27b26c7c5b712b2 0x3b3e099837700b2 0x291a768c207105d 0x7e42154ed384de) (w 0x39860968e609dab 0x279e097856f13cd 0xe11f82390005 0x32e476080590ab5))) (q (q (w 0x12fc22c4ec1825e 0x10ac1f28bb49daf 0xd440014ed98862 0x345a001c36b000a) (w 0x155a76dcdad05fe 0x3b7e2dd8edd8a6e 0x1bd4770c71d021d 0x14e46bd4ee38012)) (q (w 0x4d429c85569af7 0x95c50441359dc6 0x132c5b84ee587de 0xe2c09d89e096e3) (w 0x45c08f88109dcf 0x3bae05f80e29dd3 0x134626884fd003d 0x151a27ec1331615)))) (q (q (q (w 0xad41b44b0b81fe 0x2eb215ac23f1116 0x4343804bad8eae 0x10b2776ceb9020a) (w 0x43443b4eef86a2 0xda41aa8b3e9de3 0x3bd60978c609de7 0x21fa77bc649054d)) (q (w 0xd2464a487f86a2 0x325611a8233071a 0x27ba77cc6431761 0x380277dc38d0136) (w 0x4bc43f4efd83da 0x76c50081e29dff 0x28ca500c0c11d5e 0xef44164eaf825e))) (q (q (w 0xbe459b4f019172 0x3c1622d885c9e07 0x326a783c5c70e21 0x192471b4f098816) (w 0x48a71bc349070e 0x148c2fd4f0b81ee 0x2dae1c38b6a9e1b 0x219a787c06503c5)) (q (w 0xfb43aa486784ba 0x3c4e3b987009e23 0x219e11f8b4110cd 0x232677188c915dd) (w 0x34ba78ac3031361 0xc7c2174d2f9d6e 0x34be69783e71e2f 0x12ac59d80770e05))))) (q (q (q (q (w 0x3c5e1f58f169e33 0xb4a78dc45f1a55 0x25c075433b8676 0x3c7e6bd8ee29e3b) (w 0x1122790c0970939 0x34da791c2210712 0xa40d34d3784ba 0x1eea014c10702de)) (q (w 0x41e1018b0f157e 0x222a68dcd1b0b39 0x3bce11f842d1de6 0x2b9a792c0791489) (w 0x1e452c4ae780f2 0x3ca65b789469e4f 0xc961e083250861 0x19c2795c6670d41))) (q (q (w 0x2564338c6d9060e 0x15c67449598d56 0x151a674c5550aae 0x146c6da4f2d823a) (w 0x33741b04f2f8a4e 0x16c42c88cd499bb 0x3cc613b806c8b23 0x39d623385531ce9)) (q (w 0x68e0d181a113e5 0x5f2799c0331dc5 0x2ab279ac54711e2 0xf8c3a641318262) (w 0x2fb628d8bec955b 0x1c0a79bc11f0fa5 0x8aa79cc10b0206 0x91475d4f3b84ca)))) (q (q (q (w 0x2fc3e94ebb94b2 0x3a160a58e849e7b 0x156a79fc3e91b1d 0x236230fccb90c3e) (w 0x1bfa7a0c8db0c76 0x92439c86f511ee 0xbec1a98355025a 0xd8c0b48ecd06d2)) (q (w 0xef408484310856 0x390e721816e91ef 0x23de1de810911ee 0x12327a1c213110d) (w 0x1842494f458d62 0x5441c24f47893a 0x3d2e2b88e009e93 0x1d443808131182d))) (q (q (w 0x2ae27a6c3e31af2 0x45c7044ab984aa 0x3d3e557817f1c13 0x3d4628c85250031) (w 0x3d4e096846d0ab5 0x2792582c5391609 0x7ac47b49e5843a 0x1b5c2ad48f78ae2)) (q (w 0x15c40978af7150e 0x3d2613b8f48950f 0x10b27aac0ef1dc5 0x1b727abc1c91dda) (w 0x26527acc6bf07da 0x17342b04f5b8292 0x10143768cf09ebb 0x3d8661488ae9ebf)))))))) (q (q (q (q (q (q (q (w 0x2374329864d1286 0x24ac11f8b409ec7 0x24d47af8f629ecb 0x18ca7b3c8c7128e) (w 0x2cf27b4c4790c8e 0x24406c4f6b8b9a 0x25ec23385669edb 0x554495864f0c76)) (q (w 0x24fc7b38911118e 0x194c3268f609ecf 0x18fc3134f6191ba 0x325a328c6510c9e) (w 0x3d9c3698f2902aa 0x96a64bc8c71222 0xc1b0425b84ae 0x167c2fe4f2986a2))) (q (q (w 0x174c74f4f678b92 0x174c36085fc9d3f 0x2fe60198bf88d83 0xe12052c4cf0149) (w 0x1abc2aa44cf8292 0xb4a7b7cc1b09d2 0x77467a83a9068a 0x14745458ead0186)) (q (w 0x1bc46ca43a98446 0x96c57283769b2b 0x3ab61a881030216 0x33327b8c2611399) (w 0x171c69e4ccd83de 0x3dd623985609ee7 0x2e944894f778b96 0x8c00c8da308ae)))) (q (q (q (w 0x168c51f4da3803e 0x55c0a78456947f 0x5b401581689ef3 0xf0c1d98d0e8057) (w 0x3df625c84aa9ef7 0x2d343a84f7f8b6a 0xd140754f81989e 0x22f445a4f838a66)) (q (w 0x1f9a7c2c43115aa 0x4e43f14f87812e 0x5ec62380970122 0x100c1c04f898302) (w 0x39961e48e649f17 0x4d27c6c1f117e1 0x163c25541359e3e 0x16dc42b84c51e3f))) (q (q (w 0x1da41fc86b716fe 0x15cc0fc87570e9a 0x13c02886289f1f 0x2cea116c22d02da) (w 0x53c07e4f918646 0x2d165a2842e9f27 0x5b41ab804f1a39 0x2d141ba83790056)) (q (w 0x11642b04f9595e6 0x25ac4dd87d29f2f 0x3e6e53d87e29f33 0x36527cec1f514f5) (w 0x23c7414d958426 0xe2c13782a91692 0x8d43194b499dce 0x36ca741c86108f2))))) (q (q (q (q (w 0xa2a773c5dd0bae 0x8ee11d8b5705b6 0x2aa27cfc3e90db5 0x2b544b54fa18716) (w 0x3e961df884c9f47 0x16fa7d3c4cd0f51 0x133470a49819302 0x30141f283eb0d9a)) (q (w 0x2ec456486b712d6 0x190c7418fa50f7e 0x216c00e80170042 0x5c01087cb10e6) (w 0x3a0a70ac86d003a 0x385443e4fa98c86 0x16343684e158cce 0x38546c64fab8a8e))) (q (q (w 0x21226c6c23510da 0x1efc11f8e158c92 0x8407f885906d2 0x21327d6c01d002e) (w 0x185432487bb047e 0x151c3df845b0c0e 0x5c01086cf0b1a 0x38527d7c639003a)) (q (w 0x1ab442c87bf085a 0x36347d28fad1f5e 0x5c01087cb10fa 0x10b442c4e15803a) (w 0x16343dd86cf0d5a 0x152470e85470136 0x1f2c30d87bf1f4a 0x8400e887d1b1a)))) (q (q (q (w 0x169c0e14fad802e 0x7bc0fd882710ca 0x10c43f184db03ce 0x26c153831d0696) (w 0x21641ec842d1092 0x3e9416782350586 0x1efc43e87cb1f5a 0x7400b80210466)) (q (w 0x1f5c1c589d2859f 0x8411f83511092 0x213426dc01d002e 0x3eb422d8615059e) (w 0x186c3df8e8b0c0e 0x7400b80211b1a 0x136c1b442cf9c2a 0x3e9442c87bf06c6))) (q (q (w 0x21f470a82cf01fe 0x7400b80210f96 0x3eaa167c879100a 0x1e2a26dc45b0c1e) (w 0x3cc3ca801108d6 0x21cc42d8b850af2 0x28ec32d8f990c0e 0xd4450a824509b6)) (q (w 0x5c3ea863b1f4a 0x36a2235c01d0042 0x10b43cf8229006a 0x1eec2148467191e) (w 0x5247d083e10ace 0x8d423587d7099e 0x18ec7d2887310b6 0x7401080170faa)))))) (q (q (q (q (q (w 0x8fc7d0884888d7 0x844f983690fae 0x11aa267c01d002e 0x1f547d284cf01fe) (w 0x21f400e8021002e 0x8400b87cb1b1a 0x11ae4268869003a 0x133e2eb85dd097d)) (q (w 0x11aa2eec4ed1361 0xb3e4028879059e 0x2122235c61b1d15 0x1efc433878b992a) (w 0x7400b802108d6 0x2a7a235c2cf100a 0x1bc44d548278b4a 0x11ac43c485b8b4a))) (q (q (w 0xb0c70389dc88d7 0x743eb82cf0712 0x11ac00b8021100a 0xe24554446b909a) (w 0x21ce2d58f2c90cf 0x274e3138c130c49 0x2a9a54fc5a70a8d 0x167c2ff4aa78426)) (q (w 0x14dc2dd8e969553 0x424081859b0e02 0x12fa3d6c7ad0216 0xe12609c5a50b3e) (w 0x2ac264ac1550806 0x16d44d84ab181fe 0x29da6c6c5950b1e 0x172c2b44a77842e)))) (q (q (q (w 0x3a5e2e285689c2b 0x1c424c3c225130d 0x1bc47524f998dd6 0x4ec0a287d49d4b) (w 0x3eae08186f89f43 0x181c2468b55084d 0x1bac2d38cb0884f 0x2bc46a88af89963)) (q (w 0x36027d6c36b000a 0xe8454c828705ae 0x3c21384310856 0x2732007c6070002) (w 0x1ce412382850ce6 0x1d5c37f86b70f9e 0xa1e1cf800107a6 0x1ce6303848d1821))) (q (q (w 0xf4c14386c50c25 0x3c1cf8d890e72 0x3c435a8b430b02 0x181c0b681690206) (w 0x3c60418eea801f 0x29ea143ca0d0859 0x14ac586458183f6 0x3dfc66a452b8a3e)) (q (w 0x1aec19483230eae 0x1ffc36784310d72 0x79c105820911ca 0x165c2b68907128e) (w 0x320444e46c58796 0x197c218828711ca 0x6a40a080a5019a 0x1c5c6d6818b119e))))) (q (q (q (q (w 0x12ac3e186fb0e62 0x17dc263878d1a8a 0x2ca42b68907128e 0xb7c36786b90d56) (w 0x41408686d11b8a 0x16d42cb83cb1a86 0xc2430d866e814b 0x327412a80bb04fa)) (q (w 0x5041c4837d03c6 0x36b446783f307ee 0x1f1c17b86fb0096 0x1d4c4d88d450ed2) (w 0x15b44118907128e 0x2ee47285b50b5e 0x1b1405d865b1265 0x1b3c35c86ab1652))) (q (q (w 0x4343688dc505be 0x165c1e58d43020a 0x2940f981f10ffe 0x196c6ed40a59046) (w 0x24f44a989331cfe 0x2ca42b68907128e 0xb7c36786b90d56 0x165c1e586d11b8a)) (q (w 0x227411f89328177 0x356c0528554819b 0x24f405d89330cb6 0x1ae4355856d128e) (w 0x41408486d10d9e 0xf2c6a180ff021a 0x1e0c21c40a58b2e 0x339437d86f91a8a)))) (q (q (q (w 0x196c3228b49119e 0x8dc48389471102 0x33405289330c36 0x42408681051046) (w 0x1b446a186ad0d56 0x165c1e586cf1b8a 0xf8c6c640a58ada 0x10ac2fb85f505f6)) (q (w 0xbbc63b40bb8862 0x30aa066c2c105c6 0xf2c1b441a98426 0x15bc77a43f38212) (w 0x19be0238ea28873 0x3cf2362c21b1625 0x8240bc80e1022e 0x2c4e1df8a148e63))) (q (q (w 0x38840bf8e0902f5 0x47c01c81809687 0x3bf25a1c20d1686 0x54c3e94b498ade) (w 0x17645864c11829a 0x19bc2c68dc498ef 0x53c58b4c81846e 0x16ac2d18018962f)) (q (w 0x1ffc0f380e0993b 0x75c2c68a330be2 0x4942b0866f0b5e 0xb8c23c80390ae6) (w 0xc5444e8251049a 0x350c0a188229a87 0x2a3e23f8a8e9a87 0x19bc2d2859f0031))))))) (q (q (q (q (q (q (w 0x249c54782511b03 0x116c3c04d439a86 0x9447bb8d808f03 0x28cc36287fe9b03) (w 0x168c4118b0d0ae6 0x211447281490b56 0x37141e583bf0832 0xb8c4a7858d024a)) (q (w 0x24cc11b88b7049a 0x249c6a18315113a 0x94433780391b02 0x1b161e58dc48833) (w 0x140458685ab108a 0x159c2b2894f0b0a 0x22dc11b866f0b1a 0x10664a6841904a2))) (q (q (w 0x2f3a6a1c5850ac9 0x26546c0c93d1cfe 0x363622d8933046e 0x11e6c680471821) (w 0x2532608cd811265 0xa4c7b44047808e 0x18e473f84790932 0x3fc6a185468527)) (q (w 0x7dc0b6816f024a 0x149458689270ae6 0x350e24985190a5e 0x94c16089df1a41) (w 0x1ffc6a18479091e 0xe404d80991046 0x17da4efc64900de 0x7dc4d682631cce)))) (q (q (q (w 0xe1c41188cf0ae6 0x33415586f3071a 0x3b445b825305c6 0x249c49e82370fa6) (w 0x3ae442240cd84aa 0x16342d1877d1b8a 0x9c337845d116e 0x25ec2658303019a)) (q (w 0x253c30a86130c52 0x24f43ff8b0d0c0e 0x11ec28685330a4a 0x444233847308f2) (w 0x19244ef8499093a 0xa4c4998237128e 0x11e4a68419008e 0x33617082db0861))) (q (q (w 0x31e2149c3e112cd 0x34fc74244199e9e 0x39fc1c3826f0692 0x2c6a4efc6391702) (w 0x1ec42287ff15f6 0x2bee092816d18be 0x79c03d8f830ffd 0x38451987fe9637)) (q (w 0x6e42d381cf124e 0x5ac08488450386 0xb8c57d81e71636 0x22dc092889d049a) (w 0x3dc07d81b895f7 0x1ffc1a0831a9637 0xb4c51982750d06 0x63c0e78927161a))))) (q (q (q (q (w 0x6e42d385ab0b46 0xfec09282050386 0x92c57d41cf9102 0x63c17b82d304eb) (w 0x10c38081b90eaa 0x251c4408027007e 0x79c1f98845120e 0xf241a9835502d2)) (q (w 0x1564028806f06d2 0x8dc4a783650d66 0x15c445b812502d6 0x1a0e20e8e851232) (w 0x9d601f803904e9 0x73e0e7887b1279 0x73c44e83870b81 0xb4c17b87510df6))) (q (q (w 0x37141e483b704ea 0x70c0dc858d031e 0x42c742803f040a 0x211434180ff0206) (w 0x251c44089df07e6 0x15c44a78237120e 0x73e45b841d1232 0x30446e2846d1ccd)) (q (w 0xda41c38deb127a 0x9d611b836106aa 0x17066e282b10d99 0x9d444e87730e06) (w 0xd544b2855909da 0x241c1b086ad0d66 0x24642b8894f046e 0xfec1d688b7024a)))) (q (q (q (w 0x22044a681cf05d6 0x24f213ac047004e 0x17045dc8355058e 0x259454b855909da) (w 0xd8442286ad0d66 0x9c13a863907e6 0x253c11b89071102 0x22dc09289190ae2)) (q (w 0x253402381cf075a 0x11c0e782eb04a6 0xfdc22041cf929a 0xe1c1b58349040a) (w 0x253c45b83f3108a 0x272c54b4275846e 0x22041c3827505d6 0x253c45b83f3108a))) (q (q (w 0xbac1264275846e 0x17c40718e10849b 0x3140f185af09f6 0x249c586818f05a6) (w 0x161c2c685a70b56 0xe402181b90386 0xc5444083fb049e 0x170652b85f0818b)) (q (w 0x7dc25c8a59148a 0x2e7c3ff807b1466 0x16ac4938b0d09ca 0x70c2c3858d0b4e) (w 0x814483894712ae 0x8dc4a783f3108a 0x111a341c2e30ae2 0x2f3449383f70de2)))))) (q (q (q (q (q (w 0x14ac2f249cb913a 0x76c073858909f6 0x1ffc1fb80bf03c6 0x10c08c87d31396) (w 0x314171868301fe 0x227418a824d040a 0x22dc1f9884504ea 0x24642b8894f046e)) (q (w 0x11c4a681cf06d6 0x73e2658b3e818b 0x285417f83c91639 0x10744a38d5106ee) (w 0x8dc4a78351025e 0x233c0238919116e 0xedc12d40c5818a 0x285473281030216))) (q (q (w 0x9361a88377135a 0xac213acd1f0ce5 0x2c4c45b46838eae 0x277e4a782371397) (w 0x1d6c0968dd1065d 0xbec3aa874d0e02 0x2f5252bc4310856 0x25942ac84ed0aee)) (q (w 0x42c52b81f902b6 0xd541a983691b8a 0x241c4a388b7077e 0x24642b8894f046e) (w 0x3bca57dc6b311ca 0x1dcc45b8641077e 0x23942b886b30c82 0x11c48c894f018a)))) (q (q (q (w 0x196c57d8237129a 0x314023894f0cba 0x22da57dc933129a 0x253c3568afb1852) (w 0x145257dc0c511ca 0x2e7e2fb85f109d2 0x239457d8c59116d 0x3164a78237018a)) (q (w 0x277c467838b0d51 0x314411842b07c2 0x1f4a354c94f078a 0x88c78e49df810e) (w 0x10c418e832b0ffe 0x2bee44e852f062a 0x17dc2da84c71675 0xcac35c86d11a62))) (q (q (w 0x15b42cb84310d9e 0x241c4a38afb124e 0x1aa44a783c5113a 0x11c48c80c51046) (w 0x2e0414846a9929a 0x2bee037889d0656 0x8dc04b87ff0136 0x3046710817897ab)) (q (w 0x347e5ea811d0402 0xca41918c7d06d1 0x3164218835306aa 0x347c01388b7077e) (w 0x208c4a78237128e 0x1aa4422894d018a 0x22dc1df8c8098fb 0xe2c0bb4d1f929e))))) (q (q (q (q (w 0x253a690c8cf13d6 0x347c4e5cd211396 0x8dc63e87ff042a 0x1aa44228bd5023a) (w 0x31f64a680c51046 0x1ffa68fc11d1821 0x1604169831d1b9e 0xe9c1d682eb0862)) (q (w 0xbae44081bb0386 0x22dc49983bf050d 0xfc4a782eb0b1a 0x249c2d3866e85d7) (w 0x22741008d1f05d6 0x211408e8bd518fa 0x253406288230d52 0x7ec3db87fe85d7))) (q (q (w 0x16ac2d18927161a 0xe401f866f0b4e 0x4740f38c10874f 0x25c3ff43a7874e) (w 0x208c11b83a715f6 0xe9e175894d018a 0x38c171803f0171 0x2c3429580c301d2)) (q (w 0x301a295c5a50b3e 0x1f4c18a824f017e 0x19bc7108179022e 0x1ffc49380970a56) (w 0xe9c42281ef03e6 0xbac0f380c51046 0x1cc41768252862b 0x2d0c337829d1c42)))) (q (q (q (w 0x1ffc49380950a56 0x79c42281ef03e6 0x79c11b89ca853b 0x70a176c29d023a) (w 0x92c1d3c1bb14ea 0x79c20e82ed007e 0x1eda176c29d023a 0x7ec4e587ff007e)) (q (w 0x16ac2d18927161a 0x79c11b82ed0b4e 0x249a01fc29d023a 0x2543ff81fb1686) (w 0xbac18a803f053e 0x2e5a01fc0c51046 0x27ac20c40438086 0x344a14ec38d119e))) (q (q (w 0x26b445b429f844a 0x10c14e829f01fe 0xfc4728237044a 0xdd214ec0c51046) (w 0x47453b429f9c56 0x249c45b80a5108a 0x24644a7838d053a 0x314411894d008e)) (q (w 0x277a14ec03f11ca 0x93c4228957031a 0x5e445b894f014a 0xa740628823124e) (w 0x93e0238919129a 0x302457882571639 0xd8473284fd1dc6 0x233c05289ad06a2))))))))) (q (q (q (q (q (q (q (q (w 0xe40bb8389116e 0x8dc4a3824f004e 0xfc47280c51046 0x249c4a7829d113a) (w 0x93e0238919129a 0x22dc08e80a51089 0x25340238919129e 0x208a023c0c51046)) (q (w 0xa7a052c0c51c42 0x4941a88a151cca 0x233c1c4818085d7 0x251c052803905d6) (w 0x23940628823046e 0x11c14e889d007e 0x11c12788b7129e 0x314411820b124e))) (q (q (w 0x320201cc03f11ca 0x19bc2d388450796 0xe445b894f04a2 0x7bc2184039853a) (w 0x222a023c3c5007f 0x24cc5c082871522 0x17142b240a5913a 0x93e23c8912818b)) (q (w 0x3cda14ecf5b0621 0xa7404d8c931b06 0x31da14ecbc30292 0x2e1c73589c30a32) (w 0x360c32487d308f6 0x326471342eb8136 0xaa4175801308c6 0xbae14e86490136)))) (q (q (q (w 0x253c42283cb0149 0x1240c088b7036a 0x118c08f8d4b0122 0x360c4e287d28093) (w 0xa32052c823169e 0x1bc45b8933047e 0x24f473e825d014a 0x22740248b4f132a)) (q (w 0x246414e88cf05d6 0x25342b9856d1046 0x15b44a640498072 0x2d3c0b98d14814b) (w 0x5ce23c8643132a 0x24640b9886f1279 0xe4c4998049014a 0x6d6140804906d6))) (q (q (w 0xa76333846712f5 0x253a175c5731299 0x97c77982ed877e 0x323c5ab82290996) (w 0x24f42b38b8108ce 0x5cc0a488e5129a 0x233c17588230712 0x124140823f036a)) (q (w 0x6d649980a51232 0x184c6e0803516e1 0xc5650a89ad0c2a 0x12642318b4f0acd) (w 0xd2c6de84308833 0x1894333869f063a 0x28ec32c841908ce 0x3fc4a786f309b6))))) (q (q (q (q (w 0x305418a82ed13e6 0x253431d860706a2 0x26c472893d119e 0x251c1c681730716) (w 0x29448c80490bce 0x6d444e86491266 0x12417588228093 0x47454f4049916e)) (q (w 0x28041858bea814b 0xda20b9c0bf1406 0x394a0dac2d905ae 0x1bac5b142eb878a) (w 0x10663318e30862b 0x159c42c81470245 0x16946a78547108e 0x21c42c44db88be))) (q (q (w 0x19be09e85668a57 0x16b625684b70b59 0x1aa65d284730031 0x161427d84d31b65) (w 0x1ede16082528e63 0x255e28e859f1b65 0x216208dc11b02f1 0x22a4e2c147027a)) (q (w 0x1416048851b0a0a 0x135428dc5211b65 0x14b460744d58d4a 0x80c33f8db3015e) (w 0x2bf444f44d589aa 0x277e0aa889e9397 0x38d24f5c5e11751 0x28b2500c21715be)))) (q (q (q (w 0x28ee54b83d70cf2 0x1354060819103c1 0xd341078bd1152e 0x7dc3f344d5909a) (w 0x13560f6882b09aa 0x2a5a53ac52d1b65 0x81453bcaa30672 0x2b5401f4a919452)) (q (w 0x117c6d94a9f9056 0x3a04547824f1526 0x2a8e0fb816e951f 0x15cc56fc1f702d9) (w 0x26c04c88090fce 0x26540928bd900de 0x2bf66a589c495f7 0x149427d85d91b65))) (q (q (w 0x3a047258b3d15f6 0x2bec54788a895f7 0x2bee7738564951f 0x151a5a1c1550ad5) (w 0x7ec4504b4f8922 0x255e269895696e3 0x14cc3f381f10bed 0x22a42b6858d0a1a)) (q (w 0x20ac54788a712ae 0x2e062698e510b46 0x2e1e45081f90bed 0x2022388c6ed0e21) (w 0x168c41581ed12d2 0x1cc427c8560972f 0x36cc5cb85f6974b 0x1cc42c6850d174a)))))) (q (q (q (q (q (w 0x2e5e29788a909a6 0x20ac38881f31141 0x2dc43f347118b46 0x1c446d985211752) (w 0x17dc2f785b7116e 0x16342868b97114e 0x14bc45484d30e62 0x15b459e88a68e23)) (q (w 0x1cc429788a90e22 0x229c39889688e23 0x25a62b9856d1012 0x25a45b8c9571151) (w 0x146a5cbcb9712d3 0x7cc3f3882b147e 0x163428685f703f6 0x26ba28dc96909a6))) (q (q (w 0x202444f81251a6e 0x112426a8d3d03be 0x199c349868b0b0e 0x1bb465f86e71b66) (w 0x146c0f388a10816 0x14344ab88a90bee 0x22b426987310b1a 0x13565c089690e22)) (q (w 0x135445b869b16e1 0x14344b48b97114e 0xc40b744d58b1a 0x22ca018c07701a2) (w 0x15cc5c340d189aa 0x146e3248cc889ab 0x36ca345cb53182d 0x2162349c5d90bbe)))) (q (q (q (w 0x50c5664711829a 0x255e2988c308e63 0x25a629986491969 0x34d24d7cddf0d49) (w 0x19c436e4b53869a 0x1b2c6fe8c048ce3 0x1adc4aa896b0732 0x82c1c68aa096e3)) (q (w 0x27be1c6808513de 0x2a8630180d10bfd 0x2e062bf80f31a01 0x1a8435386ed0d0d) (w 0x120e2418566970f 0x22d25cbc14f0705 0x2fbc6834ba58b2e 0x1aa25eac6b70566))) (q (q (w 0x19bc2b280fd0b12 0x151c22f884d15fa 0x301e04889c497d7 0x181c31484670cdd) (w 0x2164456825d1156 0x26c04889951106 0x227c5478c071642 0x22841958a9e8cdf)) (q (w 0xc4435483890b56 0x19bc61e8a950b0a 0x22d4441811717d6 0x26c048899510b2) (w 0x22cc4268b211f0e 0xd340754311980e 0x146c441466f8442 0x11e4456860715fe))))) (q (q (q (q (w 0x344455849508ce 0x22cc5478afd08c6 0xc444e28149113e 0x2d344da882a938b) (w 0x1b2c170874d1652 0x1d4c35c858f0d9e 0x22bc45186730f8e 0x17cc2c689a8936b)) (q (w 0x5e40f389b509d6 0x2c8442c49b58982 0x26d454fc11f022e 0x25ec1148303116a) (w 0x1b4c57d8a8f0622 0x15942d78ac11152 0x26d64e2856708ce 0x159c4da84791159))) (q (q (w 0x5e24dac8ab138a 0x2f1c450820b153e 0x271418885af116a 0x15944da88b7113e) (w 0x4744ea4a9f938a 0x5f408f899c93ab 0x213445083891b06 0x2b064e285670622)) (q (w 0x26f641589bf1379 0x22d4560831117d2 0x26d445b8a9f138a 0xc4461b88a88623) (w 0x48476343119166 0x16ac37b882a936b 0x1a4c37bc5730b1a 0x16bc45983111012)))) (q (q (q (w 0x2a7e2d28db2938b 0x16144e288a90b96 0x1c460a98710938b 0x1a4a560c19715d9) (w 0x1592349c9c51352 0x1c4634984630e22 0x2f1c4e2c1ed16e1 0x3c52576c5730be2)) (q (w 0x2b241ba837906ae 0x2bee57685b31996 0x55444f8aed0b72 0x35cc09282e10cb6) (w 0x159445a88ab12d6 0x22a438885470b1a 0xc4440488af1146 0x1b6a388c6931166))) (q (q (w 0x3ddc6d94aed891a 0x12ea388c7110b3e 0x1aa4231858b01f6 0x15842b2856915fb) (w 0x1a4c42687110a8e 0x277a57fc9a90e23 0x16e41e689df95f6 0x22a441586f712d6)) (q (w 0x2bfc2c685a50b56 0x13042b288b5024a 0x22bc45186930e22 0x1a4e45983111012) (w 0x22bc451812513bd 0x17c45bf85af0aca 0x1adc0f6896b079a 0x22a445a882b0ae6))))))) (q (q (q (q (q (q (w 0x20242c685a50b56 0x1bde26088b30622 0x20ac388cb211369 0x271257dc59713bf) (w 0x27162b985f103f2 0x2fbc4d883c307e1 0x1adc36e8c05060e 0x271257fc78d0ede)) (q (w 0x22bc2b285af15f6 0x22a418888090d26 0x2bee4cc88b51166 0x119c4568a9b12f5) (w 0x2f642c983b9079a 0x19646b986cd09b6 0x22d435b852909c6 0x3c2c022803d006e))) (q (q (w 0x228c45587111056 0x13044598a8f0622 0x136e3498afb0dee 0x7b441581531369) (w 0x271237bc3111012 0x1bdc0b449c58b2e 0x49426d88a90ae6 0x22cc188880915f6)) (q (w 0x28f226dc69301fe 0x1c4434946f78b46 0x28f609285648e23 0x15cc41581ed02d2) (w 0x1c4445980ff1012 0x22d257dc3110d26 0x20ac57d85af138a 0xc4440488af0e22)))) (q (q (q (w 0x172c6d947119166 0x1146a645cb8b8a 0x1aa44b785171e16 0x1a4c188884d1b66) (w 0x67426d87111152 0x10ac1f489ca808b 0x79c37888a1078a 0x136c2e585fd0bf6)) (q (w 0x1c4445480450b3e 0x1c44454852f116a 0x3b52022c69313be 0x168c71944db87d2) (w 0x136c16c842e8b97 0x1a4e0fc83e91f2a 0x704388cc0f152d 0x83c42689b5015e))) (q (q (w 0x271405f80e6938b 0x83c5d2882b015e 0x22da4e5c58d069a 0x20aa4efc04513d6) (w 0x1bbc4c24afb974a 0x2ca602288b70b9a 0x26d42a3845f15f9 0x21342b28b210ac2)) (q (w 0x117c4da854695fb 0x2bf47738ba59642 0x22dc59488a915f6 0x2bea594c58d008a) (w 0x22a4773858d174a 0x2bee02288b70b9a 0x2d9439c80cd1361 0x163457d8afc974b))))) (q (q (q (q (w 0xf846ef86e895fb 0x22b44558ad50856 0x15842338b3d116a 0x2a3c57e882b03d6) (w 0x2ca44508afb1166 0x11445b83111012 0x2a7e2cf8a9e95f7 0x2bf62318f791329)) (q (w 0x3cc2594c1471945 0x34725e3c08708fa 0x2d563038b55045a 0x25e25ecc10b1f55) (w 0x139c7b74be98286 0x16dc56885f497d7 0xe941728eb295a3 0x42c01689ac980f))) (q (q (w 0x149c0784c1194b2 0xe1403181da81e3 0x42441a4c17831e 0x30de4538c319026) (w 0x19c45f783070f61 0x1adc2dd8d0312aa 0x31f6017845c98ef 0x156c2aa86af1b6d)) (q (w 0x32ec2e48d929903 0x119405584e29927 0x252623e89488157 0x2ef264cc1eb17e9) (w 0x15dc5074ca3863e 0x1b7436d82fd09e6 0x30a42668b190852 0x32d61df896b0d6e)))) (q (q (q (w 0x36d408b819901f9 0x3326231845f08ae 0x341e08b811f0969 0x344e2cf85a51b69) (w 0x1d9c36786bb1779 0xca4689888f0ada 0x7bc023842b0646 0x151c566858d0fca)) (q (w 0x226c1e2889506d6 0x5e45338dcc9a2b 0x347e4dc8dcb1052 0x347c4dc8cc91a29) (w 0x22742b68a469993 0x190c4528b79111e 0x22644ca888d08fa 0x223444c8be51992))) (q (q (w 0x10741678807132a 0x347e1c589e09a2b 0xdf2690c32b008d 0x9dc5e38c69039a) (w 0x82453d87fa839b 0x179253dc3bf03ce 0x66c48981dd131a 0x116425d8457018e)) (q (w 0x45c08e8d07012e 0x26540bd817f155e 0x217c16282c1039a 0x3f40e383808337) (w 0xefc7cd41c7822e 0x66c6d981e70412 0x3db425a84bb095e 0x45c0e3817a90bf)))))) (q (q (q (q (q (w 0x71c0e6885e838f 0x7363218948838f 0x217e1e283bf1379 0x252608b811f1201) (w 0x1f8a4c6c20d1ecd 0x299c0bc8acd0122 0x24442c4bc7823a 0xefc56a885f14ce)) (q (w 0x204422b89129a6b 0x5e40fd809108b2 0x79c08e8a67178e 0x190411f82909a6f) (w 0xcac0f788391056 0xa1c0d288b09a7f 0x190411f82910846 0x34fc3fa8f870fbe))) (q (q (w 0x34aa211c06f012e 0x12bc25d81f3158e 0x47c683802508b2 0x34dc2118179022e) (w 0x190c24c442383ce 0x792683c45908ae 0x161c5dc80c71b3a 0x190c24e8f510b0a)) (q (w 0x50408f8acd08c6 0x29ec45940c79a96 0x8342d680c683cb 0x34d408f8d4b02f2) (w 0x281401145878282 0x3f40cc864306de 0x5042c38d07022e 0x161e20e8159059e)))) (q (q (q (w 0xb3c69a84230861 0xc740a0841d02b2 0x151c26f84dd05ea 0xa04128808708be) (w 0x299c1ed81790122 0x104c07e819705a6 0x10740ac82cf0282 0x946195803e832f)) (q (w 0x5d40cb836f0045 0x6640e384230b0e 0x45c07e8a671a6a 0x56416781410036) (w 0x11d424c401b883a 0x3e6c2318091018e 0x34d4211801b0c86 0x5641678141039a))) (q (q (w 0x2f1c2c3401b883a 0x6c06480970412 0x5040e68d350846 0x6e20e8159059e) (w 0x2404533803f1081 0x5e43fd80910656 0x7341df8949159a 0x50400d88b303ca)) (q (w 0x9dc1b78cc88037 0x347c68a888d1132 0xb3c0a089950036 0x26c200dc41d02b2) (w 0x1b4401fc2fb098e 0x313c5a684310856 0x3261cc8dfa818f 0xbfc35586cb0d9e))))) (q (q (q (q (w 0x4bc6698c550aae 0x1440278a5482eb 0x6660848d0c832f 0x71e25684b10bc9) (w 0x2b9c0e6ce610df5 0x11ac77c886c83cb 0xf6e691884c85eb 0x104e1148ca712f5)) (q (w 0xde401580591f59 0x108e0978af71e96 0xdda26ec15b0855 0x30822c3c3751bce) (w 0x2c243d845ad870e 0xb6c36645e59a8e 0x30124a4c3c30852 0x23b252ac955060e))) (q (q (w 0x782533c59f0b4a 0x1bb47844a7b831e 0x2f1e0a48fa09773 0x3e2a610c5a51e19) (w 0x19340644ca782aa 0x33262b78eae8193 0x368a5d6c64f1759 0x18f411d4cd3897e)) (q (w 0x34360818e908477 0x2d121d4c5d30751 0xae47c84b4587ce 0x13fe27f8dd88573) (w 0x39d268ac56f1d89 0xae4670454d8a9a 0x338658f8f808573 0x2bfa116c63b0459)))) (q (q (q (w 0x2c7c0634aff96de 0x2d5631d8b54818f 0x24c24d4c1191351 0xc5268fc93b0c76) (w 0xeb41504d378a5e 0xd241c382a49a7f 0x35361128c509a87 0x371c2fe4d818de2)) (q (w 0x1bac7834d8d8bce 0x368e1a58e3c9b3b 0x288a60fc3c3183d 0x30d418a44d989b2) (w 0x36b60c286bc862b 0x1f3c25585bb0ce1 0xb7c50a4b95972a 0x1f5a6dbc3c90542))) (q (q (w 0x24726dec4591882 0x1b3a6e6c91b191e 0x138a6e7c6b90aee 0xa2a05ac0b50cc6) (w 0x13ac5d64b47968e 0x30142f78a9b060e 0x51c4084dd992aa 0xe641ba4ddb827a)) (q (w 0x2bc078439b8736 0x1086276842081e3 0x377e27584e91809 0x6340dc8c0703c1) (w 0x17245544de794e6 0x46e048811a9553 0x31c226bc4d70221 0x9744ae4deb8b4e)))))))) (q (q (q (q (q (q (q (w 0x16842c5495d8c7e 0x7dc3fe45a18322 0x188e311899a9bf7 0x15bc0978a870b6e) (w 0xe861d087a4950f 0xaf415983e31f29 0xd241c684488f4b 0x382660a8f4c9bfb)) (q (w 0x1212708c5db0dc9 0x1340cb4e218c86 0x285477689ac832f 0x2d8e3768b629c4f) (w 0x5ca715cf510929 0x51c45d4e318bc6 0x1c044278cd89177 0x2b9e0f58ae71a5e))) (q (q (w 0x1d640b78077065d 0x3adc37f8701109e 0x4ac0938bff1612 0x136c34983b10782) (w 0x396a1d8c57303f2 0xf061b580051822 0x1a4c0958ae70761 0xec61b580050ae6)) (q (w 0x99c3a587cf1a8d 0xe7c561881d1736 0x2e6c2f2439f87a6 0xfa435b8ac90766) (w 0xf0416c839f05b2 0xdac00286930256 0xfa45798bff1612 0xec42b981f909b6)))) (q (q (q (w 0xec631d8b64873f 0xf060b48f2502dd 0x22ca1e9c045116d 0x1ce43d844db8ae6) (w 0x22b423388ab0826 0x16bc2748b3d0ac2 0x13546278b4d0be2 0x2bec02288b3151e)) (q (w 0x136c0fc841d115e 0x3a0422d8ba489ab 0x1fc2a684b91156 0xac08980071422) (w 0x1924457816902da 0xf142868b4d1106 0x17c427485b1018e 0x7e426d85f71146))) (q (q (w 0x1536392870f0c36 0x179642c826d0fd9 0x291444f8027195e 0x220c2a68125025e) (w 0x13a42d880c715aa 0x136c2fb88a30be2 0x80c6d1454d83f2 0x130425c8db30fce)) (q (w 0x22b41f08b8e8d27 0x12ac15c854d0e0a 0x31c56a8a3f0d26 0x16bc27485b10a1a) (w 0x22bc5a685f10bee 0x220c26d81f91146 0x36aa26dc4d5114e 0x9bc5bc838508ce))))) (q (q (q (q (w 0x1a4e11588aa8a9b 0xf9c44f854d115a 0x1c141f082ff060e 0x228c45782b91362) (w 0x4b479d88ac8e0b 0x2eac1f1816d183a 0x20fc21580cf0cb2 0xecc6ea86730862)) (q (w 0x307c3828397056e 0x7e442685e91676 0x1f3436988830e96 0x1654451858f0f1a) (w 0x9c2f24397915e 0x179609288a3148a 0x1c1604d8f6d1c91 0x4942f288090716))) (q (q (w 0x22bc2c785b50956 0x227c65785951146 0x229c45a85971056 0x50438245e595f6) (w 0x2eaa382c89f0716 0x19cc132883f0456 0x35420f83230eae 0x2f403f8c1f014e)) (q (w 0x5a40158113000e 0x15b436985e502da 0x1d1438f870b0bd6 0x12ac38b871b1a8a) (w 0x163c2da878d0f9a 0x202445785951146 0x16bc6d888a10e0a 0x165c4158883109a)))) (q (q (q (w 0x22d457d88a71166 0xbf417c869281ab 0x10ac1e183b31362 0x228c45780d5085e) (w 0x17ac2ca858f1166 0x229c6d888a10b6a 0x220c42685af15f6 0x35645a85971056)) (q (w 0x26c6a58e1310bd 0x22d4211842b1012 0x368c0578db28647 0x264299820301d6) (w 0x10c418e83290fce 0x22bc1918d790786 0x22b2075c82b116a 0x3ac44f80d515ba))) (q (q (w 0x1e3451f8db11142 0x21342d785eb0b6a 0x163444188a3115e 0x165c41585950b1e) (w 0x2bec453856d116a 0xe5c25540d59166 0x16542c788a3115e 0x2bec453856d116a)) (q (w 0x3a045f540eb8a1a 0x15342fa88ad01d6 0x220c38284171012 0x22d42cb882b113e) (w 0x22cc57d88a70ada 0x352c70989bc81d7 0x26c45a858d0b2e 0x3d4428d43239106)))))) (q (q (q (q (q (w 0x26f451f8e1308c6 0xfa1cbc09b1056 0x10ac62785f709d2 0x34c421886d11b9e) (w 0x2d341cb83c503e6 0x15b445a88a3115e 0x10c201fc3231106 0x7cc1928bf51946)) (q (w 0x50445789bd10be 0x34d42c04323913e 0x2d3419180871f0e 0xc8e45a889f0282) (w 0x25040cd82971365 0x1bb41c4820b12f2 0x14bc645419b8282 0x26f4657852a872f))) (q (q (w 0x16342cb8d4b1056 0x66c450803f0646 0x22d4426889f0282 0x22cc3698311114e) (w 0x2b520cdc3971152 0x21642c0811714e2 0x3db445a80871f0e 0x348410487e68647)) (q (w 0x22d419189bd02fe 0x2b5427480c68647 0x8042f885f7189a 0x352c0c0858d03ce) (w 0xc8c709811f0122 0x107401f8281071e 0x22a42b688b51146 0xc4445388b3072e)))) (q (q (q (w 0x125201fc19b06d6 0x352c068849d1c42 0x4fc70984630122 0x8a445543238622) (w 0x2d3a28dc49508ce 0x9545d940d181a2 0x10dc14788ad0a9b 0x90413a45e580de)) (q (w 0xa34643877b17a6 0x190c5b1427584ba 0xc844508275115a 0x229c451831d0656) (w 0x66c2f286d30622 0x45c4558e4b01a2 0x3e1c441885901da 0x1bc04d8091010e))) (q (q (w 0x4740c040d19166 0x179601f88a084eb 0xbce17984e10cc9 0x84c550885b12c5) (w 0x362415044e18de2 0x67c5b846938cba 0x163c35e85f112d6 0x2952382c5b70ada)) (q (w 0x2a6c576470f8b6e 0xc4445347178c0e 0x1c6e2b9856d1012 0x2eaa392c9db0f9d) (w 0x1ec63c687cd0826 0x1bac4138e791541 0x213e3758984903b 0x31f2110c22113f5))))) (q (q (q (q (w 0x2cfc57583c10efe 0x11942a3477f9cc2 0x305c13982d290bf 0x9ce0a88ddd070a) (w 0x288a19dc3450675 0x31d24edc4ad0cf6 0x92c59a49fb87d2 0x2a3e06682a094e3)) (q (w 0x13147c7858f15fe 0x1c3c5bf89550be2 0x1adc2b881f91706 0x1adc3384add8b6e) (w 0x2dfc3c687cd0b6e 0x1adc30d88a3115e 0x15c445a85950b1e 0x22cc2b885f11166))) (q (q (w 0x32436747cd8b6e 0x220a064c6b71ae6 0x1d1c0af82690512 0x1db42ad804b1066) (w 0x108442c82d905ba 0x2bfc75483cf07e2 0x228c45783ad0732 0x79c450857106d6)) (q (w 0x20ac65788b312aa 0xb6c134828885b3 0x1db43a6874705be 0xa3a134c3f10ed2) (w 0xa2644188b31c96 0x197c12086410cad 0x1d643d386f90e82 0x190c52343998eb6)))) (q (q (q (w 0xe64198828904aa 0x4b40af82690566 0xa8458284210ab6 0x16342c7859505b2) (w 0x1f9c38789550192 0x186c2db81ed03ee 0x228c1b58add0f9a 0x22cc2b888b5115e)) (q (w 0x16545078ebd1106 0x1c3c4aa80c90b1e 0x2b743e681ed1a0a 0xdac45188af0b6e) (w 0x22cc45a85710c36 0x1bc454040c9916e 0x9a41ca838084d3 0xe12144c3e102b2))) (q (q (w 0x156c092828904de 0x15c44aa842107c2 0x139454f85bd116a 0x132430b42899166) (w 0x196c01386cb048e 0x343c0a588590e7a 0xfac1c28f490ea2 0x228c45783e107ca)) (q (w 0x31ca123c6b70caa 0xb66450882b15aa 0x91c1c286af14f1 0x119c33386db07c2) (w 0x195452888fb0c5e 0xa2435b861b1156 0x22d413786450502 0x365445988a10ae2))))))) (q (q (q (q (q (w 0xcc613488a8848f 0x8447c2832b0fcd 0x29421ccc1e7040e 0x17f445585af0caa) (w 0xf3e29786b7040e 0xf941f5868314a1 0x7ac19282a10d9e 0xf3c4158ad505b2)) (q (w 0x91c44183311142 0x1adc30d88a3115e 0x91e4548289116a 0x22a4123836f153d) (w 0x229a064c8b70192 0x32645b80c9008a 0x2024123c01b1169 0x31a442c42898192))) (q (q (w 0xe2456c8c79022e 0xe246b580c91012 0x202414488a1139e 0xe02144c8a90192) (w 0x16dc4aa833187c2 0xc4445a8289114e 0x3244048389116e 0xa2606488090282)) (q (w 0x22d4144801b1141 0x3a6a064c0c91012 0x27843ba8e8f14e2 0xa2613780c9109a) (w 0x9bc064814b0fd9 0x9bc23e8b78879f 0x3dac45346178192 0x22cc2b985711152)))) (q (q (q (w 0x92c0498dd68caf 0xb141e7861710b2 0x229a162c26f109a 0x16bc2af84670ab6) (w 0x202432b80811392 0xa041b582891382 0x9bc3238385024a 0x32442682c5082a)) (q (w 0x322040c0c90cea 0x3e644544289984a 0x39842ad81f90b5e 0xb164598571025a) (w 0x2342d58f83074d 0x80c42c8db30152 0x39643f38caf147e 0x228c4158af9136a))) (q (q (w 0x22cc4538571083a 0x23606480811106 0x14cc3508659126d 0x2a0c3f3831d176a) (w 0x22bc380808d1a42 0x22d432186751146 0x23604088830192 0x1e41208d6f0519)) (q (w 0x11f450882c5011a 0x15c4144846708ea 0x10740648809072a 0x22cc45388830c82) (w 0x2282040c2470102 0x22ac06480811ebe 0x2045df80c88103 0x3a04040c0c9082e))))) (q (w 0x2e8c4e6408d9166 0x9062c68fa28193 0xf8404680c91155 0x1adc04088ad0db6) (w 0x8d916a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17614035657403322253988199937570127876),(2,1491011),(4,548888),(6,14647264289761727758386),(7,9500909268518455898979916481582458147531940610067),(8,1805979735667294212),(12,119860593524869),(13,1040432129505206337),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(20,26598581784941819729223685),(21,396334361072549893),(24,26599319654702568483962885),(28,17047003262),(31,140198000730164),(33,7121204411509360500869),(34,14429446196),(35,562985690770677777),(36,139646433239129),(45,100616455241791),(49,113260906021007),(62,885524789128048197636),(64,15503646772),(69,7674552683927042113669),(70,824241203704610868),(80,14698602646),(82,123708212748441),(85,8707854109071897665669),(90,8117504253867792375965),(93,1393940870750412940617464956141486738279596064),(94,1216014784571498502),(98,123709756727446),(99,2535529008627506978150144409042976),(102,59927746158624),(104,140198001319988),(106,77072600096676006800556072),(108,828746454143139973),(114,62870636581021727692275848),(117,5172254637711985469985041173250080),(120,923325895078453383),(124,1013431975909367965),(131,62870636630565721706995752),(136,127558449922184),(141,720662262310944901),(152,14647106643980540108804),(154,232759326963542596333456113668),(155,1744450652739608897723787269685252),(185,42207532655818064186526375102639046791),(186,170158797638187692177066862232339396919321),(193,216060880781411),(196,1769964135472398363),(201,986374640124461203),(202,999920078253678749),(203,396364599655473159),(204,3246865663697728184328),(205,140198000640052),(209,418865005472260125),(210,418870503634346005),(212,140752589545665),(217,140202833838287),(218,29140346839060),(224,8228238752157111845004),(227,1144037465621446861),(228,454892702778335252),(229,7674638251220450508936),(230,8052334516393199116736533803188228),(231,490930293943975942),(233,14430101654),(242,8052334516393199116736534071681042),(272,869295893421146257),(276,544992186539229222),(277,544996034964398118),(278,299612623073600807260307791879),(279,140200686092433),(280,66526292500535),(285,463926289976598566),(288,995381288079695937),(292,10773348923201055662084),(294,2535563663694092707814497113546774),(295,127008694264004),(296,292766963879616529),(297,11544076420),(301,2150098843603716459575852614696964),(306,10846928735012546469894),(307,10847144907794660253702),(308,15101296833),(313,510086610888233675010369257607),(314,828750302903738504),(316,3247018792682128572423),(317,98531291680769657035685929),(318,1035923583082487942),(319,1035927981531652230),(323,4612140932571314167849),(329,105007051874326),(331,126455716831369),(332,97311141625888),(334,1076469719328677989),(335,311992928795593608199726792726),(336,69827377856572),(344,15053034108739421585474),(346,8117035822322813411369),(348,2150158271677774314969489882955825),(349,104465954168855),(351,1806001728584532012),(355,8295760570141204126053177307054084),(357,12685009052),(358,441403896880578610),(359,12886237208),(360,436884902143926289),(361,102266259734690),(364,7084252354569975529497),(373,4686035980413466574877),(374,1143983578947231797),(377,1941645),(378,10939777048),(384,30239925592079),(386,68726725247027),(391,68009752131199995640807559),(392,14429659188),(394,77077581330138034060402850),(395,571992890495352854),(401,113259966554164),(402,292758717542432797),(403,14610298719827592028177),(408,101167351906367),(413,102266460979345),(416,869296994543485073),(423,4685968444013389815863),(428,391843405895991315),(435,9445602264933595422873),(438,14429659271),(439,1892559),(445,21104030009139818081447655068085469228),(459,17114603673),(460,1013398431206899753),(461,33539064520726),(463,2576165633193566998331438053785625),(464,15053110685878018891839),(467,66498004403236016451911820),(468,68009715035036669172654216),(469,104466222637213),(472,544994935452770372),(480,1012661551713503315652331642900),(489,17047412788),(493,6014201571313411670041),(494,869295895434543254),(495,1013430876867526816),(505,562979092895604761),(507,106115690905654),(509,869299743725289634),(510,106115691282594),(511,1148539963723579554),(520,140200551743650),(521,906210194384796718875747663942),(522,1148522920622260386),(524,1153049061714428077),(528,69827377619015),(529,299608089085106270608508026905),(531,31435871794158843229233184),(534,454896551270432809),(537,4686035993059998187599),(538,571992890495377430),(539,4464575966839121977352),(540,3579060193707361017881),(543,1044953324808372359),(550,80273342496835),(551,544994935452770340),(555,887298196832829572),(556,896305396087570564),(558,178125984538628),(560,1044949476517675141),(565,10939588632),(567,1468220762757849094),(568,1468229558850871302),(577,127008022642823),(578,1035945575865442438),(581,1153061707910340784),(582,468430992672546863),(592,292763116192899092),(593,1576329145255452749),(597,15053020595190753755202),(599,923326993851793540),(601,9408911464060658778288),(602,932334193106534532),(604,4612122915974922108945),(605,986377388634980484),(606,19647332235249081842548777),(607,119860593524899),(609,563007134804615245),(610,436900846807654432),(615,1148540514956050595),(616,1076480171736342663),(618,7932662954979204956185),(619,77379812758010747136770184),(620,1153052362061512901),(621,5172323970514582429235009382842393),(622,2398355985746165424149),(624,15101075508),(631,4095636590559383044100),(634,314470018906910242585411444806),(635,1153051262079860905),(638,391843407506776071),(639,4239536171769933726358021562695837),(641,8818588628804915822788),(642,7637834838364650610821),(653,62871374356193687917461542),(661,689131016531509300),(670,1751951388109856789),(672,66800826271056817103773832),(678,17114652711),(692,14899929223),(701,1157548810567663656),(704,436884902009708561),(707,88859811125191751070040070),(712,4464548965035184226333),(720,123709958086813),(724,1013431426018943123),(726,106115154436265),(736,67792777960636872757392821310898847776),(737,1153061705292783769),(741,986376289861664908),(750,2150170653798176453410861072367660),(754,140200618696756),(768,9445746397716005118112),(772,140203303641295),(773,4501496501875354517541),(783,31738103217549949327040534),(785,314467903286725916983751401494),(789,140203303690447),(794,1071984270166843558),(795,69821590973786142039269398),(805,869295893689606294),(808,544994385696464934),(810,563017030409134125),(815,1639370194458083372),(816,4575283464424686755886),(818,15906472108),(823,7674714813513627435144),(824,13503588686185123004494),(825,1648386740299874350),(833,2211045118801780238390740591689772),(835,1144045712428351662),(836,436884901540003869),(837,3837386691972967055367),(838,1148546011037573282),(840,262474118076966323544475885574),(841,4686036001857030864941),(845,4685909894469522219088),(846,14429773959),(849,554003234286264358),(852,981902929958592674),(862,572007736318550042),(864,8302025738899525206166),(866,563000534513254429),(867,544991084745760809),(890,1751936540138848260),(891,14899962013),(892,1769950938648330244),(893,1787965337157812228),(894,633894820470041541673427067048),(895,1751958533056086060),(896,1823994134176776196),(897,1842008532686258180),(898,2576175541247500678895382127181876),(901,3252489),(902,3318025),(903,572025878663061551),(904,515041393987113531189027283084),(906,3285261),(907,172883715232398104363020297572664717205548),(908,3318031),(909,66526963769396),(911,3252501),(912,1148524020133863584),(913,3318037),(914,13540410107939457957927),(915,7010469897823791005838),(916,3837138962656105013265),(917,3219739),(919,3318043),(920,118207768854673),(922,3318049),(923,3350817),(924,3837386693622905561120),(925,3219749),(926,3252517),(930,3252519),(931,3285287),(933,3350823),(934,1769972931565568044),(935,14352044320389790793794),(936,1783483730447679532),(937,14499618272979467206722),(938,1819512527466643500),(939,1842030525603495980),(942,3285297),(944,3350833),(946,307041168638452088749129244700),(947,4685909894469522219040),(952,3350847),(953,31435318328795581733175303),(955,292768063391211537),(956,3252549),(957,495452590638030889),(958,3318085),(959,1785067469660319174095434340835346),(960,887265758219149348),(962,3252551),(963,3318087),(965,106113812078632),(966,14942340130748496445506),(967,14610298737421724516418),(968,1824007332880343058),(969,1787978535861379090),(970,1801489334743490578),(974,3318097),(975,563007134804353069),(976,1837518131762454546),(977,3837386686477556441095),(978,217897396588593041962602536982),(980,262472305979671133941301526556),(982,551278537853695001747594760707140239958037),(984,1405111662285900627643193701845583060707852332),(986,3318111),(987,11745403012),(988,80273342496875),(989,756685010740740136),(991,80273342496868),(997,864771401797632064),(1000,80273342496892),(1001,1143994578694602878),(1002,963850593599782998),(1003,819735405523927094),(1004,1035908187637710950),(1005,684627416702812184),(1008,1148544912331382946),(1009,657604719426961424),(1015,3984965149811403989012),(1020,14462814842529937571886),(1025,126451958226985),(1031,75324599894032),(1032,1008886589873487968),(1038,140202833346612),(1042,657600871001948200),(1043,140752589529248),(1049,106115154387079),(1055,68726724984891),(1059,118210788761747),(1061,454893802491289620),(1063,140202833854684),(1065,4464575992129231691817),(1067,38387859321730061237231641),(1068,80273342496820),(1069,123708817023136),(1070,3984965149812410720297),(1071,120960037585029),(1073,178128199131145),(1075,968380035038994585),(1077,3911173669917072728105),(1079,463926290647785513),(1080,32039854985043497856811012),(1081,112713096470681),(1082,4095641094161963606038),(1083,454892702778163205),(1085,3837386660635610390535),(1087,463901001746030614),(1093,3837377668281373466665),(1099,828762946817474612),(1106,127008693756039),(1112,3726535066004918345748),(1117,968375085693083783),(1118,85766269542453),(1124,11327819770378119439552339745835395582526547443718),(1129,2150098844208105591415719610859524),(1135,454899300049461268),(1140,2150098844208105591415721020260358),(1142,119860593524856),(1144,7268841412844082880644),(1146,824242854582845560),(1147,299611715862578624195939508249),(1148,127558449938628),(1150,1148541615004549255),(1152,80273342496888),(1154,2990417),(1156,9408668240540165488790),(1161,127008694124740),(1168,12953510041),(1172,1153045214430232721),(1174,70126220825214540153864254),(1184,9408708772936409096342),(1186,1148524020133732502),(1188,563017027993190445),(1192,8265105215405815439414),(1193,3800466176732373336143),(1194,69827377741886),(1195,140754602958993),(1196,13503588675189469765710),(1197,17114521807),(1198,4464575975085928947734),(1199,4612122919274195558432),(1200,1416241616446957777358985134688689933623803908),(1201,123710025072692),(1202,423386749323337750),(1203,34088551882774),(1204,140753461649553),(1205,69827377725500),(1206,84122774044758),(1207,123709488226454),(1208,270246217769000985),(1209,373834506756661273),(1210,88519008321600),(1211,1013411081497002120),(1212,869295893421146248),(1213,495453140528439366),(1214,55616233081574214498517032),(1215,88518739886144),(1216,262472306053458114634320543810),(1217,833250051756654632),(1218,140752589668572),(1219,9408852909568585900185),(1220,4464548966684452061216),(1221,572010484896292931),(1222,123709756670105),(1223,140200082071702),(1224,833201119059836952),(1225,77075810226458299862294551),(1226,15503909014),(1227,833231906056503320),(1228,15101255830),(1229,4685968442364189663254),(1230,968383332164452484),(1231,17114521735),(1232,572024229194113079),(1233,1035951067718557792),(1234,864779649409351708),(1235,6789090952340602093596),(1236,120960037658771),(1237,140752589652128),(1238,30240126828564),(1239,633895425486290574619592925254),(1240,262470492037476332793191841836),(1241,9445881489759491457177),(1243,292763116058705949),(1244,756688860038086696),(1245,17114521753),(1246,689133215487000604),(1247,84122639171612),(1249,127557107761288),(1250,4523522098103314726173180129493044),(1251,13758603411),(1253,552184129227933907992196128820),(1256,725165861937872960),(1257,98531513050719486512644174),(1258,1013396238090027144),(1259,69825498669118),(1260,7010483406423381401742),(1261,1153061707910349007),(1262,869295895434592406),(1263,14429986868),(1265,999920078253432979),(1266,1013431976714281105),(1267,4685909891719199383577),(1268,101166009729078),(1269,17114521793),(1270,4464548966684451979286),(1271,106114214731911),(1272,563017030140600349),(1273,32989040254996),(1274,454896551270359060),(1275,13758603412),(1276,468396903785209861),(1277,4685909879624235933725),(1278,571992890495352870),(1279,828750302903738501),(1280,633902376256387104909458383001),(1281,628941247698974383220416757902),(1282,15570935944),(1283,441397847553171511),(1284,34088551882790),(1285,562979093835186205),(1286,68725651243059),(1287,274854729019115366590001463342),(1288,396364600662237203),(1289,563017030140698653),(1290,32989040255012),(1291,554002134774620196),(1292,4685909892270431813702),(1293,3837377660034230853670),(1294,571992890495377446),(1295,77378373727311666691178653),(1296,1153052362061512877),(1297,1153052362061512908),(1298,562985691106377760),(1299,4685909891719534927897),(1300,9445602261634255175837),(1301,7932991712801985863688),(1302,1153052362061250732),(1303,9408839379524223475862),(1304,103912238432348),(1305,3579064689608527888401),(1306,968361891083747464),(1307,563017029805252677),(1308,468430989786751023),(1309,633895426334917409938041225373),(1310,14899929111),(1311,17114554525),(1312,69825297104947),(1313,3247018815225137127449),(1314,15089828501747556081668),(1315,574474000446755190729370959959),(1316,140203706245310),(1317,7895855029175781105673),(1318,3246874677494522519559),(1319,671084725137514518),(1320,38387896237737305700835372),(1321,30240126844950),(1322,69827377741871),(1323,9683429698535198318474645002675892569377127677956),(1324,3246865665346995552261),(1325,990895282853224595),(1326,62870636653085369849487502),(1327,563000534983155732),(1328,572025878662783005),(1329,9371909852130196578344),(1330,86321730322579),(1331,123709890871416),(1332,8523260544995784310824),(1333,1013411083510292616),(1334,67623992074260),(1335,8117553784115428565140),(1337,999887088206897294),(1338,981899631557484596),(1339,77378373727308368156295325),(1341,8191210155471317213326),(1342,553994437119369286),(1343,140200082071705),(1345,562985690770677785),(1346,828762947891437631),(1347,2576165632589140982024365513433113),(1348,1148531716178313370),(1349,936844940499099784),(1350,123708347285640),(1351,4686035980413802225696),(1352,1153027619828285597),(1353,127008694296791),(1354,118210789040275),(1355,869298643609600157),(1356,17282012711237326575327518455906025508),(1357,314470321470415540720478142508),(1358,31434395847454166983286789),(1359,123709890871348),(1360,1153045214564450356),(1361,3579064680812099280904),(1362,1153045214564835488),(1363,1153045214095081665),(1364,140752589643936),(1365,69520245219352135804977305),(1366,118780872779649556926545964),(1367,828750302635278469),(1368,13154099221),(1369,8781474434586324025489),(1370,77378373745326616365777056),(1371,1040435979876753583),(1372,896308142047813730),(1373,1148524020201087142),(1374,8117414171977224265876),(1375,936845490254913671),(1376,118210050556051),(1377,33539064520742),(1378,1071978770998018193),(1379,127008694124680),(1380,69827377872958),(1381,127008693616775),(1382,84122707067025),(1383,1153061707238965410),(1384,4685909892270431789088),(1385,70124449775646732236947588),(1386,85770296107069),(1387,4464503909243540373512),(1389,144296838723706290810587421937615168020501),(1390,21104030033899525561492944442559479833),(1391,3579064680812233498632),(1392,4612172464368527310884),(1393,2150190453584585897409895756611588),(1394,14647012062339038109700),(1395,2150153315383665639958275946651654),(1396,119860593524836),(1397,26599172247387013847777286),(1398,38387896273771601955930159),(1399,468400752277233669),(1400,47832917008403),(1401,34088551653395),(1402,4685909893919765954589),(1403,3247018808627530489881),(1404,19949194611137382822494212),(1405,14429167668),(1406,1040449724644516002),(1407,2576175533086661015109635825705014),(1408,463926291654434857),(1409,122609976574072),(1410,423386749323124755),(1411,981897982156210240),(1412,69822679752751),(1413,14765555733),(1414,1144034165945630846),(1415,7674638256169058181253),(1416,1148524020469465248),(1417,562985691240636452),(1418,15101075613),(1419,9371914363979785339006),(1420,876604),(1421,6936696433976968110220),(1422,38085074315869460290191404),(1423,8389484636),(1424,1761415),(1425,563003834994483255),(1426,118211393142934),(1427,68725651243067),(1428,968361891083747463),(1429,7674638254519052542072),(1430,118207634505848),(1431,69827176046639),(1432,9445881489759759892637),(1433,123709488234653),(1435,32038895664264827462058000),(1436,3984965149810598518789),(1437,32039854998555396720312336),(1438,15503966423),(1439,342311506240749574),(1440,58830852235300),(1441,122060220711095),(1442,292764215503224854),(1443,31434100677034289236590628),(1444,3579060193705750372372),(1445,549493036112338997),(1446,68725651284027),(1447,120960306020489),(1448,1148524020469465245),(1449,9445602264933595324561),(1450,11053788212023593901830770188056120536301184368644),(1451,486445391383175204),(1452,31435871780665638412476448),(1453,224305472905220),(1454,3837377684772437008389),(1455,68726724976693),(1456,15503909030),(1457,9408884439712974512304),(1458,486445941273698372),(1459,436884902009765913),(1460,184724061036560),(1461,77380661164111953510400169),(1462,468429892825489444),(1463,8523702366),(1464,314474552821482679559315161116),(1465,69825297129531),(1466,141295700901952),(1467,119687567144360528807575596),(1468,140203236311206),(1469,468430992873545735),(1470,1044943978355630216),(1471,4686022487208985485344),(1472,262472003489930288054682533909),(1473,572025876515348512),(1474,37782953708079925550268453),(1475,584377824726676274136057512110),(1476,108312969494662),(1477,144297005627654915935194551739055584886788),(1478,311992929976338370547801489474),(1479,140203236507838),(1480,17114521750),(1481,3837377657284981891077),(1482,1010197459362812227416389943362),(1483,968375087236694163),(1484,127008022667411),(1485,572024229395554366),(1486,4021858607171692167176),(1487,101553347930358699658575888),(1488,968356942811529316),(1491,140754602934465),(1492,17114579137),(1493,269902968788186869195566759980),(1494,4095636594410358423596),(1495,292768064196575261),(1496,127558852305022),(1497,17114652838),(1498,14905446628855839596585),(1499,571992890025566240),(1500,17114456257),(1501,981902380337037398),(1502,38085074311363111413989420),(1504,118210789040263),(1505,14429905031),(1506,140202162053240),(1507,824242854582845526),(1508,21103644601263457654040081686669410348),(1509,968386083359326328),(1510,3579064689608527872017),(1511,468430992873914404),(1512,1153027620231151761),(1514,110016935620930912435929147),(1515,1044962121573073032),(1516,14499438108649850052614),(1517,14631444600),(1518,21103644531929143198848045331077283846),(1519,1148541615004549240),(1520,122408425186410819356295234),(1521,119688342092277903713206338),(1522,15503843494),(1523,8154032891064518107168),(1524,968380035106021512),(1525,3837386686477556654159),(1526,1044962121035686024),(1527,69825297096763),(1528,4612122919274195189789),(1529,106115355779234),(1530,562985691710226461),(1531,1761487),(1532,262473513614020486333089488917),(1533,2150098843603716468584700197396484),(1534,127557309087877),(1536,828750302635163781),(1537,936857587298787463),(1538,69827377872990),(1539,105016045478050),(1540,47832447107091),(1541,66498484090639526938181777),(1542,140754602672303),(1543,936844940499099788),(1544,3246874684091592286213),(1545,123709890871459),(1546,463906499438460975),(1547,510088727061914898414886371472),(1548,144296838723706290810476723457673614475268),(1549,468430992672694351),(1551,562985690569318417),(1552,140752589668557),(1553,140202431144134),(1554,17114652870),(1555,68725651431484),(1556,563017030878896181),(1557,140752589545632),(1558,1035950524204638342),(1559,756688860172288040),(1560,7895909108658213396501),(1561,7932969247039242313876),(1562,1148544911525945506),(1563,963856092365504533),(1564,64985961599428849659052072),(1565,1067410293204492356),(1566,122060220588185),(1567,7010550965915685666961),(1568,118210789040281),(1569,828750302635163783),(1570,101165338599559),(1571,828750302635262087),(1572,824251100920053800),(1573,2150098844208105591414070947512326),(1574,4612122917624928198688),(1575,563000535318634528),(1576,140752589668512),(1577,1148536115432972441),(1578,3468384250457051414553),(1579,562985691710398496),(1580,562985691106394148),(1581,7563957791726800871560),(1582,123709958095008),(1583,3246865665347264126998),(1584,3579064696205866115094),(1585,3579064702802667421716),(1586,1153061707239112879),(1587,67074706038837),(1588,828762947488784519),(1589,562980193548083220),(1590,8523364110746998505560),(1591,562979093835128857),(1592,14765236357),(1594,436884902144081949),(1595,2576175536713881254364135654137900),(1596,7121267459154894831764),(1597,1013431976714690720),(1598,178125984538633),(1599,7084369467407848358036),(1600,5963285946135070703064830202789928),(1601,1153061707440578750),(1602,15101173908),(1603,4464575992130506661895),(1604,66524950208553),(1605,140202833739929),(1606,32947139744644019507281964),(1607,463926291520200745),(1608,1013431975908999325),(1609,8302039256846172422268),(1610,118210453495974),(1611,7181353014),(1612,562985691710201881),(1613,140754602811582),(1614,121509860581509),(1615,562980193548083225),(1616,292768063391268881),(1617,2555846072995808093765112258986025),(1618,123708816695429),(1619,118210453504183),(1620,999917328669024391),(1621,752158319288533062),(1622,127008492937351),(1623,12282208403),(1624,17114603677),(1625,4685936901221664596009),(1626,38388006918186353922916405),(1627,4686035998007800373303),(1628,3468384250457051414550),(1629,123709823770784),(1630,144296838723723621971026709771024144056324),(1631,1153061706366836926),(1632,968374535467376775),(1633,571992890830938160),(1634,36573806496007914122453017),(1635,68723436593188),(1636,3579060193706555678737),(1637,2576128490155799620174094440783916),(1638,292763115588919313),(1639,727940178971584252433408524294),(1640,981897982155882520),(1641,8302016736099391078502),(1642,4464548966684787662880),(1643,170161456337575601869779096912309474443270),(1645,62266801009150399167463567),(1646,1000287590675154024491852832804),(1647,563017029805056045),(1648,14610384306913283522592),(1649,563000534513369133),(1650,3247018815224130453511),(1651,238715522013962260),(1652,2150187986168168853756142850523212),(1653,8301904129062719258757),(1654,3579091737048506376209),(1655,27204004155144888637243396),(1656,140754603008190),(1657,4464503896599156670484),(1658,8301827550826086908040),(1659,1008890439305035872),(1660,84122438541432),(1661,7010555477762455486575),(1662,9445746397714998100125),(1663,1801492083522560018),(1664,262470492332655769768214151186),(1665,69826371084375),(1666,572025879535558743),(1667,8523125425466923597956),(1668,101167352086678),(1669,9408884439711967740076),(1670,29139474259987),(1671,2576128491667288936085707345477676),(1672,707149264137011320),(1673,1013431426019033128),(1674,70126220505421030774726681),(1675,252559716987521837668862312452),(1676,1035927977974374454),(1677,307041169708493860410606764060),(1678,262463237744553761983627837444),(1679,126452159684713),(1680,562985690300915729),(1681,4612122903329531928601),(1682,19948751844240868136501252),(1683,2028404386586195586886435954900998),(1684,262460819745340580137078677510),(1685,1008926177124515936),(1686,262470492037476332790507159556),(1688,4612122919274195460125),(1689,4686017983609291030598),(1691,1148545463832289456),(1692,572013781216305199),(1693,122060220588179),(1694,1153061707239137463),(1695,103912372674668),(1696,8744747577974843482260),(1697,8560158545545971155108),(1698,119687567288493311217205314),(1700,6789122479188066992252),(1701,14765203589),(1702,1153045214564720793),(1703,120960239321221),(1704,391847256133115929),(1705,17614096554156082120614521895129235460),(1706,549493036447842323),(1707,5645383810372063952950),(1708,572025878663061566),(1709,262474421489161483201370275844),(1710,106113677393944),(1711,968375087236694169),(1712,869283249036984348),(1713,2804215876716876439558),(1714,828750302635278483),(1715,9408852910117402279988),(1716,828750302635253896),(1718,3800484172986658979881),(1719,104465954168871),(1720,572024229798355023),(1721,69827377856604),(1722,855785096552431751),(1723,3247018800378709876743),(1724,14905446628856175190060),(1725,423386749323370515),(1726,17614218290707897049534109230584750124),(1727,981897982156128310),(1728,123709957873817),(1729,968375085223272584),(1730,4685909879623900332057),(1731,4612122919274195165209),(1733,9445746397715199426717),(1734,8302034753246813429788),(1735,574473998380409084658464571447),(1736,62870046285209169761992837),(1737,119860593524860),(1739,262474118076930293647676858374),(1740,8117414157133615939717),(1741,292768063860973585),(1742,140203236532443),(1743,14905541226988472623148),(1744,1153061708313141438),(1746,15101255863),(1747,1153061708313141311),(1748,2150190453584401461496005454520324),(1750,698236568946338024480699547666),(1751,106113677393948),(1752,9408839382823362379933),(1753,119860593524788),(1754,981897982156013608),(1755,572025875844210733),(1756,563009333223759925),(1757,67623992074276),(1758,64985740238497216365363254),(1759,9445881511203122577612),(1760,14905446628856040955950),(1761,6198808639032118452264),(1762,563000534983155748),(1763,88520954478620),(1764,88520953921552),(1765,756693258352263196),(1766,8486511133004046704681),(1767,68725852823612),(1768,3246771085906328821767),(1769,8264848494286016135264),(1772,172884213550897370840120766603511359553580),(1773,8265109703064537825376),(1774,105015642783906),(1775,69827377635407),(1776,981897982155915292),(1777,1153052361591488681),(1778,454899300049502253),(1779,549698878387692531539994853516),(1780,10847144930335655264275),(1781,15100780677),(1782,869294794445946934),(1783,633894821650741259777816928425),(1784,490925348289396781),(1785,141302344679488),(1786,572024227247915055),(1787,1013411083510292628),(1788,100615448461432),(1789,648586522572103705),(1790,9445602264932320280729),(1791,84122774044792),(1792,3247018800379179769876),(1793,123710025072760),(1794,140202699489400),(1795,84122774044726),(1796,144296839149656702550584573363150118862852),(1797,689133765109252196),(1798,8264789916149140955165),(1799,8191210140627708829838),(1800,140754602909886),(1801,84122774044724),(1802,123709488226439),(1803,572024227046481959),(1804,77077581158981454863286429),(1805,31435797993673398306627605),(1806,8560325195776425787526),(1807,4706090994732200541057700115832854),(1809,3837386691973973352455),(1810,1035927981732978822),(1811,262463237633904823839481896966),(1812,38085074315869460290175015),(1813,981893583572369541),(1814,171519926963825246001728762837231802195990),(1815,1013429776953213048),(1816,304930057332491587581295972818287269576839),(1819,106115154387107),(1820,486445391383273513),(1821,17614360195764928077432756408097587204),(1823,123615875086315979421130761),(1824,824253300950188182),(1825,26598581879519061104295941),(1826,307041168638461097597651427356),(1827,864775251229179968),(1830,1044941227764768921),(1831,544755883902032456779906056312),(1833,571992890830938144),(1834,2576168108166656024956687278940204),(1835,3579091737048439324689),(1837,2150098845719558045365482201071620),(1838,9408843893572164190248),(1839,2576128490155799620174094575067180),(1840,3247018792682598375431),(1841,2150158270771006118239079124811820),(1842,562979093835259945),(1844,6752215479142052896888),(1846,3246919706893256671252),(1847,8191340761509778399382),(1848,238718270792957957),(1849,1153061707440578720),(1851,126451891085411),(1853,126455112474729),(1855,1144040757646008425),(1856,126451958226996),(1857,127558852304982),(1859,1035911485299957784),(1860,702628069370552348),(1861,126454776930409),(1862,9408668240540165521570),(1865,3247018787734326247443),(1866,2150185501824687082370019671310342),(1867,123709756727431),(1868,122106193731489567527501856),(1870,10847144912193109417993),(1871,1013430876330262673),(1872,127005875118215),(1874,123709823656081),(1875,122105418783588687511167017),(1877,8191286718314249896081),(1878,65965089389670053909351535265074847765),(1880,6752256010983574044704),(1882,28715272128123324644622344),(1885,257522057164262550919165714437),(1887,32989308690452),(1888,2576118587844780141161545656901636),(1889,299612320325443395514253123604),(1892,707147064107106424),(1893,4685864843627626668057),(1894,292763115857379348),(1895,36573585135079029607907335),(1896,1013415480079679516),(1897,574474000446768701528253071447),(1898,436884902144081945),(1899,65894058146399393546289284),(1900,122106193731489567527477280),(1901,1137457798975235725733048091280235451706916868),(1902,423388398658183190),(1903,572007186361409558),(1904,14314799515183727394820),(1905,1033125766064871882756),(1906,571987392802971689),(1908,1008890439170834528),(1909,7674566190327542120583),(1910,262463237855265752723526688774),(1911,454896551404675113),(1912,454892702778236933),(1913,31435797894589808457883654),(1914,29319698144455138075713561),(1915,792726454291169416),(1916,15503483006),(1917,106114214838425),(1919,3800421122591875735577),(1920,7084369465202650300469),(1921,32038895664264827327799312),(1922,7268503610982702424105),(1925,702645114888167556),(1927,8191250689517230932103),(1928,122106193731488467680346156),(1929,67294276875113889915846157713799266308),(1931,571992889958408224),(1932,17614096561584327188230039128256880646),(1933,1008926177124458592),(1935,1010196854899879905402200621122),(1936,1044949475913834641),(1937,77378373754333265394868369),(1939,3246865670295267778565),(1940,17614035662355989179312936250324959236),(1941,1062977069368344687),(1942,120959433679001),(1943,981899629007347752),(1945,1365185175439622160390),(1946,544749234625507592137553805444),(1948,15089733919008555704326),(1951,574473998380409084658464596023),(1952,1035933475532513344),(1953,1013402285940146216),(1954,468430990323638319),(1955,127557309071495),(1957,4464503909244010176532),(1960,14631444613),(1961,3800452665933490757639),(1962,1033125767164584837124),(1963,2150185501824244315472405742198790),(1964,69825297080375),(1965,127008022913177),(1966,140202833797318),(1967,140203236270263),(1968,12885925995),(1969,1572971),(1970,58830851842089),(1971,123709756670112),(1974,101165338640517),(1976,4058752127208975163439),(1977,9445881507354026451127),(1978,14899929295),(1979,15101255887),(1980,7932987261437885997188),(1981,21104029996757999467943174895263260718),(1982,67793163348703774077333719437120110609),(1988,828750302635261968),(1990,4612122919274195165201),(1993,968374535534575763),(1995,8191322731717166416004),(1996,140203236532446),(1998,292766963879583761),(1999,572024230267854903),(2002,89618586804285),(2003,269902968640626434001976442908),(2004,15503482966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2517491 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32664882410bf9 0x83410382d91011 0x10744aa85af0192 0x195445540c9916a) (w 0x25ac2c985991792 0x228c457882b15aa 0x9ca120c8b50d6e 0x258c22f80f1016a)) (q (w 0x31c464886c110b2 0x9042d38caf040e 0x14bc06483e10dae 0x2134046866b0cd2) (w 0x14aa046c081115a 0x20ac10089bd0236 0x2024123ccaf0483 0x22bc451836b15ba))) (q (q (w 0x229c2db8d311056 0x22cc02288b50e36 0x9cc04688a884e7 0x25aa139c141011b) (w 0x20ac56a8e6d1562 0x15c445a84631bd6 0x216402288a71166 0x9cc40481510296)) (q (w 0x2022139c08d024a 0x9cc4548add0282 0x11445388b5011a 0x22cc1b588a3115e) (w 0x91e123882a811b 0x23445b836b0335 0x5545c842739012 0xa041ca88968513)))) (q (q (q (w 0x22d40ac84db058b 0x22a445b88b3083a 0x10740ac82c485b3 0x354162c08d04e6) (w 0x22dc13982d90bd2 0x35216cc8a9011a 0xb1407540d58bd2 0x7e41b582d90be2)) (q (w 0x22a413988b30e36 0x3a075c08d116e 0x44c29c88ab1d02 0x22cc45681690056) (w 0x31e06385f6801f 0x3642089c597078a 0x36cc3f380c30406 0x3d443a784c10972))) (q (q (w 0x20ac0078a3f0e3a 0x228c45785b50226 0x7e40b6806f189a 0x3e459871b116a) (w 0x2c147a98d3115f1 0xac0b48859001e 0x3ac09281510296 0x228c45a8289114e)) (q (w 0x23445b8081115a 0x9cc0fc88b30e36 0x79c40e400f9152 0xf8437586e481d7) (w 0x169c56a80eb0856 0x23445b88b5109e 0x23445b85d5001e 0x131c365400f801e))))) (q (q (q (q (w 0x34f2046c5950bde 0x277c45340eb8dda 0x3c4ef88a084e7 0x16dc07588b6858b) (w 0x16bc16288a705b3 0x165c38d81e70be2 0x2284102882b116a 0x91a162c8b3001e)) (q (w 0x14cc55f42478282 0x2f3c45543cf869a 0x7dc5e6877f0066 0x220c31f83cf0fce) (w 0x228c01388591066 0x3c4508081115a 0x32bc2ca88b30e36 0x165c12388091056))) (q (q (w 0x3c44e2452b916a 0x2f3429287e70bd3 0x1c8451f88831b66 0x1aac6b888b71752) (w 0x2be4255855509ca 0x2c1429587031ab6 0x22b445188af1ea6 0x1c6c00788a10102)) (q (w 0x16542c682c51166 0x91c404882b0b1e 0x22da040c8b50b2e 0x2042d785b71752) (w 0xb62040c00f1142 0x91e00788a10b5e 0xb6600780eb1141 0x234367870515fd)))) (q (q (q (w 0x228c4578ddf0d6e 0x17bc45a800f06d6 0x17a2295c8b30e36 0x7dc41587e70b56) (w 0x36cc0cd880903da 0x1bb45dc82d91c22 0x17bc286852b116e 0xdac04082470be2)) (q (w 0x228420188b30e36 0x228413982c5001e 0xa5c1be4081801e 0xe240a089770892) (w 0x1384450419b8806 0x3e04088a9001e 0x36ca040c3e70dfd 0x1bb442687e11c22))) (q (q (w 0x146a123c40b1772 0x2024292845f01a2 0x16bc2ed8cc51b66 0x9743bd86670dce) (w 0x2ee42058247115a 0x229c007889f1166 0x220c45586ed13be 0x2de445640d1916e)) (q (w 0x95412e8467048f 0xac57c8c091422 0x229c573812f19e6 0x20240fc84d5149a) (w 0x22dc06888a10bca 0x22cc38d88a3115e 0x3c441889f1152 0x33142108a0e81a3)))))) (q (q (q (q (q (w 0x341438785b7144e 0x283c12e823a84e7 0x2994120423b9996 0x1a6c2cb882b137e) (w 0x8ec27284eb0646 0x228c45782731012 0x2344aa8d050e1e 0x227c02288a70b6e)) (q (w 0x22cc38d86b7001e 0x229c65b87051156 0x22cc007889f008a 0x22a40688883115e) (w 0x345440440d1916a 0x384a11dc00f113e 0x82c4bc82ad0086 0x34411d838d0136))) (q (q (w 0x227c38d8f3f1142 0x11445388b3001e 0x3cfc45083491152 0x22cc38d800f113e) (w 0x19244548045114e 0x118c3db404381a2 0x3bec1568e1d04fe 0x3c1a4838d13de)) (q (w 0x32e211dc09b0c92 0x2024097861f150e 0x1c6c02188ad0476 0x32dc45085b701a2) (w 0x22a445a8045114e 0x10e459800f113e 0x283a022c52114e9 0x1bb46fe423b8b1e)))) (q (q (q (w 0x9ce37685c28483 0xa5e0688043116e 0xfe021803f116d 0x91a14bc2971142) (w 0x156c12a846708d2 0xa5c404812f18aa 0x1c6c007889f0b6a 0x22a44598043116e)) (q (w 0x22846d8882a848f 0xb1626d8101052f 0xa04451884d1a4a 0x5a402188b701a2) (w 0x65c2f885af0056 0x1c6c404812f02da 0x22d4007889f1152 0xb1438142d99166))) (q (q (w 0x65c16c85110956 0x5b40b4802b0b5e 0x22bc42685f1189a 0x22dc06882811146) (w 0x202409782470086 0x3c44f88a90e36 0x5d2123c8b3116a 0x91c2f681f903da)) (q (w 0x22a438d8809115e 0x22cc45a800f113e 0x7e40f6829682eb 0x5d42f785f70b5e) (w 0x10c45b80d1109a 0x22cc454871b1012 0x1144e58db282eb 0x22843f38bb91b62))))) (q (q (q (q (w 0x22a442681f903ee 0x22dc51f880901a2 0x3546bd40458086 0x5a4015819715f2) (w 0x165c415804502da 0x228c404812f02ea 0xa0438d800f113e 0x22d402188b701a2)) (q (w 0x44a022c8a91166 0xfc02240d583e6 0xfc13988a0807f 0x11402188b701a2) (w 0x2bec26d88b4807f 0x10c45b80d10502 0x2284459803f114e 0x229c4ef88091152))) (q (q (w 0xfc4538311007e 0xfc106881d007f 0xfc29780c88087 0x116007889f07d2) (w 0x10e4508043116e 0xfa022c0451141 0xe6455040c99b4e 0x22dc375803f0baa)) (q (w 0x228401f8883008a 0x25ec233856081a3 0x199c45988ab1d02 0x5d6456803f0b9a) (w 0x140c4c2845f1acd 0x5d454f852f0c92 0xfc37580d10cf6 0xc746cd87e682eb)))) (q (q (q (w 0x10c4048de312d2 0xfc37580c901a2 0xf4c064c8a102ea 0x5d643a8af681a3) (w 0x15c409788b51592 0x3c44f88b3114e 0x32445b83e901a2 0x3c450889f115a)) (q (w 0x3e62007c0431012 0x11445b80438baa 0xfa007c03f001e 0x2a7a022c00f04d2) (w 0xfc00786f10352 0x81c648400f808a 0x11612b8b46807f 0x1122064c5d10c01))) (q (q (w 0x10da068c3891556 0x65e18e834d1496 0x91e2cf85c7130d 0x95e29786430629) (w 0x28da139c52f1bdd 0x30dc4f942978992 0x5644308a97001e 0x17445dd42c5875a)) (q (w 0x14745dd42d98b8e 0x209c2ff86030b3e 0xc560938c188623 0xc8e74b8e15003d) (w 0x255a01ac03510e1 0x2541c743998dde 0x2dda1e9c17902f6 0x1c8c0878af107ce))))))) (q (q (q (q (q (q (w 0xcc124873f0e7a 0x135676781348993 0x1efa26dc13f1c15 0x6341698ae91c62) (w 0x1c9c0f1818f0322 0x2b426d820310d2 0x3f43df44e1815e 0x2ba2281c1db017e)) (q (w 0x2bc06181d70dee 0x32bc0a887be8a37 0xc6c12a8c548a57 0x236454b83d50682) (w 0xf562b7886913ce 0x34145748a3f1265 0x2ba22e1c6670a0e 0x17a651f85e58bc6))) (q (q (w 0x16bc49885c307a9 0x136c40b85e91266 0x146c0f0852b1186 0x80c05481b70a06) (w 0x2ba21eac0af035e 0x1efa2e1c5c90ba6 0x24342f6c153029a 0x7842e1891b07aa)) (q (w 0x2bc10185030a36 0x6de0d781b70152 0xf562ef85d915d1 0x2434281ccb71261) (w 0x146e2e1891b07aa 0x3b5448d85311921 0x136c40b88d9075a 0x24cc060851b03ba)))) (q (q (q (w 0xe9446c88c30836 0xf841fe8ddd0822 0x80c43481af036e 0x6de05480af015a) (w 0x1b406ec0dd0a15 0x78c24083130632 0x1efc0c88153003e 0x2a41018a5b037a)) (q (w 0x2bc1ea80c1036e 0x6c42f681dc874b 0x2bc10183d5074a 0x230a1d2c0c10152) (w 0x14ac499841b996e 0x2ba448d81dd1512 0x168c2d381b11262 0xd3c18e8cfa8363))) (q (q (w 0xc3c074434f9b0a 0x37c285430f8a3e 0xd3c49986850636 0x205c461830f1236) (w 0x14ac02e806900ce 0x1efc00f81d109b6 0x80c06081b114b6 0x64405780a9036e)) (q (w 0x37603080dc80d3 0x37403684f901d1 0x78c1898319061a 0x1efc0c8801f00d2) (w 0x80c0d88a5b037a 0x3040db80a9015e 0x230a034c3a5121a 0x13842958817069e))))) (q (q (q (q (w 0x80c186830b02e6 0x24cc48680c10152 0x168c537406d9236 0x17c559841a81bb) (w 0x1b407440db81b6 0x2434060893101b6 0x246c2f48933074a 0x2ba427d85070b86)) (q (w 0x2bc10181b701ba 0x140c461406d80d2 0x246c03687bf195e 0x1a42f485c31266) (w 0x2a405783a5121a 0x10442f181e080d3 0x24345608ba080db 0x7746ee88c3196e))) (q (q (w 0x36e0c7886914f6 0x37e4348ddd0835 0x37c0ed852b0835 0x24cc06d83d5121a) (w 0x169c498891b00da 0x1a4169818f037a 0x30c05480ad10d2 0x80c0db80dd15d2)) (q (w 0x15bc62a4069815e 0x230c0ed84db102e 0x17c3df8caf031a 0xd04074831b04aa) (w 0x246c48683ab05a6 0x170c1ea850709f6 0x2ba406180a90b5e 0x2bc10181b701ba)))) (q (q (q (w 0x2b403488d907fa 0x13fc074406d90d2 0x6343df805d00ce 0x29ec0f081e30682) (w 0x1a446c83fd00da 0x21a406e8ae90186 0x2a405780ad0406 0xa9c1c94069836e)) (q (w 0x39422384410d2e 0x1740568253036e 0x47421a88d900ce 0x17a4499852b1186) (w 0x7840ed8125001e 0x2a408c87bf017e 0x2bc03481ad0406 0x230c21a88d9069a))) (q (q (w 0x17a4092852b1266 0x2bc10181e103b6 0x1efc05f800f035a 0x1b605480690232) (w 0x80c0ee812512cd 0x1efc05f800f035a 0xf8405480690232 0x21a40368ddd1186)) (q (w 0x3b2c48640a9815a 0x230c49980a907aa 0xff46ee841111b2 0x47440b800f00da) (w 0x2bc056886900d2 0x6bc61f8a9680d3 0x28fc574406d8406 0x25ac49985ab0153)))))) (q (q (q (q (q (w 0x6ec1d6858d1262 0x80c06181190372 0x2ba2056c18d00d2 0x161407384d309f6) (w 0x21a40dc81bb180e 0x80c05681dd0232 0x16a2056c18d00d2 0x101c54b40db8a3e)) (q (w 0x23640fc816c81bf 0x36c48d856f01be 0x243407080e700de 0x2c6c40b8de70376) (w 0x7540ec80f7029a 0x21a4056812509b6 0x2b60c680690406 0x2a206dc5850bc9))) (q (q (w 0x80c06d81e10186 0x3b52054c9330b56 0xfa405440db875a 0x174c0f040a981b6) (w 0x2a448d85a90186 0x3dc40b88c30376 0x1a410184db0296 0x2ba2054c0ad031a)) (q (w 0x30c0ef85850b56 0x36e101818d03b6 0x2a406d81190375 0x2b40c680690406) (w 0x16142698ae88153 0x39c07b84fb0376 0x30419b81e103b6 0x21a405488d9152e)))) (q (q (q (w 0x2b40c680690406 0x2a408c81b88153 0x1a60348203031a 0x2a623c8afd0931) (w 0x2b62db843319d1 0x310a060ca771451 0x1ec59b40db810e 0x3960da8b3681c3)) (q (w 0xb6c7728ac301c1 0x35b4777828d0c9a 0x97411f863d1c72 0x5ce21d8a3a81c3) (w 0x1ccc0fe85110cbd 0x6b63ab86ff0f8a 0xa320d7c2051001 0x4ac5ee89ad02ba))) (q (q (w 0x282443f83ed024e 0x17242d041b184ba 0x25540468cca836b 0x15920dbc6b71b6e) (w 0x2a1c62a41b9829a 0x28e418441d18b6e 0xfbc180866b04c2 0x7666088ae483ab)) (q (w 0x19ac1308b090611 0x27ca0eec3ef0602 0x1dbc08583f5076e 0x11a4046878d1ab6) (w 0x2c144f686ab0a6e 0xddc1308d510aae 0x9320f0c351025e 0x169c2ff424d847e))))) (q (q (q (q (w 0xbfc3b24301843e 0xc261bb83750736 0x16343648f050a8d 0xddc17f8e3a8617) (w 0x1592186c35112ce 0x11dc249430f8bae 0xf2c2cb8a0c8633 0xb4692431b98de)) (q (w 0x12ac6a28e56866f 0x77c28481da8683 0xe961aa8d54869f 0x1ae035805f0929) (w 0xf56321847917f9 0x14bc20dc6f1154d 0x12061e588008877 0x106226dc3cb0541))) (q (q (w 0x169413444e18686 0xdc321811089f3 0x167c6a78547090a 0x118c009852f0032) (w 0x10ec27c86f10352 0x5641cc809c8353 0x334411280d08733 0x116413984950732)) (q (w 0x7c011825708ae 0x10147b98c83097e 0x66a12bc52f0de2 0x2f420cdc6f1044a) (w 0x24a42c684031462 0x9cc0cd809d044e 0x115c22c8913092a 0x364c58680230d6e)))) (q (q (q (w 0x14bc37884bf003e 0x1bc4615419b84ae 0x17c02e837c84af 0x66c109825680bf) (w 0x66c2cf82688337 0x1164249419b8352 0x95e0ab814f1ef2 0x7c01184570925)) (q (w 0x3ddc12b80c50d52 0x2a5406286a884af 0x25bc00f40c5829e 0xa1a139c1571d2e) (w 0x1634223800f075a 0x89c1a6892907c2 0x2a343e9809d12aa 0x11643dd85af0b9a))) (q (q (w 0x36f47cb87d10f7e 0x95c06284570c92 0x9cc1b5852f0de2 0x304c2e28984818b) (w 0x66c0628f77097e 0x31627c81a90de2 0x66e09d811718f1 0xa840d4c2df06d1)) (q (w 0x2a5c55e42278792 0x95e102833917e6 0x131c28a89050cbd 0xe665ea83f084e7) (w 0xee4382808d1bb1 0x1adc2b6896b079a 0x131468d43b98b2e 0x13e62658d62879b)))))))) (q (q (q (q (q (q (q (w 0x2f3a27dc07b0331 0xdea227c44f10c6 0x1da41f8437b8b2a 0x1c3c4aa84ff8e9a) (w 0x32ec6bf45038b6e 0x14260858d528a0f 0x142e78b8dc11db1 0x30a2288c5db1cdd)) (q (w 0x3fc185451b8d5a 0xc2e11f8ae10fde 0x3a52241c1530905 0xf0c3ab452b8096) (w 0x146e28d83628b43 0x16a615a858d050d 0x35d2200c401156d 0x165c0d745c38806))) (q (q (w 0x135a0d7c1e70bee 0x11fc31844d78a5e 0x8fc1f9447f8cee 0x44e6e781128bb7) (w 0x217a2f2c5b11db9 0x27ca2f4c019193a 0x37a408745ed877e 0x18c4268849a8c03)) (q (w 0xcc38044d18932 0xd8c6f28d790266 0x28241bb8c0906c2 0x185e1a8836b000a) (w 0x10d430fc1250ad5 0xefc1a884bc8c8f 0x11427e8f56897b 0x8fc1a8836b000a)))) (q (q (q (w 0x1a1608e89f68caf 0x2c9234bc6671a09 0xfa425e471b8286 0x1cce11b83608e43) (w 0x226a39fca171851 0x19c26847419b86 0x1d0444344d180ba 0x38c17380b88eeb)) (q (w 0x15bc0b440b981d2 0x2b944b340e3825e 0x1dfe081816885cf 0x1e9e1e48df10d99) (w 0x27cc3dbcead0ea1 0xd441b580051cca 0x25ac0d083628f9b 0x1f9e1e2835105d6))) (q (q (w 0x2023f6c3e918ad 0x118c70e408187c6 0x216c6158db49013 0x207620e8f431552) (w 0x1b92415c5e11139 0x1594092800f0526 0xa4e44e882b0dda 0x1bec693865b0f1d)) (q (w 0x1ae4082810d19ca 0x1b3c4f986d10d56 0x20ae1a883cb19c6 0x29f2419c5b50bdd) (w 0xf2c41586cf09ce 0x16bc2f7800f10b3 0xa4c446856d1752 0x2254444889b0b2e))))) (q (q (q (q (w 0x352a149c89d1132 0x227242fc95b193a 0x3cb41c9486393d6 0x2ee40608db508be) (w 0x28fc10288490dda 0xe6c36788698b1a 0x11a42c3439b86d6 0x1da43b687530e8e)) (q (w 0x1aac046839b07ea 0x25942ab805905fe 0x22242f289ed1972 0x22342b6841d112a) (w 0xa4c414889b10c6 0xd3a1cdc899113a 0x21c6da87bb031a 0x4740bc89f70236))) (q (q (w 0x4bc28888070e8f 0xe6c1ba4511824a 0x22642b6851112ca 0x218c44682050816) (w 0xe6e1498829113a 0x36d23b6c967001d 0x1da43a984c11772 0x1aec1bb82ff07ea)) (q (w 0x28fc3b6841d0d5a 0x226c1cd85b50b62 0x218c4468889112a 0xe6e1498829113a) (w 0x3a434c36b10d1 0x2c7417f837706a2 0x21a436786cb05c2 0x107444a876d0736)))) (q (q (q (w 0xa4c414889d1136 0x2234102840b0a22 0xa4c414889d10c6 0x2d4c6068a968527) (w 0x1bb442485971052 0x3aec5ac8d2c86ef 0x39ec7a9860703ee 0x224c58287e51122)) (q (w 0x3043f0899106ee 0x2ee41028a3f1b6a 0x107442488951112 0x3c2ca858f080a) (w 0x15b437685971052 0x30644c88851136 0x3041bbc5af1751 0x271c18786a88183))) (q (q (w 0x31c43dd814f152a 0x304446839b9786 0x163444d85971052 0xe6a060c8851092) (w 0x36d21cdc8851092 0xe6c2d585a312b6 0x144618d800e8737 0x20a444d8c53100e)) (q (w 0x39721cdc8850736 0x5044a2476d8bc6 0x226a431c885100e 0x2d42288c8630a22) (w 0x178c755486997e6 0x2d4c05787108bc7 0x17bc0fb850d0fca 0x2ee42d78db50be2)))))) (q (q (q (q (q (w 0x81442486ed1752 0x14444148863147e 0x3041cd888d0ada 0x22641498885080a) (w 0xe4c22440c1913a 0x18142e88d128527 0x171c2ff439b8c06 0xe6c28e8d131b6a)) (q (w 0x223c3778f43104e 0x30620e889d0182 0x2a9a1cdc6f11039 0x2b0416945118a5e) (w 0x2cf473d45ff94e6 0x297433f85fe8e23 0xd340618ac5020e 0x7b40fb88290fca))) (q (q (w 0x14641cd888f1092 0x1c4444c45ff88e6 0x1ef451383988cff 0x1d3c31d861d0ed2) (w 0x13142c78a0f0ea6 0x1c3c68285730be2 0x383c083439992aa 0x7dc3f2834d0186)) (q (w 0x361c1cc882903ce 0x298c44d895507c2 0x201c2b9867f111a 0x1b4c20e88951112) (w 0x30444c839b111e 0x2ff233fc51909ca 0x49461789ed08ce 0x20a40f887e48e23)))) (q (q (q (w 0x1c440f187470186 0x283a40ec1e7096e 0x15b44f685e50c3a 0x17c42cb88288c3b) (w 0x494105881d0e8e 0x255404683e10c3a 0x226c35b8d050e1e 0x139425b88951112)) (q (w 0x298c33f86390a32 0x304446856d0da6 0x207644c839b111e 0x32a42b18bfd1871) (w 0x146433f881d08e6 0x20762ef867f8c72 0xd3c1a6818d020d 0x79c0fb81250fca))) (q (q (w 0xe6430e83e11052 0x1c3c04689551b0e 0x222444d86b71a0a 0x1464272841d112a) (w 0x223433f856d0b5e 0xe6c44780c1103a 0x3e3441443999132 0xf8404b87470fca)) (q (w 0x226c4aa849b0e22 0x82c44c80c10ada 0x20744468399100e 0x18e433f85af0a02) (w 0x146425b839b111e 0x1406239871a8733 0x1c1430ec5371695 0x2eb44d885030c0e))))) (q (q (q (q (w 0x1adc6b9808d0cba 0x25ac5f7870f1a0a 0x29840d6467f8ada 0x17c43878bef0cfe) (w 0x25ac6b982e10d36 0xee45b841ad8ada 0x30bc3a341ad835a 0x16342cb8d4b1052)) (q (w 0x226c4aa83e1035a 0x82c280888d14c6 0x107444a888902b2 0x22641cd888f0da6) (w 0x6b627284b70182 0x3c5ea8245198d 0x7447a983f10e06 0x12ac50787690f7a))) (q (q (w 0x225444487530e9e 0x2344aa8b05083a 0x1c3c68285b70d6e 0x30444c85731136) (w 0x4bc1ce850283a3 0x179435e8cdf12d6 0x1adc0e887050b1e 0x15cc20e88951136)) (q (w 0x224a0e8c0c11132 0x2eac4d88717167a 0x17dc2f884c70b66 0xedc41482050bfe) (w 0x177c44a88890636 0x1adc27281d1111a 0xe644b58d7305c2 0x6b440385730182)))) (q (q (q (w 0x3c44c839b111e 0xee630f8c60873b 0xee21cec39d1135 0x1eea1dcc8990ae6) (w 0x20a40dc8c710ad2 0x177c239800f0772 0x6b440381d1111a 0xe6c44784e50732)) (q (w 0x26c20d6c39d0b1a 0x298c387808d17de 0x1b4c44a8889111a 0x1adc36586cf05c2) (w 0x332c57f41d18182 0xedc007439992aa 0x39ec30389d31536 0xe642d78b3d1126))) (q (q (w 0x22245d587530f06 0xb840608899112a 0x196c448439d8a92 0x1b2c36781d1073a) (w 0x30435b839b111e 0x201c439882883a3 0x1e645b481f703e2 0x2fbc183845f0e9a)) (q (w 0x36d460285f10bde 0x22542ba85b313ae 0x1b2c36782e1035a 0x30435b839b111e) (w 0x377c2dc85ee873b 0xe6c447839d03a2 0xd3408341d18182 0x3cb440381f70fca))))))) (q (q (q (q (q (q (w 0xe6c447852508be 0x7dc1e787e4873b 0x47409088070f76 0x296c1ce8db501ba) (w 0x8140d6839b111e 0x352c617864a8773 0x14cc3f281f7100e 0x196434f86a1087a)) (q (w 0xeb454b86cd0672 0x224c33386430772 0x16e46b88b7f180a 0x163406086b71092) (w 0x223c0e885971052 0x3f43dd43b98736 0x5e46da80870322 0x3cb408e8c2f08be))) (q (q (w 0x46407e44c79a96 0x172c1eb80b681fb 0x2de258820501ba 0x29144428bc31119) (w 0x5bc0b4807715ca 0x1f940fb80b701fe 0x64407e87bb079e 0x163c1dc84ab0f1e)) (q (w 0x201c44a85951112 0x165c4148205098e 0x7442c6839b111e 0x11ec50140fd835a) (w 0x5bc037849500ca 0xe743dd80ff07fa 0x117c4d489f7016a 0x212407e8db50a4a)))) (q (q (q (w 0x131c40380c10da6 0x223c2cb8829040a 0x6b40e8858d0736 0x27dc1ce8a4e80cb) (w 0x81426388071352 0xe6c44785971052 0x2d60d681d10b1a 0x1bdc00785af036d)) (q (w 0x312444280b51b6a 0x22544448065024a 0x20a41dc858f0182 0x7441cd888f0b2e) (w 0x165c4148c71035a 0xe6c44781d10b1a 0x131c530882880cb 0x201c007820b0182))) (q (q (w 0x6b444d80650ae6 0x2d61cd888f1132 0x3c07eca610181 0x6461cd888f1136) (w 0x20a434285a31b69 0x15cc40380b50322 0x223c0d6889b00ca 0x367a032c8990736)) (q (w 0x344c62e40b5951e 0x22420c8c88f041a 0x3c07f89b90a56 0xfac2638c850eea) (w 0x36d44aa885b110e 0x16bc2ea85c9113a 0x344c44a88890322 0x646447820d1136))))) (q (q (q (q (w 0x12242438f2b12f5 0x14bc25941ad88ce 0x199c2798989111e 0x22243d8897b09d6) (w 0x74632c86d3112a 0x356c4d886bb0749 0x2f3c12281d108d2 0x197432d8427063a)) (q (w 0x39ec30383b10862 0x224444a88891126 0x190c69b41d1877e 0xe7603288868737) (w 0x221c1dcc3bf001d 0x12262f08ace890f 0x1dc3f28f2f020d 0x3baa259c8890df6))) (q (q (w 0x33c3f280af0406 0x12cc6a285f50a1a 0x130444a8889063a 0x4a4025856f0962) (w 0x165c52f40cf80de 0x326c7088db48963 0x13ae2ef8db48967 0x5ba281c3bf12d5)) (q (w 0x398c1b145b983f2 0x10ac21882fb1d9a 0x187e2c785f08bff 0x1eea325c65b0da1) (w 0xbc452e80ab017e 0x63c54b83d905ca 0x21240dd81c3031a 0x301c0ed40ab815e)))) (q (q (q (w 0x17419d818f037e 0x1eec05f8eeb01ce 0x303c05581210232 0x284a055c0af1092) (w 0x1c22057c3bd14da 0x42476640e78312 0xb5c6dd418983d6 0xeec06684311852)) (q (w 0x364c1e28b06837f 0x51c4ca42e59bc2 0x14f40798ee087b3 0x1bc42a089aa8a7b) (w 0x26022a0c2250a5e 0x1adc36d895509e6 0x1af6572816a8cff 0x5460a8814b0fa9))) (q (q (w 0x112422584070589 0x31445f86f10426 0x255448c44078692 0x245c1f085af05b2) (w 0x8946fe885b0622 0x1ed42df43118de2 0xedc5dd87550aea 0x33f46c58cd70a3a)) (q (w 0x20d418185af09e6 0x31bc35b8ac912aa 0x4ac1fe891705aa 0x2bcc4b383731232) (w 0x24442f383e10816 0xd4437888e710c2 0x22fc1888813001e 0x19a466b42d5818a)))))) (q (q (q (q (q (w 0x112e35b8ac912aa 0x112c48c85d51b61 0x259c1b9812b1a2e 0xd4447388611222) (w 0x40c6188a150066 0xb1417b83ad13e6 0x31445f800f122e 0xb5422383111026)) (q (w 0xdce44683490de2 0x112e37885d518c9 0x3064487864502e5 0x112c48c8db707da) (w 0x40c16282f706e6 0x27cc48b80331862 0xb5422383ad142a 0x1bc447388611222))) (q (q (w 0x101c00783510692 0x22fc44683111026 0x39c216ac213018a 0x31448542f78216) (w 0x165c2b6882a8623 0x16d442c85ee86e7 0x165c367865306e6 0xf2c1b580050ada)) (q (w 0xece1d985a086e7 0x101e6388f751939 0x3a4a225cc711d91 0x4b40b341018202) (w 0x27e04f80cb0df6 0x69c0d5857d0315 0x1d441aa872f013e 0x2a0c60f83630eaa)))) (q (q (q (w 0x27e08481eb078a 0x236a065c5d5109d 0x173442741a78fda 0x31c408c84ae8a3b) (w 0xb3c6de87da8b43 0x1bc40f381a68def 0x14744c285fd127a 0x2a4c46285c50a5e)) (q (w 0x2a4c007893b1b4a 0x236c10983de834f 0x4944cc43df886a 0x148c6d288c507be) (w 0x147449e43df801e 0x69c66943df87be 0x93c1ef81a79eee 0x159a0d3c1a708be))) (q (q (w 0x1162127c47b1806 0x5646a5811708d6 0x45c23584ae87bf 0x138a28ec1591a96) (w 0xdc01e849d0d2a 0x173c61085651e16 0x148c22f824f0a3a 0x148c59981a7190a)) (q (w 0x7142c58018807b 0xf47bb85651e16 0x2a32127c5cf18ba 0xf7c22b856702e2) (w 0x45c6a5803d0646 0x5c60d3815908d6 0x93c1efc52f1665 0x25c4235417182e2))))) (q (q (q (q (w 0x1f4422b80250796 0x118c0d38da50fae 0x5c4191800f0a8e 0x162a0b8c3df007a) (w 0x8c2e2856501f6 0xf601e8f7702e2 0x3ee08483cb14bd 0x5c6378834909ed)) (q (w 0x167c011814d12dd 0xb920d3c03d0b4a 0x2c3435b86cf0836 0x646c984591eba) (w 0x14bc7bb801f1826 0x167c2d285a7034e 0x3e9a01ec03d0b1a 0x69e4b582a11b9e))) (q (q (w 0x156a127c20719f9 0x1b82172ccb91c3e 0x1ecc2df43238bae 0x1ad436e857f0f26) (w 0x1bec262878e87bf 0x233220dc10b02b6 0x13de49289171b4a 0x2c1a28ec03d117d)) (q (w 0x12e2291c5a50b3e 0x8e45ce41f183e2 0xd243768b6a8473 0x16fe4ff8bc68aff) (w 0x197a2e2c3bf0b51 0x1b3c6148695899a 0x2dfc4d846e1877e 0x1c2603a82908e0b)))) (q (q (q (w 0xce637683390885 0x2822388c32b0d11 0x20d2183c303060e 0x1c5e07f811d18d6) (w 0x331c5af823f0d29 0x3bbc48646958566 0x30d458883ad0e37 0x21bc48647b190c2)) (q (w 0x90444687b1121e 0x1ec6105800f0816 0x1ec445f8f5f01a1 0x1bb4105840b0482) (w 0xd9c37e40d191aa 0xf1c5fd42418712 0x13e45e74367876a 0x181c31d8613135a))) (q (q (w 0x34c0f480a689f3 0x127c60d84f101ae 0x1c4c3c4832d13a6 0x1c0437d87030ebe) (w 0x2243f887d501da 0xa9c03780930132 0x13e411b8243048a 0x9841318649001e)) (q (w 0x181c115897b04aa 0x204c45f88e70c76 0x23541a4828101a2 0x35e33a890f0cce) (w 0x2432162c2c51025 0x378c48540d781ae 0x33b2278c8130ae6 0x25a435287f10a1a))))))))) (q (q (q (q (q (q (q (q (w 0x102c37385af0c92 0x35c27882d51216 0x235437682810692 0xb1206bc0d11026) (w 0x1124221821b0596 0x106a162c8bf0726 0x143c48b81030b1e 0xb143f88bcd1466)) (q (w 0x223440988e71222 0x16bc2fa85f1001e 0x223452686ed0dce 0xa4a162c813117e) (w 0x1bb420582c503ce 0x242c3768da08527 0x3682149c40b0526 0xa4c2b9890b0816))) (q (q (w 0x243a149c8130dda 0x22fc4308c35032e 0x1dec4864197911a 0x65c14942c5921e) (w 0x19d416241979026 0x35c44681970cce 0x35e06888d5117e 0x2a5c48b831b1069)) (q (w 0x2cc441a419790c2 0x1bb400781970636 0x20d2149c813122e 0x65c03d81990756) (w 0x2fcc1a6800f0fe2 0x15cc20288610526 0x3034409888d1216 0x34420286ed018a)))) (q (q (q (w 0x65a0ccc0d711aa 0x6642bf800f0b5a 0x235406b80c51216 0x34648a80d11026) (w 0x33542b685b50225 0x223444787751052 0x44e35686cc81af 0x65e41683cb1199)) (q (w 0x245c0ccc3cb0961 0x252a149c90b106a 0x21c22c41998332 0xc62162c49d0926) (w 0x3d1a165c01f0a32 0x2f32165c2cb0a4a 0x37ec41043198ade 0x289c3118ec08837))) (q (q (w 0x12c62db812f18aa 0x2a8c3f144f18216 0x3c642fa457f8fb6 0x2bd40b78ad1098a) (w 0x16b62db8b0503da 0x17d4311c4b91a89 0xf047308f388d4b 0x1b9e2db899a8783)) (q (w 0x221c512831d020d 0x35c44c41079136 0x20a40f988891136 0x226c2cb888f110e) (w 0x12ca06bc5e7033a 0x175420b86eb1842 0x1bf620b8b8e8967 0x224c11586670dd1))))) (q (q (q (q (w 0xe1412a88990dfa 0x33c3dd46fd882e 0x4840b78169144a 0x15cc0fc80ff001e) (w 0xd474a40cf9136 0x1f9444881d10a1e 0x348c512810705f6 0x13044448895077e)) (q (w 0x143444d85f10b1e 0x20a465781f91312 0x304443876d01ae 0x16bc4498f530da6) (w 0x22642b985e1111a 0x201c00784b3111e 0xbc41ca8d08806b 0x2cc23281c109c6))) (q (q (w 0x33c01a82770f76 0x32bc2d589890a1a 0x1db444680d71052 0xe1444c85af0bc2) (w 0x223c40381f9082e 0x1b4c06088870966 0x2d9c54187a8806b 0x222444a8e5505b6)) (q (w 0x1adc36782a1099a 0x3e7a059cc050cd2 0x33e09783e902ea 0x14bc64c803f1051) (w 0x25542d785b7111e 0xc20bac89b007f 0x13043f2851303ea 0x1b043dd8db501e2)))) (q (q (q (w 0x81c2d38caf1ece 0x223c29780271892 0x1b3c2be80b28063 0x20a43a081eb0052) (w 0x7062b8889b0d6e 0x704018837b10ad 0x1c643ce8701017a 0x2c1444886551b3e)) (q (w 0x221444488950dae 0x15c444d86b7019e 0xf941f0846d08d2 0x14bc648403182ea) (w 0x16bc0bac207017b 0x226c682888f180a 0xa8406686828383 0x20a43a081eb0d9e))) (q (q (w 0xfac35b8889112a 0x30142de81c107ca 0x39ec31440cd9136 0x14dc05983c31a52) (w 0xc47a985550d5e 0xfac1f280cd0dae 0x1adc067861b112a 0x226c01f85711136)) (q (w 0xfe05a842a8063 0x3a7a059c2110bf9 0x15ea05ac5a7043a 0x1634032877512d6) (w 0x8442e98e9f0c06 0x2d644d851f016a 0x397a066c6eb1905 0x22744b585990b26)))))) (q (q (q (q (q (w 0x10ac19483e1019a 0x221c3ba81ef008e 0x20a42728889112a 0x2d43f2889b00ca) (w 0x174c1038c7a816b 0x3a05ac0b50b4e 0x1eec07f84870a56 0x32bc6f58c851122)) (q (w 0x16bc4d08a55110a 0x22546da852901f2 0x226c35b80b51112 0x2f2067c065110e) (w 0x33e10380cf0b92 0x2e0c52b818b0051 0xfc218872f0652 0x201c3f285710202))) (q (q (w 0x15d47b3820d0422 0x20a444d8889112a 0x33c01e888d0eea 0x3a014c065110e) (w 0x1e3421986b306c6 0x1adc367803f0b26 0x4060c8880681f3 0x321407f80f90ae2)) (q (w 0x22540148db50982 0x2d444d85e71112 0xf444687751052 0x14bc0328887019e) (w 0x179c0f581008053 0x221c0678829016a 0x2272014c02900ca 0x2d468980290196)))) (q (q (q (w 0x155c09783f08053 0x283c5ca85370ee2 0x215c018823a816b 0x22542108065110e) (w 0x2343878d051112 0xa4447856d0b6e 0x283a067c89b0d6e 0x22540fc803115a2)) (q (w 0x2343878d051112 0x226c35b856d0b6e 0x33c6998537073a 0x1bf2018c029111e) (w 0x4bc4428891006a 0x139c4f68035824a 0x5642b685b50bea 0x30444381f9113a))) (q (q (w 0x33e014888f0062 0xd207cc6fd1121 0x144381403582b2 0xd44f6802b02da) (w 0x3354262858f0956 0x226c4448895160a 0x221c0fc889d0ada 0xa444780310182)) (q (w 0x41c0074035819e 0x1f944428f2f195e 0x7e42b680711aee 0x35c4148a3f110e) (w 0xa444785490182 0x20fa080c031113a 0x1c0c5de8ce10562 0x289408182fb0df6))))) (q (q (q (q (w 0x3c69183bf037e 0x33c44d8889112a 0x4040158169006a 0x221c0fc856d02da) (w 0xa444780310182 0x1c3425c807e820f 0x7e42b68d791362 0x3514385807e8317)) (q (w 0x62c60f8c4f0b2a 0x41c3d28b450846 0x2254015816d0202 0x35c44d856d1112) (w 0x30444381f90a92 0xd42d880cf0062 0x2212067c029111e 0x33c092812f01f2))) (q (q (w 0xc444e80350b5e 0x1e3409885e48063 0x35e4019850f0ea2 0x2c4c4f980bb07c6) (w 0x15b451282fb0972 0xd61df81fb0856 0xd444281410e8d 0x7ec0df842b07c2)) (q (w 0xa44478889112a 0x28fc01888070402 0x1b4c0608887077e 0x2aa01ac89b001e) (w 0x2972055c5ab0a5a 0x178c51784110676 0x30c290808b185e 0x1f940558db50eda)))) (q (q (q (w 0x201c1008849006a 0xd64148a3f0062 0x22545e486551121 0x25ac2c7856d011a) (w 0x1c3c00786b7077e 0x222444d8029111e 0x22c27284c68117 0xe741df896b0b1a)) (q (w 0x80401a889d14c6 0xa4447889b0a92 0xc44038829001e 0xd6287832e8063) (w 0x3c01880fd01ad 0xa444785491136 0x5244ca8e7a8063 0xc6c4dd88068117))) (q (q (w 0xc44468029111e 0x15a425d40ab913a 0x2ee2d185d713c6 0x201c342885f1b6a) (w 0x223c424857312b6 0x33e018888d0052 0x35e01889bb1119 0x221c1f182891109)) (q (w 0x3b45aa889081f3 0x224c09287bb0056 0x2cf420385650ad2 0xc44468889112a) (w 0x131401a82b88057 0xac2d7861f0bea 0x6fc07c86ff0eb2 0x7e4691843105f6))))))) (q (q (q (q (q (q (w 0x20a406780d7100e 0x30444383bf0156 0x223c4448895113a 0xae018888d0052) (w 0x163c16d8b830e09 0x7e46fa84310b2a 0x1adc1df896b1852 0x2ae2d9861e806b)) (q (w 0x223c01580350739 0x30644a88890052 0x2242067c5d909d5 0xd8c019853d170a) (w 0x20fc1a98cc70d9e 0x30401886b7076e 0xa4447802b14c2 0x91429e8b8481af))) (q (q (w 0x22c30a40f986c2 0x1ac41a8835d110a 0x22442a3845b01f2 0x201c414811d0b1a) (w 0x224a045c031111a 0x16bc6028a9b1eb6 0x22c4f98885187a 0x35c44482a10cba)) (q (w 0x2984448858f0b2a 0x201c014888f0056 0x22e018888d0182 0x22c060c3bf0739) (w 0x22c06086ce8117 0x31fa045c02b0d6e 0x372c0a180cf187a 0x201c08e868500ca)))) (q (q (q (w 0x2984414808b0ae6 0x2234014888f0056 0x302a014c00f0062 0x13a4698402b8b56) (w 0x1b3c35c85f701aa 0xa444d40318b2e 0x16469440299132 0x22e1d78ebe80cb)) (q (w 0x1a8a060c2d71429 0x259a067cb2f05f2 0x338a02aca0900aa 0xe3401440d58d5a) (w 0x1d0c1f38aac81af 0x1c077858712ce 0x1c0c5ad400786a2 0xfbc70b8a0881df))) (q (q (w 0x3c9c380850a81f3 0x40663e829081fb 0x377c33485bd09e9 0x20341dc86ce820f) (w 0x3a1a0c5c6b70806 0xee440641918c36 0xcbc458800e8383 0x1d843d481ef034a)) (q (w 0x13341588bab0bd6 0x70421582a10852 0x2524334818b0aee 0x244aa8ac90cd6) (w 0x100c40683e11036 0x32d4007418b8d6e 0xf840c5880d0012 0x1ebc2cd418b8806))))) (q (q (q (q (w 0x297c5fc8dc4834b 0x208a0e0c3bf169a 0x32d20c5c18b082e 0x4ac37a41d187d2) (w 0x36dc788421d824e 0xf9c0e0423b87de 0x7061a88ce31412 0x8041a780630e4d)) (q (w 0xae643d80fc80c7 0xfc1d98b2f176d 0x12e4055878d0956 0x246201fc6b703f6) (w 0xab401440d181a2 0xb6e235886c855b 0x2402178cfa91a0d 0x24020a3c13d028e))) (q (q (w 0x148447642f9817e 0x36e10580da8653 0x1b42042c0850051 0x159a1aec3cb0b2e) (w 0x219c6de438d933a 0xaa4014439d8fae 0xece63589248553 0xbc62a48b9905e1)) (q (w 0x1bb433a840b0dc5 0xf9c1f18bfa8773 0x101e11f873e8787 0x108e2ef85d91a55) (w 0x234a232c4f31759 0x134215818905f6 0xef40b781690862 0xcc7aa41898212)))) (q (q (q (w 0x259c259c055090f 0x1f740fc87f2898f 0x7d40fd881489c7 0x21040f5881e89cf) (w 0x196c14b83b089d7 0x19a47bd81a68763 0x1adc36d89550cd6 0x13d601e8926834f)) (q (w 0x3a289c03d1021 0x195c007451f991e 0x240432080c50fae 0x2c540b880250052) (w 0xb0c3dc87bf0cca 0x117c01e87d508ae 0x9404f800e82e3 0x8441038b830fc6))) (q (q (w 0x1f5422687b903ce 0x5c442a82cf007a 0x32ec25f409f88ae 0x16346fa809f1ece) (w 0x3e9429786b712d6 0x117c22b817110aa 0x6cc2e384be813f 0x117c22b853f109e)) (q (w 0x1f4c04f887c82e3 0x115a04fc45702e2 0x3a0c745417190fa 0x3ea422b41b38c72) (w 0x14a66e7861e8587 0x10c4197875b0ea6 0x15cc0fc87391f4a 0x49c01987028a57)))))) (q (q (q (q (q (w 0x2ac0b6816f0956 0x13943e980ab8ae6 0x1a9c5c381f70dda 0x264248868b0fc6) (w 0x1f5c153835100de 0x1ee40078d430692 0xb2411a8b89089a 0x192404f88110fb2)) (q (w 0x133c2b042c988ae 0xc7401f81ad1102 0x3e945ac84310a56 0x117c164885503f2) (w 0xb7c01486590cb6 0x181c5e7851f16ca 0x5c40d982c30fb2 0x116c22687b90ae6))) (q (q (w 0x1efc04f881108ae 0x5c622b88790faa 0xb3c40286451c99 0x3ea416d41ad85b6) (w 0x31da0b8c45702e2 0xbd4056c0ad0866 0x1854170865b0d5e 0x15b43e8888b10ba)) (q (w 0xa44808641047e 0x1ee423581ad109a 0x27c408845708b6 0x3be20d6c1710f7e) (w 0xb8432d86af015a 0x222c42e861510da 0x1f44007823f10a6 0x115c22d87b91202)))) (q (q (q (w 0x20440d6856f0f7e 0x1f8a056c171013e 0x1bc04c812f15be 0x192471b82a70fae) (w 0x115c11a8b890692 0x2b401481ad0ade 0xb0e04f881102e2 0x494097838510a1)) (q (w 0x1bc77b42c9846a 0xf8418e82c902da 0x7e47d283db16ce 0x2e243e882c310aa) (w 0x6b42b78457046a 0xa40b8809f1022 0x3a2c43c40ad815a 0x2142161c6391762))) (q (q (w 0x19040148d151da6 0x18e416189011d16 0x5c40d6856f015a 0x27c40884570f7e) (w 0x2b63248028813f 0xb620b8c6d50741 0x5540a841ad8b9a 0xb0e2e7842282a3)) (q (w 0xf3a164c4e709c5 0x80c07842d9841e 0x32637580c881e3 0x1a216dc1210bd1) (w 0x169c4f24015802a 0xb86204833880d3 0x3dc217ac64d1919 0x114c5c043398cd6))))) (q (q (q (q (w 0xf3e2b98c608743 0x2eaa1edc64f141d 0x37c03644098c9a 0x33e17e80ce80db) (w 0x305a211c3bf0a35 0x18ec209440d881a 0x115e35b8df48827 0xa083c469020d)) (q (w 0x10f40b94003847a 0x8b6303822c82e7 0xa2185c30b0b51 0xcfc014433d867a) (w 0x92e1258028867f 0xa2199c3330051 0xd240144347868e 0x124632280288693))) (q (q (w 0xa21c3c3870051 0xcd4014434b8696 0xa5614a8028866b 0xa204ac0950051) (w 0x26c01440998132 0x23e04780288137 0xa2044c0890051 0x9ac014438b8716)) (q (w 0x9c6138802884d7 0xa2137c26f0051 0xa6c01440938126 0x9b613680288537) (w 0xa2152c2a50051 0xaac01442a38546 0xa615380288557 0x27213ec28104f9)))) (q (q (q (w 0xa041ca409d8502 0xe4e1408392854f 0x1dfa140c281071d 0x2dbc1cc438f824e) (w 0xf2411c82a0872b 0x133e1a482aa8733 0x28aa271c09b0931 0x2df2273c57308b2)) (q (w 0x139a28dc0ad0132 0x1f8c0fb849900de 0x34ac27187db0a36 0x116404f80ad11f2) (w 0x12be25a84bb095e 0x2d8c3538c3b0fb1 0x19ac57644b58dda 0x14ec60c83f08977))) (q (q (w 0x7f43a686b50ed2 0x17c41db83bf06b6 0x1e344aa858f12d6 0x12ec530873517c2) (w 0x2b424c41fd8d6e 0x1bb4120435b8136 0xefc3eb87cb080a 0x18ec2d4886f075a)) (q (w 0x1f643df800f06b6 0x11643e8809f184a 0x139e06b8a008483 0x3cc61385971dc5) (w 0xc1c13086268a37 0x56423582408a3f 0x14ae04f8f2c88d7 0xf84220831d0201)))))))) (q (q (q (q (q (w 0x26c43aa89d70efa 0xec411f8c8f0976 0x35c43dc844d0c0e 0x1efc3e886b70c7e) (w 0xedc3e58389042e 0x1b3c66f83ad077e 0x2984012852b0b1a 0x1f4423587d30d6e)) (q (w 0x5643c582ce8203 0xb3c22c835a859f 0x50c4ca42cf813e 0x1efc43787d906b7) (w 0xe763ea839d059e 0x1efa235c6410f7d 0x14ae3e583bf0b52 0xb3c23587d1073a))) (q (q (w 0x14b62d487d0873b 0xb3c235852b0fa1 0x26ac2c686c48a57 0x29411286f1004a) (w 0x8fc295809f0fa2 0x1f5a295c2cf0f7e 0x20443df886f0202 0x12fa080c2cf0a56)) (q (w 0x1a6a29ec23517ca 0x90416287d30a1a 0x16342d186430a7a 0x15b404f8f2d13ee) (w 0x9408087d9023a 0x14ac408852d0796 0x1efc1ce846b0fa2 0x406480800f059e)))) (q (q (q (w 0x9062a481b3095d 0x19d45d884590c59 0x15cc48042c58fa6 0x4043ed803d1022) (w 0x1ec3cd8b9e859f 0x21ec22e8aeb0ef2 0x16bc59e87d910a6 0x8fc32d86c90be2)) (q (w 0x3c9c3df85a90616 0x4043ed82cf08d6 0x104a1cec9010fa2 0x1e0c3e380ab08de) (w 0x2f6425c8b5909f2 0x5bc0b687e30256 0x1bc04c86070fae 0xa9401487d9070e))) (q (q (w 0x8d40d98e830f7e 0x113425780ad0466 0x1f6c16785490f72 0xd2448087d10202) (w 0xe1c1be40ab873a 0x8ce20181b384de 0xda435886c90c25 0x56c126423586ca)) (q (w 0x1e7c78142a59096 0x9f222cc291051a 0x31b42998c951516 0x11640378163046a) (w 0x8fc66382a50fae 0xb3c3dc844d08d6 0x1f8c0f389010fa2 0x4043ed80ab03ee))))) (q (q (q (q (w 0x329a152c7cb0f7e 0x26b43eb845d870e 0x11041358a968a57 0x100c15189e90a5b) (w 0xa8e1b5838702aa 0xec43038d7103f9 0xedc3aa86b71b2e 0x27cc17f8e29009e)) (q (w 0xa8c3eb896714a6 0x1ee4226806f02be 0xd340f3831b004a 0x91411b81f70fc6) (w 0xb3c3e8852b0486 0x2ac15289010482 0x1f2c3df81010fb6 0x1f4c11d8ac882bf))) (q (q (w 0xedc3a88b51060e 0x27cc5728701075a 0x1ee4226812b024e 0x1f8c1a6831b004a) (w 0x14ac121824503ee 0xa940af816b0156 0x1f6c3e887cb0f7e 0xdf20fec2cf0202)) (q (w 0xa8e20189e90a5a 0x4940fe87d7070e 0xc6c012815f02d6 0x7dc3f1834d03ce) (w 0x1f443e582a50156 0x57e08087db059e 0xdac1c381550545 0x199c2f58c0483fb)))) (q (q (q (w 0x1244162862f12d6 0x15e43ca42a38fa2 0x1aec59180110d9e 0x1f64303830d04c6) (w 0x113450a82430546 0x40c08585490f72 0x7f43eb8a5304aa 0x79c0fb87e3069a)) (q (w 0x57c0ad831b004a 0x1f2c3df82a50156 0x4608087db0fa2 0x124423f8ed70c65) (w 0x374015830d0fb2 0x441d683c9076e 0x7f43eb8a5304aa 0x3fc085810302b6))) (q (q (w 0x1f8c1a682a502be 0x1f2c05581e703ee 0xc6c01287b9089a 0x4608087db0fa2) (w 0x34b2015c4910589 0x3a5406381030b2a 0x181c1168b591d76 0xbec294802b0fb2)) (q (w 0x1efc12084311daa 0x7e41df839d006a 0x1f443dc844d0022 0x4043ed8901059e) (w 0x118a26 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2150150837085366486082543937691666),(2,1491011),(3,2150187977402165231815292388286483),(4,548888),(6,14647264289761727758386),(7,52),(8,968354193227153461),(10,86321528971364),(12,119860593524869),(13,1040432129505206337),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(20,8560081975006121230376),(21,8523053361275547402280),(24,309514329519394953768709914653),(26,2576175536713696773401053931937817),(28,17047003262),(30,1843415),(31,2576175536713696773407651068911633),(33,17114652897),(34,3837170492802037260324),(35,562985690770677777),(36,139646433239129),(42,34088551882759),(45,100616455241791),(47,855785096552194183),(49,57430138351365318950174864),(50,262464748901864310168371920935),(52,123709957578897),(53,114362363994247),(54,58337644395335181254402189),(62,885524789128048197636),(64,14352044306644888641580),(66,84121834545192),(68,9195020328),(69,35738087759892),(70,4612235510914550005837),(71,84121834528808),(73,9195003944),(74,84122371432488),(76,9731907624),(77,10268778536),(78,5608458792079585214505),(79,108311694327940),(80,14698602646),(82,123708212748441),(84,8560329699924936769672),(86,1908776),(87,4612122903328927752212),(89,1013431976714698897),(90,778590804504510143203837771477673808132644270686607884313),(91,8080543185334462185604),(92,515044717463179285298995593348),(93,9408825884118638370948),(94,123709957603485),(96,270246217769164845),(98,15101075639),(99,20771155055679036032582681970187141152),(100,1148541614803247264),(101,17114603740),(102,140202833731774),(103,572014334193311791),(104,117656200593472),(106,563017579560869933),(107,106115288473640),(108,828746454143139973),(109,106115221364871),(110,986391683225854100),(111,869299744127860893),(112,314467903544872230031234244633),(113,3579060193705951698964),(114,262462633281675482617090310160),(115,1193503383168974875),(117,140202632290487),(119,2804215883863232135172),(120,112710479126663),(124,572024226576769071),(125,563000534513197081),(126,172881056451796362428243051797247651102726),(128,84122438516868),(131,4686036001306402545743),(136,127558449922184),(137,68726724984883),(141,720662262310944901),(152,14647106643980540108804),(154,232759326963542596333456113668),(155,1744450652739608897723787269685252),(163,968358042658701432),(168,100615448461398),(184,1837536825943253055),(185,70126220802709190293602461),(186,15101313181),(193,216060880781411),(196,2150153315383665630946128889585668),(197,860288144343277592),(200,684613670861070360),(201,986374640124461203),(202,999920078253678749),(203,819740898182479925),(204,540485285155414036),(205,869295344135118995),(209,418865005472260125),(210,15052975560844552798236),(211,172884213733461341402508022365478569099292),(212,490925348289355796),(214,1148541615004549206),(215,477893520036769476628689059864),(216,2576128494387962280986937770975257),(217,8523265061247782141992),(218,15101288605),(219,172884213733446485517684422509100114829365),(220,14899929235),(223,562985691106353184),(224,2535563673971327287651192856182822),(227,1144037465621446861),(228,454892702778335252),(229,7674638251220450508936),(230,8052334516393199116736533803188228),(231,490930293943975942),(232,38388006918186353922859061),(233,14430101654),(234,4685941425712012869679),(236,982950989995841404960120184855),(238,572013781216280623),(240,94295812958372238088659832409040911835305419313946649),(242,8052334516393199116736534071681042),(248,4612122915974922084369),(254,64986884071754269598130216),(270,14351864157159685283844),(272,869295893421146257),(275,572025875709927444),(276,544992186539229222),(277,544996034964398118),(278,36573806527533659726225415),(279,140200686092433),(280,66526292500535),(281,1040437629076815912),(282,37782769240639186508480532),(284,4021858611570007154696),(285,122106193817080500637327413),(291,1148541614736023705),(292,10773348923201055662084),(293,95118829854760),(294,2535563674272599466825920662413334),(295,1153045214564819101),(296,292766963879616529),(297,11544076420),(299,8117436684477937197204),(301,2150098843603716459575852614696964),(306,10846928735012546469894),(307,10847144907794660253702),(308,15101296833),(309,100617059360808),(310,100616522227752),(311,127005875298344),(312,127004801294376),(313,4021840612566875078672),(314,828750302903738504),(316,3247018792682128572423),(317,98531291680769657035685929),(318,1035923583015108649),(319,1035927981531652230),(320,105565532897321),(323,4612140932571314167849),(324,17114521783),(329,8265105201109815173140),(330,101716705206312),(331,68727664648261),(332,97311141625888),(333,101716033871912),(334,1076469719328677989),(335,311992928795593608199726792726),(336,69827377856572),(339,105565532651561),(340,8560118003803140194344),(341,8560118009300832550952),(342,8560118009300698333224),(344,15053034108739421585474),(346,8117035822322813411369),(348,11601851327384144270839854198914195819755645116434),(349,104465954168855),(351,1806001728584532012),(353,122609976574048),(355,8295760570141204126053177307054084),(356,1008889889078911009),(357,127557980160135),(358,441403896880578610),(360,436884902143926289),(361,102266259734690),(362,1013427576855248936),(364,12953198727),(365,119860593139845),(368,1148524020469530799),(370,574473998380395573859582402582),(371,119988322846223092274110468),(373,4686035980413466574877),(374,1143983578947231797),(376,8523364120095464931460),(377,1941645),(378,4021840609816753848364),(379,238718270792998917),(380,657605269786755192),(384,1153045214564720797),(386,68726725247027),(387,61026586763311),(388,2515281253486199497524266913726486),(389,4612172464368526991401),(390,17614360195764928077464281604348329988),(391,140202431144086),(392,963876435411075158),(394,144296838723706290810476723457673614516228),(395,571992890495352854),(396,3579060186008900501521),(397,563003283292266521),(401,1153061708313092311),(402,292758717542432797),(403,14610298719827592028177),(404,981899631423266936),(408,101167351906367),(409,106114751782952),(410,11879702568),(411,19948751929810361037955078),(412,4685941425715099918383),(413,102266460979345),(414,106114751766568),(415,11879686184),(416,555406621750938531266712486630951429079057),(419,106114751537192),(420,12953460776),(421,11879456808),(423,932349587209011350),(428,391843405895991315),(429,15503909017),(430,563009333559205917),(435,17613609734229285804621572096812834820),(438,14429659271),(439,1892559),(441,309521583406448604964677025821),(443,17114341471),(445,2576175538225075449395465035399212),(451,106115288719400),(453,101717107744808),(454,968362990394032260),(455,3246874684091592286227),(457,101717040627753),(458,2576175533086661015109635825705004),(459,17114603673),(460,38388006927186405009727496),(461,140203236532400),(463,2576165633193566998331438053785625),(464,32040039488516880866050069),(466,549493036447866899),(467,66498004403236016451911820),(468,68009715035036669172654216),(469,104466222637213),(472,4612235524109293625421),(473,8264573720826233462804),(476,17114652865),(480,1012661551713503322250005446681),(481,2150098845719631841347877252292612),(486,168797668231356120405593579677318780289052),(487,4464548944140570927126),(489,58035154677005093749031057),(490,127008023117957),(492,127008022667399),(493,33551455035463848864268334),(494,869295895434543254),(495,2576168106655572519401396382351378),(505,562979092895604761),(507,106115690905654),(509,869299743725289634),(510,106115691282594),(511,1148539963723579554),(512,1040437629144195247),(515,37782916828106973918961705),(516,32946918338680239438708780),(518,62266579616683673146015888),(520,140200551743650),(521,110621361619237330831917126),(522,1148522920622260386),(524,1153049061714428077),(525,684626316519809057),(528,69827377619015),(529,563009331411722260),(531,31435871794158843229233184),(534,454896551270432809),(537,4686035993059998187599),(538,571992890495377430),(539,4464575966839121977352),(540,3579060193707361017881),(541,15101255873),(543,1044953324808372359),(549,990878239684608120),(550,80273342496835),(551,97927455969281793736343561),(555,572025876515356719),(556,20771337627079353500935763046810386440),(558,118210453495848),(560,1044949476517675141),(562,4095636603756207259692),(565,5387052824449145184297),(567,1468220762757849094),(568,1468229558850871302),(575,1044962121573064870),(576,5756068766864311230488),(577,15503908999),(578,1035945575865442438),(579,1365185175439756402694),(580,1153061706769203362),(581,1153061707910340784),(582,468430992672546863),(584,15638257704),(592,292763116192899092),(593,1576329145255452749),(597,15053020595190753755202),(599,64985740206965421769695272),(600,314466089676631044961580818436),(601,153521189556928375632842383381),(602,347126566090454090905791030820422726492228),(604,4612122915974922108945),(605,4686022491058282971183),(606,4611978786491718869033),(607,119860593524899),(609,563007134804615245),(610,436900846807654432),(611,18740379584585983353618453),(612,144296340689155804304038070802436505927701),(615,8560158546095525396520),(616,8560329701575210754183),(618,164712784385947514907569459098674322907140),(619,9445777924561254482056),(620,1153052362061512901),(621,572025879400980509),(622,2398355985746165424149),(624,1153049061714567341),(625,1044943978355695656),(627,633902376256351068415522447400),(629,702645112807104545),(631,4095636590559383044100),(632,2576106206630961520332417897013269),(634,139652406165600),(635,68176164077622),(636,299612623073407133235145809926),(637,3246865670295066451985),(638,391843407506776071),(639,32038895686787773938122796),(640,14430101657),(641,572025878327337013),(642,7637834838364650610821),(643,68010194902612204447858742),(644,2150158270771006118239077379776518),(645,122106193731489567057715232),(648,140752589611201),(653,309514329334900468891244347396),(654,123707272642614),(655,3837386691972967079983),(657,1013431426019229760),(660,4612122917624927977504),(672,8301926652010738950280),(678,17114652711),(692,14899929223),(703,3083287781772799063547140221599752),(704,436884902009708561),(707,88859811125191751070040070),(712,4464548965035184226333),(720,8117490719426792824966),(724,4612154448317998604329),(726,21103644608690493758838893008325345286),(732,3579064702802667405320),(735,55617339931266182043328598),(736,67792777960636872757392821310898847776),(737,869295895434543239),(738,4612154448318334148649),(741,986376289861664908),(749,4612140911129562161177),(750,2150170653798176453410861072367660),(754,436899197540294678),(758,562985691240636436),(767,17614096554156082120668584334258864148),(768,48854727042712330370368120658547875844),(772,140203303641295),(773,4501496501875354517541),(779,262473816915472123455556984870),(782,4501446956782230888501),(783,4612122919274396975136),(785,65799321355026400452445454531597434897),(789,140203303690447),(794,1071984270166843558),(795,69821590973786142039269398),(803,67103315980346163873636405),(805,563005484933161020),(808,544994385696464934),(810,563017030409134125),(811,262474724126444744934194225181),(815,1639370194458083372),(816,4575283464424686755886),(823,7674714813513627435144),(824,13503588686185123004494),(825,1648386740299874350),(831,2576175536713659888931101622157374),(834,13758603417),(835,1144045712428351662),(836,436884901540003869),(837,3837386691972967055367),(838,1148546011037573282),(840,262474118076966323544475885574),(841,4686036001857030864941),(842,13429792686745225437225),(843,1076430138319315031),(845,4685909894469522219088),(846,14429773959),(849,554003234286264358),(850,65799321355026400194186530051745644561),(852,981902929958592674),(862,982950989995841389566151950340),(867,544991084745760809),(880,110016861820443816769265708),(883,4685968444013457104918),(891,64986847011609844342243352),(892,1769950938648330244),(893,1787965337157812228),(895,1751958533056086060),(896,1823994134176776196),(897,1842008532686258180),(900,3837138962656105013255),(903,572025878663061551),(904,3578961113415241932817),(906,3285261),(907,64683176724174285696327733),(909,7895593806104682209321),(911,3252501),(912,4686035980413466746921),(913,3318037),(914,13540410107939457957927),(916,3837138962656105013265),(917,3219739),(919,3318043),(920,118207768854673),(921,90713736257586),(923,3350817),(924,3837386693622905561120),(925,3219749),(926,3252517),(930,3252519),(933,3350823),(934,1769972931565568044),(935,14352044320389790793794),(936,1783483730447679532),(938,1819512527466643500),(939,1842030525603495980),(942,3285297),(946,307041168638452088749129244700),(947,4685909894469522219040),(953,31435318328795581733175303),(955,292768063391211537),(956,3252549),(960,887265758219149348),(962,3252551),(963,3318087),(966,14942340130748496445506),(967,14610298737421724516418),(968,1824007332880343058),(969,1787978535861379090),(976,1837518131762454546),(977,3837386686477556441095),(979,563017027187785773),(980,262472305979671133941301526556),(982,551278537853695001747594760707140239958037),(986,3318111),(987,17613609726801645568909298694829056021),(988,80273342496875),(991,80273342496868),(997,864771401797632064),(998,2535563661880814667870792604524569),(1000,80273342496892),(1001,1143994578694602878),(1002,963850593599782998),(1003,819735405523927094),(1004,1035908187637710950),(1005,684627416702812184),(1008,1148544912331382946),(1009,657604719426961424),(1011,4686035980413466746909),(1014,4686035980413466746912),(1015,3984965149811403989012),(1020,14462814842529937571886),(1025,126451958226985),(1028,8560325195772399239301),(1031,75324599894032),(1032,1008886589873487968),(1042,657600871001948200),(1043,140752589529248),(1049,3579082729849721847887),(1059,118210788761747),(1061,454893802491289620),(1063,140202833854684),(1069,123708817023136),(1076,9408708775686530416797),(1077,3911173669917072728105),(1079,463926290647785513),(1083,454892702778163205),(1085,3837386660635610390535),(1087,463901001746030614),(1106,127008693756039),(1112,3726535066004918345748),(1117,968375085693083783),(1118,85766269542453),(1124,11327819770378119439552339745835395582526547443718),(1129,2150098844208105591415719610859524),(1135,454899300049461268),(1140,2150098844208105591415721020260358),(1142,119860593524856),(1144,7268841412844082880644),(1146,824242854582845560),(1147,299611715862578624195939508249),(1150,1148541615004549255),(1152,80273342496888),(1156,9408668240540165488790),(1168,12953510041),(1174,70126220825214540153864254),(1184,9408708772936409096342),(1186,1148524020133732502),(1188,563017027993190445),(1192,8265105215405815439414),(1193,3800466176732373336143),(1194,69827377741886),(1195,140754602958993),(1196,13503588675189469765710),(1197,17114521807),(1198,4464575975085928947734),(1199,4612122919274195558432),(1200,1416241616446957777358985134688689933623803908),(1202,423386749323337750),(1203,34088551882774),(1205,69827377725500),(1206,84122774044758),(1209,373834506756661273),(1210,88519008321600),(1212,869295893421146248),(1213,495453140528439366),(1214,55616233081574214498517032),(1215,88518739886144),(1217,833250051756654632),(1218,140752589668572),(1220,4464548966684452061216),(1221,572010484896292931),(1222,123709756670105),(1223,140200082071702),(1224,833201119059836952),(1225,77075810226458299862294551),(1226,15503909014),(1227,833231906056503320),(1230,968383332164452484),(1231,17114521735),(1233,1035951067718557792),(1234,864779649409351708),(1235,6789090952340602093596),(1237,140752589652128),(1238,30240126828564),(1239,633895425486290574619592925254),(1240,262470492037476332793191841836),(1241,9445881489759491457177),(1243,292763116058705949),(1245,17114521753),(1249,127557107761288),(1251,13758603411),(1256,725165861937872960),(1257,98531513050719486512644174),(1258,1013396238090027144),(1259,69825498669118),(1260,7010483406423381401742),(1261,1153061707910349007),(1262,869295895434592406),(1269,17114521793),(1270,4464548966684451979286),(1272,563017030140600349),(1273,32989040254996),(1274,454896551270359060),(1275,13758603412),(1276,468396903785209861),(1277,4685909879624235933725),(1278,571992890495352870),(1279,828750302903738501),(1282,15570935944),(1283,441397847553171511),(1284,34088551882790),(1285,562979093835186205),(1289,563017030140698653),(1290,32989040255012),(1292,4685909892270431813702),(1293,3837377660034230853670),(1294,571992890495377446),(1295,77378373727311666691178653),(1296,1153052362061512877),(1297,1153052362061512908),(1298,562985691106377760),(1299,4685909891719534927897),(1300,9445602261634255175837),(1302,1153052362061250732),(1303,9408839379524223475862),(1305,3579064689608527888401),(1306,968361891083747464),(1310,14899929111),(1311,17114554525),(1312,69825297104947),(1313,3247018815225137127449),(1314,15089828501747556081668),(1315,574474000446755190729370959959),(1316,140203706245310),(1320,38387896237737305700835372),(1321,30240126844950),(1322,69827377741871),(1323,9683429698535198318474645002675892569377127677956),(1324,3246865665346995552261),(1325,990895282853224595),(1327,563000534983155732),(1328,572025878662783005),(1330,86321730322579),(1331,123709890871416),(1332,8523260544995784310824),(1333,1013411083510292616),(1343,140200082071705),(1345,562985690770677785),(1346,828762947891437631),(1349,936844940499099784),(1352,1153027619828285597),(1354,118210789040275),(1355,869298643609600157),(1356,17282012711237326575327518455906025508),(1357,314470321470415540720478142508),(1358,31434395847454166983286789),(1362,1153045214564835488),(1364,140752589643936),(1367,828750302635278469),(1368,13154099221),(1370,77378373745326616365777056),(1372,896308142047813730),(1373,1148524020201087142),(1377,33539064520742),(1379,127008694124680),(1380,69827377872958),(1381,127008693616775),(1382,84122707067025),(1384,4685909892270431789088),(1385,70124449775646732236947588),(1387,4464503909243540373512),(1389,144296838723706290810587421937615168020501),(1392,4612172464368527310884),(1393,2150190453584585897409895756611588),(1394,14647012062339038109700),(1399,468400752277233669),(1400,47832917008403),(1401,34088551653395),(1408,463926291654434857),(1409,122609976574072),(1410,423386749323124755),(1413,14765555733),(1415,7674638256169058181253),(1416,1148524020469465248),(1417,562985691240636452),(1418,15101075613),(1419,9371914363979785339006),(1420,876604),(1422,38085074315869460290191404),(1423,8389484636),(1424,1761415),(1425,563003834994483255),(1427,68725651243067),(1428,968361891083747463),(1429,7674638254519052542072),(1430,118207634505848),(1431,69827176046639),(1435,32038895664264827462058000),(1436,3984965149810598518789),(1437,32039854998555396720312336),(1438,15503966423),(1439,342311506240749574),(1440,58830852235300),(1441,122060220711095),(1444,3579060193705750372372),(1446,68725651284027),(1447,120960306020489),(1448,1148524020469465245),(1450,11053788212023593901830770188056120536301184368644),(1451,486445391383175204),(1452,31435871780665638412476448),(1454,3837377684772437008389),(1455,68726724976693),(1456,15503909030),(1458,486445941273698372),(1459,436884902009765913),(1462,468429892825489444),(1463,8523702366),(1465,69825297129531),(1466,141295700901952),(1469,468430992873545735),(1473,572025876515348512),(1474,37782953708079925550268453),(1475,584377824726676274136057512110),(1477,144297005627654915935194551739055584886788),(1478,311992929976338370547801489474),(1481,3837377657284981891077),(1483,968375087236694163),(1484,127008022667411),(1485,572024229395554366),(1491,140754602934465),(1494,4095636594410358423596),(1495,292768064196575261),(1497,17114652838),(1498,14905446628855839596585),(1500,17114456257),(1501,981902380337037398),(1502,38085074311363111413989420),(1504,118210789040263),(1505,14429905031),(1506,140202162053240),(1507,824242854582845526),(1508,21103644601263457654040081686669410348),(1509,968386083359326328),(1510,3579064689608527872017),(1511,468430992873914404),(1512,1153027620231151761),(1515,1044962121573073032),(1516,14499438108649850052614),(1517,14631444600),(1519,1148541615004549240),(1520,122408425186410819356295234),(1521,119688342092277903713206338),(1522,15503843494),(1523,8154032891064518107168),(1524,968380035106021512),(1525,3837386686477556654159),(1526,1044962121035686024),(1528,4612122919274195189789),(1529,106115355779234),(1530,562985691710226461),(1531,1761487),(1534,127557309087877),(1536,828750302635163781),(1538,69827377872990),(1540,47832447107091),(1542,140754602672303),(1544,3246874684091592286213),(1546,463906499438460975),(1548,144296838723706290810476723457673614475268),(1549,468430992672694351),(1551,562985690569318417),(1553,140202431144134),(1554,17114652870),(1556,563017030878896181),(1558,1035950524204638342),(1560,7895909108658213396501),(1561,7932969247039242313876),(1562,1148544911525945506),(1566,122060220588185),(1568,118210789040281),(1570,101165338599559),(1571,828750302635262087),(1573,2150098844208105591414070947512326),(1574,4612122917624928198688),(1576,140752589668512),(1579,562985691710398496),(1580,562985691106394148),(1581,7563957791726800871560),(1583,3246865665347264126998),(1584,3579064696205866115094),(1585,3579064702802667421716),(1587,67074706038837),(1588,828762947488784519),(1589,562980193548083220),(1591,562979093835128857),(1592,14765236357),(1594,436884902144081949),(1596,7121267459154894831764),(1599,7084369467407848358036),(1600,5963285946135070703064830202789928),(1602,15101173908),(1603,4464575992130506661895),(1604,66524950208553),(1605,140202833739929),(1607,463926291520200745),(1608,1013431975908999325),(1609,8302039256846172422268),(1610,118210453495974),(1611,7181353014),(1614,121509860581509),(1615,562980193548083225),(1616,292768063391268881),(1617,2555846072995808093765112258986025),(1618,123708816695429),(1621,752158319288533062),(1622,127008492937351),(1623,12282208403),(1624,17114603677),(1625,4685936901221664596009),(1626,38388006918186353922916405),(1627,4686035998007800373303),(1628,3468384250457051414550),(1629,123709823770784),(1630,144296838723723621971026709771024144056324),(1631,1153061706366836926),(1632,968374535467376775),(1633,571992890830938160),(1635,68723436593188),(1636,3579060193706555678737),(1637,2576128490155799620174094440783916),(1638,292763115588919313),(1639,727940178971584252433408524294),(1643,170161456337575601869779096912309474443270),(1645,62266801009150399167463567),(1646,1000287590675154024491852832804),(1647,563017029805056045),(1648,14610384306913283522592),(1649,563000534513369133),(1650,3247018815224130453511),(1651,238715522013962260),(1653,8301904129062719258757),(1655,27204004155144888637243396),(1656,140754603008190),(1658,8301827550826086908040),(1659,1008890439305035872),(1660,84122438541432),(1663,1801492083522560018),(1664,262470492332655769768214151186),(1665,69826371084375),(1666,572025879535558743),(1668,101167352086678),(1669,9408884439711967740076),(1670,29139474259987),(1671,2576128491667288936085707345477676),(1672,707149264137011320),(1674,70126220505421030774726681),(1675,252559716987521837668862312452),(1676,1035927977974374454),(1678,262463237744553761983627837444),(1679,126452159684713),(1680,562985690300915729),(1681,4612122903329531928601),(1682,19948751844240868136501252),(1683,2028404386586195586886435954900998),(1685,1008926177124515936),(1692,572013781216305199),(1693,122060220588179),(1694,1153061707239137463),(1695,103912372674668),(1696,8744747577974843482260),(1698,119687567288493311217205314),(1700,6789122479188066992252),(1701,14765203589),(1702,1153045214564720793),(1704,391847256133115929),(1707,5645383810372063952950),(1708,572025878663061566),(1709,262474421489161483201370275844),(1710,106113677393944),(1711,968375087236694169),(1712,869283249036984348),(1713,2804215876716876439558),(1714,828750302635278483),(1716,828750302635253896),(1719,104465954168871),(1720,572024229798355023),(1722,855785096552431751),(1723,3247018800378709876743),(1724,14905446628856175190060),(1725,423386749323370515),(1726,17614218290707897049534109230584750124),(1728,123709957873817),(1729,968375085223272584),(1731,4612122919274195165209),(1734,8302034753246813429788),(1735,574473998380409084658464571447),(1739,262474118076930293647676858374),(1740,8117414157133615939717),(1742,140203236532443),(1743,14905541226988472623148),(1746,15101255863),(1748,2150190453584401461496005454520324),(1750,698236568946338024480699547666),(1751,106113677393948),(1755,572025875844210733),(1756,563009333223759925),(1759,9445881511203122577612),(1760,14905446628856040955950),(1762,563000534983155748),(1763,88520954478620),(1764,88520953921552),(1766,8486511133004046704681),(1767,68725852823612),(1768,3246771085906328821767),(1769,8264848494286016135264),(1773,8265109703064537825376),(1775,69827377635407),(1778,454899300049502253),(1781,15100780677),(1782,869294794445946934),(1785,141302344679488),(1787,1013411083510292628),(1788,100615448461432),(1791,84122774044792),(1792,3247018800379179769876),(1793,123710025072760),(1794,140202699489400),(1795,84122774044726),(1796,144296839149656702550584573363150118862852),(1798,8264789916149140955165),(1800,140754602909886),(1804,77077581158981454863286429),(1805,31435797993673398306627605),(1806,8560325195776425787526),(1809,3837386691973973352455),(1810,1035927981732978822),(1811,262463237633904823839481896966),(1813,981893583572369541),(1814,171519926963825246001728762837231802195990),(1815,1013429776953213048),(1823,123615875086315979421130761),(1824,824253300950188182),(1825,26598581879519061104295941),(1826,307041168638461097597651427356),(1827,864775251229179968),(1831,544755883902032456779906056312),(1833,571992890830938144),(1835,3579091737048439324689),(1837,2150098845719558045365482201071620),(1840,3247018792682598375431),(1842,562979093835259945),(1844,6752215479142052896888),(1846,3246919706893256671252),(1849,1153061707440578720),(1851,126451891085411),(1855,1144040757646008425),(1859,1035911485299957784),(1860,702628069370552348),(1862,9408668240540165521570),(1866,2150185501824687082370019671310342),(1868,122106193731489567527501856),(1870,10847144912193109417993),(1872,127005875118215),(1874,123709823656081),(1875,122105418783588687511167017),(1878,65965089389670053909351535265074847765),(1880,6752256010983574044704),(1882,28715272128123324644622344),(1887,32989308690452),(1888,2576118587844780141161545656901636),(1889,299612320325443395514253123604),(1893,4685864843627626668057),(1894,292763115857379348),(1895,36573585135079029607907335),(1896,1013415480079679516),(1901,1137457798975235725733048091280235451706916868),(1903,572007186361409558),(1906,571987392802971689),(1908,1008890439170834528),(1910,262463237855265752723526688774),(1911,454896551404675113),(1912,454892702778236933),(1913,31435797894589808457883654),(1914,29319698144455138075713561),(1919,3800421122591875735577),(1920,7084369465202650300469),(1925,702645114888167556),(1927,8191250689517230932103),(1929,67294276875113889915846157713799266308),(1933,1008926177124458592),(1935,1010196854899879905402200621122),(1936,1044949475913834641),(1937,77378373754333265394868369),(1939,3246865670295267778565),(1940,17614035662355989179312936250324959236),(1945,1365185175439622160390),(1946,544749234625507592137553805444),(1948,15089733919008555704326),(1952,1035933475532513344),(1954,468430990323638319),(1955,127557309071495),(1957,4464503909244010176532),(1960,14631444613),(1961,3800452665933490757639),(1964,69825297080375),(1965,127008022913177),(1967,140203236270263),(1968,12885925995),(1969,1572971),(1970,58830851842089),(1971,123709756670112),(1974,101165338640517),(1980,7932987261437885997188),(1982,67793163348703774077333719437120110609),(1988,828750302635261968),(1990,4612122919274195165201),(1993,968374535534575763),(1998,292766963879583761),(1999,572024230267854903),(2003,269902968640626434001976442908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2517491 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2c4b585d50fa5 0x942a3858d0fa2 0x40404f8b150246 0x180c29887e28157) (w 0x1f5c70081e703d2 0x15c44b587d31a7a 0x4241e5858d1202 0xc0409180250a8e)) (q (w 0x27c3e886f10156 0x443ea81010fb6 0x57e1df8a5e8157 0x942a381090b1a) (w 0x1f6c04f87d10246 0x48e05587cb0202 0xbd474a8f5314a1 0x1f4c22b84331a1e))) (q (q (w 0xd4c10389ab0dd6 0xb7c36184cd0d66 0x57c211836306d2 0x151c07f89010ae2) (w 0x1f2c1df81230b4e 0x27c3dc844d0156 0x1f543e881010fb6 0xe1c22440ab8022)) (q (w 0x8fc20181238692 0x9064f983690fae 0xf842018d510fad 0x443ea81010fb6) (w 0x7d460f8e988547 0x1f8c03d857e854b 0xeb42238bd10692 0x94102856f14be)))) (q (q (q (w 0x4043ed82a30636 0xb1600887d50fa2 0xd243f1846b0e51 0xd7c2238bd1063a) (w 0xc6c0128205075a 0x1f4408087db0546 0xb3e0558811058a 0x35441868edb14a5)) (q (w 0xe1c3eb8301825e 0x1efc14383490892 0x1b4435586bb05be 0x40c1678dc50d9e) (w 0x81415182c50216 0x942b787b9089a 0x1f4408087db0636 0x2ac40880110faa))) (q (q (w 0x2d4425f8a96858b 0x1a7c292867d147e 0x1bb4056848b096a 0x1964306860f0692) (w 0x4043ed831b004a 0x8fc05588110fa2 0x1aac0818300859f 0xe1c36682410fae)) (q (w 0x2d7c5a88449075a 0x8fc1228349059e 0x94102856f0486 0x1f6c37682a30636) (w 0x1f4422687b90202 0x2ac40880110faa 0xd245a842cf8f7e 0x90411a83ad0c82))))) (q (q (q (q (w 0x90610286ed0fa2 0xeb41c38a150fad 0x1bb41a48b510892 0x1acc3b942df840a) (w 0x2cfa180c3611de6 0x2d4430c831d0e12 0x11ac18083ad0d92 0x1efc120810305be)) (q (w 0xb142ca82a3059e 0xc6c012856f0dda 0x1f543e881010fb6 0x90605588110022) (w 0x1da41f88ead1359 0x1dba151c7510e9a 0xfc408586b31e26 0xa8c6db82270f4e))) (q (q (w 0x2554582870f08d6 0x9043e986b70b6e 0x4043ed856f0f96 0x1f44663844d0f72) (w 0x2ac40880110faa 0x4b44b287a68547 0xfc43b48bd90e9a 0x1adc2b7810b0962)) (q (w 0xb162db89550e1e 0x26b4167c22709fd 0x1c3c66382a3058a 0x9043e985b712aa) (w 0x1f5405588110f96 0x1f4408087db0022 0x2592151c44d0f72 0x2c2c1b188d3025a)))) (q (q (q (w 0x11041d6896b0b1a 0x91425887d7070e 0x27c1a487bf0486 0x8144aa83e10e1e) (w 0x15bc12087d30b6e 0x11343dc80110faa 0x20443e8831b004a 0x9608087db0156)) (q (w 0xa8c012823f0f7d 0x3f2012c9010f96 0x1a54670409f9cc2 0x40c38086fb176a) (w 0x398479387c511d2 0xd0207ec3bf0782 0x1d6c670832f0b2a 0x40c5ec86fb0e06))) (q (q (w 0xefc2948e950216 0x348c17d856f03f2 0x8b401587d88483 0xbec07e87bf0482) (w 0xd45128d23037e 0x113401281f91202 0x20442b787d10f72 0x1f5408087db0156)) (q (w 0x9600780118022 0x8b439c86fb19c1 0x20e400a87f48057 0x2ae1158930802b) (w 0xd92151cd0d0571 0xae6085816b005a 0xb1613784910051 0x3db216fc387099d)))))) (q (q (q (q (q (w 0xaa21a0c38b0282 0x2f5a1cec38b0136 0x92c1fd43c18a5e 0xfc61c382a906fe) (w 0x6221fdc38b1abd 0x62608483bd1c86 0x240c4a1844d83d6 0x12d6334897a88d7)) (q (w 0xcd619f833505a5 0x5f4688847b1881 0x12fe1c5809b0292 0x126a267c0131011) (w 0x2aea289c09b015a 0x294a295c26f070e 0x1abc0978a430c42 0x14f60478cea8a5b))) (q (q (w 0x35a40bf81450049 0x14fc02f80248a7f 0x18dc092838280bf 0xcc124457b84de) (w 0xedc1a98cc706c6 0x7222bec73b0e9a 0x8e41468da91ac6 0x116c265849500de)) (q (w 0x23ac43d8dcd16ae 0x8fc4d1891d123e 0xf545fe80ad1236 0x2a540ab8025004e) (w 0x247443f80ac82af 0x54c01283d517fa 0x4940ab88c1029a 0x32cc0704153902a)))) (q (q (q (w 0xf560a985668473 0xf5429282c31679 0x246c40a8239123a 0x246c11c891d08f2) (w 0x2e4c0774239902a 0x15c0b540ef8c82 0x3dc2a3405780a2 0x24c69588110b0a)) (q (w 0x126429285190112 0x117c16143d58926 0x2cf423c83d5092b 0x18e432089a3132a) (w 0x15cc48d85711216 0x125624a8b3c8aff 0x34ac01b85850a8d 0x1464299805d013a))) (q (q (w 0x124c24c83d50a4a 0x265459e8479092a 0x16a4056409d8c86 0x20dc01b83cb0932) (w 0x16146388547124a 0x249201bc00f1236 0x38ac41b80930bb6 0x1256007891b05b6)) (q (w 0x242c24a80370ac1 0xad201bc5730ae2 0x204408c88370796 0x24942a1800f1642) (w 0x15cc48d85711216 0x15c42f0890a892b 0x32ac1c245438ae6 0x150c493895507c2))))) (q (q (q (q (w 0x34ec42385af08ce 0x181c2a3881101ee 0x24942bf809d123a 0x246c0ac85711216) (w 0x2a6a07bc5731182 0x15d4637897b06a6 0x126448e8f5108ce 0x27432d865d093a)) (q (w 0x3dc2bf84db0126 0x246c4758159001e 0x242c4608bc3015a 0x3a07bc5710ae6) (w 0x3de07b858d01f6 0x1aa42c485451f25 0x3de42b288110ace 0x2f0c432846308be))) (q (q (w 0x249407b89268a87 0x15c448588c10a86 0xa2446040f78ae6 0x15162b985711216) (w 0x15142bfcc9f001d 0x15142bf80f68a8b 0xf7c1f68c188a8b 0x332a1efc91f11d6)) (q (w 0x12d41ef8af30a76 0x34e46db86b50762 0x247c47585710d6e 0x1a2c27c82450ae6) (w 0x31c21efc60706a2 0x2b44e144b5993a 0x26740448c231a56 0x256c25a88651022)))) (q (q (q (w 0x14ee2b985711216 0x14ec48d86410929 0x256c25a89f7138e 0x2ea24ac5711216) (w 0x34aa05dc95b096a 0x242c4ad80bb092a 0x34aa24ac8650ae2 0x14ee43280bb12b6)) (q (w 0x6f22bfc3b911ad 0x17361d683bf13a2 0x4744fb8a3f1a55 0x4fc09c80248b9f) (w 0x80467b81788bc7 0x11d470e45e98136 0x4c2318e2b015a 0x12dc08e809b0bd2))) (q (q (w 0x171632085c48bd3 0xe2455a457f8afe 0x16a443783ad1182 0x171446b864110ca) (w 0x18561c48a1e8c1f 0x15fc48e86ed0c1d 0x17a42e288d713a2 0x27dc29d89251236)) (q (w 0x3c29dc5cf023a 0x230224ac495102a 0x4940a4891d12ba 0x308c187846708f2) (w 0x125624a89228b9f 0x246a2f4c3cb1249 0x15fc492460f8b8a 0x124a2bfc91b1246))))))) (q (q (q (q (q (q (w 0x117c29282cb090a 0x1e0424946199a56 0xad2310c91d1236 0x18f430c8d3d0b0a) (w 0x171446b86ed0796 0x161648d8925123a 0x10142c28cbf13b5 0x235c3768eef1182)) (q (w 0xf2c2bf891b0b8a 0x248c24a8837124a 0x251458088c08b0b 0x18841ff84670abe) (w 0x235c376852509c2 0x173c69589250b8a 0x2474491858512b6 0x219448d823f0afe))) (q (q (w 0xe2434689b289c3 0x235c3768eef1182 0x24941e5891b0b8a 0x138424a883710ca) (w 0xe72270c00f1246 0xda4460823704da 0x157e07f8ee913e6 0x2304703838b131d)) (q (w 0xe2c0be457f93e6 0xa22c2c8c11c0e 0x95411b8429063a 0x185c50a8de51c12) (w 0x434082858506a2 0x247c475855f0afe 0xf1448580ad099e 0x186c4dd89251236)))) (q (q (q (w 0x125441b800f0136 0x9c4318457f89c2 0x185c007427188fa 0x6c4608bb304aa) (w 0x242c48d8925078a 0x247c2bf891d1376 0xaaa2bfc495106e 0x10c4774831d04da)) (q (w 0x21942678ad302fa 0x3622c2c38b0136 0x9b44a040d9811e 0xd244d945cf828a) (w 0x9fa30cc0d70dda 0x138430c427f8d3a 0x2a2270c57f11ae 0x175c5d340a98922))) (q (q (w 0x1bb40568a051a56 0x26ba2bfc95b11ae 0x246c0568467091e 0x158478d83d4891f) (w 0x2b44ad8c230ace 0xd2448e89a3091e 0x15fc49186ed0772 0x27d448d43d591ae)) (q (w 0x159a247c1090bd2 0x3a02ec47b00ba 0x12541ea8837091e 0x20da1eac4e1102a) (w 0x138440a84950a8a 0x248a247c9251246 0x125600789250c1e 0x248a1eac3d5091e))))) (q (q (q (q (w 0x1516485848f8ae2 0xf56270881507aa 0x15a42b1814d1021 0x54c29282c289c3) (w 0x5644ca8479167a 0x31ba0a9c00f1246 0x20dc31480f71b52 0x9c01b84b508ce)) (q (w 0x268c1ea891f11d6 0x3de48d891d0c0e 0x3dc408814f0141 0x150c5e1836b096e) (w 0x24744d186070d26 0x15fe1ea89271236 0x1aa428c815703a5 0x32520abc8651a56))) (q (q (w 0x204454a84671956 0x15fc0ab84ad01ee 0x2f0c2a189250d26 0x268c1ea892706d6) (w 0x246c48e86071246 0x124c23383de81ef 0x246c22f8525124a 0xf544938239015a)) (q (w 0xb0c27044ad82b2 0x1aa428c8bfd0587 0x8e405688651a56 0x12b40ac83d5124e) (w 0x24744d180f71182 0x3c46b892302a6 0xb0c23180368473 0x12dc49283df08ce)))) (q (q (q (w 0x3dc46084ad0472 0x248c0a9891d1346 0x235c1ea89271236 0x25f201bc545001e) (w 0x205207bc0d70136 0x54e46b80370416 0x11ec0a98ee91865 0x159c46b8037102a)) (q (w 0x54e01b88150292 0x8e61c48cc117d1 0xb0e01b836d1029 0x2ff40a180a11ea1) (w 0x2e6423c8643004a 0xdb61618037102a 0xab21efc20b1469 0x3ba41ef447b8692))) (q (q (w 0x246c11f828d00de 0x50c07b863f04ba 0x2304161836d123a 0x2054491800f02a6) (w 0x34aa0a9c8d7006e 0x21ac48e80b717ca 0x35844fb819b1182 0xa341e58255106e)) (q (w 0x8fc77488110b52 0x25c04380910c82 0x3c48f806f0136 0x235c491891b124a) (w 0x3272161c037102a 0x352c41b891d17ca 0x9432b886f04aa 0x4e409f80d714a6)))))) (q (q (q (q (q (w 0x247c0bc8181024a 0x20da09cc00f1236 0x4e407f811d0766 0x54c485820b0586) (w 0xdc40a88d7001e 0x36c7748180827f 0x82c09f864101ae 0x205446b89231236)) (q (w 0xb7a09fc2c3006e 0x18e432089a304de 0xfc4129436d9236 0x9bc15582a9067a) (w 0x3ba40be42538922 0xb7c1efcad304da 0x94c1f8c0ad099e 0x4fc460838910ca))) (q (q (w 0xdc40a81530586 0x358413a415391ae 0x54c2d483cb106e 0x4fc460838906da) (w 0x248c492891b0586 0x235c01b8815001e 0x3cd4056855e806f 0x21944b5858d1a96)) (q (w 0x24942e2838b077e 0x246c01b83d5124e 0xdc2e28924827f 0x4fe09f800e82a7) (w 0xb0e0f38baf1b8d 0x3fc6e984a1106d 0xdb4161817886db 0xfa41a88435024a)))) (q (q (q (w 0x249c01b813f1182 0x4e009800f07aa 0x5e407f85ed1249 0x249c01b83e90586) (w 0x23040098ddb07aa 0x1842009c00f027e 0xc0c687865b052e 0xde44a486b106ae)) (q (w 0x2554564854f062e 0x30a2161c6b707d2 0x3c1df8a150c1a 0x242c49286b70586) (w 0x4fc460891b0026 0xf54493891f11d6 0x300429f4013806e 0x4e0098922827f))) (q (q (w 0xf5449381610869 0x4c40a800f006e 0x58462b892482c3 0x3c1ea892707d2) (w 0x28140ab4161806e 0x2742e2857f015a 0x205401b800f1236 0x248c0b088c10026)) (q (w 0x4c40a8545124a 0x2761df89248027 0x5944f94157806e 0x205400781571ca6) (w 0x58601b83d5124e 0xcac5cc84371239 0x25c04887f31022 0x1bc01b81610136))))) (q (q (q (q (w 0x246a0b0c9230026 0x4c04d815382a6 0x54c0074165801e 0xe0414d838482a7) (w 0xb240a7842b07c2 0x55c04980991022 0x2304007816502a6 0x248c009803702c2)) (q (w 0x54c043801282a7 0x1fcc1648ca082af 0xfa40ab80890106 0x54c0308bc11182) (w 0x4c01b83d5124e 0xe04189827c80c3 0x3a041c14f172e 0x246c01b89230b8a))) (q (q (w 0x123c40a4037924a 0x4a030c0611216 0x4e03080370136 0x5ec0bf80851dd1) (w 0xab471282a8806f 0x53e437891a80c3 0x79c6e383c50b09 0xe2c49280ad006e)) (q (w 0x12542a4861b0282 0x14cc7068bf4806f 0x28141d88a23034e 0x199c04d80ad1236) (w 0xdc46083e91f3e 0x23ac20e86f3092a 0x249435b86d3123e 0x3ba409c40379246)))) (q (q (q (w 0x82c06b809b01b6 0xdc46b88c10273 0xaac26783de82a7 0x54c04d83f082af) (w 0x152430d886501ae 0x920a9c03711ae 0x35840138c690336 0xe9466383cb1716)) (q (w 0x321c11f85a90d26 0x56448f891b0c0e 0x248c0a989250d6e 0xdc46b8389001e) (w 0x5860a788c0806f 0x268c0078153006e 0x32d201bc61b1246 0x9bc1c588eb150a))) (q (q (w 0x5041ee4153923a 0x235c48e826f0716 0x249401b800f02a6 0x32d420188d682a7) (w 0x23ac0a0838107c2 0x5960078925006e 0x19040d3c23f0601 0xefc3678c29099a)) (q (w 0xe94087429b8d6e 0x235c14d891a8587 0x54c00781650712 0x54e49189250026) (w 0x19042c3812501ed 0x4e446b40f791ae 0x230401b88eb03a2 0x4d209cc92502a6)))))))) (q (q (q (q (q (q (q (w 0x8fc59c8b6d1a1e 0xa841e581391096 0x1d1407b81590d96 0x247c35b80f90ea2) (w 0xd4447581d11b6e 0x230400989251236 0x4e6491803702a6 0x1adc32d8d0f0ce1)) (q (w 0xb4a0b2c7570f9e 0x63c05884410666 0x70c40883e101ae 0x13f408e8a5b0b9a) (w 0x4e441b804b00aa 0xa842c683ad0796 0x247c43281650d96 0x3e41a88db71236))) (q (q (w 0x74446b820b0d6e 0x2304492803711d6 0x9145ae40b182a6 0x4cc09880f710ee) (w 0x16f421086af0ab6 0x1d443a280b10866 0xd446db891b123e 0x4c0e886b701f2)) (q (w 0x24940a988c111d6 0x335a01bc0371246 0xedc2de8af100aa 0xd4401b8f5907da) (w 0x230435b891f11d6 0xde007892502a6 0x2c613784910555 0x286a07bc22b1235)))) (q (q (q (w 0xee449341398c82 0x3dc4914153806e 0x199c37686e281ef 0x2b4a07bc40501ee) (w 0x26c0be80ad099e 0x173c77480d710ca 0x8ae3a687f882cb 0x26b44f983b70005)) (q (w 0xc061db8ebe8537 0xc4e2ac84ed0aad 0x58401b8945124d 0x54c48e800f024a) (w 0xdc07b892682c3 0x24740b0887f1182 0x10146b7800f02a6 0x58443f88c10712))) (q (q (w 0x24740078037124e 0xf2c39940f782a6 0x230441b82ad06a2 0x59429d8349015a) (w 0x248c2a489250136 0x54c0078037124e 0x55a07bc0f701ae 0x219404d80ad0162)) (q (w 0xa20a9c38b0a92 0x3c58982370136 0x235c49281531182 0x121a0abc0ad01ee) (w 0x349c0e081bf0342 0x17b452986170266 0x3c1df83511626 0x23040ab82551812))))) (q (q (q (q (w 0x56448f88eb02a6 0x54e49280f711ae 0x1044529812500c5 0x11c41b800f031e) (w 0x235c01b892710ca 0x9543f9892501ee 0x23040a0890880c7 0x249c432829500c6)) (q (w 0x5ea031c31d006e 0xaa4100808f19ee 0x17b411b80ff015a 0x11c41b800f1626) (w 0xdc4938e8d1182 0xc7449280f711ae 0xcd41a580630fe6 0x11e0a9833f10ca))) (q (q (w 0x373c25183131af9 0x4c4758d7b0a72 0x35e43da8925006e 0x43c07b88d7123e) (w 0x185c6bc83710e46 0xefc0ac891f0486 0x235c4928b130066 0xd8c214891b01ee)) (q (w 0x289446081ef06a2 0x11c007838b077e 0x54c18e834b0fe6 0xde49280f711ae) (w 0x3dc023c5c511ad 0xdc48d8923124a 0x9b41c140379152 0xfac3358ac880c7)))) (q (q (q (w 0x301424685dc81ef 0x181c54d86db12f6 0x90c30941538d6e 0x16dc7a941578cba) (w 0x1cc59b41618ade 0x41412d8a1b051a 0x1141e383b51c4e 0x3bc4777823f0392)) (q (w 0x19c13e407386a2 0xd241a18e8d13ba 0xe1c202844305c2 0xd24125802880cf) (w 0x59604980ad07fe 0x224056826d05bd 0x19841a981c88383 0xa5615d83ce84fb))) (q (q (w 0x104a170c32b086d 0xd0e114897b0e4a 0x64011801f0021 0x206464f883a86af) (w 0x91c1ab436d9276 0x92123c225104e 0x66011801f0032 0x209c00fcaa90ba6)) (q (w 0x294a011c2251a9a 0x621bcc02904aa 0x209c62885d10b8e 0x216c00f86028703) (w 0x21404780108763 0xba417782ac8023 0x23e01b890a810b 0x926124873d0f81)))))) (q (q (q (q (q (w 0xb32174cecd0629 0x11ac42142cd8af2 0x92437042ef9042 0xc5606180188493) (w 0x14040a1830f0031 0xc36092830c861f 0xdac00281d902d1 0xc0417a842283b3)) (q (w 0x1aec1248cc6878f 0x12e41e3810b177a 0xbec2be875b065e 0x7e40df8b670856) (w 0x17ac6714249877e 0x196c6dc432f837e 0xd8c7a28bbc87ab 0xcbc26a43dd8602))) (q (q (w 0x2c4c01983510992 0x11bc667432f8bda 0x2f3a1efc607045a 0x7cc2c8402f805e) (w 0xaee15d816887e3 0x104e0b48e3f02dd 0x122470884190031 0xd24376848b0816)) (q (w 0x135c2a04423815a 0x2b404d80d7044a 0x52e0a583848853 0x103c00883350161) (w 0xe2c1c1837f0276 0x9bc317440f84de 0x1c7221bc4910cea 0xcc08784c70102)))) (q (q (q (w 0x2061218007800e 0x43e2178ea70855 0x26b2217ca3d10fd 0x1147134285850a) (w 0x2abc02f446b86a2 0x1f603e828e80bf 0x3a72147c4051e45 0x8fc50d829105fe)) (q (w 0x123e20b88cc891b 0x2c9a24ac3511cc9 0x1af43a844a3876e 0xf8c1df87cc895b) (w 0xc7c07e44c987ce 0x3f60fc8b67037e 0x318a263c4c71625 0x7e41a88c1505d2))) (q (q (w 0x131e26385ec85d3 0x3db42b38d831339 0x135e1c581490136 0xba2018c3c50061) (w 0x7e460889f3075e 0x5c00e802485d3 0xc6c41640178042 0xf3c410401d9182)) (q (w 0x25ec49840219086 0x62445c43c59276 0xc20c4c005105a 0x7ac0c4403183e6) (w 0x271c3544189905a 0x256c25a80bb133a 0x1a3c37444e1802e 0x18412584890822))))) (q (q (q (q (w 0x26742318093093a 0x15844dd814d0722 0x5c05685650ad2 0x7600e880a80c3) (w 0x4f41f083c512ce 0xc8c4ce86e50cce 0x1aa423384e102ca 0x10642b0827f024a)) (q (w 0xffc16080ad0aca 0x5c03083490dda 0x1c2f64061967a 0x1e4068b130062) (w 0x3a0b2cae514a5 0x3a2441d406180c2 0x158474384e10636 0x26ec03089a31a3e))) (q (q (w 0x2d7a030cb3d001e 0x2492125c2b30812 0xa2403040218042 0x10bc1b64061807a) (w 0xa2626484bc84ff 0xace466842f1275 0x184159827f0039 0x2cf42b084e11376)) (q (w 0x2034018880084ff 0x171441742b38012 0x171440b42c19072 0x3ac160831b101a) (w 0x158409284e10042 0x18413f8c3d0aca 0x246c4f580468043 0x3c0308021124a)))) (q (q (q (w 0x47c0804021807a 0x2b404d8a04808f 0x20ea075c01900c3 0x82080c83910de) (w 0x2b424e40218bc2 0x2d3c2d08f0a84ff 0x124c268809309a6 0x117c23c89950932)) (q (w 0x9bc1fd42c1802e 0xdb62ba80188647 0xf164d6876513e5 0x80c62d831501d1) (w 0x621ffc34b062b 0x316c18a84098a42 0x3e7c64b44118696 0x1b7a217c6530c9e))) (q (q (w 0x2902183c3ef060e 0x10b417a405b80b6 0x39141b244899cca 0x80c208449986c6) (w 0x203c1ff87fa8823 0x27dc47643ff97b6 0x2f144ad80bb0896 0x16344a684c9802e)) (q (w 0x13464a585971082 0x31fa269c1f90fd9 0x138608e8201097e 0x232c5e18caf1201) (w 0x2cb4270881f09a6 0x10742c684d118e2 0x13464a585971082 0x3bbc4658caf0719))))))) (q (q (q (q (q (q (w 0x2104638892f165a 0x621c6c017077e 0x165c1c644d38bb2 0x20e21c6c58d09a2) (w 0x252a268c817023a 0x35a4012438d871a 0x138604d89ff1176 0xe361c6803d1245)) (q (w 0x324375824f0031 0x117c00c40c9840e 0x296c06f81de849f 0x5c102814d031a) (w 0x37c4ce856281bf 0x281206fc01718e2 0x37c58189c7104a 0x37e63880ad165a))) (q (q (w 0x63452d806d0375 0x1b600b82050232 0x37a0ddc20503f9 0x21041c688e10b1a) (w 0x7f6491894b0b2e 0x232c2018f0f1685 0x94656893901c2 0x24bc1028c71165a)) (q (w 0xe3447085971082 0x177c16d44ed8b1a 0x2c8401245218bb2 0x21040fe84ed0a42) (w 0x248c40f894b0b2e 0x13b60a68a6483fb 0x165c42081fd0232 0x21020fec9231296)))) (q (q (q (w 0x248c4a585970992 0xf40fe894d0b1a 0x5ec09e801083fb 0x7f41c689830302) (w 0x352c0a389948a43 0x24bc2908c8f1272 0x47410b854708b6 0x248c4a585971082)) (q (w 0xe3447081fd0b1a 0xcf46844147807a 0x6ee1c381bb02aa 0x7f65ed8bfd1795) (w 0x252c53084231299 0xe3600b88411246 0x108e2d585a30031 0x16ac2d186a903f9))) (q (q (w 0xe3400b80ad01be 0xedc1e4875081bf 0x621c6cae503fb 0x13244ad80bb0b56) (w 0x11cc71540bb802e 0x12d40498463096e 0x248c057894a88e7 0x207c08480df11c2)) (q (w 0x1486281894a8993 0x132442080bb129a 0x37e06f88e1028e 0x207c42081090331) (w 0x92264c9230333 0x32bc5e18bf7096a 0x2fdc25a8b2c8a73 0x232c0708939132a))))) (q (q (q (q (w 0x2ec4a6892f0a72 0x37e26480df103e 0x2ec4a681470a41 0x6206fc4c901be) (w 0x17e424e40e18142 0xb4e00b82d2893b 0x28a21fec01707f9 0x5c54b44c9802e)) (q (w 0x105600b84148a43 0x23c229dc01715a5 0x5c3f0453f802e 0x150e00b8bf28a83) (w 0x1aa22a2c0171869 0x5c720454f802e 0x158600b8e188abf 0xea22b1c0171e69))) (q (q (w 0x5c19d43a9802e 0x15f600b8a908677 0x5ca12bc01704ad 0x5c4344173802e) (w 0x161600b899c8aff 0x19a207c017081d 0x5c2734067802e 0x161e00b861489cf)) (q (w 0x94a054c0170151 0x5c19a4253802e 0x12be00b84ae866b 0x37a00bc01709ad) (w 0x45c00840df807a 0x414086813689af 0x26ec4a6413786a2 0x252c0f980df05d6)))) (q (q (q (w 0x26c5f445919082 0x5644cb80df0b43 0x24ba2d1c8e101be 0x232c4a583cb1dde) (w 0x24022d5c5a31082 0x52411c8f6d0106 0x238406f85ab0712 0xcfc35040838b46)) (q (w 0x9ac68486870cc6 0x50c056838b07f6 0xa1c4a542398a02 0x21041de8147125e) (w 0x2f6c4768239028f 0x14042c888cb0142 0x240211cc0df0286 0xc3c0dc852508c2))) (q (q (w 0x26c05685e1133e 0x248c041823901be 0x37c1ad8083028e 0xff42224083807a) (w 0x6e637684e6828f 0x8e606f811d0105 0x8e459484ed1201 0x238410b81430236)) (q (w 0x2f2a11cc0df0106 0x46c08a85851386 0x20c100814318fe 0x2b404d84bf01be) (w 0x45620e808301be 0x32cc46585390105 0x24e411c8115129a 0x37c1ad80830176)))))) (q (q (q (q (q (w 0x81419e81468107 0x169400c40bb8992 0x4561de89fa81bf 0x210a0a3c4cb1361) (w 0x21ec38042398a72 0x24746d288c4861f 0xfee6d2891a86b7 0xb4a1fec03d11ad)) (q (w 0x15bc5234461831e 0x16dc0ba8922897f 0x2ce70180b282eb 0x16ec4aa8a5509fd) (w 0x13b637786e489cf 0x161609783511c59 0x11022c8c3a51831 0x10322d1c2050a42))) (q (q (w 0xd342a1818f069e 0x232a1a7c2050806 0x103604189150872 0x158451686971299) (w 0x20c48a844707ae 0x7dc70043d79296 0x15bc46584b707fe 0x10e60418915103e)) (q (w 0x1fec299806d1655 0x10e421180e303ee 0x207c04189150692 0x15bc278406d9196) (w 0x2a2c1798b86896f 0x1fec40785330396 0x10e4071806d03ee 0x2454376894d096e)))) (q (q (q (w 0x2b440f88cb0106 0x2532036c2050692 0xf5c1f0840b1ab2 0x2104102894b00da) (w 0x207c0418915081a 0x21fc4708349015a 0x245440f88cb025e 0xec2036c9390106)) (q (w 0x25fc071c6f10a5e 0x238403683b19246 0x25341f08d5880db 0x15f40b98b11088e) (w 0x2caa1ebc2051296 0x7dc6e8440d8a66 0x37454585208873 0x34544a644b78a66))) (q (q (w 0xd241eb85a58dda 0x232c77a88410c86 0x20c48a881f0ade 0xe4c2d2857c87af) (w 0x15bc77a884107ae 0x2454321881f1196 0x238403683b10106 0x9ac04982de80db)) (q (w 0x23b422f849285bf 0x2ee4708848517b6 0x252c2cb8767129a 0x2b42018083122a) (w 0xf5e42088e10382 0x25344a585b717e1 0x21040f683d70dda 0x207c2b7806d11c2))))) (q (q (q (q (w 0x921ebc083122a 0xf5c65785a305be 0xe1c1a480ad0806 0xb7e03688e10382) (w 0xb7c40f85db1295 0x291433484aa87af 0x257c30f816d1a0a 0x16dc2b781f700f6)) (q (w 0x103620687fa8b4b 0xeb44fa810b0b4a 0x207c49f88ff088e 0x16ae0418915040a) (w 0xc741a687290ff5 0x1484606894c8b9b 0x100c2e684470b56 0x24bc11f863d103e))) (q (q (w 0x16ae4a58caf040a 0x169618c810b0b49 0x1fec299834d1655 0x16ac376894d0b4a) (w 0xf5c4208caf1296 0x207c49f88ff125e 0x245449c806d11c2 0x37e216fc2df0106)) (q (w 0xe1c0d980b10126 0x3662058c4030692 0x63c6fc836f193a 0x5cc2238543069e) (w 0x81432184030afa 0x19e472782d282e7 0x63c17986a10cee 0x3740de81c317b6)))) (q (q (q (w 0x1004290418f8c86 0x2f9c0c741b3887a 0x8140fb831901fe 0x21040b981b30162) (w 0x3d7c4a685b71b0e 0x245440f856f1296 0x238403682df0106 0x361c4208caf081a)) (q (w 0x1b47af894d0b6e 0x15bc16f894b11c2 0x5ce0418915103e 0xd3c3fd81251465) (w 0x361c4208173069a 0x252c7af894d0b6e 0x20c48a881f0ade 0x238403682df0162))) (q (q (w 0x12aa036c8e10762 0x16640d540b192be 0xefc2dd85bd0f1e 0x169c51f80c882e7) (w 0x25ac7d386cc8193 0x3ad40b7418f8d6e 0x12ac05181728357 0x1dc52280a38df6)) (q (w 0x4240d585bd0b76 0x299a0b9c129025a 0x84405980b90186 0x118c0b981b38ff6) (w 0x14bc7368111140a 0x248c4a581ab00de 0x42447f893f0b6e 0x207c03684eb1082))))))))) (q (q (q (q (q (q (q (q (w 0x157a0b9c083122a 0x1c0c05141bd84de 0x39da051c5bd0b76 0xd5448086b51596) (w 0x1dc05141c381da 0x6cc08481ab00e2 0x117c231892f0386 0x14bc0b9854b0222)) (q (w 0x252c0d5806f0d6e 0x23fc49f85b71246 0x1b427588410212 0x28e0418915103e) (w 0x28c05689f5125d 0x2104084806d077a 0x42405740a3903e 0x5ce45880ac815f))) (q (q (w 0x17ec5338609125e 0x2bc491852f0dd6 0x424051894d1296 0x16bc40f806d1082) (w 0x16bc0ba89148147 0x188a057c0830146 0x5d62b780770df6 0x80c5958a2f0675)) (q (w 0x4b409481750ff6 0x32bc0d58169024a 0x24fc47f8e011196 0x2f6c0fc856f0b5e) (w 0x207c4a5806d147e 0x245405180af129a 0x165432541758106 0x5b452281ab8956)))) (q (q (q (w 0x15bc1df893f11fe 0x24542da85b103f2 0x20c4a5806d125e 0x6ce40f81750216) (w 0x1c60388f390355 0x1c43fd82990629 0x2f6c0ba81b300de 0x16c42da8a3f125e)) (q (w 0x245449f88ff03f2 0x28c4a583bf103e 0x2bc4a6806d0106 0x5d4064892282eb) (w 0x16bc05180af129a 0x2be1f58e948147 0x4b40b380510ab9 0x10ac1f589731d2a))) (q (q (w 0x28c49f88ff129a 0x42403683bd09d6 0x20c48a892f1082 0x5cc3044051903e) (w 0x24bc420810900da 0x6644918051103e 0x299c2ea898482cf 0x248c02886eb02ce)) (q (w 0xd2c59540518332 0x5ce03b870082cf 0x348a0b3c53302cd 0x24fc47f894d015e) (w 0x7e42b78169025a 0x24bc0418915077e 0x2be40f894b00da 0x5a4094830114ad))))) (q (q (q (q (w 0x1dc1df81f90ade 0x23fc49f85b911be 0x1440578a3f07fe 0x24bc04189150ade) (w 0x5d6036881f1296 0x2bc0ba82a7131d 0x38040b488cb024a 0x20c48a856f03f2)) (q (w 0x2be036881f083a 0xdf20bac7010549 0xb2c03580ad054e 0x37e44808e0308be) (w 0x37ac6578c911ece 0x27cc21588cb07c2 0x81c29783bf083a 0x248c028894b00da))) (q (q (w 0x32bc012406b815e 0x112c64241999bd6 0x1fec2d380b301e2 0x1b440f806b03ea) (w 0x2bc491852f00a2 0x2be13784be80d7 0x3c665b88cb1272 0x24fc0788d5b0ab5)) (q (w 0x257c30f81030216 0x20c48a856f129a 0x1ac051806d03f2 0x3c6056894b103e) (w 0x1fec078812d02e9 0x42c49f88ff02ce 0x1441df8caf0206 0x25344a58cb71196)))) (q (q (q (w 0x1ac041891500da 0x398438040f1903e 0x348c07886551b3e 0x15bc0fc894b0d6e) (w 0x42c036893f11fe 0x207c035892f0206 0x3c60418915129a 0x32141038e031921)) (q (w 0x14407889230a5e 0x24e2078c06b01fe 0x156c2338469184a 0x59c038816c82cf) (w 0x28c30f893f11fe 0x20c48a856f03f2 0x1b44a583bf125e 0x207c0358a3f07fe))) (q (q (w 0x2c2038c05101e2 0x24fc47f88ed09ca 0x130472b84aa8163 0xffc0388a450162) (w 0x187c085893f11fe 0x24542b781f90146 0x28fc036894b0106 0x3c4028881f00d6)) (q (w 0x342473483a680e3 0x232c6578b2b068a 0x2f6c07f8203142a 0xa9c0788051147e) (w 0x8fc2f8858d083a 0x28c035892f00e2 0xefc04189150ade 0x207c03681f91296)))))) (q (q (q (q (q (w 0x28c7ce87fa8147 0x252c40f83bf00e2 0x2f7c064406d80da 0x3c40368923190a) (w 0x146028806b01fe 0x25e40c0811f1bfd 0xccc290406b8416 0x6e2036c4c90176)) (q (w 0x85c13a40718692 0x342c042869e8147 0x21637683490cea 0x1444c1809b00d5) (w 0xd3414740b191c2 0xe2477788ca8177 0x2402078c92f00a2 0x36c0488dff1aca))) (q (q (w 0x3c4028820b00d6 0x5da035c8e10162 0x47c17c40f18022 0x59e56681e3022e) (w 0x23b4272886f0ce1 0x474342892f01ba 0x23844a68051042e 0x16dc1e58841075a)) (q (w 0x1c3c3ab87cf0d6e 0x20c48a894d0162 0x252c1db893f0792 0x33e409f417580d6) (w 0x5d446583890336 0x252c1e58841042e 0x5d602888e100d6 0x2c445dc842304ad)))) (q (q (q (w 0x122c2118d4082ef 0x19d42a28d0b0d3e 0x24bc43789390c86 0x161c4658071023a) (w 0x5d402882170dda 0x1ac4a583cb1082 0x32dc4a5406b91c2 0x20c48a894d00d6)) (q (w 0x11e08b804680e3 0x32bc0784175817e 0x4741c581410402 0x162419480b881e3) (w 0x2fc0f181db038e 0x82408b811f1202 0x47467c81788173 0x2fe1008141195e))) (q (q (w 0xdf41f089551295 0x5f408b890104da 0x16dc1c5809b01b2 0x25340a08083122a) (w 0x36603888cb00a2 0x36606c871100d5 0x2b3421583e10171 0x50406c87fb012e)) (q (w 0x1440ce81f3077a 0x1c4465806b0bce 0x2fc42040b98106 0x14403888cb0172) (w 0x26c435d8a1280e3 0x2e432d835c8173 0x165c1a88ce307ce 0x3c840208dfe8173))))) (q (q (q (q (w 0xd2c29981670396 0x2eba05fc7fb0412 0x23fc2d885b50172 0x232c0418915127e) (w 0x3664a5892f00d6 0x47e0358baf1081 0x1ac1de86b90d9d 0x143c2f941678b2e)) (q (w 0x24fc47f81670172 0x232c4a58597125e 0x47c1f080bf00d6 0x1840568e0501b2) (w 0x210402880710136 0x2fe02381808173 0x25c10480d9988a 0xa04344832b0ff6))) (q (q (w 0x1ac20e88410172 0xa0413f40b980a2 0x37fc04889ff08c6 0x80451f8c7f17b6) (w 0x1ac20e80b9023a 0x141205cc05100e2 0x31fc4768dff08c6 0x210408e8685147e)) (q (w 0x79c0fd81f30ff6 0x1ac20e80510172 0x18c02340b980e2 0x133c47a806382fa) (w 0x26c207838b015a 0x14403880b90106 0x5e40ba80e88107 0x3712074c1410412)))) (q (q (q (w 0x1ac42083bd0b2e 0x252c4978083047e 0x23b40c98024823f 0x23d4612847508fa) (w 0x163431e8d4b1272 0x20c49782870b52 0x1c405c894b077e 0x47c342811d00d6)) (q (w 0x1bbc1c0406b80a2 0x20e378842880e3 0xf4a05cc6810c69 0xd2c04a8cf502ea) (w 0x2aa4717411f841a 0x8343758c8b104e 0x30c53385fc82cf 0x25467a811f03ae))) (q (q (w 0x7bc3fd85350696 0x252c0b3894d05d6 0x2c420e88cb041a 0x256028806b1246) (w 0x380c2e58e2f0bf9 0x169c10c8ca50082 0x42020c11d014a 0x1046ff89d514ca)) (q (w 0x14408e806b1246 0x4fa020c0951082 0xe2c1068df709ae 0x4609d8010812b) (w 0x104058c38b14d5 0x1ac49180510136 0x216c7018d4c8083 0x1ac49182250de2))))))) (q (q (q (q (q (q (w 0x276402f40c380a2 0xe242018c7919b6 0x7bc175405f8282 0x47c06188e0823f) (w 0x25344a588410ff6 0x360469088e08187 0x17c12888e082cf 0x30c46581670ba6)) (q (w 0x104106894b0796 0x1fec035892300a2 0x163428140c39082 0x14bc6c08d8d11c2) (w 0x1ac491894b033a 0x1a14701416780a2 0x248c061894d02ce 0x380a061c05100d6))) (q (q (w 0x3604752866f09be 0x3620b3c0970a62 0x25c02081670502 0x1ac49180c30446) (w 0xea4533404180a2 0x30c04b80410282 0x366028806b1246 0x2cc502869901d1)) (q (w 0x14c402080d90c0a 0x248c0618223012e 0x248c1cb805100d6 0xd92020c05100d6) (w 0x202a028c3611dda 0x31d2035c82305d6 0x17c2059c1051c12 0x9b42e140c3879a)))) (q (q (q (w 0x128a06cccaf004a 0x17946ad40e98b1e 0xd440978a270572 0x59e2db856f160a) (w 0x22604980890049 0x620bac15b0ab5 0x2c146ad41ab9ece 0x6ce2b785950bd6)) (q (w 0x6e6570835f0da1 0x2aa400f8aa50031 0x115c474401f904e 0x19ec51084148387) (w 0x3ccc50a40cd819a 0x12120e3c35106c6 0x3b0a0e5c4931e8e 0x2b0a0ebc04109e2))) (q (q (w 0xf443a182b704ce 0x87409387630df2 0xb741b580050612 0x1d446cb816483b7) (w 0x365a0b2c36b000a 0x13741b141e380aa 0x61c572872c83df 0xfb41d185b312ce)) (q (w 0xdac00286bf1eb2 0x40c0848a150066 0x8ca0c3c35106c6 0x61c3e641fb82aa) (w 0xc0455884a28407 0x1d4411582e68413 0x8661a884a319c6 0x87641d81fb1059))))) (q (q (q (q (w 0x12b2119c1bb1189 0x19431342518602 0x100c1bf40658c4a 0x44c1b14257870e) (w 0x6260c488b88227 0x13fc4aa84651591 0x13343d687c284eb 0x35d213fcb5f0d2a)) (q (w 0x84467427784ee 0x84487428f917e 0x8448b4299927a 0x2bc46642b7929e) (w 0x2562057c93b03ae 0xb2e3c98cff094e 0x3d6432d85770cfd 0xb4e5af84a307da))) (q (q (w 0xa8216fcd011709 0x19c2173c3c90cba 0x236a175c7c917c6 0x8ce487883b0466) (w 0xbce113830104e9 0x1c3c48e826f06fd 0x247a17cc403070e 0x128a18cc64f1a0a)) (q (w 0x2302194cb5f1f4e 0x10747b08005006a 0x367c32a891a8667 0x3d8465a80350f5a) (w 0xefc4b584cd083a 0x23aa19dc6b71852 0x8446a43459316 0x84493434b91ca)))) (q (q (q (w 0x32441d434f9216 0x24f4479844d0baa 0x74376857c8193 0x281a1b7c3931172) (w 0xe8e57989d719de 0x2b6a1d3c3b7030d 0xb7c12543a986a2 0x331c5af84a30b1e)) (q (w 0x396c0f7424b86a6 0x7541f4831700aa 0x756081810b06a2 0x7be4888021128d) (w 0xb7e4738021120d 0x4bc4d6830913e5 0x6a4089430986a2 0x19440d841138792))) (q (q (w 0x26b20d4c04104ba 0x330a0d8c9f305ba 0xdd2060c3bb0182 0xd441f68cc70966) (w 0x17b42598a1484bb 0xefc1f484350fce 0x26c42f58b8285bb 0x1adc6b8858f1792)) (q (w 0xdd63038156862f 0x4e418182ff1591 0xec635b8041165e 0x1d240c18791140d) (w 0x282402a82670e86 0xfb40c385b315e6 0xd9c4f941839eb2 0x10408483cf1de2)))))) (q (q (q (q (q (w 0x1540ed426786a2 0x26b44f988770932 0x15468b41db86a2 0xed41b143679412) (w 0x1340b743b586a6 0xf360848c5f009b 0xd82026c04d02d1 0x1ac470d43d18c16)) (q (w 0xfa40f18a1c87af 0x24cc010890c83c7 0xffe04c802887d7 0x2582200c03d122d) (w 0xed41e68c11071e 0x26b41a881ed04ce 0x76c0c183c484cf 0x27dc00c418384ce))) (q (q (w 0x210c07f85df0bb2 0x233418383cf0306 0x26540fd85af024a 0x10448b88e3167a) (w 0x26420841839276 0x238c6f9851083b7 0xadc0c18917124a 0x106426941838082)) (q (w 0x6f423f856b067e 0x1bcc466826f02aa 0x245c24885e708f2 0x1b4c20e839f1276) (w 0xf449241bd8082 0xadc0c181bd122e 0xf400941838082 0x15cc2008012837b)))) (q (q (q (w 0x60e020818303f7 0x7bc36c85af1679 0x194c32789351222 0x2a20c1c0410306) (w 0x239c23c8a950112 0x60c133c00511e6 0x176416080188307 0x24b2160cb3d0bbe)) (q (w 0x287432382550b5e 0x224565430787d2 0x16bc05e8842867f 0x4bc172810912ea) (w 0x15c405789251d86 0xe3e020893b0922 0xe3c1cfc0c51199 0x15c4057892511c6))) (q (q (w 0xe3e020893b0922 0x210c657833f0331 0xe3c765844d119a 0x240c4a180af124a) (w 0x1042b8893b0922 0x106c1a383fe815f 0x13b450a8925046e 0x5b42ad85af0b0a)) (q (w 0xbfc68b8d7700b2 0x40c52983e104aa 0x3b0c0978d510216 0x15c424889031286) (w 0x238c49d80af129e 0x233219fc0410306 0x253c471833f0a56 0xcfe0c1893b015e))))) (q (q (q (q (w 0x16bc3fe80691249 0x5b42ad81f503f2 0xf9c68b8d7700b2 0x3544085810314a6) (w 0x11344218ec3025e 0x1044a185711206 0x7d621b88cc80d3 0x2bc4a7833f00d2)) (q (w 0xb020c1c1831276 0xd1e49d833f8922 0x2c5a10ec21d105d 0x2a64ca80a90126) (w 0x345c02c83770ab5 0x42c0818a5311c6 0xabc761812f00d2 0x15c4057894f1206))) (q (q (w 0x253c0fa8041122e 0xd1c49d8917015e 0x149c20440698306 0xb6c6308842815f) (w 0x53449285d9004a 0x2cf42418bf7024a 0x24ec0fd8995007a 0x1b9a0c1c0410a92)) (q (w 0x4bc51382f709de 0x16dc582835109fa 0x3920fac0410ae2 0x4e41a98a4105f6) (w 0x291c49882550392 0x15c44a18bcd0c86 0x39648b85b70082 0x17c426287af0b39)))) (q (q (q (w 0x5740b18f391dbe 0x8fc320828d00ea 0x190c523893104aa 0x7d446680e50212) (w 0x240c49d80690b6e 0x1040c189170ae2 0x294c1428ad681cb 0x620aec041025e)) (q (w 0x169c1d68cbb01ba 0x40c64288431e52 0x25d40ae80ff0212 0x354477282f707da) (w 0x245c492894306a2 0x238c0728925073e 0x27a072c18300d2 0x15c42db81f9160a))) (q (q (w 0xf843bb409f8082 0x66475082770ffa 0x2334421809f124a 0x1074765844d054e) (w 0x240c49d806901ca 0x60c48b85711286 0x3bbc49840e58082 0xeb45ba844482c7)) (q (w 0x1ff4421821b02c6 0x33241c98c6107c2 0x1a41b5812f1aa2 0x1040c189170ae2) (w 0x23320e4c8e301ca 0x253c49d81c91ebe 0xe020e4c8e301ca 0x24940fac6ef12ea)))))))) (q (q (q (q (q (w 0x3944a788e30392 0x40c1dd825a8393 0x318c0b18a5307c6 0x250c481812f1aa2) (w 0x1042b881f91e4e 0x123420f8cdc83f7 0x34343808749021e 0x7ec498823f0c82)) (q (w 0x1a40fc8e611e4e 0x245c2b889431206 0x1a60e480410306 0x210c0348cb11249) (w 0x3944a781c9089a 0x240c4a189170ae2 0x3472034c0410306 0x6c409581271822))) (q (q (w 0x42463081ed076a 0xdac00280410ae6 0xf1424c83a281cb 0xdac002835113e6) (w 0xd7c0c340e581ca 0x90c12280e50752 0x18ec303868b09f2 0xd440ee836b000a)) (q (w 0x2d641ef40e58082 0xebc1d441838c0e 0x30541b580050776 0xf8c1d4418786a2) (w 0x10c42158a1505ae 0x140fc82e9030e 0x15cc1a88c1506d6 0x18fc15141878082)))) (q (q (q (w 0x19a423741c98082 0x1d543c38065199e 0x8a20fdc74d0e86 0x15e02b816b009e) (w 0x5bc026812902e5 0x239a026c57102d2 0x8427a4173807a 0x119c65583828437)) (q (w 0x15cc63081250ace 0x23341c382390082 0x347c498860701ca 0x1a44a1861b11c6) (w 0x2332072c5490082 0x240c0c3844d0472 0x8e602085731286 0x3bc59f80cf04f9))) (q (q (w 0x21ec6868b570996 0x18fc498823f191e 0x1a4481823901ca 0x4242d640cf8082) (w 0xaaa072c0410ae6 0x32bc2d1808904d6 0x233411cc3870806 0x210c47189430612)) (q (w 0x42c25888cc8487 0x39442182430472 0x240c4718349015a 0x33c48b81611286) (w 0x90e02080690ae6 0x119c05684d9092d 0x32bc50c86670112 0x210c28685371a06))))) (q (q (q (q (w 0x2b442fa80c3119a 0x7e40c3844d0de6 0x250c4818243083a 0x245c2db85e70da6) (w 0x1040348573019e 0x90e58780248187 0x1ff41a682d90a66 0x8140208573179a)) (q (w 0x250c04f88e31086 0x73c5ab409f9206 0x27c498823f191e 0x23340728843195e) (w 0x58458280c31dfe 0x240c06789170b6e 0x10403485731286 0x96435186d8813f))) (q (q (w 0xd6469240c38cd6 0x1e8c0cf81e9005a 0x26b44f98f4b15ae 0xe7c08480410ae2) (w 0xf448b89251206 0x10430d8d1f124a 0xe1c06c40cf91c6 0x33c58a884281b3)) (q (w 0x324a067c92511c6 0x22405680bd140a 0x23342d38207195e 0x33c2268ecb1086) (w 0x245c2b889431206 0x33e0208925007a 0x6a446680c511c5 0x33c481861b1a3e)))) (q (q (q (w 0x3ba072c041124a 0x2c1426081c9084a 0x324c11f8c8f056a 0x12c05e89310b5e) (w 0xbbc2d38199040e 0x33c0d488cd01ca 0xf448b85711a3e 0x240c02080690c36)) (q (w 0x27e04f89251286 0x123c46683870529 0xadc4a781091692 0x2c42067c8e30082) (w 0x8141a480ad0ac2 0x253c067884311c6 0x1343aa40cf813e 0x76c49887fd0e72))) (q (q (w 0x186c68f808b1d9a 0x11344218a3f03f2 0x250c48182b70ae2 0x2aa026c94f0082) (w 0x1d0c3e382650ce6 0x8b439c8b5917b2 0x61c02689310c0e 0x250c48180cf03f2)) (q (w 0xadc2b8861b1a3e 0x1360208069013e 0x33e49281f511c5 0x33c2268cb11085) (w 0x250c481804d124a 0x27c15b8571129e 0x4d8082 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2150150837085366486082543937691666),(2,1491011),(3,17539714674764721146262323113082393153419547574296),(4,548888),(6,14647264289761727758386),(7,52),(8,6752197464743005823016),(9,15033172057),(10,80820815757328),(11,118209782161448),(12,14631420108),(13,1040432129505206337),(14,67706561215907177202892853),(15,17181712544),(16,17114521721),(17,140752589430937),(18,9798992004),(20,8560081975006121230376),(21,11419330878306770649473659794029446804844736299012),(23,3837386693620959092741),(24,4612122915974184181789),(26,2576175536713696773401053931937817),(27,123155570753623),(28,17047003262),(30,1843415),(31,2576175536713696773407651068911633),(32,983093),(33,17114652897),(34,3837170492802037260324),(35,10268876934),(36,139646433239129),(38,684615316638335001),(40,262463237560104336745761579014),(42,34088551882759),(43,299612623073555736628746682375),(45,6752256010987735072819),(46,14429528199),(47,7600927853712470384784),(48,13758570536),(49,6789226061979630764072),(50,18279035134983241956529536283118501928),(51,77380661330747888837779496),(52,684615319926775833),(53,628928551690138829373604864024),(54,1153027619828244520),(56,140202833617056),(57,2150192940043060627783320254881821),(62,2109489453416436832292743151665156),(64,144296673280108484984461724082789865947157),(65,123708011388968),(66,77077581330120440263278632),(68,9799016488),(69,35738087759892),(70,4612235510914550005837),(71,123159664861280),(73,9195003944),(74,1013410531740393512),(76,9731907624),(77,10268778536),(78,1008859097451700277),(79,684616970670612505),(80,14698602646),(81,869295893689606280),(82,123708212748441),(84,9371986439168156745768),(85,558512881630240806),(86,1908776),(87,14631444625),(88,1013410531741073448),(89,79328026359717652224159498831279023580912537892462596),(90,778590804504510143203837771477673808132644270686607884313),(91,8080543185334462185604),(92,1148545463832141990),(93,9445881489759424159889),(94,123709957603485),(95,828750302635163782),(96,571992890495377453),(97,4685941425714630090793),(98,15101075639),(99,20771155055679036032582681970187141152),(100,4665511319942637105651562695794713),(101,17114603740),(102,77380661339772681620938935),(103,140196054827072),(104,117656200593472),(106,563017579560869933),(107,106115288473640),(108,869295343933620264),(109,106115221364871),(110,986391683225854100),(111,123709890969806),(112,118211326083222),(113,15101075616),(115,1193503383168974875),(116,563003285842649141),(117,119860593106984),(120,824245053739671592),(123,572025879065534511),(124,572024226576769071),(125,563000534513197081),(126,170158797699025017164701376813577336594457),(128,8486204865688390410268),(131,4686036001306402545743),(135,122105418783589237266915360),(136,127558449922184),(137,68723033874452),(138,4685909879623900373021),(141,720662262310944901),(143,4686035980413466550289),(145,9445602264933259804712),(152,14647106643980540108804),(154,232759326963542596333456113668),(155,1744450652739608911237335333642246),(156,4464566958540355608614),(159,828762947488784520),(163,2211045117290069521017846190424108),(165,104465886920851),(167,8264605268563747840041),(168,100615448461398),(169,172884213733463819398723349341585698930732),(171,4612154448320548741165),(174,3209981195944777162772),(175,563000535318700052),(176,4685936918815997894663),(177,558479342834196521),(178,144296672407940112621933042039261132537860),(179,2576128494085509559741533143867417),(184,1837536825943253055),(185,15100198979),(186,28413003779752411189682197),(187,9408708775684785545364),(193,29781374234875278603019586823557245756474789199897),(195,32040334685951758971609113),(196,475423986966240072128730144793),(197,860288144343277592),(199,2576175536713659888926702904508444),(200,684613670861070360),(201,986374640124461203),(202,999920078253678749),(203,819740898182479925),(204,123707340333190),(205,869295344135118995),(209,418865005472260125),(210,15052975560844552798236),(211,257522056795323178491610308649),(213,1013424279193747616),(214,1148541615004549206),(215,477893520036769476628689059864),(216,30240126902292),(217,170158797820741759521592808424928622878724),(218,15101288605),(219,172884213733446485517684422509100114829365),(220,37782916828106975730901013),(221,968380035038945320),(222,14429192281),(223,562985691106353184),(224,106115154108456),(225,172884213733369724469429574436891945762822),(227,18135916674773720695455750),(229,8560325195777231667396),(230,8052334516393199116736533803188228),(232,38388006918186353922859061),(233,14430101654),(234,21103644626026187005890031316419944469),(235,2576118588751474505872518410469401),(236,119989134471436037181874196),(237,119857304707112),(238,572013781216280623),(240,94295812958372238088659832409040911835305419313946649),(241,21103644621062941758269228964055973928),(242,8052334516393199116736534071681042),(247,69277353599062),(248,4612122915974922084369),(253,1416241617112322323451350796071661005269434374),(254,14610384314609596538926),(257,21104029996758602934634219489259233305),(260,107760528613429),(268,171523084265750343799997953649853990117380),(269,118205956694112),(270,64985518647839665508646940),(272,869295893421146257),(275,572025875709927444),(276,544992186539229222),(277,38085074315869460088864812),(278,36573806527533659726225415),(279,140200686092433),(280,66526292500535),(281,69516998150976970244292636),(282,37782769240639186508480532),(284,8560158545546440843304),(285,122106193817080500637327413),(288,11419163618633396061733883742707852907070575812614),(289,62870636594536924688031878),(291,77380661308237037861806133),(292,171523084265770160210687110499713037959193),(293,20771337609743659995706796941416767506),(294,2535563674272599466825920662413334),(295,14631420101),(296,1393940869254585153111830760864282831103262724),(297,8523265057949247143976),(299,106115154362408),(301,2150098843603716459575852614696964),(302,314474551087313074802256969749),(307,56080864927784),(308,15101296833),(309,100617059360808),(310,100616522227752),(311,127005875298344),(312,1071984270166253608),(313,4021840612566875078672),(314,2576175536713881132751001185796140),(316,3247018792682128572423),(317,98531291680769657035685929),(319,1416267477242777470135123363851504471750418453),(320,105565532897321),(323,4612140932571314167849),(324,37782842865465004040462361),(327,819724409534857270),(329,8265105201109815173140),(331,68727664648261),(332,1035897191648772182),(333,2535563670040953260794049395326994),(334,1076469719328677989),(335,311992928795593608199726792726),(336,69827377856572),(338,1000293939749523462320833110033),(339,105565532651561),(340,8560118003803140194344),(341,8560118009300832550952),(342,8560118009300698333224),(344,15053034108739421585474),(345,58034195410269067113332760),(347,69277555040342),(348,3246865675242600316933),(349,57430765657721123381649428),(351,1806001728584532012),(352,1044962121572614184),(353,5598247137599339222529932007743492),(354,8523220017553651859496),(355,8295760570141204126053177307054084),(356,1008889889078911009),(357,990472030819489647053821861906),(358,53882311630898),(359,21104029996748629407316374589932945428),(360,436884902143926289),(361,21104029996759813188759026161668251701),(362,1013427576855248936),(364,12953198727),(365,119860593139845),(366,4686035980413466746904),(367,69277353427011),(368,36573806365385931802943496),(370,574473998380395573859582402582),(371,572025878931218477),(373,8032148676692188641883245681147970),(374,1143983578947231797),(375,5756068766316367454261),(376,8523364120095464931460),(377,2576175536713881132748802095431700),(378,4021840609816753848364),(379,238718270792998917),(380,4543737651386180615120336672120872),(384,68723436593172),(386,68726725247027),(387,574474001627490926632710365237),(389,4612172464368526991401),(390,25091328610893871687006314351854501892),(391,8214633412139372890757624307531780),(392,963876435411075158),(393,396364601467985942),(394,8043717261627418091656),(395,172884213733461341704960838198020377264172),(396,1008876143908839511),(397,563003283292266521),(401,1040449723704746024),(402,292758717542432797),(403,14610298719827592028177),(404,2535563672762327739613111715799068),(407,11419330881028531043203205921094746582407971045400),(408,101167351906367),(409,4543710399780280908519656214929433),(410,12483698728),(411,19948751929810361037955078),(412,4685941425715099918383),(413,304914104791147715626717079029412496875541),(414,106114751766568),(415,127008022659112),(416,100615582687272),(417,20937795367649191050651043086161362988),(418,1008876141425647683),(420,12953460776),(421,864760405808562240),(423,1008875593884500054),(427,119860593524789),(429,1035946118641090614),(430,563009333559205917),(435,2068969206398035638029838276771844),(438,13826097243),(439,5172569101080508974118880456122409),(441,309521583406448604964677025821),(442,4612154449420261695533),(444,574457377015624067203062890518),(445,2576175538225075449395465035399212),(451,106115288719400),(453,101717107744808),(454,20771337532983820924986807285862031364),(457,101717040627753),(458,2576175533086661015109635825705004),(459,17114603673),(460,38388006927186405009727496),(461,140203236532400),(462,8560113500203512963112),(464,32040039488516880866050069),(466,549493036447866899),(467,38388006895664506824204313),(468,17614360195764928077464282705336410133),(469,104466222637213),(472,4686036000204541780009),(473,8264573720826233462804),(474,32439150026772),(476,17114652865),(480,1044962122244219016),(481,2150098845719631841347877252292612),(483,309515235771033296773925142548),(488,36876259343362904878915634),(489,58035154677005093749031057),(490,4612140932572455116853),(491,3837377668280903688213),(492,127008022667399),(493,33551455035463848864268334),(494,171523084265780065543467763242172378611732),(501,69277353541718),(504,4464548965035184496669),(505,562979092895604761),(507,106115690905654),(509,118209781727328),(510,118210385674304),(515,37782916828106973918961705),(521,1012661551713503310704059514897),(522,140200551833772),(528,69827377619015),(531,31435871794158843229233184),(534,454896551270432809),(535,69826169716801),(537,4686035993059998187599),(538,571992890495377430),(539,140203236188200),(540,3579064680812233498631),(541,15101255873),(543,1044953324808372359),(550,32039781144017959102160921),(551,97927455969281793736343561),(555,572025876515356719),(556,20771337627079353500935763046810386440),(558,118210453495848),(560,95669055627419),(565,2150192929464553828238399742648326),(568,1468229558850871302),(569,118208037167144),(573,8560158546095391178792),(576,5756068766864311230488),(578,1035945575865442438),(579,1365185175439756402694),(580,2535571094356827459098052686889001),(583,140200551350326),(584,15638257704),(586,562980193548214313),(590,9482671412710150275208),(592,292763116192899092),(593,68725651234869),(597,15053020595190753755202),(599,7932757550916841709608),(602,13825712261),(603,66195809787775661177446536),(604,4612122915974922108945),(605,4686022491058282971183),(606,4611978786491718869033),(609,563007134804615245),(611,37781330218940160975011864),(615,1044961571749560453),(616,81920327385112),(618,164712784385947514907569459098674322907140),(619,689132665798303784),(621,572025879400980509),(624,7932928701998010933288),(625,1044943978355695656),(627,2576175536713475407967469808566316),(635,68176164077622),(637,3246865670295066451985),(638,391843407506776071),(639,32038895686787773938122796),(640,14430101657),(642,7637834838364650610821),(643,68010194902612204447858742),(644,2150158270771006118239077379776518),(645,122106193731489567057715232),(649,114362498097192),(653,309514329334900468891244347396),(654,123707272642614),(655,3837386691972967079983),(657,1013431426019229760),(660,4612122917624927977504),(661,1148544911525994536),(662,31133492706767895395737625),(668,14429905053),(669,8560113493055814828164),(670,8301904129062719234088),(671,887309742174822532),(672,140203236368577),(674,140203236270257),(678,17114652711),(679,119861197504711),(688,9408884418820978376861),(689,66497709304866584105386116),(692,14899929223),(701,571983915489628299758756618280),(703,1148524020469547165),(704,436884902009708561),(706,2555846079644937008645069045334041),(712,91300921871206619983361405282044152583069686500106244),(720,968380035106021416),(724,4612154448317998604329),(735,55617339931266182043328598),(736,67792777960636872757392821310898847776),(738,4612231009511999447081),(753,10268893316),(754,436899197540294678),(758,562985691240636436),(767,17614096554156082120668584334258864148),(768,48854727042712330370368120658547875844),(772,140203303641295),(779,262473816915472123455556984870),(782,4501446956782230888501),(789,140203303690447),(810,563017030409134125),(811,262474724126444744934194225181),(815,1639370194458083372),(824,13503588686185123004494),(834,13758603417),(837,3837386691972967055367),(840,262474118076966323544475885574),(841,4686036001857030864941),(845,4685909894469522219088),(850,65799321355026400194186530051745644561),(867,544991084745760809),(891,64986847011609844342243352),(893,1787965337157812228),(895,1751958533056086060),(896,1823994134176776196),(897,1842008532686258180),(903,572025878663061551),(906,3285261),(907,64683176724174285696327733),(909,7895593806104682209321),(911,3252501),(912,4686035980413466746921),(917,3219739),(919,3318043),(920,118207768854673),(923,3350817),(930,3252519),(933,3350823),(934,1769972931565568044),(935,14352044320389790793794),(936,1783483730447679532),(938,1819512527466643500),(939,1842030525603495980),(942,3285297),(956,3252549),(962,3252551),(963,3318087),(966,14942340130748496445506),(967,14610298737421724516418),(968,1824007332880343058),(976,1837518131762454546),(977,3837386686477556441095),(979,563017027187785773),(980,262472305979671133941301526556),(982,551278537853695001747594760707140239958037),(987,17613609726801645568909298694829056021),(988,80273342496875),(991,80273342496868),(1011,4686035980413466746909),(1015,3984965149811403989012),(1025,126451958226985),(1049,3579082729849721847887),(1061,454893802491289620),(1063,140202833854684),(1077,3911173669917072728105),(1079,463926290647785513),(1083,454892702778163205),(1087,463901001746030614),(1106,127008693756039),(1112,3726535066004918345748),(1118,85766269542453),(1124,11327819770378119439552339745835395582526547443718),(1129,2150098844208105591415719610859524),(1147,299611715862578624195939508249),(1150,1148541615004549255),(1168,12953510041),(1192,8265105215405815439414),(1193,3800466176732373336143),(1194,69827377741886),(1195,140754602958993),(1203,34088551882774),(1205,69827377725500),(1206,84122774044758),(1220,4464548966684452061216),(1221,572010484896292931),(1222,123709756670105),(1224,833201119059836952),(1225,77075810226458299862294551),(1226,15503909014),(1233,1035951067718557792),(1234,864779649409351708),(1235,6789090952340602093596),(1238,30240126828564),(1240,262470492037476332793191841836),(1243,292763116058705949),(1249,127557107761288),(1251,13758603411),(1257,98531513050719486512644174),(1259,69825498669118),(1270,4464548966684451979286),(1272,563017030140600349),(1273,32989040254996),(1275,13758603412),(1276,468396903785209861),(1278,571992890495352870),(1279,828750302903738501),(1282,15570935944),(1284,34088551882790),(1285,562979093835186205),(1290,32989040255012),(1293,3837377660034230853670),(1297,1153052362061512908),(1311,17114554525),(1314,15089828501747556081668),(1315,574474000446755190729370959959),(1316,140203706245310),(1320,38387896237737305700835372),(1321,30240126844950),(1322,69827377741871),(1323,9683429698535198318474645002675892569377127677956),(1324,3246865665346995552261),(1325,990895282853224595),(1327,563000534983155732),(1328,572025878662783005),(1332,8523260544995784310824),(1343,140200082071705),(1345,562985690770677785),(1354,118210789040275),(1356,17282012711237326575327518455906025508),(1358,31434395847454166983286789),(1372,896308142047813730),(1379,127008694124680),(1380,69827377872958),(1381,127008693616775),(1382,84122707067025),(1384,4685909892270431789088),(1393,2150190453584585897409895756611588),(1394,14647012062339038109700),(1399,468400752277233669),(1410,423386749323124755),(1416,1148524020469465248),(1417,562985691240636452),(1418,15101075613),(1419,9371914363979785339006),(1420,876604),(1422,38085074315869460290191404),(1423,8389484636),(1425,563003834994483255),(1437,32039854998555396720312336),(1440,58830852235300),(1446,68725651284027),(1448,1148524020469465245),(1450,11053788212023593901830770188056120536301184368644),(1451,486445391383175204),(1452,31435871780665638412476448),(1455,68726724976693),(1456,15503909030),(1458,486445941273698372),(1459,436884902009765913),(1462,468429892825489444),(1463,8523702366),(1465,69825297129531),(1469,468430992873545735),(1473,572025876515348512),(1478,311992929976338370547801489474),(1484,127008022667411),(1485,572024229395554366),(1494,4095636594410358423596),(1497,17114652838),(1500,17114456257),(1501,981902380337037398),(1502,38085074311363111413989420),(1505,14429905031),(1507,824242854582845526),(1510,3579064689608527872017),(1516,14499438108649850052614),(1520,122408425186410819356295234),(1522,15503843494),(1525,3837386686477556654159),(1526,1044962121035686024),(1528,4612122919274195189789),(1531,1761487),(1544,3246874684091592286213),(1546,463906499438460975),(1548,144296838723706290810476723457673614475268),(1549,468430992672694351),(1556,563017030878896181),(1558,1035950524204638342),(1560,7895909108658213396501),(1566,122060220588185),(1571,828750302635262087),(1573,2150098844208105591414070947512326),(1574,4612122917624928198688),(1576,140752589668512),(1579,562985691710398496),(1580,562985691106394148),(1584,3579064696205866115094),(1587,67074706038837),(1589,562980193548083220),(1591,562979093835128857),(1592,14765236357),(1596,7121267459154894831764),(1599,7084369467407848358036),(1600,5963285946135070703064830202789928),(1602,15101173908),(1603,4464575992130506661895),(1604,66524950208553),(1607,463926291520200745),(1611,7181353014),(1614,121509860581509),(1615,562980193548083225),(1617,2555846072995808093765112258986025),(1623,12282208403),(1624,17114603677),(1625,4685936901221664596009),(1626,38388006918186353922916405),(1627,4686035998007800373303),(1628,3468384250457051414550),(1629,123709823770784),(1630,144296838723723621971026709771024144056324),(1635,68723436593188),(1638,292763115588919313),(1639,727940178971584252433408524294),(1647,563017029805056045),(1650,3247018815224130453511),(1651,238715522013962260),(1656,140754603008190),(1666,572025879535558743),(1670,29139474259987),(1671,2576128491667288936085707345477676),(1675,252559716987521837668862312452),(1676,1035927977974374454),(1679,126452159684713),(1681,4612122903329531928601),(1682,19948751844240868136501252),(1692,572013781216305199),(1695,103912372674668),(1698,119687567288493311217205314),(1700,6789122479188066992252),(1701,14765203589),(1704,391847256133115929),(1707,5645383810372063952950),(1708,572025878663061566),(1709,262474421489161483201370275844),(1710,106113677393944),(1712,869283249036984348),(1719,104465954168871),(1720,572024229798355023),(1723,3247018800378709876743),(1724,14905446628856175190060),(1725,423386749323370515),(1735,574473998380409084658464571447),(1739,262474118076930293647676858374),(1740,8117414157133615939717),(1742,140203236532443),(1743,14905541226988472623148),(1746,15101255863),(1750,698236568946338024480699547666),(1751,106113677393948),(1755,572025875844210733),(1759,9445881511203122577612),(1760,14905446628856040955950),(1763,88520954478620),(1764,88520953921552),(1775,69827377635407),(1778,454899300049502253),(1781,15100780677),(1782,869294794445946934),(1795,84122774044726),(1796,144296839149656702550584573363150118862852),(1800,140754602909886),(1809,3837386691973973352455),(1827,864775251229179968),(1840,3247018792682598375431),(1849,1153061707440578720),(1855,1144040757646008425),(1859,1035911485299957784),(1866,2150185501824687082370019671310342),(1878,65965089389670053909351535265074847765),(1880,6752256010983574044704),(1888,2576118587844780141161545656901636),(1889,299612320325443395514253123604),(1893,4685864843627626668057),(1895,36573585135079029607907335),(1896,1013415480079679516),(1903,572007186361409558),(1906,571987392802971689),(1911,454896551404675113),(1912,454892702778236933),(1919,3800421122591875735577),(1920,7084369465202650300469),(1935,1010196854899879905402200621122),(1936,1044949475913834641),(1939,3246865670295267778565),(1948,15089733919008555704326),(1952,1035933475532513344),(1957,4464503909244010176532),(1961,3800452665933490757639),(1964,69825297080375),(1965,127008022913177),(1967,140203236270263),(1968,12885925995),(1969,1572971),(1970,58830851842089),(1971,123709756670112),(1982,67793163348703774077333719437120110609),(1988,828750302635261968),(1990,4612122919274195165201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2517491 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4449882fd0271 0x3c9c57181e50156 0x31840f683b50252 0x15c44a1890319ce) (w 0xb6412140ab8082 0x2bc072c20f069a 0x2ac4218a3f195e 0x23342b88bcd0ffa)) (q (w 0x2ae47180411dfe 0x641d684c1034d 0x28fc5dc81771262 0x42442180af840a) (w 0x347c47180ab01fe 0x1344a785710c36 0x10404f82b700d2 0xd4c21689308157))) (q (q (w 0x3be4a18dc107f2 0xc7c5b3835f0515 0x1da408780ef04b2 0xaec0818bd90e02) (w 0x7e41538e611e4e 0x240c24780ab083a 0x186c4a78d1f1286 0x13477f88cd0ae2)) (q (w 0x10404f82b700d2 0x33c65882ee809b 0x253c2b8804d124a 0x136020809f056e) (w 0x1a641d833f1069 0x27e49a833f1221 0x944572804f14a5 0x27cc0fe830102ca)))) (q (q (q (w 0x21dc165800c8157 0xafc3e380ab0002 0x89c18081fd0e9a 0x1adc07c89f306a2) (w 0x99c04f80410ae6 0xe1c0364001809a 0x1a416088d5117e 0xd2411c400d8922)) (q (w 0x2354067c8bf0157 0x8cc24880690582 0x6026831b0002 0x77a077c21d1069) (w 0x76c0c6814d0bb2 0x2d8423987f7095e 0x26425b81da821f 0x1a408788d50fe2))) (q (q (w 0x954027816d03ce 0x4ac21c83e114a6 0x27c0b2804b00aa 0x3e41d38db70636) (w 0x42c02085730d6e 0x6026800101fe 0x3416080cf0de5 0x411980ef0922)) (q (w 0x1b4c026831b0bce 0x3618082ce8003 0x15cc210817515a1 0x3a405a40698b6e) (w 0x234006806907b6 0x16dc3878d0512aa 0x44c5831903ae 0x15cc02686b70bce))))) (q (q (q (q (w 0x262c13340018082 0x420e8f61006a 0x60208573009a 0x27e42280211069) (w 0x414c833f01a1 0x1540b240b58082 0xf0c0b640cf8456 0xab40378d231822)) (q (w 0x2d9c11b831d05ae 0x15cc1b58b130722 0x1341df841d0082 0x10dc48c40e983f2) (w 0x3bc01080a881df 0x124405a80e9051e 0x104133829903de 0x2c7c10c40a98002))) (q (q (w 0x35dc767816d0bd6 0x40c52982ff1a2e 0x8c46a8812f0216 0x1042b983511d86) (w 0xe1c376806c816b 0x20ec46d88c5127a 0x20ba036c0b50636 0x3a6422801d0a56)) (q (w 0x28fc31585410031 0x3be24888cf1172 0x239401c83870551 0x9bc6578089086e) (w 0x2d4074849101de 0x2a403685e70636 0x295a036c04d0002 0x8c460883e30206)))) (q (q (q (w 0x3d8469183bf1d86 0x15cc0fc81bf083a 0x10e43fb40b58082 0x92412081db025a) (w 0x23cc41d893d147e 0x2d9c20e8f610636 0x15cc0fc81bf077e 0xa2074c0b50082)) (q (w 0x233c1378caf0112 0x72077c491108a 0x179c07480ef086e 0xbec5de8cc7046e) (w 0x2d40fc81bf1a46 0x3d841df8b67063a 0x4054806d083a 0x62087c04d0636))) (q (q (w 0x27dc095c62b147e 0x3a424880ef021e 0xc0466380ff046e 0xbec18e80b5177a) (w 0x348c7b08b67037e 0x1b420e83bf03f2 0x13418d80010152 0x1a2c03f82508003)) (q (w 0x1431d860710ee 0x36dc1a881dd06d6 0x14cc072406d8082 0x543fa88390153) (w 0x7dc036801591b2 0x1bfc3a8870703b2 0xdac002831b0752 0xe9c6db835103ba)))))) (q (q (q (q (q (w 0x1ee2036c0410ae6 0x16bc6388a5b0ad2 0x20f4102858d075a 0x3d8458f8b1916de) (w 0x1b618d806d1222 0x181c43b851f1831 0x34401089330c76 0x6c4180829f024e)) (q (w 0xdac002835113e6 0x2d6020806d03de 0x3ce4591858f0f41 0x147c34583a90432) (w 0x24cc73f860702ae 0x42c08180d10042 0x141a8861b016a 0x10403681ef06d6))) (q (q (w 0xdf455c856680db 0x100c1c3863b0c0e 0x74417883902aa 0x15a00ec041106a) (w 0x181c25d81fb16f6 0x186c2b98d191186 0x2ac46a4057992e 0x2b400e80570a72)) (q (w 0xc6c2f382270602 0x435b806d0082 0x196c0dc4057809a 0x1d5c1bd89d70956) (w 0x181c25d806509fe 0x35c430d8d191186 0x153a032c6b70082 0x2b405540b58326)))) (q (q (q (w 0x39429c88d481cb 0x128c2ca824a81d3 0x1446182e700ca 0x15c081801d01d2) (w 0x1b464b831b0bce 0x13400086b71ae2 0x46405a8a94803b 0x11cc2578b17138e)) (q (w 0xa3c06880210382 0x1b400e809f0696 0x104000804d0636 0x20c429c88e6803b) (w 0xc6c2f38333006a 0x10420e8f610ae6 0x181c5ac824a80af 0x40c2ca83eb0c76))) (q (q (w 0xb7c2b983010946 0x18ec0c140658082 0x1d343c387430492 0xbec02b80650eaa) (w 0x3d845b381bf030e 0x10741df81f91a46 0x15cc000804d003a 0x163c4b5401d8082)) (q (w 0x3ce437d84ab03fa 0x2340b3800d0216 0x16dc01a8b0512aa 0x262c6b883190e1e) (w 0x15cc2f386b702c2 0x1bec3b5400d8082 0x194c15e83a507ea 0x16542848f4a806b))))) (q (q (q (q (w 0x78410c85b50bd6 0x14b46a88231006a 0x98c1a882b90bca 0x15cc0978a5304c2) (w 0x3c7a01ac00d0082 0x2c140c240658b2a 0x16c429b86b90b06 0x17ac0d989ec80db)) (q (w 0x17d205ac5730bca 0x333a074c5b517d6 0x17d41b285530d62 0x29143cb8515005a) (w 0x1943a7874b0826 0x4b40b785950b1e 0x1042b980e902d2 0x9cc182836481df))) (q (q (w 0x3492016c077005a 0xb60168a451efa 0x17dc2d885530686 0x3407480ef0be2) (w 0x4a4096816f0602 0x1de020857302d2 0xc6c03284130029 0xd92077c0410ae6)) (q (w 0x17d4359850f066e 0xb2087c5b512a6 0x3bc2f885f70b62 0x43c01a80770c76) (w 0x5bc0b4812d0252 0x8d2016c0410ae6 0x1943818015048a 0x1894336874c80ef)))) (q (q (q (w 0x254c64086af0e86 0x3d4c582807708d2 0xc0401a831b0bd6 0x15cc089802d03ee) (w 0x91401740778082 0xd5407380f4805f 0x5ac0178d2500fe 0x15cc2d885530aa2)) (q (w 0x1e62017c46d0082 0x2cec28a806d0e56 0xd0c01785ef0986 0x44c180800d0636) (w 0x20ca017c0410ae6 0x181c017806d9836 0x7dc18d8077002a 0x1042b98113005a))) (q (q (w 0xbc31d8014805f 0xc6c089802d03ee 0x291421c402d8082 0x42c02085731e72) (w 0xbc03285c0805f 0xbe02085730972 0x29143578e2302d9 0x1946ad8f39058e)) (q (w 0x40c08585950b1e 0x1de020857301d2 0x16c459d84c30029 0xbc03b85f10bee) (w 0x1042b9831b01d2 0xbc00a407f805a 0x1fc31d802d0636 0x143c00a40e78082))))))) (q (q (q (q (q (q (w 0x18ec07385b50bea 0x1042b9831b00fe 0x6e432d8d5a80ff 0x40c08580150686) (w 0x337a073c0410946 0x1b407340d581aa 0x35400a863b0c0e 0x7dc0ad85e5016a)) (q (w 0xc6c016810b00fe 0xb60208573001a 0x1446880e51061 0x74026831b005a) (w 0xcf4230402d8002 0x364220826b1b32 0x16341d6820504ae 0x231c41e83f7070e))) (q (q (w 0xb47b08b1f1632 0x7401a800d0636 0x922016c04d0002 0x61c0fc80770c76) (w 0x1042b9841d1ec2 0x114c22a86b4806b 0xc0425186bb006a 0x61c17d8bbd06a6)) (q (w 0x348c7b08b67037e 0xb420e83bf03f2 0x134000801d001a 0x1bbc109801e8003) (w 0xd2c10d890b1232 0x242c16a88d4803b 0xd61ad890e805b 0x1b648e833f1215)))) (q (q (q (w 0x321465d81b50031 0xf403640778b4e 0x23aa03fc001005a 0xde2002c0051b4a) (w 0x21dc1288ae500de 0x235c05683491236 0x8dc180875106a2 0x23041a881dd135a)) (q (w 0x44c01e88d708ba 0x11744604005800a 0x1401640b591ae 0x36610980e2800b) (w 0x4c01e80e791aa 0xd2c21d892681df 0x3bc01680050042 0xb4c1d440058082))) (q (q (w 0x246c05a83750672 0xb401e88eb1346 0x1fc30d8005003a 0x16000804d0082) (w 0x235c493852b1181 0xbe4460401d923a 0x37b4628402d91ae 0xac203fc0c50de2)) (q (w 0x1fac4b582a10826 0x79c76882110796 0x29a45f285230bfa 0x14bc03f88db11a2) (w 0x29542d785bd005a 0x104761857105e6 0x3146f680e2805b 0x236c02188e480ff))))) (q (q (q (q (w 0x3b0c016801d00fe 0x1dc417401d8082 0x34fc06e402d9da2 0x2f9448d80190cb6) (w 0x2d6260891d106e 0x2d405e80e3105d 0x954027816d03ce 0x294c6cb8d0f0b5e)) (q (w 0x36dc1f683ef1d82 0x15c41188d51025e 0x42408580ff0082 0x124405540b5803a) (w 0x247446b88371182 0xb603f802c817b 0x34c0ff40bd817a 0x1d7439b80a7065a))) (q (q (w 0x166c3d587af0e2a 0x1b3419484cd09d2 0x156c3d38585019e 0x1640b685790d56) (w 0x13c029821919ca 0x2d452982ff1a2e 0xd441188d51025e 0x42c0848103017a)) (q (w 0x4026801d01fe 0x7602080050ae2 0x36dc1f682b90b21 0x3544097852d1a72) (w 0x1042b883510462 0x166407d40538d6e 0x8e448d883702a6 0x23ac30d80411346)))) (q (q (q (w 0x235c4608349015a 0x14c089830109ce 0x23440a988d880b3 0x29e30d807f1e82) (w 0x236414b865b16c9 0x16403f80a71e82 0x104089830109ce 0x16602986b70c36)) (q (w 0x235c46080e5106d 0xb607f8109005a 0x27ca029c05300b2 0xca202cc1130b0a) (w 0x1ebc1fa859b093e 0x1645ec8f390ed2 0x98c1308219059a 0x14b464f82b914a6))) (q (q (w 0xd441188d51025e 0x155a02cc0410ae2 0x16644c98313171a 0x31bc07d86b30b26) (w 0x29e1c380410ae2 0x2d64678cb11059 0x2f64728cb1105d 0x235c49380a71181)) (q (w 0x32c47240a791d6 0x297c2c680a700fe 0x1bb409140a78796 0x249c46083f71b5e) (w 0x1fc05e40cf91ae 0x14c02c80a7019e 0x740298059005a 0x16000804d000a)))))) (q (q (q (q (q (w 0x1446e80d9123d 0x87c03840058002 0x7606288cf105a 0xb60e585c7049d) (w 0x3b7c2aa812d08e1 0x14e25385bb0a6e 0x367a02cc20700ed 0x20e465a87ad0caa)) (q (w 0x10747b080591062 0x25ac15084cd0d6e 0x3fc0208571077e 0x1ebc029859a80e3) (w 0x22c08987570f12 0x115c20e8f6100e2 0xefc4b582a1099a 0xcea03bc0410ae2))) (q (q (w 0x294203fc0410ae2 0xd8c68786b30866 0x32d41f2807f0226 0x1adc20e8f6111d6) (w 0x25ac15084cd08ae 0x1fe0208571077e 0x8dc0b7806f0589 0x7ac0c4831d11e6)) (q (w 0x424541844d07e6 0x3b2c03f8077033a 0x10420e85711ec2 0x23cc1cd890680ef) (w 0x10c41d407f863a 0x33e02c80a7908a 0x2240128acb0191 0x33c05381210232)))) (q (q (q (w 0x2a0c03f844c814f 0x10742b88f61014e 0x76c164407f8082 0x37940818a57014f) (w 0x17b41f18a3f0572 0x23041a88d51025e 0x113441b891b086e 0x1fc48e88eb124e)) (q (w 0x15c47b083bf00ee 0x40028041083a 0xf5c1664077809a 0x20e40c786070c76) (w 0x151c22d80591062 0x10420e8f61077e 0x1fe08380ff0b1a 0x1042b883bf12d6))) (q (q (w 0x3d4c46940c98212 0x1042b884a90b76 0x356c0058cce819f 0x1d0c31d80cf1362) (w 0xbd43588355048a 0x44c1b183690e9a 0x3dc20e8f610116 0xa8426681071d96)) (q (w 0x1042b883bf12d6 0xa940ed87f28017 0x23ac0c787ad0aea 0x2c08480c9106e) (w 0x25ac1508107099a 0x10742b88f61077e 0x167c427400b8082 0x211430485d50032))))) (q (q (q (q (w 0x32664280ad00b2 0x652067c0ff0212 0x155400c83350b5e 0x9b423384770052) (w 0x2240128a050936 0x37ac08c80ad0a5e 0x34c065884481a7 0xd0a05ac0c9016a)) (q (w 0x23dc22884a50c76 0x1acc11b80b5089a 0x44c1b183690b1a 0x33c2f6808b02be) (w 0x10742b88f61077e 0x13340d2408b8082 0xd4c5af8f39059a 0xb2452b802b045a))) (q (q (w 0x42c0818a3f03b6 0x23ac2268837077e 0x181c0ab841d1ec2 0x249c4d185711236) (w 0x1dc005808b0c36 0x10402680050002 0x10ac51f80a68057 0x55c01585ed07ba)) (q (w 0x20dc4d1891b0c0e 0x22c4758927089a 0x3d8403b861b0016 0x107400080410ae2) (w 0x2e0268005077e 0x3fc01e80591861 0x754460402b8016 0x20dc03685390c76)))) (q (q (q (w 0x23ac485834f1236 0x104084802b123e 0xae00580050002 0x2b42978a050355) (w 0x81c08c8cbb0112 0xf441a85a700b2 0x3ac40e2858a80db 0x7ac2fe826f0032)) (q (w 0x14005806d077e 0x5447584077809a 0x124403b8a050126 0xd4137852f17ca) (w 0xefc0f589f30a3a 0x4002802b00da 0xe1203bc00b009a 0xf84502809302a2))) (q (q (w 0x22e2e4842b0032 0x1dc049c59f01bd 0x12441378be50116 0x7ac4f9851d006a) (w 0x2c000806d077e 0xd602680050056 0x164c2cc83e502a5 0x18ec4b5842b06ea)) (q (w 0x243403bc041077e 0x325c0b9803d006a 0xac03681eb13e6 0x2c0268005077e) (w 0x17b429c88c0806b 0x23ac485844d106e 0x401a891f0026 0xac005804d000a)))))))) (q (q (q (q (q (q (q (w 0x213c3048092806b 0x117c0d6406d815a 0x182403684370396 0xa3c01e80ad0a5e) (w 0xefc01e891913e6 0xac01a834f0082 0x10400080050016 0x17144864001809a)) (q (w 0x39c01e8041000b 0x2e01e804d0002 0x4a015cead03f9 0x14e441b40138ae6) (w 0x15c475890b089a 0x4c21782890666 0x2a43f840358082 0x22fc1498bcd195e))) (q (q (w 0x104009890b11aa 0x8fc1f9883680af 0x22e460891b0a72 0x1e403a86c70df5) (w 0x16a4686845903fa 0x5411f86410762 0x15c045831b179a 0x4c1808c97006a)) (q (w 0xc3c13a40578082 0xec41738cc70eaa 0x239c486823f0c82 0x265203acc970082) (w 0x190440188c302aa 0x255466384fe80f3 0x20e42d7823f0762 0x24e0aa85390aca)))) (q (q (q (w 0x196c4eb8b9b0f19 0xc2c66384ff0eaa 0x52053c23f0762 0x2d6173839900f6) (w 0x1adc04980a71185 0x3224049c04100f2 0x1d40458079016a 0x42c64b80350082)) (q (w 0x15e02b81030212 0xbdc126838d1ddd 0xe9c015407586a2 0x5448d8bcd0406) (w 0x327c35b8c6700ea 0x1040098db71dca 0x3d94320892a8027 0x15c009c0410026))) (q (q (w 0x275c0a3402b806a 0x13fc6b88c8f16ae 0xec41738cc704ea 0x201ac6b7047e) (w 0xae026800b0056 0x9d4273865b02a5 0xec4173830b198e 0x10411f86410b8a)) (q (w 0x1e61df81c280af 0x22e46180c511b1 0x1c2053c113078d 0x113426680a700fe) (w 0xefc4b58c2908ae 0x15c435b80570116 0x20e202bc0410bce 0x3224020407180b2))))) (q (q (q (q (w 0x36dc1f687b680ff 0x15c6a8815d1dca 0x1634134405780fe 0x15e02b8f61163e) (w 0x15c413c811300f1 0x10cc0c740798082 0x12240ad86b31dbe 0x9fc26687ad0a16)) (q (w 0xefc4b58c2908ae 0x42402085710d6e 0x402b804c80ff 0x54c13a40578056) (w 0x19041d887ef0cb6 0x22e02083010226 0x246c387800d05e5 0xc0403c84e70116))) (q (q (w 0x1e618c815d0226 0x9d43a88c870df5 0x8fc1d882e7198e 0x10418c807f1236) (w 0x14a045c1030216 0x23417583db0f0a 0x34142db800d00d2 0x1042b886b70e1e)) (q (w 0x1fc009808a801b 0xd1418c8079001a 0xac02b80410ae2 0x328a006c001009a) (w 0x348c5b38289037e 0x8fc66383bf03f2 0xd4402280748027 0x4c0688539051e)))) (q (q (q (w 0x7bc1f5823f0c82 0x10418d809f05be 0x134020800b069e 0x2f2005c00d0002) (w 0xfcc1e48585003a 0x19042e285a91682 0x1fd2009c041047e 0x32c44ab883909f6)) (q (w 0x15c400989330dd6 0x13340d340138082 0x13200ec407050e 0x3400580010026) (w 0x104320801c8027 0x23bc07e401d877e 0xefc02085711236 0x15c4000804d003a))) (q (q (w 0xae00980410016 0x19041438595034d 0x2d5434840538082 0xa441468e610642) (w 0x1ffc03d81f714b2 0x16144678caf0152 0x239442280530792 0xfcc32086c7124e)) (q (w 0x15c411f8cc71a1a 0x2db40d340538082 0x104320823f050e 0xa445aa883a80af) (w 0x1ec0fb854114b2 0x8bc70887df0032 0x20dc5dc840b0dda 0x104320823f105e)))))) (q (q (q (q (q (w 0x1bc299831480d3 0x73203ac4590fd6 0x1ec0fb832714b2 0x1904363831d00ea) (w 0x15c411f8cc71a1a 0x35bc09c40758082 0xa9c51f841700ea 0x16141b7806911ae)) (q (w 0x14c02b83ad0792 0xfcc6868cc7001a 0xac363804d047e 0x10400585710026) (w 0xeac2bf40758002 0x1a403a83f700f3 0x15c1d683c90b0a 0xfcc6868cc700a6))) (q (q (w 0x402686c7047e 0x1040058571001a 0x1a92029c02b0026 0xbc73086fb0a1e) (w 0x2f340fb8a590206 0x23bc18d801500f6 0x13401580531236 0x10400585710002)) (q (w 0x1e441e40018026 0x251c1ae840b075a 0x193448f8f611632 0x4c006804d0002) (w 0x165425d83168003 0x3a1c303896b06ea 0x2440b82c11032 0x208c35b80ad1036)))) (q (q (q (w 0xf440a80410042 0x2984400400b8002 0x402080211046 0x1ad407981c6801b) (w 0x3a1c30389f30d16 0xd4440b82c11032 0x340ce81bb1016 0x8441186b7015a)) (q (w 0x203401e88150082 0xdb2005c0010016 0x1a840a985250a32 0x1b2c33386590cb6) (w 0x35c43c2806513a6 0xce430381fd0eae 0xb0440588191d0e 0x2b440d80090376))) (q (q (w 0x204c01088230d6e 0x20041db83c90082 0xefc40683490796 0x440a8001102e) (w 0x4409803d0016 0x92005c0011042 0x2240888acb08c6 0x62c0a5400d815a)) (q (w 0x281400c401384de 0x1f747b3809917da 0x2b4035811f03ce 0x4c405852f0da6) (w 0x4e0008821001a 0x16200acd5d01c5 0x203400988010232 0x440a800d002a))))) (q (q (q (q (w 0x4e1378a46801b 0x16341d6820514b5 0x9c34d8025038e 0x20345d687011bbe) (w 0x36dc7678f590476 0x202c1a88cb71af6 0x1b7433382710026 0x27c4400870f1a0a)) (q (w 0x1adc00685b70ada 0x2b4020881b0012 0x400588210c36 0x20346f28006801b) (w 0x15b4000881b0012 0xee41a880410016 0x10c40a84371016 0x20840068823102e))) (q (q (w 0x2e0a003c0010c36 0x164c0a983010342 0x36000881b0012 0x16402580ff1d29) (w 0x196c00688010332 0xefc22b896b1852 0x206c00480c5101a 0x208435b860702ae)) (q (w 0x1f9c0e3400d8002 0x1a2c00a880d077e 0xe94006880b06a2 0x205c30388210d6e) (w 0x10400088150322 0x1b4304802c801b 0x2054297800d1046 0x2064056800b0a92)))) (q (q (q (w 0x25aa006c001000e 0x206c00483bf062e 0x2ac406402b8002 0x1c3c04688010056) (w 0x181c35b869314c2 0x2b440b81911042 0x15b400080071032 0x3400585b70082)) (q (w 0x202c30e81b68057 0xac35b81070c0e 0x242db8821102e 0x400388191036) (w 0x104005800d0ada 0x1c7c01982c28057 0x2ef43c78cc70d76 0x14a421384b907ba))) (q (q (w 0x1f7416480e90856 0x179c40d8a3f03b6 0x64440b860702ae 0xefc15980071032) (w 0x2084004880d0062 0x15b4000802b1046 0xb6020800b001a 0x2004353865906b9)) (q (w 0x19c0d785610a1a 0x1bb41a483870892 0x2b41b5818b005a 0x2084006856d000e) (w 0x104000802b1046 0x224154402d8016 0x185c11b80ed04aa 0xe441df8b13038e))))))) (q (q (q (q (q (q (w 0x205c056881b101a 0x202c3d1882106e6 0x2c006856d005a 0x1c40c80410322) (w 0x15845a840078002 0xdcc40080070692 0x208c410802d1016 0x4056800d0056)) (q (w 0x16a2003c0410016 0x17144068b150902 0x208400388170c82 0x2e00088150082) (w 0x298400485c50125 0x205c173881b0016 0x40108823000e 0x62006c36b0082))) (q (q (w 0x8144fb80dd17ee 0xb7407f83ad101a 0x3440589ad142a 0x8fc0058a611002) (w 0x844118007102e 0x208402080011026 0x2401a400d8002 0x2c2b6801d1036)) (q (w 0x40068821000e 0x1e4411402b8082 0xeb41b5818b0056 0xf2c400801d101a) (w 0x1c005856d00ae 0x4020800d1042 0xb9454e81348057 0xb62b685b71ab2)))) (q (q (q (w 0x102c37685450885 0x2064321802d1046 0xd4427e886b1096 0x2034015880b0726) (w 0x15c00e83ad0796 0x20842b6881b0c82 0x1c006800b0002 0x600088170082)) (q (w 0xe2c1c18341178d 0x145c24d400784de 0x26c058400b88ea 0x3674075400d8002) (w 0x3445f81d11232 0x26c041800b11aa 0x124400081590012 0x1bc4011400b921e))) (q (q (w 0x23c0058916801b 0x26c1e0400b8002 0x4dc25040238922 0xd4400081590012) (w 0x2015c3e900aa 0xcc2011c00b0046 0x32d449d402d8292 0x564004838b005a)) (q (w 0xb7449d402d8002 0x40ac802d118a 0x236a016c0410532 0x4011802d0106) (w 0x11e418340238016 0xc8c460834f0922 0xb60208001123a 0xd9c2c987910475))))) (q (q (q (q (w 0x136c082896b07a2 0x241d983cb1de2 0xd4448f800102b2 0x1041a786b701f2) (w 0x20dc6b084e0805f 0x247419188c1005e 0x401688d701ae 0x2c011891b124a)) (q (w 0x8e0a180008017 0x18423a898d0031 0x404d852f158e 0xb60058001006e) (w 0x1272017c00d0001 0x27ca021cd4b08c6 0x407f811d117a 0x5ec26b817e809b))) (q (q (w 0x31ac41740538002 0x19e00080ff023a 0x1a62f680ff18fd 0x126c06688fd0909) (w 0x2b403086eb00da 0xda035c09b0a5e 0x1d6000800b012a 0x24ec10685e300d1)) (q (w 0x133c462841d0002 0xdc2a4802d015a 0x1d4000809b0016 0x14f42f1805280d3) (w 0x1a446d822501ae 0x40058037005a 0x400388be8017 0x138c23182f0800f)))) (q (q (q (w 0x124404d847907b2 0x1e0008007005b 0x20b403084910255 0x2446788cd0062) (w 0x186c005856d02b2 0xde0008041000e 0x2e42188c9d1179 0x14ec01c831d1a96)) (q (w 0xe0c1ce82ab03ce 0xdc1c5826f027e 0xde24880010136 0x1a61008e0718fd) (w 0x16344168d4b023a 0x23341df896b14c2 0x15b424880370026 0x186c0058001000e))) (q (q (w 0xcba003c041083a 0x15b4000815906e6 0xdcc2f680810082 0x2c00081591626) (w 0x121c1b140138082 0xde000815906c2 0x1b7c2d78565122d 0xdc1d781e30606)) (q (w 0x3044fe8055085e 0x2c4b38125022a 0x1c1f483510c36 0x40ac800903a2) (w 0xd5a03ac0070c36 0x28241f0862b1492 0x12440038bb304aa 0x2464000867500c2)))))) (q (q (q (q (q (w 0x185a03cc001005a 0x253c49883bd0a9a 0x186c20e8f630026 0x4aa03dc079000e) (w 0x253c03d88430d0a 0x186c03c8f630026 0x12440008007083a 0x363a03ac07500f3)) (q (w 0x1e41f480750ada 0x2c02080070922 0xb406840078c36 0x180203ac0070002) (w 0xda03cc71f0e8a 0x135203dc3510266 0xd84019800102b2 0x1042b6835106c6))) (q (q (w 0xfd42ca84a280ff 0x294c17f807f1a8a 0x1e43b5807b12ce 0xd841b18b190066) (w 0xd4400081590012 0x1e6005804106e6 0x80403dc12518fd 0x23744178067053e)) (q (w 0xdcc000835106d6 0x10403c83c90016 0xe601c82ac8103 0x269a041c349010a) (w 0xd44000829f024a 0x214051883c810b 0x1e41e4808101ae 0x26c020800b06e6)))) (q (q (q (w 0x35c04140798002 0x26c248807911c6 0x1c30d800100ea 0xb8c20a837e80eb) (w 0x29a445c82ab0552 0x26c0ac899111ca 0x26c24880830922 0x56400380751322)) (q (w 0x1ec65c40758002 0x36dc4178d970402 0x238c03383730e1e 0xd44767836b0002) (w 0x16dc2b68f5916de 0x2fa03cc0410016 0x82c04d807b81b6 0x403c808181ae))) (q (q (w 0x1e630d8075000e 0x1042b6857b1171 0x186c00580750b6e 0x56400380791322) (w 0x11c7c440838002 0x3e345f881e701b6 0x26c12980a3105a 0x1d42db80410ada)) (q (w 0x1e44c8861b0016 0x20c0008159000e 0x20c2bd88cc8107 0x15b42db80791322) (w 0x186c005800102b2 0x2e0208075000e 0x1c000802d11a9 0x8dc23d40758016))))) (q (q (q (q (w 0x124405188351416 0x1d406b802d0136 0x1d61a8800b0002 0x245a03cc20b00f5) (w 0x2c0008075005a 0x23547ad88b880eb 0x26c12988be80f7 0x1d44c8807b005a)) (q (w 0x40ac80070016 0x50c28080e0800f 0x1e3403283d48017 0x35e42da85b10eae) (w 0xefc263807f07c6 0x2460a832f1bca 0xdcc1a8800102b2 0x32c445e402d8082))) (q (q (w 0x236c49a801280cb 0x8aa009c0071276 0x178c4b384630412 0xdac1008c7f024a) (w 0x147c0ab80670002 0x3d0446c882f0c0e 0x3d8c01680411ec6 0x4c003856d06e6)) (q (w 0xe5c472402d8082 0x2d3418640758002 0x79c0d18c7f01aa 0xdac00081590012) (w 0x1ee1df89f3020a 0x10c462b82d71c11 0xcc064810500f6 0x1344f98a151ec6)))) (q (q (q (w 0x41a881590012 0x23c0098075077e 0xe92016c001005a 0x38243ab8d7b02e2) (w 0x178c4b3802707c6 0x40ac8009024a 0x1042b68351182a 0x128477880b2804f)) (q (w 0x31fc1008843117a 0x40ac8009004e 0xd446f2860706d6 0x38244b3402791c6) (w 0x27cc0928ef1020a 0x32c40328c7f1086 0x3794013808f041a 0x238c4a78931009a))) (q (q (w 0x24009802d1286 0x41a8836b02b2 0x19606b8078805b 0xb6000809b005a) (w 0x10c40f3896d18fd 0x133c12a8029063a 0x8dc01980ad197a 0x1c5c1df85ed142a)) (q (w 0x26c1b581590012 0x3794303868b1222 0xfac31d835111aa 0x1c01682990002) (w 0xa601689170082 0xb4014841d01a1 0x4fc00880528053 0x264453f40118002))))))))) (q (q (q (q (q (q (q (w 0xa447288b902b2 0x1a4000402d8002 0xc44168033823a 0x40ac80090ada) (w 0x30b424d40538082 0x23c036852f11fa 0x2b403084cf00a6 0x26c0148007119e)) (q (w 0x158a029c02d0002 0x16546a585ff01fe 0x56400480c70b1a 0x3722034c3bf0002) (w 0x1a42da89890a1e 0x15b40188c4d1ec6 0x10404d81590012 0x41c5801103ce))) (q (q (w 0x2b4035803880d3 0x10c418e838b0136 0xe2c00881e7077e 0x1c0168069011e) (w 0x5f2016c00100a6 0x14ec0314039808e 0x2b41c5809b099e 0x401688cd00a7)) (q (w 0x40408029000e 0x22fc0038052805b 0xa60008029005a 0x16f42dd81a30f51) (w 0x2554215864d099a 0x56400482a112d6 0xb61f483bf0002 0xdec1ca872f1b59)))) (q (q (q (w 0x1fc7ac823b1ae2 0x240098db71af6 0x34142b6800102b2 0x16dc35b80410dba) (w 0xb9c1bd896a8027 0x22e446183bf16e6 0x34140468013118a 0x15b42db89f11ec6)) (q (w 0x1c00081590012 0x10a009c0410d6e 0x31fc00f85e3015a 0x26c016820d00ce) (w 0x4c04780010026 0x141a00fc0010052 0x14bc2c6820d131a 0x22e41df896b00c2))) (q (q (w 0xa4009808f003e 0x404d80650002 0x23c1068c7e8027 0x13421a8027024a) (w 0x4498894311c6 0x4c49d8065119a 0xa400380010136 0x16dc5f889a48027)) (q (w 0x79c020856d00d2 0x7e000838b0022 0x7c013c095011d 0x7e00080130052) (w 0x704267853b0071 0x7c016c09b015a 0x4009838b000e 0x144c14e8a22803f))))) (q (q (q (q (w 0x1bcc28680ad00c2 0x1b4c2f385b71312 0x1c68f893b0052 0x7c00881e71262) (w 0x4009838b0082 0xb40098001004e 0x1c00080130716 0xf4427983a08027)) (q (w 0x27cc4aa8ac90cb6 0xd441f4890d0542 0x7e1df86b71222 0x79c03b80f11069) (w 0x22fc1c58011121a 0x40ac8009003e 0x4c48789110052 0x20446a4011800e))) (q (q (w 0x245c00080130022 0x74446d40118026 0x40ac8009118a 0x7e1008c7e8027) (w 0xc404f80278286 0x27cc07f81590012 0x41a5802105da 0x1040088549051e)) (q (w 0x1040088549056e 0xa602080110436 0x86c02080210091 0xa600880410052) (w 0x19c5308027105d 0x22e401480110002 0xf4c3f4402791c6 0xfc0a18201023a)))) (q (q (q (w 0x4c0188d71105a 0x56400486b705ba 0x1c013842f0002 0x1e00885490052) (w 0x4026801f1085 0x10d409285490056 0x9c009c0290022 0x1e00388cd000e)) (q (w 0x27200fc51d1181 0x10d402a8037007a 0x15241a883e90056 0x1c1fe801f0022) (w 0x1e01480110a92 0x298441684730065 0x9c000815905ba 0x4c00fc0110052))) (q (q (w 0x6f400f88cd004e 0x2003c011000e 0x1682009c20118fe 0x1c008800101ae) (w 0x1c00b8000800f 0x32cc41d40078022 0x46003882d105e 0xef4780807311b1)) (q (w 0x1c00081590012 0xda411f88c2802f 0x3d94008801713e6 0x3fc0038001023a) (w 0x4003828102fa 0x1284100809e802f 0x5c147834b06a2 0x5f407f817f0a92)))))) (q (q (q (q (q (w 0x400380410502 0x5e0008143132a 0x409e81170025 0xef42c087e88027) (w 0x29844718007022a 0x45cc80130022 0x2440438025012e 0x1ffa008c001002e)) (q (w 0x24f4147834b05c2 0x21c0128b990022 0x5c03780970122 0x1c01085490002) (w 0x265448e40118082 0xd3c46b8cb30046 0x1c2a480111182 0x17143fe40118082))) (q (q (w 0x1cc445e85810fea 0x1c5e180470a72 0x1bda009c0010082 0x5e1b58caf05b6) (w 0x20ba009c0130021 0x97c29c805b00a2 0x8fc11480c304aa 0x244ca88d911b6)) (q (w 0x15241b58c9702b2 0x30f42d78041000e 0x440a4856708ce 0x13da009c0130002) (w 0x1c02083fb0b8a 0x235c008836b0a92 0x74c00b40138026 0x200bc0a100ba)))) (q (q (q (w 0x5c0bc401f823a 0x40a481590402 0x1245f840178022 0x152461e85af056e) (w 0x7cc00080410042 0x844938017013e 0x4c02085490696 0xbec62540178022)) (q (w 0x11c025842b0862 0x400381590012 0x3fc2a4836b192e 0x7c04f81f3077a) (w 0x4c1a58927002e 0x4402080210a92 0x33340034011807a 0x5e04380008027))) (q (q (w 0x7e0488b990049 0x5e31c8017087d 0x8e00388030081 0x8c00f84791385) (w 0x431c800b002e 0x2da008c0110017 0x12d408e8019159a 0x21bc49840178d0a)) (q (w 0x40200cc0071276 0x1c00b801914c2 0x428081430022 0x298417380928033) (w 0x2400c88c3119a 0x4420e800102b2 0x247200cc0071eca 0x1c00c88c1029e))))) (q (q (q (q (w 0xa3c43783ea8033 0x1c2a48019127a 0x50c4ca80410042 0x66008843b0002) (w 0x641c4822100bd 0x50c10585010016 0x245c005c0110002 0x8044ff8d488023)) (q (w 0x40b1804d117a 0x233414088e3000e 0x1444644019800e 0x35ec0018a15135a) (w 0x13f42b685b71eb2 0x250c00081590012 0x1c77283510082 0x7e005841d122e))) (q (q (w 0x7c4a780af000d 0x210c08e89170ada 0x7e00080410016 0x245c00f86571261) (w 0x233400c8943000e 0x34047401f8016 0x6400f800b0002 0x667238c7e801b)) (q (w 0x2c46a83bf0e35 0x9ec2ac401f800e 0x21fc529851b0506 0x121c11e87870b6a) (w 0x31640188d7900fe 0x2425e83bf0bda 0x13f424a800102b2 0x1042b6800706a2)))) (q (q (q (w 0x44ff80188043 0x410080070502 0x3d8400f802100ce 0x195c46c4019801a) (w 0x7c0108019105e 0x6600680071ec2 0x22fc003801d1185 0x644a888b90016)) (q (w 0x104006800b0bce 0x2c00288d48033 0x20e2002c041000e 0x604012803b014a) (w 0x3b40828dc7188e 0xf9c1f18a150006 0xefc2f6804d0b8a 0x23c0208007097a))) (q (q (w 0x391a00fc0010016 0x8340bd81810122 0x1400f80670002 0x340038f610502) (w 0x40058019011e 0x22e42e288c2800b 0x340208007000a 0x56412e8300800b)) (q (w 0x139433840198002 0x196c06e8be11776 0x21bc777830b075a 0x5640048685121a) (w 0x20d435b80010e2e 0x643a687c70eaa 0x2c4888ee514c2 0x82c0688007092a))))))) (q (q (q (q (q (q (w 0x7e20e800b0002 0x17944f68421036d 0xa6c37d89f906e2 0xc6400c8d7b0ea2) (w 0x3b945308d590b6e 0x125400081590012 0xd4427e856d0bce 0xd5a010c041000e)) (q (w 0x20e45dc8a3f0d0a 0x5a011c0011266 0x2c44422893d17ca 0x28245778255063a) (w 0xa7c58e81250262 0x212c02283ad03fa 0x8c11f886f1dde 0x40ac80090416))) (q (q (w 0x84003849506a2 0x1f2010c41d003e 0x282432f82fb03e2 0xc381825b0f8a) (w 0x11ac082810d0946 0x195c635859706ba 0x40ac80090042 0x7c27e856d092a)) (q (w 0x3d94020800706a2 0xbc0474003800e 0x134403840038006 0x39cc123401f82b2) (w 0x1400180008043 0x230a001c00b001a 0x564004808f006a 0x1420e80070002)))) (q (q (q (w 0x340058003118e 0x2c540cb85a88047 0x3400380231186 0x230a011c003000a) (w 0x4740bb40278006 0x15c1d68197042e 0x22fc002800d000e 0x25440008023119e)) (q (w 0x9c00580030082 0x341128020801b 0x401188cf0dda 0x1a001c003000a) (w 0x1600883bf0b02 0x3623185050969 0x47404b8179178e 0x400287f1042a))) (q (q (w 0x1600588350006 0x85c1c485bf18f1 0x446a8003023a 0x23c0058005106a) (w 0x1a002c0010016 0x8648680410b8a 0x179c18888d50022 0x160058003000a)) (q (w 0x86008800b0041 0x140088a6101a1 0x2c00188d50622 0x1de422740058042) (w 0xbfc02787510d22 0x286c14883bb075e 0xdac195858105a2 0x10420e8f630006))))) (q (q (q (q (w 0x355a008c007047e 0x25c0bc813b001a 0x1ff410a811d06d6 0xc04789310022) (w 0x46000800b1086 0x44000811d00b1 0x743fa40119086 0x141df85810ada)) (q (w 0x23c0088041000e 0x1efa010c0010016 0x5e409d8145001a 0xc003801d012e) (w 0x410a811d000a 0x2c04780110ada 0x8402080050002 0x1400e8006801b))) (q (q (w 0x740068838803b 0x4005808f0ada 0x360088041000a 0x10400085c5003d) (w 0x360068011000e 0x66c62389ff0049 0x4610b8389023a 0x46c0bc80870049)) (q (w 0x80408e8141195e 0xa00ec0030002 0x7441780011242 0xd4c54c400d801a) (w 0x69c216849f0d62 0x26dc498831f047e 0xfc41de81f30062 0x1c00081590012)))) (q (q (q (w 0x104002856d001a 0x449088e2803b 0x9ca00fc01d0006 0x3e342f787f717d6) (w 0x2ec3728cf10b5e 0x24cc46c86ed080a 0xd74530805701aa 0x400f83cb0b2e)) (q (w 0x15b400680070006 0x23c00e8041000a 0x5e2002c0010016 0x3fc11180970282) (w 0x24c400988b10ffa 0x4006800711c6 0x4e0028003018a 0x6841928b8305e9))) (q (q (w 0x25ac22b8599014e 0x761e5800709b6 0x236400e83971265 0xf2c00285a9018a) (w 0x4003800d0026 0x2c48640038006 0x1c02080030c82 0x2eb42728016800b)) (q (w 0x125400c812511b2 0x18e400482e503a2 0x16dc401856d0c7e 0x298441c870f1a0a) (w 0x40ac8931000a 0x1c02080030c82 0x4400d88d8801b 0x298441c800d1186)))))) (q (q (q (w 0x200c00086411262 0x3600180070082 0x16042688dc91f11 0x10741df80310502) (w 0x24c4002856d0012 0xc320800102b2 0xd5a008c0070082 0x15042058bb91c22)) (q (w 0x24cc00888d90dda 0x1044018641001a 0x5e2008c003000e 0x3c8410a84630a7e) (w 0x13443fa80970a66 0xefc01885811072 0x24cc0088f5f11b2 0x242b68803001a))) (q (q (w 0xc32089310c72 0x40ac80070082 0x1bac6df4005800a 0x1c8400a88d88013) (w 0x11c64280091266 0x18e440188a50a5e 0x10400186411262 0x140478159000e)) (q (w 0x200a004c0010016 0x230c06288d90036 0x24c4002808f0012 0xc320800b0002) (w 0x780070082 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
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
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2517491 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3918,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u79 Z804 79),Z1584,Z2485⟩,⟨⟨Z172,Z4016,Z172,Z172⟩,Z989,Z1809,Z2849⟩,⟨⟨Z460,(R Z4098 u124 124),Z460,Z460⟩,(R u21 Z1141 21),(R u101 Z1995 101),Z3325⟩,⟨(R Z617 u108 108),(R (R Z1390 u89 89) u123 123),(R u37 Z2290 37),Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3938 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,Z820,Z1609,Z2610⟩,⟨⟨Z261,(R Z4035 u90 90),Z261,Z261⟩,Z1033,(R u37 Z1874 37),(R u120 Z2908 120)⟩,⟨⟨(R u106 Z503 106),Z4136,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1188,(R u120 Z2047 120),Z3417⟩,⟨Z684,(R u21 Z1462 21),Z2359,Z3701⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3958 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,Z899,Z1653,Z2662⟩,⟨⟨(R u79 Z334 79),Z4056,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1060 85),Z1905,Z3129⟩,⟨⟨(R u79 Z544 79),(R Z4157 u124 124),(R u79 Z544 79),(R u79 Z544 79)⟩,Z1222,(R u106 Z2161 106),Z3498⟩,⟨Z722,Z1514,(R Z2406 u15 15),Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3998,(R u65 Z118 65),(R u65 Z118 65)⟩,Z954,(R u100 Z1751 100),(R Z2777 u56 56)⟩,⟨⟨Z400,(R Z4076 u124 124),Z400,Z400⟩,(R u21 Z1085 21),(R u101 Z1941 101),(R (R Z3258 u123 123) u125 125)⟩,⟨Z572,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3551⟩,⟨(R u79 Z774 79),Z1553,(R u79 Z2427 79),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3923 u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u79 Z808 79),Z1588,Z2511⟩,⟨⟨(R u100 Z177 100),Z4020,(R u100 Z177 100),(R u100 Z177 100)⟩,(R (R Z1010 u28 28) u148 148),(R u100 Z1847 100),(R u120 Z2890 120)⟩,⟨⟨Z471,Z4102,Z471,Z471⟩,(R Z1154 u151 151),(R u101 Z1999 101),Z3352⟩,⟨(R (R Z642 u5 5) u15 15),Z1426,(R u101 Z2317 101),Z3651⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3943,(R u1 Z36 1),(R u1 Z36 1)⟩,Z830,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z284,(R Z4041 u90 90),Z284,Z284⟩,Z1039,(R u37 Z1882 37),(R u57 Z2923 57)⟩,⟨⟨Z516,(R Z4141 u114 114),Z516,Z516⟩,Z1196,(R u120 Z2051 120),Z3427⟩,⟨(R Z695 u142 142),(R u85 Z1487 85),Z2370,Z3742⟩⟩,⟨⟨⟨Z87,Z3982,Z87,Z87⟩,Z906,Z1657,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z353,Z4060,Z353,Z353⟩,(R u85 Z1065 85),(R u37 Z1910 37),Z3178⟩,⟨⟨Z548,Z4161,Z548,Z548⟩,(R u120 Z1226 120),Z2170,Z3505⟩,⟨(R u79 Z754 79),Z1518,(R u79 Z2412 79),Z3821⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4002 u114 114),(R u65 Z129 65),(R u65 Z129 65)⟩,Z962,Z1782,Z2823⟩,⟨⟨Z404,Z4084,Z404,Z404⟩,(R u85 Z1106 85),(R u37 Z1960 37),(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R Z588 u28 28) u140 140),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2221 u108 108) u123 123),Z3608⟩,⟨Z788,Z1560,Z2437,Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3927,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u79 Z812 79),(R u79 Z1595 79),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u100 Z182 100),(R Z4026 u114 114),(R u100 Z182 100),(R u100 Z182 100)⟩,(R (R Z1015 u28 28) u148 148),(R u100 Z1857 100),(R u120 Z2894 120)⟩,⟨⟨(R Z483 u42 42),Z4127,(R Z483 u42 42),(R Z483 u42 42)⟩,(R u85 Z1159 85),Z2026,Z3372⟩,⟨(R u79 Z648 79),(R (R Z1443 u90 90) u124 124),Z2333,Z3666⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3947,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 (R u1 Z849 1) 21),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2643 u113 113)⟩,⟨⟨Z290,(R Z4045 u90 90),Z290,Z290⟩,(R u21 Z1045 21),(R u101 Z1891 101),(R u57 Z2927 57)⟩,⟨⟨Z528,(R (R Z4146 u114 114) u126 126),Z528,Z528⟩,(R Z1206 u56 56),(R u100 Z2055 100),Z3449⟩,⟨Z706,Z1503,Z2383,Z3752⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3986,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z933 u90 90) u114 114),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z375 u136 136),Z4065,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1073 85),(R u101 Z1932 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z555 79),(R u57 Z1239 57),Z2181,Z3521⟩,⟨(R u79 Z762 79),Z1524,Z2416,Z3854⟩⟩,⟨⟨⟨Z146,Z4006,Z146,Z146⟩,Z972,(R Z1788 u36 36),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z414 1),(R Z4088 u114 114),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1111 85),(R u37 Z1971 37),(R u120 Z3310 120)⟩,⟨Z593,Z1358,Z2233,Z3612⟩,⟨Z792,(R Z1574 u15 15),(R (R Z2458 u64 64) u176 176),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3933,(R u65 Z23 65),(R u65 Z23 65)⟩,Z816,(R u79 Z1599 79),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u100 Z186 100),(R Z4031 u124 124),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1022,(R (R u100 Z1868 100) u108 108),(R u120 Z2903 120)⟩,⟨⟨(R u106 Z492 106),Z4132,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u85 Z1170 85),(R u120 (R u100 Z2043 100) 120),Z3388⟩,⟨(R u79 Z657 79),(R u21 Z1449 21),Z2349,Z3690⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3953 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,Z894,Z1641,Z2647⟩,⟨⟨(R Z298 u69 69),Z4050,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1052 21),(R u101 Z1896 101),(R u57 Z3111 57)⟩,⟨⟨(R u79 Z539 79),(R Z4151 u124 124),(R u79 Z539 79),(R u79 Z539 79)⟩,(R u120 Z1217 120),(R u57 Z2080 57),Z3488⟩,⟨Z718,Z1510,Z2390,Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3990,(R u1 Z104 1),(R u1 Z104 1)⟩,Z943,(R u101 (R u65 Z1698 65) 101),Z2753⟩,⟨⟨Z386,(R Z4071 u114 114),Z386,Z386⟩,(R u21 Z1078 21),(R u101 Z1937 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z565,(R u57 Z1251 57),(R (R Z2194 u59 59) u171 171),Z3545⟩,⟨(R u79 Z769 79),(R (R Z1548 u90 90) u126 126),(R u79 Z2421 79),Z3870⟩⟩,⟨⟨⟨Z155,(R Z4012 u124 124),Z155,Z155⟩,Z983,(R u100 Z1799 100),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z437 65),Z4092,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1130 21),(R u101 Z1985 101),Z3319⟩,⟨(R Z613 u108 108),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2281 37),Z3635⟩,⟨Z796,(R Z1579 u15 15),Z2475,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3920,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u79 Z805 79),(R u79 Z1585 79),(R Z2486 u108 108)⟩,⟨⟨(R u100 Z174 100),(R Z4017 u90 90),(R u100 Z174 100),(R u100 Z174 100)⟩,Z990,Z1811,Z2851⟩,⟨⟨Z462,(R Z4099 u126 126),Z462,Z462⟩,(R u21 Z1142 21),(R u101 Z1996 101),Z3327⟩,⟨Z618,(R (R Z1391 u89 89) u123 123),(R Z2299 u173 173),Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3939,(R u65 Z32 65),(R u65 Z32 65)⟩,Z821,Z1614,Z2613⟩,⟨⟨Z262,(R Z4036 u90 90),Z262,Z262⟩,Z1036,(R u37 Z1875 37),(R u120 Z2909 120)⟩,⟨⟨(R Z506 u90 90),(R Z4138 u124 124),(R Z506 u90 90),(R Z506 u90 90)⟩,Z1190,(R u100 Z2048 100),Z3418⟩,⟨Z687,(R Z1470 u157 157),(R u106 Z2362 106),Z3703⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3959 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,Z901,Z1654,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u79 Z335 79),(R Z4057 u114 114),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1061 85),(R u37 Z1906 37),Z3166⟩,⟨⟨(R u79 Z545 79),(R Z4158 u126 126),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u120 Z1223 120),(R u122 (R u106 Z2162 106) 122),Z3500⟩,⟨Z723,Z1515,(R Z2408 u15 15),Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3999,(R u65 Z126 65),(R u65 Z126 65)⟩,Z956,(R u106 (R u100 Z1753 100) 106),(R u120 Z2795 120)⟩,⟨⟨Z401,(R Z4077 u126 126),Z401,Z401⟩,(R u85 Z1103 85),Z1957,(R (R Z3259 u123 123) u125 125)⟩,⟨Z576,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2218 u105 105) u108 108),Z3598⟩,⟨(R u79 Z775 79),Z1554,(R u79 Z2428 79),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3924,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u79 Z809 79),(R u79 Z1589 79),Z2548⟩,⟨⟨Z178,Z4021,Z178,Z178⟩,(R (R Z1011 u28 28) u148 148),(R u100 Z1848 100),(R u120 Z2891 120)⟩,⟨⟨Z473,Z4124,Z473,Z473⟩,(R u85 Z1156 85),Z2009,Z3353⟩,⟨(R (R Z644 u5 5) u15 15),Z1428,(R (R Z2325 u105 105) u125 125),Z3661⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3944 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R u1 Z836 1) 21),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z286,(R (R Z4042 u90 90) u114 114),Z286,Z286⟩,Z1040,(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57)⟩,⟨⟨Z520,(R Z4142 u114 114),Z520,Z520⟩,Z1199,Z2052,Z3443⟩,⟨(R Z697 u142 142),(R (R Z1496 u89 89) u125 125),(R u106 Z2373 106),Z3746⟩⟩,⟨⟨⟨Z88,(R Z3983 u90 90),Z88,Z88⟩,Z921,Z1658,Z2700⟩,⟨⟨Z365,(R Z4062 u124 124),Z365,Z365⟩,(R u85 Z1066 85),(R u37 Z1911 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u79 Z550 79),(R (R Z4165 u124 124) u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u120 Z1227 120),Z2171,Z3506⟩,⟨(R u79 Z755 79),Z1519,Z2413,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4003,(R u65 Z130 65),(R u65 Z130 65)⟩,Z967,Z1784,Z2824⟩,⟨⟨Z405,Z4085,Z405,Z405⟩,(R u85 Z1107 85),(R u37 Z1961 37),(R u120 Z3298 120)⟩,⟨(R (R Z589 u28 28) u140 140),Z1341,(R (R Z2222 u105 105) u123 123),Z3609⟩,⟨Z789,Z1562,Z2439,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3930,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u79 Z813 79),(R u79 Z1596 79),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u100 Z183 100),Z4027,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1018,(R (R u100 Z1865 100) u108 108),(R u120 Z2895 120)⟩,⟨⟨(R Z484 u42 42),Z4128,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1166 85),(R (R Z2032 u36 36) u56 56),Z3375⟩,⟨Z651,(R (R Z1444 u90 90) u124 124),Z2339,Z3668⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3948,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R u65 Z862 65) 85),Z1637,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z291,(R (R Z4047 u90 90) u124 124),Z291,Z291⟩,(R u21 Z1046 21),(R u101 Z1892 101),(R u57 Z2928 57)⟩,⟨⟨Z532,(R Z4147 u114 114),Z532,Z532⟩,Z1213,(R u120 (R u100 Z2056 100) 120),Z3469⟩,⟨Z708,Z1504,Z2385,Z3753⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3987,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z934 u90 90) u114 114),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z376 u136 136),Z4066,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1933 101),Z3211⟩,⟨(R u79 Z556 79),(R u57 Z1242 57),Z2188,Z3522⟩,⟨(R u79 Z763 79),Z1525,(R u79 Z2417 79),Z3865⟩⟩,⟨⟨⟨Z147,Z4007,Z147,Z147⟩,Z979,(R u100 Z1796 100),(R Z2830 u56 56)⟩,⟨⟨(R u1 Z415 1),Z4089,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1112 85),(R u37 Z1972 37),(R (R Z3313 u124 124) u126 126)⟩,⟨Z599,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2242,Z3613⟩,⟨Z793,(R Z1576 u15 15),(R (R Z2459 u64 64) u176 176),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3934,(R u65 Z25 65),(R u65 Z25 65)⟩,Z817,Z1601,Z2594⟩,⟨⟨(R u100 Z187 100),(R Z4032 u126 126),(R u100 Z187 100),(R u100 Z187 100)⟩,Z1023,(R (R u100 Z1869 100) u108 108),(R u120 Z2904 120)⟩,⟨⟨Z496,(R Z4133 u114 114),Z496,Z496⟩,Z1180,(R u100 Z2044 100),Z3390⟩,⟨(R Z669 u69 69),(R u21 Z1452 21),(R Z2351 u42 42),Z3691⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3954,(R u65 Z65 65),(R u65 Z65 65)⟩,Z896,Z1643,Z2649⟩,⟨⟨Z300,Z4051,Z300,Z300⟩,(R u21 Z1053 21),(R u101 Z1898 101),(R u57 Z3112 57)⟩,⟨⟨Z541,(R Z4152 u126 126),Z541,Z541⟩,(R u120 Z1218 120),(R u57 Z2083 57),Z3489⟩,⟨Z719,Z1511,Z2394,Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3991,(R u65 Z115 65),(R u65 Z115 65)⟩,Z944,Z1712,Z2770⟩,⟨⟨Z391,Z4072,Z391,Z391⟩,(R u21 Z1080 21),(R u101 Z1938 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z566,Z1293,(R (R Z2195 u59 59) u171 171),Z3546⟩,⟨(R u79 Z771 79),(R (R Z1549 u90 90) u126 126),(R u79 Z2424 79),Z3872⟩⟩,⟨⟨⟨Z158,(R Z4013 u126 126),Z158,Z158⟩,Z984,(R u100 Z1800 100),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z443 65),Z4093,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1131 21),(R u101 Z1986 101),Z3321⟩,⟨(R Z614 u108 108),Z1375,(R u37 Z2284 37),Z3637⟩,⟨Z797,Z1580,(R Z2482 u108 108),(R Z3915 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3921,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u79 Z806 79),Z1586,(R Z2487 u108 108)⟩,⟨⟨Z175,Z4018,Z175,Z175⟩,Z992,Z1817,Z2852⟩,⟨⟨Z465,(R Z4100 u126 126),Z465,Z465⟩,(R u21 Z1143 21),(R u101 Z1997 101),Z3328⟩,⟨(R (R Z639 u5 5) u15 15),(R (R Z1393 u89 89) u123 123),(R u101 Z2304 101),Z3645⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3941,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z822,Z1620,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z270 u5 5),(R Z4037 u90 90),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1037,(R u37 Z1878 37),(R u120 Z2910 120)⟩,⟨⟨Z512,(R Z4139 u126 126),Z512,Z512⟩,Z1193,(R u120 (R u100 Z2049 100) 120),Z3420⟩,⟨Z690,(R u85 Z1475 85),(R u106 Z2366 106),Z3704⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3960,(R u65 Z70 65),(R u65 Z70 65)⟩,Z903,Z1655,(R u120 Z2680 120)⟩,⟨⟨(R u79 Z346 79),Z4058,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1062 85),(R u37 Z1907 37),Z3167⟩,⟨⟨Z546,(R Z4159 u126 126),Z546,Z546⟩,(R u120 Z1224 120),(R u122 (R u106 Z2163 106) 122),Z3501⟩,⟨(R u79 Z751 79),Z1516,Z2409,Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4000,(R u65 Z127 65),(R u65 Z127 65)⟩,Z957,(R u106 Z1756 106),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z402,Z4078,Z402,Z402⟩,(R u85 Z1104 85),Z1958,(R (R Z3260 u123 123) u125 125)⟩,⟨Z578,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3602⟩,⟨(R u79 Z776 79),Z1557,Z2429,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3925,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u79 Z810 79),(R u79 Z1591 79),Z2554⟩,⟨⟨(R u100 Z180 100),Z4024,(R u100 Z180 100),(R u100 Z180 100)⟩,(R (R Z1013 u28 28) u148 148),(R u100 Z1850 100),(R u120 Z2892 120)⟩,⟨⟨Z476,(R Z4125 u114 114),Z476,Z476⟩,(R u85 Z1157 85),Z2011,Z3357⟩,⟨(R u79 Z645 79),Z1437,Z2329,Z3663⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3945,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R u1 Z842 1) 21),(R (R Z1630 u64 64) u160 160),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z287,(R Z4043 u90 90),Z287,Z287⟩,Z1041,(R u101 Z1889 101),(R u57 Z2925 57)⟩,⟨⟨Z521,(R Z4143 u114 114),Z521,Z521⟩,(R Z1204 u56 56),(R u120 Z2053 120),Z3445⟩,⟨Z702,Z1500,(R Z2379 u126 126),Z3747⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3984 u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z931 u90 90) u114 114),Z1659,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z369,(R Z4063 u126 126),Z369,Z369⟩,(R u85 Z1068 85),(R u37 Z1913 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u79 Z551 79),(R Z4166 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u120 Z1228 120),Z2175,Z3517⟩,⟨(R u79 Z758 79),Z1520,Z2414,Z3824⟩⟩,⟨⟨⟨Z139,Z4004,Z139,Z139⟩,Z970,Z1785,Z2825⟩,⟨⟨Z406,Z4086,Z406,Z406⟩,(R u85 Z1108 85),(R u37 Z1969 37),(R u120 Z3299 120)⟩,⟨(R (R Z590 u28 28) u140 140),Z1352,Z2229,Z3610⟩,⟨Z790,Z1566,Z2444,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3931,(R u65 Z21 65),(R u65 Z21 65)⟩,Z814,Z1597,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z184,Z4028,Z184,Z184⟩,Z1020,(R (R u100 Z1866 100) u108 108),(R u120 Z2896 120)⟩,⟨⟨Z486,(R Z4130 u124 124),Z486,Z486⟩,(R u85 Z1167 85),(R (R Z2034 u36 36) u56 56),Z3376⟩,⟨Z654,(R (R Z1446 u90 90) u124 124),Z2343,Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3951,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R u65 Z868 65) 85),Z1639,(R Z2645 u123 123)⟩,⟨⟨Z293,(R (R Z4048 u90 90) u126 126),Z293,Z293⟩,(R u21 Z1049 21),(R u101 Z1894 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z533 u15 15),Z4148,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u120 Z1215 120),(R u120 Z2057 120),Z3473⟩,⟨Z712,Z1506,Z2387,Z3755⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3988,(R u1 Z102 1),(R u1 Z102 1)⟩,Z936,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z377 u136 136),Z4069,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1076,(R u101 Z1934 101),Z3227⟩,⟨(R u79 Z557 79),(R u57 Z1245 57),(R (R Z2191 u59 59) u171 171),Z3524⟩,⟨(R u79 Z767 79),Z1529,(R u79 Z2418 79),Z3866⟩⟩,⟨⟨⟨Z149,Z4008,Z149,Z149⟩,Z980,(R u100 Z1797 100),(R u120 Z2837 120)⟩,⟨⟨(R Z429 u137 137),Z4090,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1128,(R u37 Z1974 37),Z3317⟩,⟨Z608,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2276,Z3632⟩,⟨Z794,(R Z1577 u15 15),(R (R Z2460 u64 64) u176 176),(R Z3910 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3935,(R u65 Z26 65),(R u65 Z26 65)⟩,Z818,Z1606,Z2600⟩,⟨⟨Z188,Z4033,Z188,Z188⟩,Z1026,(R (R u100 Z1870 100) u108 108),(R u120 Z2906 120)⟩,⟨⟨(R u106 Z498 106),Z4134,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1182,(R u120 Z2045 120),Z3412⟩,⟨Z671,(R u21 Z1455 21),(R Z2354 u42 42),Z3694⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3955,(R u65 Z66 65),(R u65 Z66 65)⟩,Z897,Z1645,Z2651⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4052,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1057 21),(R u101 Z1901 101),(R u57 Z3117 57)⟩,⟨⟨Z542,Z4153,Z542,Z542⟩,Z1219,(R Z2086 u42 42),Z3491⟩,⟨Z720,Z1512,Z2399,Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3992,(R u65 Z116 65),(R u65 Z116 65)⟩,Z945,(R (R Z1734 u36 36) u42 42),Z2771⟩,⟨⟨Z392,Z4073,Z392,Z392⟩,(R u21 Z1081 21),(R u101 Z1939 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z567,Z1296,(R (R Z2196 u59 59) u171 171),Z3548⟩,⟨(R u79 Z772 79),(R (R Z1551 u90 90) u126 126),Z2425,Z3895⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4014 u126 126),(R Z163 u36 36),(R Z163 u36 36)⟩,Z985,(R u100 Z1801 100),(R u120 Z2841 120)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4094,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u21 Z1133 21),(R u101 Z1987 101),Z3322⟩,⟨(R Z615 u108 108),(R Z1388 u89 89),(R u37 Z2285 37),Z3639⟩,⟨(R Z798 u15 15),(R u79 Z1582 79),(R Z2483 u108 108),(R Z3916 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3922,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u79 Z807 79),(R u79 Z1587 79),(R u57 Z2490 57)⟩,⟨⟨(R u100 Z176 100),Z4019,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1001,(R u100 Z1845 100),Z2858⟩,⟨⟨Z470,Z4101,Z470,Z470⟩,(R u21 Z1144 21),(R u101 Z1998 101),Z3351⟩,⟨(R (R Z640 u5 5) u15 15),Z1425,(R u101 Z2311 101),Z3649⟩⟩,⟨⟨⟨Z35,Z3942,Z35,Z35⟩,Z823,(R (R Z1627 u28 28) u160 160),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z272 u5 5),(R Z4040 u90 90),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1038,(R u37 Z1879 37),(R u120 Z2911 120)⟩,⟨⟨Z515,Z4140,Z515,Z515⟩,Z1194,(R u100 Z2050 100),Z3424⟩,⟨(R Z692 u142 142),(R u85 Z1481 85),(R u106 Z2368 106),Z3706⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3981,(R u65 Z71 65),(R u65 Z71 65)⟩,Z904,Z1656,(R u100 Z2683 100)⟩,⟨⟨(R Z349 u69 69),Z4059,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1064 85),(R u37 Z1908 37),Z3168⟩,⟨⟨Z547,Z4160,Z547,Z547⟩,Z1225,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3503⟩,⟨(R u79 Z753 79),Z1517,Z2411,Z3820⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4001 u114 114),(R u65 Z128 65),(R u65 Z128 65)⟩,Z959,Z1765,Z2806⟩,⟨⟨Z403,Z4083,Z403,Z403⟩,(R u85 Z1105 85),(R u37 Z1959 37),(R Z3261 u125 125)⟩,⟨(R (R Z586 u28 28) u140 140),(R (R Z1313 u58 58) u154 154),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3606⟩,⟨Z777,Z1558,Z2435,(R Z3901 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3926,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u79 Z811 79),Z1592,Z2560⟩,⟨⟨Z181,Z4025,Z181,Z181⟩,(R (R Z1014 u28 28) u148 148),(R u100 Z1851 100),(R u120 Z2893 120)⟩,⟨⟨(R Z481 u42 42),Z4126,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u85 Z1158 85),Z2020,Z3359⟩,⟨(R u79 Z647 79),(R (R Z1442 u90 90) u124 124),Z2332,Z3665⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3946,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R u1 Z847 1) 21),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z288,(R Z4044 u90 90),Z288,Z288⟩,(R u21 Z1044 21),(R u101 Z1890 101),(R u57 Z2926 57)⟩,⟨⟨Z522,(R (R Z4145 u114 114) u124 124),Z522,Z522⟩,(R Z1205 u56 56),(R u120 (R u100 Z2054 100) 120),Z3447⟩,⟨Z705,Z1501,Z2382,Z3749⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3985,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z932 u114 114),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z372,Z4064,Z372,Z372⟩,(R u85 Z1069 85),(R u37 Z1915 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨Z554,(R Z4167 u126 126),Z554,Z554⟩,Z1229,Z2177,Z3519⟩,⟨(R u79 Z761 79),Z1521,(R u79 Z2415 79),Z3825⟩⟩,⟨⟨⟨Z141,Z4005,Z141,Z141⟩,Z971,(R Z1787 u36 36),(R Z2827 u56 56)⟩,⟨⟨(R u1 Z408 1),(R Z4087 u114 114),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1109 85),(R u37 Z1970 37),Z3300⟩,⟨(R (R Z591 u28 28) u140 140),Z1353,Z2230,Z3611⟩,⟨Z791,Z1571,(R (R Z2456 u64 64) u176 176),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3932 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,Z815,(R u79 Z1598 79),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u100 Z185 100),Z4029,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1021,(R u100 Z1867 100),(R u120 Z2902 120)⟩,⟨⟨(R u106 Z489 106),(R Z4131 u126 126),(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 Z1169 85),(R u100 Z2042 100),Z3380⟩,⟨(R u79 Z656 79),Z1447,Z2345,Z3689⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3952,(R u65 Z63 65),(R u65 Z63 65)⟩,Z883,Z1640,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z296 u69 69),(R Z4049 u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1050 21),(R u101 Z1895 101),(R u57 Z3106 57)⟩,⟨⟨(R Z534 u15 15),Z4149,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1216,(R u57 Z2076 57),Z3475⟩,⟨Z714,Z1507,Z2388,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3989,(R u1 Z103 1),(R u1 Z103 1)⟩,Z941,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z378 u136 136),Z4070,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u21 Z1077 21),(R u101 Z1936 101),Z3231⟩,⟨Z558,(R u57 Z1248 57),(R (R Z2193 u59 59) u171 171),Z3525⟩,⟨(R u79 Z768 79),Z1540,Z2420,Z3868⟩⟩,⟨⟨⟨Z152,(R Z4011 u124 124),Z152,Z152⟩,Z982,(R u100 Z1798 100),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z434 65),Z4091,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1129,(R Z1983 u167 167),Z3318⟩,⟨Z612,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3633⟩,⟨Z795,(R Z1578 u15 15),(R (R Z2461 u64 64) u176 176),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3937 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,Z819,Z1608,Z2604⟩,⟨⟨Z258,(R Z4034 u90 90),Z258,Z258⟩,Z1029,(R u37 Z1873 37),(R u120 Z2907 120)⟩,⟨⟨(R u106 Z500 106),Z4135,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1187,Z2046,Z3415⟩,⟨Z674,(R u21 Z1456 21),(R u106 Z2356 106),Z3697⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3956,(R u65 Z67 65),(R u65 Z67 65)⟩,Z898,Z1651,Z2656⟩,⟨⟨(R u79 Z331 79),Z4055,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z3118 57)⟩,⟨⟨(R u79 Z543 79),(R Z4156 u124 124),(R u79 Z543 79),(R u79 Z543 79)⟩,(R u120 Z1221 120),(R u122 (R u106 Z2160 106) 122),Z3495⟩,⟨Z721,Z1513,(R Z2404 u15 15),Z3811⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3997,(R u65 Z117 65),(R u65 Z117 65)⟩,Z946,(R u106 (R u100 Z1749 100) 106),(R Z2776 u56 56)⟩,⟨⟨Z395,Z4074,Z395,Z395⟩,(R u21 Z1083 21),(R u101 Z1940 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z570,Z1305,Z2214,Z3550⟩,⟨(R u79 Z773 79),(R (R Z1552 u90 90) u126 126),(R u79 Z2426 79),Z3896⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4015,(R Z164 u36 36),(R Z164 u36 36)⟩,Z988,Z1808,(R u120 Z2842 120)⟩,⟨⟨Z459,(R Z4097 u124 124),Z459,Z459⟩,(R u21 Z1140 21),(R u101 Z1988 101),Z3323⟩,⟨(R Z616 u108 108),(R (R Z1389 u89 89) u123 123),(R u37 Z2287 37),Z3641⟩,⟨(R Z801 u15 15),Z1583,(R Z2484 u108 108),Z3917⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
