import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2724622 : Store4 := (node (node (node (node (node (lf 155655) (lf 12282388627) (lf 1761433) (lf 141304224686305)) (node (lf 29139004465157) (lf 68723570860061) (lf 9445746397716005126304) (lf 12215058486)) (node (lf 55528088969221) (lf 106115691323553) (lf 139104396091565) (lf 1736771)) (node (lf 128655344124076) (lf 15906513101) (lf 16980549861) (lf 128655344124076))) (node (node (lf 11074183301) (lf 9002857884217955877012) (lf 14967070875) (lf 3211559)) (node (lf 5838659603) (lf 103916399665309) (lf 9003074083391570215076) (lf 98966515908636)) (node (lf 1026915284316102788) (lf 1859779) (lf 140203907735727) (lf 16644735096)) (node (lf 8707709976289488437388) (lf 4058707078566841466894) (lf 2056315) (lf 8707709976289488437388))) (node (node (lf 13355901063) (lf 9076653869361651826838) (lf 139103053717661) (lf 3227975)) (node (lf 33537319477275) (lf 9298023808193998979228) (lf 57731273498665) (lf 125355600674856)) (node (lf 100616656707719) (lf 15503909063) (lf 1007715) (lf 16107995236)) (node (lf 16040452239) (lf 16174948557) (lf 563017031416119356) (lf 16040452239))) (node (node (lf 1187857) (lf 9150449853405299277976) (lf 140202833862875) (lf 3211631)) (node (lf 53330676293649) (lf 106115691405495) (lf 876643) (lf 125356540198966)) (node (lf 101716168335525) (lf 1695949) (lf 2056419) (lf 101716168335525)) (node (lf 132503030833321) (lf 14295916693) (lf 141304358887615) (lf 132503030833321)))) (node (node (node (lf 1204359) (lf 270245118056103956) (lf 16711852185) (lf 9482761497348356702400)) (node (lf 117108525670547) (lf 35738221912093) (lf 1053968771944571074) (lf 1736856)) (node (lf 88255274378863047984037892) (lf 7121298999747529801888) (lf 8855504637150434525356) (lf 1966275)) (node (lf 7315267629) (lf 15906611405) (lf 16443547829) (lf 7315267629))) (node (node (lf 2617319431) (lf 34088551858214) (lf 53332555816989) (lf 3195179)) (node (lf 47832446984199) (lf 106115557138589) (lf 495453140528414790) (lf 14228357148)) (node (lf 30239724216359) (lf 15369674949) (lf 9372026984762365821102) (lf 125358687682646)) (node (lf 7449485359) (lf 14966972615) (lf 8523833435) (lf 7449485359))) (node (node (lf 11342520455) (lf 101717107974297) (lf 1826911) (lf 3260747)) (node (lf 6936696433977169445004) (lf 69823350956091) (lf 15638257893) (lf 105565196386356)) (node (lf 127005875364007) (lf 8486466157489704943750) (lf 811059) (lf 138553901154406)) (node (lf 35737416622097) (lf 16174948497) (lf 139104127525053) (lf 35737416622097))) (node (node (lf 7674638256168252833928) (lf 12685107379) (lf 140202699579599) (lf 3187075)) (node (lf 123705863938193) (lf 140200686117039) (lf 1925347) (lf 136351656640566)) (node (lf 128105521160357) (lf 1794255) (lf 1859763) (lf 128105521160357)) (node (lf 132504104607913) (lf 1761367) (lf 9445881521099734106302) (lf 132504104607913)))) (node (node (node (lf 1089541) (lf 522450545680875540) (lf 1117015867253227672) (lf 3252619)) (node (lf 117108525703317) (lf 68723570810925) (lf 4280113054993776934948) (lf 15436284006)) (node (lf 99517145063557) (lf 9445602264933327044768) (lf 69826438291535) (lf 17047249022)) (node (lf 11879686309) (lf 6376005711) (lf 17114783975) (lf 11879686309))) (node (node (lf 4765048839) (lf 105015777091751) (lf 139103322218715) (lf 3326251)) (node (lf 118209782145171) (lf 139101174472861) (lf 9076870068535266394310) (lf 126454307012636)) (node (lf 56627600613383) (lf 125908377182341) (lf 9445818464107210014896) (lf 138552827412566)) (node (lf 4058562945784431820814) (lf 8781650092566125265038) (lf 16980598971) (lf 4058562945784431820814))) (node (node (lf 11342520453) (lf 101717107875993) (lf 53332690001999) (lf 3211601)) (node (lf 2214830097) (lf 4362592303) (lf 136905372803301) (lf 16107601972)) (node (lf 1035927981531652230) (lf 1908933) (lf 2056437) (lf 17046683755)) (node (lf 11215841098488869093392) (lf 5839151123) (lf 9445872513899808129212) (lf 11215841098488869093392))) (node (node (lf 12013707411) (lf 12550824091) (lf 1144037465621446862) (lf 100065222246416)) (node (lf 303139) (lf 1581121) (lf 68726792429613) (lf 117660629778496)) (node (lf 8560118009301034123400) (lf 1053962173398220994) (lf 8121131109) (lf 8560118009301034123400)) (node (lf 3691421747) (lf 47834259308566) (lf 9408965512754617893054) (lf 3691421747)))) (node (node (node (lf 4630683653) (lf 6936804533563976614036) (lf 4501428942933745877018) (lf 3178773)) (node (lf 117108525670533) (lf 95509714830349899919622172) (lf 9003074085041039229124) (lf 16644243576)) (node (lf 125906229502117) (lf 680003) (lf 140203907735783) (lf 15436775526)) (node (lf 11611185293) (lf 7449731143) (lf 16577781943) (lf 11611185293))) (node (node (lf 10134610055) (lf 7010591510958326464662) (lf 139103322218709) (lf 3277117)) (node (lf 6789122479188201341064) (lf 139100905906333) (lf 9076870068535266164902) (lf 100066832859176)) (node (lf 88859811120685952352403462) (lf 56630687883271) (lf 9445818463007429755056) (lf 15772418144)) (node (lf 12819226791) (lf 1513254010252525584) (lf 9372081034554964132026) (lf 12819226791))) (node (node (lf 86321394720901) (lf 136901614280873) (lf 8523620447) (lf 3318163)) (node (lf 6509830161) (lf 69823216705591) (lf 136905372803241) (lf 13087719478)) (node (lf 468396903785332744) (lf 1044949476048404616) (lf 2056439) (lf 139654620758136)) (node (lf 106114751783057) (lf 14430134419) (lf 69827176546398) (lf 106114751783057))) (node (node (lf 14161240211) (lf 35738222026805) (lf 53332622934048) (lf 10470227996)) (node (lf 29140078370853) (lf 35738289143840) (lf 139104396091621) (lf 16107700288)) (node (lf 1433773) (lf 6241755205) (lf 7852564533) (lf 1433773)) (node (lf 12282405043) (lf 1761493) (lf 141304358969585) (lf 12282405043))))) (node (node (node (node (lf 9518817198302440767492) (lf 12550824083) (lf 1843413) (lf 141304224686273)) (node (lf 1243008891726479364) (lf 35738221977645) (lf 1859683) (lf 12886147136)) (node (lf 55528894341157) (lf 106115557105825) (lf 132507057627309) (lf 1736899)) (node (lf 1417261) (lf 14832738501) (lf 16980549845) (lf 1417261))) (node (node (lf 13221666949) (lf 9002857885867424645268) (lf 14698569883) (lf 3227943)) (node (lf 47832446984211) (lf 139100906021045) (lf 9003074085041038983332) (lf 100066027552796)) (node (lf 1026919682362613892) (lf 1613893) (lf 132507191861423) (lf 16913170556)) (node (lf 1433647) (lf 14027448519) (lf 8523849851) (lf 1433647))) (node (node (lf 13356032135) (lf 9076653868811560468630) (lf 139103053652125) (lf 3162443)) (node (lf 121506840682651) (lf 1564735) (lf 66527500754985) (lf 126455112319016)) (node (lf 127005875314855) (lf 15503777927) (lf 1007699) (lf 138553766936676)) (node (lf 8781505959783715618958) (lf 132506252353741) (lf 563017031415988284) (lf 8781505959783715618958))) (node (node (lf 7674638247921714299016) (lf 4228358203) (lf 140202833862871) (lf 3285391)) (node (lf 88521223381137) (lf 140200686117051) (lf 1007723) (lf 126456051843126)) (node (lf 101716168335497) (lf 1679555) (lf 2056403) (lf 101716168335497)) (node (lf 132504104607917) (lf 117112149942421) (lf 140204578824383) (lf 132504104607917)))) (node (node (node (lf 1597575) (lf 522450545680990244) (lf 2040033) (lf 3162371)) (node (lf 117110136283283) (lf 68723839311917) (lf 1876069) (lf 14362542166)) (node (lf 99517413531813) (lf 9445602264933595545776) (lf 9298240007368015970476) (lf 16644595832)) (node (lf 4094009381) (lf 15906480269) (lf 16443416757) (lf 4094009381))) (node (node (lf 4764803079) (lf 34088551858198) (lf 68725987057741) (lf 3244331)) (node (lf 100615582834835) (lf 139101174472885) (lf 495453140528414758) (lf 117658213859356)) (node (lf 56628003282983) (lf 15369543813) (lf 9372022478413690945710) (lf 126458199326806)) (node (lf 4228243495) (lf 16040714439) (lf 8523833403) (lf 4228243495))) (node (node (lf 9731907717) (lf 106115288719529) (lf 53332690034775) (lf 3293515)) (node (lf 8117414157133615890572) (lf 35738356211759) (lf 16175145191) (lf 13087703092)) (node (lf 127005875298439) (lf 1630405) (lf 679987) (lf 139653412798566)) (node (lf 35737416605737) (lf 132506252353681) (lf 9445872513900345131228) (lf 35737416605737))) (node (node (lf 1543675923) (lf 12685107355) (lf 1008928926708973774) (lf 3219847)) (node (lf 106113677861009) (lf 140200551866551) (lf 2056427) (lf 138550679928886)) (node (lf 6789194545579406164104) (lf 1925327) (lf 1728691) (lf 6789194545579406164104)) (node (lf 132503030800529) (lf 52232641372183) (lf 9445881521099733975230) (lf 132503030800529)))) (node (node (node (lf 1409359877) (lf 103916265447589) (lf 6376104027) (lf 3293443)) (node (lf 99516071190661) (lf 68723570810909) (lf 4280131071041755185188) (lf 1245291)) (node (lf 125906229469349) (lf 9445602263833815416992) (lf 69826438291503) (lf 14363033686)) (node (lf 12685025453) (lf 7449747535) (lf 17114783959) (lf 12685025453))) (node (node (lf 9597689991) (lf 101717107859607) (lf 139103053766869) (lf 3178801)) (node (lf 118209782145159) (lf 103915996946589) (lf 9076870068535266394278) (lf 10469859356)) (node (lf 56628540203047) (lf 8412670172895966150788) (lf 8892402629997261095088) (lf 139652339056726)) (node (lf 11879702695) (lf 1712209) (lf 17114816731) (lf 11879702695))) (node (node (lf 10268844169) (lf 106115288703145) (lf 69825498701911) (lf 3293521)) (node (lf 4362346525) (lf 69823350956079) (lf 16175145189) (lf 136351522422836)) (node (lf 1384489) (lf 1613961) (lf 2007267) (lf 16644964472)) (node (lf 11215908654132681342992) (lf 14698586323) (lf 9335178535360133824700) (lf 11215908654132681342992))) (node (node (lf 14161191059) (lf 16845856923) (lf 1843297) (lf 105562780467216)) (node (lf 319523) (lf 35738356260897) (lf 68726792233005) (lf 123158187999296)) (node (lf 8560118009301034107016) (lf 5436448837) (lf 8121131061) (lf 8560118009301034107016)) (node (lf 3959857203) (lf 51682885550102) (lf 141304359002353) (lf 3959857203)))) (node (node (node (lf 10000343173) (lf 9002857885867424759972) (lf 14967087323) (lf 3178789)) (node (lf 117110136348821) (lf 106115557187765) (lf 9003074085041039229092) (lf 16912679036)) (node (lf 125905692565637) (lf 1614019) (lf 132507192058063) (lf 1736811)) (node (lf 15906218149) (lf 5302181903) (lf 16577650871) (lf 15906218149))) (node (node (lf 11208351879) (lf 9076653869361651925158) (lf 139103322218701) (lf 3350935)) (node (lf 119857237680274) (lf 7084401006900703232156) (lf 9076870067985174806694) (lf 105564391079976)) (node (lf 100617059377319) (lf 12027736546106338197510) (lf 1007733) (lf 16107962464)) (node (lf 11745419407) (lf 16174948559) (lf 2072701) (lf 11745419407))) (node (node (lf 95118293082253) (lf 106115288604825) (lf 69825364451415) (lf 3178861)) (node (lf 6510092321) (lf 8523341883) (lf 16175145129) (lf 14228570166)) (node (lf 468400752277372936) (lf 647245) (lf 2023651) (lf 139654889193596)) (node (lf 132504104607919) (lf 14698569875) (lf 69827176546366) (lf 132504104607919))) (node (node (lf 7748434236364146507923) (lf 68723839311931) (lf 436900847076114464) (lf 1245219)) (node (lf 55528357437477) (lf 292768064666468384) (lf 132507057823949) (lf 136352327729216)) (node (lf 1532077) (lf 7315497029) (lf 16712114405) (lf 1532077)) (node (lf 12550840499) (lf 14430150809) (lf 141304358904033) (lf 12550840499))))) (node (node (node (node (lf 1106053) (lf 1482805) (lf 2040021) (lf 141304224555201)) (node (lf 99516071190675) (lf 35738221977629) (lf 6913040483) (lf 1245251)) (node (lf 55528357404677) (lf 106115288670369) (lf 139104127590605) (lf 14362894422)) (node (lf 3288703013) (lf 15906480325) (lf 16980549813) (lf 3288703013))) (node (node (lf 13221798021) (lf 1499191) (lf 1810525) (lf 3326247)) (node (lf 5838659591) (lf 139100906021021) (lf 1892455) (lf 105563585773596)) (node (lf 1026919682631049348) (lf 1459208065340948484) (lf 140203773452495) (lf 17047388286)) (node (lf 3288719399) (lf 14966989007) (lf 8389615707) (lf 3288719399))) (node (node (lf 1122313) (lf 106115288719541) (lf 9298167940976811344076) (lf 3195211)) (node (lf 121506840682645) (lf 35738356244535) (lf 66527500738601) (lf 139649252048936)) (node (lf 127004935774343) (lf 127008023109831) (lf 1007667) (lf 16108011622)) (node (lf 1450033) (lf 132505178579089) (lf 563017030879117372) (lf 1450033))) (node (node (lf 7674638256168252850316) (lf 4094124083) (lf 140202833862863) (lf 3342703)) (node (lf 106113677893785) (lf 106115691372719) (lf 1941739) (lf 12214689846)) (node (lf 101716705222821) (lf 1794253) (lf 2056371) (lf 101716705222821)) (node (lf 132503030833297) (lf 14832803989) (lf 140203773386943) (lf 132503030833297)))) (node (node (node (lf 1597587) (lf 522450545680990228) (lf 1843353) (lf 3187075)) (node (lf 86321931657349) (lf 68723839311901) (lf 4280131071041755430980) (lf 15033630816)) (node (lf 95119098552453) (lf 9445602264933595545760) (lf 9298226494919463764140) (lf 16913031292)) (node (lf 7315234853) (lf 1695823) (lf 17114800375) (lf 7315234853))) (node (node (lf 2617434119) (lf 30239925518358) (lf 68725987057693) (lf 3260715)) (node (lf 100615582834823) (lf 106115557073053) (lf 468430992672604198) (lf 123155772080156)) (node (lf 30239321546759) (lf 125908377247941) (lf 132507192107185) (lf 14362173526)) (node (lf 7449468967) (lf 16040845519) (lf 17114833147) (lf 7449468967))) (node (node (lf 92919001325701) (lf 106115288719513) (lf 69825498701915) (lf 3342667)) (node (lf 4228128791) (lf 4362592311) (lf 132506789404841) (lf 14228553780)) (node (lf 819750800968704134) (lf 14027382921) (lf 549502932790951986) (lf 1966315)) (node (lf 35737416605713) (lf 1728595) (lf 9445872513900345131196) (lf 35737416605713))) (node (node (lf 3422740499) (lf 16845873339) (lf 1144037465621479638) (lf 10201726992)) (node (lf 123708011454617) (lf 140200551833775) (lf 1941613) (lf 139650191573046)) (node (lf 8560118009301034123428) (lf 1794243) (lf 9224480056518695862450) (lf 8560118009301034123428)) (node (lf 132504104607889) (lf 51682885648454) (lf 9445881521099197104318) (lf 132504104607889)))) (node (node (node (lf 4630585349) (lf 101716973625493) (lf 6241869907) (lf 3326211)) (node (lf 117110136316053) (lf 68723570745373) (lf 130307766132901) (lf 1925272)) (node (lf 125905424130181) (lf 565315) (lf 13503516619794991923246) (lf 15034122336)) (node (lf 15906250925) (lf 5436465167) (lf 17114783927) (lf 15906250925))) (node (node (lf 10134560903) (lf 100617327796375) (lf 121510733455517) (lf 3309875)) (node (lf 963853893275631750) (lf 139100905971885) (lf 8781695141208057757862) (lf 139648446742556)) (node (lf 88858040197222780681601030) (lf 1630279) (lf 9445818464107209818288) (lf 125359358771296)) (node (lf 12819243183) (lf 53331750412305) (lf 17114816699) (lf 12819243183))) (node (node (lf 11342585993) (lf 106115288703129) (lf 6510338135) (lf 3342673)) (node (lf 6509830173) (lf 8523358271) (lf 132506789388457) (lf 139650057355316)) (node (lf 26940786663461) (lf 1908945) (lf 2007251) (lf 16913399932)) (node (lf 106114751783081) (lf 14295916691) (lf 9445872510601273245884) (lf 106114751783081))) (node (node (lf 10403111059) (lf 9224227824150620029082) (lf 53332690051105) (lf 14228258832)) (node (lf 417827) (lf 35738356162593) (lf 13429720636300764741676) (lf 125357211287616)) (node (lf 876591) (lf 6241787981) (lf 8389566565) (lf 876591)) (node (lf 3557187603) (lf 9076798001593970114710) (lf 141304359002337) (lf 3557187603)))) (node (node (node (lf 11074084997) (lf 9002857885867424759956) (lf 16846135515) (lf 3227941)) (node (lf 117110136283269) (lf 106115557187741) (lf 8707908163813707907236) (lf 17046896766)) (node (lf 125906229436549) (lf 1630403) (lf 132507192058031) (lf 1925332)) (node (lf 15906349229) (lf 7449862223) (lf 2039929) (lf 15906349229))) (node (node (lf 13355835527) (lf 9076653869361651925142) (lf 139103053717709) (lf 3227973)) (node (lf 119859250946194) (lf 9298023808194401697948) (lf 1908841) (lf 14228455464)) (node (lf 96218610196615) (lf 15503843527) (lf 958563) (lf 139653010145376)) (node (lf 16040452263) (lf 132506252353743) (lf 68726792364093) (lf 16040452263))) (node (node (lf 113259362508934) (lf 9150418326558640242840) (lf 69825364418639) (lf 3309933)) (node (lf 53328528777233) (lf 69823216672815) (lf 893035) (lf 117659958689846)) (node (lf 468400752277356552) (lf 745551) (lf 2023635) (lf 468400752277356552)) (node (lf 132503030849681) (lf 8043744303020015894674) (lf 69827176415294) (lf 132503030849681))) (node (node (lf 1220629) (lf 33539064504349) (lf 53332622835744) (lf 11275534376)) (node (lf 29139809902597) (lf 35738289045536) (lf 132507057823917) (lf 138551351017536)) (node (lf 1925293) (lf 7315628109) (lf 16712114389) (lf 1925293)) (node (lf 12148170899) (lf 1843415) (lf 141304358904001) (lf 12148170899))))) (node (node (node (node (lf 1597573) (lf 33538661834773) (lf 1745049) (lf 141303956250817)) (node (lf 99516339626131) (lf 68723839311925) (lf 15504023779) (lf 1597592)) (node (lf 88253503491431971867082756) (lf 141300197695665) (lf 139104127590573) (lf 15033983072)) (node (lf 4094042157) (lf 13758931085) (lf 16443547861) (lf 4094042157))) (node (node (lf 1543577607) (lf 34638307581975) (lf 68725987057755) (lf 3162411)) (node (lf 5838921751) (lf 106115557138605) (lf 61029808136231) (lf 13087506460)) (node (lf 1368103) (lf 15369609413) (lf 140203773452463) (lf 123159664394326)) (node (lf 4228259887) (lf 16040730831) (lf 8389615675) (lf 4228259887))) (node (node (lf 92919001325703) (lf 101717107974313) (lf 8265136760400524181660) (lf 3244363)) (node (lf 121506840682637) (lf 4362592315) (lf 132506789404901) (lf 100067638165556)) (node (lf 100617059360903) (lf 127008023044231) (lf 811091) (lf 136354877866086)) (node (lf 35737416622121) (lf 16175079633) (lf 563013732344234044) (lf 35737416622121))) (node (node (lf 7674638256168252850312) (lf 12819341499) (lf 140202699612375) (lf 3252619)) (node (lf 106113677893777) (lf 140200686117047) (lf 1958123) (lf 16107618358)) (node (lf 101716168319113) (lf 1925325) (lf 1859795) (lf 101716168319113)) (node (lf 106114751733905) (lf 9003002017000365523092) (lf 9445881521099734106334) (lf 106114751733905)))) (node (node (node (lf 106662426886276) (lf 522446697188851732) (lf 2039961) (lf 3227907)) (node (lf 99516339658901) (lf 33538661785629) (lf 4280131071041755430948) (lf 15302066276)) (node (lf 125905692598437) (lf 9445602264933595480224) (lf 1957999) (lf 17046683715)) (node (lf 7315365933) (lf 5436465223) (lf 16712130743) (lf 7315365933))) (node (node (lf 4764917767) (lf 34088551759894) (lf 12839492372788972978204) (lf 3309867)) (node (lf 118209782161559) (lf 139101174472877) (lf 495453140528185382) (lf 125354795368476)) (node (lf 56628540153895) (lf 125907840311429) (lf 9445818464107210014928) (lf 136353804124246)) (node (lf 7449600047) (lf 16040714383) (lf 16980599003) (lf 7449600047))) (node (node (lf 10268778629) (lf 136902151184567) (lf 6510338139) (lf 3178833)) (node (lf 1318945) (lf 69823350956087) (lf 15638257833) (lf 123157382692916)) (node (lf 1035923583082487942) (lf 1712325) (lf 2023669) (lf 16912449643)) (node (lf 35737416572945) (lf 6107619411) (lf 9445872513900345000124) (lf 35737416572945))) (node (node (lf 10134659219) (lf 16845889723) (lf 1144037465621479630) (lf 85771570872336)) (node (lf 1008894837687255184) (lf 1144019871287689390) (lf 68726792429645) (lf 14228652096)) (node (lf 8560118005452542083208) (lf 1925339) (lf 8389599349) (lf 8560118005452542083208)) (node (lf 1466419) (lf 51682885648406) (lf 9445881518900173848766) (lf 1466419)))) (node (node (node (lf 2483200005) (lf 103915996881045) (lf 8255152219) (lf 3350935)) (node (lf 99516339626117) (lf 95507501207548606221221916) (lf 130307497435301) (lf 1966232)) (node (lf 99517413499013) (lf 581699) (lf 13503584176538449985582) (lf 15302557796)) (node (lf 12684992677) (lf 6375989319) (lf 16577781975) (lf 12684992677))) (node (node (lf 11208302727) (lf 105015642742935) (lf 139103053766813) (lf 3178813)) (node (lf 10805780631) (lf 139100905971869) (lf 9076843046387410583718) (lf 1736739)) (node (lf 88859811084653856798556166) (lf 56630687948871) (lf 9445818464106941382832) (lf 15033262176)) (node (lf 16040468655) (lf 53331750395921) (lf 16846119099) (lf 16040468655))) (node (node (lf 11342651529) (lf 101716973658265) (lf 69825498701903) (lf 3277149)) (node (lf 4362346513) (lf 4228341815) (lf 15638241449) (lf 105565330604086)) (node (lf 468400752277372964) (lf 1712265) (lf 2007219) (lf 17047617662)) (node (lf 132503030849705) (lf 14698602707) (lf 2089087) (lf 132503030849705))) (node (node (lf 14161207443) (lf 1548349) (lf 53332622934096) (lf 123154966773776)) (node (lf 1351717) (lf 35738289143856) (lf 13429788191944845393964) (lf 126456722931776)) (node (lf 10994736881380318609442) (lf 7315529805) (lf 8389566517) (lf 10994736881380318609442)) (node (lf 92484965266054652776169490) (lf 15101255893) (lf 141304359002305) (lf 92484965266054652776169490)))) (node (node (node (lf 11074117765) (lf 9002839869819446395028) (lf 14832853147) (lf 3309861)) (node (lf 1237015) (lf 139101174472891) (lf 9003056068993060733092) (lf 92369446043676)) (node (lf 810742502202318980) (lf 1728707) (lf 140203907735759) (lf 1966292)) (node (lf 15906218125) (lf 7449731087) (lf 9445854497302812360888) (lf 15906218125))) (node (node (lf 11208417415) (lf 9076626847213796245654) (lf 121510330736797) (lf 3342661)) (node (lf 1286173) (lf 9298023808194401632412) (lf 66527500755045) (lf 117659019165736)) (node (lf 127005338443943) (lf 13893165191) (lf 958515) (lf 126459138850916)) (node (lf 16040583343) (lf 132505178595473) (lf 563017031416119388) (lf 16040583343))) (node (node (lf 113261375774854) (lf 9150449853405433495704) (lf 8523604055) (lf 3342701)) (node (lf 53330676293661) (lf 8523341879) (lf 909419) (lf 123157516910646)) (node (lf 97318121824421) (lf 12175328519692063703106) (lf 2023603) (lf 97318121824421)) (node (lf 106114751766697) (lf 14832804051) (lf 69826371108926) (lf 106114751766697))) (node (node (lf 29139004465171) (lf 68723570860085) (lf 53332488618016) (lf 12080840756)) (node (lf 55528894308389) (lf 35738154827808) (lf 139104396091597) (lf 139650862661696)) (node (lf 1532079) (lf 14832771277) (lf 16712114357) (lf 1532079)) (node (lf 12550856883) (lf 2040023) (lf 141304358772929) (lf 12550856883))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d7606982cd05f1 0x1d7e19b845107d9 0x8e611c855f0481 0x86610c85570445) (w 0x1772111c1f90479 0x1d8616f82418b46 0xb8e17182e90301 0xcca3b1c5430bb9)) (q (w 0x1742199c5890b16 0x8722e8c5d50aa2 0x1d9615485d584aa 0x127624e85530945) (w 0x5dc16e81290451 0x184430d862b0212 0xc305860f0c1a 0x157c2b484b28947))) (q (q (w 0x1d9e2a583ee8c37 0x29c3b4c1f10455 0x160c2d685ca8ed7 0x1dbe2d185c28edb) (w 0x1c7c39184f90e2d 0x1dce24284a88ee3 0x103c3bac4070e41 0x1de620286888eef)) (q (w 0x1b323bdc7770d32 0x17dc2e7477d880e 0x13e43b6477f8b5a 0x1bf437f86f90dea) (w 0x19ac32246f58dde 0x1e0e2d685ce8f03 0x1e1615585850efd 0x1e1e20684070e29)))) (q (q (q (w 0x12623c4c3f90d11 0x101c377478b89f2 0x1aec12886d68f1b 0x93412d86b88f1f) (w 0x92c341478f8f1e 0x1e3e3c786810cfa 0xfb43c8c5430bb1 0x1e562d685cc8f27)) (q (w 0x17723cbc4070db5 0x2543544799859e 0x157c10e46a18d42 0x1e760ef81808f37) (w 0x83a3cfc1e90625 0x14fc10447a183e2 0x25439042098422 0x13e42e842118da6))) (q (q (w 0x17442c187708da7 0x160c36647a38b9e 0x196432547a58b0a 0x1e9e0bb835f0c5e) (w 0x1ea627385210301 0x1eae04581fd0439 0xe6e1cd839f0f25 0x173a1cfc1e90615)) (q (w 0x185c318479384ee 0x165411e463182ee 0x1ebe2a484908f5b 0x1ec615b85850b9d) (w 0xbf23d9c5b10301 0x15cc3d047b58586 0x23c04886cc8f43 0x602350c6a10123))))) (q (q (q (q (w 0x1c2c00747b78322 0x110c27f85d08e17 0x1ee615b821c8887 0x6023ddc13b0471) (w 0x3b437747bd85d6 0x13b42e847bf8e2a 0x1f0e2d485dc8f83 0x8fa3e2c4f90a5d)) (q (w 0x8fa3e3c55d0ad6 0x18bc0bb47c98b2a 0x14040f085388c5f 0x1f363b183ee8f97) (w 0x1ee23e7c59b047d 0x5c23dcc1f90b0a 0xc4a3e8c4db03d2 0x170a3e9c0e50562))) (q (q (w 0x15b23eac42d0526 0xb3c11447d7883a 0x1f6e303871e8fb3 0x15b23eec329093d) (w 0x1e0433047df8b6e 0xbf23c0c51506be 0x179a3f0c0db05aa 0x199c30747e38b5a)) (q (w 0x142a3f2c0030c56 0x1f9e24c849f0336 0x1fa615182b50301 0x123a3f5c1f10415) (w 0x114c1f647ed8a82 0x141628284988fdf 0x6023f8c1f10451 0x1852152c2a50572)))) (q (q (q (w 0x7f403d46158c2e 0x185e0ff856c80f7 0x1fce16185a10bb9 0x6023fac0ff02ad) (w 0xb3c3f847f783fe 0xe8c28183708ff3 0xe8e18e85370a62 0x1fee29b81950a5d)) (q (w 0x6023fec52f0a1a 0xa1c17f47ff8b6a 0x200e1d9847e9003 0x183e308860f0005) (w 0x18460dc81b30615 0x14c429b83810a19 0xf5e1eb87de900b 0x8f2403c6310cc9))) (q (q (w 0x86a3fbc1490fee 0x1f940bb480983f2 0x202e27685be8fcb 0x8a2315c62b02ed) (w 0x1504246480d8a92 0x191e323835e901f 0x602408c29b0301 0x872159c2b30542)) (q (w 0x16c0d04813832e 0x16602c80ca902b 0x1772283c5070935 0x182c00148178a8a) (w 0x27c1f9460b8c1a 0x1ffe27587fe8c1b 0x17a240cc1ff04e9 0xb24403481b8b5a)))))) (q (q (q (q (q (w 0x17642ee81af0a2a 0x2076198849e900f 0x19240fc45308f1 0x15142e1482180b6) (w 0x15b2412c20d1047 0x1de2413c3d50402 0x194c1dc4779881e 0x35423c48298cb2)) (q (w 0x9cc138856c9057 0x9ce0e782fe84e3 0x2042416c54307d9 0x65c15f4811854e) (w 0xaf40bd82c0905f 0x117c16a85dc857b 0x20c62a4848e8583 0xe042984833841e))) (q (q (w 0x6ec02f43818a6e 0xc340ec8810906b 0x64410d41d98622 0x20de0ca85cd0aca) (w 0x15f62be857f0d99 0x15fe18981910431 0xa7614e82ad0301 0x5ec0fd81210435)) (q (w 0x20e61d585288d9b 0x20ee28885130f4d 0x1d8241ec4870965 0x76c188476188be) (w 0x143c19a84ba907f 0x874133882e9083 0x78c0c0482f843e 0xc3418982e105ca)))) (q (q (q (w 0x21160a4823a9087 0x8ea423c56f0edd 0x1242424c59505ce 0x15bc391484b8646) (w 0x213e27c85cc909b 0x86a3dbc1b50f6d 0x14da428c5530ad2 0xa429c4d3078e)) (q (w 0x6fc29a46158c2a 0x8fa42ac1db0622 0x99c17748578296 0x1ef617687bc85df) (w 0x8ea42cc50f0bd1 0x6e411f485b837a 0x12aa42ec1f90446 0x1664422485f890a))) (q (q (w 0x21862cc8222908b 0xbbe111885d05dd 0x12b2409c813043d 0x168c160485d890a) (w 0x7e4177821c90c7 0xb9c2ca822285df 0x219e3ff85e890cb 0x21a627d83270931)) (q (w 0x21ae157829f0301 0x1ffa436c5a30bb5 0x21be2f785eb0a42 0x21c615381e30625) (w 0x21ce2e585610941 0x17b62f685590bdd 0x7e00f81990241 0x16e201dc03b1069))))) (q (q (q (q (w 0x139c29545b989d6 0xd2618e83488a57 0xf72244c3210911 0xc6c19943dd863e) (w 0x14a627385288667 0x142a284c4e50a11 0x1394286450b89ca 0x1436122886489cb)) (q (w 0x1d92273c4e71071 0x137427b45ef811e 0x13d626e84f489ef 0x4e209ac0f30269) (w 0x3cc09b413981e6 0x3d607a81f681e7 0x41a09bc3170675 0x137c28b410781e2))) (q (q (w 0xc9618a832483ef 0x42219dc4df0a29 0x161c3ee410981e2 0x141e2c085068a2b) (w 0x21ca28bc5871039 0xad441b47658b02 0x1e8e2dd87a28fbb 0xe8a3fbc5990fed)) (q (w 0x11741cd417d82fa 0xe8e216882a8737 0x128a40ec4df1075 0x184c00140f181e2) (w 0x128e31381768007 0x5da309c62902ed 0x18d407a41778c5a 0x189e321835e81eb)))) (q (q (q (w 0xd7a314c64506bd 0x192c1af462d8c92 0xd7e326835e8c6b 0x189a251c6690945) (w 0x19ac30946278cd2 0x18a633586288c27 0x188a30ec6670c39 0x199c31e46238cce)) (q (w 0x190633386408c7b 0x18b20bbc66302ed 0x1964329462d8cc6 0xe32c80028c87) (w 0x189231ac6590c69 0xc7c00746258c76 0xc6e18d800e863f 0x3a18ec31d001d))) (q (q (w 0xd8c00743218642 0xdb61b6800e86c7 0x3a31dc703001d 0x1c4400746458e1a) (w 0x192e384800e8c93 0x3a326c705001d 0x1a1c00746538db2 0x198e383800e8cb3)) (q (w 0x3a333c6cb001d 0x341b8400f8d4e 0x1e0038370801b 0x1f72005c00b06e1) (w 0x1fdc11c43718b0a 0x19ae07f88328cd3 0x124a343c2cd0ed5 0x1ebc10546a781fe))))))) (q (q (q (q (q (q (w 0x8aa365c57901fe 0x12da36cc2cd014e 0xf0c29747038b32 0x6742e7470589f6) (w 0x1c2616f876a8e0f 0x16d440982bf0439 0x7c410642bf8aca 0x1c463de87ac8e1b)) (q (w 0xbfa3d6c2d505f1 0xa143d647af850a 0x1fde2b887168fbb 0xafa419c111043d) (w 0x50418f42bf8aa2 0x15c43a147c78f8e 0x50c25947438ade 0xba418848358a32))) (q (q (w 0x20e61728310906f 0x7ec41dc0210435 0x7c06546cd8d9a 0x1422439c21910cb) (w 0x173c10d83890336 0x21d62ac855f0b9a 0x17442e781950f65 0x1ece2d685ea832b)) (q (w 0x874010819b0241 0x17442e785650436 0x7ec366821c90ef 0x21e616183088d9b) (w 0x18ea3e1c44d0f85 0x113c23c487b810e 0x21f62268478889f 0x21f243fc5b10b9d)))) (q (q (q (w 0x4bc256487d8852 0x220e1c485ce9103 0x1eca096c12d0459 0x91411e48858bee) (w 0xb6e16d85dc910f 0x137427185c10e9d 0xa5e31b82969113 0x170a31bc4e30b7d)) (q (w 0x2236140888b8b4e 0x223e0d381a90bb5 0x22460d381a90bbd 0x97a449c5f70f29) (w 0x97e10c822103f2 0x1374313865b09ed 0x74c2518632912b 0xee4313864e912f))) (q (q (w 0x22660c484f68c9f 0x6419286150c7d 0x91410e463f862a 0x17cc3f1489b83f2) (w 0x227e270848e913b 0xb9c18582a710dd 0x12b2450c5fd048a 0x69c11448a38a92)) (q (w 0x18de26e8636914b 0x222a453c1870b8d 0x203c2df488b84f6 0x12b2407c4ef06e6) (w 0x69442f48a9805e 0x121424748ab8352 0x12a2457c571115b 0x226a458c397073a))))) (q (q (q (q (w 0x22a2459c5850556 0x146429b48a9805a 0x22de242848c916b 0x9142c282ab1011) (w 0xde41be84929173 0x8842b285ce8927 0x2264318865e9177 0x137c2ec465f89ba)) (q (w 0x16ac2ee489989c6 0x1be245fc2c9117b 0x1d5a37cc5f30bee 0x1be637c86ff0c06) (w 0x1d5437e85fd0eb5 0x161445d46f98df2 0x1d5628c85ec8dfb 0x132c3abc3410961))) (q (q (w 0xe4c2ec48bb8a32 0x227a460c45708fa 0x61c2e0489f89ba 0xb2417c48c389e2) (w 0x221e0fc8886918b 0xbe2463c0250635 0x230a464c27b058e 0x482461c4f10fda)) (q (w 0x5c0ac48cb8a02 0x229e0c488a6919b 0x17ac2f885190c11 0x233e1fc871a8c13) (w 0x97a468c2d105f9 0xb0c2ee425f90ca 0x1b9c0f6867090cb 0x235628f87e291a7)))) (q (q (q (w 0x161415a85010f29 0x1e0e2f9878291af 0x197631a865d09e9 0x231246cc6650675) (w 0x72c31748c584f6 0xb4c17e48db838e 0x237e22c847891bb 0x238628e81490965)) (q (w 0x21ba471c5f311ad 0x165417388a103c6 0xfe439048a18bfa 0x15842f8472f8e5e) (w 0xe0e1c180ca91cb 0x17cc46b87bd0bd5 0x22fc3d345eb8b5a 0x17f4171886e91cf))) (q (q (w 0x76c171886691d3 0x226a433c5fd03c6 0x226e2c582a90136 0x219c26585190701) (w 0x1732475c5fd0a32 0xe4c32748ed8b62 0x23c622c872491df 0x11e2479c00b118d)) (q (w 0xedc23f48f5884a 0x23de2168478876f 0x23e60f181db0301 0x87a46bc8d705c5) (w 0x27400748fb8aca 0x22c18e400f8136 0x3e045800e91fb 0x872244c4e90911)))))) (q (q (q (q (q (w 0x168c2ec44e99076 0x1ff628f87fc9077 0x87247fc5210bd1 0x86a480c09b0566) (w 0x157c2e684e91196 0x72446848cb8ab2 0x22ae45582fc91a3 0x12a2458c8b108f9)) (q (w 0x22c4481c393071e 0x241609d823a9163 0x22ea083c18d020d 0x133441a48bb8b26) (w 0x241e14385c0906b 0x15fa484c3a90691 0x15fe2ff82e3054e 0x172a485c5951035))) (q (q (w 0x23e441c490d89f2 0x210e421829f10d6 0x219a42bc59910ad 0x14e2433c5910a32) (w 0x14b4449490f89f6 0x206c290886b0616 0x244e2fb881a9223 0xc32421c6031085)) (q (w 0x21d248ac87105c6 0x162c10e48759196 0x13f408c849a9197 0x246622a847c922f) (w 0x121c24d491b81b6 0x216e0df885a923b 0x14d2488c8d71221 0xfc0a7491f8766)))) (q (q (q (w 0xac4220877e9243 0xe6e1cd83a09247 0x8e41d0c1b3029d 0xa2c45382fe924b) (w 0x1e7e129879e914f 0x86410e81fd118d 0x17b2494c3e7124f 0x1154415492b8a42)) (q (w 0x24be19e84b0925b 0x179a498c5910a4a 0x1fba499c5910a32 0x1d5a49ac319062e) (w 0x11942f647578b2e 0x39405d49378a3e 0x24e60cd811e8177 0x173a49dc2b10ba1))) (q (q (w 0x125c1f3493d8562 0x25060e782fc927f 0x126a4a1c5a30f31 0x114c4a1494589f2) (w 0x7c42bb820c9287 0x25260f8854c928f 0x14e2486c5811219 0x13e4476494b83d2)) (q (w 0x25360da853491db 0xbda427c581109d 0x160c491494f859e 0xe941d385ec9247) (w 0x165c1a084b892a3 0x254e143820a8b2f 0x1a124aac3bb0a6d 0x37c17c4685880e))))) (q (q (q (q (w 0x256622a847892af 0x1c024a8c9510a69 0x24e424c46858d0a 0x24e62aa8567093e) (w 0x16b427c85f30b95 0x11541f6495b8b02 0x8e24aec319062e 0x17d43b6495f85ce)) (q (w 0x162c10f44398872 0x34c3ee4961812a 0x258e04a88b28fbb 0x25960fc8589043d) (w 0x4e246ac46511a9 0x134c3e249678c46 0x1ff23e2c3c70c02 0x1ff62fd8361077a))) (q (q (w 0x18ea4b4c7670459 0x1c740058007001a 0x214049863a92d7 0x44c0fd821a92db) (w 0x1e760ea879c8437 0x12c24b7c5990475 0x166430b49718b22 0x14642c884b88c2f)) (q (w 0xb6416e87a692e7 0x25de012811e92eb 0x4d24bcc2b70d49 0x4d625484ad035a) (w 0x1c005800d0cb1 0x22c03d44a98d2a 0x1ef4485497b87aa 0x67413381809217)))) (q (q (q (w 0x1f524bec5cf0b96 0x14c05c47d58b46 0x158415885cc92ff 0x4b408449818aa6) (w 0x18ac001861d0152 0x6342e349838c5e 0xfc24c2c2910416 0x261e054822d0062)) (q (w 0x262622f82d50f99 0x20ce2c5809d1065 0xa344c5c0d305f1 0x263e13b87ac931b) (w 0x1ada4c8c0db0f0d 0x20f233dc67b080e 0x1e441f746b78292 0x20f624388ba8f23))) (q (q (w 0x264e21d85090b99 0x206a283c1190a0d 0x167a4cac5190b22 0x114c2ec45f98bf2) (w 0xa6c10d49978b46 0x20fa10dc2530b12 0x2454438881105c6 0x161c19483e6907f)) (q (w 0x245628f895490e3 0x1f024aac1ff0475 0x15c05c47c184ee 0x2666290886a8173) (w 0x1fba4cdc375085d 0x2676460838f0a86 0x14aa35bc5990d6d 0x267e2988539074e)))))))) (q (q (q (q (q (q (q (w 0x110a4d0c5010ba1 0x17cc4ca49a38562 0x25b604a896c932b 0x21724d1c6031345) (w 0x12fc42f485d897e 0x20d62c8883490bf 0x1a9a476c58111d9 0x16b415f46a78af2)) (q (w 0x22be25f88ae857f 0x1ff2468c0d711a1 0x15dc3ea47fd86d6 0x1bd637c86f48fab) (w 0x23aa2f5c5950bd5 0x162c48048eb8b22 0x21d62a788749203 0x20fa43bc58510ed))) (q (q (w 0x17f446b483f8bfa 0x24a62c5892891af 0x203a335c5790cd5 0x614461480f8aea) (w 0x18262c886089187 0x11c2488c5fd1221 0x12e2236c46d06d2 0x1c32238c4b50ab6)) (q (w 0xd9c47544b58ae6 0x1c361ba880e8973 0x2442407c5751185 0x131439f48c38b0a) (w 0x3fc3d0473f8986 0x244608588b891d7 0x121407f85790921 0x1bf42b1893e934b)))) (q (q (q (w 0xadc22085cf0ba2 0x34479493f8136 0xd3c29b852311e7 0x484284816902ca) (w 0x8740c08025070a 0x16c42d7819b07ce 0x174427585630aca 0x26c15b87b10dfa)) (q (w 0x26920b4c5830882 0x22a43f244eb897e 0x82c0d3826300d6 0x1fc41168157041e) (w 0x1bf633d812f03e2 0x1bf40ab81870415 0x83a37ec12f03e2 0x1a140f886fd0026))) (q (q (w 0x541bd83248dfb 0x191c31e83248f63 0x1f962fa87e2864b 0x8a24d2c12f0459) (w 0x12aa132c26304ca 0x20360d481a7101a 0x269e2d685950ad9 0x26a628082b50ba1)) (q (w 0xf9a47ec09d11f9 0x2e247ec8fd0696 0x7a43a640b984ae 0x1154399474d8f3a) (w 0x26ae23c879d88b2 0x29c22f82df0f99 0x35406c866e935b 0x16a422d85d88cdf))))) (q (q (q (q (w 0x154c2b383e6935f 0x11f41ba84789363 0x201e33d88069367 0x182a40ec67b1039) (w 0x19ec30a460b8cf6 0x183e33d860e8c2b 0x18ba001c67b0005 0x19ec318462f8cf6)) (q (w 0x18ae33d862a8c63 0x184a251c67b0945 0x19ec0bb46138cf6 0x239e33d88e682ef) (w 0x236a3d3c67b0f4d 0x19ec44b48db8cf6 0x18fe33d863e912f 0x25d232fc67b0cbd))) (q (q (w 0x19ec4c149758cf6 0x7141d985388cf7 0x19440e683b89307 0x195a0e6c6290f4e) (w 0x19464cd862d8c5a 0xb5432bc0db05f1 0x26d630d823e9337 0x26de39480ff0d7d)) (q (w 0x26e60cd81910a65 0x42608480030c3d 0x198a30fc4530bbd 0x1ce400680070016) (w 0x185630a835e8e73 0x12a24ddc0df11ed 0x23a4489841b075a 0x161444987850712)))) (q (q (q (w 0x238c34a88d70556 0x8841f28688937b 0x163434c88af01ee 0x265434889bd0abe) (w 0x13b43c2869511ae 0x1a3c15585851126 0xaac2d685f7109e 0x1e16073830e8d2b)) (q (w 0x1a0234ac6950d2d 0x26f616182e70ed6 0x17342e885af088d 0x26664cc8912937f) (w 0x27060b8801d02d9 0x82c10680170211 0x46e08d849c8213 0x17c24e1c2471011))) (q (q (w 0x91c41949c58f7a 0x271e3ce82409067 0x12ca4e4c4530481 0x190409b49cb898e) (w 0x101c38e41378c8e 0x8ec490823c8c83 0x24862c885e88e3b 0x18324e6c5a30b7d)) (q (w 0x12a2306c243066a 0xd9e1b3836b06de 0xdae24d89770931 0x244a1b7c0a307dd) (w 0x19041b349138b22 0x8a640b822886cf 0x212c1f34641824e 0x8be1f5822e9097)))))) (q (q (q (q (q (w 0x62e0c5818f091d 0xfae09788a30fb1 0x8a23ecc0af0471 0x4bc16783eb045e) (w 0xfae3188664845f 0x2072451c5a30b81 0x3dc10449cf884e 0x3fc2bc820a93a3)) (q (w 0x14d41aa853093a7 0x275e010811e93ab 0x12324ecc12710bd 0x82a083c491020e) (w 0x27c1f749db83e6 0x115c28885d893bb 0x277e251865a88af 0x278607d81cb02b9))) (q (q (w 0x2176098833910b9 0x17024f1c12f12d1 0x1e9a4f2c5a704fe 0xb2431749e7830e) (w 0xe4c3d349e985a6 0x29c3b386d893d7 0x10ac1db49ed88aa 0x6ac0d784aa876f)) (q (w 0x23441da87a693df 0x121437e815891a3 0x3844a046fd81fe 0x27ce14489e893e3) (w 0x20ea4fac4170a99 0x11741f689f78732 0x27ee27885c093f3 0x5624bcc2ab12f1)))) (q (q (q (w 0x169c2e040318062 0x16642ca874a8b4f 0x5dc31c49fd847e 0xa660c381778532) (w 0x21ca07ac00301e9 0x18e612a808f0552 0x27fe27c84d30a71 0x1ee604782490f71)) (q (w 0x169a3e4c2490f91 0x9344af45a784f6 0xaac302831292bf 0x259e4b3862a9403) (w 0x19fc34d86950d39 0x18e607286388d2b 0x280e12682e70479 0x602502c14b096d))) (q (q (w 0xd9c11e82e105ca 0x233600988cc940f 0x4e009801702b9 0x25ca3e4c1f90f91) (w 0x3b45004a098996 0x16ac16d4a0b84aa 0x7c407c80f085b7 0x22cc34040f181fe)) (q (w 0x98c2ee4a0d8cfe 0x121c4b84a0f8b56 0x280a508c4c70a32 0xac436b4a038b2a) (w 0xd9c4854a138d46 0x1ef61b387bc9217 0x285627c84d30939 0x16fa4edc27f13b5))))) (q (q (q (q (w 0x28243484a178a8a 0x286e12a82189433 0x28762fa85f30e75 0x1b4c13b89d10ec9) (w 0xac01849d189f2 0xb401381588057 0x2212013c02b07e2 0x2482015c59505ce)) (q (w 0x4ac25740318a32 0x121c28c89ca8257 0x158424c43f18b22 0x164429387e4895f) (w 0x272e2638498910b 0x954076857f0619 0x121c4e5457f86ce 0xb8e1b382e29397))) (q (q (w 0x19a20c0c3670301 0xd9c402466986ce 0xa961b382a4900b 0x1f9a159c3670565) (w 0xd9c40847e786ce 0xa761b3829c9023 0x21aa3dbc3670f6d 0xd9c3f4486b86ce)) (q (w 0x7661b381d88fd3 0x1a388c3670e21 0xd9c0ca400786ce 0x2e1b3800a832b) (w 0x17aa006c3670019 0xd9c47445eb86ce 0x24061b3890091d3 0x23e2461c3671185)))) (q (q (q (w 0xd9c41f48f986ce 0x235e1b388d6907f 0x210a433c36710cd 0xd9c4be484386ce) (w 0x23ce1b388f292fb 0x26624e2c3671389 0x954340436786ce 0x1c3334999848a)) (q (w 0x287e2c485ee8ccf 0x194a14bc4a3052d 0x1912329c007001a 0x17f439d4a21801a) (w 0x2c3334a238bfe 0x13f424d4667801a 0x1272512c4d5021e 0x43e26a810f09fa))) (q (q (w 0x21be2ca87bd10dd 0xaac2fb88d7073d 0x86c2d8899291af 0x7541b8874d032a) (w 0x16141558a010f3e 0xc34170874c832b 0x1d3441c421b8626 0x86e10d829f10d6)) (q (w 0x17c23cdc54f0f35 0x17c62b281fb0f52 0x82a09ac8a90269 0x2c51048398a8a) (w 0x20e42e148a9800e 0x25f421d84a89327 0x1f943d985270a4a 0x10ee2fa85ad0b22))))))) (q (q (q (q (q (q (w 0x24123f2c4850921 0x7840c049058f7a 0x44c4e14a0183ae 0x1a543414a218b12) (w 0x206c1d6846a8d2b 0x1fec3de4a278f66 0x21c04b86589453 0x7143da40878cf2)) (q (w 0xa0c081820a8f6b 0x1cec50e890c9457 0x2c3294a1d8b5a 0x28b617081808ca7) (w 0x1a6a079c1ab01e5 0x652517c683141a 0xb9451641958c0a 0x28b60c6820a8c0b))) (q (q (w 0x12ba240c3bd0901 0x243426a84f90b02 0x2704092816c895f 0x28c647c830e9383) (w 0xa5a46fc0d511bd 0x20ba14bc1af031e 0x12ca519c21d0fd2 0x4f40b84a358a3a)) (q (w 0x148c29a4a3783ae 0x39e07383089473 0x28ee04782b30431 0x8640fd810b0301) (w 0xc9c24e4a3d843a 0x11244994a3f89f6 0xab429088049483 0x143c23842ad853a)))) (q (q (q (w 0x153c2ad849e9487 0x291e07083b8948b 0x21e20a8c1b302a1 0x277c27a487984ee) (w 0x29261e0853893bf 0x292e022833506b1 0xc4a2bdc57b0b3d 0x18522cfc0e5053a)) (q (w 0x290a19cc339066e 0x18141854615866a 0x290e12581e90a02 0x25f2526c2a50b9d) (w 0x1ecc21d88850862 0x3f407844318b5a 0x174427686a681e3 0x221607f848e8877))) (q (q (w 0xeb43d94a4f890a 0x1c721d6c5ad0bd2 0x19aa308c23b0c22 0x11c2335c2090f82) (w 0x140417147c18a36 0x294e4ca879514a3 0x14c252ac51b0a6d 0x219c28c899514a2)) (q (w 0xcac08e849e94af 0x16bc28d88f294b3 0xabc0f1884f0a62 0x126c24c832712ee) (w 0x1a5c2c0848709f2 0x12f433e84c50d1e 0x23cc1dd853892ef 0x12642d788f9064e))))) (q (q (q (q (w 0x16044a248f38936 0x296e0ff896e928b 0x23ca3a6c74d02e1 0x160442788ed0ac2) (w 0x149c48948f389f2 0x2976262868e9227 0x21ac15782e31225 0x23ce26988f29227)) (q (w 0x27fa488c9110c09 0x23cc39a49ff878e 0x4ec4e047358e76 0x23b447c473b8496) (w 0x1f0619e87c09383 0x2952282c3270a09 0x14040c04a558776 0x16c447085d114bf))) (q (q (w 0x26d2530c5cf0ac2 0x146c49749b58b32 0x298e0d98530925f 0xa9415c85211215) (w 0x22b626088ac8573 0x1852531c1bd14c5 0x23840c04615824e 0x2472532c5610b62)) (q (w 0x15841b5491d898e 0x3c41054a678b96 0x25f6212897c94d3 0x1e4a535c2670575) (w 0x149c35b47938b42 0x29b607c820a8a4f 0xf7202cc08d00b1 0x185c13a80790846)))) (q (q (q (w 0x7e4419407983fe 0x9d62698a3e811b 0x23521eec4cb0f81 0x162449f44238bea) (w 0x20ce2b789cc8f83 0x296246ac25311ad 0x18044ff48d78b12 0x23862cc88e0927f)) (q (w 0x197a497c4cb125d 0x16544e2465f8312 0x15e62bc8a2a938b 0x241a0cac2530329) (w 0x92c10d49078aee 0x27362fe8a568437 0x261215cc5f30571 0x162c47e49858aee))) (q (q (w 0x4de18b813691fb 0x17c22bfc5ff0afd 0xc5c19c45f18abe 0x17fe3018a428673) (w 0x20324ffc56f0b85 0x1304527480d8266 0x10c62c884309457 0x201a156c5fd0559)) (q (w 0x28dc28448079132 0x6041c2835306a2 0x140cd812103f6 0x15ac1f384971252) (w 0x110410e85650ba6 0xadc04d82190b0a 0x5a63e081688337 0xab21a9c5f50861)))))) (q (q (q (q (q (w 0x16c452f42ad8562 0xa94218c5cf0ba2 0x125e2b085d2854b 0x1e52284c4d30f15) (w 0x93442145f59106 0x1f063f48a3c8f17 0x1cfc36084bf0d85 0x19f426186908d83)) (q (w 0x1cfe52e867c8d87 0x220e47187bd1329 0x24a636284c30e95 0x1fbc11486150bbd) (w 0x15a411e4a3788a6 0x65c1b54a3d8ab6 0x177a51fc487123a 0x15a428782430586))) (q (q (w 0xcd404f84b708e2 0x114c2cc87ef07de 0x1f062c287c09487 0x293e34784bf0d21) (w 0x16143f4887f0301 0x34003832090ff 0x154c2e74a578016 0x11044b54a598ac2)) (q (w 0x3fc3354a5d886e 0xa601481388cd7 0x1a7209cc2e70759 0xae22484530056) (w 0x1dfa49dc4411275 0x132c5304a5f9226 0x1c1c3b64a618b32 0xc3a383c5830b5a)))) (q (q (q (w 0xa9615882a503b6 0x11f213cc27911b5 0x23d43834a6f933a 0x265449987bd0892) (w 0x35433c4a718b5a 0x10cc21e84a894e7 0x237209cc13914eb 0x132428a48dd838e)) (q (w 0x100c3444a77890e 0x60253dc68d14f3 0x17fc29c41b5836a 0x186c30645ff83d2) (w 0x1764161850f08e2 0x114c52185430ec6 0x16a420c460d8b32 0x18ba20cc45b079e))) (q (q (w 0x124213ec27d051e 0x7cc1064015802a 0x12ec2b4896e851f 0x1d8c19a850f0586) (w 0x16641f783f30f22 0x12ee30a87908923 0x29d230aca770d1d 0xeb64de8a5f075a)) (q (w 0x28de2298763146d 0x290e2c184411499 0xc6a526c34b1361 0xcc4196800b001a) (w 0x13340a1860c865b 0x3fc07c867a8663 0x110a33dc68503e2 0xd9423544438572))))) (q (q (q (q (w 0xf3c1f74a7586c2 0x182c30c808294fb 0x3fc30a460b8d0a 0xf441b7461581ee) (w 0x10f452a84a886df 0x55c53081c50866 0x160c301897710d6 0x19fc33e86150996)) (q (w 0x177c3e188ee8c2b 0xb5448d89b313e2 0x52430a868301b6 0x19f4265860d024e) (w 0x1a2434986850662 0x1a0230ac4530d32 0x29ec34b86150e12 0x1fc230ac67f0d3a))) (q (q (w 0x185216ec2dd0252 0x13fc34b46158ef2 0xd4c23284610952 0x185434485830872) (w 0x17dc09c8a5e86a7 0x29c209cc5910b06 0x1a0c34b85f301b6 0x1a3430a86890272)) (q (w 0x17dc1d6413986a6 0xd4e2c886890b06 0x7c41a986d90d05 0x185433f81390d02) (w 0x177c42083ec8273 0x2a409643538ec6 0x4b63ee869e8153 0x274a1d6c2770d95)))) (q (q (q (w 0x18c446c44399062 0x1fc04080028bef 0x160448e427d84fa 0x8240fa863e8e13) (w 0x1f764898a5283eb 0xc2a418c1f11349 0x1a02420c89314a2 0xb8c1b388d98b2a)) (q (w 0x236451348ef855e 0x224c219850105c6 0x160c1f488ef0efe 0x254423548d988e6) (w 0x17262f684330b92 0x17b612d80570fa1 0x244e0f4825b0615 0x247627c84c7147d))) (q (q (w 0x23624a8c0a713c5 0xd3c1f3807d096a 0xd9c2e485370aba 0xfa443582e30a42) (w 0xabc13b84730b06 0x1a5c0f484db069f 0x245425448d9880e 0x1a5c0f484db122b)) (q (w 0x23643bf843d0866 0x12d246cc4070b06 0xd441f388ef00fa 0xd9c1a785c90aba) (w 0x21ac17188f90a42 0xfa413b82af053e 0x3ba1a7c4730b06 0x974420830d03da))))))))) (q (q (q (q (q (q (q (q (w 0x14041718a270b2a 0xd3c3bf88930866 0xfa449182050b06 0x101c46c869708e6) (w 0xd3e2038696861b 0xd461e685471095 0x19fa2e4c78d0d05 0x212e15588418efa)) (q (w 0x1a543be82550f35 0xfa42dd82e3144e 0xf9423988930a02 0x160c425877f0866) (w 0x7a4129830a8efb 0x224e203869c8eff 0xd9a46cc4d30a5d 0x15b21b3c2af05c6))) (q (q (w 0x9a42b648ef87a6 0x256c38384890576 0x2654513843307a6 0x14d2134c5ad0b06) (w 0x9a215dc5010326 0x10cc29085cf1486 0x16b42c18a271036 0xaee1d282ba84d3)) (q (w 0x225a1d2c54b0fdd 0x110449e41a5834a 0x16bc19648978b06 0x9f2257c90d095e) (w 0x7c416e87a10152 0x148c1dd85349247 0x13e42698a66927b 0x24f439c4977855e)))) (q (q (q (w 0x23e44bb8433087a 0x13e42c1829f10d6 0x274249ec48b0e6a 0x25de2c183e700fa) (w 0x128625089d707cd 0xa7c43588f91471 0x16543de8268853f 0x242c15d87e2934b)) (q (w 0x24ca15dc51f0b2a 0x1e1c346490b88c2 0x175604a85d493a3 0x1cd624582ab0e69) (w 0x1ce2218c86b0861 0x14d24f1c433087a 0x26a443f452b8a56 0x1bf609786fc90ff))) (q (q (w 0x1e5413b81f513a5 0x13ac457837b09da 0x4a275c0ff10ba 0xdbc009c60b0532) (w 0x114c16e8923141e 0xa660f880a90d0a 0x1a8c18787f3112d 0x234c33880eb1426)) (q (w 0x1fce53984788ce3 0x236c17e89f305fd 0x267431ac87d0c6a 0xc343be487d88fa) (w 0x225e35d859d0d8a 0x10ea469c4070cf9 0x26cc23c863f084a 0x101c09c86908877))))) (q (q (q (q (w 0x131407f889f0dfa 0x13b421c489f8ae2 0x160c2e7876d04ee 0x1b5a21cc5ad01fe) (w 0x1f744ca85191452 0xc3437b476d8996 0x109423b83b30eda 0x16742c184eb0872)) (q (w 0xeb221cc571098a 0x9c035843b0c7e 0x19ac03e835107de 0x160c4d98479084a) (w 0xd4607f8571098a 0xd44067878b0d39 0x115421c86ff0dda 0x1df436443ad913e))) (q (q (w 0x234c1d684399126 0x8143be85c8875b 0xeb61d6843b9126 0x7c4475829913a5) (w 0x114c26288990b76 0xa9433c429981fe 0x101c34082e501aa 0xa9606785830862)) (q (w 0x33c3c580d50ce1 0x19bc03087f309d7 0xd4415284250882 0x101c341406188a6) (w 0x18614c8061054b 0x19fc155899910ed 0x114c23c8425080e 0x13ae06c84ea8533)))) (q (q (q (w 0x28bc33f809b0cf1 0xa642dd80d509d6 0x26b4469806108a6 0x1a3a030c3ad054a) (w 0x29c3e64299880e 0xa621d6c45305be 0x1a32030c9d100c2 0x25f423c44eb880e)) (q (w 0x9a406d845505da 0x16b4178858307d2 0x18fe36286b90b2a 0x11541a8c0db06a1) (w 0x18410286870c7e 0x1bb620386788ce3 0x122437bc8ef144d 0x16540fc88830f7a))) (q (q (w 0x1ae431f85ad11c6 0x18fe2c183e90d8a 0x22c235cc9a50d8d 0x1b94371864f090a) (w 0x16540fc86f68d8b 0x1b12363c5ad0b06 0x122436386a30852 0x26cc16181cf132a)) (q (w 0x246c17c82ff08f2 0xfa44ae80db08aa 0x9dc35c8169098a 0x160c1f487070b9e) (w 0x25620e7c5ad05e2 0x1ae621285cf81b6 0x27b431f8893039e 0x217a0e7c0610ce2)))))) (q (q (q (q (q (w 0x5562b888ad02aa 0x266c16084410f25 0x114c1a88583025a 0x19442d482c0825b) (w 0x11e44d9899d0c6a 0x226449a85bb08fa 0xd464698453117e 0x1bb40b484070cfd)) (q (w 0x73c096835101be 0x1864e8829900c2 0x1282096c4cb14a9 0x158c15782ab0652) (w 0x5a648686d30ac2 0x20aa0e7c4f90b06 0x225c22981cf084a 0x13e435d893b0d3e))) (q (q (w 0x5a437a435180c2 0x13e424585830b76 0x5a4212895882d3 0x17242ce830c8943) (w 0x18d606a86b4861b 0x12840b48441061a 0x29a20b4c43b0872 0x7c4054836f05b2)) (q (w 0x158c19489768873 0xefc196443b921a 0x2540ee83e70a6a 0x37606e86830ce6) (w 0x37423e83b311b1 0x73c364887f12f2 0x16bc2ec850f0876 0x243436985630b42)))) (q (q (q (w 0x5a422984f90b06 0x2a445e80f081bb 0x7c41b784390416 0x93432c41cf9132) (w 0x194c0058007001a 0x10cc435829f10aa 0x9dc0e780cf087a 0x14d20e7c93508a6)) (q (w 0x16842ec850f1382 0x13e40e7832d909e 0x35435241cf88a6 0x11042b981cf01ab) (w 0xaac14f8666839f 0x10f421984f9065a 0x11dc1d981cf01aa 0x374212844108f2))) (q (q (w 0xdaa06ac16908a6 0x1b4c2b082af0556 0xd4206ec4f9121a 0x19a06ac06101aa) (w 0x85c1f34067838a 0x5a619485830eca 0x158c4ad84f90daa 0x10ec16086d3121a)) (q (w 0x35435c890d0b42 0x1cd449e40d580c2 0x1d720e7c0d500c2 0x1ab415d86df04ee) (w 0x28743ca844113c6 0x1bcc03084f90b06 0x60214fc0d5039e 0x10ec03041dd83ba))))) (q (q (q (q (w 0xaec0b486ce8577 0x18427c890d0ac6 0x34c4c7416981aa 0x5a422086ad0de6) (w 0x35414f873d039e 0x213c2d082c081a7 0x1bcc14f873d01a6 0x18603080d5039e)) (q (w 0x34e0ae802902ad 0x274c40b80cd0ecd 0x186030834e81ab 0x5a618b831907d9) (w 0x1b4434b89630dcd 0xa7e0a5896e839f 0x11cc03086030f19 0xc5e316842e8577))) (q (q (w 0x18430182bb0d05 0x7d436542bb88e6 0x1dca0fac0ff13a6 0xaec1a74319866e) (w 0xcb645f887c8577 0xd4606f89b31132 0x11e423b80e10c9d 0xc5e15d85bb062e)) (q (w 0x19940ab86250051 0x201c19d80fb13c2 0x40407a40298f32 0x129c2a6815700da) (w 0xbcc06a8029090a 0xfbc1f6802f05ea 0x1d42014c2d30f32 0x1214403406d9132)))) (q (q (q (w 0xde424680fb0a82 0x1a7206ac37d0926 0x17cc3ce816906a2 0x234c239806107d2) (w 0x101c34b82bb080e 0x11e4523847681eb 0x5a407a831681f7 0x11cc03085f300da)) (q (w 0x17cc160869c80db 0x105c203847300c2 0xb0603682bb08f2 0x16a43e18029135d) (w 0xf3c160869d117e 0x13142b882bb00da 0x1842f9840711a6 0x1a72014c16908e6))) (q (q (w 0x17cc203847d133a 0x1b6014847300c2 0x160c04d82b704bd 0x144418c41698882) (w 0x19e40b486150d22 0xa403680cf0d3a 0x131415d82f10b3a 0x17cc07a840711a6)) (q (w 0x1a9a014c47300c2 0x11dc33f837706e6 0x1a7433c80d502d2 0xa41ad89b3019e) (w 0x15c415d82f10b3a 0x3d420388d3098a 0xa623980610be6 0x17cc01484530d39))))))) (q (q (q (q (q (q (w 0xd3c203847300c2 0x37c229832c8053 0x1b62298a6e80c3 0x26ca014c0290531) (w 0xcea06ac45301be 0x4da07ac5d9035e 0xbe1f683ef005e 0x4de225842908f1)) (q (w 0x9dc10b82090cfd 0x15844d885d300fa 0x134c50a849901ee 0x10942c184f90652) (w 0x101c014869708f2 0xa615d80db08aa 0xc7a030c0d500c1 0x22440e640d58016))) (q (q (w 0xb6c16a87e10f86 0x180c4a541699132 0x12bc212847e84bf 0x97c29883b3074e) (w 0x13e426a860303d2 0x11fc4c182fe84bf 0xa66427842504ee 0xc3215bc2c50c25)) (q (w 0x1a542eb85bb0df2 0x27b42eb84070b76 0xaec1d6869c8577 0x1f2c39d42bb880e) (w 0x180c0f484db0862 0x109434b858304be 0x81423e84790766 0x1a0401486830056)))) (q (q (q (w 0x73a015c4070576 0x50411c80350fa2 0x2444046808b0cb2 0x1e3c341867f141a) (w 0xaec340802902a6 0x210c34b41cf880e 0x1a0c0e7802b019e 0x1a0401481530f1e)) (q (w 0x9a2015c2bb080e 0x1e0c38382b914d6 0x73e2ca85830be6 0x97e26b832906b1) (w 0x11cc1f481cf0d2d 0x81417882bb0d02 0xac23c8425080e 0x11f43428168839f))) (q (q (w 0x73c34e8a6f1366 0x1f1a0b4c02b080e 0x209c4d383cd13ba 0x16b401485830912) (w 0xaec20386810b2a 0xad448287e8839f 0x9a62ca81f9048e 0x42c0a187bd12dd)) (q (w 0x9a451089c3039e 0xa404682470b06 0xaec203868103f2 0x1f040458658839f) (w 0x91c11c87bb0282 0x27c4c4408d811a 0xa2417d408d811a 0x11f44d981cd103a))))) (q (q (q (q (w 0x1d8c2ef875f0a26 0x22fc04682c30f86 0x19e401586930d0a 0x1a0401482470336) (w 0x19fc0e7869d0576 0x1a42046c40702d2 0xa434b808d0662 0x73c34e82bb0d02)) (q (w 0x115420381690cfe 0x352014c02b01b6 0x180c3bf402b800e 0x1452046c2ab1222) (w 0x298c3e840d589ae 0x13e414c895a82d3 0x1e5c340419b8b5a 0x28f40b08242839f))) (q (q (w 0x296a134c5690ab6 0x1a32144c74d05c2 0xa620184070052 0xa6636f89ad0e79) (w 0x196215ac2851315 0xf0400342bb813a 0xb8440c42c18776 0xbce035860a85a7)) (q (w 0xbd62d582d90bb9 0x2384258817d0301 0x24842b085b30b6a 0xb9c2fe851910ce) (w 0xbee467872c82fb 0xfb2186c4ed120d 0xc5e48183910a8e 0x12cc25880430299)))) (q (q (q (w 0x1bbc01486f0829b 0xcb602182428633 0x1c82198c0290d11 0x14fc50b433b8816) (w 0x171429d85c6869f 0x14941a2897086a3 0x284402183f0868b 0xdce1488a6c86b7)) (q (w 0xd7a1bcc4ed06a1 0x72432743a7884e 0xeb6143899a8393 0x19d21dfc1ff11f1) (w 0x1bc05a440b81c6 0x1514186849c882f 0xa1c104820d01ee 0xc360d387a6841b))) (q (q (w 0x254a214c0290e29 0x13442bd442f8ade 0x10e6202863a8867 0x18ea21dc4f90e11) (w 0x17cc427443d880e 0x13b441944418b5a 0x12c40de8528891b 0xfc42444a1896e)) (q (w 0x12be0fc82450a1a 0x134605580ad0c99 0x22aa26bc0951195 0x274a289c48513de) (w 0x38413945259046 0x121426088b084e7 0x14fe21686b48a77 0x163c12786070865)))))) (q (q (q (q (q (w 0x281c0ff8180849f 0x63c0c482fe8867 0x2f620f80bc831f 0xee22a6c1f1085d) (w 0xee623f84790722 0xc722bdc8930e49 0x2502038c02100e2 0x17ec45a458f81ae)) (q (w 0x16ae2818a488b53 0xc2a0e0c1c100bd 0x20dc2cf43bf877e 0xf04487459f81ca) (w 0x76c43589c08b6b 0x181e27d89ca8b8b 0x3520e0c3af0381 0x9dc4ff40d5822a))) (q (q (w 0x182e2ca88e8875f 0x272a30ac5fd1265 0x21ac479462589fa 0xb542ef462d8c06) (w 0x180c2e2463f88b2 0x15ac11a83f48b8b 0x15ae2c9889c846b 0x15aa329c1ed0f09)) (q (w 0x17722b5c51f08d2 0xa5c41d40f581ea 0x90442382630b7e 0xcfc12f42638b46) (w 0x15bc45142978092 0x19c62fe87548ccf 0x14a2339c7a91389 0xe3c18b4529837e)))) (q (q (q (w 0x19fe055863a862f 0x64c0da4695815a 0x6bc1f5419384ce 0x26bc12080f5141e) (w 0x4d207ac5a308b6 0x4d61f983ed0a8e 0x6d616882c70945 0xfae2cc83431409)) (q (w 0x142c20e892f1151 0x126408c83e70712 0x29dc1ea808b104e 0x19142c485990652) (w 0xe2624383eb11ae 0x1c8a1f3c3db0fad 0x1f7a1c4c4c90712 0x14a4259441d87b6))) (q (q (w 0x1e410e82310f7a 0x1ea22dc1f90b32 0x1ee0fc821d0466 0x52435b81bf0485) (w 0x21a422d41bf8b32 0x90c1d58267001a 0x7e424385990e06 0xf542b1817b0b12)) (q (w 0xf6c03b807307b2 0x99c118821c88b7 0x24bc006423183f2 0x127c24d83850a16) (w 0x2184151821304cf 0x1624243859900f2 0xf641ea856302f6 0x12ca03cc3db00ee))))) (q (q (q (q (w 0x1cc03c823108b6 0x1e62c484870b32 0xeac27388690019 0x1ffc2db87030966) (w 0x121c0fc80790ada 0x5ec0bf85890b32 0x218410a82668427 0x9bc109807b00de)) (q (w 0x9c42d8826d0b6e 0x16640bd80790ada 0x1e62c481f9090e 0x1ee1b489310b71) (w 0x84e377828d0d51 0x342d9834b0941 0x884039856d00f6 0x126c1c2819d09fa))) (q (q (w 0x60408c8507093e 0x7e424385990292 0x14a203dc0790b12 0x8542f1849b09fa) (w 0x90c11f856d0302 0x7e40378073037e 0x1c0c1d580790b12 0x1664243807b0966)) (q (w 0x126c0ce822080df 0x32039c5890232 0x1f9a10ac5050b5e 0x8542dc83650696) (w 0x28d40df80770ada 0x1bc03981810a4e 0x1ec38184b30756 0x7e4243859900f2)))) (q (q (q (w 0xfac18d406f8b12 0x464039849f0046 0x1bc2c481f9090e 0x18ec24383ea80ef) (w 0x1e624388d700de 0xc6a03dc589122d 0x47410ac49f0a2e 0x12cc258814b063a)) (q (w 0x1e40378589090e 0x47432542318b32 0x127a10ac589042a 0x15b408c807307c6) (w 0x90c27385e30f7a 0x52c3818041037e 0x16240fc8487042a 0x8c42cc807900de))) (q (q (w 0x100c4cb866280e7 0x193424c84f90712 0xfac46b83290af6 0x8c428780730a32) (w 0x1bc2c4848700f2 0x281203cc3f900e7 0x142a0a5c599068e 0x126c00382a30a36)) (q (w 0x8c463832f0442 0x8e2c484870636 0x8c24f811d0c75 0x52403b818107ae) (w 0x7e42cc84b70962 0x52c03c806f0b12 0x1cc1a0848700e6 0x2b442b40238992)))))))) (q (q (q (q (q (q (q (w 0x204c38882ee80df 0x35c33b407383f2 0xe74209878080ef 0xbdc2ee85db0352) (w 0x241c1be85bb1112 0x15bc143876f0b46 0x4760ff87b680f3 0x18920a5c08b0575)) (q (w 0x1e9a0d4c5870652 0xbe42e381a706ee 0x6fe453888b05fe 0x3ce11580f30459) (w 0x85612081af1075 0x1eaa116c0af09a1 0x2540a542318b16 0x16607180588297))) (q (q (w 0x1752133c5810a09 0x15dc4f2426f8b16 0xaee26985b484e3 0x2472177c60311e5) (w 0x180c218431b8b02 0x5f62ca817c865f 0x17da1a3c57706e5 0x1564532434b89be)) (q (w 0xda60bc873a86cb 0x264a06ec60301b9 0x180c2ff43738aee 0xdd61ba8650870b) (w 0x14920bac1750391 0x130437e41c98aea 0x5d60ba81cc8713 0x16a20dfc637037d)))) (q (q (q (w 0xc9c30341cd878e 0x17ec2d9890a873b 0x9dc276866687af 0xf6e3de895487b3) (w 0x12ca1f1c9150d39 0x16442b087ff0366 0x199c0c687ea8863 0x170a0c6c56f0522)) (q (w 0x8ea209c5a50826 0x55a22dc2450c0a 0xe4c1a544a1914a 0x20ec23b881d035e) (w 0xcac24f44c18482 0x24c50d449f8992 0x139e014871889a3 0x20ea1cbc39713ed))) (q (q (w 0x602282c3930722 0x7fc51e87bb144a 0x17f445a423d847a 0x142e20387228a0f) (w 0x1c8c28bc4070d35 0x21c447e89d68a37 0x14a62a888fa8a4b 0x26aa2dac1f90f9d)) (q (w 0xa222dbc843019e 0xa2c17f42898286 0xe2c27241cb8396 0x62c333419f833e) (w 0x304131418b89e2 0x109c20c8479108e 0x114c10a40c188a6 0x1a401981c0842b))))) (q (q (q (q (w 0x19602d853500ca 0x7721c5c85b0e39 0xb0c12041dd83ca 0x5f6265817c83cb) (w 0x10660c087ff0c2d 0x16fa0dfc1bf08fd 0x16e6215847706ee 0x97e1e4805504bd)) (q (w 0x128a2e3c6031461 0x1b3447c45d58596 0x282c0ca85c58b8a 0x3b412a85850556) (w 0xaac2c285c481db 0x1b4c43b419583d2 0x178e20387128b8b 0x26cc23e818713d5))) (q (q (w 0x18fc44887c305b6 0xb5406d82fd0f5a 0x4a609484a0830f 0x12864208255107d) (w 0x532240c4650901 0x164428c8487098e 0x17de4088840829b 0x1ea00cc0190649)) (q (w 0x1c8a03dc487098e 0x1c5a192c6a9085a 0x9b40c045ff8052 0xaa43cd888684db) (w 0xafc4204607848a 0x7e41248960857f 0x114c4fc802e8c2f 0xaac0ca8312805f)))) (q (q (q (w 0x18964d686da8627 0x14e44cf835702d1 0xc9440f416983d2 0x16e44ba43578552) (w 0x168c0c685730482 0x18de014871e831b 0x1a5c31dc4070e3d 0xccc1c383828c7f)) (q (w 0x9610c8025124e 0x16aa199c3bf0c21 0x1034344438383c6 0x24921dfc403070f) (w 0x8e2180c301060a 0x14aa182c037006a 0x181417288f90a06 0xd8a1b0c36105c2))) (q (q (w 0x92c3e843638162 0xebe2d183ae8a07 0x1712295c4550745 0x180c122808d0556) (w 0xe7e125839e8c23 0x210433c889b0d11 0x3042dc84c08c8b 0x15bc42382950502)) (q (w 0x1a2a060c42d0b46 0xbc406082818f12 0x116432286930d0a 0xaa405c88728183) (w 0x1a8435480e5143e 0x2e64208425085a 0x25fc33788650c0d 0x175c3ce85a3048a)))))) (q (q (q (q (q (w 0x21e44234295819e 0x19bc0f684c18482 0x11e40678295011e 0x9143ce84070172) (w 0x30420085d703f2 0xc2205cc63f1082 0x4ec11b8811016e 0xa5612281e90bda)) (q (w 0x11e4303c42d0d51 0x175c3ce81f904de 0x178c20383568c8b 0x100406780e50c8a) (w 0x101c30389fe86af 0x19362d182770552 0x191418481ed0cdd 0x1a5426881170c0a))) (q (q (w 0x45e0fc826f048a 0xcd41f982fb04c5 0xf0402784cb06b2 0x111422d8121029e) (w 0x2f420f817b02fe 0x286c212801f0192 0x23c31c80250a9e 0x45c05f8a1f0bde)) (q (w 0xa541ab864d04de 0x27c05680ab0f3a 0x15bc06084010172 0xefc31f82f10a36) (w 0x175c42081f9048a 0x961fc8714803f 0x2742027c42510e1 0xe8200fc3bf003e)))) (q (q (q (w 0x23e185877f10ce 0x29d402580b10cc5 0x134c0cf84e500c6 0x2e61e485370a6a) (w 0x6ec05c80b701dd 0xa9c40883030a42 0x12bc424808f0552 0x288c41f88a10a1a)) (q (w 0x7e4122873d05ce 0x29d402583628173 0x134c0cf84e500c6 0x3bc1e485370a6a) (w 0x20fc450850d016e 0xa9c15482450bfa 0x6ec0a3829b11f2 0x184a025c811037a))) (q (q (w 0x7dc330862909e6 0x169425584ad0732 0xd442e1888d0a82 0x1ad43a5856f085a) (w 0x1d4438789290eb6 0x68c422813b0096 0x91409388110c0a 0xaa413b80b903f2)) (q (w 0x24b4399404b854e 0x1ad422d842d0b36 0xa9c02588490eb6 0x2e40fc82450552) (w 0x12bc04788488097 0x12c2bd82e70bfa 0x9141df863f003e 0xd8200fc84103f2))))) (q (q (q (q (w 0xb9c1e085ab0996 0x12c1f289be8097 0xc2c06281210a02 0x65430884e905de) (w 0xaac45c88b30626 0x7c3018585011a 0x18fc420824503f2 0x26ac393401f877e)) (q (w 0x109442180cf07f2 0x181428085d10052 0xfe434540638c06 0xa4031824d011b) (w 0x23e126868880c7 0x14d428785db0d39 0x31c0d081230582 0x26fc04788430fa6))) (q (q (w 0x17342d085af00c6 0x12c172862d0586 0x14042e882e111f2 0x16da025c6030c0a) (w 0x1a24212824d0802 0x160c31f83bf0e2a 0x7c10283bf0096 0x180c30285010ba2)) (q (w 0x2604077404b8c7e 0x50c02b834d0e06 0xe144cf83c90512 0x12c12584db0436) (w 0xefc30288f90a02 0xb94170863f0c06 0x1a3a025c2e510d6 0x1af2031c67d1456)))) (q (q (q (w 0x1e8c047c8af01fe 0x17442a8858309da 0x18fc3018425065e 0xc3c0f6866c8173) (w 0x11e405ec0cf01b2 0xe7c00f80b908b2 0x1a4431f86030096 0x9634e83bf004a)) (q (w 0x1a2a05cc4e70e55 0x31634480c18052 0x312064c4290e4d 0x2ac1804025804a) (w 0xcbc20f80bb0012 0x23e42a7855905a6 0x9343c5830b0666 0x180c025839f004a))) (q (q (w 0x2dc33440098c7e 0x9343c5830b03c6 0x14b425840258c06 0x30c1a085d114b2) (w 0x1d414f80ef016a 0x23e433481ff05a6 0x210c18581ed03c6 0x1d62cc84cb0c06)) (q (w 0x132c29687570e25 0x11ba05ac2050272 0x12dc11983f50842 0x160c49787130682) (w 0x180c1978a590aaa 0x81409c85990996 0x221205dc02500ea 0x120c35e8717098a))))))) (q (q (q (q (q (q (w 0x111c061830f016a 0x180c1cf82ef0ae6 0x13fc276841f004a 0x8cc23783f4816b) (w 0x154c2aa892f096e 0xd041fc80b50b9a 0x1d42cc84cb0c06 0x2ec345841f004a)) (q (w 0x814012813905a6 0x684003812280eb 0xf2407780c7086e 0x14041c185d10a72) (w 0x23e42e38181025a 0xbbc102802500ea 0x962658603073e 0x33c29c88030e71))) (q (q (w 0x171c2808383084a 0xd94197892f11f2 0x15442b085b10b5e 0x242658599004a) (w 0x180c025801f077e 0xf2402e40098c7e 0x70c29b82430072 0x14740a4812d0ad2)) (q (w 0x96265859911c2 0xe62b980630d21 0x1a3434e88df0cf1 0xefc329805d884a) (w 0x12c0ed830b049a 0xe2031c63f0c06 0x148c29a807589da 0x3bc4d18a5d0776)))) (q (q (q (w 0x18c31f81db0c06 0xc2c126801f077e 0x76c0bf85c7004a 0x180c025839f0012) (w 0x1742031c63f05de 0x934012806300ea 0xbbc00481db0616 0x18fc301801f073e)) (q (w 0x180c01240098096 0x26dc456406383b6 0x17fa03ac6bf0e52 0x2e403a8029011e) (w 0x18c01c84010ae6 0x4c40ab403990d6 0xdec0f981f50cbe 0x1a4407f86cb13a6))) (q (q (w 0x1d6360867d0d1e 0x274a047c5ff0e51 0x1ccc35f85d90a8a 0xa43c88724816b) (w 0x8e4047809f016a 0x1e744ea850f037a 0x1d412684010192 0xefc031803909da)) (q (w 0x9dc02586030b76 0x2443581db0346 0x17201cc01f0c7e 0x156c2b4838b049a) (w 0xc6c06e836b0a62 0xe4269858109f2 0x180c00f8205077e 0x76c15882af0096))))) (q (q (q (q (w 0xe631f800910d6 0xda401284f902d1 0x76c01c824b09b6 0x7c102800910d6) (w 0x26025863f0c06 0x9645787b10fc9 0x3201cc42b139d 0x265c34e404b883a)) (q (w 0x18e207868880bb 0x18c203ac5270831 0xbb4422408f8516 0x2ee0678918816b) (w 0x21ea061c9bb0d45 0x29f204bc6a9012e 0xa1c4a340c58896 0x15d43f68906818f))) (q (q (w 0x1bc414686aa81bb 0x12e101804a822f 0x15dc1488a2d0b81 0x48e12c88408243) (w 0x1752096c0d908f5 0xaa44204131858a 0x42427786468293 0x1fc04089870c1e)) (q (w 0x12d41a885430b4a 0x7c4149898513fe 0xe3c416407f8ade 0x206149807f13fe) (w 0x179c29a85a11015 0x5a61e789488213 0x61a0bdc4cb0b2d 0x132c0e6417f88b2)))) (q (q (q (w 0x26e04d8840830f 0x656290894d0bd1 0x21020cfc5771049 0x109c23c41a183fa) (w 0x4862a581208347 0x6ee3a780290e35 0x2102064c40d0191 0x129c3f741bd84aa)) (q (w 0x1d9a0e6c61f0ec6 0x61441c41f3813e 0x15cc0c782ff120e 0x42c42041fd8506) (w 0x80e10f88408217 0x210210dc2231081 0xa6c420421d843a 0x88e1538840843f))) (q (q (w 0x210204ac0951081 0x86442042218442 0x21604288408433 0x2102045c08b1081) (w 0x27442040938126 0x8ce2c58840813b 0x2102122c5891081 0x95c420425384a6)) (q (w 0x446088884084ab 0x2102123c2471081 0x7e442042498492 0x7ee0fd884083f3) (w 0x210212bc2a11081 0x44c42042598546 0x46608c88408227 0x972130c20504c1)))))) (q (q (q (q (q (w 0x81408f425d840a 0x4961028124823f 0x2102131c2050579 0x20244204217842e) (w 0xa26159884084df 0x210214ac3711081 0x20bc420429b9026 0xa863f48840853f)) (q (w 0x21020ecc1d91081 0x17ac42042a390a2 0xaa64808840854f 0x2102007c00f1081) (w 0x21d442042ab9186 0xac641f8840855f 0x2102159c79f1081 0x25ec42042bd92da))) (q (q (w 0xb1610289388583 0x2102169c9651081 0x15fc42042e18f72 0xc063e4884085cb) (w 0x2102181c5f11081 0x28cc4204087810e 0xcbe51088408637 0x21021a6c79b1081)) (q (w 0x28ec420435791aa 0xd8e46b884086c3 0x21021b2c8831081 0x21fc42043698efe) (w 0x4e6102813886d7 0x2102102c4d71081 0x1cc42042318462 0x52e0a5884080e7)))) (q (q (q (w 0x2102011c0231081 0x14a442043718b6a 0xe1630b88408707 0x2102189c3131081) (w 0x25c42040ed81da 0xe2e2e28840812f 0x127a03dc07b1081 0xb64078439f890e)) (q (w 0x1fe216807e81e3 0x1fc228808108ed 0x1a1421689ff09c6 0x95c110407f8526) (w 0x9ec047408183f6 0x25a425d83f2811f 0xe864d6871284af 0xf0638b87f70fc9))) (q (q (w 0x1efc2f684590c81 0x1c94161868905e2 0x212c1ab83690566 0x23c423c42b38c06) (w 0x1c5406782ab084a 0x3b418982af0716 0xbbc1598689037a 0x1282076c84b0c06)) (q (w 0x100434442af81d6 0x16cc23385e68567 0x62433342ef8b26 0x3e607c829102ae) (w 0x6262a7855f0405 0xc9c27d84d30931 0x241c1be84f48627 0xc9e14385770b86))))) (q (q (q (q (w 0xc2a1abc5e30d15 0x1fc20edc5fd03b6 0xcca0d7c1ad035e 0x67a199c24d1226) (w 0xa5a0cfc293085a 0xac162831f0776 0xa5e269832907aa 0xf2420380d90cd9)) (q (w 0xb1448c868a858b 0xb1620383f90766 0x13e1b9807d009d 0x8361948287041a) (w 0xaa027c04f0411 0x21c2015c3d507a6 0x13aa1b4c4350112 0xaea162c403058a))) (q (q (w 0x13a1c5c1e90bfa 0xc1c11d404f850e 0x12b4299852f024e 0x18141ac83350756) (w 0x15a42ad811b003a 0x134c19484990906 0xd4121411b8b0e 0xcb2183c359006e)) (q (w 0x46424e40418082 0x100c275432d89fa 0xf96203868a8777 0x10664d683f587f2) (w 0x4bc0ac8a4b0959 0xca433e86910d86 0x107620382c509a6 0x10ac213826513cd)))) (q (q (q (w 0x4a42df85c102ae 0x1b0c34d812f0ebe 0x1264276867d0d22 0x15042a384e10906) (w 0x161c20e85490a7a 0x1a141dd84d30652 0x184a094c029080e 0x17f433086830b4e)) (q (w 0x20340c2853703ee 0xd64022815b038a 0x12ac19a83370a1e 0x1a6c097856f1102) (w 0x19f434e86910d86 0x127424184ed0d26 0xca409480f70a2a 0x106416284d3080e))) (q (q (w 0xc0c2b640458052 0x12a421785a10836 0x141c1a785bf0d06 0x14940d981b9084a) (w 0x5342c883f10056 0x15bc498835b1422 0x146c07b857b09da 0x29dc1ce89cb0352)) (q (w 0xca42c38045090e 0x89420c82c509a6 0x2392022c029080e 0x11434541298ab6) (w 0x44a022c3f9080e 0x1a0a0a6c0f70a9a 0x17a42fe815793da 0x156c1fa83bb080e)))))))))) (q (q (q (q (q (w 0x55a0adc51f0ac2 0x11408782e3080e 0x56c1dd83f50652 0x55e171815682b7) (w 0x2641ac804906d9 0xda41f989b1066a 0x1a6c2958679086a 0xb1426984070652)) (q (w 0x11542b38029008a 0x295c05383bb07ea 0x56e1fa827502b6 0x1a0c23c85fd0179) (w 0x82c13b89ed08aa 0x1e8403e89b1084a 0x3dc089857303e2 0xeec203815702b6))) (q (q (w 0xfd40228329021e 0x2f620c84070d3a 0xf8a0abc3d3052d 0x7a42fe8871086a) (w 0x1e84341867900fa 0x55c34d814d00fe 0x35407b857b0226 0xa405e85150626)) (q (w 0x1064022815307ea 0xeec26984070b0e 0x19cc1318818808b 0x10d420d841f0c16) (w 0x127205ec7bd0b66 0x13c14380f706f2 0xf7c21284d30652 0xfe434580290d36)))) (q (q (q (w 0xe2c1f1404f880e 0x101c2eb80bd0bfa 0x7a4194810f09a6 0x11e406784c081ab) (w 0x7a406a869d08a6 0x1a6c02786830f1e 0x101c34586810052 0x109402283bb07f2)) (q (w 0x147c25440d582a6 0x26f42fe80bd0bd2 0x1a6c41986830d3a 0x13f4340868b009e) (w 0x145424e856109da 0xca45228275142a 0x109402283f909a6 0x147c02e40bd880e))) (q (q (w 0x123434e405d8a1e 0x1b0c348860b0236 0x741ac833d0752 0x12a402e89b9023e) (w 0xa4c33c843f086a 0x13c34d868306e6 0xfe426983290d16 0x35421283bb058a)) (q (w 0x13e05e80f7080e 0x17f42f082610e39 0x101c060804e80bb 0x114203868107f2) (w 0x1142038680809f 0x306396817e817b 0xeec21285cf0d15 0x7c341840707f2))))) (q (q (q (q (w 0x1143408407009e 0x147c0944045880e 0x17429c404f9212 0x12742b481911372) (w 0x43c0d484fd0932 0x101c194858702f2 0x1654162840509a6 0x104183405d817a)) (q (w 0x70c01e83588083 0x14840eb813b0092 0x7fc28a8181023e 0x134c19480410ad2) (w 0x1743de8595058a 0x1c4121403d817a 0x8f40b3816106b2 0x134c1948587023e))) (q (q (w 0x1743de8595058a 0xfe401e8417017a 0x13c1a44071880e 0x3562fe88fe809f) (w 0xd640b18261029e 0x15a451e8243009e 0x105c03885150ac2 0x134c2038329007a)) (q (w 0x1654162840507f2 0xf605e805d0f7a 0x6c28a804f06b1 0xca401e80050042) (w 0x1ef416283f909a6 0x1d200dc0bd00ba 0x161c02e801b090e 0x6e1f080bd09a6)))) (q (q (w 0xf634d88f70cf1 0x13e2b983a5041d 0xf2038c68b066a 0x114c038825f0cde) (w 0x1f420380890d16 0x15ec27c80f707f2 0x13f408f83bb0036 0x145401083290932)) (w 0x101c32c858709a6 0xf626985150042 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1823994134176776196),(3,119860593524869),(4,1144053406526529657),(5,119860593524871),(6,119860593524883),(7,959348643239198748),(9,1382790499313735283148478972880297312118784006),(10,35062686146509018503389189),(12,32039854985043497856811029),(13,77077913362517560547811381),(15,106115153993780),(17,127008962437172),(18,802221719743082816760656986121),(19,3837314625581896466439),(20,139102516093015),(21,117112150016204),(23,2576175536713881281387383289954380),(24,9445881521099398504638),(28,2576175538225075449395465035399212),(29,13825794191),(30,596756318277613899981586898997),(32,609136624700673088398527185031),(34,1085493419110473849),(37,74357940935334443680751763),(39,314473343563590134310610698260),(44,8117414155484079988869),(46,77077913362517562158424117),(48,314468810091766577252987641885),(49,2040020),(50,5192893616968061177349435099947153),(51,7674566190327676338225),(54,572010484829118496),(55,8523224525002509590663),(57,609140250887782074881311670324),(59,1008885487811174433),(60,314474553374921016274036703285),(61,1085494519158644788),(63,309521583406448604964677025821),(64,9002853371271070253108),(66,84122639949876),(67,684629065969598492),(69,117107988783156),(70,14295433302),(71,15089999660526313381934),(72,86321931657268),(73,84122639835188),(74,117108257234996),(75,954845043611828252),(77,117108525670452),(78,117107988668468),(84,391843407506776071),(90,9408879910273146044591),(92,1139537163924217958),(93,88517196308560),(94,1085493418573348985),(96,7895778474032449994817),(97,55011880739619910873260086),(98,53332421566486),(99,562985691240636436),(100,1139528363737555040),(105,727940178934492593807220351012),(106,77078245480487477101183151),(110,37782916828106973918961700),(115,58337681405931764137042065),(118,9335137985368414412852),(120,21103644531930654356122563617545666566),(121,88859811125191751070040070),(122,2576175536713881254364135654137900),(124,314474553374930016325123514406),(125,101553347939368098071150657),(131,5922750837791199965689772211765252),(132,348491517859476152316468442728353120551004),(133,95119098552372),(136,92919806599220),(137,125905424130100),(139,7896071240446439505981),(140,125905692565556),(142,860288146155643045),(143,774711505958502453),(144,563017029201076269),(145,136901614182452),(146,1026915284114505781),(149,4058752127206894723113),(150,436900847076114449),(152,14352044306644888641580),(154,727940178971566247381821734952),(155,436899197472735261),(156,1139537709519003701),(164,106115556941876),(165,117107988676660),(168,1035927981732978822),(170,36574064813484140019458089),(171,72846230199949899548622901),(180,36876517584274087544807477),(186,2150158271677774314969489882955825),(187,307041168638452088749129302044),(189,1085498367583903910),(190,1148550411634352311),(191,572015433302425665),(192,12483674284),(195,1148550411634614448),(196,1112490274037334068),(197,314474553374984087561957031981),(198,172884214037704913400008563384017880539189),(199,59927746158624),(201,12819341489),(202,633902378359595188228338614447),(205,5192928284428313638700532328046624),(207,563003283292266516),(208,12013690932),(209,563003286044237856),(210,32038895664264827327799312),(215,61026586763311),(218,1751958533525987372),(221,68177841971287),(222,106115288473652),(223,20771540433841510343871323326378377248),(224,16040190086),(228,4612140932571314167849),(229,562985690569449504),(230,38387195238944507204976679),(231,1490998),(236,77378373754333814076874804),(237,77077913200375332196516015),(238,132503634845841),(242,105011884302430),(249,83019436843059),(250,31435797894589808457883654),(251,1648386740299874350),(252,12282388532),(253,12550823988),(254,4612230989719984775200),(257,9002839868169239298100),(258,7859159753297231028276),(260,32988905898004),(262,4706086068968228332525357120266276),(264,1116976830227611700),(265,954868684588818493),(266,572025878663061551),(267,103914923008052),(268,846777896022474804),(269,9076653869361651695668),(270,9002857885867223187508),(271,106115557187636),(272,9002857882567748780084),(273,106115557072948),(276,572008833883758630),(278,824242854582845526),(279,38387232159450402621153321),(280,959370087072161844),(281,16443416628),(282,74357129229051205103542439),(284,855785096552431766),(288,69827377741886),(290,16443547700),(291,101717107875892),(292,101717107744820),(295,1121528813735911607),(297,106115288604724),(298,101716168220724),(299,70126220505419381507285014),(300,139100906020916),(302,9150418326557834805301),(307,1139538264443338957),(308,8375677594009993519254),(310,138001394286764),(311,9002857885867558862900),(312,68726724976693),(313,436884902009708561),(314,132506520756388),(316,122105418783588687511167017),(318,262463237855265752723526688774),(320,1245270),(324,103915527053364),(327,522450546083667988),(330,9445872477611964604468),(332,1144037462869016663),(333,9002839868169843277876),(334,106115557081245),(335,5111771392894879038907413972549684),(336,139100905914420),(337,1022420481855488052),(338,14295760960),(339,9408979020803646873652),(340,7859141735599918260276),(341,77078356160951919358443572),(342,631422266376491898638158921885),(343,9408924951215208538164),(344,9408924951217289035828),(345,1761492),(346,35738289086493),(347,118780872779649556926545964),(348,9408979020801432281245),(349,1153054011127603376),(350,84122639843380),(351,77078282130749906077515828),(352,959351393092788276),(354,16174981329),(361,8449437548706731819060),(365,8523595835),(366,571987392802971689),(368,1139511321576022068),(369,140200686117036),(370,77077322904563871630131252),(375,1153061708313092311),(377,126113435359428612),(378,69825297080375),(381,876630),(384,9408663727593414115380),(386,855785096552194183),(390,2150158270771006118244577152737324),(393,1099010815599329485),(395,468430991934496847),(396,1139528366354800704),(397,4949383369999090259622760438464564),(398,109411205955716),(399,116008275722372),(400,124804368744580),(402,1135023664799686749),(403,110016861820443816769265708),(406,8892375604548789968948),(407,1031427681043161140),(408,139098422452311),(409,5192905997880423038980255173238937),(412,262474421489161483201370275844),(413,15101231224),(418,9408884439714182652111),(419,562979093835259945),(421,4095636594410358423596),(422,1112492474402766900),(424,68726725247036),(425,609136323133165828765366542398),(427,1753174),(431,15053020595190753755202),(432,6789185535630768283700),(433,1044961022799028276),(434,9408979020804250853428),(435,9408979023553701093565),(437,9445872508950931685428),(439,51682885427219),(440,7932928714642998607924),(442,307041169708493862060008423452),(448,9445818464106941358256),(449,1130504672546816052),(450,959367336950964276),(451,1843412),(452,35062759942494163139207209),(459,69827377619015),(461,38387453479846891496267846),(462,1099010815733571789),(463,1099005318040682629),(464,117661972291639),(465,68725987065885),(467,1010196854899879905402200621122),(470,572025878662881333),(471,851250156950986844),(475,563003284902903825),(476,12396648917279309037584),(477,1744992),(479,225),(480,68916593682513852237381668),(491,1148550411634614491),(492,1067457024059482233),(493,77078097640791172657283238),(494,132506654990502),(497,633898146455017629238124806270),(498,14363041878),(499,74357940935342691024519315),(501,1044962122311065735),(504,1148550411634647206),(506,1744982),(517,954851642225926160),(521,563013731471810620),(529,9408979023553701355727),(536,77078282337941882249027756),(537,74356059178275094559817878),(540,136898996650116),(541,1139543212379906212),(542,84122438516868),(544,1148557009375502524),(545,77380661434357069687218333),(551,53332488708128),(555,572024229798355023),(566,139653010940118),(568,1071984270166769830),(576,77380661380305079072579744),(580,15436906723),(584,571983915489803958286568579094),(585,4280113054993441464356),(587,9335151509363719110844),(592,9408924951215678365748),(593,1751958533056086060),(604,1148550411634450625),(626,1135037413527748780),(627,1139537157682937943),(635,1639378441399271468),(641,8892199938872743084168),(642,69827377635407),(643,77077913376038258994585776),(644,9335151512112632447172),(645,16912687228),(649,3837386693622905561120),(650,1044961022799683748),(651,16913178748),(653,2064508),(661,68725987008541),(669,3800484196078147936288),(671,9371648620263943970909),(678,4612230989720119058468),(693,1148557009375387855),(700,454899300049502253),(701,2080894),(702,16712114228),(711,35738288988177),(719,77380661164109754017226905),(724,77077913376038260135559344),(732,4612235521360111845453),(740,1572928),(743,53332488675393),(744,1153060608667254972),(753,14362550358),(762,77380661434362020106969276),(763,106115557081140),(764,77078208587000982171091128),(767,1139536058171293783),(770,106115691372716),(771,954848891298914397),(772,5172638446277990141194655717916862),(774,70126220757660545743331415),(775,1787965337157812228),(777,1769972931565568044),(778,9408965510005369061569),(781,1071984270166614182),(782,3252517),(785,3252519),(786,116560447397975),(787,14352044320389790793794),(789,1783483730447679532),(791,1819512527466643500),(792,1842030525603495980),(794,1144000075715584033),(795,139104328032343),(797,1966233),(798,3252549),(799,240),(801,3318097),(803,14610298737421724516418),(804,1143994578694602878),(805,131951194325124),(807,32039854998555396720312336),(809,77380144655278989489971345),(811,53330676531260),(812,83572682702980),(814,269902968788186869195566759980),(819,572025880273846332),(821,633901772789241148365995319316),(823,85771571437601),(824,9408924972110560370878),(829,17614035657403322253988199937570127876),(831,7822243730107432747140),(834,67),(835,47833118335029),(842,954863736585379972),(848,84122639171612),(851,3984965149812410720297),(860,121502545141825),(876,47833118335026),(898,77380144857964065217847501),(901,1116972980930379896),(902,563007134804615245),(904,9408668240540568223894),(919,16643981398),(927,1026913084218744937),(929,138553766912117),(944,69827377684535),(945,69825297276990),(947,51682885394454),(948,34088551882774),(949,47832917008437),(951,572025879938170940),(952,130306355986532),(954,16644251768),(955,1253496),(956,249),(957,120),(960,274854729019115366590001463342),(961,9408979022454189686972),(963,1253472),(964,1761432),(966,12886155328),(974,139652338819167),(976,544965795038658580),(978,16980549684),(979,262470492037476332793191841836),(983,292763116058705949),(985,9445881522749001416894),(986,105015239254048),(990,140200551833772),(994,1139543212849668321),(1002,572025878662783005),(1004,7932955736791659626649),(1005,141303956013249),(1009,9445881522749001547998),(1010,4280113056093489889316),(1013,522450545815232548),(1015,572010484829143110),(1016,34088551882790),(1018,3837377660034230853670),(1020,571992890495377446),(1021,9445818464106941382829),(1022,77078319244940828349309135),(1024,562985691106377760),(1026,633901471333153050184327233708),(1031,563007134804353069),(1034,71333560125763489279221905),(1037,9445881522749001547966),(1038,314470321470415540720478142508),(1039,572010485164728352),(1040,62870636653085369849487502),(1043,75566940623001156706558099),(1044,1824002384541089808),(1046,67626274054214),(1048,463901001746030614),(1049,572025880273846364),(1050,9408924972110828724393),(1053,69827377872990),(1054,1148550411634647255),(1060,9408708773487305965734),(1061,139101174472756),(1062,138552693170293),(1065,9445818464106740195504),(1068,9445881521099733713007),(1070,4464575992130506661895),(1071,544996034964398118),(1073,69827377684545),(1075,1148550411634352305),(1078,69827377872958),(1079,9445881516150320717996),(1080,1031445275242807444),(1095,69827176046639),(1098,37480722203628425615786028),(1111,544994935452770340),(1112,3837386691975785865248),(1115,4280131071041889673284),(1117,1148550411634622679),(1120,572024229395554336),(1122,572025876515348512),(1123,108312969494662),(1124,68723839295520),(1126,468396903785209861),(1128,17614238560735380151424584671998345233),(1129,14295564328),(1134,571992889958408224),(1139,21103644601263457654040081686669410348),(1142,9445872508951535780027),(1146,121502545199136),(1147,563003286043754525),(1148,132504104681649),(1155,563017030878896181),(1156,1035950524204638342),(1165,53332153073729),(1167,9445818464107209556049),(1168,9445881521099197178046),(1173,9445881516150320775343),(1175,1108018014988288207),(1176,1148545463832297679),(1177,9445881521099398504670),(1179,9445881516150522241214),(1183,1139543212245655728),(1185,4686035998007800373303),(1186,9335137996365948010660),(1187,562982942461566996),(1191,571992890830938160),(1192,463922444504588329),(1195,436884902144081949),(1196,53332488675360),(1197,1148557009375502556),(1199,9408708772936409096342),(1203,262474118076966323544475885574),(1204,423386197419933718),(1205,119860996194508),(1207,8523251547150365376678),(1208,9408911461862038323398),(1209,9408924972660920205478),(1215,6789122479188201341073),(1222,68723839320093),(1224,10268188705),(1226,1148557009375518910),(1227,572025879535558743),(1232,9445872508950931800237),(1237,1144031959606591520),(1238,8523538487),(1240,1022438075987951764),(1241,53332622811168),(1242,71939646596753318401589398),(1244,8892402627796626940069),(1245,563003286044024861),(1246,9408708777333515542581),(1250,9408965508355497320620),(1251,9371909829592087273534),(1252,572025878663061566),(1254,9408979020804318355649),(1256,1835104),(1257,454896551270432809),(1260,752167665607172197),(1261,563013729055580196),(1263,32947139744644019507281964),(1268,14905541226988472623148),(1270,53332152950839),(1272,436884902143926289),(1274,4280086028997496553522),(1277,4612235521360380002349),(1278,55617340012335922936791142),(1280,132503634845865),(1281,9408708772937214402710),(1284,1148550411634393254),(1288,1148550411634647238),(1290,1139543212245418148),(1292,9408924953964860080230),(1306,74357830281905344559308966),(1307,70126220505421030774784055),(1310,1022421581367271574),(1312,9445881521099398504543),(1318,1022438075987976340),(1319,1035953268822319209),(1338,123160269340877),(1340,1843352),(1341,1245280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2724622,get4 s2724622 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2724622 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc410685030de1 0x1241ac8335009e 0x13f408f803d0282 0x3dc010857b09f2) (w 0xca42c385150932 0x2f41dd82c509a6 0x6c1f0807d0ae6 0x9a408f403d87f2)) (q (w 0x143c161809f1372 0x114c2ec85dd0ece 0x134c107854507ea 0x1f42b980bd058a) (w 0x15ec01080f7007a 0x102010c3bb0036 0x2242ee83210586 0x156c03e819f0cf2))) (q (q (w 0xb1426985a30ad2 0x285434d803d017a 0x1a2c22983290042 0x6c34e83bb07f2) (w 0x67c33c401b880e 0x101c34d801b0132 0x8450a807d0776 0x4ac318401b8652)) (q (w 0x10ac148835f0072 0x20cc33384c3084e 0x1cc439586bf04e2 0x15ec34287ef0e5a) (w 0xcd448483ab138a 0x24bc002801d06b2 0x13b427c84fd071a 0xf340158157022a)))) (q (q (q (w 0x1264189855d0ac6 0x6c4d888710a2a 0xfe426983290b0e 0x2f402283bb058a) (w 0x143c436869a800b 0x15ec23680330762 0xcfc16187bd06b2 0xac27c831f0082)) (q (w 0xc4c1b1855d07aa 0x161c4d888710932 0x1141628403080e 0x7e419484d3065a) (w 0x6e1fc80bd000a 0x285424c8217092d 0x134c194858709f2 0x7600d8005008a))) (q (q (w 0xb0c3de89c70af5 0x115c14588e68043 0x1ac4352821508a6 0x10b421581170d66) (w 0x168c4198667084e 0x165424c857b09da 0x1040a5402b8ab6 0xb142c380210056)) (q (w 0x7e419484d3065a 0x6c04d83f90046 0x1400f83bb0d0a 0x1600e8517017a) (w 0x17ec49b401b8ef6 0x1e9c1da81d0803b 0x23240da81a70c66 0x200417c89b30346))))) (q (q (q (q (w 0x8606d891b03fa 0xb6a015c44d0345 0x6143f5403d88b2 0x1fc401687688083) (w 0x11646986bc805b 0xb2c15b404f84b6 0x1ac07987690c42 0x1daa000c1f10002)) (q (w 0x218c341406b85ae 0x11741cd40718d36 0x1a7203ac5050a22 0x1c6046833100e2) (w 0x1f617380090ef5 0x116434583f70d19 0x1a74161824108be 0x1f603e869b05ce))) (q (q (w 0x1a22046c01b0d2d 0x77440a407d80fa 0x175c03e8070817b 0x1452740718d12) (w 0xcbc0224005894a 0x61c32b868c81e7 0x174087c73f1402 0xa8a02ec2870d12)) (q (w 0x91c41a810b04ee 0x174011873f021e 0x1a44002868880bb 0x1f434182c300ba) (w 0x1c434e87bd05d6 0x2f4336405d8d2e 0xa2419780450b1e 0x19205ec4fd0232)))) (q (q (q (w 0x1a3433683cb0bf6 0x33c06d80d7038a 0x2f414382f905ee 0x1964c6867909fa) (w 0x2f623284250211 0xcc02f81c10902 0x17ec02d882100d2 0x714346866d0796)) (q (w 0xbdc06780db01ae 0x263433c856f05f2 0x70405e80ca81af 0x1a4019808700be) (w 0xf2c019c5fb1042 0x16c06780db0d1a 0x3a4019405f8cf2 0xce33c805b0796))) (q (q (w 0x16e23f870d0771 0x16c0fb85bd02a9 0xcc34684851162 0x1954332863303a2) (w 0x144c17e808f0946 0x60c349866d00be 0x194347898d0ade 0xa1c13d827705d6)) (q (w 0x1a5c02e869101ae 0x1a742ca82ed0f7a 0x1f434182c300e2 0x91c15486888067) (w 0x16e0fc867905da 0x163c33681dd0065 0x35c143805b008a 0x1f434182c3131a)))))) (q (q (q (q (q (w 0x1ef417582ed0b2a 0xce34b80710d3a 0x26e202ec09b0d11 0x8cc11084cb0792) (w 0x163c336805d0d12 0x19e402d8277008a 0x1a0c161898d01ae 0x1ef4176859500fa)) (q (w 0x1a5c038869d0a32 0x35a019c03303f2 0x1ef434b8033050e 0x1c434e859505da) (w 0xce03e86830586 0x17a202dc1730089 0x15a410e405d8706 0x44c022405f8aa6))) (q (q (w 0x1a620085e280cb 0x1c604281a10405 0x1f62a885650439 0x1c7c25080cf12b1) (w 0x21e38a832500d2 0x21a047c2050e41 0xb9425080e5080e 0x21e0de834d0556)) (q (w 0x1c54192866f08f1 0x21c31d409b8b76 0x2f622a8714810f 0x1a206bc32508f1) (w 0x101c31240e98532 0x21e043857b00d2 0x21c0fc801f011d 0x26a043c40f037a)))) (q (q (q (w 0x24ac40284490036 0x17dc17182af0a42 0x212c28582230292 0x87c47c840d010e) (w 0x62402e408f810e 0xd5429a84e5092a 0xb8c290892b14ea 0x88c03483e90bee)) (q (w 0x23c20680871096 0x21c10f88f9037a 0x1ab4068867680bb 0x17431f408f8cde) (w 0x1ad431a88f680bb 0x3a4161879d0482 0x1a41f481bd03b2 0x21c425850b0292))) (q (q (w 0x26e075805d081a 0x1a8a068c53f08f1 0x52440f842d135a 0x344034884b0a16) (w 0x52403483e90f3a 0x174074884b0a16 0x524206809b011e 0x101c303405d810e)) (q (w 0x212c2858149075e 0x1f6c02e4087810e 0x21e04387750812 0x17439285fd0e3d) (w 0x7c3c38407010e 0x7c108405d8eee 0x142a043c40f00ba 0x1c5436d80ed0a56))))) (q (q (q (q (w 0x1a431f80870d42 0x176206805d012a 0x1ba023c0470089 0x10b41a8406983f2) (w 0x5bc022406f8526 0xd142b08614810f 0x29c4b4408f88d2 0x17a43da83808137)) (q (w 0x37607f80dc81a3 0xbca074c24d0fb1 0x1da4016c02d002e 0x264406d8a7a81d7) (w 0x3e007809681db 0x17d203bc0db00ed 0xa436d40978b5a 0x160428441098dba))) (q (q (w 0x44e20981a2821f 0xae460802b11cd 0x1a208ac4db0089 0x157c11a40698492) (w 0x4662bb89da822f 0x35208dc2e903b5 0x13744ef40d585d2 0x4ae3bc86088253)) (q (w 0x1e020a6c5710315 0x137432e415589be 0x6618a801882af 0x19ea03ac33700e9) (w 0xd7407a40fd81fa 0xa6c136807c81eb 0x11203ec5650aa2 0x77c022415b89b2)))) (q (q (q (w 0x59e0f0804482c7 0x112086c10d0089 0x754022410b8216 0x5ce0f3804482df) (w 0x1120bcc1e90089 0x1334022418589aa 0x6262678044830f 0x1120c5c24b0089)) (q (w 0x7ac022419184a6 0x57e0af8044833f 0x1120d0c1d70089 0x15c022405580aa) (w 0x136026804480af 0x112024c0490089 0x94402241118222 0x6a61238044834f))) (q (q (w 0x11209dc13b0089 0x4fc022413d827a 0x5160a28044827f 0x1120a1c1430089) (w 0x594022405180a2 0x5860b0804482cb 0x1120a0c1410089 0x48c02241b384aa)) (q (w 0x5b60b680448247 0x1120b5c16b0089 0x54c0a7404582e2 0x47e0a9811e829f) (w 0x113a0a9c15304b9 0x5e40224171884e 0x6f62ca857a8373 0x167a0e0c2e70665))))))) (q (q (q (q (q (q (w 0x4cc25541c3809e 0x9241024133835e 0xc7425841af83f2 0x1924190864b0a32) (w 0x7562de848e83a3 0x15dc10782090a92 0x56440781a483af 0x4ec14e415d82ba)) (q (w 0x192c0c381d0834b 0x7d42a5802683a3 0x10f432c40278416 0x76e2c685f883b3) (w 0x1c2a0e8c59103a1 0x104c0df41df8872 0x19220dfc47f0722 0x49c04d41d183a2))) (q (q (w 0x6e60c581b883c3 0x21a0f3c0570089 0x18120f4c1a700ae 0x62c043896f021a) (w 0x7ae0a081d8821b 0x6020fbc1910615 0x110a102c1670342 0x62c42442098be6)) (q (w 0xe84392420d8286 0x85e198869a8423 0x8fc161856906a5 0x50c248809f0472) (w 0x2240ec421d8b32 0x2ac0ec40898132 0x216442f4099815a 0x257c50181270aca)))) (q (q (q (w 0x11c210fc2e70b2a 0xe120a2c343028a 0x7fc08642358222 0x58c0b781250302) (w 0x6240a18045010e 0x1de0cf8076821b 0x24e04981110431 0x49602d8151010d)) (q (w 0x8e411f811d0089 0x8e409d8180823b 0x54638887bd03fe 0x77a0b1c16700b5) (w 0xb4a056c0ad0156 0x3fc013416f80ca 0x50c0c38044804f 0x77e26287f4833f))) (q (q (w 0x1e844a3827f01f9 0x91e13f828e847b 0x21a125c59507b5 0x56c0ed411d823a) (w 0x13c4081848e82b7 0x121c08741038aee 0x76e2c98366821f 0x92c219803f029d)) (q (w 0x46c0bc88f903c6 0x65201fc2e70616 0x25c2e582a106fe 0x25e3d285ad09fe) (w 0x51201fc18b007d 0x16a08dc1150a32 0x4f401b81810216 0x4f622a809a806f))))) (q (q (q (q (w 0x51610f81f313a5 0x3542f48519029d 0x3a40578a030aca 0x5b20a7c59305ce) (w 0x2dc0a841958216 0x78e2b987ea816f 0x7ce0c3813f1469 0x14e210fc9a110dd)) (q (w 0x59e0c284fd02ce 0x10c2128c4c70e09 0x94e28c85a90ff6 0x76201bc03702d9) (w 0x1e006800b000e 0x5e42838381077a 0x2e28c83d7030e 0x11c006c04d03b1))) (q (q (w 0x1ca12dc20104ab 0xdc2042c0ab010a 0x2ce0d481410166 0x66e2f981850335) (w 0x27d212ec097000d 0x3402d425f882a 0xd8404081a1006e 0x91403881850122)) (q (w 0x11e2006c0650366 0x1c043038213037e 0x119c21b821e806f 0x15ac10482b9000e) (w 0x1a540a840818be6 0x1c7c06d819a8413 0x1c420cdc7230e2e 0x3142ab8501013e)))) (q (q (q (w 0x10941ba87830ba2 0x36c48d85cf1162 0x1c0438d86a90572 0x84e0d387230be6) (w 0x206c022850f13b1 0x255c3d782c3038a 0x69c10980df050a 0x1c8c2f984850b2a)) (q (w 0x87e34386da8427 0x66c38f81150426 0x66e02b87150e32 0x1bbc35480df006d) (w 0xbe418b830c806f 0x7f440081a31192 0x2f406d891b1366 0xa1c38a87010e36))) (q (q (w 0x1c4c38c819b0347 0x103434482b30dde 0x1ae44ad419b8d12 0x2f401042138e2a) (w 0xa1c38a87010e36 0x1bbc38982130e46 0x92a010c7170e3e 0x9d4102816502be)) (q (w 0x74230896b0576 0x17ec0b387bd10de 0x1c5c010821f078e 0x1c4c0cd84bf0e3e) (w 0x7615986ef0e32 0x16a010c10b02c5 0x37c09b415f8342 0x42c0888208826f)))))) (q (q (q (q (q (w 0x64c0b541638366 0xdc3914165846e 0xdec44a4167909a 0x1c0445783c1031e) (w 0x1b6c4f6871282d7 0x103415987150dde 0x1c5405e80d6831f 0xd8412c840d0e26)) (q (w 0x1a540d082050126 0x3b40b1815100b6 0x15c0d98021031e 0x45415986ef003a) (w 0x39a00ec6890e3e 0x69402240d782e6 0x62c0b9805501ae 0x16c0cb80b680ab))) (q (q (w 0xb9c188811500ae 0x16e0c581790bfa 0x13c02280bd03c1 0xacc389868900ae) (w 0x7431f8179022a 0x1a2205bc3870db6 0x2dc2ca803f00b6 0x7600e863f0bfa)) (q (w 0x14dc42983c901dd 0xac42fb8521100a 0x524425805d0bfa 0x1dc068405b8446) (w 0x17cc17780070702 0x67a03bc5ad0ad6 0x2ac1758255040a 0x186c0d389b512de)))) (q (q (q (w 0x2ae28c81870286 0x94c1a283c3000d 0x17ec23189330ac2 0x23c00340b787ae) (w 0x23e28c85fd05de 0x17cc04b82ef000d 0x1440e840978ad6 0xa2402f40518092)) (q (w 0x14644b98971027e 0x4fc022405f830e 0x742068c1870342 0x7cc49881810096) (w 0x194122839d073e 0x16442eb848700f6 0x23a025c11b030e 0x17f428c81870702))) (q (q (w 0x108c12e407b82f2 0x4c430c408f8bf6 0x400b808301d6 0x14640a1817a8003) (w 0x3aa00bc01d0e3e 0x1c8c063854d059a 0x146403b8167017e 0x5c36d8591030e)) (q (w 0x1c7c03d86ef0e2a 0x2ac3444017803a 0x20e00e871f00ef 0x7c400b86d90e25) (w 0x1aa2055c0830db6 0x27340e1872300fe 0x2ac37781790bfa 0x7438f81870e2a))))) (q (q (q (q (w 0x20c36d80170e26 0x1dc36d40178d12 0x61c05b87130d0e 0x1c7c2fd800b0dde) (w 0x882005c01d002e 0x15a402f828902c2 0x22ec007813f0aa6 0x2fc08d817b0682)) (q (w 0x213405b8715006e 0x146403d80970e46 0x1644005871f030e 0x8140ca400f803a) (w 0x50c4b782eb0f7a 0x5e0c381f90352 0x3c38989ed0e29 0x2c38f80170db6))) (q (q (w 0x29043b3405f803a 0xb341e1822b04a6 0x23c3fe896b014e 0x17c1eb85fb0096) (w 0x3c38981870b22 0x2c38f80170db6 0x174344400f803a 0x2e005800f0dde)) (q (w 0x3e17e827905f1 0x12e24384c904cd 0x150c1e885b90671 0x3141f783f30022) (w 0x4638d809f0d2a 0x17e36b805d0d01 0xa8203bc1f1068d 0x164c22080970a42)))) (q (q (q (w 0x3c18b882880f7 0x36c48d89f11366 0xa9c3d980bd0586 0x1c5438d871f0be6) (w 0x2c15987130e32 0x68c38c400f8b2a 0x3c39187130107 0x2f4008408f8566)) (q (w 0x165438a82490436 0xb0c0478689012f 0x1c8c42687130e32 0x2ae15986db001e) (w 0x38c05e801112fd 0x1c4c38a82490122 0x19d40478689016f 0x1c8c0b380ab13e2))) (q (q (w 0x1c54178800f109a 0x1b6c00582b30e32 0x5ac103825e801f 0x121407f866b03ea) (w 0xc5c4ad871710ba 0x11e423e89b3084a 0x1c7c39185f30016 0x23e22480db0ae6)) (q (w 0x19d448d81dd123d 0x17943de89f10a02 0x2ae2f982c305d6 0x148407688f506d5) (w 0x17cc055881b011e 0x2c38c871f0e46 0x20c047c4490b2a 0x1c5438986db001e)))))))) (q (q (q (q (q (q (q (w 0x27c433a40838566 0x1a2404b80b70586 0x23c2b780370106 0x1c5417886db001e) (w 0x2c15987130e32 0x1c54159871313da 0xad404086a8801f 0x1f8c16180ab0e26)) (q (w 0x16442f98365132a 0xacc38940378a32 0x26cc01381288103 0x168405e8907058e) (w 0xbe40e382c30256 0xbc442681fd1002 0xdc39182870102 0x2c38a871f001e))) (q (q (w 0x32a041c71501b6 0xb0c0cc89f10816 0xa2403e812b138a 0x92404880b506c2) (w 0xbc42e784250d12 0x1c7c38a80370a32 0x20404181f90016 0x1c7c007803702ce)) (q (w 0x1f6178800b0e2a 0x1c5c29984ed01b9 0xf140e2883d0996 0x119c06d800705fe) (w 0x1c7c007851908d2 0x1c5414382730cea 0x20b419340838016 0x1e9c013865b071e)))) (q (q (q (w 0x26cc23e88c9036a 0xbfc0e382870226 0x1c0438d81fd05f2 0x36c00582870892) (w 0x1c8c42680830e26 0x1c5438f800f006e 0x20e36d807d0016 0x38c02c867f12fd)) (q (w 0x2d414488d10cea 0x1a2412480690122 0x7e4380871b1192 0x109c0e5871501da) (w 0x11e423e89b3084a 0x1f4224808301da 0xbc401b872302ce 0x1c7c00787150016))) (q (q (w 0x27b4040400f8db6 0x1a24206800f0e2a 0xec0338800801f 0xfc402980e301b6) (w 0xbc40b38a11067a 0xa1c13986750792 0x1c5c01180370e46 0x1c7c2618719098a)) (q (w 0xde344800b001e 0x1c4c01b89ed0db5 0x1c7c2628717107a 0x2c00784c30e32) (w 0xf5c1288006806f 0x1c5201dc5190bf6 0x284419e803b006e 0x130c26287190e2e))))) (q (q (q (q (w 0x3e38f800b001e 0x1c8c22483a30d51 0x76c0218117053a 0x7040748a03028e) (w 0x1c7c2fe80af029e 0x1bbc17385950016 0xde38a8689001e 0x3dc0ce84d30935)) (q (w 0x7fc10580d50302 0x1c5c0f785650aae 0x440a28a03147a 0x934173800b0bfa) (w 0x1c8c13b805d0ae6 0x1c7c00786ef06ce 0x17f40e080bd0b2a 0x1c5438f800f0dde))) (q (q (w 0xdc38985950e32 0xde2ce80370822 0x1bbc02e80a71061 0x1c4c344800b001e) (w 0x1c6401b86db0566 0x11a425c8006806f 0xee2fe851905de 0x17f449985611175)) (q (w 0x3c37780370076 0xb0c3b5403b8e3e 0x6ac1c687a68087 0x1ac04d846b018a) (w 0x16e422480a70ed6 0x11242d085b300ee 0x265433889210e46 0x1c6c02e85730086)))) (q (q (q (w 0x3c37785fd0e02 0xdc28c87150016 0x1a2401d87130e3e 0x1c7c01b817d0db6) (w 0x2e1df800f0dde 0x10b40df400f87f2 0x15cc06f828d1376 0xdc00080c6806f)) (q (w 0x19e2000c6830a9a 0xde3428683006e 0xee072804f0611 0x1a021c12f0ff1) (w 0x18aa003c43f086a 0x432029c27f0522 0x834100818b00a2 0x7b418440518bae))) (q (q (w 0x207414889fa80b3 0x15dc2d18997007a 0x1f60a1860c80cf 0x50c5048a4d0965) (w 0x20e08a85950a32 0x28c17a80fd0415 0x69c10e408f83e2 0x8fc12d811c8123)) (q (w 0x69c2cc81870286 0x82c13e820e812f 0x28e00d868e8137 0x8ea055c0b90e91) (w 0x2c39240af8276 0xa442788666816b 0x265c39b40b78ef6 0x42437540b989be)))))) (q (q (q (q (q (w 0x15cc020894e817b 0x8aa020c2830ef6 0x7c416c8119005a 0x1e9c23a88c4805b) (w 0x168c22b842711ce 0x168c09087ee817f 0x6b40d5886c818f 0x168c3bd888f03be)) (q (w 0x1bbc00486da8197 0x1c044808281ab 0x1e0a183dd0236 0xbea041c3f90e65) (w 0x6ec39640898376 0x37e21583a681af 0x38e228831708f9 0x3740e4837d004d))) (q (q (w 0xa1c3bd8573098a 0x724249802681bb 0x1dec26280ff0ae6 0x1a040538256804f) (w 0x45453d845300fa 0x1c01b407d8502 0x1a3400d869b00a2 0x1dec09c800b0806)) (q (w 0x15e400040078502 0x1dec34986850d06 0x16cc1f1400183e2 0x5e44de84b90062) (w 0x1c34080010bfa 0x2c05184030d1a 0x4e434d807d0d3a 0x454140877b094a)))) (q (q (q (w 0xa1c05f876e8003 0x1a4c342877b0ae6 0x3640b88066800f 0x1c34180550cda) (w 0x85401985b90cf2 0x12142d1814d0faa 0x1a140518005042e 0x15cc0008691022a)) (q (w 0x29ec14084530ef6 0x1a040b4818c800f 0x1c2d18075090a 0x114c34482170146) (w 0x434886930d0a 0x1dec2b9828114f6 0x23242158174800f 0x246c071817105fe))) (q (q (w 0x1a0c14380db0b9e 0x1453d86930d0a 0x2c10b80010d22 0xa043bd80070d3a) (w 0x14e4276806e8063 0x2ec15683b30cf2 0x5e40c58311007e 0x165401980310bfa)) (q (w 0x6c53d8001022a 0x1c34e800b042e 0x1e9a01bc2810ef6 0x1ac0b883b701c6) (w 0x194c187866d019e 0x17f40bc89bd055a 0x1fc09986790062 0x121408180370d02))))) (q (q (q (q (w 0x28c00d8005042e 0x29ec003869d0016 0x1a1408a80010d22 0x1a5c3bd82810d26) (w 0x141409681d28003 0x128c319834b01a6 0x2dc06586130c42 0x20ec34980ff0232)) (q (w 0x42628a7b08b2 0x151c0ea40058ef6 0x3fc07a802f000a 0x37434980270522) (w 0x15cc22985b9098a 0x85c2d18a7b0002 0x26aa002c77b0502 0x9401c815d01b2))) (q (q (w 0x265c029863d000a 0x1a142b985d7042a 0x3fc08c83e90d26 0x1314013829101ba) (w 0xa0410b800114f6 0x6435340058ef6 0x11f42de81d7076a 0x3641db817108f2)) (q (w 0x17f4329866d08aa 0x89401980050d3a 0x9dc07f86970d26 0xa4c33c80dd0d06) (w 0x453d84c5004e 0x163bd8281042e 0x26f42fe88670615 0xe2434887610d3a)))) (q (q (q (w 0x1a0c002868102a6 0x167401380dd04ee 0x85c34b86930ae6 0x63bd80010502) (w 0x1a5c00080a30d11 0x1e2002c7870003 0x1e342877b05aa 0x1c4a00cc4070001)) (q (w 0x1bbc39282cf146e 0x6400580050312 0x6405a401b8ef6 0x100400040258ef6) (w 0x1fc200dc01b005f 0x5e4022812705be 0x9431f8001009e 0x6c00080570312))) (q (q (w 0x404886da8037 0x1422980190036 0x1e00386f08063 0x1c8c00380310049) (w 0x1e0128019094a 0x16ec377808902fd 0x143428025000e 0x1a52002c77b0032)) (q (w 0x61c04b81b9009a 0x6436d81430e3e 0x100400080050036 0x69411c40058002) (w 0x1c92003c1a70076 0x1dec0028019003a 0x643b086da8037 0xc60e68228804b))))))) (q (q (q (q (q (q (w 0xde00d80190c49 0x6c00c83ad0ddd 0x5fa01dc0010f0e 0x1bbc06b801b0d0a) (w 0x3243bd80190076 0x643bd803b0e46 0x1438c403b8002 0x1c354403f8032)) (q (w 0x272416187d50022 0x114c31f81790032 0x1dec00080370ae6 0x1e1c01d803f0036) (w 0x2439140078002 0x7401b803b000e 0x163bd80050032 0xbc00280190e25))) (q (q (w 0x1e8404d8012800b 0xbd41b780fd03c6 0x1a142b980a908a6 0x7c43bd802f01ae) (w 0x91a003c00505ba 0x263bd8573005a 0x3141f983970319 0x8f430788cd044e)) (q (w 0x2e4004836f0c56 0xb743ea89c908a6 0x2a423980770d0a 0x263bd800503e2) (w 0x4600c802f0e25 0x1d8c1a583990fdd 0x10c16782f50bbe 0x4400384530082)))) (q (q (q (w 0x2c002872505ba 0x6400087870db6 0x2439240078ef6 0x43c380070022) (w 0x1dec00c86db0016 0x31c25380f8800f 0x5c403687a702aa 0x85434280d9007a)) (q (w 0x15cc22985b9132e 0x1dec00885a3000a 0x1c940bf87868013 0x4342871b0016) (w 0x352009c77b0032 0x4c3918007044a 0x6e3bd80190016 0xf2418483d90a65))) (q (q (w 0x934005872503da 0x1dec00c80130dde 0x7600d8001000e 0x39400e80090ce9) (w 0x265c35482c30a1e 0x134c3c387d51392 0x1bbc38d800b0e4a 0x1c7c00d80010026)) (q (w 0x763bd80110032 0x9dc07280590ce9 0x9c35482c30012 0x1e1c38b87d51392) (w 0x1c94002871f003a 0x934008871b0016 0x1dec00c80130dde 0x1e00d8001000e))))) (q (q (q (q (w 0x23c04d818302ed 0xb3c078832b023e 0x10ec1b782f504ae 0x114c51b80a9021e) (w 0x15cc16e80110c6e 0x2ac06b84bd0d0a 0x2d400280070986 0x1dec01780190e46)) (q (w 0x405e878703e2 0x42004c77b005e 0x2c3928009004a 0x131438b877b0032) (w 0x1dec00c8005000e 0x16bc1f385d28013 0x231c4b581970402 0x10ec497832b023e))) (q (q (w 0x131431b8771021e 0x64391804b0b02 0x2424383eb0b32 0x14261802f0156) (w 0x4400384bd0ef6 0x554066806c8027 0xcd43f783f3079e 0x9042dc850f0962)) (q (w 0x8544cb84870b32 0x1c9438c85a308a6 0x130c25e86850ae6 0x140098009000e) (w 0x443bd80190016 0x6438b80010f0e 0x1dec0028007098a 0x16203808c8003)))) (q (q (q (w 0x1e000825911d9 0x1e32004c37702ad 0xc12008c00100ba 0x6a40b680870326) (w 0x1a22009c0010282 0x6600080050366 0x6e0ec804d0249 0x20200ec0050e3d)) (q (w 0x443444025800a 0x143774011800a 0x1a2c02e86f0804f 0x57c150402d8002) (w 0x251400d82a3008e 0x91403881850876 0x30a00dc00100ca 0x146c39284531286))) (q (q (w 0x2c00c800d0036 0x360008025000a 0x8bc00cca3709cd 0x130c00c401b859e) (w 0x1c8c16784d30036 0x1436d80051286 0x14005800d0e4a 0x18dc391400d804a)) (q (w 0x1b6c39280051286 0x140058025001a 0x1a744a18216801b 0x14005800d0d02) (w 0x440028721004a 0x11fc2268008801b 0x18a004c8c108f2 0x360068011800a)))))) (q (q (q (q (q (w 0x86200cc0010405 0x404540258002 0xde000809c805f 0x1e9201dc0010af9) (w 0x4119403d8002 0x10600081f8807f 0x9ba021c00103f5 0x414a40458002)) (q (w 0x12e000829a808f 0xa82027c001053d 0x415f40518002 0x15600082a880a7) (w 0xb8202cc0010581 0x418040678002 0x1b6000831a80d7 0x1ca037c0010461))) (q (q (w 0x408340718002 0x1d6000814a80e7 0x7a011c0010045 0x415e401f8002) (w 0x1e6000824880ef 0x48a03ec0010129 0x4032407f8002 0x176000805c80cb)) (q (w 0x642040c0010365 0x403440878002 0x22e000811080d3 0x42a046c0010351) (w 0x4079408f8002 0x256000816e8123 0x24a04bc001035d 0x40fb40938002)))) (q (q (q (w 0x16e000805a8137 0x82042c0010109 0x405940218002 0x28e0008234813b) (w 0x17a03dc00100f5 0x400b405f8002 0x3400287148003 0x11c0db8180801b)) (q (w 0x180400387c5127e 0x5e1fe800c800f 0x5c002800b0421 0x5c002833a802f) (w 0x3600286db001a 0x1c8200bc0430301 0x6140094043816a 0x1438f868900ee))) (q (q (w 0x23404a809100ca 0x5fc38a4013801a 0x1c041f482fb008f 0xff4002807b0e4a) (w 0x19600287230e3e 0x18c406f80091065 0x122c38a84570396 0x231446e85a30e02)) (q (w 0x3b401180050e32 0xbec1fe8013001a 0x1c84032804307d2 0x10a004c3ff000a) (w 0x1a14002871b02fe 0x4e002806313a2 0x1a2438f8079000d 0x4c00680050e46))))) (q (q (q (q (w 0x144318042800f 0x44003800906ae 0x1400f86ee800f 0x143908007001a) (w 0x1e0038026800b 0x14003824f0039 0x1a4c0bf4005801a 0x1e34283fb0d06)) (q (w 0x1a1400380c10de1 0x1c9c1fd868c800f 0x11c3774007800e 0x1e34280070e36) (w 0xfc01b808b0031 0xbc05880708013 0x23404e800903b2 0x362cd803f0082))) (q (q (w 0x1e22008c08b0049 0xdc008401380ba 0x4c003401183b2 0x4603780108027) (w 0x1c17880130059 0x1bbc1678030800f 0x1a62009c00708a6 0x15200ec029080e)) (q (w 0x61c0688021002e 0x8e4d68006802f 0x1f9445b810509ed 0xcd41ac832300e6) (w 0x1874311865b026a 0x15c32386270766 0x4dc4d9847d022a 0x114c25f848501c6)))) (q (q (q (w 0x15c407686370112 0x2f403386a90bfe 0x9600283e90052 0x8fc00c808b0d29) (w 0x1a40a1859900ee 0x20402080250156 0x85c05e83190052 0x146c01e868507d2)) (q (w 0x643bb86988033 0x79a00cc023000e 0x15409d81a1022a 0x20437080258082) (w 0x190c07d4027800a 0x5342dc89e90072 0x20ec16484df0a22 0x114c25f84850482))) (q (q (w 0x1c5a016c56f0b46 0x1d04357868f004e 0x114c4dd8685005a 0x2140ec4027800a) (w 0xb603485990146 0x2043718057002d 0x25ba00bc081004a 0x1ac40208143009e)) (q (w 0xb437340258d46 0x1f401280170e8a 0x114c4dd85bb007e 0x22c0f440178102) (w 0x16640c3823f0d2a 0x20402087190286 0x5e00b871f0db6 0x10404680330475))))))))) (q (q (q (q (q (w 0x1a4434081430b32 0x5e2e48027002e 0x114c09d81e50471 0x1640f540258102) (w 0x154036826b0472 0x12c05680250302 0xfc03e80a3012e 0x1a6439080410102)) (q (w 0x1c00c80170dd2 0x14400840178046 0x66046813b0282 0x146a00bc779002d) (w 0x2aa00ec007003a 0x424009801b0996 0x1c5c262871f00ce 0x1c8400b83e90e46))) (q (q (w 0x14003801d0dde 0x1c6c38080610d52 0x1c00e80170dde 0xaa009c01d0d12) (w 0x168c2dc82150396 0x2e407684530ade 0x1dec003c685000e 0x6e0098017054a)) (q (w 0x6c37780070e41 0x1014003c0170026 0x1a62003c00700c6 0x7c02f4013842e) (w 0x8c02e82f10d32 0x1e4e88779000e 0x1034003401794f2 0x540ac4007802e)))) (q (q (q (w 0x18bc00189670202 0x1bec02e86988007 0x5e0458164802b 0x6e345800f0d39) (w 0xf9200ec0070105 0x6a007c01d001e 0x3c021401b800e 0xeea007c72f000e)) (q (w 0x1c007804313da 0x1a042038042801f 0x1aa007c007001e 0x640048733045a) (w 0x1c0468041001a 0x1c28d801b0086 0x3401480b4801b 0x209a006c0070a36))) (q (q (w 0x6603a81d900a6 0x8ec09d814100aa 0xfc019869d0b2a 0x1c020808d0012) (w 0x2640de8070803b 0xfc004801d00fa 0x76003808d0082 0x1224178800d0086)) (q (w 0x1c002800f094a 0x10417680ae8047 0x62012c595011a 0x11200cc595007e) (w 0xd43de808f02ca 0x640a0823f0476 0x10401f800900aa 0x10c0128595011a))))) (q (q (q (q (w 0x122400780230eb2 0x1400382f1094a 0x1d2c00e800a8013 0x2e00280070912) (w 0x26402680170125 0x50c4fe896f0066 0x234020800d0016 0x3c1788009000e)) (q (w 0x1d1c00087528017 0x24007800b0eb2 0x262028001800e 0x1c7a005c0070e4a) (w 0x1fc005815b0012 0x15ea000c0010076 0x43c64009800e 0xb8a000c0010d06))) (q (q (w 0x4404d80490042 0x17f4043811500b6 0x10c004800102f2 0x63bc80070c7e) (w 0x1e00380630085 0x27b4345400b880e 0x1c1fc800b0d06 0x3e00d8698801b)) (q (w 0x2862006c00d13a1 0xfcc4a88127066a 0x6c0538455027a 0x17431f80150002) (w 0x2744004800d05e2 0x246c0b888d0801b 0x9cc13d80e1076e 0x26cc32740118002)))) (q (q (q (w 0x73a00ac91b02e2 0x3a006c779001a 0x4400a400f880e 0xb440d8401188aa) (w 0x90c0018127038e 0x27c05280a10a8e 0xe4c1c783f307da 0x246c008853b072a)) (q (w 0x10411284551192 0x1a0c07681cb0002 0xa43a184c50066 0x1a3c3498013003e) (w 0x2744007800b0d32 0x342ca80070d0a 0x1de400280010012 0x70806))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h36 h42 h56 h59 h64 h79 h81 h100 h108 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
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
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2724622 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z1277 121),(R u108 (R u100 Z2258 100) 108),Z3304⟩,⟨Z476,Z1510,Z2485,(R Z3924 u12 12)⟩,⟨Z899,Z1640,Z2794,(R Z4081 u42 42)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1934 101),(R u121 Z2977 121),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1339,(R u101 Z2317 101),Z3500⟩,⟨(R u15 Z525 15),Z1532,Z2592,Z3944⟩,⟨(R Z932 u81 81),(R u101 (R u65 Z1704 65) 101),Z2841,(R Z4121 u42 42)⟩,⟨Z1128,(R Z1983 u167 167),Z3105,Z1128⟩⟩,⟨⟨(R u65 Z129 65),Z1392,Z2374,Z3645⟩,⟨Z674,Z1552,Z2651,Z4026⟩,⟨Z970,(R u100 Z1799 100),(R u57 Z2923 57),(R Z4144 u56 56)⟩,⟨(R u85 Z1171 85),(R u100 Z2049 100),(R (R Z3180 u64 64) u190 190),(R u85 Z1171 85)⟩⟩,⟨⟨Z353,Z1446,Z2411,Z3820⟩,⟨Z797,Z1580,(R u37 (R u21 Z2719 21) 37),Z4057⟩,⟨Z1017,(R u101 Z1889 101),(R u121 Z2939 121),Z1017⟩,⟨Z1221,(R u108 Z2147 108),Z3246,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1309 u28 28) u154 154),(R u108 Z2265 108),Z3316⟩,⟨Z492,Z1514,(R Z2537 u81 81),(R (R Z3929 u12 12) u42 42)⟩,⟨Z906,Z1653,Z2802,(R Z4096 u56 56)⟩,⟨(R u21 Z1080 21),(R u101 Z1939 101),(R u121 Z2981 121),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2333,Z3519⟩,⟨Z532,Z1538,(R (R Z2615 u59 59) u179 179),(R Z3950 u42 42)⟩,⟨Z941,(R u100 Z1752 100),Z2856,Z4125⟩,⟨(R u21 Z1133 21),(R u101 Z1995 101),(R u57 Z3117 57),(R u21 Z1133 21)⟩⟩,⟨⟨(R u100 Z177 100),Z1423,Z2382,Z3666⟩,⟨Z718,Z1557,(R u100 Z2676 100),Z4035⟩,⟨Z980,Z1817,(R u57 Z2927 57),Z4152⟩,⟨Z1190,(R u100 Z2056 100),Z3204,Z1190⟩⟩,⟨⟨Z405,(R u85 Z1478 85),Z2425,Z3866⟩,⟨Z818,Z1588,(R u101 (R u85 Z2745 85) 101),Z4062⟩,⟨Z1030,(R u101 Z1895 101),(R u121 Z2943 121),Z1030⟩,⟨Z1226,Z2170,Z3259,Z1226⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1314 u28 28) u154 154),(R u108 Z2272 108),Z3322⟩,⟨Z498,Z1518,(R Z2565 u178 178),(R Z3933 u12 12)⟩,⟨Z923,Z1657,Z2823,Z4102⟩,⟨(R u85 Z1103 85),(R u37 Z1960 37),(R u121 Z3036 121),(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1372,Z2358,Z3525⟩,⟨Z554,Z1542,Z2641,Z3954⟩,⟨Z946,Z1758,Z2907,Z4131⟩,⟨(R Z1154 u151 151),Z2009,(R u121 Z3138 121),(R Z1154 u151 151)⟩⟩,⟨⟨(R u100 Z183 100),Z1428,Z2387,Z3690⟩,⟨(R u15 Z779 15),(R u15 Z1561 15),Z2684,(R Z4046 u56 56)⟩,⟨(R Z988 u81 81),(R u108 (R u100 Z1858 100) 108),(R u121 Z2931 121),Z4160⟩,⟨(R Z1205 u56 56),(R u57 Z2080 57),Z3208,(R Z1205 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),(R u85 Z1490 85),(R Z2433 u79 79),Z3902⟩,⟨(R u21 (R u1 Z836 1) 21),Z1606,Z2771,Z4069⟩,⟨Z1040,(R u101 (R Z1904 u69 69) 101),(R u57 Z2948 57),Z1040⟩,⟨(R u57 Z1239 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3263,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1335,(R Z2299 u173 173),Z3412⟩,⟨Z503,Z1524,Z2588,(R Z3937 u12 12)⟩,⟨Z927,(R u37 (R u1 Z1677 1) 37),Z2837,(R Z4117 u42 42)⟩,⟨(R u85 Z1108 85),(R u37 Z1970 37),(R u121 Z3040 121),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1388,Z2367,Z3602⟩,⟨Z612,Z1546,Z2645,Z4018⟩,⟨Z962,Z1785,Z2911,Z4136⟩,⟨(R u85 Z1166 85),(R (R Z2034 u36 36) u56 56),Z3155,(R u85 Z1166 85)⟩⟩,⟨⟨Z284,Z1435,(R u15 Z2392 15),Z3756⟩,⟨(R u15 Z786 15),Z1566,Z2691,Z4052⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z1867 100),(R u121 Z2935 121),Z4166⟩,⟨Z1216,(R u121 Z2106 121),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1216⟩⟩,⟨⟨(R u65 Z450 65),Z1501,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3918 u12 12)⟩,⟨Z894,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2790,(R Z4075 u56 56)⟩,⟨(R u85 Z1060 85),(R u37 Z1910 37),(R u57 Z2955 57),(R u85 Z1060 85)⟩,⟨(R u121 Z1265 121),(R u108 (R u100 Z2251 100) 108),Z3295,(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1280 121),(R u108 (R u100 Z2260 100) 108),Z3305⟩,⟨(R (R Z481 u12 12) u42 42),Z1511,Z2488,(R Z3925 u12 12)⟩,⟨Z901,Z1646,Z2795,(R Z4082 u42 42)⟩,⟨Z1076,(R u101 Z1936 101),(R u121 Z2978 121),Z1076⟩⟩,⟨⟨(R u65 Z70 65),Z1340,(R u101 Z2320 101),Z3501⟩,⟨Z528,Z1533,Z2593,Z3945⟩,⟨(R Z933 u81 81),Z1712,Z2842,(R Z4122 u42 42)⟩,⟨Z1129,(R u101 Z1985 101),(R u57 Z3106 57),Z1129⟩⟩,⟨⟨(R u65 Z130 65),Z1393,Z2375,Z3661⟩,⟨Z701,Z1553,Z2656,Z4027⟩,⟨Z971,(R u100 Z1801 100),(R u57 Z2924 57),Z4146⟩,⟨Z1180,Z2051,(R (R Z3181 u64 64) u190 190),Z1180⟩⟩,⟨⟨Z402,(R u21 Z1449 21),Z2414,Z3823⟩,⟨Z814,Z1583,(R u37 (R u21 Z2720 21) 37),Z4058⟩,⟨Z1023,(R u101 Z1890 101),(R u121 Z2940 121),Z1023⟩,⟨Z1223,Z2152,Z3252,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1310 u28 28) u154 154),(R u108 (R u100 Z2266 100) 108),Z3317⟩,⟨Z495,Z1515,Z2541,(R Z3930 u12 12)⟩,⟨Z920,Z1654,Z2803,Z4098⟩,⟨(R u21 Z1081 21),(R u101 Z1941 101),(R u121 Z2982 121),(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2343,Z3521⟩,⟨Z541,Z1539,(R (R Z2616 u59 59) u179 179),Z3951⟩,⟨Z943,(R u100 Z1754 100),Z2858,Z4126⟩,⟨(R u21 Z1140 21),(R u101 Z1996 101),(R u57 Z3118 57),(R u21 Z1140 21)⟩⟩,⟨⟨(R u100 Z180 100),Z1425,Z2383,Z3668⟩,⟨Z723,Z1558,(R u100 Z2679 100),Z4037⟩,⟨Z982,(R u108 (R u100 Z1846 100) 108),(R u57 Z2928 57),Z4153⟩,⟨Z1193,Z2057,Z3205,Z1193⟩⟩,⟨⟨(R u1 Z408 1),(R u85 Z1481 85),(R Z2430 u79 79),Z3868⟩,⟨Z820,Z1592,(R u101 (R u85 Z2746 85) 101),Z4063⟩,⟨Z1036,(R u101 Z1896 101),(R u121 Z2944 121),Z1036⟩,⟨Z1227,Z2188,Z3260,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1325,(R u37 Z2278 37),Z3325⟩,⟨Z499,Z1519,(R Z2567 u178 178),(R Z3934 u12 12)⟩,⟨Z924,Z1658,Z2824,(R Z4114 u42 42)⟩,⟨(R u85 Z1104 85),(R u37 Z1961 37),(R u121 Z3037 121),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1375,Z2361,Z3545⟩,⟨Z558,Z1543,Z2642,Z3955⟩,⟨Z954,Z1763,Z2908,Z4132⟩,⟨(R u85 Z1156 85),Z2011,(R u121 Z3143 121),(R u85 Z1156 85)⟩⟩,⟨⟨(R u100 Z185 100),Z1431,Z2388,Z3694⟩,⟨(R u15 Z780 15),Z1562,(R u100 Z2685 100),Z4047⟩,⟨Z989,(R u108 (R u100 Z1859 100) 108),(R u121 Z2932 121),(R Z4162 u56 56)⟩,⟨(R Z1206 u56 56),(R u121 Z2096 121),Z3209,(R Z1206 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),(R u85 Z1493 85),Z2435,Z3903⟩,⟨(R u21 (R u1 Z842 1) 21),Z1609,Z2773,Z4070⟩,⟨Z1041,(R u37 Z1906 37),(R u57 Z2950 57),Z1041⟩,⟨(R u57 Z1242 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3292,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1336,(R u101 Z2304 101),Z3488⟩,⟨Z504,Z1527,Z2589,(R Z3938 u12 12)⟩,⟨Z928,(R u101 (R u65 Z1692 65) 101),Z2838,(R Z4118 u42 42)⟩,⟨(R u85 Z1109 85),(R u37 Z1971 37),(R u121 Z3041 121),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1389,Z2369,Z3613⟩,⟨(R (R Z666 u69 69) u79 79),Z1547,Z2646,Z4019⟩,⟨Z967,(R Z1788 u36 36),(R u57 Z2915 57),(R Z4137 u56 56)⟩,⟨(R u85 Z1167 85),(R u100 Z2043 100),Z3158,(R u85 Z1167 85)⟩⟩,⟨⟨Z287,Z1437,Z2394,Z3810⟩,⟨(R u15 Z787 15),(R u15 Z1569 15),(R u100 Z2692 100),(R Z4054 u42 42)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1873 37),(R u121 Z2936 121),Z4167⟩,⟨Z1217,(R u121 Z2109 121),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1217⟩⟩,⟨⟨Z455,Z1504,(R (R Z2459 u64 64) u176 176),(R Z3920 u12 12)⟩,⟨Z896,(R (R Z1630 u64 64) u160 160),Z2791,Z4076⟩,⟨(R u85 Z1062 85),(R u37 Z1911 37),(R u121 Z2974 121),(R u85 Z1062 85)⟩,⟨(R u121 Z1268 121),(R u108 Z2253 108),Z3298,(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1288,(R u108 (R u100 Z2263 100) 108),Z3306⟩,⟨Z488,Z1512,(R u57 Z2490 57),(R Z3926 u12 12)⟩,⟨Z902,Z1649,Z2796,Z4084⟩,⟨(R u21 Z1077 21),(R u101 Z1937 101),(R u121 Z2979 121),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1341,Z2329,Z3506⟩,⟨(R u15 Z530 15),Z1536,Z2594,Z3946⟩,⟨(R Z934 u81 81),(R (R Z1734 u36 36) u42 42),Z2849,(R Z4123 u42 42)⟩,⟨(R u21 Z1130 21),(R u101 Z1986 101),(R u57 Z3111 57),(R u21 Z1130 21)⟩⟩,⟨⟨Z141,Z1421,Z2376,Z3663⟩,⟨Z710,Z1554,Z2662,Z4033⟩,⟨Z972,Z1808,(R u57 Z2925 57),(R Z4150 u56 56)⟩,⟨Z1182,Z2053,(R (R Z3182 u64 64) u190 190),Z1182⟩⟩,⟨⟨Z403,(R u21 Z1452 21),Z2416,Z3825⟩,⟨Z815,Z1584,(R u101 (R u85 Z2736 85) 101),Z4059⟩,⟨Z1026,(R u101 Z1891 101),(R u121 Z2941 121),Z1026⟩,⟨Z1224,(R u108 Z2156 108),Z3257,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1311 u28 28) u154 154),(R u108 (R u100 Z2267 100) 108),Z3318⟩,⟨Z496,Z1516,(R Z2562 u178 178),(R Z3931 u12 12)⟩,⟨Z921,Z1655,Z2804,Z4100⟩,⟨(R u21 Z1083 21),Z1958,(R u121 Z3026 121),(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2345,Z3522⟩,⟨Z546,Z1540,(R (R Z2618 u59 59) u179 179),Z3952⟩,⟨Z944,Z1755,Z2889,Z4127⟩,⟨(R u21 Z1142 21),(R u101 Z1998 101),(R u121 Z3132 121),(R u21 Z1142 21)⟩⟩,⟨⟨Z181,Z1426,Z2385,Z3670⟩,⟨(R u15 Z730 15),(R u15 Z1559 15),Z2680,(R Z4039 u42 42)⟩,⟨(R Z983 u81 81),(R u100 Z1851 100),(R (R (R u57 Z2929 57) u59 59) u185 185),(R Z4155 u56 56)⟩,⟨Z1196,Z2064,Z3206,Z1196⟩⟩,⟨⟨(R u1 Z420 1),(R u85 Z1482 85),(R Z2431 u79 79),(R Z3895 u12 12)⟩,⟨Z822,Z1597,Z2753,Z4064⟩,⟨Z1037,(R u101 Z1898 101),(R u121 Z2945 121),Z1037⟩,⟨Z1228,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3261,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1328,(R u37 Z2281 37),Z3327⟩,⟨Z501,Z1520,Z2580,(R Z3935 u12 12)⟩,⟨Z925,(R u37 (R u1 Z1666 1) 37),(R Z2829 u56 56),(R Z4115 u42 42)⟩,⟨(R u85 Z1106 85),(R u37 Z1962 37),(R u121 Z3038 121),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1381,Z2362,Z3560⟩,⟨(R Z560 u79 79),Z1544,Z2643,Z3960⟩,⟨Z957,Z1765,Z2909,Z4133⟩,⟨(R u85 Z1157 85),Z2020,(R u121 Z3144 121),(R u85 Z1157 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1432,(R u15 Z2389 15),Z3696⟩,⟨(R u15 Z781 15),(R u15 Z1563 15),Z2686,Z4049⟩,⟨Z990,(R u108 (R u100 Z1861 100) 108),(R u121 Z2933 121),(R Z4163 u56 56)⟩,⟨Z1213,(R u121 Z2100 121),Z3210,Z1213⟩⟩,⟨⟨(R u65 Z443 65),Z1496,Z2439,(R Z3907 u42 42)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1614,(R Z2776 u56 56),Z4071⟩,⟨(R u21 Z1052 21),(R u37 Z1907 37),(R u57 Z2951 57),(R u21 Z1052 21)⟩,⟨(R u57 Z1245 57),Z2222,Z3293,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1337,(R u101 Z2310 101),Z3491⟩,⟨Z505,Z1529,Z2590,(R Z3939 u12 12)⟩,⟨Z929,(R u101 (R u65 Z1698 65) 101),Z2839,(R Z4119 u42 42)⟩,⟨(R u85 Z1111 85),(R u37 Z1972 37),Z3052,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1390,Z2372,Z3635⟩,⟨(R (R Z670 u69 69) u79 79),Z1549,Z2647,(R Z4023 u42 42)⟩,⟨Z968,(R u100 Z1797 100),(R u57 Z2916 57),Z4140⟩,⟨(R u85 Z1168 85),Z2045,Z3178,(R u85 Z1168 85)⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z1444,Z2399,Z3816⟩,⟨Z792,Z1571,(R u37 (R u21 Z2710 21) 37),Z4055⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1879 37),(R u121 Z2937 121),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1218,Z2112,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1218⟩⟩,⟨⟨Z459,Z1506,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3922 u12 12)⟩,⟨Z897,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2792,Z4077⟩,⟨(R u85 Z1064 85),(R u37 Z1913 37),(R u121 Z2975 121),(R u85 Z1064 85)⟩,⟨(R u121 Z1271 121),(R u108 (R u100 Z2254 100) 108),Z3299,(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1294,(R u108 (R u100 Z2264 100) 108),Z3308⟩,⟨Z491,Z1513,(R u121 Z2516 121),(R Z3927 u12 12)⟩,⟨Z904,Z1650,Z2797,Z4086⟩,⟨(R u21 Z1078 21),(R u101 Z1938 101),(R u121 Z2980 121),(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1358,Z2332,Z3517⟩,⟨(R u15 Z531 15),Z1537,Z2613,Z3948⟩,⟨Z936,(R u100 Z1750 100),Z2850,Z4124⟩,⟨(R u21 Z1131 21),(R u101 Z1987 101),(R u57 Z3112 57),(R u21 Z1131 21)⟩⟩,⟨⟨Z175,Z1422,Z2377,Z3665⟩,⟨Z712,(R u15 Z1556 15),Z2674,Z4034⟩,⟨Z979,Z1811,(R u57 Z2926 57),Z4151⟩,⟨Z1187,(R u100 Z2054 100),(R (R Z3184 u64 64) u190 190),Z1187⟩⟩,⟨⟨Z404,(R u85 Z1475 85),Z2420,Z3854⟩,⟨Z817,Z1586,(R u101 (R u85 Z2742 85) 101),(R Z4061 u56 56)⟩,⟨Z1029,(R u101 Z1892 101),(R u121 Z2942 121),Z1029⟩,⟨Z1225,Z2168,Z3258,Z1225⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R Z1312 u28 28) u154 154),(R u108 (R u100 Z2269 100) 108),Z3321⟩,⟨Z497,Z1517,(R Z2563 u178 178),(R Z3932 u12 12)⟩,⟨Z922,Z1656,Z2806,Z4101⟩,⟨(R u21 Z1085 21),(R u37 Z1959 37),(R u121 Z3029 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2354 u42 42),Z3524⟩,⟨Z548,Z1541,(R (R Z2619 u59 59) u179 179),Z3953⟩,⟨Z945,Z1757,Z2906,Z4130⟩,⟨(R u21 Z1144 21),(R u101 Z2000 101),(R u121 Z3137 121),(R u21 Z1144 21)⟩⟩,⟨⟨(R u100 Z182 100),Z1427,(R u15 Z2386 15),Z3689⟩,⟨Z777,Z1560,(R u100 Z2683 100),Z4041⟩,⟨(R Z985 u81 81),(R u108 (R u100 Z1855 100) 108),(R u121 Z2930 121),Z4158⟩,⟨Z1199,(R u57 Z2076 57),Z3207,Z1199⟩⟩,⟨⟨(R u65 Z434 65),(R u85 Z1488 85),(R Z2432 u79 79),Z3896⟩,⟨(R Z825 u79 79),(R Z1603 u79 79),Z2770,(R Z4068 u42 42)⟩,⟨Z1039,(R u101 Z1901 101),(R u57 Z2947 57),Z1039⟩,⟨Z1235,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3262,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1331,(R u37 Z2284 37),Z3328⟩,⟨Z502,Z1521,Z2586,(R (R Z3936 u12 12) u56 56)⟩,⟨Z926,(R u37 (R u1 Z1672 1) 37),(R Z2830 u56 56),(R Z4116 u42 42)⟩,⟨(R u85 Z1107 85),(R u37 Z1969 37),(R u121 Z3039 121),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1384,Z2365,Z3598⟩,⟨(R u108 Z598 108),Z1545,Z2644,(R Z3995 u42 42)⟩,⟨Z959,Z1782,Z2910,Z4135⟩,⟨(R u85 Z1159 85),Z2026,(R u121 Z3150 121),(R u85 Z1159 85)⟩⟩,⟨⟨(R u100 Z187 100),Z1434,Z2390,Z3746⟩,⟨(R u15 Z785 15),(R u15 Z1565 15),(R u100 Z2689 100),Z4050⟩,⟨(R (R Z1011 u28 28) u148 148),(R u108 (R u100 Z1862 100) 108),(R u121 Z2934 121),(R Z4164 u56 56)⟩,⟨Z1215,(R u121 Z2102 121),Z3211,Z1215⟩⟩,⟨⟨(R u65 Z447 65),Z1500,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3909⟩,⟨Z883,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2777 u56 56),Z4072⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),(R u57 Z2953 57),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1256,(R u108 Z2250 108),Z3294,Z1256⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1338,(R u101 Z2311 101),Z3495⟩,⟨Z512,Z1530,Z2591,Z3943⟩,⟨(R Z930 u81 81),(R u101 (R u65 Z1703 65) 101),Z2840,(R (R Z4120 u42 42) u56 56)⟩,⟨(R u85 Z1112 85),(R u37 Z1974 37),Z3100,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1391,Z2373,Z3641⟩,⟨Z671,Z1550,Z2649,Z4024⟩,⟨Z969,(R u100 Z1798 100),(R u57 Z2918 57),Z4141⟩,⟨(R u85 Z1170 85),Z2047,(R (R Z3179 u64 64) u190 190),(R u85 Z1170 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1445,(R u15 Z2401 15),Z3817⟩,⟨Z793,(R u15 Z1572 15),(R u37 (R u21 Z2716 21) 37),Z4056⟩,⟨Z1016,(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121),Z1016⟩,⟨Z1219,(R u108 Z2144 108),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1219⟩⟩,⟨⟨Z465,Z1507,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3923 u12 12)⟩,⟨Z898,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2793,Z4078⟩,⟨(R u85 Z1066 85),(R u101 Z1933 101),(R u121 Z2976 121),(R u85 Z1066 85)⟩,⟨(R u121 Z1274 121),(R u108 (R u100 Z2257 100) 108),Z3300,(R u121 Z1274 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
