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
private def s2728370 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16040714383) (lf 1835043) (lf 9518817198302440767492)) (node (lf 990895282651824268) (lf 4280131071041755185188) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 132504104607889) (lf 9372022478413690945710) (lf 132504104607889) (lf 132504104607889)) (node (lf 106115691405495) (lf 9445872513900345131196) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 2617319431) (lf 9003002017000365523092) (lf 17047224446) (lf 2617319431)) (node (lf 1368103) (lf 9076870068535266164902) (lf 1368103) (lf 1368103)) (node (lf 9002857885867424759972) (lf 2007267) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 581699) (lf 141304359002305) (lf 581699) (lf 581699))) (node (node (lf 11342520455) (lf 14967070875) (lf 15034138710) (lf 11342520455)) (node (lf 101716705222821) (lf 15638241449) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115288719541) (lf 8389566517) (lf 106115288719541) (lf 106115288719541)) (node (lf 15503843527) (lf 3293443) (lf 15503843527) (lf 15503843527))) (node (node (lf 117108525670533) (lf 69825364451415) (lf 117108525670533) (lf 117108525670533)) (node (lf 15906218149) (lf 132507057627309) (lf 15906218149) (lf 15906218149)) (node (lf 106115557138605) (lf 2039929) (lf 106115557138605) (lf 106115557138605)) (node (lf 1053962173398220994) (lf 3178845) (lf 1053962173398220994) (lf 1053962173398220994)))) (node (node (node (lf 1597575) (lf 16174948557) (lf 15033860148) (lf 1597575)) (node (lf 29140078370853) (lf 8707908163813707907236) (lf 29140078370853) (lf 29140078370853)) (node (lf 12282405043) (lf 9445818464107209818288) (lf 12282405043) (lf 12282405043)) (node (lf 140200686117039) (lf 69826438225983) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 4765048839) (lf 47834259308566) (lf 1835075) (lf 4765048839)) (node (lf 56628540137479) (lf 66527500754985) (lf 56628540137479) (lf 56628540137479)) (node (lf 9002857885867424645268) (lf 2023635) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728707) (lf 141304224751857) (lf 1728707) (lf 1728707))) (node (node (lf 918828891648401540) (lf 139103053766869) (lf 15436873830) (lf 918828891648401540)) (node (lf 8560118009301034107016) (lf 876643) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115288703145) (lf 16980549861) (lf 106115288703145) (lf 106115288703145)) (node (lf 8486466157489704943750) (lf 3211559) (lf 8486466157489704943750) (lf 8486466157489704943750))) (node (node (lf 3691175955) (lf 140202833862875) (lf 3691175955) (lf 3691175955)) (node (lf 4228259887) (lf 1957999) (lf 4228259887) (lf 4228259887)) (node (lf 139101174472877) (lf 17114833147) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315628109) (lf 3252619) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 2483101701) (lf 16174948497) (lf 14228570166) (lf 2483101701)) (node (lf 125906229469349) (lf 1892455) (lf 125906229469349) (lf 125906229469349)) (node (lf 12282388627) (lf 1007699) (lf 12282388627) (lf 12282388627)) (node (lf 106115557171377) (lf 9445881521099734106334) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 10134610055) (lf 1761493) (lf 15302557796) (lf 10134610055)) (node (lf 127005875314855) (lf 16175145191) (lf 127005875314855) (lf 127005875314855)) (node (lf 30239925518358) (lf 2056371) (lf 30239925518358) (lf 30239925518358)) (node (lf 15369674949) (lf 141304224686273) (lf 15369674949) (lf 15369674949))) (node (node (lf 1543675923) (lf 123709890863261) (lf 16644833400) (lf 1543675923)) (node (lf 128655344124076) (lf 2056427) (lf 128655344124076) (lf 128655344124076)) (node (lf 1548349) (lf 16443547829) (lf 1548349) (lf 1548349)) (node (lf 1044949476048404616) (lf 3260715) (lf 1044949476048404616) (lf 1044949476048404616))) (node (node (lf 3691175943) (lf 1144036915530088654) (lf 3691175943) (lf 3691175943)) (node (lf 16040468655) (lf 132507192058063) (lf 16040468655) (lf 16040468655)) (node (lf 139100905906333) (lf 17114816699) (lf 139100905906333) (lf 139100905906333)) (node (lf 8707854109071898083468) (lf 1835152) (lf 8707854109071898083468) (lf 8707854109071898083468)))) (node (node (node (lf 11074183301) (lf 5839151123) (lf 1736896) (lf 11074183301)) (node (lf 125906229436549) (lf 9076870068535266394310) (lf 125906229436549) (lf 125906229436549)) (node (lf 522450545680990228) (lf 679987) (lf 522450545680990228) (lf 522450545680990228)) (node (lf 1153027620231151792) (lf 9445881518900173848766) (lf 1153027620231151792) (lf 1153027620231151792))) (node (node (lf 1122313) (lf 2040021) (lf 1966292) (lf 1122313)) (node (lf 1384489) (lf 15638257833) (lf 1384489) (lf 1384489)) (node (lf 9076653869361651925142) (lf 8389599349) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 125908377182341) (lf 3162371) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 3556941843) (lf 139103053717661) (lf 16912449643) (lf 3556941843)) (node (lf 11879686309) (lf 132507057823949) (lf 11879686309) (lf 11879686309)) (node (lf 106115557187765) (lf 17114783975) (lf 106115557187765) (lf 106115557187765)) (node (lf 1794253) (lf 3342661) (lf 1794253) (lf 1794253))) (node (node (lf 117657878806662) (lf 15504023779) (lf 117657878806662) (lf 117657878806662)) (node (lf 132504104607919) (lf 132507191861423) (lf 132504104607919) (lf 132504104607919)) (node (lf 8523341883) (lf 563017031416119356) (lf 8523341883) (lf 8523341883)) (node (lf 16040730831) (lf 1736860) (lf 16040730831) (lf 16040730831))))) (node (node (node (node (lf 1106053) (lf 15101206735) (lf 14228455464) (lf 1106053)) (node (lf 778303) (lf 130307497435301) (lf 778303) (lf 778303)) (node (lf 1466419) (lf 9445818464107210014928) (lf 1466419) (lf 1466419)) (node (lf 140200686117051) (lf 9445872513900345000124) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 4764803079) (lf 1761367) (lf 1736771) (lf 4764803079)) (node (lf 56628003282983) (lf 9076870067985174806694) (lf 56628003282983) (lf 56628003282983)) (node (lf 9002857885867424759956) (lf 2007251) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 680003) (lf 141304358904033) (lf 680003) (lf 680003))) (node (node (lf 9731907717) (lf 1810525) (lf 125358687682646) (lf 9731907717)) (node (lf 128105521160357) (lf 136905372803241) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115288719529) (lf 7852564533) (lf 106115288719529) (lf 106115288719529)) (node (lf 13893165191) (lf 3326211) (lf 13893165191) (lf 13893165191))) (node (node (lf 117110136348821) (lf 6376087639) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906349229) (lf 139104127590605) (lf 15906349229) (lf 15906349229)) (node (lf 106115557138589) (lf 9445854497302812360888) (lf 106115557138589) (lf 106115557138589)) (node (lf 1679437) (lf 3318163) (lf 1679437) (lf 1679437)))) (node (node (node (lf 1597587) (lf 132506252353741) (lf 136351522422836) (lf 1597587)) (node (lf 29139809902597) (lf 9003056068993060733092) (lf 29139809902597) (lf 29139809902597)) (node (lf 12550840499) (lf 9445818464106941382832) (lf 12550840499) (lf 12550840499)) (node (lf 140200551866551) (lf 69827176546398) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 10134560903) (lf 51682885550102) (lf 1835203) (lf 10134560903)) (node (lf 88859811084653856798556166) (lf 66527500738601) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1499191) (lf 2023603) (lf 1499191) (lf 1499191)) (node (lf 1613893) (lf 141304224751841) (lf 1613893) (lf 1613893))) (node (node (lf 113261375774854) (lf 121510733455517) (lf 1835115) (lf 113261375774854)) (node (lf 10994736881380318609442) (lf 1007723) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 1116994424628740264) (lf 16980549845) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1712325) (lf 3309863) (lf 1712325) (lf 1712325))) (node (node (lf 5838659603) (lf 140202833862863) (lf 5838659603) (lf 5838659603)) (node (lf 4228243495) (lf 69826438291503) (lf 4228243495) (lf 4228243495)) (node (lf 139101174472861) (lf 16980599003) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906513101) (lf 3187075) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 4630683653) (lf 132506252353681) (lf 117659958689846) (lf 4630683653)) (node (lf 125905424130181) (lf 56631493189671) (lf 125905424130181) (lf 125905424130181)) (node (lf 1482805) (lf 1007667) (lf 1482805) (lf 1482805)) (node (lf 141300197695665) (lf 9445881521099734106302) (lf 141300197695665) (lf 141300197695665))) (node (node (lf 13355835527) (lf 1843415) (lf 15436775526) (lf 13355835527)) (node (lf 127005875364007) (lf 132506789404841) (lf 127005875364007) (lf 127005875364007)) (node (lf 34088551759894) (lf 1859795) (lf 34088551759894) (lf 34088551759894)) (node (lf 14295801989) (lf 141304224555201) (lf 14295801989) (lf 14295801989))) (node (node (lf 10134659219) (lf 139103322218653) (lf 16913268860) (lf 10134659219)) (node (lf 4094042157) (lf 1941613) (lf 4094042157) (lf 4094042157)) (node (lf 68723570860085) (lf 16443416757) (lf 68723570860085) (lf 68723570860085)) (node (lf 12175328519692063703106) (lf 3309867) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 5838659591) (lf 1153045214564942032) (lf 5838659591) (lf 5838659591)) (node (lf 16040452263) (lf 132507192058031) (lf 16040452263) (lf 16040452263)) (node (lf 1564735) (lf 16846119099) (lf 1564735) (lf 1564735)) (node (lf 6375989319) (lf 12215091254) (lf 6375989319) (lf 6375989319)))) (node (node (node (lf 13221798021) (lf 14698586323) (lf 14362869846) (lf 13221798021)) (node (lf 810742502202318980) (lf 9076870068535266394278) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 522446697188851732) (lf 549502932790951986) (lf 522446697188851732) (lf 522446697188851732)) (node (lf 1153027620231119024) (lf 9408965512754617893054) (lf 1153027620231119024) (lf 1153027620231119024))) (node (node (lf 2751537159) (lf 2040033) (lf 16644735096) (lf 2751537159)) (node (lf 22542605918217) (lf 136905372803301) (lf 22542605918217) (lf 22542605918217)) (node (lf 9076626847213796245654) (lf 8121131109) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1630279) (lf 3187075) (lf 1630279) (lf 1630279))) (node (node (lf 3556941829) (lf 139103053652125) (lf 16644964472) (lf 3556941829)) (node (lf 15906250925) (lf 132507057823917) (lf 15906250925) (lf 15906250925)) (node (lf 106115557187741) (lf 17114783959) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925325) (lf 3342663) (lf 1925325) (lf 1925325))) (node (node (lf 1476558856) (lf 1876069) (lf 1476558856) (lf 1476558856)) (node (lf 106114751766697) (lf 140203773452495) (lf 106114751766697) (lf 106114751766697)) (node (lf 4228309039) (lf 563017031415988284) (lf 4228309039) (lf 4228309039)) (node (lf 14966972615) (lf 1835164) (lf 14966972615) (lf 14966972615))))) (node (node (node (node (lf 1204357) (lf 16174948559) (lf 15033761832) (lf 1204357)) (node (lf 319523) (lf 9003074085041039229124) (lf 319523) (lf 319523)) (node (lf 3691421747) (lf 9445818464107210014896) (lf 3691421747) (lf 3691421747)) (node (lf 106115691372719) (lf 9445872513899808129212) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 2617434119) (lf 51682885648454) (lf 1736899) (lf 2617434119)) (node (lf 56628540153895) (lf 66527500755045) (lf 56628540153895) (lf 56628540153895)) (node (lf 9002839869819446395028) (lf 2056439) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1614019) (lf 141304358904001) (lf 1614019) (lf 1614019))) (node (node (lf 11342520453) (lf 191321265094732) (lf 138552827412566) (lf 11342520453)) (node (lf 8560081976655523119240) (lf 16175145129) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 136902151184567) (lf 16980582645) (lf 136902151184567) (lf 136902151184567)) (node (lf 15503777927) (lf 3350935) (lf 15503777927) (lf 15503777927))) (node (node (lf 117110136283269) (lf 69825364418639) (lf 117110136283269) (lf 117110136283269)) (node (lf 15906218125) (lf 8855504637150434525356) (lf 15906218125) (lf 15906218125)) (node (lf 139101174472885) (lf 8523849851) (lf 139101174472885) (lf 139101174472885)) (node (lf 6241755205) (lf 3285391) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 106662426886276) (lf 16175079633) (lf 12886392886) (lf 106662426886276)) (node (lf 55528894308389) (lf 9003074083391570215076) (lf 55528894308389) (lf 55528894308389)) (node (lf 12148170899) (lf 9445818463007429755056) (lf 12148170899) (lf 12148170899)) (node (lf 140200551833775) (lf 69827176546366) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 11208302727) (lf 9076798001593970114710) (lf 14363033686) (lf 11208302727)) (node (lf 100617059377319) (lf 132506789404901) (lf 100617059377319) (lf 100617059377319)) (node (lf 34088551858214) (lf 2056419) (lf 34088551858214) (lf 34088551858214)) (node (lf 1459208065340948484) (lf 141304224751809) (lf 1459208065340948484) (lf 1459208065340948484))) (node (node (lf 936845489248256136) (lf 139103322218709) (lf 1925344) (lf 936845489248256136)) (node (lf 1433773) (lf 1941739) (lf 1433773) (lf 1433773)) (node (lf 4228358203) (lf 16980549813) (lf 4228358203) (lf 4228358203)) (node (lf 1908933) (lf 3195179) (lf 1908933) (lf 1908933))) (node (node (lf 450583) (lf 140202699612375) (lf 450583) (lf 450583)) (node (lf 7449600047) (lf 13503516619794991923246) (lf 7449600047) (lf 7449600047)) (node (lf 139100905971885) (lf 16980598971) (lf 139100905971885) (lf 139100905971885)) (node (lf 15906480325) (lf 3219847) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 11074084997) (lf 1728595) (lf 15033876534) (lf 11074084997)) (node (lf 125906229502117) (lf 495453140528414758) (lf 125906229502117) (lf 125906229502117)) (node (lf 270245118056103956) (lf 811091) (lf 270245118056103956) (lf 270245118056103956)) (node (lf 9445602264933595545776) (lf 9445881521099733975230) (lf 9445602264933595545776) (lf 9445602264933595545776))) (node (node (lf 11208417415) (lf 1843413) (lf 1736811) (lf 11208417415)) (node (lf 127005338427527) (lf 16712016103) (lf 127005338427527) (lf 127005338427527)) (node (lf 7010591510958326464662) (lf 1859763) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369543813) (lf 141303956250817) (lf 15369543813) (lf 15369543813))) (node (node (lf 10403111059) (lf 139103053717709) (lf 17047486590) (lf 10403111059)) (node (lf 4094009381) (lf 68726792429613) (lf 4094009381) (lf 4094009381)) (node (lf 68723570810925) (lf 16712130791) (lf 68723570810925) (lf 68723570810925)) (node (lf 1695949) (lf 3326251) (lf 1695949) (lf 1695949))) (node (node (lf 5838921751) (lf 1859683) (lf 5838921751) (lf 5838921751)) (node (lf 16040452239) (lf 140203907735759) (lf 16040452239) (lf 16040452239)) (node (lf 4228341815) (lf 2072701) (lf 4228341815) (lf 4228341815)) (node (lf 7449731143) (lf 1573020) (lf 7449731143) (lf 7449731143)))) (node (node (node (lf 7231862348606289805445) (lf 14295916691) (lf 1835200) (lf 7231862348606289805445)) (node (lf 1026915284316102788) (lf 8781695141208057757862) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 522450545680875540) (lf 2023669) (lf 522450545680875540) (lf 522450545680875540)) (node (lf 1153027620096901296) (lf 141304359002353) (lf 1153027620096901296) (lf 1153027620096901296))) (node (node (lf 2751537157) (lf 14967087323) (lf 16913170556) (lf 2751537157)) (node (lf 468400752277372964) (lf 16175145189) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 9076653869361651826838) (lf 8121131061) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 56630687883271) (lf 3227907) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 117108525670547) (lf 9298167940976811278492) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992677) (lf 139104396091597) (lf 12684992677) (lf 12684992677)) (node (lf 139101174472891) (lf 17114783927) (lf 139101174472891) (lf 139101174472891)) (node (lf 1695939) (lf 3162443) (lf 1695939) (lf 1695939))) (node (node (lf 990878240020267148) (lf 4280131071041755430948) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 132504104607917) (lf 140203773452463) (lf 132504104607917) (lf 132504104607917)) (node (lf 8523341879) (lf 563013732344234044) (lf 8523341879) (lf 8523341879)) (node (lf 16040714439) (lf 17046929534) (lf 16040714439) (lf 16040714439))))) (node (node (node (node (lf 1597573) (lf 132506252353743) (lf 14228553780) (lf 1597573)) (node (lf 1351717) (lf 9003074085041039229092) (lf 1351717) (lf 1351717)) (node (lf 3557187603) (lf 8892402629997261095088) (lf 3557187603) (lf 3557187603)) (node (lf 140200686117047) (lf 9445872510601273245884) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 4764917767) (lf 51682885648406) (lf 14362001475) (lf 4764917767)) (node (lf 56627600613383) (lf 57731273498665) (lf 56627600613383) (lf 56627600613383)) (node (lf 9002857884217955877012) (lf 2023651) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1630403) (lf 141304358772929) (lf 1630403) (lf 1630403))) (node (node (lf 112710479126669) (lf 139103322218715) (lf 15302656100) (lf 112710479126669)) (node (lf 8560118009301034123400) (lf 909419) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 136901614297257) (lf 16712114405) (lf 136901614297257) (lf 136901614297257)) (node (lf 127008023109831) (lf 3178761) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1237015) (lf 8523604055) (lf 1237015) (lf 1237015)) (node (lf 1433647) (lf 9298226494919463764140) (lf 1433647) (lf 1433647)) (node (lf 106115557073053) (lf 8389615675) (lf 106115557073053) (lf 106115557073053)) (node (lf 7315497029) (lf 3342703) (lf 7315497029) (lf 7315497029)))) (node (node (node (lf 1409359877) (lf 15101206673) (lf 12214362166) (lf 1409359877)) (node (lf 55528894341157) (lf 9003074085041038983332) (lf 55528894341157) (lf 55528894341157)) (node (lf 12550856883) (lf 958515) (lf 12550856883) (lf 12550856883)) (node (lf 141300197744817) (lf 69827176415294) (lf 141300197744817) (lf 141300197744817))) (node (node (lf 13355786375) (lf 15101255893) (lf 1835220) (lf 13355786375)) (node (lf 100616656707719) (lf 15638257893) (lf 100616656707719) (lf 100616656707719)) (node (lf 34088551858198) (lf 2056403) (lf 34088551858198) (lf 34088551858198)) (node (lf 15369609413) (lf 141304224686305) (lf 15369609413) (lf 15369609413))) (node (node (lf 936845489248239752) (lf 139103322218701) (lf 1966304) (lf 936845489248239752)) (node (lf 1532077) (lf 1958123) (lf 1532077) (lf 1532077)) (node (lf 4094124083) (lf 16443547861) (lf 4094124083) (lf 4094124083)) (node (lf 1613961) (lf 3244331) (lf 1613961) (lf 1613961))) (node (node (lf 712727) (lf 140202699579599) (lf 712727) (lf 712727)) (node (lf 12819243183) (lf 140203907735783) (lf 12819243183) (lf 12819243183)) (node (lf 139100905971869) (lf 17114816731) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906480269) (lf 1736848) (lf 15906480269) (lf 15906480269)))) (node (node (node (lf 11074117765) (lf 6107619411) (lf 136351656640566) (lf 11074117765)) (node (lf 125905692565637) (lf 468430992672604198) (lf 125905692565637) (lf 125905692565637)) (node (lf 522450545680990244) (lf 811059) (lf 522450545680990244) (lf 522450545680990244)) (node (lf 1153027620231151800) (lf 9445881521099197104318) (lf 1153027620231151800) (lf 1153027620231151800))) (node (node (lf 13356032135) (lf 16711950549) (lf 1925332) (lf 13356032135)) (node (lf 819750800968704134) (lf 136904835915945) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 9076653869361651925158) (lf 9224480056518695862450) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 125908377247941) (lf 141303419248833) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 1220629) (lf 121510330736797) (lf 1966315) (lf 1220629)) (node (lf 7315234853) (lf 139104396091621) (lf 7315234853) (lf 7315234853)) (node (lf 1423205656064114732) (lf 16712130743) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1679555) (lf 3277117) (lf 1679555) (lf 1679555))) (node (node (lf 5838921751) (lf 6913040483) (lf 5838921751) (lf 5838921751)) (node (lf 106114751783081) (lf 140203907735727) (lf 106114751783081) (lf 106114751783081)) (node (lf 69823216705591) (lf 563017031416119388) (lf 69823216705591) (lf 69823216705591)) (node (lf 14966989007) (lf 1597596) (lf 14966989007) (lf 14966989007)))) (node (node (node (lf 1543577607) (lf 14295916693) (lf 16644571256) (lf 1543577607)) (node (lf 1026919682631049348) (lf 9076843046387410583718) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99517816152213) (lf 2056437) (lf 99517816152213) (lf 99517816152213)) (node (lf 565315) (lf 141304359002337) (lf 565315) (lf 565315))) (node (node (lf 1188972292462395396) (lf 16846135515) (lf 17047388286) (lf 1188972292462395396)) (node (lf 468396903785332744) (lf 132506789388457) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 9076653868811560468630) (lf 8389566565) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12027736546106338197510) (lf 3252619) (lf 12027736546106338197510) (lf 12027736546106338197510))) (node (node (lf 117110136283283) (lf 1826911) (lf 117110136283283) (lf 117110136283283)) (node (lf 11611185293) (lf 139104396091565) (lf 11611185293) (lf 11611185293)) (node (lf 139100906021021) (lf 16577781943) (lf 139100906021021) (lf 139100906021021)) (node (lf 1794255) (lf 3293515) (lf 1794255) (lf 1794255))) (node (node (lf 990895282651873428) (lf 4280113054993776934948) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 132504104607913) (lf 9372026984762365821102) (lf 132504104607913) (lf 132504104607913)) (node (lf 8523341871) (lf 9445872513900345131228) (lf 8523341871) (lf 8523341871)) (node (lf 16040845519) (lf 1736739) (lf 16040845519) (lf 16040845519))))))
set_option maxRecDepth 65536 in
private def p2728370 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4d609a832b0279 0xe3a09ec1090271 0x624068445d86ca 0xc441c741838306) (w 0xe1c18f838488bf 0xa5c18b8130863f 0xa24190828e870b 0xcac19a829a8513)) (q (w 0xca41978390851f 0xe1e18c82268657 0x1dc230c105025d 0xd2c1b4837e88c7) (w 0x10f416b843088cb 0xe841c144678872 0xda41c1446986d2 0x5941a6846888d7))) (q (q (w 0xc46188838a88db 0x111a235c39f08d5 0x3ec068446f854a 0x11c607f819c81f7) (w 0x452239c1050235 0x10ea08ac11d061e 0x101a08ec3450696 0xf7a187c34d0696)) (q (w 0x32c0e983d307c6 0xd340b2838287bf 0x32c1e283d488eb 0x4e61ae813887ab) (w 0xe0a23bc31704fd 0x34223cc16f069a 0xcf4239447b86da 0x11f606c80d088e7)))) (q (q (q (w 0x96e12d82dd063d 0x4d223fc1110019 0x62c0684481815a 0x120e169831e8317) (w 0x4ea1e9c3d30195 0x2c41af81c508fe 0x11fe22f8226838b 0x121616280ff018d)) (q (w 0xe42243c1b10515 0xfa41de448986d2 0x45a1f4c001079e 0x414096448b820a) (w 0x57c0b880d0825b 0xf0e1e283c282bf 0x65a1e2c10f01a1 0xdc4068448d8302))) (q (q (w 0xefc1de800086e3 0xc2c0f582e6877b 0x79c1bb43bf860a 0xfa61f480ca891f) (w 0xe6a1e7c3cf0195 0x564068449182e6 0x37606e812282b3 0x2249c06d0265)) (q (w 0xdc21dcc3bb0772 0xda41c9437185a2 0x125608281308777 0x125e11483190261) (w 0x562189c31306f5 0x8ec217415982c2 0x10e224cc23906f7 0x9f224dc44f046e))))) (q (q (q (q (w 0x127e08d849d862e 0x128618581eb0609 0xe0419880d90241 0xc03c44a381b6) (w 0x8dc2084005800a 0x56c0b380d080f3 0x42c04e812082b7 0x3e40cd40cf819e)) (q (w 0x6740c2815a894b 0x56c24644a78336 0x129c07e80f901a2 0x19e033813a891b) (w 0x129e1ae8187026d 0xe0205bc035016d 0x3bc23e44a985ae 0xbe017829e88fb))) (q (q (w 0x48c094810b08f9 0xcd40924129833a 0x834185447d8642 0xf0c00044ab857a) (w 0x62e0c6818a8787 0x4f206ec0dd0249 0xe4a09ec18706ba 0x8d421d418d86e2)) (q (w 0x5a40ae80d0895b 0xe361b2838c895f 0xe641ca82f706e1 0x58407e819c86e3) (w 0xcc4166838082c3 0x5940cb81230252 0xe5c19283988253 0xe5e133845c864b)))) (q (q (q (w 0x722180c2cf0601 0xb3c17f41c9834e 0xb9616682e4859f 0x4f2166c2cd05cd) (w 0x214055413d8282 0x2ae0d081be810b 0xbb20d6c19f0359 0xd3c24341bf858e)) (q (w 0x5b60b684a285cf 0x20e2c1a70389 0xf3406540018782 0x32e1e880ca85db) (w 0x74e1f583dd03a5 0x32a176c3ed05d9 0xf8c00040cb87ca 0x7760ee800c8003))) (q (q (w 0x320d4c1a90019 0x69c00641a5834a 0x75e0eb800c834f 0x3217fc4250019) (w 0xfdc00643998856 0x2e00581e0801b 0x782003c00703c1 0xd340b640098012)) (q (w 0x786046849e82db 0x45a1e0c08d0501 0xf361a1808d08ee 0xa7e058835f053d) (w 0x462071c0e30705 0x62c09c43d1820a 0xacc17783048273 0x66e0c2819a87bb)))))) (q (q (q (q (q (w 0x4821f1c1ab0441 0x344067810b0032 0x6740cb816d01de 0x36c23d40cf8252) (w 0xfa206dc31f0706 0x33a051c0a3014e 0xef2053c165069a 0x4ba034c07100d2)) (q (w 0x8c421f407180da 0x6b41e183d8819f 0x48a009c19f0026 0xa5a085c1090282) (w 0x9dc13e4027804e 0x9401341218676 0x4a6177830a804f 0x5b60f281e90501))) (q (q (w 0x49e09383310705 0x67e16582c70715 0xc92093c34d024d 0x6c0d241ad85de) (w 0x2ee05d813083d3 0x1222140c06d0261 0xf9c0df434d85ea 0xbcc059829a87b3)) (q (w 0xe940c183708167 0x3e40c1818c87cb 0x42a0c6c3a501fa 0x42e1a9816300c6) (w 0x63415882ef0941 0xe020b1c3a505de 0x240f4438186da 0x3f407c80d083d3)))) (q (q (q (w 0xfae1b2838a81f3 0x403480a90261 0x4da034c3d3079e 0xd741dd43ed815a) (w 0x109616b837e87ef 0x6361ac82ef0319 0xc32017c02d005d 0x60c0cb442b85b2)) (q (w 0x11f4145445d82c2 0xd561aa836288ef 0x11ee0b5825908d1 0x68423ec0750451) (w 0x52423844878346 0x108c118842688e3 0x70414c4423890e 0xd641778390884f))) (q (q (w 0xbd41358324893f 0x12c6070809a8947 0xe0a259c16b063d 0xa0c11044b582d6) (w 0x5f408280708507 0x10961a4842480e3 0xe0225bc0ff0619 0xd24254438185ae)) (q (w 0x11ee1a5847a8953 0x7de0fb81f90649 0xc12207c423081d 0x12c414241f983f2) (w 0xc1619183330516 0xc8e126839f08c9 0xd3209dc0b10275 0x37c04d434d84d6))))) (q (q (q (q (w 0x108e1c3813081bf 0x24003800b05fd 0x11c03e44b1886e 0x3c4167404784a2) (w 0x3c607b80fa80fb 0xa6207bc35f026d 0x6c04d40fb86b2 0x5ac1d8831e859f)) (q (w 0xfde0c583f68973 0x12ee03a8387025d 0x55408b80d706f9 0xfb60c283ec86fb) (w 0xffe200823507fd 0xeea188c311044d 0xc921ddc2ef06b2 0x1292192c2e904be))) (q (q (w 0x11740b081590306 0xd3c0d8822082b3 0x43e087813682c3 0xb920c1c1510905) (w 0xeea200c1ef01ca 0xd241c043bb873a 0xf061a183c08703 0x58a090c2a50241)) (q (w 0xe940ac416386b2 0x7861a181e082b3 0xa7614e83270541 0x58a150c33d07a1) (w 0xd0c13f416383b6 0xa0a0edc277011a 0xe0c18f8127065e 0xa0e031816f04b2)))) (q (q (q (w 0xbe40f4c00b03d1 0x30c06081cb0616 0x6c0f6809d05ca 0x384110812301a2) (w 0xcbc198836d06d6 0x11e4093831f05a2 0xd2c12c806302de 0xc7c20080808037)) (q (w 0x30e19e81188183 0x534028802707d1 0x2f408d811701d2 0x294082812d0262) (w 0x34c08b402787fe 0x2940828027017a 0x9c007811a804f 0x3e095840f020a))) (q (q (w 0xd8a013c39f0911 0x4c2028c357028e 0xb0c02840bd814a 0x3a6106827281a7) (w 0x89a08cc07500f5 0x1d4211406b80d6 0x3c407f84568247 0x99c0be847e81e3)) (q (w 0x944139407780ee 0x99c18841278416 0x98c113412d80de 0xf6c055414780de) (w 0x98413283de8157 0xffc051416f87fe 0x5f61ff83b88147 0xef20f6c3ff0785))))))) (q (q (q (q (q (q (w 0xffc000420b87fe 0x9861ff83d28003 0xf3a131c3ff07a9 0xffc176426587fe) (w 0x32e1ff80ca8587 0x4a168c3ff07bd 0xffc034401387fe 0x34e1d480d280d3)) (q (w 0xb9600083cb0109 0x36607080d9060d 0xfe01f817d078d 0xe62069c34501a5) (w 0x113400580070012 0x4c418b829481c3 0x74c1f0824482fb 0x91604b828883a7))) (q (q (w 0x4d409c80ad0789 0x4d60c5839a815b 0x88209cc35f0275 0x89a09dc35300ca) (w 0xa6a176c26700de 0x2942494317855a 0xd1605281228663 0x11321cdc0590025)) (q (w 0xe2409943a9846a 0xa760dd829c8713 0xdda055c1ed0155 0x1d424b41ed86ca) (w 0xa1c167828486ef 0xee610c831a859f 0x10da132c2eb04c9 0xd941bc42eb8752)))) (q (q (q (w 0x2341a181168753 0x16c02c80688687 0xd9c0a98378877b 0x8c010849682a7) (w 0x94c259402180ea 0x84c18443678766 0x9dc00780be8427 0x27c062400f811a)) (q (w 0xec039807a813f 0x1ce0fa83ea8077 0x3020fac029017d 0x3a61d9825301d2) (w 0x32e0ab80cb07ad 0x122074c16b01d1 0xdac101820f000e 0x9cc04080e505c6))) (q (q (w 0xd9c0b583490706 0x12617583b304a6 0x55e16b82bd0619 0x80e16582c90635) (w 0xab4177827901f5 0xfcc0b5840c841f 0xb2617583f684e7 0x7d20c5c2eb0315)) (q (w 0x7c05f40238046 0x7e0118229004a 0x8e1d783b10839 0xc5a00bc01701bd) (w 0x961ac827905de 0x37e1ae81870729 0xa120fac32d0509 0x342156c279055a))))) (q (q (q (q (w 0xbac1df40d185d6 0x57e175815e8597 0x12ba0adc2eb02b5 0xbac00342e385d6) (w 0x29e17580a6800f 0x2206dc2eb01b5 0xbac005400985d6 0xc5e17583e48017)) (q (w 0x56207cc2eb01f1 0xbac0c6415985d6 0xc6e175848c831b 0x4d20f4c2eb03d1) (w 0xbac056413585d6 0xe9c1d2844e815b 0xafc1a8847685d7 0x62c1b843958122))) (q (q (w 0x604078437186ba 0x66a1d3c19d032e 0xe9c0ae82e301e2 0x9fe13b827e8337) (w 0x7240fd81fd0721 0x2b60c580ac8393 0x1c00580090019 0x834162830a801b)) (q (w 0x6060c080d0874f 0xae409c8335053d 0x6060c281808273 0xc6a1dfc0d7022d) (w 0xd240fa431b876e 0x7d621282bf05ae 0x3a209cc1c50271 0xbcc14d40498092)))) (q (q (q (w 0xbec1ac802681d3 0xb640d78288804f 0x59c17b82ca838b 0xc9c145429b82b6) (w 0x63c087431d863a 0x82418640f181e2 0xe40dd81d0821f 0xd1e1a38362831f)) (q (w 0xd8e129815f08d5 0x652065c0d50195 0x50c07f82df0302 0x36e07780da8787) (w 0x782077c16b08d1 0xc2a0c1c1150306 0x26414543c585e2 0x8141864099836a))) (q (q (w 0xdac07c81af03d2 0x111a0dac287050a 0x6d20f4c4050556 0xd242548381065a) (w 0x55a0dac2bd05ae 0x6d42234157841a 0x8141e241b5889e 0xb7e16f80d08517)) (q (w 0xcb41b680b3063e 0xbc421340b38706 0x5c417b82c885e3 0xbf4164415f82be) (w 0xdfc19682ce82e3 0xbf60448116859f 0xd320e2c2bd0389 0xa9c0ed434d873e)))))) (q (q (q (q (q (w 0xa0e1a8828283b7 0x2620f6c33903d9 0xebc0ab409986a2 0xbc615882f082af) (w 0x4d20a3c217028d 0x684055413586ba 0x66e0a1819a8157 0xdf20afc39d02bd)) (q (w 0x64c07841a18682 0x85e1d883c281e3 0x6a14dc3a50535 0x5ac14d401b8506) (w 0xc7c1b682de8507 0x70c0e8429b8706 0x1014154844885bf 0xe06237844886fb))) (q (q (w 0xc8619683210705 0x10ea0c1c08d0305 0x126c22d437b86f6 0xf1611c837a8787) (w 0x10641d6814506a9 0x47415a82390822 0x101c11b8408856b 0x10ec11a8450846f)) (q (w 0x2ca15ac2b506ab 0x1192059c35f0562 0x38e1a5836901c6 0x11521d6c23508a9) (w 0x10721cec3af073a 0xaac0f043af846a 0x8a40f980aa83c3 0x2ae18c8107070e)))) (q (q (q (w 0x12c2114c2350829 0xa1a123c247049e 0xd2413c82af08ce 0x46c043808d0862) (w 0x1bc03d803d0156 0x101c201833d0076 0xb9a127c29106ea 0x111c143c279055e)) (q (w 0x2ac08d8087011a 0xec148807b007a 0x1014204833d00de 0x93c11a82b5049e) (w 0x36c0ce403d856a 0xadc02840ab832e 0x1f603e80c480a3 0xf422880d30785))) (q (q (w 0x105c11c841081a7 0xeac02840d381a6 0x105a028c11d095a 0xf4069805100f2) (w 0x93412983f880a3 0x21c0fe807c80f3 0xcd4147811b053e 0x10fa03ec0b10206)) (q (w 0x1140d340d3846a 0x44403e829f005e 0x5c2017c35f066a 0x9341cf836301c6) (w 0xba414e822a80fb 0x1f4210812d04ce 0x2c420c806f07ea 0x106203ec41d007a))))) (q (q (q (q (w 0xf203ec07d0696 0x66a03ec07d0572 0x19c03d40db8766 0x3c40638039005e) (w 0xcf40cd83b10742 0x10240a180b106be 0xf403e82b901b6 0x8d4208402f80a2)) (q (w 0xbe0178415007b 0x5cc151833501ed 0xc4422f81bb05d2 0x1461af82270456) (w 0xf2410c82030585 0x3540a6808505ca 0xa8407580110042 0xcf423181310232))) (q (q (w 0x4ac207810508e6 0x8d4204402180ea 0x2ec0104067880e 0x19c03a810508e6) (w 0xbe01782910232 0xbc1e2407d86aa 0x2c0d2402f80fa 0x2e0dc81b70012)) (q (w 0x14203ec3af0831 0x2c40a1806f04ce 0x8d422740518452 0x52c12c80aa810b) (w 0xfea055c3f304e6 0x96405940b1846a 0x2141a580b102d6 0x1f402880ab00fa)))) (q (q (q (w 0xabc06040518696 0x7ec0ff829905e2 0x20412081ef0962 0xd9c024832100fe) (w 0x10bc1fc816b00f2 0x15c028841106be 0x113a017c07d005e 0x1f401783b10766)) (q (w 0xdec11c802f80ee 0x10e2017c02f06c2 0x9a40064049810a 0xc8c24f834d05ba) (w 0xff41fd836906b2 0x11ec20e400d873a 0x124006823508aa 0x57c12d400d805e))) (q (q (w 0x9a425d84b10822 0x127c1a6817304be 0x10bc1b483590776 0xe74006843f07f2) (w 0xd0a006c02f0092 0x111c169808d093a 0xf8a017c42506fe 0xd2c0c183cd00ae)) (q (w 0x1f613183d880a3 0x4e08a81070025 0x2f2034c08f00d1 0xc2a03fc075020a) (w 0x2ae16282210396 0x12d2059c1730975 0x2a05dc34b04b2 0x2e21281f506d6)))))))) (q (q (q (q (q (q (q (w 0xd2c028832f005d 0x8840d583c0805f 0xe0c18f832f05a6 0x60c02b802f02a2) (w 0x814184402f8696 0xaf4167405185f2 0x38205ec16905ae 0x2f4124825500a2)) (q (w 0xd2c0ae82e301f2 0x14613d81b505ae 0x81c18482f905c5 0x6d205ec15d01f2) (w 0xa6a060c27b02ca 0x6cc04f40c785c6 0x2ac0e781cd01e6 0x105204fc0cd0442))) (q (q (w 0xfea055c0c3020a 0x3fc04f832f0176 0x2aa04fc34b018e 0x11a417b81510592) (w 0x1052055c0c7019a 0x5ac25c821700ee 0x15c055845507f6 0xd2c2288409013e)) (q (w 0x27c0b28470813f 0x92412a80e0813f 0x9ac013400b8016 0x3e052800e804f) (w 0xfea055c1730649 0x101401780bb84b2 0xbe223833b03d2 0xbc204801b07f5)))) (q (q (q (w 0xbe158828a8037 0x107400d80c100a1 0x146052817c8037 0xf3200dc01b089d) (w 0x4e04683430026 0x3061c580ed037d 0x31e19b811f02c1 0x12da004c0090351)) (q (w 0x6c40e840d58762 0x1c00440db8582 0x2616082e6800f 0x113c11a80230035) (w 0x2ec04f401b846a 0x8c00d8361083a 0x27e11a844f046a 0x2a035c21900d5))) (q (q (w 0x8c07f80d503f2 0x113c20e82bf05ae 0x2e00d809f046a 0x10f200dc2350891) (w 0x10e2011c453046a 0x8cc216409f884a 0x3560a184808177 0xfe2071c2350859)) (q (w 0x9a406f40ed8016 0xb4c1b383f881bf 0x101c219808d0242 0x2c1d98475001a) (w 0x66c0a080a681e3 0x8dc005840a814f 0x8ec21d40f3880e 0x3c412980ec81ef))))) (q (q (q (q (w 0x8d4201843101ee 0x2f2078c3b30336 0x10e41d984a905ae 0x3c404f80f1048e) (w 0x55a04fc2350766 0xdb411a843901f2 0xd9c076409f813e 0x3dc046812105a6)) (q (w 0x66c20184310866 0x27c05380f3001a 0x8d405d82350766 0xbec0e380fa813f) (w 0x2a40de8376814f 0x83c01b80248153 0x2ee0aa82fc804b 0xd1a05ec00b085d))) (q (q (w 0xd425340ed8576 0xd60848141027a 0x3b2078c3130685 0x3b61ab8145076a) (w 0x8aa079c05905c9 0xeb421f40f98106 0x40e1d1812881f7 0x972087c2e1021d)) (q (w 0x12a088c1d503be 0x56c0cc404b81ea 0x59c17982ca81eb 0x824215411582b6) (w 0x47e16c82ac823b 0x22025c2010095 0xe9424f40098126 0x52e16d82ac828b)))) (q (q (q (w 0xe3a0abc1010331 0xe9418040c18182 0x36a0aec307061a 0x84a06dc0410386) (w 0xea20afc101076e 0xe940d641698672 0x5c611a839882d7 0x52a00bc01703e1)) (q (w 0xfb20a5c34f0362 0x93412341838286 0x3560c280d4832f 0x54a06fc36f01bd) (w 0xaf408e41538682 0x2ee1a080ba823b 0x3c203ec2c700f9 0xd4406340f1867e))) (q (q (w 0x3e153800e818f 0x5e16c80170389 0x40a08fc1af023d 0x35c2454103831a) (w 0x35e19c815502d2 0x5360a7814d025d 0xe12039c1f300e5 0x3220a7c2a9014a)) (q (w 0xe9409441698126 0x61612581608253 0x66e07281ef0599 0xccc182801505cd) (w 0x1160228168833b 0x4a20b4c06f0455 0x48a0d2c0ff0566 0x40a0d5c0750712)))))) (q (q (q (q (q (w 0x19a081c20d0562 0x794247416582ca 0x6ce0058430835b 0x32a08ac1910229) (w 0x4c4097814d01d6 0x3ae0a080668197 0x43a083c1070771 0xac408a410f81fa)) (q (w 0x48402b84330102 0x100c218808d03c2 0x12ac0cd4081876e 0x13c026804b02be) (w 0x8341db81010086 0xba409640038006 0x27c00183ee8087 0xb32001c049046a))) (q (q (w 0x6640af84ab02ce 0xe5c096817305d2 0xfe421683ef0202 0x27c21e83b7087e) (w 0x37c25184b08097 0x8d41db804b030e 0xfe2025c2330092 0x404026404f824e)) (q (w 0x834018802b07de 0xfbc02383f88063 0xc40eb805500a6 0x2b41804031846a) (w 0x4e406a83a7021e 0xedc0a180ff058a 0x66c040404783aa 0x56c17b830905a6)))) (q (q (q (w 0xfe4128831b0332 0x8340c3813d00ce 0x14e1db811d013e 0x7541db8271009d) (w 0x4041f7404f83b2 0xc4023804f00a6 0xc0258233046a 0x42c1fd40038092)) (q (w 0x1104118842e8063 0xc018842e808f 0x2f4220403180ce 0x13e0f3839a8097) (w 0xde2029c1b30885 0x1561a08155077e 0x19a040c2db02b9 0x434033406380c6))) (q (q (w 0x11640058434815b 0x3560928066817b 0x19a02fc05f00cd 0xd4c033406580ca) (w 0x42e0a4806681bf 0x19a084c10900cd 0x25403340918122 0x26e089809a812b)) (q (w 0x19a086c13d00cd 0x11b403340dd81ba 0x4560ac8066821f 0x19a090c1130609) (w 0xe5403341258276 0x26604c8066824f 0x32063c0c700cd 0xd4033400d8226))))) (q (q (q (q (w 0x5e0898016806b 0x5f2033c1130339 0x10b2089c0a50356 0xc3c235412f80ee) (w 0x59421f8027032e 0x36219800d00ee 0xd6c1b7826d0721 0x10441178412804f)) (q (w 0xb6415e82848263 0x13c13f4139835e 0xa9419d827d08e6 0x38c220404f84ee) (w 0xa34072801c81c7 0x81406d401d812e 0x87400381210352 0x61204bc2bd0362))) (q (q (w 0x86c00340db80c6 0x2bc20a40e5843a 0x114043839908e6 0x107407f84850192) (w 0x92c1fd4045857a 0xfea02bc05702c2 0x1740b040af81b6 0x8441f840c98496)) (q (w 0x21c23940db846a 0xdc0a180c5082a 0xe6402081d1008a 0x92c064816100c2) (w 0x15c20e80ff01b6 0xfec11a81b1057a 0xde11a80af046a 0x18c093810b0839)))) (q (q (q (w 0xb7a022c1b1046a 0x17c0ee80418082 0x1140888161024a 0x6c404881c501c2) (w 0x8c402580db057a 0x772022c037046a 0x104058806100ba 0x2be0d882bd01b6)) (q (w 0x107407f83a50615 0x7b422a80b185ea 0xb4c05781610486 0x6c40e2828901c2) (w 0x12c22980db057a 0x2be11a80370462 0x8d406d82bd0161 0xb4c02183068163))) (q (q (w 0x1740b0824303da 0x115420e83fb01fe 0x8c402584530882 0x36c02081dd046a) (w 0x2bc04981b1057a 0xe9408e40418162 0x5bc188404381fe 0x10540bb807501ae)) (q (w 0xba40738183071a 0x10c183815d08aa 0xc9c19a841d01fe 0x78c09c811f05b2) (w 0xdc022804101c2 0x10a406d82bd069e 0x12c22984410896 0x24201bc2350462))))))) (q (q (q (q (q (q (w 0xb9c09c8009012e 0xd3c01b83330436 0x99c22a4009857a 0x1fc20a8135044a) (w 0x6ec0fd81fd0892 0x1c00e81d105e2 0x87c09080670272 0x854199821d0436)) (q (w 0x6c41a78329065e 0x8c422080db057a 0x1e11a8009080a 0x1fc1d283710829) (w 0x7040f6844908aa 0x5840e8824303f6 0xb6c04d8019002a 0x36c15e81b105a6))) (q (q (w 0x1c004841d080a 0x8c4220804b08a6 0x64c09b401d846a 0xa5c18383030142) (w 0x6040e881bb03fa 0xcd41938245002a 0xaf40d8828504ea 0x4b422a4015869e)) (q (w 0x26c06c82e905ea 0xdf403f8415002a 0xd3c00e82ad0892 0x101406d82bd0362) (w 0x8c42208009083a 0x95c1fd4015846a 0x2406d81b1002e 0x3f40404017846a)))) (q (q (q (w 0x584030809b019a 0x36c15e83fb0496 0x3840038009083a 0x7600a8235002e) (w 0x8fc0f6814508a9 0x640b08243047a 0xab40a582d30136 0x5400b80e1003a)) (q (w 0x114c0d8834f083a 0x8d400482310096 0x97c18b4015800e 0x1bc176838708aa) (w 0x110408d841d0632 0x6c414482db063a 0x114c19c8015057a 0x1c02b82310096))) (q (q (w 0xcc0e44017846a 0xe94080804d03a2 0x1bc03d841d0072 0xa5200cc3f10882) (w 0x41c051820b04ca 0x6422a836502a6 0xec00b80890116 0x112c21480db00ae)) (q (w 0xcb41be831d000e 0xa2416982e704ea 0x112422082bd0362 0x242028015050e) (w 0x8c402584530672 0xac09f4017846a 0xe640e181d1005a 0x5840c0806100ba))))) (q (q (q (q (w 0x7b41fd8243083a 0xcd418e800701b6 0xa2416d82d305ce 0x1fc20a82bd0362) (w 0x101414384490882 0x8c402584530012 0x71411a801701c2 0xe9420e4007802a)) (q (w 0x115417a818b0726 0x105400b80e1000e 0x112419682db00fe 0xa1c0e282e70512) (w 0xaf40d88015063a 0x2420282310882 0x4e40704007846a 0x107200ac32d06de))) (q (q (w 0x5e00382350062 0x6ec0e0814f0891 0xcc404183448033 0x101400c820f0892) (w 0x5c20a80750012 0x6611a82310882 0xba412f84910265 0xdf4052817d0246)) (q (w 0x7603a84050892 0x3940d380ad066d 0x47c012820f0132 0x6400a801d04f2) (w 0xaf41a78017082a 0x2411a82310882 0x2541444015800e 0x63c05f401985b6)))) (q (q (q (w 0xdf403a80a5029e 0xd6404384150892 0x36c00a831d06ba 0x2420282310882) (w 0x560d882bd046a 0x90c0b0806307f5 0xca414282d303da 0xaf40d8834f064e)) (q (w 0x114c00a8455000e 0x7611a82310096 0x1014224837d0225 0x2d4074402580ea) (w 0xdcc02f80d10732 0x7b412180c702c2 0x26416980e101ca 0xa1c08f82ad05e2))) (q (q (w 0x5c20a802504f2 0x6400a8455003a 0x12c2298009000e 0xaf40d8834f0882) (w 0x8e422882350462 0x8d42024007846a 0x32c06140098806 0x56082806d08e6)) (q (w 0xfe200bc4990959 0x1a4027401981de 0x5d40bd805900b6 0x14c23080150152) (w 0x43c00c81050692 0x1d4005800d00f2 0x34c00b80e3017a 0xdd4095840f0466)))))) (q (q (q (q (q (w 0x3611a8233025e 0x104a00ac17508c5 0x51200bc00d013e 0x38413780a7065a) (w 0xf740d282b303d6 0xbbc1d28027031a 0x8b405b82a28033 0xcac0c48187065a)) (q (w 0x9bc0e3816b028a 0x761d2835905de 0x9c00e816301c1 0x661d282ef0032) (w 0x61c20a80b30881 0xdbc0a2801904be 0x6341d2802f01c2 0x7dc070401982c6))) (q (q (w 0xdbc0c684a10252 0xbbc1ac80190726 0x2200cc2b1074a 0x3fc004401d858a) (w 0x9e0a18008804b 0x272004c10b0011 0xc6400f402b8172 0xbfa009c1170026)) (q (w 0x2ac099401f82e2 0x1ec008811a805b 0xa4c24a401180b6 0xbe18a807508fa) (w 0x1072019c12f087d 0x23400940198032 0xb54047827c8027 0x1c22740378682)))) (q (q (q (w 0x104201cc42f0702 0x55a01dc43300a2 0x27c2084041830e 0x1042006c419001a) (w 0x3d41fc40438006 0x10b417b846302e6 0x10bc10682330616 0xe94012801d0822)) (q (w 0x10ba022c4190092 0x11620c80450006 0x12402280090229 0xb401d40458832) (w 0x8cc21680750246 0x10e41d28411014a 0x11420c84330552 0x10bc20c8003085e))) (q (q (w 0x106421c842f0206 0xb4201dc231005b 0xd52022c1d30342 0x5c20d404d8932) (w 0x36006843c802f 0x10fa00bc0170889 0x146026804f805a 0xef2029c0190891)) (q (w 0x5c2204057820a 0x8c4006842e802f 0xa601480f880b3 0x12c00b800b0019) (w 0x33a005c04d00b2 0x2c011400d8076 0xcf41c380108017 0x8cc0234017809a))))) (q (q (q (q (w 0xc01e402381c6 0xf411a8418807b 0x12e11a804e807b 0x106a021c0430831) (w 0xc09840598466 0x134023807100b2 0xc00680e28007 0x6f40604003809a)) (q (w 0x98403983e70002 0x5a400b805504c6 0x8640bc817f033e 0xe5c13383190346) (w 0x6037836505da 0x82006c06f0051 0x5e026848701e6 0x464041806b007d))) (q (q (w 0x65400382828043 0xb40c382eb004e 0x11541fd8415004a 0x13400e803d083a) (w 0x12c026401d8092 0x1c01b8446804b 0x94225803900ae 0x84148802f009e)) (q (w 0x440bd800d002e 0x121c23180150502 0x4024801d020a 0x13419e800300de) (w 0x4bc02140018016 0x8c11a8223009a 0x6b40ed8446801b 0x1cc022800700fa)))) (q (q (q (w 0x5e40bf842f0176 0x4b402483870456 0x1bc1cb8267028e 0x1342258365067a) (w 0x2c011800d0852 0x13402580118002 0x3c40b68012802b 0x134155808d067a)) (q (w 0x10540a880408027 0x14c223800f0026 0xfc420e82eb000e 0x44005804908aa) (w 0x13419e8003002a 0x14400a844b0002 0x1c04240018022 0x1062003c4390007))) (q (q (w 0x406a400b8006 0x4600080ea801f 0x192009c00100bd 0x406f40158002) (w 0x760008108802f 0x372010c0010219 0x401a40238002 0x9e0008030804b)) (q (w 0x452004c0010011 0xc21740018002 0xca017c2330053 0xb60178003005a) (w 0xa4016800301ed 0x10ea014c0030822 0x9c20c402d809e 0xc21d80290006))))))))) (q (q (q (w 0x2c07680068007 0x7a001c0290006 0x11a003c013002a 0x8c015400b80ee) (w 0x5611c84508027 0x114400580270829 0x3a005c499083a 0x2a001c0030026)) (q (w 0x3607d800b801a 0x1241d780090001 0x1264005802d001a 0x2600583ac8003) (w 0x2941a280830265 0x110403a80190036 0x2400084150076 0x1072006c015089e))) (q (w 0x12007c00d004e 0x9400380030462 0x8e420f80110042 0x3c000801d002e) (w 0x14411a8009001a 0x16 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2728370 : (runProg 5 (evenMask 217) (s2728370,get4 s2728370 0) p2728370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h12 h15 h16 h28 h36 h42 h56 h59 h64 h79 h81 h100 h108 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u14 := (R u16 (R u15 (R u12 Z778 12) 15) 16)
  have u8 := (R u16 (R u15 (R u12 Z782 12) 15) 16)
  have u32 := (R u16 (R u15 (R u12 Z783 12) 15) 16)
  have u48 := (R u16 (R u15 (R u12 Z784 12) 15) 16)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728370 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 Z2000 101),(R Z3999 u48 48),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z723 u80 80),(R Z2567 u178 178),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1228,Z2858,Z1228,Z1228⟩,⟨Z1580,Z3206,Z1580,Z1580⟩⟩,⟨⟨(R u1 Z91 1),Z2168,(R Z4078 u32 32),(R u1 Z91 1)⟩,⟨Z936,Z2645,Z936,Z936⟩,⟨Z1336,(R u121 Z2932 121),Z1336,Z1336⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3294,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u100 Z177 100),(R u101 Z2317 101),(R Z4124 u48 48),(R u100 Z177 100)⟩,⟨Z1026,(R u100 Z2689 100),Z1026,Z1026⟩,⟨Z1421,(R u57 Z2953 57),Z1421,Z1421⟩,⟨(R u100 Z1797 100),Z3325,(R u100 Z1797 100),(R u100 Z1797 100)⟩⟩,⟨⟨Z503,Z2394,Z503,Z503⟩,⟨(R u85 Z1109 85),Z2795,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1537,Z3052,Z1537,Z1537⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3742,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u100 Z2049 100),(R Z4041 u48 48),(R u65 Z27 65)⟩,⟨Z894,Z2590,Z894,Z894⟩,⟨(R u121 Z1265 121),Z2909,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1588,Z3231,Z1588,Z1588⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z4085 u48 48),(R u1 Z104 1)⟩,⟨Z956,Z2656,Z956,Z956⟩,⟨Z1340,(R u121 Z2937 121),Z1340,Z1340⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3301,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R Z296 u69 69),Z2361,(R Z4134 u48 48),(R Z296 u69 69)⟩,⟨Z1041,(R u37 (R u21 Z2719 21) 37),Z1041,Z1041⟩,⟨Z1431,(R u121 Z2977 121),Z1431,Z1431⟩,⟨Z1817,Z3500,Z1817,Z1817⟩⟩,⟨⟨(R u12 Z515 12),Z2411,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u21 Z1131 21),Z2806,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1541,(R u121 Z3132 121),Z1541,Z1541⟩,⟨(R u37 Z1913 37),Z3854,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u100 Z2056 100),(R Z4054 u42 42),(R u1 Z38 1)⟩,⟨Z924,Z2594,Z924,Z924⟩,⟨(R u121 Z1277 121),(R u57 Z2924 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1643,Z3258,Z1643,Z1643⟩⟩,⟨⟨(R u65 Z125 65),(R u108 (R u100 Z2251 100) 108),(R Z4116 u42 42),(R u65 Z125 65)⟩,⟨Z971,(R u100 Z2679 100),Z971,Z971⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2941 121),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R u100 Z1752 100),Z3305,(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩,⟨⟨(R u1 Z408 1),Z2370,(R Z4138 u48 48),(R u1 Z408 1)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 (R u85 Z2746 85) 101),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1500,(R u121 Z2981 121),Z1500,Z1500⟩,⟨(R u100 Z1867 100),Z3522,(R u100 Z1867 100),(R u100 Z1867 100)⟩⟩,⟨⟨(R u12 Z520 12),(R Z2434 u79 79),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u85 Z1159 85),Z2838,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1546,(R u121 Z3144 121),Z1546,Z1546⟩,⟨Z1957,(R (R Z3909 u8 8) u48 48),Z1957,Z1957⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z2080 57),(R (R Z4068 u32 32) u42 42),(R u65 Z69 65)⟩,⟨Z929,Z2641,Z929,Z929⟩,⟨(R (R Z1311 u28 28) u154 154),(R u57 Z2928 57),(R (R Z1311 u28 28) u154 154),(R (R Z1311 u28 28) u154 154)⟩,⟨(R Z1656 u80 80),Z3262,(R Z1656 u80 80),(R Z1656 u80 80)⟩⟩,⟨⟨Z141,(R u108 (R u100 Z2263 100) 108),(R (R Z4120 u42 42) u56 56),Z141⟩,⟨Z989,(R u100 Z2683 100),Z989,Z989⟩,⟨Z1390,(R u57 Z2947 57),Z1390,Z1390⟩,⟨Z1758,Z3317,Z1758,Z1758⟩⟩,⟨⟨(R u12 Z462 12),Z2374,Z4158,(R u12 Z462 12)⟩,⟨(R u85 Z1103 85),Z2791,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1527,(R u121 Z3036 121),Z1527,Z1527⟩,⟨(R u101 Z1891 101),Z3641,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R u121 Z2516 121),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1217,Z2842,Z1217,Z1217⟩,⟨(R u15 Z1569 15),(R (R Z3180 u64 64) u190 190),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u101 Z1987 101),(R (R Z3950 u14 14) u42 42),(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u100 Z2042 100),(R Z4023 u42 42),(R u65 Z19 65)⟩,⟨(R u16 (R u15 Z734 15) 16),Z2586,(R u16 (R u15 Z734 15) 16),(R u16 (R u15 Z734 15) 16)⟩,⟨Z1235,Z2906,Z1235,Z1235⟩,⟨Z1583,Z3207,Z1583,Z1583⟩⟩,⟨⟨(R u1 Z92 1),Z2170,(R Z4081 u42 42),(R u1 Z92 1)⟩,⟨Z943,Z2646,Z943,Z943⟩,⟨Z1337,(R u121 Z2933 121),Z1337,Z1337⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3298,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u100 Z180 100),Z2329,Z4125,(R u100 Z180 100)⟩,⟨Z1030,Z2691,Z1030,Z1030⟩,⟨Z1425,(R u57 Z2955 57),Z1425,Z1425⟩,⟨(R u100 Z1798 100),Z3327,(R u100 Z1798 100),(R u100 Z1798 100)⟩⟩,⟨⟨Z504,(R u15 Z2395 15),Z504,Z504⟩,⟨(R u85 Z1111 85),Z2796,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1538,Z3100,Z1538,Z1538⟩,⟨Z1905,Z3756,Z1905,Z1905⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2051,Z4047,(R u65 Z32 65)⟩,⟨Z897,Z2591,Z897,Z897⟩,⟨(R u121 Z1268 121),Z2910,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1592,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1592,Z1592⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z4086 u48 48),(R u65 Z116 65)⟩,⟨Z959,Z2662,Z959,Z959⟩,⟨Z1341,(R u121 Z2938 121),Z1341,Z1341⟩,⟨Z1712,Z3302,Z1712,Z1712⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z2362,(R Z4135 u48 48),(R (R Z352 u69 69) u79 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 (R u21 Z2720 21) 37),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1444 u76 76),(R u121 Z2978 121),(R Z1444 u76 76),(R Z1444 u76 76)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z3505,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩⟩,⟨⟨(R u12 Z516 12),Z2416,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u21 Z1140 21),Z2824,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1542,(R u121 Z3137 121),Z1542,Z1542⟩,⟨(R u101 Z1934 101),Z3866,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2057,Z4055,(R u1 Z44 1)⟩,⟨Z925,Z2610,Z925,Z925⟩,⟨Z1288,(R u57 Z2925 57),Z1288,Z1288⟩,⟨Z1650,Z3259,Z1650,Z1650⟩⟩,⟨⟨(R u65 Z127 65),(R u108 (R u100 Z2254 100) 108),(R Z4117 u42 42),(R u65 Z127 65)⟩,⟨Z980,Z2680,Z980,Z980⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2942 121),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨(R u100 Z1753 100),Z3306,(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩,⟨⟨(R u65 Z434 65),Z2371,(R Z4139 u48 48),(R u65 Z434 65)⟩,⟨(R u21 Z1078 21),Z2753,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1507,(R u121 Z2982 121),Z1507,Z1507⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3524,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R u12 Z521 12),(R Z2485 u80 80),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u85 Z1168 85),Z2839,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1553,(R u121 Z3150 121),Z1553,Z1553⟩,⟨(R u37 Z1969 37),(R Z3945 u14 14),(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 Z2096 121),(R Z4069 u32 32),(R u65 Z71 65)⟩,⟨(R Z930 u81 81),Z2642,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1312 u28 28) u154 154),(R (R (R u57 Z2929 57) u59 59) u185 185),(R (R Z1312 u28 28) u154 154),(R (R Z1312 u28 28) u154 154)⟩,⟨(R Z1657 u80 80),Z3263,(R Z1657 u80 80),(R Z1657 u80 80)⟩⟩,⟨⟨(R u12 Z149 12),(R u108 (R u100 Z2266 100) 108),(R Z4121 u42 42),(R u12 Z149 12)⟩,⟨Z992,Z2684,Z992,Z992⟩,⟨Z1391,(R u57 Z2948 57),Z1391,Z1391⟩,⟨Z1765,Z3318,Z1765,Z1765⟩⟩,⟨⟨(R u12 Z473 12),Z2375,(R Z4162 u56 56),(R u12 Z473 12)⟩,⟨(R u85 Z1106 85),Z2792,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1529,(R u121 Z3037 121),Z1529,Z1529⟩,⟨(R u101 Z1892 101),Z3651,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2541,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z1219,Z2849,Z1219,Z1219⟩,⟨(R u15 Z1570 15),(R (R Z3181 u64 64) u190 190),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u101 Z1995 101),(R (R Z3952 u14 14) u48 48),(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u100 Z2043 100),(R Z4025 u48 48),(R u65 Z21 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2588,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u57 Z1239 57),Z2907,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1584,Z3208,Z1584,Z1584⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z4082 u42 42),(R u1 Z102 1)⟩,⟨Z945,Z2649,Z945,Z945⟩,⟨Z1338,(R u121 Z2935 121),Z1338,Z1338⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3299,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R Z2351 u14 14) u42 42) u48 48),Z4131,(R u100 Z183 100)⟩,⟨Z1038,(R u100 Z2692 100),Z1038,Z1038⟩,⟨Z1427,(R u121 Z2973 121),Z1427,Z1427⟩,⟨(R u100 Z1801 100),Z3328,(R u100 Z1801 100),(R u100 Z1801 100)⟩⟩,⟨⟨Z505,Z2399,Z505,Z505⟩,⟨(R u85 Z1112 85),Z2802,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1539,(R u57 Z3106 57),Z1539,Z1539⟩,⟨(R u37 Z1910 37),Z3823,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u100 Z2054 100),(R Z4050 u32 32),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z898,Z2592,Z898,Z898⟩,⟨(R u121 Z1271 121),Z2911,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1597,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1597,Z1597⟩⟩,⟨⟨(R u65 Z117 65),Z2222,(R Z4114 u42 42),(R u65 Z117 65)⟩,⟨Z967,Z2674,Z967,Z967⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2939 121),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R (R Z1734 u36 36) u42 42),Z3303,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩⟩,⟨⟨(R Z404 u80 80),Z2367,(R Z4136 u48 48),(R Z404 u80 80)⟩,⟨(R u85 Z1060 85),(R u101 (R u85 Z2736 85) 101),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u21 Z1449 21),(R u121 Z2979 121),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z3519,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z2420,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u21 Z1144 21),(R Z2829 u56 56),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1544,(R u121 Z3138 121),Z1544,Z1544⟩,⟨(R u101 Z1937 101),Z3868,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2064,(R Z4056 u48 48),(R u65 Z64 65)⟩,⟨Z927,(R (R Z2616 u59 59) u179 179),Z927,Z927⟩,⟨(R (R Z1309 u28 28) u154 154),(R u57 Z2926 57),(R (R Z1309 u28 28) u154 154),(R (R Z1309 u28 28) u154 154)⟩,⟨Z1654,Z3260,Z1654,Z1654⟩⟩,⟨⟨(R u65 Z128 65),(R u108 (R u100 Z2260 100) 108),(R Z4118 u42 42),(R u65 Z128 65)⟩,⟨Z981,(R u100 Z2681 100),Z981,Z981⟩,⟨Z1388,(R u121 Z2943 121),Z1388,Z1388⟩,⟨(R u100 Z1754 100),Z3308,(R u100 Z1754 100),(R u100 Z1754 100)⟩⟩,⟨⟨(R u65 Z443 65),Z2372,(R Z4140 u48 48),(R u65 Z443 65)⟩,⟨(R u21 Z1081 21),Z2771,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1518,(R u121 Z3027 121),Z1518,Z1518⟩,⟨(R u101 Z1889 101),Z3525,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u12 Z522 12),Z2488,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u85 Z1171 85),Z2840,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u15 Z1565 15),Z3158,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u37 Z1970 37),(R (R Z3946 u14 14) u32 32),(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩⟩,⟨⟨⟨Z87,(R u121 Z2100 121),(R (R Z4070 u32 32) u48 48),Z87⟩,⟨(R Z932 u81 81),Z2643,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1314 u28 28) u154 154),(R u121 Z2930 121),(R (R Z1314 u28 28) u154 154),(R (R Z1314 u28 28) u154 154)⟩,⟨(R Z1658 u80 80),Z3292,(R Z1658 u80 80),(R Z1658 u80 80)⟩⟩,⟨⟨(R u12 Z155 12),(R u101 Z2304 101),(R Z4122 u42 42),(R u12 Z155 12)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z2685 100),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨Z1392,(R u57 Z2950 57),Z1392,Z1392⟩,⟨Z1785,Z3321,Z1785,Z1785⟩⟩,⟨⟨Z492,Z2379,Z492,Z492⟩,⟨(R u85 Z1107 85),Z2793,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1530,(R u121 Z3038 121),Z1530,Z1530⟩,⟨(R u101 Z1894 101),Z3661,(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩,⟨⟨(R Z719 u80 80),(R Z2563 u178 178),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1223,Z2850,Z1223,Z1223⟩,⟨(R u15 Z1572 15),(R (R Z3184 u64 64) u190 190),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u101 Z1996 101),(R Z3960 u14 14),(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2045,(R Z4039 u42 42),(R u65 Z23 65)⟩,⟨Z883,Z2589,Z883,Z883⟩,⟨(R u57 Z1245 57),Z2908,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1586,Z3210,Z1586,Z1586⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4083,(R u1 Z103 1)⟩,⟨Z946,Z2651,Z946,Z946⟩,⟨Z1339,(R u121 Z2936 121),Z1339,Z1339⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3300,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z288,Z2358,(R Z4133 u48 48),Z288⟩,⟨Z1040,(R u37 (R u21 Z2716 21) 37),Z1040,Z1040⟩,⟨Z1429,(R u121 Z2974 121),Z1429,Z1429⟩,⟨Z1808,Z3351,Z1808,Z1808⟩⟩,⟨⟨Z512,(R u15 Z2401 15),Z512,Z512⟩,⟨Z1129,Z2804,Z1129,Z1129⟩,⟨Z1540,(R u57 Z3112 57),Z1540,Z1540⟩,⟨(R u37 Z1911 37),Z3825,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u100 Z2055 100),Z4051,(R u1 Z37 1)⟩,⟨Z901,Z2593,Z901,Z901⟩,⟨(R u121 Z1274 121),(R u57 Z2918 57),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1641,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1641,Z1641⟩⟩,⟨⟨(R u65 Z118 65),(R u108 Z2250 108),(R (R Z4115 u42 42) u48 48),(R u65 Z118 65)⟩,⟨Z970,(R u100 Z2676 100),Z970,Z970⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2940 121),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R u100 Z1750 100),Z3304,(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩,⟨⟨(R Z405 u80 80),Z2369,(R (R Z4137 u48 48) u56 56),(R Z405 u80 80)⟩,⟨(R u85 Z1062 85),(R u101 (R u85 Z2742 85) 101),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u21 Z1452 21),(R u121 Z2980 121),(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z3521,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z2425,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u85 Z1157 85),Z2837,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1545,(R u121 Z3143 121),Z1545,Z1545⟩,⟨(R u101 Z1941 101),(R (R Z3907 u8 8) u42 42),(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z2076 57),Z4062,(R u65 Z67 65)⟩,⟨Z928,(R (R Z2618 u59 59) u179 179),Z928,Z928⟩,⟨(R (R Z1310 u28 28) u154 154),(R u57 Z2927 57),(R (R Z1310 u28 28) u154 154),(R (R Z1310 u28 28) u154 154)⟩,⟨(R Z1655 u80 80),Z3261,(R Z1655 u80 80),(R Z1655 u80 80)⟩⟩,⟨⟨(R u65 Z130 65),(R u108 Z2261 108),(R Z4119 u42 42),(R u65 Z130 65)⟩,⟨(R Z983 u81 81),Z2682,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1389,(R u121 Z2945 121),Z1389,Z1389⟩,⟨Z1755,Z3310,Z1755,Z1755⟩⟩,⟨⟨Z459,Z2373,(R Z4155 u56 56),Z459⟩,⟨(R u21 Z1083 21),Z2790,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R (R Z1524 u14 14) u32 32),(R u121 Z3029 121),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u101 Z1890 101),Z3602,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨(R u15 Z531 15),(R u57 Z2490 57),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1213,Z2841,Z1213,Z1213⟩,⟨Z1566,(R (R Z3179 u64 64) u190 190),Z1566,Z1566⟩,⟨(R u101 Z1986 101),(R Z3948 u14 14),(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u108 Z2147 108),(R Z4076 u32 32),(R u1 Z90 1)⟩,⟨(R Z934 u81 81),Z2644,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1322,(R u121 Z2931 121),Z1322,Z1322⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3293,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),(R u101 Z2310 101),(R Z4123 u42 42),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2686,(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1393,(R u57 Z2951 57),Z1393,Z1393⟩,⟨(R Z1788 u36 36),Z3322,(R Z1788 u36 36),(R Z1788 u36 36)⟩⟩,⟨⟨Z495,Z2382,Z495,Z495⟩,⟨(R u85 Z1108 85),Z2794,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1536,(R u121 Z3040 121),Z1536,Z1536⟩,⟨(R u101 Z1895 101),Z3668,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R Z720 u80 80),(R Z2565 u178 178),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1226,Z2856,Z1226,Z1226⟩,⟨(R u15 Z1573 15),Z3205,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u101 Z1998 101),(R Z3995 u42 42),(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2728370 ok2728370)
