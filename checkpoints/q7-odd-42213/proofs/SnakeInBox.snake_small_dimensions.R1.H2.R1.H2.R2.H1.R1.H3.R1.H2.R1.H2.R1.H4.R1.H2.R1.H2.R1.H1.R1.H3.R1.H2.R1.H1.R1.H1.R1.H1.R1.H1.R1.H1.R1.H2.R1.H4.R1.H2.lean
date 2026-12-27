import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369446043676) (lf 57349) (lf 57349)) (lf 810742502202318980) (lf 12819292335) (lf 3080313)) (node (node (lf 84122371432581) (lf 15772057652) (lf 84122371432581) (lf 84122371432581)) (lf 90673421238059478307602444) (lf 876621) (lf 3375385)) (node (node (lf 99516071190661) (lf 136355548954736) (lf 99516071190661) (lf 99516071190661)) (lf 3691421747) (lf 761937) (lf 3522881)) (node (lf 121506572230797) (lf 9150449853405433594024) (lf 1941739) (lf 3342703))) (node (node (node (lf 1089541) (lf 12080889908) (lf 1089541) (lf 1089541)) (lf 100616656707719) (lf 141300197744817) (lf 1153060609606910140)) (node (node (lf 112710479093893) (lf 13087801408) (lf 112710479093893) (lf 112710479093893)) (lf 4228243495) (lf 7315628109) (lf 3260709)) (node (lf 100615985504407) (lf 1387141674136125476) (lf 1603336999258325028) (lf 3244363)) (node (lf 720663361889681550) (lf 12550824091) (lf 62129856897071) (lf 3473785))) (node (node (node (lf 1105927) (lf 12885426211) (lf 1105927) (lf 1105927)) (lf 1333091880732491784) (lf 1859779) (lf 17248952513)) (node (node (lf 6493974569610265067656) (lf 1925187) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941189333009) (lf 62127843385361) (lf 3260715)) (node (lf 119307280507029) (lf 1396149973036711974) (lf 16040911015) (lf 3375457)) (node (lf 88521357631641) (lf 139100906021045) (lf 62129722499121) (lf 92368640737296))) (node (node (node (lf 22541666164743) (lf 109962437656616) (lf 22541666164743) (lf 22541666164743)) (lf 876603) (lf 113812943986823) (lf 3383707)) (node (node (lf 1677893651) (lf 15301697636) (lf 1677893651) (lf 1677893651)) (lf 106114751783057) (lf 22951804950) (lf 3473719)) (node (lf 87421711769747) (lf 106115288719529) (lf 16711983305) (lf 3359079)) (node (lf 55528357437477) (lf 35738356211759) (lf 2023603) (lf 92369177608216)))) (node (node (node (node (lf 155655) (lf 10469531676) (lf 155655) (lf 155655)) (lf 56628003282983) (lf 1581121) (lf 1153058410315055288)) (node (node (lf 110512261111941) (lf 105565330604086) (lf 110512261111941) (lf 110512261111941)) (lf 15906250925) (lf 1794253) (lf 3490073)) (node (lf 1237015) (lf 3691405331) (lf 193520221159456) (lf 3342661)) (node (lf 6936696433977169445004) (lf 1531963) (lf 1941613) (lf 3457393))) (node (node (node (lf 2483200005) (lf 1597598) (lf 2483200005) (lf 2483200005)) (lf 127005875298439) (lf 9445602264933595545776) (lf 17248936127)) (node (node (lf 148437156880390) (lf 12885778496) (lf 148437156880390) (lf 148437156880390)) (lf 12819243183) (lf 14832738445) (lf 3227943)) (node (lf 711652314142883974) (lf 1387141674136010772) (lf 15906676901) (lf 3375445)) (node (lf 855771350710796430) (lf 35738222026805) (lf 16175194343) (lf 3187075))) (node (node (node (lf 2617434119) (lf 15301640227) (lf 2617434119) (lf 2617434119)) (lf 11879653541) (lf 4899512325) (lf 1157563659344281792)) (node (node (lf 7674638256168252850312) (lf 16643981379) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605737) (lf 1080978823360118984) (lf 3178801)) (node (lf 119307817394325) (lf 11437260579116744491030) (lf 16711999717) (lf 3490145)) (node (lf 106113677910169) (lf 139101174472885) (lf 1657386792661942320) (lf 9664225296))) (node (node (node (lf 40133852209157) (lf 15771959336) (lf 40133852209157) (lf 40133852209157)) (lf 1925293) (lf 44535120453701) (lf 3326217)) (node (node (lf 1946361877) (lf 16913301604) (lf 1946361877) (lf 1946361877)) (lf 106114751766673) (lf 16644776088) (lf 3277117)) (node (lf 981886983952629915) (lf 136901614297257) (lf 16712081577) (lf 3506535)) (node (lf 55528894341157) (lf 106115691405471) (lf 1728691) (lf 10201096216)))) (node (node (node (node (lf 9518817198302440767492) (lf 126454307012636) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 35738221944865) (lf 16980599003)) (node (node (lf 110512261243017) (lf 125356540198966) (lf 110512261243017) (lf 110512261243017)) (lf 12684992653) (lf 1925339) (lf 3326235)) (node (lf 1677910023) (lf 12148170899) (lf 15504023779) (lf 3375433)) (node (lf 8117414155484147122316) (lf 4228341811) (lf 13429720636300764741676) (lf 3359091))) (node (node (node (lf 10000343173) (lf 1294443) (lf 10000343173) (lf 10000343173)) (lf 1384489) (lf 9445602263833815416992) (lf 140754267521214)) (node (node (lf 96217938911367) (lf 16913006656) (lf 96217938911367) (lf 96217938911367)) (lf 11745419407) (lf 16040714383) (lf 3408169)) (node (lf 18143619751945) (lf 828761849185206420) (lf 56631493189671) (lf 3490133)) (node (lf 2214830105) (lf 35738221912093) (lf 16040911055) (lf 3309947))) (node (node (node (lf 10134560903) (lf 16107044899) (lf 10134560903) (lf 10134560903)) (lf 385069) (lf 125907571875973) (lf 3227907)) (node (node (lf 3422724115) (lf 125357748158536) (lf 3422724115) (lf 3422724115)) (lf 35737416572945) (lf 6241689621) (lf 3309875)) (node (lf 6789122479188201341064) (lf 9076653869361651925142) (lf 16175128777) (lf 3228003)) (node (lf 106113677893777) (lf 103915996946589) (lf 16175194289) (lf 9664552976))) (node (node (node (lf 40134926082057) (lf 100067638165556) (lf 40134926082057) (lf 40134926082057)) (lf 128655344124076) (lf 1477224663142154308) (lf 3490067)) (node (node (lf 3557007381) (lf 136354877866086) (lf 3557007381) (lf 3557007381)) (lf 132503030800529) (lf 1810525) (lf 3211583)) (node (lf 33537319477269) (lf 136902151184565) (lf 1117024664420122792) (lf 3244397)) (node (lf 88255274414891845003001860) (lf 12953575607) (lf 16712130743) (lf 126454038577176)))) (node (node (node (node (lf 1204359) (lf 136349911810076) (lf 1204359) (lf 1204359)) (lf 88859811120685952352403462) (lf 1441187619047604256) (lf 141304224653533)) (node (node (lf 86321394720901) (lf 131953610063926) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 6241787981) (lf 3244321)) (node (lf 10256632912558071889926) (lf 1482805) (lf 55531981545509) (lf 3490121)) (node (lf 87421577519247) (lf 12819341499) (lf 139104127590605) (lf 3375481))) (node (node (node (lf 11074117765) (lf 2064542) (lf 11074117765) (lf 11074117765)) (lf 10920688686960707141640) (lf 811075) (lf 17249050865)) (node (node (lf 82209907429028706310520840) (lf 15302418532) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 16040452239) (lf 62127843418185) (lf 3522857)) (node (lf 1261025489527685128) (lf 34638307680295) (lf 1612345298024710182) (lf 3473751)) (node (lf 2214797329) (lf 106115557187765) (lf 1974385) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 100066832859176) (lf 13355901063) (lf 13355901063)) (lf 385059) (lf 4899528711) (lf 3326211)) (node (node (lf 10403111059) (lf 131954818023496) (lf 10403111059) (lf 10403111059)) (lf 91882494582086001678942224) (lf 22817570836) (lf 3506485)) (node (lf 7969822190145161576584) (lf 106115288719541) (lf 15503794345) (lf 3391845)) (node (lf 417827) (lf 7084401006900703232156) (lf 811059) (lf 16912613392))) (node (node (node (lf 84122371432583) (lf 109963242962996) (lf 84122371432583) (lf 84122371432583)) (lf 7315267629) (lf 1477224663142137864) (lf 3277077)) (node (node (lf 99516071190675) (lf 16643981419) (lf 99516071190675) (lf 99516071190675)) (lf 8855301943827497320592) (lf 6241755165) (lf 3408193)) (node (lf 121506840682651) (lf 106115288604825) (lf 893035) (lf 3244399)) (node (lf 125906229469349) (lf 105015911309471) (lf 2039929) (lf 136349643374616))))) (node (node (node (node (node (lf 155653) (lf 98966515908636) (lf 155653) (lf 155653)) (lf 1026915284316102788) (lf 12819292319) (lf 3080313)) (node (node (lf 110510650499205) (lf 131953475846196) (lf 110510650499205) (lf 110510650499205)) (lf 11879686309) (lf 181426532745282) (lf 3408153)) (node (node (lf 99516339626117) (lf 16913399920) (lf 99516339626117) (lf 99516339626117)) (lf 3959857203) (lf 761889) (lf 3547567)) (node (lf 121506840682645) (lf 9150418326558640242840) (lf 1958123) (lf 3375473))) (node (node (node (lf 1409359877) (lf 12215107638) (lf 1409359877) (lf 1409359877)) (lf 127005875314855) (lf 141300197728433) (lf 1153060609606779068)) (node (node (lf 112711552966797) (lf 109964048269376) (lf 112711552966797) (lf 112711552966797)) (lf 7449468967) (lf 15906513101) (lf 3309861)) (node (lf 100615582834823) (lf 1387141674136125460) (lf 1603340847750348836) (lf 3260747)) (node (lf 855771900802187414) (lf 16845856923) (lf 1648379043718709350) (lf 3506553))) (node (node (node (lf 1543577607) (lf 548899) (lf 1543577607) (lf 1543577607)) (lf 11342766245) (lf 1613893) (lf 141304224751857)) (node (node (lf 7674566190327676371080) (lf 1925315) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695688745) (lf 7583965201) (lf 3309867)) (node (lf 101715094462601) (lf 1396149973036711958) (lf 131407143297191) (lf 3408225)) (node (lf 88521357631633) (lf 139100906021021) (lf 1657386792662171728) (lf 98965710602256))) (node (node (node (lf 40133852209159) (lf 125355600674856) (lf 40133852209159) (lf 40133852209159)) (lf 10994736881380318609442) (lf 127007083520135) (lf 3178761)) (node (node (lf 1946329107) (lf 15772450916) (lf 1946329107) (lf 1946329107)) (lf 132504104607919) (lf 136903761928345) (lf 3506487)) (node (lf 102815008792731) (lf 106115288719513) (lf 16711983273) (lf 3408231)) (node (lf 29139809902597) (lf 1432179870104240174) (lf 2056419) (lf 98966247473176)))) (node (node (node (node (lf 286727) (lf 13087506460) (lf 286727) (lf 286727)) (lf 30239321546759) (lf 35738356260913) (lf 2056315)) (node (node (lf 92919001391241) (lf 12214362166) (lf 92919001391241) (lf 92919001391241)) (lf 12684992677) (lf 1925325) (lf 3522841)) (node (lf 30238247673875) (lf 92484965266054652776169490) (lf 1859683) (lf 3211591)) (node (lf 8117288054694580748428) (lf 4228358203) (lf 62129722662989) (lf 3482023))) (node (node (node (lf 4630683653) (lf 13423067208) (lf 4630683653) (lf 4630683653)) (lf 1035927981531660455) (lf 9445602264933595545760) (lf 140754267586798)) (node (node (lf 87420906365063) (lf 15772155968) (lf 87420906365063) (lf 87420906365063)) (lf 11879702671) (lf 15906480269) (lf 3309863)) (node (lf 1253401) (lf 103915996881045) (lf 1062975421309026468) (lf 3391829)) (node (lf 1318945) (lf 35738222026781) (lf 132507192058063) (lf 3195259))) (node (node (node (lf 4764917767) (lf 15435874339) (lf 4764917767) (lf 4764917767)) (lf 12416589993) (lf 6778626117) (lf 3162371)) (node (node (lf 7674638256168252833928) (lf 16644595832) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 941365585509941392) (lf 3211569)) (node (lf 101715094446217) (lf 105015642742935) (lf 15504023753) (lf 3514795)) (node (lf 106113677910161) (lf 106115557073053) (lf 1657386792527724592) (lf 109960827043856))) (node (node (node (lf 40134925950981) (lf 131952670539816) (lf 40134925950981) (lf 40134925950981)) (lf 1532079) (lf 40136939708425) (lf 3211535)) (node (node (lf 1677893637) (lf 15435915366) (lf 1677893637) (lf 1677893637)) (lf 132504104607917) (lf 14832853147) (lf 3309885)) (node (lf 981886983818403986) (lf 136901614297241) (lf 16174882985) (lf 3539303)) (node (lf 55528894275589) (lf 12953575611) (lf 1126035161941164210) (lf 13087473688)))) (node (node (node (node (lf 1106053) (lf 10469859356) (lf 1106053) (lf 1106053)) (lf 56628540137479) (lf 1441187619047702576) (lf 16980598971)) (node (node (lf 7379454313395251101828) (lf 126456051843126) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906349229) (lf 1053962173398220994) (lf 3440925)) (node (lf 3691192343) (lf 12550856883) (lf 1053968771944571074) (lf 3408201)) (node (lf 8117414157133615890572) (lf 4228341787) (lf 139104396091621) (lf 3391859))) (node (node (node (lf 11074084997) (lf 1925278) (lf 11074084997) (lf 11074084997)) (lf 26940786663461) (lf 1597507) (lf 140753999085758)) (node (node (lf 113810124955783) (lf 13422362691) (lf 113810124955783) (lf 113810124955783)) (lf 16040452263) (lf 1071971074416623758) (lf 3424553)) (node (lf 10330320810210796666888) (lf 846776247694688404) (lf 61029808136231) (lf 3539285)) (node (lf 2214830097) (lf 33538661785629) (lf 16040911023) (lf 3342715))) (node (node (node (lf 11208302727) (lf 16643981347) (lf 11208302727) (lf 11208302727)) (lf 368675) (lf 918844288368394372) (lf 3252619)) (node (node (lf 10109040946669330530323) (lf 126457259802696) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 62126769446953) (lf 22817767492) (lf 3375413)) (node (lf 7969714099905612644488) (lf 9076626847213796245654) (lf 16175128745) (lf 3309923)) (node (lf 106113677861009) (lf 139100905971885) (lf 16175177905) (lf 15771762704))) (node (node (node (lf 79790579942186610048679940) (lf 105565196386356) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1417261) (lf 12101424440460528091144) (lf 3522835)) (node (node (lf 3556941829) (lf 16913317990) (lf 3556941829) (lf 3556941829)) (lf 132504104607889) (lf 761933) (lf 3326271)) (node (lf 85837127663781805736280084) (lf 101716973658265) (lf 1080990369708572840) (lf 3309933)) (node (lf 88255274414894044026257412) (lf 106115691307167) (lf 2023655) (lf 10201423896)))) (node (node (node (node (lf 1597575) (lf 16912711708) (lf 1597575) (lf 1597575)) (lf 100617059377319) (lf 1441187618913386528) (lf 141304224653501)) (node (node (lf 95118293082253) (lf 136351656640566) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 6241755205) (lf 3178789)) (node (lf 87421443301523) (lf 33538661834789) (lf 59930162274341) (lf 3539273)) (node (lf 105014032031895) (lf 12685107355) (lf 139104127590573) (lf 3408249))) (node (node (node (lf 11074183301) (lf 11274616867) (lf 11074183301) (lf 11074183301)) (lf 1333091880732508196) (lf 1614019) (lf 17249050817)) (node (node (lf 82209907429036952849072140) (lf 15435874371) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8781505959783715618958) (lf 7583965261) (lf 3162411)) (node (lf 1261025489527668744) (lf 34638307680279) (lf 1612349146650951718) (lf 3490135)) (node (lf 4362346521) (lf 106115557187741) (lf 62129856946257) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 105564391079976) (lf 13356032135) (lf 13356032135)) (lf 483375) (lf 6912794631) (lf 3350935)) (node (node (lf 14161207443) (lf 136352864600136) (lf 14161207443) (lf 14161207443)) (lf 91882494649641645491191824) (lf 186923151294484) (lf 3522869)) (node (lf 7969822190145161560200) (lf 101717107974313) (lf 16712081637) (lf 3457381)) (node (lf 811043) (lf 9298023808194401632412) (lf 203417839222834) (lf 85772107743256))) (node (node (node (lf 92918464454791) (lf 125356405981236) (lf 92918464454791) (lf 92918464454791)) (lf 4094009381) (lf 119311039013063) (lf 3326229)) (node (node (lf 99516339626131) (lf 16644923512) (lf 99516339626131) (lf 99516339626131)) (lf 8855301943827497287824) (lf 139103053766813) (lf 3440961)) (node (lf 86322065875085) (lf 136902151184553) (lf 909419) (lf 3260783)) (node (lf 99517413499013) (lf 12819325111) (lf 3080313) (lf 16912678936))))) (node (node (node (node (node (lf 286725) (lf 100066027552796) (lf 286725) (lf 286725)) (lf 1368103) (lf 12819226783) (lf 3080313)) (node (node (lf 92919001325701) (lf 136351522422836) (lf 92919001325701) (lf 92919001325701)) (lf 12685025453) (lf 1695949) (lf 3424537)) (node (node (lf 702645114753925252) (lf 16913465464) (lf 702645114753925252) (lf 702645114753925252)) (lf 3557187603) (lf 663585) (lf 3178821)) (node (lf 121506572181645) (lf 9150449853405433495704) (lf 1925347) (lf 3408241))) (node (node (node (lf 2483101701) (lf 12886196288) (lf 2483101701) (lf 2483101701)) (lf 127004935774343) (lf 141300197728417) (lf 1139548160517701820)) (node (node (lf 918828892453707908) (lf 125357211287616) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449600047) (lf 14832738501) (lf 3326245)) (node (lf 100615985488019) (lf 1387137825643986964) (lf 130307497681093) (lf 3293515)) (node (lf 855771900802187406) (lf 9224227824150620029082) (lf 1648379043718709294) (lf 3539321))) (node (node (node (lf 2617319431) (lf 1597475) (lf 2617319431) (lf 2617319431)) (lf 11879653543) (lf 5167980613) (lf 141304224751809)) (node (node (lf 7674638247921714299016) (lf 16107044931) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446959) (lf 114912858284177) (lf 3326251)) (node (lf 119309428007063) (lf 1396146124410372118) (lf 9076870067985174806694) (lf 3440993)) (node (lf 106113677910173) (lf 106115557138605) (lf 1657386792662171696) (lf 100065222246416))) (node (node (node (lf 40134925950983) (lf 126455112319016) (lf 40134925950983) (lf 40134925950983)) (lf 1433773) (lf 927851487757353094) (lf 3211529)) (node (node (lf 3556941843) (lf 131956697071716) (lf 3556941843) (lf 3556941843)) (lf 106114751766697) (lf 16644776136) (lf 3522871)) (node (lf 120407194837147) (lf 136902151184567) (lf 15369576617) (lf 3424615)) (node (lf 55528894308389) (lf 1432179320012849198) (lf 2056371) (lf 100065759117336)))) (node (node (node (node (lf 286739) (lf 109961632350236) (lf 286739) (lf 286739)) (lf 56628540153895) (lf 35738356260897) (lf 207815952908346)) (node (node (lf 110511187435657) (lf 13087719478) (lf 110511187435657) (lf 110511187435657)) (lf 11611185293) (lf 1794255) (lf 3162395)) (node (lf 1677910035) (lf 12282405043) (lf 6913040483) (lf 3227975)) (node (lf 8117414157133615939732) (lf 4094124083) (lf 62129722662957) (lf 3506545))) (node (node (node (lf 4630814725) (lf 15302115428) (lf 4630814725) (lf 4630814725)) (lf 1035923583082487942) (lf 9445602264933595480224) (lf 1153058960071049406)) (node (node (lf 96217938927759) (lf 131954281152576) (lf 96217938927759) (lf 96217938927759)) (lf 16040468655) (lf 16040730831) (lf 3326247)) (node (lf 18143619768341) (lf 846777897163571364) (lf 1892455) (lf 3424597)) (node (lf 18143888220177) (lf 35738221977645) (lf 16175194319) (lf 3219847))) (node (node (node (lf 4765048839) (lf 876579) (lf 4765048839) (lf 4765048839)) (lf 11879653513) (lf 6778560517) (lf 3187075)) (node (node (lf 1204243) (lf 2064451) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 1080978823360118928) (lf 3227955)) (node (lf 119307280490633) (lf 7010591510958326464662) (lf 15504023721) (lf 3539297)) (node (lf 88521223381137) (lf 139101174472877) (lf 16175194349) (lf 125353990062096))) (node (node (node (lf 22541666230281) (lf 136350717116456) (lf 22541666230281) (lf 22541666230281)) (lf 1925295) (lf 44535120453641) (lf 3522833)) (node (node (lf 3556974613) (lf 15772467302) (lf 3556974613) (lf 3556974613)) (lf 106114751733905) (lf 16846119067) (lf 3326269)) (node (lf 981886983952621714) (lf 106115288703145) (lf 16711753897) (lf 3178861)) (node (lf 88253503491431971867082756) (lf 106115691372719) (lf 2040055) (lf 109961363914776)))) (node (node (node (node (lf 1204357) (lf 15771861020) (lf 1204357) (lf 1204357)) (lf 88858040197222780681601030) (lf 1441187619047702560) (lf 2056411)) (node (node (lf 1155085) (lf 12214689846) (lf 1155085) (lf 1155085)) (lf 15906218125) (lf 1679437) (lf 3522845)) (node (lf 3691175955) (lf 12282388627) (lf 1876069) (lf 3424585)) (node (lf 88521357615255) (lf 8254906427) (lf 139104396091597) (lf 3539315))) (node (node (node (lf 13221568645) (lf 16107421808) (lf 13221568645) (lf 13221568645)) (lf 22542605918217) (lf 565315) (lf 137455464202430)) (node (node (lf 113811198828687) (lf 13423370312) (lf 113811198828687) (lf 113811198828687)) (lf 12819226767) (lf 1712209) (lf 3457321)) (node (lf 1261025489527685140) (lf 846777897163456660) (lf 1612349146651181126) (lf 3359063)) (node (lf 4362346525) (lf 11658630518499585654812) (lf 16040714415) (lf 3416479))) (node (node (node (lf 11208351879) (lf 2064419) (lf 11208351879) (lf 11208351879)) (lf 483373) (lf 1630279) (lf 3260675)) (node (node (lf 10134659219) (lf 13422649416) (lf 10134659219) (lf 10134659219)) (lf 62125695639569) (lf 186923151294484) (lf 3391797)) (node (lf 7969822190145161576596) (lf 9076653869361651826838) (lf 16711999689) (lf 3342691)) (node (lf 303139) (lf 139100905971869) (lf 17248952497) (lf 131951059927056))) (node (node (node (lf 79791760533807327459983364) (lf 12080144436) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288703013) (lf 1477220814650114056) (lf 3178773)) (node (node (lf 83417800140907063963435012) (lf 16107044971) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8855301943827497320616) (lf 761885) (lf 3350935)) (node (lf 85837127663781805736280076) (lf 136901614280873) (lf 1117024664285675688) (lf 3342701)) (node (lf 99517413531813) (lf 12953575599) (lf 2023607) (lf 15771828248)))) (node (node (node (node (lf 1597587) (lf 1294371) (lf 1597587) (lf 1597587)) (lf 96218610196615) (lf 106115691421873) (lf 141304224522429)) (node (node (lf 112710479126669) (lf 16912924726) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 7315497029) (lf 3195173)) (node (lf 100615582834835) (lf 29140480991253) (lf 1603340847750594628) (lf 3162443)) (node (lf 105014032031887) (lf 16845873339) (lf 8855504637150434525356) (lf 3424633))) (node (node (node (lf 13221666949) (lf 12080021539) (lf 13221666949) (lf 13221666949)) (lf 1333088032240467976) (lf 1630403) (lf 17249018097)) (node (node (lf 79724190736521) (lf 15436636262) (lf 79724190736521) (lf 79724190736521)) (lf 1450033) (lf 7583965257) (lf 3195179)) (node (lf 84122774184073) (lf 30239992635415) (lf 13208364209366475784230) (lf 3539287)) (node (lf 4362346513) (lf 139101174472891) (lf 62129856946225) (lf 10604380176))) (node (node (node (lf 7305658333200028598407) (lf 11274838056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 876591) (lf 12027736542807803314182) (lf 3416479)) (node (node (lf 12013756563) (lf 16913072200) (lf 12013756563) (lf 12013756563)) (lf 106114751783081) (lf 186923151294484) (lf 3359031)) (node (lf 155035032059931) (lf 101717107974297) (lf 16175112393) (lf 3506533)) (node (lf 1351717) (lf 1564735) (lf 2056439) (lf 10604445720))) (node (node (node (lf 92919001325703) (lf 126455917625396) (lf 92919001325703) (lf 92919001325703)) (lf 7315234853) (lf 14564335817) (lf 3211543)) (node (node (lf 86321931657349) (lf 2064491) (lf 86321931657349) (lf 86321931657349)) (lf 8855301943827363070096) (lf 139103053652125) (lf 3473729)) (node (lf 103914386186389) (lf 136902151184537) (lf 876643) (lf 3285391)) (node (lf 125906229502117) (lf 12819325087) (lf 3080313) (lf 10604478492))))) (node (node (node (node (node (lf 548869) (lf 105563585773596) (lf 548869) (lf 548869)) (lf 30239724216359) (lf 7084410014100092207262) (lf 17249018073)) (node (node (lf 110511187370117) (lf 16912908340) (lf 110511187370117) (lf 110511187370117)) (lf 11879686285) (lf 1679555) (lf 3473689)) (node (lf 810731505810817156) (lf 3959873587) (lf 6241787937) (lf 3227973)) (node (lf 121508719730837) (lf 9150449853405299277976) (lf 2056427) (lf 3441009))) (node (node (node (lf 4630585349) (lf 1294403) (lf 4630585349) (lf 4630585349)) (lf 127005875364007) (lf 7121298999747529801888) (lf 1153060608667254972)) (node (node (lf 1171471) (lf 126456722931776) (lf 1171471) (lf 1171471)) (lf 11879702695) (lf 15906611405) (lf 3211559)) (node (lf 100615985488007) (lf 11363464594523139899412) (lf 15906676933) (lf 3342667)) (node (lf 855771900802154638) (lf 1548349) (lf 1648378493627318318) (lf 3162491))) (node (node (node (lf 4764803079) (lf 13422362659) (lf 4764803079) (lf 4764803079)) (lf 101716705222821) (lf 6778593349) (lf 141303956250817)) (node (node (lf 7674638256168252850316) (lf 16107724912) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695688721) (lf 114912724066449) (lf 3457325)) (node (lf 88520954912905) (lf 1396149973036613654) (lf 16175128805) (lf 3473761)) (node (lf 88521357598865) (lf 106115557138589) (lf 13577312605488510795824) (lf 105562780467216))) (node (node (node (lf 22541666164741) (lf 11275165736) (lf 22541666164741) (lf 22541666164741)) (lf 1532077) (lf 1646665) (lf 3227913)) (node (node (lf 29139004497941) (lf 136354743648356) (lf 29139004497941) (lf 29139004497941)) (lf 97318390276241) (lf 14564262040) (lf 3178813)) (node (lf 981871590655615122) (lf 101717107875993) (lf 16712081609) (lf 3457383)) (node (lf 55528088969221) (lf 106115691405495) (lf 1859763) (lf 105563317338136)))) (node (node (node (node (lf 548883) (lf 125354795368476) (lf 548883) (lf 548883)) (lf 56627600613383) (lf 35738356162593) (lf 2072827)) (node (node (lf 110512261177481) (lf 109963377180726) (lf 110512261177481) (lf 110512261177481)) (lf 15906218149) (lf 1925327) (lf 3277083)) (node (lf 30238247673863) (lf 12550840499) (lf 106993846205060452603936802) (lf 3342663)) (node (lf 8117414157133615939724) (lf 8254890043) (lf 13429734148749316948012) (lf 3539313))) (node (node (node (lf 9463472261) (lf 15436333158) (lf 9463472261) (lf 9463472261)) (lf 1035927981531652230) (lf 9445602264933327044768) (lf 140754267586750)) (node (node (lf 113810124972175) (lf 136352327729216) (lf 113810124972175) (lf 113810124972175)) (lf 12819226791) (lf 16040714439) (lf 3375401)) (node (lf 13745439023113) (lf 846777897163571348) (lf 61029808365607) (lf 3473749)) (node (lf 35736342732825) (lf 35738221977629) (lf 16175194287) (lf 3277179))) (node (node (node (lf 9597689991) (lf 1925155) (lf 9597689991) (lf 9597689991)) (lf 6789194545579406164104) (lf 97926681079912863791333380) (lf 3195139)) (node (node (lf 1543675923) (lf 2064579) (lf 1543675923) (lf 1543675923)) (lf 62126769446957) (lf 119860928987282) (lf 3277107)) (node (lf 119309428007061) (lf 9076653869361651925158) (lf 16712081639) (lf 3195235)) (node (lf 106113677893785) (lf 139101174472861) (lf 132507192107185) (lf 126453501706256))) (node (node (node (lf 40134926016521) (lf 16912810024) (lf 40134926016521) (lf 40134926016521)) (lf 1925307) (lf 44535120437257) (lf 3391763)) (node (node (lf 1946329093) (lf 131956831289446) (lf 1946329093) (lf 1946329093)) (lf 132504104607913) (lf 1126020867820241050) (lf 3162431)) (node (lf 1286173) (lf 106115288703129) (lf 1117024664420122824) (lf 3195245)) (node (lf 88255274378863047984037892) (lf 106115691372703) (lf 16712130791) (lf 125354526933016)))) (node (node (node (node (lf 1597573) (lf 131951865233436) (lf 1597573) (lf 1597573)) (lf 88859811084653856798556166) (lf 11806208975238779502624) (lf 2056379)) (node (node (lf 15944059559941) (lf 15772074038) (lf 15944059559941) (lf 15944059559941)) (lf 8707709976289488437388) (lf 5436448837) (lf 3178785)) (node (lf 3691175943) (lf 837769598330101906) (lf 59930162520133) (lf 3457353)) (node (lf 105014166282395) (lf 8254873627) (lf 139104396091565) (lf 3252619))) (node (node (node (lf 10000375941) (lf 16644292728) (lf 10000375941) (lf 10000375941)) (lf 26940786647049) (lf 581699) (lf 17249050873)) (node (node (lf 927837190414786694) (lf 15301640259) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040583343) (lf 5436448841) (lf 3506473)) (node (lf 1261021641035644936) (lf 1499191) (lf 1612349146651181094) (lf 3408215)) (node (lf 35736342700049) (lf 11658617006051033448476) (lf 8855513644349823500462) (lf 3383707))) (node (node (node (lf 11208417415) (lf 98967321215016) (lf 11208417415) (lf 11208417415)) (lf 876589) (lf 6912811079) (lf 3293443)) (node (node (lf 10403094675) (lf 15772221512) (lf 10403094675) (lf 10403094675)) (lf 62126769446929) (lf 22817767444) (lf 3473717)) (node (lf 7969822186296669536392) (lf 9076653868811560468630) (lf 16711999657) (lf 3375461)) (node (lf 319523) (lf 139100905906333) (lf 9445818464107209818288) (lf 136349106503696))) (node (node (node (lf 79791760605864921497911300) (lf 13087703092) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094042157) (lf 1477224663142154248) (lf 3227925)) (node (node (lf 86321931657363) (lf 16108052592) (lf 86321931657363) (lf 86321931657363)) (lf 8855234388183685070992) (lf 6241755165) (lf 3375425)) (node (lf 85837127663781805736230924) (lf 136901614280857) (lf 1925227) (lf 3211631)) (node (lf 99517145063557) (lf 12953575583) (lf 16577781943) (lf 131951596797976)))) (node (node (node (node (lf 106662426886276) (lf 11275583528) (lf 106662426886276) (lf 106662426886276)) (lf 127005338443943) (lf 141300197744829) (lf 1153060609606910172)) (node (node (lf 95118293049477) (lf 12885450816) (lf 95118293049477) (lf 95118293049477)) (lf 7449485359) (lf 5167947789) (lf 3227941)) (node (lf 87421443301511) (lf 33538661720085) (lf 1603340847750594596) (lf 3195211)) (node (lf 7010483411371519295630) (lf 12819325083) (lf 1957999) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 12214255651) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1333091880732508168) (lf 1728707) (lf 17249018049)) (node (node (lf 114910844559501) (lf 876611) (lf 114910844559501) (lf 114910844559501)) (lf 35737416622121) (lf 5436416017) (lf 3244331)) (node (lf 101715094462613) (lf 34638307581975) (lf 16040911047) (lf 3318163)) (node (lf 10625612834976674545680) (lf 103916399665309) (lf 62129856716849) (lf 9663963152))) (node (node (node (lf 1122313) (lf 13087604776) (lf 1122313) (lf 1122313)) (lf 483363) (lf 127007486189767) (lf 3547567)) (node (node (lf 1220629) (lf 126459138850916) (lf 1220629) (lf 1220629)) (lf 97318524493969) (lf 581655) (lf 3408183)) (node (lf 155035032051730) (lf 136901614297269) (lf 16175112361) (lf 3539301)) (node (lf 29140078370853) (lf 35738356244535) (lf 2023635) (lf 10200834072))) (node (node (node (lf 110511187370119) (lf 12080472116) (lf 110511187370119) (lf 110511187370119)) (lf 7315365933) (lf 7969930299079227113608) (lf 3326231)) (node (node (lf 99516339658901) (lf 2064619) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 121510666272924) (lf 3506497)) (node (lf 103914386186381) (lf 136901614182553) (lf 1007723) (lf 3309935)) (node (lf 125906229436549) (lf 105015642808479) (lf 3080313) (lf 10469269532))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x183223ec47d0991 0x17841aa460d8afe 0x1e7c3a2434d869a 0xd42483c68506ab) (w 0x7dc19a4909861a 0x3fc100490b8206 0xfd4138490d81fa 0x1ed43ac43eb87d6)) (q (w 0xc0407683228eb3 0xf1c1b7832e921f 0x244e3db87349223 0x1edc36e49158e22) (w 0x4d41a18681122f 0x2da48cc0ed0602 0x44c09a491b8572 0x247e4898680923b))) (q (q (w 0x622490c60f0c3d 0x216a491c16101f6 0x2482492c8af06fe 0x221444389278c6e) (w 0xdcc1b7885a9253 0xfa41f982709257 0xfce286853487d3 0x24b6307863b0c45)) (q (w 0x24be39a87b70e51 0x2492498c7b50df1 0x17b4304493386fa 0x18fc31b88b0926b) (w 0x24cc1bc886c926f 0x183c3114925924a 0x24e61e4892c9267 0x1e4633087910bb5)))) (q (q (q (w 0x24ee1b9837710d9 0x18ba49ec40504e1 0x18ec457493f87ee 0x1ce24a0c937120a) (w 0x1b4a4a1c7670f16 0x100c1a64945922e 0x17d42018350928f 0x252e3da872a9293)) (q (w 0x15843fc494d8e86 0x22924a7c7ed0fde 0x254642d88a30aca 0x254e42d83671111) (w 0x254c1b1837910b1 0x1f841b087e692a7 0x1d224aac9530fca 0x255e37f87498e96))) (q (q (w 0x57a4acc9310da9 0x2524444415f872e 0x1f9c1bd87f892b7 0x1cb2492c9250fc2) (w 0x5dc26d86930f3e 0x1f841b687e682ef 0xdfc44246939256 0x1882396c93b10ae)) (q (w 0x89402e493b8c1e 0x25760e787fc844b 0x1bda33ec67d0231 0x7040cf495f922e) (w 0x25860fa8270833f 0x9c24b1c5e1065d 0x7040d0496585ca 0x25a636e834092cf))))) (q (q (q (q (w 0x18924b5c3010649 0x25be278896d8b12 0x10624b8c5e50c41 0x8141a0497392be) (w 0x21cc1bc885692eb 0x1cfc39249779256 0x25e613184830d86 0xcba4bdc5f10c11)) (q (w 0xbbc214497d8622 0x26061e4862292ff 0x260e0e483f7085d 0x261627883a70c45) (w 0x1b16131865b0d89 0x261e36a87b50f35 0x262e4b589898bfe 0xd324c6c5f506a1))) (q (q (w 0x26461f7898f8442 0xf240fa83eb0851 0x26562ec85209327 0x9c24cbc3d50c45) (w 0xf7420c49998c26 0x26760e081529337 0x21c24cfc1c1103d 0x21624d0c85706ce)) (q (w 0x26864d0837306ba 0x268e40083671009 0x46433fc65b0cfd 0x269e1418270934b) (w 0x7a4d4c7b50da9 0xd9c44a48cb9196 0xdfc44d49ab90ce 0x165431349ad86ce)))) (q (q (q (w 0x1d2c36c459589fa 0x26c619289af8e62 0x26d618089b389b2 0x26de3ad878b0e5d) (w 0x14224dcc52109b2 0xf54197494d929a 0x26f610d834c9377 0x106a1fdc3fb04e1)) (q (w 0x253426e495992b2 0x26fe3a5873089bb 0x1e724e0c5890c4d 0x17f43cec6fb0f3e) (w 0x1e6a4e2c4191387 0x17fc26c89c79296 0x272e3db87609393 0x17d41a949cd8eae))) (q (q (w 0x1b0e3618262939f 0x26ea414c829003d 0xf3c21849bb861a 0x256419449d1839e) (w 0x54a4acc1e505a6 0x26406049d3811a 0x275e3da86b093ab 0x276611d86d58daa)) (q (w 0x1c524edc0fd02b5 0x183c31549dd8f3e 0x1afc3cb865093bf 0xf4c13849e18022) (w 0x27963cf86b293c7 0x18d24f1c3c113c5 0x258419849e78bca 0x27a6180832092c3)))))) (q (q (q (q (q (w 0xcc24f5c7970e41 0x1ed438949ed861a 0x27c623889ef8e56 0x9c24f9c3010681) (w 0x14824fac3c307ae 0x196c32c49f783ca 0x197439584d28cb3 0x27e63a5873a8cb7)) (q (w 0x3ec4be49fb8dc6 0x27f607d89ba92fb 0x9c24ffc1e50475 0x40c4dd4a018626) (w 0x13d407884d69407 0x281e1f3842a940b 0x282645284471145 0x9c2505c4bd0a11))) (q (q (w 0x27ec1a24a0d8c2e 0x1c663a58718941f 0x8fc23b8a118d6e 0x1a2a509c2d3097a) (w 0xf2c1f4468b8cbe 0x28560e28431085e 0x9c41f483bb0855 0x285e0e28a1505ca)) (q (w 0x200a50cc44709a5 0x7142154a1b81d2 0x194c3288010943b 0x194e33089688ca3) (w 0x10a2330c9d70e55 0x135a4b4c2af054e 0x58c0d149d78e56 0x28860368138943f)))) (q (q (q (w 0x288e43c844710f5 0x28964488447111d 0x1aca513c30d0659 0x1ae21aac50906aa) (w 0x197c37246b38cbe 0x1b9610f82708d73 0x1c4514c4bd08ed 0x28b6076896a9457)) (q (w 0x98a36dc65f0db5 0xd7c4f649e193c2 0x28c625e8470945f 0x120a35fc6bf04c5) (w 0xee413847218e42 0xf441df82709467 0x28d64558807077f 0x161c2f2839d12c1))) (q (q (w 0x1e263c58788873b 0x14242e589618e8e 0x28e62238470946f 0x28ee31b863d1205) (w 0x13be30a816509dd 0x1c4a51ec4bd1471 0xb4c4ff4a3f8eb2 0x290e3ac86b09483)) (q (w 0xcba522c03b065d 0x3b41924a478516 0x1c5e3c587169493 0x3b450d4a4b8d0e) (w 0x37606e83169437 0x136218bca4b0275 0xbfc1994a4b93de 0x293e1af8a26949b))))) (q (q (q (q (w 0x32a528c6fb0831 0xc5c51444c98992 0xd7c484431780e2 0x295622184d894a7) (w 0x134a52bc94b0d05 0x192c0084a5989e6 0x19744eb464b8c9a 0x135a32ec6830c9b)) (q (w 0x296e40d89d789ea 0x1ad252ec0db0bd5 0x297e34386b58f16 0x44c48e891f09c1) (w 0x283e50784e094c3 0x2832531c6db1491 0x295c09a4a0d8b0e 0x7645244a6589ae))) (q (q (w 0x110c2694a6783aa 0x29ae087813894d3 0x1bec342c79f0d09 0x1cca537c13514db) (w 0x197e38084d70cbe 0x1caa538c60f0c59 0xd1a498c41b1262 0x247c09c4a7387ba)) (q (w 0x29d62018634923f 0x18d2346c7a90d19 0x255c2844a7787fa 0x1d2c3ae852292af) (w 0x29ee04080c294f3 0x1b7453ec7b70d5d 0x29fe31b89de8dbb 0x2812540c1c11071)))) (q (q (q (w 0x135a541c4f5129a 0x26453d4a8581be 0x29de30b8a7694f7 0x138205bc2b1016d) (w 0xb4420d4a878212 0xd244fd84e09513 0x100c4f389488693 0x71c06449e78242)) (q (w 0x28ce1e28a3293f7 0xd1a145c28b07b5 0x2982545c41912be 0x8ea546c0e9035e) (w 0x29bc20d4a8f8d66 0x1ede3db875694df 0x2a4619285d90a3d 0x1c411f8a5f0275))) (q (q (w 0x10ac1708a329527 0x3a44024a95885e 0x1884294832c952f 0x2a6630485dd0bc2) (w 0x1884215859b07d5 0xfaa54dc60f0792 0x2a76215843105d2 0x18842f282830659)) (q (w 0x2d40d242838512 0x540098128953f 0x2a8e04d81929543 0xbda552c5b304e1) (w 0x10bc21582ad050a 0x27be4f78478954f 0x29161868a45149d 0x28ca554c44709b1))))))) (q (q (q (q (q (q (w 0xcba555c3c911fe 0xf2c1384aad81be 0x19740994aaf8776 0x197650484d88267) (w 0x13824adc95b1049 0x4244ad4ab19286 0xc3c101832c92b7 0x1ed43b14ab384ce)) (q (w 0x35401d88ca956b 0x2ade186832f144e 0x1e1a48ac91508e9 0x1d942e2879f8f3e) (w 0x24bc27047658a6e 0x10ba55cc45709ae 0x1da429c4abb85c6 0x1cee39d85d90e96))) (q (q (w 0x10bc21883ed155d 0x9c45578a06957b 0x281e55e82eb05c6 0xd26270873b0691) (w 0x188239dc9b70a39 0xbac1f44abf8b12 0x1d9a560c42b0862 0x2ad439547678f16)) (q (w 0x135c28685390e57 0x119c51184d8956b 0x1d8653e87609587 0x8142cf84550a89) (w 0x1cc653c873094fb 0x1d6a26dc9af09b5 0xe64145475b8f16 0xcd2145c331065e)))) (q (q (q (w 0x1e7c38a4a7981fe 0x1e7e153842e8e2b 0x2b161e28a3307d2 0x10ac21882e907d1) (w 0xb8405682ba958f 0xf145198ac507d2 0x17941974ac5958e 0x136427880df0c46)) (q (w 0x2afc2914ac989a6 0xcd419781dd0bca 0x2b2e4898798957f 0xe92566c3e704e1) (w 0xfc41a74acf82c6 0x271c26b4ad18bea 0x7f447349c78bf6 0x2b562c9862095a7))) (q (q (w 0x1cd256bc62111fd 0x111c27085210f6e 0x269a39ac50d08ae 0xcd418787b78552) (w 0xcb24d3c431065e 0x179c1984ad98bce 0x196632c80108bcf 0xd3a56dc06f08f1)) (q (w 0xfea3cfc3ed0f3e 0x7fc19843fb8802 0x2b7e159834e95bb 0x17d430784010c5a) (w 0x2424157835295c3 0x143429b42af861a 0x291e523833095c7 0x1722572c79b0bf5))))) (q (q (q (q (w 0x167c31a47158e2a 0xb4c16887d495cf 0x1c06381870095d3 0xffc1a682b1034d) (w 0x2bb61fd890895d7 0x115c577c50d0a71 0x2bb62fa8aec95e3 0x2bce3dc82d50fed)) (q (w 0x24261f885f51211 0x278a259c0af0965 0x18b257ac30d15c2 0xb544814af7941a) (w 0x1540604af98fb2 0x15c1a74afb80a6 0xf341de827095fb 0x2bfc1568a7095ff))) (q (q (w 0x1cc639884d29603 0x18cc31785af1419 0x120c4f587069607 0x4844a449eb889e) (w 0x24f45814b05861a 0xf141758430960f 0x9c41fe862e9613 0x16043104b0b941a)) (q (w 0x10ac19789a70bca 0x177431949a78792 0x111c47446318c62 0xa34101463391ba) (w 0x12c448d4b0d8072 0x2de02a80b69237 0x144a2dbc5830b6d 0x10f423245138882)))) (q (q (q (w 0x119621f84ce887b 0x167221dc43b08a5 0x17c452944538b02 0x3761d080dc899f) (w 0x2c122cec3591211 0x3fc488490986ba 0x16462bc85909223 0x8522c7c5790b1d)) (q (w 0x75c10c421583ae 0x85e0eb82168433 0x113a185c1d90615 0x10dc22e444f886a) (w 0x7b60ea81ec88bb 0x169a2d2c57b0b49 0x15ec2d145a78af6 0x143e2be850e8b47))) (q (q (w 0x7ca0f7c1d503dd 0x7540f841f383aa 0x2646093899083e3 0x29ea522c35f1489) (w 0xf4c1414a53839a 0x256e089895a8507 0x2c0253dc1cb158d 0x72c56244238846)) (q (w 0x195e32b8010958b 0x42327c64f0021 0x19bc06940118caa 0x19be33880d28cab) (w 0x98a069c67301a5 0x1af413146718d76 0x98e36082628ce7 0xc2a140c6c70501)))))) (q (q (q (q (q (w 0x1b3c18546bb8d9a 0xc2e368830a8d7b 0x120a360c71d0905 0x1c8c24146c78e3e) (w 0x1b3e39284828d9b 0x143a241c7270905 0x1d5428746d18ea2 0x1c7e3a7850e8e3b)) (q (w 0x176a287c7530a1d 0x1e542ed47238f26 0x1c963d7860c8bb7 0x1832393c7b30c19) (w 0x1ec4306474f8f56 0x18363d3860c8ea3 0x1c8a32ac7b50ca9 0x1e2c14047238f6a))) (q (q (w 0x1a263a586888503 0x1a52337c74b0cdd 0x1c0c33646958e06 0x34e38180d28cdb) (w 0x19c2377c7a90ddd 0x1ea436046718f52 0x18363d4860c8d83 0x1dba34ec7ad0d39)) (q (w 0x1eb432747038f5a 0x19ce3d686728c9f 0x1c7a363c7ad0d8d 0x1eb43a7471f8f5a) (w 0x199e3cb86668e97 0x1a7a33bc7970ced 0x1e5c354469f8f2e 0x1c1e3cb87068d53)))) (q (q (q (w 0x1aea386c7970e19 0x1e5c36846bb8f2e 0x1a863be86a08da3 0x423a7c77d0ef5) (w 0x1df413140118efa 0x1b363be86cc84c7 0x1b3a32bc73f0cad 0x1bd437946cf8e7e)) (q (w 0x1a9637a86a48de7 0x1ab2348c6f50d21 0x1bd433446ad8dea 0x19ee37a867a8cd3) (w 0x7a376c6f50dd9 0x10fc00f46f59186 0x1cfe422801e887f 0x7a219c433003d))) (q (q (w 0x121c00f44418882 0x1d4e42f801e890f 0x7a3aac8b9003d 0x228400f476f916a) (w 0x1df6467801e8ef7 0x7a3c5c8c7003d 0x22f400f4793911a 0x1e5e3f5801e8f2b)) (q (w 0x7a3d3c877003d 0x74249401f9016 0x5e00b8492803b 0x264200dc01b0925) (w 0x76c38e449386c2 0x143e0ed850e8e3b 0x1b4238fc1db0e3d 0x107421146d183b6))))) (q (q (q (q (w 0x1ea61b689928847 0x2a423d5c63b1535 0x4743bd47ad83ca 0x270c20d47af8246) (w 0x1ece0f285228f63 0x1ed60f289950641 0x78c182830313c1 0x80a3f5c3290646)) (q (w 0xce1988a470066 0x1ed64d487590f69 0x5c00d801d1195 0x474465480b91f6) (w 0xa2c1a748458246 0x114c14986228517 0x291c1ed832e90bf 0xc8a30bc5e50c2e))) (q (q (w 0x21de18085fd130e 0x1052446c3fb1319 0xebc3d8479d8f3a 0x22d607889c89143) (w 0x25e22fec79d0bf9 0x14842bc8279093a 0x115c43e479d8a3e 0xadc20348b990f2)) (q (w 0x22f630789df0c5e 0xcc2461c2d71389 0x187a463c30d03ee 0x25c0bb485f90be) (w 0x4743a94097889a 0xfd421741778246 0x108e57f8423119f 0x10ac17082e91599)))) (q (q (q (w 0xfb421749918862 0x108e211842a9327 0x106a4cac1bb1415 0xec19649c3874e) (w 0x2a46559830f1417 0x10ac14182a904e2 0x64a54dc9a70862 0x11e2559c335161a)) (q (w 0x3a426e4ac7897a 0x295c26a44dd89ea 0x902580c13b159b 0xa3c2294b058d66) (w 0x1884311832d094e 0x1362587c5dd0bc2 0xa244cc4b119296 0x27824ccc6270c46))) (q (q (w 0x18ba589c209041e 0x167c2e24b158c1e 0x2a6e1e48a9a962f 0xcbc01d828f0405) (w 0x189c31185e5065a 0xc3c548832e9633 0xba417082709523 0x2c6e085865085d3)) (q (w 0x2b8a58ec4bb0905 0x25bc2e54b1f841a 0xc3c567496f8a12 0x10b417486131643) (w 0x2c962cf862a9647 0x1712593c2d30835 0x8ea594c5790af6 0x1f5a595c1d703aa)))))))) (q (q (q (q (q (q (q (w 0x1f32596c8fb05d2 0x1642597c82d0396 0x135a2c8c6cf0ee6 0xc241a14b318a06) (w 0xd42085c10b1667 0x145c39143ef87de 0x2cde06f84d8966b 0x208a4e0c4f11381)) (q (w 0x2a1259cc3f107ee 0x2bc0634a8589e2 0xedc13186e8818f 0x2cee10685388dd3) (w 0x1dea59ec4a70c45 0x2cfe00b801b003a 0x2d06038844708f1 0x32a5a1c20b0689))) (q (q (w 0x2c525a2c0990106 0x16242e14b478c76 0x2d2e1fb842c9693 0x20c00b84c50195) (w 0x26c06040838132 0xd641a840cb8156 0x2d3e25d8508969b 0x7540ed851f1091)) (q (w 0x43e0878b1a96a3 0x2c5258dc0710271 0x14225a9c63b07ee 0x10d426945c18b82) (w 0x2d5e31d893a96ab 0xcd4199830d0709 0x1b043b6858e96b3 0x2d7613c8b5b8af2)))) (q (q (q (w 0x1b225a5c6411695 0x148a364c2db0ce2 0x9e42c74b5f8056 0xc341ac832e96c3) (w 0x16a431c89de96c7 0x2d9e2018b1496cb 0x29325b4c5a913bd 0x15f428f4b6b83ba)) (q (w 0x160c15989e296db 0x2dc62ec853896df 0x2dce14e829b068d 0x8f25bac50d0e45) (w 0x2d2a5bbc1d703aa 0x7145a54b798396 0x2df60ee8b5896f7 0x2b8a025c04b0a71))) (q (q (w 0xcca5bfc29f0536 0x3ac09d4b818792 0x1d6c3d04b8380ce 0x1434300851f170b) (w 0xf241e3881a970f 0x2e2e1e48b629713 0x1e92025c0490095 0xe541f14b8d8d16)) (q (w 0x2e46286851c971f 0x2d7a5c9c0710479 0xf245134b5f83ce 0x12842914b9586b2) (w 0x3843284b978936 0x17943114b998e42 0x24e44544b9b8666 0x18ec4564b9d91fa))))) (q (q (q (q (w 0x19044584b9f8c72 0xcd25cfcb9f1206 0x14725d0c3591712 0x24e44204ba38942) (w 0x18e440b4ba590aa 0x2ea6286804a974f 0x187a5d5c4031071 0x15e45b64bad8b12)) (q (w 0x2d361868b4c96db 0x29aa5d7c5970405 0xa411e4a6b80c2 0x7400d87549763) (w 0x125c2694755802e 0x2ed62d486349767 0x2ede0f380670481 0x2ee609d8a5f0481))) (q (q (w 0x2cfa5ddc7190f45 0x7742914b3f9156 0x2efe24b865a977b 0x14725e0c5e10665) (w 0x1e825e1c5790afa 0x165c49d4bc58ece 0xbfc19743d387a6 0x2f265488270978f)) (q (w 0x10b25e5c6391265 0xfdc0e28b0305d6 0xb243614bcd8c82 0x18e41e94bcf857e) (w 0xf4c1fd862e97a3 0x2f225e9c60f0c72 0x1bec20a4bc993c6 0x13ec4054bd58d0a)))) (q (q (q (w 0xfac5814bd789fa 0x1d8411f4b038c82 0x1a1c38b847897b3 0xb8c1f58af697b7) (w 0x202a57bc64105d6 0x29141014bdd892a 0x18825efc35f144e 0x2f8613889e30b2e)) (q (w 0x1aba5f1c3d51029 0x290c29046538ca6 0x290e0ea81db16ee 0x2dde32183d50b29) (w 0x14341068bd90a71 0x2f9631b893a97b3 0x8fc52fca5f0271 0x188c278865a97cf))) (q (q (w 0xadc5194be98c1e 0x72c53d8ac5152a 0xbac1718270958b 0x2fae1e983ea85d7) (w 0x1f325f6c1830209 0x1e2a5f7c8e3158a 0x2fc647b801d0036 0x29425f9c74d0a11)) (q (w 0x161428946858d0a 0x282e505832e94a3 0x7745fac20d0475 0x2fe627e819297ef) (w 0x2f925fdc2b70b6d 0x265c4024b3d967a 0x18b25fec4f109ea 0x2f7a5ffc5af080a)))))) (q (q (q (q (q (w 0x293a5efc35f15ea 0x2bd45ef8621051e 0x2f7e1af86370c1e 0x2f920c0c1810185) (w 0x1dac2c487011386 0x14341698b1f0eca 0x159c27349c3841a 0x282c5d7832c9803)) (q (w 0x17762ee85e10c42 0x134a236c46d0271 0xd025d7c75d137e 0x1692601c3e10422) (w 0x7741984c058eee 0x10d423888b2980f 0x86c1a74c09886e 0x303628688109817))) (q (q (w 0x2d54572c94b15c9 0x113407584d4981f 0x304e2cf85369823 0xd3260ac7490f45) (w 0x3fc1974c178212 0x12a40c280a49833 0x30c0648287006e 0x21c080815a806f)) (q (w 0x6162fa8a70814b 0x187a254c4650bd5 0x17d42114c1b8b26 0x1e242e4442387e2) (w 0x307e2238474983b 0x2d5a610c63f1269 0x16bc57f84290b9e 0x18ec21145cf94e2)))) (q (q (q (w 0xacc2a1822c8847 0x18ec538405b80b6 0x308e040815a8a87 0x28da612c6450c11) (w 0x562613c2d70986 0x30a603c81c7023e 0x25862e489610a11 0xbda615c0df0c99)) (q (w 0xfac2154c2d855a 0x17745874c2f9612 0x115c59285348bbb 0x192c382844e964b) (w 0x30c648d86348e0b 0x30ce1988a470405 0x30c261acb8b10dd 0xfdc2154c378bca))) (q (q (w 0x30ee223865a9873 0x2a0a398c4470e61 0x10143174c3d836a 0x2b7e15b8ade987f) (w 0xc342f88afd099d 0x17d41f88b1495fb 0x159c27386089883 0x31165f585ce9887)) (q (w 0x285202bc0570459 0x17121ddc3bb05d2 0x9f45ad4c47857a 0x312e4a185389893) (w 0x2aba1ddc3bb14f5 0xfdc2158631055a 0x2c5253dca15038a 0x2b7c5064c4d8bda))))) (q (q (q (q (w 0x313e1fd86310c5e 0x1434628c4471371 0x315631f862e98a7 0x18c262bc91309c1) (w 0x1cec26c4c59855a 0x317616b85c898b7 0x147a62fc44709a9 0x7641a04c618a1a)) (q (w 0x44c2704c6383ae 0x2b2e56585fe98cb 0x315a633c43718ca 0x17fc4e48799025e) (w 0x272262bc435086e 0x1eda634c43501da 0x1ede218842b073e 0x1e62635cc671115))) (q (q (w 0x31be2ff8c6d922e 0x4d2638c3010686 0x2144ed4acd959a 0x31ce345813493b7) (w 0x31d64048165104d 0x136263bc1bb0269 0x2cec42e4c7981da 0x23142a785691176)) (q (w 0x10d421b8471097a 0x31ee3b387170872 0xe6c1388c3f104d 0x230430f86230526) (w 0x13ae46684eb09da 0x13ac276c6371199 0x30fe21b8c6489d7 0xc8a275c5ed09d5)))) (q (q (q (w 0x31fe5028c7d935e 0x69a640c5af0c61 0x114a641c6310572 0xc44147843303fe) (w 0x17fa642c32f066a 0x32263c88c878f32 0x13643948913187d 0x323663387e89917)) (q (w 0x28c621a84371461 0x252c5aa84f518e9 0x1c9263ac5ff0f36 0xf7c13a8c8f84c6) (w 0x1054190841b07c2 0x22fc42183af036a 0x324618086db0e02 0x13ae2758c751191))) (q (q (w 0x14f445d85f31769 0x10e421b88c50b4a 0x18e46408be08a7b 0x106a5dac60f1182) (w 0x3d429e82cf075a 0x1c9433a874f04c6 0xcec19f87230c1a 0x2d5427084f50a06)) (q (w 0x1c044a589131396 0x1e943cd87990c1e 0xf7c4e485ff119a 0x210c21b83dd07c2) (w 0x10d40078007117e 0x69a003c12b0872 0x9c400b8405016a 0x10cc0c9809f0142))))))) (q (q (q (q (q (q (w 0x58c0e08161074e 0x140c0848809082a 0x2d5427084f109ea 0x1e64380894b1226) (w 0x17fc06f87a50f36 0x10d446084371392 0x7e419a4007800e 0x16a4315400f86e6)) (q (w 0x13ac00340a18be6 0x1e413889f1116 0x303a19dc0f10645 0x2eec300453d89e2) (w 0x10d421b84748c1b 0x10e421a89f68e9f 0x183c1e78622981f 0x13d446688090c76))) (q (q (w 0x31d63cd894b16aa 0x2024649c4f516a9 0x5844044c95839e 0x10e421b8b3a992f) (w 0x1c29e8c749677 0x1edc19a40078bfe 0x7e41b683348f6f 0x326e2c9893a9933)) (q (w 0x1e0038c6b0fd1 0x188264ecaef1175 0x327e2cd860f079a 0x23045f084051769) (w 0x325c4134bb58c1e 0x2a365468808992f 0x59c133826b1615 0x18dc2f688c102d6)))) (q (q (q (w 0x32862cc862482cf 0x2cec45985551175 0x1ca439789cb18f6 0x2312651c43509a6) (w 0x156c4598c09097a 0x1d6c60788b70ac2 0x10d4269872f0e2e 0x2a3e547875e994b)) (q (w 0xdfc653cca510b9 0x31ec3974ca98c12 0x32a427184d31166 0x32a631b85ed086a) (w 0x21d41ea83771415 0x16b44ef4ca99952 0x7fc0fd801708a6 0x40c1998be5167a))) (q (q (w 0x18dc2f688c107aa 0x3b453041fb8c1e 0x1fa40dd81fb10ea 0x59c44f84371952) (w 0x32a631b862283f7 0x24cc00386371191 0x32b63078bfe9957 0x16d42898599002d)) (q (w 0x187c2f58a710b66 0x11942f6860f080a 0x5b427886371182 0x13c4655839b13ea) (w 0x10cc460816703f6 0x222c27580071192 0x21744e188b682cf 0x9c445d83750b36))))) (q (q (q (q (w 0x167c2d888c5190a 0x2c543158bb5080a 0x7ee31088c10376 0xddc4858ca310b9) (w 0x13f400b81fb0fd2 0xf54460899709e2 0x17941d086370206 0x5b40b5889f0bc2)) (q (w 0x222c0b380dd0742 0x10cc00388c909d6 0x40c0bc87b682cf 0x179406e898106e2) (w 0x282a0fdc3cf0c8a 0x285c65343a186e2 0x10ac1cf82a902da 0x230427881790862))) (q (q (w 0x2662289c3cf0c8a 0x71450a842b0552 0x144c311861302da 0x5b61e786451182) (w 0xdf43f480ed1915 0x7ec1d0887502da 0x222c21a88c1079e 0x23240b3843309d6)) (q (w 0x129c27f416d800e 0xe8636d875e83f7 0xe8c31181fb0c41 0x19140b6816b0736) (w 0x1c46484eb02ce 0x5b621b84e082cf 0x7ee65484a717c9 0xcba219c1c713a5)))) (q (q (q (w 0x6d464b451386ee 0x18dc27f86228c27 0x183c0fd882702c2 0xba416e809283f7) (w 0x554217815109c6 0xdf40b483e90392 0x19141e783cd15fe 0x106a049c39b1182)) (q (w 0x1bc239871b0e02 0x10d421b84bf05a2 0x10140d34169874e 0x329443a4473815a) (w 0x1f240e3847313c6 0x5a627a88c102d2 0x1ede0e3808b02a1 0x1cbc2b18a19116d))) (q (q (w 0x13d40b48c7b10ba 0x36427188b30c26 0x31320b4c1611012 0x5540cb86138c6e) (w 0x5a606c80d702d2 0x10d407884db0645 0x18dc307861f09e2 0x21d41ec83010526)) (q (w 0x584404816906ee 0x209c44f839b074e 0x65e358824082d3 0x35c00a809302d1) (w 0x2a3200ac1fb01b2 0x1b6c487887507aa 0xe9c21b8c3f0e7a 0x39c21a8c8a8127)))))) (q (q (q (q (q (w 0xf3c1e4880910ea 0x543f48093113e 0x13ac445816703f6 0x2c1a003c0071192) (w 0x73c0aa40159182 0xb4420c409386fa 0xe8c1cf862e81af 0x1e00388cc81cf)) (q (w 0x66c0b3c6131199 0x12f438a847482d3 0x2174459805f05a6 0x14fc2ab855500ba) (w 0x10dc4ef859f0a82 0x17bc2a788c5086a 0x6741fb889f119a 0x13b4413816902ce))) (q (q (w 0x10d463c4167800e 0x28c451f89f682d3 0x1524462885d116e 0x10e421a854f0aae) (w 0xe6e08f81a683f7 0x17b43158bfb0c5d 0x8ac230805c8747 0x183c202819d0746)) (q (w 0x47c03f81670c26 0x1c4458c3f0fd2 0x217459d876913f2 0x222c46685670ada) (w 0x8ae41381671176 0x32407382870029 0x17b405581c70186 0x209c3f487c9118a)))) (q (q (q (w 0x12d425f84bd00be 0x27e42388475187e 0x10dc59d87690e32 0x2ac4fd4015886a) (w 0x12f43e488c505e2 0x39e03e84b5097e 0x272c592860f1199 0x39c2388711050f)) (q (w 0x30fc41387e90bda 0x39e21c8435086e 0x21740738c7b0e71 0x1c11588b3002a) (w 0x13b40b388bb1116 0x39e31d88cc802b 0x227a0b3c60d1461 0x37c4e440e781ce))) (q (q (w 0xbc627a85088457 0xb5c0d380ab0f91 0xf6620a841b07ba 0x2ac04d893d034d) (w 0x29c0d344619182 0xb5c4e280bb07ba 0x64c04a84610f92 0x58c46283d9074e)) (q (w 0x37c40486390382 0x140428184f5119a 0x4245aa84d909e2 0x252c489816d104e) (w 0x1e6c3cc87010cda 0x319c2ff87e90f4a 0x232400380e7086a 0x322204ac88b002a))))) (q (q (q (q (w 0x109a053c4390602 0x320446240e787d2 0x10541ec89f507ba 0x42428188090382) (w 0x2d540b684f5104e 0x1e64380894b1226 0x23042ff87a50f36 0x31d42ff43d9874e)) (q (w 0x14f449983d9113e 0x5400388c9119a 0x544648c8d012a 0x2eec3a740079116) (w 0x7e419840158c02 0xf6663e84d8812b 0x153c230cb3b1175 0x13ae38b8a3089b7))) (q (q (w 0x15b42aa846110b9 0x222c3b384eb1166 0xddc61f87e888c3 0x138c49a44eb9116) (w 0x21d42758c3f0fd2 0x2cec3b18759181e 0x158442e88bb116e 0x1ce4445856d0aaa)) (q (w 0x278c5f4446188c2 0x1c4c46689df0b66 0x23042b985ef1812 0x22cc25e85b9086a) (w 0x28c2275c23108c2 0x14fe59d87690e32 0x222c27585491176 0x22ca275c4611166)))) (q (q (q (w 0x14fe44584610a7e 0x21d429f81fb1175 0x7ee23088b309d6 0x302438885ed050d) (w 0x7ec42e85571176 0x10e423088b3097a 0xa1e1ee861283f7 0x7ea230c2d30b91)) (q (w 0x4241a141fb89da 0xce048803289d7 0x14fe0fd85671189 0x286438c85011811) (w 0x136c45b872f0ed2 0x7ec462855b18f6 0x136e445853f1166 0x231426d856910b9))) (q (q (w 0x295c09b41fb83f6 0x183c1ea8ad489b7 0x7ec63588c88a7f 0x1d3e31c8cac8e2b) (w 0x14f60fd853d1191 0x10144fa822b0319 0x10d446081c10346 0x14f438a87e9000e)) (q (w 0x5b40848827119a 0x68a115c1fb1192 0x324444f83f70392 0x209c084822b1012) (w 0x1e943cc891302da 0x222c00380a70bfe 0x7ec46487150fd2 0x1e6c4a58c92814f))))))))) (q (q (q (q (q (q (q (q (w 0x5b60fd88c90bfe 0x6340fdc1c1104d 0x1fa400383d501fe 0x29c43a88cd0e2a) (w 0x5b440440078a7a 0x24244134007800e 0x2b2c27040a7800e 0x17c4276860882db)) (q (w 0x2cdc0ab422b800e 0x543cd805f1296 0x1f22276c4350bf6 0x2341ee889f1186) (w 0x55c1a681ab192a 0x37c084820502aa 0x272c26c84e10a72 0x1e6c3cc894b1226))) (q (q (w 0x152c46288bb0bf6 0x10e421a84370aba 0x14f611588c9000e 0x232429e84ed1165) (w 0x4240b644ed8456 0x8ac464843709da 0x14f61ee841289db 0x90418f81bd0f61)) (q (w 0x15740468ae90f92 0x54c02f80151166 0x202426c80df03f6 0x1e6c45a86b31296) (w 0x227c21a86010f4a 0x21d41b3885d06c6 0x13b41b588c906ba 0x10dc0b64015800e)))) (q (q (q (w 0x232400a810903f7 0x5600384ed06d6 0x13b60038121104d 0x152c46281671165) (w 0x152446441678a8e 0x18e430f416782ce 0x209a38ac60f0b26 0x183c2fa86350806)) (q (w 0x272c29a88cd0b3e 0x10e421b85fb0f32 0x59c45d87c9800e 0x251c10285389117) (w 0x28c438888271396 0x138c459855b118a 0x22ec44588c906d6 0x10dc00a84ed02ce))) (q (q (w 0x249a00ac0070872 0x286428e84f10b12 0x1c4c466894b0eb2 0x22dc21c84351462) (w 0x13b631b860882cf 0x59c45984e30455 0x88c64e4167802a 0x303c4a3885d040a)) (q (w 0x29c0848875104e 0x1d6448989cb09c2 0x23242fd879b0f32 0x22dc003843702ce) (w 0x16a44f340a7802a 0x22ec00385f7104e 0x251c4134167918a 0x2bbc115c109040a))))) (q (q (q (q (w 0x10dc48989cb09c2 0x59e0b38c87000e 0x222e28e84f11759 0x18f4466860f16aa) (w 0x1d5c3948439086a 0x22d618e87229167 0x272c270822b0a71 0x10e421b88b31226)) (q (w 0x153c45d422b800e 0x23140b388c90456 0x29e00a88b7014e 0x21746078b850bfd) (w 0xdac1b388751192 0x22dc00380a706ba 0x2f142fd4015802a 0x7e407c8330814f))) (q (q (w 0xce019815682cf 0x172a115c3950825 0xa3410048b38a02 0x5463487e88403) (w 0x249e1ca84149177 0xd5a49ec5f514e9 0xcba4c0c5f50806 0x7e44f6499986b6)) (q (w 0xf1c40449c386b6 0x37c074832f1393 0xd6418680150fd2 0x44c49249d3800e) (w 0x3b448e49e79112 0x28561fe8b2093f7 0x2782112c0ab0449 0x300c1a283df019e)))) (q (q (q (w 0xc3c1964a178682 0xb744b24a3183f2 0x115c11a847492cb 0x12842414a7595e2) (w 0x201c4cb88728943 0x201a546c0e901da 0xa8c10a4acb87aa 0x12ca574c5350a72)) (q (w 0x14a452744b3898a 0x2c1e3078af50c42 0x1962590c1bd0f79 0x1e5a592c0e501e6) (w 0x1fd400b801b003a 0xe7e1cf816a966f 0x9c20c2c3fb0309 0x187c14983998732))) (q (q (w 0x60c2184b3b8c46 0x5c5f84183866a 0xbc1274b8591ee 0xc41274bad8072) (w 0x47c4ce40318076 0xe7e1cf81a08077 0x13924cec101148d 0x2ed60a88155011a)) (q (w 0x1a7c08b8b4303dd 0x2eee36186bf0cae 0x1c8c1918b250e4d 0x18043d2879b0db6) (w 0x323a5e2c16d0a62 0x14c43918bc5075a 0x2f162ff879b02da 0x2fc615c84b10b6d)))))) (q (q (q (q (q (w 0x13823cfc5e50f3d 0x1ae44898345009a 0x2fee08b87a50f32 0x245c604c1130689) (w 0x21441698b2b0d5e 0x303e0ec81d70ace 0xddc3ef83711082 0xdd441d835f107e)) (q (w 0x138c60787de989b 0x14e43b08b2a98cf 0x212c428845705a6 0x76c0eb85490ab6) (w 0x37c0e3815098d3 0xd1426c8109103a 0x1d743df86b9137e 0x148402f806f0ebe))) (q (q (w 0x31a442484471486 0x76c0ea81d903ae 0x31ae36787509487 0x318c1ee85ed0c5d) (w 0x22c41d4c758c16 0x31e616b82d30f7e 0x2e3609a8b8d0c01 0x291419780d50e7d)) (q (w 0x2bf41a7821b13c6 0x17c4186884f099e 0xffc40e4c7b86be 0xfec0fa8bde98fb) (w 0x213c63e89e3065a 0xfea642c35f061a 0x278c1968c8503fa 0xd7c186884f18fa)))) (q (q (q (w 0x213c31b8b0698fb 0x31ec4278bdf06be 0x2f5409a4b0798fa 0xc6142803097ab) (w 0x302a558cab10a71 0x115c29c4c7b87da 0x215263ec1db03ae 0x111c2904b07960e)) (q (w 0x32260ed81d5190b 0x2e4e0ea81d71725 0x291c12183fb069d 0x17d4186884f0662) (w 0x90c5684c8b86b6 0xc341ad8855172a 0x1e6c3ac8c888487 0x21244238c8d8bf6))) (q (q (w 0x2c1c429855f0ad6 0xf5427a87fe991f 0x7e4423832d132a 0xf744e24c918aca) (w 0x14dc08485bd131a 0x156406f884b026a 0x2d4464488471916 0x272c3a48c911092)) (q (w 0x1e643d1868b0eb2 0x6ec30287a50f36 0x215418681db03ae 0x2144121884106b6) (w 0x90e5838853191e 0x1cfc110812306a5 0x17d464580f90202 0x90c3ef835b061a))))) (q (q (q (q (w 0x211c63e884a8487 0x272c2ae854706a7 0x2cac16988510f32 0x214c2fd87a50d66) (w 0x1816121883b160e 0x1d42c787030cc9 0x2d442908c89093a 0xb4c16886051092)) (q (w 0x140eb8b2b047a 0x94c0ed81d50016 0x1e9435982431076 0x214c2fd879b0eb2) (w 0x13d44e34605960e 0x2e2c48880df0ffe 0x215418686051082 0x181658388530fbe))) (q (q (w 0x2b841e98ad51791 0xc34427863915ea 0x18ec62046658c1e 0x2cac16988410e07) (w 0x214430187a50d66 0x90c41d88550cca 0x212a332cb0710a6 0x15441e981851826)) (q (w 0x211c16988510c72 0x1acc4e58b931656 0x210430187a50f32 0x213c0eb866506b2) (w 0x90c41d885503b6 0x90e58388530c0a 0xf4e1ad8101118d 0x181607c81010e7d)))) (q (q (q (w 0x199611080d90251 0x1ffa39fc1211039 0x252c06f80ff13ae 0x231e42986030f36) (w 0xd12488c2d31655 0x75c4ebc60118da 0x75c6044b0783b2 0x1c6451c4bc983b2)) (q (w 0x2bc422b84bd0ed2 0x211c424884b10a2 0x15b42b185570ad2 0x6ac2844c0983ae) (w 0x21045d28a9b09e2 0x14dc6268c0f0b7e 0x15842b3884b10a2 0x2cac03888470aaa))) (q (q (w 0x1ad43b38749047a 0x44c1a286e10dc6 0x75442781d903ae 0x20fc604883b03b6) (w 0x72440e45bf8486 0x2e9615e83c90862 0x21442a7856706a5 0x2cac5d2884105a6)) (q (w 0x20ec37086b50ece 0x16fc3ef83771812 0x319c521884686a7 0x10aa521c5ed0c12) (w 0x290c42083c90392 0xd4c63183dd103a 0x90c41f8c091076 0xd4e2df87df06ee))))))) (q (q (q (q (q (q (w 0x214c3ef811313ad 0x75c121883f06a6 0x17cc53845bf83b2 0x19a403a49d78b52) (w 0x2cac2d282d10f02 0x2e9663e8537047a 0x244442889d71096 0x1e943cc86b31396)) (q (w 0x31bc63183dd0bfe 0xdcc1b7883b1082 0x140eb85bf0256 0x9640ed81d50016) (w 0x90c41f835310a6 0x140eb8ba48b7f 0x9640ed81d50016 0x1e644e587a50d66))) (q (q (w 0x2e9626f8538800b 0x1e644e581db03ae 0x1e9435c8345181f 0x7640eb8243107e) (w 0x304e1a988530bfe 0xf742ff8c6d18c5 0x214c609884b13ae 0x304e121883f06a6)) (q (w 0x31361a985ff10a5 0xaf442083c90851 0x21442df8b2b1222 0x318c1ee86b31826) (w 0x20fc62687a50d72 0x17043d84c678486 0x13c442087ff036a 0x187c1d383c907aa)))) (q (q (q (w 0x75428f85891276 0x1d64609885103b6 0x183c3d187490f36 0x17061a98853189a) (w 0x1efc10e86050f6d 0xaf463c82d7049e 0xf543ff81b50f62 0x16fc42783a713c6)) (q (w 0xd140848c1310a2 0x21240fc81d903ae 0x2074633883b0b82 0x214c62687a50d72) (w 0x1816121883f06a6 0x18140078a850c45 0x319c41d879b1296 0x17044248c4d0c1e))) (q (q (w 0x10a451889648c0b 0x212430288410792 0xf74633883b0b82 0x31343d286b918c6) (w 0x16fc121883f109e 0x1f7c6378bc88b7f 0x214c121883f0b7e 0x18dc463435386a6)) (q (w 0xe9c31245bf86a6 0x1ec427885890b83 0x6f4302c5090b96 0x1eda463c2d70986) (w 0x20ec58381090b7e 0x1e9440e86b31222 0x1e843c488c70f7e 0x20fc2fd87a30e92))))) (q (q (q (q (w 0x214431b88530486 0x183c31d88410c72 0x44c3ef45bf86a6 0x20fc58385bf0f7f) (w 0xd4c31b88530486 0x16fc1b987be8b7f 0x1e9435989111076 0x214442985fb160e)) (q (w 0x18ec31c86371082 0x90e1a98243107e 0x18ba1a9c3730f6d 0x72407345bf8be6) (w 0xdb41dc8a3081cf 0x28cc1f58aba8773 0x21523dfcc2f1612 0x1f40a842438486))) (q (q (w 0x29c63e4a318246 0x28ce2cf85c2814f 0x3222542c5491095 0x21244258af1139a) (w 0x159c2ad854f108e 0x25145e449cd83ae 0x90c41e81d5145a 0x20f44c48a66928b)) (q (w 0x261c19249898486 0xa5422949878bfe 0x15344244abb8956 0x29e0538c8d1096) (w 0x244583c73f02a1 0x1392053c0a7108e 0x2c260aa81510122 0x29c41f83450212)))) (q (q (q (w 0x29e42981d903ae 0xaf420584271081 0x4240a8805f0472 0x75c631834507ba) (w 0x8e61d381d503b2 0x75c5e4c05f0479 0x8e441f8b0703aa 0x1e9435986db0642)) (q (w 0x764053883b0bfe 0x214c121883d03aa 0x14385845c814f 0x97c00584e10e96) (w 0x163d286b31222 0x3400589a50e4d 0x119c002800b84be 0x2f243ef815309ca))) (q (q (w 0xcdc1b188410e7e 0x1acc0ed879103ae 0x29c0ea85ff0f4a 0x244c42989890fbe) (w 0xf8a002c1d9122e 0x10241da86e70dde 0x1441f838118c6 0x97c12c82531076)) (q (w 0x17fc3d286db0642 0x20f450280a703aa 0x214c4c487df0486 0x2d3a002c1d9122e) (w 0x1c94366800d89e6 0x8e6426884304be 0x18e44eb8c0f1095 0xf74206823910a2)))))) (q (q (q (q (q (w 0x20fc4208c63068a 0xc84002836706f2 0x1e943d186db0e92 0x7540eb80a70bfe) (w 0x7643c8891710aa 0x214c4c487df03b6 0x2072002c243107a 0x7644c340a78382)) (q (w 0x37c121883d03aa 0x28143ff80a7000a 0x90c41e89890fbe 0x164298c8710a6) (w 0x12053c3a70851 0x2812002c85315ca 0xc9c11cc6d9137e 0xe9c1e787ff01e2))) (q (q (w 0x90c41e81d503b2 0x31f45428b5084a7 0x1c8c3c887630eae 0x96600281db03b2) (w 0x27e45c9800b09c1 0x31f43b587690d66 0x158c425883b08ae 0x2e00283370a92)) (q (w 0x2d4412fc9b71431 0x2e12c800b1092 0x1f7c5a883a114cd 0x2c42384e30ac2) (w 0x17c46128243107a 0x1624002885506ca 0x183c311862109e2 0x1c8a005c85504a6)))) (q (q (q (w 0x1dac3b186b918ea 0x7642a4884b18fa 0x1ffa129c00503b6 0x13c40788623079e) (w 0x1d744df8a1909b2 0x90c41e8c89088e 0x964129884884b3 0x29a129c8550c1e)) (q (w 0x2cac19083dd057a 0x1ae435986db18c6 0x90c41e81d503b2 0x29c41fa8afe814f) (w 0x17b42c4859f0c42 0x1d7c3b58b510a6e 0x155441d884b014e 0x94c423856d0ac2))) (q (q (w 0x76c42781d70c1e 0x1f7c1be8855000a 0x14005883f128a 0x245c1438c628017) (w 0x273442889110d5e 0x1f7c002837f1076 0x21540058841128a 0x21045218004814f)) (q (w 0x29c4a287df0016 0x29c604883a814f 0x31a442340a7800a 0x18242c484e316a2) (w 0x1f7c1d3836b0c42 0x26a43ac8a670642 0xb4c3078b2b0d62 0x302441d89cd10a2))))) (q (q (q (q (w 0x2104053883f0be2 0x20f40ea81d90016 0x18dc42a80050486 0x2b3a002c855000a) (w 0xdf4612400b8626 0x7561d389c0814f 0x1fa20ebc3cf15a9 0x10e42874015802a)) (q (w 0x76e21c86d083b3 0x1c7a121c4390e39 0xd7c57e42538872 0xa1e61f801484b3) (w 0x327a0b4c1690029 0x18e44eb43a18c76 0x13b62f684ec876b 0x52179c2f316f1))) (q (q (w 0x17b462a450f98ae 0x14fe31c853e8bff 0x59a250c5790941 0xd9c518416786e6) (w 0x185e30786168da3 0x1ea2373c60f1679 0x15e42c846ef8c76 0x1c762fa8bd28b23)) (q (w 0x2faa38fc6410f7d 0xf1c0c1473f8c82 0x25e07780968307 0x313a26ec1b109b9) (w 0x190462247a98bea 0x173e31d85ce8f7f 0x2fa23efc1c51645 0x99417e47e98c6e)))) (q (q (q (w 0xc440b342fb85f6 0xbf631b86e682cf 0x1f7a373c499177d 0x7944c547df879e) (w 0x4c00c8bec8fff 0x1945928482903b 0x142388475096e 0x20f627984829077)) (q (w 0x136241fc50d13ed 0x7543d94841916a 0x252c3ac87b51432 0x64a421c6010f36) (w 0x212631388479576 0xe2c067804b13c1 0x8ec1928321053a 0x1acc36d89f3068a))) (q (q (w 0x1410683010d72 0x8ec13b83209097 0xc0435986db1096 0x194c11d484b841a) (w 0x2c7c1068b7f054a 0x12c06786568ca7 0xc9429083450056 0x1abc4d48759122e)) (q (w 0xcdc00383010d62 0x1410681e50a1a 0x212c0118324909b 0xcdc00383010db6) (w 0x12742de8b609097 0x212c3af85210a3e 0x1db4426823d0476 0x143410686c30ce2)))))))) (q (q (q (q (q (q (q (w 0x15ec0f283010ca6 0x2d6a329c005163e 0x147c2de8279093a 0x1c425875f0a42) (w 0x8ec58f857b066e 0x16f6286820d047a 0x15ec35f858d0b49 0xc923b6c0050ef2)) (q (w 0x27bc269484b83d6 0x1c12427c447109b 0x26bc1944705800a 0x188427883a709ae) (w 0x1d3c58548518c3e 0x22ac41285ed17a2 0x184427d899690a7 0x214e321885290ab))) (q (q (w 0x2bc245ac20d15e1 0x29d4290472b8e56 0x1cbc4e587170eb6 0x24462868a190e52) (w 0xd7c4bd494589e2 0x1364592883c930f 0x2d9a4c4c0051432 0xe341a0498b8bea)) (q (w 0x115c29a49a58716 0x4da4ebc50d139b 0x18ec2df49e18226 0x238c3aa45bf8c1e) (w 0x183c2fa85ea8eab 0x28c6024853a93df 0x290e44e89091071 0x3062533c8870ff6)))) (q (q (q (w 0x30542844a7586e6 0x115c2704a858bf6 0x6a40e0816a9577 0xc241a24afd834e) (w 0xa8c2d34b07822a 0x192c33a80f49647 0xdcc5844b2b800a 0x2d3e13a81f2967b)) (q (w 0x18d25a8c1011845 0x8741274b678b66 0x15142c18aa4843b 0x45c5954aa58be6) (w 0x2b425bcc113022a 0x16425c9c3610446 0x9e62e185c904f2 0x2a7a4ccc30d1331))) (q (q (w 0xa441cc4a9f880a 0x259c0c5818d056a 0x16344bc42918346 0x14290851f093a) (w 0xe66387845c856b 0x2c4a3f5c0050fd5 0x143ce4b13800a 0x192e002864a8f3b)) (q (w 0x193a008c0050021 0x1432c464f800a 0x194600286508cb3 0x1b0a32bc0050cad) (w 0x1436246c3800a 0x1afe00286be8d8b 0x19ca338c0050ce1 0x141314673800a))))) (q (q (q (q (w 0x25e6002897884c7 0x1b225dfc005179d 0x1437446c9800a 0x2e660028b988dd3) (w 0x2f12087c005021d 0x1450b4bc5800a 0x2c960028b24942f 0x232a002c0051775)) (q (w 0x158c46f4bbb81ee 0x3f44654bc98aae 0xd9c44e4bcf81ee 0x195c3614bd38ff6) (w 0x195c355821497d3 0x93a10ac0cf0096 0x12fc3ec4beb8116 0x2c942414bed91ba))) (q (q (w 0x236c25e89009813 0x198a607c5650abe 0x195c3514c138c96 0x17b453f4c1583de) (w 0x308e25e85c89833 0x562617cc6b0e45 0x276c42288cb00fa 0x311632c8482987f)) (q (w 0x313627e84fb166d 0xf7c5df4c4f932e 0x315e20a841b18ab 0x2c0e5e887f51605) (w 0x7743cd8c2b0665 0x17b43fc8b870c02 0xed43f88b030bc2 0x24e427887f50e7e)))) (q (q (q (w 0x1fbc1e48b570b12 0x30ae25e89ea9607 0x252c54284d30976 0x1e6c07785150356) (w 0x17ec4e38453085a 0x1fdc2db8265055a 0x2c0a631c7f3002a 0xf24307863b15aa)) (q (w 0x313c63187da9607 0x313e25384f10792 0xaf457981d10859 0x1e2419785c50d26) (w 0x17ec4e387a101be 0x1fdc278840909fe 0xd142ec853683a3 0x742349c6b91396))) (q (q (w 0x17842c484a70792 0x18ec2cf8c4f091a 0x24e41e48b570c1e 0x2d1c2f687f91606) (w 0x74631d86310b7e 0x744579c3f70fb9 0x2c0e0f2832483a3 0x313e14a82930325)) (q (w 0x3052631c35d055d 0x305619083230052 0xa4e14982890859 0x289a33ec64f0cf9) (w 0x86c5004c6786b6 0x2b72500c34d111a 0x18d2634c10106ba 0xebc19d4c6b87f6)))))) (q (q (q (q (q (w 0x31b62228c448677 0x10ec01a803d02b5 0x16042c38ad6806b 0x107620e842115af) (w 0x108618081130685 0x31be2c085870c41 0x1fd263ac1e50481 0x1c3422e4c7981fe)) (q (w 0x17845054c7d8e42 0x56406a815a990f 0x322e10689f29913 0x271a646c4c31509) (w 0x18ec47f4c8f81da 0x324e34581369923 0x325631f85ed0c59 0xd4264bc20d047d))) (q (q (w 0x147a64ec34f00ae 0x111c4884a8f951e 0x2d3402b834e993f 0x47c37a4057861a) (w 0x328e1e784fe969b 0xf3c40a80f110ed 0x17d43108897074e 0x23ec2c0863b0a86)) (q (w 0x161c2c1841d192a 0x18ec637441d91fe 0x325613688ff1556 0x107620e8ca59102) (w 0x904653c6d50641 0x18b2654c1e50602 0x19641cc4cab8be6 0x14ac01e843a8733)))) (q (q (q (w 0x16142c0848b066a 0x32b607e8150807b 0x18d22a1c5f30a85 0x40437a4caf8be6) (w 0x156417a4cb181f2 0x107413682690aa2 0x18d420188329967 0x23fa65ac5830b0e)) (q (w 0xe9c56b4cb78c72 0xc3402c898095af 0x7942a28881087a 0x8fc1208833040a) (w 0x1614247858300e2 0x32cc46b8869057a 0x18043d286b30bee 0x153c47d854711c6))) (q (q (w 0x9b420e826905ea 0x307e60f88e280b3 0x11c406784991889 0x111c26c84d309c2) (w 0x126603588c10aee 0x115421e8041183e 0x238c46b8869091e 0x136406f8330887b)) (q (w 0x2204186835d088e 0x81411d81dd03ca 0x1643fa843d0a8a 0x1acc4a589130e32) (w 0x1e943cd87990f46 0x16142c185f70c02 0x32cc46b8869057a 0x153c47d854711c6))))) (q (q (q (q (w 0x9b420e826905ea 0x2cac27c872080b3 0x23042bb843d8ca2 0x32e61028aa4983f) (w 0x16141378269160e 0x307c42188fe9977 0x1ae426c84d31976 0x18043cd894b0f4a)) (q (w 0x1c40358065088e 0x225c65988d70baa 0x238c2a788fb00b2 0x107413482f50a8e) (w 0x8fa02cc86904da 0x161413780591972 0x18043d286b3057a 0xbd4434854f11f6))) (q (q (w 0x166136841d04d2 0x115423a80650931 0x32cc46b844700b2 0x1e64489879b1296) (w 0x23ec30087a30e32 0xbd42a388e30a9e 0x21a4136841d04d2 0x1154306847080b3)) (q (w 0x23dc22384bd154a 0x91446b88fb11c6 0x32cc2ab854d0aa6 0x1642c2826f04d2) (w 0x91663c881480b3 0x32ba137c2ff0659 0x12662c1858707ba 0x154e1b381210699)))) (q (q (q (w 0x1bd2306c3e112f1 0xd1a421c11b03ee 0x54260fcaef09be 0x9fc28f4c798122) (w 0xc145894caf84f6 0x111c41f4cb38606 0x32e60f18240907f 0x1382609cc1300e9)) (q (w 0x18aa65dc45b022e 0x160c3184cbd8bda 0x33060dd8418997f 0x104a122c1b50489) (w 0x1c0465f83dd15ae 0x22ac15e86030f4a 0x32f447d4ad7883a 0x2b5e2c1858715ae))) (q (q (w 0x23ea65ec63711fd 0x22ac15e8cbd138a 0x1bd2661c41d15ae 0x30a66448c2913b6) (w 0x322607b811b0f6d 0x30c0a8817b12cd 0x1922662c0ab023e 0x181c0c581890c3a)) (q (w 0x26407e87b70332 0x322466286f514a6 0x20cc40a8c2908fa 0x6ac0dd81b50fea) (w 0x1876455848f0916 0x3f40c481990f6d 0x1bd41d38a530132 0x11f447d8cc50f62))))))) (q (q (q (q (q (q (w 0x122c6148c890c0e 0x187445582bd091e 0x73417a824d0496 0x107456b85d505f2) (w 0x1bd6419826904da 0x160c2c385f50c69 0x92c30e8cc307ba 0x9b417c82f5049a)) (q (w 0x107456b85d504d2 0x32bc4fd86e894a7 0x1e943cd868b0eb2 0x238c3d886030a1a) (w 0x15dc2b6856511f6 0xbd402c88ed057a 0x5bc13682690baa 0x23ea614c41d1156))) (q (q (w 0x115c31a85ed02da 0xf840898c2911ae 0x1fd4529889707be 0x22ac2c185870dea) (w 0x330c1ee805911da 0xbd4126824b0c3a 0x1754134826d05f2 0xf237ac41d15ae)) (q (w 0x22843d88881074e 0x22ac15e88fb0ade 0x92c30e824900b2 0x9b417c82f5049a) (w 0x107456b85d504d2 0x2b5c65e86f5102a 0xcb42f08634807b 0x228444087b1074e)))) (q (q (q (w 0x205401e856d11f6 0x187466183dd0dea 0xbd412682490496 0x9a456b85d505f2) (w 0xaf413685830b0e 0xd0201ec41d1156 0x16635c89cb16e2 0x1e9435c820d183d)) (q (w 0x275a124c7991396 0xc82125ca390b76 0x1784196424d85fe 0xbe6589823a84db) (w 0x25e220ec43b0a55 0x394622456f8b42 0x9160dd82448b77 0x2b8a2eac31f0835))) (q (q (w 0x306230ec9ff0ec2 0x28da37ac8ff0b06 0x244c55d4a538b16 0x147451f847095af) (w 0x16342c5897896e3 0x32f60f283209853 0x20ca661c0ed1551 0x190465f8cc787ee)) (q (w 0x332647b88ab197f 0x902665cb130a71 0x1482666c1e10592 0x2bba667c1e7089a) (w 0x23da668c20f08b6 0x187a669c8ff0c72 0x1e8c3a4850909e2 0x175c25a81bb0c06))))) (q (q (q (q (w 0x16042c1858719a6 0x1fd466488f7007a 0x332647f86f511f6 0x172a669c64f0d95) (w 0x11e266ac58b0dce 0x140c2694cd780e2 0x434088865899b3 0x337633386be99b7)) (q (w 0x235e4718a3d11ad 0x25e251ec5f51969 0x194265ac3a9058a 0x4e407080eb008e) (w 0x1c84089891d18ca 0x337e3fa88c10aee 0x6ec0068a3d112e 0x1e6448987a50d16))) (q (q (w 0x1fd430187a30e92 0x338637a88fb1992 0x1fd44e380ed1949 0x14aa3fac6f511f6) (w 0x1fd22c2c5850b02 0x1fd667088ab0a06 0x225c3fa800d19bd 0x244c3d2868b147a)) (q (w 0x180c3d187490f32 0x1fd666486f511f6 0x1892652c04718c9 0x142427884f717c6) (w 0x2f8e2c085870976 0x5b21c9c39302b9 0x17dc2a24ba99752 0x332607f8b3c8a8b)))) (q (q (q (w 0x228266fc4e502a5 0x71c40a87d305a2 0x1bd447d81ab0382 0x39400242d18fea) (w 0xc8401481e503be 0x1ae4460857710ee 0x23ec30187a50db6 0x2c1a43bc3010dea)) (q (w 0x23b40028ce1841a 0x3396037847699c7 0x37c4868a550b09 0x2282134c7f504d2) (w 0x161637a88fb036a 0x32b2450c05f19bd 0x2fdc476490d810a 0x18d42f085f30666))) (q (q (w 0x6d4122881507aa 0x1e9435985830b0e 0x23ec51e88970c06 0x2fd252ac8810dea) (w 0x12644bc88ed04f6 0xf8452a87b117c6 0x23042bb83dd07be 0x1e8c3a487a50d66)) (q (w 0x23ec51e88970c06 0x295616988810dea 0xd1c184820b1655 0x134c0158b790686) (w 0x6d431284f1138e 0x29542098419074e 0x23042c0858705a6 0x1ae438087f50256)))))) (q (q (q (q (q (w 0x180c3cd894b0f4a 0x1bd447d8a3d112e 0x20540da850894ab 0x187c25a83d509e2) (w 0x23dc31c85d718de 0x16042c1858714aa 0x1e8c3a48881007a 0x295637a88fb0c06)) (q (w 0x2d325fbc86911fe 0xd4c1ea8c891216 0xdcc0da8245102a 0xf7c4bc42458fea) (w 0x1ec420a829d059e 0x1e9438088c10aee 0x180c3d1874917c6 0x1bd447d8a3d112e))) (q (q (w 0xd4c4218334969b 0x12d406480ab1962 0xe9c31284f10a12 0x71c0458245169a) (w 0x231c43487d306e6 0xf42c0858714aa 0x1e8c3a488810fea 0x180c41987a10f12)) (q (w 0x23dc47f86f511f6 0x91428448439156 0x15ac25a84f10996 0x161c31c85d70c3e) (w 0x1604247848b0b06 0x210c5fb88ff007a 0x180c3d187491066 0x220437a88fb1156)))) (q (q (q (w 0x238a122c881192a 0x23ec06f82690ffe 0x2ed2134c8690dea 0x1bd43fa840d09d6) (w 0x123e0de87d30602 0x104c1ef83e110ed 0x1ae43808269091e 0xe043cd894b0f4a)) (q (w 0x180441982d10632 0x161440a8a3d112e 0x22ac122886905a6 0x9a637a88fb11ee) (w 0xb46362800d0905 0xeb41d4848f87c2 0x9a43d884190997 0x23042bb88ab05a6))) (q (q (w 0x1e8c3a487a50e02 0x91451e88970c02 0x1bd447d88f710d2 0x10b4651892084d3) (w 0x1604248848b0c76 0x45c328403d807a 0x72401e88fe8917 0x20cc3fa8269198e)) (q (w 0x338a134ccbf007b 0x15dc1ef83e10932 0x8cc4f944919182 0x7940ef84910826) (w 0x1246180832103c6 0x23fc275c6390c41 0x9a44558491074e 0x16042c38869007a))))) (q (q (q (q (w 0x1e9436d86b90e02 0x91451e88970c02 0x135a01ec6f511f6 0x1b0c41e865701e6) (w 0x23042bb8c030d8a 0x2dd40f742698602 0x1afc131869f0e4a 0x14142e542638aee)) (q (w 0x1246167827d0836 0xf8424c826311d9 0xf4118879b07be 0x23dc24883230052) (w 0x22ac36d83010642 0x1e9438087a10f12 0x1bd447d82450c02 0x196a131ca3d112e))) (q (q (w 0x305424cc7210896 0x140c08b81150ca2 0x124413184150686 0x1e6c460857711ee) (w 0x1e843c486b90e02 0xa4455803d0462 0x1e9436d83230642 0x28f444b83010c02)) (q (w 0x98e37a88fb048a 0x18c2248c5030835 0x16162c183dd196e 0x45c08a8cd305b1) (w 0xd0c14d8275037a 0x1614209841513e6 0xc8401482630b72 0x1c0418088c10646)))) (q (w 0x18043d286db0d72 0x8c41228a3d112e 0x1bd447d88ab007a 0xf8420682d084c7) (w 0xb66460857705a3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3456759802112509794809503356645026060241616900),(3,1491011),(5,75564874335441879613825181),(6,193521630421024),(7,8449455562006065258644),(8,1805979735667294212),(10,548888),(11,1053962173398220933),(13,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(24,57128534157826009028796549),(25,4624924240484863793642370216673428),(26,65289521431600288649969817),(27,66800826099900788803485832),(29,65287861030954679141466247),(30,1925288),(37,1612345298024325127),(43,4990042273254063587134293620932776),(44,130881457447797740938911782),(45,131404995559591),(65,4746623650774252489188737853563013),(73,75263602133731558665928852),(74,8449437547608159887508),(75,30528771416412520993398789),(80,140754267545831),(82,65289410679069454651039877),(83,9335174032858675683481),(91,113260906021007),(99,62871780364728738858016908),(101,435807185773826451725500874887),(105,15975105562108967944211),(107,11806208975237504303121),(110,100067639189659),(115,579414275993158905325264560281),(133,1396149973036507155),(135,14647012062339038109700),(153,3394345038496005259272),(175,155039394127890),(179,1031423831812808851),(180,22817562677),(182,8120746006),(187,6752265019837868179496),(192,547232367410423296172934414472),(193,633892100386920383311192031389),(194,9445872507302603841708),(203,1873523836016951304),(207,57429843203460139597349006),(232,1139516820744765464),(234,1153060600143388733),(235,77380587633869977577595037),(236,222108194734179),(237,218259904036963),(246,10773132750418941878276),(247,10773348923201055662084),(248,10773348927599102173188),(249,10773348927599370608644),(253,8120721430),(256,810740302977540228),(266,487301465229069176036661291519012751187972),(267,10847144907794660253702),(268,10847144912193109417990),(270,55617081744409742328004743),(274,571988146213632262875227684999),(277,11806470185666434523184),(284,20737073181),(289,224307217989731),(290,1925172),(292,13909308957868119482409),(293,886464204214995786069468323910),(294,1387207095547764772),(297,216060880781411),(300,1121500773102297223),(303,196269604307017),(305,15772155964),(308,462835531363934267953684465372417816150022),(310,1112492474403037348),(311,846777897163456563),(316,111225344864157482393108546),(320,128452353101016640017170444),(321,9445872477612233072813),(323,22951780407),(325,41875671815411940733006092303873573012),(328,4746628589234676002875033202638996),(329,9445800424966601416864),(343,9076626847213997645974),(346,7220817625389134070346962377752612),(360,58488323989284749049410166249490931756),(364,7139990046458404882561806989975596),(372,1053948428160475281),(373,1085496166010273969),(376,193519415459869),(377,1085473625686139025),(380,402911936794586905668454704529741002719236),(381,1080969475564830864),(382,139104932700348),(389,14905230450026009223186),(395,34154847944022551831978004),(413,1387144422915194909),(420,3800344565246635327510),(422,855785096552431766),(425,54710129053215347442876561),(426,163283651395616),(457,155035367604251),(460,30830265051111516765470724),(461,7010483411371452121223),(462,75867068878839691840135316),(463,539799589239986660098893299854),(464,139103590424749),(465,9445859002551438721230),(474,139104396042430),(476,1031430430090764457),(477,77379886400858657075208337),(479,1053946228801650845),(489,824258248953766021),(492,306277763567206420),(500,1053948428495978655),(501,128655814025388),(503,74356059178275094828146838),(505,1612349146651205702),(509,128655679742124),(526,71335072983974559677186180),(528,1396149973036736537),(529,9335106449725059424416),(537,65289410566464070132859025),(541,112163609419908),(542,2150165694783578738792524186435588),(543,116008275722372),(544,124804368744580),(551,11953940561512800755716),(553,1080994217999302828),(558,1468229558448218118),(560,13577312605486631624745),(562,14631461010),(566,84627796074365790785314838),(569,788217906391597201),(574,1080983221607973068),(577,224307486228546),(579,112709740839044),(581,14647012062338903851012),(583,58488323989284749049410164600022073376),(584,1441203012411818032),(585,869295344739147911),(588,15386368041207099785282),(592,224307687694402),(596,9224480046622554079378),(601,8781582534722819711121),(612,4868288397835182769117675557847176),(613,58488323989284749049410166249289588768),(615,1121500773102297238),(621,1535741218305245192),(622,43985028751385),(629,1139548160853377212),(630,139104932790456),(631,990912328638914717),(647,8120721417),(649,9187325324955051303060),(670,1441256888481579056),(671,1139543212245295261),(673,1139541563112169662),(674,8781690634857772146854),(681,7010586999661312336025),(695,279808000481163904260715790380),(711,1639371844329504812),(712,490947340065587244),(714,9445872508949925167261),(718,106115154485398),(721,201218144985190),(722,201218144985134),(723,201218077802542),(731,1080995317645164718),(733,32039338422153590855483396),(734,886454532439467932373360123940),(735,139103724642494),(736,1139548160517701693),(743,76473634974205726409867448),(746,96716463884617087231197205),(749,237502699683890),(750,633901773785923822537653264552),(755,1022418282630906004),(766,544971293200973856),(767,137455665160382),(770,61151627840759837748313704208156459040),(774,262466260354336282576882688044),(777,16980582590),(779,9261130317297867784340),(782,33249260523574189116170278),(792,17181819070),(793,138553767559237),(805,1751936540138848260),(806,27985149972),(807,1769950938648330244),(808,1787965337157812228),(809,886396201694690895436865437737),(810,15384809751750262292499),(811,1823994134176776196),(812,1842008532686258180),(813,27985150020),(814,12544812900801583775764),(815,21542699028),(816,2793769),(818,55314591999054208163840151),(819,3252489),(820,3350793),(822,3547409),(823,15827531609519291531283),(824,1751958533056086060),(825,1769972931565568044),(827,3252501),(829,3350805),(830,19949268380100378662846468),(831,3350807),(834,1265547233580154912),(836,3514649),(837,3547417),(838,3186971),(840,3350811),(841,130881457479341079802462230),(842,3547421),(846,3219749),(847,3252517),(848,3285285),(850,3350821),(852,3252519),(854,3350823),(857,3547433),(858,3481897),(860,3547447),(861,14646976032994075500562),(862,14757656497436332810258),(863,1783483730447679532),(864,213862125764674),(865,1819512527466643500),(866,1842030525603495980),(867,216061149020226),(868,277330607695589446404865884176),(870,220459195531330),(871,222658218786882),(872,6752269527285920596103),(874,2531625),(877,3547445),(878,2548009),(882,8634116660276118233255),(883,27985059917),(884,32038784983802034472189980),(886,3350845),(887,76473192036146037067686053),(889,3350847),(890,2040043),(896,3547457),(897,16980123831),(898,247610980104290664207699984388),(899,3252549),(902,3252551),(906,139104396026076),(907,3481929),(908,3514697),(910,1139543212580855989),(911,8892384591956030169248),(912,217710416461890),(913,229256362475570),(914,26844553274),(915,27381424186),(917,1535784104560762918),(918,833250051756556328),(920,486444291267829796),(922,463926291855605782),(925,1535786853340037188),(927,9335137997463043432629),(932,3514721),(933,26374791226),(935,1139545961829621919),(936,27112988730),(937,756685010740740136),(938,1026940575633997924),(940,3416421),(941,3481957),(944,2941225),(946,34156213174254881468710950),(947,3481959),(950,14610321265866765189166),(951,900800198816596040),(957,864771401797632064),(958,138548264091780),(964,3481969),(965,1080944183911415920),(968,227057339220018),(969,819735405523927094),(970,1035908187637710950),(971,684627416702812184),(974,881443836963995133026442264612),(975,633901169285962898889598427296),(979,810728206269186100),(980,9445786909219447259308),(981,76473192198282221259759776),(982,107605761626495690282967060),(983,7084373967159050666048),(984,544971293066657824),(985,13134568224770857803817),(986,15385039458423552778281),(987,55616823417926319323906193),(991,76473634974205726409818293),(996,8121016387),(1007,5192923326923987777401299567616145),(1012,1878140149546057796),(1013,51177427936563469212387987541813526534),(1029,1117012568181407864),(1038,995384038536683655),(1044,86871217586308),(1053,6652892815351555458091340913778709),(1054,224307486367810),(1055,13134545706773056495657),(1056,126043061030288249131016229),(1058,9150409303414520447096),(1059,594282856124500891624589729940),(1060,5192923328738667914020240177209492),(1061,11363649242107861958661),(1062,414375151082700808),(1063,454914145268604936),(1064,77380587633867216986079252),(1065,9335174030108285902912),(1066,1153060607526084765),(1071,77380587633869427754893516),(1093,881490688558824548731148017732),(1094,8633904989444767056022),(1104,74960780234396555738775561),(1113,1657386792527831088),(1114,13208332683067894718505),(1116,1035937877538168884),(1117,8120721461),(1118,77380587615828638147461278),(1121,4464621008333893271569),(1123,911230263721344437425042628625),(1125,1116972980930379896),(1127,9445602261634255282336),(1131,12102122583623646191686),(1155,2892057),(1156,100617461948569),(1157,6936804533563372576901),(1158,55616823422432118175875205),(1159,1387141674270367769),(1160,3800484193328966434857),(1161,3383639),(1162,1544774809060671496),(1163,3383607),(1164,2287643992258695602198),(1165,131401304367238),(1166,1261038134381191188),(1167,1544752266052026376),(1169,56826191963905616159858828),(1170,833231906056503320),(1171,11806470185666434523168),(1172,1062970470419071028),(1173,833265447134036008),(1174,139102986444988),(1175,2810197),(1176,1535763211088166944),(1177,140754468700348),(1178,140754200232120),(1179,17249017920),(1180,139102986444981),(1181,140754468831420),(1182,137454926880927),(1183,1153058960070680735),(1184,17247961152),(1185,2941271),(1186,8153924806871477682217),(1187,828762947891486870),(1188,828762948696793238),(1189,3416405),(1190,187472907206688),(1191,684613120769458200),(1192,864746108868886568),(1193,833250047998476328),(1194,833201119059836952),(1195,176477790928928),(1196,279804976653788186213557207060),(1197,7084378484496734035991),(1198,869283249372995612),(1199,2629943),(1200,4169459607200273399840),(1201,1112492474403037332),(1202,1053948428160475305),(1203,5866771765253798805646),(1204,9445602263833815408807),(1205,1387138925356941332),(1206,1139548159443697773),(1207,7464798320405253933127125254406176),(1208,1153060608666992819),(1209,1400655222401269792),(1210,1396207697866973234),(1211,833250047998459944),(1212,3911052053485881507884),(1213,1153058408301527223),(1214,846777897163399315),(1215,77380144655278989490192553),(1216,824256599485046934),(1217,9445602261634255151257),(1218,1153060609605738557),(1219,1153058408301519029),(1220,841831266974849477654486622214),(1221,140754468397215),(1222,855785096552530070),(1223,7010591510957722353799),(1224,633896029395852146904256479377),(1225,77378373727311667630825632),(1226,12987016785231851560985),(1227,9445872513898734067869),(1228,846777347407683732),(1229,1441256888481480736),(1230,6789217068525815013509),(1231,756693258621624360),(1232,833250047327371304),(1233,6825997952930667626524),(1234,1396149423549374502),(1235,77380587377133459514589332),(1236,3416373),(1237,833250050884157480),(1238,833258850064728118),(1239,2793781),(1240,1535756613347213332),(1241,306273915075067924),(1242,306275014788022292),(1243,2924885),(1244,454917442997878804),(1245,9334881264245931221140),(1246,7010591510958125162646),(1247,3514709),(1248,1153060605445120093),(1249,1031424932129874068),(1250,544971293200875552),(1251,8120926228),(1252,869298644078583836),(1253,3383655),(1254,1612349146651181129),(1255,828762948696850582),(1256,77380587377133459179020441),(1257,106115019333653),(1258,53198639728292136364343429),(1259,1612349146651205705),(1260,1391638675888324644),(1261,65288783422205409042309253),(1262,3449161),(1263,140754468913390),(1264,1261038133911388168),(1265,1139539361270243502),(1266,3449129),(1267,58035265456530580094386199),(1268,1387141674270367780),(1269,32040223910915573769846788),(1270,828762948898160788),(1271,1139534964633034930),(1272,1535771458297970756),(1273,1396149973036736550),(1274,1139539361270186141),(1275,13134536697924198768681),(1276,3514711),(1277,1261038135790534681),(1278,9334881264245931221139),(1279,10920927384338698674214),(1280,70729171038966764644147350),(1281,9334881264245931221125),(1282,22817447965),(1283,633898146528692004547632300189),(1284,1026930679088717888),(1285,846777897163571333),(1286,16845750444),(1287,315282213841453078),(1288,2695465),(1289,34154847944035746575597576),(1290,9224218816401206665373),(1291,3456759802610970310560007358970267057571020804),(1292,186923755470921),(1293,98966515687445),(1294,77378373754336014710857885),(1295,7010605009111549714582),(1296,10330361346455935041553),(1297,1026930678283411508),(1298,1026930678417629238),(1299,846777897297813668),(1300,1477242805084012552),(1301,12101573059248231096345),(1302,1387138925356941337),(1303,1121496924677243028),(1304,13208364209364596350983),(1305,1657456062096048208),(1306,7084401004151520624668),(1307,4169450600001018658848),(1308,1477236208484032582),(1309,17249017968),(1310,1925303),(1311,2924873),(1312,89464680070542517336350758),(1313,138550613057590),(1314,1121499673590669445),(1315,828761849185280148),(1316,1387137825643986969),(1317,22079373332),(1318,846776246755033139),(1319,1121499673590669476),(1320,15436906723),(1321,34155881060791314865848352),(1323,2793753),(1324,22817644612),(1325,186933889433620),(1326,9224480046619869503635),(1327,1337586683192983560),(1328,315282212633387028),(1329,1950087779065298969),(1330,414348759582031892),(1331,138542089404440),(1332,22818627676),(1333,10330424401798990340103),(1334,2629913),(1335,19647258394216945212899348),(1336,1153060609338491070),(1337,1396220891536605206),(1338,6936791021115223023769),(1339,135255903658143),(1340,6936804533563037032601),(1341,9445786914167316537501),(1342,9076838540031285583911),(1343,139104933036270),(1344,138549270913177),(1345,43984022143005),(1346,66526628151328),(1347,22952468550),(1348,11806208974137992675345),(1349,19647332212727234408218646),(1350,633901773896568260373860524053),(1351,32644723813277031559643172),(1352,8412562077158187901096),(1353,22064667280066536146149396),(1354,633896029395861154103377002641),(1355,819740897712480277),(1356,633901773859715317825550090421),(1357,5192923326925279062998908862267552),(1358,77379886400860857776210065),(1359,932341340871843994),(1360,86871620378757),(1361,66497856833787026402869393),(1362,8523413684433733386406),(1363,5192891141994123632034088530215056),(1364,186923755315220),(1365,106115557138606),(1366,846777897163571221),(1367,1053948428361777309),(1368,463924642386853910),(1369,4624934140076169162931527503552660),(1370,3800484193328764862484),(1371,614075085788296581294037450872),(1372,463921344053166100),(1373,188023401160726),(1374,633896029395834131955521421469),(1375,7221171720671603680784827072421956),(1376,633898146528692006746722664607),(1377,12544812889798481444884),(1378,77379886400858658551619729),(1379,1477242805083996168),(1380,102768140539723291307712580),(1381,9334917296341484306460),(1382,3394507171931082637332),(1383,75564874335441879278280861),(1384,869295895434641574),(1385,9150400307211321409636),(1386,9445872513900143747260),(1387,227056063946774),(1388,1022420481855627428),(1389,12101424440460393652241),(1390,8449437547608159715461),(1391,9076874545743393079471),(1392,9445872477612367298735),(1393,1612349146651205670),(1394,2793593),(1395,137455463809135),(1396,886453927976544622506294968326),(1397,6789226074074929946774),(1398,8633904989444968382614),(1399,1612345298226036774),(1400,1612345298226061350),(1401,106115691118616),(1402,77380587561783793217364149),(1403,9076883582632884445361),(1404,1135039057156775977),(1405,6494006103054195196039),(1406,539799287967762446625228865678),(1407,1139539361538744494),(1408,3394507171931082620936),(1409,11363649242107862130708),(1410,1950085029682249736),(1411,170427993604115),(1412,74960189979122442171498644),(1413,9445840979902162370719),(1414,125355601207437),(1415,633901773785977887723682726069),(1416,27984953364),(1417,2150190453584585897409895756611588),(1418,140754468913342),(1419,1657456062096048176),(1420,633901773084911518939671339176),(1421,10330505466592283009046),(1422,1837530777488334914),(1423,13208364209366676987945),(1424,86871082803233),(1425,201218077802535),(1426,1842008535035191302),(1427,11806425149670160670752),(1428,202317723689008),(1429,163423802254450952530827460612),(1430,9150454357554480742416),(1431,1026926828717899792),(1432,22817284116),(1433,1396149973036482579),(1434,15385134056558467522610),(1435,981897982155882520),(1436,12953575478),(1437,77380587633866128682901678),(1438,74960079298657999914188948),(1439,981897982156210240),(1440,12101519019901194674201),(1441,11437229051169969717255),(1442,62871559003799854209179781),(1443,139104731275454),(1444,1657454962584436816),(1445,8892199941621991866527),(1447,10773348927599706152964),(1448,65288783476248604302254213),(1449,139104731275423),(1450,22817767491),(1451,139104060186812),(1452,614076294861681134167680811156),(1453,504463086750023724),(1454,504463086750023729),(1455,13134568224769045602309),(1456,1639371844329504817),(1457,869298094457921684),(1458,139104731668711),(1459,1126035162276544687),(1460,1153060609338515687),(1461,846776245680496677),(1462,195720251220004),(1463,1139542110049312935),(1464,32644723813294625893433412),(1465,1396146124343336982),(1467,9335174030109158318237),(1468,19949305399692064763060228),(1469,8892199941621991858333),(1470,614076294861681134166875471909),(1471,1612345298225864751),(1472,9334921795542864658580),(1473,1261030437799796741),(1474,1080983771162443888),(1475,544994935452770340),(1476,106115557138460),(1477,1139516820879220884),(1478,544953148775776276),(1479,1432212305764409390),(1480,1603340847884836932),(1481,1040437629077045417),(1482,1139516820879220900),(1483,1603336998922854436),(1484,32039338422138197692694532),(1485,77380587498732848476881044),(1486,120958426636352),(1487,17247895616),(1488,7121267470700505104412),(1489,13134536697925876686916),(1490,1612345298024448023),(1491,1157564202925031452),(1492,13208413748962578186247),(1493,16912998583),(1494,6789194545579405975685),(1495,23958618180),(1496,10920657160112907026437),(1497,186923151401037),(1498,74960189938586197033123985),(1499,10920927381589449711621),(1500,14508622630536774728974344),(1501,74959193782878819228614776),(1502,1603372184301772868),(1503,14905446628855839596585),(1504,1112492474201571476),(1505,195720251220036),(1506,1349339381349826423685788787277198306413035526),(1507,846777897163325491),(1508,136900539891812),(1509,139104395952316),(1510,9076883557890785534109),(1511,9150292209824074612856),(1512,139104395632813),(1513,1135008822264774680),(1514,19647332235236435579551764),(1515,9335169515514481582200),(1516,31133566412661804285370376),(1517,1265555480655724552),(1518,1117012568180719693),(1519,76473745623141672069537960),(1520,633901773896662859063968047278),(1522,139104932954300),(1523,14508622639543973983731720),(1524,262463237744553761983627837444),(1525,55617081717386495296479377),(1526,138551888052305),(1527,633894216007104708911106392080),(1528,131957436235919),(1529,237500686270496),(1530,10920936392637465042980),(1532,76472122102460217629507724),(1533,207261633232903),(1534,77380587633837538762530870),(1535,9445859000902237937823),(1536,136905372672152),(1537,11437445232199360462895),(1538,215511796146222),(1539,828761849185075237),(1540,3911052053485545758726),(1541,74355948497810652570968233),(1542,1035913682980986908),(1543,1117018613011644497),(1544,1531279404817391621),(1545,178283313818643190094904737796),(1546,51177306242105847302383458256748167174),(1547,855785096552431639),(1548,16980582638),(1549,9445872513900143747292),(1550,1914091971422060592),(1551,108210298300761302175768614),(1552,136903694753976),(1553,1657386792661884976),(1554,9335174032858675683512),(1555,4169450600000011894801),(1556,34156176271758433135837230),(1557,279806489102429377898132029444),(1558,8855513613009849483408),(1559,126034427845963267241885746),(1560,9224480026826378436742),(1561,68915560935102388437680260),(1562,7121267470700773539880),(1563,9076653866610255323270),(1564,9445602263833815285919),(1565,229254953140297),(1566,43984827621405),(1567,41210449325424029869817061098728341624),(1568,140754468479159),(1569,9445854497302610641048),(1570,3911052053483196825604),(1571,1657421977235603564),(1572,504463086750023717),(1573,1544791303614152742),(1574,9335047910074916995096),(1575,8744747577974843482260),(1576,454917443333423124),(1577,463926291855605780),(1578,122105418783589787157012521),(1579,1000352269719158943043713048608),(1580,140750240489647),(1581,486444291670442004),(1582,13577312605486631624721),(1583,1531279404817784852),(1584,1603340847884836900),(1585,9076622342514455814294),(1586,188021186420761),(1587,846777347407683748),(1588,8449433044008532385925),(1589,9224480053220697628844),(1590,32039227755207094104539140),(1592,544969643463712790),(1593,1950076232515371028),(1594,10920927384338698674184),(1595,1261043631469543444),(1596,60755311598650549368701076),(1597,74356059178275094828277929),(1598,32040297697891868742270982),(1599,270245118056046612),(1600,140753663148207),(1601,9445588745886496972950),(1602,1603336999258365988),(1603,1112492474403037317),(1604,55616823417928518548480145),(1605,11437445230550093045801),(1606,544997683493077009),(1607,66526627930137),(1608,17248903361),(1609,1950072384023330824),(1611,10920936392637465042952),(1612,8449478083853298245780),(1613,1153060609002873020),(1614,609136019573626447386241253544),(1615,463926293130977321),(1616,9335178527112722751676),(1618,1540261310808268807),(1619,1337602078235050020),(1620,30527590802285351592599560),(1621,1153058959534121150),(1622,55616491367525793297137797),(1623,1603336999258267693),(1625,2150190453584401461496005454520324),(1626,2292174751472993094187516430786604),(1628,10920711208807335788549),(1629,188023401013255),(1630,11363649245956354228265),(1632,1441187619047604249),(1633,1531279403542552601),(1634,4219196807856904024472061639458951),(1635,15772164287),(1636,74960079298658000182648982),(1637,487301963791058876397327476192998517260292),(1638,10920927390935567114248),(1639,1603336999258103813),(1640,1612345298225799175),(1642,15386241944265823985712),(1643,12101424440460393652249),(1644,22817570849),(1645,1842008533156159492),(1646,1193512179262144556),(1648,1396172513025007635),(1650,12101424440460527869969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b42a6855911ad 0xd0c08a84df04d2 0xea41d6830105b2 0x9a427588f684d3) (w 0x98c1d388ff17f6 0xc042c085871156 0x1e6c4a587a50d72 0x18043d187490e32)) (q (w 0x23ec1228a3d112e 0x14da01ec03d0dea 0x18c2122c2a1054a 0x160c01e8cc71922) (w 0x98e1058656807b 0x1b0a06bc1bd01ad 0x44409b426983c2 0x13411f42a180c2))) (q (q (w 0x103622e804705b3 0x13ae01181e70481 0x13820b8c1710825 0x15de66d865908b6) (w 0x116c11f804302d9 0x18043d286b3041e 0xe441c6841282db 0x128428e438d8616)) (q (w 0x252c390844b09a6 0x15fc300879b0eb2 0x195c328838d0f22 0x244c3d287010aee) (w 0x38407586010f32 0x1ba21c6c50d02da 0x8244e287b10716 0x143c577812d199a)))) (q (q (q (w 0xe3421b88bf03f6 0x1e644e587a50d66 0x134a1c6c0e90c02 0x1e42287c44b1746) (w 0x14762bf82610d7a 0x2e1c11985a515c5 0x1dd43c08b610b03 0x14da2c1c57716fe)) (q (w 0x1e041a285d90b4a 0x16160898577041a 0x1da2c3c45b1751 0x14743904603836e) (w 0x277a35ec0110ca2 0x2da2374c5a90be6 0x9441f246f58bee 0x33043d8838b076e))) (q (q (w 0x2db439047d38376 0x1d6438087d3046e 0x4ec26b84f50936 0x1bc432887a50d16) (w 0x43432b86eb0c9e 0x6ec5c68111086a 0x1e6c4a584d9089a 0x1da11bc3190c02)) (q (w 0x120a375c4830cd2 0x6ec5c687d399b6 0x126c226823710ce 0x252c26b84d9086a) (w 0xb6211bc6010f36 0x336c32c84e100c2 0x14762be851c85b3 0x11643738bc31731))))) (q (q (q (q (w 0x1e6c3ac8b41088e 0x1fd607587a30e32 0x160a3ffc3d516f9 0x14341c6850f05a6) (w 0x1e6c3ac894b0f92 0x18043cc89cb1226 0x2a121c6c0e101d6 0x1474390883d0dce)) (q (w 0x44466d86510022 0x1c41cc45838376 0x160c270813900c2 0x244c3d2868b0f36) (w 0x1b9e0dd86010f32 0x202429087ff1199 0xe3437384350872 0x102418c812b0bf2))) (q (q (w 0x37c300879b0eb2 0x8dc07080eb01d2 0x1b9e22584d2871b 0x1ffe41e87c98906) (w 0x138402388158cb2 0x219c0dd85830272 0x3ac070838d10ba 0x1e943458319046e)) (q (w 0x1e64489879b1296 0x15ec62242378c02 0xe361068b1f160e 0x1c2c11a8b6d0d8d) (w 0xe341cc845d160e 0x126c223844d194a 0x1ae426b84d913c2 0x1d644a587a50d16)))) (q (q (q (w 0x319414389cb0f36 0x160e30087991226 0x1db435f81e1170d 0x19441ef83e10af6) (w 0x272c6688249163e 0x1fd41cc42498f32 0x8fa3fac0e101d6 0x82c0308347081e)) (q (w 0x38412487f514d6 0x1a2c35c858301d6 0x319414387a50d66 0x18043cc89130226) (w 0x6dc65286ea8493 0x278424d8447089a 0xa1c26b84d9123a 0x116c2878c44836f))) (q (q (w 0x319414387590a1a 0x219c0db80e101d6 0x1e6c4a587991226 0x92430087a50d16) (w 0x20f450c46eb846e 0x319414386590732 0x219c0db80e101d6 0x1e6c4a587991226)) (q (w 0x92430087a50d16 0x4e20dbc6eb046e 0x44c0db8ca50376 0x1e643458913046e) (w 0x2b2a0dbc6010f4a 0x2d2445642378792 0x9263078bcb0c4a 0x8621c8c3910615)))))) (q (q (q (q (q (w 0xa6e11e82410536 0x434375c5031719 0x334418c84d70d7a 0x143c66787991396) (w 0x1e6c4a587590a1a 0x38435e48338c02 0x3344667850f1066 0x1d644a583190a1a)) (q (w 0x18043cc89cb0f36 0x20ce66d883c8d7b 0x252c26b8503171a 0x4da421c6010f36) (w 0x21a666d865900c2 0x1c2c270800908b9 0x120c3638cdb10d2 0x21de454884290d3))) (q (q (w 0x2db444a81dd1729 0x11343ac88771086 0x18043cd894b09b2 0x21dc47e886890ef) (w 0x136424d8447089a 0x252c3d2868b09ae 0x18043cc89130f36 0x21de026823c90d3)) (q (w 0x2206088806109c2 0x1384353812f0535 0x1acc44087f50c9e 0x3ac3cc89130f4a) (w 0x8dc5ac489781c2 0x37c09585f91162 0x21a444b81dd01d2 0x22ae30086bd036e)))) (q (q (q (w 0x179459c863b0c5d 0x230611b83330bc2 0x22ac4608ba11139 0x37c074889703ba) (w 0x18040db86bd10d2 0x7744e483348d7b 0x136429080df01d2 0x10d421c889f06b2)) (q (w 0x10e63ac894b000e 0x14342bb850f0905 0x1e6c3ac894b10d3 0x3ac30087991226) (w 0xf8a44bc58301c2 0x78414e86730de2 0x22041a38307047e 0x1fd41058bfb00c2))) (q (q (w 0x1e9435986b9112e 0x244c0898c650b06 0x2932339c6010f32 0x204c3c881dd078e) (w 0x15fc2be8b6d1152 0x160c06f80e90ce6 0x1e643ac84390d7a 0x10e60db86010f36)) (q (w 0x135c26c844d1065 0x136422688428b07 0x1e6c4a5886710ba 0x30d235ec4390c02) (w 0x216c42c86bd01be 0x19ba35ec439036e 0x42c18481ad0726 0x1a44334865900ee))))) (q (q (q (q (w 0x111c2268ca50906 0x136448e89e10936 0x21a203bc11309ae 0x6b6489886710ba) (w 0x207c2dfc3f70b7d 0x3840d6886510de 0x244c35e807701d6 0x1ae4345894b0eb2)) (q (w 0x1e943cd87990f46 0x2174433885b0c02 0x226203bc1b70872 0x6b644888050a7e) (w 0x7cc11f82510431 0x120a0dbc29b169e 0x10d466d80110a3a 0x2e0a14dc10d0226))) (q (q (w 0x1e6418c829b0a06 0x126c3d2868b0542 0x1e6c4a584d709b2 0x252c26b86eb0c02) (w 0x311214dc6010f36 0x1e6421cc0110a3a 0x44c08880eb01c2 0xa6c27986010632)) (q (w 0x44c08884388d7b 0x125c54244398632 0x1af426984390dd7 0x18043cd894b0f32) (w 0xa6c09680e101d6 0x20f437584d28873 0x2314169823e8d7b 0x23344c0853f040a)))) (q (q (q (w 0x209c18689d3113e 0x10e400388b71012 0x1acc03b8109025e 0xa6c07486010f4a) (w 0x19645a78880825f 0x220216cc6a505b2 0x1474350801103e6 0xb6441e891304ae)) (q (w 0x3ac070812f03f6 0x1acc3cc89130536 0xc6403b86010f4a 0x170c2c2839884af) (w 0x29ac12e857b19ae 0x95c281883d0a02 0x1c644e5868b0d72 0x13443d087890f46))) (q (q (w 0x3ac07082d90942 0x1dc3d286b30536 0x4bc27081fb0632 0x95e30087991226) (w 0x6da12ec7510f21 0x193c32b86a70d46 0x147651986348873 0x17d438e860f115a)) (q (w 0x127424b88b1007a 0x2a122c2c94b09a6 0x100c2c241318262 0x325c5a7823c8b0b) (w 0x195c1cc86a3041a 0x220417f8c068dd7 0x22241c286eb17f6 0x111424b81310b0a))))))) (q (q (q (q (q (q (w 0x1e2445488250906 0xb6427080df0f42 0x3ac070812f03f6 0x1acc3cc89130536) (w 0x134c18c80770f4a 0x18043cd894b04ae 0x113a098c12b0bf2 0x4e42848071092e)) (q (w 0x1d2434581310376 0x7ec16c87090f46 0xa6c07580e1025e 0x1e9435987991226) (w 0x95c269831900ee 0x4c6300879b1296 0x220212bc03d0e39 0x1e943598bfb16d6))) (q (q (w 0x8fa2c2c7991226 0x20f2375c23d169e 0x18c23fac4f1173a 0x227431d81ad1466) (w 0x20265c48b3916c6 0x14dc413c2a507c5 0xd1c1a285d9060e 0x193c1cc86f1041a)) (q (w 0x1ae45c488090b0a 0x1e843c489cb0f4a 0x10243cc891309c2 0x37c2278497093a) (w 0x244c0fd82d90e12 0xc643d286b30f32 0xf1c17988f48b0b 0x204c41887d104f2)))) (q (q (q (w 0x4e424181b90af6 0x1614038844508d2 0x4c420487f509a6 0x4bc0fd84e105b2) (w 0xa6c07480eb01c2 0x1acc4a589130f12 0x1e6c3cc87a10d16 0x1dc18c86010f4a)) (q (w 0x9c2358704825f 0x9c23589ea8263 0x4ea0fdc4e1026e 0x1a2c4218503004e) (w 0x252c26c84d70f4a 0x217414dc6010f36 0x7ea2c2c12f10ce 0x7ee26b84d90936))) (q (q (w 0x1c8441e8bb30a11 0x4440968cdb0ca2 0x1e6c4a5886710ba 0x3ac30087a30e92) (w 0x4b6097858501c2 0x11c32c86bd0905 0x217442d81bb0272 0x252c3d2868b10ce)) (q (w 0x161407080eb0f36 0x1e64489812d09c2 0x3362096c12f0c02 0x11c22c8139089e) (w 0x1af639087070ca2 0x1f7c3188c2d0859 0xf1c31d853f0742 0x1c2601e81c507ee))))) (q (q (q (q (w 0x2004096881f10de 0x4bc431858501d2 0x195c185407780ee 0x4be2258a58825b) (w 0x21cc59c8b47110d 0x4e42f981bb0ce6 0x336c2bb806110fa 0x1a2c39084830ca2)) (q (w 0x18043cc89130f4a 0x21fc14d80e101d6 0x1e6c4a5812f10ea 0x6ec542430b8c02) (w 0x10ac4c583828b0b 0xfdc0e283cf0c76 0x161443988870ce7 0x120c41e84d3092e))) (q (q (w 0x3ac070830b05b2 0x21fc410829b1436 0x252c3d286b310ea 0x18043cc89130f36) (w 0xb6603b85f90256 0x42417f83871291 0x2e343c88673112a 0x23f4409883113f6)) (q (w 0xa6c281857f0afa 0x28140b480ed09ae 0x1e94345879905b2 0x1dc300879b1296) (w 0xca20b4c5f90256 0x180a16cc3ad03d2 0x3b414d430b808e 0x5a442b885d10ce)))) (q (q (q (w 0x2d742c0407780ee 0x1184441458185a6 0x223c484882a8c07 0x1fe03f877c8ce7) (w 0xdbc07f83c71565 0x3fc1ae89ba8fa3 0x20261ae89ce8feb 0x834382802d0479)) (q (w 0x3112419c13108ae 0xb4c59448438892 0x201c3fa888890d3 0x1dfc2c048819162) (w 0xafe15f86cf18fa 0x160644c89091069 0x8ae3a8838f0455 0x92645882370491))) (q (q (w 0x46244bc38f0f21 0x20f44f5867f0006 0x1fea08cc49b002a 0x1f420e8c7e303a2) (w 0x1f4640d867f839e 0x22ae1b183f106a1 0x19fe33f89391035 0x20f2440c8810fcd)) (q (w 0x19fc0e848c18cb2 0x2272462c8810cff 0x16245de48d78b3a 0x3112471c6271736) (w 0x2ec227cc0ef09f2 0xa412048ed8046 0x15f43c848f78046 0x18e44cb48fb8afe)))))) (q (q (q (q (q (w 0x23fe30787db0fee 0xca2160c2c10d7d 0x10e2490c1df075a 0x163a21cc02b088e) (w 0x7943d6832904fe 0x1ecc0ea87b49393 0x220443941d589a6 0x8fc15185c69103)) (q (w 0x1b3c0ec49cf8586 0x1b3c12e49d388ae 0x17d41ab425d93a6 0x20141e788889467) (w 0x61601e8184947b 0x1afa526c03d07f5 0xb02166c2cd0586 0x27d440842c18596))) (q (q (w 0x164c56a852b0a22 0xea417c42cb807a 0x11ac21c42f9875a 0xeac20a443988ae) (w 0x120c356821894ab 0x81c35f421988ae 0x126c3824acb8476 0x285a577c4d709b2)) (q (w 0x78c4b54b49841a 0x2efc5654b4d81e6 0xc0419083ad0752 0x2d761ca87909597) (w 0x2e7443f4b638682 0x97444b832296d3 0x2dd64e98843060a 0x4c638281311971)))) (q (q (q (w 0x22b25bec33f0825 0x20325bfc8a30aba 0x2e1e2ae8ad5079e 0xf3c2168a1f05d5) (w 0x2394407882d114a 0x1c5444142eb807a 0x220a38ac87b110e 0xcd20ebc80303ae)) (q (w 0x2c525cdc36f1556 0x22642cd85f507f6 0xf43078c1b0c3e 0x2e761818bbe87f7) (w 0x262a5bac45916e9 0x2244472882d0c72 0x2e144fa8ca09743 0x5942588bf10b66))) (q (q (w 0x7040d181a70c6a 0x20d440b85f50806 0xfec31c87f71132 0x2e8e01e860f1742) (w 0x16a451980550459 0x18bc31885e50b5e 0x33943ec4a338bea 0x23f402080ab0232)) (q (w 0x228423b41199072 0x8407e844f08ce 0x69c0b081190efa 0x100c0e087070346) (w 0x227441c881b0e42 0x137c5d188fd0ff6 0x126c27880150212 0x48441a41198a02))))) (q (q (q (q (w 0xfec31c87f71132 0xc92450cba11746 0x40f18131173a 0x1b3c5ba89eb0006) (w 0x46427088a111fa 0x1acc00a85f9140a 0x1e6448987a50db6 0x126c27887a30e32)) (q (w 0x1e6c4a584d909ae 0x13c445041198c02 0x1164421413181e2 0x14d41654843888a) (w 0x175c285859f0b5e 0xaf40ee84b50a56 0x10c11f823d08ee 0x5426f867d0092))) (q (q (w 0x223a165c5930c1e 0x23aa29ac82b1316 0x138455d88430a8e 0x18e42ae85350596) (w 0x18d2165c443002a 0x7045c281a70962 0x13ec27e81210806 0x226440b88350bea)) (q (w 0x22845d082cb0fee 0x244c307813109a6 0x39407980f11396 0x100c51981a68263) (w 0x2045f645358242 0x17c02784770efa 0x119c42184e502a6 0x5c3be404f91fa)))) (q (q (q (w 0x6f43ec80af0156 0x27ac24a84970a12 0x1d2438c84d1009e 0x13e01e88fd01be) (w 0x23722c9c4591075 0x20f459285930aba 0x5940b0804f09a6 0x100c0e081a3034e)) (q (w 0x240c40d88390242 0x23f43fd88e9113a 0x1acc00a85f90262 0x1e643cd894b0f4a) (w 0x3c430087a30e32 0x1dc08c80e501e6 0x24845cb8b5a809f 0x4660f284d70f5a))) (q (q (w 0x752098c04710ed 0x20d20eac7591296 0x175e44c85939316 0x18e441186f5105d) (w 0x262c37488928deb 0x1c843288cd10dea 0x272c31c81d50896 0x1d640f28b6d0f32)) (q (w 0x64a0eac6010f36 0x9c45c284fd0146 0x2fc42d984b113ea 0x69c31a816502c6) (w 0x48420181c10346 0x226440b88350bea 0x5430781d50fee 0x39407980f101be)))))))) (q (q (q (q (q (q (q (w 0x10c11e41d5807a 0x10e09884e10092 0x46407980e5102a 0x5402781e516da) (w 0x1e9436d86b300ee 0x244c3cd87591296 0x2392027c6010f32 0x14d208cc90307f6)) (q (w 0x1fec44e88390392 0x46450288a11162 0x4665cf84d709e2 0x175a098c5f51479) (w 0x2e8427884d30596 0x73c29a42cb9142 0x2274481881b1072 0xb2c1fdc8b10ff6))) (q (q (w 0x46407880f301ca 0x4664e58913173e 0xc144e486510ee1 0x13641928b97089a) (w 0xfea165c1e509ae 0xb2c0788b9f03aa 0x46448981e50086 0x1acc3d18719009e)) (q (w 0x1e6c4a587590f32 0x5430087a50db6 0x1644459404f80ee 0x135c26c89210936) (w 0x12742e5411985a6 0xb2e4f5849703ab 0x8021fdc3a70a79 0x64c2f1852b0072)))) (q (q (q (w 0x75424140398c4a 0x12742c841d5963a 0xc7c3d885050b96 0x754592804303be) (w 0x21a43cc89130d66 0x1e843c4811905a6 0x1e9436d879b1296 0xc7c02142018c02)) (q (w 0x20f42818b250f62 0x244c359820109a6 0x46416988690f32 0x1e6c4a587a10f12) (w 0x46630087a50db6 0x8060278077002a 0x14d644887031149 0x277a29ec5e51155))) (q (q (w 0x2092098c9330262 0x183c31d8889127a 0x9e42cf81310baf 0x14f431a4131802a) (w 0x20e41f885f50242 0x4c445887fb113a 0x13cc28082790b3e 0x2092098c01509e2)) (q (w 0x311a29ec8891316 0x7245ab842d0b12 0x167c3f28823147a 0x2ce45a386310bea) (w 0x13f401c47718a7a 0x27d41388b3f0b36 0x5940b182b90962 0x4840e081a3034e))))) (q (q (q (q (w 0x22243f38825100e 0x1dc42eb863b0c52 0x8fa01cc03d0a6a 0x5441028af900be) (w 0x73c0908947176a 0x227440d883906c6 0x110c01c88b10ff6 0x4c426b84d301be)) (q (w 0xc6403b85f9140a 0x1e6c4a587a50d66 0x16e430087a10f12 0xca201cc201009e) (w 0x1962027c1df0766 0xc9422684a1060a 0x79426b84d90f5a 0x112c2414131802a))) (q (q (w 0x1d640988b2516da 0x5436d879b1296 0x1e6448981e50086 0x80630087a50d66) (w 0x8042698b970e41 0x4c407980e50ca2 0xe40f28b6d0086 0x1b6c3598077002a)) (q (w 0x1e6c3ac894b0f4a 0xe630087991226 0x1382098c1150cdd 0x19445ba8201822a) (w 0x136424d872113d6 0x244c3cd894b09ae 0x23ec3d286db169a 0x18041808bfb0f32)))) (q (q (q (w 0x128610683988767 0xe543934629868a 0x27cc29d82430f22 0x104a337c3011396) (w 0x1384337833f0466 0xc7c5a4845d0b46 0x1c0408c8acb03be 0x195c48986b30d72)) (q (w 0x134c22287810e1e 0x1e6c4a58b25107a 0x19443cc88fb0e42 0x1b6c5a683b301ca) (w 0x18041808bfb0f4a 0x18a626f86288233 0xbaa337cb7f1149 0xbae4168b2f07ee))) (q (q (w 0x2e1c41a85bf11dd 0xbae084866f05d6 0x23cc1fb85a91955 0xbac45889031072) (w 0x8cc05c85c7173e 0x2a419089f3046a 0x96c1c783950b4e 0x90c3c8860b0e4e)) (q (w 0x6fa05cc7810602 0x169400685cb05aa 0x834645853b054a 0x46431484e10172) (w 0x111424b849d093e 0x19ac390883d09a6 0x193c32887810d2e 0x3c40728b250c96)))))) (q (q (q (q (q (w 0x1ae403b80150766 0x244c3cd894b0cda 0x1e243d187491396 0x1e9436d8b4d0f42) (w 0xc045fd879911f6 0x1b9a05cc0390c02 0x2c943288721107a 0x2e40f2896b01ca)) (q (w 0xc045a688fb17f6 0x1e6403b80150072 0x1e6c4a587a50db6 0xfc431740398c02) (w 0x5460440b98bea 0x116403284748233 0x96e106853a8467 0x138455d846b036d))) (q (q (w 0xbae38e88f4836f 0x194375804909c1 0x1b3c4f586a308b2 0xe9c4b740498002) (w 0xece1698604872b 0x167c1d985d70ee1 0x13cc450860f04f2 0x13c427a85010a06)) (q (w 0x252c3a4878909ae 0x18043cd87a30f42 0xe403b8a67002a 0x14ee091877c88d7) (w 0xbae01e82eb1129 0x33c35186ab036d 0x19f421c84e0836f 0x21ca21cc02b002a)))) (q (q (q (w 0x10e22d4c8711882 0x111402486cf036e 0xb2c0dbc0150056 0x27aa165c8f7002a) (w 0x6de0158015036e 0x4b44f681dd0085 0x1fcc47d835d01a2 0x244c06f801504c2)) (q (w 0x140416584d2825b 0x167c441846105a6 0x2d1c31a863910e6 0x183c2fa84031316) (w 0x98643f88711042 0x10e612b85810fed 0x10e4165c2d30595 0x4b60158913025a))) (q (q (w 0x14240da82cb0359 0x4b444a81b7092e 0x2282096c91309a2 0x1404281860f0766) (w 0x4b426984f109ea 0x1e843c482610e92 0x252c3cc89130f46 0x18043d286b30f36)) (q (w 0x1f9c4848824825b 0x10aa0dbcb8b035b 0x2ce41e481c90c76 0x1f94411888906de) (w 0x1e24130812d036e 0x1e84359894b1226 0x18043d2879b0f32 0x18ec2d4412d81be))))) (q (q (q (q (w 0x4b453341b790e6 0x4b601c807708d6 0x8f2130c1151665 0x2c1c32c802d004e) (w 0xac42183988597 0x10e62a389028767 0x82c235c0470dd5 0x82c23584e08b03)) (q (w 0x11ae34e864f022e 0x21ec43e85471105 0xfae01e83ea8b53 0xfa2138c03d04e1) (w 0xf437743e9807a 0x175e01e89f48b8f 0x2aba1dfc03d077d 0xf43d54605807a))) (q (q (w 0x1a7601e8abc8c53 0x2bfa373c03d1581 0xf44f146ef807a 0x1dc601e8b0a8e3b) (w 0x2bb23d5c03d15e9 0xf454a4815807a 0x21de01e888c9077 0x2a6a00bc03d002d)) (q (w 0xf44c8488d807a 0x22ce01e8a9c9157 0xba23efc03d0fbd 0xf400d42e9807a) (w 0x7601e801c8037 0x2f824b5c03d15ed 0xf40414991807a 0x1efe01e87be8107)))) (q (q (q (w 0x2b122e7c03d0b9d 0xf45ef49c9807a 0x1c7e01e871e93c7 0x108a39fc03d0e7d) (w 0xf45034423807a 0x1ea601e87a893db 0x29ea1ddc03d0775 0xf459d49f5807a)) (q (w 0x259601e8964940f 0x39a148c03d0521 0xf463540e7807a 0x1b9601e86e49467) (w 0x1b2201ec03d1401 0x1a7c5b982c104ea 0x10c2c0840d060e 0x1c2c1d9884317f6))) (q (q (w 0x1e9435986b908d6 0x1b2601587991226 0x1034183869f0599 0x210c3858bfb0b02) (w 0x1e94359846b0766 0xb3601587991226 0x8ec0ee8b810cdd 0x2d8a2c0c2ff067a)) (q (w 0x16043c8466f860e 0x304c33787270582 0x1a6c32886590dd6 0x902160c0150c96) (w 0x5d40d98c1305b6 0x57c12a838f03e6 0x81c19e87910e4e 0x4434786590582))))))) (q (q (q (q (q (q (w 0x4600a864b0d36 0x170c2e5829f0b4d 0x111424e849f0022 0x90c24184e1092e) (w 0x1ae459586590766 0x37c3d087890d2a 0x11ac3bb86cb09a2 0x1acc3cc89130056)) (q (w 0xe409686010f4a 0x461188169002a 0x45c27082cd0d91 0x5a400a80390022) (w 0x4b430087991226 0x72431440118462 0x238441888a906de 0x8c40b480110fe6))) (q (q (w 0x21cc2df887c8023 0x2e3c3c8415f9042 0x1c3c12986f302eb 0x2d7412e42438e16) (w 0x90c22e844513a6 0x98427088fb040e 0x2408a80d1160e 0x5401c815f0022)) (q (w 0x244c3d286b902d2 0x8c409686010f32 0x304c0d985088023 0x1d242418497088a) (w 0xb2c59584d10f46 0x32ec325869b0dd6 0x1ae458387991226 0x83401c8169002a)))) (q (q (q (w 0x18043d286b30056 0x96a121c231025a 0x120412ac57b1066 0x8345838cbb0486) (w 0x1ae40b480150022 0x272c48987a50d66 0x8c409686010f32 0x90e49c82488023)) (q (w 0xa7e58388ed01e9 0x834591824302bd 0x1dfc33a829f0487 0x13cc5b486cf0d82) (w 0x134c27884f50a02 0x5a400a80390022 0x252c3d286b30d72 0x18043d087890f36))) (q (q (w 0xb2a008c231025a 0x12441e877f0486 0x14042798b690d9e 0x135c26c84f109ea) (w 0x5a400a80390022 0x252c3d286b30d72 0x1e243cc89130f36 0x8c409686010f42)) (q (w 0x120c24b85088023 0x545958659036a 0x103c20642438056 0xd1c24b84450a12) (w 0x45c105804909c2 0xe4235870b0486 0x1acc35c8169002a 0x1d243cc89130f4a))))) (q (q (q (q (w 0x8c409686010f46 0xb0601584d10022 0x94e129874b0f21 0x1c2c22e844504b9) (w 0x98427083df04a6 0xb04004811501a2 0x1e9435c8169002a 0x4b430087991226)) (q (w 0x2d92160c0110462 0x23ac47a82cd8be6 0xc1c44b42db90d2 0x271419c8790867b) (w 0x160619e8bbf0ea2 0x19ec0ec8c57053e 0x140c279883d0d9e 0xe416084d309ea))) (q (q (w 0x1c043cc8169002a 0x252c3d286b30d72 0x1e2400882db0f36 0x8c409686010f42) (w 0x315c2c082ca8583 0x20f4367804903b2 0x135c26c850309e6 0x5401c82db0582)) (q (w 0x1acc35c870102d2 0x244c3cd894b0f4a 0x18043d087890f32 0x7660088231025a) (w 0x1bac24b846f0e09 0x6d434d84d30a12 0x23b4595864b09ea 0x95424142c1802a)))) (q (q (q (w 0x135c26c84f30596 0x8345838cbb0582 0x272c3a4801103b2 0x1ae4359894b1226) (w 0x1e943cd87990f46 0x5401c812d0c02 0x2372008c23102d2 0x9820ecc4450a96)) (q (w 0x196410380d102ea 0x124379802b0596 0x244c241872103b6 0x23a40ec88f282eb) (w 0x5401c81750022 0x1ae43cc823102d2 0x180447e87a50d66 0x5d6118812d0022))) (q (q (w 0x9e20edc27d03e5 0x1dfc14f89031646 0x2e24367867b179a 0x1404279883d1036) (w 0x252c3c484d309ea 0x1e6c3d086b90d66 0x20e42f986010f4a 0x23f444388b111e6)) (q (w 0x5401c8175025a 0x5d6008823102d2 0x7ce00a80cf0cf9 0x1f9212ac45d09c1) (w 0xcd413ec35906de 0x76c11d42c19556 0x117608d877c83b7 0x10c0b686a1169d)))))) (q (q (q (q (q (w 0xe407a8b2b0cf2 0x1acc1188169002a 0x18043cc89130f4a 0x77415e823a82db) (w 0x2ea237c335084e 0x304c48181b305aa 0x111424f871f0152 0x120c14c86eb092e)) (q (w 0x2aac335869b09a6 0x2cac32584f90cb2 0x32ec476846f08d6 0xdbc0e483f7160e) (w 0x1fec4588839041a 0x244c09688fd110e 0x1ae4359866d1296 0x18043d2879b0f32))) (q (q (w 0x8c40b480150072 0x2a60ba80df0022 0x22c205dc1ad1111 0x20cc63e41758022) (w 0x5401c80491086 0x1e94359823102d2 0x6b630087991226 0x8345918279173d)) (q (w 0x1b3c165842b0efe 0x13cc41e8b890092 0x135c26c84f50a02 0x244c3c481c907ee) (w 0x20e435c86b31296 0x1e943cd87990f42 0x221c3fd836f0c02 0x5401c812d11fa)))) (q (q (q (w 0x2a4008823102d2 0x49c1a640a982ea 0x201448487fc82eb 0x1ae4670816c88d7) (w 0x90a0b6c6010f4a 0x11be13083470416 0x1b0a27cc2d30b95 0x124121458187c2)) (q (w 0x135c269849701c6 0xe40da84f50a12 0x1e943598169002a 0x1e64489879b1296) (w 0x23f430087a30e92 0x16fe00880a90462 0x27ac0d680d104b9 0xf7c3cc891309c2))) (q (q (w 0x16fc0158b7908de 0x135c26988fd002a 0x1d24008879b1296 0x18043d286b90f46) (w 0x8c409681690072 0x5b447981d90152 0x252c26b84d30056 0x23a409686010f36)) (q (w 0x2a62df80110462 0x2c8c47982790871 0x1b3c3bf88e9041a 0x124165416d91fa) (w 0x19ec0b6829f09b2 0x2a428084f3107a 0x1e2409688fd0b7e 0x1ae4359894b1226))))) (q (q (q (q (w 0x1e943cd87990f42 0x5401c80110c02 0x28ca008c23102d2 0x18ec2ee404995be) (w 0x299c5a381b7046e 0x6dc1b788811672 0x38c4408a6703a2 0x18043cd894b09ae)) (q (w 0x145411881690072 0xf2419a40a98022 0x10c05d827d03ba 0x1c845338651036e) (w 0x113422580a9002a 0x4411881690072 0x1e6448987a50d66 0x1e6c4a584d701be))) (q (q (w 0x1e6c4a584d30c02 0xe3412a40a98c02 0x1b0a05dc009022a 0xd1c0f0840d053a) (w 0x10c66884e1060e 0x194408b8bfb0416 0x1c84367870d0176 0x244c3d286b30d72)) (q (w 0x2ee30087991396 0x307a096c15f110d 0x2c7c106866f104e 0x2ea0b6c9cb0a1a) (w 0x2864269844d0896 0x18043cd894b035b 0x8c40b480150152 0x23140db40a98022)))) (q (q (q (w 0x76627884f514ce 0x7620dbc1b7110d 0x1454118803902d2 0x25ba0ecc0a90022) (w 0x183c2d385a30586 0x19fc4588249046e 0x1bcc3bf816d025a 0x140c279883d0d9e)) (q (w 0x5401c84f50a02 0x2a4278851502d2 0x1e9435c87990462 0x1e843c487a30e92) (w 0x2a600881d90c02 0x33442878ccf0719 0x8c40b480150a1a 0x1d644a587a50d72))) (q (q (w 0x18043cc89cb0f36 0x82c11f416d8022 0x16242e087b083b3 0x167c23085c50a0a) (w 0x100c3fb863505a6 0x1f7412b860f0bea 0x70441142498fca 0x313c22942558fea)) (q (w 0x2f2c13ec6250956 0xb0e30783d50326 0x8ac39142cb88d6 0x34415f8c7d0a1a) (w 0x1b3c0f9824309c2 0xeac493422b802a 0xe4452a42bf8ea2 0x6d415f87910d76))))))))) (q (q (q (q (q (q (q (q (w 0x2402180f50a32 0x1c8436786770456 0x2864269844d0896 0x5a400a803909ae) (w 0x1e9435987010022 0x272c489879b1296 0x18043d187490f32 0xb2a115c0a90462)) (q (w 0x92423580ff04aa 0x18e42cf86028493 0x183c201898b0c6a 0x92443888210bea) (w 0x8ac27884f50a02 0x145401c816914ce 0x18043d087890022 0x6b2115c2310152))) (q (q (w 0x252c0088169002a 0x8ac11886010f36 0x113422380ba835b 0x441188169002a) (w 0x9260d684f30456 0xafe2758b6116bd 0x148c165c27f076d 0x11e4130823507be)) (q (w 0x118415f80bb01ea 0x92426c829f1646 0x1bb43b9877f18ae 0x13cc41e86cf0cf6) (w 0x6b427a85010a06 0x5401c822b02da 0x1ae4380801102d2 0x1d644a587a50d66)))) (q (q (q (w 0x1e243d187190f36 0x8c405486010f42 0x5c00e87928153 0x28cc56f871c8177) (w 0x6b613e819282db 0xb0a115c65704d1 0x20c211ac0ff0382 0xdbc31d888d0392)) (q (w 0xb6c58f82ea8493 0x1e844e5878910d2 0x92445486010f32 0x1fcc2bd80110a2a) (w 0x8c401c887f02d2 0x1f82008c0a911fa 0xb0201cc01100ee 0x15dc241407783ee))) (q (q (w 0x134c5aa80e10896 0x2e4a054cc1109ae 0x22c444e88f3061a 0x1e644a589130152) (w 0xe43fd86010f36 0x17245ad851e82d3 0x94414e82a503da 0x176418383e30a0a)) (q (w 0xd1c09c869f0de6 0x11c390848317f6 0x31942258c7d009a 0x1e2450c84d30152) (w 0x1a2c4a587591226 0x1e643d080eb0d72 0x180414d87a50f36 0xcdc00387fb0226))))) (q (q (q (q (w 0x5a618c801102d2 0x1e644a589130151 0x3b444342498f36 0x1e6c4a584d704d3) (w 0x5a60b487fb0c02 0x9f64398c8f0fcd 0x21ba14eca4302d1 0x32ec479429f8022)) (q (w 0x93c071821f0ca2 0x2e6c19a82dd1712 0x46c08f877d03ee 0x23740e48091167a) (w 0x113422587211072 0x252c4898a1909a6 0x37c2fd879b0f32 0xa7409580150bf2))) (q (q (w 0x5a4008892b053e 0xc045fd421f938e 0x544090889d053b 0x237459281c90122) (w 0x112c24188871072 0x1e6c4a58a1909a6 0x4ac00a829f0bf6 0x87e06f821f02d2)) (q (w 0x4410f837910dd 0x5a645889c702d2 0xfaa10fc29d1649 0x10bc21882bf878a) (w 0xb6e1f5842a8583 0xb0416e82e51556 0xbae4978aba8583 0x10d4542800d1855)))) (q (q (q (w 0xe362fd87a30e92 0x1fec64c80e91711 0xe40b480df11d2 0x16bc3024391938e) (w 0x1904177863116f6 0x9a43fd443987ee 0x10c417283ea84d3 0xe44134446f8856)) (q (w 0x17445a54391938e 0xfdc31885af0c0a 0x20040e7881f0c82 0x2143c5447981e2) (w 0x2cf41278835023e 0x18bc31a84250566 0x2aac2f085e507d6 0x32644b28331078a))) (q (q (w 0x23940b383b903f2 0x162428e416786f2 0x14ac20f85e10bca 0x7e464c85e70662) (w 0x6ac28282c111d2 0x134c221802b071a 0x1e6c3d0894b0f12 0xb061bc80df0bf6)) (q (w 0xbbc1e2c9831071 0x17e416081670c82 0x30c20b3c0df06f2 0x6941d2811f0bc2) (w 0x259450681630346 0x109c16e82ed05ca 0xb061fb81cf06f2 0x190417783790789)))))) (q (q (q (q (q (w 0xbb61c8829f1206 0x20e407882c11035 0xbbe16381be8583 0x7521e2c1210079) (w 0xc845928c1504ea 0x1b6c0088301053a 0x17ec3d087890f4a 0xf1444e441f81ca)) (q (w 0x206c1e5841f07ee 0x5416083a71072 0x252c26983790256 0x221c07885fb0f36) (w 0x5a41c8829f02ce 0xf20b3c9c705da 0x18ba0b4c1210806 0x48420189490bca))) (q (q (w 0xbbc35f42c18bea 0x30dc0d342ed8d32 0x48420189490f6e 0x22c2177c5f50da2) (w 0x28f450e416782ce 0xe464028b391046 0x57c5fd83c9178d 0x134c27080a90766)) (q (w 0x1e6c3cc894b1226 0x1c1c881130c02 0x37c31d860f0172 0x57a1c8c0e101d2) (w 0xe441b686010492 0x1f220afc03903a2 0xa743cd8b251296 0x57c07687e50c02)))) (q (q (q (w 0x18ec30780b9000e 0x17220afc167138e 0x10b43fb84bb057a 0x10e439087890b3e) (w 0x1e8431883cf038a 0xa741fb87db0ca2 0x3c407980e50c02 0xe40e887e50fba)) (q (w 0x18ec30780b9000e 0x20b44fa880e8493 0x18ec1b683c91932 0xf163c485c48723) (w 0x1e842c4859f057a 0x18043108631085a 0x75c1e783f7038a 0xe4443d8a1b1042))) (q (q (w 0x37c12480e901da 0x271c31d860f0072 0x25920afc16702be 0xcd419785c7061e) (w 0xef44b241d78792 0x9260e4898308de 0xe461bc863b1042 0x1d4a1e5c73f12fd)) (q (w 0x10ba212c017003a 0xf341de83eb12ca 0xf2a213c63b08de 0x93a1e5c3c90c76) (w 0xb940fa85b70a82 0x2c3c229862b04ca 0x51c27f848d0796 0x2d5c07f846f094e))))) (q (q (q (q (w 0x183c1e4893903ae 0x269a0a3c3790c76 0x12742e144eb9256 0x21ac3908b1d0a33) (w 0xa7423c86510cb2 0xac275885701ca 0x167c26b84d301be 0x1e84318894b0f12)) (q (w 0x18040e483f70f36 0x540088859103e 0x18ec30780b90256 0x75c06f89c688f3) (w 0x7244ae44eb86f2 0x168e1bc84270a3b 0xe442d18ae51409 0x59c0af847909d6))) (q (q (w 0x25941f5842882bf 0xf240a383b90742 0x25920a3c3790c76 0xde6218842b07ce) (w 0xef437789651325 0x194424c43e786f2 0x22943008bfb0f36 0xcd444482ff03f2)) (q (w 0x201c11b89bb065e 0x37c07480eb01c2 0x1f9c008885b113e 0x227c14d447984fa) (w 0x254405488a68933 0x319442188a30ab2 0x1e644a5891309a6 0xd6c30088890f36)))) (q (q (q (w 0x227c24c80e108f2 0x9f43f3801110b6 0x2e7a054c16702be 0x2ffc3b8427d991a) (w 0x12662028c8088f3 0x178419784eb8e3a 0x16fe3078bd108f2 0x9f42df8c8d1159)) (q (w 0x9f60d581c70f8e 0x18d41568b6f049d 0xcc438e85e1080a 0x1dec04281f7066a) (w 0x9f459e811b023e 0x254213ec60f0bf2 0x134c241844b088a 0x1e6c14e894b164a))) (q (q (w 0x70417788890c02 0x9f443980f1100e 0x4442d889f01be 0xcf213ec825138e) (w 0xbb44d2833d8a5e 0x6fc13b82c70b4e 0x142420f81d50b86 0x1e9435c8799173e)) (q (w 0x1e843c487a30e92 0x1a5c3c08651140a 0x112c07980e50c96 0x2c94241849d092e) (w 0x252c269829d09ae 0x9c20dfc6010f36 0x166c1c482c7880a 0x167c49d82ed0c62))))))) (q (q (q (q (q (q (w 0xe342e183a704ee 0x1574456841f03aa 0x127445288a3037e 0x120c2258497088a) (w 0x3cc0728b250ca2 0x1e2426b84d3140a 0x1e6c3d0829d1296 0x9f44bb89550c02)) (q (w 0x227c0b38011104a 0x2a6054812b02be 0x22f20afc7ab1331 0x1dc20b3c5e1061e) (w 0x7d425384530e9e 0x24ec31185e102ce 0x183c007832f066a 0xe7c0d3415f82be))) (q (q (w 0x1f920dfc11f0166 0x199213bc87101da 0xc4c1d2834f032a 0x9f62fa803d04e2) (w 0x2082176c5870fe1 0x19421c4c7dd01da 0x3840878139194a 0x1a2c13b821f0fc6)) (q (w 0x43e3cc89130f4a 0x2714328811716e5 0x120a1cfc3e104c2 0x125c2828721021e) (w 0x16143fd410f8056 0x134c4e3810f074b 0x17ec3cd894b16aa 0x170655d89ea8a5f)))) (q (q (q (w 0x138406781170485 0x157c2b586328b8f 0x12c57445dd90de 0x134c00885dc8c07) (w 0x19242fd879b1296 0x1c8a320c4090bf2 0x85c29886498ea2 0x98458383e107be)) (q (w 0x1aa407a80090612 0xac39086cf0cee 0x15ac4684665836a 0xfa335c44b088a) (w 0x1904054466d8132 0x227410f88868c83 0x17ec3cd894b16aa 0x704177467d938e))) (q (q (w 0x281441c881b0cff 0x125c241867d110e 0x2d544e3886f01be 0x17ec3cd894b09a6) (w 0x199427046978022 0xbbc41c469996f2 0x1b061b9886e8d77 0x21bc1b3867d0905)) (q (w 0x1e6c4a58b550d82 0x138233ec0110bf6 0x4e432c86c9808e 0x1b2e0dd80e119b6) (w 0xac5aa84830ff6 0xe92375c94b09a6 0x1a2c1d2c6eb092e 0x134c3cc89130f4a))))) (q (q (q (q (w 0x271c2fd879b1296 0x1962385c0a90dd7 0x2642c3881b01c6 0x7dc2ac803f11e6) (w 0xd4c08d811f0efa 0x12f43ec88dd0116 0x177448184c3071a 0x37c0088a851072)) (q (w 0x110c5aa87991396 0x1e6c4a584d30056 0x1a622eec9c70bf6 0x120c44e85dd036a) (w 0x244c3d286b90022 0x134c0158b550f32 0x271c2fd879b1296 0x4ac18c829f0152))) (q (q (w 0x159446e45dd8e16 0x1a66225844511d2 0x1e6c4a584d30bba 0x299a14fc29f0bf6) (w 0x1c2c095829f066e 0xf7c5e2429f8632 0x31c41a283b307c2 0x1edc08483b389c2)) (q (w 0xa7418088390fb2 0x6f444e888701ca 0x37c29786970a12 0x1d243cc89130d72) (w 0x271c14f886f0f46 0x1e944a584d316aa 0x4405485fb0f36 0x1bac1608838853f)))) (q (q (q (w 0xa7e32080a9053e 0x1a2c00886c10749 0x134c3cc89130f4a 0x271c2fd879b1296) (w 0x19f429743a58152 0xeca1d2c0a9074a 0x107a1d9c30101ca 0x1e843c481d50822)) (q (w 0xe92208c5fb043e 0x134c008886f0d32 0xa7c2fd879b1296 0xd741ad8038874b) (w 0x1b2c24b8482883f 0x244c3d2868b0b0a 0x134c0158b550f32 0x271c2fd879b1296))) (q (q (w 0x1c2c1b3829e8a5f 0xa7e00883a510de 0x13433883e1068d 0xe9607a8b2b0cea) (w 0xd141f08531042d 0x1b0a2c2c4df0686 0x242a2eec3a9075a 0x49410d877d077e)) (q (w 0x100c4a4834f024e 0x1ee2320c30d0bea 0x15ac04787f7118e 0x199454284b508fe) (w 0x110c307831908aa 0xc642fc84e90b8e 0x1ae401c829f0022 0x1d243cc89130f4a)))))) (q (q (q (q (q (w 0x135c3d087890f46 0x28643f684d30896 0x2a4300879b1296 0x2a429780070fca) (w 0xd0c20785ca8b8f 0xccc33282ff093a 0x1f6c5bc83d509c2 0x441c681b50a0a)) (q (w 0x7e4003829f0632 0x1ae401c85c70fde 0x1e243cc89130f4a 0x135c01580df0f42) (w 0x18043cd894b09a6 0x157c3fb80a90fca 0x171e01c85c70fde 0x171e2e3852f0151))) (q (q (w 0x37c4cc8a4702d9 0xe430785f5138e 0xa7c2e3841f061a 0x16141ef864882db) (w 0x24068826109c2 0x2600a80f516f2 0x32bc3d882750f39 0x2fec2ec830712f2)) (q (w 0x6d4071839f0486 0xc6400888590012 0x244c3ac87a50d72 0xac3d187490f32) (w 0x1aa433b86cf138e 0x252c269844b0e42 0x5405485fb0f36 0x1e4a13ac16d0256)))) (q (q (q (w 0x3344858b3d023e 0x201407a83d504aa 0xdcc06f812b0632 0x156444940cd9046) (w 0x16fa2e3c45b04ab 0x130c44c86498c72 0x138408483530f8a 0x38c54282430b8e)) (q (w 0x208c33980cd036a 0x37c09583190bf2 0x1e8c3a487991226 0x28644e384d30056) (w 0xdcc2fd879b1296 0x7743ce87b0819b 0xc1c1978331074e 0x90c5fd82ff0bb2))) (q (q (w 0x240da80e3073e 0x1ae406f83190022 0x1e6448987590f4a 0x271c01587a30e92) (w 0x1c8435486770d9e 0x1e6c4a584d30896 0x4ac00a80a90bf6 0x9d41b980cd02da)) (q (w 0xa7c22587210cee 0x134c0b6812b002a 0x2a42fd879b1296 0xd1c0268242819b) (w 0x12742e5840f04c2 0x21ac1c685050cca 0x20045bc853f09c2 0x4ac00a8319053e))))) (q (q (q (q (w 0x244c3d286b902da 0x1e243d187490f32 0x252c269802b0f42 0x2a44e385fb0f36) (w 0x138213ac01110c6 0x45c4f5835388b2 0x38c5428243092e 0x216413a85c7836a)) (q (w 0x4ac00a83190022 0x1d243cc891302da 0x252c269802b0f46 0x2a44e385fb0f36) (w 0x6d41c64275819a 0x157c1ea8899100a 0x27aa332c891001e 0xf54007425d84ba))) (q (q (w 0x19aa338c8e5102e 0x103c2e586710abe 0x97424b849d0a12 0x37c068826107be) (w 0x1e8c3a487a50d72 0x2de427087a10f12 0xac09580150632 0x271c3cd894b09a6)) (q (w 0x3462fd87991226 0x14241d3840f0501 0x127c0f8832f074a 0xc1c1a38497093a) (w 0x1344f586a105fe 0x90c421867917f6 0x2de427080d101ea 0x4ac00a83190022)))) (q (q (q (w 0x1e9435c80df0f42 0x1e8c3a487991226 0x1e6c4a584d30056 0x171c1b989c70bf6) (w 0xac06682750cca 0x252c489874909a6 0x1e6c3cc87a301be 0xa7c05485fb138e)) (q (w 0x5b409580150632 0x3462868520819b 0x59c07ac4051629 0x3c198871d0bc2) (w 0x2fc40d3416783f2 0x17cc1fe863102db 0x320a0f8c77104e2 0x10143184275880a))) (q (q (w 0x179c30d852a8503 0xdcc0fc800f02ce 0x183c2fa804882cf 0xe96523871d0093) (w 0xc344e380df065e 0x33614f80cd083e 0x10443f6855d0fed 0x120c22584450fde)) (q (w 0x14bc28487e3043e 0x1e8c3a48007021e 0x252c26b827709a6 0x220a087c6010f36) (w 0x1f8a207c7f701da 0x127650d87db01e2 0x127e43d80ed0fdd 0x43e05480cd021d)))))))) (q (q (q (q (w 0x189404d809d08a5 0x10145b3409d8326 0x27c3c945c78be6 0x6340b1816104e2) (w 0x161c12a461b8326 0x14542258a250232 0x216409587991396 0x32212ac6010022)) (q (w 0x2ac00d84e5098a 0x172c3c982bd0076 0x2642c4816102ca 0x64c312818d0956) (w 0x210c543403b8382 0x17e4272888f02a6 0x29dc1634665800e 0xff413842c78c6a))) (q (q (w 0x18c4338c4050cd7 0x22c2b286648ce7 0x1e6448988c70f8a 0x1e843c487a30e92) (w 0x252c26b84d301be 0x216430786010f36 0x224441181c10022 0x19942af88988ccb)) (q (w 0x39440282551122 0x4442c8871140a 0x1e6c4a584d309ae 0x87c00442558c02) (w 0x1b3c24186770d52 0x1e9435c879b0e42 0x2392332c7991226 0x142446884110ad6)))) (q (q (q (w 0x125c222886310f6 0x440b786650896 0xac3d18749000e 0x1e6c4a584d709a6) (w 0x43c12a812b0c02 0x19d6054829f019a 0x90c2c3855910f9 0x87c07188571446)) (q (w 0x4422584830cca 0x1d243cc89cb000e 0x135c269802b0f46 0x334300879b1296) (w 0x19de054810f0256 0x21ec33cca05101d 0x1e6c4a586750cee 0x33408782550c02))) (q (w 0xeca33ac0a9053e 0x1f045da829d0212 0x10242fc838110ae 0x244c3d286b9000e) (w 0x6f40d580df0f32 0x767 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,3456759802112509794809503356645026060241616900),(3,1491011),(4,312073352306889129885289641558681731123550584414838788),(5,75564874335441879613825181),(6,193521630421024),(7,8449455562006065258644),(8,991273),(10,548888),(11,119860593524869),(13,119860593524871),(14,119860593524883),(15,702641815212294172),(24,57128534157826009028796549),(25,4624924240484863793642370216673428),(26,65289521431600288649969817),(27,66800826099900788803485832),(28,11275534457),(29,18481338581560609755329319655873949031179886449392912180052022),(30,7010591510957923836054),(33,1540393803033378823),(36,9334881264245730042028),(37,1612345298024325127),(39,11363433064927097757716),(43,4990042273254063587134293620932776),(44,130881457447797740938911782),(45,131404995559591),(59,477899565477722475441953357848),(63,9298064320797154025604),(65,539803519761609985081052635269),(73,75263602133731558665928852),(74,8449437547608159887508),(75,30528771416412520993398789),(78,42041906563379013144303608042341171345),(80,140754267545831),(82,65289410679069454651039877),(83,9335174032858675683481),(84,66527567773760),(91,113260906021007),(92,140754267152567),(93,8043708269823003770934),(99,62871780364728738858016908),(101,435807185773826451725500874887),(102,99513923354716),(104,1603338098971279396),(105,15975105562108967944211),(107,1441187619047546897),(110,100067639189659),(115,58337607600936672474423449),(122,1153060609337974943),(133,1396149973036507155),(135,819738703186182236),(140,3911052046336774021126),(150,98962892128308),(151,22817841229),(152,15827554140711836352531),(153,3394345038496005259272),(163,1139516820744904857),(175,5192923314230082176985359044518036),(179,5132016665506314852020341729075348),(180,6789226072426266484889),(182,72544367756477362286616726),(184,96716463925149483609071637),(186,7010591510957521100935),(187,6752265019837868179496),(192,547232367410423296172934414472),(193,633892100386920383311192031389),(194,1153060608801169580),(203,1873523836016951304),(207,57429843203460139597349006),(214,5132068672287477190466749028606100),(219,98960341909556),(223,539804424943265118615793451143),(232,106113073053720),(234,123324010913295462690209840),(235,9334921797192333467796),(236,10920720216006590529543),(237,6004316232610755275095886044381188),(246,10773132750418941878276),(247,10773348923201055662084),(248,77380107676212551667146902),(249,1992356458997481521156),(253,6937425968304303876740808297332756),(256,188021186420755),(266,487301465229069176036661291519012751187972),(267,10847144907794660253702),(268,2150123606938564385632907805646854),(270,55617081744409742328004743),(271,15091134545641507037205),(274,571988146213632262875227684999),(277,17614319630945720442027993338986151940),(281,1477220814515675143),(282,76472970796814341351121049),(283,1139514621720789020),(284,20737073181),(289,58488181977756109082041701954087960582),(290,1612345298024652847),(292,77380587377133458709274777),(293,886464204214995786069468323910),(294,1387207095547764772),(297,15238780575619450617906),(298,5131900294305479627017421043802166),(299,139104395649205),(300,1121500773102297223),(301,13208364209364596613161),(302,68623545465425249083121153958574702596),(303,196269604307017),(304,170428463505427),(305,122406174453919455710953476),(308,138550545940501),(310,1112492474403037348),(311,846777897163456563),(312,12483674284),(314,1153017722612998294),(315,819754098428919829),(316,111225344864157482393108546),(318,41542228991624386956921828797813366936),(320,140753461698719),(321,9445872477612233072813),(323,22951780407),(325,41875671815411940733006092303873573012),(328,544741980185123671376401711252),(329,9445800424966601416864),(333,544993833457491988),(334,207261633257479),(335,138546586140764),(336,1261030437329993735),(343,9076626847213997645974),(346,7220817625389134070346962377752612),(351,106115691421877),(352,1153022671958827161),(353,76472970796814341418229908),(355,1126035162746159263),(357,11658833180482817392668),(358,16980517095),(360,58488323989284749049410166249490931756),(364,11363649248705133256724),(365,9445602263833815384224),(372,106115355779217),(373,187473645346838),(374,108207347042396888121933831),(375,55617339971800228359774356),(376,193519415459869),(377,1085473625686139025),(380,3300654586221255948571070830489630961832181764),(381,1080969475564830864),(382,139104932700348),(389,5354734420190529641733038620614660),(395,34154847944022551831978004),(413,1387144422915194909),(414,124825686516299126492553255),(420,3800344565246635327510),(422,855785096552431766),(425,188021387476999),(426,163283651395616),(444,77378373745326616365834400),(452,98966650945557),(454,299615645572626293971101155332),(456,9334921794992504774708),(457,155035367604251),(458,7464798320405253595339009984692256),(460,30830265051111516765470724),(461,7010483411371452121223),(462,75867068878839691840135316),(463,8052884172046511400401973916467204),(464,139103590424749),(465,9445859002551438721230),(466,76471531788648106408951956),(473,34438661942453687371375663435493727075194070376469),(474,139104396042430),(476,1031430430090764457),(477,9445602261633114284177),(479,103915996954781),(482,1914091971422289968),(485,9335137974922451001513),(489,824258248953766021),(492,306277763567206420),(499,77380587377133459648880800),(500,106115691282591),(501,12953575596),(503,74356059178275094828146838),(505,1612349146651205702),(509,1441256896803119152),(518,98538375230490662968623145),(519,1080962876816883733),(520,164715443085357705104317868599389565755413),(526,71335072983974559677186180),(527,101717107974265),(528,1396149973036736537),(529,1139516820946346144),(530,8043708269822064246824),(531,1139516820946231456),(537,65289410566464070132859025),(540,1085473624411070621),(541,112163609419908),(542,2150165694783578738792524186435588),(543,116008275722372),(544,124804368744580),(551,11953940561512800755716),(553,1080994217999302828),(558,9297875169613139984516),(560,13577312605486631624745),(562,14631461010),(565,815237304729124892),(566,84627796074365790785314838),(567,9445602263833815359648),(569,788217906391597201),(572,9445859000902237913247),(574,1080983221607973068),(577,224307486228546),(579,112709740839044),(581,14647012062338903851012),(583,58488323989284749049410164600022073376),(584,1441203012411818032),(585,869295344739147911),(588,140753663025311),(590,98966516727829),(591,1026919681288339477),(592,1460509298897804144681753608503300),(596,9224480046622554079378),(601,8781582534722819711121),(612,4868288397835182769117675557847176),(613,58488323989284749049410166249289588768),(615,1121500773102297238),(621,1535741218305245192),(622,43985028751385),(629,9445872508948851368095),(630,139104932790456),(631,990912328638914717),(636,13577312604387119996969),(647,1603468391099416653),(649,9187325324955051303060),(652,13577312605486631723077),(654,106113677860892),(663,544993835202650137),(666,1139536056761712694),(669,9297983256004196974724),(670,1153060605713186870),(671,1139543212245295261),(673,1139541563112169662),(674,8781690634857772146854),(681,7010586999661312336025),(695,279808000481163904260715790380),(699,123625283092449297627758596),(704,122105418783589787358388268),(705,102762605831886954201014292),(706,6288274915798651400910043118632966),(707,1612355193965158407),(711,1639371844329504812),(712,490947340065587244),(713,1153060608935387248),(714,9445872508949925167261),(718,106115154485398),(721,1139516819939467292),(722,201218144985134),(723,201218077802542),(724,810709512423768116),(731,1080995317645164718),(733,32039338422153590855483396),(734,886454532439467932373360123940),(735,77380587593306241628364948),(736,6936846558870729331811190973841412),(739,137454457053343),(743,9335160519309470974136),(746,96716463884617087231197205),(747,139100905914525),(749,237502699683890),(750,14905446628856040955950),(755,1022418282630906004),(766,544971293200973856),(767,137455665160382),(769,886453927976544622506294968343),(770,106115557081245),(774,262466260354336282576882688044),(777,16980582590),(779,9261130317297867784340),(781,36557583427753441495600314922736599094),(782,33249260523574189116170278),(788,9335083931726922555552),(792,17181819070),(793,138553767559237),(800,76169115861799012075298973),(804,9335137969974447169684),(805,1751936540138848260),(806,27985149972),(807,1769950938648330244),(808,1787965337157812228),(809,886396201694690895436865437737),(810,15384809751750262292499),(811,1823994134176776196),(812,1842008532686258180),(813,27985150020),(814,12544812900801583775764),(815,21542699028),(816,2793769),(818,513163423129345910647871396612144967622660),(819,3252489),(820,3350793),(821,105015038804127),(822,59243416400319521383055493),(823,15238406774648604123174),(824,12819202207),(825,140753461674143),(826,1026920778719641692),(828,1531349228101337141),(829,3350805),(831,55617339971799678469742740),(834,1265547233580154912),(836,3514649),(837,3547417),(838,3186971),(840,3350811),(841,130881457479341079802462230),(842,3547421),(846,77378373727311667630702749),(847,3252517),(850,3350821),(852,3252519),(854,3350823),(857,3547433),(858,3481897),(860,3547447),(861,76169115861792414401503380),(862,462830544142511811332885547935444894892036),(863,1783483730447679532),(865,1819512527466643500),(866,1842030525603495980),(867,216061149020226),(868,188017964818439),(869,1012738325623492070250482147332),(870,220459195531330),(871,222658218786882),(872,6752269527285920596103),(874,2531625),(877,3547445),(878,2548009),(882,1040433780048076967),(883,77380144655277889709932703),(884,140754468872423),(886,3350845),(887,139101174472878),(889,3350847),(890,1139543207479918646),(896,3547457),(897,16980123831),(898,247610980104290664207699984388),(899,3252549),(900,76473007568705299435217053),(902,3252551),(906,990890881585020980),(907,3481929),(908,3514697),(910,139100905971886),(911,1085473625417883808),(912,217710416461890),(913,229256362475570),(914,26844553274),(917,1535784104560762918),(918,833250051756556328),(920,486444291267829796),(922,463926291855605782),(925,1535786853340037188),(932,3514721),(935,1139545961829621919),(936,27112988730),(937,756685010740740136),(938,1026940575633997924),(940,3416421),(941,3481957),(944,2941225),(946,34156213174254881468710950),(947,3481959),(950,14610321265866765189166),(951,900800198816596040),(952,1153056756215414943),(957,864771401797632064),(958,138548264091780),(964,3481969),(968,227057339220018),(969,819735405523927094),(970,1035908187637710950),(971,684627416702812184),(975,633901169285962898889598427296),(979,810728206269186100),(980,1153022671958982828),(981,9445872480361213518005),(982,107605761626495690282967060),(983,7084373967159050666048),(984,544971293066657824),(985,13134568224770857803817),(986,15385039458423552778281),(987,55616823417926319323906193),(991,9335160519309470924981),(1000,623990696688986379089479933980),(1001,3911052053483666726916),(1007,633901771793504321941212995729),(1012,1878140149546057796),(1013,51177427936563469212387987541813526534),(1018,1139511323186667673),(1023,1837655572058251330),(1028,6752323580377926148246),(1029,1117012568181407864),(1034,828762948898226326),(1038,995384038536683655),(1044,86871217586308),(1053,77378373754333815486283921),(1054,224307486367810),(1055,13134545706773056495657),(1056,126043061030288249131016229),(1057,3911038545436516827154),(1058,9150409303414520447096),(1059,594282856124500891624589729940),(1060,5192923328738667914020240177209492),(1061,11363649242107861958661),(1062,414375151082700808),(1063,454914145268604936),(1064,77380587633867216986079252),(1065,9335174030108285902912),(1066,1153060607526084765),(1071,77380587633869427754893516),(1083,828762948696899734),(1093,881490688558824548731148017732),(1094,633901773084789919550507647136),(1104,76472675162475864973869080),(1109,77378373745326616365760657),(1113,9445602263833815285905),(1114,13208332683067894718505),(1116,1035937877538168884),(1117,8120721461),(1118,77380587615828638147461278),(1120,3911128614676862124036),(1121,4464621008333893271569),(1123,911230263721344437425042628625),(1125,1116972980930379896),(1127,9445602261634255282336),(1131,1135013221117378614),(1137,7221171720672784290419942993207364),(1147,1333091880732368901),(1151,76472675473252830457069592),(1155,2892057),(1156,100617461948569),(1157,6936804533563372576901),(1158,55616823422432118175875205),(1159,1387141674270367769),(1160,3800484193328966434857),(1161,3383639),(1162,1544774809060671496),(1163,3383607),(1164,2287643992258695602198),(1165,131401304367238),(1166,1261038134381191188),(1167,1544752266052026376),(1168,11363487112520941248532),(1169,56826191963905616159858828),(1170,833231906056503320),(1172,1062970470419071028),(1174,139102986444988),(1176,1535763211088166944),(1177,140754468700348),(1178,140754200232120),(1179,17249017920),(1180,139102986444981),(1181,140754468831420),(1182,137454926880927),(1183,1153058960070680735),(1184,17247961152),(1185,2941271),(1186,8153924806871477682217),(1187,828762947891486870),(1188,828762948696793238),(1189,3416405),(1190,187472907206688),(1191,684613120769458200),(1193,833250047998476328),(1195,176477790928928),(1196,279804976653788186213557207060),(1197,7084378484496734035991),(1199,2629943),(1200,4169459607200273399840),(1201,1112492474403037332),(1202,106115355779241),(1203,5866771765253798805646),(1204,9445602263833815408807),(1205,1108018015457779889),(1206,1139548159443697773),(1207,7464798320405253933127125254406176),(1208,1153060608666992819),(1209,1400655222401269792),(1210,1396207697866973234),(1212,3911052053485881507884),(1213,1153058408301527223),(1214,846777897163399315),(1216,824256599485046934),(1217,9445602261634255151257),(1218,1153060609605738557),(1219,1153058408301519029),(1220,841831266974849477654486622214),(1221,140754468397215),(1222,855785096552530070),(1223,7010591510957722353799),(1224,77380587633869974691815598),(1226,12987016785231851560985),(1227,9445872513898734067869),(1228,846777347407683732),(1229,1441256888481480736),(1230,6789217068525815013509),(1231,756693258621624360),(1232,833250047327371304),(1233,6825997952930667626524),(1236,3416373),(1237,833250050884157480),(1238,833258850064728118),(1239,2793781),(1240,1535756613347213332),(1241,306273915075067924),(1242,306275014788022292),(1243,2924885),(1244,454917442997878804),(1246,7010591510958125162646),(1247,3514709),(1248,1153060605445120093),(1249,1031424932129874068),(1250,544971293200875552),(1251,8120926228),(1252,9445602261634590695569),(1253,3383655),(1254,1612349146651181129),(1255,911213333594141958286417928200),(1256,77380587377133459179020441),(1258,53198639728292136364343429),(1259,1612349146651205705),(1260,1391638675888324644),(1261,65288783422205409042309253),(1262,3449161),(1263,140754468913390),(1264,1261038133911388168),(1265,9335174022960856342696),(1266,3449129),(1267,58035265456530580094386199),(1268,1387141674270367780),(1269,32040223910915573769846788),(1270,77380144655275690619568285),(1271,1139534964633034930),(1272,1535771458297970756),(1273,1396149973036736550),(1274,1153027619828261021),(1275,13134536697924198768681),(1276,3514711),(1277,1261038135790534681),(1278,9334881264245931221139),(1279,10920927384338698674214),(1281,9334881264245931221125),(1282,22817447965),(1283,9445872513898734149806),(1284,1026930679088717888),(1285,846777897163571333),(1286,16845750444),(1287,315282213841453078),(1288,2695465),(1289,34154847944035746575597576),(1290,9224218816401206665373),(1291,3456759802610970310560007358970267057571020804),(1292,186923755470921),(1293,98966515687445),(1295,7010605009111549714582),(1296,10330361346455935041553),(1297,1026930678283411508),(1298,1026930678417629238),(1299,846777897297813668),(1300,1477242805084012552),(1301,12101573059248231096345),(1302,1387138925356941337),(1303,1121496924677243028),(1304,13208364209364596350983),(1305,1126035162746249388),(1306,7084401004151520624668),(1307,4169450600001018658848),(1308,1477236208484032582),(1309,17249017968),(1310,9334903781686459678748),(1311,2924873),(1312,89464680070542517336350758),(1314,1121499673590669445),(1315,828761849185280148),(1316,1387137825643986969),(1317,22079373332),(1318,12819292332),(1319,1121499673590669476),(1320,15436906723),(1321,34155881060791314865848352),(1323,2793753),(1324,22817644612),(1325,186933889433620),(1326,9224480046619869503635),(1327,1337586683192983560),(1328,315282212633387028),(1329,1950087779065298969),(1330,414348759582031892),(1331,138542089404440),(1332,22818627676),(1333,10330424401798990340103),(1334,2629913),(1335,19647258394216945212899348),(1336,1153060609338491070),(1337,1396220891536605206),(1338,6936791021115223023769),(1340,6936804533563037032601),(1342,9076838540031285583911),(1343,139104933036270),(1344,138549270913177),(1345,43984022143005),(1346,66526628151328),(1347,22952468550),(1348,11806208974137992675345),(1349,19647332212727234408218646),(1350,633901773896568260373860524053),(1351,32644723813277031559643172),(1352,8412562077158187901096),(1353,22064667280066536146149396),(1355,819740897712480277),(1356,633901773859715317825550090421),(1359,932341340871843994),(1360,86871620378757),(1361,66497856833787026402869393),(1362,8523413684433733386406),(1363,5192891141994123632034088530215056),(1364,186923755315220),(1365,106115557138606),(1366,846777897163571221),(1368,463924642386853910),(1369,4624934140076169162931527503552660),(1370,3800484193328764862484),(1371,614075085788296581294037450872),(1372,463921344053166100),(1373,188023401160726),(1375,7221171720671603680784827072421956),(1377,12544812889798481444884),(1379,1477242805083996168),(1380,102768140539723291307712580),(1382,3394507171931082637332),(1383,75564874335441879278280861),(1384,869295895434641574),(1385,9150400307211321409636),(1386,9445872513900143747260),(1387,227056063946774),(1388,1022420481855627428),(1389,12101424440460393652241),(1390,8449437547608159715461),(1391,9076874545743393079471),(1392,9445872477612367298735),(1393,1612349146651205670),(1395,137455463809135),(1397,6789226074074929946774),(1399,841829452516177347846678298628),(1400,1612345298226061350),(1401,106115691118616),(1404,1135039057156775977),(1405,6494006103054195196039),(1406,539799287967762446625228865678),(1408,3394507171931082620936),(1409,11363649242107862130708),(1410,1950085029682249736),(1411,170427993604115),(1412,74960189979122442171498644),(1414,125355601207437),(1415,633901773785977887723682726069),(1416,27984953364),(1417,2150190453584585897409895756611588),(1418,140754468913342),(1419,1657456062096048176),(1420,633901773084911518939671339176),(1421,10330505466592283009046),(1422,1837530777488334914),(1423,13208364209366676987945),(1424,86871082803233),(1425,201218077802535),(1426,1842008535035191302),(1427,11806425149670160670752),(1428,202317723689008),(1429,163423802254450952530827460612),(1430,9150454357554480742416),(1432,22817284116),(1434,15385134056558467522610),(1435,981897982155882520),(1436,12953575478),(1438,74960079298657999914188948),(1439,981897982156210240),(1440,12101519019901194674201),(1441,11437229051169969717255),(1442,62871559003799854209179781),(1443,139104731275454),(1445,8892199941621991866527),(1448,65288783476248604302254213),(1449,139104731275423),(1452,614076294861681134167680811156),(1459,1126035162276544687),(1460,120953460228148),(1461,846776245680496677),(1462,195720251220004),(1463,1139542110049312935),(1464,32644723813294625893433412),(1467,9335174030109158318237),(1468,19949305399692064763060228),(1470,96716463916146133651742743),(1473,1261030437799796741),(1474,1080983771162443888),(1476,106115557138460),(1477,1139516820879220884),(1478,544953148775776276),(1480,1603340847884836932),(1482,1139516820879220900),(1484,32039338422138197692694532),(1488,1139536057567313974),(1490,1612345298024448023),(1491,1157564202925031452),(1493,16912998583),(1494,6789194545579405975685),(1495,23958618180),(1498,74960189938586197033123985),(1499,10920927381589449711621),(1500,14508622630536774728974344),(1501,74959193782878819228614776),(1503,14905446628855839596585),(1504,1112492474201571476),(1505,195720251220036),(1508,136900539891812),(1509,139104395952316),(1511,9150292209824074612856),(1512,139104395632813),(1513,1135008822264774680),(1514,19647332235236435579551764),(1515,9335169515514481582200),(1516,31133566412661804285370376),(1517,1265555480655724552),(1518,1117012568180719693),(1522,139104932954300),(1523,14508622639543973983731720),(1524,262463237744553761983627837444),(1525,55617081717386495296479377),(1527,633894216007104708911106392080),(1528,131957436235919),(1529,237500686270496),(1530,10920936392637465042980),(1532,76472122102460217629507724),(1533,207261633232903),(1534,77380587633837538762530870),(1535,9445859000902237937823),(1536,136905372672152),(1537,11437445232199360462895),(1538,215511796146222),(1540,3911052053485545758726),(1541,74355948497810652570968233),(1542,1035913682980986908),(1543,1117018613011644497),(1545,178283313818643190094904737796),(1547,855785096552431639),(1548,16980582638),(1550,1914091971422060592),(1552,136903694753976),(1553,1657386792661884976),(1554,9335174032858675683512),(1555,4169450600000011894801),(1556,34156176271758433135837230),(1559,126034427845963267241885746),(1561,68915560935102388437680260),(1564,9445602263833815285919),(1565,229254953140297),(1566,43984827621405),(1567,41210449325424029869817061098728341624),(1568,140754468479159),(1569,9445854497302610641048),(1570,3911052053483196825604),(1572,504463086750023717),(1573,1544791303614152742),(1574,9335047910074916995096),(1575,8744747577974843482260),(1576,454917443333423124),(1577,463926291855605780),(1578,122105418783589787157012521),(1579,1000352269719158943043713048608),(1580,140750240489647),(1581,486444291670442004),(1582,13577312605486631624721),(1583,1531279404817784852),(1584,1603340847884836900),(1585,9076622342514455814294),(1586,188021186420761),(1587,846777347407683748),(1588,8449433044008532385925),(1590,32039227755207094104539140),(1593,1950076232515371028),(1594,10920927384338698674184),(1595,1261043631469543444),(1596,60755311598650549368701076),(1597,74356059178275094828277929),(1598,32040297697891868742270982),(1599,270245118056046612),(1602,1603336999258365988),(1603,1112492474403037317),(1604,55616823417928518548480145),(1605,11437445230550093045801),(1606,544997683493077009),(1607,66526627930137),(1609,1950072384023330824),(1613,1153060609002873020),(1614,609136019573626447386241253544),(1615,463926293130977321),(1618,1540261310808268807),(1619,1337602078235050020),(1620,30527590802285351592599560),(1622,55616491367525793297137797),(1625,2150190453584401461496005454520324),(1626,2292174751472993094187516430786604),(1629,188023401013255),(1630,11363649245956354228265),(1632,1441187619047604249),(1633,1531279403542552601),(1634,4219196807856904024472061639458951),(1636,74960079298658000182648982),(1637,487301963791058876397327476192998517260292),(1639,1603336999258103813),(1642,15386241944265823985712),(1645,1842008533156159492),(1646,1193512179262144556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236233bc56510f1 0x20d233ec55f0aca 0x19f234bc82b0aba 0x14241d986770822) (w 0x5bc3328497088a 0x1e8c3a480070022 0x252c26b84d30056 0x95409586010f36)) (q (w 0x2a414f80cd021e 0x20021d9c6750a2a 0x170233bc857140a 0x90c24b85a9022e) (w 0x6d40718a85071a 0x205a2d4c02b1006 0x142440684110aba 0x28143328497088a))) (q (q (w 0x19d428a83b30b52 0x1c14f801104aa 0x1e8c3a487991226 0x252c26b84d30056) (w 0x2a406686010f36 0x7c2087c10f0256 0x45c1a941f184ea 0x2a1426187b884ab)) (q (w 0x2cda1a9c1ab0386 0x58c0b282710146 0x175c6268193031a 0xece30785c70b62) (w 0x11fc08c84b50a31 0x115422d87ed0112 0x4942708abb0f2e 0x2fc40d38109024e)))) (q (q (q (w 0x167c1a983b30fe2 0x100c31c8635081e 0x13a41c487e31316 0x183c2fc8039093a) (w 0x244c4e380df0bea 0x110c3d087890f32 0x17ec3cd894b09a6 0x220c31c82c086a7)) (q (w 0x103e19b89a11042 0x2e9a208c6f51069 0x113a28cc98b0382 0x7342c387bd097e) (w 0x1c1c28c87fd0822 0x2a1424b87210232 0x272c00a83370356 0x252c269802b0f32))) (q (q (w 0x271c07885fb0f36 0x19f431c886a892f 0x11145d086971316 0xbba2d4c3370896) (w 0x262c31c886b06ce 0x13842cf8a308b83 0x104431c845b13be 0x16a408c85c1106a)) (q (w 0xcdc008840f092e 0x244c4e380df0bea 0x252c26987991396 0x14bc1a985fb0f36) (w 0x6ac64687c2881f 0x268441082ef038e 0x1eea24bc33710ae 0x1ef22d4c1c1038e))))) (q (q (q (q (w 0x130c2d487fd039a 0x2fe233ac1ab150a 0x1d4c2eb80170132 0xae448d8bb506ce) (w 0x125408c467d8962 0x59433e80410036 0x12c409080df02c2 0x268c17786768963)) (q (w 0x68c0d386350962 0x183c19b81210806 0x12c607880df0bea 0x161c4158559105d) (w 0x22c0ad46779432 0xe342338b2109ca 0x4643838677089e 0x14bc00a85f90e42))) (q (q (w 0xac3cc89cb01be 0x17ec3cd894b09a6 0xd9c4e380f10cea 0x20aa08cc011103e) (w 0x112c222882d0aca 0x19d4258881f0232 0xd4c207849701e2 0x1e6c06f894b09a6)) (q (w 0x17e429785fb138e 0xeb44bc41198022 0xa7c08c80a886a7 0x2e62054c10f019a) (w 0x3360758139194a 0x22743fd810f8226 0x43c3f34119800e 0x1b2a087c0071112)))) (q (q (q (w 0x15943f6429f81d6 0x1ee456381c3013a 0xf542dc88c70046 0x1f743ed88ff0cca) (w 0x24e4087829f0fca 0x4401c81190c1e 0x13cc28184f509e2 0x1e6448987a50d16)) (q (w 0x1e243d187490e32 0x1c41e85fb0f42 0x27605484d101be 0x242c1e380091161) (w 0x46c08f877d0042 0x22740e08373167a 0x17e441c886f1036 0x8d2087c12b01be))) (q (q (w 0x216c4128807001e 0x200208cc939046e 0x231c41a438d933e 0x7040e68bcb0f7a) (w 0x205a207c60f07aa 0x1ff42d488c70c92 0x183c1c68373081e 0x10141cd444f8232)) (q (w 0x8413880ad0ea6 0x240b181610f82 0x21ac42c881f118e 0x18940c6800f0b36) (w 0x4ac1ea82c31796 0x37c22781190c1e 0x47c010801e8737 0x1ff459e80090236)))))) (q (q (q (q (q (w 0x113c1cd88051002 0x274095810f0232 0x13c400885f901be 0x1e9435c879b09ea) (w 0x1e8c3a487991226 0x1b3c2fd87a10f12 0x20f433d86ad09e6 0x1fea004c0a9000e)) (q (w 0x1f9a04ec0070536 0xd02087c0070536 0xf7c2d385fd067a 0x162436285c3060e) (w 0x25bc31282c5059e 0x1f943ed88ff07aa 0x183c49c810f0536 0x140427a84f1013a))) (q (q (w 0x1e9435c87990a06 0x1e843c487a30e92 0x1b3c3bf883d0bf6 0x27605484f3000e) (w 0x69415580b71759 0x5fc04c8405153e 0x7dc485803f077e 0x46c08f877d010a)) (q (w 0xdcc07f81c1167a 0x2de41c886f1036 0x24e440380ff0231 0xf7c4ba82ba821f) (w 0x167c20280ad060e 0xaf416287c10d8a 0x231c16785c304e2 0x207c435816312de)))) (q (q (q (w 0x1624627800f10b2 0x2f2c312818d0586 0x183c1ea80ff081e 0x4661ef8c2e801f) (w 0xbfc2fe8bfb0b0a 0x7dc19a8331074e 0x46c08f84e1003e 0x13cc2278b3d0212)) (q (w 0x1ff435687991226 0x3c4008373100a 0x136422180b7021e 0x20f42fc879b1296) (w 0x1d243d08789000e 0x17ec3d286b90f46 0x13d427885010a06 0x5fe04e80110152))) (q (q (w 0xaee31c84eb1795 0x7d414a8afb049d 0x1c7413882bd0c4a 0xf7420283fd138a) (w 0x16a43dd80ab034e 0x1f415d8817118e 0x3e4080801f023e 0x20043fe837302fe)) (q (w 0x2dc307810f001e 0x2426c8443013a 0x442fc8007107a 0x140c28084f509e2) (w 0x1e6c4a587a50d72 0x1e843c487a30e92 0x206a004c0a90bf6 0x2662007c8390c82))))) (q (q (q (q (w 0xd3a00fc30d074a 0x114c52684870442 0x319c31281f503f2 0xf544fe8a031796) (w 0x27630785f5061a 0x10d404e829b0fb5 0x3c00f80df09b2 0x252c27a84f10072)) (q (w 0x107c05485fb0f36 0x11ac3fa8a668073 0x2419b80390256 0x302a004c0a909ea) (w 0xf4451a8039949a 0xefa04ec5f5061a 0xe64cc83d10072 0xa6a05bc2211011))) (q (q (w 0x44c28184f3019a 0x1e6448987a50d16 0x21d405487e30c02 0xf7c16540cd8012) (w 0xb5c46187b10b96 0x43e2fd87a10f12 0x6642eb82df0181 0x5fe04c818b0326)) (q (w 0x466184811904c1 0x116c57185310ca2 0x169431c80a110fa 0x5fc3e1810f1106) (w 0x139426c846713d6 0x2144ed8665073e 0x47c27087a70042 0x13c42fc81090236)))) (q (q (q (w 0x140c280860f0256 0x70441e86ed0e42 0x1dfc27a88031042 0x21cc43a84f30d9e) (w 0x221c00888570722 0x252c3d286b9019a 0x1e644e589130f36 0x2c2405480090bf6)) (q (w 0x70400888570bf2 0x13d440180cd1042 0x462165c0090152 0x113443e86510a1a) (w 0x220c38a86390142 0x1364443860f10ea 0xaf44e241199296 0x69c0bd83dd0182))) (q (q (w 0x43c3e180ab12ce 0x10403e811f0232 0x37c07b80fd0f4e 0x1c84281850109e2) (w 0x21d441e86ed09e6 0x13d440188210382 0x215c1c888730f36 0x2406688870022)) (q (w 0x2a42fd87a50d72 0x2842c3887c860f 0x1c5419ec1190c72 0x19943e1810f1106) (w 0x47c3d3802102fe 0x4ac27881430236 0x1c8428185010c1e 0x21d441e86ed09e6))))))) (q (q (q (q (q (q (w 0x13d440188210382 0x215c1c888730f36 0x1ae406688870022 0x17ec3cc89cb0f4a) (w 0x2418382cb0152 0x183c19e88828683 0x2b4060433d910e 0x64c01f85d7048e)) (q (w 0xcf408787c30132 0x1394221846713d6 0x214332815309b2 0x4ac27885f90042) (w 0x13cc39085030a02 0x70443a883d0dda 0x21cc27a88031042 0x221c00888570722))) (q (q (w 0x252c3d286b9019a 0x17ec3cc89cb0f36 0x2418382cb0152 0x34443e40858682) (w 0x28426886650052 0x220c38a81190c72 0x21d4390860f0256 0x215c1c8887309e6)) (q (w 0x1e9435c88870022 0x1042fd879b0eb2 0xa440b080850f4e 0x3340e084f10682) (w 0x2a427a8803060e 0x9c208cc0091042 0x69c20285d71546 0x46408787c30156)))) (q (q (q (w 0x58c0b080850f4e 0x21cc18383410522 0xe4440186ed0382 0x1404281883d1042) (w 0x21d405484f109ea 0x221c066801110ae 0xa7c14d40858012 0x43e1118bf0819b)) (q (w 0x1f8c0908553034e 0xb5c3e181c3019a 0x1e24441859f0b92 0x18e431a868b1226) (w 0x183c3d287990f42 0x17ec401898b0806 0x20f44108887036e 0x21d405484f50a02))) (q (q (w 0x21c42fa801110ae 0x263a004c009010a 0xa6c3f240858246 0x4c2066c31904ee) (w 0xb432882610726 0xc0410f832509b2 0x1b6c35c87a3053a 0x1a443cd894b0f4a)) (q (w 0x1fdc2cf8c5c8233 0x1ee43f386350263 0x70c0e2860f0c72 0xe243fd898b0806) (w 0x6de2fa831901da 0x71459c8b471071 0x18e409887b8843f 0x262c20181c30c6a))))) (q (q (q (q (w 0x1fec3ee87e70c1e 0x14040db821f0536 0x3342fa87a10f12 0x13cc390883d0232) (w 0x2a445d84f50bf6 0xbb413c41318012 0x18d43fb859f0766 0x262c201860f0c72)) (q (w 0x3b459283890ff6 0x272c280831901be 0x17d43d087890f32 0x1c8441e8119019a) (w 0x22ec27a85fb09e6 0x4c609880090152 0xb1419283030569 0x170c2e4851b0a2e))) (q (q (w 0x167c3f387f704f2 0x100c31a863b0c72 0x1fec3ee860f1316 0x1b6c45d84d90536) (w 0x1e6c3ac894b0f4a 0x17d42fd87a10f12 0x6dc098849c836f 0x1c8441e8119019a)) (q (w 0x140427985fb1176 0x2418c80a909ea 0x18e40508892819b 0x183c45088990b0e) (w 0x6de2eb861a8263 0x42446384730f89 0x171c449845b09c2 0x168c4448131036e)))) (q (q (q (w 0x201442c81c10c1e 0x4ac0088823113a 0x1d243cc89cb1226 0x17ec3d087890f46) (w 0x70441241318082 0x1aec43741b78a3a 0x216c1778824843f 0x254c0db821f0846)) (q (w 0x22842c38410848f 0xe2c15283e48537 0xb5c46187b10b92 0x20e43de829b053b) (w 0x272c09581c1039a 0x17ec3d087890f32 0x21bc5e9821e853f 0x175c4b6421f8256))) (q (q (w 0x18d42cf85b30b86 0x32d2152c60f0bea 0x29344e285fd04e6 0x1e2415282b587ba) (w 0x20aa152c5fb0f42 0x1384238810918f2 0xd9c152882f08b6 0x87c258881f0536)) (q (w 0x442fc8247053e 0x1bcc28185010632 0x272c489879b1296 0x13443d187190f32) (w 0x46406f8b250262 0x5441e84f30e42 0x33427a85fb0256 0xb2e05484f10012)))))) (q (q (q (q (q (w 0x146440388c70b51 0x1ff42d1860f05de 0xb2c400881b1346 0x4406f8b250262) (w 0x13cc390811909e2 0x3340958015107a 0x1e8c3a4800909ea 0x2a42fd87a10f12)) (q (w 0xbb61d48c2e8597 0xc1444983230a1a 0x113431c86510142 0x136400a88a11132) (w 0xbbe44e860f1296 0x194418282ed0645 0x252c26c844d0a1a 0x1e843c4829c85db))) (q (q (w 0xc0c1f2429d8bf6 0xec1d385fd0646 0x17e417682790b42 0x4ac00a872109e2) (w 0x1e9436d879b0152 0x208c2fd87a10f12 0x4442c808b113a 0x26c0b182708077)) (q (w 0x171c2eb8193031a 0x208c0e0803b1126 0xa743e2860f100a 0x1e9436d82cb05de) (w 0x168c44484f10f36 0x1bcc44e801110b2 0x1c8408c85010a06 0x4ac00a883d09e6)))) (q (q (q (w 0x2427a85fb019a 0xb9c060403b8152 0x58c0bd840504e2 0x47c05581a1034e) (w 0xec07b80fd0f26 0xbbc14e87c50116 0x1bcc281850109e2 0xb2c3d286db0f36)) (q (w 0x222440288230382 0x227400888590b46 0x20f427987210232 0x17ec066812b002a) (w 0xee00480a909ea 0x4c407b80fd0f25 0x13c4402803b0082 0x20f427987210232))) (q (q (w 0x17ec066812b002a 0xee054800909ea 0x20e445884930ef9 0x100c042413190de) (w 0x108c42d88250ef6 0x6dc07b80fd0262 0x201a098c953048e 0x4c4400881b0b46)) (q (w 0xc5407e877c8263 0x100c4a4821f010a 0x20e45e981210382 0x1f020bdc12b10de) (w 0x5840b2867d0156 0xa440d38635053a 0xe3409084030b82 0x183c2fa85f9103e))))) (q (q (q (q (w 0x6de1b3867e8343 0x87e45082ed0821 0x73414f87bd053a 0x1bcc281850109e2) (w 0xb2c3d286db0f36 0x46401d817b0262 0x5441e84f30e42 0x2427a85fb0256)) (q (w 0x91e00880cd0152 0x27aa10fc015043d 0x47455d88290042 0x20bc5da82ed0212) (w 0x87c14e82a50f7a 0x244c3d286db0bf2 0x252c16584d90f32 0x91c36883670f36))) (q (q (w 0x4c40bd81a1036e 0x17ec27987210232 0x5441e86f30012 0x13d428085030256) (w 0xec00880a909e2 0x116c543429f819a 0xa943de882f176a 0x91c14f829b053a)) (q (w 0x17e40d08367036e 0x1bcc281850109e2 0x4c43cc89cb1226 0x1c8408c803b02f6) (w 0x4ac00a883d09e6 0x2a400484f50bf6 0x1f020d0c011019a 0x69c43580ab053a)))) (q (q (q (w 0x5dc4c584030c72 0x5de40f838d0ea6 0x251c0d3810f0c69 0x4840e084030c72) (w 0xd9c30785f51316 0x21415a821e821f 0xd9c08788290082 0x68407b80fd02ee)) (q (w 0x140c28084f102f6 0x1e9436d879b0de6 0x4401d81310596 0x20f427987210232) (w 0x13d42fd812b002a 0x43e00480cd0152 0x167c4088ae304f1 0x18d440b82050446))) (q (q (w 0x4842018639128e 0x268c3fe860f1316 0x17d408788011036 0x1e844e587890076) (w 0x1c842fd81190f32 0x13d428084f3107a 0x5400480a90022 0x2bf2004c0cd0256)) (q (w 0x216a01dc5b7091a 0x2a643788590e06 0x3361ff83f904e1 0x1f9a087c9f109b1) (w 0x16744ad411983a2 0xb74172827c8263 0x7ca0bbc3f10852 0x235c443417b81e6)))))))) (q (q (q (q (q (q (q (w 0xf6526803c8343 0x319a0dbc4fb167d 0x70466441d183ea 0x87e54b87e483e7) (w 0x4c6084830d0261 0xa42123c1dd0a3d 0x1134328427d82c2 0xa6e29d889c8523)) (q (w 0xc8214ec02d15dd 0x317214fc3ad03d2 0x14412742a58982 0x58c4b2842c80a3) (w 0x178c55242b58c0a 0xb2e13886e50b8e 0x169c59183e113e5 0x1b0c1ef89f285cb))) (q (q (w 0x6c21242ef842e 0x2ee00d80ba860f 0x147a0bac22102e9 0x17c127433d936e) (w 0x1f408f81508683 0x9f608d827c8713 0x19621c8c44918d9 0x143a1c9c0e101d6)) (q (w 0xe6e3ac894b0a1a 0x23aa1cfc28f04e1 0x15ec10282230a6e 0x100c41843a58afa) (w 0x1e644e583a5069e 0x17d400888670bf6 0x21fc44a841f061a 0x153447043b38012)))) (q (q (q (w 0x15ec4e688eb088e 0x4400488670afa 0x238406f809487a3 0x1c1204acbc309b2) (w 0x37c0158331048e 0x23d428085c2848f 0x15ec2bc88310576 0xfe64e382bb89e2)) (q (w 0x12042bc88fd048e 0xc243d08789117e 0xbfc04a83d10766 0x1d642be857f0e46) (w 0x44433879b1296 0x21fc2fd87991396 0x1c7455640958012 0x183c15d85c709ae))) (q (q (w 0x116c475883111fa 0xecc04a811709c2 0xbfc3d087891226 0x252c2be857f0e46) (w 0x21fc2fd87990f36 0x2db447040958012 0x204a123c1dd03f2 0x37c074833307aa)) (q (w 0xdcc3f988fd07f2 0x1c8c17f87a10f12 0x1d64123857d0afe 0x21fc04a86010f36) (w 0x256004801110ce 0x20c42fa8403069d 0x4443389cb074a 0x1c8c17f8301112a))))) (q (q (q (q (w 0x1e6c3cc857d0afe 0x91e00480950bf6 0x140c5c681091301 0x1e644e583a505fe) (w 0x219c44a8831191e 0x91c4d587f301da 0x1e6c39183010022 0x2542be857f0bf6)) (q (w 0xb7430240098012 0xa2a008c3790d3a 0x4944654095861a 0x250c5784247824e) (w 0x3a43fc428b9576 0x17d401c42bb9032 0x250c55d4039861a 0x119c43e88b907e6))) (q (q (w 0x119424685b686e7 0x221a1bcc5eb0c6a 0x208420183a58c26 0xece0048039110a) (w 0xd3c12782851499 0x242441b43d18bea 0xde2207c2bb07f3 0x2b7c1118a5114ba)) (q (w 0x1ea451980950c7a 0x185c00f8815149a 0x270c20785f1148e 0x102406f8009061a) (w 0x18d448d803a812b 0x18f411185e5062a 0x26344de82670f6e 0x5d409082c10aa6)))) (q (q (q (w 0x17c4410840302d2 0xecc04a8885093a 0x211201dc00901be 0x211440a409587a6) (w 0x17ac06d843e82d3 0x13b444340db94a2 0x3a43ee43d389ce 0x86c03b440f8ffa)) (q (w 0x167456880e9108a 0xe445788190576 0x1de18680df066e 0x2760b783c70139) (w 0x205407487af0fcd 0x31ec55543c7900e 0x291c0fb809d078e 0x1dc2f88a2f065e))) (q (q (w 0xf4a03bc0df061a 0x18fc00881cf0ada 0xb04410401190e6 0x21cc31f8011093a) (w 0x2401d8077110a 0x3341df81d08023 0x7d4196403b87fe 0xd3c2008a4d077e)) (q (w 0x3ec08188cb0442 0x242fa830d0072 0x256004809480ef 0xc3404a8a470079) (w 0x211405b88ca812b 0x2404a810101f2 0x7c4824095861a 0x1c74482401f8012)))))) (q (q (q (q (q (w 0x86c505809d8012 0x4145508403069e 0x2de2fa830d01aa 0xabc0fa809d0659) (w 0x25400f80b7007a 0x7e18685f500ee 0x7dc157811d0535 0x1fd453a8a2f077e)) (q (w 0x17c4186833701fe 0xaa40288128807b 0xefc10d834f0076 0x3ec19585f1061a) (w 0x17ac10d8a0c8077 0x334220843f069e 0x293412c4051824e 0x7d4028812900ef))) (q (q (w 0x17c4186803b149e 0x205201dc10301f6 0xefc028ca4f03ea 0xf401c803b055e) (w 0x36a01cc01f0be2 0xee10d8223073a 0xc61a580310199 0xc345238a4d069d)) (q (w 0x270c2f8803b0be2 0x28bc0fb830d065e 0xee1868a4700ee 0xcac186813d07a1) (w 0x4140188128807b 0x2932018c0d5007a 0xd3c0188a4f03ea 0x2ae2018c5f1061a)))) (q (q (q (w 0x15b446e403d89ea 0x3c479803d00ef 0x88c10d81090e3a 0xe4008803b0062) (w 0x27bc3be400f803e 0x3c5228441087e 0x7c01d80d5061a 0x4c0918104801f)) (q (w 0x7c01d800f01aa 0x1c745d5400f8072 0x14426785f1055e 0x41a007c01f001e) (w 0x13b44c581411542 0x3c44288870c6e 0x4e1d980d50012 0x3c00fc9471041))) (q (q (w 0x1cac56140138026 0x9cc4bc403190f6 0x21e42b180308073 0xee43e8009110a) (w 0x4c10282230ada 0x2400788850022 0x7c102803a8027 0x21f443c803d0212)) (q (w 0x2444288030ada 0x155c008800f0026 0x3e004800f110a 0x3c1b4835b1109) (w 0x47c465400f8012 0x136c26c40118236 0xc2414884d88027 0x143422d87230726))))) (q (q (q (q (w 0x283450a401f9296 0x295c48e403b84e2 0x11b4284403d89b2 0x14608981bb18ca) (w 0x4204acc4b18c9 0x1edc04ec33503ee 0xcac10e88ca816f 0x3560a880f90202)) (q (w 0x206415d81af14c9 0x242c00840db8ff2 0x236a082c3d503e6 0x37c4788ab90ad6) (w 0x183c31c85bf0142 0x41e082881909ea 0x47650c84bd1299 0x1c044bc83df082d))) (q (q (w 0x28dc3a6858d0b16 0x48e26182d70a12 0x131c262847d16a1 0xb7c0d380c90022) (w 0x101409187d7015a 0x24041d3871d0532 0xb9c06441298122 0x10141fe84b504e2)) (q (w 0x2ac3a181a70a12 0x135c46580111296 0x2dc06f80f90202 0x18942c48c270fae) (w 0x236c048860f0252 0x48a05bc901023a 0x18941d3871d0532 0x71c3eb8c270b12)))) (q (q (q (w 0x2de480860f016e 0xa640e381230fad 0x24041d3871d0252 0x27604e8b3c8247) (w 0x130c3eb80ab006d 0x252c3a18509096a 0x3e408084d71196 0xb1a01bc09d01be)) (q (w 0x167c19a896303ea 0x1e2426b85c901be 0x14243a187471296 0x71c3eb84c305ae) (w 0x24405b8123006e 0x41c480811d11b6 0x20640da84f50c1e 0x13aa04ec009020a))) (q (q (w 0x143419e41078c72 0x37c47881dd09ae 0x11e40af80a104da 0x2f44083893b0b12) (w 0x183c27a84090c72 0x41e00481051032 0x101406a82ab034d 0x25c2c58c4481ab)) (q (w 0x3540e387d7184e 0x236c04883a70e3a 0x206427a81b5023a 0x2da04bc009020a) (w 0x47446d8091006e 0x206427a81b51202 0x311201bc009020a 0x162c3a1865b089a))))))) (q (q (q (q (q (q (w 0x1f5c2618c270a12 0x240404b8037038e 0x42408a8117020e 0x206427a81b5013a) (w 0x206201bc009020a 0x25e27884f5132e 0x36c1ea84990075 0x183c31c8bd1012e)) (q (w 0x19442998b06813b 0x245c3c48c7d0b86 0x1a1c28087210082 0x232c223844d0d02) (w 0x3ec01e813514c2 0x2064279811301be 0x23c205bc00909ea 0x1e142e3875918c2))) (q (q (w 0xec26182d70b96 0x70c0ee81f50fae 0x162405b82c3066a 0x20641ea890b0c4a) (w 0x6ec28a84f109ea 0x44c04e89010c1e 0x2de00480370ff2 0x120c284839b0e85)) (q (w 0x1044788393163a 0xc4401d88cb0b8e 0x37c19a832f03ea 0x36c1ea890b14ca) (w 0x183c04e8901016e 0xdc3fc81130376 0x24482889b000e 0xf5415d8bd4806f)))) (q (q (q (w 0x286205bc7f9074e 0xdc41b40d585d6 0x2c3c49f40378012 0xf2c4a088370c1e) (w 0x241445783c90a2a 0x3c0048037020b 0x1a244fc81fa806f 0x41e36f86e31296)) (q (w 0xd0a03dc07b0195 0x29e2065c0b704de 0x303c4a6412387aa 0x59c22184d30253) (w 0x7e4091881909ea 0x57e2b288da827b 0x153427088f108ae 0x37c26b87291226))) (q (q (w 0x22bc0da813c82cf 0x206427a8167028e 0x36a09ec1f90246 0x9e206dc81909ea) (w 0x14043c483dd15ce 0x41c27986870196 0x240406f8a6518ee 0xf5429f833504da)) (q (w 0x239c0dd860f01b6 0x32e00487f9120a 0xf241368b53106d 0x1c09e80cb115e) (w 0x241447381f91136 0x252c53440cb8012 0x14242c487430a56 0x1f5c48084c3184e))))) (q (q (q (q (w 0x13d42f387b70abe 0x7e40918819036a 0x37c09484d6827b 0x42427a81b5027a) (w 0x240fc81231032 0x14ac252843a8253 0x17942cd85650c4a 0x2b6419680e70202)) (q (w 0xf241dc8965066a 0x20dc3fc8129115e 0x7e448280cb0226 0x2444d803711ce) (w 0x4541c84037801e 0x1c742f080f48197 0x23c2073c3350662 0x4a622a84570596))) (q (q (w 0x196209ec00f1139 0x2de20a3c4831976 0x148455d81678052 0x252c3ac891309b2) (w 0x115c23887130e22 0x155c47941af8a1a 0x15a448184bd035e 0x18cc46e800702de)) (q (w 0x272441c41d18a2a 0x6cc49b88b10fb2 0x15a4481811d036a 0x23740e8881b09ea) (w 0x4f601b800f027a 0x2294416863f17dd 0x23a20d9c1b50366 0xdc09e81d18ac6)))) (q (q (q (w 0x47209ec0370ada 0x229c0f9c4f5036a 0xe8a0fbc8ef1022 0x312210dc85f090a) (w 0x39c45e421d896e 0x178419a83c10792 0x10c2073c6370662 0xcb40a4830f12ca)) (q (w 0x8861e48c250c8a 0x275c12cc59f14fd 0x1ca44e581f704db 0x6fa137c44709b2) (w 0x5241d1882b091a 0x1dbc27686370c1e 0x8842ab80df04de 0x40407c81230ad2))) (q (q (w 0x11c2073c0e70bda 0x95422b8abb0196 0x244c4ee8bc901f3 0x12f428487410e8a) (w 0x15a447284f5036a 0x234419a83c9114a 0x3e2080c123101e 0x1d043a2891313ba)) (q (w 0x229425e81b50a12 0x13d42b4822111ca 0x17b45e48123101e 0x39c46888910202) (w 0x28fc51c40e7800e 0x40628684570a42 0x4040dfc5571125 0x223c5128899097a)))))) (q (q (q (q (q (w 0x26dc56441018ad2 0xf5431b8221957e 0x10f20fbc44703ee 0x26fc23a8a190046) (w 0x45408b875d0e32 0x115c62987350a42 0x882137c4470a1a 0x9bc0fb83c90c8a)) (q (w 0xdc0078007088e 0x7de0ee813d0256 0xa4617e845317c9 0x184a14dcbaf0a41) (w 0x1c7441582a9880a 0x15a407381f50522 0x774080856903ee 0x3c01b813d01ce))) (q (q (w 0xa42080c0370aae 0x7d4080832b0ad2 0x3c01b813d01ce 0xa44154871c8203) (w 0x4040fa8569105a 0x4f401b800f01ce 0xdc2b680370ac6 0x4065f587ca81cf)) (q (w 0x240c25e84dd035d 0x237422387fb11e6 0x155c4748007113a 0x39c01b800f0ad2) (w 0x7de1c98482827b 0x3194157c04d0731 0x1d5c35c8913068e 0xd0a163c1130ebe)))) (q (q (q (w 0xc2c63242cb8dbe 0x1a244fc8135026e 0x324c39e42df8226 0xbae1ea822085cf) (w 0xdc185c4e709d9 0xdc2b1813d01ce 0x4f6342891c81cf 0xcae22d82130691)) (q (w 0x196416f86e30215 0xcc6489814685bf 0x15dc22d82131895 0x38441e8b99067b) (w 0x14da1a5c4f301d6 0x39a1adc5a10422 0x134a01bc0370ada 0x143419e40e78e76))) (q (q (w 0x20841fb85fe867b 0x32940a38c7c873b 0x1d0c09c8c65001a 0x1ca44a5868b1226) (w 0x221a1d9c1130e66 0x13d461d43b9806e 0x12f451c81af0e26 0x155c441887d1172)) (q (w 0x1c43c8a230ad2 0x24442800f10e2 0x13b20d7c03710f6 0x22140d783c789c6) (w 0xdc3f183b90012 0xdc00488850ac6 0x241858884835f 0xdc0d7812b0772))))) (q (q (q (q (w 0xee644584d2835f 0x24442856d035d 0x18c48f4037806e 0x3ac5cc806384aa) (w 0x6be0898447007a 0x148c01d827303d9 0xcf447882c70b8e 0x38407584d11732)) (q (w 0xf5427886250b12 0x7b600489050c1e 0x245c16f804d068d 0xf45308681089a) (w 0x1a7c0d781ed18ee 0x1c8441b883d0cce 0x13cc00481130376 0x244c00f8c64809b))) (q (q (w 0x15643c2878311e2 0x1d4446d82cf0b96 0x20f436781af12f2 0x13cc0dd85010e42) (w 0x18942c48bcb1202 0x241430783d509e2 0x1341ef83e10012 0xdb445780db000e)) (q (w 0x1fe4007889b0226 0xdd447382310e5a 0xfa00fc009006e 0xc444658089013e) (w 0x171c01d81f50666 0x1944020833d11e2 0x110c22587210906 0x47446d83b309a6)))) (q (q (q (w 0x384075809d1202 0x7c532883701be 0x6ec482860f07aa 0x22bc00388e701b6) (w 0x1cb43fc811306da 0xdc1ba889b0462 0x202a00fc00f0012 0x1d0c028404d89de)) (q (w 0x1ca44a5868b1226 0x18c1c840518e66 0x44c0dd805109a6 0x2262a688f080c7) (w 0x2763fc81131572 0x11c20d7c2c50831 0x252c38b86890d7a 0xd0c36f86e10dc6))) (q (q (w 0x3ac268833305fe 0x13cc08980df01c2 0x298422b808883db 0x2f2c48084bd03da) (w 0x24140fc851509e2 0x18a0f6c0090376 0x274031c7f901c2 0x6ec08980b703da)) (q (w 0x57c00487f9120a 0x16d431a409d8012 0x17842f484ef1016 0x37c0948a60816f) (w 0xec13580b70666 0xf54312859b0b32 0x7e427884f51032 0x2403141298c1e))))))))) (q (q (q (q (q (q (q (q (w 0x1a2c2348bf280c7 0x18c63b8a61159a 0x1fe408981bb0252 0xf7441b815f0012) (w 0x226c00f8905013a 0x1c1b68375115e 0x2401b872d001e 0x116448a401f8462)) (q (w 0x2f6c09c406384aa 0x2f54286834a813b 0x158c1d3887d10f6 0x18dc30786230aae) (w 0x6ec00384f1110e 0x1f8c089837b10e6 0x21c411880370e5a 0x2400f8885001e))) (q (q (w 0x28642b1887a8253 0xdcc43d405180a2 0x29c42cf85570ac6 0x4a444383dd0c6e) (w 0xdec43985ed00a2 0xdc39687e30226 0x221400788710462 0x622028c009003e)) (q (w 0x23c0e180c1033a 0xa544418c270f86 0x2f942c485970512 0x6ec06f849d0bae) (w 0x1dc453284050fc6 0x221c31b8613080a 0x17b40dd81291042 0x1f8c089837b10e6)))) (q (q (q (w 0x21c411880370e5a 0x21e40048885001e 0xe92007c01f00a2 0x7c442800f07ba) (w 0x284478400f8012 0xde07f82ea803f 0x139a00fc0d5003d 0x52423740518ada)) (q (w 0x210206ac3c903ae 0x2aec39a87371296 0x1482094c50d088e 0x1d6439184d9063a) (w 0x7ac4da41d79296 0x7d6004890483db 0x7ea0fcc11f08b9 0x1b644898689137e))) (q (q (w 0x7ee089890f0da6 0xabe27082af0689 0xb1e2ab856d11a5 0x309a16fc301055d) (w 0x12c0bd42eb837a 0x244c4e584d909c2 0x28e438987111296 0x143422384bd08ae)) (q (w 0x155c47980770097 0x23a400783371476 0x283a0bdc1f50256 0x18e22c8063008a) (w 0x183218ecb251079 0x7a435c834307be 0xc7426c89b50e66 0xc04223806309e6))))) (q (q (q (q (w 0xf8466e80728697 0xd0c14f802107be 0x46c35c86db0efa 0x20e439981bd023e) (w 0xd2c50c811d109a 0x8c422384bd00c6 0x3c180812b119a 0x26bc19d40638212)) (q (w 0x1da08dc301140a 0xcee44e88e900c6 0x233400780f31889 0x7ac460437389e6) (w 0x45408b8373136a 0x3c44e88cd0696 0x8943be4373888e 0x3e4644845511e6))) (q (q (w 0x1c5c48687d908e2 0x6f441c805f1226 0x2134394872f0356 0x12f41b98a19023a) (w 0x46c40d88cd088e 0x562112c00f113a 0x237427180911502 0x46c40d833b044a)) (q (w 0x3c0bd889d1476 0x5ee0fa837f11d2 0x1564479845b05d9 0x244c26c84e10c66) (w 0x1a0439089a91296 0x299409a84f30d06 0x3b447488cd0212 0x5ec3fd81bb001e)))) (q (q (q (w 0x12f422b810e8677 0x31cc3b54373888e 0x167c0108ae319b6 0x179418a86350efa) (w 0x251c4a48175040a 0x233441c883d0806 0x5d60dd800f01da 0x272c4a382051749)) (q (w 0x299426b87291072 0x155c479850d02ea 0x7d42f883690676 0x6ec00780ed11d2) (w 0x25e20bac17b0ff6 0xf7c1f089a905b2 0x246453286830936 0x227408989fb007a))) (q (q (w 0x3b447488cd02ea 0x5ec3fd81bb001e 0x5d60e0890c807b 0x49609281270ef9) (w 0xf60fa85630079 0xd0c19183df06a5 0x1cf410886b90db6 0x115c1808abb141e)) (q (w 0x244c38b80f8824f 0x5ee36986d701f3 0x3e639480f90e5d 0xf601e80091281) (w 0xb02108c3fd143d 0x2e444d433b86ce 0xad615a81a48173 0x7ea1a9c11314c9)))))) (q (q (q (q (q (w 0x158c3f741fb81da 0xdd62b481f486cf 0x23cc1ba804b1205 0xcdc2b1855711d2) (w 0x7d42b688dd001e 0x240c03182248097 0x23741bf88b106ea 0x22740fa87fb0ada)) (q (w 0x12e0fa81d10096 0x23cc2b483731205 0x3b40fa80638aae 0x7d403b800f0096) (w 0x11ba025c1f503a2 0x155c47741d18c0a 0x181421842258ad2 0x73c0e84375839e))) (q (q (w 0xe96354872083a3 0x7441fa82dd085d 0x23cc1b988e883a3 0x15a42ab85631206) (w 0x7460e781d08767 0x3c42b6806311b9 0x18e1bd81d11036 0x1fec07683b300ed)) (q (w 0x12c2b188e900c6 0xf60fa803d001e 0x20da025c45b1889 0x292c56340638242) (w 0x2c2403e8bba80ef 0x7044ed801102b2 0x250408d8819106e 0x30fa03ec89b09ca)))) (q (q (q (w 0x4840e08949062a 0x12f461e8819106e 0x13944a086391202 0x74600488db0ff2) (w 0x1f2022c04508ed 0x1fe401e800f03a2 0xb426c407d8012 0x26a44a5832515de)) (q (w 0xcac5928322805b 0x1b3439283df0752 0x26a41cd87230906 0x746286800f0602) (w 0xaf416b8b450fad 0x14cc61485c48657 0x300c1a284e107be 0x1b7c39b87850686))) (q (q (w 0xece007830103a2 0x172c26987511669 0x141428183a90d9e 0x252c20c841319aa) (w 0x5fc27d80828797 0xb5c19587d7098e 0x1bdc1e54083857a 0xd0c37089170f12)) (q (w 0x4bc4bc417f8602 0xa7c0bf83df07c2 0x4be18089a91296 0xf8431a8c29162d) (w 0x1e141a183dd07be 0x23c42f9812f0dbe 0x2430788c90766 0x5fe0078301007a))))) (q (q (q (q (w 0x440e080fd0106 0x46c40c8109106e 0x24400780631136 0x239a031c009007a) (w 0x24031832b8aca 0x5cc1cb875080c7 0x12ec34a87910d9e 0x13d40da87330e52)) (q (w 0x3c41d78a05187a 0x232c28681751032 0x88c17f831511e2 0x100c4a38949010a) (w 0x18c00788371192 0x244a086391202 0x7441654085807a 0x1c820b9c00f0602))) (q (q (w 0x3c4d4839b05da 0x6f416b841883a3 0x2ac23d805c8597 0x81416587d7198a) (w 0xbb60e0815913e6 0x316c138844b0071 0xf7c0d38c290162 0x1b7c60182ed07ba)) (q (w 0x23c428681d10df2 0x3dc46580410ab2 0x5d4584821101be 0x24446488370382) (w 0xc0431c890100c6 0x21444d811b1032 0x24007803d1282 0x18e27989ea8073)))) (q (q (q (w 0xb426c84d70006 0x1a3434d40859296 0xeb41d481ef02ba 0xc9400181150caa) (w 0xc044d4802d0646 0xe419540038236 0x243fc807d0012 0x262408b834a805b)) (q (w 0xbba01cc4471432 0x1a9c0bf82c501f2 0x28e4327865709be 0x244c38b829f04aa) (w 0x1ca439786b90db6 0x232411880390e66 0x39425e83010012 0xd0a01cc00f01e6))) (q (q (w 0xc0426f817f0816 0x1c5c51c807d801e 0xf64399872f0d72 0xc04223803909b2) (w 0x134a0bac4bd001e 0x7460728391063a 0x1ce450787170089 0xa92022c25508b2)) (q (w 0x1cc35c878905ca 0x2134399872f01f2 0xc740e887810cc6 0x114592864b0722) (w 0x39425e83010462 0x2132039c00f01e6 0x2c941c8805f107a 0x1cc084811702a6))))))) (q (q (q (q (q (q (w 0x12f400780df01ca 0x1a9c1f0821680e7 0x1ae41298343068a 0x1ccc39480f90752) (w 0x11411884d907b2 0x222022c00f0602 0x23240228445024e 0x2447384bd001e)) (q (w 0x137c1c8810e808b 0x1cc0228117022a 0x206441b81c11192 0x5d425e800f0236) (w 0x7ba044c0090ff2 0x43e1918325075a 0x139431c80891201 0x8c4492803d11b6))) (q (q (w 0x243fc802d135a 0x49e2ac88f08113 0x24464817582e6 0x5940578bdc83a3) (w 0xf7c0d181a712f2 0x7440d1c8c907ba 0x206441b81c10112 0xb14167800f0236)) (q (w 0x26b40bf82d70fae 0x8c401689250ff2 0x2401e86391202 0x744041801083a3) (w 0x20dc0e080890122 0x5fc007811b1032 0x18e448087f9135a 0x8c40168925007a)))) (q (q (q (w 0x68c0ba40838012 0xb143eb8083027e 0x23240bf82d7059e 0x206441b81c10112) (w 0x24943fc89ad0236 0x24040078231005a 0x20e004803d0c72 0x1b7c3c282e50b85)) (q (w 0x112c073865b0a1a 0x20f458e84830b16 0x11340f640918f02 0x5fe592865902eb) (w 0x20c08b81150122 0x8c449288c9001e 0x24043fc802d135a 0xb6004803d0c72))) (q (q (w 0x1ae43a182d10685 0x1ccc4a583ad0752 0x20e18084d907b2 0x135c000c00100c5) (w 0xcaa001c94b0006 0xb60048089005a 0x1a0c39b86c9026d 0x1a43e940638222)) (q (w 0x1c5c23884750972 0x4341c884d90e5e 0xc8c1d4815c80d3 0x113432c83050caa) (w 0x26a44a5869109b2 0x29940b78683107a 0x4ac46480db026a 0x3112044c1bb01da))))) (q (q (q (q (w 0x1d0c42581a3801a 0x746399894b0db6 0xfcc4c0822311e1 0x1ca40e889cb05fe) (w 0x100c31a859f0b06 0x43426f889b0bea 0x232404481090226 0xb40dd800f01da)) (q (w 0x240430788371282 0x746004803d0c72 0x146c4bc82c50b95 0xb641918a490752) (w 0x175c4b741ed81da 0xc0c4bc8299058a 0x1d3416c84d903da 0x14044d4894b0f12))) (q (q (w 0x1a0c343868b09e6 0x44406d813514ca 0x3b409588c903a2 0x250401681bb001e) (w 0xf431c89010c1e 0x11400140db8012 0x13642cf893d1136 0x14044a5878904f2)) (q (w 0x2994341868709e6 0x3b44648231026a 0x250401681bb001e 0x18e4480860f106e) (w 0xe06d8009007a 0x44426f806902bd 0x240406d88e70006 0x24464803d0c72)))) (q (q (q (w 0xe007802d01da 0x26bc4dc85d9064d 0x7c480402d89b2 0x183c464834b0072) (w 0x20dc01e898b1136 0xe600780090006 0x116109845b141d 0x20f45928069824e)) (q (w 0x262c44d83011192 0xf7c1f08be881b7 0xd0c14f82df1976 0x1ca435c86db1226) (w 0x236c06d84d30e66 0x262c44d83011192 0x3940048003007a 0x194206dc00f01e6))) (q (q (w 0x36c225872100d2 0x394079803911b6 0x262c44d83011192 0x3c0018837007a) (w 0x20c48040398012 0x2324223834b003e 0x15ac480401f8012 0x1ae448984e100fa)) (q (w 0x13641ec87330e52 0x226c00f88db0602 0xf430788371316 0x1a6004800f0006) (w 0x1d440ae80d30bb5 0x5cc02283df0ca2 0x49c00783010a1a 0x1c8436786cd0d1e)))))) (q (q (q (q (q (w 0x236c034844b089a 0x232408d8039003e 0xf44c5889b0c1e 0x3c0048003106e) (w 0x24940e48426803f 0xe63fc8231115e 0x23c41f98c030b49 0x272c04889010142)) (q (w 0x134c39987290d72 0x1e0441e84830896 0x4540bf83011192 0xe400f84df022e) (w 0x20dc307898b1136 0xc464803d001e 0xf7c2c0401f8012 0x16cc2028a708073))) (q (q (w 0x16d402640698be6 0x101431786310bbe 0x187c31185990bae 0x1594272404d8c1e) (w 0x1cc0af407d93b6 0x1f40a2855f1202 0x1fe40e088c90022 0x46c40c801f11ce)) (q (w 0x20dc01e898b1136 0x1ce004800f0006 0x9c403ec59b1275 0x34e13a82110bae) (w 0x20c20586a503a9 0x1e241a18323021e 0x1cbc48086b90db6 0x8426b855f0e66)))) (q (q (q (w 0x34c084801100e6 0x20640e0804d09e2 0x262c44d83010236 0xf40078231106e) (w 0x239c3fc80031192 0x20da00fc009003e 0x92441b40738392 0x1fe400f88af124a)) (q (w 0xc004803d0462 0xc4c5803c803f 0x2441b80091136 0x2c4414e832881a7) (w 0x106c37c89a91296 0x43e4c5883681b7 0x26a436283ad121d 0x1a0c41e83df07c2))) (q (q (w 0x6ec63b891914ca 0x23240698113024f 0x3c00f80ed0012 0xf9c307817681a7) (w 0xb7415a415d86c2 0xf3c21c842d17e2 0x2d1c2f98631038a 0x6c4532415f87ee)) (q (w 0x57c41b417389ea 0x44c0afc1731032 0x22bc08781779136 0xc00f80ed01a6) (w 0xe01e800f0012 0x7e00186370079 0x2a0a0bfc64d0dbd 0x15b444741d18986))))) (q (q (q (q (w 0x7be1b4897a83db 0x182c4a587590771 0x111c55d81290e6e 0x182c1dc41298a1a) (w 0x75e4a5875903ae 0x2bc41f985a10429 0x143409481d70ec6 0x8560798457088e)) (q (w 0x75c38987630495 0x85e223850d18b6 0x195c3b186ab0c05 0x7ac0eb810d0222) (w 0x314c223850d0252 0x20ba0f5c45701da 0x6fc2ab87f10676 0x18241b481be8447))) (q (q (w 0x17b4111812b09ce 0xcec41a41bf88ce 0x20b2111c231042a 0x20d2125c5630676) (w 0x92c11183730582 0x15a42f8860909ce 0x88e0df846706d2 0x22644488215042d)) (q (w 0x5411185690ac6 0x8560df84570462 0x1c0f585631121 0x85409584e703de) (w 0x3c1188467037e 0x6fe00f803d0006 0x15b4273833b1055 0x7c00181ed03de)))) (q (q (q (w 0x1440f741bf837e 0x75c3b1826c80a3 0x7ae2f6850d088e 0xa241478341158d) (w 0x1fa431082910e26 0x145430785d7045e 0xe241548557088e 0x894408882f0382)) (q (w 0x7b61bf85690aae 0x2f220f7c5570fe1 0x29fa0f6c1ef03da 0x7b416342158b62) (w 0x45432c421781be 0x1e5402080830122 0x5d422380fd01ee 0x155c1128bc91022))) (q (q (w 0x85c00381ed03de 0x7c0df83370236 0xb1c007803d0006 0x22c3e640838006) (w 0xa2414782eb049e 0x188414884f10b12 0x183c2eb822f0c46 0xdfc2b4856311ca)) (q (w 0xcdc06f83890552 0x46c40781c10a5a 0xd9c1bf8563105a 0xf40df808303d6) (w 0x22e00f8003001e 0x22c26b89850645 0x239425e80f902f6 0xc040f585690ac6)))))))) (q (q (w 0x7c0df8337000e 0x183c0018083001e 0xbac080408b807a 0x13c42c48289051e) (w 0x8bc31186210522 0x23642b1860f0bae 0xaa41bf85690ada 0x4060e0837f0712)) (q (w 0xa2403d82eb0f95 0x188414884f10b12 0x1ee46c860f0c46 0x5f420280b1033d) (w 0x3dc3b7807b0bae 0x704080814101fa 0x13b42b1880d1056 0x1ee1bf856d0ad2)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,32040223987476767435145223),(1,16644382826),(2,3456759802112509794809503356645026060241616900),(3,1491011),(4,121),(5,75564874335441879613825181),(6,193521630421024),(7,11342266420),(8,9150301217023463555192),(9,306258520033099784),(10,548888),(11,119860593524869),(13,119860593524871),(14,119860593524883),(15,17248362602),(22,3726548580652896518164),(24,68915413009811295680380948),(25,4624924240484863793642370216673428),(26,65289521431600288649969817),(27,633901771461422383023252086852),(28,14905446628856175190060),(29,6936791018916401111197),(30,16912818282),(33,1540393803033378823),(34,463901001544548359),(36,9334881264245730042028),(37,32040334591379466069622788),(38,633901773822821831875207864440),(39,11363433064927097757716),(40,1153058406086811800),(43,4990042273254063587134293620932776),(44,130881457447797740938911782),(45,131404995559591),(49,228700096462855),(52,1153060608331341983),(57,1116998821265743992),(59,508946894630846472),(61,42540427931310691319662337945630154780),(62,1153060608197230765),(63,9298064320797154025604),(65,761166617987522584),(66,8458027278236877186183341763887110),(68,5030334719355303511258571083005958),(69,761166616041365528),(72,1010193228122439061068906422325),(73,75263602133731558665928852),(74,3800470670434248212505),(75,77380587633873822646468701),(78,24181209923189713613799432),(80,140754267545831),(82,65289410679069454651039877),(83,9335174032858675683481),(84,92363272142888),(91,41543405450615606155445765156472332408),(92,9445859001998527889462),(93,981897982156128310),(99,62871780364728738858016908),(101,32039227755207096587706374),(102,105015642783903),(104,1603338098971279396),(105,136350784110657),(106,633901772678961549928897519769),(107,1441187619047546897),(109,136124911159137433810166189934131753926662),(110,100067639189659),(115,486444291670638660),(122,1153060609337974943),(124,103064837295805510552404023),(130,74960190033170583287275584),(131,93997893635177293057015828),(133,1396149973036507155),(135,1153060609472258168),(140,83567179104280),(141,35737819324445),(142,508962289404682272),(145,9334881263145278742681),(146,1135007722082852996),(147,262463238002848716360480112660),(148,77380586971763856070058006),(150,98962892128308),(151,69288301455047768654577718667350769686),(152,6789226077367021281303),(153,3394345038496005259272),(158,19647332212727234005508116),(163,846783027205791484747553325060),(174,77380587377135658672136344),(175,5192923331155228051443365405966356),(179,19949305399697012900945941),(180,614073876825574466370520776824),(182,72544367756477362286616726),(184,96716463925149483609071637),(185,15944596504596),(186,454893802491117573),(187,5192923331155228110017104972029972),(189,93393430738888477154754615),(191,20871610388),(192,547232367410423296172934414472),(193,633892100386920383311192031389),(194,1153060608801169580),(203,1873523836016951304),(207,57429843203460139597349006),(208,1135013219036217396),(209,871543943722318825598394351620),(214,5132068672287477190466749028606100),(215,11806425149670294937632),(217,75264044815070121630638109),(219,76472712479359561232523328),(223,11342266422),(232,508935897098723345),(234,123324010913295462690209840),(235,126039962567257068392710197),(236,10920720216006590529543),(237,6004316232610755275095886044381188),(245,77380587629290503056990261),(248,9445813924218598056086),(249,508962288129548317),(250,2064632),(251,3911052053483666710534),(252,1134994527540666500),(253,32040223865872979486744601),(256,188021186420755),(264,842261101920100502),(266,1139547611433066703),(268,2150123606938564385632907805646854),(269,633901773896698891162475069660),(270,4132561609405443358757),(271,819740904289386517),(272,633901771609009859605614600260),(277,17614319630945720442027993338986151940),(281,1477220814515675143),(282,76472970796814341351121049),(283,1139514621720789020),(284,20737073181),(289,58488181977756109082041701954087960582),(290,1612345298024652847),(291,9150409306713055330424),(292,77380587377133458709274777),(294,1387207095547764772),(299,139104395649205),(300,139104933036143),(301,13208364209364596613161),(302,68623545465425249083121153958574702596),(303,196269604307017),(304,170428463505427),(305,122406174453919455710953476),(308,138550545940501),(311,2150190464163240320447001577947160),(312,12483674284),(314,1153017722612998294),(315,819754098428919829),(318,66496823753066854348914835),(320,140753461698719),(321,9445872477612233072813),(323,22951780407),(325,463926291855622166),(328,9335174029560946065580),(329,9445800424966601416864),(333,454917444608753700),(335,11363649248705133297709),(336,1261030437329993735),(340,139104932454559),(343,56830784619343816698657758077882875908),(349,1116978479696379925),(351,106115691421877),(352,1153022671958827161),(353,76472970796814341418229908),(357,1441214007528112145),(358,16980517095),(365,9445602263833815384224),(371,1544748417559986184),(372,106115355779217),(373,508966137695313937),(376,193519415459869),(377,1085473625686139025),(380,3300654586221255948571070830489630961832181764),(381,1080969475564830864),(382,139104932700348),(387,981897982156013608),(389,1139547608345673880),(395,34154847944022551831978004),(398,3911128614679211057158),(408,1022570512784315483783228964868),(414,8295760574069438154929895926456324),(420,3800344565246635327510),(422,855785096552431766),(425,414361404435537940),(426,163283651395616),(429,13208377720165357772847),(441,508963389520289812),(442,77378373727307819205763225),(444,5071211539956281710151701403910290),(454,756693258352263196),(456,3911038544336803479558),(457,1842008533156143110),(458,7464798320405253595339009984692256),(460,30830265051111516765470724),(461,229255087431757),(462,1126036808993767476),(463,130304611565733),(464,139103590424749),(465,9445859002551438721230),(466,162185079259202),(474,139104396042430),(476,881516076111730513098773905476),(477,9445602261633114284177),(479,103915996954781),(482,1914091971422289968),(483,1139547608412782745),(500,106115691282591),(501,12953575596),(503,74356059178275094828146838),(508,1116993325049782392),(509,1441256896803119152),(518,98538375230490662968623145),(519,86871888822293),(526,71335072983974559677186180),(528,1396149973036736537),(529,1139516820946346144),(537,65289410566464070132859025),(541,112163609419908),(553,1080994217999302828),(560,13577312605486631624745),(572,9445859000902237913247),(577,224307486228546),(581,14647012062338903851012),(583,58488323989284749049410164600022073376),(584,1441203012411818032),(590,98966516727829),(591,1026919681288339477),(592,1460509298897804144681753608503300),(596,9224480046622554079378),(601,8781582534722819711121),(612,4868288397835182769117675557847176),(613,58488323989284749049410166249289588768),(629,9445872508948851368095),(630,139104932790456),(636,13577312604387119996969),(647,1603468391099416653),(649,9187325324955051303060),(666,1139536056761712694),(670,1153060605713186870),(673,1139541563112169662),(674,8781690634857772146854),(695,279808000481163904260715790380),(711,1639371844329504812),(712,490947340065587244),(713,1153060608935387248),(714,9445872508949925167261),(718,106115154485398),(722,201218144985134),(723,201218077802542),(731,1080995317645164718),(733,32039338422153590855483396),(734,886454532439467932373360123940),(739,137454457053343),(743,9335160519309470974136),(746,96716463884617087231197205),(747,139100905914525),(750,14905446628856040955950),(767,137455665160382),(769,886453927976544622506294968343),(770,106115557081245),(777,16980582590),(782,33249260523574189116170278),(788,9335083931726922555552),(792,17181819070),(793,138553767559237),(805,1751936540138848260),(807,1769950938648330244),(808,1787965337157812228),(809,886396201694690895436865437737),(811,1823994134176776196),(812,1842008532686258180),(813,27985150020),(814,12544812900801583775764),(815,21542699028),(816,2793769),(820,3350793),(821,105015038804127),(822,59243416400319521383055493),(823,15238406774648604123174),(824,12819202207),(825,140753461674143),(828,1531349228101337141),(836,3514649),(837,3547417),(841,130881457479341079802462230),(846,77378373727311667630702749),(857,3547433),(858,3481897),(860,3547447),(863,1783483730447679532),(865,1819512527466643500),(866,1842030525603495980),(867,216061149020226),(871,222658218786882),(874,2531625),(877,3547445),(878,2548009),(883,77380144655277889709932703),(884,140754468872423),(886,3350845),(887,139101174472878),(889,3350847),(896,3547457),(897,16980123831),(898,247610980104290664207699984388),(900,76473007568705299435217053),(902,3252551),(907,3481929),(908,3514697),(910,139100905971886),(911,1085473625417883808),(912,217710416461890),(917,1535784104560762918),(920,486444291267829796),(922,463926291855605782),(932,3514721),(935,1139545961829621919),(938,1026940575633997924),(940,3416421),(941,3481957),(944,2941225),(946,34156213174254881468710950),(947,3481959),(950,14610321265866765189166),(951,900800198816596040),(952,1153056756215414943),(958,138548264091780),(964,3481969),(968,227057339220018),(975,633901169285962898889598427296),(981,9445872480361213518005),(982,107605761626495690282967060),(985,13134568224770857803817),(986,15385039458423552778281),(991,9335160519309470924981),(1000,623990696688986379089479933980),(1007,633901771793504321941212995729),(1012,1878140149546057796),(1013,51177427936563469212387987541813526534),(1018,1139511323186667673),(1023,1837655572058251330),(1029,1117012568181407864),(1034,828762948898226326),(1038,995384038536683655),(1044,86871217586308),(1053,77378373754333815486283921),(1054,224307486367810),(1055,13134545706773056495657),(1057,3911038545436516827154),(1058,9150409303414520447096),(1059,594282856124500891624589729940),(1060,5192923328738667914020240177209492),(1062,414375151082700808),(1063,454914145268604936),(1064,77380587633867216986079252),(1065,9335174030108285902912),(1066,1153060607526084765),(1071,77380587633869427754893516),(1083,828762948696899734),(1094,633901773084789919550507647136),(1109,77378373745326616365760657),(1113,9445602263833815285905),(1114,13208332683067894718505),(1116,1035937877538168884),(1118,77380587615828638147461278),(1120,3911128614676862124036),(1125,1116972980930379896),(1127,9445602261634255282336),(1137,7221171720672784290419942993207364),(1147,1333091880732368901),(1155,2892057),(1156,100617461948569),(1160,3800484193328966434857),(1161,3383639),(1163,3383607),(1164,2287643992258695602198),(1166,1261038134381191188),(1168,11363487112520941248532),(1169,56826191963905616159858828),(1170,833231906056503320),(1172,1062970470419071028),(1174,139102986444988),(1176,1535763211088166944),(1177,140754468700348),(1178,140754200232120),(1179,17249017920),(1180,139102986444981),(1181,140754468831420),(1182,137454926880927),(1184,17247961152),(1186,8153924806871477682217),(1187,828762947891486870),(1188,828762948696793238),(1189,3416405),(1191,684613120769458200),(1195,176477790928928),(1196,279804976653788186213557207060),(1199,2629943),(1200,4169459607200273399840),(1201,1112492474403037332),(1203,5866771765253798805646),(1204,9445602263833815408807),(1205,1108018015457779889),(1208,1153060608666992819),(1209,1400655222401269792),(1212,3911052053485881507884),(1214,846777897163399315),(1216,824256599485046934),(1217,9445602261634255151257),(1219,1153058408301519029),(1220,841831266974849477654486622214),(1221,140754468397215),(1224,77380587633869974691815598),(1226,12987016785231851560985),(1227,9445872513898734067869),(1229,1441256888481480736),(1230,6789217068525815013509),(1236,3416373),(1240,1535756613347213332),(1241,306273915075067924),(1242,306275014788022292),(1244,454917442997878804),(1247,3514709),(1248,1153060605445120093),(1252,9445602261634590695569),(1253,3383655),(1254,1612349146651181129),(1255,911213333594141958286417928200),(1256,77380587377133459179020441),(1258,53198639728292136364343429),(1259,1612349146651205705),(1260,1391638675888324644),(1262,3449161),(1263,140754468913390),(1264,1261038133911388168),(1265,9335174022960856342696),(1266,3449129),(1267,58035265456530580094386199),(1268,1387141674270367780),(1270,77380144655275690619568285),(1273,1396149973036736550),(1274,1153027619828261021),(1275,13134536697924198768681),(1276,3514711),(1277,1261038135790534681),(1279,10920927384338698674214),(1282,22817447965),(1283,9445872513898734149806),(1284,1026930679088717888),(1286,16845750444),(1287,315282213841453078),(1288,2695465),(1289,34154847944035746575597576),(1291,3456759802610970310560007358970267057571020804),(1292,186923755470921),(1293,98966515687445),(1296,10330361346455935041553),(1297,1026930678283411508),(1299,846777897297813668),(1300,1477242805084012552),(1301,12101573059248231096345),(1302,1387138925356941337),(1303,1121496924677243028),(1307,4169450600001018658848),(1309,17249017968),(1310,9334903781686459678748),(1312,89464680070542517336350758),(1314,1121499673590669445),(1315,828761849185280148),(1318,12819292332),(1320,15436906723),(1321,34155881060791314865848352),(1323,2793753),(1324,22817644612),(1325,186933889433620),(1327,1337586683192983560),(1328,315282212633387028),(1329,1950087779065298969),(1330,414348759582031892),(1331,138542089404440),(1333,10330424401798990340103),(1334,2629913),(1335,19647258394216945212899348),(1336,1153060609338491070),(1337,1396220891536605206),(1342,9076838540031285583911),(1343,139104933036270),(1348,11806208974137992675345),(1349,19647332212727234408218646),(1350,633901773896568260373860524053),(1351,32644723813277031559643172),(1352,8412562077158187901096),(1353,22064667280066536146149396),(1356,633901773859715317825550090421),(1363,5192891141994123632034088530215056),(1364,186923755315220),(1368,463924642386853910),(1369,4624934140076169162931527503552660),(1370,3800484193328764862484),(1371,614075085788296581294037450872),(1372,463921344053166100),(1373,188023401160726),(1379,1477242805083996168),(1383,75564874335441879278280861),(1385,9150400307211321409636),(1386,9445872513900143747260),(1387,227056063946774),(1389,12101424440460393652241),(1390,8449437547608159715461),(1392,9445872477612367298735),(1397,6789226074074929946774),(1400,1612345298226061350),(1401,106115691118616),(1404,1135039057156775977),(1406,539799287967762446625228865678),(1408,3394507171931082620936),(1409,11363649242107862130708),(1410,1950085029682249736),(1411,170427993604115),(1414,125355601207437),(1416,27984953364),(1417,2150190453584585897409895756611588),(1418,140754468913342),(1420,633901773084911518939671339176),(1421,10330505466592283009046),(1422,1837530777488334914),(1423,13208364209366676987945),(1425,201218077802535),(1426,1842008535035191302),(1427,11806425149670160670752),(1428,202317723689008),(1429,163423802254450952530827460612),(1430,9150454357554480742416),(1432,22817284116),(1436,12953575478),(1440,12101519019901194674201),(1441,11437229051169969717255),(1445,8892199941621991866527),(1448,65288783476248604302254213),(1452,614076294861681134167680811156),(1459,1126035162276544687),(1460,120953460228148),(1461,846776245680496677),(1463,1139542110049312935),(1464,32644723813294625893433412),(1467,9335174030109158318237),(1468,19949305399692064763060228),(1470,96716463916146133651742743),(1473,1261030437799796741),(1474,1080983771162443888),(1476,106115557138460),(1477,1139516820879220884),(1480,1603340847884836932),(1482,1139516820879220900),(1493,16912998583),(1499,10920927381589449711621),(1500,14508622630536774728974344),(1503,14905446628855839596585),(1504,1112492474201571476),(1505,195720251220036),(1509,139104395952316),(1511,9150292209824074612856),(1512,139104395632813),(1515,9335169515514481582200),(1516,31133566412661804285370376),(1522,139104932954300),(1523,14508622639543973983731720),(1524,262463237744553761983627837444),(1528,131957436235919),(1530,10920936392637465042980),(1534,77380587633837538762530870),(1535,9445859000902237937823),(1536,136905372672152),(1537,11437445232199360462895),(1538,215511796146222),(1540,3911052053485545758726),(1542,1035913682980986908),(1545,178283313818643190094904737796),(1547,855785096552431639),(1548,16980582638),(1550,1914091971422060592),(1552,136903694753976),(1553,1657386792661884976),(1554,9335174032858675683512),(1556,34156176271758433135837230),(1561,68915560935102388437680260),(1564,9445602263833815285919),(1566,43984827621405),(1568,140754468479159),(1569,9445854497302610641048),(1570,3911052053483196825604),(1572,504463086750023717),(1575,8744747577974843482260),(1576,454917443333423124),(1577,463926291855605780),(1578,122105418783589787157012521),(1579,1000352269719158943043713048608),(1580,140750240489647),(1581,486444291670442004),(1583,1531279404817784852),(1584,1603340847884836900),(1585,9076622342514455814294),(1586,188021186420761),(1588,8449433044008532385925),(1590,32039227755207094104539140),(1594,10920927384338698674184),(1595,1261043631469543444),(1598,32040297697891868742270982),(1599,270245118056046612),(1602,1603336999258365988),(1603,1112492474403037317),(1605,11437445230550093045801),(1613,1153060609002873020),(1614,609136019573626447386241253544),(1615,463926293130977321),(1619,1337602078235050020),(1620,30527590802285351592599560),(1622,55616491367525793297137797),(1625,2150190453584401461496005454520324),(1629,188023401013255),(1630,11363649245956354228265),(1632,1441187619047604249),(1633,1531279403542552601),(1637,487301963791058876397327476192998517260292),(1639,1603336999258103813),(1645,1842008533156159492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x175c31085970ee1 0x302058c60f17fe 0x1ee45f8808f0386 0xa2414a82eb14fe) (w 0x188414884f10b12 0x2c43fb860f0c46 0x584254408f8bda 0xaa42eb40b181ba)) (q (w 0x166c3b8408f811e 0x183c2eb862101bb 0x1f7404785ed0552 0x22c03d87ed0fb6) (w 0xf408d80830a5a 0x6fc19b801f0006 0x1c093407b801e 0x20e08980ed066e))) (q (q (w 0x1ee00781bf00f6 0x22e286844703ad 0x11c430184b70749 0x22e04587130ec6) (w 0x23e45182491055 0x20b2080c4fd036d 0x158c0f588a50492 0x8c4492800f003e)) (q (w 0x92441741278bf2 0x24942ab8127114e 0x49e00f85f90462 0x49c3f384e71841) (w 0x17e4118892508ce 0x23e2b6808e824f 0x49c047856d0fd9 0x7c2fc8231124a)))) (q (q (q (w 0x4ac2b6830a811f 0x1084281817e824f 0x17b431783dd1232 0x22240bec0ed0c1e) (w 0x144093837b13ce 0x23c09582310bf2 0x16f200fc00f003e 0x45c02240519396)) (q (w 0x79422389b2808b 0x20442a4880e811f 0x5fe4d884d6824f 0x6de40685551021) (w 0x189c0dfc5890f65 0x139a0ebc4f109a2 0x12fc56d41ed8aaa 0x153c2ad88de83df))) (q (q (w 0x88e2d889de842f 0x1d7c3ab86b300a1 0x14628681e50a3e 0xe84112c3eb1629) (w 0x9261d083ea845f 0x92e2f68af31629 0x10ac1f582891275 0x93e1e789d1039e)) (q (w 0x25aa0dbc37d036e 0x20342b989d10ba2 0x14b41be80a709c6 0x73c16d41b7836e) (w 0x20341d083cf04a7 0xdf405381b709c6 0x31b426941b78bda 0x95618080f9008a))))) (q (q (q (q (w 0x13c412fc25f0f65 0x111c49d892d0b12 0xfac2d9862c84db 0xf3c40882798dde) (w 0xa4214ec60f079a 0x153c152c9d10512 0x24ec1be88651002 0x85c1528126856b)) (q (w 0x24ec1be82b504da 0x14541298126854b 0xa7449d82a50b36 0x174c4e8412786fa) (w 0x24ec1178573101e 0xf34112425386fa 0x14b40f58253044b 0x3c40db8467024e))) (q (q (w 0x1eb214ec5ed003e 0x9e2152c93b0b12 0x152446882a5079a 0x183c05384e311a6) (w 0x18ac2e683a284f3 0xbf449684ff091a 0x894152c60f1276 0x1b6c3ad82790a5a)) (q (w 0x218450287330e5e 0x6dc0b780a709c6 0x21442c48050836f 0x17b40db427983ca) (w 0x26e42ec808e836f 0x207c136882c811f 0xa942a4862f07ee 0x79401642b58c1e)))) (q (q (q (w 0x89415a402d888e 0x15ca093c12702de 0x274412985d30a2a 0xdf449d82a502de) (w 0x49c296822504a7 0x7c14e81b708ce 0x19ba0dbc24b0bda 0x1b4c35f8225922e)) (q (w 0xe9c2eb83210532 0x16242c686511276 0x14340f28051008a 0x22944568301041a) (w 0xdac2b085671112 0x138c2aa84ed114e 0x2294504825e8497 0x954444425f9146))) (q (q (w 0x229c25e8b15149a 0x156c2a4859b115a 0x188c2c484f104be 0x228c2f6860f1276) (w 0x39407888070496 0x92e00f885b01e6 0x209212ac5b313bd 0x175c12fcb15080a)) (q (w 0x17b407888070496 0x222413c88a48497 0x13b4453836b0ac2 0x9e630784e30aaa) (w 0xe9c3ad81bf1275 0x282432e802d0e5e 0x22220dfc8a3114a 0x18bc2cf8a4d04b6)))))) (q (q (q (q (q (w 0x135c39489cb0c56 0x24ec311859b09e2 0x5ec191429d8c1e 0x12f429e817b8602) (w 0xa741d3855b115a 0x6fc2a488a708ae 0x17b412582791146 0x7c0db87e710b6)) (q (w 0x111c11041b7802a 0x144c2948970837f 0x288c488424b866a 0x4b213cc46710f6) (w 0xa3c2188149066a 0x15242a782910512 0x138c49d82530a5a 0x4b61be85ed014e))) (q (q (w 0x4b4129c3c90739 0x6dc00f860f0232 0xa5424684c88233 0xa4427f81490512) (w 0x24ec17e8623037e 0x1c720a4c60f06ee 0x1bc3e3814904aa 0x201c27a884d00be)) (q (w 0x22945048573006e 0xddc25e860910b6 0x6fe42988ad1146 0x3fc27f848d0745) (w 0xddc17e86230496 0x1c7212ac5490c1e 0x214c0df825504be 0x21cc1bb83c70bda)))) (q (q (q (w 0x7c0db81190fce 0x3c44d88a048233 0x46649b8118836f 0x310a0dfc1b91441) (w 0x17644dc425f86e2 0x26a40f28a2c853b 0x23a083c6df020e 0x2aea047c1e5088e)) (q (w 0x10d41c842b585ce 0x834089828a858b 0xb1e43e887110f2 0x1eb20bec11302f9) (w 0x1ccc39786db0eb6 0x13c451e892c85a3 0x16241688a0509ae 0x224430781e510a2))) (q (q (w 0xd3c4b48c9c85af 0xa241f8842885b3 0x188c31084a708a6 0x2814606851e85b7) (w 0x162436b82d10eb6 0xb760f288510652 0xb6c1d383cf0a6a 0x139c2b385550c1e)) (q (w 0x5f416b83650c12 0x46407686450256 0x1b6c02787ea85af 0x8ba027c1110e66) (w 0x158427342df8c8a 0xb5e16f82d685cb 0x7c16b817d0151 0xa92054c6450232))))) (q (q (q (q (w 0xa3c14485550306 0x1824148818389ce 0x24b41ce837104be 0x94c30786451276) (w 0x464054812b0c1e 0xdc41728a988153 0xb7c05442538c8a 0x97e14782908153)) (q (w 0x1824129818308a5 0x2a20c1c2fd1276 0x41c1a240a98bda 0x5f2083c1130602) (w 0x14f2129c119126e 0x94e0548253126e 0x51a152c6db0651 0x229c16bc9f90736))) (q (q (w 0xd0c2d886df0dc6 0xa3c19982ff14fe 0x22944f182911112 0x21cc429889f003e) (w 0xb7e1ee80a904a6 0xd2422b85611145 0x229c5268889041a 0x216c16f85490b36)) (q (w 0x38407580df003e 0x94c43982371276 0x201c0808b1507ba 0x4643078a8d01d2) (w 0x128463241018152 0x19c4448261068e 0xa8409b840300e2 0x1ae43458913104a)))) (q (q (q (w 0x2c54399872907ba 0x201c4cb84f109ae 0x8de307889f02e6 0x101438e807d0ee1) (w 0x40411b407d962a 0x21cc00f885b0232 0x4c200fc0a904a6 0x7c089888906be)) (q (w 0x2a412988730232 0x41a00fc5ed126e 0x155c09340a981da 0x23540788ab911d6) (w 0x93c40980a709c6 0x7c454864506fa 0xf2406a812c8203 0x13d408080d590fe))) (q (q (w 0xdf4053824f1026 0x40600f88a90c8a 0x173c273856105b5 0xd941f883cf184a) (w 0x5f40b988951026 0x40430787f301da 0x41e00f88a90c8a 0xdc41e487bf0305)) (q (w 0x404083887f16d2 0x40600f88a90c8a 0x49a083c44718b5 0x41c4708563139a) (w 0x3c450287291396 0x138c12788d51026 0x15ec2bc837d014e 0x7c45486450afa))))))) (q (q (q (q (q (q (w 0x44c59c8b148233 0x46406a41278c8a 0x49c3f9837d014e 0x7c45486450202) (w 0x8e4194401f8bda 0x3562cb83ea814f 0x9c2080c17d10b1 0x138c4304119959e)) (q (w 0x35449d41278fc2 0x6dc40c83cf076a 0x7941b1889b0602 0xc436836f110a) (w 0x7c00487f90012 0x202c11188f081ab 0x6dc40c84fb09fa 0x2400f81e50602))) (q (q (w 0xdbc44283631136 0x4b600f80090ff2 0x81441b819d00b9 0xa4c0c783dd13e6) (w 0x11fc2518453052a 0x118c26c89170886 0xc9446582d10da6 0x53c09f80f70b12)) (q (w 0x189c06f814b01fa 0xf3c0e7812d1092 0xc0447881b71032 0x79428a83631136) (w 0x243fc836f110a 0x23c406a8575003e 0x24001886d0a2a 0x3560048941003e)))) (q (q (q (w 0x2406a822f11cd 0x17cc0048941003e 0x35600f800911e2 0x73c21583f7106d) (w 0xc040db8819079e 0x79400f80090ff2 0x4b6381889a81fb 0x24001886d01fa)) (q (w 0x223207ec0d5003e 0xc07e888500e6 0x35400f80090ff2 0x13d440c40d58a2a) (w 0x4c62f9822e81fb 0x10c414183e9106d 0x60e03983c90856 0x23c406a813111cd))) (q (q (w 0x32b206ac01f0012 0x8a418a88cb010e 0x63e2fb834d06a2 0x356004894101a9) (w 0x23e20cec5b30a85 0x35600f80d50012 0x1b8435a87670b79 0x1cc21541b783ca)) (q (w 0x6dc64583dd045f 0x2d2c2e9893a846f 0x8e63fc88370392 0x16344e5866f0ca5) (w 0xaf44ff8a8f0d5e 0xf7441b81c9085a 0x14340f281b71916 0x226c106836f110a))))) (q (q (q (q (w 0x12bc23f424f86c6 0xfc17b85b7017e 0x50c09f81450022 0x18c42948527055a) (w 0x20dc0e4842d03e2 0x239c1d082491276 0x236c3fc852d049e 0x240447c800310da)) (q (w 0x924117403f8472 0x21b43fc823711ce 0x2fe01f88f90006 0x2fe05f8c411135) (w 0x221401f81830ff1 0x316417b403f817e 0x35205fc1d30852 0x244a0801f007e))) (q (q (w 0x3c41808c7e807f 0xf3c40c83a7025a 0x7c01f83c9110a 0x1bc5ec403f8012) (w 0x2b5417988e70fae 0xe840f8412d8c1e 0x4b4480824f11ce 0x7241fb842d057a)) (q (w 0xc045078109106e 0x115c1b1889b041a 0x10ac12488e6825b 0x4b6039812d04da) (w 0x4b40a1c00310d9 0x1fe447c803f01aa 0x251458c412d803e 0x5161188515088e)))) (q (q (q (w 0xe841248ad5017d 0x514473860f0c52 0x21b205fc36f0462 0x4b444280bf001e) (w 0x1fe447c803f01aa 0x9d441b400f803e 0x8341808a0f0212 0xc8a05fc3631136)) (q (w 0xc04037823f0daa 0x226c15e8b2d041a 0x2fc1248423085e 0x3c422b802d11ce) (w 0x20640a1888500e6 0xef41e783c90dde 0xfc06a800f074e 0x250400f87f911f2))) (q (q (w 0x27043d6400f8012 0x26a44a5875909ae 0xc643818382805b 0x3c00f812b0462) (w 0x81460b889a807f 0x6ac4ff89fb026a 0x3b4214842b057a 0xfc4210889a80e7)) (q (w 0x1a0c358807307ba 0x239c076802d0dbe 0x23c4007803f0262 0x5740bb402d803e) (w 0x4ac076802d10da 0x2062016c01f001e 0x202a01fc7d70fbe 0x17cc15d88550446)))))) (q (q (q (q (q (w 0x1ce49d8939094e 0xf74033810b0731 0x18c149813718ca 0x6ac35c868b1226) (w 0x299439987291296 0x226c039811309ae 0x129c229828f172a 0x24e42a8893b09e2)) (q (w 0x2324007812b0262 0xb444288f111b6 0x7c0824063803e 0x7c2b288e706da) (w 0xb4442806310da 0x672016c01f11b6 0xb437783cd07d6 0x462016c01f11e2))) (q (q (w 0x18e2fb8357044e 0x2a2016c9410059 0x1ce381889b041a 0x232447c800f110a) (w 0x2b8402b40a9803e 0xd6418685f507e2 0x114c171803a80af 0x714384842d0526)) (q (w 0x129c15d883707ee 0xfa05fc9391276 0xfdc53281730372 0x44c49c84f1106e) (w 0x1ccc3498728807f 0x2fc01f40d589ae 0x8c402b889b0256 0x3c00f80a90a5a)))) (q (q (q (w 0x44c076815e807f 0x23e401f814280af 0xb60168941003e 0x23e40b9804f1409) (w 0x3c50d83a71192 0xf2444283cf1032 0x7c01686ef0532 0x183c02b80b8807f)) (q (w 0x7c1e48885001e 0x7c016803f10da 0x6c3b7402d9282 0xb201fc01d002e) (w 0x13c4471402d8012 0x111c4a587591432 0x4e42828b40809f 0x37c02786830e26))) (q (q (w 0x44c03884470026 0x4c403988f08027 0x232447c808f11ce 0x23e40a1888501da) (w 0x23c405f82b4809f 0x44c00988e70262 0xf2403882310256 0x207455b4013809e)) (q (w 0xd645c5859d0846 0x50a02bc9390792 0x13c02b889b0026 0x4ac00f88f91282) (w 0x3e004802d001e 0x7c0078009115d 0x4e0668062801f 0xed403485970cd5))))) (q (q (q (q (w 0x28c405401f97ca 0x2f5c0c6819302ca 0x2e0058270805b 0x17340c28051111d) (w 0x234c5f285890b2e 0xb34321856711a2 0x15e2b38878809f 0x6dc645404f809e)) (q (w 0x1ce2d7818480c7 0x1ca054c98b1059 0xb72039c5d707ae 0x183c039880d01e2) (w 0xe9c321856711a2 0x16243ad8c608173 0x79419488510dae 0x13c16680b8817f))) (q (q (w 0x4163a785d68173 0x17b408d880d1056 0x2e40078567111e 0x18ba027c057009e) (w 0x183c49d8597149a 0x61202bc5f50c72 0x3c405340b98b9a 0x15c1d380731032)) (q (w 0x13c44288e703ca 0x6f403a40578c72 0x112c19886d2814f 0xc040ba89b5064a) (w 0xb244ec829e8217 0x2c1c08580f3142e 0xc0410681b7008a 0x23c40f280571136)))) (q (q (q (w 0x23e4464888511ce 0x13e00782cd009e 0x300c58383df0009 0x77c0f186b91916) (w 0xc0426b817f0e66 0x156c0274005841a 0x236c2ae804e80af 0x13ec312404f80ae)) (q (w 0x262c40f40578c22 0x21b42b388608233 0x165c05c404f809e 0xc141818cca8173) (w 0x1b6c4e583230bb2 0x78c26b87330e52 0x214427883a703be 0x183c05c861f1276))) (q (q (w 0x238445b821708ae 0x29fa05cc643011e 0x17c45f2812d8b9a 0x4b62f8812c8263) (w 0x1cc4088c9f101d 0x4c4096861f09e2 0x153c05c80f10c1e 0x79439840738c86)) (q (w 0x13c409689288173 0x153c039887d04f2 0x1446f4073809e 0x175c311801f09e2) (w 0x46c407882d17fe 0x2384448860f0bda 0x3c0038643011e 0x2e42788932825b)))))))) (q (q (q (q (q (q (q (w 0x2c54338882c8263 0x16242cb81310bda 0x4c6321893b0c86 0xc844c483011129) (w 0x1c4c36d89bf0466 0x148c3da875f0eba 0x50e00381e5088e 0x203c2eb874f1059)) (q (w 0xa6c2ec8320828b 0x1964399883d0db6 0x15e438982331312 0x79422381430f6a) (w 0x50e07280f3000e 0xe9c0a185ed0289 0x4b6098812d01e2 0x13d401881670515))) (q (q (w 0xb1c13c820d04de 0x21fc003846710fa 0x4b42a7887b10e2 0x2e2018c04f00e6) (w 0x2f94311858909e2 0x156c01840738c1e 0x4a4286808a8063 0x190c2a7886508ae)) (q (w 0xcdc223885d10ce 0x207c321801e8117 0x46c40085ef020a 0x22c42c800f103e) (w 0x215c32181eb10ca 0x7c2ad8862803f 0x262200fc04f0062 0x111c38c89bf0466)))) (q (q (q (w 0x226c22a85448063 0x12dc102820708e2 0x1afc5df858f13fe 0x2c9432886570eea) (w 0x244c38b85ab0086 0x13ec394872f1016 0x16540eb86271432 0x206407280f30b72)) (q (w 0x142c35b808f01e2 0x148c2c4883f11e2 0xc841d483a7053e 0x111c3ae89f70bb2) (w 0x23e446480310db2 0xc631c800f03ca 0x22e0188c9b11cd 0x55205cc01f021d))) (q (q (w 0x4240e0804d030e 0x283c3fc88371032 0xc040fd820d0236 0xe9c05c889b0702) (w 0x151c47884570116 0x3c46488f90812 0x2214436803111ce 0x13c233801f09ca)) (q (w 0x15543b7401f8c72 0xc600b801d0036 0x2362026c5ef0429 0x134018404f8aaa) (w 0x2f942c4851e8063 0x1d6c0f2817f0bb2 0x2242026c4d70e5e 0x22e0be804d0152))))) (q (q (q (q (w 0x2244054c36b0c11 0x1fbc00285ed09c6 0x13446888e111be 0x22e007808b002a) (w 0x14e414c845b0fd5 0x22dc46f8b130bae 0x1764182830311c2 0xca419181e303ca)) (q (w 0x272c490808b074e 0x135c39987290db6 0x664417408b801e 0x73406081530312) (w 0x162417587cf011a 0x2f942718289052a 0x23bc46987f10522 0xdac44c40b9801e))) (q (q (w 0x138c2c4893500a2 0x30646c87f717ca 0x4164ff87610a71 0x285a054c5f10151) (w 0x304c582410f8b1a 0x2a3c175875f041e 0xb4c5f2858918c2 0x3c05c850d0182)) (q (w 0x5407280f301be 0x62205cc1e501da 0xa445f280b1052a 0x704060c60f0bda) (w 0x127c27180a9105a 0x37c52880b911a2 0x175c154882e8173 0x293403182768253)))) (q (q (q (w 0x15ca031cb1507ba 0x22f2096c0a909c6 0x4b458a85d7080a 0x18c2f683c30812) (w 0xf5c00781290bda 0x13f4018808b0172 0x18e00f84f109f6 0x17b458a84051059)) (q (w 0x22c05c80630bae 0x13c427d84fd0062 0x13140614063803e 0x2e62d985d68117) (w 0x4a64ac850709f1 0x13439983a70549 0x23ba026c1e509ae 0x187c05f85890252))) (q (q (w 0x1b5c3c4804d0c1e 0x24cc1d381e50652 0x183c10d404d801e 0x2e605c8a7e817f) (w 0x2fc2f7860f0c46 0xb42031c01f00c6 0xca41d38be50b12 0x2fe39986db03ca)) (q (w 0xb4c1d781b50835 0x1c0405f88e5101e 0x155440640bf8e66 0x7c00780bf140a) (w 0x13c4026412980c6 0x3c05f84d70cf2 0x136031801f0252 0x8340288045021d)))))) (q (q (q (q (q (w 0x20444028301036e 0x204c27185550152 0x5440b880d101e 0x3b407880f3093a) (w 0x3c00f8063009a 0x14608c8100809b 0xc8c1c7826117d1 0x1b6c3c883dd1806)) (q (w 0x1ca40f48b150d72 0x13c426b817f0e66 0x5d4286885d10ce 0x18e0078301008a) (w 0x62c5f8813f033d 0x122420280b114e2 0x187c42f85d70956 0x207c1c680630c46))) (q (q (w 0x49c054860910b2 0x183c2f680510fc2 0x15544328a5102de 0x2162028c86110c6) (w 0x144400811b0232 0x3d42eb4051801e 0x18e2f684fb0182 0x12ac24480b10315)) (q (w 0x17b4031861f10be 0x200440f838d0c1e 0x49c054855514a2 0x37c07680f10fc2) (w 0x7c026886100a2 0x834583810a809b 0x1362028c1e5036e 0x18e2268bb70cc2)))) (q (q (q (w 0x81c52086dd13e5 0x1ac452040a987c2 0x2c9408b820b025e 0xb4c07680150122) (w 0x1cdc0214091801e 0x18dc02640438d62 0x10d458886f8809b 0x68a05fc0db0836)) (q (w 0x43434587431706 0x2994399894b0222 0x175c5f240c189ae 0x1dc408d859b101a) (w 0x184c4c58405111e 0x3c2b0882b0bda 0x43405f404d809a 0x2a05fca6f0222))) (q (q (w 0x2e312859b019a 0x1be43a1848f0831 0x135c00084d8819b 0x106a000c94b010a) (w 0x132042c4190996 0x8ac11d404d8c6e 0x36e65d835b199e 0x19bc3ac89e504c2)) (q (w 0x1bec48b89131396 0xb4c20986f70df2 0x1d9207ac20d0a1a 0x17b45f2858904b2) (w 0x4e2080c55510fa 0xe9c080410b80c2 0x21f4286820d01ea 0x21d443f88790aaa))))) (q (q (q (q (w 0xf74441800f05a6 0x20844c588710c26 0x3d6026801f10ae 0x21e407a856110f5) (w 0x29c2026c637009a 0x16242cf8be507f6 0x2f942cd88e481eb 0x1dc440b83d700e6)) (q (w 0x184c44c84050236 0x3c2c988350bda 0x252c598841880e7 0x11843c787850e02) (w 0x29fc309859f07ba 0x238406e88308203 0x2f9412080650722 0xe9c18f8a1909a6))) (q (q (w 0x252c20c84130a06 0x1e3c3c287010d66 0x6ec18b40dd88c2 0x283c06584d8821f) (w 0xc0410680f9008a 0x17b408040cb88ae 0x40600782d3097a 0x167c1ee82b701b9)) (q (w 0x542f68a7f0c26 0xb4c08080ed01ca 0x1ce0078073097a 0x218c2d881eb10c9) (w 0x2f9427d859b060e 0x1dc42eb8a0705fa 0x29fc309881f056e 0x183c2f68c3d1002)))) (q (q (q (w 0x3c039886b097a 0x13cc1198c0880e7 0x19451440dd89a2 0x37426983911086) (w 0x1e143c3894b13ba 0x18dc03940dd81ca 0x118407a84f880e7 0x1ccc39787010f12)) (q (w 0x3d62f6863705a6 0x21c43c189cb04b5 0x20842cf840308c2 0x21f445c8a7f0c26) (w 0x40625e85ed08ce 0x13d431180b91005 0x152443d8a1909e2 0x17b431b860f01ea))) (q (q (w 0x3c4418101097a 0x13400f807310ae 0x1ce5088ac6809b 0x24c205cc1bb0181) (w 0x40650283af036a 0x18441e8cdb0111 0x6ec05c80631772 0x79416988c911f2)) (q (w 0x24f2044c86d110a 0x13ec27e880b0b62 0x2cc26641198c1e 0x11fc02e84a30156) (w 0x52c0a784630452 0x13642218847179e 0x704473858905a2 0x4840c786250242))))))) (q (q (q (q (q (q (w 0x171c2eb405d8382 0x172059c60f0157 0x17630784030232 0x1d2437c85030109) (w 0x5fc19286d91352 0x2cc02e889b0602 0x239c0f280890ff2 0x206446d88c911f2)) (q (w 0x7c48082d30202 0x134007888510da 0x20dc02688db0a96 0x5b449e405d809a) (w 0x1fe40e080b38242 0x40440c84030112 0x14444d890105a6 0x21b447888c911f2))) (q (q (w 0x122028c837110a 0x18941328599016e 0x13c41d3800b0806 0x2e405f83871136) (w 0x23e4204812b0106 0xb4c08088191192 0x239c442886d1202 0x7c307805d00a2)) (q (w 0x2ca024c04d001e 0x1d0c04240838806 0x226c18080010df2 0x1243fc81c10106) (w 0x40440c88c911f2 0x2214436890105a6 0x134307805d00a2 0x12000c00f003e)))) (q (q (q (w 0x1fe4041889b0a06 0x23e400081ab0376 0x23c4442886d1192 0x7c307805d00a2) (w 0x13441b804d001e 0x46430781ac8003 0x26044d4824c800b 0x175c20d82270df2)) (q (w 0x7040908005074e 0x1fe406f82d3106e 0x3c078881901da 0x226c48081e50a2a) (w 0x20dc05580048093 0x24444d80490356 0x37c30788f90a2a 0x12648080f11032))) (q (q (w 0x7c024854b11cd 0x126026888510da 0x183c028c1c10105 0x8ec36e8a1680bb) (w 0x834180831f075a 0x285c0ef83208107 0x1bdc37c89171352 0x329a042c20d0602)) (q (w 0x1d435f823f03be 0x104c0de83df07c2 0x198c04180850836 0x83402286510c96) (w 0xc7c17c40758602 0x226c02e88368107 0x23e402488f100ea 0x7c48082d31192))))) (q (q (q (q (w 0x3cc46d886d001e 0x206407687f901ca 0x134442800101e2 0xc6c12e86808003) (w 0x2ee409d84f30892 0x6ec08780b900ee 0xea404782d300e2 0x171c0054049801e)) (q (w 0x20da02ec60f106e 0x14aa02ec05d0232 0x16c40ee89df0c32 0x13f45eb817f006a) (w 0xd628885f309e2 0x8440c6811f179d 0x18942cd827102c6 0x20dc0e085c7006a))) (q (q (w 0x17444d83810602 0x102427280490ff2 0x240423388c911f2 0x21b404788e7003e) (w 0x20641d3860f0002 0x134442800f075e 0x43c26f8a6e806b 0x2d9a03ac2d30376)) (q (w 0x1de1eb85d7149a 0x1762f9860f00ba 0x2064000808f11ce 0x7c48082d30202) (w 0x134007888510da 0x1be424884d6810b 0xc8c36c89a9137e 0x2214042889b0602)))) (q (q (q (w 0x2404436800f05a6 0xd601a804d003e 0x14641b80511135 0x12f402487f90196) (w 0x183c48088c911f2 0x3c1d7881911e2 0x206402887f88093 0x12f4080807502f6)) (q (w 0x3c16988c911f2 0x124478860f1202 0x2214436801f006a 0x107201ac04d0002) (w 0x126051828d013e 0x145441b81c10009 0x206407687f901be 0x23e4048400581e2))) (q (q (w 0x44017818880a3 0x15c0aa815b0162 0x13e441b85890382 0x144427284bd01ba) (w 0x232447c805111ce 0x2404436800108ce 0x3b43fc80df003e 0x221401a80f11032)) (q (w 0xe0444d85f30c1e 0xbe0078409009a 0x206447380770009 0x1742f9860f01e2) (w 0x20da002c0f11032 0xbc2eb860f0b8e 0xd400280f11032 0x16026801f110a)))))) (q (q (q (q (q (w 0x308c2cf893d106d 0xb4c46488f901ba 0xbe3078901001e 0x4240e084e502a9) (w 0xc041068a0f106e 0x115c017889b0702 0x7c204800511e2 0x4233800f10da)) (q (w 0x206407687f901be 0x134442803501e2 0x161868c688003 0x1c1200fc0151655) (w 0x54609402f886a 0x14621b8398802b 0x31f201dc3bf0075 0x15e46144057886e))) (q (q (w 0x12e21b804a80bb 0x16f203bc57b0add 0x116410c408583ca 0x23e2f280b68113) (w 0x20a048c43503a9 0xa1c157408391ee 0x28e07b827c813f 0x23a044c4370111)) (q (w 0x175c005408f880a 0x24659480908017 0x2ae026854913c5 0x1ba2058c4f114c9) (w 0x13e02780b38c6e 0x2de40b811302e5 0x2e600388950181 0x2fe00781bb06a6)))) (q (q (q (w 0xf5442a82fd0061 0x29b448e40318c6e 0xb4c0dd8cc10172 0x6d432f84188197) (w 0xf7416980cb0fb6 0x3c31184f1162a 0x1c72065c6370c1e 0x44c41180dd80d2)) (q (w 0x3de1d381bb14de 0x3dc38e80690fb9 0xc4065c0cb001e 0xb4c31b85ef06ee) (w 0x97c5f24031801e 0x266a07bc3d50246 0x135c3998b150e02 0x3dc40681b509ea))) (q (q (w 0xc4276855509ce 0xb4c2dc86370bde 0xc62a4804f001e 0x2182027c0b1140d) (w 0x2782018c0310aaa 0x6ec58040b180e2 0x23943fb844700e2 0x4064cb84f10a9e)) (q (w 0x153c44c80b70fed 0x18dc307800f0202 0x8840a68148816f 0x20d43ea80690e3a) (w 0x1364397871703de 0x13b407b88e5088e 0x119c05b83770a9e 0x12f407a40b78c6e))))) (q (q (q (q (w 0x13c405f87ef18be 0x18dc307800f132e 0x17bc06540bf816e 0x2fc00782d30c6e) (w 0x3745f240bf816e 0x13d451b8589105a 0x3d4554880f0366 0x3c1698637097a)) (q (w 0x16e405f837701ee 0x2de0188549016e 0x2fe007811318ed 0xddc01b81f31001) (w 0x2cc43580bf0fc2 0x111c55487330d16 0x218a01bc637001e 0x2dc42c80370a92))) (q (q (w 0xc602680ab0062 0x1eac526859b17c9 0x18dc5708c9d13c6 0xde18685f106be) (w 0x24d2055c031009a 0xec406640b39476 0x340128330816f 0x1d0c583823b047e)) (q (w 0x1ca44a586b90d66 0x2fe10684d70e66 0x183c2f68bd108f1 0x2ff405c40cb8c6e) (w 0x6ec41180cb1132 0x2e631b860f001e 0x306458a82b7009d 0x183c2f6800f0376)))) (q (q (q (w 0x29ca027c1130c6e 0x31dc3408b15122e 0x22f2066c113001e 0x167c4ef40dd80fa) (w 0x17b439489cb163e 0x265c3ed40f78c6e 0x135a080c4f109ea 0x183c31b810101ee)) (q (w 0x46e03e87dc81ef 0x18dc2f680f70fde 0x1d6c58380da823f 0x1acc48989cb044a) (w 0x1ccc394872f0d72 0x1f9206dc50d041a 0x3dc4a740b98172 0x2e605c804f0fe2))) (q (q (w 0x143c130844d028d 0x244c1ee88630772 0x1f44a58759122e 0x14c43418681162a) (w 0x33463b8a61103e 0x219c307800f0376 0x219442c87e10226 0x18dc2f680070172)) (q (w 0x2e602680310156 0x29c4066c3fd1321 0x2c7c415859f17fe 0x3de30787291396) (w 0x13c427a89971019 0x15cc07b84d68247 0x20aa07bc8d311a2 0x223c09180f700fa))))))))) (q (q (q (q (q (q (q (q (w 0xddc27684e3024e 0x183c2f680b90256 0x13401880ab0c6e 0x327c2ad88908173) (w 0x115c0878bfd1132 0x3de31b860f001e 0x156c12a83c101b9 0x1f945fe8c9f1122)) (q (w 0x3c204889301ee 0x3de31b860f0bda 0x2a444c8404f809e 0x15cc4178bff0e3a) (w 0xbc2091c4670c1e 0x6d420d86ff0e92 0x12f41d383d51022 0x156c477825505a6))) (q (q (w 0x17b43f883770246 0x332091c00f0c6e 0x336307882d080a 0x15ca093c72b1551) (w 0xadc4ef40cd819a 0x3342ad82550e3a 0x18dc2f68b15023e 0x48c106812708ce)) (q (w 0x41a027c0f7009e 0x314c1b980f9043a 0x207a066caa90a1a 0x33443180f780fa) (w 0x13c433886510b2 0x1c2f686370172 0xc602680310156 0x17c41af81ed0c11)))) (q (q (q (w 0x12e40358c44809b 0x15b446a807a809f 0x2e600780310157 0x1ea055c0ab001d) (w 0x238403d40f99786 0x1cbc3ad80f8820f 0xc400784471552 0x158c08340b98172)) (q (w 0xc6018800f0172 0x1b5c4e586b50109 0x202a05cc3250da6 0x189400585990b6a) (w 0x69c0d4817902ca 0x2e307893d0806 0x3c07cc8f901a5 0x1ca201ac0350062))) (q (q (w 0x11d202cc73300b2 0x2b52027c471009e 0x18e4307810789d6 0x47c55a88e6823f) (w 0xd426f8837012e 0x183c31c80a111e2 0x167c339411f8062 0x2f4404b80d5106e)) (q (w 0x23c401a82571136 0xc430786390142 0x284478820d023e 0x95c44d86390c1e) (w 0x25e01880351202 0x21b206ac107106d 0xc447c809701a6 0x18c4604097801e))))) (q (q (q (q (w 0x149431240638182 0x14c27f847f06f2 0x1234256800b0032 0x16dc5f8822d090a) (w 0x16c03188e70a96 0x44449e82b316de 0x1fe427481bb021a 0x23e448484031302)) (q (w 0xb4c2dc860f1192 0x42404b800f10da 0x226c2fa8035061a 0x6601888370062) (w 0x13c427a82351031 0x8ec012801480a7 0x101457e4025847e 0x166c405803b016a))) (q (q (w 0x84405184ab02ca 0x7040c9818d0c4a 0x13d440c80ff07aa 0x259a02dc60f09e2) (w 0x2f5c05784c50302 0x35a031c08d0382 0x16c43eb863507ba 0x183c11a8bd700c6)) (q (w 0xf7c05b40a38be6 0x6d405ac4190836 0x1c0447880a31032 0x23e4399894b01b6) (w 0x145400782d31192 0x28c02984d68147 0x25c01a80310a2a 0x6f4359802480a7)))) (q (q (q (w 0xb4c26b80bf0e66 0x152c4788025841a 0x1fe402988e700b6 0x44c08a8117106e) (w 0x232447c81090032 0xc443688db006a 0xeda00cc097001e 0x1bb41f2825102e6)) (q (w 0x341c584830de6 0x29bc37f874d1982 0x6ec09a86890d16 0x232447c89090ff2) (w 0x3c16980350632 0x20dc018889b012e 0x14e018886d0032 0xcb449d8a91073d))) (q (q (w 0x28e1ae8ae10f56 0xccc2cc808f0075 0x3fc0ff8625189e 0x206400883d50382) (w 0x183c27884f500b6 0x171c5fa88f080b7 0xec413d88190076 0x1d34006897904e6)) (q (w 0x1a2c1ef83e10d6a 0x31dc09e8a6f0d0e 0xb4c46488f90376 0xf7416587d6816f) (w 0x16c422f86350966 0x36c38088f10be6 0x13c45eb84d70e66 0xc446488f9046a)))))) (q (q (q (q (q (w 0x3c169860f006a 0x2d205fc0970a2a 0x135c399894b0e02 0x2fc40c81b509ea) (w 0xb4c01888c911f2 0x9205ac00f012e 0x1ae44898b071976 0x83426b87330e52)) (q (w 0x239c02d854b11e2 0x20dc05b87f9016a 0x183c01a88c911f2 0x3c018886d11b6) (w 0x3e40298019012e 0x289a00cc031001e 0x206438e81f315a6 0xd743fa8c63102a))) (q (q (w 0x137c08740258bea 0x3c01880250ff2 0x42400c8097006a 0x58405e896680a7) (w 0x1e404088cb1246 0x1f5c1ea80ff02a6 0x6ac0da81bd1032 0x1d1c1ca841a80f3)) (q (w 0x1c6438b87010f1a 0x137c162804f0e36 0x23e425e84e500f2 0xb4c233860f1192) (w 0x45c08a8109001e 0x13e08987f9106e 0xd401880531136 0x273a029c019012e)))) (q (q (q (w 0x1ad43c480890b22 0x1a1c223844504f6 0x43c549809d1772 0x6ec03a8071026a) (w 0x239a03ac4bd05a6 0x206442281f3000a 0x1d43fc87f5004a 0xd400788c911f2)) (q (w 0x226c0298019012e 0x96018886d0062 0x8d203ac0b7106d 0x7cc08e881909e2) (w 0xf8436240898a2a 0x1354048827f07be 0x252c3c4841b0832 0x1d343a187470e02))) (q (q (w 0x23c205ac509146e 0x172c2e3878315ae 0x189462785890076 0x183c1ea80ff0382) (w 0x12f427880fd016f 0x7fc06688e6817b 0x17842f9833311e2 0x66c06184ad0c6a)) (q (w 0x2645eb8189015e 0xf5407f80b70102 0x1e440c87d70022 0x2d40d581b5037a) (w 0x1d43fc8837017a 0x232447c84bd09ca 0x64233860f006a 0x14c04b800f05a6))))) (q (q (q (q (w 0x34c012803110da 0x66007803111f2 0x1062012c30d0145 0x1bfc04f823f0672) (w 0x1a2448b89130d6a 0x44c09c86810d0e 0x2c7452984828063 0x1840184035907a)) (q (w 0x3ac01a8393067a 0xc616980e10376 0x44c04a85d9141d 0x28dc35981da80a7) (w 0x2ac2030c6a30e9a 0x36c269844b0096 0x1772025c20d0a1a 0x1d60548a4104c6))) (q (q (w 0x1ac204ac1710831 0x1dc441440978cb6 0x16bc00b801d0036 0x18dc2f689df0b5a) (w 0x2ddc31b885517a2 0x5c065840e802f 0x101c0e180c68037 0xbac58a84b50f8a)) (q (w 0x2ec0dd82d3146e 0xa544f187e51132 0x162413282670512 0x24ec17e829109e2) (w 0x183c1ea8855132e 0x7631b85ed0812 0x7600e89e3043d 0x8c16987e9032d)))) (q (q (q (w 0x2de43fb802b0052 0xcdc003800f0226 0x31458f87cc8047 0x6fc632805f00a2) (w 0x6ec0708a6b0272 0x2c7c3f7402981d6 0x2fc425680290fe2 0x1d9c34489f90b3e)) (q (w 0x1b8437189df0746 0x155458a83dd0686 0x18dc2f6860f08ce 0x47401f4029801e) (w 0x277c2d88b850eaa 0x18dc2f6800f0376 0x12f407a8a18807f 0xfc3f787ed0fee))) (q (q (w 0xbfc01180290ae6 0xa3c14482950666 0x24ec17e829109e2 0x5bc1ea8855132e) (w 0x18dc18c860f01be 0x8e007801b003a 0x24ec2c48b1d146d 0x167c58f40298c6e)) (q (w 0x1bdc31687f11396 0x1c7462b840500d2 0x195c32c8029074e 0x1f7407781b505a6) (w 0x4043f787db0fee 0x33c08981170fe6 0x18dc2f6800f0c1e 0x205a014c337000e))))))) (q (q (q (q (q (q (w 0x3a4409880f0062 0x25201fc337000e 0x82c1ee834712be 0xb4c01a86590c26) (w 0x1fdc07780e3036a 0x3c3f987ef0fb6 0x272003c337000e 0x205c0388447097a)) (q (w 0x6ec074803f101e 0x740118029000e 0xda003c00f0036 0x20d200dc637009a) (w 0x7631b85ed00fa 0x167c20c83c50df9 0xb4c30989df07ba 0x740dd86370bda))) (q (q (w 0x24ec2c4800f0ab6 0x17b408d863707aa 0x1f4207401d8c6e 0x1c00e86370bda) (w 0x2a42003c0010032 0x1d3c45e401d8782 0x3c204860f1322 0x7431b80250bda)) (q (w 0xa3c19a402386ee 0xa638e82711276 0x15cc01480691179 0x1024012801d0046) (w 0x37c31b85ed001e 0x8e1bb84ed09c6 0x1eac31b85ed01b9 0x8c012c24b0782)))) (q (q (q (w 0x6406f800706ee 0x18dc000800f0812 0x1b8c16b8864800f 0xbfc1a185550dbe) (w 0xa3c08e833310c2 0x218c00b886b0522 0x24ec42c886710ba 0xf74307899709e2)) (q (w 0x18dc2f683d5162a 0x384089880101ee 0x216407581bb01d2 0x6406f801b0fc2) (w 0x18dc2f68001001e 0x1a42b94017800e 0x74014881f0e9e 0xddc27684e3004a))) (q (q (w 0x17b431b8007002e 0x3c204801901be 0x101441b40078002 0x321c00e8b150052) (w 0x2f4412b8203070a 0xaec1ea8b590c72 0x37c000800f0812 0xa3c00940178032)) (q (w 0xb0c0c88625032a 0xc341ea860f0232 0xf545ac8b0d106e 0x6406f84090576) (w 0x15c40008007001e 0x902009c007002e 0x6e038844700e6 0x6c01880131135))))) (q (q (q (q (w 0x239c00b890105a6 0x21b43fc88c911f2 0xaec1ea8b5903ba 0x37c000800f0812) (w 0x2a009c0070032 0xec12386350572 0x29342fa83d50c1e 0x2f5c047400b906e)) (q (w 0x18d424185b5092a 0x10413884050726 0xcbc465830f106e 0x2c1c2896312fa) (w 0x2d6400981fd03fe 0x37c3fc82bb07aa 0x3c204860f0032 0x1c46488f90002))) (q (q (w 0x4e1fc80008017 0x16b441b82810075 0x18e45e88bcb17ae 0xb2a00bc00107aa) (w 0x6e0de84c312ae 0x236c27280790111 0x26c0c4819b00c6 0x18d41ee801b0fae)) (q (w 0x17cc2e385b10076 0x13c40e083d50c1e 0x239c11a857117ae 0x3c00c80df0002) (w 0x1c00580171202 0x2f0200bc007106e 0x20dc28f847903ba 0x39c22583310eae)))) (q (q (q (w 0x162405088f10a1a 0x23e430780df1276 0x6407180ef1192 0x2f4431c881909ea) (w 0x16bc31c8280803b 0x7600e871d106e 0x1adc3a4800d0e41 0xcfc00d80148047)) (q (w 0x96169823b0482 0x17141ef83e100b9 0x1acc48b878f068e 0x2dac50740298d5e) (w 0x1c34014840d0476 0x311408b820b0e42 0xa616989610976 0x6c00a8b23047d))) (q (q (w 0x8c01281e10072 0x45c32886570ef2 0x2a2a00dc11d05a6 0x1964105863507ba) (w 0xa42cf801b006a 0x474169852d0be6 0x311408b804a8037 0x3bc06d84d30896)) (q (w 0x8e16984f501c6 0x23c400d85c70e39 0x7448088370046 0x3bc07181b509ea) (w 0x4c44d80171032 0x183c00c80df11ce 0x232447c8001001e 0x2c095800710da)))))) (q (q (q (q (q (w 0x183c31c80d48027 0x145238168802f 0x54a002c35d061a 0x10ec17d819b0102) (w 0x14ac14b81890c6a 0x18640fe80490b62 0x2dc01d8bd709fa 0x12f4027807d0b8e)) (q (w 0x7042a588db09ca 0x5c48082d30c1e 0x37c00580051136 0x1024003886d0032) (w 0x17cc00083d5001e 0x23da00dc0130a22 0x765bc802b012e 0x32404d82ad05e9))) (q (q (w 0x130c3eb808d0186 0x167c5f88961096a 0xf744b940239202 0x178417f8635068a) (w 0x32ec12184d2804b 0x245c4898749160e 0x1ac435786b71296 0x9419981dd0476)) (q (w 0x102406f801d0046 0x4ac46488f90632 0xb4c41b81c102de 0x240443688f1041a) (w 0x26c057808a803b 0x7fc3364023805a 0x2b40d3801108a2 0x234011803b080a)))) (q (q (q (w 0x183c00e81bd0fae 0x226c41b81c107aa 0x6406f8001000a 0xc2400f4011801e) (w 0x284c507806500d6 0x3c00c8457009e 0x4200ec20d0632 0x23c400e88db00b6)) (q (w 0x20dc095816f0036 0x37c00580051136 0x4c00b89010032 0x46003800110da) (w 0x1c0431a83dd0129 0x14244b0874d0b3e 0x17cc2a588db097a 0x6d4169860f0032))) (q (q (w 0x18200dc4f5001e 0x311432b800d0976 0x6d407180ef05a6 0x1764558401d89ea) (w 0x7408b804508b6 0x206400d88f1041a 0x2404002889b0022 0x2c0098515002e)) (q (w 0x1c47c88c910da 0x37c00780010632 0x115c02940018032 0x2ac0004005841a) (w 0x115c2238b70800f 0x23d447588e1097a 0x15a403d85790afa 0x400385570ac6))))) (q (q (q (q (w 0xc0004007801e 0x6004800711f2 0xe1d583b10d85 0x42a003c04700a1) (w 0x175412040098222 0x1a2435a86ff0017 0x1c416981390d0e 0x1e00384e0801f)) (q (w 0x2e38086b30015 0x2c38d84df1455 0x1c40dd82d3001e 0x3e08b8b428017) (w 0x69c0d280d902d5 0x4e27b85088023 0xb840e98363085d 0x10541678038802f))) (q (q (w 0x12ec00940198836 0xc1f081ae8027 0x122a001c6cf0032 0x275c4754019822a) (w 0xa8c602401b8af6 0x6c4eb8af10d8e 0xe00980028037 0x13e2005c00b021d)) (q (w 0x1e0c11d84710a36 0x1da44e586b30e32 0x115c10688b50ed6 0x29f4611401385a6) (w 0x1c4c3c289ff08e2 0x308200ec4bd0d62 0x794628401f86ca 0x961b283ee8047)))) (q (q (q (w 0xa60f184491365 0x14a015c4471721 0xbda016c21308b6 0x27b2018c26704d6) (w 0xd61b581cf0c8e 0x2aa201bc0010ef9 0x2a2201dc0b114ae 0x297c120403f837a)) (q (w 0x8342868a8e808f 0x12e5938a3a8093 0x283a026c2e10c09 0x2c6a027c20d08ae) (w 0x44434053920e 0x176553862c80b7 0x1182030c1090139 0x3ac5dc4063897a))) (q (q (w 0x233c1ba406983ce 0x134455406b839e 0xe6c624404d8d3a 0xae3ac8c850056) (w 0x6a039c44514b1 0x126c017401b8a5a 0x21da017c4d909ae 0xda03cc30d148e)) (q (w 0x7d201bc0fb0206 0x1f6000807b8a92 0x240c437806311b9 0xbdc155801080c7) (w 0xfb400b40118062 0x962f88024802f 0x1a2014c0f30051 0x6d4001403180ce)))))))) (q (q (q (q (q (w 0x1a602b8c648007 0x19e03380eb026d 0x14e0dd80531329 0x24f2040c1bb014d) (w 0x1542f2822d0a82 0x69c4a3894915d6 0x1f6202ac1210806 0x7040e3881b03a2)) (q (w 0xdac51d80550356 0xdac0fa405583ea 0x182202ac0550582 0x20e2044c05b06ee) (w 0x16cc5064025804a 0x22e317863104e6 0x23602d83710c11 0x8c39985d914c5))) (q (q (w 0x8e07681e51986 0x26ca047c6b318e9 0x4240124095853a 0x25e5d5862e804b) (w 0x26608481130341 0x31dc004800d03ed 0xdf461c40098376 0x1d404dc8b11282)) (q (w 0x17e446688fd074e 0xaf402f8ca880eb 0x18fc1be806b02a2 0xb4c5be8a4080d7) (w 0x26a437c806b1162 0x704084807513d2 0x26c05485dc80d7 0x1ac44d48321074e)))) (q (q (q (w 0x206c32b81c100d6 0x23f406f80f101e6 0x1ae18085f9119a 0x1ac41e8a19013d) (w 0x245c489800f164a 0x1d435886af1296 0x3cc072881b0382 0x32f458187fb01e2)) (q (w 0x7d446688fd145a 0x23a40f288390602 0x3e43788f300f6 0x1d650c831d1551) (w 0x112c32c80570401 0xc0459289b3089a 0x26fc02180750ffe 0x1b4c36c89a91226))) (q (q (w 0x1ec47481e5001e 0x21bc46688fd11e6 0x1ac1a2400f910e 0x1fec180820d036e) (w 0xd1408988390172 0x8340fa81b7160e 0x15e180804510de 0x2c1c11e8027005d)) (q (w 0x1b6448b86b5137e 0x26cc19286d30dae 0x9e1808045041a 0x6f426183550475) (w 0x24c3ec8af91162 0x21bc08488390866 0xbe0fa84e30b72 0x8f411d82d50029))))) (q (q (w 0xd1441e802e80d7 0x206c03586af122e 0x3c407980e5164a 0x9c06f826901da) (w 0x233447e88dd00ae 0x3c022886f041a 0x1c82017c8870602 0x1ac44a5805780e6)) (q (w 0x25041be898280d7 0x1ce15e82d31162 0x20e4328806b0476 0x13c01487fb022a) (w 0x233447e802f000a 0x21bc10681f50bf2 0x221c180800f008a 0x53))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,253),(1,871606505891918462370066128925),(2,463910897484898329),(3,103366921037113100192522244),(4,7140101461063453213313588858658838),(5,34154847944035747380928537),(6,193521630421024),(7,9297969753449101574199),(8,39881261909311788493665738176924450960),(9,279805582444953649824506765353),(10,21761550277852453192908804),(11,9445602261084432179345),(12,1787965339640979460),(13,108202993390108114133000258),(14,566270737003108190863320973865958641106985),(15,136903694753975),(17,454903698095939609),(18,9298280515571983728663),(19,255045873894857576092077948948),(20,9297969753449101189156),(21,126034649229423895936311362),(22,56628540022791),(24,3726458498213579268101),(25,4624924240484863793642370216673428),(26,9187564022332707283097),(27,99516339626118),(28,14905446628856175190060),(29,3726571095901448904724),(30,16912818282),(31,1441187618913329169),(33,228701170335751),(34,56628540227591),(35,14508622630536774728990728),(36,32644797613767974040444964),(37,96723548317056266056048672),(38,77378373727311666556936337),(39,3800358072196891222038),(40,3763460089243790000132),(41,34155548933821346420563990),(42,9297983264251071111221),(43,1783612376529576002),(44,12581143367518601535526),(45,1474612),(46,42540367076657262849410783290076692624),(48,45639901498304203214495752),(49,111230473644532906693869633),(51,1261030437330010117),(52,846783027168897999898669162502),(53,1783588737029578818),(57,623997041298856401376190537769),(58,102762605831890805243420678),(59,34156250045210185196585004),(60,828762948898046100),(62,1892581),(63,9298064320797154025604),(64,79791760718464258031009796),(65,402911936794586907784554544737503779397650),(66,108209781791927237838544937),(68,9445854497300932665396),(69,1153056760040767533),(70,9445854497300932993076),(71,15975335260535115816968),(72,1837670965690540080),(74,454900949316829204),(75,1153060059851178167),(76,1135013212459311127),(82,65289410679069454651039877),(89,136903694680176),(104,1603338098971279396),(130,255046177085610725577148669990),(146,1135007722082852996),(153,3394345038496005259272),(219,11474338740137988890665),(236,10920720216006590529543),(249,508962288129548317),(250,2064632),(252,1134994527540666500),(274,1860040526133649446),(281,1477220814515675143),(290,1612345298024652847),(351,106115691421877),(364,42540285907390561996526975170991505576),(370,136904567365784),(372,106115355779217),(456,3911038544336803479558),(457,1842008533156143110),(461,229255087431757),(477,9445602261633114284177),(479,103915996954781),(518,98538375230490662968623145),(577,224307486228546),(590,98966516727829),(647,1603468391099416653),(722,201218144985134),(723,201218077802542),(733,32039338422153590855483396),(750,14905446628856040955950),(767,137455665160382),(782,33249260523574189116170278),(792,17181819070),(793,138553767559237),(807,1769950938648330244),(808,1787965337157812228),(811,1823994134176776196),(812,1842008532686258180),(813,27985150020),(820,3350793),(824,12819202207),(836,3514649),(837,3547417),(857,3547433),(858,3481897),(865,1819512527466643500),(871,222658218786882),(883,77380144655277889709932703),(896,3547457),(902,3252551),(907,3481929),(911,1085473625417883808),(912,217710416461890),(922,463926291855605782),(940,3416421),(941,3481957),(950,14610321265866765189166),(975,633901169285962898889598427296),(1000,623990696688986379089479933980),(1053,77378373754333815486283921),(1054,224307486367810),(1055,13134545706773056495657),(1063,454914145268604936),(1113,9445602263833815285905),(1161,3383639),(1163,3383607),(1166,1261038134381191188),(1179,17249017920),(1184,17247961152),(1188,828762948696793238),(1189,3416405),(1196,279804976653788186213557207060),(1212,3911052053485881507884),(1217,9445602261634255151257),(1219,1153058408301519029),(1230,6789217068525815013509),(1236,3416373),(1241,306273915075067924),(1247,3514709),(1252,9445602261634590695569),(1253,3383655),(1258,53198639728292136364343429),(1268,1387141674270367780),(1274,1153027619828261021),(1279,10920927384338698674214),(1286,16845750444),(1289,34154847944035746575597576),(1303,1121496924677243028),(1309,17249017968),(1314,1121499673590669445),(1325,186933889433620),(1330,414348759582031892),(1331,138542089404440),(1368,463924642386853910),(1369,4624934140076169162931527503552660),(1390,8449437547608159715461),(1400,1612345298226061350),(1404,1135039057156775977),(1409,11363649242107862130708),(1411,170427993604115),(1421,10330505466592283009046),(1427,11806425149670160670752),(1440,12101519019901194674201),(1448,65288783476248604302254213),(1476,106115557138460),(1500,14508622630536774728974344),(1523,14508622639543973983731720),(1536,136905372672152),(1550,1914091971422060592),(1561,68915560935102388437680260),(1578,122105418783589787157012521),(1584,1603340847884836900),(1586,188021186420761),(1595,1261043631469543444),(1599,270245118056046612),(1602,1603336999258365988),(1605,11437445230550093045801),(1614,609136019573626447386241253544),(1615,463926293130977321),(1625,2150190453584401461496005454520324),(1632,1441187619047604249),(1639,1603336999258103813)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x31fa017c5f900e5 0x10ac06f881b074e 0xdf41fb81510776 0x15a039c1c70c7e) (w 0x1cc458803900b2 0x8fc02f806f0fb2 0x6432b806b005e 0x1fec08481151072)) (q (w 0x23f4002804f08ae 0x21bc10681f5119a 0x237200cc301008a 0x78c0ef80190ac2) (w 0x21bc0f288e903ea 0x3e443800f0052 0x79400cc55b11d1 0x21bc007890303ea))) (q (q (w 0x6dc00c4029910e 0x21bc007890303ea 0xdf43734019910e 0xeb401c402f8c8e) (w 0x23f41d3802f1162 0xdf462a88b0805f 0x8f411d805f02a2 0xbc4f486d70d6a)) (q (w 0x3cc40d86570382 0x233447e80df01e2 0xe440428026805f 0x1b4c36b89cb0d6a) (w 0x1fec01789b3064a 0xd1408481131072 0x233447e80191916 0x834007890303ea)))) (q (q (q (w 0x221c180804510de 0x6dc01340198052 0x45458380e5009e 0x21bc10680290032) (w 0x7d200cc8870602 0x64013c8f30a9e 0x22007c00f1206 0x1cf4489868b0e82)) (q (w 0x38400340098226 0x19c63b81391636 0x25e200cc1bb0226 0xe2c1ee83e10116) (w 0x1d345938cc1001a 0x64344868b0dfe 0x3616981bb0012 0x1794338899d1865))) (q (q (w 0x2aca014c62b0c62 0xefc3c2865b09e2 0x18cc2cf85b300c6 0x206c07f81c10052) (w 0x152446e88e903e6 0x343fd83770aaa 0x17bc00788cd11fa 0x240c41c81f511e6)) (q (w 0x1f42006c02710de 0x22ca014c4f109ea 0x1f640e9883b057e 0x12f4014884f00de) (w 0x155427388e911ba 0x22c41b8808d0a92 0x3c18c886f001a 0x240c0fa88f30bde))))) (q (q (q (q (w 0x24dc0fa400d804e 0x169c60e4029801a 0xefc02582990dfa 0x1a2017c2d3074e) (w 0x1043fd80090076 0x23f406f803701fe 0x11a01bc903119a 0x1fec3ec811300da)) (q (w 0x2acc0ee81c10386 0x103201cc86f066a 0x1a1c35a87171682 0x1fec0048c650032) (w 0xbc01b803906ee 0x1c84367870d0efe 0x13cc40d85010a06 0x233447e84f109ea))) (q (q (w 0x20e4474800f03ea 0x21bc013890305a6 0x762017c00d0052 0x1a1c02880070d6a) (w 0x2994632801901c2 0x6ec018800900a6 0x56a003c2d30226 0x3fc0e0805f0c0e)) (q (w 0x12f40f9881b109e 0x1fec1bb855511ba 0xa441c802f000e 0x21bc46688fd11d2) (w 0x240c47981f5001e 0x23cc2a4800d004e 0x15840fa400783ea 0x1c437800511ba)))) (q (q (q (w 0x120c5838658800b 0x1d641cd8917199e 0x143410686830d02 0xb3c0f080488013) (w 0x1b0c3b685a507c6 0x194412287810de2 0x14dc32c864f0cae 0x272c1128b07068e)) (q (w 0x36286820d122e 0xe4c26b85031239 0x1ca43ab850f0906 0x44c0048067001a) (w 0x14474850d005a 0x21bc00388cd11fa 0x37c07f8a5a800b 0xc44043807e8013))) (q (q (w 0x2ac200cc03302ae 0x206a013c45b022e 0x70437b87410006 0x23f401080a5001a) (w 0x9c0598839119a 0x138c2b088e90a1a 0x3c00287fb06ee 0x1c437820d03ea)) (q (w 0x1c043a18002801b 0x2440d87331296 0xe46688fd01fe 0x64084800d03f1) (w 0x138c05985610006 0x3c00287fb06ee 0x562004c1f51072 0x1f640e38b5103f2)))))) (q (q (q (q (q (w 0x28ec509805f00de 0x17b41bb83190112 0x13c17f8adc801b 0x66084814103f2) (w 0x71c00c800302a1 0x17c03788e90fb2 0xddc25e8a130026 0x2446e8457001a)) (q (w 0x83400287fb1072 0x7d4437800f000e 0x2bc401587628007 0x240c2ad88e90a1a) (w 0x233400488dd0006 0x7d44378007041a 0x185414280108007 0x260c4fa871f0856))) (q (q (w 0x7241fb85ff1392 0x20e400188b11282 0x3c00287fb06ee 0x20e2001c1f50bf2) (w 0x1e7c17b40058392 0x10bc215828500ba 0x283404b400787e2 0x10ac1428007002e)) (q (w 0xd942f88005085e 0xc44e83f103ea 0x6c40128a64800b 0x206c24e831309ea) (w 0x1c02682e91076 0x7d41b285f1085e 0x1fec001889d07e2 0x72c41c4007800a)))) (q (q (q (w 0x13d407481328013 0x139c2aa82d91712 0x16c0468099061a 0x22740fa83650be2) (w 0x23a2006c7fb0006 0x2ee40f2801f05ca 0x2be4036800d01da 0x1c0d580090fb2)) (q (w 0x24dc1f880050ff6 0x22740fa88b110de 0x153c47940058006 0x237440d84f5193e) (w 0x23a44378567006a 0xc44e80050ab6 0x2372003c8b103ea 0x156c47480230ace))) (q (q (w 0x21bc00280070ff6 0x3004046400983ea 0x1432380070012 0xc44e85f11162) (w 0x77439a400583ea 0x3fc03c8a2f0212 0x139c64f84f51036 0x23a42b388f311ba)) (q (w 0x21bc2ad89870a9e 0xc44e805b06be 0x16e40fa8a3b03ea 0x262b381f4800f) (w 0x1d5c27989cb0035 0x23cc474883f193e 0x2446e854f0ab6 0x7d446685b9000e))))) (q (q (q (q (w 0x23c38d400790de 0x3212004c23300ca 0x252c3ad801d0a16 0x1d422381e50e5e) (w 0x119c22385730012 0x22742f888cd11fa 0x240c16981f50006 0x21bc4748005000e)) (q (w 0x20c01f80148013 0x1acc0218241001b 0x3943af87590e02 0x25406880ed01e6) (w 0x394006400f83ca 0x1964048400d81da 0x177404089588023 0x135c41e86cf0cd2))) (q (q (w 0xc1419286d9137e 0x904104800d0022 0x1be4358878513fe 0x3c226844b03ca) (w 0x1dc30e400d85a6 0x26a458183031966 0x7943ac8c610b1a 0x1134225800d0b76)) (q (w 0x412006c2d3001e 0x1434006820f08b6 0x2446e855511e6 0x7d446688fd11d2) (w 0x14003890305a6 0x15441c400990de 0x2c3fd8003113a 0x158447988dd08ae)))) (q (q (q (w 0x21bc0fa80090a92 0x2600280071206 0xf6c3ec81c313a9 0x2f9c522805f00da) (w 0x9ac15382b1040a 0xd3c084812504ca 0x100c4a481bb193a 0x17c4437883914ce)) (q (w 0x16c186835f0812 0x240c169852d113a 0x24002886f000e 0x182005c00303ea) (w 0x299c4a481bb00e2 0x237431984bd1072 0x2c479807d0aaa 0x2402d835f061a))) (w 0xc44e886f03ea 0xf40038903000a 0x111fa 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h42 h43 h47 h48 h58 h59 h62 h64 h81 h112 h116 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u44 := (R u48 (R u43 (R u42 Z2224 42) 43) 48)
  have u111 := (R u47 Z2382 47)
  have u45 := (R u48 (R u47 (R u43 Z2383 43) 47) 48)
  have u39 := (R u48 (R u47 (R u43 Z2387 43) 47) 48)
  have u63 := (R u48 (R u47 (R u43 Z2388 43) 47) 48)
  have u15 := (R u48 (R u47 (R u43 Z2389 43) 47) 48)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3943,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z930 u81 81),(R u127 Z1597 127),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z178,Z4045,Z178,Z178⟩,Z1102,(R u37 Z1876 37),Z3432⟩,⟨⟨Z499,Z4162,Z499,Z499⟩,(R u57 Z1239 57),(R u48 (R u47 Z2437 47) 48),Z3619⟩,⟨Z706,Z1442,(R u101 (R u85 Z2736 85) 101),Z3825⟩⟩,⟨⟨⟨Z35,(R Z3964 u15 15),Z35,Z35⟩,Z970,Z1641,(R Z3206 u122 122)⟩,⟨⟨Z291,Z4066,Z291,Z291⟩,(R u21 Z1140 21),(R u37 Z1913 37),Z3493⟩,⟨Z544,(R (R Z1310 u28 28) u58 58),(R (R Z2565 u52 52) u58 58),Z3665⟩,⟨(R Z772 u111 111),(R u85 Z1490 85),Z2813,Z3862⟩⟩,⟨⟨⟨Z88,Z3987,Z88,Z88⟩,(R (R Z1015 u28 28) u52 52),(R u101 (R u65 Z1704 65) 101),(R u127 Z3299 127)⟩,⟨⟨Z400,Z4092,Z400,Z400⟩,Z1188,Z2030,Z3522⟩,⟨Z595,(R (R Z1363 u28 28) u59 59),(R u116 Z2627 116),Z3758⟩,⟨Z804,Z1533,Z2875,Z3900⟩⟩,⟨⟨⟨Z149,Z4022,Z149,Z149⟩,(R u21 Z1057 21),Z1798,Z3341⟩,⟨⟨(R u42 Z463 42),Z4142,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1216,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3577⟩,⟨Z645,Z1425,(R u116 Z2687 116),Z3784⟩,⟨Z896,Z1558,(R u121 Z2938 121),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3947,(R u1 Z9 1),(R u1 Z9 1)⟩,Z943,Z1606,(R Z3101 u122 122)⟩,⟨⟨Z183,Z4050,Z183,Z183⟩,(R u85 Z1106 85),(R u101 Z1891 101),Z3437⟩,⟨Z512,(R u57 Z1251 57),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3641⟩,⟨Z718,Z1447,Z2753,Z3829⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3968 u15 15),(R u1 Z43 1),(R u1 Z43 1)⟩,Z982,Z1654,(R u127 Z3246 127)⟩,⟨⟨(R (R (R Z326 u5 5) u15 15) u39 39),Z4073,(R (R (R Z326 u5 5) u15 15) u39 39),(R (R (R Z326 u5 5) u15 15) u39 39)⟩,(R u85 Z1157 85),(R u101 Z1940 101),Z3501⟩,⟨(R Z560 u107 107),(R (R Z1314 u28 28) u58 58),(R u116 Z2580 116),Z3707⟩,⟨(R Z776 u111 111),Z1501,(R u127 Z2837 127),Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4001,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u116 Z1028 116),(R u42 Z1727 42),(R Z3316 u112 112)⟩,⟨⟨Z404,Z4097,Z404,Z404⟩,Z1193,(R Z2058 u112 112),Z3545⟩,⟨Z604,(R Z1367 u59 59),(R u116 Z2675 116),Z3762⟩,⟨Z809,Z1539,(R (R Z2884 u52 52) u64 64),Z3904⟩⟩,⟨⟨⟨Z156,Z4029,Z156,Z156⟩,(R u85 Z1064 85),Z1819,Z3359⟩,⟨⟨(R u42 Z472 42),(R Z4146 u62 62),(R u42 Z472 42),(R u42 Z472 42)⟩,Z1222,(R (R (R Z2272 u106 106) u107 107) u112 112),Z3602⟩,⟨(R Z668 u69 69),Z1429,(R u116 Z2691 116),Z3791⟩,⟨Z901,Z1582,(R u121 Z2944 121),Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3954,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z954,Z1620,(R u121 Z3137 121)⟩,⟨⟨Z187,Z4057,Z187,Z187⟩,(R u85 Z1110 85),(R u101 Z1901 101),Z3449⟩,⟨(R u43 Z521 43),(R u121 Z1271 121),(R u121 Z2516 121),Z3652⟩,⟨Z722,(R u21 Z1458 21),(R Z2778 u62 62),Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3975 u15 15),(R u65 Z63 65),(R u65 Z63 65)⟩,Z989,Z1658,(R u127 (R Z3261 u111 111) 127)⟩,⟨⟨Z343,(R Z4077 u62 62),Z343,Z343⟩,(R u85 Z1167 85),(R u101 Z2000 101),Z3509⟩,⟨Z576,(R Z1338 u122 122),Z2610,Z3713⟩,⟨(R u48 Z790 48),Z1514,(R u127 Z2849 127),Z3871⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4009,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1044 21),Z1754,Z3321⟩,⟨⟨(R u1 Z414 1),Z4106,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1199,(R u42 Z2135 42),Z3560⟩,⟨Z612,Z1390,(R u116 Z2679 116),Z3769⟩,⟨Z817,Z1543,(R u116 Z2892 116),Z3912⟩⟩,⟨⟨⟨Z161,Z4034,Z161,Z161⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z1839 u44 44) u52 52),Z3408⟩,⟨⟨(R u42 Z478 42),Z4151,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1227,Z2329,Z3608⟩,⟨Z683,Z1433,(R u116 Z2695 116),Z3813⟩,⟨Z907,(R u127 Z1586 127),(R u121 Z3029 121),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,Z962,(R (R Z1631 u28 28) u64 64),Z3198⟩,⟨⟨Z284,Z4061,Z284,Z284⟩,Z1129,(R u37 Z1907 37),Z3471⟩,⟨(R Z533 u15 15),Z1288,Z2551,Z3658⟩,⟨Z761,(R u85 Z1475 85),Z2796,Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3979 u15 15) u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1010 u28 28),(R u37 (R u1 Z1678 1) 37),(R u127 Z3292 127)⟩,⟨⟨Z376,Z4088,Z376,Z376⟩,(R u85 Z1171 85),Z2023,Z3515⟩,⟨(R (R Z590 u28 28) u44 44),Z1352,(R (R Z2618 u52 52) u59 59),Z3721⟩,⟨(R u48 Z795 48),Z1527,Z2859,Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4018,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1049 21),(R u43 Z1774 43),Z3327⟩,⟨⟨(R u65 Z443 65),Z4110,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1205,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3569⟩,⟨Z616,Z1421,(R u116 Z2683 116),Z3776⟩,⟨(R u21 (R u1 Z847 1) 21),Z1547,(R u57 Z2927 57),(R Z3916 u62 62)⟩⟩,⟨⟨⟨Z172,Z4038,Z172,Z172⟩,(R u21 Z1080 21),(R (R Z1844 u44 44) u52 52),Z3417⟩,⟨⟨Z488,Z4156,Z488,Z488⟩,Z1232,(R u42 Z2347 42),Z3615⟩,⟨Z701,Z1437,(R u37 (R u21 Z2710 21) 37),Z3821⟩,⟨Z924,Z1591,Z3052,Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3944,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z932 u81 81),(R u127 Z1598 127),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z180,Z4046,Z180,Z180⟩,(R u85 Z1103 85),(R (R (R u37 (R Z1888 u5 5) 37) u39 39) u45 45),Z3433⟩,⟨⟨Z502,(R Z4163 u62 62),Z502,Z502⟩,(R u57 Z1242 57),(R u48 (R u47 Z2439 47) 48),Z3620⟩,⟨Z710,Z1444,(R u101 (R u85 Z2742 85) 101),Z3826⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3965 u15 15),(R u1 Z37 1),(R u1 Z37 1)⟩,Z971,Z1647,(R Z3207 u122 122)⟩,⟨⟨Z293,Z4067,Z293,Z293⟩,(R u21 Z1142 21),(R u101 Z1934 101),Z3495⟩,⟨Z546,(R (R Z1311 u28 28) u58 58),(R (R Z2567 u52 52) u58 58),Z3666⟩,⟨(R Z773 u111 111),(R u85 Z1493 85),(R (R Z2827 u39 39) u63 63),Z3863⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3989,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u116 Z1019 116),Z1712,Z3301⟩,⟨⟨Z401,Z4094,Z401,Z401⟩,Z1189,(R u48 Z2031 48),Z3524⟩,⟨Z599,(R (R Z1364 u28 28) u59 59),Z2639,Z3759⟩,⟨Z805,Z1536,(R (R Z2880 u52 52) u64 64),Z3901⟩⟩,⟨⟨⟨Z150,Z4026,Z150,Z150⟩,(R u21 (R Z1059 u5 5) 21),Z1801,Z3351⟩,⟨⟨(R u42 Z466 42),Z4143,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1217,Z2269,Z3578⟩,⟨Z647,Z1426,(R u116 Z2688 116),Z3786⟩,⟨Z897,(R (R Z1577 u15 15) u63 63),(R u121 Z2939 121),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3948,(R u1 Z10 1),(R u1 Z10 1)⟩,Z944,Z1608,Z3105⟩,⟨⟨Z184,Z4051,Z184,Z184⟩,(R u85 Z1107 85),(R u101 Z1892 101),Z3439⟩,⟨Z515,Z1256,Z2488,Z3644⟩,⟨Z719,(R u21 Z1449 21),Z2765,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3969 u15 15),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z984 u81 81),Z1655,(R u127 (R Z3258 u111 111) 127)⟩,⟨⟨Z331,Z4074,Z331,Z331⟩,(R u85 Z1158 85),(R u101 Z1941 101),Z3505⟩,⟨Z565,Z1331,(R Z2592 u122 122),Z3708⟩,⟨Z777,Z1503,Z2838,Z3867⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4003,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u116 Z1033 116),(R u42 Z1729 42),Z3317⟩,⟨⟨Z405,Z4098,Z405,Z405⟩,Z1194,(R Z2059 u112 112),Z3546⟩,⟨Z605,Z1384,(R u116 Z2676 116),Z3763⟩,⟨Z811,Z1540,(R (R Z2885 u52 52) u64 64),Z3906⟩⟩,⟨⟨⟨Z157,Z4030,Z157,Z157⟩,(R u85 Z1066 85),Z1822,Z3384⟩,⟨⟨(R u42 Z474 42),Z4148,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1223,(R u101 Z2311 101),Z3603⟩,⟨(R Z669 u69 69),Z1430,(R u116 Z2692 116),Z3792⟩,⟨Z903,(R u127 Z1583 127),(R (R u121 Z2945 121) u122 122),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3955,(R u65 Z19 65),(R u65 Z19 65)⟩,Z956,(R (R Z1628 u28 28) u64 64),(R u121 Z3138 121)⟩,⟨⟨Z190,Z4058,Z190,Z190⟩,(R u85 Z1111 85),(R u101 (R Z1904 u69 69) 101),Z3454⟩,⟨(R u43 Z522 43),(R u121 Z1274 121),(R Z2537 u81 81),Z3653⟩,⟨Z723,(R u21 Z1461 21),Z2790,Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3976 u15 15),(R u65 Z64 65),(R u65 Z64 65)⟩,Z990,Z1659,(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨Z344,Z4079,Z344,Z344⟩,(R u85 Z1168 85),(R Z2009 u111 111),Z3510⟩,⟨(R Z587 u44 44),(R Z1339 u122 122),Z2613,Z3715⟩,⟨(R u48 Z792 48),Z1517,(R u127 Z2850 127),Z3872⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4011,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1045 21),(R Z1760 u106 106),Z3322⟩,⟨⟨(R Z429 u41 41),Z4107,(R Z429 u41 41),(R Z429 u41 41)⟩,Z1200,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3563⟩,⟨Z613,Z1391,(R u116 Z2680 116),Z3773⟩,⟨Z820,Z1544,(R u116 Z2898 116),Z3913⟩⟩,⟨⟨⟨Z162,Z4035,Z162,Z162⟩,Z1076,(R Z1840 u44 44),Z3410⟩,⟨⟨(R u42 Z479 42),(R Z4152 u62 62),(R u42 Z479 42),(R u42 Z479 42)⟩,Z1228,(R u48 (R u42 Z2340 42) 48),Z3612⟩,⟨Z694,Z1434,(R u116 Z2696 116),Z3816⟩,⟨Z908,Z1587,(R u127 (R u121 Z3036 121) 127),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3959 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,Z967,(R (R Z1632 u28 28) u64 64),Z3199⟩,⟨⟨Z287,Z4062,Z287,Z287⟩,(R u21 Z1130 21),(R u37 Z1910 37),Z3488⟩,⟨Z539,Z1293,Z2560,Z3660⟩,⟨Z762,(R u85 Z1481 85),Z2797,Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3981,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1011 u28 28) u52 52),(R u101 (R u65 Z1692 65) 101),(R u127 Z3294 127)⟩,⟨⟨Z377,Z4089,Z377,Z377⟩,Z1180,(R u48 Z2025 48),Z3517⟩,⟨(R (R Z591 u28 28) u44 44),Z1353,(R (R Z2619 u52 52) u59 59),Z3722⟩,⟨(R u48 Z796 48),Z1529,Z2862,Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4019,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1050 21),(R u43 Z1785 43),Z3328⟩,⟨⟨(R u65 Z447 65),Z4111,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1206,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3570⟩,⟨Z617,Z1422,(R u116 Z2684 116),Z3780⟩,⟨(R u21 (R u1 Z849 1) 21),Z1550,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3918⟩⟩,⟨⟨⟨Z173,Z4042,Z173,Z173⟩,(R u21 Z1081 21),Z1849,Z3420⟩,⟨⟨Z491,Z4157,Z491,Z491⟩,Z1233,Z2365,Z3616⟩,⟨Z702,Z1438,(R u37 (R u21 Z2716 21) 37),Z3822⟩,⟨Z926,(R u127 Z1592 127),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3938 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3945,(R u1 Z6 1),(R u1 Z6 1)⟩,Z936,(R u127 Z1599 127),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z181,Z4047,Z181,Z181⟩,(R u85 Z1104 85),(R u101 Z1889 101),Z3434⟩,⟨⟨(R Z507 u106 106),(R Z4165 u62 62),(R Z507 u106 106),(R Z507 u106 106)⟩,(R u57 Z1245 57),(R u48 (R u47 Z2444 47) 48),Z3632⟩,⟨Z715,Z1445,(R u101 (R u85 Z2745 85) 101),Z3827⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3966 u15 15),(R u1 Z38 1),(R u1 Z38 1)⟩,Z972,Z1648,(R Z3209 u122 122)⟩,⟨⟨(R Z298 u69 69),Z4071,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1144 21),(R u101 Z1936 101),Z3496⟩,⟨Z550,(R (R Z1312 u28 28) u58 58),Z2573,Z3668⟩,⟨(R Z774 u111 111),Z1496,(R (R Z2830 u39 39) u63 63),Z3864⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3990,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u116 Z1022 116),(R u42 Z1723 42),Z3303⟩,⟨⟨Z402,Z4095,Z402,Z402⟩,Z1191,Z2044,Z3525⟩,⟨Z601,(R (R Z1365 u28 28) u59 59),Z2646,Z3760⟩,⟨Z806,Z1537,(R (R Z2881 u52 52) u64 64),Z3902⟩⟩,⟨⟨⟨Z151,Z4027,Z151,Z151⟩,(R u85 Z1060 85),(R Z1813 u107 107),Z3352⟩,⟨⟨(R u42 Z469 42),Z4144,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1219,(R (R (R Z2270 u106 106) u107 107) u112 112),Z3579⟩,⟨Z648,Z1427,(R u116 Z2689 116),Z3787⟩,⟨Z898,(R (R Z1579 u15 15) u63 63),(R u121 Z2941 121),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3949,(R u1 Z15 1),(R u1 Z15 1)⟩,Z945,Z1609,(R (R (R Z3129 u45 45) u62 62) u63 63)⟩,⟨⟨Z185,Z4052,Z185,Z185⟩,(R u85 Z1108 85),(R u101 Z1895 101),Z3441⟩,⟨(R u43 Z516 43),(R u121 Z1265 121),(R u57 Z2490 57),Z3645⟩,⟨Z720,(R u21 Z1452 21),Z2766,Z3831⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3973 u15 15),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z985 u81 81),Z1656,(R u127 Z3259 127)⟩,⟨⟨Z334,Z4075,Z334,Z334⟩,(R u85 Z1159 85),(R u101 Z1987 101),Z3506⟩,⟨Z566,(R Z1336 u122 122),Z2594,Z3710⟩,⟨Z788,Z1511,(R u127 Z2840 127),Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4005,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u116 Z1034 116),(R u42 Z1732 42),Z3318⟩,⟨⟨Z406,(R Z4099 u62 62),Z406,Z406⟩,Z1195,(R Z2061 u112 112),Z3557⟩,⟨Z606,Z1388,(R u116 Z2677 116),Z3764⟩,⟨Z814,Z1541,(R u116 Z2886 116),Z3910⟩⟩,⟨⟨⟨Z158,Z4031,Z158,Z158⟩,(R u85 Z1068 85),Z1825,Z3399⟩,⟨⟨(R u42 Z475 42),Z4149,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1225,(R u101 Z2322 101),Z3604⟩,⟨(R Z670 u69 69),Z1431,(R u116 Z2693 116),Z3810⟩,⟨Z904,Z1584,(R u127 (R u121 Z3026 121) 127),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3956,(R u65 Z21 65),(R u65 Z21 65)⟩,Z957,(R (R Z1629 u28 28) u64 64),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z247,Z4059,Z247,Z247⟩,(R u85 Z1112 85),Z1905,Z3458⟩,⟨(R u43 Z528 43),(R u121 Z1277 121),Z2541,Z3654⟩,⟨Z751,(R u21 Z1462 21),Z2793,Z3841⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3977 u15 15),(R u65 Z65 65),(R u65 Z65 65)⟩,Z992,(R u37 (R u1 Z1666 1) 37),(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z346,Z4080,Z346,Z346⟩,(R u85 Z1169 85),Z2011,Z3512⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1340 u122 122),(R (R Z2615 u52 52) u59 59),Z3716⟩,⟨(R u48 Z793 48),(R Z1524 u62 62),(R u127 Z2852 127),Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4013 u62 62),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1046 21),Z1765,Z3323⟩,⟨⟨(R u65 Z434 65),Z4108,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1201,(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3564⟩,⟨Z614,Z1392,(R u116 Z2681 116),Z3774⟩,⟨(R u21 (R u1 Z836 1) 21),Z1545,(R u116 Z2903 116),Z3914⟩⟩,⟨⟨⟨Z163,Z4036,Z163,Z163⟩,(R u21 Z1077 21),(R (R Z1842 u44 44) u52 52),Z3412⟩,⟨⟨Z480,Z4154,Z480,Z480⟩,Z1230,(R u48 (R u42 Z2342 42) 48),Z3613⟩,⟨Z695,Z1435,(R u116 Z2699 116),Z3817⟩,⟨Z920,(R u127 Z1588 127),(R u127 (R u121 Z3038 121) 127),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3961 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,Z968,Z1634,Z3200⟩,⟨⟨Z288,(R Z4063 u62 62),Z288,Z288⟩,(R u21 Z1131 21),(R u37 Z1911 37),Z3489⟩,⟨Z541,Z1296,(R (R Z2562 u52 52) u58 58),Z3661⟩,⟨Z764,(R u85 Z1482 85),Z2802,Z3860⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3983,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1013 u28 28) u52 52),(R u101 (R u65 Z1698 65) 101),(R u127 Z3295 127)⟩,⟨⟨Z380,Z4090,Z380,Z380⟩,Z1182,(R u48 Z2028 48),Z3519⟩,⟨Z593,Z1355,(R Z2620 u59 59),Z3724⟩,⟨(R u48 Z797 48),Z1530,Z2863,(R Z3897 u15 15)⟩⟩,⟨⟨⟨Z139,Z4020,Z139,Z139⟩,(R u21 Z1052 21),(R Z1788 u39 39),Z3331⟩,⟨⟨(R u65 Z449 65),(R Z4112 u62 62),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1213,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3572⟩,⟨(R (R (R Z642 u5 5) u15 15) u45 45),Z1423,(R u116 Z2685 116),Z3782⟩,⟨Z883,Z1553,(R u121 Z2935 121),(R Z3919 u15 15)⟩⟩,⟨⟨⟨Z175,Z4043,Z175,Z175⟩,(R u21 Z1083 21),(R u116 Z1861 116),Z3424⟩,⟨⟨Z496,(R Z4158 u62 62),Z496,Z496⟩,Z1234,Z2375,Z3617⟩,⟨Z703,Z1439,(R u37 (R u21 Z2719 21) 37),Z3823⟩,⟨Z927,(R u127 Z1595 127),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3940 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3946,(R u1 Z7 1),(R u1 Z7 1)⟩,Z941,Z1600,(R u116 Z3095 116)⟩,⟨⟨Z182,(R Z4048 u62 62),Z182,Z182⟩,(R u85 Z1105 85),(R u101 Z1890 101),Z3436⟩,⟨(R Z509 u106 106),(R u57 Z1248 57),(R u48 Z2450 48),Z3635⟩,⟨Z716,Z1446,(R u101 (R u85 Z2746 85) 101),Z3828⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3967 u15 15),(R u1 Z39 1),(R u1 Z39 1)⟩,Z980,Z1653,(R Z3210 u122 122)⟩,⟨⟨Z300,Z4072,Z300,Z300⟩,(R u85 Z1156 85),(R u101 Z1939 101),Z3500⟩,⟨Z555,(R Z1313 u58 58),(R u116 Z2579 116),Z3670⟩,⟨(R Z775 u111 111),Z1500,(R (R Z2832 u39 39) u63 63),Z3865⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3993,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1026,(R u42 Z1726 42),Z3308⟩,⟨⟨Z403,Z4096,Z403,Z403⟩,Z1192,Z2050,Z3531⟩,⟨Z602,(R (R Z1366 u28 28) u59 59),(R u116 Z2674 116),Z3761⟩,⟨Z808,Z1538,(R Z2882 u52 52),Z3903⟩⟩,⟨⟨⟨Z155,Z4028,Z155,Z155⟩,(R u85 Z1062 85),Z1818,Z3353⟩,⟨⟨Z471,Z4145,Z471,Z471⟩,Z1220,(R (R (R Z2271 u106 106) u107 107) u112 112),Z3598⟩,⟨(R Z666 u69 69),Z1428,(R u116 Z2690 116),Z3789⟩,⟨Z899,Z1580,(R u121 Z2943 121),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3953,(R u1 Z16 1),(R u1 Z16 1)⟩,Z946,Z1614,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z186,Z4053,Z186,Z186⟩,(R u85 Z1109 85),(R u101 Z1896 101),Z3446⟩,⟨Z520,(R u121 Z1268 121),Z2511,Z3651⟩,⟨Z721,(R u21 Z1456 21),(R Z2777 u62 62),Z3832⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3974 u15 15),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z988 u81 81),Z1657,(R u127 (R Z3260 u111 111) 127)⟩,⟨⟨Z335,Z4076,Z335,Z335⟩,(R u85 Z1166 85),(R u101 Z1996 101),Z3508⟩,⟨Z567,(R Z1337 u122 122),Z2607,Z3712⟩,⟨Z789,Z1512,(R u127 Z2841 127),Z3870⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4006,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1036,Z1735,Z3319⟩,⟨⟨(R u1 Z408 1),(R Z4100 u62 62),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1197,(R (R Z2112 u106 106) u107 107),Z3559⟩,⟨Z607,Z1389,(R u116 Z2678 116),Z3767⟩,⟨Z815,Z1542,Z2889,Z3911⟩⟩,⟨⟨⟨Z160,(R Z4032 u62 62),Z160,Z160⟩,(R u85 Z1073 85),Z1831,Z3403⟩,⟨⟨(R u42 Z477 42),Z4150,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1226,(R Z2325 u111 111),Z3606⟩,⟨Z671,Z1432,(R u116 Z2694 116),Z3811⟩,⟨Z906,Z1585,(R u121 Z3027 121),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3957,(R u65 Z23 65),(R u65 Z23 65)⟩,Z959,(R Z1630 u64 64),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z258,Z4060,Z258,Z258⟩,Z1128,(R u37 Z1906 37),Z3469⟩,⟨(R u43 Z532 43),(R Z1282 u81 81),Z2547,Z3656⟩,⟨Z753,(R u21 Z1467 21),Z2794,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3978 u15 15),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1001,(R u37 (R u1 Z1672 1) 37),(R u127 Z3291 127)⟩,⟨⟨(R Z349 u69 69),Z4087,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1170 85),(R u48 Z2022 48),Z3514⟩,⟨(R (R Z589 u28 28) u44 44),Z1341,(R (R Z2616 u52 52) u59 59),Z3718⟩,⟨Z794,(R Z1525 u62 62),Z2855,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4017,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1048 21),(R u43 Z1773 43),Z3325⟩,⟨⟨(R u65 Z437 65),Z4109,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1202,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3568⟩,⟨Z615,Z1393,(R u116 Z2682 116),Z3775⟩,⟨(R u21 (R u1 Z842 1) 21),Z1546,Z2909,Z3915⟩⟩,⟨⟨⟨Z164,Z4037,Z164,Z164⟩,(R u21 Z1078 21),(R (R Z1843 u44 44) u52 52),Z3415⟩,⟨⟨Z486,Z4155,Z486,Z486⟩,Z1231,(R u48 Z2344 48),Z3614⟩,⟨Z697,Z1436,Z2700,Z3820⟩,⟨Z923,(R u127 Z1589 127),(R u121 Z3040 121),Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3963 u15 15),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z969,Z1636,(R Z3205 u122 122)⟩,⟨⟨Z290,Z4065,Z290,Z290⟩,(R u21 Z1133 21),(R u37 Z1912 37),Z3491⟩,⟨Z543,Z1305,(R (R Z2563 u52 52) u58 58),Z3663⟩,⟨Z771,(R u85 Z1487 85),Z2806,Z3861⟩⟩,⟨⟨⟨Z87,Z3985,Z87,Z87⟩,(R (R Z1014 u28 28) u52 52),(R u101 (R u65 Z1703 65) 101),(R u127 Z3297 127)⟩,⟨⟨Z395,Z4091,Z395,Z395⟩,Z1187,(R u48 Z2029 48),Z3521⟩,⟨Z594,Z1358,(R u116 Z2626 116),Z3756⟩,⟨(R Z798 u15 15),Z1532,Z2869,Z3898⟩⟩,⟨⟨⟨Z141,Z4021,Z141,Z141⟩,(R u21 Z1053 21),Z1797,Z3339⟩,⟨⟨Z459,Z4141,Z459,Z459⟩,Z1214,(R u47 (R u43 Z2188 43) 47),Z3574⟩,⟨(R (R (R Z644 u5 5) u15 15) u45 45),Z1424,(R u116 Z2686 116),Z3783⟩,⟨Z894,Z1554,(R u121 Z2937 121),Z3920⟩⟩,⟨⟨⟨Z176,Z4044,Z176,Z176⟩,(R u21 Z1085 21),Z1866,Z3430⟩,⟨⟨Z497,(R Z4159 u62 62),Z497,Z497⟩,Z1235,(R (R Z2377 u106 106) u112 112),Z3618⟩,⟨Z705,Z1440,(R u37 (R u21 Z2720 21) 37),Z3824⟩,⟨Z929,Z1596,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3941⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
