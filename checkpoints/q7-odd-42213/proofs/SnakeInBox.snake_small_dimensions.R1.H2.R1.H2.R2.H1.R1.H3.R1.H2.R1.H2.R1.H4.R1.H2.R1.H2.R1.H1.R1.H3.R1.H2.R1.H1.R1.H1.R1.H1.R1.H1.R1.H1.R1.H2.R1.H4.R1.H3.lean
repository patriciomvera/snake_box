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
private def s801348 : Store4 := (node (node (node (node (node (lf 57349) (lf 22817767444) (lf 3539313) (lf 57349)) (node (lf 104464343285902) (lf 136904835915977) (lf 109963377180726) (lf 104464343285902)) (node (lf 62125695672361) (lf 17181884654) (lf 62125695672361) (lf 62125695672361)) (node (lf 12953559197) (lf 3522869) (lf 12953559197) (lf 12953559197))) (node (node (lf 22541666164741) (lf 193520221159456) (lf 3342715) (lf 22541666164741)) (node (lf 29139809902597) (lf 1639371844329504812) (lf 29139809902597) (lf 29139809902597)) (node (lf 1387141674136125460) (lf 3293443) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 9445602264933595545760) (lf 3547567) (lf 9445602264933595545760) (lf 9445602264933595545760))) (node (node (lf 1946329107) (lf 129757943210180) (lf 126454038577176) (lf 1946329107)) (node (lf 26940786663461) (lf 62129856946225) (lf 26940786663461) (lf 26940786663461)) (node (lf 135252682408119) (lf 3408153) (lf 135252682408119) (lf 135252682408119)) (node (lf 1646665) (lf 3473749) (lf 1646665) (lf 1646665))) (node (node (lf 3691175955) (lf 66528037642343) (lf 1867876) (lf 3691175955)) (node (lf 4094009381) (lf 2039929) (lf 4094009381) (lf 4094009381)) (node (lf 136901614182553) (lf 3408169) (lf 136901614182553) (lf 136901614182553)) (node (lf 7315497029) (lf 3539301) (lf 7315497029) (lf 7315497029)))) (node (node (node (lf 1409359877) (lf 136903761928345) (lf 3375481) (lf 1409359877)) (node (lf 2214830097) (lf 132506789388489) (lf 109964048269376) (lf 2214830097)) (node (lf 62126769446929) (lf 16510730430) (lf 62126769446929) (lf 62126769446929)) (node (lf 35738356211759) (lf 3506487) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 92919001391241) (lf 59930162520133) (lf 85771570872336) (lf 92919001391241)) (node (lf 10773348923201055662084) (lf 15906676941) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 103366442524820) (lf 3547567) (lf 103366442524820) (lf 103366442524820)) (node (lf 6778593349) (lf 3211591) (lf 6778593349) (lf 6778593349))) (node (node (lf 3556974613) (lf 56631493189671) (lf 98966515908636) (lf 3556974613)) (node (lf 10920940888539839889416) (lf 13577312605488242360368) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 101717107974297) (lf 3162395) (lf 101717107974297) (lf 101717107974297)) (node (lf 12101532530700077023300) (lf 3408215) (lf 12101532530700077023300) (lf 12101532530700077023300))) (node (node (lf 1253401) (lf 62129454227529) (lf 98967321215016) (lf 1253401)) (node (lf 4228259887) (lf 25233924200) (lf 4228259887) (lf 4228259887)) (node (lf 4228358203) (lf 3162411) (lf 4228358203) (lf 4228358203)) (node (lf 15906480269) (lf 3457383) (lf 15906480269) (lf 15906480269)))) (node (node (node (lf 4630814725) (lf 761933) (lf 3473785) (lf 4630814725)) (node (lf 10625612834976674545680) (lf 128108474212521) (lf 125357748158536) (lf 10625612834976674545680)) (node (lf 3959857203) (lf 17249018097) (lf 3959857203) (lf 3959857203)) (node (lf 1564855) (lf 3326271) (lf 1564855) (lf 1564855))) (node (node (lf 112710479126669) (lf 13134568226422340206660) (lf 85772107743256) (lf 112710479126669)) (node (lf 30239321546759) (lf 201218144985190) (lf 30239321546759) (lf 30239321546759)) (node (lf 1499191) (lf 3391763) (lf 1499191) (lf 1499191)) (node (lf 11953940561512800755716) (lf 3408201) (lf 11953940561512800755716) (lf 11953940561512800755716))) (node (node (lf 99516339658901) (lf 13208364209916567142438) (lf 125354795368476) (lf 99516339658901)) (node (lf 127555698237576) (lf 203417839222834) (lf 127555698237576) (lf 127555698237576)) (node (lf 136901614297257) (lf 3195173) (lf 136901614297257) (lf 136901614297257)) (node (lf 2703436) (lf 3490145) (lf 2703436) (lf 2703436))) (node (node (lf 1261025489527685128) (lf 57731139051561) (lf 100067638165556) (lf 1261025489527685128)) (node (lf 7449600047) (lf 1121531562716496056) (lf 7449600047) (lf 7449600047)) (node (lf 8254906427) (lf 3326251) (lf 8254906427) (lf 8254906427)) (node (lf 7583965261) (lf 3211631) (lf 7583965261) (lf 7583965261)))) (node (node (node (lf 4764917767) (lf 121510666272924) (lf 3195259) (lf 4764917767)) (node (lf 10805780625) (lf 136904835670185) (lf 131956697071716) (lf 10805780625)) (node (lf 11289668611578937106450) (lf 3187075) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1441187619047702576) (lf 3440961) (lf 1441187619047702576) (lf 1441187619047702576))) (node (node (lf 3422724115) (lf 129757943210180) (lf 100065759117336) (lf 3422724115)) (node (lf 10846928735012546469894) (lf 16175194319) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1396149973036711958) (lf 3277077) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 4899528711) (lf 3293515) (lf 4899528711) (lf 4899528711))) (node (node (lf 1677910035) (lf 62129454243941) (lf 1474612) (lf 1677910035)) (node (lf 163831125229612) (lf 16712130743) (lf 163831125229612) (lf 163831125229612)) (node (lf 101716973658265) (lf 3326245) (lf 101716973658265) (lf 101716973658265)) (node (lf 14631420108) (lf 3342691) (lf 14631420108) (lf 14631420108))) (node (node (lf 7969822190145161576596) (lf 132506789404901) (lf 126455917625396) (lf 7969822190145161576596)) (node (lf 62125695688745) (lf 17181802684) (lf 62125695688745) (lf 62125695688745)) (node (lf 35738221977645) (lf 3309875) (lf 35738221977645) (lf 35738221977645)) (node (lf 1786067) (lf 3408241) (lf 1786067) (lf 1786067))))) (node (node (node (node (lf 155653) (lf 22817570836) (lf 3359091) (lf 155653)) (node (lf 1318945) (lf 136904835915945) (lf 125356540198966) (lf 1318945)) (node (lf 62126769446957) (lf 140753999085758) (lf 62126769446957) (lf 62126769446957)) (node (lf 12685058205) (lf 3359031) (lf 12685058205) (lf 12685058205))) (node (node (lf 40134926082057) (lf 6913040483) (lf 3416479) (lf 40134926082057)) (node (lf 55528894308389) (lf 1639370194458083372) (lf 55528894308389) (lf 55528894308389)) (node (lf 1387137825643986964) (lf 3326211) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9445602264933595480224) (lf 3178821) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 3556941843) (lf 1892455) (lf 131951596797976) (lf 3556941843)) (node (lf 22542605918217) (lf 13577312605488510992464) (lf 22542605918217) (lf 22542605918217)) (node (lf 135252279746710) (lf 3424537) (lf 135252279746710) (lf 135252279746710)) (node (lf 40136939708425) (lf 3490133) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 3691175943) (lf 66527500755017) (lf 1884262) (lf 3691175943)) (node (lf 7315365933) (lf 25233924200) (lf 7315365933) (lf 7315365933)) (node (lf 7084382990303170461848) (lf 3424553) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 5167947789) (lf 3359079) (lf 5167947789) (lf 5167947789)))) (node (node (node (lf 4630585349) (lf 16644776136) (lf 3408249) (lf 4630585349)) (node (lf 4362346525) (lf 132506789388457) (lf 125357211287616) (lf 4362346525)) (node (lf 91882494649641645491191824) (lf 2105593) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1432179870104240174) (lf 3522871) (lf 1432179870104240174) (lf 1432179870104240174))) (node (node (lf 110511187435657) (lf 55531981545509) (lf 92368640737296) (lf 110511187435657)) (node (lf 10773348927599102173188) (lf 131957302001868) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12349513876) (lf 3383707) (lf 12349513876) (lf 12349513876)) (node (lf 4899512325) (lf 3227975) (lf 4899512325) (lf 4899512325))) (node (node (lf 3557007381) (lf 13208364209916567371846) (lf 100066027552796) (lf 3557007381)) (node (lf 10920940892388331929608) (lf 13577312604388730732592) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 136901614297269) (lf 3326235) (lf 136901614297269) (lf 136901614297269)) (node (lf 12101532526851584983048) (lf 3490135) (lf 12101532526851584983048) (lf 12101532526851584983048))) (node (node (lf 18143619768341) (lf 62129454227497) (lf 100066832859176) (lf 18143619768341)) (node (lf 7449485359) (lf 1153058410315186392) (lf 7449485359) (lf 7449485359)) (node (lf 8254890043) (lf 3244331) (lf 8254890043) (lf 8254890043)) (node (lf 13893165199) (lf 3178861) (lf 13893165199) (lf 13893165199)))) (node (node (node (lf 1543577607) (lf 761885) (lf 3506553) (lf 1543577607)) (node (lf 10805813401) (lf 136905372803273) (lf 126457259802696) (lf 10805813401)) (node (lf 3557187603) (lf 17249018049) (lf 3557187603) (lf 3557187603)) (node (lf 1581121) (lf 3350935) (lf 1581121) (lf 1581121))) (node (node (lf 13825605775) (lf 13134568226422340206628) (lf 1245208) (lf 13825605775)) (node (lf 56628540153895) (lf 201218144985134) (lf 56628540153895) (lf 56628540153895)) (node (lf 34638307680295) (lf 3490067) (lf 34638307680295) (lf 34638307680295)) (node (lf 13691846853) (lf 3490121) (lf 13691846853) (lf 13691846853))) (node (node (lf 10470228117) (lf 135255904026855) (lf 126454307012636) (lf 10470228117)) (node (lf 385069) (lf 2015442) (lf 385069) (lf 385069)) (node (lf 136901614297241) (lf 3227941) (lf 136901614297241) (lf 136901614297241)) (node (lf 1695949) (lf 3514795) (lf 1695949) (lf 1695949))) (node (node (lf 1261025489527668744) (lf 66528037642313) (lf 105565196386356) (lf 1261025489527668744)) (node (lf 1450033) (lf 1153058409375531192) (lf 1450033) (lf 1450033)) (node (lf 1548349) (lf 3457325) (lf 1548349) (lf 1548349)) (node (lf 7583965257) (lf 3285391) (lf 7583965257) (lf 7583965257)))) (node (node (node (lf 4765048839) (lf 761937) (lf 3219847) (lf 4765048839)) (node (lf 12953329817) (lf 8855486620552901755048) (lf 131956831289446) (lf 12953329817)) (node (lf 1482805) (lf 3195139) (lf 1482805) (lf 1482805)) (node (lf 1441187619047702560) (lf 3473729) (lf 1441187619047702560) (lf 1441187619047702560))) (node (node (lf 10109040946669330530323) (lf 15839592677) (lf 105563317338136) (lf 10109040946669330530323)) (node (lf 10847144907794660253702) (lf 131957436235982) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1396146124410372118) (lf 3326229) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 6912794631) (lf 3342667) (lf 6912794631) (lf 6912794631))) (node (node (lf 30238247673863) (lf 66527500755045) (lf 1490998) (lf 30238247673863)) (node (lf 3288703013) (lf 2023655) (lf 3288703013) (lf 3288703013)) (node (lf 136901614280873) (lf 3211559) (lf 136901614280873) (lf 136901614280873)) (node (lf 5436448837) (lf 3391845) (lf 5436448837) (lf 5436448837))) (node (node (lf 155035032059931) (lf 136904835916005) (lf 131953475846196) (lf 155035032059931)) (node (lf 62126769446959) (lf 17181671612) (lf 62126769446959) (lf 62126769446959)) (node (lf 35738221977629) (lf 3375413) (lf 35738221977629) (lf 35738221977629)) (node (lf 6241689621) (lf 3441009) (lf 6241689621) (lf 6241689621))))) (node (node (node (node (lf 155655) (lf 581655) (lf 3391859) (lf 155655)) (node (lf 18143888220177) (lf 128108608430249) (lf 126456051843126) (lf 18143888220177)) (node (lf 62126769446953) (lf 17181884606) (lf 62126769446953) (lf 62126769446953)) (node (lf 1564735) (lf 3408183) (lf 1564735) (lf 1564735))) (node (node (lf 79791760533807327459983364) (lf 194620404039779) (lf 3383707) (lf 79791760533807327459983364)) (node (lf 55528088969221) (lf 16175177957) (lf 55528088969221) (lf 55528088969221)) (node (lf 1387141674136010772) (lf 3350935) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 1613893) (lf 3227973) (lf 1613893) (lf 1613893))) (node (node (lf 1946361877) (lf 57731273252903) (lf 1277980) (lf 1946361877)) (node (lf 57727112241161) (lf 13577312605488510992432) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115288719541) (lf 3490073) (lf 106115288719541) (lf 106115288719541)) (node (lf 44535120453641) (lf 3539285) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 10256632912558071889926) (lf 66527500754985) (lf 1966192) (lf 10256632912558071889926)) (node (lf 90673421238059478307602444) (lf 25233924200) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 9150449853405433594024) (lf 3457321) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 7315628109) (lf 3408231) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 2483200005) (lf 14564262040) (lf 3424633) (lf 2483200005)) (node (lf 4362346521) (lf 136904835899593) (lf 126456722931776) (lf 4362346521)) (node (lf 132503030800529) (lf 2105585) (lf 132503030800529) (lf 132503030800529)) (node (lf 12953575607) (lf 3326269) (lf 12953575607) (lf 12953575607))) (node (node (lf 110512261177481) (lf 57731139018789) (lf 98965710602256) (lf 110512261177481)) (node (lf 10773348927599370608644) (lf 1957999) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12617949332) (lf 3178761) (lf 12617949332) (lf 12617949332)) (node (lf 6778626117) (lf 3342663) (lf 6778626117) (lf 6778626117))) (node (node (lf 3556941829) (lf 13208364209916567371814) (lf 105563585773596) (lf 3556941829)) (node (lf 10920940892388331913224) (lf 9445818464106941382832) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 106115288719529) (lf 3178785) (lf 106115288719529) (lf 106115288719529)) (node (lf 12101532530700077006856) (lf 3318163) (lf 12101532530700077006856) (lf 12101532530700077006856))) (node (node (lf 1261025489527685140) (lf 66527500738633) (lf 125355600674856) (lf 1261025489527685140)) (node (lf 4228243495) (lf 1153058410315186360) (lf 4228243495) (lf 4228243495)) (node (lf 4228341811) (lf 3260715) (lf 4228341811) (lf 4228341811)) (node (lf 16040714383) (lf 3244397) (lf 16040714383) (lf 16040714383)))) (node (node (node (lf 4764803079) (lf 14832853149) (lf 3539321) (lf 4764803079)) (node (lf 10805813393) (lf 136905372803241) (lf 131954818023496) (lf 10805813393)) (node (lf 3959873587) (lf 17249018097) (lf 3959873587) (lf 3959873587)) (node (lf 35738356162593) (lf 3375425) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 7674638256168252850312) (lf 13134550210374361710628) (lf 92369177608216) (lf 7674638256168252850312)) (node (lf 56627600613383) (lf 201218077802542) (lf 56627600613383) (lf 56627600613383)) (node (lf 34638307581975) (lf 3178773) (lf 34638307581975) (lf 34638307581975)) (node (lf 1630279) (lf 3162443) (lf 1630279) (lf 1630279))) (node (node (lf 1237015) (lf 135255501365446) (lf 131951865233436) (lf 1237015)) (node (lf 483373) (lf 2040055) (lf 483373) (lf 483373)) (node (lf 106115288703145) (lf 3260709) (lf 106115288703145) (lf 106115288703145)) (node (lf 1794253) (lf 3195235) (lf 1794253) (lf 1794253))) (node (node (lf 119307280507029) (lf 66528037642281) (lf 109963242962996) (lf 119307280507029)) (node (lf 35737416622121) (lf 25368158266) (lf 35737416622121) (lf 35737416622121)) (node (lf 35738222026805) (lf 3178801) (lf 35738222026805) (lf 35738222026805)) (node (lf 7583965201) (lf 3309935) (lf 7583965201) (lf 7583965201)))) (node (node (node (lf 22541666164743) (lf 761889) (lf 3277179) (lf 22541666164743)) (node (lf 29140078370853) (lf 1941613) (lf 29140078370853) (lf 29140078370853)) (node (lf 33538661720085) (lf 3227907) (lf 33538661720085) (lf 33538661720085)) (node (lf 1441187619047604256) (lf 3506497) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 1220629) (lf 15571132612) (lf 109961363914776) (lf 1220629)) (node (lf 10847144912193109417990) (lf 1974385) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1396149973036613654) (lf 3211543) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1468229558448218118) (lf 3375445) (lf 1468229558448218118) (lf 1468229558448218118))) (node (node (lf 1677910023) (lf 57731273498697) (lf 1572928) (lf 1677910023)) (node (lf 4094042157) (lf 2023607) (lf 4094042157) (lf 4094042157)) (node (lf 136901614280857) (lf 3227943) (lf 136901614280857) (lf 136901614280857)) (node (lf 6241787981) (lf 3457381) (lf 6241787981) (lf 6241787981))) (node (node (lf 1286173) (lf 128108608659625) (lf 136351522422836) (lf 1286173)) (node (lf 35737416605737) (lf 15839494332) (lf 35737416605737) (lf 35737416605737)) (node (lf 11658617006051033448476) (lf 3391797) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 22817767492) (lf 3457393) (lf 22817767492) (lf 22817767492))))) (node (node (node (node (lf 141838207991812) (lf 22951804950) (lf 3252619) (lf 141838207991812)) (node (lf 2214830105) (lf 136905372803301) (lf 131953610063926) (lf 2214830105)) (node (lf 62125695639569) (lf 17181819070) (lf 62125695639569) (lf 62125695639569)) (node (lf 35738356244535) (lf 3473719) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 79791760605864921497911300) (lf 1876069) (lf 83572547584016) (lf 79791760605864921497911300)) (node (lf 55528894275589) (lf 16175177933) (lf 55528894275589) (lf 55528894275589)) (node (lf 12617973941) (lf 3416479) (lf 12617973941) (lf 12617973941)) (node (lf 5167980613) (lf 3342661) (lf 5167980613) (lf 5167980613))) (node (node (lf 1677893637) (lf 61029808365607) (lf 92369446043676) (lf 1677893637)) (node (lf 10920940892388331929636) (lf 111225344864161882050265136) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 101717107974313) (lf 3522841) (lf 101717107974313) (lf 101717107974313)) (node (lf 44535120437257) (lf 3359063) (lf 44535120437257) (lf 44535120437257))) (node (node (lf 12282175639) (lf 66528037642341) (lf 2031736) (lf 12282175639)) (node (lf 3288719399) (lf 3080313) (lf 3288719399) (lf 3288719399)) (node (lf 9150418326558640242840) (lf 3522857) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 15906611405) (lf 3424615) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 4630683653) (lf 1810525) (lf 3449251) (lf 4630683653)) (node (lf 4362346513) (lf 136904835899561) (lf 131954281152576) (lf 4362346513)) (node (lf 3691421747) (lf 2105537) (lf 3691421747) (lf 3691421747)) (node (lf 1581247) (lf 3277119) (lf 1581247) (lf 1581247))) (node (node (lf 110512261243017) (lf 59930162274341) (lf 125353990062096) (lf 110512261243017)) (node (lf 30239724216359) (lf 62129856897071) (lf 30239724216359) (lf 30239724216359)) (node (lf 103366442524820) (lf 3326217) (lf 103366442524820) (lf 103366442524820)) (node (lf 6778560517) (lf 3375433) (lf 6778560517) (lf 6778560517))) (node (node (lf 83417800140907063963435012) (lf 13208337187768711561254) (lf 109961632350236) (lf 83417800140907063963435012)) (node (lf 127555161366664) (lf 811059) (lf 127555161366664) (lf 127555161366664)) (node (lf 101717107875993) (lf 3178789) (lf 101717107875993) (lf 101717107875993)) (node (lf 8560226109437932765320) (lf 3408225) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 1261021641035644936) (lf 66527500738601) (lf 131952670539816) (lf 1261021641035644936)) (node (lf 7449468967) (lf 1153058410315055288) (lf 7449468967) (lf 7449468967)) (node (lf 4228341787) (lf 3309867) (lf 4228341787) (lf 4228341787)) (node (lf 1712209) (lf 3309933) (lf 1712209) (lf 1712209)))) (node (node (node (lf 2617434119) (lf 14832738461) (lf 3187075) (lf 2617434119)) (node (lf 12953329821) (lf 132506789159081) (lf 126459138850916) (lf 12953329821)) (node (lf 3691405331) (lf 3162371) (lf 3691405331) (lf 3691405331)) (node (lf 35738221944865) (lf 3408193) (lf 35738221944865) (lf 35738221944865))) (node (node (lf 1543675923) (lf 13134568226422339960868) (lf 98966247473176) (lf 1543675923)) (node (lf 56628540203047) (lf 16175194343) (lf 56628540203047) (lf 56628540203047)) (node (lf 1396149973036711974) (lf 3227925) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 6912811079) (lf 3244363) (lf 6912811079) (lf 6912811079))) (node (node (lf 30238247673875) (lf 1908841) (lf 1376296) (lf 30238247673875)) (node (lf 483375) (lf 16712130791) (lf 483375) (lf 483375)) (node (lf 106115288703129) (lf 3309861) (lf 106115288703129) (lf 106115288703129)) (node (lf 1794255) (lf 3309923) (lf 1794255) (lf 1794255))) (node (node (lf 6789122479188201341064) (lf 62129453998121) (lf 125356405981236) (lf 6789122479188201341064)) (node (lf 26941189333009) (lf 17181802716) (lf 26941189333009) (lf 26941189333009)) (node (lf 35738222026781) (lf 3227955) (lf 35738222026781) (lf 35738222026781)) (node (lf 132505178546321) (lf 3342703) (lf 132505178546321) (lf 132505178546321)))) (node (node (node (lf 40134925950983) (lf 663585) (lf 3309947) (lf 40134925950983)) (node (lf 55528357437477) (lf 62129722662957) (lf 55528357437477) (lf 55528357437477)) (node (lf 1387141674136125476) (lf 3252619) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 1441187618913386528) (lf 3522881) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 1677893651) (lf 15839568068) (lf 125354526933016) (lf 1677893651)) (node (lf 1384489) (lf 62129856946257) (lf 1384489) (lf 1384489)) (node (lf 104465954168982) (lf 3375385) (lf 104465954168982) (lf 104465954168982)) (node (lf 15436726471) (lf 3391829) (lf 15436726471) (lf 15436726471))) (node (node (lf 3691192343) (lf 57731273498665) (lf 1638472) (lf 3691192343)) (node (lf 7315267629) (lf 16577781943) (lf 7315267629) (lf 7315267629)) (node (lf 106115288604825) (lf 3309863) (lf 106115288604825) (lf 106115288604825)) (node (lf 6241755205) (lf 3506533) (lf 6241755205) (lf 6241755205))) (node (node (lf 8117414157133615890572) (lf 136905372803303) (lf 105565330604086) (lf 8117414157133615890572)) (node (lf 26941055115281) (lf 140753327849660) (lf 26941055115281) (lf 26941055115281)) (node (lf 12953559221) (lf 3506485) (lf 12953559221) (lf 12953559221)) (node (lf 186923151294484) (lf 3482023) (lf 186923151294484) (lf 186923151294484))))))
set_option maxRecDepth 65536 in
private def p801348 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12762428261090d 0xf6a142c285039d 0x12409043db8846 0x10941e3449f821e) (w 0xe0e2128382878f 0x43c0368139067e 0x17c03644a18092 0x12961e3833e8947)) (q (w 0x129e23d82a508ed 0xbea254c2230495 0xa6417944ab861e 0x12ae0bf84aa895b) (w 0xcae195840305a1 0xefa09fc191027d 0x12be1e784038846 0xe741e8c3d307a1))) (q (q (w 0x19619e8064873b 0x48a19ec2d505d9 0xa7417e44b1821e 0xf341dc44b3841e) (w 0x12d606c81d106de 0xbc225bc2d905dd 0xc941b842f18532 0x108c205437181b2)) (q (w 0x12e625882e706fa 0xbea25dc2cf0469 0x6140ce44bd8306 0x11a40a78470897f) (w 0x5640a4846a8983 0x108c1be44c18982 0x85c15382fe8987 0xf0c1e9837e842f)))) (q (q (q (w 0x80c262c123054f 0xf741ff83c0898f 0x132e11a82030993 0x4a2257c4af0441) (w 0xb5417544cd8306 0x13461e983c2899f 0xb54269c30b05d9 0x135e0ad82ec89ab)) (q (w 0x103217fc29d05fd 0xb94206c399081e 0x136e201840a89b3 0xf8a26ec2e70406) (w 0xdbc06c43e3884a 0xdf4211836086df 0x414135811f018e 0x101c18e43618146))) (q (q (w 0xd8a1bec00706d6 0x101c1db4363881e 0xaa6154823a884b 0xc8a26fc10f026d) (w 0xefc0fe4323864a 0xf4c1e54325864e 0x84c02582008797 0xece1e983b289c3)) (q (w 0x7f21a3c329068d 0x11422444e38352 0xc7c18e800689cb 0xc7e1df8200863b) (w 0x139e23a81a908ed 0xe2a1b3c32906cd 0x124258438b8652 0xe06194838089d3))))) (q (q (q (q (w 0x4aa1bec37d01b1 0xdac06c44eb8296 0xede1db81d086d7 0x7221fec3ff07f9) (w 0x1392134c1a904d2 0x100c1a044e58092 0x13be10881fc89db 0xc5e18c8317000d)) (q (w 0xd9218cc327063d 0x1294103431f87fe 0x1b2193c05f0946 0xd0a1b2c20109da) (w 0x1b41cc8343881e 0x80419483c4894b 0x61409e4329873e 0x13ce0c8830889e3))) (q (q (w 0x8da1a4c4170691 0xc0227ac3d307be 0xb5c17544f78616 0x1296252819e89f3) (w 0x13ee09182cf0465 0xf9227ec1a90405 0x103c1fd44ff8846 0xf9e12683e7058a)) (q (w 0xfa21fdc4c90461 0x13fc1df43e987fe 0xf0e27a83c2877f 0x4ba1eec3ff07b9) (w 0x83c17d440f80a2 0x13d61e384088993 0x13fe16e818d0281 0x136e17184db0401)))) (q (q (q (w 0x1a280c2a505f1 0x9bc24c43238646 0x88c126450384ea 0x141e20582e28a0b) (w 0x93a1cfc3a1073d 0x14260db83a18446 0x6721e1c3c303f9 0xe92285c2e7081a)) (q (w 0xe960d881d1084a 0xca212c067027d 0x524212403383da 0x97612e850883db) (w 0x1a190c321000d 0xcc401d40078636 0xee199803a8637 0x362198c36901b1))) (q (q (w 0xdcc07240d986da 0xcce1bb811881cb 0x74208cc3790231 0xee40e84369876a) (w 0x7461dd81d086db 0x8921b9c3d90449 0xf5c112437787aa 0xb4620282d0844b)) (q (w 0xbd21bcc41d05e9 0x106417a43b58842 0xbd620f82f48773 0xb4218dc4230635) (w 0xffc07242d18846 0xd161e9834481cb 0xcc201dc3d30075 0x105c1b44331882e)))))) (q (q (q (q (q (w 0xd4620d835086d3 0xdda003c41b000d 0x106c1dc43778836 0xcde20383368773) (w 0xd721a9c40706a5 0x101c1d5435d880e 0xcce20383328757 0x3621aac3f306a9)) (q (w 0xf3419040d987e6 0xdb61e6836c8643 0xd621c8c3930721 0xe4c1a543598726) (w 0xcbe1c9832e8697 0xe3219dc3930675 0x28c27d438d8726 0xeee26c819e8727))) (q (q (w 0x47a1e6c0a3046d 0x130c1ed80a30976 0xf5616f825487a7 0xb96172840d0335) (w 0x8d406f81e10969 0x6dc23c43d78466 0xaac17b43d988ea 0xffe0f981cc87e7)) (q (w 0x101603984ed03fd 0x742203c0570639 0x2cc282440d83e2 0x88425982ca882f) (w 0xdb41f782a28833 0x106e10e82008547 0x15c20ec1170271 0xbfe10782fe80af)))) (q (q (q (w 0x4ea0f3c1e705f5 0xc3c182441f8162 0x108e14e82c28843 0x101a0f8c1f10441) (w 0x3641c7405b80b6 0xbe21c7c1690316 0xfac1504407861e 0x12ce06f83eb86d2)) (q (w 0x42e085833106e9 0xa821bac00f046d 0x51409444bb81be 0xadc1868300828b) (w 0x13b60c8830489b3 0x13ee07480e70279 0x4b200cc019049d 0x11c039450982fe))) (q (q (w 0xf7420840218042 0x143611182e90466 0x620a2c17f0289 0xd1c20a4019802e) (w 0x14460b8818a8a1f 0x8da1bac0a506e9 0xc72289c1df03ca 0x123a28ac3b7007e)) (q (w 0x8c228bc30d061e 0x88c00c451983ca 0x14760fb81ce8a37 0x32228fc29d05ed) (w 0x76c1924521801a 0x149618682fa8a47 0x3f607a80fd06dd 0x85e18a8183042d))))) (q (q (q (q (w 0x79c293c30b05f1 0xb5418882ea83cf 0x7160e280708a53 0xf7e1ef84d103f9) (w 0x14ae0c480b7026d 0x7fe0d7804703fd 0x104a296c2d504a5 0x7e4169452f87a2)) (q (w 0xb4e15282f683f3 0xbde236826708dd 0xe8e18b83a30361 0xc92298c2d705d9) (w 0x6a41e143258352 0xc4414382ec8787 0xb740c683048623 0x14ce07982c4831b))) (q (q (w 0x132a29ac2d50609 0xc4c18245378352 0xfee1fd82028627 0xb9a29cc05f040d) (w 0xe0c20444f589ea 0x14ee087813905ce 0xde229ec08d00d9 0x56409740d981b2)) (q (w 0xb6c15b830086f3 0x150602581208a7f 0x14d2178c16105e1 0x9ec27c45358616) (w 0x150e152823a89f3 0x6ce15481b30479 0xaa616a82bb0601 0xb4215dc20905e1)))) (q (q (q (w 0x9bc17442f1821e 0x6740c285348a8b 0x4141644547811a 0x152e0c185008a93) (w 0x66227ac4f5040d 0xc2c177454d830a 0x8c4107851e8a9f 0x147e18a82ec8463)) (q (w 0x5c40cc455184fe 0x155610d82ca8aa7 0x13ca2abc1710335 0x51c09544f385ba) (w 0x61c01b837c8ab3 0x156e09b852b0276 0x11320f2c1e503a1 0x3bc05c455d8306))) (q (q (w 0xc8a127c24b049e 0x126a2afc043009a 0x82a2b0c26304e6 0xae03b80790056) (w 0x2a203bc27d07a9 0xc841a98063083e 0xed203cc36f06d6 0xe0416881210abe)) (q (w 0x92417484150816 0x362105c4f5048a 0x924168820b02f2 0x366173840b09ea) (w 0xf1c09d801b040d 0x18c20a84090716 0x1b428782e88417 0xf56187818c80db))))))) (q (q (q (q (q (q (w 0x68220fc4030a0d 0x5cc17e45078136 0xb2c1dd820f053a 0x7d4047850f8442) (w 0xa5428f41098212 0x158e16d83048a3f 0xaaa296c2b70a59 0x8440f841e983d2)) (q (w 0x141e0af850683e3 0x14b22b2c08d033d 0x5cc17f452d84fe 0x159e0c0850085ff) (w 0x15422a7c2d50a9d 0x96c1d0455185b6 0x146e12d851a8743 0x152a189c2d50625))) (q (q (w 0x96c286454b861a 0xc4616a83108a1b 0x79a20bc25f082d 0x77429141e78616) (w 0x148e10881d083bb 0x5a401b801906f9 0x31c091811f01d2 0xd9c1c084df0276)) (q (w 0x5a6059810f0716 0x5a406380dd023d 0x2cc08783670702 0x374004812281bb) (w 0xfaa06ec10f0702 0x8cc16080df03c2 0x105c06e83e1046a 0x2cc12f80c9018e)))) (q (q (q (w 0x54417640dd8446 0x85425e416985b2 0xb061df825c842b 0x138c101855f0a45) (w 0xa5614a816886fb 0x92a1dfc2dd09d9 0x1ba125c223036e 0xc3c2b143e180be)) (q (w 0xb8c297822089db 0x158e0db82068a5f 0x15a603081170275 0x13a077c0ef0569) (w 0x2b22b5c317066a 0x18c2b5456d81b6 0xa8a2b7c05f00c2 0x37e16182c901be))) (q (q (w 0x8cc0f0829f0969 0xeb40de429f846a 0xa5618a82948ae3 0x64190835f0171) (w 0xc5c19640b9806e 0x2a41908356865b 0x14de11185368ae7 0x3f22bac32303a1)) (q (w 0x15de0cd819f030e 0x15ca2bcc1f30749 0x15ce08f8121001a 0x49a032c00700c9) (w 0x5ec2a0457b828e 0x15060d3857482f7 0x4e20a1c2df0285 0x94a16fc10f00be))))) (q (q (q (q (w 0xeac0de425384f2 0x2cc26f457d876e 0x15c619185708aff 0x16061d082050279) (w 0x160e07080e30465 0x81a012c32d0049 0x92a196c1bb00c6 0x8d215fc269057e)) (q (w 0xe822c2c0a5035e 0xc8a05ac0b50376 0x13721d0c05900ba 0x5429c4587834a) (w 0x5be0b7807a8b13 0xdba28dc51b09e9 0x6c065458b813e 0x163e0de80150b1b))) (q (q (w 0x29600480a50199 0xe8419181bb040d 0x6b428c81fc8b23 0x30415985048a33) (w 0x6ec28d45058a1a 0xd40f581be8377 0x77c1db4035839e 0x17402c831d0402)) (q (w 0x80c0d7808d00da 0x6fe174840b0806 0x16320f5c3a103a1 0xe841918207003a) (w 0x148c0ee852e8a1b 0x1741d0831d076e 0x6b40fe41dd811a 0x148c2c6c1d10a37)))) (q (q (q (w 0x81c00a85938646 0xfc04681dd00e2 0x10541a381bf008e 0x10241e3840b0806) (w 0x15a42ba41bf85d2 0x5fc2ae41dd8166 0xbf4211848e8abb 0x5b408c44238a4a)) (q (w 0x33407380bc8233 0x87403640e78192 0x1b41d0852282db 0x102c2018201043a) (w 0x80c0d7806d85d2 0x1656174840b0806 0x81c2cbc01b0191 0x4b22ccc05d003a))) (q (q (w 0x1654022803d0aba 0x5bc01d412d837e 0x9c02b8117010a 0x7441a5832f0646) (w 0x77c0d481af0b12 0x80410184a307c2 0x63c276402780be 0x32c06980bc80af)) (q (w 0x216073856d015a 0xd1c0f5821d0041 0x80410181df082a 0x5b4174840b0806) (w 0xba420584030402 0x1740238514815b 0x15d205ec0ad0422 0x76c29740d380ba)))))) (q (q (q (q (q (w 0x100c05e81fd01a6 0xfc02382e90816 0x1662035c0ad00d6 0xd6428683230ada) (w 0x11c01f8523017b 0xd9c20483c7015a 0x46c09682e9082a 0x39e17a832a81a7)) (q (w 0xc841ad83570109 0x76c0d8416d800e 0x23403882210046 0x104c1e8834708ba) (w 0xfc03580bd074e 0x10241e380ad008e 0x46c096841506ce 0x102c20180d303fa))) (q (q (w 0x152c222406b85d2 0x3242b680ca81a7 0x4b6078818a8197 0x2b4035803d0a11) (w 0x2c0e183a480d7 0x1ca037c20700de 0x1b410e80738016 0x80c1008415068e)) (q (w 0x1b6174840b0806 0x80410181df00dd 0x1ae035845680df 0x1082056c1ad09dd) (w 0xb6c0468473031e 0x164400e847900e2 0xedc0e8831d0742 0x10241e38415068e)))) (q (q (q (w 0x1b401f804705d2 0xba42058403015a 0x2b6046852e803b 0xc3c0d083bf02cd) (w 0x11cc0c780970302 0x148c0fe81db015a 0xfc00e80bd03a2 0xd9c03684e5008e)) (q (w 0xf1c2058403082a 0xb8403482e90812 0x124036401d80d6 0x11a200ec01d017b) (w 0x1ae035801d017a 0x2f608284b30a09 0x13320b3c54908f5 0x15d20c5c0510292))) (q (q (w 0x62c23f41b18356 0xfd405e41bf889a 0x2f607a836d0afa 0x154a07ac1ed090d) (w 0x108a0f5c2f502d6 0x5ac195432f8aba 0x12ac0df843a86b3 0xd6e0048520837f)) (q (w 0xe9e004800d0199 0x10c4221830d0979 0x3de07b836a87c3 0x108e04e81790249) (w 0x5b600781a902d9 0xe4c09280e30541 0xbfc1e942a18146 0x89217fc1fd079a))))) (q (q (q (q (w 0x39a1e6c1b706da 0x11fa073c3cd06da 0xdaa226c44b0302 0x3da080c10101f2) (w 0xa2412040f781fe 0x70c0b640ff854a 0x5dc0cd416d836e 0x31c057836a8337)) (q (w 0x80c0ef83a28483 0x2cc2ad42898402 0x13405084b086d7 0x5d407e82408947) (w 0x906087811f02f2 0x4dc259c1710655 0x39c1ac8120899b 0x13b61e681b10226))) (q (q (w 0x122624480ff091d 0x3fc2808181089d 0x11242b3847a891f 0xb4e169846489df) (w 0xefa276c1b909d9 0x14062418499061a 0x1404169830d08c9 0x6c2282c20f05a7)) (q (w 0x8fa0d8c1a70372 0x119411fc1a5054a 0x100c28281fd0a02 0xfaa282c2e90816) (w 0x8041c984230a26 0x542cb43eb8146 0xf6c20182fe8a1b 0x14861df848685ff)))) (q (q (q (w 0x2d41df853f0909 0xbfc0d683b7063a 0x102c20483e3061a 0x10c026846505d2) (w 0x5c00980c885ff 0x164c009c50d040e 0x28c1f5804d0086 0x10541c083670a0a)) (q (w 0xf1c20583db0806 0x14821f5c2e90812 0x140410781fd047e 0xfb211fc51705a6) (w 0x6bc08982a1063a 0x80410181230a26 0x28c00982ff0146 0xd9c1f5823f078e))) (q (q (w 0x102c20183db0812 0x8fe17484150702 0x108c0ef82a30aa9 0xa8608282010406) (w 0x76c17fc1e10595 0x5cc2a643eb874a 0x103417f81d087db 0xb2c0f082a285ff)) (q (w 0x27408e83bb043e 0xd9c17f855f0026 0xa840828409078e 0x102c201841107fa) (w 0xa8e17484150702 0x157c1dd811d0025 0xa8c0fe8523043a 0x41420483c706ce)))))))) (q (q (q (q (q (q (q (w 0x100c20883fd0542 0xba420a83810816 0x11fa151c23f0543 0x11fa206c30f09e6) (w 0xa742994423877e 0x113404d84070346 0xc1c16e82ad0872 0x101e211818f0842)) (q (w 0x1384203830f08b9 0xff4205840300d6 0xa8c11f82e90822 0x7940898322847f) (w 0x80c1c98123035e 0x742089c0a30402 0xf6c089855f035a 0x4c1c0840b0806))) (q (q (w 0xd9c20483c70146 0xeda0f2c2e9082a 0xc740f281fd0a26 0x4c089804d0086) (w 0xe041b3823f0146 0x102c1ed8403082a 0x44e1748409078e 0x81a01dc0610075)) (q (w 0xe9418e84ed00c2 0x80410181df076e 0x128c1e3840b0806 0x82c20484150702) (w 0x15c20f2c2e9021e 0xed211fc13b0166 0x9441b9832b02e2 0xa8e08783e309be)))) (q (q (q (w 0xa8c09a80c10331 0xdac0de82b1040e 0xa84120809d023a 0xf1c1b3838b073e) (w 0x69c1fb83ad0642 0x100c2af852303fa 0xc7420483b70816 0xe0425181e50086)) (q (w 0xba4087820b082a 0x8fe102823e826b 0x126a120c4890915 0x904230848f00ae) (w 0x137c06082c70a2e 0x5ac0b882b5023e 0xdcc19583b501ae 0x242060c3f7021e))) (q (q (w 0xacc0f882cb020e 0x2cc2bf825101e2 0x78409a823f0182 0x7f40d281a703b6) (w 0xfdc1a683b70a46 0x10c2af8317063a 0xe2c03581e50096 0xf441f1840b0806)) (q (w 0x128c20883fd0826 0x82c20484150702 0x24608982e9021e 0xc741db85230a35) (w 0x28c25880430abe 0x43c251820b0122 0x100c20a83810226 0x94a048c2e90816))))) (q (q (q (q (w 0x72a060c2db056e 0x21206bc1b9003e 0x21610385630386 0x7c0658017040d) (w 0xdb41d283570372 0x41428740018002 0x5c2068406802f 0x84416980df055a)) (q (w 0x83c109821b043a 0x100c1e883fd0402 0xba420584130822 0xd7c04240f180d6) (w 0x81a042c03706ae 0x41e007806502da 0x44e238818d08e5 0x41b68085020d))) (q (q (w 0xfac042c00f034e 0x2141d24107874e 0x41c0fe4085801e 0x11ec2a481050436) (w 0xc241868473055a 0xb740c883bf0842 0x3d4221413588e2 0x41a069c50101a6)) (q (w 0x88404580d3020a 0x7ec1e3808503b6 0x87400b82d2810b 0x2140fe820f0436) (w 0x10441fe813507a2 0x100c20483c70826 0xba420a83670816 0x5140f6843a802f)))) (q (q (q (w 0x26c18781a0810b 0x11fc0ab818f02fe 0x5c042c0850872 0x100c1e383fd026a) (w 0x102c204841106ce 0x5e01e82e9082a 0x26e239830f0225 0x244035801701e1)) (q (w 0x34e13c8238802f 0x322078c0610839 0x15a419180110016 0x3c0d885708017) (w 0x3d600a80ca8193 0x3d410341078162 0xd4400380630162 0x129c069847a800f))) (q (q (w 0x42a069c47708f2 0xd4c27d80f701b6 0x4c083858f022a 0xea406481b10416) (w 0x10541b3838b000e 0x3d60078409078e 0x163c08a83530201 0x6c41d4820b020e)) (q (w 0x10541b380070192 0x3de0078409078e 0x1332080c5090481 0x3ac15a4107822a) (w 0x78408082c30596 0xc8c0e881db034e 0x69401e841107fa 0xf1c007800707e2)))))) (q (q (q (q (q (w 0xba420a83670812 0x3ae05f8091002e 0x18c10380f701e9 0x10241e3809101d6) (w 0x3ae05f801705d2 0x15e239805708f1 0xddc1c885110655 0x39a07ac3a9075a)) (q (w 0x6f40d383cd0966 0x3c410380af01ea 0x1403080390ad2 0xe2c048805701d6) (w 0xba420483c7082a 0x882057c0bf002e 0x76c0d380250112 0x7ec20983d103a2))) (q (q (w 0xd3c065800b0ad6 0x10241e3832d062e 0x24400e838b0ad2 0x10541b3800f0166) (w 0x2bc05f801705d2 0x226255832e804b 0x2be2b4835b009d 0x2cc077808900ad)) (q (w 0xfd419a80af0113 0x86c108836d06d2 0x940fe820f0426 0xd9c1c5801d0122) (w 0xff42058403082a 0x2fc00b82e90822 0xfd4044800a804b 0x8441b680010a46)))) (q (q (q (w 0x80c10782130436 0xe2c04880250402 0x102c201841506ce 0x10441fe8409078e) (w 0x9605f801705d2 0x22c0e881db0441 0x226007856b0646 0x69c11081950b1d)) (q (w 0x4103813d03b6 0xea404480630162 0xe2c00e8091000e 0x10241e3841506ce) (w 0x5c174841307a2 0x3c0fd8025017e 0xddc1dc832a800f 0x6f40d380e681d7))) (q (q (w 0x81c0c380eb0752 0x14030803901e2 0xf1c20a838b000e 0x2fc00b82e90812) (w 0xb6c26c4007804a 0x3d608a835881d7 0xbd428581330655 0x2bc07bc0f501fa)) (q (w 0xdb419d82250aee 0x84c10e82110a46 0x74048800703fa 0xd9c1c5839f0812) (w 0x942058403082a 0x1e05f801705d2 0x8942bb80f70015 0x844291836d0002))))) (q (q (q (q (w 0x1c1008203043a 0xd9c1c5839f0122 0xf1c2058403082a 0x2fc00b82e90812) (w 0x71c1d14001804a 0x7f411080cb03b6 0xc5c109808b069e 0x742003c35b0ad6)) (q (w 0x80410182110016 0x2cc2b4832d000e 0xf1c1e880250002 0x104c1c583670806) (w 0xba420a840b0812 0x2fc00e8091002e 0x1e01b80648003 0x118a005c1bd040d))) (q (q (w 0x5e23084650182 0xb2a012c1ed0895 0x5fc0974065820a 0x244042809a8183) (w 0x80401e80bf003a 0x216174840b0806 0x1403081dd0015 0x163c074836e8017)) (q (w 0x81c08a813d013e 0x82c0588013016a 0xeac005831d00c6 0xd9c1c583b706da) (w 0x10241f183c7082a 0x4b42c0400b8a8a 0x88c20b80b3020e 0x6b4005409f87c6)))) (q (q (q (w 0x2c627181fd035e 0x2142a2840b0806 0x6fc04d40858002 0x24400e820f0426) (w 0x106204dc085017e 0x157415a82b101f2 0x27c02b84ab065e 0x148c1b6839107ea)) (q (w 0x84c10d821d0422 0x2fc042820f0122 0xf4420a838b0812 0x151420883fd0826) (w 0x772042c0010136 0x88c05a85190b0a 0xf6c20184150716 0x151420483e30816))) (q (q (w 0x7a417e409b8002 0x940c1807f0a4a 0x88c0f582d0813f 0x81c01c80bd0afa) (w 0x1e1b680070112 0x2d617a81770aad 0xcac19981190335 0x13c115808b016a)) (q (w 0xcdc00380050026 0x6bc0d683b706da 0x24410084e303fa 0xd9c1cf8001003a) (w 0xf1c2058403082a 0x104c1e8840907c6 0x1e04280bf05d2 0x940288093013d))))))) (q (q (q (q (q (q (w 0xab40b340138866 0x6441df8309061a 0x86c009847105ba 0x74003820f0426) (w 0xff400082270122 0x2fc04282e90822 0x100c0588000800f 0x4e00382e90816)) (q (w 0x40d781a90015 0x27e0098211000e 0x29605284bb06e9 0x61c11b80e302f9) (w 0x13c0e680f10186 0x3bc2a480a50016 0x15dc04f8203015e 0xcec1c683ef07ea))) (q (q (w 0x874108852306da 0x26c00982130436 0x400e8091000e 0x10541b3838b073e) (w 0xecc20583db0806 0xba420883fd0826 0x162a000c0bf010a 0x1ac21a40078642)) (q (w 0x16440e8400b8002 0x8040fe803f035a 0x100c1e3801383fe 0x82a00ec40b0812) (w 0x2162af806b821e 0xf4429781f10af1 0x8f2048c2e30826 0x36c17f409b8516)))) (q (q (q (w 0x1ac08f855f0ae6 0x10541c08001021e 0x10c171841107fa 0x4c0608056813f) (w 0x102c2048403078e 0x15a009c03d05d2 0x4c0aa82e9003a 0x1632009c00b0866)) (q (w 0x1ac205855f0806 0x4c024843905d2 0x4e26d830f031a 0xb1200ec1550255) (w 0xa7415680f307fa 0xbe418381a30822 0x6040c7809705d2 0x7423b84e509de))) (q (q (w 0xf421980450092 0x4c26d830f0016 0x760bf81268027 0x7202bc00108ad) (w 0x63c283409782be 0x29618784450302 0x1164052841f09c1 0x4e0098057012e)) (q (w 0x3d202bc2230465 0x4c22e4097848e 0x11c402484388027 0x1c42c4831c814b) (w 0x21421b803f00b6 0xf1c20a8347014a 0x18c27d405b8812 0x624078850b063a))))) (q (q (q (q (w 0xedc02d81d0815f 0x16e00781db043e 0x93a058c5630749 0xa5c28e40198032) (w 0xbd416840298052 0x61c05d8249016b 0x45c07885690312 0xcdc1ae804f000a)) (q (w 0x22c00783b706da 0x10bc0148490817b 0xa60d281ad034e 0x1c41918015040d) (w 0x306046803f0742 0x3240c4818701b1 0x10c103853b0276 0x65c04f40c3821e))) (q (q (w 0x21420883fd05fe 0xadc01a409f85c6 0x51c0054035859a 0x76c0e840c98292) (w 0x10541a380ad0182 0x7f40078409078e 0x136c171840b0806 0xcc40c4813c815b)) (q (w 0x13c2b583350036 0x36613e823c8197 0x4ec0c482490175 0x10ca05dc2050272) (w 0x2d2071c013015a 0x3c410380bb030e 0x13c2b780050072 0xeec06d83d6800b)))) (q (q (q (w 0xb3c08a84b50b06 0x10405780890416 0x423580050116 0xf6c20a838b0236) (w 0x104c1e88409078e 0xcdc1b684db001e 0x7f40d683b706ba 0x4c171840b0806)) (q (w 0x4aa057c0e300d2 0x56405ac4db007a 0x222057c0e3015e 0x654078813d0036) (w 0x87c05e81e10596 0x152c103846f0122 0x1a408d84470ade 0xf1c20a838b01c6))) (q (q (w 0xff420983d10812 0x100c0fe800f0822 0x4c26d82e30816 0x81a05dc00108da) (w 0x76c03183a50372 0x22c020852f0112 0x423580bb017b 0xf1c07180690236)) (q (w 0x3c20983d10812 0xb8c205840303fa 0x2ee057801309b6 0x121c225808b0121) (w 0x120c1bc809b0306 0x39c1d240db834a 0x11540c1837881cf 0x3a404d802881d3)))))) (q (q (q (q (q (w 0x88404781950596 0x61c07381db03c2 0xe2c01e803901e2 0xff420983d1082a) (w 0x81c0da81a50822 0x7f4007811b0ade 0xf1c26d840b0806 0x392014c2e30812)) (q (w 0x32c1108173032a 0x7840f180ab0252 0xd5408a813d03b6 0xce4105801b074a) (w 0xa402780890362 0x46c000856f040e 0xe2c01e841100d2 0xf4420483c7082a))) (q (q (w 0x100c0fe800f0826 0x56426d82e30816 0x2bc05d80db017a 0xf1c1e881fd001e) (w 0x1024209803d0806 0x4c17184db0816 0xa607180690236 0xa601480c90169)) (q (w 0x27c21e80ff0885 0x7440d681a7087e 0x2b41108437010a 0x69420983d100b6) (w 0x100c10080a503fa 0x11ea01cc2e90816 0xe2027c4430092 0xaaa01cc0130052)))) (q (q (q (w 0xc603f82fd0062 0xcdc1ae80850009 0x102c1db836d03a2 0x10241e384150716) (w 0xc3414b8034800b 0x10bc24c81f7021a 0x24c047809f005e 0x11b423b82210922)) (q (w 0x140d681db034e 0x104c1e8800100fa 0x8040fe800f034a 0x1a4174840b0806) (w 0x4c014803908b6 0x11e40da8284806b 0x18c0dd81ef040e 0x139c044852f005e))) (q (q (w 0x214045804108d2 0x40d681d1000a 0xf4420483e3078e 0x7f400781a50826) (w 0xba420584030402 0x4c01c80690052 0x11dc270845080b7 0x102c201803500b6)) (q (w 0xd6014845b05d2 0xac03580550185 0xb840b284690856 0xf1c20a838b0326) (w 0x23c041803d0812 0x4f400d856a80b7 0x11ec165819501e2 0x81c0da81cf03ee))))) (q (q (q (q (w 0x15bc216802f0522 0x119200dc06908ea 0x16c00d809f0136 0x69c0f08221011e) (w 0x403e800503b6 0x10241e384150716 0x10441fe841307a2 0x8040fe800f034a)) (q (w 0x1a4174840b0806 0x4c014803908b6 0x2c200dc035044e 0x2240ed80d300c6) (w 0x22c020852f0122 0x10600781a50892 0x113c04f80ff08a9 0x140ed81a70442))) (q (q (w 0x89c00d804109c2 0xf1c000845b006a 0x69420983d10812 0x100c10081fd001e) (w 0x4c01482e90816 0x109200dc03900d2 0x1092014c1310982 0xc342378035829e)) (q (w 0x2b42198001077e 0x24c04c84288073 0x106041852f03ea 0xcc015814f08ad) (w 0x2041848067007a 0x10416e80670322 0x10cc01c80290096 0x417080ad09b6)))) (q (q (q (w 0x1452009c01b0026 0x17c02380710b12 0x30200dc47f0876 0xb40674029808e) (w 0x254018843d0522 0x2421380f307fe 0x60c15e84190212 0x10e421883e1000a)) (q (w 0x2c255801b0052 0x86c109820f0002 0x10541a38211043a 0xf441d98409078e) (w 0xb8c20883fd0826 0x4c0fd803d0a46 0x261bc8456800b 0x14222803d0306))) (q (q (w 0x1600982130002 0x4da00dc06d0875 0x61c15a82e5012e 0xa741b882c3022a) (w 0x106417e80fb0206 0x10e421883e10306 0x83c255801b00da 0x102410e821b0426)) (q (w 0x104c1e884150716 0x148c171841107fa 0x4c108836d07ea 0x60c02880088037) (w 0x40098213088a 0x15ea002c0050036 0x1b421840098306 0x2c095803d0012))))))))) (q (q (q (q (q (q (q (w 0x2606480130426 0x4c4004818b0049 0x11640098213000a 0x2940368438800b) (w 0x5bc01d40098236 0x80c008831d01e2 0x1ac08780850246 0x10541c0838b0826)) (q (w 0x2e1a5840b0806 0x1400dc0490865 0x48c088829e804b 0xb24117822901f6) (w 0x10ec22180df0586 0xc24187830d055a 0x80c03683bf0322 0xf6c20184150702))) (q (q (w 0xb8c20883fd0816 0x2c004802505ba 0x84417183b70a46 0x1400982130436) (w 0x9c02f806e8013 0xedc005845a804b 0x84c17185230422 0x115a002c0050026)) (q (w 0x40048005006a 0x1609f845a8003 0x118a004c1ab0a81 0x13ac233400b8286) (w 0x4233401388b2 0xa60c88140804f 0x14c2015c02705b2 0x51c23e402d8506)))) (q (q (q (w 0xae000802b02a2 0x23429c81c50441 0x7cc257403180be 0xf2c037403389c6) (w 0xe141c48403068a 0xa94145823a8073 0x1060c1840e8077 0x8d42b1800d0add)) (q (w 0x100c1ed83c70406 0x6dc0e483b1075e 0xb5415d400d8446 0x84c04580328097) (w 0x126c229848d0067 0xfcc0e982a880b7 0x19e15684f680c7 0xf8c02d806d8496))) (q (q (w 0x117c0d48203077a 0xa0c269405b807a 0x10428f801d00b6 0x76230812b05aa) (w 0x16e0f382ab0a4d 0x9a03ec3df0469 0xa3c0d9401d803a 0x9c0258027003a)) (q (w 0x12e106854e803b 0x135a00ec01d004e 0x93203fc2d50616 0x1fa040c2af016e) (w 0x76013801d0532 0xc92041c18f0625 0x9a400683b10426 0x11ec23c83d903e6))))) (q (q (q (q (w 0xb54185851f005a 0xac238847509ce 0x7423b800108fa 0x34104854e801b) (w 0x7421b800108fa 0xae14784d4801b 0x74000847d001a 0x4025847c801b)) (q (w 0x3600e800d00d2 0x1352025c23103f9 0x423e800d0532 0x56c233400d803a) (w 0x3622c8001001a 0x12b200ec2990419 0x134403740898412 0xdec1bf83c7068a))) (q (q (w 0x24602f849f011f 0x24e14182990925 0x256110839d033d 0x43c27082a702f5) (w 0x2460248090812f 0x22204cc1510059 0xa3c176408982c2 0x83414784ce8137)) (q (w 0x224248409f887e 0x3841c740a5887e 0x80a055c13b01da 0x100c09182890022) (w 0xd241a740118986 0x5e40ba80a900f6 0x48c00180610636 0x43c26180110242)))) (q (q (q (w 0x7c42ba4003812e 0xdc40bc849e8023 0x148c0c381890986 0x14f425083650682) (w 0x21c1b24061811a 0xc2c013407b8426 0x25e18c8384810f 0xb2054c28305d5)) (q (w 0x22421c40ad82c2 0xaec24a40af8902 0x2bc14a82d90886 0x110404484928163) (w 0x2de0a884b6816b 0x12e20183db0095 0x88c0d485630792 0x12a415780b88177))) (q (q (w 0x2ec02583e504ba 0x1340db81a90446 0xec41f282be8173 0x6a411183fb0096) (w 0xf941af8018817b 0x12c02c805d0642 0x6a411180bb014e 0x660db80490a6e)) (q (w 0x26604c80350881 0x26421c80ad0909 0x54414184848133 0x1a410682ef05d6) (w 0x2660e082d50132 0xbbc01ac0350419 0x29e0e0815105b2 0x121c24180b90179)))))) (q (q (q (q (q (w 0xb540b0851f0136 0x6dc05f80a70872 0xa3c17540a78132 0x2dc00c82d50906) (w 0x2640538069041a 0x9c00680bf0382 0xa6401a4019810e 0x9c0578169016e)) (q (w 0x2da00cc019010e 0x1a400ec169003a 0x21c013801908b6 0x12c1f2806c8033) (w 0xd616a82230352 0xb60b0802d08c5 0xb4220820d0151 0x584219402d8382))) (q (q (w 0xb2025c09305da 0x12c013808705aa 0xb6013808705aa 0xb540b0809b08c1) (w 0x7040168035013e 0x117a016c087004e 0x9c01684330112 0x124030402d810e)) (q (w 0x64016803580be 0x87404b4019801a 0xc140c284a105be 0x131a016c04905aa) (w 0x802025c0a30352 0x8241754061898a 0x1202036c2d70502 0xbcc176820905b2)))) (q (q (q (w 0x22610682ea810f 0x12a049c20908bd 0xaa2025c4cb059e 0x4bc028821903ae) (w 0x9ec0ae81e705f6 0x20e041845c80a3 0x12e05181a90095 0xe4a016c05f0059)) (q (w 0xf141e0838107ba 0x9e0418026812f 0x1182041c08308cd 0x95c22b826f0a86) (w 0x26e28182f68133 0x89c22b8275002d 0x29e04c809b013f 0xbe22f802f01a1))) (q (q (w 0x95c05380a982be 0x29e04180270866 0x5a054c0a90865 0x9c053827304da) (w 0xfa406e40178106 0x9e0518387063e 0x412b80a908ad 0x5c041800104ca)) (q (w 0x20c1318000814f 0x119200bc017014e 0x413a80bf0132 0xe8c1a38072814f) (w 0x16417384dd082a 0x8b426e40a980ba 0x49a056c0010972 0x2ac16f40af82aa))))) (q (q (q (q (w 0x23c01c809109d2 0x119201cc10f00be 0x96c13384630a7e 0xf54024845b0072) (w 0x5c041800108b2 0xe405784568073 0x9201cc083014e 0xe0c1e3834509a2)) (q (w 0x9624f837b06fe 0x9422d814d09fd 0x5fc272845708b2 0x29c01c81730302) (w 0x5e1878083002e 0x1172012c2710095 0xa4c22f4017802e 0x9e013857e8073))) (q (q (w 0x15a025c315077d 0x58c26a405784be 0x20c04985288107 0x12c01c80170326) (w 0xa1c2a1403988ce 0x15a40c380788097 0x2841c5857f0a56 0x80403083c5013a)) (q (w 0x58a03cc0b3021e 0x942304083877e 0x9c405183c2804b 0xc5414e84610992) (w 0x47a047c31505f2 0x148c1c0807d059e 0x35c1be8323078a 0x28c0d483d30762)))) (q (q (q (w 0x1184021804d04e2 0x1164047802502e6 0x119c22b804b0072 0x11841358096804b) (w 0xa74293403988ca 0x117a01cc2010072 0x110a025c43300da 0x12a026c49500da)) (q (w 0x159421f407d8092 0x124424c806d020a 0xe7c1c081250146 0x80401c83c502e6) (w 0x126a01cc01700fa 0xa74119805704d6 0x28c03082cf0a4e 0x15e10083c107ba))) (q (q (w 0xb402b83bf0905 0x1860a982ee805b 0x1e416a82090906 0x15c2488497087e) (w 0x1182016c017005a 0xb40b981250146 0xb610083c50702 0x82402bc2d900c1)) (q (w 0x18624a8443090e 0x1841828185004d 0x82414d402785aa 0x116c0a98057010e) (w 0x43c059836080af 0x118c013801b00ae 0x16c0b98049002e 0x941078039005a))))))) (q (q (q (q (q (q (w 0x7540fc401b88c2 0x6c03182d707e6 0x6e1858457004a 0x135417582090105) (w 0x42013c28d05aa 0x1641a383cf0042 0xd941e2840300ba 0x64c01340218402)) (q (w 0xc2c00d845f002e 0x161400380c68037 0xd8c078832d0102 0xf1c1f1810707b6) (w 0xe541cb83990706 0x2cc11181050332 0xa7403383e6800f 0x1b423c82d50a4e))) (q (q (w 0xf8c20b8478805b 0x151c26a83950502 0x11a40c9843702c6 0x5cc016403988e2) (w 0x11e411180b3000e 0x11d4135803900da 0xab423d8017020a 0x14d40c282d509ee)) (q (w 0x9423483bf08e2 0x9c23b40078036 0x11d400b8193000e 0xc0a003c30b0036) (w 0xa74156852707da 0x100c20d819c8037 0x152420083f9073e 0x13dc29a82ad030a)))) (q (q (q (w 0x33400f8008804f 0x66410e811d03fa 0xe7c1b38403033a 0x262a4840107f2) (w 0x7cc13b82d5004d 0x2200fc017020a 0x13dc29a82ad030a 0x41400f804305aa)) (q (w 0x5c232827703e6 0x6c032400988ae 0xf041cf83fd0a92 0xb541858105078a) (w 0x9400484588037 0x2340104007800e 0x7e00384668013 0x860a58183024d))) (q (q (w 0x4c002807500a5 0x52c098811b0a9e 0xd92002c0070042 0x121c026805f011a) (w 0x5c25e820f0a5a 0x17c03d40138616 0x121c026802188aa 0x4e009830b0a5a)) (q (w 0xc2c0258009002d 0x9618584bd041e 0x10c404583290339 0xc140c281050012) (w 0xc2c00b82fb041e 0x129402f845a8013 0x5c2198173011a 0xb5c0ae80250012))))) (q (q (q (q (w 0x12fa004c017020a 0x8041e28305073e 0x104227808b0426 0x14c42a78281041a) (w 0x41418582d70012 0x2622b8013002e 0x6a4011808d0809 0xbac13f84990886)) (q (w 0xb5c25e820d041e 0x8422140138382 0x834175827f090e 0x70400b801305ae) (w 0x154423240138616 0x1182009c01302ba 0x9dc0f9801b09fa 0x832009c013002e))) (q (q (w 0x9ec27c84d502ba 0x70418580130037 0x17c29e40138012 0xcc2234021802e) (w 0x8421a815d0082 0xf141a3852d08de 0x11b2010c01709fa 0x11ac18580210036)) (q (w 0x1400481c10026 0x52c0144009800e 0xe0c278401385b2 0x5c29e833f060a) (w 0x118c059801b80be 0x8622d830b05aa 0x2400284570866 0x574049854e8047)))) (q (q (q (w 0x13f2011c0070046 0x7cc04a40258582 0x1114232808b020a 0x1112013c18302e6) (w 0x1440c180270426 0x57426a84610622 0x9400b830b0866 0x116c01084630166)) (q (w 0x24002802308ae 0x54422d4005800e 0x2614184d5000f 0xcf400e82990901) (w 0x6200ec0070616 0x2c405280b504b2 0xac1858069002e 0x140048007003a))) (q (q (w 0xc9c0da8254800f 0xb5c0038017011a 0x58421980050506 0x9140064009800a) (w 0xd423c82d50036 0xc2c00b808d064e 0x140b080090866 0x95c00c4007800e)) (q (w 0x2400384d48013 0x1fa003c017000a 0x1c006c0170012 0x2426a4007800a) (w 0xc2c0444019802e 0x6200dc1c105aa 0x1c00d801982c2 0x1400b8009000a)))))) (q (q (q (q (q (w 0xae40ec400588ce 0x85418582d50602 0x1112003c2170616 0x1c004c433008a) (w 0x240c1805a800f 0x152c0044007800e 0x7c009845a8037 0x1c406282c48027)) (q (w 0xe0c1a183fd027a 0x6741ca83990736 0x14d41808185055a 0x23418582d5020a) (w 0x5c00d846500be 0xc2c0c182f9053a 0x1c00980090866 0x4aa003c01f000a))) (q (q (w 0x1401e800702ba 0x1e2338457003e 0x14219804908b1 0x1c00680070032) (w 0x264000400588ce 0x9942374007800a 0x1c04d809f04c2 0x8f2003c0050002)) (q (w 0x96c23140098b0e 0x3ac23080050002 0x3401d8006801b 0x1c42c48570801b) (w 0x11c046805f0a72 0xf1c20a8347007e 0xe8a009c2e70812 0x5400981db04b6)))) (q (q (q (w 0x14e401880710442 0x401f808d00be 0x10241e38415068e 0x7f4007841307a2) (w 0xb9c20584030402 0x102c0358002801f 0x1182001c2e7015a 0x14000846504ce)) (q (w 0x69406c4015801a 0x54003800509ba 0x1bc04680a88033 0xf1c20a83470882) (w 0x100c10081df0812 0x6e26e82e70816 0x110c1d2808d00e5 0x642b0801b04c2))) (q (q (w 0x54113800d0002 0x8040ef8415068e 0x1374173840b0806 0x4200dc005002e) (w 0x10cc046805d008e 0x1dc0da84f5006e 0x104c1e88015000e 0x13c002801705ce)) (q (w 0x1242204011801a 0x13c130801108f2 0x3400280010036 0x95c2b0802e8023) (w 0x34003814f0002 0x98423c401b800a 0x154005401d88f6 0x1dc0da824309ea))))) (q (q (q (w 0x1c0a78015000a 0x15ca005c0110036 0xbc41da80d502ea 0x43c035808506e6) (w 0x1c05f804308b6 0x10541c08015044e 0x5c00582e70816 0x116400c8243000a)) (q (w 0x7f40d2823c8023 0x100c00082570a46 0xb9c2058003010a 0x442b0801d093a) (w 0x1400b80010016 0x540068007017e 0x5412b80088007 0x116a004c0050002))) (q (q (w 0x1c001803d0ab2 0x90c00984328017 0x3423282730016 0x1400b80090002) (w 0x460ac802e8017 0x3423282730016 0x1c002800104ae 0x1644291400b8006)) (q (w 0x110c007803f008e 0x4c220400f8936 0x42b0800f04c2 0xb9c20483c70022) (w 0x15640058561093a 0x95c00b8009007a 0xc00680050002 0xe))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok801348 : (runProg 5 (evenMask 217) (s801348,get4 s801348 0) p801348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  intro h28 h42 h43 h47 h48 h58 h59 h62 h64 h81 h112 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R u81 (R Z3962 u15 15) 81)
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u126 := (R u81 (R Z4014 u62 62) 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have good : Claims4 f s801348 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3832,(R u1 Z3 1)⟩,⟨(R (R u79 Z775 79) u111 111),Z2681,Z4053,(R (R u79 Z775 79) u111 111)⟩,⟨Z1195,(R u127 (R (R Z3258 u111 111) u125 125) 127),Z1195,Z1195⟩,⟨(R u126 Z1542 126),Z3570,(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩,⟨⟨Z155,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3872,Z155⟩,⟨Z897,(R (R Z2777 u53 53) u62 62),Z897,Z897⟩,⟨(R (R Z1311 u28 28) u58 58),Z3325,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨Z1655,Z3620,Z1655,Z1655⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z2593 u82 82) u122 122),Z3933,(R u42 Z466 42)⟩,⟨Z990,Z2863,Z990,Z990⟩,⟨(R (R Z1389 u83 83) u89 89),Z3433,(R (R Z1389 u83 83) u89 89),(R (R Z1389 u83 83) u89 89)⟩,⟨Z1818,Z3712,Z1818,Z1818⟩⟩,⟨⟨(R u43 Z528 43),Z2652,(R u81 Z4002 81),(R u43 Z528 43)⟩,⟨(R u21 Z1081 21),Z3052,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1440,Z3509,Z1440,Z1440⟩,⟨(R u37 Z1911 37),Z3783,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2269,Z3858,(R u1 Z37 1)⟩,⟨(R u48 Z792 48),Z2685,Z4067,(R u48 Z792 48)⟩,⟨Z1202,(R u127 (R (R Z3263 u111 111) u125 125) 127),Z1202,Z1202⟩,⟨Z1558,Z3578,Z1558,Z1558⟩⟩,⟨⟨Z184,Z2547,Z3896,Z184⟩,⟨(R Z906 u17 17),(R u126 Z2796 126),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R (R Z1337 u89 89) u122 122),Z3339,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R u42 Z1726 42),Z3644,(R u42 Z1726 42),(R u42 Z1726 42)⟩⟩,⟨⟨(R u42 Z475 42),Z2610,Z3944,(R u42 Z475 42)⟩,⟨(R Z1013 u28 28),(R Z2884 u64 64),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1423,Z3441,Z1423,Z1423⟩,⟨(R Z1839 u44 44),Z3718,(R Z1839 u44 44),(R Z1839 u44 44)⟩⟩,⟨⟨Z565,Z2659,Z4017,Z565⟩,⟨(R u21 Z1131 21),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u21 Z1449 21),Z3517,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u101 Z1941 101),Z3789,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u48 (R u42 Z2340 42) 48),Z3862,(R u1 Z45 1)⟩,⟨(R Z798 u15 15),Z2689,Z4106,(R Z798 u15 15)⟩,⟨(R u57 Z1242 57),(R u127 Z3295 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3612,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩⟩,⟨⟨Z288,(R Z2562 u58 58),Z3918,Z288⟩,⟨Z944,(R (R (R Z2827 u39 39) u53 53) u63 63),Z944,Z944⟩,⟨Z1341,Z3403,Z1341,Z1341⟩,⟨(R Z1735 u33 33),Z3653,(R Z1735 u33 33),(R Z1735 u33 33)⟩⟩,⟨⟨Z497,(R Z2619 u59 59),Z3953,Z497⟩,⟨(R (R Z1039 u82 82) u83 83),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1429,Z3489,Z1429,Z1429⟩,⟨(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u45 45) u53 53),Z3762,(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u45 45) u53 53),(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u45 45) u53 53)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z2663,Z4034,(R (R Z590 u28 28) u44 44)⟩,⟨(R u21 Z1144 21),(R Z3102 u122 122),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u21 Z1462 21),Z3525,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R u48 Z2025 48),Z3820,(R u48 Z2025 48),(R u48 Z2025 48)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z2377 u106 106) u112 112),Z3867,(R u1 Z103 1)⟩,⟨(R u79 Z808 79),Z2693,Z4144,(R u79 Z808 79)⟩,⟨(R Z1256 u17 17),Z3318,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R (R Z1628 u28 28) u64 64),Z3616,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z2588 u113 113) u122 122),Z3924,(R u1 Z414 1)⟩,⟨(R Z957 u17 17),(R u127 Z2840 127),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1364 u28 28) u59 59),Z3417,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R u43 Z1774 43),Z3668,(R u43 Z1774 43),(R u43 Z1774 43)⟩⟩,⟨⟨(R u43 Z516 43),Z2648,(R u81 Z3984 81),(R u43 Z516 43)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z3029 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1434,Z3496,Z1434,Z1434⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3774,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z614,Z2674,Z4043,Z614⟩,⟨Z1189,(R u126 (R (R Z3206 u122 122) u125 125) 126),Z1189,Z1189⟩,⟨Z1511,Z3560,Z1511,Z1511⟩,⟨(R (R (R (R Z2112 u73 73) u97 97) u106 106) u107 107),Z3827,(R (R (R (R Z2112 u73 73) u97 97) u106 106) u107 107),(R (R (R (R Z2112 u73 73) u97 97) u106 106) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3833,(R u1 Z5 1)⟩,⟨Z777,Z2682,Z4057,Z777⟩,⟨Z1197,(R u127 (R Z3259 u125 125) 127),Z1197,Z1197⟩,⟨(R u126 Z1545 126),Z3572,(R u126 Z1545 126),(R u126 Z1545 126)⟩⟩,⟨⟨Z161,(R u57 Z2490 57),Z3875,Z161⟩,⟨Z898,(R (R Z2778 u53 53) u62 62),Z898,Z898⟩,⟨(R (R Z1312 u28 28) u58 58),Z3327,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1656,Z3632,Z1656,Z1656⟩⟩,⟨⟨(R u42 Z469 42),Z2594,Z3936,(R u42 Z469 42)⟩,⟨Z992,(R Z2880 u64 64),Z992,Z992⟩,⟨(R (R Z1391 u83 83) u89 89),Z3434,(R (R Z1391 u83 83) u89 89),(R (R Z1391 u83 83) u89 89)⟩,⟨Z1822,Z3713,Z1822,Z1822⟩⟩,⟨⟨(R u43 Z532 43),Z2655,(R u81 Z4004 81),(R u43 Z532 43)⟩,⟨(R u21 Z1085 21),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1441,Z3510,Z1441,Z1441⟩,⟨(R u37 Z1912 37),Z3784,(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z2270 u106 106) u107 107) u112 112),Z3859,(R u1 Z39 1)⟩,⟨(R u48 Z793 48),Z2686,Z4071,(R u48 Z793 48)⟩,⟨Z1206,(R u127 (R u126 Z3291 126) 127),Z1206,Z1206⟩,⟨(R (R Z1577 u15 15) u63 63),Z3579,(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩⟩,⟨⟨Z185,Z2551,Z3900,Z185⟩,⟨(R Z907 u17 17),(R (R Z2802 u86 86) u117 117),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),Z3341,(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R (R Z1338 u82 82) u89 89) u122 122)⟩,⟨(R u42 Z1727 42),Z3645,(R u42 Z1727 42),(R u42 Z1727 42)⟩⟩,⟨⟨(R u42 Z478 42),(R Z2615 u59 59),Z3945,(R u42 Z478 42)⟩,⟨(R Z1014 u28 28),(R Z2885 u64 64),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1424,Z3449,Z1424,Z1424⟩,⟨(R Z1842 u44 44),Z3722,(R Z1842 u44 44),(R Z1842 u44 44)⟩⟩,⟨⟨Z566,Z2660,Z4018,Z566⟩,⟨(R u21 Z1133 21),(R Z3099 u122 122),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u21 Z1456 21),Z3521,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u101 Z1997 101),Z3810,(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u48 (R u42 Z2342 42) 48),Z3863,(R u1 Z90 1)⟩,⟨(R u79 Z804 79),Z2690,Z4107,(R u79 Z804 79)⟩,⟨(R u57 Z1245 57),(R u127 Z3297 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1606,Z3613,Z1606,Z1606⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),(R Z2563 u58 58),(R u81 Z3921 81),(R (R (R Z349 u67 67) u69 69) u87 87)⟩,⟨Z945,(R (R (R Z2830 u39 39) u53 53) u63 63),Z945,Z945⟩,⟨Z1352,Z3408,Z1352,Z1352⟩,⟨(R (R (R Z1760 u66 66) u97 97) u106 106),Z3658,(R (R (R Z1760 u66 66) u97 97) u106 106),(R (R (R Z1760 u66 66) u97 97) u106 106)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),(R (R Z2642 u83 83) u113 113),Z3954,(R (R (R Z507 u66 66) u73 73) u106 106)⟩,⟨(R u21 Z1044 21),(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u125 125),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1430,Z3491,Z1430,Z1430⟩,⟨(R u101 Z1889 101),Z3763,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z2664,Z4035,(R (R Z591 u28 28) u44 44)⟩,⟨Z1182,(R Z3104 u122 122),Z1182,Z1182⟩,⟨Z1500,Z3531,Z1500,Z1500⟩,⟨(R u48 Z2028 48),Z3823,(R u48 Z2028 48),(R u48 Z2028 48)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u48 (R u47 Z2437 47) 48),Z3868,(R u1 Z104 1)⟩,⟨(R u79 Z809 79),Z2696,Z4150,(R u79 Z809 79)⟩,⟨Z1288,Z3319,Z1288,Z1288⟩,⟨(R (R Z1629 u28 28) u64 64),Z3617,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨(R Z429 u41 41),(R (R (R Z2589 u82 82) u113 113) u122 122),Z3925,(R Z429 u41 41)⟩,⟨(R Z959 u17 17),(R (R Z2855 u87 87) u117 117),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R (R Z1365 u28 28) u59 59),Z3420,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R u43 Z1785 43),Z3670,(R u43 Z1785 43),(R u43 Z1785 43)⟩⟩,⟨⟨Z520,Z2649,(R u81 Z3986 81),Z520⟩,⟨(R u21 Z1077 21),(R u127 (R u121 Z3036 121) 127),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1435,Z3500,Z1435,Z1435⟩,⟨(R u37 Z1906 37),Z3776,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R (R (R Z642 u5 5) u15 15) u45 45),Z2675,Z4046,(R (R (R Z642 u5 5) u15 15) u45 45)⟩,⟨Z1191,(R u126 (R (R Z3207 u122 122) u125 125) 126),Z1191,Z1191⟩,⟨Z1512,Z3563,Z1512,Z1512⟩,⟨(R u42 Z2135 42),Z3828,(R u42 Z2135 42),(R u42 Z2135 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u47 (R u43 Z2188 43) 47),Z3835,(R u1 Z9 1)⟩,⟨Z788,Z2683,Z4058,Z788⟩,⟨Z1200,(R u127 (R (R Z3260 u111 111) u125 125) 127),Z1200,Z1200⟩,⟨Z1553,Z3574,Z1553,Z1553⟩⟩,⟨⟨Z163,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3881,Z163⟩,⟨Z899,(R u126 Z2790 126),Z899,Z899⟩,⟨(R (R Z1314 u28 28) u58 58),Z3328,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1712,Z3635,Z1712,Z1712⟩⟩,⟨⟨(R u42 Z472 42),Z2604,(R u81 Z3942 81),(R u42 Z472 42)⟩,⟨Z999,(R Z2881 u64 64),Z999,Z999⟩,⟨Z1421,Z3437,Z1421,Z1421⟩,⟨Z1825,Z3715,Z1825,Z1825⟩⟩,⟨⟨(R Z533 u15 15),Z2656,(R u81 Z4010 81),(R Z533 u15 15)⟩,⟨Z1102,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z1102,Z1102⟩,⟨Z1442,Z3512,Z1442,Z1442⟩,⟨(R u37 Z1913 37),Z3786,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z2271 u106 106) u107 107) u112 112),Z3860,(R u1 Z43 1)⟩,⟨(R u48 Z796 48),Z2687,Z4072,(R u48 Z796 48)⟩,⟨Z1227,(R u127 (R u126 Z3292 126) 127),Z1227,Z1227⟩,⟨(R u127 Z1586 127),Z3604,(R u127 Z1586 127),(R u127 Z1586 127)⟩⟩,⟨⟨Z186,Z2557,Z3901,Z186⟩,⟨(R Z908 u17 17),Z2806,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z3351,(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨(R u42 Z1729 42),Z3651,(R u42 Z1729 42),(R u42 Z1729 42)⟩⟩,⟨⟨(R u42 Z479 42),(R Z2616 u59 59),Z3946,(R u42 Z479 42)⟩,⟨(R Z1015 u28 28),Z2910,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1425,Z3469,Z1425,Z1425⟩,⟨(R Z1844 u44 44),Z3756,(R Z1844 u44 44),(R Z1844 u44 44)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z2661,Z4026,(R (R Z588 u28 28) u44 44)⟩,⟨(R u21 Z1140 21),(R Z3100 u122 122),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u21 Z1458 21),Z3522,(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R u101 Z2000 101),Z3813,(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u126 Z2365 126),Z3864,(R u1 Z92 1)⟩,⟨(R u79 Z805 79),Z2691,Z4110,(R u79 Z805 79)⟩,⟨(R u57 Z1248 57),(R u126 Z3301 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1614,Z3614,Z1614,Z1614⟩⟩,⟨⟨Z404,(R Z2565 u58 58),Z3922,Z404⟩,⟨Z946,(R (R (R Z2832 u39 39) u53 53) u63 63),Z946,Z946⟩,⟨Z1358,Z3412,Z1358,Z1358⟩,⟨Z1765,Z3661,Z1765,Z1765⟩⟩,⟨⟨Z512,(R (R Z2644 u83 83) u113 113),Z3957,Z512⟩,⟨(R u21 Z1046 21),(R u127 (R u121 Z3026 121) 127),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1431,Z3493,Z1431,Z1431⟩,⟨(R u101 Z1891 101),Z3767,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z595,Z2665,Z4038,Z595⟩,⟨Z1187,(R (R (R (R Z3129 u45 45) u53 53) u62 62) u63 63),Z1187,Z1187⟩,⟨Z1501,Z3545,Z1501,Z1501⟩,⟨(R u48 Z2031 48),Z3824,(R u48 Z2031 48),(R u48 Z2031 48)⟩⟩⟩,⟨⟨⟨Z149,(R u48 (R u47 Z2439 47) 48),Z3870,Z149⟩,⟨Z894,Z2753,Z894,Z894⟩,⟨Z1305,Z3321,Z1305,Z1305⟩,⟨(R (R Z1631 u28 28) u64 64),Z3618,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨Z459,(R (R (R Z2591 u82 82) u113 113) u122 122),Z3928,Z459⟩,⟨(R Z962 u17 17),Z2859,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R Z1366 u28 28) u59 59),Z3424,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R (R Z1788 u33 33) u39 39),Z3707,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩⟩,⟨⟨(R u43 Z521 43),Z2650,(R u81 Z3988 81),(R u43 Z521 43)⟩,⟨(R u21 Z1078 21),(R u127 (R u121 Z3038 121) 127),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1436,Z3501,Z1436,Z1436⟩,⟨(R u37 Z1907 37),Z3780,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z671,Z2677,Z4047,Z671⟩,⟨Z1193,(R u126 (R (R Z3209 u122 122) u125 125) 126),Z1193,Z1193⟩,⟨(R Z1525 u62 62),Z3564,(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3829,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3854,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u48 Z790 48),Z2684,Z4061,(R u48 Z790 48)⟩,⟨Z1201,(R u127 (R (R Z3261 u111 111) u125 125) 127),Z1201,Z1201⟩,⟨Z1554,Z3577,Z1554,Z1554⟩⟩,⟨⟨Z164,Z2541,Z3895,Z164⟩,⟨Z903,(R u126 Z2793 126),Z903,Z903⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),Z3331,(R (R (R Z1336 u82 82) u89 89) u122 122),(R (R (R Z1336 u82 82) u89 89) u122 122)⟩,⟨(R u42 Z1723 42),Z3641,(R u42 Z1723 42),(R u42 Z1723 42)⟩⟩,⟨⟨(R u42 Z474 42),Z2607,Z3943,(R u42 Z474 42)⟩,⟨(R Z1011 u28 28),Z2882,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1422,Z3439,Z1422,Z1422⟩,⟨Z1831,Z3716,Z1831,Z1831⟩⟩,⟨⟨(R u79 Z544 79),Z2658,(R u81 Z4012 81),(R u79 Z544 79)⟩,⟨(R u21 Z1130 21),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1444,Z3515,Z1444,Z1444⟩,⟨(R u101 Z1939 101),Z3787,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2329,Z3861,(R u1 Z44 1)⟩,⟨(R u48 Z797 48),Z2688,Z4075,(R u48 Z797 48)⟩,⟨(R u57 Z1239 57),(R u127 (R u126 Z3294 126) 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z3610,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩⟩,⟨⟨Z187,Z2560,Z3910,Z187⟩,⟨Z941,Z2813,Z941,Z941⟩,⟨(R (R Z1340 u82 82) u122 122),Z3359,(R (R Z1340 u82 82) u122 122),(R (R Z1340 u82 82) u122 122)⟩,⟨(R u42 Z1732 42),Z3652,(R u42 Z1732 42),(R u42 Z1732 42)⟩⟩,⟨⟨Z480,(R Z2618 u59 59),Z3949,Z480⟩,⟨(R (R Z1038 u82 82) u83 83),(R u57 Z2927 57),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1428,Z3488,Z1428,Z1428⟩,⟨Z1867,Z3759,Z1867,Z1867⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z2662,Z4030,(R (R Z589 u28 28) u44 44)⟩,⟨(R u21 Z1142 21),(R Z3101 u122 122),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u21 Z1461 21),Z3524,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2011,Z3816,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u126 Z2375 126),Z3866,(R u1 Z102 1)⟩,⟨(R u79 Z806 79),Z2692,Z4141,(R u79 Z806 79)⟩,⟨(R u57 Z1251 57),Z3317,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1620,Z3615,Z1620,Z1620⟩⟩,⟨⟨(R u1 Z408 1),(R Z2567 u58 58),Z3923,(R u1 Z408 1)⟩,⟨Z954,(R u127 Z2837 127),Z954,Z954⟩,⟨(R (R Z1363 u28 28) u59 59),Z3415,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R u43 Z1773 43),Z3665,(R u43 Z1773 43),(R u43 Z1773 43)⟩⟩,⟨⟨Z515,Z2647,(R u81 Z3982 81),Z515⟩,⟨(R u21 Z1050 21),(R u121 Z3027 121),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1432,Z3495,Z1432,Z1432⟩,⟨(R u101 Z1895 101),Z3773,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z612,Z2666,Z4042,Z612⟩,⟨Z1188,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z1188,Z1188⟩,⟨Z1503,Z3557,Z1503,Z1503⟩,⟨Z2056,Z3825,Z2056,Z2056⟩⟩⟩,⟨⟨⟨Z151,(R u48 (R u47 Z2444 47) 48),Z3871,Z151⟩,⟨Z896,Z2766,Z896,Z896⟩,⟨(R (R Z1310 u28 28) u58 58),Z3322,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R (R Z1632 u28 28) u64 64),Z3619,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩,⟨⟨(R u42 Z463 42),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3932,(R u42 Z463 42)⟩,⟨Z989,Z2862,Z989,Z989⟩,⟨(R (R Z1388 u83 83) u89 89),Z3432,(R (R Z1388 u83 83) u89 89),(R (R Z1388 u83 83) u89 89)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u107 107),Z3708,(R (R (R Z1817 u67 67) u97 97) u107 107),(R (R (R Z1817 u67 67) u97 97) u107 107)⟩⟩,⟨⟨(R u43 Z522 43),Z2651,(R u81 Z3994 81),(R u43 Z522 43)⟩,⟨(R u21 Z1080 21),(R u121 Z3040 121),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1437,Z3505,Z1437,Z1437⟩,⟨(R u37 Z1910 37),Z3782,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z723,Z2678,Z4050,Z723⟩,⟨Z1194,(R u126 (R Z3210 u122 122) 126),Z1194,Z1194⟩,⟨(R u126 Z1539 126),Z3569,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3830,(R (R u42 (R Z2139 u41 41) 42) u44 44),(R (R u42 (R Z2139 u41 41) 42) u44 44)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p801348 ok801348)
