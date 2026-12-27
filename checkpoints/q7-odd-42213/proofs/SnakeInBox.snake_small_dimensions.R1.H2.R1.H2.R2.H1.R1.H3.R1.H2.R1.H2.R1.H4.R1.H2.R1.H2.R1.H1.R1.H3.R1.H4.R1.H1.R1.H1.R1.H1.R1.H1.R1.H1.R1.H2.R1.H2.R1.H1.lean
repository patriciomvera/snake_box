import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2569962 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490121) (lf 155653) (lf 155653)) (lf 55528894341157) (lf 97926090784102505085681668) (lf 1062977070777794724)) (node (node (lf 84122371432581) (lf 3449251) (lf 84122371432581) (lf 84122371432581)) (lf 4094009381) (lf 6241787981) (lf 13503584176538449985582)) (node (node (lf 6641530511650192507012) (lf 16912924726) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661720085) (lf 1531274456545771540) (lf 1720444884831944766)) (node (lf 85837127663781805736280084) (lf 139101174472885) (lf 139103322218715) (lf 3162395))) (node (node (node (lf 4630683653) (lf 3539285) (lf 4630683653) (lf 4630683653)) (lf 30239724199943) (lf 56630687948871) (lf 1908841)) (node (node (lf 112710479126669) (lf 126453501706256) (lf 112710479126669) (lf 112710479126669)) (lf 7449485359) (lf 1695823) (lf 17248936113)) (node (node (lf 10268893319) (lf 123158724870216) (lf 10268893319) (lf 10268893319)) (lf 101717107859607) (lf 122060287959190) (lf 141304358969537)) (node (lf 10403111055) (lf 106115691405495) (lf 53332690034775) (lf 3408169))) (node (node (node (lf 2617434119) (lf 3440993) (lf 2617434119) (lf 2617434119)) (lf 8486322024707295297670) (lf 57729259987013) (lf 136904835915945)) (node (node (lf 7674566190327676371080) (lf 139648178307096) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416622121) (lf 1712209) (lf 811059)) (node (node (lf 1261025489527685140) (lf 16644833376) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136901614280857) (lf 119311307448473) (lf 3195139)) (node (lf 53328528744465) (lf 9371810785588751548590) (lf 140202699612375) (lf 3424565))) (node (node (node (lf 40133852209159) (lf 3228009) (lf 40133852209159) (lf 40133852209159)) (lf 8560081976655523119240) (lf 8560262142083443769540) (lf 1958123)) (node (node (lf 46732801122323) (lf 2064419) (lf 46732801122323) (lf 46732801122323)) (lf 97318390276241) (lf 123709085556881) (lf 1153058409375531192)) (node (node (lf 1269787) (lf 2064632) (lf 1269787) (lf 1269787)) (lf 12819341499) (lf 6376087579) (lf 3178765)) (node (lf 106113677893777) (lf 9445602264933595545760) (lf 1585320401323032608) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 1597573) (lf 1597573)) (lf 95119098552453) (lf 112713432342661) (lf 13208364209916567371814)) (node (node (lf 110511187370117) (lf 3309947) (lf 110511187370117) (lf 110511187370117)) (lf 11879686309) (lf 7315497029) (lf 17114718415)) (node (node (lf 47830433718291) (lf 125357211287616) (lf 47830433718291) (lf 47830433718291)) (lf 1387137825643986964) (lf 121510330671253) (lf 140754603065566)) (node (lf 121506572230797) (lf 103915996946589) (lf 139103053766813) (lf 3375389))) (node (node (node (lf 11074084997) (lf 3473751) (lf 11074084997) (lf 11074084997)) (lf 88859811084653856798556166) (lf 118211393167559) (lf 57731139051561)) (node (node (lf 1171471) (lf 92369177608216) (lf 1171471) (lf 1171471)) (lf 91277957943850287122137102) (lf 6375989319) (lf 17248919729)) (node (node (lf 118207768879239) (lf 123159530176596) (lf 118207768879239) (lf 118207768879239)) (lf 101167352037526) (lf 123709622509781) (lf 17249050873)) (node (lf 999887088542466190) (lf 12953575607) (lf 69825498701903) (lf 3522857))) (node (node (node (lf 9597689991) (lf 3375461) (lf 9597689991) (lf 9597689991)) (lf 57727649128457) (lf 57729796874309) (lf 15638241449)) (node (node (lf 1204243) (lf 123155772080156) (lf 1204243) (lf 1204243)) (lf 26941055115281) (lf 53331750395921) (lf 2040037)) (node (node (lf 84122774184073) (lf 15301697636) (lf 84122774184073) (lf 84122774184073)) (lf 136901614182553) (lf 136904298930329) (lf 3293443)) (node (lf 10805813393) (lf 11806208975238779502624) (lf 14967038159) (lf 3359031))) (node (node (node (lf 40133852209157) (lf 3244397) (lf 40133852209157) (lf 40133852209157)) (lf 385069) (lf 8560262142083443769480) (lf 15906676941)) (node (node (lf 46730922074117) (lf 16644374568) (lf 46730922074117) (lf 46730922074117)) (lf 11879686289) (lf 14027399313) (lf 13946306040904549089338)) (node (lf 1270064576834265106) (lf 35738222026805) (lf 14832853147) (lf 3391763)) (node (lf 123708011454617) (lf 565315) (lf 9445746397716005191840) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (lf 8412526040113556504708) (lf 7822338331541218279556) (lf 128108608413863)) (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (lf 11611185293) (lf 14027432133) (lf 131407143362735)) (node (node (lf 47832446984211) (lf 139650862661696) (lf 47832446984211) (lf 47832446984211)) (lf 34638307581975) (lf 1540282755446358086) (lf 1153061708313116862)) (node (lf 8117414157133615939732) (lf 35738356244535) (lf 139103322218701) (lf 3178789))) (node (node (node (lf 13221601413) (lf 3178845) (lf 13221601413) (lf 13221601413)) (lf 100616656707719) (lf 127007083520135) (lf 1621353596925313064)) (node (node (lf 13892722831) (lf 109961363914776) (lf 13892722831) (lf 13892722831)) (lf 12819226791) (lf 14966989007) (lf 1071986469257216176)) (node (node (lf 118209782145171) (lf 16913170516) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719529) (lf 136904298930391) (lf 17249050817)) (node (lf 1318945) (lf 17114341567) (lf 123710025195735) (lf 3260715))) (node (node (node (lf 11208351879) (lf 3539301) (lf 11208351879) (lf 11208351879)) (lf 10920940892388331929608) (lf 12101424440460528091144) (lf 16712016041)) (node (node (lf 82814444134824463330082835) (lf 16912711708) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11215908654132681342992) (lf 14027448521) (lf 2072789)) (node (node (lf 119309428007061) (lf 16644882534) (lf 119309428007061) (lf 119309428007061)) (lf 9150449853405299277976) (lf 9150593986187843240088) (lf 3416479)) (node (lf 12953329817) (lf 1441187619047604256) (lf 1843297) (lf 3506487))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 40134926082057) (lf 40134926082057)) (lf 1433773) (lf 745551) (lf 15906480301)) (node (node (lf 46732801187861) (lf 16912908340) (lf 46732801187861) (lf 46732801187861)) (lf 12953460881) (lf 6107603027) (lf 16980484317)) (node (lf 102814874558611) (lf 33538661785629) (lf 53332555817045) (lf 3293463)) (node (lf 1351843) (lf 1630403) (lf 6913040483) (lf 3293509)))) (node (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (lf 56628003282983) (lf 56630151028807) (lf 1071984270166769830)) (node (node (lf 42333143965709) (lf 3539327) (lf 42333143965709) (lf 42333143965709)) (lf 8707709976289488437388) (lf 15906480325) (lf 16040960177)) (node (node (lf 10256777044238822162438) (lf 2031811) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1396149973036613654) (lf 122610110881991) (lf 141304359002337)) (node (lf 10805797015) (lf 69823350956079) (lf 121510330736797) (lf 3227943))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (lf 127005338427527) (lf 8486430125394151096454) (lf 16712016103)) (node (node (lf 44531361882121) (lf 125354526933016) (lf 44531361882121) (lf 44531361882121)) (lf 16040583343) (lf 16040714439) (lf 1007715)) (node (node (lf 118209782145159) (lf 16644751446) (lf 118209782145159) (lf 118209782145159)) (lf 136901614297257) (lf 136903762043033) (lf 141303956119745)) (node (lf 35736342732817) (lf 12819292335) (lf 140202833862871) (lf 3178801))) (node (node (node (lf 13356032135) (lf 3457383) (lf 13356032135) (lf 13356032135)) (lf 101716168319113) (lf 119310502125765) (lf 909419)) (node (node (lf 84672462880915) (lf 14362632278) (lf 84672462880915) (lf 84672462880915)) (lf 106114751783057) (lf 123709085556937) (lf 17249018073)) (node (node (lf 7969822190145161576596) (lf 2031851) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8254890043) (lf 6376104027) (lf 3383707)) (node (lf 15101075617) (lf 106115557105825) (lf 1585320401457348688) (lf 3277117))) (node (node (node (lf 110510650499207) (lf 3359091) (lf 110510650499207) (lf 110510650499207)) (lf 3288703013) (lf 1794255) (lf 69826438291535)) (node (node (lf 86321931657349) (lf 123157516910646) (lf 86321931657349) (lf 86321931657349)) (lf 3959873587) (lf 6107586579) (lf 2089087)) (node (lf 981886983818403986) (lf 139101174472891) (lf 53332555702301) (lf 3424537)) (node (lf 55528357437477) (lf 46734143692805) (lf 13134568226422340206660) (lf 3375433))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528357404677) (lf 97926681079912863791333380) (lf 1892455)) (node (node (lf 92918464454789) (lf 3187075) (lf 92918464454789) (lf 92918464454789)) (lf 7315234853) (lf 7315529805) (lf 17114718439)) (node (node (lf 7822230220957683957892) (lf 109964048269376) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464594523139899412) (lf 1531270608053633044) (lf 1720444884026638398)) (node (lf 85837127663781805736230924) (lf 106115557073053) (lf 123709890977949) (lf 3195163))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (lf 56628540203047) (lf 56630687883271) (lf 57731273498697)) (node (node (lf 112710479093893) (lf 16644177936) (lf 112710479093893) (lf 112710479093893)) (lf 4228243495) (lf 5436465223) (lf 17248919785)) (node (node (lf 12282175639) (lf 126457259802696) (lf 12282175639) (lf 12282175639)) (lf 855785096552431766) (lf 118761685827734) (lf 17249067233)) (node (lf 14966546583) (lf 12953575611) (lf 69825498701915) (lf 3424553))) (node (node (node (lf 4764917767) (lf 3490145) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 40136939708425) (lf 128108608430249)) (node (node (lf 7674638256168252850316) (lf 98966515908636) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941189333009) (lf 53331750412361) (lf 679987)) (node (node (lf 1261021641035644936) (lf 16913268832) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115288604825) (lf 136903762026649) (lf 3227907)) (node (lf 53330676293657) (lf 1581121) (lf 14967070935) (lf 3473717))) (node (node (node (lf 40134925950983) (lf 3309929) (lf 40134925950983) (lf 40134925950983)) (lf 8560118005452542083208) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 29139004497941) (lf 2064547) (lf 29139004497941) (lf 29139004497941)) (lf 11879686313) (lf 14027432081) (lf 8523833435)) (node (node (lf 1270046982634954770) (lf 17047683198) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 12819325083) (lf 8255135771) (lf 3244301)) (node (lf 123705863938193) (lf 9445602264933595480224) (lf 123710025212113) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 117111478853765) (lf 13208337187768711561254)) (node (node (lf 110512261111941) (lf 3342715) (lf 110512261111941) (lf 110512261111941)) (lf 12685025453) (lf 5167947789) (lf 17114718383)) (node (node (lf 30238247673863) (lf 126456722931776) (lf 30238247673863) (lf 30238247673863)) (lf 11363464594523139899412) (lf 990910679573102740) (lf 140754603065534)) (node (lf 121506840682645) (lf 139100905906333) (lf 123709890928845) (lf 3440925))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (lf 88859811120685952352403462) (lf 127007486189767) (lf 1621353597059760200)) (node (node (lf 1216014781417381894) (lf 98966247473176) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 11879702695) (lf 7449731143) (lf 17248690353)) (node (node (lf 118209782161559) (lf 125358553464916) (lf 118209782161559) (lf 118209782161559)) (lf 104465886920854) (lf 136903762043093) (lf 141304224751841)) (node (lf 999903581619568790) (lf 140200686117047) (lf 69825364451415) (lf 3162411))) (node (node (node (lf 10134560903) (lf 3391845) (lf 10134560903) (lf 10134560903)) (lf 10920688686960707141640) (lf 44535120437257) (lf 136904835899593)) (node (node (lf 1543675923) (lf 125354795368476) (lf 1543675923) (lf 1543675923)) (lf 35737416605713) (lf 53331750363153) (lf 2040021)) (node (node (lf 101715631349911) (lf 16644866148) (lf 101715631349911) (lf 101715631349911)) (lf 7084382990303170461848) (lf 136903761928345) (lf 3318163)) (node (lf 12953329821) (lf 1441187619047702576) (lf 17114587351) (lf 3408183))) (node (node (node (lf 22541666230281) (lf 3309933) (lf 22541666230281) (lf 22541666230281)) (lf 483373) (lf 8560262142083443753096) (lf 15906676909)) (node (node (lf 46732801155093) (lf 16912810024) (lf 46732801155093) (lf 46732801155093)) (lf 106114751733905) (lf 15101206673) (lf 17249050845)) (node (lf 10537361555) (lf 33539064504349) (lf 14967070875) (lf 3522835)) (node (lf 123708011454609) (lf 581699) (lf 9445746397716005126304) (lf 3178821)))) (node (node (node (node (lf 873787397950718084) (lf 3211601) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 8412670172895966150788) (lf 131407143297191)) (node (node (lf 110512261243017) (lf 3408255) (lf 110512261243017) (lf 110512261243017)) (lf 15906218149) (lf 14832771277) (lf 9372022478413690945710)) (node (node (lf 47832446984199) (lf 14227767363) (lf 47832446984199) (lf 47832446984199)) (lf 1396149973036711974) (lf 1540282755446358038) (lf 140203706269886)) (node (lf 8117414157133615939724) (lf 69823350956091) (lf 123709890863261) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3277149) (lf 11074183301) (lf 11074183301)) (lf 127005875314855) (lf 127008023109831) (lf 15638257893)) (node (node (lf 13892968591) (lf 116558433779736) (lf 13892968591) (lf 13892968591)) (lf 11745419407) (lf 16040730831) (lf 1153052362329948336)) (node (node (lf 12282159239) (lf 139652204838996) (lf 12282159239) (lf 12282159239)) (lf 106115288719513) (lf 123709622509721) (lf 141304224555201)) (node (lf 18143888220177) (lf 12819325111) (lf 140202833862875) (lf 3309867))) (node (node (node (lf 13355835527) (lf 3359079) (lf 13355835527) (lf 13355835527)) (lf 10920940892388331913224) (lf 12101532526851584983048) (lf 15638012073)) (node (node (lf 10134659219) (lf 12215148598) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 15101206735) (lf 2072757)) (node (node (lf 119309428007049) (lf 16913317990) (lf 119309428007049) (lf 119309428007049)) (lf 1531963) (lf 9150562459341049888920) (lf 3449251)) (node (lf 15100813465) (lf 1441187618913386528) (lf 53332690051153) (lf 3522871))) (node (node (node (lf 79791760533807327459983364) (lf 3309935) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1532079) (lf 12175328519692063703106) (lf 139104127393965)) (node (node (lf 46732801122309) (lf 105565330604086) (lf 46732801122309) (lf 46732801122309)) (lf 3691421747) (lf 5704933395) (lf 16980484285)) (node (lf 120407060603027) (lf 11658630518499585654812) (lf 51133398294557) (lf 3326231)) (node (lf 1368227) (lf 1613893) (lf 1876069) (lf 3211591)))) (node (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (lf 30239321546759) (lf 56630687899719) (lf 127558852591782)) (node (node (lf 9887797121270329483268) (lf 83572547584016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433647) (lf 13758931085) (lf 17248936169)) (node (node (lf 10268893331) (lf 2064451) (lf 10268893331) (lf 10268893331)) (lf 11437260579116744491030) (lf 119311441649815) (lf 141304359002305)) (node (lf 14966595739) (lf 69823216705591) (lf 139103053652125) (lf 3309863))) (node (node (node (lf 1543577607) (lf 3342687) (lf 1543577607) (lf 1543577607)) (lf 127005875298439) (lf 8486466157489704943750) (lf 15638257865)) (node (node (lf 44533509398537) (lf 126454038577176) (lf 44533509398537) (lf 44533509398537)) (lf 16040452239) (lf 13893165199) (lf 1007699)) (node (node (lf 7896026202252887867526) (lf 16913186902) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 136901614297241) (lf 123709622493385) (lf 17248821441)) (node (lf 53328528777233) (lf 140200551833775) (lf 15101321431) (lf 3211569))) (node (node (node (lf 1122313) (lf 3506535) (lf 1122313) (lf 1122313)) (lf 101716705222793) (lf 119311039013063) (lf 876643)) (node (node (lf 1220629) (lf 15302156388) (lf 1220629) (lf 1220629)) (lf 12953460911) (lf 14027432137) (lf 17249018041)) (node (node (lf 7969822186296669536392) (lf 2064491) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228341787) (lf 8255152219) (lf 3457287)) (node (lf 88521223381137) (lf 141300197728433) (lf 12986944728738600452128) (lf 3277119))) (node (node (node (lf 92919001325703) (lf 3391859) (lf 92919001325703) (lf 92919001325703)) (lf 4094042157) (lf 1053962173398220994) (lf 69826438291503)) (node (node (lf 117108525703317) (lf 125356540198966) (lf 117108525703317) (lf 117108525703317)) (lf 3691405331) (lf 1744981) (lf 69826438225983)) (node (lf 1286173) (lf 103916399665309) (lf 51132995575837) (lf 3473689)) (node (lf 29139809902597) (lf 55530236715013) (lf 13134568226422340206628) (lf 3408201))))) (node (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (lf 55528894275589) (lf 117111747322053) (lf 61029808136231)) (node (node (lf 110510650499205) (lf 3219847) (lf 110510650499205) (lf 110510650499205)) (lf 7315365933) (lf 5436448781) (lf 16040911055)) (node (node (lf 1237015) (lf 116561118134336) (lf 1237015) (lf 1237015)) (lf 1387141674136125476) (lf 12544200348022960848916) (lf 14093884496544365527102)) (node (lf 121506840682651) (lf 139101174472877) (lf 139103053766869) (lf 3244315))) (node (node (node (lf 9463472261) (lf 3408215) (lf 9463472261) (lf 9463472261)) (lf 56628540137479) (lf 98531217785703672605851654) (lf 57731273498665)) (node (node (lf 112711552966797) (lf 16912613392) (lf 112711552966797) (lf 112711552966797)) (lf 7449468967) (lf 6376005711) (lf 15906709713)) (node (node (lf 14429659287) (lf 16644636744) (lf 14429659287) (lf 14429659287)) (lf 104465954168998) (lf 999917878962077846) (lf 17249067201)) (node (lf 14966841487) (lf 140200686117051) (lf 53332690001999) (lf 3457321))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (lf 22542605918217) (lf 57729796874311) (lf 16712016101)) (node (node (lf 7674638256168252850312) (lf 100066027552796) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622097) (lf 53331750412305) (lf 1666398938913718322)) (node (node (lf 1261025489527685128) (lf 139653010145376) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136902151184553) (lf 136904298930377) (lf 3252619)) (node (lf 53330676293649) (lf 35738356260913) (lf 17114587355) (lf 3506485))) (node (node (node (lf 13745036271621) (lf 3342697) (lf 13745036271621) (lf 13745036271621)) (lf 8560118009301034123400) (lf 8560226109437932765320) (lf 1639370194860736556)) (node (node (lf 46731190542357) (lf 100066832859176) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766673) (lf 15101206729) (lf 8523833403)) (node (node (lf 1270064574820999186) (lf 17047715966) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 104466222637210) (lf 104576584825608357357961242) (lf 3326221)) (node (lf 123708011454621) (lf 9445602264933327044768) (lf 9445746397716005191888) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3293515) (lf 1597575) (lf 1597575)) (lf 125905424130181) (lf 125907571875973) (lf 13208364209916567142438)) (node (node (lf 92919001391241) (lf 3416479) (lf 92919001391241) (lf 92919001391241)) (lf 15906250925) (lf 7315628109) (lf 16040714415)) (node (node (lf 47830433718279) (lf 16644571200) (lf 47830433718279) (lf 47830433718279)) (lf 1387141674136010772) (lf 1761367) (lf 140754602934462)) (node (lf 121506840682637) (lf 7084401006900703232156) (lf 139103322218709) (lf 3490077))) (node (node (node (lf 10000375941) (lf 3539287) (lf 10000375941) (lf 10000375941)) (lf 100617059377319) (lf 127008023060679) (lf 1621353597059760168)) (node (node (lf 9731956871) (lf 100065759117336) (lf 9731956871) (lf 9731956871)) (lf 12819243183) (lf 7449862223) (lf 1153052362330144976)) (node (node (lf 12282159251) (lf 126458065109076) (lf 12282159251) (lf 12282159251)) (lf 106115288719541) (lf 119311441764505) (lf 141304224751809)) (node (lf 999903581619568782) (lf 12953575599) (lf 69825364418639) (lf 3195179))) (node (node (node (lf 11208302727) (lf 3457381) (lf 11208302727) (lf 11208302727)) (lf 10920940892388331929636) (lf 57729796874249) (lf 128108474212521)) (node (node (lf 1812127763) (lf 126454307012636) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 12396576851988690042896) (lf 2039989)) (node (node (lf 119309428007063) (lf 16913301604) (lf 119309428007063) (lf 119309428007063)) (lf 9150449853405433594024) (lf 9150593986187843240136) (lf 3326211)) (node (lf 15100813469) (lf 1441187619047702560) (lf 17114587343) (lf 3424567))) (node (node (node (lf 40133852274697) (lf 3342701) (lf 40133852274697) (lf 40133852274697)) (lf 876591) (lf 647245) (lf 16980484301)) (node (node (lf 29139004465157) (lf 123157382692916) (lf 29139004465157) (lf 29139004465157)) (lf 12953460905) (lf 8265082710607389065360) (lf 17249050813)) (node (lf 12550643867) (lf 35738221977645) (lf 122060556427418) (lf 3211543)) (node (lf 303139) (lf 680003) (lf 9445746397715736690848) (lf 3227973)))) (node (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (lf 30239724216359) (lf 1630279) (lf 130857454854342)) (node (node (lf 7379454313395251101828) (lf 3441023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992653) (lf 15906513101) (lf 16040960233)) (node (node (lf 10256632912558071889926) (lf 15301640259) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1396149973036711958) (lf 1540278906820018198) (lf 141304359002361)) (node (lf 8117414155484147122316) (lf 35738356211759) (lf 139103322218653) (lf 3326245))) (node (node (node (lf 13221666949) (lf 3342685) (lf 13221666949) (lf 13221666949)) (lf 127004935774343) (lf 127008023044231) (lf 136904835916005)) (node (node (lf 927837190414786694) (lf 117657945423896) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452263) (lf 14027448463) (lf 1153052362061512880)) (node (node (lf 14429642887) (lf 123159664394326) (lf 14429642887) (lf 14429642887)) (lf 136902151184567) (lf 136903762043081) (lf 17249018081)) (node (lf 35736342732825) (lf 140200551866551) (lf 15101321435) (lf 3326251))) (node (node (node (lf 11208417415) (lf 3408231) (lf 11208417415) (lf 11208417415)) (lf 101716705222823) (lf 12101532530700077023240) (lf 136904835670185)) (node (node (lf 10403094675) (lf 12886237248) (lf 10403094675) (lf 10403094675)) (lf 97318524493969) (lf 123709085573265) (lf 1876181)) (node (node (lf 6789122479188201341064) (lf 139653412798566) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4228358203) (lf 9150593986187708924056) (lf 3514795)) (node (lf 12953329809) (lf 106115691421873) (lf 53332690051105) (lf 3391803))) (node (node (node (lf 79791760605864921497911300) (lf 3342703) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1053944579064430754) (lf 1695949) (lf 9298226494919463764140)) (node (node (lf 86321931657363) (lf 109963377180726) (lf 86321931657363) (lf 86321931657363)) (lf 3959857203) (lf 6107619411) (lf 16980353213)) (node (lf 120409073885339) (lf 106115557187765) (lf 53332555767885) (lf 3375385)) (node (lf 1351717) (lf 46734412161093) (lf 55531981545509) (lf 3227975)))) (node (node (node (node (lf 4630585349) (lf 3473749) (lf 4630585349) (lf 4630585349)) (lf 56628540153895) (lf 47833655336967) (lf 1071984270166769830)) (node (node (lf 86321394720901) (lf 100065222246416) (lf 86321394720901) (lf 86321394720901)) (lf 3288719399) (lf 15906480269) (lf 16040927441)) (node (node (lf 100615582834835) (lf 2064579) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091751) (lf 122060287959238) (lf 17249067257)) (node (lf 12819112087) (lf 69823216672815) (lf 9298154428528259072156) (lf 3326247))) (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (lf 6715398561535624495238) (lf 1646665) (lf 15638257833)) (node (node (lf 114908697059465) (lf 16644243480) (lf 114908697059465) (lf 114908697059465)) (lf 8781505959783715618958) (lf 14966972559) (lf 1007667)) (node (node (lf 1253401) (lf 125359358771296) (lf 1253401) (lf 1253401)) (lf 106115288703129) (lf 136904298930389) (lf 3162371)) (node (lf 53330676293661) (lf 17114325175) (lf 15101321423) (lf 3375413))) (node (node (node (lf 13745036271623) (lf 3539303) (lf 13745036271623) (lf 13745036271623)) (lf 128105521160329) (lf 119310502125705) (lf 1007723)) (node (node (lf 29138736029715) (lf 2031651) (lf 29138736029715) (lf 29138736029715)) (lf 11879702673) (lf 114912724066449) (lf 16712016057)) (node (node (lf 7969822190145161576584) (lf 2064619) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8254873627) (lf 6241869851) (lf 3178761)) (node (lf 106113677893785) (lf 106115288670369) (lf 1585320401457348640) (lf 3350935))) (node (node (node (lf 110511187370119) (lf 3539315) (lf 110511187370119) (lf 110511187370119)) (lf 3288702989) (lf 1679437) (lf 69826438094895)) (node (node (lf 117108257235077) (lf 12214689846) (lf 117108257235077) (lf 117108257235077)) (lf 1482805) (lf 51132995510293) (lf 1720444884832075870)) (node (lf 51131384602653) (lf 139100906021021) (lf 12839366271999406604316) (lf 3490073)) (node (lf 55528894308389) (lf 55531042086981) (lf 13134550210374361710628) (lf 3424585))))) (node (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (lf 88255274378863047984037892) (lf 125907840344261) (lf 13208364209916567371846)) (node (node (lf 92919001325701) (lf 3277179) (lf 92919001325701) (lf 92919001325701)) (lf 7315234829) (lf 6241755205) (lf 16040911023)) (node (node (lf 30238247673875) (lf 123158187999296) (lf 30238247673875) (lf 30238247673875)) (lf 1387141674136125460) (lf 1531274456545656852) (lf 141304358756543)) (node (lf 103914386186381) (lf 139101174472861) (lf 121510733455517) (lf 3277083))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (lf 88858040197222780681601030) (lf 98531217821735768159698950) (lf 57731273269289)) (node (node (lf 918828891648401540) (lf 85772107743256) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449600047) (lf 7449747535) (lf 15906709681)) (node (node (lf 100615582834823) (lf 16913072200) (lf 100615582834823) (lf 100615582834823)) (lf 104465954168982) (lf 122060220711062) (lf 141304358772929)) (node (lf 855771900466610318) (lf 106115691372719) (lf 69825498701911) (lf 3506473))) (node (node (node (lf 79187223900077411688054791) (lf 3539297) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 26940786663433) (lf 44535120453641) (lf 15638241481)) (node (node (lf 7674638256168252833928) (lf 116558702215196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605737) (lf 53331750395977) (lf 2072825)) (node (node (lf 1261025489527668744) (lf 126459138850916) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136902151184537) (lf 123709622395033) (lf 3260675)) (node (lf 10805813401) (lf 35738356260897) (lf 140202699579599) (lf 3522869))) (node (node (node (lf 22541666164741) (lf 3178861) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034107016) (lf 8560262138234951729288) (lf 16980484325)) (node (node (lf 29138736029701) (lf 105564391079976) (lf 29138736029701) (lf 29138736029701)) (lf 12953460909) (lf 123709085524113) (lf 8255135803)) (node (lf 1270064576834273307) (lf 1548349) (lf 14967087323) (lf 3326223)) (node (lf 106113677861009) (lf 9445602263833815416992) (lf 8302034753247350751392) (lf 3522881)))) (node (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (lf 6641602578041397330052) (lf 117111747289221) (lf 131407277777095)) (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (lf 12684992677) (lf 7315496973) (lf 140203773452463)) (node (node (lf 47832447000599) (lf 16913006656) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 52232641372183) (lf 1153061708313116862)) (node (lf 8117288054694580748428) (lf 1564735) (lf 123709890928797) (lf 3522845))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (lf 127005338443943) (lf 118210990497927) (lf 1621353597059530792)) (node (node (lf 11745239183) (lf 105563317338136) (lf 11745239183) (lf 11745239183)) (lf 16040468655) (lf 14027448519) (lf 1153052362330144944)) (node (node (lf 14429642899) (lf 16644735060) (lf 14429642899) (lf 14429642899)) (lf 136901614297269) (lf 123709622509769) (lf 17249050849)) (node (lf 999903581619536014) (lf 140200686117039) (lf 12913288357932669026382) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3506533) (lf 13355786375) (lf 13355786375)) (lf 10920940888539839889416) (lf 12101532530700077023300) (lf 16712016073)) (node (node (lf 5570224147) (lf 16644276252) (lf 5570224147) (lf 5570224147)) (lf 11215841098488869093392) (lf 123709085573321) (lf 2072805)) (node (node (lf 101715094446217) (lf 139653278580836) (lf 101715094446217) (lf 101715094446217)) (lf 9150418326558640242840) (lf 8265118743802991411352) (lf 3350935)) (node (lf 10805780625) (lf 11806208975238779502624) (lf 9371954918371161194702) (lf 3473719))) (node (node (node (lf 40134926016521) (lf 3244399) (lf 40134926016521) (lf 40134926016521)) (lf 10994736881380318609442) (lf 745549) (lf 16980484269)) (node (node (lf 46731190509573) (lf 16644472884) (lf 46731190509573) (lf 46731190509573)) (lf 11879653521) (lf 5839167571) (lf 141304224522429)) (node (lf 14698127515) (lf 35738221977629) (lf 1810525) (lf 3277079)) (node (lf 319523) (lf 1614019) (lf 9445746396616225063072) (lf 3260741)))) (node (node (node (node (lf 872488965) (lf 3375445) (lf 872488965) (lf 872488965)) (lf 25841275035655) (lf 47834058006599) (lf 130857454854310)) (node (node (lf 15944059559941) (lf 3506559) (lf 15944059559941) (lf 15944059559941)) (lf 15906349229) (lf 14832738501) (lf 16040960209)) (node (node (lf 10256777027746147745798) (lf 2031683) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1396146124410372118) (lf 1540282755446259734) (lf 17249067261)) (node (lf 8117414157133615890572) (lf 69823350956087) (lf 139103053717709) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3211615) (lf 13221798021) (lf 13221798021)) (lf 127005875364007) (lf 7896134315035445444742) (lf 128108608659625)) (node (node (lf 26939175837705) (lf 123155503644696) (lf 26939175837705) (lf 26939175837705)) (lf 12819226767) (lf 14966972615) (lf 1153051262549885104)) (node (node (lf 14429905047) (lf 14362173526) (lf 14429905047) (lf 14429905047)) (lf 101717107875993) (lf 119311441666201) (lf 17249018049)) (node (lf 53328528777241) (lf 17114325179) (lf 123710025162959) (lf 3359023))) (node (node (node (lf 13355901063) (lf 3424615) (lf 13355901063) (lf 13355901063)) (lf 101716168335497) (lf 12101532530700077006856) (lf 893035)) (node (node (lf 10403111059) (lf 14228414548) (lf 10403111059) (lf 10403111059)) (lf 11879702697) (lf 14027448465) (lf 1745077)) (node (node (lf 7969714099905612644488) (lf 2031723) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094124083) (lf 1794139) (lf 3547567)) (node (lf 15100813457) (lf 106115691389105) (lf 53332689952801) (lf 3178813))) (node (node (node (lf 84122371432583) (lf 3482023) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 1679555) (lf 1957999)) (node (node (lf 117108257235091) (lf 116560447045686) (lf 117108257235091) (lf 117108257235091)) (lf 3557187603) (lf 5839151123) (lf 1153060608667254972)) (node (lf 14698373275) (lf 106115557187741) (lf 53332555767837) (lf 3408153)) (node (lf 29140078370853) (lf 55531042054213) (lf 57731139018789) (lf 3342663)))) (node (node (node (node (lf 2483200005) (lf 3490133) (lf 2483200005) (lf 2483200005)) (lf 56627600613383) (lf 56629748359175) (lf 130857387475110)) (node (node (lf 95118293082253) (lf 125353990062096) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 8707854109071898083468) (lf 17248936145)) (node (node (lf 118207768879251) (lf 117661166649416) (lf 118207768879251) (lf 118207768879251)) (lf 105015777091735) (lf 999917878962077846) (lf 141304358969569)) (node (lf 14966595735) (lf 11732696719620923932718) (lf 1826911) (lf 3375401))) (node (node (node (lf 4764803079) (lf 3408225) (lf 4764803079) (lf 4764803079)) (lf 8486285992611741450374) (lf 44535120453701) (lf 136904835915977)) (node (node (lf 6493974569610265067656) (lf 16912678936) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1450033) (lf 8781650092566125265038) (lf 811091)) (node (node (lf 10330320810210796666888) (lf 15772418144) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136902151184565) (lf 136903762026697) (lf 3187075)) (node (lf 35736342700049) (lf 17114325167) (lf 17114603743) (lf 3391797))) (node (node (node (lf 22541666164743) (lf 3211625) (lf 22541666164743) (lf 22541666164743)) (lf 8560118009301034123428) (lf 119311039013001) (lf 1941739)) (node (node (lf 46730922074131) (lf 2031779) (lf 46730922074131) (lf 46730922074131)) (lf 106114751766697) (lf 15101206733) (lf 141303956054201)) (node (node (lf 7969822190145161560200) (lf 17047576702) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 94905178124558541550665754) (lf 6376087635) (lf 3326217)) (node (lf 123705863938201) (lf 9445602264933595545776) (lf 1585320401457250336) (lf 3375425))) (node (node (node (lf 110512261111943) (lf 3252619) (lf 110512261111943) (lf 110512261111943)) (lf 7315267629) (lf 5436448837) (lf 13503516619794991923246)) (node (node (lf 117108525670533) (lf 16644489270) (lf 117108525670533) (lf 117108525670533)) (lf 33538661834789) (lf 1531274456545771588) (lf 1720444884832075838)) (node (lf 85837127537679366701088780) (lf 106115557138605) (lf 123709890978005) (lf 3522841)) (node (lf 55528088969221) (lf 55531042021381) (lf 13134568226422339960868) (lf 3457353))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1442374c65d0dd1 0x169428849678836 0x44c00149698842 0x204009496b8222) (w 0x2204420496d80ee 0x13bc289496f8ef2 0xe941d7827492e3 0x25ce35d8700874b)) (q (w 0x25d603e80890025 0xc1a4bbc88d1095 0x25ee179897981d6 0x208a4bec5c70a39) (w 0x26063fc897f9122 0x1dd44c1c8910f91 0xbcc0a08315130b 0xcaa4c4c0eb130f))) (q (q (w 0x9d41dd870b056a 0x262e37b837d0716 0x9bc1ce82150625 0x1d143c887af040e) (w 0xc39e87430e7e 0x263e0878140931b 0x144c4c8c97f0ee9 0x1c0435e83149327)) (q (w 0x1d5444a87d1132b 0x265e413882b0ea6 0xc524ccc6c30a25 0x13bc280499b85e6) (w 0x267e0928520933b 0x147a4d0c891111d 0x239a4d1c5b70852 0x23c2473c90d0692)))) (q (q (q (w 0x269e47789a58d8e 0x1b344d4c6d312c1 0x1cb439589069357 0x250c39c890e8e57) (w 0x764487472b8e56 0x74c0ae49079286 0xe8c1d68274935b 0x26be0e8815c8747)) (q (w 0x24824d8c5f10c0d 0x2492490c54b0a92 0x248649089410a8e 0x22f44588545116d) (w 0x224440b48b19242 0x24324d9c8231243 0x14424dac94103b2 0x22043c549b79366))) (q (q (w 0xc0c0c189b98f82 0x26ee44687e08607 0x243a4dec34711cd 0x244238ac7210e2a) (w 0x1c5638a89650e5a 0x239c4de834311d1 0x239e448883c8e5b 0x26f62ef8911911e)) (q (w 0x1b124dfc9b30a05 0x1f0243cc75910f2 0xec438647c19102 0x24324e1c5cb1383) (w 0x1c544b089630e36 0x216443b8828938b 0x272632a86e0938f 0xc9a4e5c6bf0bf9))))) (q (q (q (q (w 0x223440c49cd877a 0x208a4e8c83f139f 0x274e2ed88e791ce 0x210a4eac2330c35) (w 0x275e3f28843908a 0xf244ddc9bb0f7d 0x158c1ae816893b3 0x158e216852286bb)) (q (w 0x22a445783451179 0x220440d472d8e5a 0x60c282878b1037 0x22a62dd85208a0b) (w 0x176a4edc6bb0df9 0x10bc29249dd93a2 0x1c024efc5cb0a4b 0x22443ef49e1872e))) (q (q (w 0x1e0e442878293c7 0x1f7a08ac76d0229 0x71c0d3476d9306 0x1f8c3e0830c93cb) (w 0x1b824f4c3c913cf 0x15742ed49eb8c9e 0xb7c13a455d8ac2 0x27be202850a93db)) (q (w 0x6a24f8c2ed07cd 0x1f2418949f3838e 0x27de27285ee93eb 0x26924fcc2f30611) (w 0x1d2c3b849a58d9a 0x1dc63aa878c8e97 0x1b1c3c6c6d1125d 0x27f641e85de93f7)))) (q (q (q (w 0x11cc3d988391019 0x1b1c47749ff84de 0x10bc0094a018da6 0x199c34586ae9407) (w 0x281e1c78326940b 0x1ed6137874f0f69 0x1442504c42f0a45 0x8c41914a0b92e6)) (q (w 0x17f2507c3a9141b 0x172c4cf4a118d82 0x119c24884689427 0x1dce3a787728923) (w 0x1efa50ac28904e9 0x24640094a17911a 0xd2447f491991be 0x19b437b4a19866e))) (q (q (w 0x1f1250ec59b1437 0xc2450fc81f108a 0xbcc511c5031443 0x14dc2a58938944b) (w 0x249429c891e944f 0x21dc40e491f944e 0x17f42818a27909a 0x28ae4e885e09453)) (q (w 0x9d2516c22d0645 0x278c4474a2f876a 0x28ae515850693c7 0x280a518c845103d) (w 0x7cc1314a0387e2 0x198c37b4a3383e2 0x28de2d88524946b 0x214a51cc5bb0a3d)))))) (q (q (q (q (q (w 0x1b8c3804a3b9122 0x28fe0e88154947b 0x1792519c6531465 0x199c3574a418b22) (w 0x291636185029487 0x17ba3d9c7b304dd 0x16fc2f64a478ade 0x15a42f44a4983a6)) (q (w 0x190c11a82648ad3 0x293625c86929497 0x11ea527c2330651 0x17bc25b8567092e) (w 0xbb41f245678bda 0x19bc17186b694a3 0x29564b9851294a7 0x295e0f9832911a5))) (q (q (w 0x194c13382930d5d 0x49c08e801294b3 0x7741c383e694b7 0x297e3b683cc94bb) (w 0x29863ac87c9062d 0x57a531c08f02ad 0x25b2532c1b100b6 0xe5c189496d82d6)) (q (w 0x3e407a801294cf 0xe5c52f831294d3 0x29ae44687a094bf 0x29be1268a6d8f7e) (w 0x57a538c0db02b5 0x296c4ba8a7381f2 0x3d44ba4a5b823a 0x25d652d815d02b2)))) (q (q (q (w 0x1e8e3d188810fc5 0x69c25b856b0b9d 0x136c23545cf835e 0xdbc0de8a5e94b7) (w 0x29d6361830694bf 0x1d5444a882b1415 0xc4c3e687d10ea6 0x209a3aac3970b4e)) (q (w 0x144444a8a0b9102 0x1d5435e86c313c2 0x22043fe47558b4e 0x115453cc84114ef) (w 0x1f3253ec5df14f7 0x2a0644a8a7f9102 0x1d0a541c7010626 0xc3d78a8590fe))) (q (q (w 0xc5428808950f 0x8c1274a8588e6 0x2a2e17983049513 0x1442546c87f1011) (w 0x1b1c45f4a8f8b4e 0x206444687fa9523 0x20e04182669527 0x2a560b785890ad9)) (q (w 0xc4a54bc39707a1 0xe2c13a4a9985e6 0x7f42fe4a9b86fa 0x6a41b183c0953b) (w 0x1d3c3a643c1835e 0x13fc35f85f88e9b 0x1d3e3a888191096 0x20aa54fc8430bb1))))) (q (q (q (q (w 0x2a8e3e88aa1908a 0x2a62552c1fd0499 0x3c42804aa7872e 0x198c3564aa98aee) (w 0x2ab626086b49557 0x2abe0fe86290bf9 0x1c22558c3a107c1 0x27442ee4ab38b96)) (q (w 0x2ade1b383e2956b 0xf3255cc4ef0a21 0x2af61838abb9376 0x1abc257867108f5) (w 0x1c2a55fc3f10d6a 0xa343564ac1863a 0x2b0e13a828d8d6a 0x1c22562c3bd0e15))) (q (q (w 0x8f228cc6e10a32 0xc5a563c2ab04aa 0xbcc28b8ac99546 0x21144004acb821e) (w 0x1dfa567c7a7159b 0x170c290477f8eae 0xf941c183a295a3 0xf82569c1cb07ce)) (q (w 0xb7c13a83a306ee 0xfdc27f4ad58396 0x230e07288c295af 0x1d163a287430005) (w 0x51a4fac75913e9 0x26cc5474ad98eee 0x206256dc4ef0a02 0xaac1ef4a6b94d6)))) (q (q (q (w 0x1b0c2804add8562 0x1efc40c830915bf 0x2b8e1d4832695c3 0x2b9619a86e10a36) (w 0x19d2573c4c10d59 0x2ba635786b5092a 0x21d2575c16d0355 0x1d5c3d44aed8f6a)) (q (w 0x1f4e3ab87d28f53 0x64a577c22f04e9 0x3ac4fc4af182da 0x1d5e3ab87c693f3) (w 0x9ba3e3c82113f2 0x1ebc1374a87950e 0x2bce36083128f5f 0x9d257ac80908e5))) (q (q (w 0xdec13a437586ea 0x29e4227437b8712 0x3ac51543898bc2 0x2bde4a688f107ee) (w 0x2be638e872912c9 0x2bda57dc6c7124d 0x1b1c48781c3155a 0x8f4366834504aa)) (q (w 0x1464385831d0562 0x2592556c05903e6 0x2bec5568af78d8e 0x5bc2b64aad95f2) (w 0x2afc57fc5c515fb 0x234411e825515d2 0x1b1c158831d12ba 0x7cc57b85190e16))))))) (q (q (q (q (q (q (w 0x15bc309861100b2 0x18445568af90aee 0x1dda12ac42d0c26 0x2afe3df8aad911a) (w 0x1fea12ac6c904a9 0x29141844b0192ee 0x2234581c7bf1032 0x2c1e0758308960b)) (q (w 0x230a3ffc8770ffd 0x1af44f048c381d6 0x1d643e4888f14ce 0x27860e185df107a) (w 0x1782584c09d032d 0xc9a585c14712de 0x26140a3432f865e 0x1c02586c0eb1532))) (q (q (w 0x273c3bb4b0f8d7a 0x13fa589c5031623 0x2a644d24b158aea 0xe5c1098b178f92) (w 0x1cf40014b199202 0x1b344784b1b8e7e 0x1b244a64b1d85e6 0x2c8649383f7163f)) (q (w 0x167c13386df0a41 0x4140fa897311d6 0x2c1c281805b00e2 0x23c40758b0d1312) (w 0x1d4c44a8b210d9a 0x249c1098a670f9a 0x2c7448083970386 0x1f7c40b83d1057e)))) (q (q (q (w 0x184458c87590f7a 0x24041cb81c3085a 0x2bf446847cd84aa 0x11ec2cf856f0aee) (w 0x130424a89e10bc2 0xf4415f86af0d6a 0x25741f887df107a 0x2c5a4f0c3970386)) (q (w 0xe5c3e689e10eb2 0x184c30882131202 0x2c0a12ac2550866 0xfdc0fe8147155a) (w 0x1b244d2894d01d6 0x8cc47587cd80e2 0x10b449381c304aa 0x1cdc3088ae484ab))) (q (q (w 0x8f24f0c255121e 0x2ba45698271068a 0x70446888a505e2 0x1cdc4ae81f3036e) (w 0xf9c0ea84ec955b 0x1ad457482970ce2 0x23ac1a282ed0d5e 0x17443648aad0f9a)) (q (w 0x278439b895d124e 0x10b4309861100b2 0x95612a890f0866 0x1b244d281fd1299) (w 0x2a44363825489db 0x1d4440c850084ab 0x27864bf87bc8f9b 0x13bc08789f90a2a))))) (q (q (q (q (w 0x1e9643b87a4955b 0x2be43884ae58ef6 0x1444547859f12ca 0x2bc2388c613082a) (w 0x1ab413a8675093a 0x13a423586df051a 0x1cfc3f584030be6 0x249c45281c90e7a)) (q (w 0x4241b388d10006 0x16c038805f00d6 0x15bc2ba83f3003a 0x51c0a0830d1552) (w 0x1ef440b8ae11606 0x20943ac87510eea 0x243c0e187111046 0x8dc19a831d11d6))) (q (q (w 0x105455689010466 0x2574309861103e6 0x3ac277891b11c2 0x263c4c88514851b) (w 0x243a18ec4ef021e 0xef4388449d8e6e 0x24042778a8f12ca 0x105407581c3063a)) (q (w 0x1c462bb85dc8dbf 0xbcc39ecac90a29 0x1cdc1f0473f821e 0x6c40e1890f0752) (w 0x25942d387008ea3 0x414193838f077a 0x1af41b387510282 0x1ef444a8b07061a)))) (q (q (q (w 0x209c3ac87530eea 0x1c2a3a8c0eb1046 0x1c5448787538756 0x1d4454786df12ca) (w 0x8cc47584ed051a 0x13bc4d2873f1202 0x184c10984151276 0x2c1a12ac2551522)) (q (w 0x2c440a0428d8eae 0x22043bc46df8a02 0x50439fc7e30e2b 0x1d660f98ac68ea3) (w 0x9523bcc4ef151d 0xe4c57642558d8e 0x1bf438082a70cfe 0x51c55f8308904f))) (q (q (w 0x2b1e36d8326955b 0x93a570c0e7028d 0x24c2576c1fd0c52 0x173a12ac6c704aa) (w 0x1b2c12a45cf820a 0x2bc63f083cc84ab 0x177a3c0c8830f01 0x2c5e28b8b0d91ce)) (q (w 0x2bb258cc2e90185 0x2b3c5764b1d80e2 0x2c8e0b580d8959f 0x17fa4ebc9d70bc1) (w 0x208c44888491556 0x13b41fb86290ef2 0x249c475894d12ca 0x1b2438489311276)))))) (q (q (q (q (q (w 0x2992555c6d90d8e 0x2c0c2ef8aed01b6 0x211444688410f4e 0x1ff440087fb1102) (w 0x1ff631483f7089e 0x3c40ac81db11a1 0x213c2ff480181b6 0x1ac440f8663108a)) (q (w 0x9344b982bf0a06 0x2c0c44687a11126 0x130426588a51002 0xfdc31489650ffa) (w 0x25342cf870709da 0x1484498892711d6 0x2b1c36386c9071e 0x105410985390256))) (q (q (w 0x8cc4d286130c22 0x2be2383c2550676 0x19923fec8250ef2 0x2014142888310ce) (w 0x15d43608473060a 0x13fc55785ff0ae2 0x22343df88191096 0x13b41fb86290ffa)) (q (w 0x249c475894d09de 0x24c448d895b1276 0x10dc25086c70d92 0x8cc383805907e2) (w 0x2aaa383c9a5082a 0x14e421b84b7095e 0xfc420a87070dc2 0x8cc309861100b2)))) (q (q (q (w 0x25d2383c2550676 0x205c55488d1038e 0x2be43bc88231122 0x13bc2a5833b03e6) (w 0x1b8436389311276 0xfc420a842d0a96 0x95419d86cb134a 0x1b1c4ae47bf8c22)) (q (w 0x1b2c3df87068ffb 0x1efe448879e8e0f 0x642400c08d0189 0x25b40ab481f82de) (w 0x212e4528125034e 0xb34425496d838a 0x7cc534896d07a2 0x24ec1cb805907e2))) (q (q (w 0x22443ef84150eaa 0x1d561098aa70f92 0x1cf2425c2f314bd 0xacc158870b0b9e) (w 0x10540f98213047a 0x24ec48082f300b2 0xe3c56a83e48b9f 0x21fc3a1896b0636)) (q (w 0x3cc48784731012 0x2a9c46885710aea 0x1f4455484ff0a06 0x20ac4488845102e) (w 0x1c244b287791046 0x10dc1fb84a1096e 0x8bc370854b124e 0x7cc10985cf0692))))) (q (q (q (q (w 0x184402c83f1082a 0x238412a85d10c26 0x25344ae895b1236 0x24044d282f30d92) (w 0x24c449d84ef0e0e 0x243a2e7c6c70d96 0x2aa455388d103ba 0x224442288170fa2)) (q (w 0x13bc3bc88231056 0x152c1a486e08e87 0x12dc1588437047a 0x1d0c4b287090e16) (w 0x7cc109893b0b9e 0x184402c83f1082a 0x24044d282550c26 0x1b1c36589310e0e))) (q (q (w 0x8f41388ae88b9f 0x1b841a487591013 0x1640f985cf0a72 0x1c1c12a86130c22) (w 0x173e36386c912ba 0x2bb422780bb1149 0x1fe40d881db07a2 0x22443aa87df0f3e)) (q (w 0x2a9c42587c911a2 0xfdc20a8213072e 0x7cc11e82b10566 0x23ac314890100b2) (w 0x167c4cf4755924e 0x90c3aa849c92bb 0x1b2c49886c9129a 0x31a3aac6c70db2)))) (q (q (q (w 0x84401788d103b6 0x243c133884b0526 0x1cdc17786b1011a 0x84c26084cb114a) (w 0x177a4b5c2fd03e6 0x1fe441e845114ca 0x1f24468889114d2 0x7cc1098aa71096)) (q (w 0x127402c83f1082a 0x1b6c3aa88eb12d6 0x24c449383f70db2 0x2404364894d0d96) (w 0x2be436c895d0d8e 0x9543098611085a 0x11462e789a50e0e 0x29a40ac8105062d))) (q (q (w 0x205c3e88aa911a2 0x208c4158891108a 0x1c744b287790e86 0x1b64228893b09de) (w 0x24c417985cf0db6 0x1c1c36386cb1202 0x10540f98213134a 0x95612a805907e2)) (q (w 0x2d2228cabb0609 0x24c0af449d8566 0x1c1e2a583490b9f 0x14523a1c2cd07a5) (w 0xdd218dc31b1546 0xbbc400437586fe 0x1b1c36488088eab 0x1b8419d83490eb2)))))))) (q (q (q (q (q (q (q (w 0x7cc4a2895f0a92 0x1c2425b84368eb3 0xfc437085190a96 0xcec1a4823c8f93) (w 0x1d6438582b10f92 0xc623acc05903e6 0x1c223e4c3d10eda 0x23b2400c6130b7e)) (q (w 0x22dc47c89351596 0x84c384859f1002 0x184c12a86cd082a 0x184c56086131566) (w 0x7cc1da8ac29003 0x23e2404c93f0562 0x24d447688091596 0x10f422d85451162))) (q (q (w 0x1c242cf84b7086e 0x1b8428c86cd0e16 0xfc420a82131002 0x954309861100b2) (w 0x184c12a875915ee 0x12bc2f3445b8c22 0x95439a89448a33 0x1ea4126461188b6)) (q (w 0x200644888488eb3 0x116e22d871d0c21 0x184619d8123064d 0x202618486c10bf5) (w 0x125635a84950d5d 0x212e30386b90e09 0xf941f082d906e9 0x23e616d83e491db)))) (q (q (q (w 0x118a49ac0af0189 0x186a49fc52f09ca 0x2a4c22b495d8c6a 0x25ae2db851c92bf) (w 0x24624b6c5b10a39 0x26cc28049758262 0xe0c13a4a5f92e2 0x16fc3864a6586ee)) (q (w 0x2aae173827494d3 0xca2559c88d10a9 0x27fa55dc05700b2 0x182a560c6790cf6) (w 0x13942354ac38d7e 0x2b562a289ea9597 0x114a581c6390dc1 0xac411f4b259302))) (q (q (w 0x2ca6026815c964f 0xca41938abb164d 0x1b82593c12b0a46 0x216c3054b2b8e6a) (w 0x20ae41586c1108a 0xf941f383a714c9 0x9d45328ab090b7 0x2ac642d82e705b6)) (q (w 0xc6a596c2db06e9 0x17ba415c5151056 0x213a597c59109b2 0x289c2fc4b31908a) (w 0x223e490888e944f 0xf841f382e70745 0x216643b88589243 0x17b240ccab31031))))) (q (q (q (q (w 0x16ec2f64ab389a6 0x295e0958a569667 0x16dc2f64b27964e 0x1efc4294b3589a6) (w 0x214e0448a728f7f 0xca259bc4150c3d 0x213259cc213020a 0x9c0ac484d90ee)) (q (w 0x1cd45814b3b82ba 0xaac1f24b3d8a92 0xdfc1ba83a3167f 0xf9c17283a29683) (w 0x2bc15e4b4387c2 0x2d041d182d9168b 0xdfe5a1837f06ea 0xf9c1d083a71555))) (q (q (w 0x105430d4aab87c2 0xc925a3c2131683 0x2b0c28a4b49846e 0x2d361d082749697) (w 0xc925a7c16d06c9 0x14a42904b518756 0x2d560b6819096a7 0x14542fe88011045)) (q (w 0x20062f8841b07ee 0x186a411c2ad1429 0x1a0c3844a15809e 0x1d363a6800296af) (w 0x115a319c6330c35 0x2cfc1924b5980de 0x8ec1944b3f874e 0xf941d383748477)))) (q (q (q (w 0x2bc0d74b5b87ce 0x28be1dd8a2e96bb 0x18225afc2b50649 0x16e42904b618be2) (w 0x2d96397890e96c7 0x6ba3f3c7e90fcd 0xace1dc83230566 0x182a5b3ca2f064d)) (q (w 0xc9a5b4c41b0be2 0x18ec2344b6b8756 0x2cc43be4b6d89ca 0x13402880be9663) (w 0x7641d183e4817f 0x215e440885696df 0x9d2440c30f14ad 0x295e1c28379167e))) (q (q (w 0x2cfe1c2837904e9 0x2dc659f82af0e15 0x2db252fc4ef14bd 0xe3c3864b6d8862) (w 0x1fb25bac31516e7 0x1fb62018473151a 0x2aaa546c7e707a1 0x1c32596cb5b165a)) (q (w 0x25325adc275076e 0x12725bbc92707ee 0x1984349405180a2 0x10ee1f8843a893b) (w 0x10da21cc3f10871 0xfbc209443787e2 0x10461f784108827 0x8f2349c52f1345)))))) (q (q (q (q (q (w 0x7cc120423d83e6 0x8fe0f9823e8483 0x83a32fc65f0ce9 0x7c4108420f83e2) (w 0x19863308a4c8423 0x208a276c6c709d9 0x1cd456a467583e2 0x199632b86649047)) (q (w 0x8aa113c1ef044d 0x7bc114422b83de 0x8a61f4840283df 0x1092201c3eb084d) (w 0x1964340442587d6 0x10061f48400884f 0x81a33fc6590cfd 0x4cc507420783da))) (q (q (w 0x268e09a89de8d03 0x2da24efc07f1495 0x14d45044a0f8c46 0x292e1718a589413) (w 0x2d0a2b3c3ef0acd 0xf6c5b84a4d83aa 0x296632c8ac087b7 0x2c9a1bfc1d506fd)) (q (w 0x7b44c64ac1861e 0x1d263a4800283db 0xa3a0c7410005 0x1d6c02340038e8e) (w 0x1d1e3b480d0808f 0x9ba068c76b01a1 0x1eb4137475b8f56 0x9be3d8826e8ed3)))) (q (q (q (w 0xd7a154c7b70551 0x2014239435f8faa 0x1eae40384728ed7 0x11ca3d6c80b08e5) (w 0x203c23947b1901a 0x1596417856488e7 0x1b123dbc87b0d89 0x221c37446c590fa)) (q (w 0x201644586e88fab 0xaa2374c8890dd1 0x22343a342a99122 0xd7e446835e8e8f) (w 0x1eda2b2c88d0ac9 0x21dc02347b7911a 0x1df6422877c808f 0x3423c7c7e90f1d))) (q (q (w 0x220c3ad40d18fd2 0x1dae441876a8eb7 0x1da23a0c8850e81 0x22143d54769910a) (w 0x1e4e43f87928f57 0x1fd23ccc87f0f31 0x21fc43047e990fe 0x1fbe43887ee8feb)) (q (w 0x9ba001c8710005 0x21c43d6426f90e2 0x1fc641c87f08f5b 0x1ec23a4c8390e91) (w 0x1f743b347b19072 0x1e563ee87948ecf 0x1d7a3cec7dd0f39 0x1f743b2475f8fba))))) (q (q (q (q (w 0xfbe1f780128ecb 0x4a1f8c3f10025 0x2474009447788ee 0x46008847a8027) (w 0x11ea004c00908f5 0xcc4340400d801a 0x4e471801288f7 0x20021eac3d507b5)) (q (w 0x7f440443db8c46 0x1f760fe85fe8d03 0x20060fe8a110609 0x2342403c07d16d9) (w 0xbd4543480986de 0xc1c0fd880b85ee 0x25dc400480d861a 0x4448c4801942e))) (q (q (w 0x203e4ac8009001a 0x191c272840d08d5 0x49c08e8918905f 0x20e63e98314823b) (w 0x211613182890421 0x218611a864313be 0x21c6272865308d1 0x145c27b841d0e89)) (q (w 0x134c2f248778a26 0xffc04b850490f7 0xc941da8674812f 0x8cc31e826504c6) (w 0x21f64cb8970876b 0x21fe34182330c2d 0x2cfc1ea83af07c9 0xb641728b4c87ab)))) (q (q (q (w 0xf92441c3e707c2 0xf541f04885874e 0x10063f5840087ab 0x221e27984f11509) (w 0x141a444c0e50a0d 0x22360a3888b9622 0xc1a448c57701ca 0x247650b89cf148a)) (q (w 0x263610c821f150d 0xb9617282d904e9 0x28f24efc1070e89 0x8745b04a118b46) (w 0x19dc2cf8708947b 0x2a562e18a94948b 0x2b560b5812f01b1 0x237c4ac82e51145))) (q (q (w 0x464001876e964f 0x284448885dc9687 0xc52488c5710b46 0x2da60838b4d85f6) (w 0x13fa5b6c13715c5 0x168c2ee4b718ae2 0x172c3864b798ae2 0x2df62b78a3496f7)) (q (w 0x14022fac5f50f6d 0x20f44e789a112e6 0x203a5bfc5dd107e 0x1c6c4e14b818b82) (w 0x2e0e10e860a9387 0x203a5c2c42912f9 0xc4a5c3c5c90b86 0xfdc22b4b898d7a))))))) (q (q (q (q (q (q (w 0x2140634b8b80e2 0x1c6c3864b8d813a 0x2e461d883e2971f 0x14924efc10b13bd) (w 0x26844ca4b93826a 0x2656423883d0fa6 0xd541cf826f0fb5 0x1f6e2e4851e873f)) (q (w 0x2e5609781351231 0x1bfa4bac13912e9 0x13fa5cbc29f0542 0x1c0a5ccc3ed07d2) (w 0x1c325cdc29f0542 0x2e7e38b8b9d877a 0x2e8639281cb1721 0x195c3b588670cc9))) (q (q (w 0x2e5a5d2c27f1747 0x2e2614f829d1712 0x1ee25c8c7251721 0x2042168c2d10eb6) (w 0xc4a408c4cd0ed6 0x9fc3324ba78736 0x2e9e17c8ba69753 0x1c225a2c3b91689)) (q (w 0x1dcc2394bab8e2e 0x2ebe38b870c975b 0x182a5d8c3ab0e19 0x10c3054bb38d82) (w 0xa8414e8b60976b 0x19c0748146976f 0x141c1fe88869773 0x181a5cccb990a02)))) (q (q (q (w 0x2ed2256c4a9095a 0x172c4b24bb58082 0x2ef62f885f89777 0x2efe238846f0999) (w 0x2f06243848d0bfd 0x2e925e1c1370655 0x1ed44364ba5891a 0x1bf25e2c6571752)) (q (w 0x1c025e3c65d0cb2 0x17e25e4c3930dca 0x10b430a448d891a 0x2f3603884549797) (w 0x16a42ef84a70df9 0xde01b83ee979f 0x93a5e8c071028d 0x33c280401f803e))) (q (q (w 0x1df40a040cf81be 0x51c572825297a7 0x1876341861c95cb 0xda5eac6b9179d) (w 0x120c3a7403783e2 0x2eec4e0448388fe 0x21bc33f474f92ca 0x13343b2881497af)) (q (w 0x17e23b2c4850136 0x1bfa5ecc6570cb6 0x10cc25f4bdb8dca 0x172405884d70d0a) (w 0x414109832a897f 0x2f7e00883f097bb 0xa624e0c7251381 0x1eca5f0c09f0cde))))) (q (q (q (q (w 0x185a5f1c2c1058e 0xf7a5f2c687046e 0x29e422b4be78752 0x2f741274a798bbe) (w 0xf443d1825097bb 0x29ee53d85e08f47 0x27fa10fc21f0c15 0x13c427f4bc99792)) (q (w 0x1c543f183cc97d3 0x2fb639f814697d7 0x2fbe1e889e30e05 0x2fc62cd8589101d) (w 0x147a5f9c77f1771 0x93a5facb95170e 0x7541f14bf7843a 0x84c30d4bf985e2))) (q (q (w 0x28f4255860a97f7 0x2ff610e85f10c4a 0x258c4e0c5cb1381 0x18ec216846897ff) (w 0x134426d880e9803 0x301625285dc9807 0xf42598cb31028d 0x85c1284bed97da)) (q (w 0x301e38e8b56842f 0x1ec2604c7d310b9 0x2bd2605c5a90b46 0x2dc2606c5a90b46) (w 0x27d43cf4b7189e2 0x303e44c870293eb 0xdd2608c1371399 0x29341bf88ed0572)))) (q (q (q (w 0xb6c13a437583aa 0x132c53c437f85ce 0x51c4b785de91db 0x10a42178bde92df) (w 0x2f7e149865e94f3 0x1374609c40908d5 0x12442098466982b 0x185415a823c982f)) (q (w 0x26542ef423d8c36 0x21460a4c19820a 0x11a40158460810b 0x305620984608057) (w 0x17744e8c9d10a01 0x12e02584629837 0x65a60ec9cf1629 0x2bc0614c1f8142))) (q (q (w 0xefc38540c385ba 0x2d22611c68b1843 0x2edc1e84b498772 0x12b625685de984b) (w 0x309e4278a3109fd 0xc4a602cc050bc1 0xc5a614c3950446 0x1d244ef8c2b844a)) (q (w 0x181a616c7b30f5e 0x12b4617c4a70946 0x30c616583d2895b 0x141a43fc63d10fd) (w 0x185a619c3ff01d2 0x116e37c861508b6 0x183e30784b90871 0x1c4261ac7370dc1)))))) (q (q (q (q (q (w 0x133c2f64711837a 0xadc05a4c378b7a 0x16d461cc1ab0352 0x12dc21d4c3b88f2) (w 0x30fe2cf8510987b 0x256081800b0129 0x2aaa1eac3ab07a9 0x225c3814a5794ae)) (q (w 0x310e2b785e89883 0x10e2622c12b02b1 0x13450a4c47809e 0x312633486b6942b) (w 0x312e194804d02b5 0x31362ee88e70a25 0x1bda627c12b0a41 0x1c6c1ea4c518cde))) (q (q (w 0xad4309823e87ab 0x1c6c3854c5380b2 0x295e3988a5698ab 0x148a62bc71d0dc1) (w 0x12dc21c4c598256 0x57262dc5230a42 0x317603b81cf0242 0x181a62fc6450dc1)) (q (w 0x291620d8967148a 0x1fae58d87eb0451 0x259a630c9cf1551 0x25fc4b84ac39586) (w 0x185412a861698c7 0x319e1dc861098cb 0x2b5a634c4150ef1 0x552635c9671366)))) (q (q (q (w 0x2d7a636c0f90102 0xfdc4444b5f8572 0x31be02a823e9113 0x2b4a638c2130645) (w 0x31921bbc37705ca 0xa0c5d14c738c6a 0x1b84365854e98eb 0x145c4e3860698ef)) (q (w 0x31ee4e3860a98f3 0x1c321bbc3771499 0x5840c04c7d945e 0x1c86390870c98ff) (w 0x140a640c4e50d6d 0xfdc2834c83944e 0x67c0d1818e990b 0x321e27285ec833f))) (q (q (w 0x157c2804c898a5e 0x43c28a455f8ab2 0x323617983069917 0x2f4e1838bd30f89) (w 0x502448c1b71121 0x6dc2bb8c8f9116 0x21c5394c9181ca 0x325629c899e9927)) (q (w 0x179264bc1c30281 0x15dc2834c998e6a 0xe5c4cb4c9b81ca 0x169c38849978b4e) (w 0x327650f83068e23 0xaee38782bb035d 0x179264fc97f151d 0x17aa650c4e50a5e))))) (q (q (q (q (w 0x32963978ca389d6 0x179a417c089105d 0x10ac30a4ca789ca 0x32a605981ae8857) (w 0x1462655c52d1425 0x3c418345198b6e 0x32be1c386f6995b 0x32a2658c2ed14b9)) (q (w 0x17343874ca98b7a 0x2e43b24cb38d12 0x30560158c148ecb 0x3204272852f0cda) (w 0x20e641c882c9903 0x21423acc75910a1 0x7441f04cb58eae 0x32e63638916996f))) (q (q (w 0x32ee29084b70a45 0x298a65ec52b0a41 0x26e40c04a63839e 0x1ef41834cbf860e) (w 0x14c44544cc190f2 0x73c04681549153 0x331617782649987 0x1242663c2cd07a1)) (q (w 0x114a664c42d0c7e 0x15c2904ccb8ffe 0xbbc1304ccd8a3a 0x15429a8522999f) (w 0x334e02a852299a3 0x17a266ac4df0bdd 0x285460b4cd783be 0x18fc21886cb0d92)))) (q (q (q (w 0x7342f44cd9800a 0x18e4341845a99b7 0x3376341870a88b7 0x17a234cc69907c5) (w 0x4840aa4c3f987e 0x15a62b5856899bf 0x338626c840708c5 0x28de3498a370019)) (q (w 0x28da671c2ad0d65 0x1f4094842f19c2 0x33862d8856c946f 0x15b264ecc9d0a05) (w 0x12cc38745b38b66 0x2f461c4ce58962 0x6a40ab8049096a 0x12d632886e08093))) (q (q (w 0xc5261cccb91235 0x1f4c6074cb9872e 0x8f4668861a981f 0x1c0a668c63f085a) (w 0x28406349bd937a 0x134435a4ce789c6 0x33ae38b8c2299d3 0x55a676c1bd0799)) (q (w 0x8cc1314cef80fa 0x312e0938c4a99e3 0x33ce2cf84c10bd5 0x56267ac09308d5) (w 0x13c62c4cf783a6 0x33e6049815c809f 0x12642094cfb8a8e 0x263a24cc4610056))))))))) (q (q (q (q (q (q (q (q (w 0x266418b4cfd81d6 0x3406050818e99ff 0xc5c1c880cb150d 0x1de2681c3131852) (w 0xb4c4f64d058842 0x1a1c16b86ae93db 0x104a683c6f71536 0x114a284c0350a12)) (q (w 0x3426507841b048a 0x342e1cd839d13fd 0x343613382ab04c5 0x181c30582a5044d) (w 0x343e19c89c8844f 0x34461c387310ded 0x344e07080f30e99 0x32670c58119c1))) (q (q (w 0x1c2a68ac4cf09b2 0x266418a4a2f945e 0x26664bf8983021e 0xc1a68bc36104e9) (w 0x128c212480b9016 0x346e3d886e89a33 0xc921edc4ef07b5 0x2fac0a04d1d8466)) (q (w 0x1aa6354860097d7 0x2fb603582cd17d9 0x99a68fc3f70bf9 0x10b43194d2180b6) (w 0x276e4ed85128c67 0x572691c06b028d 0x2b242894d25809e 0x349e54086fe9593)))) (q (q (q (w 0x51a694c4cb0bc1 0xeac5284d2b8366 0x185c25c843694a3 0x33a63448ce89a5b) (w 0xf82697c5490dc1 0x151c4fb4d3183ba 0xc2e1b3830a93ef 0x173a699c3671469)) (q (w 0x24c2a645cf8a8e 0x237269ac15902aa 0x2a3a46ec8e10d8e 0xd0c65b48e1882a) (w 0x34e63458b3e9a6f 0x17ba69dc09302ad 0x1b8c3db44b18962 0x139429d85ee9a7b))) (q (q (w 0x128c35d8a8e9a7f 0x287c2804d41979e 0x351608f85629a87 0x1abc35b84b30939) (w 0x29c602d8a709a8f 0x352633684df0d6d 0x14226a5c3871439 0x1c5c66e4509892e)) (q (w 0x351629b8d4499bb 0x201a6a5c7311a95 0x14d466448078a8e 0x20be2a3882e9993) (w 0x28da6a6c00b18b5 0xcb45964a378a6e 0x21860028860865b 0x2fb2596c6291715))))) (q (q (q (q (w 0x3bc04b4b8b837e 0x3be3978c80812f 0x28f25f6c63d1a0d 0x1fc4304a3d8c4a) (w 0x120e240848290c3 0x32062338035182d 0x341e47480911145 0x353e24b849b0325)) (q (w 0x35462b8857508e5 0x291254ec5f11539 0x2a1a522c855104a 0xa7c1aa80cb176a) (w 0xc5c1268309060a 0x1f4c3d487571532 0x2a1e46e821d05e6 0x2a1c126827b0609))) (q (q (w 0x87417987a90eae 0xa9c4fa824c950f 0x28f410e8625176e 0x2ed4065874893eb) (w 0xc242fe83170042 0x1e7c50b89771306 0x17c461c82f30f42 0x237410e862503fa)) (q (w 0x2a1c00c8308976f 0x2a1e61c82f30eae 0x17f42fd84891751 0x93c1268a8710a2) (w 0x1ecc3ad8867176e 0x27d42f8821d0c4a 0x28f432c81fd05e6 0x13e436249f591ba)))) (q (q (q (w 0x12245d144f98dce 0x2c6c2788400976f 0x2edc37384f90d8a 0x110c244827f13ea) (w 0x2a1c42885fd0bf6 0x28f432c8bfd1872 0x182c127803f049a 0x23742f8821d0c4a)) (q (w 0x13e610283088803 0x13bc1fb895f09fd 0x1fae46e87ea8cb3 0x328a4afc7190e11) (w 0xba435b4a3d8e46 0x287c1864bb78cde 0x213468485fc97fb 0x205c40e8a3b0ffe))) (q (q (w 0x328e2f884ef15ae 0x33fe4c1897f19fd 0x2b5c2818d131aa1 0x32d42fe4d0991ba) (w 0x13942a94cb58612 0x25c26a9c5e90bd6 0xc4a4c8c1411322 0x18221abc35506ae)) (q (w 0x106c3034af395e6 0x43c0a146078be2 0x1ec11882629aab 0x356631d84669aaf) (w 0x2e00580050205 0x144408484211509 0x16ba542c8dd12e2 0x14523d5c7ab106e)))))) (q (q (q (q (q (w 0xbec18b48378836 0x1a3c38942fb8222 0x17e414186648e27 0x17a2141c6bf0bfa) (w 0x164c2f544b18962 0x25dc3404d5b89be 0x30c60df8c309abb 0x64415b82951a2d)) (q (w 0x63e0d589f3031e 0xc541898041022d 0xade0978520852b 0x10924f9c1d70351) (w 0xbd44bc4d178fee 0x138426a800892f3 0x358638c8b9c9abf 0x2962413c8dd104d))) (q (q (w 0x23744064a5991ba 0x263646e898c901b 0xa58dc8dd1635 0x23743a0400391ba) (w 0x221e46e88868e83 0x1d123a6c8dd0e99 0x23743a4474591ba 0x1ece46e87b28e93)) (q (w 0x1eba3dac8dd0f69 0x23743ad47af91ba 0x1da646e87688eb7 0x21da137c8dd04dd) (w 0x23745cc487791ba 0x2d0e46e8b429733 0x27fa5e4c8dd1791 0x23745f149ff91ba)))) (q (q (q (w 0xb4646e82d097c7 0xe7a5e2c8dd1789 0x23744ef439f91ba 0x30b646e8c2c93bf) (w 0x342a681c8dd1a05 0x23744054d0b91ba 0x237646e8d129017 0x22a2689c4c10d6d)) (q (w 0x14b449c4d63826e 0x150c45a4d65917a 0x2462295cd650a56 0x8c413248b581ea) (w 0x3e448c4d6580f6 0x1e6c0f74d6781ea 0x1d243d94d698e92 0x19fc3a2886e9ad7))) (q (q (w 0x259c54784ab083a 0x204416589fe9adb 0x35c60758abc9adf 0x35ce49384cb1149) (w 0x35d628188dd08e5 0x2a742fd84890cc9 0x1ac2244c1fd0be2 0x1d726bbc2930512)) (q (w 0x1d603a875d9636 0x228c0ed808d02b9 0x346a6bcc8cf117a 0x273c3db8b990ab6) (w 0x16842b88c1a9a37 0x35f62d387029af7 0x47448c807b02b9 0x43c4c84d7f9926))))) (q (q (q (q (w 0x19b426d86ac9b03 0x36163a684729b07 0xff406580430946 0x14444b885d90042) (w 0x282c421850109fe 0x224c44a8897139e 0x2f8a6c3c5a709de 0x105c2274d898722)) (q (w 0x349c54c4d8b8986 0x349e111867b073a 0x1ada6c6c1310a41 0x66c0cb4d8f8cce) (w 0x7f4184419b832a 0x34e669c8c549b23 0xa6132802904bd 0x231e07580e3118d))) (q (q (w 0x364e0f485330bdd 0x1864577c1f315dd 0x365e18085fe9b2b 0xe3208ac7410229) (w 0x186a1c6c27104e6 0x2bd26ccc235086a 0x19fa6cdc5a50b42 0xce41934d9d8542)) (q (w 0x32b61b78cac9b3f 0x142a6d0c3f51b09 0x3f620580fd0a82 0x1506179810f0629) (w 0x94a6d1c6c1155d 0x1fa42124da583fa 0x4ac19447e995ea 0x574069815e9b4f)))) (q (q (q (w 0x36ae10e8a989b53 0x27d26d6c77f0285 0x36ac182839b050a 0x28ec4c18a1705e6) (w 0x1e844bb85fb0f3e 0x27d631285f103fa 0x31be1928c6f064d 0x9323acc7590bf5)) (q (w 0x1ff44ac4daf93ea 0x25662ac89fe8ffb 0xbcc1298a6d0609 0x43c67f4a6d83fa) (w 0x345e3a68d1699ff 0x144a6d8c0f902a9 0x1545944db38222 0x31161998c449653))) (q (q (w 0x14e02b80530781 0x55c07c80f507e1 0x48c4d64db583b6 0x27fa6dbc0930a8e) (w 0xdb43da4db9872a 0x26ec1e54dbb86d2 0x8740fe8dae9b7b 0x23c2344daf8c4a)) (q (w 0xbd417b898c9b7f 0x370e3a28c0c9b83 0x2a726e2c5371b7d 0x4141954dc787ee) (w 0x2b0e20d8ac29b93 0x2d2a3aec75d00e5 0xf425a5c4230226 0x46c6614dcb8386))))))) (q (q (q (q (q (q (w 0xef45344dcd81ea 0x2ece5d983129b9f 0x55a6e8c1250a3d 0x452623c523188e) (w 0x1646694dd381c2 0x25fc51d8ac299a7 0x375618083d29587 0x2d82651c6271945)) (q (w 0x2a123dfcaa50f7e 0x37662818dd787fe 0x99a6edc213154d 0x28c44ce4ddd83ea) (w 0x3c46efc3070f8a 0x378e075891c9bc3 0x2c062fc8b01089d 0x140a6f2c1fd0609))) (q (q (w 0x37a60758de787ee 0x5026f5c9df0f5d 0x16c6ee4ded820e 0x24726eec4570bfa) (w 0x179a6f7c0eb07ee 0x163e2c785bb0a52 0x94a6f8c74917c5 0x17f26f9c1f9058e)) (q (w 0x1eea6fac1ff07fe 0xb3c03480610e82 0x37e60678b429bef 0x37ee3d7821b0e89) (w 0x37f6084810d0e99 0x154a6ffc33107c9 0x38062f585e909ce 0x380e0f787690f2d)))) (q (q (q (w 0x38161cc83930f65 0x20326ffc3a91bfd 0x32ba703c30d03ee 0x21c2657c7330b2a) (w 0x2de45d148718126 0x382e35c86089c13 0x1d126d8c0871b61 0xe443d74e0d8226)) (q (w 0x2d2e1128b4a9c1f 0x384615182a70c11 0xa5614a80030edd 0x118a3b7c4c513fd) (w 0x2a1c1274e138982 0x272a543c1fd0be2 0x71466349cb87ee 0x385629b8d3a998f))) (q (q (w 0xd9270bc0f30e89 0x16fc6b04e198766 0x1d3421185149ac3 0x123427f4e1b9bfa) (w 0x20cc2be448d87fa 0x2b421d4e1d8f5a 0x12ee23280c50976 0x119c23284e50aa1)) (q (w 0x3886238857c9c3f 0x20d42be84710849 0x4346fe81b50fee 0x387c02d8143028e) (w 0x109609e850d082a 0x8aa68ccd190a21 0x387e1278253053a 0x93a711cdfd1aa1))))) (q (q (q (q (w 0x110c3f54e25808a 0x110c3f64e27803a 0x14540a184a9003a 0x140c24389710abe) (w 0xf2a714c4ef0a02 0xdbc1864e2b8546 0x9bc3ec4e2d83fa 0xa14332426f86e6)) (q (w 0x80418647d9861a 0x1cbc4fb4e2f86da 0x1a3c6104e3183a6 0x199c32386b69843) (w 0x87454487ea9c67 0x3612544ce270836 0x2daa71ac3f9082e 0x6400f4b6b8666))) (q (q (w 0x1b8c33f8704803f 0x38e616187ae9c6f 0x38ee0fb836d0619 0x374e61c80f31ba5) (w 0x12ac71ec6e308e5 0x45271fc7030e02 0xa141b94e419872 0xa164bb85ff1002)) (q (w 0xdce0fe87d90d01 0x7b23ecc3a907c1 0x390e0fe82f303ee 0x391637283550e01) (w 0x8a2723c4a30bbd 0x20cc3b587ef082e 0x1dae243857d1062 0x23523f7c1df13ed)))) (q (q (q (w 0x1ff43858a2f0756 0xb261648e389063 0xb2414e875d049d 0x20ce61c87450f5e) (w 0x93246ac46d1c41 0x20ce61c898d1066 0x21e2065c0cb1c81 0x1faa373c7af0dce)) (q (w 0x38862808503090e 0xd662ad83591009 0xdca2adc38707c5 0xec466e480590da) (w 0xfd420e8e349c73 0x39062a38c869c6b 0x38923f7c5950fdd 0xec1274e25807e))) (q (q (w 0x389671285150082 0x2e3a724c1cd1aa5 0xbfc43c4b8f8756 0x7dc1b8830c90f3) (w 0x36ac37d860c9c97 0x15642be46fb843a 0x18c229457d9782 0x1a3c4af4e4d883a)) (q (w 0x2d360888b4c9c9f 0x9d21d2c7fd0749 0x1ff44c542758ffa 0x159e3fe85669317) (w 0x2b4a1d1c7fd0745 0x1ff45744ad38ffa 0x2a6e3fe8a9a95d3 0x29921bdc7fd06f5)))))) (q (q (q (q (q (w 0x1ff442d4a658ffa 0x24863fe892090b7 0x19d2196c7fd0659 0x1ff455546758ffa) (w 0x29363fe8a4c9557 0x2cfa5b7c7fd16dd 0x1ff45ad4b3f8ffa 0x2d9e3fe8b6696b7)) (q (w 0x221dac7fd0769 0x1ff444140098ffa 0xb963fe82e49107 0x42006c7fd0019) (w 0x1ff41ba40118ffa 0xdfe3fe837e86eb 0xf5252bc7fd14ad 0x1ff455843d58ffa))) (q (q (w 0x29e63fe8a789563 0x28da63ec7fd18f9 0x1ff41bb4a378ffa 0x28be3fe8a2e86ef) (w 0x2fb24f6c7fd13d9 0x1ff468a4bed8ffa 0x357e3fe8d5e9a2b 0x36520c7c7fd031d)) (q (w 0x1ff45774d958ffa 0x1ff63fe8d3895df 0x1d741238ba70591 0x4a164cc390e8a) (w 0xe543d9475d8236 0xb743438b44974f 0x75c6524b45846e 0x394600880129a73)))) (q (q (q (w 0x13642678d150012 0x37fe1768dfe9a2b 0xf941f383830749 0x26cc41b438385da) (w 0x24c3298aca9367 0x2e843458a649ca7 0xec439282ed0e1e 0xf9c16f83a48e4b)) (q (w 0x27b41f24ba187c2 0xe141bc83a51cab 0x27b238dc71b1742 0x395e1f383e10742) (w 0xde459f89ed1109 0x308c5ad48859cae 0x395e2f885fa96b7 0x17ac37b869712bd))) (q (q (w 0x9d40cc836492bf 0x347284e5996ce 0x151c69d4e518012 0xda41b687b29a77) (w 0x21c62a388709cb7 0x145272ec6670c01 0x151c7294e5f883a 0x39862f885fc9ca7)) (q (w 0x22aa15dc3bf0575 0x229e46188a701e2 0x1c4a455c0eb1171 0x44c72f4713877e) (w 0x71c0e988c89cbf 0x398e54d86f69193 0x3996177865304c9 0xe0a733c1051399))))) (q (q (q (q (w 0x105443843838e4e 0x1c6454d895e8e4f 0x1c6438683bb12bf 0x28360938a0c8777) (w 0x39a616b82e304e9 0x9d2735c65304c2 0x65c0c8809f02da 0x23742814e6d9536)) (q (w 0x16bc243883b1cdf 0x1c6a2d7c5590f56 0x1c6c480483b83a2 0x9d238dc8d311e6) (w 0x297a469c3b90766 0xb7c72c48f3820a 0x39661d583df05a6 0x51c2ef805b1c25))) (q (q (w 0x12dc25c87089c27 0x294438d4e718876 0x1a5c3458e628e37 0x65c16a8a9a8d2f) (w 0xb5626e80a1018e 0x12ee5c684130975 0x19bc133828f0ded 0x39ce38b865305c6)) (q (w 0x5ac0c74e7596ce 0x39e62a389ac9cef 0x388273dc3f31ca5 0x8041824e7d8046) (w 0xda43d94e7f86da 0x165415d895e9d03 0x393e727895e9d07 0x3a0e38c85bf1d05)))) (q (q (q (w 0x18f434182e30d5d 0x393e2ca8e4e9d0b 0x14421d0c3a104e9 0x2d5413a47278e4e) (w 0xa8c0f74b559536 0x36563438d949d0f 0x3a2639981d91109 0x39da66fc07b19bd)) (q (w 0xb7c1d14e778236 0x34de69b83e705bf 0xe141bc89ed16dd 0x3a2e3998d3716df) (w 0x7ba1d0c3a70741 0x151c67741ef854a 0x33be1fc8da0874f 0x368606f80e90e99))) (q (q (w 0x3a3628183f71c51 0x39e2007c00f1ced 0xa9c33f4e798126 0x273c2f8848c9d1f) (w 0xa441084e9192ee 0x295a148cb8d018e 0x74c7454e9383a2 0x3c446481549d17)) (q (w 0x36741e548c981b6 0x134c2f54e958dfe 0x2bac13a4e978e5e 0x1cec5b24e9991a6) (w 0x2e5e5cb83ca96cb 0x3a6e20d8b250a21 0x2a6c6a482af1b05 0x241c5b28dfe855f)))))))) (q (q (q (q (q (q (q (w 0x77452b4b658ba2 0x19d61d986749bff 0x28365068d571aca 0x34ea6abc4d10939) (w 0xa041034d3b83be 0x2a640f787029acb 0x1ebc1ce8e3e9d3b 0x8c140874d0e8a)) (q (w 0xc2418384871c8a 0x3a7e61c82f30a06 0x7be54c81ef0e09 0xeea750c37f07c5) (w 0x29921ddc59503be 0x48c67b4ea385a6 0x3a96469832699ef 0x3a9e41b89c7141d))) (q (q (w 0x34b63208d2d0c35 0x3aa646780e51179 0x2722755c9ab134d 0x121c70e4ead8a8a) (w 0x1c442bb89d09d5f 0x264282471189de 0x33e204cc57b07fa 0x167c5ce49d18a96)) (q (w 0x3ac62bb8a5e99f3 0x2462732c0911cc9 0x104a759c11b0242 0x1a1c30b4d4f9a9e) (w 0x3ade2c1880e9d6b 0x17b42f48d5b09a6 0x1354270880e9d73 0x3aee02d845289ab)))) (q (q (q (w 0x13bc2818b11131d 0x34a60e28d289d7b 0x343275fc2eb1145 0x31ec6454d0d8ca6) (w 0xf3e16283ce98f7 0x203a760c4eb0bdd 0xff470e4ec38b7a 0x3b1e2de8e969d8b)) (q (w 0x233c75481b50dbd 0x17144074ec9917a 0x169c4cb89709d97 0x13bc4d98ad69d9b) (w 0x1df45508e289d9f 0x3b463e587d1139e 0x337c0aa80871231 0x2cae3288b2a9da7))) (q (q (w 0x2d2c3a64ed58a92 0x4a76bc96908e6 0x366a76cc08700f6 0x309c2fe4edb8e8a) (w 0x309e10982628bfb 0x2b9a76ec9c70c0d 0x106c303844f0cee 0x2b9e0228d168c0f)) (q (w 0x20b276fc7cb0629 0x6d475e4dad9b5a 0x8944154ee181ca 0x25fc645482b8846) (w 0x25fc51d8ed69dc7 0x3b960878ecc9daf 0x11943ce8415044d 0x12b41f984c11aa2))))) (q (q (q (q (w 0x216441e85030bbe 0x2094414897f139e 0x320c1018ba2844f 0x341454283ff1452) (w 0x35ec2d38575044e 0x80e2f881c309de 0xa2469680050421 0x1e760fa8c26844f)) (q (w 0x309e27783db1d4e 0x89e131822704c9 0x992513ca2709fd 0xec43904845908a) (w 0x26ac4784d058b3e 0x3b9e6c58d509d4f 0x203a774c2a50dfd 0x341c6674eeb82de))) (q (q (w 0x2542667c2431146 0x10745924eed8c32 0x2c946454eef9cbe 0x3bc60e685ec964b) (w 0x3bce2a2873509ca 0x336a77ac1e31949 0x225c4254cdb8b2a 0x14444148aa110b2)) (q (w 0x212e21085ad0cf2 0x17c43038663144d 0x1ffc40b8a3b07ee 0x289e2778ad7103a) (w 0x21c40f484e50acd 0x28c456b45679ca6 0x3bde5ab895090e3 0x164c75b4ef98b3e)))) (q (q (q (w 0x19a420386009d6f 0x3bee2cf8b568cd3 0x25fc7678ef912e1 0x3b3e2778ad7102e) (w 0x39a22e6c5cd1d95 0x3aec6134ecb876e 0x1ffc20d894d16ee 0x13bc49388371052)) (q (w 0x3aee2a589c8984f 0x293a77cc54f0969 0x8145124efd8246 0x16b401f87e89dff) (w 0x20940a189710a2a 0x2e5a780c4ef0eee 0x38bc102880b0732 0x224c4108757061a))) (q (q (w 0x2e5e281891d0fc2 0x10ea3aec1210eb9 0x3c0e233846b095e 0x140c5148879102d) (w 0x16b42108c7890f3 0x3c1639a896098f3 0x39de46f8e771da5 0x83420686a904cd)) (q (w 0x38a2354c6490116 0x1f144bf877d1462 0x3b4e4bd8e298f7a 0x367a783c2331a59) (w 0x43c7694d9f91a6 0x10346788f029da7 0xcdc08e8127041a 0x233a781c0930c9a)))))) (q (q (q (q (q (w 0x34ee06d80f11a76 0x84c1198a0f12a1 0xc5c2548ae69e13 0xbcc277851512e2) (w 0xec6e9891c95cf 0x259c6138e9b104a 0x2534277843d07ee 0x3c364e889269e17)) (q (w 0xd2409e81c71e16 0x3b744b34f0b8b4e 0x3d455d83f09dbb 0x24c0ad8c8101f2) (w 0x296476e89270a96 0x2344785836d06d2 0x13ec2bb85750ae2 0x253448d88e309de))) (q (q (w 0x3b762d3830f0692 0x31aa785c0f10e21 0x105456d4c6b89de 0x24c0ad80db1902) (w 0x3b7463589270a96 0x169c0918a4f12a6 0x3aac27d89650ca2 0xd244a68f051286)) (q (w 0x2b6e4b0871d12c2 0x16c20b81c514f9 0x5546a88d73114a 0x3aac06d88dd1986) (w 0x1de2661c43d1236 0x225c4bf874d1c7e 0x28945188817040a 0x13bc2ba8cc30a06)))) (q (q (q (w 0x4141cb85a71236 0x71c76681130222 0xfdc7558f0b11a2 0xa942638bc89e1f) (w 0x1c0c5088d8b0bb2 0x1ffc41f8a671cfe 0x273c3e987571342 0x2b5c4108817103a)) (q (w 0x246c27783f71e1e 0xe5c2d38eab05e6 0x23440e38f0d1e1f 0x25947668f0b020a) (w 0xd244a68f051286 0x3aac56d890112c2 0x3bbc01e873c95b7 0x26044b84eef883a))) (q (q (w 0x1d146a88d9b1b16 0x15d407080f311ba 0x362c1c88db89e1b 0x8043e987ff062a) (w 0x140c5128821103a 0x3bbc2ba85711e1a 0x36e627782f307ee 0xbcc5548a1f1959)) (q (w 0x3cc76d8cc29e1b 0x330e2ba891b1d56 0x8143ff874d1dcd 0x330c2818a25103a) (w 0x36e40888113038e 0x240478688d11236 0x330e1fb84ef1d56 0x2b6e4b0871d15b5))))) (q (q (q (q (w 0x4144c885a715f1 0x22fc0e18eab01d6 0x2584782894315b6 0xfdc4df89669dcf) (w 0x25fc6ec4f1189de 0x51c3bb8775139e 0x90c2ba820300b6 0x264408684ef1af6)) (q (w 0x70c75580eb0b4e 0x249c6eccc1b0407 0x19442d389531e22 0x246c2778965149e) (w 0x70c75580eb129a 0x3c144a18adb117e 0x3b9c4b08339061e 0x27fa773c9610e3a))) (q (q (w 0xe441ca8a171c5e 0x1ddc24384a91e27 0xc746c089890dbe 0x24040878cfd1d7a) (w 0x35ec4a6891b1dce 0x70c75584ef01d6 0x3c144a18adb117e 0x36c256dc9610d92)) (q (w 0xaac1204ee7838e 0x4b409980129e0b 0xc5c3ce89f89e2b 0x252c7688e290c6e) (w 0x18de17980eb122e 0x243a3cec7d30a81 0x6dc55a4adb95b6 0x2b6a55acaa90aee)))) (q (q (q (w 0x2c8a56dc9610e6e 0xedc5754f1781ea 0x5bc269880e876f 0x356c46f818f0bd6) (w 0x34642ec418f83be 0x346626f880e95d7 0x17bc2f484b10b6a 0x106c52789509e33)) (q (w 0x132c4ee4f1b8a22 0x79c46788a31552 0x159a4eec1b103ba 0x249445e89411162) (w 0x203c75b8cd48acf 0x335675c85b50b7a 0x3ade2cf8bb111fd 0x34b275cc4db0d6d))) (q (q (w 0x293c78ec2330266 0x3b561a48ed49e3f 0x38a2631cc63102d 0x3c864bd8c9d07ee) (w 0x3c82643c545190d 0x43c17980eb09de 0x3c8e55f897a9e43 0x320a78fc3391e3d)) (q (w 0x254c2f886070cc6 0x207451d87ff1e3e 0x249c5bb8503102e 0xce458f86c91d5a) (w 0x181e32884ef0a1a 0x2ddc02d841508c9 0x50c64584eb07e6 0x2a842f988a50a06))))))) (q (q (q (q (q (q (w 0x3b440df89cf0efa 0x15044c487cb0fa2 0x181c480810f072e 0x194456d84ef12ca) (w 0x3b5445f80eb1236 0x1f32303ceab12c2 0x150451e87cb0ade 0x13bc0df83c7114a)) (q (w 0x105c4ac47cd81d6 0x360436f839507ea 0x1f344c48ebd063a 0x249c790836d06d2) (w 0x3ac48d84ef190e 0x285c65647cd821e 0x504468877712b3 0x43c3e681b1039a))) (q (q (w 0x16fc6e7890105e6 0x181c76a88bf01d6 0x258456d8eab121e 0x1f3632086e08c0f) (w 0x8cc7838a15044d 0x3b4a113c6410672 0x2d1c6454a3d81d6 0x89a6e7c97f062e)) (q (w 0xf1c3ce42278d92 0x3c842818ebd1042 0x1e7607584ef07ee 0x84c4b889c716c1) (w 0xc94082859f0cee 0xef44e6870d0e16 0x31de3288c769da7 0x3b7275dc3491d75)))) (q (q (q (w 0x169c0918c6b0ca2 0x249c48786071286 0x89c4a986c9129a 0xbf456d89611d76) (w 0x3b4a76ec50d1d56 0x3aec11389530692 0x25342868eab05fa 0x259456d89610d92)) (q (w 0x330a113c8bf1dba 0x19446138a27020a 0xd2448786071286 0x258445f8ebb124e) (w 0x330e2f9822715b6 0x89c48083491e1d 0x3aec49386071286 0x243c56d8961117e))) (q (q (w 0x89c22d8964844f 0x2c7c661895312c2 0xce463b422792c2 0x143421e879d1202) (w 0x246c303896115b6 0x3aac113813d121e 0x13bc2d38dd88f3b 0x31de0e18eab01d6)) (q (w 0x181c4a18ed312ca 0xc3c48782271236 0x249c32a8adb0672 0x992661c9610f3a) (w 0xc9422e8cf10cea 0x330c4a9823313aa 0x195456d83391a1e 0x19d64b0879d124e))))) (q (q (q (q (w 0xff425485a11e25 0xc746c089890eee 0x24040878cfd1d7a 0x3aac075891b0cea) (w 0x250c48782270386 0x89e4b08b1f0c0e 0xe0a303cea315a5 0x29945d041e583ca)) (q (w 0x77453283e68707 0x1e763318d128ceb 0xf921c1c1dd0705 0xb4e1c183af05a6) (w 0x1ad4574845f1495 0x4144538a5e8707 0x3964193859f14ca 0xebe52883ab1762))) (q (q (w 0xc5a22fcd131bb9 0x7cc12f4a5197f6 0x11741324ae983e2 0x97a5d8c23313aa) (w 0x134410986b717be 0x12742f8860908ea 0x2ba42f983af12aa 0x2ec45af867705da)) (q (w 0x205c51d813d05fa 0xe0c27780eb0a02 0xf821d7c5f305da 0x25561b3838f0362) (w 0x36c02d8105147d 0x13bc7888e9b184e 0x28fe49383f70be6 0x1c1414b86b908bd)))) (q (q (q (w 0x34dc1f2838f0746 0x26843ff884d03a2 0x23445548817103a 0x319433b86870cea) (w 0x19441768a3f12a6 0x169c471834509de 0x249c1fb8ed51286 0x3aac45f8b1f1d76)) (q (w 0x117e4b0822715b6 0x25ea33ac3c316c9 0x24042a08cfd12aa 0x1f4c3bf87570cea) (w 0x140a4aac3451042 0x13bc75689551642 0x2584113834515b6 0x2556755845f01d6))) (q (q (w 0x143427d843d1df1 0x197c14b8be6947f 0x127423a84d10d6e 0xbb41c18bb116be) (w 0x272432a86f90be6 0xddc4524297868a 0x26442bb81c111a2 0x3ac471810f14be)) (q (w 0x1b2414b894c8707 0x28fc49383831202 0x4f44aa89430b4e 0xd1456d8eab08be) (w 0x327214bc961044e 0x1c6c1b380f105e6 0x7945bb8ba111a2 0xf0c27786c903d2)))))) (q (q (q (q (q (w 0x79675d88e3068a 0x254a169c1dd05a5 0x249c328845b144e 0xb4c46885771d76) (w 0x7944a1834511c6 0xa8c140839e83cb 0x15044bd89f9062e 0x19d448082f3021e)) (q (w 0x140c41087d30eae 0xf0c2778ead16ee 0x25340f288bf01d6 0xa5c4b283450d92) (w 0x3aac56d8961044e 0x15dc53288d085a7 0xbb41d78b5f07be 0x22fc47183ab0ea6))) (q (q (w 0x2724364894d03ca 0xe7e1a289650caa 0xe7c4808d050705 0xb4c4a18a3f124e) (w 0x1b244a681e5117e 0x89c1a2829712ca 0x7964b08adb1d56 0x89e21184211b09)) (q (w 0xa5e0e685bf190d 0xb4e0f2872f1281 0x13bc7888a711d35 0x258a1c1c5a707ee) (w 0x3bf44a8439f8e2e 0x24940918383075f 0x13ec28685d10a9a 0x22f40f282d3073e)))) (q (q (q (w 0x117e0e288ec8707 0x71c0ae8d7900b6 0x3c2c4678ecd020a 0x233a32fc5a7117a) (w 0x25c4649882518c2 0x19d627781051d66 0x197c38dc7311219 0x1ec45a465f87ee)) (q (w 0x324c759815d1a6a 0x271478688cf038e 0xb4c2e8854d0cbe 0x143427d838311fe) (w 0x22f40f28eab09de 0x1e5c74e4383924a 0x1d4e39781e48cbf 0x79445ac6cf1295))) (q (q (w 0x11521c1c38311db 0x25643e5403d807a 0x3d4506891892ab 0x48c0e38d351b62) (w 0x283628684fb12b3 0x3aac4a08f0b119e 0x353a513c7530ca6 0x39a402c846502da)) (q (w 0x99c1318a9b0d56 0x376a02cc6531a1a 0xb8c3de82651306 0x1640fa82110612) (w 0x36c406d80f51232 0x3b3408281c71a6a 0x194c51388ff05e6 0x143427d8f0b119e))))) (q (q (q (q (w 0x237c0f28eab05fa 0x1d4c4a085f30126 0x233a02cc1e50e36 0x3acc65685cf01f2) (w 0xc543e58a1703a6 0x3c0c47f82f3072e 0x39e42a3850d020a 0x23fa2a3c733121a)) (q (w 0x2434354811d1d9a 0x151c39881051282 0x233c3268a0c823b 0x140a354c9411e16) (w 0x273c1848e210046 0x181477646ab942e 0x1c0c10984150cee 0x224c18987538ef2))) (q (q (w 0x36c35587cb104a 0x44c08881c71a6a 0x23fc17983971d9a 0x243478588cf0d52) (w 0x245c277850d09f6 0x25042d3864d087a 0x474398894b0a8e 0x79475580591296)) (q (w 0x20ac46e830680b3 0x1eb43ea839106d2 0x285c74887b708e6 0x17c475582f309de) (w 0x47675582f31dbe 0x4441ca82230635 0x346c3a687b50842 0x13e4280836906b2)))) (q (q (q (w 0x1edc7488e7f060e 0xbcc2778a17139e 0x1e4218dc5f11d56 0x81c2b881670f02) (w 0x4443a3836d06d2 0xc1c18485010002 0xbcc50b89cf0d56 0xe7a2a3c4ef1e1a)) (q (w 0x22f40f2838300b2 0xe0e2b9850080b3 0x16c046845f1145 0x26843a0865e88bf) (w 0x208440b82050fa6 0x36c7888503144a 0x90c1fb845f02ae 0x3c3446781c7122e))) (q (q (w 0x4142d3839709de 0x22d476681110226 0x17442a6892503ca 0x2864169850d09f6) (w 0x90c02c872d117a 0x1ffc01e445f9d56 0x397c20e88290e7a 0xc241b68206807b)) (q (w 0x117c1cf4207860e 0x3b14280445f83ca 0x285c4e78cad0a06 0x1454011876a8c9b) (w 0x32b418485030a02 0x1f4450b89cf1542 0xbcc27783150f96 0x1aa61ff8efe8cbf)))))))))) (q (q (q (q (q (w 0xe7a3a3c8dd0e9a 0xe7e16981e50b4e 0x3a7440b8605193d 0x13bc6c384ff0e06) (w 0x19946cb83ca8ed7 0x9a414e87e712ee 0x3a746b488991126 0x1dac2ba8d511096)) (q (w 0xe5c12184ef154e 0x1d043cb88dd10da 0x3840798ecd0226 0x15d471f42699d56) (w 0x2a8444c84ff0ef2 0x1f2c3e887d3139e 0x223c5b8476b89de 0xe5c3b582691422))) (q (q (w 0x3aac766811311ba 0x3a745518a8e84d3 0x11cc6c3884b1c7e 0x1dae755824309de) (w 0x228c66782ef0521 0x300c54181c50426 0x1dac2ab86e31222 0x1e5c13483fd09fa)) (q (w 0xe5c08988dd0e82 0x1c5c32989631d9a 0x24c48b81e505fa 0x233c17981c708be) (w 0x22f450c82d31e1a 0x13bc12180590e5a 0x3aac07980e1073e 0x20e44b842918be6)))) (q (q (q (w 0x17c411186e68f03 0x20fc1898e7f15d6 0x273c3e9875712fe 0x1b9e1798821102e) (w 0x1de438186051d39 0x2a9c302c97f1342 0x20ae423883d0fa6 0xa460f282911169)) (q (w 0x1d0455387970c09 0x208440b82050fa6 0xe5c2778503144a 0x20e676681110226) (w 0x2fbc0fa81c5199d 0x1ef433e829d0612 0x2a9c10986051ad2 0xe5c32982f30486))) (q (q (w 0x181648b87410f2e 0x2a8444c8e9f0ef1 0x1f443e98a17139e 0x1dac42586050f96) (w 0xff41cb84ef08e6 0xffc3a087970e9a 0x44c1218eab1072 0x18167668111122e)) (q (w 0x15c4373c6e70a01 0x1d343a287f70c0a 0x90c277883907fe 0xe5c21e89171d56) (w 0x181676681110226 0x20944498753154d 0x44c30285470f96 0x194c4b18ecd072e))))) (q (q (q (q (w 0x10f448b81e50e2e 0x286475582d308be 0x90c02c872d117a 0x250202cc291073e) (w 0x24344e287330b4e 0x1af443c8b968523 0xffc711445f8d82 0x151e27785030a02)) (q (w 0x20fc27c8e230bb9 0x151c41089cf0eae 0x2fba3a9c1c301d6 0x1ecc667867d058a) (w 0x2c1c702836903ea 0x194c0758e2f060e 0x1de420a8e1290f3 0x1f144bf877d1086))) (q (q (w 0x254411988790f7a 0x24943a486530406 0x14041f983f707fe 0x17442a884ef0a06) (w 0x23fc27d813d0a1a 0x43408489631b02 0x79438b89910ea6 0xe7c16980eb0386)) (q (w 0x80e755891700b2 0x20fc43cce470ef1 0x80c40b89cf12fe 0x26444b189170ea6) (w 0x70c1cf81e50e2e 0x3aac02c80eb05a6 0x17ec17f83cc8407 0x224c33287e712ee)))) (q (q (w 0x234c58782771132 0x2544119832b071e 0x37f4329886d18ee 0xfdc1fe83ff124a) (w 0x43410186c108be 0x1c5c4b18991020a 0x237c48b81e509de 0xb4c0e18d8111fe)) (w 0x3aac02c80eb073e 0x2cc1e50e36 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(5,954862087519248519),(6,119860593524871),(7,67103500276666613709832339),(8,119860593524883),(9,138548264091780),(15,10920940888539839766533),(20,8560118009301034123397),(21,8560262142083443769477),(27,108312969494662),(30,2109586025132540490203050914529287),(35,128450951049373550557331463),(36,549710667148427715454281367700),(37,65289669010057028514799751),(39,7969961814377993674887),(40,113260906021007),(41,628940642682630724100044357767),(44,636376139828978503962694705237),(58,178283314408939000453610389508),(65,70124486732194071404748933),(66,8560262140434175893637),(74,4300366066397728973297321344311428),(75,2048751176628746425861783922286597),(76,2048733844561317598386226358026257),(95,6494006103054195196039),(97,936844940499099788),(101,1992356458997481521156),(103,12544200348019135275027),(104,130869245464505973024653331),(119,5132024102819174754963721633185968),(126,990909029500002437),(138,19949268380100378662846468),(142,94294077235617489733082124423164789116072331030487062),(199,5192910944804581875716704366149780),(205,8228238752157111845004),(207,8228238735114278961292),(242,9297920179767735935061),(246,28318010464902690997973752619012672195767316824068),(247,4259864331906035996931539528247902600201306118),(259,6247705145133200958469876819853316),(263,810742502202318980),(264,1026919682631049348),(267,89464347790448513903558663),(271,108202698242201285109817351),(275,2150190460839210870385628521054212),(276,11953940561512800755716),(277,10847144912193109417990),(285,1040432681274491015),(286,8560329690579020873862),(287,1035923583082487942),(288,1035927981531652230),(298,1121523314164293729),(308,126472415526295751518474893130969820830882303966634005),(311,32038895677780574146494492),(314,102266259734690),(321,110025384135141628253405252),(322,567643494639579544455698294409163197153308),(326,15975263202941212065817),(328,9482766000938252165184),(330,51509329287318229683920247373133037572),(331,9445881520548568703133),(340,124825649438156246720233486),(343,5192923326320705526779693931708573),(345,8191183131675536392342),(347,122060287959187),(349,9445881505701805949078),(356,3456788386828373837507289138230258900228161540),(360,32038895664264827462058000),(362,344402313252265481938918461655029602459784),(367,869299743322611874),(370,869296994543485073),(381,1396163716931960851),(385,1866130252360779871084523250941964),(389,11364045558875070693396),(397,38091791514181170362702844479068406955535889498118),(398,26297272838392927807021076),(406,9445602261084834906272),(407,1121500773102297238),(427,1396149423549374502),(428,1837537925454864445),(430,155039394127890),(431,126035017979635242799349786),(441,7383678602128304713071653047050260),(442,9445602261634590720145),(443,9445602261633315610769),(445,851279847053607069),(447,106115355779234),(449,12544195844423333158932),(452,257520848017045989606124191776),(454,864795044384989340),(464,869299743725289634),(465,106115691282594),(466,1148524020670759074),(467,68009493665100585403318407),(471,9150413823508030365798),(474,9408879910273145970824),(475,9408839379524223475862),(477,631425892895669298396614860953),(480,628940642424331266672850813070),(487,96716463925156081618386961),(490,77078355922229802355146912),(493,31133566489239492302766102),(503,887298196832829572),(504,896305396087570564),(512,59488956659663841706005026728650768388),(513,12027736550504854511622),(520,954875284611965060),(521,1026937276964839556),(530,943700166284426835108253941089992363986299370690703754070738958712836),(531,1648386740299874350),(533,1071984270166843593),(539,963883583378350214),(540,1035941177416278150),(541,1035945575865442438),(552,19647332235247982129479712),(557,17114800359),(559,11601851327383811903033294147422178917572103274502),(569,15053020595190753755202),(571,923326993851793540),(573,106115154387079),(577,15385052987366054699085),(580,901327946835089235745211514921),(582,881516070503235683983752314957),(584,8560262140434176327816),(586,1153052362061488304),(588,586853704731496090487578239174),(590,1144045712428351662),(598,886471457437845056170932953120),(600,9445746396616225054880),(602,1153058408301527209),(605,21194338637369003116783712553315309419619660472456),(607,127008023109777),(618,1117016417277452433),(630,16710443045),(636,11363649242107861958661),(642,1866192158128120523177374324523020),(644,125359158239381),(652,68010194893611054185111712),(658,8191327264457543041159),(661,119311306506264),(672,11437373172956055117849),(675,462801633332184017079218392570527962292244),(685,77380587377136757713928349),(686,12986944727088527310875),(687,1531276106215890964),(689,1040450275608436886),(690,126035018123768025208995866),(691,77380402909684470376890392),(692,9445746396066468855963),(702,7221399456603135280277596391374876),(711,8302003224201131196573),(727,3791298203677352377755461649332632496630046726),(729,1148541614803345562),(742,140204377366732),(743,68009493773195773224362132),(762,126035018155287723565793317),(766,257522057164280582913217036324),(770,185593993900633548742355076151024284200378112277930004),(771,77378373749830215053623453),(775,1076488417469587590),(776,136901949841561),(782,1148545463832068262),(793,1040457422434017446),(795,22655851365175330273021807350732966630218793164822),(806,38091568499922208226345934496600907900795610349588),(812,257522056942897136030431387656),(815,9683563515260542841629544350213245661047360241684),(816,1144045712428294318),(818,200118431744044),(820,1044961021390299300),(826,2765586439158488986846003185833985987068993589),(831,1648378493358686254),(832,881506399244266231986032812052),(841,1013428127551529110),(843,633902378470244115926519922845),(844,77380071066462727657980064),(852,30528513261087326856183813),(853,567607605098280528745254893184366885879814),(866,1945622115810689074),(879,27808430166941764950343700),(883,1334651473968979820527472648106814300849062900611199538295565157826566),(884,1819523526945357882),(893,59489240672820323180530519413730222121),(899,9187383865151929393300),(904,38386973832974677137661972),(905,140203236507823),(906,3449113),(909,141304224743488),(912,1148554809076883646),(914,9408839382823362379933),(915,846818996364905741009292025938),(917,141303955062848),(918,101709120864280),(926,26297162157928486757777430),(927,2629913),(928,1769950938648330244),(929,11806208974137992675345),(930,1787965337157812228),(931,8295755617474168080316729261178886),(932,1823994134176776196),(933,3318039),(934,1842008532686258180),(935,1153060057501933694),(936,1445673074249875476),(937,9683574666994936188622765056676698160219438653463),(938,7674606730971398152334),(939,3547445),(940,267426484283635801780595769380),(941,1751958533056086060),(942,138548733993092),(943,3350793),(946,24483625863555102776827908),(947,3350799),(948,1769972931565568044),(949,1375078233097065871477786172104044220259822924041490676472162982223878),(950,2629943),(951,17614238560735380151424580822902341649),(952,3514653),(953,3350807),(956,12618144956902162473030),(958,3514649),(959,3547417),(960,28412966877252667945926678),(961,3219739),(966,16980574292),(967,3547421),(969,3252517),(970,3350821),(972,3252519),(974,1153049059767722065),(977,257511175503540295367743766536),(978,3481897),(980,3547433),(981,311992929976338370547801489474),(982,14794766178158820032578),(983,1783483730447679532),(984,14942340130748496445506),(985,1819512527466643500),(986,1842030525603495980),(987,1878068121400131634),(991,272378244514577812723161440294),(992,3449141),(995,12581062294478367522841),(996,19647332212727234408218646),(998,9445854489054595711145),(1001,3547447),(1002,1801509128435875898),(1004,9445602263833815474336),(1005,972895730905170070),(1006,107598382910851808959569961),(1011,3547457),(1012,2150187984958800258232302042628102),(1013,247610980104290664207699984388),(1014,2150183033198643116711202311913476),(1015,9445872500153563455641),(1016,3318085),(1018,3252585),(1022,9408978994413220372642),(1023,3481929),(1024,126034354072493372836585513),(1026,8276104624688978211725332103634964),(1027,1040455222470844551),(1028,1134992872366907445),(1029,51177427936563469212387987540404125700),(1030,51177427936563469212387987541813526534),(1031,136354073264332),(1032,262470492148165809933201719312),(1036,2941269),(1037,3449173),(1039,8117553784115428565140),(1041,136904298799288),(1043,7748194942241065255946334895611948),(1045,32247658256036790826518163918907031478987837997062),(1047,1031448023216103557),(1048,9445881514498435940416),(1049,27038962371691806019827908198121344988148683292676),(1051,12618036865013211799574),(1052,11601795565991746268765098377302270588044626427924),(1053,77078355922229801415622809),(1057,3514721),(1058,574473093789347041394067308676),(1061,38387232159450403762200638),(1062,3481957),(1065,65289410679057909577621637),(1067,3449191),(1068,3481959),(1069,633883637574137181230851162269),(1072,69823878703367138647023751),(1080,15827761329388399509577),(1083,983027757818548728225922727940),(1084,7140254969859233053838438837116960),(1085,9445746397716005191887),(1086,38386863152510234679238678),(1087,140203236188329),(1088,968375087236669593),(1089,633883637721715641268445642897),(1090,633901771793477301443631530144),(1091,262468981064678267941168398340),(1092,102762421323924269040902169),(1093,1265562078530797588),(1094,27808430103891370167140360),(1096,3579051193653321211912),(1107,810733705034899477),(1108,136904298913942),(1109,8412399899736201928725),(1112,119303454654488),(1114,16980574308),(1121,810733700538114069),(1123,954848886466486293),(1124,455608181404255965173260918805),(1129,105015642783906),(1130,1567305453124837404),(1134,15089819494550180372486),(1136,12618469232568678670418),(1139,2892119),(1142,74959636293042664477745237),(1145,5571340099208631459860),(1148,9445602264933327036576),(1155,138549270413376),(1160,4685909893919564873760),(1164,136349240836228),(1166,15384967400829514850324),(1167,119307279974472),(1168,9445602263833815302304),(1178,7674638264415596716168),(1183,8302003217603390636168),(1194,11474257655553352679453),(1196,41210773943022262201004370647586152601),(1198,1121523316177813670),(1199,5172640914601323059104852559003805),(1203,12618036868861838114889),(1204,12618036870511105556559),(1205,1013428677844263110),(1206,1013430327178879174),(1207,29319919473846178935898120),(1208,1540282755446382614),(1209,1720444882952806462),(1210,1117010917370028164),(1211,3416421),(1212,11363577188362718978073),(1213,11363577188362450542617),(1214,1148536666665377990),(1215,3383639),(1216,2810185),(1217,3383607),(1218,2547993),(1219,18740379584583234373206036),(1220,25691961310803128658108438),(1221,5192928284428129117191315299475606),(1222,2150190453584585897409895756611588),(1223,10330568524683647590420),(1224,28412966877236173258014740),(1225,1265563178176757782),(1226,13023973324872827199510),(1227,103670074941846170930438166),(1228,15237433991081979469849),(1229,1396149973036736534),(1230,1531274456680013844),(1231,122060287959193),(1232,3383679),(1233,1148536666665328775),(1234,2039860),(1235,1474612),(1236,2031797),(1237,181),(1238,8302007711854148894856),(1239,7969862735735947444360),(1240,13208364209916567396422),(1241,12581143376865792696342),(1242,136350247157824),(1243,1535779155818987590),(1244,2531613),(1245,2629941),(1246,38387453493361538668937248),(1247,1544781406935744532),(1248,17114521793),(1249,140204712845505),(1250,17248010304),(1251,2941271),(1252,9445854480807251869865),(1253,107598235323379625314820132),(1254,140200082071702),(1255,3416405),(1256,75263048690883548272599190),(1257,12654903335411828523040),(1258,1044962120432017577),(1259,1445708812874547232),(1260,11400380605617169367072),(1261,115465033918161135642271766),(1262,337592178876816052010961207455785266257973),(1263,14647012062339038109700),(1264,2810165),(1265,3137857),(1266,7010469897823791005838),(1267,1445688469291827220),(1268,160950945671151468505186172948),(1269,1153058408301666488),(1270,869296994543542434),(1271,8117540287063462060180),(1272,9445602263833815359648),(1273,8302034716959037333646),(1274,89767428043307229095829545),(1275,9445746396615218036889),(1276,11363577185613537116185),(1277,2072660),(1278,1855536379099480096),(1279,262470492037476332793191841836),(1280,2072628),(1281,7933005284632488460420),(1282,77380661434352123495448751),(1283,101167351906367),(1284,1121514518205350023),(1285,3449175),(1287,13208332683068834390054),(1288,1720444883154198590),(1289,140202229817497),(1290,127558852092039),(1291,3416373),(1292,101716168220726),(1293,1153060607593390268),(1294,1153060606586618013),(1295,2793781),(1296,1535756613347213332),(1297,25692699239112873404039188),(1298,25692699239113973116993556),(1300,257522057164249056065618214932),(1301,29319845709414273399390228),(1302,7010591510958125162646),(1303,9445881514498435940514),(1304,3514709),(1305,905324691513958536),(1306,1153060607593250925),(1307,8449622213886123122823),(1308,1013428677844189334),(1309,3383655),(1310,2150183032292206961374668081504281),(1312,77380587521269540660576461),(1313,9445872507302470000816),(1314,8438116297492067398187389888905289),(1315,9445746394416664543325),(1316,9445881507353825247385),(1317,77380034010840044710207624),(1318,9445602263833815302289),(1319,1040432681274646678),(1320,93700311349824331536810006),(1321,9445872504002324045993),(1322,115465033918152339079282710),(1323,9334921797192467628192),(1324,314470321470415540720478142508),(1325,8560262140434176311432),(1326,77380587377133459179020441),(1327,3468402264857574031380),(1328,1860016886029533206),(1329,7969898747490334834833),(1330,869298643609600157),(1331,11437553318590417354790),(1332,140754602959038),(1333,2793769),(1334,257522055762161382530610438152),(1335,11400556238304780271652),(1337,65288783381671362859958405),(1338,1387154318989631508),(1339,3449161),(1340,65894390187793823386845316),(1341,257520848017045989606123896840),(1342,257520848090832965900962103304),(1343,3449143),(1344,3137847),(1345,38387896201690914952200230),(1346,31240779577655527425639675988981227375052806209540),(1347,589428548463732511108972005697780283940902),(1348,27038940069584979865303311522569000223425096204294),(1349,1387141674270367780),(1350,1950094376940470304),(1351,12618144956902162448454),(1352,16711352344),(1353,2793801),(1354,139102919516317),(1355,11806488200064608370720),(1356,1396149973036736550),(1357,1139514621251829917),(1358,107598235332395619655786537),(1359,1932097572764876880),(1360,3514711),(1361,2810167),(1362,89464348029142593159110694),(1363,11437553318590417379366),(1364,12544222866021097578525),(1365,77378373745326616365777056),(1366,16020111946448387969286152),(1367,107598124629397786098835497),(1368,77378373727311666691178653),(1369,9445746397715736682656),(1370,29319919496391666742566937),(1371,9445602264932790042685),(1372,1540282755446382662),(1373,109413756493959),(1374,19647332235247982129446932),(1375,2531609),(1376,69521204589656107308613785),(1377,124825428261900238379884582),(1378,140754603065527),(1379,1157562006184059030),(1380,28412966863738020437475350),(1381,8560302678878136598664),(1382,3514697),(1383,99437875234398051556966408),(1384,120411020517526),(1385,9445602261634255175837),(1386,118208037290131),(1387,12544240884268099321929),(1388,1873515038850056200),(1390,9445602263833815408807),(1391,1531274456545517588),(1392,10330415389651463372805),(1393,106115221610646),(1394,257506036793989633953746812936),(1395,3813849396033140247262067262472163545237831684),(1398,89464237222577360865640456),(1399,1040433780048076967),(1400,1873533183275270176),(1401,886458763938104537795170590758),(1402,14610298737421724516418),(1403,17047691390),(1404,17249017982),(1405,16711745608),(1406,122060556427421),(1407,140202498285725),(1408,267426484283635819374929559620),(1409,1153058409308422328),(1410,15384967400829044949012),(1411,11363577184513824161817),(1412,66497856775238581375606917),(1413,29319845686869884097691656),(1414,1544788004810915872),(1415,1720444882952634419),(1416,2793753),(1417,1265558230038773780),(1418,12544222866021097775172),(1419,29319919505397767626555414),(1420,7674624745369370738828),(1421,1751936540138848260),(1422,89464237222577360865640473),(1423,16913473636),(1424,1135044008717492293),(1425,86321730322579),(1426,2109586025132282222282367259844616),(1427,1116998822943662096),(1428,7969822193993922060423),(1429,1121520016770400425),(1430,99135643833552435346219033),(1431,77380587521266241387438240),(1432,1607802660835196936),(1433,9445746394417134698656),(1434,9445746394417134690464),(1435,130857387212871),(1436,101167350997015),(1437,7969822190145161576581),(1438,1121523315909263513),(1439,1139516821281816738),(1440,127558852329543),(1441,25994340335139282386731012),(1442,127005875363985),(1443,127558851551271),(1444,127005942538415),(1445,108211478896886720403791879),(1446,1396163717401862163),(1447,104466222637213),(1448,1148524020201087142),(1449,1013431976379195542),(1450,626464157218722869561577939092),(1451,140754603008222),(1452,99135754491495030840434705),(1453,1153061707238965410),(1454,8191210148874247389329),(1456,13208364209916567396390),(1457,1148541614534877334),(1459,9408668240540165488790),(1460,1396149973036507155),(1461,1148524020133732502),(1462,118210453504183),(1463,633901772974109457857230741666),(1464,1531277205727518788),(1465,140754602934335),(1466,93701196901639454791712790),(1467,1135032463845400645),(1468,12987079838376621940768),(1469,140754602877118),(1470,1153060605445120093),(1471,314466089898014508338383159316),(1472,9408956492909435797708),(1473,108202698242201285109932073),(1474,1148536666665377993),(1475,136354408882380),(1476,14094708658021262041135),(1477,2398355975300804935697),(1478,62871559003799854209179781),(1479,1148557008100139191),(1480,1148524020469465248),(1481,999917878962102407),(1482,136353871487108),(1483,11602029736067659083385934140875356967766721724422),(1484,6896281739058667973788143892611076),(1485,1720444882952527919),(1486,140754602934455),(1487,140204712902839),(1489,4021795574921199894572),(1490,4021809092317285990449),(1491,122105418783589787358388268),(1492,200118431744049),(1493,140204713033950),(1494,10293760624173689438274),(1495,140204712902846),(1496,574474001701291445070431912105),(1497,886458763716739087169086742566),(1498,13208337187768711176199),(1499,9445872504002324045969),(1500,10330559509787811454981),(1501,138553432137854),(1502,13134568226422474448964),(1503,1513259508011958288),(1504,13134550210374026240036),(1505,118210252169382),(1506,4021732513529488326700),(1507,210015244607582),(1508,519972560299795235629690440237428496515116),(1509,1071984270166909129),(1510,99135754491495030974652441),(1511,115465402853049207104331808),(1512,10330505466592283009044),(1513,18135842874288826065534996),(1514,115465402853036562720612384),(1515,1783486482179801134),(1516,1603340298196131908),(1517,1720444884026376251),(1518,732917933985353545507426983944),(1520,76471494859125663271723153),(1521,14905446628855839596585),(1522,127558852468911),(1524,1531274456948449348),(1525,19647332235236435579551764),(1526,633901773380108981306104496285),(1527,38387453479834795660148768),(1528,1139547059999326365),(1529,15975263196342934249477),(1530,9150557956290641444996),(1531,89464348038150891455676424),(1532,1153027620231151761),(1534,1535760461839237140),(1535,136353871831166),(1536,8523368657784785150088),(1537,136354073288905),(1538,1585320401323024416),(1539,140204444541150),(1540,2941239),(1541,122408425186410819356295234),(1542,119688342092277903713206338),(1543,1400689310483333182),(1544,140202162454711),(1545,70125667467949770584162437),(1546,574473094970082798742581878982),(1547,574473094970082794893887996036),(1548,373896278838049340145084588064),(1549,29319919527918515347783700),(1550,15385021453372368724036),(1551,66498484090639526938181777),(1552,140754603008175),(1553,17181958319),(1554,7261894951168312449307894763348000),(1556,11437445232199360462895),(1557,11437445226701466550279),(1558,3456759802610970293228846808983953707041439748),(1559,13208337187768711651407),(1560,11806208974138261053457),(1561,12544240884268098854917),(1562,1121523865061171384),(1563,9445746394416597770400),(1564,67),(1565,68010157747887788702957702),(1566,1035950524204638342),(1567,6937217977759180293271517852745798),(1568,1927610466885681214),(1569,9445746397715736297565),(1570,65289927228437014676447380),(1571,4665489063924219245439207366377620),(1572,9445777926760882086064),(1573,7969822202789545279623),(1574,29319919527919614859411478),(1575,999917878961954969),(1576,1153060607593250989),(1577,131404995559591),(1578,1148557009173881022),(1579,1148554809748160696),(1580,972895730301067417),(1581,8486475169636828758150),(1582,972878684850626695),(1583,1153058409174204600),(1585,1535779155819012118),(1586,1121527164670107745),(1587,136901480013977),(1588,12618469232568678670421),(1589,31133566520768538924982345),(1590,55616491367525793297211525),(1591,8486358059002946240680),(1592,855785096552300583),(1593,1121527164602982497),(1594,4021795574921199894565),(1595,1422306283418573144362438614666294782729886793577055830041),(1596,314470019275912684101796749334),(1597,2109625644049759195788039638269977),(1598,9445881505702342918306),(1599,85839452097665674579779604),(1600,574473094970082794893888102536),(1601,267426484283635822124312592404),(1602,12544240884268099248148),(1603,9445854485756463620256),(1604,9445746397715669524640),(1605,12617964804669589348377),(1606,1387141674270367764),(1607,27808430103891370167156756),(1608,3579051193653321211926),(1610,136904097587353),(1611,10330613566177009647636),(1612,9187491980684071469264),(1613,12544222866020157857817),(1614,25692699239116721896177684),(1616,9445746397716005183689),(1617,255046176864326375480163336233),(1618,9335065933273747423377),(1619,8302034753247350694048),(1620,8301967182757513920662),(1621,140202162692249),(1622,11363577191111095369757),(1623,1139540463197888669),(1624,77380587377133458709258393),(1625,140754602811582),(1626,257522057164172478927826354196),(1627,9445602264933595545753),(1628,11437553318590417354774),(1629,118761685901462),(1630,1121518367436087446),(1631,227799103071384259407772860436),(1632,36875853429412795251048468),(1634,8560118005452541927560),(1635,11806353092076256960529),(1636,9187518998432538239112),(1637,15680200877151237996552),(1638,122060287959175),(1640,9187518998432269648040),(1641,118761685573767),(1642,9445849982156433260701),(1643,77379554490089514531528857),(1644,1121523315305422983),(1645,9445872500154973225117),(1646,140204712976574),(1647,6789163015433339699335),(1648,1139534415481462938),(1649,9445804952206936891567),(1650,1153061706366836926),(1651,7563957791726800871560),(1652,9445881511201511907504),(1653,17114833071),(1654,11806353092076257116189),(1655,2150158272886700121074969509773318),(1656,70126220762173494038659208),(1657,9445746396612466040913),(1658,70125667467947571225632921),(1659,8302007711856162185364),(1660,140754602614879),(1661,68009493773195773224362134),(1662,84628017489329076144701465),(1663,15237433991081509568537),(1664,66498483964537087903039633),(1665,3456759802610970310560007358970267057571020804),(1666,140204444229727),(1667,1117003217700716560),(1668,3791270980257251462960290220463081835398078470),(1669,2576128490155799620174094440783916),(1671,9445854480807251861673),(1672,1139540462862344349),(1674,1135030815786934473),(1675,252563344724350999821138575364),(1676,1117016417277452494),(1678,1040435979876753577),(1679,107598235323386772274618404),(1680,8560118009301034106889),(1681,10330361346455935025169),(1682,534855083523314630902685024391),(1683,4686022490505305563183),(1684,12986944727637813633041),(1685,10330307299411780313096),(1686,75264155630653002701127814),(1687,9445854489604955504793),(1688,77378373754336014710841497),(1689,1153060607592603709),(1690,41210611658986026705938331489403060372),(1691,633883637721715633571864248473),(1692,1139534415682830481),(1693,5030594715478050810527864846721045),(1694,15385156568508619440178),(1695,9445746396616023679136),(1696,7748752081750438496603893685411872),(1697,1391662868097286164),(1698,1040449724912705683),(1699,77380624464302782478155950),(1700,9445872504003465158832),(1701,139101979811997),(1702,8486475169636828758163),(1704,123314344747336099095494722),(1705,5192910944804581875748044407046296),(1706,10330568524683177787400),(1707,9372022476213258363054),(1708,8523368650087532626056),(1709,9445746397714998100125),(1710,1032535084037082625523725967380),(1711,1013429776952729733),(1712,140204712927415),(1713,136904298913975),(1714,10773348932546904498180),(1715,1116979029519540358),(1717,262463237744553761983627837444),(1718,3813600310836138461948333715317828014259191812),(1719,144294679032498808326202026140991415001134),(1720,210469454010749894714980565017),(1721,1135017066924613713),(1722,462801633109047799366691630839095225655302),(1723,1071984268623061157),(1725,29319808824936074953621524),(1726,14093884489946423287870),(1727,5030572427419925521217902966153362),(1728,28412966877248818111520788),(1729,9445872507302469804233),(1731,63639366426696328461942222926344003650),(1732,122105418783589787157012521),(1733,99135754568063921825587268),(1734,999917878961954963),(1735,9445872504003733618864),(1736,11363649242107862130708),(1737,77379554481079565961142425),(1738,70126220825225538492006569),(1740,1044962121572753543),(1741,119687567288493311217205314),(1742,1648378493358686257),(1743,9187302802008508219542),(1744,15089819494548301324294),(1745,107598124516805045628854313),(1746,89464348029142593159110664),(1747,968375087236694169),(1748,7969822190145161552008),(1749,11437445230550093045801),(1750,1544748417559986184),(1751,38387195256937462955900969),(1752,55616823422432118175875205),(1753,12617996332616565317651),(1754,4381493223491685054086858595696774),(1755,8301940157861751759001),(1756,9683608123557750437490323617066047096930720718870),(1757,15089914069593136472110),(1758,1391648023146627120),(1759,70125667467947571359719569),(1760,2150190453584401461496005454520324),(1761,2576128492272046993798198600974340),(1762,70125630574459423940616337),(1763,881444743842984925567394422825),(1764,104465886920727),(1765,11806353092076257017881),(1766,6789163013784072249489),(1767,68627683403847410861092449757736149014),(1768,999917878962077849),(1769,25691666153874806527926278),(1770,96716463884617087231197205),(1771,255924466300163609241788862052647153520837195420868614),(1775,27808503967444253712728084),(1776,27808503967444253712728093),(1777,15384967400829514850329),(1778,11363649245956354228265),(1779,12544240880419607224340),(1780,102762421292397422382063641),(1781,2150098843603716468584700197396484),(1782,10330424396850718212115),(1783,126034243319974085320417305),(1784,2150098845719447346883892655210500),(1785,89464348029149190027550728),(1786,107598235323386772274356229),(1787,12130544221903226470881691335905116169),(1788,56494056015493839418056447216622551044),(1789,17613609726801645310645872814238875652),(1790,15089828501747556081668),(1791,76471679362600694810124441),(1792,42540326459839134726127979782523256977),(1793,262474118076930293647676858374),(1794,14905541226988472623148),(1795,6247244621162532862840330308976646),(1796,58488607950456210321547721726174265376),(1797,13208422760010325221414),(1798,119989097627488584571437060),(1799,119687567144360528807575596),(1800,13208337187768711503919),(1802,64987179156600257604927636),(1803,119989023840511190087385094),(1804,103366643867802),(1805,8296352310013454361379438493581316),(1806,262472305979671133941301526556),(1807,6004321182859828938078344638955526),(1809,17614238568164834107961725334996574212),(1810,846840451219166216171825692679),(1811,247610980067397176060280905734),(1812,6267527041043050268294787979460628),(1813,11806208974138462560295),(1814,93091014645392451370721300),(1815,11363649248705133256724),(1816,1139534415548457113),(1817,9445872502353056833712),(1818,2150158273491421285300415744196626),(1819,7748786679090853332252987182530606),(1820,140204712976577),(1821,11363487112520941248532),(1822,123315119627687931564097602),(1823,8276168942867201469388755357417534),(1824,9445746397714729664665),(1825,3456788386828252150479121295447848218536230916),(1826,1720444882952626235),(1827,12986944728737727963168),(1828,5192910944804581875748044407021720),(1829,11363433064927097757716),(1830,99135754523020228232028167),(1831,631425893117043759520488358045),(1832,138553096519884),(1833,1013420430231675033),(1834,633883637795511625312764182688),(1835,13134568226422474448932),(1836,5192928266292470773411215446392993),(1837,14905446628856040955950),(1838,1139538264443093156),(1840,13134550211474074664996),(1841,77380587570808034231074973),(1842,905324691513983121),(1843,140200082071575),(1845,60755385385630143480086664),(1846,626464157218677832465591206033),(1847,1012737713966424133435226759174),(1848,9445881510102470025350),(1849,631425892711107282617838674056),(1850,42374274360028289918655135549184196744),(1851,41210571109013636839841888232266711188),(1853,1013420428419604549),(1854,462800636086631481998646253099472864296966),(1855,11363649248705133297709),(1856,122105418783588687511142444),(1857,77078356066332894259552406),(1858,9445881513402145546409),(1859,10847144917140509089798),(1860,76472859994754360032960674),(1861,76472859994754359093379225),(1862,3813890259492879036830220177704968389874860052),(1863,1648378493358686271),(1864,126034354081518715711144013),(1865,9334921797192467628185),(1866,63478060952964682481413056266532012092),(1867,9335065933273747808416),(1868,549700692219197857197966205078),(1869,257522661479593917990119702536),(1872,77378373754336014845100192),(1874,828762948294164630),(1875,2064436),(1876,1116978479696093205),(1877,52),(1878,9445854485755054194857),(1879,262472305979671133940831764508),(1880,29319919505400513654079508),(1881,136349710737540),(1882,127558852403366),(1883,9445881519996664537142),(1884,9445795942808457650352),(1885,1153058407294771353),(1886,26297272829385728552280084),(1887,1116998822339616784),(1888,9445746396616224669841),(1889,1117016417613070540),(1891,1139534415548506272),(1892,614065413200738163195948572694),(1893,1148522920219582626),(1894,38386973832974677137874966),(1895,5192928282911990645259593222529046),(1896,6308091860250353609142682482032660),(1898,136904298537113),(1899,37726193094674034116331834788630563544042649567236),(1900,1135000025098764425),(1901,2150175607069896720337864199553028),(1903,1873531533537984534),(1904,26297272829391227653955609),(1905,15237402463136345677849),(1906,38386973832974677137874969),(1907,6789163013784072274053),(1908,14093884496541143916583),(1909,1117005970977038491),(1911,2109586025132282213268020843954183),(1912,9445746397715736690845),(1913,1121520017173192861),(1914,9335065933273747398801),(1915,1153061708984205414),(1917,140754603008095),(1920,38000458812220255624921750942547919301715781926932),(1922,1035927981732978822),(1924,886440028281417914967325859913),(1925,38386973832974677137858589),(1926,29319587441478195374104605),(1928,31133566520765790011596820),(1930,138550747259012),(1931,86321931665555),(1932,9445849982156702154912),(1933,56829527313004108229845289733743853641),(1934,75264155630653003640676503),(1935,9187518997882446733481),(1937,10367453008382134755353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569962,get4 s2569962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2492101c1c31321 0x1054260844708d2 0x51c3bc85df00b6 0x273c3bf897f107e) (w 0x17442a88821102e 0xb4e27d813d0a1a 0x1660f280591169 0x167c19b81231ced)) (q (w 0x16ba17fc1df0b2a 0x3aac2778ad711aa 0x258c72789511366 0x237c48b81e509de) (w 0xe7e46789410b3e 0x15f435c83011d29 0x1f7c44c8ad7091a 0x1f4c4e789771d22))) (q (q (w 0x11cc18a87cb1306 0xe7c2d685ab072e 0xf446e883510ea 0x130417f88ff05e6) (w 0x77c2f485eb1162 0x36c07888cf0b2a 0x245c0f28eab09de 0x25042cf88bd00b2)) (q (w 0x25fc41b83ae807b 0x24941fb8503102e 0xcdc6db833709de 0xbfe01e8941117a) (w 0x16ac1cb864d1dbd 0xe7e17984ef0b5a 0x140c41087d316e9 0x17a445883f7091b)))) (q (q (q (w 0xbcc277859503be 0x22c462185008b5f 0xfdc0e9864d9462 0xdbc6568c9d0f8a) (w 0xe7c4b185af119e 0xf417f88ff05e6 0x245c0f28eab09de 0x25042cf88bd00b2)) (q (w 0x16042c8880e807b 0x24343968e8a85ff 0x22f446f82430b5f 0x233c2ca818e911f) (w 0x4142cf80db01e2 0x28ec78483289367 0x24941fb8503102e 0x414277833719f6))) (q (q (w 0x283645e89411366 0x17ac45884c1089d 0x1ffc467859519b6 0x140c64e881d06de) (w 0x16044074a279282 0x22c459785e9186e 0x289c1fb8a3f924a 0x74c50688ff05e6)) (q (w 0x223c01e850f1366 0x79475584ef1282 0xf62cf88bd00b2 0x23fc48b8db91d9d) (w 0x1642d38963173a 0x1cf2447ceab0b3e 0x3bdc211c2250846 0x13bc6a888dd1367))))) (q (q (q (q (w 0x2e7447f82f3122e 0xe441ca8d6a941b 0xc5473f8ae71696 0x1f4c3ab897f1476) (w 0x283427f8821102e 0x2e7447f82f3122e 0x3cc07084ef00b2 0x26cc3a24a0d9d56)) (q (w 0x223c50683fd1b36 0x169448b80e101e6 0x258c5ce88ff05e6 0x3aac2cf80590b4e) (w 0x13bc246488f89de 0x167c5ce88ff05e6 0x3aac02c85a712c6 0x59c06886c4891b))) (q (q (w 0x108c1c887450dd2 0xbcc27785f1023a 0x1eb43c38ef71d56 0xff41ff8d9b0f62) (w 0x13bc786888f091a 0x23fc2d085a5122e 0x1642d38963173a 0x20ea068ceab0b3e)) (q (w 0x237c121890d0e5a 0x30a4213411d917a 0x2d5c4a881679362 0x205c3e98a3b12c6) (w 0x11cc1fe84ff1042 0xbcc48b88751aa2 0x143c08981110e8e 0x2e7447f811d01a2)))) (q (q (q (w 0x169c2d285a112c6 0x3aac277859f007a 0xf602c891703ca 0x34619b81231191) (w 0x23fa08ec2f31971 0x115c02d811d01a2 0x20b441487d30ffe 0x130401e896312e2)) (q (w 0x17a445883f70bd6 0x233c0ef81e50b2a 0x250445e8eab01e2 0x804707442780b2) (w 0x3bbc1ed87810e8a 0x23fc14d895105e6 0x109c1dd895f1c9e 0x13bc2f488b107ee))) (q (q (w 0xf402c88df122e 0x7942ca80f301c2 0x3aac07888cf03be 0x25421ddc8bd1282) (w 0x109e02d8a4f1d36 0x249427780d10246 0x233c0ef80db0b9e 0x24941fb894101e2)) (q (w 0x47447f8a190b9e 0x258c4b8882d0fa6 0x3c446781df01b6 0xeec2df89411d56) (w 0x3464a0803d117a 0xfcc1fb8e531249 0x20944e785030777 0x250406884ef12e2)))))) (q (q (q (q (q (w 0x2cba068c8bd007a 0x12364a089251162 0x13bc1fb8c630a05 0x1ba665888ce8b43) (w 0xfdc2b3474781e2 0x20944e787470a06 0x344486872d12e2 0x794755824309de)) (q (w 0x34601e88bd00b2 0x109e19b842702a9 0x2ae42398d3d1049 0x25442f8841b1096) (w 0x203c23e866d17da 0x2374763818f0b6a 0x23fc17983970226 0x245c2778963084e))) (q (q (w 0x36c01e805911be 0x233c0ef81e50b2a 0x34ec49283f701e2 0x22f44a080d1020a) (w 0x237c74144279d56 0x1d1a2b3c1df020a 0x159c213890d0e5a 0x3aac12180f1119e)) (q (w 0x250445e805903ca 0x25fc78d442781a2 0x13bc1fb8503102e 0x205c4bf87268acf) (w 0x249473d84ef0a06 0x159e08283370ace 0x30a464186b903dd 0x1bdc3d987970cc6)))) (q (q (q (w 0x1f4c4d087410e92 0x804102836706d2 0x289464e8821102e 0x7be1cb82f30a06) (w 0x1c9e61b85b5101d 0x2494458848d19b6 0x245c2ca81ef07ee 0x7be4a088bd03a6)) (q (w 0x233c1b783bb1939 0xbcc089811103de 0x13bc4b1856711fe 0x1640f28eab0486) (w 0x3444a0803d117a 0x35844a041ef884e 0x159e0f281ef0777 0xedc37b866f04e9))) (q (q (w 0xaec46f85951536 0x1d1e0e981050b7e 0x32743e283f70c99 0x1d1c467836f195a) (w 0x23fc17981d30b7e 0x3aac27781ef0ace 0x250445e805903ca 0x25042d7842701a2)) (q (w 0x22f446f81e50486 0x13ec0918d3481a3 0x233a0f7c5d10a1a 0x258c7858427838e) (w 0x153432989588acf 0x159c0f780f51afe 0x1f4c08e88ff1432 0x25c4785882d119e))))) (q (q (q (q (w 0x3aac28684fb12c6 0xcdc0f745af8ba2 0x3c421341ef81b6 0x11920f7c1ef1d56) (w 0x39cc7388a2f0d2e 0x14340938653076a 0x39d4049833711be 0x140c49283f30126)) (q (w 0x20942b789cf0b42 0x237c277897114be 0x7942d78059066e 0x3ac446743b583de) (w 0x25420f7c1ef076a 0x3cc3a4842319ba 0xbcc48b84ef01c2 0x140c1ac85f4876b))) (q (q (w 0xed452f83070612 0x273c73f87b30f6a 0xe3c1c883950eae 0x25c43c0882d104a) (w 0x1be40f788ff05e6 0x79475584ef0b5e 0x273c55486e883df 0x1cb42778971104a)) (q (w 0x3aac12181ef121a 0xf445e805903ca 0x2efc54f41ef81a2 0x244450881c5112e) (w 0xfdc1fe84fd0ed6 0x237440a839704d2 0x38407987490f36 0x166c16a42699d56)))) (q (q (q (w 0x2864089826885ab 0x13ec06d85671a6a 0x4142e889170a1a 0x23fa134ceab12c6) (w 0x153432989590c0a 0x3d448c807b02ba 0x3c2c4678db11a6a 0x14342e88eab12c6)) (q (w 0x1814492435989f6 0x90c50c883907ee 0x9a44b189171d56 0xed40e38358876b) (w 0x258c78588cf04d2 0x17e2134c1051d56 0x1ef44248e7f0cca 0xd6617985f11dae))) (q (q (w 0x1a0c1dacd830b99 0x13f41ac442796ae 0x38427785750ae2 0x2e9a1acceab01e6) (w 0x12542e645a18722 0x3a6c4a88b570d06 0x55c02d825d04b6 0x13bc492854d07ee)) (q (w 0x97628684fb1a6a 0x1ecc10983531cd5 0x8043e98c291a06 0x13fc2fe882103ea) (w 0x3cc070874905e6 0x7d473545af8be2 0x1f542fd821306a6 0x1f4c3db86651a06))))))) (q (q (q (q (q (q (w 0x212441688251cfe 0x11cc76b89690f7a 0x17c4436800305e6 0x1f4c42c81668beb) (w 0x105455c882d1052 0x11c42ab8c0308ca 0x16bc1f983fd0bea 0x194c213895106b2)) (q (w 0x21b443a825d0126 0x2864179811311ba 0x13bc28684fb1a6a 0x174402c88df122e) (w 0x79413486f9020a 0x3aac07980e101b6 0x3aac07888cf038e 0x97650e85cc82cf))) (q (q (w 0x32744a8836716ae 0xd6627783f71e22 0x84c280881916c1 0x292c132856f0cee) (w 0x249404986531ce6 0xb8c74289511e22 0x23fc50c8b670cde 0x3a02132c8df09de)) (q (w 0x20843ab83071c5e 0x30a44b48d510a02 0x254418d87cb104a 0xd644928653084e) (w 0x1aa446787490e9a 0xbcc78681130222 0x79475584ef04ca 0x1be40828059122e)))) (q (q (q (w 0x39520b3c16704d2 0x34dc1c283790746 0x2434396826583a2 0xf406881ef02ce) (w 0x16446f81e50486 0xe5c32f403d917a 0xf445a40d18b56 0x74c51f403d83ca)) (q (w 0x65a0b3c941117a 0x123439341ef86ce 0x74c49288b102ce 0x32b20b3c941117a) (w 0x165446780f11a86 0x159c69a42698ade 0x203c1578a1c8637 0x354c2a985b50ca6))) (q (q (w 0x165446f8ec719aa 0x143427d82af839a 0xf409e805903ca 0xf3c3da448d9282) (w 0x1f9471789791c0a 0x3ac3bb877d142e 0x37f21e7c1b506de 0xf3c0a0814700ca)) (q (w 0x13bc04c84730f62 0x16b40da836f01d6 0x31fc4f945ad8b56 0x41441080b10f1e) (w 0x16447648501101e 0x75c700856f0b02 0x13ec2cf85ad1146 0x4f448b84ef0a1a))))) (q (q (q (q (w 0x233c0da836f01d6 0x16be119832a8b5b 0x360c529849d11a6 0x1bdc2a9838d0ca6) (w 0x203c26f866d0bde 0x237c6a98ec70b6a 0x294c469438d9ac2 0x154c0b086530356)) (q (w 0x134c3c785ed0302 0x140440788210b7a 0xe342b785810b22 0x237c277850d09f6) (w 0x1b456c4161919e 0xdbc07583f71bc6 0x194570438d836a 0x11cc3d88dfd079e))) (q (q (w 0x3ac0da836f0132 0x5dc13a409989de 0x234c195856d045a 0xb5c2d7849c879f) (w 0x16be3298d831a92 0x16bc40785b5079d 0x194c52988d31ac2 0xf221e7c8df09ca)) (q (w 0x38bc0c180b71c0a 0x1dfc3ab878f028e 0x25c41087490fce 0x6d41b780eb0a02) (w 0xf3c2508098812f 0x249404b856f0ae6 0x5840eb88a3071a 0x26440828109021a)))) (q (q (q (w 0x13bc6b089630b5a 0x16448b81e505fa 0x25041e180eb027a 0x233c0da8eab06de) (w 0x362a05bc03d091a 0x117c40e87530ffe 0x43427783f70a06 0x3ac0e185a71322)) (q (w 0xf3e469832a871b 0xf3c2b7866f17d9 0x31dc28089510466 0xe34492865305a6) (w 0x13bc2d38991020a 0x16446f891703ca 0x2dc0e18eab01d6 0x262a1c6c03d11fe))) (q (q (w 0x166c10181050cda 0x258c5ce859f0b9a 0x16446f81e5071a 0x2dc755803d01d6) (w 0x111c3b2438d91fe 0x5c28885db0946 0x51c71781830b3e 0x1e3c4bf883f173a)) (q (w 0x273c4b1877f0eae 0x15dc7858821102e 0xe34467836f1552 0x3aac075805909de) (w 0xf447f80b70386 0x247473e830c816f 0x23b21c6ca17139e 0x2e744b140b7816e)))))) (q (q (q (q (q (w 0x3aba22fc59f0b4e 0xc7436f85570952 0x133c0df880f1d7a 0x17ac2a988a309b2) (w 0x13ec2cf8cdb1c02 0x4f448b84ef0a1a 0x25040e6817b021e 0x20b43ab897a82f7)) (q (w 0x36044b88781078e 0x123608782f301d6 0x6d46568abf19f9 0x9a40bd45af85e6) (w 0xbcc07584ef1282 0x5ee2d788cf091a 0x285c3da836d12f5 0x1ddc6a88391072a))) (q (q (w 0xe462d289890dbe 0x5ec1cac1c3192e 0x13bc05b810f091a 0x3ac02c891703ca) (w 0x3a2205bceab007a 0x237c0f285f58662 0x25ea2fec0b7121a 0x285c3d58d0b06e2)) (q (w 0x1b7c3bb84870952 0x33f475e831d1312 0x155c57e88cf0366 0x228c26c84cf101e) (w 0x17a470085eb0aa6 0x245c277850d09f6 0x167c08780eb027a 0x2ada267c94103b2)))) (q (q (q (w 0x15044bd82eb071e 0x6cc3e987571146 0x1b7c28088cf1042 0x764267856f0b2a) (w 0x43c4a080eb09de 0xd54140826e899f 0x25ec4fc82a302fa 0x20b43e98757062e)) (q (w 0x36044b88a5f0f02 0x23fc179810f099e 0x1640f289410bfa 0x2434755803d01d6) (w 0x1a1c21d417d816e 0x199c59f84990d1a 0x194c35b83df0d6a 0x1304265892505da))) (q (q (w 0x15dc4e7883f0bb6 0x72c45188cf1552 0x13ec23d83a903aa 0x22140d884ef0a1a) (w 0x9be22f88df0662 0xa061988e591109 0x14342e8855104dd 0x1b7a137c4fb027a)) (q (w 0x258a151c577036e 0x237c2cf85a70e4a 0xe3c75f83e286ab 0x36043c081b10382) (w 0xa8c467838706aa 0x9bc47f82f3021e 0x3ac05b890d02fa 0x3aac2778059007a))))) (q (q (q (q (w 0xe7c068403d83ca 0x3460fa8b0680b3 0xf20bec339149d 0x7921cfc1e50e52) (w 0x4720f2c03d0d8e 0x17b221dc82d0fa6 0xfdc41c447b8a92 0x1b9c23945538b4e)) (q (w 0x1d141fe87f31aa2 0x1aa441c87410e9a 0x44c1cb85a709de 0x38fa2abcecd0222) (w 0x239c4b345fd9b0e 0x30e427783948c0b 0xe56087848d01d6 0x2dbc1f382df07c1))) (q (q (w 0x152c4f542df83b2 0x193651d840087cf 0xc2465a87bd07fe 0xbcc0fe85f113ea) (w 0x28c42ba85008cbf 0xc1c64e87c51512 0x390a346c2f309de 0xf7c15f824d03f6)) (q (w 0xe3c1cd868d06ce 0x1e844128dab151e 0x44408986ab0f96 0x197c10e82f309de) (w 0x100460482c88d1b 0x7f46d789f5049e 0x108a164c21d05e6 0x1bec28844238226)))) (q (q (q (w 0x1b9e4c1897f1476 0x1ba60fe83f71445 0x2aa237dca210a01 0x1f72392c7c51462) (w 0x15bc27e86f70cc6 0x86c20e873c8e4f 0x84c20a873c8e8f 0xa123b2c6170c2a)) (q (w 0x2c6c1cd88250fae 0x13bc3a3878112e2 0x38407980f105e6 0x2d62142c3f703fa) (w 0x1ea4326476b8996 0x7f42fd88511092 0x176a2fdc2f30be2 0x1b82326c3e50362))) (q (q (w 0x2aa2325c54b0c96 0xdca3dbc0f11442 0x348a1b9ca1712ee 0xe8c1f147d58382) (w 0x227c1bb88ca8faf 0x1b04514437791b6 0x27e2374c6e90fe7 0x1f2c7688a1703fa)) (q (w 0x3ac0878541102b 0x20ee6d689709033 0x1ba60fe83f70dd1 0x31ba447c3e919dd) (w 0x2032458c32515ba 0x43441087571c96 0xbcc40a8316901b 0x198c3404815821e)))))))) (q (q (q (q (q (q (q (w 0x209437b875712ee 0x297c289856f105a 0x17c70348c989de 0x232e075883b1c52) (w 0xd9c41687570619 0x23260fe88c912e2 0x236e1868d330d01 0xc3240ac0eb1029)) (q (w 0x2d3c13a47258e4a 0x23b62fb850291cf 0x20943ab89cf13f2 0x13bc0878971105a) (w 0x1a1435a495f81d6 0x114c4c08ab88d6b 0x34441c786989317 0x203c2d385890f02))) (q (q (w 0x1d94341868512c6 0x1a666a5838709de 0x203c60186850d59 0xdfa356c5890de2) (w 0xe8c378c3e3169e 0x352c3568d110cde 0x1edc467838703ba 0x23bc17988df09de)) (q (w 0x1d9619988ff067a 0x390440784b70479 0x27dc2c88581100e 0xccc3b2894103d2) (w 0x114c5498d088ecb 0x8f421b84150942 0x44c0ab805b142a 0x174434c854d020a)))) (q (q (q (w 0x23fc179850d09f6 0x77406d83f70666 0x249437480f1119e 0x23bc277803d11d2) (w 0x3b1c7754699867a 0x25042ca87818322 0xe1c0ee8d4b0d32 0x1ba406d80f1119e)) (q (w 0x30e42778765124a 0x22f419e88ef03fa 0x1f7234cc03d11d2 0x1ea442682531752) (w 0x1964410881d098e 0x262c20b8d511a12 0x55c46e805b10da 0x153414281050226))) (q (q (w 0x143427d85d10b4e 0x1ba406d83f703fa 0x13bc01e88e9124a 0x1a9c33787d6850b) (w 0x1a9e1c388df195e 0x25041428e3912c5 0x3c446781dd0d4e 0x1a6431d89250dd2)) (q (w 0xf44748c3909de 0xccc47f833d11de 0x2462142c6c7117a 0x54407a8c810862) (w 0x13e20a8c14f01f2 0x254234cc0f31a86 0x22d439886c7050a 0x86c56442858d8e))))) (q (q (q (q (w 0x237c49046a78226 0xe1c45e81dd0faf 0x7f417987b7119e 0x1f624c5c6c709de) (w 0x237c6ff47d983a2 0x23ce2bb88f29363 0xe84467832701e2 0x237c3ec8385070e)) (q (w 0x262c4d9c8ff08be 0x1b1c01e88e9117a 0x1b4c47749eb850a 0x27ae36389eb13e7) (w 0x27740ee8577119d 0x27de3f788ce93bb 0xdfa506c8df14ad 0x16541f0819106c6))) (q (q (w 0x3c4467838714ba 0x23bc0b386e901b6 0x27ac4a081e90da6 0x23a446f88bd09de) (w 0x22d414286c7007a 0x11c42fe42858d8e 0x3cc46e8d1708da 0xa16398828486c7)) (q (w 0x1b3c4a581fd0ec9 0x22f41a1892512a2 0xa14310872d0d8e 0x99447445fd8e62) (w 0x237c45e898b0ecb 0x1b1c45e89b30d8e 0x1cc436388b50bfa 0x250439981668bfb)))) (q (q (q (w 0x17f636385fd1317 0x1cb44d9c6291169 0x9944d988e893d7 0x1b1c45e89eb11be) (w 0xa1614285fd0e62 0x186a2fec07d1231 0xa144f9405580aa 0x2cfc1f142858d8e)) (q (w 0x28861c283a293d7 0x3152192c3a10649 0x255c142468f8d1e 0x38416442858d8e) (w 0x87432f8423003e 0x23bc47f89f505e6 0x22f4277833d0666 0xb264ab803d11d2))) (q (q (w 0x26c415f8daf11fd 0x1f6447f49b194ba 0x26c446780f10cbe 0x255c01e88e9117a) (w 0x1b3c4a58a010592 0x17341db837e8593 0x1f6646f81051722 0x1e9442c8df50801)) (q (w 0x17c43e587cf12ee 0x1f624d8c2f303fa 0x59c3db88cf1a96 0x8744d8831703a2) (w 0x23bc47f81fd05e6 0x22f4277833d0666 0x252c4ab803d11d2 0xcf616489630d9e)))))) (q (q (q (q (q (w 0x26c46d5838f196d 0x1f661d588b08f6f 0x1f6447f87b713e5 0x252c1648963067a) (w 0x23a445e86030d9e 0x22d2164c957007a 0x99445e433d8c4a 0xcf4474872d11be)) (q (w 0x1cc436382850592 0x28c4554816684cb 0xb2617983070f8a 0x22f4277833311fe) (w 0x3a4c47f47b781e2 0x169c2bb8a5f0d1a 0x237c45e8c391316 0xf447487b701e2))) (q (q (w 0x13bc164468d92ae 0x23cc19142c981e2 0x167c0f482b51282 0x23fc5c783d51062) (w 0x1a344b183a50592 0xe141b382850f6e 0x3c446f8b3f117a 0xe044778387119e)) (q (w 0x1eda15ac6c704ca 0x23bc1c388cf06ce 0xb2636382650702 0xae4260883f0c99) (w 0x2aa435786b7139e 0x262c33385a70aee 0x13bc312894b06fe 0x22f43b2862111be)))) (q (q (q (w 0xdfc502432391be 0x188446f86251296 0xb2419189630eca 0x22f41bc8285056a) (w 0xe1c46788df167e 0x1b1c132838111de 0x371c45a42658e62 0xccc47f86e71092)) (q (w 0xad6313841b09de 0x7a44a085a713b9 0x237c1d142c989de 0xad416487d68647) (w 0x371c4bb8a44856b 0x22d431384ef0be2 0x27c215ac2b512c6 0x74415a88e90e5a))) (q (q (w 0x1b1c45e8265050a 0x167c15d42b59402 0x25fc373851112c6 0x1cf418381050f7a) (w 0xccc47f821d05e6 0xaec19188f88577 0x3c420d84ef0c4e 0x290a15dc8ef03a2)) (q (w 0x188c1f2894b0572 0x1cb401e89ed0c42 0x233c0e882bb11d2 0xde41c38381167e) (w 0xa1415a8367070a 0x237c45e895704ca 0x233a132c7310d8e 0x1e9c0b6877d1a56))))) (q (q (q (q (w 0x228c1b2806b04a6 0xafc1eb837f05e2 0x2df4340428591be 0x285c4e789770a02) (w 0x17ac0d183ce856b 0x92c2b789410426 0x273c3d285011552 0x6cc0a387770ef6)) (q (w 0x5b40bb88cf1806 0xbc4451836500d6 0xf5c1ee82e706fe 0xd3c07584ef057e) (w 0x7f409e824305fa 0x68e46f86cf1296 0x228c410877f0fa9 0x233c4da81d51552))) (q (q (w 0x92e07584ef0396 0xd3c0d183a907c5 0x92c09e824305fa 0x68e3638265124a) (w 0xe3c40c83a911fd 0x245c4ab824b07c2 0x1b1c13281a30573 0x255c2d384ce8347)) (q (w 0xb264af88b48577 0xf419888ff0576 0x16c31b42e792ae 0x43c15d895f1076) (w 0xbc64ab803d01d6 0x9bc191c9b51109 0x237c17382f111fe 0x233a173c2650d8e)))) (q (q (q (w 0xd5626783550546 0x252c47f895f021e 0xb9c4b186cf0502 0x3ac0d188e9007a) (w 0x237c4ab826509de 0x26d20d1c6c712a2 0xb9e0d88d810b4e 0x26a20d1c1a31401)) (q (w 0x372478043658d8e 0x28c428085730af6 0x7f418687c5142e 0x245c4ab84ef1296) (w 0x1b3c4a88237119e 0x23bc59f8367069e 0xe1c46183a30486 0x237c1c2813d0702))) (q (q (w 0x25ec5a488fe87ab 0x6cc0a38777142e 0xf541f28b2700d6 0xd9c4a8824b0746) (w 0x237c59f8379070a 0x23bc1c388cf1186 0x99436381a30702 0xe141d2868e87ab)) (q (w 0x257c51e43dd967e 0x245c19888ff0576 0x23fa267c957007a 0x2bbc26782f1064a) (w 0xf744b183d511d2 0xe141bc838111de 0x237c13281a306ce 0x239a0d1c6c712a2))))))) (q (q (q (q (q (q (w 0x68a178c32b046e 0x7f44a541a38e62 0x23bc07582850d9e 0xd3c12583a907c6) (w 0x4f412188ef0572 0x1b1c19e86c704ca 0xae610e8814850b 0xc8a142c6d30509)) (q (w 0xb2447f826f0662 0x1b1c4ab803d11be 0x17d447f432384ca 0xc8c2d382bb1282) (w 0xaee36388df04ca 0xaec191c9a911dd 0xc96363828511d2 0x13bc07583550591))) (q (q (w 0xcf60878957007a 0x258c14088ff13e6 0x99414288e9064a 0x68c39886c711be) (w 0xa8c4068aa8850b 0x232446542a389de 0x28c41c18a84864b 0xff43de87c512fe)) (q (w 0x7f4514830d07fe 0x38ca1aac4ef0be2 0xd5445a438389ca 0x2cfc14d8325021a) (w 0x245c1b388ef11be 0xe1c46788c312ae 0xdfc1c143258702 0xd5646f86251296)))) (q (q (q (w 0x143427d86f51aa5 0xd5412583250b3e 0xa6c09e82a31282 0x233c47788df167e) (w 0xd9c1c083871186 0xde41328957122e 0x1b1c49281a3050a 0x9bc17388fe8347)) (q (w 0x2dbc1d1894107ca 0x230c1c28367099e 0xe04477838704ca 0xde436388df13da) (w 0x6c408289908497 0x23fc1988885145a 0x255c01e88df0592 0x9bc19e8eb684df))) (q (q (w 0xe141258963074a 0xe1c46188df167e 0x1b1c1c088ef04ca 0x1b1c14281a311d2) (w 0xa4455a89408347 0x233c47781a30e66 0x13bc14283870702 0x25ea0d1c2650d8e)) (q (w 0xc32125c9f91aca 0x18a4374426f957e 0x3ac27788b5050b 0x9940d1829191de) (w 0xaec47442a38d8e 0x1cc436388ef0546 0xcf447f42a38da6 0xa041d587fc8577))))) (q (q (q (q (w 0x23bc14888e90576 0x27144b186d311be 0xa8c0d182650d8e 0x24742fb830c8347) (w 0x99641688250eae 0x2432140c105079d 0x1ad20d1c1a30d8e 0x38fc547429189a2)) (q (w 0xaee46982f08547 0x39fc10a8e450f65 0x1d5c44b8aa7060a 0x2a3c4168aa10fa6) (w 0x1a643a486fb06c6 0x169c353839703fa 0x3b3408884ef05e6 0x18e431d89248593))) (q (q (w 0x30e4723854685cf 0x28c44218a8f178e 0x1ef43e2897f1342 0x7f4075830d1322) (w 0xbc60e185a709de 0x14442cf8e490b59 0x258c1788941084a 0xffc1fe856f084e)) (q (w 0x28c4281850107e6 0x1ef43e2897f0efa 0x13ec09e80eb061a 0xb9c30184ef0a1a) (w 0x7f40d1891712ae 0xb7616e8934864b 0x18641e78133086d 0x2a6c0e682371d8e)))) (q (q (q (w 0x1ecc33e8bee867b 0xffc3a48be31c0a 0x43408485470a06 0x26441b6836905a6) (w 0x13bc07582f10386 0xd562d3891712ae 0x65c0b780a5101d 0xe065f883638322)) (q (w 0x1ef44bf89a10545 0x13bc35483090e9a 0xe5c43e811105e6 0x2242fe42a38b4e) (w 0x36c0c8815502d6 0xe962ba81c70546 0x15b21eac717084d 0x1a1421543dd82ea))) (q (q (w 0x9d40ba8e18884b 0x1ab440786f70cde 0x68c78588cf143a 0x1b1c4b188df1402) (w 0xf72213cbe5084a 0x203c33782750b6a 0x237c2ca8a1d0dee 0xc940b3442b8d8e)) (q (w 0x250421588cf06de 0x28040d18be5084e 0xb9c3638925084a 0x203c06d881e884f) (w 0x15d450e81c70546 0xb2435388cf0ade 0x22f40b385a71e16 0x23fc17983971032)))))) (q (q (q (q (q (w 0x255c30184ef084e 0x28040fe81a3122e 0x1b1c492842512c6 0xaac357442785ce) (w 0x233c54d86871d6a 0x1bcc19281671e16 0xb9c0d1842706ce 0x258c500892511be)) (q (w 0x8ec6b342ab8d8e 0x71c15d836302a2 0x109427d88df0246 0xd5445e8f0b119e) (w 0x5464a589631282 0xb2435381050749 0x23fc1a682f31d9a 0xd5446788bd02a2))) (q (q (w 0x1bb44a085a71e16 0x258c155872f0dd6 0x24944a581fd07aa 0x1b1c5008957122e) (w 0xf0c277860305ce 0x70c60d41518346 0x32c280423b81d6 0x25fc5188e2512e2)) (q (w 0x2144424884f0f52 0xaae27785a70476 0x1d5c4268e1b1009 0x1bec410881d05ee) (w 0x28a41fe83ff0a02 0x3ac27781fd0be2 0x26c46d542bb8c4a 0x28ba164c3970c4a)))) (q (q (q (w 0xb9e54d838b0d16 0x2a3a192c6251cad 0x25fc2ba8571044e 0x3cc27788490556) (w 0x389408a42ab81c2 0xffc17b897f0f4a 0x28a466087bd0f86 0x169c277830d1192)) (q (w 0x68c1788c3903fa 0xd8e4f18b0e86ab 0x28741d2c5cd1739 0xdbc215c8cf084f) (w 0x2df428044cf8e2e 0x1f144268a31064a 0x13bc267830d0f86 0x133e38b81fd0346))) (q (q (w 0x23bc26780f10855 0x1c5c4a5815112a2 0x3c4392442b8d8e 0x10ac1b382e7119e) (w 0x252c0fe88df09de 0xeec38b86c711de 0x375a1ddc6c712c6 0x35ec0868575104a)) (q (w 0x264411d82b51452 0x68c27780eb0386 0x10ae2f8862503fa 0x15c44268ba30649) (w 0xbdc18486fb0f86 0xffc1b683691066 0x17c40fe8a2907fa 0x28d419244cf8c4a))))) (q (q (q (q (w 0x1f0c37d884d0ade 0x133c1aa830d0d7a 0x209442a8bb512d2 0x13bc15a88c90f42) (w 0x10ac2f8862503fa 0x2a3a1aac5a70346 0x32c0218bb5138e 0x62446989e48197)) (q (w 0x23c05880c1013e 0x32c62681c51146 0x1bdc2c48c03101e 0xc943318123038e) (w 0xd5407982ab0e4e 0x233c50e842b117a 0x68c27785a71e16 0x249446f891712ae))) (q (q (w 0xc3c2f8862503fa 0x26345f187588313 0x2c1c1b482f70e92 0x21443ab830d1c76) (w 0x15bc37b8663064a 0x17c451483ff0576 0x1e840fe88251c4a 0x189427781a3056a)) (q (w 0xad648b895702ce 0x3ac07889f71179 0x6244a082b50577 0x2f8c3df4189924a) (w 0x42452c898d0e92 0x35ec1b68369021a 0x169c0e182f11322 0x7f451483fd07fe)))) (q (q (q (w 0xad631285f109de 0x1a0428085711745 0x1e8450b89cf12ee 0x2a3c4b48043099e) (w 0x13bc0fe8a2907fa 0x68c1b686250be2 0x2ed417b8b1a86ab 0xdcc42c830910ce)) (q (w 0x20b441288290eae 0xdce2f8862503fa 0x37cc1e981c500e5 0x35445d18ba50ebe) (w 0x330437d83250dc6 0xbdc3d2884d0fc2 0xc3408a87c3142e 0x2a3c4b483550086))) (q (q (w 0x28a41fe83ff06e6 0x18942f884ef03fa 0x2e8a039c1a3056a 0x1a041b48a5918f2) (w 0x1d5c4bb830d1c76 0x297c41688250ae2 0x28a41fe807312e2 0x18940fe81a309de)) (q (w 0x58a039c5a70be2 0x284440983930f06 0x204426686e30aca 0x20f444b85d9185e) (w 0x25fc55081c510b2 0x25c462688251052 0x2a7406583fd09fa 0x3ac07980e10556))))))))) (q (q (q (q (q (q (q (q (w 0x25042d38f0b00e6 0x255c0d184ef0e5e 0x17c431281fd122e 0x130404782dc822b) (w 0x20f40e285d91146 0x25c427e897f189a 0x22f454d8a9d038e 0x233c07982ab0196)) (q (w 0x169c785807305e2 0x245c4ab81a309de 0x18940fe892511be 0x31c2039c3670be2) (w 0x2ea413b824d11a6 0x4146fe886d0912 0x354a065c62503fa 0x25c40a0859f0362))) (q (q (w 0x13ec09e83510196 0x237c48b83c30a1a 0x28a41fe83ff0346 0xc9431285f109de) (w 0x15bc0b388ef03fa 0x21343be8a310a02 0x1f0c3e2897f0f4a 0x7f4277830d0f7a)) (q (w 0x624039894106ce 0x254418783bb022a 0x1b1c477894b02a2 0x62403989410576) (w 0x23bc18783bb022a 0x1b1c4a8894b124a 0x15c476b407382a2 0xc2437d83fd0f7a)))) (q (q (q (w 0xbcc27786a9144a 0xb1c5378e7e8197 0x59c06580f31a06 0xbec55389630e2e) (w 0xbcc10e89b10846 0x189403988ff0572 0x23bc4a5895103fa 0x5443638957122e)) (q (w 0x1ce36781a309de 0x1d4c18389e112d1 0x23a2065c0eb09de 0x1842039c0730d8e) (w 0x5463808115871e 0x2a6c1c586870679 0x62646981ae82c7 0x28c46c58e4d1a11))) (q (q (w 0xfdc31484ef159a 0x84c59b844e8557 0x2f8c3328aa5098e 0x389446e874910da) (w 0x203c4bf87ff0d0a 0x2b5c2c48817103a 0x3cc50e87270dee 0xa1407888cf01c2)) (q (w 0x371c4a887a709de 0x39fc31485ff0cc6 0x1b04182836906ce 0x1f141fb884f155e) (w 0x7f44ab89170556 0x26046c542b58346 0x1bf4413867d1ada 0xad438b89630b4e))))) (q (q (q (q (w 0x371c36086b91cfe 0x225c3e2884f155e 0x18a448b89570556 0xa1407080f307ee) (w 0x58a155c4ef0346 0x58e2ca88df0a1a 0x1a1474b84b70c29 0x2f9413a8175101e)) (q (w 0x287437b81910cde 0x165439788df02c6 0x144420b867e82c7 0x3814372859f0e0a) (w 0x228c1638be3194a 0x387c115806f154a 0x23743a488750f36 0x1fec41288931c9a))) (q (q (w 0x200414d89630f42 0x255c1b38a9b05ce 0x7f431488df122e 0x1cbc07080f307ee) (w 0xaac4a081df0b2a 0x3ac45e80f1119e 0xc3c27781a3050a 0x9d41a98be282eb)) (q (w 0x187c1098237154a 0x144471284150e92 0x21242cf87a912fe 0x1a543ee85eb10a2) (w 0x1bdc331866f0d4a 0x255c21e816302ea 0x7f431488df122e 0x38407980db07ee)))) (q (q (q (w 0x25040ef85950e5e 0x22f407888cf0556 0x13bc0d1828501d6 0xe5c38241638c06) (w 0x258c2be88d50cfe 0x308441a88750d72 0x28c446e8aaf15ae 0x1f0c3e28e4d109a)) (q (w 0xc1414d87fb1126 0x245c1b38a9b1002 0xfdc0fe862911be 0x68c14280f1119e) (w 0x5d6179860309de 0x23fc0ba8a1d0f01 0x165439780db02c6 0x233c155894103be))) (q (q (w 0xa1407588bd01e2 0x33cc227416389de 0x213c4bf8acd0a22 0x254420d8dc71092) (w 0x1cbc2ca81df02c6 0x22f446782ab1282 0xfdc14280eb01e2 0x23a445a84ef0c52)) (q (w 0x1ce03986c711de 0x5720b1c6250cbd 0x2b920bac33b0246 0x1f5211bc06b037e) (w 0x17c0a242858eee 0xad655189668557 0x2a6c13a86730ded 0xaee1798cac8573)))))) (q (q (q (q (q (w 0x59c6b0817b11fd 0x250438c89570346 0xb7607c8b0882cf 0x1d1a178c3631579) (w 0x940cf433d8226 0x5640af86ef1d66 0x15340e38c210e26 0x2a6c21e850d09f6)) (q (w 0x1704293402591be 0xd463238668833f 0x35221a9c6251539 0x1cbc3f743558e5e) (w 0xdce0e6858e86c7 0x27421ddc3371b6d 0x1cd4643442b8692 0xe0e39783828913))) (q (q (w 0x221a212c63b0849 0x9fc5e243ed87da 0x13361f487ea896f 0x389a267c6291b8d) (w 0x3ac6e9456587d6 0xa5e39a82968af7 0x1fb2173c71705cd 0xfac3f443e987d2)) (q (w 0x163e1f58e348afb 0x34da2fec7170d2d 0x190c5d845ff83a2 0x89e1f582268c23) (w 0x35ea077c38301dd 0x18943df438389ea 0x17ee31285fa89eb 0x100216ac09105a9)))) (q (q (q (w 0xfac71f440183fa 0x159601f856487d7 0x3a31bc3f71945 0xd0c2ff400f81ea) (w 0xb7e39982de8bff 0xfaa326c6251361 0x13bc54243eb978e 0x19a60388d548cbf)) (q (w 0x387231bc56f0c6d 0x273c6f345598ab2 0x1d341f58ab88ce7 0x44c088897f1342) (w 0xe5c1e5887d0fbe 0x1af41ff8b968cff 0xe0c13280cb0cbe 0x434277823b0aea))) (q (q (w 0x32e2d381c31322 0x1f4c32e865b0d89 0xbcc246854100b2 0x3b3461c839709de) (w 0x11b41514059821e 0x30e42ab88390bee 0x8ee76681130b4e 0x273c35588ed0611)) (q (w 0xa8e41688250eae 0x12360df806d028d 0x10022abc3491a5d 0x2b2a32dca3b0f4a) (w 0x2c3a32ec05b07e6 0x2a841518e05112e 0x2a841cc8c408547 0x19dc2d387790ed2))))) (q (q (q (q (w 0x185c4b1841510be 0x8cc43f89d50c5e 0x188412189570c06 0x25a43a482a28cbf) (w 0x424086854707fe 0x169c16989910a06 0x2dc310891709de 0x109a151c1c312ae)) (q (w 0x254415189630e2e 0xdb41b488cf0cbe 0x23fc05b836706de 0x1b1c0d18957072a) (w 0x275447089628547 0x96c23442d390fe 0x19b473384150d6e 0xe94101851109b6))) (q (q (w 0x32c4b1871708be 0xa8c13282d312a2 0x2dc310891709de 0x255c1ca88ff087a) (w 0x1b1c367894b0346 0x143427d89410aa2 0x262065c6c7117a 0x75c45180970ae6)) (q (w 0x424086842102c2 0x9944c88511020a 0xf0c48b84ef0b5a 0x255c0bd88ff016e) (w 0xdbc0da89510ba2 0x1cc39782af119e 0x22f40d184fb0a1a 0x32c45a86c711de)))) (q (q (q (w 0x25e36388ef00e6 0x25e04b816712c5 0x233c08281b51321 0x258c15783cf0b5a) (w 0x143427d823310fe 0x1cbc0bd88ff11be 0x174445e89570346 0x1b3c4a580970d8e)) (q (w 0x1884272872f14a6 0x10f44ab81a3016e 0x23bc03980cb0ba2 0x16d476140978d8e) (w 0x6d414089908133 0x233c2d684eb176e 0x1cbc24682af1146 0x20844a8877f0466))) (q (q (w 0x143427d8de70c46 0x2dc31088df09de 0x258c4ab88bd0346 0x2502065c6c71ac2) (w 0xe540bd89630e32 0x68c363895700b2 0xb4c065894080b3 0x188c40b895112fe)) (q (w 0x23fc367894b1bce 0x188404b892500b2 0x22f40d18073016e 0x1b1c477895709de) (w 0x3c2c4e6896280b3 0x13ec4a08959119e 0x2dc31088ef0a1a 0xcdc36389570346))))))) (q (q (q (q (q (q (w 0x25e02c812300e6 0x22d419b8623075d 0x16404b83bb124a 0x255c0d18073016e) (w 0xf544b140978d8e 0x23bc121843d0476 0x2dc310809711fe 0x1b1c4a0895700e6)) (q (w 0x3bec1ac40cb8346 0x24942a989630e2e 0x1cc12189170196 0x250478688cf05e6) (w 0x23bc0d1809711fe 0x1c3a065c6c709de 0x5863448ce91d96 0x1c245f885fd14a5))) (q (q (w 0x28742e6816116b6 0x258c38b8ceb1536 0x254431189250476 0x188412188df0196) (w 0x233c4ab8073016e 0x25c47f89411e1a 0x1b1c27788ef0346 0x5ee36388b48197)) (q (w 0x32e36380cb1169 0x32c1348e3100b1 0x68c27788ef05e6 0x80e363809711fe) (w 0x5bc07c80a70325 0x203c337818f194a 0x287437b81050132 0x1cbc76388cf023a)))) (q (q (q (w 0x20841b3836f0fa6 0x24941fb8de7193a 0x9a402c81d30406 0x23fc17981a30196) (w 0x13bc36388ef012e 0x16fc3118ef680b3 0x1644b181670e32 0x68c03980b711de)) (q (w 0x32c2e886c712ae 0x16636986c7116a 0x25e4698b5d1d31 0x502053cc090c15) (w 0x29843ba40b7836a 0x59e1998a568197 0x80e0af850908c5 0x119211dc2f10799))) (q (q (w 0x1b0439e425b809a 0x1ca134c10f18f6 0x7342f540738da6 0xa8e07888c48503) (w 0x2492157c0f11199 0x26455942d386c6 0x74c78c859105fe 0x1f4c42c8bb285e3)) (q (w 0x30721acc82d1052 0xf2c33f87e107fa 0xd8e1cb85a709de 0xe5c33d8c0f1851) (w 0x1f84372835e872b 0x24441e687af02ca 0x5963c281c50596 0x72404882d50975))))) (q (q (q (q (w 0x20ac2ef42cb89d2 0x3b3216ac1c50996 0x217c4b187410226 0x90c4a8862f07aa) (w 0x255c01e8621122e 0x68c07980e1124a 0x3ac45e80731432 0x1c3a1afc6c700b2)) (q (w 0x1c5c34583bf076a 0x5841c08b5a874b 0xe9454d8a1d0b9a 0x228a0b0c8df0e2e) (w 0xd8c15f81650596 0x237c48b84fb1296 0xe5c28680f301c2 0xbcc0e3816112c6))) (q (q (w 0xf431080f1119e 0x28640d180db12ae 0x16407588bd00e6 0x17cc31841658d8e) (w 0x169c1ca8e5b02ca 0x1d24432816112c6 0x180c21188dd0e8a 0x90c06d84ef06be)) (q (w 0x255c01e8621122e 0x71c07980e1124a 0x1cc50c81a305e6 0x3ac45e80f1119e) (w 0x23bc4a086c700b2 0x71c0b041658d8e 0x1cc01e862101b6 0x22f407888cf12ae)))) (q (q (q (w 0x586363805901d6 0x13ec28681050635 0x250407588bd01b6 0x1f4c08e88fe8597) (w 0xb2c289882d12b2 0x14340b089630b4e 0x18840d184ef09f6 0x25044ab8073007a)) (q (w 0x22f407888cf124a 0x1b1c02c88ef01d6 0x228a0b0c6d302ca 0x1d24046879b05aa) (w 0xe5c082811302ae 0x245c12185a71d9a 0x173454d8a1c82cb 0x188c4a88b571842))) (q (q (w 0x258c38b86cf1296 0x36c50c81c702ca 0x1cc01e81a311be 0x10f42a6894112ae) (w 0x38427d850d02c2 0x22f407888cf01e6 0x596363805901d6 0x169c2b386751a69)) (q (w 0x15344a080db12c6 0x22f427d850d087a 0x9412e42cb81d6 0x252c311895116ae) (w 0x59416587170d9e 0x3c407588cf117a 0xf40d1805901b6 0x584363895700e6)))))) (q (q (q (q (q (w 0x233a012c6c713e6 0x22f401280f105a6 0x586363805901d6 0x2644a8866d17d9) (w 0x5344a5818f0c46 0x237c39782f10d9e 0x255c01e80db0b2a 0x1cc01280f1119e)) (q (w 0x1b1c02c80eb117a 0x9cc6ca409982c2 0x25445f6866f16aa 0x337c4a584370c46) (w 0x188446f86cf1d8e 0x77c2e789250b2a 0x255c01e850d0e5e 0x9407888cf0132))) (q (q (w 0x3ac45e80db00e6 0x1b1c47786c700b2 0x77c005402586ca 0x1c40fe8aac807b) (w 0x285c4bb88da80b3 0x264c0a0407383fa 0x202a04cc4f70212 0x536717830d040a)) (q (w 0x27ea0b0ca171ab9 0xda45f14165804a 0x3a940f98328831f 0x6846af80c08347) (w 0x2c40d7416f82de 0x165c40741a18b7a 0xab413a425d8b0a 0xab61f889d484e7)))) (q (q (q (w 0xc7c469820919e1 0x4ce099812d055a 0x5be04e81cd02dd 0x1eca0a6ce5b0299) (w 0x22f2156c36b06e2 0x9e41e942cb8d8e 0xdfa13cc36d061a 0xb3412942d386f2)) (q (w 0x21dc2558bd685ab 0x372a178c51713b6 0x434155431b9c0a 0x144c15389728557) (w 0x94a153c2f113b6 0x2a0452a42539baa 0x169c1cb811d132e 0x25fc4d082a685e3))) (q (q (w 0xf341c98be2854f 0xb9c50e435f87a6 0x1f9c3d4825286c7 0xd9627b8db284a7) (w 0xc121bfc1c91cd9 0x85454c43818d86 0x2b406043a5873a 0xebe6de8de48183)) (q (w 0x13e21dac2f31bc9 0x1b449240ed81da 0x7c6c843bb9146 0xc9442887a90eae) (w 0xbcc31281fd0bf6 0x9bc0a3401f843a 0xefe1b780e304df 0x1cf418b86bf014d))))) (q (q (q (q (w 0xf5629f89c8814f 0x9a613486c3014d 0x283a210c21d141d 0x25fc51d85171672) (w 0x43c13444278836 0x402134c21d0836 0x13642f240d381a6 0x7f41df41018a76)) (q (w 0x7a40b343bf836a 0x9a6313826882cf 0x117e3d4821d150d 0x118e26385790bc1) (w 0xb5225dc2c107a1 0x18ec14842d580de 0x12ee1cc84ba8523 0x2b8227bc07702a9))) (q (q (w 0x35042ef450980ce 0xf4a2a3c9a112fe 0x3a3c37e454d858e 0x144c021857c8aa3) (w 0x30a40a645138a22 0x444706414d8e92 0x10542878a508aa7 0xaf605982bc8a1f)) (q (w 0x4722b3c1d70bd5 0x76469f4579821e 0x134426d80088afb 0x1616394871a89a3) (w 0x165e167875b0f71 0xf7a1bfcb4506fd 0x190c30d45ad94ca 0x14e429145cd885a)))) (q (q (q (w 0x17ee18f870c8b9f 0xfdc65a86c31451 0x256a2fec1fd0c52 0x208c30746318d8e) (w 0x1b84384851d199a 0x183e29885b90e3e 0x1472318c63112ad 0x68232fc52f0852)) (q (w 0xfdc5ec41a1826e 0x19fe19c8b2a8ceb 0x23f449b8d6312ad 0x1a3619a8ae28d03) (w 0x502347ca750a01 0x18fc30a469581d6 0x1a5e19a8c348c2b 0x16b611682ed0b59))) (q (q (w 0x11d426d849d1aed 0x8546fd469984e2 0x1aa639a89428d4b 0xcaa247c48f0135) (w 0x1b1c49846ab8256 0x1ad63288c568d5b 0x1a1428d8abb086d 0x146e30b861b0652)) (q (w 0x1df45188aa11d19 0xfe451146c589de 0x66429046d383f6 0x1e34012893919c2) (w 0x1b8e36385810bd2 0x472372cccd0871 0x1b9e47f82f312aa 0x3142374c03b028d)))))))) (q (q (q (q (w 0xb944f54385870a 0x14419542e5815e 0xea409b81af05ca 0x1ccc670847902ee) (w 0x1b8c29888df0b62 0x1460ec87330b62 0x24e20b2c1651271 0x236452b8051066a)) (q (w 0x2832028c1d900a2 0xcd43c641778d8e 0x14401281d902ee 0x6be363892e80a3) (w 0x17d2172c3f71779 0x1aca2fac6c711be 0x1b1c49c46eb8972 0x27ec377c0250ddb))) (q (q (w 0x197e2db865e8de7 0x223c4ff82c3042d 0x197c1b5892507ea 0x1b0c27984f1060e) (w 0x273c3d28e4b0a02 0x22343bb877b142e 0x233c25081b3028e 0x245c2b7859505fe)) (q (w 0x50a0d9c0eb00d6 0x1cc3bb87a117ba 0x252c07581b303fa 0x1ccc1d486cf1402) (w 0xc3c4fd80250d02 0x1bcc36388a300d6 0x1ccc2dd85ea80e7 0x1cc02884d503d6)))) (q (q (q (w 0x6820d9c6f30d8e 0x7ac0d982ff0752 0x23a437986c700e6 0x1bda039c6c70bea) (w 0x17bc24c80ef07b2 0x2494601842d0a5e 0x252c312862912a2 0x23a436786210e66)) (q (w 0x197c4d9892481df 0x22f403980ef05fe 0x27ec27d805111d2 0x14637986c70bea) (w 0x9446b407382ce 0xccc039888111b2 0x13ec3c6405180a2 0x10e2028c6c700a2))) (q (q (w 0x3462039c4af001a 0x16c42588d930d8e 0x1ccc0f485330bd2 0x14cc2f1899e81df) (w 0x14cc0f48b3282cf 0x59c07741a18e66 0x16c437140ef8342 0x16ec0ec8c8882cf)) (q (w 0x141a0d9c7330343 0x1dfc0748147003a 0x7a641f89cf108e 0x7ae09c813107dd) (w 0x5040a3803b1731 0x741f642179866 0x51c28385010076 0x2c38282)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(5,954862087519248519),(6,119860593524871),(7,8191345248616529993875),(8,119860593524883),(9,138548264091780),(15,3984960646211910934569),(18,16979255381),(20,8560118009301034123397),(21,8560262142083443769477),(27,108312969494662),(30,68009899583546597808709767),(35,128450951049373550557331463),(36,549710667148427715454281367700),(37,65289669010057028514799751),(39,7969961814377993674887),(40,139103321989303),(41,628940642682630724100044357767),(42,1044962120431755399),(44,250085952787434856848778534932),(57,8486484173537817460935),(58,178283314408939000453610389508),(65,70124486732194071404748933),(66,8560262140434175893637),(74,4300366066397728973297321344311428),(75,549700692145365843807141281937),(76,3468379716618840866835),(83,257522661221262924919569956886),(91,10330469431197724491796),(95,6494006103054195196039),(96,7674566190327542120583),(97,936844940499099788),(101,1265541735216627734),(103,12544200348019135275027),(104,11363937490076401287193),(105,6641530511650326749316),(118,11363649242107862032389),(119,1139534415212847257),(126,990909029500002437),(128,77379554490089514330595529),(138,136901479833663),(142,11437553318590417379350),(153,574474000741979680196495859848),(166,231997674965759239698600977497331906474287371810553860),(168,115461603075988646513295454),(176,126034501659974902867107860),(177,314467903544966805623409025044),(178,16980574422),(179,9445872500154771898583),(183,68007870329103000978653317),(186,9187451426842921345160),(187,1139516820946346144),(189,2072676),(190,1121523313090568342),(196,67102135271651103980306574),(199,122105418783588687511167017),(205,8228238752157111845004),(207,1148538315932745878),(208,1153045214095024321),(209,101167352086678),(215,16980279380),(217,1139534415212912833),(242,761166618121920597),(244,13023815693936053395461),(245,7932987261437885997188),(246,28318010464902690997973752619012672195767316824068),(247,8117288054694178029629),(257,37887480827245477927309364557297950856),(259,6247705145133200958469876819853316),(263,810742502202318980),(264,1026919682631049348),(267,56497869158021764166160151371535556628),(271,108202698242201285109817351),(275,262474421489161483201370275844),(276,11953940561512800755716),(277,10847144912193109417990),(283,257511174986999933356833144849),(285,314465182133603519358027694100),(286,8560329690579020873862),(287,1035923583082487942),(288,1035927981531652230),(293,6247705145133938837241673724141572),(297,8782540869556344792471200375939080),(298,1121523314164293729),(301,70125372288515545213755527),(302,1139547059999383758),(306,103669263303120226372460564),(308,3800421132487614603289),(311,18135842811238431282331656),(313,860289795288826018),(314,102266259734690),(316,96725429056282854917668884),(320,9445746397716005126301),(321,110025384135141628253405252),(322,15348127941031868137489),(326,15975263202941212065817),(328,1153048512093036720),(330,51509329287318229683920247373133037572),(331,1148554809278275741),(337,6715317451105015078933),(339,8376949633909195151592244694401028),(340,124825649438156246720233486),(341,10330568516987066195975),(342,14905446626656480772125),(343,8486204891529061244949),(345,8191183131675536392342),(346,11474338736291845914697),(347,122060287959187),(348,633901772789696058665725083805),(349,11363577191111229612061),(350,8781582528674029494438),(353,56497869158019043824780075127055523860),(356,314467903544966811121101479977),(357,16979787800),(360,32038895664264827462058000),(361,1139516821281841314),(362,89464347903048400192700433),(366,66497856775238581711151237),(367,9335065917328412975266),(370,107598382910852910686052425),(371,9408978992213727133853),(376,38386973832963681350492182),(381,1396163716931960851),(383,1139547060267884750),(385,1866130252360779871084523250941964),(389,11364045558875070693396),(397,8194885799887723414043628885344281),(398,26297272838392927807021076),(401,2031668),(402,13134568225872583925796),(406,9445602261084834906272),(407,1121500773102297238),(414,26297162171439285639913479),(424,125907840344228),(425,13134545706772720951337),(426,1139538264174731440),(427,1396149423549374502),(428,103669226418631032005124134),(430,155039394127890),(431,1000352270494106844473351020576),(433,77380661434337277001351325),(434,1540282755446136851),(441,1013428127954239645),(442,9445602261634590720145),(443,77379665039929768600109072),(445,851279847053607069),(447,626467483461876804168786804881),(448,1387154318989631524),(449,3579078225700204052500),(450,1153060607593291949),(452,257520848017045989606124191776),(454,567607605098280528745254924711213544914950),(456,1722604315411533379705876354372066193560482734379326685204),(458,38387195225417763256680495),(463,9482387620504831451221),(464,869299743725289634),(465,106115691282594),(466,11437553313092724973609),(467,68009493665100585403318407),(471,250083535267882063511752671273),(474,11363649245956488470569),(475,9408839379524223475862),(477,1117002668414541833),(479,30527775260712291088408584),(480,628940642424331266672850813070),(487,824253300950188182),(490,9445854479157984428201),(493,31133566489239492302766102),(494,999920078253678749),(499,1153058407294894233),(500,262473514794756239832910438404),(501,123324527485173324740878398),(502,32039670540121858879045636),(503,887298196832829572),(504,896305396087570564),(512,7261835529744121302002566739337220),(513,12027736550504854511622),(520,954875284611965060),(521,1026937276964839556),(528,108202661339699891323461673),(529,3800421137435417001991),(530,15503843529),(531,1022594089789398637279674294345),(533,9187383865151929393302),(539,963883583378350214),(540,1035941177416278150),(541,12655038427455247786006),(552,19647332235247982129479712),(557,17114800359),(559,8783169755489673232327282944024617),(561,12986944719391476154397),(569,15053020595190753755202),(571,923326993851793540),(573,77380439947316950446899353),(577,15385052987366054699085),(580,1121520017173192864),(582,10330505479785952739345),(583,9887945740058032709636),(584,8560262140434176327816),(586,1153052362061488304),(590,1144045712428351662),(598,886471457437845056170932953120),(602,1153058408301527209),(603,490934144717955118),(605,11806488200064071442464),(607,127008023109777),(614,30225949719762040749342724),(615,107598198429891477224464425),(616,119860794826885),(630,16710443045),(634,33249260523574189116170278),(635,55616491349509745386070151),(636,11363649242107861958661),(642,1866192158128120523177374324523020),(644,10330415394599735599109),(647,767592950577297070781524009010),(649,56826647007791321735487001621160362056),(652,68010194893611054185111712),(653,70126220910801628597510310),(658,8191327264457543041159),(661,119311306506264),(672,11437373172956055117849),(675,1022644862607760090003017424928),(678,11806208974138261184544),(680,945896811412547758550583722047),(681,14647106643980540108804),(683,9445854489604955381913),(684,262472306053471621035021844508),(685,77380587377136757713928349),(686,12986944727088527310875),(687,1531276106215890964),(689,1040450275608436886),(690,3689691127350883926025),(691,9445746397716005126289),(692,9445746396066468855963),(700,93696436884977388666396697),(701,3136189716049103593478),(702,9445746396616023679169),(706,17249050688),(711,262470492369558262365773406226),(715,32038674262801896899411984),(720,14905446628856175190060),(726,5192774760820757443082270054563997),(727,26297272815874931079487513),(729,1148541614803345562),(742,1040449724912836774),(743,1121514518004048022),(765,9445881505702477226135),(766,30528992889953937791459348),(767,9445602263832808669337),(770,13023865238483448250441),(771,77378373749830215053623453),(775,1148554809278390456),(776,69823472874997517238272169),(778,1121527164602753222),(782,1148545463832068262),(792,107),(793,1040457422434017446),(795,66796952017898842895228969),(805,9445854487954077450393),(806,93997782959226897801060393),(812,257522056942897136030431387656),(813,8621046651157975999391358970568708),(814,8560302678878135558153),(815,123709488226505),(816,1144045712428294318),(818,200118431744044),(820,84628017435285879810891796),(825,15385039467770878173204),(826,13134563722822712729673),(831,1121520016770392233),(838,136902151168150),(839,102770058275970783923052564),(841,1013428127551529110),(842,10330559516384881221654),(843,1121523865061171383),(844,76775349870719781553152165),(850,2150098843603716459575852614696964),(851,28412966863738020437499911),(852,141304157642848),(853,968378385771577497),(854,16711843924),(858,1148554808674156713),(866,8701416189552167964401422949335060),(873,210474592351280099663320088581),(879,27808430166941764950343700),(882,69521425955105635424600263),(883,614073270296196918405652258838),(884,10330320810210863775751),(885,9445795929614452318384),(886,16980295766),(887,16980295765),(888,77378373754336013234471069),(889,2072790),(899,9187383865151929393300),(904,38386973832974677137661972),(906,3449113),(912,1148554809076883646),(917,141303955062848),(918,101709120864280),(927,2629913),(928,1769950938648330244),(929,11806208974137992675345),(930,1787965337157812228),(932,1823994134176776196),(933,3318039),(934,1842008532686258180),(935,1153060057501933694),(936,1445673074249875476),(938,7674606730971398152334),(939,3547445),(942,138548733993092),(947,3350799),(948,1769972931565568044),(949,99135754568056224505733137),(950,2629943),(951,17614238560735380151424580822902341649),(952,3514653),(953,3350807),(956,12618144956902162473030),(958,3514649),(959,3547417),(967,3547421),(969,3252517),(970,3350821),(972,3252519),(974,1153049059767722065),(977,257511175503540295367743766536),(978,3481897),(980,3547433),(981,311992929976338370547801489474),(982,14794766178158820032578),(983,1783483730447679532),(984,14942340130748496445506),(986,1842030525603495980),(992,3449141),(995,12581062294478367522841),(996,19647332212727234408218646),(998,9445854489054595711145),(1001,3547447),(1002,10330613552982870097937),(1005,972895730905170070),(1006,107598382910851808959569961),(1011,3547457),(1016,3318085),(1017,257522056684620191652565516308),(1018,3252585),(1023,3481929),(1024,126034354072493372836585513),(1027,1040455222470844551),(1028,1134992872366907445),(1029,51177427936563469212387987540404125700),(1031,136354073264332),(1032,262470492148165809933201719312),(1037,3449173),(1041,136904298799288),(1047,1031448023216103557),(1051,12618036865013211799574),(1057,3514721),(1058,574473093789347041394067308676),(1061,38387232159450403762200638),(1062,3481957),(1065,65289410679057909577621637),(1067,3449191),(1068,3481959),(1069,633883637574137181230851162269),(1072,69823878703367138647023751),(1080,15827761329388399509577),(1084,7140254969859233053838438837116960),(1085,9445746397716005191887),(1086,38386863152510234679238678),(1089,633883637721715641268445642897),(1092,102762421323924269040902169),(1093,1265562078530797588),(1094,27808430103891370167140360),(1095,262470492295739760873408970758),(1096,3579051193653321211912),(1107,810733705034899477),(1108,136904298913942),(1109,8412399899736201928725),(1114,16980574308),(1123,954848886466486293),(1129,105015642783906),(1134,15089819494550180372486),(1155,138549270413376),(1160,4685909893919564873760),(1164,136349240836228),(1166,15384967400829514850324),(1167,119307279974472),(1168,9445602263833815302304),(1183,8302003217603390636168),(1198,1121523316177813670),(1203,12618036868861838114889),(1204,12618036870511105556559),(1205,1013428677844263110),(1206,1013430327178879174),(1207,29319919473846178935898120),(1208,1540282755446382614),(1209,1720444882952806462),(1210,1117010917370028164),(1211,3416421),(1212,11363577188362718978073),(1213,11363577188362450542617),(1214,1148536666665377990),(1215,3383639),(1217,3383607),(1218,2547993),(1219,18740379584583234373206036),(1220,25691961310803128658108438),(1222,2150190453584585897409895756611588),(1223,10330568524683647590420),(1224,28412966877236173258014740),(1226,13023973324872827199510),(1228,15237433991081979469849),(1229,1396149973036736534),(1230,1531274456680013844),(1232,3383679),(1233,1148536666665328775),(1234,2039860),(1235,1474612),(1237,181),(1238,8302007711854148894856),(1239,7969862735735947444360),(1242,136350247157824),(1243,1535779155818987590),(1244,2531613),(1245,2629941),(1246,38387453493361538668937248),(1247,1544781406935744532),(1248,17114521793),(1249,140204712845505),(1252,9445854480807251869865),(1253,107598235323379625314820132),(1255,3416405),(1257,12654903335411828523040),(1259,1445708812874547232),(1260,11400380605617169367072),(1263,14647012062339038109700),(1264,2810165),(1267,1445688469291827220),(1268,160950945671151468505186172948),(1271,8117540287063462060180),(1274,89767428043307229095829545),(1276,11363577185613537116185),(1277,2072660),(1278,1855536379099480096),(1279,262470492037476332793191841836),(1280,2072628),(1281,7933005284632488460420),(1283,101167351906367),(1284,1121514518205350023),(1285,3449175),(1288,1720444883154198590),(1289,140202229817497),(1290,127558852092039),(1291,3416373),(1293,1153060607593390268),(1294,1153060606586618013),(1295,2793781),(1296,1139516821416157346),(1297,25692699239112873404039188),(1298,25692699239113973116993556),(1301,29319845709414273399390228),(1304,3514709),(1305,905324691513958536),(1306,1153060607593250925),(1307,8449622213886123122823),(1308,1013428677844189334),(1309,3383655),(1312,77380587521269540660576461),(1315,9445746394416664543325),(1316,9445881507353825247385),(1317,77380034010840044710207624),(1318,9445602263833815302289),(1319,1040432681274646678),(1323,9334921797192467628192),(1324,314470321470415540720478142508),(1325,8560262140434176311432),(1327,3468402264857574031380),(1329,7969898747490334834833),(1330,869298643609600157),(1331,11437553318590417354790),(1332,140754602959038),(1333,2793769),(1334,257522055762161382530610438152),(1337,65288783381671362859958405),(1338,1387154318989631508),(1339,3449161),(1340,65894390187793823386845316),(1341,257520848017045989606123896840),(1342,257520848090832965900962103304),(1343,3449143),(1344,3137847),(1345,38387896201690914952200230),(1349,1387141674270367780),(1350,1950094376940470304),(1352,16711352344),(1353,2793801),(1354,139102919516317),(1355,11806488200064608370720),(1356,1396149973036736550),(1357,1139514621251829917),(1360,3514711),(1362,89464348029142593159110694),(1363,11437553318590417379366),(1364,12544222866021097578525),(1365,77378373745326616365777056),(1367,107598124629397786098835497),(1368,77378373727311666691178653),(1372,1540282755446382662),(1373,109413756493959),(1374,19647332235247982129446932),(1375,2531609),(1376,69521204589656107308613785),(1377,124825428261900238379884582),(1378,140754603065527),(1379,1157562006184059030),(1380,28412966863738020437475350),(1381,8560302678878136598664),(1383,99437875234398051556966408),(1384,120411020517526),(1385,9445602261634255175837),(1386,118208037290131),(1387,12544240884268099321929),(1388,1873515038850056200),(1391,1531274456545517588),(1392,10330415389651463372805),(1394,257506036793989633953746812936),(1398,89464237222577360865640456),(1400,1873533183275270176),(1401,886458763938104537795170590758),(1402,14610298737421724516418),(1403,17047691390),(1404,17249017982),(1405,16711745608),(1406,122060556427421),(1407,140202498285725),(1408,267426484283635819374929559620),(1409,1153058409308422328),(1410,15384967400829044949012),(1411,11363577184513824161817),(1413,29319845686869884097691656),(1414,1544788004810915872),(1415,1720444882952634419),(1416,2793753),(1417,1265558230038773780),(1418,12544222866021097775172),(1419,29319919505397767626555414),(1420,7674624745369370738828),(1421,1751936540138848260),(1422,89464237222577360865640473),(1423,16913473636),(1424,1135044008717492293),(1425,86321730322579),(1426,2109586025132282222282367259844616),(1428,7969822193993922060423),(1429,1121520016770400425),(1430,99135643833552435346219033),(1432,1607802660835196936),(1433,9445746394417134698656),(1434,9445746394417134690464),(1437,7969822190145161576581),(1438,1121523315909263513),(1439,1139516821281816738),(1440,127558852329543),(1441,25994340335139282386731012),(1443,127558851551271),(1446,1396163717401862163),(1448,1148524020201087142),(1449,1013431976379195542),(1453,1153061707238965410),(1456,13208364209916567396390),(1457,1148541614534877334),(1460,1396149973036507155),(1461,1148524020133732502),(1462,118210453504183),(1464,1531277205727518788),(1465,140754602934335),(1467,1135032463845400645),(1468,12987079838376621940768),(1469,140754602877118),(1471,314466089898014508338383159316),(1472,9408956492909435797708),(1473,108202698242201285109932073),(1474,1148536666665377993),(1475,136354408882380),(1476,14094708658021262041135),(1477,2398355975300804935697),(1478,62871559003799854209179781),(1481,999917878962102407),(1482,136353871487108),(1484,6896281739058667973788143892611076),(1485,1720444882952527919),(1486,140754602934455),(1487,140204712902839),(1489,4021795574921199894572),(1493,140204713033950),(1494,10293760624173689438274),(1495,140204712902846),(1498,13208337187768711176199),(1500,10330559509787811454981),(1501,138553432137854),(1502,13134568226422474448964),(1504,13134550210374026240036),(1505,118210252169382),(1508,519972560299795235629690440237428496515116),(1509,1071984270166909129),(1510,99135754491495030974652441),(1511,115465402853049207104331808),(1512,10330505466592283009044),(1513,18135842874288826065534996),(1514,115465402853036562720612384),(1517,1720444884026376251),(1520,76471494859125663271723153),(1521,14905446628855839596585),(1524,1531274456948449348),(1525,19647332235236435579551764),(1527,38387453479834795660148768),(1528,1139547059999326365),(1529,15975263196342934249477),(1530,9150557956290641444996),(1531,89464348038150891455676424),(1532,1153027620231151761),(1534,1535760461839237140),(1535,136353871831166),(1536,8523368657784785150088),(1537,136354073288905),(1538,1585320401323024416),(1539,140204444541150),(1540,2941239),(1541,122408425186410819356295234),(1542,119688342092277903713206338),(1544,140202162454711),(1545,70125667467949770584162437),(1546,574473094970082798742581878982),(1547,574473094970082794893887996036),(1548,373896278838049340145084588064),(1549,29319919527918515347783700),(1551,66498484090639526938181777),(1553,17181958319),(1554,7261894951168312449307894763348000),(1556,11437445232199360462895),(1557,11437445226701466550279),(1558,3456759802610970293228846808983953707041439748),(1560,11806208974138261053457),(1561,12544240884268098854917),(1563,9445746394416597770400),(1564,67),(1565,68010157747887788702957702),(1566,1035950524204638342),(1567,6937217977759180293271517852745798),(1570,65289927228437014676447380),(1571,4665489063924219245439207366377620),(1572,9445777926760882086064),(1573,7969822202789545279623),(1574,29319919527919614859411478),(1575,999917878961954969),(1576,1153060607593250989),(1577,131404995559591),(1580,972895730301067417),(1581,8486475169636828758150),(1582,972878684850626695),(1583,1153058409174204600),(1586,1121527164670107745),(1587,136901480013977),(1588,12618469232568678670421),(1589,31133566520768538924982345),(1590,55616491367525793297211525),(1593,1121527164602982497),(1594,4021795574921199894565),(1598,9445881505702342918306),(1600,574473094970082794893888102536),(1602,12544240884268099248148),(1605,12617964804669589348377),(1606,1387141674270367764),(1607,27808430103891370167156756),(1608,3579051193653321211926),(1610,136904097587353),(1612,9187491980684071469264),(1613,12544222866020157857817),(1616,9445746397716005183689),(1619,8302034753247350694048),(1620,8301967182757513920662),(1621,140202162692249),(1622,11363577191111095369757),(1625,140754602811582),(1626,257522057164172478927826354196),(1629,118761685901462),(1630,1121518367436087446),(1631,227799103071384259407772860436),(1634,8560118005452541927560),(1635,11806353092076256960529),(1636,9187518998432538239112),(1637,15680200877151237996552),(1638,122060287959175),(1640,9187518998432269648040),(1641,118761685573767),(1643,77379554490089514531528857),(1644,1121523315305422983),(1645,9445872500154973225117),(1646,140204712976574),(1649,9445804952206936891567),(1650,1153061706366836926),(1651,7563957791726800871560),(1653,17114833071),(1654,11806353092076257116189),(1656,70126220762173494038659208),(1658,70125667467947571225632921),(1659,8302007711856162185364),(1660,140754602614879),(1663,15237433991081509568537),(1664,66498483964537087903039633),(1666,140204444229727),(1667,1117003217700716560),(1669,2576128490155799620174094440783916),(1671,9445854480807251861673),(1674,1135030815786934473),(1678,1040435979876753577),(1679,107598235323386772274618404),(1680,8560118009301034106889),(1681,10330361346455935025169),(1682,534855083523314630902685024391),(1683,4686022490505305563183),(1684,12986944727637813633041),(1685,10330307299411780313096),(1686,75264155630653002701127814),(1688,77378373754336014710841497),(1689,1153060607592603709),(1692,1139534415682830481),(1698,1040449724912705683),(1699,77380624464302782478155950),(1701,139101979811997),(1702,8486475169636828758163),(1704,123314344747336099095494722),(1707,9372022476213258363054),(1708,8523368650087532626056),(1709,9445746397714998100125),(1714,10773348932546904498180),(1715,1116979029519540358),(1717,262463237744553761983627837444),(1719,144294679032498808326202026140991415001134),(1720,210469454010749894714980565017),(1721,1135017066924613713),(1722,462801633109047799366691630839095225655302),(1726,14093884489946423287870),(1728,28412966877248818111520788),(1732,122105418783589787157012521),(1733,99135754568063921825587268),(1734,999917878961954963),(1735,9445872504003733618864),(1736,11363649242107862130708),(1740,1044962121572753543),(1742,1648378493358686257),(1743,9187302802008508219542),(1744,15089819494548301324294),(1745,107598124516805045628854313),(1746,89464348029142593159110664),(1747,968375087236694169),(1748,7969822190145161552008),(1749,11437445230550093045801),(1751,38387195256937462955900969),(1752,55616823422432118175875205),(1754,4381493223491685054086858595696774),(1757,15089914069593136472110),(1759,70125667467947571359719569),(1760,2150190453584401461496005454520324),(1761,2576128492272046993798198600974340),(1762,70125630574459423940616337),(1765,11806353092076257017881),(1766,6789163013784072249489),(1767,68627683403847410861092449757736149014),(1768,999917878962077849),(1775,27808503967444253712728084),(1776,27808503967444253712728093),(1777,15384967400829514850329),(1779,12544240880419607224340),(1780,102762421292397422382063641),(1781,2150098843603716468584700197396484),(1782,10330424396850718212115),(1783,126034243319974085320417305),(1784,2150098845719447346883892655210500),(1785,89464348029149190027550728),(1787,12130544221903226470881691335905116169),(1788,56494056015493839418056447216622551044),(1790,15089828501747556081668),(1793,262474118076930293647676858374),(1794,14905541226988472623148),(1796,58488607950456210321547721726174265376),(1797,13208422760010325221414),(1800,13208337187768711503919),(1802,64987179156600257604927636),(1803,119989023840511190087385094),(1809,17614238568164834107961725334996574212),(1813,11806208974138462560295),(1814,93091014645392451370721300),(1815,11363649248705133256724),(1819,7748786679090853332252987182530606),(1821,11363487112520941248532),(1822,123315119627687931564097602),(1830,99135754523020228232028167),(1832,138553096519884),(1837,14905446628856040955950),(1838,1139538264443093156),(1840,13134550211474074664996),(1841,77380587570808034231074973),(1842,905324691513983121),(1843,140200082071575),(1847,1012737713966424133435226759174),(1855,11363649248705133297709),(1859,10847144917140509089798),(1864,126034354081518715711144013),(1867,9335065933273747808416),(1872,77378373754336014845100192),(1874,828762948294164630),(1875,2064436),(1876,1116978479696093205),(1877,52),(1878,9445854485755054194857),(1880,29319919505400513654079508),(1882,127558852403366),(1884,9445795942808457650352),(1885,1153058407294771353),(1888,9445746396616224669841),(1891,1139534415548506272),(1896,6308091860250353609142682482032660),(1898,136904298537113),(1900,1135000025098764425),(1901,2150175607069896720337864199553028),(1904,26297272829391227653955609),(1905,15237402463136345677849),(1906,38386973832974677137874969),(1907,6789163013784072274053),(1908,14093884496541143916583),(1912,9445746397715736690845),(1913,1121520017173192861),(1914,9335065933273747398801),(1922,1035927981732978822),(1930,138550747259012),(1931,86321931665555),(1934,75264155630653003640676503),(1935,9187518997882446733481),(1937,10367453008382134755353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3621ecc2c51021 0xfc428e44998262 0x135612a83288963 0xcec0ee87371561) (w 0x312c01e8b288bc7 0xc9c19482b1047e 0xf619d85491daa 0x33c22f5c1bf0e85)) (q (w 0x2caa2fac3390c82 0x301c4b246818a62 0x17f435f8de68dc7 0x10b40f9861a8deb) (w 0x1c741f346fb91b2 0x1c6636388e28e27 0x10866d58c090841 0x1bea38cc71911bd))) (q (q (w 0x3cc14a46fb8c76 0xd3214ac2f301c2 0x385a38dc1591c2a 0x1b2c48c472581c2) (w 0xd1c39b84b48e4f 0x1cf62578438896b 0x1d0e1a3873707cd 0x2f6a3a3cc0b1c09)) (q (w 0x3ac37a47538736 0x1ef432d87c28deb 0xd14756465b85e6 0x278464547398e72) (w 0x7f43e386f48eb3 0x1d7e0ec8b328eb7 0x17a23b2c4930bd1 0x6fc69147818afe)))) (q (q (q (w 0x17e651a85f88f07 0x147204bc137012d 0x49451c478d8a62 0x29ac37a479b8a66) (w 0x8f23d3c07115da 0x2c446f347b38c7e 0x33323dbc4ef0cd2 0x16c466647b98b6e)) (q (w 0x17c47088c248f7f 0x1e603c80c08f8f 0x1d66277875912f5 0x273c4bb89cb09fd) (w 0xa241498d468faf 0xb64532427184e2 0x87420d80a68513 0xa4e1388210814f))) (q (q (w 0xb662d284c3162d 0x18411280cb0289 0xf9414783a28197 0x7560ea8a4d05d6) (w 0x8f2147c07117ed 0x161c004405580aa 0x10cc4b545998b32 0x1f662f88cb48b4b)) (q (w 0x3492007c1c7001d 0x1cd462f47e98666 0x1f660fe87d88fd7 0x140c1b386bf0bf1) (w 0x17e64e789771bc6 0x32623f6c5b10a41 0x16ec49d47ef89a6 0x1c3418f85208ffb))))) (q (q (q (q (w 0x20163388eb8863f 0x203653c84290011 0x25fc67f8b470a2d 0x3e40ab4517821e) (w 0x204e27180c29023 0x148409a812f0961 0x1f4c42b8af2826b 0x25dc1418de68963)) (q (w 0x1cf42f64283939e 0x14c42db87b90f1a 0x7fc0748ae48e7b 0x1f361a287cc83ff) (w 0x2722041c2eb0105 0x12c444a48158a6a 0x2c0a258c6ff1132 0x4dc29048198e6e))) (q (q (w 0x248416d8a64903f 0x209e56981cb05b7 0xa2642d82891105 0x20ae2a2863f0dc1) (w 0x147a418c4c50bb1 0x1843a2407380e6 0x14dc627483380d2 0x20e6257897c906b)) (q (w 0x30aa41dc65319e9 0x28c24f484f976a 0x171c5d540a38812 0x3a4463a46898d12) (w 0x216e4bb8d1f05ca 0x1c0242fc3f51629 0x1dc06045518aa2 0x115c01f84028183)))) (q (q (q (w 0x72404b4701889e 0x16a426185d8812f 0x10d621a85228bb3 0x2bf2433c1310651) (w 0xe5c66345878b0e 0x21fe53a8aa890ef 0x273c423875701e2 0x126c2084881907e)) (q (w 0xd2445f44118062 0x4944d7449b91d6 0x151e2d38546910b 0x9ce1b0828b04e5) (w 0x331203cc4dd00f1 0x2112145c08d0692 0x1b34696800500f6 0xd86320854b0a72))) (q (q (w 0x133226ec137149d 0x121e2818501090e 0x24e2422c6bf1969 0x3562443c92f004a) (w 0x34aa458c3f107de 0x48427b48c381c6 0xc5474383168243 0x15fc2c5880e89ef)) (q (w 0xa1e143848e918b 0xb72247c5c31929 0x162c08042dd83b6 0x23262ca8ef48203) (w 0xa2a2e7c12b0b9d 0x166c15c428b8ca2 0x7560f881d48573 0x1002093c1270fd1)))))) (q (q (q (q (q (w 0x105c16c41f185e6 0xa3e313828e85b3 0x1f62200c3f70fad 0xb3411b47d78c4a) (w 0x16b619885ac846f 0x29a136c26d07b1 0x32ec62340a78c4e 0x117e312845e87b3)) (q (w 0x1c6a369c0f30da5 0x42c065471b8a6e 0x7fe03381fe8197 0xa52136c26d1add) (w 0x3ac2fc42959872 0x22fc07588f08bf3 0xbb4198825e8fb3 0x160c2da82808fd3))) (q (q (w 0x14e0d880528503 0x21d423985ab0aa1 0x1cd476045519c7a 0x5140858da08b57) (w 0x36846f64875828e 0x21d403480610e9a 0x294338849e90eb 0x1e605080789197)) (q (w 0x156a2afc55f0f55 0x160c66b455b8e66 0xcec59e803c8f57 0x7400c8cb4807b) (w 0x27d4545824f0cb6 0x7f42f882f3043a 0x235619a8ab0919b 0x1d962dd87651665)))) (q (q (q (w 0x1fba464c5bb1191 0x16dc43d47ef8b6e 0x1c3457c896090f7 0x7ba46bc965077a) (w 0x32b448741ef8ade 0x29a44b248d9868e 0x377a46dc38f072e 0x124404893101b6)) (q (w 0x39442b487ab0afe 0x15bc24987090966 0xbcc2df8a490bd2 0x30ea024c1d30a92) (w 0x139e68a84e70ad2 0x15bc2b9858f187d 0x256c493899d0a06 0xe9a2b9c93109de))) (q (q (w 0x2d342b984e70016 0x1f144c1897f1462 0x24c40788cad0f7a 0x234417982fd03a6) (w 0x15ce2da8780874f 0x1ff22bfc4d31ca1 0x1b2c49845798af2 0x167c08789710b1f)) (q (w 0x25843c0c7d11542 0x1ff645f88f10af2 0x285c4bd8ef31011 0x24c4082811d0f96) (w 0x14c42dd86cb0a42 0x2d8c0ce848891c3 0x259438f85b90e1a 0x2622470c53111c2))))) (q (q (q (q (w 0x17b438781b1071e 0x1c3e2dc84af0972 0x10e2473c5931ca1 0x333438f870f08b6) (w 0x1e342988b63020a 0x3942387c58f0b72 0x11ec2498839091e 0x14c42dc871f0bd2)) (q (w 0x1e3645f81d3117e 0x16ca387c8e10e1d 0x20e472885210332 0x1c7c29885b90bca) (w 0x14c40ce8b628b67 0x67638f85b90e1a 0x160c72888391de1 0x160e2dc871f0a62))) (q (q (w 0x14c465e87ed0b39 0x1c7c2fd860e9073 0x1be43a745fb8b72 0x1c3c4d2460f8e3e) (w 0x17ec480860f121e 0x1e342dc85831072 0x160c2d985e88b07 0x160e2dc871f0a62)) (q (w 0x6742f484930bd9 0x14c438f85b90b06 0x13bc4df8836833b 0x57c08d8ed88927) (w 0x234424d854903be 0x36c07880eb0fb2 0x1b2c49889a51356 0x1aa4370415f91d6)))) (q (q (q (w 0x14c432885d10b07 0x1b245bb84931276 0x16ce3658931124e 0x1cf42dd86e50a39) (w 0x14c430185b30db6 0x1b245bb84931276 0x16ce3658931124e 0x14c4249c4931275)) (q (w 0x24c43648b77124e 0x124c49845fb8d96 0x17443544493924e 0x24041cb89888c1f) (w 0x22fc1a28339121e 0x259430785570dc2 0x6c42fd8493033a 0x1b244d28b770b66))) (q (q (w 0x124e32886cb1262 0x126c19c88e11201 0x160c4758739121e 0x151432889a50ba2) (w 0x1e042bc458391d6 0x73414b848912ca 0x343c48085af11a2 0x24c44d285d10d52)) (q (w 0x1ce448785450d96 0x3b5445f45799276 0x124c2c185790b67 0x3472249c15f11d6) (w 0x1c09d81330672 0x151439a8d0e800f 0xf1c3e9899a8267 0x322c18e8759105a))))))) (q (q (q (q (q (q (w 0x305c20a81331202 0x243c2a286510d92 0x24c427789a50e72 0x14003413b8d96) (w 0x4f432888e30276 0x4b4480413b9276 0x273c28185f713f2 0x50c0098777142e)) (q (w 0x4ec02d807f0116 0x256c49d84ef03ca 0x1b2c49886c9129a 0x4cc480407f934a) (w 0x1ce4487807f11c2 0x5bc0c9407f934a 0x22942b7805b013a 0x141c1b388090286))) (q (q (w 0x1df40d881bf026a 0x1f444c489cf1bde 0x4741cb85bb0f96 0x24c4364894d11c6) (w 0x25944d285310d96 0x1cac3e6409d833a 0x19fc4804133921e 0x17442988133013a)) (q (w 0x1b2403f8b77124e 0x322a04ec6cb1262 0x1f4c4bf85170a1e 0x379c1798821102e) (w 0x24ec78e84ef1202 0x269403f8927013a 0x1b2c49886c9129a 0x13bc6f3407f8ca2)))) (q (q (q (w 0x254c03f85b2813b 0x1fe475815f0926 0x1ff44b2413b9152 0x249c0e682970912) (w 0x7942d7862311a2 0xd1419c890f1202 0x23ac4ad849b0692 0x1b244a689a51356)) (q (w 0x3ab20afc6cb1262 0x174431189270d52 0x256c0af816f83ca 0x1b2c49886c9129a) (w 0x57e09d893b11d6 0x2743e88dcf102d 0x155c45f87d90d8a 0x246c4ad89270d52))) (q (q (w 0x1b244a689ab0ba2 0x1b2c49884ef0ca2 0x27649d89a505e6 0x139c2f7828111cd) (w 0x336446881cd186e 0x4cc36d849b0b5e 0x240404e85451046 0x24ec0af895302fa)) (q (w 0x23ac2e8807f0276 0x1fe3658931134a 0x240408788a91275 0x414475849b0672) (w 0x1aa42ab409d80fe 0x254a099c6510ba2 0x43c480817d02de 0x1a0449d8133117e))))) (q (q (q (q (w 0x24c403f8105013a 0x256c36486cb129a 0x18a4536407f91d6 0x84c20a895d129a) (w 0xe9455385111cb6 0x1bc4ad898312fe 0x18a46d2409d859a 0x2743cf8b1f0267)) (q (w 0x167c03f806f059a 0x269427785bf12ca 0x23442c985aa813b 0x4ee45287bd195a) (w 0x144420b8e3715e9 0x260c4bf89a1074a 0x256c4a9809d0276 0x15242df8965072e))) (q (q (w 0x16f4728847d03a6 0x1a9c08887490b6a 0x246c2a9886f0b3e 0x13bc4d282f30da6) (w 0xd644b3409d80fe 0x13bc10e86270836 0x27421d89708277 0x167c03f89a50276)) (q (w 0x163c2df8965072e 0x66c061837a813b 0x234427080a10b26 0x6fc0da8e51114a) (w 0x16d42de80db0362 0x26643ba8669028a 0x22fc3fe810f00e2 0x16fc4b28397013a)))) (q (q (q (w 0x27603f88e30b3e 0x2ddc56b8ee10ab1 0x10f448d895b129a 0x18dc4a6413b89de) (w 0x2cf43f585e912a6 0x1fc2e881d30d52 0x1b2c4988549013a 0x3ac768415f8682)) (q (w 0x43c4d2875b0a82 0xe5c03f891b12b6 0x1f745e0866482df 0x285c4bb84011cfe) (w 0x7f431482f30f96 0x1054229419b87ee 0x1b743fd805b0c36 0x84c400815902ae))) (q (q (w 0x4745538e5b020a 0x1d24436819b074a 0x288c06d80e111ba 0x7f421083f712a6) (w 0x1b4c0e98b1f0c52 0x57c47882f3067a 0x256c277816f117e 0x163c1cb807f1236)) (q (w 0x2b411c83c082bf 0x229411e805512ba 0x322c0d881bf082a 0xc3c3be8aa1028a) (w 0x15631a810f0786 0x1dfc0a28eb500a5 0x12e46458437105a 0x84c4ae8617082a)))))) (q (q (q (q (q (w 0x18d402a87d10632 0x1be41e1830f0a1a 0x347a029c10f072e 0x37cc0fc87a112ee) (w 0xc6436082f90d4a 0x4ea02ac629062a 0x2b5c59689710902 0x1f444e787ff1542)) (q (w 0x105c02a87cb0f9e 0x1edc59280e901be 0x14c4a68b770c52 0x9a403884ef12a6) (w 0x14f445f8931021e 0x256c1cb815f0a92 0x1fc12185d11236 0x4ea029c09d087a))) (q (q (w 0x2cb44b884170906 0x13bc0878071164a 0x273c1fb86290be6 0x2a843e787ff0f96) (w 0x77c40440ad8fa2 0x15244d285e91002 0x2b5c2b780ad117e 0x2742e887cb139e)) (q (w 0x13bc02989650e3e 0x2b61fb807f0c52 0xc54728838f19c9 0x17a408287ab0b26) (w 0x29240e9804911a2 0xbcc0fe8a2301e2 0x27403f8549134a 0x13bc02989650e3e)))) (q (q (q (w 0x152024c0ad07ee 0x1edc07480df16e6 0x12445f810f00e2 0x1fc48d895b015a) (w 0x14c4b2871f013a 0x34544934049963e 0x24c41d380490f56 0x16fc4d288db0d96)) (q (w 0x11ea02ac5491492 0x152438486e10d3a 0x6e44f4409d83a6 0x1242448926815b) (w 0xd1c0a58901121e 0x67449d809d0676 0x243a024c58f0b7e 0xcec1a3890100aa))) (q (q (w 0x24ec02485bf013a 0xb340564049833a 0x13b4235808f114a 0x260c6d589530c7e) (w 0x202407888d90f7a 0x17bc2c9849711a2 0x152403f8d151ca2 0xe5c1a088f105e6)) (q (w 0xd1c487833b1202 0x122202ac04912ca 0x152461b80550b6a 0x162c2f7405583a6) (w 0x24c42b98d151ca2 0x74c2a48c3700aa 0x2ccc2578e5080ab 0x15243cd848f0eca))))) (q (q (q (q (w 0x14c487409d83a6 0x2b619d83471202 0x253206fc4df0afd 0x229403787eb0cb2) (w 0x4ee49384c100fe 0x23c41b382f31bc1 0x188409d8375149a 0x2b402986e1121e)) (q (w 0x1244b288e3124e 0x1eac468809d1276 0x17a42b785731262 0x74c2a480df0b6a) (w 0x2f405a405389ca 0x5d415981a90016 0x48c19d86cd19ee 0x15a42b980531202))) (q (q (w 0x37c23c85b50f56 0xf2029c1d30a92 0x39442c581230d9a 0x17bc23d85b50b7a) (w 0xf62a481d300a6 0x20ac4a6816312a5 0x1244b2807f0c96 0x26b459d8094816b)) (q (w 0x2d452f810502b2 0x1fc12188f101e2 0x15bc2cf809d1276 0x164c468858b1262) (w 0x11ec2da85bd1ca2 0x15240e980530bde 0xf64d5803d1202 0x259402a80ad124d)))) (q (q (q (w 0x12604e893b0092 0x25fc4b3863912a5 0x167c078899d102e 0x13bc2c988d10ade) (w 0x124370893b1262 0x39442c5809d124e 0x17bc23d85b50b7a 0x26942a481d300a6)) (q (w 0x23c61e820280ab 0x317402a864b1056 0x11ec2f78049007a 0x15240e9809d00a6) (w 0x229420a8dbe807b 0x14e04488108093 0xf62e886a90079 0x15623084971829))) (q (q (w 0x14541fe84a90abd 0x28c4512811d12e2 0x13bc087898312fe 0x27e449d87bd0f8a) (w 0x13b43ec894d11c2 0x256c4d586c9134a 0x22fc03f85d11236 0x2563658931007a)) (q (w 0x1b244d2875b1299 0x1b2c4988095124e 0x25603f803d117e 0x16ec3af876500e5) (w 0x174408287ed120e 0x13b41474073921e 0x1cc18b87cf0f4a 0x14c436688f105e6)))))))) (q (q (q (q (q (q (q (w 0x22fc21e82691276 0x174404a872b007a 0x1ce03f821d0c06 0x285c6c880e703e1) (w 0x1f3c42c87a50f96 0x26941798317013b 0xf445f86c9129a 0x1d7a056c07f043a)) (q (w 0x43c49d87ed1a2a 0x249c2a280ad020a 0x243c01e88bf00e6 0x1ce2e880950e56) (w 0x24ec3de84ef1dc5 0x1ecc66889f9082a 0x33644d284ed1262 0x1fc12185450d96))) (q (q (w 0x254c187803d117e 0x1d6c2c7407380e6 0x249c36489a5129a 0xf445f807f00e6) (w 0x2084360828c80e7 0x3ac0fe86f50bfa 0x1fc49389a5012b 0x163c4a6803d117e)) (q (w 0x197428140ad8d92 0x20943bf89cf0286 0x13bc20a8515105a 0x4dc78a893b0056) (w 0x1f6427288bf020a 0x1b2c498803d0d9a 0x240405685450c9e 0x291c28040b580e6)))) (q (q (q (w 0x1ddc46889cf039a 0x1fc0358783077e 0x23c434b890f09ca 0x1b244a686cd0fb2) (w 0x2d4454893b09de 0x1b2c49885450c9e 0x174435480731202 0x1ce01e88bf015a)) (q (w 0x167c2808415136d 0x16ac244856f00aa 0x13bc03988a503ae 0x139405a88a91276) (w 0x24c401e86cd0fb2 0x151432786c90d96 0x1fcc511403d815a 0x1ce082868c80ab))) (q (q (w 0x2f2472d82c70795 0x212c508867b0f62 0x24ea03fc5a71afa 0x188c4b88927102a) (w 0x8cc308851a815b 0x254c03980ac816b 0x25343658931016a 0x1cdc364869705da)) (q (w 0xa4a056c3390c42 0xbb45a887e90052 0x4fc1388d20817b 0x2ac42d681b10742) (w 0x20b42bb877f11a2 0x25942d380ad14be 0x1f6401e894311c6 0x24ec03986cb1262))))) (q (q (q (q (w 0x249c3a188bf0a6a 0x2f44a689530c46 0x1b341768697016a 0x188419c87370d92) (w 0x167c75888d0815b 0x2b41d587210b5a 0x1f6449d8073017a 0x188c49387430a6a)) (q (w 0x1b2c05a893112a6 0x1b3434b82ed129a 0x188447187370d92 0x2b619c803d1286) (w 0x70c67c8e671321 0x14d445f87d91276 0x24c431189270e26 0x1b2436686cb129a))) (q (q (w 0xf44a1871d0d6a 0x131413640df8672 0x2445f789bd114a 0x9c41b4826714b2) (w 0xe3c469823b04ee 0x306c0828575064e 0x169c0e189910706 0x24ec45f87d909de)) (q (w 0x24c449385351d76 0x253436589a50c46 0x256c36486cd0dc2 0x194419c88e31236) (w 0x37c4b2803d1286 0x282c4b4409192a6 0x26f46be826d112a 0x254c3118a5917de)))) (q (q (q (w 0x246c4ad839f02fa 0xf44a189650b4e 0x354009413b89de 0x2e340cb80bf0326) (w 0x13a40e4809f05d2 0x2e2c3d388a5124e 0xd9c1b4813b11d6 0x15bc2ba823b04ee)) (q (w 0xe3c469821311a2 0x1c441c18c1b129a 0x269456386db0652 0x25942d388e30d92) (w 0x1cdc48781c309de 0x2fe082803d1286 0x19c1ff8b1315c1 0x1dfc423854681ab))) (q (q (w 0x211c43c413b8eea 0x23c20a2c5a7105a 0x121c03a832f1b22 0xe3c281801d12c2) (w 0x225c5e78d7d0d7a 0x130c40b87791542 0x151c25184a7098a 0x169c277891b0bbe)) (q (w 0x23aa03ac1450eae 0xcbc0be88f11b22 0x1af4281856512c2 0x254c4de86fd071e) (w 0x1de44b484a30956 0x20f44e7897f1342 0x5143ab8075107e 0x258203ac5a709de)))))) (q (q (q (q (q (w 0x4242664145807a 0x140c34a82ab1772 0x1f843f189cf0e2a 0x1a0c632410989de) (w 0x5be22d896082bf 0x2c7a0bac6c912c1 0x5bc4a981978c4a 0x1de20b7c8eb12c2)) (q (w 0x1ddc4128bb9044e 0x27fc09d8bb88337 0xe3471d848706d2 0x12ec0cd8a17139e) (w 0x2642ba810d0212 0x70c60d83831322 0x23aa084c5a709de 0x25320cbc961032e))) (q (q (w 0x26840a8417582ea 0x140c51188170d7a 0x4ec03a814682a3 0x264408681050132) (w 0x1d60a289430b4e 0x144c6fe8bf31059 0x26442ba807508e6 0x256c0e18c1b0706)) (q (w 0x250c2d384ef1236 0x282c6344099828a 0x1c0c1f9889508c2 0x1a7c33b811502a2) (w 0x1b8463289a509da 0x26445f854b0676 0x254c2d3896109de 0x26649381451286)))) (q (q (q (w 0x282c66380490ef1 0x1c0c44c88950fce 0x319434f8677022a 0x25842a5833b0dc2) (w 0x1260a289430b4e 0x26402489ab0fb1 0x5bc4b2862111d6 0x18a4493819712a6)) (q (w 0x43648088eb02ea 0x2aaa09dc629163d 0x264413281b106ce 0x1b244a6807312e2) (w 0x1b3447887d90e6e 0x4ec4938743117e 0x2404086890f066a 0x169c475896111c6))) (q (q (w 0x5144a1816f12ca 0x25c44f08d90821b 0x23c43ec810f05e6 0x169c3a186cd117e) (w 0x5144a1816f12ca 0x23ac3148927021a 0xfac3bc413b92c2 0xff44bf89a10e9a)) (q (w 0x364451187bd07fe 0x5460fe85a709de 0x1f7c72d89830749 0x22940e2887708a2) (w 0x36c0798a630e92 0x23c417981fd02a2 0x41408981110d9a 0xe5c45f887d0a96))))) (q (q (q (q (w 0x249c09d890f1dca 0x258448d895b0c52 0x5bc4b285a711d6 0x2c7c08681451286) (w 0x9144fc410d92c2 0x20b43bf87570286 0x43c07589711592 0x196a09dc2f309de)) (q (w 0x74243415187fe 0x1e9451882fb049e 0x1ef43e187c51306 0x108c10e8a230612) (w 0x25820b7c4ef05e6 0x243a0bac8eb09da 0x193458f418f831e 0x65e47888eb12c2))) (q (q (w 0x66e39b83471241 0x66c487836d0b41 0x676471895b06ce 0x5541a38d89121d) (w 0x1e94127824d00b6 0x71c0ce8a8b0f86 0x3c407988d10e92 0x67648d895b01b6)) (q (w 0xfe41fa8edb1585 0x5bc00e81f08373 0x28ec3d281b9049e 0x288c18487bd0f86) (w 0x41408788bf033a 0x256c0cb8dab062e 0x87408689611236 0x23c4179842311d6)))) (q (q (q (w 0x5d427781451286 0x29c326816e832f 0x65c08882fb01c2 0x434475821d02ea) (w 0x2592053c8f105e6 0x84c2d384150c3a 0x25fc17d83650a2a 0x38418487bd1306)) (q (w 0x5144a184ef0222 0x4464b0863905e6 0x250c2cf85a70dc5 0x2ae20b7c961028a) (w 0xc243de897f1682 0x5bc4b0863905e6 0x19dc6be417592a6 0x105430e861912ca))) (q (q (w 0x250c4bf89a11572 0x5bc4b08639028a 0x396c0cd890e832f 0x65c3de830506ce) (w 0x238c4ad8311038e 0x65e10982f312c2 0x243c39b83471a61 0xc141c783671cb6)) (q (w 0x20b43e98757062a 0x23443a4819712e2 0x5d43ec80f101e6 0x256c109821b042a) (w 0x5bc17989611236 0x65e47889530222 0x9341b3819b031d 0x1f3c50b87a5060a))))))) (q (q (q (q (q (q (w 0x1d2418981c70f96 0x3c4079819d11a2 0xbcc471891b12b6 0x249c2a58466831f) (w 0x2ae4127805b0886 0x1f0c12a897f0f4a 0xc240ba83f30f7a 0x2b24082818f1446)) (q (w 0x18e40868111032e 0xbcc27786a712c2 0x254c0b7813b117e 0x250c47588f1014e) (w 0x23ac4b084ed028a 0x1c4446840a79356 0x6c416687a28223 0x56c0ac88a500b6))) (q (q (w 0xc2c441413b94c6 0x3c445286c103ce 0x2694276876b155e 0x20743ab87ff109a) (w 0x23442bb8ad71042 0x1d0c2f1892716ee 0x5144a184ef11c6 0x253439b810d11d6)) (q (w 0x29c48083350d92 0x2ff20b7c90f12c2 0xd9c2bb850103fa 0x2aac46888a711e2) (w 0x1cdc47188d5065a 0x5d619a86c9129a 0x1b7c2bb81cb11a1 0x6c445f80eb00e6)))) (q (q (q (w 0x2404487816f02ea 0x250c4b088eb014e 0x25844d284ef028a 0x5d62e2870c82df) (w 0xcac629825b047d 0x23ac0fe805507e6 0x5d47288b1f09b6 0x32cc0af8ac50d16)) (q (w 0x5d6327871d077a 0x15d406a80751c45 0x259404c8c1b0212 0x70c4c8810502ea) (w 0x246c4ad88bf0fb2 0x4340a2894309de 0x3a9c17e80a71202 0x193c21e88eb02de))) (q (q (w 0x134640407592c2 0x84c11f813b1576 0x23ac0918c670652 0x4542a586c90676) (w 0xcec1f38af90092 0x240408684fb00ea 0x193c475816f014e 0x169c46b404992c2)) (q (w 0x5144a180490b3e 0xf6a024c0a71202 0x1b244a9894d09da 0x249c475896508b6) (w 0x1532026c9610092 0x12ec5bc8bc906da 0x20f441687e705b2 0x217c550889712fe))))) (q (q (q (q (w 0x169c4b88825139e 0x4541e5407589de 0x2a94639894c8133 0x35f415289530cee) (w 0x2641e38e5b00fe 0x2584277891b12b6 0x3a9c0538901021a 0x5144a1816f11d6)) (q (w 0x2e6c1638bc880ff 0x246c4ad87b100fe 0x250c0b785a711d6 0x2c845b8407f828a) (w 0x1fc5908d8a8133 0x225c42f80750132 0x1f9c3d489cf0ffe 0x20b441288291542))) (q (q (w 0x256c02685a712e2 0x5144a184ef1236 0x23ac0b78ea7021a 0x1364b08049124e) (w 0x10401d8acf1c99 0x2ddc0fe80550af6 0x258427786c9129a 0x23ac75380a7021a)) (q (w 0x1360268049124e 0x13445f8095163d 0x249c4758ea712c2 0xd400940498092) (w 0x13a441d8da91652 0x90c24d854b0e0e 0xd645f828b011a 0x250c06d80f50221)))) (q (q (q (w 0x46c0aa404d828a 0x90c24d88bf009a 0x27f2026c9610092 0x188c08284c1054e) (w 0xbc4a68155018e 0x246c00a820d0066 0x2be42d3895b073e 0xbbc13381451286)) (q (w 0x22fc04682430936 0x12401a89270ca2 0xad4553401592c2 0x8c411a890112a6) (w 0x249c02680150026 0x2341458213006a 0x243c45f804909de 0x258457c85a70e6e))) (q (q (w 0x154200ac1451286 0x259c20b84411cde 0x25fc4d0885f0ef2 0x177c41f883d139e) (w 0x249c2d384ef0996 0xbc408281130856 0x5144a1891b12b6 0x177a017c04912c2)) (q (w 0x249c6b989530c0a 0x250c277842b02fa 0x48c0248961028a 0x54452802f1202) (w 0x2be41cf890f0b4e 0x5144a1895b0e6e 0x564b08049117e 0x1fe44128d8b10b5)))))) (q (q (q (q (q (w 0x109c4b386230ae2 0x2ddc4a985f118d6 0x246c3648f1f129a 0x5144a184ef0a1a) (w 0xbe49389610092 0xd6024895b03c9 0x20fc3bc84450bb5 0x169c40b89cf12fe)) (q (w 0x11244e98778809b 0x13bc02684ff0882 0x44c023404d8b4e 0xa2c05488dd0426) (w 0x35cc3aa84730a06 0x1304261844d0892 0x13bc48d895b161a 0xd402685750ae2))) (q (q (w 0x249c2d3802f1202 0x90c24d801507ce 0x250c45f89610092 0x20944e78829028a) (w 0x105c2208d74805f 0x20944e7802f083a 0x15c4277891b12b6 0x249c01a804d0aea)) (q (w 0x90c24d801507ce 0x250c45f89610092 0x3c5c009402f828a 0x36c43648361046a) (w 0x25c44b3810512a6 0x1342bb88d1005e 0x250c27785a7006a 0x249c32886e1028a)))) (q (q (q (w 0x90c24d801507ce 0xbe45f89610092 0x25344a9862303c9 0x2594364845b008f) (w 0x541f38927005e 0x90c24d88bf12b6 0x249a00ac9610092 0x1c4c364845b008e)) (q (w 0x90c24d88bf12b6 0x2342017c9610092 0x1d62bb8047838e 0x5144a18927009a) (w 0x36c3888046809b 0x5144a1810502b6 0x124121849b117e 0x1d4626404792c2))) (q (q (w 0x1d0c2a5890f008e 0x169c01a804d0126 0x13bc00a802f12ca 0x1244b081451286) (w 0x214c3ae4015917e 0x20c452402f8362 0x6f40dd8033121e 0x36a401788d10206)) (q (w 0x19542a587070856 0x2582017c1b10126 0x752019c0490ca2 0xbac01982670e6e) (w 0x6ec48788a5011a 0x90c24d8015037a 0x250c4b08049117e 0x181c2ff4035828a))))) (q (q (q (q (w 0x3b9c08282f0808f 0x8d411980131202 0x2584121849b1b9a 0x71445288bf0092) (w 0x234400a81451286 0x2a9c480404d806a 0x82c3e9875d1b3e 0x259c4a6882d041a)) (q (w 0x169c02689530c46 0xbc49384ef11c6 0xbf445f82430936 0x1240f284fb12c2) (w 0x5144a1801512b6 0x188c4a9404d8426 0x2594364845b129a 0xa2c1778267009a))) (q (q (w 0x7940e288a5011a 0x126c017892712b6 0x258402488bf0486 0x5427d81451286) (w 0x1cdc023401585fa 0x22fc4718015121e 0x258402482430936 0x2584328803511a2)) (q (w 0x34144b040158092 0x37c22d8952805f 0x263c1c88d80806b 0x70c07584ef021e) (w 0xb8c05f8090808f 0x26440828d9f02fa 0x240401a89650b4e 0x256c0f281c3008e)))) (q (q (q (w 0x5144a188e31236 0x54075804912c2 0x4fc02d8a4a806b 0x2d840d883a10cee) (w 0x1dfc42c88d50b5a 0x15dc416882911a2 0x250c4718a5f12e2 0x84c039894d015a)) (q (w 0x254c36482fd017a 0x1b842a782ed0c22 0xd1407580330e6e 0x25840248035121e) (w 0x4f427d850d028a 0xbc4b24047802a 0x250c023802f8b4e 0x11e01a890f028a))) (q (q (w 0x243c0a2802f1285 0x3994452402f806a 0x360456481c10426 0x2404179810f005e) (w 0x1cdc370854f008e 0xcc01a890f068a 0x143400a813d01d6 0x5144a184ef09f6)) (q (w 0x25844d2804912c2 0x4a408f8012802b 0xce0e78120805f 0x223a01ac6cd12c1) (w 0x141c28084f109e6 0x14cc08f8b62808f 0x136376893a8093 0x142a039c73b0341))))))))) (q (q (q (q (q (q (q (q (w 0x16ec2f24075881e 0x10bc0478db480ff 0x2461cb8cec8107 0x26626184190711) (w 0x2c62053c73b0af9 0x104414c40a9813e 0xa74150860c815b 0x2fe3988ea0817b)) (q (w 0x323206ac06908ad 0x276418340df81e2 0x40e07882f306de 0x4263df87b90019) (w 0x2902086c5771261 0x7d414c410f8e5e 0x138c336849e8223 0x4562e38b808227))) (q (q (w 0x5208dc1290869 0xb6c5694025804a 0x48e3a18afa8243 0x5649d80151261) (w 0xbcc6c881510fad 0x4fe1a288148277 0x99a0a2c06b05a1 0x1b1c00a415185d6)) (q (w 0x5120bac6cb02df 0x195c13f83a506ae 0x27d404e88cd049e 0x7f4312801f1b5e) (w 0x4ea0a2c21d05e6 0x1cdc5bd417d81d6 0xbcc04e8daa831f 0x63e1d8818e813b)))) (q (q (q (w 0x22dc0cbc6c70079 0x25340be89528337 0x5bc66889011262 0x23ac3648afb0d8e) (w 0x14d400a417d8d8e 0x1b1c327817d0d2e 0x1aba0bec6cb15f6 0x5ba0cec6b71aae)) (q (w 0x5f41a2813f07aa 0x48c548873715f6 0x162c4f7413f934a 0x686602821682fb) (w 0x6ae0d584bd034d 0xae31d842d0055 0x4c40f583f108c1 0x16c465041398272))) (q (q (w 0x5f629d817c8373 0x2fe20ddc6d7134d 0x2a4c28341bf870e 0x75e1b4897883ab) (w 0x79625d8e5b06bd 0x250a0f3c3210a45 0x1d446e5403d807a 0x7e627085ee83d7)) (q (w 0x7143b582531005 0x16ec66d420380de 0x241404a8902841b 0x21c43e242159212) (w 0x89e04a894c8437 0xbd41b48393075d 0x17f435f80548473 0x96e363803c849b))))) (q (q (q (q (w 0x99607589e70bd5 0x4fa10ac215115d 0x90c456834b012a 0xd1419f88e5134e) (w 0x9c6363890084d3 0x28cc2fa80070421 0x15c216845d05c6 0x186c05a851b149e)) (q (w 0xce411986e106c2 0x18e413886cd0d92 0x15e3658014800f 0x9c412d825503cd) (w 0x14d421686e10c36 0x1b8205ac1750c72 0x22fc19d81e78a72 0x24c405a8927012a))) (q (q (w 0x1b1c0ba894d11d6 0x1b344d386c90d96 0x1e003863904e2 0xfdc31481fd0499) (w 0x1a142198618816b 0x4ac26a85ce8423 0x936138833b04b6 0x1ab212ac33909b9)) (q (w 0x2542c7427f8d96 0x1b244a689ab134e 0x249c49d824d117e 0x23aa126c0070e52) (w 0x9c449d824d04aa 0x15a126c0070e52 0x93428680070e52 0x5409c8562849b)))) (q (q (q (w 0x1b2c126872904e2 0x96c632869f0db2 0x4e600387190c72 0x1ca409c802b0029) (w 0x1a7c36c86cb049a 0x1c31c825b18ca 0x4e622d8af6800f 0x1d6004859900e9)) (q (w 0x5ba126c5391031 0x10414a425589f6 0x474553830904e3 0xbcc1cb87d30eae) (w 0x81e6f382068503 0x4143818a810239 0xe5c28e85230b3e 0xa3614088988517))) (q (q (w 0xbcc18a82710625 0x1b1c632803c84e3 0xa34381428f8c82 0xfc408f85210b3e) (w 0x184c12f802903ea 0xa3c33b86a10516 0x1b846cc8139072e 0x269c54883490a72)) (q (w 0x9fc32080070d9a 0xa638c81750a1a 0x14e43638819121d 0xa439681751522) (w 0xd1c40c40298486 0x97e363890e8273 0xa2e3b584010ff5 0x932147c1250fb5)))))) (q (q (q (q (q (w 0x4e412f424d868e 0x4e42a186ac8273 0x4e612f824d04aa 0x2a420afc15f15ed) (w 0x73c06041398272 0x1c1cb815e8183 0x57e31c813904b6 0x73e003830f19a1)) (q (w 0x93636486c71299 0x24c468f828110a1 0x9560fe89270c52 0x95435c828d0dfd) (w 0x19dc36581fd1262 0x116c57b863918ca 0x934003815f0272 0x143412d802911d6))) (q (q (w 0x1b1c02b8035134e 0xa40e78014806b 0xa636386cb006a 0xd62188a1508cd) (w 0x177202bc1e303f1 0x20fc4198675181a 0x41c263844d109a 0x2234515881d139e)) (q (w 0xfdc61c8c85191e 0x5429a89268273 0x73e3f38dca82bf 0x57e0af853f124d) (w 0x6860db85770341 0x13e20f1c9cf008d 0x7e60348ae1157e 0x13dc27986730f95)))) (q (q (q (w 0x30e43cc89df0e8a 0xa364228a2284ab 0x1ebc261867d1379 0xa32149cc0d15ea) (w 0x1df40a1428d840a 0x47403081438fa2 0xbcc61c89df04aa 0x7e212ac09501d6)) (q (w 0xda455e41f981ce 0xa5e7018aa6852b 0x18fc30a869f1829 0x1420980348543) (w 0x95c15086e0800b 0x1b2c002823d0c36 0x18fc003830f0d92 0x5bc2e1851c800b))) (q (q (w 0x12cc0028c170012 0x1b243658615182a 0x10b400a40058c7e 0x1636386cb000a) (w 0x7cc045812f08ed 0x5bc2e685631992 0x269417e86cb10c2 0x332200ac0050d92)) (q (w 0x1b2c0b785cd04ae 0x5d2002c015000a 0x1c187800519a2 0x1621e86c702be) (w 0x51c283844b0bc1 0xa43be8a311086 0x563638005124e 0x2294320834502a1))))) (q (q (q (q (w 0x16c038806d11d6 0x1b1c00289270052 0xd45908890806b 0x32b44fc890f03ea) (w 0x24c42bb80150f8a 0x1b1c00382f3036e 0x269401480e3000a 0x5636586c7007a)) (q (w 0x15d41b4836d0525 0x95409c8d711222 0x7e40758c39072e 0x319201ac2f30386) (w 0x253404a88eb0c82 0x26943638005124e 0xd457b86830052 0x256c0038603121e))) (q (q (w 0x25344d28029124e 0x482003c0050d8e 0xd1401ac1cb0e6e 0x253404a88eb000e) (w 0x24c4002892711c6 0x1b2c4d280290d8e 0x5436388d10d92 0x3ac3bb848c800b)) (q (w 0x16002825a800f 0x167200ac6c71275 0x11d42f285ed03be 0xe5c55e402988f2) (w 0x164c02b412185e6 0x4e636388ea80af 0x32d20a8c7d31531 0x23a20b7c3ff040a)))) (q (q (q (w 0x14dc14741398272 0xb4c1f041758852 0x3ac16141f387ca 0x8f61c78bae840b) (w 0x1c2a087c4df021d 0x2d6a12ac68b19c6 0x1cc41c242578b96 0x6d40718278851f)) (q (w 0x2840618a9a8527 0xa9e17e834e8543 0xd32155c2fd0695 0xbf410742b385fa) (w 0x2e17e800a841f 0x34a15ac2fd114d 0xbf438d40d385fa 0xb4e17e87d885a3))) (q (q (w 0x6c28186c3160d 0x1b446142d9803a 0xc5c1d28dea85b7 0x1afc30442e985e6) (w 0x50c18b42f18a02 0x2a641cd82e88287 0x24920fbc1fb03ee 0x172c6e841fb97a2)) (q (w 0x10bc025852285d3 0x3dc38c83f08097 0x1c6423b42f981fa 0x127a17dc0fd01ee) (w 0x9c016846b0d46 0x16ec0808b5301a6 0x101402582fb0376 0xdcc0be852f09b2))))))) (q (q (q (q (q (q (w 0x15b4004402789b2 0x197c5a980d30332 0x16ec0dd8ca7004e 0x52449f402d8a5e) (w 0x42417c83ef0a46 0x3dc07e80270a5e 0x13941b9404b8e32 0x1c9a016c04b005a)) (q (w 0xb4084850b0816 0x15b2016c52f004e 0x442d8852101ae 0x14bc013865f005a) (w 0x1b2c32f88c4804f 0x7346ad4027804e 0x12e3148400805b 0x34e50b89cf0d1d))) (q (q (w 0x35e59a82ff0bdd 0x1f429b812902ad 0x3e407a847681ef 0x7cc510892081f3) (w 0x216470540fd8e62 0x4263e784b10203 0x1aba0a4c84d1cc1 0x7c20bec70b04e6)) (q (w 0xbcc6c883530042 0x40608087ce8043 0x42610e81091b55 0xc220ccc3ed1bd1) (w 0x1d320ddc2451b82 0x13ac2b3403f807e 0x916075848c83e7 0x10e2138c0eb04e1)))) (q (q (q (w 0x14c4139c96d0f7e 0xfd4263844e85f3 0xbf63978ca085f7 0xbe6002847905f1) (w 0x149a01cc039008d 0x88454c41318262 0x74407e4307873a 0x141c23f82c283a3)) (q (w 0x95612a8a9a8587 0xc2e26d866d143a 0x286a17ec5bb05f9 0x4fc44343118b22) (w 0x29a0d9c43d0366 0x3b1a053c1b30b1a 0x4e20d9c1d90b1a 0x1bbc0d741d98686))) (q (q (w 0x6be0d982cb01de 0x3a5a0fbc1f713f1 0x1f2c4e785070ade 0x842165c3f701d6) (w 0xe3c18982130c7a 0xbcc3998b3f07c6 0xf0c2e889b50596 0x25409c88df05da)) (q (w 0x29c492892f0b6e 0x6bc0bd81b3110e 0x8bc1d682bc862f 0x4e417683170d22) (w 0x5ec0d9892f012a 0xaf60d780a7124a 0x32a40d6812f02f1 0x156c1bc8b3f0166))))) (q (q (q (q (w 0x16dc23c873307c6 0x17444da888705da 0x25409c88df0786 0x24940bd81b3125e) (w 0x1d4a059c1af014e 0x11c33b88171342 0x3a5c337856f0d66 0x30b4250873309a6)) (q (w 0xc4c5b48223044a 0x2cc1c783a307ae 0x188c65a816f0402 0xb2c15e89510be2) (w 0x26d44e182df12c6 0xbcc1e185d11872 0x221c2db895711be 0x25409c83f701d6))) (q (q (w 0x24940bd81b3125e 0x2ce36381af014e 0xb6a097c5b1101d 0x228c1b388cf1e46) (w 0xe8c0f983e30ab6 0xa3c46f87330b76 0x249449780b305fe 0x1bcc07788bd014e)) (q (w 0x3f417682a6814f 0x174418789b5014e 0x1bcc46f80ef0786 0x29e50086c70da2) (w 0xfdc31181491039 0x247c29240b3990a 0x526094850d124a 0x260c4d08ee91531)))) (q (q (q (w 0x1d240f24179873a 0x188c17241ad8a12 0x113c00c803e835f 0x42c58d401988ae) (w 0x434468403f820e 0x39c033826e821b 0x29645b0822880cf 0x91c3f885751446)) (q (w 0x13cc1c982c70492 0x7945bc82f7019e 0x19c0d683cd07a6 0x28ec137807100be) (w 0x1f844218a310f7a 0x1f143be8141142e 0xf22033c1c3061a 0x3ac5e940e78b42))) (q (q (w 0x6ce0228452835b 0x16a441841e580c6 0x8a6133813883e7 0x22c2123c2ed0271) (w 0x14dc44242498df6 0xaf66048b8284cf 0x4a608f81291231 0xa2e31483f70515)) (q (w 0x4e208ac1151755 0x194409c407b80f6 0xb6e0fe828a8597 0x21240798a3b03e1) (w 0xb7e267816313ea 0x14e4002811f1a99 0x212451d845e85cb 0x25341a9890110a2)))))) (q (q (q (q (q (w 0x1b245bb81391582 0x256c091843d096a 0x13429c86c712a6 0xd1c0028eab004a) (w 0x98c09c412384fe 0x14346a2824884c7 0xb1c3da42498a6e 0x36ec1e683d30726)) (q (w 0x6d445e42ed8976 0x1cbc18841b5919e 0xc4e36389188623 0xc5e3f38a3b0f8d) (w 0x4a18cc6530271 0xfdc2fc40138626 0xc760ed8c6c8627 0x2c8a03cc1c900f1))) (q (q (w 0x3fc03a412d825a 0x3fe0f0828880eb 0x20a0f0c38b17c1 0xcd413440838a6e) (w 0x5be079816e84d3 0x1bc2144c6251199 0x1c5c0be43218396 0x7ae0e181ea82fb)) (q (w 0x80a074c0e905b1 0xd2409c4203859a 0x4e2195c6e105b3 0xb8c09c42e185c2) (w 0x826104813885c7 0x4e2175c2eb0271 0x18f409c432d8c92 0xcf63218138865f)))) (q (q (q (w 0x4e219cc3390271 0xcc409c433f868a 0xbbe17781388663 0x4e216bc2d70271) (w 0x24c09c408d811a 0x21e04381388127 0x4e219bc3370271 0x8bc09c422d845a)) (q (w 0x8d611a8138845f 0x4e2119c2330271 0x22c09c420b8416 0x96612c81388117) (w 0x4e2118c2310271 0x90c11f413984c2 0x83e121820e847f 0xaaa130c243054d))) (q (q (w 0x90c15942a78486 0x68607281a08487 0x119a155c3a30641 0x119a159c5370126) (w 0x37c2190c0930632 0x1e7422b434180c6 0x8a4426805b035e 0x8cc19781388687)) (q (w 0xd1e19b8da6868b 0x2e1c29384590a41 0x1804203840d172a 0x2e6422584cc8693) (w 0x1e1c0b484710aba 0xe066803b0006 0x51c00e844b07d1 0x273c38a8c9b0342))))) (q (q (q (q (w 0xd6c1e687e10fc6 0x12143d6878702d2 0x17742f08561094a 0x35aa0d0c57701ca) (w 0xd6c14f827d0076 0x1dfc1e683d3028e 0x68442381e90fce 0x2434066857701ca)) (q (w 0x26a0d0c91712ae 0x303413585db098a 0x2aa424583ed0006 0x1d843e28a311936) (w 0x2d0c58d874512f6 0x34c3bb81470076 0xe06680eb1102 0x2d0c0c189b912f5))) (q (q (w 0x1ddc0a3803b0006 0xe06680eb01a6 0x5c18186c30a09 0x21fa00bc01b003a) (w 0x6043c5881b0f82 0x1ddc0a380170006 0x1c12001c0eb01a6 0x92c15282170b52)) (q (w 0x206c3e083a51532 0x1e243c589831342 0x249200dc39d01d6 0x222409c8951067a) (w 0x7b412382130446 0x206c53f83a51532 0xab41ce837106d6 0x7d41b7890d0e92)))) (q (q (q (w 0x303433e8704803b 0x85e64d848b040a 0x88c09c832f12a1 0xe9454c82470426) (w 0x225410b88210fa6 0x51c02d81f5003a 0xab41ce874501d6 0x761b7890d0e92)) (q (w 0x1f144d08a31042d 0x74184424b8f7a 0x1d24156839d0496 0x85a00ec0eb0e8a) (w 0x1f2c3e989cf1132 0x143638952842f 0x2a64111801d0497 0x1ebc1ce82f3042e))) (q (q (w 0x1c1200ec36b06e2 0x1f4c4d08a99054a 0x15841028821102e 0x5fc0b4847108de) (w 0x1e14075801b003a 0xdac1b887af073a 0x26c05c85da8037 0x178200ec763181a)) (q (w 0x20fc0bf801d090a 0x140441089cf0f1e 0x51c00d86bb06ba 0x6e3c2837101d6) (w 0x1aec1528c0d0e09 0x2aa454c81ed07fa 0x260c4d083091936 0x1ddc3ba8a17139e)))))))) (q (q (q (q (q (q (w 0x1ebc3c8839d0036 0x42c17989df007e 0xdc41b580eb020e 0x7609f825e8037) (w 0xbcc0768a1f1865 0x6dc00d8002807f 0x26844238bce8037 0x1dfc1b88d0b0d76)) (q (w 0x262436f83fd0eea 0x6c6478695035a 0x6dc07282f3007e 0x177c2d48d508137) (w 0x48c48540b98bc2 0x9d2072c0051176 0x2002076c2e305ae 0x7f41fb804b03de))) (q (q (w 0x7c420141698c52 0x219c46e88ff0fee 0x114c10980450946 0x1fec42a824f08ae) (w 0x18a40fe83f70f42 0x2840b4404581e6 0x64425081730022 0x15d41b3836d1746)) (q (w 0x20045b887dd0ade 0x1144e789770096 0x54c04080770026 0x14cc4a08c3900b6) (w 0x18a40fe83f7009a 0x3c446781db01b6 0x14ac497891f016a 0x237c1bf4045827a)))) (q (q (q (w 0x554121896102a7 0x228c0ed82dd0252 0x15bc1b389510406 0x25dc0258801099e) (w 0x7f41fb89410786 0x3c446780db0c52 0xd04552404b816a 0x54a0b4c62915da)) (q (w 0x3c446780db0ade 0x18a40fe82d51146 0x254435288ff12c2 0xdb43d08169131a) (w 0x3cc4ab80e106d2 0x2fc40a94173816a 0x233c06d8af50942 0x7f416a88a301e2))) (q (q (w 0x1a9447f89610c52 0x1e840b4898d12a2 0x255c070836906da 0x1f720a9c0b501e6) (w 0x2fa440e884d0cca 0x18a41fb817302a6 0x2d4392886906da 0x11b4263870082a7)) (q (w 0xfdc46e87f702a6 0x5a44c687fb0c52 0x3841b4836d0f42 0x79405a80f312ae) (w 0xfdc4ab836902d2 0x2d407980e10c52 0x93a0a9c7fb0f42 0x1fec3d080630366))))) (q (q (q (q (w 0x354410d830480c7 0x131c25182f507da 0x4cc22b845317c6 0x237431481fd07ee) (w 0x2d407080f30e92 0x100c23686648267 0x1f0c42684cf0fba 0xfdc13582f5060a)) (q (w 0x398a0b9c62903fa 0x187c30d869b0d0e 0x25843ee8bf10cc6 0xfdc46f87c3109a) (w 0x38ac115417f8c52 0x10644a8817f076a 0x1f8407888cf0942 0x2f8c20a87410f2e))) (q (q (w 0x5cc0b482130e92 0x1c9443488dd0fee 0xfdc0fe862900c6 0x38407987a102a6) (w 0x5a661c8957016a 0x20743e1838115ad 0x35443808353109a 0x23743fb844702d2)) (q (w 0x18a40318133016a 0x1fec0a983f703fa 0x4ce61c89570f42 0x1d5c4268da30609) (w 0x354427f8821103a 0x113c17d84c307da 0x54c03188dd0266 0xfdc4ab8c390ff6)))) (q (q (q (w 0x2d4079862903fa 0x11410188a280c7 0x2d431480630096 0x14ac497891f07ee) (w 0x1342998941027a 0x359c2178c58808b 0x14dc095815b0097 0x24a026c3370126)) (q (w 0x3ce0ac81570486 0x4ce049831908d1 0xd8a097c5b7025d 0xaec19141538e2e) (w 0x6d40a08777142e 0x5a6467813d1d52 0x4400680090025 0x3629887ee8013))) (q (q (w 0x49c008c0f50025 0xccc0ee8c451676 0x13c00841278256 0x46095815d02b2) (w 0xe5c04e404f9676 0xbdc184409d828a 0x5c406c40dd81ba 0x5c6119834681b3)) (q (w 0x10e20b9c0ed0d61 0x4ac19d85231576 0x2e7a0bfccbb000a 0x1c7419541ad8b96) (w 0x334c12041b38596 0x7b615e8daa83cb 0x296a0f7c699041d 0x4e20f8c4070c8e)))))) (q (q (q (q (w 0x8fa102c21303ea 0x69405442178562 0x3c1413141a591a6 0x8c4194421b8452) (w 0x8ae25786ea8453 0x304a09cc2090271 0x10e40cf424189a2 0x67e2e088350256)) (q (w 0x99a131c12b16d5 0x8bc75a42678126 0xc6475c422f865e 0x16442c0800884d7) (w 0xa966288c7c84fb 0x4a112c225008d 0x86a156c82f146e 0x16740cf85210296))) (q (q (w 0x280c56580370812 0xc640998093085e 0x124272852f0b72 0x89c45f403783be) (w 0x21c00941339262 0x36ec239407b80f6 0x38427e8018810f 0x28741c582568033)) (q (w 0x52e058800881c3 0x220cfc1dd14e5 0x1c5c3448a950616 0x17042c482a48437) (w 0x1a240a982e70012 0x1a2413e41538e2e 0x17b40148036844f 0x3284113852f09ca)))) (w 0x22014c5b90e46 0x10341244037900a 0x10b419e80930566 0x113c633046a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,11601851317854410268041595779293731041195445133335),(2,2040039),(3,125731421515212475276140561),(4,14631420108),(5,954848892909838389),(6,1121520017039089871),(7,999920074092650643),(8,534855083523314630902953484420),(9,9798992004),(10,16711860310),(11,1866192151478474986872263139205125),(12,67963434172373460583078148600001634325),(13,11601851317854410268041595779109263598808813723652),(14,16710697024),(15,3984960646211910934569),(16,7261984144513478249273217291558953),(18,712789),(19,123709488275657),(20,5172583969359257641181221653520424),(21,8523368657784785150085),(22,1153045214564819101),(23,1135025313866244228),(25,828746454008995975),(26,1121502422436692125),(27,77379812726484450367897773),(28,841840031871594702192673103892),(30,16913473632),(31,250091696365692171649774985221),(34,614083849356421307383543144489),(35,841831266642862133021270769670),(36,1148541614467260563),(37,614083549412813082161459699861),(38,74961333821382844891734056),(39,534855083523314630902953484438),(40,139103321989303),(41,65289410570969868984828037),(42,257522056684620191652699734036),(43,9445746394416463192209),(44,250085952787434856848778534932),(49,69124886068490538565258403122912862249),(51,11601851326022017821312032847459316725868117827604),(57,123709488177345),(58,8043753310768690602117),(60,923348435066822791),(61,84122438541352),(63,9445746396616225120464),(65,532374972757682964120619630737),(66,8560262140434175893637),(67,2150158270771006118245676865724462),(69,110510113595432),(70,84122371432488),(72,96718751479049958212427805),(73,110511187370024),(74,3726625148993387438105),(75,67103315912816914985099409),(76,257522661590296898781246423072),(77,11601851323299759027980819834982659822221411983385),(78,38387195256937462955843609),(81,71334740861516989435453573),(83,139103321989175),(84,7674624745370176069774),(86,584371778990724007074964283556),(89,31133566511757490439618580),(90,3726625148993387438100),(91,10330469431197724491796),(92,8276094666464844360088008698380320),(94,13208337187766832341039),(95,76471679389625042964070560),(96,936832844864520327),(97,936844940499099788),(101,31132533327436932286980103),(103,12544200348019135275027),(104,11363937490076401287193),(105,15384998935372755279892),(106,99135754491495030840303621),(107,633901773822803815281433641120),(108,842259452048605331),(110,1387137824704372755),(111,11363577188362450542621),(112,77380661434342776035885213),(114,136896043286552),(115,8194885793539350061414097764057120),(116,102770058244427991996243973),(118,102266460979240),(119,1139534415212847257),(121,41210449367516711768229467078165430325),(123,7933005263191407755399),(124,7563894739682481840262),(126,1139516820946174112),(127,77378373727311666691154065),(128,11474428817081627369510),(129,210469454010727376716709494813),(132,314470019275912664308439752745),(134,1135023664799686749),(135,1139534415682797773),(136,8707709976289488240677),(137,9335043405928150999180),(138,9408979024653011574988),(141,1040450275608043655),(142,11437553318590417379350),(144,38385793119740276307656724),(145,16711688345),(147,7969961819877565243545),(148,1117010915356762244),(150,100615851245715),(151,1117016417613045964),(152,999917328065290387),(153,76170739305865938347663401),(154,999917878961782916),(156,70124191570776442023223336),(157,31133566480215799031472148),(159,16711688264),(161,16624574865259053319356424),(162,314467903544872230031234244633),(164,9150584977884982599752),(165,119860458823823),(166,231997674965759239698600977497331906474287371810553860),(168,1950092727203307558),(169,9408979006507378294941),(175,138555176984648),(176,126034501659974902867107860),(177,314467903544966805623409025044),(178,16980574422),(179,9445872500154771898583),(180,74959156583099712357474326),(183,31435797993682744155455493),(184,1040449723704746024),(185,71939794175222702046199848),(186,118211393167513),(187,1139516820946346144),(188,15237582629110666403887),(189,2072676),(190,77078356124920376177696930),(191,75263602232834391981367446),(196,67102135271651103980306574),(199,140204444410049),(203,2040033),(204,462801633332154303797860385392543005720580),(205,136899398991896),(206,633902075611568394062731280558),(207,65289115531151080688779397),(208,337592011425073993232575864170766330421261),(209,101167352086678),(210,552184128711380047282132197521),(213,932349587209011350),(214,140204712845495),(215,13134568225872584286281),(217,1148554808673902632),(218,1116978479695929377),(220,9445746396616426447049),(221,419245490406791950403391823703690264518660),(223,9445872482560639213713),(231,15975317252734615683097),(232,1139516820946174105),(234,1481734860644581396),(235,11363577191111498047513),(236,106115288473640),(240,9334845229950213267601),(241,1032474032692810695355735900166),(242,8486475169635620995239),(243,9445854489604284416153),(244,13023815693936053395461),(245,29318849481633906582274068),(246,257522661627091298389806456873),(247,5152306513026551402355797151621161),(248,1031443075682607240),(249,12987079838376689000465),(251,422001312835929902599890839002511841738777),(252,30528070408622418444886021),(253,84633957858827069777190932),(255,257522056684467054420552785925),(257,2109610781212800345787967090106385),(258,8560081958505124519973),(259,3791545960144798584258030474167350529907392516),(260,95118829854760),(261,125905692565544),(262,9445872500154570563741),(263,774709854475821097),(264,1044962121573064870),(266,564564738362135384879714967593),(267,1035932928863944745),(269,9408979006508586254493),(271,108202698242201285109817351),(274,56494340011320368198414025008213188628),(275,8523427204579470811176),(276,828762946817548328),(277,1153051260872089776),(278,100617059360808),(279,15503581224),(280,100616522227752),(281,127005875298344),(283,31434469571377318393446417),(284,38387121307833780555612201),(285,314465182133603519358027694100),(286,140204712902719),(287,1035923583015108649),(288,70125741290954862441332869),(289,9150449853405432553513),(290,84627943648315083336130577),(291,12953460776),(293,2039910),(294,2039908),(297,8782540869556344792471200375939080),(298,633902378470230598529225867421),(299,1153061706769203362),(300,101715899654184),(301,2039904),(302,1139547059999383758),(303,16711680064),(304,9150418326556760252457),(305,1148536115432972441),(306,210469453936931386624741416977),(307,7933005281335430029352),(308,75262753547472618738327606),(309,9445795927964782034984),(310,17614096561584327188257083269163991089),(311,18135842811238431282331656),(312,93694924242954495960981525),(313,69521536649081426923864264),(314,102266259734690),(316,96725429056282854917668884),(319,2039892),(320,8782597821146193141130257970266136),(321,8458666056507144258757132888342548),(322,15348127941031868137489),(323,1207024624592855044),(324,38387195256940211869229097),(325,250093207781356225952919879697),(326,257522056684557133011377881093),(327,139102986444973),(328,1153048512093036720),(329,96725429056282854917644313),(330,19647332230744382502076436),(331,3456788386828982334556920073784169579965382662),(336,626460531585038719437711319185),(337,6715317451105015078933),(339,7084382990301290471465),(340,124825649438156246720233486),(341,9445602263833009995933),(342,8449622213886123122834),(343,8486204891529061244949),(346,702645110458195989),(347,122060287959187),(348,77380587431177754084917405),(349,11363577191111229612061),(353,56497869158019043824793587025449263124),(356,314467903544966811121101479977),(357,16712015912),(360,41210429085107108116559043130914144309),(361,1134990674685763605),(364,136901614051368),(365,250093207781356225953725227025),(367,314467903544966815519147991081),(368,97318390079528),(369,11879686184),(370,1121514518138265747),(372,1148536666665304217),(373,106114751537192),(374,1012731670886960647221872500768),(375,11879456808),(376,7261944470583309496451026114625556),(380,1121520016971981000),(382,1139534415548571849),(383,1139547060267884750),(387,11437553313092724973575),(392,139103322087612),(393,69291202203611429338598374845102596121),(395,1072180899449401222147835551776),(396,15638011944),(397,8194885799887723414043628885344281),(398,6789108968389319204997),(399,77380661294731738014490807),(400,7969898772232433508392),(402,13134568225872583925796),(406,15638241320),(407,15638257704),(408,106115288719400),(411,101717107744808),(412,136901614297128),(415,136902151184424),(417,318052719921580956535181401367876347594797930439540776),(418,8523220017553651859496),(419,968374536339922984),(420,74962108724270821801533604),(424,125907840344228),(425,13134545706772720951337),(426,1139538264174731440),(441,1013428127954239645),(443,77379665039929768600109072),(458,38387195225417763256680495),(464,869299743725289634),(465,106115691282594),(475,9408839379524223475862),(477,1117002668414541833),(487,824253300950188182),(492,569517707998534876020811677844),(494,999920078253678749),(499,1153058407294894233),(500,262473514794756239832910438404),(502,32039670540121858879045636),(512,126034354072506568654004260),(530,15503843529),(561,12986944719391476154397),(569,15053020595190753755202),(582,10330505479785952739345),(584,8560262140434176327816),(586,1153052362061488304),(588,968374535534575763),(589,1135044007710490648),(590,1144045712428351662),(598,886471457437845056170932953120),(603,490934144717955118),(605,11806488200064071442464),(607,127008023109777),(634,33249260523574189116170278),(644,10330415394599735599109),(652,68010194893611054185111712),(661,119311306506264),(689,1040450275608436886),(706,17249050688),(707,122060489269405),(715,32038674262801896899411984),(722,1040455223477985487),(748,12987079838376689000521),(757,11806208974137992618001),(764,69291202203611429338598374844767051801),(792,107),(815,123709488226505),(816,1144045712428294318),(818,200118431744044),(836,140204712845519),(841,1013428127551529110),(842,10330559516384881221654),(843,1121523865061171383),(853,968378385771577497),(854,16711843924),(879,27808430166941764950343700),(883,614073270296196918405652258838),(884,10330320810210863775751),(906,3449113),(908,163),(918,101709120864280),(927,2629913),(931,2576128492272046993798201755557932),(932,1823994134176776196),(933,3318039),(934,1842008532686258180),(939,3547445),(947,3350799),(948,1769972931565568044),(950,2629943),(951,17614238560735380151424580822902341649),(952,3514653),(953,3350807),(958,3514649),(959,3547417),(961,10330469437794794242065),(967,3547421),(969,3252517),(970,3350821),(973,123709488152729),(978,3481897),(983,1783483730447679532),(984,14942340130748496445506),(986,1842030525603495980),(995,886461786031288140784654999584),(996,19647332212727234408218646),(1001,3547447),(1002,10330613552982870097937),(1003,31133566403653505653219348),(1011,3547457),(1014,1013430327178879126),(1018,3252585),(1023,3481929),(1027,1040455222470844551),(1028,1134992872366907445),(1029,51177427936563469212387987540404125700),(1030,8043748802220925706402),(1031,136354073264332),(1033,923334141616988300),(1039,122060287959223),(1043,1153027619828285597),(1049,14647043593583743614985),(1050,999917328266616985),(1057,3514721),(1062,3481957),(1063,886458763716739102561779728391),(1065,65289410679057909577621637),(1067,3449191),(1068,3481959),(1082,1012719580079089380500709834777),(1083,96718751479049957876768785),(1085,9445746396616225120463),(1088,13023838211936069525533),(1092,102762421323924269040902169),(1093,1265562078530797588),(1094,27808430103891370167140360),(1109,8412399899736201928725),(1114,16980574308),(1123,954848886466486293),(1124,1139534415212552337),(1125,8117504253867792375965),(1129,105015642783906),(1134,15089819494550180372486),(1160,4685909893919564873760),(1164,136349240836228),(1166,15384967400829514850324),(1167,119307279974472),(1207,29319919473846178935898120),(1209,1720444882952806462),(1210,1117010917370028164),(1211,3416421),(1213,11363577188362450542617),(1217,3383607),(1218,2547993),(1219,18740379584583234373206036),(1220,25691961310803128658108438),(1226,13023973324872827199510),(1232,3383679),(1233,1148536666665328775),(1245,2629941),(1246,38387453493361538668937248),(1248,17114521793),(1249,140204712845505),(1255,3416405),(1259,1445708812874547232),(1263,14647012062339038109700),(1276,11363577185613537116185),(1277,2072660),(1279,262470492037476332793191841836),(1281,7933005284632488460420),(1283,101167351906367),(1284,1121514518205350023),(1288,1720444883154198590),(1289,140202229817497),(1291,3416373),(1294,1153060606586618013),(1301,29319845709414273399390228),(1304,3514709),(1309,3383655),(1318,9445602263833815302289),(1323,9334921797192467628192),(1324,314470321470415540720478142508),(1331,11437553318590417354790),(1339,3449161),(1341,257520848017045989606123896840),(1342,257520848090832965900962103304),(1345,38387896201690914952200230),(1350,1950094376940470304),(1352,16711352344),(1354,139102919516317),(1355,11806488200064608370720),(1357,1139514621251829917),(1363,11437553318590417379366),(1364,12544222866021097578525),(1374,19647332235247982129446932),(1379,1157562006184059030),(1384,120411020517526),(1386,118208037290131),(1388,1873515038850056200),(1391,1531274456545517588),(1392,10330415389651463372805),(1394,257506036793989633953746812936),(1400,1873533183275270176),(1402,14610298737421724516418),(1404,17249017982),(1407,140202498285725),(1408,267426484283635819374929559620),(1410,15384967400829044949012),(1411,11363577184513824161817),(1413,29319845686869884097691656),(1415,1720444882952634419),(1422,89464237222577360865640473),(1432,1607802660835196936),(1434,9445746394417134690464),(1437,7969822190145161576581),(1441,25994340335139282386731012),(1462,118210453504183),(1465,140754602934335),(1467,1135032463845400645),(1468,12987079838376621940768),(1471,314466089898014508338383159316),(1474,1148536666665377993),(1475,136354408882380),(1476,14094708658021262041135),(1477,2398355975300804935697),(1481,999917878962102407),(1485,1720444882952527919),(1486,140754602934455),(1489,4021795574921199894572),(1493,140204713033950),(1494,10293760624173689438274),(1500,10330559509787811454981),(1501,138553432137854),(1502,13134568226422474448964),(1505,118210252169382),(1508,519972560299795235629690440237428496515116),(1509,1071984270166909129),(1510,99135754491495030974652441),(1513,18135842874288826065534996),(1514,115465402853036562720612384),(1521,14905446628855839596585),(1525,19647332235236435579551764),(1527,38387453479834795660148768),(1528,1139547059999326365),(1530,9150557956290641444996),(1532,1153027620231151761),(1535,136353871831166),(1536,8523368657784785150088),(1537,136354073288905),(1541,122408425186410819356295234),(1542,119688342092277903713206338),(1544,140202162454711),(1547,574473094970082794893887996036),(1548,373896278838049340145084588064),(1551,66498484090639526938181777),(1553,17181958319),(1556,11437445232199360462895),(1558,3456759802610970293228846808983953707041439748),(1560,11806208974138261053457),(1564,67),(1572,9445777926760882086064),(1581,8486475169636828758150),(1600,574473094970082794893888102536),(1602,12544240884268099248148),(1607,27808430103891370167156756),(1608,3579051193653321211926),(1621,140202162692249),(1622,11363577191111095369757),(1629,118761685901462),(1631,227799103071384259407772860436),(1637,15680200877151237996552),(1646,140204712976574),(1651,7563957791726800871560),(1653,17114833071),(1654,11806353092076257116189),(1664,66498483964537087903039633),(1667,1117003217700716560),(1683,4686022490505305563183),(1684,12986944727637813633041),(1689,1153060607592603709),(1692,1139534415682830481),(1698,1040449724912705683),(1701,139101979811997),(1704,123314344747336099095494722),(1714,10773348932546904498180),(1715,1116979029519540358),(1720,210469454010749894714980565017),(1734,999917878961954963),(1735,9445872504003733618864),(1736,11363649242107862130708),(1742,1648378493358686257),(1748,7969822190145161552008),(1757,15089914069593136472110),(1760,2150190453584401461496005454520324),(1761,2576128492272046993798198600974340),(1762,70125630574459423940616337),(1765,11806353092076257017881),(1779,12544240880419607224340),(1783,126034243319974085320417305),(1787,12130544221903226470881691335905116169),(1788,56494056015493839418056447216622551044),(1793,262474118076930293647676858374),(1794,14905541226988472623148),(1796,58488607950456210321547721726174265376),(1814,93091014645392451370721300),(1815,11363649248705133256724),(1821,11363487112520941248532),(1837,14905446628856040955950),(1838,1139538264443093156),(1867,9335065933273747808416),(1874,828762948294164630),(1877,52)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31a11ac4df0011 0x27e0e4809f05c2 0x1aaa063c1db183d 0x12415642138426) (w 0x83e051820e8093 0x3122124c06d1bed 0x1054098427d865a 0x4c602d807b08aa)) (q (w 0x1e4c4198d6501b9 0x3a42d48c0d0332 0x4ac0aa406180c2 0x52c06240dd866e) (w 0x6fa062c1c919ce 0xbbc062414b8e62 0x7420dfc08d0333 0x220e8c71903b2))) (q (q (w 0xbbc67380c509ae 0xc9a152ca9503b3 0x5ac03d42ad866e 0x4c406e41918322) (w 0x23604682a48563 0x76412c81e10745 0xbac54a80fd0296 0x9dc752414b8e32)) (q (w 0x25444f42598e32 0x204c00442a59136 0x25c0d385c9030e 0x2a6c1c583b9015e) (w 0x1c6454a81c9026e 0x2a42e48188812f 0x72409b84d70162 0xbb46a840a98e32)))) (q (q (q (w 0x11ca058c5a90baa 0x168c26385d705da 0x31c06080f8830f 0x1002060c0a109c6) (w 0x30400440c783fa 0x1c6454a80a9012e 0x3042cd80088183 0x6aa060ca950152)) (q (w 0x352c05f800902da 0x1c640e58387152a 0xce419b88bc817f 0x5b617a829481f3) (w 0x215c0a384470179 0x226444a89ff0efe 0x26f45f787030986 0x5b411d836d14b2))) (q (q (w 0x13445e40bd8386 0x4940ae41898d8e 0xb9403d81a7838e 0x21d44c28c288357) (w 0xace01183e8852b 0xe545f784c50b2d 0xaf61cb85a9137a 0xb563f3875704f1)) (q (w 0xb5e02d81c903b1 0xe5c1e6876d04e1 0x5ec1ff828c85bb 0x255c72d8749051b) (w 0x542170c2f3122e 0x1c0c5f78899053a 0x5461cb85a90cfa 0x5446a8828d0e99))))) (q (q (q (q (w 0x35c4083810b05c2 0x255c07581c31312 0xe5c17986c7122e 0x1f4c01d8296851b) (w 0x12ac423899514fa 0x130c4de80b914b2 0x36ec72d89ff1816 0x4841b6839702da)) (q (w 0x88c0808d26852f 0x4061798a591852 0x1f8450b89cf040d 0x76445182c507a2) (w 0x32400084f300f6 0x22f417981c7022e 0x10c66587ce8003 0x2021c3070076))) (q (q (w 0xe5c2868043152a 0xa0c3e5400187ee 0xbcc1fb8001062a 0x1dcc435817b072e) (w 0x5446a887b10f2a 0x1b1c48b8957052e 0x614685710aea 0xa0426188470171)) (q (w 0xda41b68dbb13fe 0x642e98b9a822f 0x1f4c3e487ff1132 0xc1c11080430f9e) (w 0x45c0a88d5111ba 0x427e82dd0602 0x1b1c48b89570a1a 0xa341cb85710aea)))) (q (q (q (w 0x71404688a28003 0x296415e40438362 0x158c2608c18811b 0x302c04689511802) (w 0x245c4ab8e5b13fe 0xdb4049839705e6 0x6542b5851c840f 0x305c6408c030062)) (q (w 0x10b41138c010642 0xc22018c0930632 0x1f4c3ab8aa7040a 0x1c0c5f78899057e) (w 0x29640808e5b1816 0xd9c1b6803112a2 0x245c4ab812102da 0x24c18c839705e6))) (q (q (w 0x81c0808950832b 0xd9c1b683690062 0x247c492819505ba 0xa3445e80430002) (w 0x1b1c48b84fb0a1a 0x62b785710aea 0x1a2454a80e1101d 0x23fc00089630e2e)) (q (w 0x228a000c7190d8e 0xc6246814705ae 0xfcc0fa832d1cb9 0x37bc48e830d1296) (w 0x2e2070ca1701d6 0x9e44ff87b50986 0x1dfc50b87e5108e 0x2a5401887770efa)))))) (q (q (q (q (q (w 0x3ac48b89570726 0xf3407087e08173 0x211c16781ce8203 0x1eec4b785df00da) (w 0x27fc3b48c0b0986 0x5b4080836d1cb6 0x3ac48b89570172 0x1ffc03084548173)) (q (w 0x1dec20a8a17139e 0x4dc018851f0eee 0x255c2ba859f0ba6 0x342030c0eb122e) (w 0x285c4d08299161e 0x1ddc3ba82e3014a 0x3ac09b8031079e 0xcbc1198211101e))) (q (q (w 0x844407866d0e32 0x2f44a8832f0466 0xa6c54d80eb00c2 0x258c05c83990202) (w 0x255c48b800102a6 0x1c642b885750d8e 0x174409e8555152a 0x186363892509f6)) (q (w 0x2f6095838f0559 0x8ec2d4825913fd 0x3460b6891712ae 0x26f452c817112a1) (w 0x396c4ff8c0b0986 0x245c4ab80d106da 0xd1a068c16d0256 0x167c1588d670462)))) (q (q (q (w 0x1f9453b88430bbe 0x132c16283d10fc6 0x2f406081c71146 0x258c05e80d1032b) (w 0x15d4363800102a6 0x62068c7190ae2 0x30453b88a30996 0x255c6dd83cd0fc6)) (q (w 0x19e44de4019922e 0x620e7c5a90986 0x73c6a880d1032a 0x258c05e817112a2) (w 0x245c4ab800102a6 0x37200cc7190d8e 0xd1c1188d670322 0x71c15683b91536))) (q (q (w 0x22f205ec7190256 0x403080f90032 0x22f200cc6c7124a 0xaca021c1c30086) (w 0x285c48e830d1c5e 0x341c06288a280c3 0xf4c61882bf018b 0x27fc6dd80610fc2)) (q (w 0x255c2ba85711aa2 0x300c075843d122e 0x22645ea84ac81a3 0xf3a0c8c84710ba) (w 0x8cc68388a3013e 0x6442ef8951098a 0x27e38c85a9108e 0x65611880c90025))))) (q (q (q (q (w 0xec5e1874b0232 0xb540a386951c0a 0x19b4051809f0efe 0x300c06884a1101e) (w 0xe4c1cc8137152a 0xc3c4ab850d071e 0x624075815312c6 0x15bc36380430032)) (q (w 0x2bc2102c7190002 0x35444ff8dbb00c2 0x1860b685750ae2 0x1ac426286771379) (w 0x1f9c1e882bf059e 0x300c407809f0cda 0xc640218137152a 0x54c4b185a90942))) (q (q (w 0xdb43b487bb0e32 0x255c03085a90476 0x10f40a98963122e 0x624075820502da) (w 0x436380430032 0x1c54374409f8e32 0x2fac17b87e30232 0x312103cabd079a)) (q (w 0x31660182bf058a 0x2034501866d0145 0x32428183f308ca 0xec074811907da) (w 0x273c38a814700b6 0x7ac3f087e3142e 0x2a5460180c51b96 0xc6402189570a1a)))) (q (q (q (w 0x35443b9871901d6 0x245c4ab85750ade 0x312064c189061e 0x19f45f78119952a) (w 0x27c064c0c90b52 0x258c0218019040a 0x1c64363800102a6 0x5f434389508003)) (q (w 0x19b450e86231536 0x1a2454a894b101e 0x1c6431086cf0e2e 0x26844b98de68033) (w 0x18b441f883d139e 0x302c261808d0bbe 0x36ec72d89ff10ca 0x255c090816d06da))) (q (q (w 0x27e1cb82f3122e 0x27c16e8301022d 0x5ea04fc91712ae 0x367454641178c46) (w 0x5f62ef89bd108e 0x130426581bf1145 0x1aec1388de6837f 0x1f844c18179139e)) (q (w 0x228c16283d10fbe 0x167c007807b03b2 0x45c31681bf02fa 0x218c4398a95038e) (w 0x22f404f81510f62 0x255c2ba85710a1a 0x258c1cb8043122e 0x23fc2b780010032))))))) (q (q (q (q (q (q (w 0x218c0fc862c813f 0x45c6a887b10e9a 0x2e4083810b02a2 0x258c1cb809f1312) (w 0x15c447f82f30032 0x10c48b89570aea 0x2f445e40198002 0x15d42b880b9013f)) (q (w 0x54c4b1856f0086 0x27a05cc7190032 0x2c1204fc0190ade 0x19bc3bb80a50222) (w 0xf3c018880f05c6 0x8cc1088137152a 0x10c04f871901d6 0x25441fb8a9b0032))) (q (q (w 0x2e414d817b0c46 0x6638c80010c42 0x18ba04fc2dd0241 0x36ec4ff8865011a) (w 0x245c4ab85750ae2 0x27c1b4836d05e6 0x4641e8408d8a1a 0x18bc61489830fbe)) (q (w 0x2340a887b110c6 0x86c1798963072e 0x255c2ba857111fe 0x24940008043122e) (w 0x165a046c7190032 0x8ec5f784c506da 0x1842d48679137a 0x66445140a582da)))) (q (q (q (w 0x2f0a05ccc031a0e 0x1dfc34a8b43032a 0x25bc423805d00ca 0x28c05c84c50bbe) (w 0x12842d4880f0cda 0xe4c54a8c0301a2 0x10c48b850d071e 0x54c4b1830f0ade)) (q (w 0x2494046818901d6 0x2192068c7190032 0x16a4317823b1b76 0x255c0688061014a) (w 0x258c0008043122e 0x2340c480eb02a6 0x638c8019124a 0x258c00083990191))) (q (q (w 0x64492808d02a6 0x81a000c7190086 0x6631881cf175a 0x273c3be80e915c1) (w 0x1f2c3e8874d142e 0x42c0a88c291aa2 0x1864c480a5020e 0x64fd86c70001)) (q (w 0x4467857713f5 0x71c1ec40018d8e 0x14ac046c0fb024a 0x4a052c50d117a) (w 0x32ec568807515aa 0x14ac07d81250236 0x2582064c50d117a 0x14e40d540d18002))))) (q (q (q (q (w 0x3042074c49b117e 0x2c02088c9650672 0x2bd433284c30832 0x17c40fc89df10d2) (w 0x256c48d894d16ee 0x180208bc2f3124e 0xb8c335820b015a 0x45c5b98988815b)) (q (w 0xd9c056894d0c46 0x254c0e189270596 0x45e13b8931000a 0x1a4124874901cd) (w 0x1df43f08c29028e 0x1f1450b81071306 0x45c4bd8bd30f7a 0x32c5dd825704ee))) (q (q (w 0x70c088890105e6 0x254c4ad891b01d6 0x15c44b28927000a 0x2be436589310aea) (w 0x79c45f40e78e32 0xb2c57c80e70936 0x44619c8a0681cf 0x6bc42883171091)) (q (w 0x68c056894d0c46 0xd9c1b68ba313fe 0x44400c81cf02da 0x14344808339026e) (w 0x254c4ad891b0596 0x3ac49381c3000a 0xa544ff40199262 0x73c0b6836d1aa2)))) (q (q (q (w 0x641798397013e 0x24c42b8857501d6 0x246c28681c30d96 0x249c002895312b6) (w 0x3a4086401981ce 0xda00cc0190d96 0x2e1412b8aff05c6 0x14d41658af912ca)) (q (w 0x15bc00c86cb021a 0x19840b940378e32 0xecc46984db0ce2 0x2b4419380090772) (w 0xce409b85231976 0x1c6429a82cb000a 0xbcc1cb8060815b 0xdc37c80ad1202))) (q (q (w 0x70c365893101d6 0x144a9895b1236 0x43201bc019087a 0x22fc3658093034e) (w 0x6429a80370936 0x292000c00101a2 0x1c745ce40198192 0x18618f86e0806f)) (q (w 0x2582052c8cb041d 0x2540bd40c98da2 0x1c6410d40d1924a 0x64c0b5801281cf) (w 0x19b405080790146 0x13a454a81c9101e 0x8dc54d88a30147 0x2f2c21281fd0d0e)))))) (q (q (q (q (q (w 0x34431d80eb02f6 0xe643b740e98e32 0x2e2c11c836d12de 0x70c166826500d6) (w 0x22088c1fd01d6 0x12fc05181c90542 0x45e38c8a951806 0x18ac26287f515e9)) (q (w 0x228c035811112de 0x70c48b8957022e 0x39c4b1843d01d6 0x1ae4a880e901a2) (w 0x1c5408b87831145 0x258c03580b10fc6 0x15c448b895701ce 0x15dc46780eb0aea))) (q (q (w 0x324497895101a2 0x1ae2b7800112c2 0x228c1b380a90145 0x274088806711fe) (w 0x39c4b180eb03fa 0xd42074c957122e 0x5ea052c407014a 0x15c42ba856f01d2)) (q (w 0x1ac0688577119e 0x44b080c9125e 0x6ec05582a881d3 0x2f8c4ff8e0500be) (w 0x14240a3878314b2 0x1c543b381d71c76 0x1f843f18d51142e 0x2c42d48c0b0fbe)))) (q (q (q (w 0x344073896301d2 0x258448b89570002 0x3ac2ba85710386 0x3244978577119e) (w 0x27ec4b0405f80d6 0x228c060824280d7 0x18a4022820302b2 0x71c06d83c30a1a)) (q (w 0x2584492817b024a 0x3dc0298012808b 0x351429b81c7024a 0x406d84fd008a) (w 0x15dc467805f117a 0x2d40bd404580d6 0x1ac4b08001124a 0x4942b14045808a))) (q (q (w 0x22f402280ab8a6e 0x2e1a022c95100be 0x4c007816b1a02 0x3041218033063a) (w 0x80c45181db024a 0x41e1856f0c4e 0x233c02f88bd12c2 0x13f406d80450aee)) (q (w 0x4b4009403380d6 0x49407b805301e6 0xcc492891f038e 0x22f41e1850d01b6) (w 0x1ac2bb88cf00be 0x2c605a88b48067 0x2584000803300d6 0x13d41c7821281d3))))) (q (q (q (q (w 0x26ec17640f397de 0x19e452c8d511c5e 0x4a088c5750ae2 0x3cc2cf800f0292) (w 0x71416682390222 0x4ec47f80c11146 0x14c33680a51296 0x4940ba8c030012)) (q (w 0x39c4b18a95038e 0xcc0748925123e 0x255c000856f0a1a 0x17c45e8961122e) (w 0x1140358577119e 0x14e419d804e801f 0x116125800e8067 0x71c019c12b0065))) (q (q (w 0x1d5c0c889fe809f 0x2b9427a81bb0432 0x296431281fd03fe 0x584449870280bf) (w 0x2f8c25b83c51816 0xda452c805f0582 0x7f40e1806706da 0x9fc007405f8c4a)) (q (w 0xde2e5803680cf 0x7f43eb86c300a9 0x58456c40558c4a 0x127c235866300b6) (w 0x24050805507e6 0x13a40308b850b82 0x2be44b288a50c9e 0x8dc493815f1202)))) (q (q (q (w 0x4cc09d81c300be 0x246c4ad82d3117e 0x17cc0fe86250d8e 0x15c427d856f049a) (w 0x13c48040558aea 0x284c4b2404f8592 0x1b1c364894d009e 0x432027c0550a72)) (q (w 0x19c27d804f0d8e 0x6000800f008a 0x3e39a81b905f1 0x2f0a022c73f0bd5) (w 0x8fc0098d8d034a 0x28404280790186 0x13a405481c90012 0x1143c1404f8e32))) (q (q (w 0x4dc568804e808b 0x96a027c64f000a 0x137c03f40558002 0x3439a800f0012) (w 0x134c139880e801b 0x9c301837309be 0x44a0892f0a52 0x161c03a400f80aa)) (q (w 0x25442d285bb026a 0x25044978529001e 0x3e38c80550002 0x2202fc72f0419) (w 0x16ec0e6802d1d2e 0x14bc068402d8e5e 0x1a02fc8bd00be 0x18844a589250626)))))))) (q (q (q (q (q (q (q (w 0x3b41aa827d04d6 0x137c02b837d1146 0x21ec4078a1d0cda 0x1e38c872f02ce) (w 0x22f412288c91145 0x9d41ee802c80af 0x2544097866f045e 0xd9c31183110dee)) (q (w 0x15c3bb80e10bf2 0x2494367894b07ee 0x1cbc02f80070a5e 0x15bc003c719117a) (w 0x15400780011282 0x8d2007c05512c2 0x4942f385190fda 0x77c29985bb0f36))) (q (q (w 0x17a426f812e805b 0x3a02fc72f01ae 0x15bc0008941005a 0x3e4008400f80aa) (w 0x3e40958b3b027a 0x22d44b0402d827a 0x1d6492809500cf 0x2504294852f125e)) (q (w 0x1e602a88bd0002 0x43c0b3887b0011 0x1fe4b080098e5e 0x44a085bb00f2) (w 0x1fa03cc56f00aa 0x15400089410b76 0x34e4451407f8ade 0x25840708777048a)))) (q (q (q (w 0x14a4297892f124a 0x22f41b7807900fe 0x250400785bb119e 0x3e2b780550002) (w 0x1b9a03cc2bf0205 0x2203fc1050256 0x21629980098b76 0x1544a0800f0ade)) (q (w 0x602a89610002 0x25413482df1175 0xd4086400f800a 0x4fc364813280ab) (w 0x1c6402a40a5921e 0x243c052833f007a 0x15600086cb0d8e 0x7e00f8d330511))) (q (q (w 0x2961a980711661 0x30e0e583ad07c5 0x1c6414783870555 0x233c2b7858501a3) (w 0x2504368892f0aee 0x25840008055121a 0x14447f405580aa 0xfe406a4051814e)) (q (w 0x1460288960814f 0x356000890d00aa 0x15406a85310019 0x344467400d8ade) (w 0x25842c289fb0aee 0x2504000890d0ade 0x34077896080ab 0x15602a8001121a))))) (q (q (q (q (w 0x154068c12304bd 0x502000c001001a 0x211c0f4877f0036 0x6c27886de801b) (w 0x38c0db803f0136 0x38c0db800c807f 0x30b401189f8801b 0x13cc1b88a171306)) (q (w 0x13041968d8e80ab 0x6dc01f85e11296 0x44ab8917001a 0xe7402a400d8a1a) (w 0x1b7c3bb87750736 0x32440a0898717a6 0xfe17980e3036e 0x91c368800d125d))) (q (q (w 0x361e18585119e 0x258400689c312c5 0x23fc1988b6c801b 0x3645e8941001a) (w 0x155418c82910339 0x19bc082822b0a3e 0xe3c1d181c1130e 0xf8c40780eb1146)) (q (w 0x30c5c3892f0296 0x270c36881cb152a 0xe1c1238941117a 0x346a583c30b0a) (w 0x8a400940558e32 0xa6424c820912ea 0x19bc0c5818d030a 0x295c1ef83a1051e)))) (q (q (q (w 0x161402a88ff0662 0x3412383c3070e 0x132c585400d8e32 0x15649288a30776) (w 0x2582045c08b0271 0x273c6fc400d801a 0x60a04dc83f03d2 0x1f143b881810342)) (q (w 0x32449781690576 0x24341b781c30002 0x30e45e88cf01c6 0x33b42ee84630e8d) (w 0x285c3f288470526 0x70c3bb877d0efe 0x33465f40d586de 0xec0348b4305ee))) (q (q (w 0x70c06a80b7028e 0x8f205bc0e306de 0x177408089630b3e 0x255c000850d016e) (w 0xdbc44081c3122e 0x30c064892f12c2 0x22f4006890d119e 0x21a05bc9251282)) (q (w 0x17842ec829d098e 0x2a9c50883cd152e 0x260c4d087e5108e 0x70c3ba877d0efe) (w 0x2a540184087872e 0x245c4ab8001010e 0xc64b080eb0386 0x19b450e84e304a9)))))) (q (q (q (q (q (w 0x1c5c3448a95101e 0x1544b0803112c6 0x4064892f01d6 0x24944a0890d0386) (w 0xfcc08940318e32 0x203c02d80a1111a 0x72405481d917e2 0x1544b0813715a2)) (q (w 0x324497855501d6 0x250448681c30002 0x3405b803111fe 0xb544054031917a) (w 0xa7c01d80170eae 0xf4c34a81471042 0x1ddc25282c319da 0x34c2ee85e10fc2))) (q (q (w 0x4064892f1102 0xdbc0e1891712ae 0xfb200bc0e3121a 0x141c2f0802308fe) (w 0x273c42389f90a02 0x3ac3bb877f142e 0x13244eb8dca8047 0x277c3d78af5018a)) (q (w 0x2e4011814700ca 0xdb454a810b0b52 0x24444c4816d16fe 0x255c00083970242) (w 0x258407581c3122e 0x302c136831a8077 0x17845bc81f308fe 0x9e40eb85070bba)))) (q (q (q (w 0x285c4e787e5108e 0x70c3bb877d0efe 0x302c18d405581d6 0x132405d87e705aa) (w 0x33c2ee85e11042 0x1740328b430136 0x2e402a8695028e 0x255c000850d152a)) (q (w 0x3ac21e81c3122e 0x39c4b1803b12c2 0x2434064892f12c2 0x22f40188017119e) (w 0x1a52006c00d1282 0x3ac06980030eee 0x2b7c6c84003836e 0x982018ca17139e))) (q (q (w 0x1c645268bf90752 0x228c01882848077 0xd9c367803b1296 0x14344e189630006) (w 0x4075891712ae 0x25044b08585121a 0x324497800d117a 0xec1e180168077)) (q (w 0x258200bc8bd1282 0x4dc05f403b8d9e 0x72c07e82610752 0x233c00689610e32) (w 0x28a02ec90d002e 0x25c054806597e2 0x48402288ff1146 0xd22022c0e712c6))))) (q (q (q (q (w 0x14043618b0703ea 0x3ac0008a17139e 0x19405488fe810f 0x1f543d788a313be) (w 0x1ddc25d8bb90d2a 0x258c48b89570fc2 0xda41b6836701ce 0x70c4b08075008a)) (q (w 0x199c043404581d6 0x114018894b0c8e 0x403a896101d6 0x24bc00b88cf00ba) (w 0x344a088bd0192 0xfe40ea80a6801b 0xc62dd881e802f 0x2032022c71904e9))) (q (q (w 0x1c6415c405d8e32 0x1d638c80fe80cb 0x209a041c7190105 0x1c6412b40878e32) (w 0xd638c8034812f 0x280a04dc71901f9 0x1c6401440a18e32 0x2434028800c8053)) (q (w 0xa1c3118bbc80a3 0x20cc1a2876312a2 0xbbc47f82f703ea 0xaec656830d0306) (w 0x16c1dd806900da 0x22343ab878f109a 0x22241fb8821103a 0x22f40718925122e)))) (q (q (q (w 0xec4a5806b06de 0x14400088cf036a 0xfdc445805680d3 0x4368892f01d6) (w 0x2584028800d117a 0x2494034803b1296 0x7ec06987768077 0x16340044057925e)) (q (w 0x15c4b0800d0a52 0x233c0da80e306de 0x22f401d80510002 0x1b44003892e8013) (w 0x24028800d0b2a 0xbfc17e400792c2 0x258400680070cbe 0x2644085e0800f))) (q (q (w 0x2432006c5371425 0xee4b0800703a2 0x213c305841907d9 0x2aa41fc83f50d7e) (w 0x21543e28a310a0e 0xbcc06980df0f96 0xb7c033405181e2 0x1a6655800680af)) (q (w 0x2c2033c13b00cd 0x249446789fb01e2 0x1b601d896100d7 0x25a051c33316d9) (w 0x1c5c33386010416 0x34c3f0809112c6 0xcb428383f306de 0x1f145188c851296))))))) (q (q (q (q (q (q (w 0x3c400089250576 0x233c03680c9125e 0x8743138050814f 0x3244978961014e) (w 0xdbc49289570002 0x2cd2028c06d119e 0x1cbc04282ff03a6 0x29e4b080070a66)) (q (w 0x1464a880511282 0x20fc2638e091779 0x273c5158099109a 0xfdc3118201103a) (w 0x61a04cc0b3190a 0x242ee85d90fc2 0x6f41b7888101a6 0x2644a5400981e2))) (q (q (w 0x254449289170d9e 0x2584054c963125e 0x6b449780f1037a 0x2504000805111fe) (w 0x258446780c900da 0x258c04f89fa80a3 0x1e424a40b18a1a 0x33744978115071e)) (q (w 0x2c438b86d10d06 0x25040de805106de 0x1b64b0806d119e 0xcbc036817111fd) (w 0x25840358051000e 0xbfc0424051814e 0x1c133805080d7 0x2434003813d0e5a)))) (q (q (q (w 0x7c0ba825c80db 0x14400386d51296 0x58c45a401f91fe 0x1cc400f892f01e2) (w 0x25444b1890d119e 0x28c4b0806d11fe 0x19a00fc90d000e 0x23fc034892f01e2)) (q (w 0x2434036801f04c6 0x7e4a88007119e 0x1434064809f125d 0x258c46781bd06de) (w 0x19c417186b080cf 0xd1c11681a3093a 0x5d40928319066e 0xd4404481ee80d3))) (q (q (w 0x12da036c64703e2 0x60467683d306b6 0x1dc43f087c7064a 0x1f1450b8a3b109a) (w 0x189471687bd0f86 0x3c4036894b03fa 0x11f403480c9125e 0x23fc5688c03101e)) (q (w 0x4092817500ce 0x254400380510a6e 0x3446781bd06de 0x25040038051003e) (w 0x7e00380510156 0x1aa033c05100e6 0x233c003807f0d26 0x14400f8027125e))))) (q (q (q (q (w 0x258c033890d12c2 0x4ec41a88fe80cf 0x16e401480491296 0x3c4003895100ce) (w 0x14400f8027125e 0xac48c4027919e 0x13940138d45100e 0x1c0288537003e)) (q (w 0x36c01c8d66803f 0x3d403d402792ae 0x67a014c15d02b2 0xa408f812900f6) (w 0xa6003801f03ba 0x24bc199805711fd 0x2582015c0070a5a 0xac48681dd0136))) (q (q (w 0x7c486892512a2 0x62015c0070076 0x15c4974019827a 0x23fc01d89510032) (w 0x1c00f802b024e 0x24345ff8925121a 0x73c13882248057 0x4c201cc397154e)) (q (w 0x252c2e480dd0c46 0x2a43678bf101b6 0x29dc01c88ff017a 0x20fc42087d3139e) (w 0x2a540df85e1108e 0x255c000850d0086 0xac4b1892512a2 0x7c0e3852d125e)))) (q (q (q (w 0x2f22024c961000e 0x6a42cf8b8708fa 0x5ac0f08045015e 0xafc16381f501b2) (w 0x204128824f1232 0x554451805b00ee 0x22640138d291422 0x19ec4e787a51086)) (q (w 0x1f3c3e887d30cf2 0x90c53381090f96 0xc3c10e82f3072e 0xf0c092801f038e) (w 0x448b895712c6 0x78a013c627000e 0x20fc20f841904a6 0x7146948a7b108e))) (q (q (w 0x189c03784cb059a 0x9c06088fe808b 0x114451801f000e 0x9e4b0800112ae) (w 0x1c296892f0092 0x1264a8802b124a 0x6600f8019000d 0x20fc3e989cf0071)) (q (w 0x2a540df85e1108e 0xb447f89610086 0x143400c892f038e 0x7c00389570002) (w 0x4941ec4019924a 0x7c0468006805b 0xe4013892e8073 0x25444b180490032)))))) (q (q (q (q (q (w 0x203a00cc02b124a 0x1c5c54a8ceb00ca 0x172c1db89610d12 0x6400f81c7024a) (w 0xa200cc941000e 0x2434003813d0e5a 0x53c0968918804f 0x1b44a5402980fa)) (q (w 0x24bc050816317ea 0x14c06d80fb01ea 0x49c47f8963024a 0x24340ee8951004e) (w 0x1c00c8537003e 0x3dc56a8918804f 0x7740928053004e 0x6429b801f121a))) (q (q (w 0x9e48689c1000e 0x3d4050849117e9 0x71c09282d100a6 0x1340038537003e) (w 0x7c00383190126 0x214c050402b8786 0x13a40ed8da908d2 0x252c4518647011e)) (q (w 0x21643ef802110ee 0x260c50b89770f4a 0x90c53387cb0f9e 0x7c18782f3043a) (w 0xe61e180070a6e 0x44014804b02ad 0x14dc00f81c700a6 0xe447f80070256)))) (q (q (q (w 0x64013802b12c6 0x1a008c9511282 0x360088019001a 0x77c4b0859500bd) (w 0x7c00680070a66 0x2e240208e02801b 0x26841e8811d14ce 0x211c41e87e70fa6)) (q (w 0xdb41b481bf0bc2 0x258402180b1152a 0x255c0008963072e 0xec1798603003e) (w 0x340b888ff124a 0x2eac4b04011800e 0x250400886830b96 0xa2c4514011801a))) (q (q (w 0x203c4a584bf03fa 0x46a58a950d9e 0x1b44497800d003e 0x444a0892512c2) (w 0x18a406380628033 0x249400880010a1a 0x1b44497817b1282 0x29c4b08019121a)) (q (w 0x44055800c8023 0x6c01f4007800e 0xe1b78002801b 0x176c279841f1b85) (w 0x1ffc4238501179a 0x1ddc3bd877f139e 0x1c4446814707ea 0x1afc10f4011802e))))) (q (q (q (q (w 0x273c51d8501008e 0x10fc3bb87750986 0x1c444681470022 0x1f4c10e81f68023) (w 0x42c02340178eae 0x208442e82f08033 0xca00dc017043a 0xdbc048401f83b6)) (q (w 0x229400f88d0804f 0x6c495401f9202 0x234200dcc391292 0x24c40b78035001a) (w 0xcfc31185f10d96 0x22fc4b2894d12b6 0xbcc2868927121e 0x1b2412586c71872))) (q (q (w 0x2402006c0070002 0x97c19f86c716da 0x7d43ff83428053 0xfdc64280b3103a) (w 0x34014402b81d6 0x36003825b000e 0x253449886230055 0x91c36486c7117e)) (q (w 0x97c38e82cb067e 0x34365801d0496 0x24b2006c0070002 0x140728947012a) (w 0x208433c80188053 0x3ac00b801b0286 0x25244a7892b00e2 0x87461c82f31172)))) (q (q (q (w 0x25404e8932802f 0x230416f88b28033 0xdda00bc0170032 0x22ac00881b70382) (w 0x253c47d892b066a 0x2c72008c8b9122a 0x9ec3bd8dc10f4a 0x2b940a3805907f6)) (q (w 0x1c40fe80a504de 0x6404388c68033 0x244c09981770362 0x25447b8335012a) (w 0x4fc39b86310022 0xa9403a82b48033 0x22b416d800f0166 0x7f400c88c11166))) (q (q (w 0x189c00b40118022 0x1b2c09f86c90052 0xa43138010802f 0x1b2c00b86310d92) (w 0x1cdc09f800d0002 0x5144a24011800e 0x4fc0148197127a 0x24f404a8928802f)) (q (w 0x14c401888f68033 0x25401888fa8037 0x5c00c85310036 0x66c32286cb027e) (w 0x6c04a88fa8053 0x6429880170d2e 0x5e365813f0d92 0x1b24370800f1171))))))))) (q (q (q (q (q (w 0x230445b88b30a62 0x4401486cb002e 0x34003813f0e6e 0x1b243658214801f) (w 0x34003800f0023 0x340088007031e 0x246c04c400d800e 0x92c49880eb129a)) (q (w 0x1b1c49389650386 0x2a4412d86c90d96 0x463638006801f 0x34000800f000d) (w 0x1f4c3ab814c801f 0x7e46478821020e 0x25344ad8b77190a 0x70c17980cb01d6))) (q (q (w 0x249c61c89011262 0x1b240088953006e 0x3400786cb000a 0x1c12d8001000e) (w 0x1a006c0071522 0x3e006843d003a 0x902008c43d0039 0x51c009805d00b6)) (q (w 0x8c5c982b70a3e 0x42c2cf85a915a2 0xe5c4c38b7f020a 0x24c44b2895b05a6) (w 0x1b1c0e185350c9e 0x660568900802f 0xf436386cb002e 0x1543ea401b8d8e)))) (q (q (q (w 0xc468804f114a 0x246c498896505a6 0x18c400d8535087a 0x1b1c00b89010a1a) (w 0x4007803d0d96 0x2a44003800d0d8e 0xb8c0454003800e 0xadc0f282a70026)) (q (w 0x172c4d18c2300c2 0x10f409f8005012e 0x14d4327871d0dc2 0xe003800d0006) (w 0x69c62d800b02b5 0xb6403d86cb024a 0x2e00282e50a72 0x10540f686b91505))) (q (q (w 0xbcc29085230b3e 0x254c4938627043a 0x1b1c4b28901072e 0x3440058539000a) (w 0x11400f400d824a 0x18c461c89270012 0x1ab4187800512a6 0x1b2c00686c712ca)) (q (w 0x2612d80d10016 0x76c016400b9956 0x228406d82af001b 0x24b44a382db016a) (w 0x1b2400580051246 0x3e29c80090366 0x1c3420a838f03d9 0x17c431285cb05d2))))) (q (q (q (q (w 0x1b2438e86c7129a 0x3c29c80090366 0xa8c006889c801f 0x23ec05a82db01b6) (w 0x6cc364800511ea 0x3c35685390012 0x4ac0bf40098016 0x2412d400b8a72)) (q (w 0x2e00880098016 0x234440481bd013d 0x14344988965034e 0x14e404982d90d96) (w 0x3600580090d8e 0x2400686c70031 0x2b1c10b8328801b 0x4ac19d83e71412))) (q (q (w 0x1034017400f800a 0x13a46e2846b0106 0x253445288d1011e 0x1f7c0108877004e) (w 0x285c4bb87a510b2 0x2a9c3e587cf1306 0x144a98965043a 0x2432786c70a72)) (q (w 0x3c480800d0016 0xf400486c7001a 0xc29c8a130d8e 0x2582000c001000e) (w 0x52001c00102ca 0xa000c0030002 0x9400186ad0d96 0xeab0002)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h62 h64 h79 h120 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569962 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3658,(R u1 Z5 1),(R u1 Z5 1)⟩,Z901,Z1734,(R Z2590 u113 113)⟩,⟨⟨Z178,Z3861,Z178,Z178⟩,(R u21 Z1081 21),(R u37 Z1907 37),(R Z2830 u56 56)⟩,⟨⟨Z506,(R Z4063 u62 62),Z506,Z506⟩,Z1305,(R (R Z2140 u44 44) u58 58),(R (R Z3234 u59 59) u64 64)⟩,⟨Z694,Z1539,Z2358,Z3441⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R u1 Z44 1),(R u1 Z44 1)⟩,Z953,Z1782,Z2647⟩,⟨⟨Z288,Z3911,Z288,Z288⟩,(R u21 Z1133 21),Z1958,(R u120 Z2894 120)⟩,⟨⟨(R u79 Z543 79),Z4105,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1375,(R (R Z2219 u105 105) u123 123),Z3297⟩,⟨(R u79 Z761 79),Z1580,Z2383,Z3509⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3760,(R u1 Z102 1),(R u1 Z102 1)⟩,Z988,Z1821,Z2682⟩,⟨⟨Z401,Z3939,Z401,Z401⟩,Z1187,Z2011,(R u57 Z2927 57)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4138 u60 60),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1436,Z2264,Z3319⟩,⟨Z795,Z1601,Z2420,Z3566⟩⟩,⟨⟨⟨Z150,Z3795,Z150,Z150⟩,Z1038,Z1865,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z469,(R Z4013 u62 62),Z469,Z469⟩,Z1220,Z2052,(R Z3103 u123 123)⟩,⟨⟨Z618,(R (R Z4165 u60 60) u62 62),Z618,Z618⟩,(R u85 Z1475 85),(R u37 Z2291 37),Z3372⟩,⟨Z817,Z1655,(R (R Z2461 u44 44) u64 64),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R u65 Z23 65),(R u65 Z23 65)⟩,Z921,Z1751,(R Z2616 u59 59)⟩,⟨⟨Z182,Z3871,Z182,Z182⟩,(R u85 Z1103 85),(R u37 Z1911 37),(R u120 Z2840 120)⟩,⟨⟨Z516,Z4071,Z516,Z516⟩,(R (R Z1312 u28 28) u58 58),Z2161,(R (R Z3258 u123 123) u125 125)⟩,⟨Z706,Z1543,Z2365,Z3451⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3721,(R u65 Z64 65),(R u65 Z64 65)⟩,Z959,Z1796,Z2663⟩,⟨⟨Z300,Z3922,Z300,Z300⟩,Z1154,(R u37 Z1969 37),(R u120 Z2900 120)⟩,⟨⟨Z547,Z4115,Z547,Z547⟩,(R (R Z1391 u89 89) u123 123),Z2250,(R u120 Z3301 120)⟩,⟨(R u79 Z772 79),(R u79 Z1585 79),Z2390,Z3515⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3775,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1008,Z1830,(R u120 Z2686 120)⟩,⟨⟨Z406,Z3952,Z406,Z406⟩,Z1194,Z2026,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z593,Z4142,Z593,Z593⟩,Z1440,Z2268,Z3325⟩,⟨(R u79 Z805 79),(R Z1627 u28 28),(R u79 Z2426 79),Z3572⟩⟩,⟨⟨⟨Z156,Z3813,Z156,Z156⟩,(R u21 Z1044 21),Z1869,(R u120 Z2791 120)⟩,⟨⟨Z474,(R Z4031 u60 60),Z474,Z474⟩,(R u120 Z1224 120),(R u120 Z2056 120),(R Z3129 u62 62)⟩,⟨(R (R Z644 u5 5) u15 15),Z1501,(R u101 Z2311 101),Z3403⟩,⟨Z822,(R u37 (R u1 Z1666 1) 37),Z2484,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,Z934,Z1760,Z2630⟩,⟨⟨Z186,Z3881,Z186,Z186⟩,(R u85 Z1108 85),(R u101 Z1932 101),Z2851⟩,⟨⟨Z528,Z4078,Z528,Z528⟩,Z1358,(R (R Z2191 u44 44) u59 59),(R Z3262 u123 123)⟩,⟨Z720,Z1554,Z2369,Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3742,(R u65 Z68 65),(R u65 Z68 65)⟩,Z970,Z1801,(R (R Z2673 u56 56) u60 60)⟩,⟨⟨(R u79 Z335 79),Z3928,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1166 85),(R u101 Z1986 101),(R u120 Z2908 120)⟩,⟨⟨Z554,(R Z4122 u62 62),Z554,Z554⟩,Z1425,Z2255,(R u120 Z3305 120)⟩,⟨Z777,(R u79 Z1589 79),Z2409,Z3522⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3783,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1014 u28 28),(R Z1840 u44 44),(R u120 Z2691 120)⟩,⟨⟨Z429,(R Z3959 u62 62),Z429,Z429⟩,(R Z1206 u56 56),(R u120 Z2043 120),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z607,(R Z4151 u60 60),Z607,Z607⟩,Z1446,Z2272,Z3331⟩,⟨(R u79 Z809 79),(R (R Z1631 u28 28) u64 64),Z2435,Z3578⟩⟩,⟨⟨⟨Z161,Z3823,Z161,Z161⟩,(R u85 Z1060 85),(R u37 Z1879 37),(R u120 Z2795 120)⟩,⟨⟨Z478,(R Z4048 u62 62),Z478,Z478⟩,(R u120 Z1228 120),(R u57 Z2070 57),(R u122 Z3201 122)⟩,⟨Z650,Z1517,Z2330,Z3428⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,Z943,Z1771,(R Z2643 u113 113)⟩,⟨⟨Z262,Z3886,Z262,Z262⟩,Z1128,(R u101 Z1937 101),(R u120 Z2889 120)⟩,⟨⟨(R Z538 u15 15),(R Z4098 u60 60),(R Z538 u15 15),(R Z538 u15 15)⟩,(R (R Z1366 u28 28) u59 59),Z2201,Z3293⟩,⟨(R u79 Z751 79),Z1562,Z2373,Z3501⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,Z981,Z1814,(R u120 Z2678 120)⟩,⟨⟨Z366,Z3932,Z366,Z366⟩,(R u85 Z1170 85),(R u101 Z1996 101),(R u57 Z2923 57)⟩,⟨⟨Z558,(R Z4130 u60 60),Z558,Z558⟩,Z1429,Z2259,Z3309⟩,⟨Z791,(R u79 Z1596 79),Z2414,Z3545⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3789,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1029,Z1846,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3998,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1216,Z2048,(R u122 Z3090 122)⟩,⟨⟨Z614,(R Z4157 u60 60),Z614,Z614⟩,(R u21 Z1456 21),(R u37 Z2278 37),Z3341⟩,⟨(R u79 Z813 79),Z1646,(R (R Z2456 u44 44) u64 64),Z3602⟩⟩,⟨⟨⟨Z174,Z3833,Z174,Z174⟩,(R u21 Z1077 21),(R u101 Z1895 101),Z2823⟩,⟨⟨Z496,Z4056,Z496,Z496⟩,(R u57 Z1248 57),(R u57 Z2083 57),Z3211⟩,⟨(R Z669 u69 69),Z1530,Z2344,Z3434⟩,⟨Z896,Z1727,(R Z2562 u58 58),Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3660,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z902,Z1735,Z2594⟩,⟨⟨Z179,Z3866,Z179,Z179⟩,(R u21 Z1083 21),(R u37 Z1908 37),(R u120 Z2837 120)⟩,⟨⟨Z510,Z4067,Z510,Z510⟩,(R Z1309 u28 28),(R (R Z2141 u44 44) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨Z697,Z1540,Z2359,Z3443⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,Z954,Z1785,Z2650⟩,⟨⟨Z291,(R Z3915 u60 60),Z291,Z291⟩,(R u21 Z1140 21),(R u37 Z1959 37),(R u120 Z2896 120)⟩,⟨⟨(R u79 Z544 79),Z4107,(R u79 Z544 79),(R u79 Z544 79)⟩,(R Z1388 u89 89),(R (R Z2220 u105 105) u123 123),(R u120 Z3298 120)⟩,⟨(R u79 Z763 79),(R u79 Z1582 79),Z2385,Z3510⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R u1 Z103 1),(R u1 Z103 1)⟩,Z989,Z1822,Z2683⟩,⟨⟨Z403,Z3944,Z403,Z403⟩,Z1188,Z2016,(R u57 Z2928 57)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4139 u62 62),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1437,Z2265,Z3321⟩,⟨Z796,Z1606,(R u79 Z2421 79),Z3568⟩⟩,⟨⟨⟨Z151,Z3799,Z151,Z151⟩,Z1039,Z1866,Z2753⟩,⟨⟨Z471,(R Z4014 u62 62),Z471,Z471⟩,(R u120 Z1221 120),(R u120 Z2053 120),(R u57 Z3117 57)⟩,⟨⟨(R (R Z639 u5 5) u15 15),(R Z4166 u60 60),(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R u85 Z1487 85),(R u37 Z2296 37),Z3375⟩,⟨Z818,Z1656,Z2463,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,Z1753,(R Z2618 u59 59)⟩,⟨⟨Z183,Z3872,Z183,Z183⟩,(R u85 Z1104 85),(R u37 Z1912 37),(R u120 Z2841 120)⟩,⟨⟨Z520,Z4072,Z520,Z520⟩,(R Z1313 u58 58),(R Z2165 u105 105),(R (R Z3259 u123 123) u125 125)⟩,⟨Z710,Z1546,Z2366,Z3454⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,Z962,Z1797,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z3923,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u85 Z1156 85),(R u37 Z1970 37),(R u120 Z2905 120)⟩,⟨⟨Z548,Z4116,Z548,Z548⟩,(R (R Z1393 u89 89) u123 123),Z2252,Z3302⟩,⟨(R u79 Z773 79),Z1586,Z2394,Z3517⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3776,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1010 u28 28),Z1831,Z2687⟩,⟨⟨(R u1 Z408 1),Z3953,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1196,Z2029,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z597,(R Z4145 u60 60),Z597,Z597⟩,Z1441,Z2269,Z3326⟩,⟨(R u79 Z806 79),(R (R Z1628 u28 28) u64 64),(R u79 Z2427 79),Z3574⟩⟩,⟨⟨⟨Z158,Z3816,Z158,Z158⟩,(R u21 Z1046 21),Z1870,(R u120 Z2792 120)⟩,⟨⟨Z475,(R Z4032 u62 62),Z475,Z475⟩,Z1225,(R u120 Z2057 120),(R u122 Z3196 122)⟩,⟨(R u79 Z645 79),Z1506,(R u101 Z2317 101),Z3410⟩,⟨Z823,(R u37 (R u1 Z1672 1) 37),Z2485,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3690,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z936,Z1763,Z2639⟩,⟨⟨Z187,Z3882,Z187,Z187⟩,(R u85 Z1109 85),(R u101 Z1933 101),Z2858⟩,⟨⟨Z532,Z4081,Z532,Z532⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2193 u44 44) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨Z721,Z1557,Z2370,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3746,(R u65 Z69 65),(R u65 Z69 65)⟩,Z971,Z1808,(R u120 Z2674 120)⟩,⟨⟨(R u79 Z346 79),Z3929,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1167 85),(R u101 Z1987 101),(R u120 Z2909 120)⟩,⟨⟨(R u79 Z555 79),Z4123,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1426,Z2256,Z3306⟩,⟨Z788,(R u79 Z1591 79),Z2411,Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3784,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1015 u28 28),(R Z1842 u44 44),(R u120 Z2692 120)⟩,⟨⟨(R u65 Z434 65),Z3986,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1213,(R u120 Z2045 120),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z611,(R Z4152 u62 62),Z611,Z611⟩,Z1447,Z2273,Z3333⟩,⟨(R u79 Z810 79),(R (R Z1632 u28 28) u64 64),Z2437,Z3579⟩⟩,⟨⟨⟨Z163,Z3824,Z163,Z163⟩,(R u85 Z1066 85),(R u37 (R Z1888 u5 5) 37),Z2799⟩,⟨⟨Z479,Z4050,Z479,Z479⟩,(R u57 Z1239 57),(R u57 Z2074 57),(R u122 Z3202 122)⟩,⟨Z651,(R Z1524 u62 62),Z2336,Z3430⟩,⟨(R u85 (R u65 Z868 65) 85),Z1712,Z2541,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,Z944,Z1773,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z270 u5 5),Z3895,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1129,(R u101 Z1938 101),(R u120 Z2890 120)⟩,⟨⟨(R u79 Z539 79),(R Z4099 u62 62),(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1367 u59 59),Z2205,Z3294⟩,⟨(R u79 Z754 79),Z1566,Z2375,Z3505⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3757,(R u1 Z90 1),(R u1 Z90 1)⟩,Z982,Z1817,(R u120 Z2679 120)⟩,⟨⟨Z372,Z3933,Z372,Z372⟩,(R u85 Z1171 85),(R u101 Z1997 101),(R u57 Z2924 57)⟩,⟨⟨Z562,(R Z4131 u62 62),Z562,Z562⟩,Z1430,Z2260,(R u120 Z3310 120)⟩,⟨Z792,Z1597,(R u79 Z2415 79),Z3546⟩⟩,⟨⟨⟨Z141,Z3791,Z141,Z141⟩,Z1032,Z1849,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z459,Z4002,Z459,Z459⟩,(R u120 Z1217 120),(R u120 Z2049 120),(R u122 Z3091 122)⟩,⟨⟨Z615,(R Z4158 u62 62),Z615,Z615⟩,(R u21 Z1461 21),(R u37 Z2284 37),Z3345⟩,⟨Z814,Z1647,(R Z2457 u44 44),Z3610⟩⟩,⟨⟨⟨Z175,Z3835,Z175,Z175⟩,(R u21 Z1078 21),(R u101 (R Z1904 u69 69) 101),Z2824⟩,⟨⟨Z498,Z4057,Z498,Z498⟩,(R u57 Z1251 57),Z2117,Z3231⟩,⟨Z671,Z1532,Z2347,Z3436⟩,⟨Z897,Z1728,(R Z2563 u58 58),Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,Z903,Z1749,Z2613⟩,⟨⟨Z180,Z3868,Z180,Z180⟩,(R u21 Z1085 21),(R u37 Z1909 37),(R u120 Z2838 120)⟩,⟨⟨Z512,Z4068,Z512,Z512⟩,(R (R Z1310 u28 28) u58 58),(R Z2142 u58 58),(R Z3237 u59 59)⟩,⟨Z701,Z1541,Z2361,Z3445⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R u65 Z62 65),(R u65 Z62 65)⟩,Z956,Z1788,Z2651⟩,⟨⟨Z293,(R Z3916 u62 62),Z293,Z293⟩,(R u21 Z1142 21),(R u37 Z1960 37),(R u120 Z2897 120)⟩,⟨⟨(R u79 Z545 79),(R Z4111 u60 60),(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1389 u89 89) u123 123),(R Z2221 u123 123),(R u120 Z3299 120)⟩,⟨(R u79 Z770 79),Z1583,Z2387,Z3512⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,Z992,Z1824,(R u120 Z2684 120)⟩,⟨⟨Z404,Z3945,Z404,Z404⟩,Z1190,Z2020,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4140,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1438,Z2266,Z3322⟩,⟨Z797,Z1608,(R u79 Z2424 79),Z3569⟩⟩,⟨⟨⟨Z152,Z3800,Z152,Z152⟩,Z1040,Z1867,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z472,Z4018,Z472,Z472⟩,Z1222,(R u120 Z2054 120),(R u57 Z3118 57)⟩,⟨⟨(R (R Z640 u5 5) u15 15),(R Z4167 u62 62),(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R (R Z1496 u89 89) u125 125),Z2299,Z3380⟩,⟨Z819,Z1657,Z2482,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3668,(R u65 Z27 65),(R u65 Z27 65)⟩,Z925,Z1754,(R Z2619 u59 59)⟩,⟨⟨Z184,Z3875,Z184,Z184⟩,(R u85 Z1106 85),(R u37 Z1913 37),(R u120 Z2842 120)⟩,⟨⟨Z521,(R Z4076 u60 60),Z521,Z521⟩,(R (R Z1314 u28 28) u58 58),Z2170,(R (R Z3260 u123 123) u125 125)⟩,⟨Z712,Z1547,Z2367,Z3456⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R u65 Z66 65),(R u65 Z66 65)⟩,Z967,Z1799,(R (R Z2669 u56 56) u60 60)⟩,⟨⟨(R u79 Z331 79),Z3924,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1157 85),(R u37 Z1972 37),(R u120 Z2906 120)⟩,⟨⟨(R u79 Z550 79),Z4117,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1421,Z2253,Z3303⟩,⟨(R u79 Z774 79),(R u79 Z1587 79),Z2399,Z3519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3780,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1011 u28 28),Z1837,Z2689⟩,⟨⟨(R u1 Z417 1),Z3954,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1199,(R Z2034 u56 56),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z601,(R Z4146 u62 62),Z601,Z601⟩,Z1442,Z2270,Z3327⟩,⟨(R u79 Z807 79),(R (R Z1629 u28 28) u64 64),(R u79 Z2428 79),Z3575⟩⟩,⟨⟨⟨Z159,Z3817,Z159,Z159⟩,(R u21 Z1052 21),(R u37 Z1873 37),(R u120 Z2793 120)⟩,⟨⟨Z476,Z4041,Z476,Z476⟩,(R u120 Z1226 120),Z2059,(R u122 Z3197 122)⟩,⟨(R u79 Z647 79),Z1511,(R (R Z2325 u105 105) u125 125),Z3424⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1677 1) 37),Z2486,Z3635⟩⟩⟩,⟨⟨⟨⟨Z35,Z3696,Z35,Z35⟩,Z941,Z1765,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z190,Z3883,Z190,Z190⟩,(R u85 Z1110 85),(R u101 Z1934 101),(R u120 Z2886 120)⟩,⟨⟨(R Z533 u15 15),Z4087,(R Z533 u15 15),(R Z533 u15 15)⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2194 u44 44) u59 59),Z3291⟩,⟨Z722,Z1558,Z2371,Z3496⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3749,(R u65 Z70 65),(R u65 Z70 65)⟩,Z972,Z1811,Z2675⟩,⟨⟨(R Z349 u69 69),Z3930,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1168 85),(R u101 Z1988 101),(R u120 Z2910 120)⟩,⟨⟨(R u79 Z556 79),Z4124,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1427,Z2257,(R u120 Z3307 120)⟩,⟨Z789,Z1592,(R u79 Z2412 79),Z3525⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3786,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1020,(R Z1843 u44 44),Z2693⟩,⟨⟨(R u65 Z437 65),Z3988,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1214,Z2046,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z612,Z4153,Z612,Z612⟩,(R u21 Z1449 21),Z2275,Z3337⟩,⟨(R u79 Z811 79),Z1634,Z2439,Z3591⟩⟩,⟨⟨⟨Z164,Z3825,Z164,Z164⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1889 101),Z2804⟩,⟨⟨Z486,Z4053,Z486,Z486⟩,(R u57 Z1242 57),(R u57 Z2076 57),(R u122 Z3203 122)⟩,⟨Z654,Z1527,Z2340,Z3432⟩,⟨Z883,Z1723,Z2551,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3712,(R u1 Z39 1),(R u1 Z39 1)⟩,Z945,Z1774,(R Z2645 u123 123)⟩,⟨⟨Z284,Z3902,Z284,Z284⟩,(R u21 Z1130 21),(R u101 Z1941 101),(R u120 Z2891 120)⟩,⟨⟨Z541,(R Z4100 u62 62),Z541,Z541⟩,Z1372,(R (R Z2217 u105 105) u123 123),(R u120 Z3295 120)⟩,⟨(R u79 Z756 79),Z1571,Z2380,Z3506⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,Z983,Z1818,(R u120 Z2680 120)⟩,⟨⟨Z386,(R Z3937 u60 60),Z386,Z386⟩,Z1180,(R u101 Z1999 101),(R u57 Z2925 57)⟩,⟨⟨Z565,Z4133,Z565,Z565⟩,Z1432,Z2261,Z3317⟩,⟨Z793,(R u79 Z1598 79),(R u79 Z2417 79),Z3563⟩⟩,⟨⟨⟨Z146,Z3792,Z146,Z146⟩,Z1035,Z1853,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z462,(R Z4011 u60 60),Z462,Z462⟩,(R u120 Z1218 120),Z2050,(R u122 Z3093 122)⟩,⟨⟨Z616,(R Z4159 u62 62),Z616,Z616⟩,(R u21 Z1467 21),(R u37 Z2285 37),Z3351⟩,⟨Z815,Z1649,(R (R Z2458 u44 44) u64 64),Z3613⟩⟩,⟨⟨⟨Z176,Z3841,Z176,Z176⟩,(R u21 Z1079 21),Z1905,Z2826⟩,⟨⟨Z500,Z4059,Z500,Z500⟩,Z1288,Z2135,(R (R Z3232 u59 59) u64 64)⟩,⟨Z687,Z1536,(R Z2353 u62 62),Z3437⟩,⟨Z898,Z1729,(R Z2565 u58 58),Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,Z906,Z1750,(R Z2615 u59 59)⟩,⟨⟨Z181,Z3870,Z181,Z181⟩,(R u21 Z1086 21),(R u37 Z1910 37),(R u120 Z2839 120)⟩,⟨⟨Z515,Z4070,Z515,Z515⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2143 u44 44) u58 58),Z3247⟩,⟨Z705,Z1542,Z2362,Z3446⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,Z957,Z1791,Z2657⟩,⟨⟨(R Z296 u69 69),Z3918,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1144 21),(R u37 Z1961 37),(R u120 Z2898 120)⟩,⟨⟨Z546,(R Z4112 u62 62),Z546,Z546⟩,(R (R Z1390 u89 89) u123 123),(R (R Z2222 u105 105) u123 123),Z3300⟩,⟨(R u79 Z771 79),Z1584,Z2388,Z3514⟩⟩,⟨⟨⟨Z113,Z3764,Z113,Z113⟩,Z995,Z1825,(R u120 Z2685 120)⟩,⟨⟨Z405,Z3950,Z405,Z405⟩,Z1193,Z2022,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4141,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1439,Z2267,Z3323⟩,⟨(R u79 Z804 79),Z1609,Z2425,Z3570⟩⟩,⟨⟨⟨Z155,Z3810,Z155,Z155⟩,Z1041,Z1868,(R u120 Z2790 120)⟩,⟨⟨Z473,Z4019,Z473,Z473⟩,(R u120 Z1223 120),Z2055,(R u57 Z3124 57)⟩,⟨(R (R Z642 u5 5) u15 15),Z1500,(R u101 Z2304 101),Z3390⟩,⟨Z820,Z1658,Z2483,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,Z930,Z1756,Z2626⟩,⟨⟨Z185,Z3880,Z185,Z185⟩,(R u85 Z1107 85),(R u37 Z1915 37),Z2850⟩,⟨⟨Z522,(R Z4077 u62 62),Z522,Z522⟩,Z1341,Z2188,(R Z3261 u125 125)⟩,⟨Z719,Z1553,Z2368,Z3458⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,Z969,Z1800,(R (R Z2672 u56 56) u60 60)⟩,⟨⟨(R u79 Z334 79),Z3925,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1159 85),(R u101 Z1985 101),(R u120 Z2907 120)⟩,⟨⟨(R u79 Z551 79),(R Z4121 u60 60),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1424,Z2254,(R u120 Z3304 120)⟩,⟨(R u79 Z775 79),Z1588,(R Z2406 u15 15),Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3782,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1013 u28 28),(R Z1839 u44 44),(R u120 Z2690 120)⟩,⟨⟨(R u1 Z421 1),(R Z3958 u60 60),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1205 u56 56),Z2042,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z605,Z4147,Z605,Z605⟩,Z1444,Z2271,Z3328⟩,⟨(R u79 Z808 79),(R Z1630 u64 64),Z2429,Z3577⟩⟩,⟨⟨⟨Z160,Z3821,Z160,Z160⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1875 37),(R u120 Z2794 120)⟩,⟨⟨Z477,(R Z4047 u60 60),Z477,Z477⟩,(R u120 Z1227 120),(R u57 Z2067 57),Z3200⟩,⟨(R u79 Z648 79),Z1512,Z2329,Z3427⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),Z2487,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3707,(R u1 Z36 1),(R u1 Z36 1)⟩,Z942,Z1770,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z258,Z3885,Z258,Z258⟩,(R u85 Z1111 85),(R u101 Z1936 101),(R u120 Z2888 120)⟩,⟨⟨(R Z534 u15 15),(R Z4097 u60 60),(R Z534 u15 15),(R Z534 u15 15)⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2195 u44 44) u59 59),(R u120 Z3292 120)⟩,⟨Z723,Z1560,Z2372,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3752,(R u65 Z71 65),(R u65 Z71 65)⟩,Z980,Z1813,Z2677⟩,⟨⟨Z365,Z3931,Z365,Z365⟩,(R u85 Z1169 85),(R u101 Z1995 101),(R u120 Z2911 120)⟩,⟨⟨(R u79 Z557 79),Z4127,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1428,Z2258,(R u120 Z3308 120)⟩,⟨Z790,(R u79 Z1595 79),Z2413,Z3536⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3787,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1023,(R Z1844 u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z443 65),Z3996,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1215 120),(R u120 Z2047 120),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z613,(R Z4156 u60 60),Z613,Z613⟩,(R u21 Z1452 21),Z2276,Z3339⟩,⟨(R u79 Z812 79),Z1637,Z2444,Z3598⟩⟩,⟨⟨⟨Z172,Z3830,Z172,Z172⟩,Z1076,(R u101 Z1890 101),Z2806⟩,⟨⟨Z489,Z4054,Z489,Z489⟩,(R u57 Z1245 57),(R u57 Z2080 57),(R Z3208 u125 125)⟩,⟨(R u79 Z660 79),Z1529,Z2342,Z3433⟩,⟨Z894,Z1726,Z2557,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3713,(R u1 Z43 1),(R u1 Z43 1)⟩,Z946,Z1775,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z287,Z3910,Z287,Z287⟩,(R u21 Z1131 21),Z1957,(R u120 Z2893 120)⟩,⟨⟨Z542,Z4104,Z542,Z542⟩,Z1373,(R Z2218 u105 105),Z3296⟩,⟨(R u79 Z757 79),(R Z1577 u15 15),Z2382,Z3508⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R u1 Z92 1),(R u1 Z92 1)⟩,Z985,Z1819,Z2681⟩,⟨⟨Z400,(R Z3938 u62 62),Z400,Z400⟩,Z1182,Z2009,(R u57 Z2926 57)⟩,⟨⟨(R Z587 u44 44),Z4136,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1433,Z2263,Z3318⟩,⟨Z794,(R u79 Z1599 79),(R u79 Z2418 79),Z3564⟩⟩,⟨⟨⟨Z149,Z3794,Z149,Z149⟩,Z1037,Z1862,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z463,(R Z4012 u60 60),Z463,Z463⟩,Z1219,(R u120 Z2051 120),Z3097⟩,⟨⟨Z617,Z4161,Z617,Z617⟩,Z1470,(R u37 Z2287 37),Z3359⟩,⟨Z816,Z1654,(R (R Z2460 u44 44) u64 64),Z3614⟩⟩,⟨⟨⟨Z177,Z3854,Z177,Z177⟩,(R u21 Z1080 21),(R u37 Z1906 37),(R Z2829 u56 56)⟩,⟨⟨Z503,(R Z4062 u60 60),Z503,Z503⟩,Z1293,(R (R Z2138 u44 44) u58 58),(R (R Z3233 u59 59) u64 64)⟩,⟨Z693,Z1537,Z2356,Z3439⟩,⟨Z899,Z1732,(R Z2567 u58 58),Z3656⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
