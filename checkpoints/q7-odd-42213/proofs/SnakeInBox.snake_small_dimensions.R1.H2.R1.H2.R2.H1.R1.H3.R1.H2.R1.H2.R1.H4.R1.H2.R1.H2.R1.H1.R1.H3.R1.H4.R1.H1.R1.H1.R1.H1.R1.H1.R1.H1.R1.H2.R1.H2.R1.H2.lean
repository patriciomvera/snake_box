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
private def s2570054 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391845) (lf 155653) (lf 155653)) (lf 106113677893785) (lf 141300197728441) (lf 59930162274341)) (node (node (lf 84122371432581) (lf 16644276252) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034123428) (lf 8560262138234951729288) (lf 17114718415)) (node (node (lf 29138736029701) (lf 15772336214) (lf 29138736029701) (lf 29138736029701)) (lf 12953460911) (lf 123709085556937) (lf 17248821441)) (node (lf 10537361555) (lf 12819325083) (lf 6510321755) (lf 3375413))) (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (lf 55528357437477) (lf 11953832472922519257092) (lf 130857454854310)) (node (node (lf 86321394720901) (lf 117659019165736) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 5436448781) (lf 1007699)) (node (lf 30238247673875) (lf 3691405331) (lf 52232641372183) (lf 3383707)) (node (lf 103914386186381) (lf 4094074925) (lf 1008927826794610844) (lf 3211583))) (node (node (node (lf 2617434119) (lf 3359103) (lf 2617434119) (lf 2617434119)) (lf 30239321546759) (lf 56630687948871) (lf 136904835915945)) (node (node (lf 13892722831) (lf 16644489270) (lf 13892722831) (lf 13892722831)) (lf 15906218125) (lf 1695823) (lf 1153058409375531192)) (node (lf 118207768879239) (lf 101717107859607) (lf 136903762043093) (lf 3473689)) (node (lf 14966546575) (lf 69823350956079) (lf 15101321423) (lf 3375433))) (node (node (node (lf 40134925950983) (lf 139647641436176) (lf 40134925950983) (lf 40134925950983)) (lf 6715398561535624495238) (lf 1646665) (lf 7315693645)) (node (node (lf 7674638256168252850312) (lf 2031683) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226767) (lf 8781650092566125265038) (lf 1720444884831944766)) (node (lf 1261025489527685128) (lf 136902151184553) (lf 136904298930329) (lf 3309863)) (node (lf 35736342700049) (lf 17114325179) (lf 1585320401457348640) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (lf 123708011454621) (lf 9445602264933595480224) (lf 1062977070777794724)) (node (node (lf 110511187370117) (lf 12886237248) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034107016) (lf 12175328519692063703106) (lf 17248936169)) (node (node (lf 99516071190675) (lf 16644833376) (lf 99516071190675) (lf 99516071190675)) (lf 11879686313) (lf 14027432081) (lf 3195139)) (node (lf 120409073885339) (lf 35738222026781) (lf 6241755165) (lf 3506485))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (lf 55528894341157) (lf 112713432342661) (lf 130857387475110)) (node (node (lf 112710479126669) (lf 16644374568) (lf 112710479126669) (lf 112710479126669)) (lf 7315234853) (lf 7315496973) (lf 679987)) (node (lf 47832447000599) (lf 1387137825643986964) (lf 1540282755446259734) (lf 3211535)) (node (lf 8117414157133615939724) (lf 106115557138605) (lf 53332690001999) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3473791) (lf 11208302727) (lf 11208302727)) (lf 56628540137479) (lf 127007486189767) (lf 16712016073)) (node (node (lf 927837190414786694) (lf 14228652096) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228259887) (lf 6375989319) (lf 8523833435)) (node (lf 118209782145171) (lf 101167352037526) (lf 123709622509721) (lf 3244315)) (node (lf 999887088542466190) (lf 11732696719070832541742) (lf 17114587355) (lf 3490121))) (node (node (node (lf 40134925950981) (lf 14228324376) (lf 40134925950981) (lf 40134925950981)) (lf 26940786663461) (lf 12101532526851584983048) (lf 15906676941)) (node (node (lf 1812127763) (lf 123158724870216) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 53331750395977) (lf 140754602934462)) (node (lf 119309428072601) (lf 9150449853405433594024) (lf 9150562459341049888920) (lf 3424553)) (node (lf 10625612834976674545680) (lf 17114325167) (lf 123710025179297) (lf 3490139)))) (node (node (node (node (lf 1335431) (lf 3506535) (lf 1335431) (lf 1335431)) (lf 123708011454609) (lf 581699) (lf 61029808136231)) (node (node (lf 110512261177481) (lf 14362632278) (lf 110512261177481) (lf 110512261177481)) (lf 10994736881380318609442) (lf 1925325) (lf 17248886961)) (node (node (lf 117108525703317) (lf 15435915366) (lf 117108525703317) (lf 117108525703317)) (lf 106114751733905) (lf 15101206673) (lf 3293443)) (node (lf 981886983818403986) (lf 4094124061) (lf 121510733455517) (lf 3424567))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (lf 125905692598437) (lf 8412634141899923931268) (lf 57731273269289)) (node (node (lf 112711552966797) (lf 16644472884) (lf 112711552966797) (lf 112711552966797)) (lf 12685025453) (lf 15906513101) (lf 2039989)) (node (lf 10256777044238822162438) (lf 1499191) (lf 122060287959238) (lf 3227925)) (node (lf 12819112091) (lf 864795044787683484) (lf 69825364418639) (lf 3473729))) (node (node (node (lf 11208417415) (lf 85771570872336) (lf 11208417415) (lf 11208417415)) (lf 100617059377319) (lf 127008023109831) (lf 9150634525732254580904)) (node (node (lf 44533509398537) (lf 12885778496) (lf 44533509398537) (lf 44533509398537)) (lf 4228243471) (lf 14966989007) (lf 208915397443676)) (node (lf 118209782145159) (lf 106115288719513) (lf 123709622493385) (lf 3490077)) (node (lf 999903581216882830) (lf 106115691372719) (lf 17114587343) (lf 3244363))) (node (node (node (lf 40134926082057) (lf 16644243480) (lf 40134926082057) (lf 40134926082057)) (lf 10920940892388331929636) (lf 119310502125705) (lf 1957999)) (node (node (lf 10403111059) (lf 15034122336) (lf 10403111059) (lf 10403111059)) (lf 35737416605737) (lf 12396576851988690042896) (lf 141304358969569)) (node (lf 7969822190145161576596) (lf 4228358203) (lf 6376087635) (lf 3162411)) (node (lf 15100813469) (lf 1441187619047702576) (lf 9445746397716005126304) (lf 3375457)))) (node (node (node (node (lf 873787397950718084) (lf 3342701) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351843) (lf 1630403) (lf 13208364209916567142438)) (node (node (lf 7379454317793767399556) (lf 2031779) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1532079) (lf 1679437) (lf 1153052362329948336)) (node (node (lf 117108525670533) (lf 2031851) (lf 117108525670533) (lf 117108525670533)) (lf 3691421747) (lf 121510599237829) (lf 3449251)) (node (lf 85837127663781805736280084) (lf 35738221912093) (lf 121510330736797) (lf 3359035))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412526040113556504708) (lf 56630151028807) (lf 16712016103)) (node (node (lf 1216014783430647814) (lf 14228570166) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11611185293) (lf 15906611405) (lf 17249018041)) (node (lf 10268893319) (lf 1396146124410372118) (lf 999917878962077846) (lf 3326231)) (node (lf 14966595735) (lf 35738356244535) (lf 123710025162959) (lf 3227973))) (node (node (node (lf 1122313) (lf 14228258832) (lf 1122313) (lf 1122313)) (lf 127004935774343) (lf 7896134315035445444742) (lf 1007723)) (node (node (lf 6493974569610265067656) (lf 1736771) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040468655) (lf 16040714439) (lf 208914457788476)) (node (lf 10330320810210796666888) (lf 136901614297241) (lf 119311307448473) (lf 3227941)) (node (lf 53328528777241) (lf 140200686117039) (lf 53332690051105) (lf 3178833))) (node (node (node (lf 110510650499207) (lf 117658213859356) (lf 110510650499207) (lf 110510650499207)) (lf 101716705222823) (lf 119311039013001) (lf 13503584176538449985582)) (node (node (lf 29138736029715) (lf 1925332) (lf 29138736029715) (lf 29138736029715)) (lf 11215908654132681342992) (lf 114912858284177) (lf 141304358772929)) (node (lf 1269787) (lf 8254873627) (lf 14967087323) (lf 3309867)) (node (lf 12953329809) (lf 106115691421881) (lf 106993846205060452603936802) (lf 3514795))))) (node (node (node (node (node (lf 155655) (lf 3424613) (lf 155655) (lf 155655)) (lf 123705863938201) (lf 7121298999747529801888) (lf 13134568226422340206660)) (node (node (lf 92918464454789) (lf 139648446742556) (lf 92918464454789) (lf 92918464454789)) (lf 8560081976655523119240) (lf 8560262142083443769480) (lf 17114718383)) (node (node (lf 29139004465157) (lf 16644751446) (lf 29139004465157) (lf 29139004465157)) (lf 11879702673) (lf 14027432137) (lf 1157564758855778496)) (node (lf 12550643867) (lf 104466222637210) (lf 6241869853) (lf 3391797))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (lf 29139809902597) (lf 11953940561512599404548) (lf 1071984270166769830)) (node (node (lf 95117487743109) (lf 123156577386536) (lf 95117487743109) (lf 95117487743109)) (lf 3288703013) (lf 6241755205) (lf 1007667)) (node (lf 47830433718291) (lf 1482805) (lf 1540282755446358086) (lf 3178761)) (node (lf 121506572230797) (lf 4094074909) (lf 1826911) (lf 3277119))) (node (node (node (lf 4764917767) (lf 3383707) (lf 4764917767) (lf 4764917767)) (lf 56628540153895) (lf 56630687883271) (lf 128108608430249)) (node (node (lf 11745222791) (lf 139650191573046) (lf 11745222791) (lf 11745222791)) (lf 8707709976289488437388) (lf 5436465223) (lf 1040507)) (node (lf 118209782161559) (lf 855785096552431766) (lf 119311441764505) (lf 3490073)) (node (lf 14966513807) (lf 69823216705591) (lf 17114603743) (lf 3408201))) (node (node (node (lf 13745036271621) (lf 85772107743256) (lf 13745036271621) (lf 13745036271621)) (lf 8486285992611741450374) (lf 40136939708425) (lf 7315693613)) (node (node (lf 7674638256168252833928) (lf 2031811) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 1712209) (lf 1720444884026638398)) (node (lf 1261025489527668744) (lf 136902151184537) (lf 136903761928345) (lf 3326247)) (node (lf 53328528744465) (lf 12819292335) (lf 12986944728738600452128) (lf 3473751)))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (lf 106113677861009) (lf 9445602264933327044768) (lf 1892455)) (node (node (lf 110512261111941) (lf 1597603) (lf 110512261111941) (lf 110512261111941)) (lf 385069) (lf 1695949) (lf 17248936145)) (node (node (lf 117108257235091) (lf 139653010145376) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766673) (lf 15101206729) (lf 3227907)) (node (lf 12550627475) (lf 4362575931) (lf 12839366271999406604316) (lf 3522869))) (node (node (node (lf 9463472261) (lf 3539315) (lf 9463472261) (lf 9463472261)) (lf 55528894275589) (lf 117111478853765) (lf 1908841)) (node (node (lf 112711552868493) (lf 14228553780) (lf 112711552868493) (lf 112711552868493)) (lf 7315365933) (lf 100344827939109294114897932) (lf 1666398938913718322)) (node (lf 47832446984211) (lf 11363464594523139899412) (lf 12617996332616565440534) (lf 3457297)) (node (lf 8117414155484147122316) (lf 106115557138589) (lf 69825498701911) (lf 3375425))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (lf 88858040197222780681601030) (lf 127008023060679) (lf 16712016041)) (node (node (lf 1187857) (lf 123158187999296) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 7449731143) (lf 8523833403)) (node (lf 12282159239) (lf 104465886920854) (lf 136903762043081) (lf 3277083)) (node (lf 999903581619568790) (lf 106115691405495) (lf 140202699579599) (lf 3539273))) (node (node (node (lf 22541666230281) (lf 117657945423896) (lf 22541666230281) (lf 22541666230281)) (lf 26940786647049) (lf 12101532530700077023240) (lf 15906676909)) (node (node (lf 82814444134824463330082835) (lf 16644636744) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416622121) (lf 44535388905489) (lf 1153061708313116862)) (node (lf 119309428007049) (lf 9150449853405433594008) (lf 9150593986187843141784) (lf 3457321)) (node (lf 10805813401) (lf 1581121) (lf 9445746397716005191888) (lf 3178845)))) (node (node (node (node (lf 1597575) (lf 3539303) (lf 1597575) (lf 1597575)) (lf 303139) (lf 680003) (lf 13208364209916567371846)) (node (node (lf 110512261243017) (lf 15033720928) (lf 110512261243017) (lf 110512261243017)) (lf 1433773) (lf 1794255) (lf 1153052362330144976)) (node (node (lf 99516071190661) (lf 16644882534) (lf 99516071190661) (lf 99516071190661)) (lf 12953460905) (lf 6107619411) (lf 3326211)) (node (lf 1286173) (lf 35738221977645) (lf 123709890928845) (lf 3473719))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (lf 6641602578041397330052) (lf 8412670172895966150788) (lf 57731139051561)) (node (node (lf 918828891648401540) (lf 105565330604086) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686285) (lf 14832738501) (lf 1876181)) (node (lf 10268893331) (lf 34638307581975) (lf 999917878962077846) (lf 3293461)) (node (lf 14966595739) (lf 851282596235411612) (lf 123710025195735) (lf 3506497))) (node (node (node (lf 13355901063) (lf 92368640737296) (lf 13355901063) (lf 13355901063)) (lf 127005338443943) (lf 118211393151111) (lf 893035)) (node (node (lf 82208726765350394861289480) (lf 15772155968) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7449600047) (lf 16040730831) (lf 208915397443644)) (node (lf 7896026202252887867526) (lf 136902151184567) (lf 136904298930389) (lf 3522845)) (node (lf 1318945) (lf 12953575607) (lf 9371954918371161194702) (lf 3293515))) (node (node (node (lf 79791760605864921497911300) (lf 92369446043676) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10920940888539839889416) (lf 128106595147913) (lf 69826438291535)) (node (node (lf 84672462880915) (lf 15302557796) (lf 84672462880915) (lf 84672462880915)) (lf 35737416605713) (lf 12396644407632502292496) (lf 141304358969537)) (node (lf 7969822186296669536392) (lf 4094124083) (lf 6376087579) (lf 3195179)) (node (lf 10805780625) (lf 1441187619047702560) (lf 9445746397715736690848) (lf 3408225)))) (node (node (node (node (lf 1089541) (lf 3211631) (lf 1089541) (lf 1089541)) (lf 1368227) (lf 1613893) (lf 128108608413863)) (node (node (lf 1155085) (lf 105564391079976) (lf 1155085) (lf 1155085)) (lf 1925295) (lf 5436448837) (lf 1153052362061512880)) (node (node (lf 6641530511650192507012) (lf 17047576702) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959857203) (lf 990910679573102740) (lf 3482023)) (node (lf 85837127663781805736280076) (lf 4362575917) (lf 1008927827197329564) (lf 3391803))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 56630687899719) (lf 15638257865)) (node (node (lf 9731956871) (lf 117659958689846) (lf 9731956871) (lf 9731956871)) (lf 15906218149) (lf 14832738445) (lf 16711884985)) (node (lf 12282175639) (lf 1396149973036613654) (lf 122060220711062) (lf 3375385)) (node (lf 14966841505) (lf 69823350956091) (lf 140202833862871) (lf 3293509))) (node (node (node (lf 13745036271623) (lf 117657408552976) (lf 13745036271623) (lf 13745036271623)) (lf 100617059360903) (lf 8486430125394151096454) (lf 1941739)) (node (node (lf 7674566190327676371080) (lf 1736899) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226791) (lf 13893165199) (lf 2089087)) (node (lf 10330320810210796666888) (lf 106115288703129) (lf 136903762026649) (lf 3309861)) (node (lf 35736342732817) (lf 17114341567) (lf 53332689952801) (lf 3293521))) (node (node (node (lf 92919001325703) (lf 123155772080156) (lf 92919001325703) (lf 92919001325703)) (lf 101716168335497) (lf 8560262142083443769540) (lf 17114718439)) (node (node (lf 29139004465171) (lf 2031828) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783081) (lf 15101206735) (lf 17249018081)) (node (lf 1270064574820999186) (lf 94905178124558541550665754) (lf 14967070875) (lf 3326251)) (node (lf 15100813457) (lf 106115691389105) (lf 1876069) (lf 3539297))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457381) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677893777) (lf 9445602264933595545776) (lf 13134568226422340206628)) (node (node (lf 110510650499205) (lf 11275624488) (lf 110510650499205) (lf 110510650499205)) (lf 8560118005452542083208) (lf 8560262142083443753096) (lf 9372022478413690945710)) (node (node (lf 10182728842672787832836) (lf 15033262176) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106114751766697) (lf 114912724066449) (lf 3162371)) (node (lf 14698127515) (lf 1548349) (lf 6510321741) (lf 3424565))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (lf 55528894308389) (lf 117111747322053) (lf 127558852591782)) (node (node (lf 112709673787525) (lf 125355600674856) (lf 112709673787525) (lf 112709673787525)) (lf 4094042157) (lf 7315497029) (lf 811091)) (node (lf 30238247673863) (lf 1387141674136125476) (lf 1540282755446358038) (lf 3244301)) (node (lf 8117288054694580748428) (lf 106115557187765) (lf 53332690034775) (lf 3309887))) (node (node (node (lf 4765048839) (lf 3408255) (lf 4765048839) (lf 4765048839)) (lf 56627600613383) (lf 98531217785703672605851654) (lf 15638241481)) (node (node (lf 13892706439) (lf 13087801408) (lf 13892706439) (lf 13892706439)) (lf 1433647) (lf 6376005711) (lf 1007707)) (node (lf 12282159251) (lf 104465954168998) (lf 123709622509769) (lf 3522841)) (node (lf 14966841487) (lf 69823216672815) (lf 140202699612375) (lf 3424585))) (node (node (node (lf 22541666164741) (lf 92369177608216) (lf 22541666164741) (lf 22541666164741)) (lf 8486322024707295297670) (lf 12101532530700077023300) (lf 7315497005)) (node (node (lf 1204243) (lf 17046683715) (lf 1204243) (lf 1204243)) (lf 16040452239) (lf 53331750412361) (lf 140754603065566)) (node (lf 84122774184073) (lf 136901614182553) (lf 9150593986187843240136) (lf 3375401)) (node (lf 53330676293657) (lf 140200551833775) (lf 1585320401457250336) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (lf 123705863905425) (lf 9445602263833815416992) (lf 61029942616163)) (node (node (lf 92919001391241) (lf 1736739) (lf 92919001391241) (lf 92919001391241)) (lf 483375) (lf 1679555) (lf 17248936113)) (node (node (lf 117108525670547) (lf 16644866148) (lf 117108525670547) (lf 117108525670547)) (lf 12953460909) (lf 123709085524113) (lf 3252619)) (node (lf 14698111123) (lf 33539064504349) (lf 123709890978005) (lf 3359031))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (lf 88255274378863047984037892) (lf 125908377247941) (lf 57731273498697)) (node (node (lf 95118293049477) (lf 117659824472116) (lf 95118293049477) (lf 95118293049477)) (lf 7315234829) (lf 14027432133) (lf 2040037)) (node (lf 47832446984199) (lf 1387141674136010772) (lf 122610110881991) (lf 3358995)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 69825498701903) (lf 3408193))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (lf 88859811084653856798556166) (lf 118210990497927) (lf 15638012073)) (node (node (lf 26940249612297) (lf 125357211287616) (lf 26940249612297) (lf 26940249612297)) (lf 4228243495) (lf 7449862223) (lf 8255135803)) (node (lf 14429642887) (lf 106115288719541) (lf 119311441666201) (lf 3293467)) (node (lf 999903581619568782) (lf 12953575611) (lf 14967038159) (lf 3162443))) (node (node (node (lf 40133852274697) (lf 123155503644696) (lf 40133852274697) (lf 40133852274697)) (lf 57727649128485) (lf 12101532530700077006856) (lf 15906480301)) (node (node (lf 10134659219) (lf 139651399532616) (lf 10134659219) (lf 10134659219)) (lf 26941189333009) (lf 53331750395921) (lf 140203706269886)) (node (lf 6789122479188201341064) (lf 9150418326558640242840) (lf 1794139) (lf 3506473)) (node (lf 10805813393) (lf 35738356260913) (lf 8302034753247350751392) (lf 3342685)))) (node (node (node (node (lf 1335443) (lf 3178861) (lf 1335443) (lf 1335443)) (lf 319523) (lf 811075) (lf 13208364209916567371814)) (node (node (lf 7379454317793297612932) (lf 1925283) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1532077) (lf 1925327) (lf 1153052362330144944)) (node (node (lf 117108257235077) (lf 139653412798566) (lf 117108257235077) (lf 117108257235077)) (lf 11879653521) (lf 5839151123) (lf 3350935)) (node (lf 51129505521685) (lf 35738221977629) (lf 123709890928797) (lf 3506487))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (lf 8412526040113757855906) (lf 1630279) (lf 15638257893)) (node (node (lf 918828892453707908) (lf 13087719478) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906250925) (lf 15906480325) (lf 1745077)) (node (lf 100615582834835) (lf 1396149973036711974) (lf 122060287959190) (lf 3326229)) (node (lf 10805764239) (lf 864795044384964764) (lf 140202833862875) (lf 3522881))) (node (node (node (lf 13356032135) (lf 100065222246416) (lf 13356032135) (lf 13356032135)) (lf 100616656707719) (lf 127008023044231) (lf 909419)) (node (node (lf 82209907429036952849072136) (lf 16644571200) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879702695) (lf 14027448463) (lf 208915397312572)) (node (lf 1253401) (lf 101717107875993) (lf 123709622493337) (lf 3293473)) (node (lf 18143888220177) (lf 140200686117047) (lf 1843297) (lf 3342667))) (node (node (node (lf 84122371432583) (lf 105563585773596) (lf 84122371432583) (lf 84122371432583)) (lf 10920940892388331929608) (lf 114912455598217) (lf 69826438291503)) (node (node (lf 1220629) (lf 15436775526) (lf 1220629) (lf 1220629)) (lf 35737416572945) (lf 123709085573321) (lf 17249067233)) (node (lf 7969822190145161576584) (lf 4228341787) (lf 8255135771) (lf 3244331)) (node (lf 12953329817) (lf 1441187619047604256) (lf 9445746396616225063072) (lf 3440993)))) (node (node (node (node (lf 872488965) (lf 3244399) (lf 872488965) (lf 872488965)) (lf 1351717) (lf 55530505183301) (lf 131407143297191)) (node (node (lf 42333143965709) (lf 13087604776) (lf 42333143965709) (lf 42333143965709)) (lf 1532067) (lf 6241787981) (lf 1153051262549885104)) (node (node (lf 7822230220957683957892) (lf 17047683198) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187603) (lf 1761367) (lf 3514795)) (node (lf 85837127663781805736230924) (lf 4362575901) (lf 1008927827197264028) (lf 3440955))) (node (node (node (lf 1543577607) (lf 3506557) (lf 1543577607) (lf 1543577607)) (lf 30239724216359) (lf 47833655336967) (lf 15638257833)) (node (node (lf 96216999387271) (lf 123157516910646) (lf 96216999387271) (lf 96216999387271)) (lf 12684992653) (lf 15906480269) (lf 141303956054201)) (node (lf 14429659287) (lf 105015777091751) (lf 123709622509781) (lf 3408153)) (node (lf 10403111055) (lf 35738356211759) (lf 15101321431) (lf 3342661))) (node (node (node (lf 22541666164743) (lf 123154966773776) (lf 22541666164743) (lf 22541666164743)) (lf 127005875364007) (lf 8486466154191170060422) (lf 1958123)) (node (node (lf 7674638247921714299016) (lf 14362894422) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11745419407) (lf 16040845519) (lf 1720444884832075870)) (node (lf 1261025489527685140) (lf 136901614280873) (lf 136904298930377) (lf 3211559)) (node (lf 53328528777233) (lf 12819325111) (lf 53332555735073) (lf 3359063))) (node (node (node (lf 110511187370119) (lf 125354795368476) (lf 110511187370119) (lf 110511187370119)) (lf 128105521160359) (lf 7969930299079227113608) (lf 16040911055)) (node (node (lf 15944596496389) (lf 17047388286) (lf 15944596496389) (lf 15944596496389)) (lf 11879702697) (lf 123709085573265) (lf 17249018049)) (node (lf 1270064576834273307) (lf 12819341499) (lf 122060556427418) (lf 3178801)) (node (lf 15101075617) (lf 106115691389089) (lf 59930430971973) (lf 3309923))))) (node (node (node (node (node (lf 1106053) (lf 3539301) (lf 1106053) (lf 1106053)) (lf 123705863938193) (lf 9445602264933595545760) (lf 13134550210374361710628)) (node (node (lf 92919001325701) (lf 12215148598) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123400) (lf 745551) (lf 16040960209)) (node (node (lf 86321931657363) (lf 15772418144) (lf 86321931657363) (lf 86321931657363)) (lf 97318390276241) (lf 15101206733) (lf 3187075)) (node (lf 120407060603027) (lf 35738222026805) (lf 6510321693) (lf 3473717))) (node (node (node (lf 2483200005) (lf 3359091) (lf 2483200005) (lf 2483200005)) (lf 55528088969221) (lf 125907840344261) (lf 1071984270166769830)) (node (node (lf 95118293082253) (lf 11275165736) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 7315628109) (lf 811059)) (node (lf 47830433718279) (lf 1387141674136125460) (lf 1540278906820018198) (lf 3293453)) (node (lf 8117414157133615939732) (lf 106115557187741) (lf 69825498701915) (lf 3326271))) (node (node (node (lf 10134560903) (lf 3441023) (lf 10134560903) (lf 10134560903)) (lf 56628540203047) (lf 118211393167559) (lf 15638241449)) (node (node (lf 13892968591) (lf 109964048269376) (lf 13892968591) (lf 13892968591)) (lf 3288719399) (lf 7449747535) (lf 1007675)) (node (lf 14429642899) (lf 104465954168982) (lf 136904298930391) (lf 3195163)) (node (lf 855771900466610318) (lf 11732417495893935570990) (lf 14967070935) (lf 3457353))) (node (node (node (lf 40133852209157) (lf 109961363914776) (lf 40133852209157) (lf 40133852209157)) (lf 1384489) (lf 12101424440460528091144) (lf 13429720636300764741676)) (node (node (lf 1543675923) (lf 14228717640) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715618958) (lf 53331750412305) (lf 140754603065534)) (node (lf 101715094446217) (lf 7084382990303170461848) (lf 8265118743802991411352) (lf 3408169)) (node (lf 53330676293649) (lf 17114325175) (lf 1585320401323032608) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (lf 123708011454617) (lf 565315) (lf 61029808365607)) (node (node (lf 110511187435657) (lf 1736867) (lf 110511187435657) (lf 110511187435657)) (lf 876591) (lf 1794253) (lf 17248919785)) (node (node (lf 86321931657349) (lf 139653278580836) (lf 86321931657349) (lf 86321931657349)) (lf 11879686289) (lf 14027399313) (lf 3260675)) (node (lf 14698373275) (lf 4094124085) (lf 123709890977949) (lf 3408183))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (lf 95119098552453) (lf 117111747289221) (lf 57731273498665)) (node (node (lf 112710479093893) (lf 123157382692916) (lf 112710479093893) (lf 112710479093893)) (lf 11879686309) (lf 14832771277) (lf 2040021)) (node (lf 10256777027746147745798) (lf 846777897163456660) (lf 119311441649815) (lf 3178773)) (node (lf 10805797015) (lf 864795044787683500) (lf 69825364451415) (lf 3440961))) (node (node (node (lf 13355835527) (lf 83572547584016) (lf 13355835527) (lf 13355835527)) (lf 88859811120685952352403462) (lf 127007083520135) (lf 136904835670185)) (node (node (lf 44532435656713) (lf 126456722931776) (lf 44532435656713) (lf 44532435656713)) (lf 7449468967) (lf 14027448519) (lf 7315628093)) (node (lf 14429905047) (lf 106115288719529) (lf 136903762043033) (lf 3391773)) (node (lf 999903581619536014) (lf 140200686117051) (lf 17114587351) (lf 3195211))) (node (node (node (lf 40134926016521) (lf 126454038577176) (lf 40134926016521) (lf 40134926016521)) (lf 10920688686960707141640) (lf 119311039013063) (lf 1067481769849749676)) (node (node (lf 10403094675) (lf 14363033686) (lf 10403094675) (lf 10403094675)) (lf 35737416622097) (lf 53331750363153) (lf 17249067257)) (node (lf 7969714099905612644488) (lf 9150449853405299277976) (lf 6376104027) (lf 3522857)) (node (lf 12953329821) (lf 11806208975238779502624) (lf 9445746397716005191840) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3309933) (lf 1597587) (lf 1597587)) (lf 811043) (lf 1614019) (lf 13208337187768711561254)) (node (node (lf 7379454317793767399558) (lf 2031651) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1925293) (lf 1053962173398220994) (lf 1071986469257216176)) (node (node (lf 117110136316053) (lf 2031723) (lf 117110136316053) (lf 117110136316053)) (lf 12953460881) (lf 6107586579) (lf 3416479)) (node (lf 85835946946058649289785356) (lf 4362575925) (lf 123709890863261) (lf 3522871))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (lf 8412526037914533249156) (lf 47834058006599) (lf 136904835916005)) (node (node (lf 1171471) (lf 109963377180726) (lf 1171471) (lf 1171471)) (lf 12684992677) (lf 13758931085) (lf 17249018073)) (node (lf 118207768879251) (lf 1396149973036711958) (lf 118761685827734) (lf 3277079)) (node (lf 12819112087) (lf 1564735) (lf 15101321435) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 105562780467216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005875314855) (lf 8486466157489772093634) (lf 876643)) (node (node (lf 82209907429036952849055752) (lf 139650862661696) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819243183) (lf 14966972615) (lf 1711434935858593852)) (node (lf 18143619768341) (lf 136901614297257) (lf 136903762026697) (lf 3178789)) (node (lf 35736342732825) (lf 12953575599) (lf 53332690051153) (lf 3391821))) (node (node (node (lf 92918464454791) (lf 14228357148) (lf 92918464454791) (lf 92918464454791)) (lf 10920940892388331913224) (lf 128106595131529) (lf 13503516619794991923246)) (node (node (lf 15944596496403) (lf 1736811) (lf 15944596496403) (lf 15944596496403)) (lf 11215841098488869093392) (lf 14027448521) (lf 17249067201)) (node (lf 7969822190145161560200) (lf 8254906427) (lf 104576584825608357357961242) (lf 3260715)) (node (lf 15100813465) (lf 1441187618913386528) (lf 6913040483) (lf 3490145)))) (node (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (lf 29140078370853) (lf 55530236715013) (lf 130857454854342)) (node (node (lf 9887797121270329483268) (lf 14228455464) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053944579064430754) (lf 7315529805) (lf 1007715)) (node (lf 1237015) (lf 3959873587) (lf 47834326425623) (lf 3547567)) (node (lf 121506572230805) (lf 33538661785629) (lf 995415378645057692) (lf 3522875))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (lf 56628003282983) (lf 56629748359175) (lf 136904835915977)) (node (node (lf 11745239183) (lf 125356540198966) (lf 11745239183) (lf 11745239183)) (lf 15906349229) (lf 8707854109071898083468) (lf 136904835801273)) (node (lf 100615582834823) (lf 105015777091735) (lf 119311441764553) (lf 3424537)) (node (lf 12819062935) (lf 69823350956087) (lf 140202833862863) (lf 3227975))) (node (node (node (lf 40133852209159) (lf 16644177936) (lf 40133852209159) (lf 40133852209159)) (lf 127005875298439) (lf 8486466157489704943750) (lf 1941613)) (node (node (lf 7674638256168252850316) (lf 15033983072) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452263) (lf 14966972559) (lf 1720444884832075838)) (node (lf 1261021641035644936) (lf 106115288604825) (lf 123709622395033) (lf 3227943)) (node (lf 53330676293661) (lf 140200551866551) (lf 1585320401457348688) (lf 3408215))) (node (node (node (lf 110512261111943) (lf 10469859356) (lf 110512261111943) (lf 110512261111943)) (lf 6789194545579406164104) (lf 8560226109437932765320) (lf 16040911023)) (node (node (lf 29139004497941) (lf 123159664394326) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783057) (lf 14027448465) (lf 141303956119745)) (node (lf 1270064576834265106) (lf 12685107355) (lf 1810525) (lf 3211569)) (node (lf 88521223381137) (lf 106115557171377) (lf 59930430971941) (lf 3375461))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x148a48fc43b0a45 0x1fd2490c4410b52 0x249639f8923905e 0x1b0c37049278bc2) (w 0xf3c1ec829e9253 0x24ae35086e0879f 0x14a2400c8391001 0x24b639d87210fba)) (q (w 0x172c298492f82c2 0x24ce42187dc9263 0x11a429489358f82 0xce249bc43b0c62) (w 0x203c3ca86170d4e 0x1f8c3f2871b0e3a 0x10ec31882430a52 0x24ee421878c9273))) (q (q (w 0x57419b893d8e76 0x20e441b493f8632 0x1b444a1c7f31283 0x251633085850bc2) (w 0xa441e2823d0669 0x1c343ab8775045a 0x14382870b0e0e 0x1494499873a928f)) (q (w 0x1b8435183369293 0x1c6438e88470f2a 0x22a24a5c7e10fca 0x1d403d885f05ea) (w 0x253e3548524929b 0x14d24a8c319066d 0x210c4204953827a 0x4cc09c801892ab)))) (q (q (q (w 0x16e4223853292af 0x256e07f832692b3 0x226a4aec6a9072a 0xa7a44dc8d506ca) (w 0x5d24afc3cd07ae 0x17dc309496183ea 0x231c2ab88c892c7 0x158c473496591aa)) (q (w 0x156447d49678ab6 0x21a24b3c96711d6 0x259c43888670aae 0x158c2b088e892d3) (w 0x24242af88ea91d3 0x157443648e991d2 0x219e474887110ce 0x1d3a474c35f12c1))) (q (q (w 0x25b63f9896b9072 0x25be48481fd11a9 0x1d3c4b8c8390f59 0x25ce1b1889a8e9f) (w 0x22a24bac8330f9d 0x226e44d897306be 0x21044b9c8430fe1 0x1aaa4bcc5e512ef)) (q (w 0x1e12413c721104e 0x173c29a497b905e 0x228c47488ca92fb 0x1ba2451c17503ee) (w 0x20943f148e987b6 0x24ec3c0497f901e 0x260e32786c09303 0x1f724c2c3e7068d))))) (q (q (q (q (w 0x261e291897392e6 0x18924c4c7210f01 0x1fe43fb498b84ae 0x1e0a4c7c7b3131b) (w 0x26342f1499192e2 0x15d41bc817e9327 0x235c4c288b286f3 0x265622585368aeb)) (q (w 0x1b724cbc5bd0a69 0x113429c49998d42 0x1b824cdc5cf0a73 0x210c3d5499d877e) (w 0x1d1e4198746933f 0x71a4d0c93b0f55 0x192436049a383d6 0x269e212851a934b))) (q (q (w 0xcd24d4c1eb0391 0x2c40d449ab8f1a 0x22c408b88fa935b 0x1d4638e8750935f) (w 0x12243bc87ef0fa5 0x9541a449b18522 0x26d622680189367 0x102a4dbc3b7068d)) (q (w 0x1dea4dcc1f507b6 0x14da3bdc2910e2a 0x24ac29149bb889a 0x26fe3538606937b) (w 0x120a4e0c5cf12a5 0x1ce24e1c481095a 0x20e43c147398e2a 0x22644718018938b)))) (q (q (q (w 0x271e3fc878891c7 0x21024e4c3df053d 0x26441fb499f933e 0x26d620c89b49397) (w 0xa124e6c3130511 0x5ba4e7c2190436 0x16f429949d18406 0x2756421880893a7)) (q (w 0x1b2437049d78ffe 0x275e4eb861693b3 0x273a077c0ef038d 0x1de414849cf8c9a) (w 0x7dc2e185f28ef3 0x190c12c828693b7 0x277e26c868493bb 0x125a4f0c2570691))) (q (q (w 0x17d426b85790966 0x61c2be49e38be6 0x279e495852493cb 0x255a4f4c5870339) (w 0x221a4abc8db111e 0x1a524f5c21b0692 0x27b632682890576 0x27be3268313050d)) (q (w 0xce24d0c9a107e5 0x20ea4f8c7210f1a 0x27d619389f392f6 0x3fc2c383a30daa) (w 0x27e6417883a93ef 0xcb44fdc9f30da9 0x27fe2c386d493fb 0x5ba500c599134d)))))) (q (q (q (q (q (w 0x74c1fb4a03811e 0x197c34b4a0585d2 0x282649d8834940f 0xcd2505c6ef11f9) (w 0x1b0c1df86d51412 0x28361df83349413 0x2322507c7ab07e5 0x41c00c4a118dfa)) (q (w 0x268419a4a13821e 0x25c441b4a15877e 0x1d9a50bc3f312e3 0x5da50cc7831072) (w 0x20bc3d74a1b821e 0x15ec2e94a1d8ed2 0x73c0e384d70af7 0x1b5438f883e943f))) (q (q (w 0x288e28184849443 0x27ec1924a25884a 0x28a61d18587144f 0x28ae1ca81df1429) (w 0x19dc24489751035 0x211c3f289bc92eb 0x1e443ca87190e3a 0x26f61df85ab066a)) (q (w 0x211c3f0c82f0fc1 0x1aa44ce8523145b 0x26f62d589bd0d46 0x1fd4517c82f0f89) (w 0x28ce2f2846b1463 0x1e46423882f0f21 0x11aa51ac6e1066a 0x1c2a3e2c7190f8a)))) (q (q (q (w 0x28de0028775105a 0x1b5251cc82f0ed1 0x1b5251dc717106e 0x28fe2f38a3d9286) (w 0x1812520c3190649 0x16ac2914a438d3e 0x291e18c8334948b 0x1c4a524c2250c0d)) (q (w 0x1fe43f247138e2a 0x9c23f2c7950e2b 0x1abc4344a4b844a 0x293e32f8694949b) (w 0x179a528c6c30da9 0xf2c20349439286 0x29562e786e494a7 0x148a52bc46f0d35))) (q (q (w 0xfca52cc7210fba 0x178252dc5e1131e 0xe142044987930e 0x297e50b86d494bb) (w 0xc9c530c99107e5 0x133c336849694c7 0x299620c869b0d2a 0x1782533c66d0d25)) (q (w 0xcf43734a69947a 0x1a6c15a869294d7 0x29be4b985e094db 0x1b92538ca6d053d) (w 0x19ba296c6c10a5a 0xa7a539c69314da 0x29d635788f914ca 0x23e414f8a67092d))))) (q (q (q (q (w 0x9e436086af08de 0x135c2e4845914ea 0xb6c13083e10dca 0x147402a821b0832) (w 0xb5413c826094cf 0x299e53386e694eb 0x159c14f846f14d9 0xf7c36086af11f2)) (q (w 0x299c12e86e7067a 0x186c10d85d50a3a 0x1abc4774a678c3a 0x1b942e788ee94db) (w 0x299e30e8a670d5e 0xfdc53bc9710da5 0xe5c50a4a79872e 0xce253dc31903ca))) (q (q (w 0xc642948a7d8fca 0x2a062d58a7f8252 0x1db43e4c7f90f91 0x2322542c46b1507) (w 0xd8445c88ab14f6 0xd7611d825706ba 0x1b4a3a2c71f0e89 0x1e1438c883b149e)) (q (w 0x7bc2048385064a 0xb5418c89f710ee 0xd4c13088b905b6 0x227c11286c30436) (w 0x293e2e385348f0b 0xbd442c850f08b2 0x197c2588a79092e 0x106434d8695099e)))) (q (q (q (w 0x23ba543c6c311f2 0x17942d185ab0a6a 0x1a4c38e84e30fee 0x29e41fb865f0f66) (w 0xe5c1a08a8705d2 0x1e14464836703ca 0x23cc361835d113e 0x1ab435d88ab11fa)) (q (w 0x186c02a86b10d5e 0xd765338a4d0c3a 0x1ebc03886330f89 0x138c23783f711ce) (w 0x10d434a869305d2 0x1c4319846a8e3b 0x1c5c27188e70f86 0xba441b869b14ae))) (q (q (w 0x1c7432f8a790da6 0x285238ec397086a 0x227c12b88b90632 0x8ec0f283970e3a) (w 0x1c76361861d0c36 0x103420583ad12bd 0xe9c203478583de 0x1e14182829f12be)) (q (w 0xc644fb887703de 0x86c12b82531172 0x21623e2c6c311f2 0x894137806b062e) (w 0x47c0b0426f85d2 0xf2c0f1806b068e 0xc3418b829f10b2 0x1dac38d874111f2))))))) (q (q (q (q (q (q (w 0x86c16a826104de 0x9be44f80550476 0x1c6e3198a8504e5 0x1a6c47384e300e2) (w 0x227c112826f14ae 0x187411d84350f8a 0x1ab4479871d1192 0x1abc36086b11156)) (q (w 0xd7435788fd0c36 0x12137ca67149a 0x26aa1aec70d0e16 0x249c0b1470b8e42) (w 0x1c761e983468e1b 0x19ba3e2c6ad1149 0x1fde34a869b0962 0x582493c1830395))) (q (q (w 0x1dec41149ab80d6 0x299e2718a0694af 0x1da2542c4a50da1 0x1c7c3b749239246) (w 0x1e5e38f87968edf 0x6a2543c3b70dbd 0x1c7c3c54a898306 0x1e2e51b82908e3f)) (q (w 0x11a23bac7750521 0x1f442444a3780e2 0x2a2e1d2829e8fa3 0x1724546c1850af9) (w 0x1e0c41c873c951f 0x2a4e40087c29523 0x1d043e3c8250f8d 0x58c49285e6952b)))) (q (q (q (w 0x2a6635186e0952f 0x1c1638387050009 0x1daa383c1810395 0x2a6e3a0876b904a) (w 0x149a54ec1d90bc1 0x47c2944a9f94fa 0x2a8e1f386ec9543 0x1cfa552c5c90dd9)) (q (w 0x2a9e3d7873f905e 0x295a53ac21b14e9 0x1b8416986770776 0x2a441944a578dba) (w 0x58a555c1631553 0xc6419c4aad80ce 0x1c6e112871a955f 0x582558c6a90a4d))) (q (q (w 0x582559c3f7154e 0x28843da4ab580e2 0x1b0c1df8a5e9443 0x2ae635688f2956f) (w 0xd1a505ca811415 0x4040b14a818d72 0x2af61db8a809577 0x2afe37788fd1252)) (q (w 0x179436982e914cd 0x1eac3f8883507ee 0x14a408f8abe94cf 0x299c39087dd1082) (w 0x7941cb86c30b56 0x1bf437788c911fa 0x8ec21a8a0b1172 0x22ac526861d0c36))))) (q (q (q (q (w 0x23ca390c26f0d62 0x1a5c35684e30e36 0x9ca38dc8e7086a 0x2af23eec2250c66) (w 0x1eb40b083f3023e 0x1b4c41b87170e7a 0x23241cb80710cbe 0x1bbc47e86c30dfa)) (q (w 0x1da43ee8ab89417 0xba41fb87af0e32 0x29ec45c8a0b0e36 0x232447e81e5072e) (w 0x8ec03886fd0dde 0x22ac526861d0c36 0x112c473826f0d62 0x23f238cc72111de))) (q (q (w 0x1bf437788c914f6 0x1c864d08a468e37 0x227c12b871b1171 0x8ec455826f0e32) (w 0x69a137c6b1149a 0x1abc13747198302 0x1c6e05380de84df 0xc9c3b4c6a30da9)) (q (w 0x1c5c3c188371343 0x1e0e1748a068e2f 0x20de3a189c7064d 0x1792056c0ad0359) (w 0x1cf24e3c52912e6 0x582505c19912d6 0xc3c06f4a67952a 0x2a5603887dc94f7)))) (q (q (q (w 0x43455ec18101e5 0x2b061f086ec957f 0x268641e87891341 0x36a561c98f0bcd) (w 0x210c3b24ac58102 0x69a3c6c78d158f 0xc645154ac9830a 0x98414987f69457)) (q (w 0x2b360f581709597 0x26f45084a139426 0x23bc47e84350476 0x28ac50849bd8d5e) (w 0x23f409e8a1310ee 0x15420c821b0476 0x26f435b86b90d5e 0x26f635788b904de))) (q (q (w 0x21dc2c381df14bd 0x23241db8a13072e 0x106435c86b70d5e 0x1ae436188fc8d73) (w 0x1abc09d8a8107a6 0x284e53083248d73 0x15410d86b91379 0x13a42ef46b984de)) (q (w 0x28ae0508ac4937b 0x3221d7c37f075d 0x6040e44a6185ba 0x2b3e17a83f6958b) (w 0x22aa35cc6ef0d71 0x2b4e3588ad18d5e 0xea454546b98d72 0xec414a83b49517)))))) (q (q (q (q (q (w 0x122c2678a728763 0x153c2b18459092a 0xd941dac6c10d5a 0x15420c821b04c2) (w 0x1ae4137861d0c36 0x10641ac83b495ab 0x9bc30e861b00aa 0x1ab43fb426f8d72)) (q (w 0x2b54149829b05aa 0x186c30e86b904de 0x29d43568aca84df 0x1584360835906ca) (w 0xa6e10d890b1236 0x158c37284d708b1 0xed620c86c10a5a 0xed41ac836504c1))) (q (q (w 0x86c14d86e705b6 0x2604193429b80aa 0x18742e186e4876b 0x23fc53f88ae8d73) (w 0x168c35c886d117a 0x1ac421a823b0dca 0x187452a861d04de 0x29c235cc61d14d6)) (q (w 0x241c16d821b07be 0x241c53f88bc920f 0x157443388ff115e 0x135c22c846108de) (w 0x1ac437386e50b46 0x8ec35c86c10a5a 0x186c02a8419086a 0x23f2237c26f0c3a)))) (q (q (q (w 0xa6c237852d8d5e 0xa6e30d861d04de 0x17b2237c41b0a35 0x1bec485461b899e) (w 0xfda30ec29b04de 0x187235cc39d03ae 0xd1a14dc29b0dde 0x219e1ac861d8276)) (q (w 0x1a52457c6a70c09 0x184a258c69b0962 0x38247fc5270d4a 0x142c23e4907817e) (w 0x20bc423491b8a8a 0x295605381ac9303 0x29ae20582b1080d 0x27e636989f91005))) (q (q (w 0x14c2538c5b90a61 0x5244714acb8b66 0xe9c1d6829e95ab 0x2b662e186e895af) (w 0x103256dc30d053d 0x47c2ba4add861a 0x14c02a83488aeb 0x2a4e549846895bf)) (q (w 0x2b8633986751361 0x1212571c6a50c2d 0x15744d24ae58a16 0x2ba631c86c095cf) (w 0x5d2575c2db04c5 0x2b7c5754aed8092 0x50c29b8349068e 0x2bbe37d86c095d7))))) (q (q (q (q (w 0x102c20683d115ad 0xa7c56b8a5295e3 0x294e578830d0602 0x2b72579c3011515) (w 0x20bc4014add8752 0x21064c488409007 0x257a4c0c9811019 0x2626203840d061a)) (q (w 0x17ca407c825101d 0x50c4f54af58b7a 0x16e42f94aeb95d6 0x165c2fa4af789f6) (w 0x17ba57dc50715f3 0x202257ec5b30b1e 0x19244734809958e 0x286e0448a1a958f))) (q (q (w 0x2bfe11d811f0691 0x5c2402c8251009 0x2ba2580c175005a 0x2c162b08b038df6) (w 0xd1a583c0bf05cd 0x2b6a584c3b7023e 0x101c20683cb07a2 0x2c2e21a862495b7)) (q (w 0xa7a586c25d0689 0x60c1c14b0f8796 0x2c4e29e85349623 0x189258ac183034d) (w 0x19ec3724b178096 0x2c6e25e80b49633 0x2a2a389c7130009 0x2c76206840b07a2)))) (q (q (q (w 0x38258fc0bf039d 0xf944e44b218176 0x27262fb861487cb 0x1ed2591c5bb0a69) (w 0xf941a347b58f6e 0x2c9e28880e2964b 0x185a01ac0350359 0x217a594c43b0bee)) (q (w 0xf541a34b2b85ea 0x7f44af840a965b 0x2036417880c965f 0xa6614982990765) (w 0x1b7a1d9c3d30685 0xedc374482f8d86 0x2cce09d89849663 0x2b6e58e8af315b5))) (q (q (w 0x2bce14f83e10dd1 0x1a12026c04d14c1 0x106422f46858cba 0x115e20c845688bf) (w 0x116222dc41908b5 0x105c21944598832 0x10c620b84308867 0x9824acc54512b1)) (q (w 0x86c13242618436 0x98e10d826284cb 0x19ba22ec41908b9 0x864119465b8cb6) (w 0x8de10c82368467 0x8d211cc2190471 0x19744ef42358432 0x19be37d8ae68cbb)))))))) (q (q (q (q (q (q (q (w 0x92a333c6530ccd 0x854127424b842a 0x85610a824c849f 0x1112126c40f0845) (w 0x195433c44238822 0x10862078420888b 0x17e233bc6550ced 0x84c11645f98cae)) (q (w 0x19e60a6899a845b 0x28aa4cdc07f13b9 0x18b459449dd83fe 0x28ae2a589ba93bf) (w 0x278a4f6c30913d9 0xa5c53249e3882e 0x15d60948574852f 0x2baa530c65515c1))) (q (q (w 0x84c4a34a658662 0x1c4638880048427 0x12384c7090009 0x1cb407540058e1e) (w 0x1c3e3b8829081d7 0xa42396c7730521 0x1e641bd42918eee 0x1dce3cd837a8ee3)) (q (w 0xdea3bbc79d06f5 0x1f34244437b8f3e 0x1e6e3e784888f33 0x12223cec7d30911) (w 0x1f5c25544898faa 0x15de3f485768957 0x1aaa2fcc7fd0bf1 0x20ac355479f9052)))) (q (q (q (w 0x3ae42180ea8d57 0x1dca3b8c8430ee1 0x20e425547739072 0x1e7e41c879e8957) (w 0x1d0a395c8250e55 0x1fe42bb47438ff2 0x1d4e3db87528aef 0x1c3a1bdc7b706f5)) (q (w 0x20c43cc470f9062 0x1c2641987088f33 0x1e6a396c8330e59 0x20b4398479b9066) (w 0x1d6641687588e63 0x1ee23afc82d0ebd 0x20b43df47b7905a 0x1640f80048f73))) (q (q (w 0x1c9a148c81f0521 0x1fbc39947278fde 0x1d363f7874c8e67 0x1eea3aac7ef0ea9) (w 0x1fbc3ed47bb8fde 0x1c463f787108f7f 0x1e9a3cec7ef0f39 0x1ea43b147a78f52)) (q (w 0x1cd63d487348ec7 0x6220bc4170031 0x123400c44198832 0x1ea644e8018891b) (w 0x623e6c8db0031 0x237400c47cf918a 0x1f5645a80188fa7 0x125a00cc8df0031))))) (q (q (q (q (w 0x222c24b4017802e 0x3600684968faf 0x1f5a009c013092d 0x85c2fc4497912a) (w 0x17e644287a8842f 0x1f3a3d4c88f0f99 0x22443e947cd9112 0x1f4e44387d48f9f)) (q (w 0xc9200cc8930031 0x1e2a3eac225137e 0x88c3ebc31d0636 0x1f523edc32d064e) (w 0x238a3eac9c51002 0x24640068013002e 0x4fc09a88e28fd3 0x21343cb83368fdf))) (q (q (w 0xa1415782388ff3 0x964321899b0ffb 0x145421e835c903f 0x12aa412c5250a52) (w 0x162420e809d09d6 0x13ec2f544ab8cc2 0xf6420548298b7e 0x20ae4e5832487b3)) (q (w 0x101c17f830b161d 0x9143c5482d881a 0xbfc14f4831847e 0x4841ae430b8616) (w 0x20e61db84029067 0x58a421c5a713b1 0x90c4e4488581fa 0x22260a380f2910f)))) (q (q (q (w 0xc2c42f488b8302 0x1cda449c8991232 0x178244ac131000a 0xc8419b489d92ee) (w 0x23160a7871c916b 0x230a46dc5cf0dd1 0x1fa246ec3d307b6 0x7b443a48df8b8a)) (q (w 0x90c30b485790ae 0x24c62238930928f 0x266e2e685c70fd1 0x1f324e5c0f70e21) (w 0x1f360068013002e 0x38a4ecc2410671 0x2c82570c0a1010a 0xf6c2044ae780f2))) (q (q (w 0x2c3e05380d895d7 0x14e2419c1251065 0x19643694539829a 0x19643684b1d8ca6) (w 0x26ee0a689ba9643 0x1b52594c5cd0a65 0xe461c88b358d8e 0x2b9e5708ae711c5)) (q (w 0x2cde0a3814d11c5 0x1b7a56ac15115a9 0x1ba259cc2c90596 0x7bc5754b3b87ce) (w 0x2baa59fc6f7167b 0x1c3c3be4aeb8dee 0x1e643ec477d85f2 0x14c2278c4f10fb3)))))) (q (q (q (q (q (w 0x1c4c3de4b418896 0x103c0148b438842 0x2d1e29f8534968b 0x1ba239cc7390911) (w 0xb2419a4b4987aa 0x2c863298b209697 0x2cd25a6c2a50db1 0x7e45754b4f8716)) (q (w 0x2d4e021861696a3 0x2d5616582c71391 0x2d5e26484cd0c25 0x1a6a5a9c04116a5) (w 0x53c1a54b598cf6 0x196432a86dc96b7 0xeec36586e08cb3 0x2d7e33d86ea96bb))) (q (q (w 0x11aa5b0c5f716a5 0x131c36e4b6380e2 0x1b4a5b2c5ad0bca 0xfca5b3c663054a) (w 0x13942354b698776 0x198c5218b6696d7 0x2db601382729487 0x1bb25a6c2a71699)) (q (w 0x14fc4ca4b6f8cf6 0x2dce3a1815c96e3 0x2dd60b18a9b04ed 0x2d92313c67b0c4d) (w 0x234c3e64b778d3e 0x234e40e86768f9b 0x1b7a5bcc5ad0dc1 0x13fc06f4b7b8d96)))) (q (q (q (w 0x11442704b7d8182 0x173406084ff0cfa 0x2e0611d834a96ff 0x23a25c1c0170831) (w 0x205c33348e98dee 0x208c33b4b858f3a 0x2e264928160970f 0x2e2e31d867b0c41)) (q (w 0x1de25b4c38b16d1 0x1f3a5c6c2eb05e2 0x240400b800d0026 0x24061e984048f9f) (w 0x28c62f28a3108d9 0x1b825c7c7b516d1 0x23ea5c8c7ab12aa 0x7b45734b938d6a))) (q (q (w 0xf263d183c895cf 0x14ea3d1c67b0c3d 0x54429b4b95829e 0x109423e4b97889a) (w 0x171402387e90a06 0x113449885310a6e 0x2e465c883f29733 0x2e6e1a5823b04e5)) (q (w 0x26c25cec84d0dc1 0x1ebc1f94b5d96ba 0x2a9c0b14b9f8e7e 0x2e8e4cf86e29743) (w 0x266c2994ba587ea 0x168c4744ba7966e 0x1bdc1e786e89753 0xc341e786e69757))))) (q (q (q (q (w 0x107c2344bad8dee 0x2ec61218272975f 0x2ece18b81f90811 0x18bc44384cb0c2d) (w 0x12c25dac2430bee 0x19ec5d6863b0cf6 0x173c4744bb78dee 0x2d025ddc91d1773)) (q (w 0x6d406e4b418a7e 0x140c3f441b581c6 0x7b406d4bbd89ee 0x124c06084ff0b3a) (w 0x285e50b8a508b3b 0x29a244ec89d1251 0x1bbc58c4bbf8d86 0x2f0e3cb88129783))) (q (q (w 0x297a5e2c3e90dd1 0xfca52fc587073a 0x169c3ce4a7794ee 0x169c3e84bc78b5a) (w 0x1c2c3b24bc98b5a 0x2f2e2e788fc8e17 0x5625e6c98f0bc1 0x53c4c24bcf8e86)) (q (w 0x2a6e54d816097a3 0x179a5e9c3db0809 0x161c2f04bd589da 0xc34180829e97af) (w 0x47c21a853a97b3 0x58c49285e497b7 0x111c2268b8297bb 0x1eac49d83369707)))) (q (q (q (w 0x1414214848497bf 0x25c64b883f697c3 0x2f8e22385cd0a61 0x2f964e184330901) (w 0x189430f82df04c1 0x2f860428be097cf 0x2fa603c850f0905 0x2fae241803108f5)) (q (w 0x2b825f6c43308f5 0x11c23e4ae183da 0x17844bb86dc97df 0x2fce36186dc97e3) (w 0x29ca5c9c6b11725 0x2a40d64bf58d02 0x2fe634186e697ef 0x2fee18180bf01bd))) (q (q (w 0x2ff634183e90dcd 0x17925ffc0bb01b1 0x132627284650992 0x180a600cb5507e9) (w 0x14c2601c41d0cc2 0x2d5c2f24c05886a 0xef4123833496af 0x30261248338980f)) (q (w 0x1de43ba87111066 0x131c26186129817 0x206c2224b5796ae 0x38401580de981b) (w 0x304625687e8981f 0x14c2609c2f307ed 0x18ec30f4c158b8a 0xa6c3104c178cf6))))))) (q (q (q (q (q (q (w 0x1b4a14dc6db0c3e 0x123c2cd4c19872e 0x1bf4360459b8b42 0x269260dc6490b43) (w 0x13bc2f24c1d8aae 0xac05a4c1f83c6 0x17ca015c0df01c2 0x308e2e08c2189ea)) (q (w 0x5c2612c4d708bd 0x19ec5d64c278286 0x1b5e33086d6975b 0x265a614c04b08b5) (w 0x2c5a615c549027a 0x1240b94b178092 0x25cc2924c2d8692 0x50c29a49738bc2))) (q (q (w 0x1b0c51d8844985f 0x28ee2c383a31252 0x1b02618c0bf038d 0x50c29b4c338dde) (w 0x14d426b845a986b 0x4e40ba4c378a6e 0x30ee03a81f31873 0x30f653486a112e5)) (q (w 0x1b6261fc6f71371 0x2b8c48f49439286 0x187c137862095c7 0x43c040816c9883) (w 0x197c27186989887 0x311e21d8528988b 0x3102624c05104c5 0x49c38946378c6e)))) (q (q (q (w 0x1f4424488250246 0x1b0435785669897 0x14a44bf8612989b 0x31464bf8616989f) (w 0x6621f2c3e50dd1 0x1bcc3744c5382f2 0x24cc4ea88fe98ab 0x315e3e0846a91ff)) (q (w 0x25ca62cc50b0d39 0x25ce2c085a50a26 0x2d361cd8b4d07ed 0x151462dc50b0be5) (w 0x317e094852698bb 0x1e22630c319064d 0x318e1938b7396e6 0x179a632c6af11b1))) (q (q (w 0x153c4a94c6783b2 0x31a60f2815c92a7 0x252a635c6fb0bd5 0x17aa636c5ab077e) (w 0x146a637c50b0a8a 0x17c2638c1190856 0x142c2f64c738a22 0x319663288e098eb)) (q (w 0x73a63bc4490c3d 0x150c4e04c79818e 0x186e2dc861a98f7 0x1baa63ec4fb0bd9) (w 0x276a63fc6810b7e 0x7d40b849db8dea 0x31e62e08c789903 0x1baa641c5c30dd5))))) (q (q (q (q (w 0x2fb2642c6810ba2 0x1bd456c4bed97d6 0x10542078a48990f 0x322e27e85f29913) (w 0x101a646c71f100d 0x135c29b4c8f83ea 0x7cc50144d78a6a 0x265e2a389969407)) (q (w 0x32460f9808d02d9 0xfca649c315050d 0xbd41fa4c9597be 0x112c31f89c2992f) (w 0x2676361899c9933 0x15841b186ff0d81 0x327610485f09937 0x2c8a64fc1fb0be5))) (q (q (w 0x14c29a4b23829a 0x114c2994ca18a62 0x14da651c14d08a7 0x14ea652c0510a96) (w 0x14429b4ca7829a 0x32ae28385f49953 0x1abc3568b1717c9 0x32b6003863f089e)) (q (w 0xa6e31c867b0535 0x582657c67b0dcd 0x16ac4ce4cb180da 0x32d64af84029967) (w 0x32de21984f70909 0x17c265cc5010bd9 0x16ec2f54cbb8b86 0x114e0a08452997b)))) (q (q (q (w 0x1b0265fc20f0be5 0xefc19b4cc18c96 0x327e2e18c9e9987 0x112c5f38ca50c49) (w 0x25e43714ca58c7e 0x331e05480e2998b 0x99c3284cc98a12 0x332e0ef83f28ca3)) (q (w 0xa12666c45b0a61 0x1f40ba4ccf84ae 0x4fc6164cd1827e 0x334e0fb8170985b) (w 0x5d266ac04b1869 0x61c0794cd78126 0x33661f3834a830f 0xfca1d9c11f0765))) (q (q (w 0x21423e4cdb872e 0x122c27d8bf4810b 0x253c19c4bf58dea 0x3400b87a899bb) (w 0x1ea266fc8f90026 0x1ea2084c1090226 0x692089c107021e 0x28d2670c5970152)) (q (w 0x1b0c50a8a090bb2 0x15bc2444ce3877e 0xf144d84ce5894e 0xb3c1254ce78786) (w 0x642125c6130c2e 0x253c19b4ce98702 0x33ae499893b0252 0xd0a676c37d053d)))))) (q (q (q (q (q (w 0x33be02683510276 0x7223ebc7d7064d 0xe8c4ff4ce999d2 0xe8436a49ff8d86) (w 0x4b44ec822c99e3 0x1de43ba87110eb2 0xc9415486d899e7 0x33d64a089c50742)) (q (w 0x33de1df85ab13cd 0x10ec4ef897f0a51 0x161c1ce8a6892ff 0x33ee12b834499f3) (w 0x3825cfcb9f02b9 0x149267ec511041a 0x1ac0b149999332 0x340666a817499ff))) (q (q (w 0x1492681c7970671 0x1e4436f4a7d94fa 0x2232683c3bf1a0b 0x16ac36e488d8d5e) (w 0x13bc2f34d098d86 0x32d60fa8cb49a17 0x1162686c1d502c5 0x2b62687c62109b2)) (q (w 0x15843604d11876e 0x11be07a846e9a27 0x5ba647c35f191d 0x13442fa4d158126) (w 0x130c3508a449a2f 0x28142fa44c396ca 0x20fc36a4a0598b2 0x4f45664d198d86)))) (q (q (q (w 0x346e2888af4959b 0x85a446c88d112d 0x45c0844217882a 0x20a637a88288213) (w 0x326244bc31716a1 0x81c6704b518a96 0x33863298ce49933 0x2fd2672c00f186d)) (q (w 0xd3456d4495892a 0x207e003881e869b 0x2e6252fc1df14bd 0xa8c5214adb8a7e) (w 0x1676245859c9487 0x25e04b80070131 0x207a04cc62f110d 0x12445db481f80fe))) (q (q (w 0x22a4048885e8923 0x22a403f88e28123 0x29262fb8a48910f 0x22341c783a10ef9) (w 0x223407e89ca9733 0x39c5a9878a81fb 0xca419282c906e2 0x1c7c523833904e2)) (q (w 0x90c18c87970ede 0xa94192478b911a 0x1dbc38f878b04e2 0x9c2152c2430632) (w 0x18bc5aa82d30e16 0x1c42385c0990486 0xce40148b5301ce 0x200449d83290c0e))))) (q (q (q (q (w 0xc643b38765138a 0x18bc11285f718ca 0xca23c5c88d0486 0xc6438f82a5003e) (w 0x129421042a598ca 0x181c302802308c6 0x1e2c13982a5100e 0x18bc30b87790f76)) (q (w 0xc6438585f70486 0x223404c8655044a 0x1b3428b86aa8e17 0x1f443db84208a2f) (w 0x2d0a355c4a50843 0xa9c38586ab0a2e 0x181c3028463094a 0x2ed463282a5100e))) (q (q (w 0xfc13880990caa 0x90c317861704e6 0xca201fc88d0bee 0x17413940998456) (w 0x1bd463942a5848a 0x24ec4998cdc88c7 0x145409185268a2f 0xba462246ab8876)) (q (w 0xca464686068d9b 0xdc41b983348f17 0x272e21d861286e7 0x4a40af4b438bee) (w 0x142c2a885ea96ab 0x3c003811c976b 0x2ede21d8526823b 0x2fd64ef8bc30671)))) (q (q (q (w 0xc8609583210671 0x5da4bfc11f12fd 0x2782622c555041e 0xe5c6714c7386aa) (w 0x345c2f74cdd8632 0x141c2cb85f099c7 0x304e0f08c129a2f 0xc645efcbdf07e1)) (q (w 0xaf46764d1d877e 0x26a40d281a705c2 0x10409742e18396 0x14d2097c337066a) (w 0x112c56549a9828e 0x216215808499db 0x347e36485af0db9 0x22342d785b11361))) (q (q (w 0x179424e85e09a43 0x295e4468a56893b 0x1f6a530c88d14c1 0x223441847db911a) (w 0x1c1644687049063 0x1c22002c88d0009 0x22343894709911a 0xd76446835c8e27)) (q (w 0x1de2388c88d0e21 0x22343bd4779911a 0x1dd644687748ef7 0x1cb2387c88d0e1d) (w 0x2234148472d911a 0x209644688248523 0x2d7244ac88d1129 0x22344d84b5d911a))))))))) (q (q (q (q (q (q (q (q (w 0x2e364468b8c9363 0x2d123bec88d0ef9 0x22344194b45911a 0x302e4468c0a9067) (w 0x339a625c88d1895 0x22343eb4ce7911a 0x22364468cf28faf 0x265a679c4e51361)) (q (w 0x150c4814d23829e 0x156c4354d2590e2 0xa1a2a0cd250a82 0x21a2692c07b04aa) (w 0x238a693c8ef0a9e 0x1222694c107021e 0x1d8410a4d2b893a 0x1c443bc4d2d8e22))) (q (q (w 0x19dc1ae881c9a5f 0x247c52284cb087a 0x13c417989b0903b 0x349e2a08d269a63) (w 0x34ce32780930511 0x1a5a69ac6850d2d 0x1c8a69bc2bb055e 0x1d6a039c0730e0a)) (q (w 0x1222391c22d0e22 0xee45c64d398e26 0x2f5a69dc3f307ee 0x34145234bd783be) (w 0x34161238675078a 0x6b269ec1490a69 0xca20d5c1ab0366 0xbc14041b3844a)))) (q (q (q (w 0x3fc43b402f850e 0x83c2a485f49a7f 0xb0415f81ac9a83 0x180e54986029a87) (w 0x1e663cc87eb0b15 0xc9419380270e45 0xafc15a84088e47 0xa4614883c88fd7)) (q (w 0xf2612c84550c49 0x2a4e2d485a50fa1 0x146a6a2c357068d 0x351e21581150ab2) (w 0x352618c8129066d 0x23e26a5c6391881 0x18d431048f98d5e 0x353e11282769a9b))) (q (q (w 0x108e3e887b90845 0xd223dcc455194d 0x3b40bb4ca78286 0x90c5234d5182ea) (w 0x1bce37986e69aa7 0xc941e182ab0e15 0x24ec4e283191aa6 0x2004302876513aa)) (q (w 0x18bc2fb82250ece 0xd1462483468557 0x311608a8c449893 0x17d26aac2ab04e1) (w 0x28641924d578422 0x3566112831904ee 0x14a26adc1290a2d 0x1dec5c34d5d8252))))) (q (q (q (q (w 0xd2c21a8aa0970f 0x357e28a879e9543 0x14926b0c10f02d9 0x42c0b84d638256) (w 0x359e2cf85ee9acb 0x309a576c05115d9 0x16542f84c2786a2 0xe1c1c9877a9ad3)) (q (w 0x2554495891e9ad7 0xcc0d34d6d9266 0x26441f84d6f8352 0x90c1128d549ae3) (w 0xc744184d558c5e 0x47c1a54d738636 0x10ec5714d75876e 0x41c0998c9095c7))) (q (q (w 0x2b661f38ad89923 0x9da6bbc13d0a65 0x30a40b74d7980e2 0x1546544d7b8a6e) (w 0x24cc4ea8ae29953 0x35f602a845a95c7 0x272247cc8f91231 0x1b8a48cca4b1012)) (q (w 0xefc636894f0ff2 0x2eda371c5ab0252 0x1a944e549c99266 0x211c3f0880d123e) (w 0x177a6bfc5ab1a12 0x1aa448f4d818b56 0x361608881709b07 0xfda5e6cbcd07ed)))) (q (q (q (w 0x253c3fc4d879742 0x4a44ce87f99296 0x894192494b877e 0xfdc50e82769b13) (w 0x3636027845a9b17 0x102a6c7c0671065 0x20cc3ba4d9187a6 0x35762d58d5c9b27)) (q (w 0x1df46cac31b0649 0x19cc36e4b999732 0x14f42f64d978b5a 0x290c6974d998b7a) (w 0x36662ca8d989b37 0x10ec28985af0a45 0x367e38788149b3b 0x2e326d0c8310c2d))) (q (q (w 0xbc413b4da38e22 0x1f642794da58442 0x2afe0a28abe8fb3 0x13a423684a30bcd) (w 0x2dee1dd8b7a9b4f 0x36a63ba824106b9 0x1c4a6d5c51506b9 0x336a6d6c123024e)) (q (w 0x161c54e4daf83ca 0x36c61a7840a953b 0x1d726d9c43d06b9 0x1de26dac2150e5a) (w 0x36c26dbc3c10776 0xc428d4db187a6 0x36ee037846a9b73 0x35826dec24315c5)))))) (q (q (q (q (q (w 0x16145ea4d61810e 0x36fe096835c97ab 0x291a6e0c3b90ee9 0x1852134c3f104d2) (w 0x1cda6e1c2cd05a6 0x3612097c12f000a 0x79c64b47378402 0x34562a68d14992f)) (q (w 0x16c429184cb17e5 0x37162e184629b0b 0x170c1f386f50dd5 0x198c3694dc78cf6) (w 0x9dc163824e9b93 0x165c3e6424f84e6 0x1b1c36947cd8b1e 0x37361df86de9b97))) (q (q (w 0x373e11283950659 0x37461c982290659 0x372a6e4c39b1b91 0xd44596438b8716) (w 0xf4410d829e965b 0x23e41a383490796 0x2db600f8b6c9b97 0x12226e9c75d049d)) (q (w 0xa9c13b4dd58d92 0xc6410f82129baf 0x2ec02b4213844a 0x1b2c1b886e080af) (w 0x1e8e31a87a29bb3 0x10dc21d879d042d 0x376e1a88170842f 0x13ca6cac38f1b29)))) (q (q (q (w 0xb4405c44f38f7e 0xcd41bb88268173 0xcd637c8cba85a3 0x316a197c35b065d) (w 0xe7c19643778abe 0x129433346f9843e 0x1efe33d8d4c894b 0x22d230cc2430c31)) (q (w 0x23e41e748278256 0xa7e47c829e879f 0x257a45ac8f913c5 0x23e43c2495f91f2) (w 0x1fde47c87f68f0b 0x2b5a4f1c8f91515 0x23e45394a8b91f2 0x2b5e47c8af094e7))) (q (q (w 0xd324c4c8f91311 0x23e4597434d91f2 0x2bce47c8af295e3 0x32592c8f91649) (w 0x23e4416400d91f2 0xc2e47c830a905b 0x5a009c8f90025 0x23e45d5401791f2)) (q (w 0x2eae47c8bd8965f 0x294a5d6c8f91759 0x23e45c14a5391f2 0xf9647c83e49707) (w 0x32d2170c8f905c1 0xc7c16848f991f2 0x2f660a5834285a3 0x1f4a65ac3bd0ef1))))) (q (q (q (q (w 0x21423e9c00d002e 0x215e42b81f903de 0x1a6a65dc3131b61 0x7f443d4d4d8ce2) (w 0xf42354db183de 0x3400b85f89bbb 0x377e5fe8af28bf3 0xa7a6f0c5f70c09)) (q (w 0x33a40e74de387d2 0x92a674c139018a 0x1a8c192424b96a6 0xe1c1c987789bcb) (w 0x37966f286d49bcf 0x37a60f581f710f5 0x37ae0f581f310a1 0x3626f6c11f1309))) (q (q (w 0x16c0b04def817e 0x1d5e3ab822c9be3 0x37ce1f183dd053d 0x1a6a6fac4d90dc9) (w 0x6041704df78d06 0x142c326869a9bf3 0xe4c11483249bf7 0x15d446e83469bfb)) (q (w 0x4c2fc4575823e 0x1f4e00987d28bf3 0x85246ec3cb053d 0xc844138dff859a) (w 0x37e60998df89c03 0x323c206830512bd 0x23761e888dc991f 0x660a2814b0031)))) (q (q (q (w 0x19da00ac0151bf1 0xaa41924df985a6 0x381627d85f09c07 0xa7a703c70114a5) (w 0xfc2704cdf3124e 0xc4c3c24b399672 0x21d2706c7011c17 0x7c4703487583e2)) (q (w 0xbc11c82809c0f 0x384627b86849c1f 0x334a709c2fb1515 0x5144714cd38276) (w 0x37cc1a34e158296 0x343e68786249c2f 0x15744c14e198c82 0x335e2b18cd69c37))) (q (q (w 0x3876099813911c5 0x1fa270fc67f0c41 0x79c6854e218b1e 0x31466288c5e9c47) (w 0x1fa262fc5110be9 0x17243f44e258b82 0x38a60f1885e9c4f 0x2bba295c9330a55)) (q (w 0x38ae2b08aef8c96 0x32da716c35d1525 0x1c11c4cb78916 0xa1414382af1c32) (w 0x163c2cb8016850b 0x1ff63fe8286855f 0x1fa2717c2cf0dbd 0x1f1c2354e31830a))))))) (q (q (q (q (q (q (w 0x38862cb8e209c67 0x38d633484270c11 0x38de2da85bf0fd1 0x1fda713c5d11c4d) (w 0x38e654583ad0d06 0x57a59cc3c11671 0x133c22f4e3b80be 0x188a71ec481090a)) (q (w 0x78442f4e3f8ce2 0x390e12b8e189c83 0xfda722cdf31a89 0x69a723c5e7131e) (w 0x136c23e41bf837e 0x367e6cf86669c93 0x1fa2493c3e1124d 0xf8c1a54e4b89f6))) (q (q (w 0x393e56c88c09c9b 0x3862728c5030d39 0x394e4f082570296 0x38aa5d0cba107e5) (w 0x157462d4e2b86ca 0x395640589de98b7 0x1b02729c3571ca5 0x2c5c1424e578c82)) (q (w 0x19041ab82571c86 0x390e0c281a4850b 0x219a142c6ad0509 0x384c3c24e5987ce) (w 0x396e17187f69c27 0x39761008a8b0819 0xa0272dc2931cb5 0xa1a72fc2190436)))) (q (q (q (w 0x398612b898b08e2 0x240632d82bf1201 0x34e622184411a71 0x398e0f885c318b5) (w 0x11a271fc4351c7d 0x38c40e54e658042 0xee41de8d2e9c63 0x399e18c8cc29a5f)) (q (w 0x32d2314c4590c51 0x37cc1a54cb58772 0x29761db8a5c9cd3 0x2692735c35713c1) (w 0x275401f49a58ac6 0x84e11182129cdb 0x39b2491c92304ed 0x181440387ff0ede))) (q (q (w 0x39b618c85f7044a 0x26aa168c93b05a1 0x78c67f49ab83c6 0x39be287869c99ff) (w 0x310237cc6f90fb5 0x19f43114e718ce2 0x39d610983289ce7 0x22de45e855d116d)) (q (w 0x2eaa73bca9102bd 0xa7a73cc4091622 0x18cc4864e7b8186 0x39fe03e88e29cfb) (w 0x2432740c0510c49 0x9447074e83844a 0x2a441964e0f869e 0x39ce2248e729d0b))))) (q (q (q (q (w 0x3a1e31c863b11d5 0x1fa2483c303120d 0x69c0d681850162 0x39fe0448e7e9d13) (w 0x378263bc67d18ed 0x267c54c4de18c5e 0x21ee0eb887a9533 0x368271fc23b1c7d)) (q (w 0x29826d0c31d0636 0x3a2e37086dd0776 0x378a746c3b710cd 0x10d44974de387c2) (w 0x3a466f981ce9d1f 0x5d2749c4e70bc9 0x3a5e1ac8e958276 0x58274cc7111bcd))) (q (q (w 0xc6c4d84e9b80ba 0x393612e8e4c9d3b 0x361e03881d71b0d 0x219a0bec57302f9) (w 0x87c1924e9f9be6 0x2a6654c8a629d43 0xc9a030c06104e9 0x9d618c83bf1ae2)) (q (w 0x18a2751c07511c5 0x30e06380c305ca 0x33b2063c1110225 0x150c61741138a8a) (w 0x18a63228e3485cb 0x2922617c63b1ce5 0xd946994a498c5e 0x34961aa8d2499db)))) (q (q (q (w 0x3662699c1fb1b89 0xd9466b4d9983e2 0x316e37d8c5a99af 0x398a63bc63b18ed) (w 0x10442114dc58df6 0x85e20a82168847 0x323a007c00f19d1 0x190c730441583ea)) (q (w 0x33a62088d38991f 0xb82061c2dd0185 0x18bc48c42dd83d6 0x15d6198857485c3) (w 0x39b248cc0031c01 0x89401f4d398c5e 0x380637b8e38807f 0x2d0a52bc65914ad))) (q (q (w 0x195c10b4b438c5a 0x3e249800e842f 0x105200ac1070029 0x1b6c2ba441586be) (w 0x2d560388b548aeb 0x38d60f0806d02c5 0xfa689c3651a25 0x385271cc9d50ed6)) (q (w 0x16dc7124e618142 0x37cc58f8e089c4b 0x140427a800c963f 0x398e5e1861689eb) (w 0x1cea736c1d702b9 0x6140e549f193e2 0x3a9611183289ce7 0xfca753c5bf1841)))))) (q (q (q (q (q (w 0x7944314a999532 0x1a9c54f486383be 0x5ba628c12918a2 0x13f42f84ea98102) (w 0x7c471285f09d57 0x24cc5858a449d5b 0x3abe101811c9617 0x239a758c6af0f51)) (q (w 0x8945554eb38d5e 0x57275ac0711557 0x2dcc19449499292 0x295a5b9c31d0246) (w 0x48c4a44b6596ca 0x24b40ae49498a2a 0xcb411587d6925b 0x36dc1f947d79ba2))) (q (q (w 0x13f627e85ec9d6f 0x3ae670b821b0691 0x3aee05081190359 0x170475ec0c1039d) (w 0x73c26880e09d7f 0xaec11c4ec18182 0xa7a761c281005e 0x116431142d785ae)) (q (w 0x38ce71987409d8b 0xfca763c99f07ed 0xe540eb8e6d1aea 0x19c455086229aeb) (w 0x1a8449586dd076e 0x255449985ab1616 0x262e20c898a9543 0xcfc6f9822f199d)))) (q (q (q (w 0x262e0a581451316 0x1de2585c2b7053d 0x1de21c4c3890732 0x26fa1c6c38d073e) (w 0xe661158099083e 0x34b21cfc31b064d 0x38fc4cc49bf8a2a 0x3b266ae85171c7f)) (q (w 0x238a38cc10d0e31 0xf144df4ecb821a 0x24cc67585170a4a 0xfda4dfc12918ca) (w 0xe4e1c9832d0546 0x4a449989551d91 0x1e5c5ce4ec98b56 0x149428a8e74973b))) (q (q (w 0x90463285ab0786 0x3b22766c3190672 0x1142944ecf8c72 0x104420985229da3) (w 0x209426588d29da7 0x24ba469c5291332 0x207276ac05f087a 0x144c68f88430782)) (q (w 0x20762d584e51896 0x3a6a6e9c7091ba5 0x49c76a4e9b824e 0x1494169892a9dab) (w 0x33da469c8d31332 0x87c446492b8252 0x3b444df488d844a 0x26fe49981290a2e))))) (q (q (q (q (w 0x104620884131489 0x399c636879113cd 0x234a209c5ab077e 0x32c2469c93312aa) (w 0xeec5c64c6d83c2 0x223267bc3f707e6 0x1492446cc650632 0x3b5e2d78ed18a26)) (q (w 0x3194382872f0209 0x358e28a8d628e5f 0x3b661e2823d148d 0x4a76dc0bb01b5) (w 0x276276ec4ad09a6 0x22bc6c449d9825a 0x11bc19648af844a 0x23741a3446f8faa))) (q (q (w 0x3b7e081871091bb 0x28641964ee181f6 0xe36770838c9433 0x36226b8cd711b11) (w 0x40c04c4ee18632 0xcb418e8b449dc7 0x5745488c60968b 0x76407f8c629dcb)) (q (w 0xc9a773c3190252 0x1cec4e28933129e 0x73a774c15d0e7a 0x2fc76081c70af6) (w 0x3bae09489aa9d83 0x3bb642f806d11d5 0x1dbc38f8b6d0365 0x89469c8de1100e)))) (q (q (q (w 0x34e612183190c5e 0x3624522c6a91489 0x201c3ff871f1266 0xd1c11d897e9ddf) (w 0x3b34675497f868a 0x1cec4e2893b1266 0x38cc0b14ceb8e7a 0x277c40487dc9c67)) (q (w 0x3a1674281629013 0x11aa766c39501fe 0x20dc6344a6794ce 0x20de18c839501fe) (w 0x2a7c19c86a51cc5 0x16ac6758b54953f 0x155c4c14c698252 0x31443548a9e99d7))) (q (q (w 0x3236646832c98a3 0x277a731c5b51631 0x107c3034ef18486 0x2bfc4ef4227844e) (w 0x10ec49989d50a52 0x3bce1ed8c8495ff 0x314277ac1291dc9 0x3146121843b0252)) (q (w 0x17aa076c0ed0235 0x352208dc5510a02 0x2aa45aa43b5876a 0x3bde67383369553) (w 0x3be60eb82251d99 0x73a628c63118a1 0x13942444efb809e 0x1e745c64efd89d2)))))))) (q (q (q (q (q (q (q (w 0xe261c48d3a9dff 0xef41fac2eb07e9 0xf041fa43898712 0x37c15e802a87eb) (w 0xaf6181829e8057 0x1212780c0f50659 0x102a781c559011e 0x1872782c20b06a2)) (q (w 0x2d143ea461d87a6 0x5b25a2c2251b12 0x1946d64f0780ea 0x221603288849e13) (w 0x1792785c0651575 0x130e4aa89330986 0x108a36ecdf90db9 0x10e29185250086))) (q (q (w 0x3b02211c1110a35 0x74c20543038606 0x3c3627484889bf3 0x36fa787c0270e5d) (w 0x2d0c4884dbf8256 0xb3c60649118caa 0x24445a189df0f36 0x1194011824c981b)) (q (w 0x1edc5494f1188d6 0x3e43894f139e22 0x3fc6ba4f158202 0x28de21d8a369aeb) (w 0x17c2211c5590845 0x4a47334f1783f6 0x3c6e0a5834a9e33 0x1dd43888dbf1811)))) (q (q (q (w 0x32604c3b9196a 0x2eba27bc4f70a06 0x4043884baf80ce 0x49c22185289e3b) (w 0x26064c089ca9e3f 0x1c421e5c3cb0705 0x3c6a07ec0fd155a 0x39c39749cb84be)) (q (w 0x6cc1c68d8881cf 0x245469c890e871b 0x174221892e955b 0xedc5074f1b824e) (w 0x2072507c97f15fe 0x20764998955044e 0x13bc03789230bc9 0x2d72491c1e705ea))) (q (q (w 0x284a364ca570d92 0xbc45c68db70636 0x25541fa86c89e43 0x1fc420e84370f6a) (w 0x17945188a330ff6 0x3622364c5ab0c66 0x77c1ca83f71322 0x1b2c1e186e09323)) (q (w 0x1cb41c383248d97 0x854696875d0456 0x209c19b812d1bfa 0xc643cb871f148e) (w 0xa5e14b829e842b 0xf541c3c6f7195d 0x32be10385f09463 0x34b622586430c49))))) (q (q (q (q (w 0x245c791c6af11ed 0x3c9e29e85309e4b 0x3ca62a284470a61 0x2c4a64ec7011939) (w 0xd4c38e4f2b829e 0x187a796c14f0e3b 0xd4c2d04f2f8c7e 0x161c1d18a688b43)) (q (w 0x34da799c1d91e63 0xa4c24585030d0a 0x36a611e8da89a6f 0xd743e885830e5d) (w 0x2234192472f98ca 0x3cd618c87970e3e 0x27a27ec5c109f9 0xc3c14f409f8952))) (q (q (w 0x3040e48cfd0702 0x83427d89071d7e 0x12a63808cba8703 0x239a65dc9ff11e1) (w 0x15f400b4d0b9a16 0x32dc0dd81b10f52 0x24c639822f1a6e 0x158c67686ad19ae)) (q (w 0x161c41e898d1a16 0xc242cd8d2513fe 0x23c40c986db0c96 0x77c447813b1c8a) (w 0x28ec45541b191e2 0x7ac4d988770212 0x4ec1ab8e9702e6 0x79c2f241bb8b56)))) (q (q (q (w 0x1c743f888c90b37 0x239c42c84ef1ada 0x16ac0dd8093011a 0x6ee09d8c7311ea) (w 0x24c03d8ce50f51 0x173422d4cb7810e 0x6c41a34cd78a6e 0x232442c88771156)) (q (w 0x7cc0f589b30212 0x32dc74b817312c2 0x23c41ab81bb11de 0xedc715813b18e6) (w 0x4ec4c2886711fa 0x192c619410986ae 0x14bc56f84588363 0x188431283490cfa))) (q (q (w 0x36a441983388377 0x14be18c80f90202 0x188430f805504c1 0x26ce1d28baa84c3) (w 0x2b7656e898915e2 0x58a56fcca108b5 0x1b44734af1807a 0xb1c13b4c3390b2)) (q (w 0x31ce11280710fba 0x308265bc5b91e51 0x116a610c5450b72 0x322a676c4cf0026) (w 0x141c6a04c8b8b72 0x2e260388b889a17 0x105a547c591151d 0x362a692c1510292)))))) (q (q (q (q (q (w 0x35060f282f10736 0x362e5a68b4f0ee9 0x1efa5efccb517bd 0x381a3dfc7a300aa) (w 0xe847504e9786a2 0x3ca617784f09d43 0x346a79bc4190a61 0x1bf41a64d1b83f6)) (q (w 0x3ce614d88fc869b 0xe540ef85ab1531 0x1c7472c88c911fa 0x5542b08d2711e2) (w 0xd1c1db86b11156 0x2c0c65d4f3b86b2 0x23f46e7871f107e 0x22ac38e8e591192))) (q (q (w 0x23cc4f0889f0d62 0x21dc1ac8f3b0d5a 0xd641a4825f018e 0xd2212fc13b01ea) (w 0x297c43b4cbb84ba 0x219c0b883b703d6 0x97c2d088c90276 0x23c479c86c30c72)) (q (w 0x1f72433c359160a 0x37ac3b7816d00b2 0x342452f8923109a 0x8ec1db82250c66) (w 0x6ec1a388f30ce2 0x18e412f86ad1882 0x349c2d589690d86 0x158c4f0889f02aa)))) (q (q (q (w 0xd6458288f110ce 0x97e79c86b11156 0xd1c43b83b71475 0x1bf446e830d1cba) (w 0x223c65d825f1192 0x349c2d586b11156 0x23c479c815510ce 0x97e09d8359160a)) (q (w 0x23f2433c4ef1465 0x360a46ec5ab1666 0x1e044238d890fc2 0x396447e8d6d1252) (w 0x3a3435888ab072e 0x2372491c25f11ea 0x248c55c48dd86b2 0x29ac74f492391ba))) (q (q (w 0x232437e81f507a6 0x248e1ac888f1246 0x23d4519862d1571 0x7cc0714a6b84be) (w 0x216404682890572 0x23ca582c4e309de 0x16457f82890462 0x10ec2f28a6b0fe2)) (q (w 0x2c1446e825f11ea 0xd64491889f0c96 0x21dc648885894d7 0x391257fc1df03ce) (w 0x35843d44b05911e 0x74c0ef8aff10ee 0x2bfc1848a6a95ff 0x4ec1a48255160a))))) (q (q (q (q (w 0x248e491889f06b2 0x4ec491871d1191 0x30b47578aec9247 0xd1c1a482db04c6) (w 0x29ae1ac85611c56 0x4240f58cd104c5 0xedc16d8a3b10ee 0x1bbc540834911fa)) (q (w 0x239c4b48ac70d82 0xd640aa88dd1246 0x4ec53588f11156 0x299246ec6b104be) (w 0x349c477825f06b2 0x349c084815511ba 0x313a084c15511ba 0x89c6b9425f8ce2))) (q (q (w 0x1e043ff8da51b12 0x237631685f70eca 0x3032491c6f115b1 0x27546018bb70ae2) (w 0x1cec26288011266 0x24bc0b08a670e7a 0x10ec31685f70c16 0x299635888aa8ae3)) (q (w 0x29ae1048a8b080d 0x6c256cc29b11e9 0x11842b3889f06ae 0xd12576c1090a3a) (w 0x47c2b84aff86a6 0x42443488d90696 0x2bfc46481e50db6 0x1c4404823b07ce)))) (q (q (q (w 0x2b6435888ab15da 0x424434892311e2 0x3bbc40e4ad991e6 0x28cc27485f711ba) (w 0x1c449781230c5a 0x20240f285ab0876 0x283c1ab889f00e2 0x23dc46c81e5072e)) (q (w 0x20762d5810910d2 0x23241a983d312fd 0x23cc35888ab103a 0x207656c88fd0b56) (w 0xb4c1b88c031361 0x362475086a50a26 0x14944cc86e1086e 0x24cc4aa8529129e))) (q (q (w 0x1d9c3b289c51002 0xd1c11d811f0fba 0x23641a983d3068a 0x1ac445585ab11ee) (w 0x42443480710d86 0x36dc5d243718c66 0x31043ce86711e42 0x1b2431c858109ca)) (q (w 0xe5c6a0894514d2 0x8941b888c903ca 0x1b0c44f80710c66 0x236435888ab050a) (w 0x21a428e846111ee 0x207447a85ab0212 0xa1656c88fd11e6 0x2fca1b8c1e1159d))))))) (q (q (q (q (q (q (w 0x1a4c2f886710b46 0x7c41b888590a22 0x22bc528865f0afe 0x20044a089550f62) (w 0x1d9c3b2876b138a 0x200c45746c9872e 0x306441f883b0e3e 0x2164288869d0cbe)) (q (w 0x1b2413b82e905ea 0x1bec1cb86c3044a 0x1b2643488ab0c72 0x21a43648ef910ed) (w 0x28643ee46c99156 0x21dc11d80ff0746 0x18e47038b030376 0x89436488c906a6))) (q (q (w 0x118444786b11156 0x21a40388ad911fa 0x18cc14288f10212 0x19c436646c991e6) (w 0x2d0c13b8b631bc2 0x27543b587c7100a 0xe8c19687810f0e 0x18cc038822501fe)) (q (w 0x7f41a646cd8876 0x223c43b86cd1156 0x1b2447a886911e6 0x42414288f10dfe) (w 0x23c444783531c0e 0x3674244434d850a 0x2d0c20e87130ce6 0x275452482270d56)))) (q (q (q (w 0x1d9c3b288011266 0x3a6220ec5f70c66 0x24cc6c486ab8d56 0x201c3ff8d730e3e) (w 0x18cc3018de1083e 0x914112843b0bee 0x180e0388809047e 0x1c5446e82270d55)) (q (w 0x202c40889d51002 0x197c34c86711686 0xbd442c85110c06 0x10746d2827705d2) (w 0x2024122823f0df6 0x1c447b88d9044a 0x232453285f70c66 0x23cc36488f5069a))) (q (q (w 0x2b6447e810910d2 0x333a113c28511e2 0x12a211fc3570c82 0x25743cc424583fa) (w 0x14a45db85af0b62 0x250438a8c0314a2 0x202c408871f1002 0x10ec31685f71026)) (q (w 0xc246f9434d872e 0x277c11d8345005e 0x236412288c9069a 0x424434888f11ee) (w 0xbe47a835711e2 0x1ea220ec11f0c96 0x23f4479841d0296 0x89c44f828515b2))))) (q (q (q (q (w 0x118472986b11156 0x1076113889f0a3a 0xd2412a802f0f51 0x3382017c3570c96) (w 0x306452889290b62 0x250442487130953 0x1ea4405880f0036 0xedc11d825513be)) (q (w 0xd1c1a486c3072e 0xd5c46c82451192 0x23d40178123024e 0x21a4479841d1cd6) (w 0x23c456c88fd0212 0x22ac113889f050a 0xe5c254402f8d62 0x203c4a088490d86))) (q (q (w 0xedc11d89df1016 0x1c741a383491192 0x23cc1ab88d9028a 0x89c44f8ad911fa) (w 0x107601786b11156 0x2eba254c51d1ca5 0x36b412588110f92 0x1d8c21d862d0bee)) (q (w 0xd3412288c88c07 0x91647888f711b2 0x277c11d81450691 0x23d420e8603048a) (w 0x1ac4455802f0952 0xa14113889f06ae 0xcc446c8ad911fa 0x23cc230810910d2)))) (q (q (q (w 0x89e2a38aee805f 0x91624584ad1a69 0x2eda142c3190769 0x1cec4e2893312ba) (w 0xd3607f8e6d0e7a 0x18921dac64b1399 0x1076448844b0436 0x223a254c3131cbd)) (q (w 0x2f0c77846038d5e 0x180c44c46ab9aa6 0x86c0088d0e8c07 0x1b2625387988023) (w 0xb9220ec63b0839 0x1b362a1814319ae 0xda23b1c5971971 0x100a3ccc1711a2a))) (q (q (w 0x1abc4714803862e 0x21264f989fe903b 0x22ae1b186fd1981 0x14ea457c5a31809) (w 0x133c22d48dd88b6 0xd8c37e89a4899f 0x25fe6c78162929f 0x1e1a4e6c4370a51)) (q (w 0x283e18c87811c72 0x286637f83611c35 0x2c4a532c5950a35 0x12bc2f74ad98b76) (w 0x2bbe2c685ee95db 0xd2a57fc14f19b1 0x2c7a582c14f07a6 0x4f44e94ba5829e)))))) (q (q (q (q (q (w 0x173c29d49d38a92 0xc641cb8c94980b 0x29962aa8a64981b 0x3e2e081f7001d) (w 0x3282616c5b91941 0x1bd458c4c918b66 0x149e35085269973 0x32ee38085111aad)) (q (w 0x3002384c0f90e11 0x3a9a600c5f71b86 0x163c47e8cdf0de2 0x1bc62ae85970b2a) (w 0x2fb203cc0791db5 0x3792224c63f0892 0x1da46c44cc19282 0x2b3a3b4c9c51282))) (q (q (w 0x27146604acf83ce 0x17dc3178b569983 0x3e41128b72999f 0x335e2c489b099a3) (w 0x179a687ca9b04ed 0x3b3268ac4e90b0a 0x90c5574d3583ae 0x2aa618c8aa8955f)) (q (w 0x81407184d501b1 0x2904548816089ab 0xbfc5454d578252 0x284e1cb8a129ac3) (w 0x2b0e2778ac3159d 0x35ce121843b153d 0x271a6c1c2f31969 0x5826c7c5a909ca)))) (q (q (q (w 0x27c602f824913e2 0x382a6d2c71f1481 0x13742994dc386c2 0x1c45d844dd89b2) (w 0x17c02081609763 0x382e7408be69bcb 0x2a6e0388a9b0fb9 0x386e2cc85910019)) (q (w 0x32aa538c45114e1 0xe8c1964cab8b26 0xe3c6d44e3981fe 0x49c6f882f69c8b) (w 0x1de439687110efe 0x394e1fb83f30592 0x17b272cc2c90521 0x6040d24e5f8aa2))) (q (q (w 0x560f580149cd7 0xebe0d283af0359 0xfda740c49b0499 0x3402746c39d03b6) (w 0x16cc29a4d0186a2 0x31ae27d8c6a9d33 0x17dc524824313ad 0x107c50749d78c5e)) (q (w 0x275e18c8d8913ae 0x15a532c11114c9 0x2ec50f8ec105aa 0x287e2ca8e5e85ab) (w 0xc640eb80ff14c5 0x267426686de9cbf 0x3ec02089550e5e 0x32542c487ab004e))))) (q (q (q (q (w 0x2adc1f98a1314c6 0x397c3618319142a 0x373a397c39d077e 0x1bd45ac4a1581ea) (w 0x1ba419f85349cbf 0x3a7e3368e50867f 0x325dfc5ab177d 0x17925c1cb83088e)) (q (w 0x43c0b74b899712 0x317e1068c5e9d4f 0x22427c8e4913b9 0xb8e171829e89f3) (w 0x2fea30acb810c29 0x51c79b4b818a12 0x395a724c535029a 0xafc1714e5786c2))) (q (q (w 0xb8e1be869d0d36 0x1a4e34983010d09 0x177a757c3171b21 0x2a2c2044a3d947a) (w 0x3b3618f8da89d83 0xf6610083d91cb9 0x22c2777c54b1305 0x1a4c34e48b195a2)) (q (w 0x2b4637e8ae88d27 0x2efa574c14f0a69 0x19fc3fb4f37870a 0x24a279dca8b075a) (w 0x19fc31b47f98ff2 0x3cf60c281cc8c6f 0x3cfe4c483011515 0x1fe27a0c78503de)))) (q (q (q (w 0x20b27a1c5ab0252 0x29d2416cad71ac2 0x29d630f862100aa 0xcdc19d82a11d99) (w 0x1b0256bc3b712be 0x30526b0c55d0c7e 0x17c1ae4ecd95be 0x1acc2184f4580ce)) (q (w 0x10c628d84ad08ea 0x11d60a781ef0395 0x11663d187bf08b1 0xaa256c9211361) (w 0xae17f81f9017e 0x327a3d1c13d1405 0x2bc25f47bf8a1a 0x1b827a3c4291243))) (q (q (w 0x1d476d46dd8dba 0x2e960f68ba49e93 0x3d2e2d684e50bbd 0x1a5c34e86f70d09) (w 0x3d3e22a85369e9b 0x19cc48f8dab0fa1 0x4546dc4dab8b56 0x10d42d18a329b73)) (q (w 0x38a7a8c5370a6a 0x2742105c20b062e 0x7ec2f649d18222 0x26c41cd83c69ea7) (w 0x1b845f982d31bb2 0x1e963ce87a50d86 0x2a326ecc7011955 0x20cc3e84a8d8b22)))))))))) (q (q (q (q (q (q (q (w 0x390e2c88e429eab 0x37a658c1e31961 0x2a2c5444f578176 0x2d7a17fc2ff0616) (w 0xefc64b430b8dee 0x2d7e3618f309513 0x16c46db84a70f39 0x2fcc36f86d30daa)) (q (w 0x1c7c4aa883f1a3e 0x1c2264bc6c30f02 0x4f44b047098202 0x130e2d584c29a3f) (w 0xac61be82b105ad 0x135c29b84731851 0x1e6282807885af 0x60c1a5804d038d))) (q (q (w 0x21ac07f887888e7 0x77c67c4505915a 0x144c5b08daa90d7 0x181c48f8529083e) (w 0x20043f0880d1806 0x17dc2d58845108e 0x181e3168d7f0876 0x144c6d5841f1cc9)) (q (w 0x2d0c2948c030082 0x181c31689df123e 0x211440085ab0876 0x211c4068a2f0fc2) (w 0x182c4b489110bee 0x181e423880d18ca 0x22b604683651925 0x3864003807b0ff9)))) (q (q (q (w 0x19042b1854f0d62 0x24460a789e08ffb 0x14a429186a50495 0x12fa125c9d51266) (w 0x35e2352c42f014a 0xbd47464a1d943a 0x42c08a88e296c3 0xb2424f89b09853)) (q (w 0x2d3c1fb83f30db2 0x8446454b4f969a 0x324e07f8d0c9917 0x33e6245848f0ba5) (w 0x22164428e9b06b9 0x32ba09cc1391e0d 0x81c2314caf8a22 0x17942c08cf288c7))) (q (q (w 0xce2679c49d0bc2 0x1192686c3371bfe 0x1e742638667083e 0x37741ae4dab8caa) (w 0x14544d88dab098e 0x2fcc29485230a26 0x1dec3ba8d211032 0x34864aa89330ef2)) (q (w 0x36ae49482d317e5 0x37762c685930fd1 0x27a6ffc6f71de5 0x16f4795409f855a) (w 0x254e2e38952855b 0x46a70cc1fb1d7d 0xd841da411b8b26 0x27462aa89d0876b))))) (q (q (q (q (w 0x28da456c64b1159 0xac41714a378c62 0x4fe09f8d008563 0x2e1a171c3d308e9) (w 0xc6401f44758caa 0x2c7e0f68b1e807f 0x2b725c3c2931c1d 0x12d41224add8e02)) (q (w 0x11262458448848b 0x2ec2680c4371b1d 0x81417f4bb18c62 0x2096769882485ff) (w 0xe025b9c0f916e5 0xa3c79443818b82 0x35ce3188d72851f 0x1e626bdc4d71af5))) (q (q (w 0x4944f847998a9a 0x2b0e0f38ac293e3 0x34c25a2c9c51689 0x2c846c5428f851e) (w 0x1e9632c87a49a63 0x269a590cb21169d 0x6241e54b4f821a 0x83c1bb41899516)) (q (w 0x36c42f843778e02 0x17b21e5c5d50e02 0x362e2ea855f1bd2 0x304a6c7c6f51cc5) (w 0x170c65c4de98736 0x383e5d68e5e9973 0x208c24485af0db9 0x15bc36a4dd59baa)))) (q (q (q (w 0x19b425f4e5f8d8a 0x2d2c13840b18162 0x256e1d1895a84e3 0x6a203cc0a900f1) (w 0x7c3c541a9814e 0x29041398a0f0046 0x17dc18c82430556 0xd4c529401f844a)) (q (w 0x16f45768af48f17 0x2d2e2dc8c6a95db 0x11a62358e8108d1 0x31ae2e481eb1ce5) (w 0x1e22577c5b715dd 0x12bc2f94bcf979e 0x2b7c2984e638bde 0x262c1ab8cfa95bf))) (q (q (w 0x353a0a9c00902a6 0x224753498b8c66 0x11ec2598bec99f7 0x6cc080803e9a9f) (w 0x203c3b5878f138a 0x39ce19c8e658f26 0x31c238ec11f0e39 0x163c2be4e818b2a)) (q (w 0x18444cc4ea7830a 0x1e5c3da82688c23 0x1e8e2a687a284d3 0x6ea170c24305c1) (w 0x130a75fc257191e 0x3b4e39d87450ff6 0x3bce189835f0815 0x3022783c67b1881)))))) (q (q (q (q (q (w 0xd8c4c44c09980e 0x17243744f298dfa 0x1bf470984149e57 0x2d6637b8b58882b) (w 0x4e223ec4f708f9 0x1c4386413983e6 0x57478481628e1b 0x3c2628589da9c27)) (q (w 0x12f616084bd0cb5 0xc2a798c5ab1b55 0x1bd45da4f5987b6 0x2dae21b8b6a976b) (w 0xcda7adc5ab1295 0x2ac649d89331562 0xaf27aec42f0a35 0x7c457c42bd861e))) (q (q (w 0x3d7e2de85ea95f3 0x2d744d88b8f1099 0xbc44b88dc896bb 0x2634261439b8736) (w 0x391a4b8c7ab0f66 0x2e3e0ef839d0b0e 0x391e2d28513130d 0x3d1476a85d714cd)) (q (w 0x29ea7b0cdad0e26 0x15ec0e34a7b814e 0x319e2c38c668af7 0x36ea7b1c4e50bc9) (w 0x43c7544dbb89de 0x177c24f86d09d53 0xef4387449f8b0a 0x3d966ff84588e1f)))) (q (q (q (w 0x2c6a7b3c58112e9 0x49471d42c18582 0x170c0f88a1e9637 0x363626d8d8c9c77) (w 0x102a24bc4971705 0x26ce37e84071366 0x9c27b4c6c31451 0x9c611e87970ede)) (q (w 0x22c22dfc5bf1c09 0x18ec70749e393c6 0x1c7c6304e058a16 0x128c54248bb9176) (w 0x32446168012950b 0x383e0148420985b 0xda2583c67f160d 0x3dae0b78171011a))) (q (q (w 0x41441383bd1b81 0x8b43ad87590e66 0x79c1f9422d804e 0x2a2c17f8dee8e67) (w 0x1d6e2c88ac88eb3 0x7b40d08c311515 0x1c7c1348a408343 0xf5e1eb8a8a84d3)) (q (w 0x3d722e5c5cb11bd 0x5047a748278b26 0x16ac6c2804291bf 0x2b262d186e88087) (w 0x30e2618cf3f0f09 0x253c7594c3980fa 0x112c1a98be6929f 0x286431f8cad1ac2))))) (q (q (q (q (w 0x3bba6b0c55d0dfe 0x1ac3be4d8586c2 0xed416d8b0a9b83 0xdf4158847913de) (w 0x12a44c1840b081a 0x192437e83610626 0x33140f1885886fb 0x27bc2d588ee93df)) (q (w 0xf6c47e49ef876e 0xafc34a867113de 0xac4271850f12be 0x3074324840b081a) (w 0xac660d854b0dfa 0x21dc2d581e316bd 0x22e215fc8ef10b2 0x312447a867105c2))) (q (q (w 0x1ab414d86f311e6 0xe9c15f88fd113e 0x2eac18b83cd080e 0xdf415882e90602) (w 0x306c2a586fd183a 0xac637e8c1d111e 0x145c764824311e9 0x367a15fc5ab0252)) (q (w 0x1b4c24f8ea11b12 0xafc41a87810fe2 0xb1436187f90786 0xe1477388771516) (w 0x4a418c888f11ee 0x21621d3c8ef0b56 0xedc39d8bb31356 0x16ac09487f9057e)))) (q (q (q (w 0xf361218e72857f 0xafe47783a7057d 0x216419c893d1dd5 0x102447a83170486) (w 0xf6c09486fd1e0e 0xc641be889f0c92 0x2a2c2878df6874f 0x256c4d5887710b2)) (q (w 0x1e3c3ca89c50e86 0x3c1c47a82430672 0xafc47e83a707fe 0x227c45c83190252) (w 0x192437e888f11de 0xe9e158835306fa 0x26ac13b8ea11731 0x9de3a2876f0e3e))) (q (q (w 0xe9a203c65f1cdd 0x37021d3cad30d5e 0x194c1538ed906e6 0xaac732801f04e6) (w 0x8943178d391aaa 0x23cc1b9c2430632 0x236a379c8b907d6 0x39946a948db8dfa)) (q (w 0xf6c46d493d8632 0x1abc37988fd13df 0x23d415883530d5a 0xac41a98ca50d5e) (w 0xe9c357889f06fa 0x3cea158cad306fa 0x2a44649437d87fe 0x20cc5e443a792b6))))))) (q (q (q (q (w 0xac61588eb28de7 0x1abc47a8ca511dd 0x2e66357889e9617 0x312675089f319e1) (w 0xac64a782b11499 0x22d4612804b15c9 0x353c62d8f390a16 0x192428585f50d5a)) (q (w 0x22d42dd88fc916b 0x22d637e88f118b6 0x239c45a855d11e1 0x23c245ac2b10d5e) (w 0x1bf41a98c1d0cde 0x17d42c988b8983b 0x370461187d29b83 0x142c62d85f50af2))) (q (q (w 0x307437e88bd116e 0x308c66f47d38562 0x1bf428585f50af2 0x22de3578c5b0aba) (w 0x3fc0ea8bcf12b5 0x16418b885910ee 0x12cc25c8ae50d3a 0x4a445b85930b2e)) (q (w 0x142c2fa83190c92 0xe0a259c55d0dfa 0x216c3a881d518a6 0xc5c1ff8bab0f12) (w 0x1a741d1895b07f6 0x165c25c88790a0a 0x15fc33786490646 0x157437e850b0bea)))) (q (q (q (w 0x308c3e743ff9122 0x15e418c84b307fe 0x157437e850b0bea 0x12e424b43ff98b6) (w 0x35843578d4f0d26 0x15e41ff8c210d5a 0x15742858c5b0bea 0xffe32486db0dfa)) (q (w 0xffc24bc6af11e1 0x2b4c1588a4d0fa6 0xac675988b5129e 0x23f21ffc1fd11e1) (w 0xac41ff88b9057e 0xafe75986490dfa 0x23f47028f0711e1 0xffe324888f11ea))) (q (q (w 0x8144788eeb10b1 0x1e044ad88770412 0xafa259c3190e76 0xce412183ff0db6) (w 0xc6409484b31276 0x22e41588eb311de 0xdcc46d88fc857f 0x306c1fe88f307d6)) (q (w 0x22e428e8b0b0a96 0x1ab41588eb3057e 0x7bc43b42bf913e 0x1cf44e28e3907fb) (w 0xffe11281d302ba 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(7,1013423726082072711),(8,1044962121505898659),(9,119860593524871),(10,999920074092650643),(11,119860593524883),(12,1008906931979452512),(15,314468205850280745918492221481),(21,62871669760841434258440337),(23,9187505485982911357001),(26,66497856797758229383905413),(31,886454532439467932373360123908),(33,520008283728142271108881156262292670218312),(38,113260906021007),(43,7305658333200229924999),(48,89464347903039054343880711),(57,178283314408939000453610389508),(60,7564070381717485133959),(66,65289853509024612403519621),(72,1117003217700716560),(75,900812294652559497),(76,11363649242107861958661),(79,1207024624592855044),(86,66497856833787026402869381),(88,8117504253867792375965),(92,1216014784571498502),(97,1040449175089963151),(99,86321931657350),(115,1033125767164584837124),(117,124824616366432827151122451),(118,6641530511650326749316),(119,7010483406423381401742),(126,8215069157966257656968425051930630),(132,136903426236569),(137,1040455223679312073),(141,9445746397715535339721),(142,954862087519248519),(151,51509329287318229683920247373133037572),(156,828746454008995975),(159,65289927228437014676447367),(169,338959789750898980033278638524391283015813),(190,1270067325613342747),(195,986374640124461203),(196,66195809909387146512580765),(208,477902286114187410320435323021),(212,66497856833787026402918545),(213,8228238752157111845004),(216,1148554808674156713),(217,11363649242107862130708),(218,7674638251220450508936),(221,70126220910801628597510310),(223,66497967581805463070761108),(261,7674714813513627435144),(265,421971238626495623837783361260723659489286),(266,4828255632155160073100154185134072239816556584),(267,30226798351064124178899015),(275,1121520016703291561),(278,3456759802112935742742340370331298469932892181),(281,810742502202318980),(282,1026919682631073957),(283,1026919682362613892),(284,1026919682631049348),(287,9187518980837935972488),(290,76775349870719781284741294),(293,8377363106487111451337596602859560),(294,1459221259950268420),(295,6004321182859828938078344638955526),(303,591766774650192435390859231254),(304,8781695141205104771240),(305,1035923583082487942),(306,1035927981531652230),(308,130868618329269356340879401),(311,1121523314164293729),(312,130870057143776410199203876),(314,38385793119740276307787796),(315,39553070141336665173678466475316842681606927990792),(322,26296424243129542303227924),(327,17614096561584327188257083269163991089),(328,38085074311363111413989420),(331,5192886188119268683924570050511010),(332,103915929854108),(333,17114800359),(335,102266259734690),(338,89464348038143194538647559),(341,89767428043307229095829545),(342,123709488275639),(343,1013431426018943123),(344,136902150979656),(350,102266460979345),(351,616558219753821912193900650521),(352,130302598029444),(360,15237452002731508555814),(362,42207532655818064186526375102639046791),(363,8597218685024631701641),(366,549711874340239876355876110484),(368,33249260523575288963399721),(369,8191322748762079862938),(370,999917329071923353),(383,66498041319243261519470732),(385,5152286701149666038394332898271368),(389,1148544913472233662),(400,1396163716931960851),(407,7121289988698641997972),(410,9408852908468268966048),(415,77380661294731738014490807),(422,255041944922882352690147565590),(430,1787965337157812228),(440,11806208974137992618001),(441,314467903544872230031234244633),(443,1013431975439507609),(444,155039394127890),(445,130870721258093759498174490),(446,5192871332536934712319140265476253),(448,68009715035036669172654216),(451,140203236270270),(452,1000352269719158940293994381341),(453,208914457567291),(454,51177428023221085351112044226535464966),(456,208913383776285),(457,96725429056282854917668884),(460,881506399096678753204311326725),(461,4501460453284643151904),(463,1387141674538803220),(467,1955580067739177459720),(471,544751652366511396798814388364),(472,105565801316508),(473,869295895434543127),(474,1121502421430075528),(484,1044962121572753543),(485,8302034753246813757468),(486,255046175499114172394724597782),(487,1148524020670759074),(491,869299744127860893),(492,633902376256387104909458383001),(498,9445881505702342918306),(506,11806488200064071442464),(510,116561185873948),(511,4300348729492309007167963862843412),(515,9445777911365571321965),(520,1540300898059345987),(521,38386973832963681350492182),(522,75262753542978369054023833),(523,887298196832829572),(524,896305396087570564),(526,127007083225174),(528,262470492037476336092465086468),(529,8117526769666905841817),(536,66498890031626076663390340),(537,1026937276964839556),(546,1648386740299874350),(548,616563963442890313427863593161),(553,8191327264457945718919),(555,1035945575865450695),(556,9408879935014238273736),(557,1035941177416278150),(558,1035945575462789254),(559,1035945575865442438),(561,9408852909568585605265),(564,812186592599971412728172576772),(567,567642167764628043597491691458048284762148),(569,510088727061914898414886371472),(570,4095636594410358423596),(574,65894427067769522454855813),(580,15053020595190753755202),(582,923326993851793540),(584,9408879921819226218658),(586,1148545463630962895),(587,16711942240),(590,1585320401457225760),(591,14021110830164813267021),(594,1639370194458026028),(596,1044941228771451043),(597,15385039463372227321873),(598,3813571725788089097428966604677465285943738412),(600,1153052362061488304),(606,15906668685),(609,124834577955048838641868832),(612,871608923411475773052359835680),(615,1035942826683719814),(618,62569032400989367489888392),(619,118761685901462),(622,1076479072627450006),(632,262470492148165809933201719312),(633,14942295089804420415504),(634,1013429776953188485),(635,119860794826885),(636,534852666298923245296348700805),(638,8302025743848468381841),(651,15237433991081509568534),(659,1540298698364862486),(661,15237433991083321770006),(662,17047691390),(663,540419908405385789073630399235132445892629),(668,999917878962102407),(672,119311306506264),(696,20937430271891785886033951411335774216),(698,77075810226458299862294551),(699,129661795582611912733114394),(701,5152286703870634715870868393869454),(717,12986944728737795022865),(718,8265136754348713410696),(720,1121523865061171383),(735,9445881507354093674656),(741,1148554259388358860),(764,981897982156013608),(769,163),(771,948327659004252305221149712408),(776,7748727257969004527485739950465046),(778,886422498856947903115492647010),(780,108202919607636518030991401),(781,68010194893611054185111712),(782,106115221610649),(787,1148545463832068262),(788,125907840344228),(795,1121523316177625185),(808,9150634525732254580777),(812,210015244607582),(813,130307430383788),(814,1144045712428294318),(819,1639370194458083372),(823,136904298799288),(827,1648378493358686254),(828,1148536666665328775),(834,1144045712428351662),(841,633902075611568394063201288385),(850,71334740884036637108084869),(853,255046176679795871702692831273),(860,1441187618107924505),(868,269902968640626434001976442908),(869,1720444882952609847),(870,69521167687169556727668870),(875,14020074990705310277692),(878,115465919361883271307444302),(881,38387453493357689371549721),(888,75263934301249864729862270),(889,21103644608692608973194863281422131204),(892,51177427936563469212387985891740778502),(898,1751936540138848260),(899,8191210140627708854419),(900,14499438108649850052614),(901,886396201694690895436865437737),(902,240188780772654411993527296020),(903,117571946960034927953240108),(904,1823994134176776196),(905,1842008532686258180),(906,3514711),(907,1878051626175340564),(908,8117526762517664342163),(909,62870636653085369849487502),(910,136902151168023),(911,3547445),(912,19647332235249081842450464),(913,51177306242105847302383458256748167174),(915,3318029),(917,3481873),(918,1769972931565568044),(919,38387305775272318627741725),(920,3252501),(921,11806353092076257116177),(922,3350805),(923,65289853441461269392728214),(924,10293760624173689438274),(927,3449113),(929,3514649),(930,3547417),(931,3219739),(934,3318043),(935,2629917),(936,3514653),(937,3547421),(938,3318049),(939,14315123785353289572356),(940,4462608014786254092587878518456456),(941,8080633274370245238932),(943,3252519),(945,68010268680581851062206621),(948,15385039471617692311593),(949,3481897),(951,3547433),(952,124826092160020613624643610),(953,126035017979635242799349786),(954,1783483730447679532),(955,126941712344346214680379418),(956,1819512527466643500),(957,1842030525603495980),(958,32038895664264827462058000),(961,1071984268622536753),(962,9445602261634255175837),(965,77380439803180318807294109),(966,2548009),(968,3137847),(971,3547447),(972,41210429085107108116649118971953594516),(973,14499618272979467206722),(974,14942340130748496445506),(975,1878068121400131634),(977,968384431072116881),(978,7748194933777994114737284500135990),(979,3350847),(980,116558031536260),(986,3547457),(987,3252549),(988,127008492937351),(989,3318085),(991,9445881507353825190033),(994,136900472766504),(995,3481929),(996,3514697),(998,8302030241949530955840),(999,981902380337037398),(1000,14610298737421724516418),(1002,126034354072493372836585513),(1003,51177428023221085793878941840464576518),(1004,262472305868950137102397882384),(1005,51177427936563469212387987541813526534),(1006,89464237222577360865640456),(1008,3449175),(1010,2810167),(1012,136354073264332),(1013,9445800424966601416864),(1015,1116993323170717828),(1019,9445804950009255690412),(1020,4685896380920115945494),(1022,616563963442894801631710593177),(1024,3416421),(1025,7121298999747529670801),(1026,3481957),(1028,255046176679795866753950859272),(1030,3449191),(1031,3481959),(1038,117107787350148),(1039,69823878703367138647023751),(1042,119998505593084561550655492),(1043,8302007727800557142149),(1044,1148541614803321039),(1045,19647258416744840498020384),(1046,633883637574137173534135525521),(1047,210015244632126),(1048,2150190453584585897409895756611588),(1049,14647012062339038109700),(1051,29318849450111458238210070),(1052,7121289990348714803263),(1056,3137845),(1057,1720444883154198590),(1060,1391682110355841053),(1067,88514981232656),(1073,702645111263600673),(1075,257520848090801439051752808456),(1077,549492487161913373),(1082,1013415480079679516),(1085,8264843959344669401113),(1090,8052809885368284702762095335383058),(1091,9150490364358582894632),(1092,118207835963539),(1093,118208037290131),(1094,421967749017621098016838501415330152333316),(1097,1116998822943662096),(1098,25994340335139282386731012),(1099,140200686092433),(1101,101715093749800),(1102,4685909895569302077472),(1105,534845713204365852970920181800),(1109,1121515067424448665),(1110,1121489227089125521),(1111,118761684983879),(1112,1474612),(1117,130874115999449571058425876),(1122,118210453504183),(1129,8376949633909195151592244694401028),(1134,69521425950597087591841926),(1135,1040450275608043655),(1137,136349240836228),(1140,17114579137),(1148,58337607600936672474448025),(1151,124825649627337670324174870),(1152,633896937381561005577713672368),(1155,936844940499099784),(1160,1040449723772100777),(1164,93702598165064096694992915),(1165,8302003217603390636168),(1167,12618036868861838114889),(1168,71334740861516989099909253),(1169,140204444491959),(1170,2892057),(1171,9408839379524223475862),(1172,210015244501054),(1173,945889557857517472536567668761),(1174,28412966809682178847457300),(1175,28412966809682178847457288),(1176,1148536666665377993),(1177,3383639),(1178,2810185),(1179,255044061059611549399232200712),(1180,31133308234815862091358230),(1181,3383607),(1182,31133566376633007601950745),(1183,18740379584583234373206036),(1184,3416445),(1185,3984933619668022165536),(1186,4501460470880117825568),(1187,108202698242201285109932073),(1188,3468379716618840866835),(1189,4685896380920317272089),(1190,9150274186628532019249),(1191,136902150922312),(1192,1396149973036736534),(1193,136903896260761),(1194,3383679),(1195,116558501437572),(1196,1013428127551529110),(1197,1387137825643929625),(1198,11363568183911840456729),(1199,106115691282594),(1200,7969862735735947444360),(1201,13208364209916567396422),(1202,119309897105472),(1203,14563876936),(1204,14563213336),(1205,3416349),(1206,2892061),(1207,136350247157824),(1208,11843381705806361255968),(1209,436899197472735254),(1210,274854729019115366590001463342),(1211,3137889),(1212,1724931989905735712),(1213,3449141),(1214,140202229817494),(1215,8052809881137044397161287738646548),(1216,115758705980227952252215369),(1217,9445854480807251869865),(1218,140200082071702),(1219,29319919527919614859722784),(1220,9445602263833815302304),(1221,89464237222577361335427080),(1222,3514721),(1223,2892097),(1224,250093206785087918140614320157),(1225,15827743316089871400992),(1226,1040450275608436886),(1227,136904298913942),(1228,115465033918161135642271766),(1229,136354408882380),(1230,1720444882952658999),(1231,3137857),(1232,1927591222076416020),(1233,7010469897823791005838),(1234,1153058407294894233),(1235,8117540287063462060180),(1236,122060287959187),(1237,10330613552982870114321),(1238,66498484090646673965162650),(1239,136349710721076),(1240,262470492037476332793191841836),(1241,75262753570008214430564512),(1242,7933005284632488460420),(1243,101167351906367),(1244,9445881489759491457177),(1245,118761685852295),(1246,12986944728738600427593),(1247,8376949633909195151582347344945156),(1248,140202229817497),(1249,8560262140434176327816),(1250,3416373),(1251,29319919505397767626555414),(1252,15237474523479968129046),(1253,127006345191559),(1254,12617996332616364138518),(1255,905324691513958536),(1256,8301994186211859808392),(1257,123709488152729),(1258,3383655),(1259,255046176163273525740431646761),(1260,11437373169107428777991),(1261,1148541614534819993),(1262,7674552683927042113669),(1263,13208332683068834390054),(1264,1040432681274646678),(1265,869298643609600052),(1266,999920078253432979),(1267,115465033918152339079282710),(1268,85837312131222542831747084),(1269,101166009729078),(1270,77380034010840044710207624),(1271,140204444410049),(1272,31132533327436932286980103),(1273,3121461),(1274,1715904446934171668),(1275,4501442432289399349273),(1276,196271013724220),(1277,169882734526524),(1278,4501419918139754577940),(1279,1711437683899146269),(1280,7969952819276588228756),(1281,7969898747490334834833),(1282,435603969741889489191269949444902269493308),(1283,1071984268623085677),(1284,38386789266441003673731110),(1285,84930433299070833855250452),(1286,11437553318590417354790),(1287,93393320049403090404974596),(1288,141303956013120),(1289,2398355981899552555040),(1290,93092785694959711948185629),(1291,4685887361626233339936),(1292,1121520015763841193),(1293,65289410679057909577621637),(1294,97020134275630486685777945),(1295,68010268667072701447536797),(1296,176479804293180),(1297,8560262140434176311432),(1298,8560262144832491298952),(1299,4501419918139754692644),(1300,4501442432289399406621),(1301,1121514518205350023),(1302,3137879),(1303,3449161),(1304,140203236270263),(1305,257520848090832965900962103304),(1306,38387896201690914952200230),(1307,99135717629532080812924953),(1308,3449129),(1309,4685909895567288737821),(1310,4501442454832206708796),(1311,4501442453731889610784),(1312,1387141674270367780),(1313,14021128834667986165805),(1314,12618144956902162350131),(1315,1396149973036736550),(1316,13134545706772720951337),(1317,89464348029142593159110694),(1318,16711352344),(1319,120411020517526),(1320,208915732856892),(1321,77378373727311666691178653),(1322,66497856833787026402869393),(1323,945824577910268267328631742508),(1324,1860038328989663302),(1325,29319919527907518889558048),(1326,9445602257235134111805),(1327,549492485215731741),(1328,314470321470415540720478142508),(1329,19647332235247982129446932),(1330,1013427027301343385),(1331,257515709381291294091886379016),(1332,4501442454832206544928),(1333,633893309312767021187264168093),(1334,16711860310),(1335,1544788004811014176),(1336,1040455223477985487),(1337,9445804950009255952588),(1338,8781695141205306163377),(1339,4501491978483175751712),(1340,4501491978482571673632),(1341,7674624745370176069774),(1342,28412966863738020437475350),(1343,28412966809694825110355993),(1344,1157562006184059030),(1345,2695465),(1346,208915397189701),(1347,1720480069539807342),(1348,96718751479049957876768785),(1349,869298643609600157),(1350,122060489269405),(1351,140202431127709),(1352,2531609),(1353,119687567288493311217205314),(1354,89464237222577360865640473),(1355,29319845686869884097691656),(1356,314465182133603519358027694100),(1357,250085952787394322802864758806),(1358,1585320401456832537),(1359,257522661221262924919569956886),(1360,1022608598670481767612419940439),(1361,140203706269879),(1362,140203706245310),(1363,2629913),(1364,215423631761244696245591810068),(1365,250079908047615781915729231880),(1366,628943061603883831368224251945),(1367,11437445226701668032534),(1368,15237402456538739040278),(1369,19647258394216945212899336),(1370,10330505466592283009046),(1371,4685887361626099081248),(1372,16711843940),(1373,10330415389651463372805),(1374,86321730322579),(1375,117110270566547),(1376,140203706269883),(1377,29319845655362830996938769),(1378,8191075030989150511246),(1379,136904835760200),(1380,140754602672223),(1381,1013430327178879174),(1382,7969961814928018055316),(1383,11806353092076122742801),(1384,1121523315305357496),(1385,2039860),(1386,1117010917370028164),(1387,421982206481703364699185269469637918212100),(1388,1148541614467752086),(1389,9408956488511255027847),(1390,8301904129064598519968),(1391,8486502191785355886792),(1392,7674750854955835465861),(1393,124825428261900238379884582),(1394,8560302678878136598664),(1395,74961075566961964667256977),(1396,122060287959223),(1397,1148524020469465248),(1398,9445746394417134674080),(1399,9445746396066469290144),(1400,10330320810210863775751),(1401,9445881505701738938530),(1402,9445746394417134698656),(1403,9445746394417134690464),(1404,9445746394416664912029),(1405,9445746394416463216797),(1406,77379554476576516559077533),(1407,140202162446502),(1408,7969822190145161576581),(1409,1121523315909525688),(1410,118210453495974),(1411,8523251542751781896337),(1412,101167351193623),(1414,1040435979876753583),(1415,53199119357155448965939336),(1416,104466222637213),(1417,1013431976379195542),(1418,8117414171977224265876),(1419,127558852092039),(1420,140754603008222),(1421,10330505474288394600455),(1422,25502244924),(1423,67102135271651103778979985),(1424,63144820398664843545641655221726183456),(1425,1148541614534877319),(1426,9408668240540165488790),(1427,8301827554674377588872),(1428,972895730905170070),(1429,1116971876787560489),(1430,1148524020133732502),(1431,1148539963723579554),(1432,140754602934335),(1433,140200082071705),(1434,208913383784507),(1435,136353871487108),(1436,115464222261428487545389103),(1437,140754602934455),(1438,9445881489759759892637),(1439,1148524020469465245),(1440,1040453574143418569),(1441,13208364209366677250121),(1442,8458022326779099100543935393898502),(1443,999917329072070806),(1444,1153061707239137463),(1445,9187491979584291397839),(1446,14020966698481915109408),(1447,66498890031623881197068435),(1448,9187518998432538239112),(1449,13208337187768711176199),(1450,84628017435285879810891796),(1451,886471457437845056170932953120),(1452,9408884439712974512304),(1453,118210252169382),(1454,172881056573550245101896349177195809570848),(1455,4685909895566684586013),(1456,1441187617638162449),(1457,99135754491495030974652441),(1458,63477776521383864298703544457057632288),(1459,1711434935388479533),(1460,1441221704109482016),(1461,99135754568063921825587208),(1462,10920940888539839766533),(1463,140203236507838),(1464,1040449725718405270),(1465,3209972179399069605907),(1466,257506036793989633953746812936),(1467,115465402853036562720612384),(1468,14093884496543492988990),(1469,1720444884026400827),(1470,932341890627543180),(1471,127008023109777),(1472,923334141616988300),(1473,8043748802220925706402),(1474,269902968788186869195566759980),(1475,574473094121401951567706710185),(1476,240188780329932554224498057238),(1477,140203236335782),(1478,14905446628855839596585),(1479,436893148682518557),(1480,38387896201692564689485856),(1481,181),(1482,122060220711095),(1483,972895730502393991),(1484,16711483432),(1485,732917933985560745725237952520),(1486,1400689311288639550),(1487,19647332235236435579551764),(1488,19647332235236435579535368),(1489,1445725306757038142),(1490,67103315912816914985099409),(1491,9150557956290641444996),(1492,17114341471),(1493,106115355779234),(1494,1148544911525945506),(1495,99135754586070623149301765),(1496,89464311009554755215458329),(1497,1153027620231151761),(1498,9408852909568586064073),(1499,12618036865013211799574),(1500,17114521793),(1501,136353871831166),(1502,136354073288905),(1503,4685909894469454888992),(1504,140204444541150),(1505,2941239),(1506,140754602934447),(1507,122408425186410819356295234),(1508,119688342092277903713206338),(1509,122609976639614),(1510,29319919527907518755242016),(1512,140202162454711),(1513,9445881489759759958192),(1514,1585320400316006417),(1515,1585320401457127453),(1516,855785096552431751),(1517,122060219670551),(1518,29319919473846178935898120),(1519,8194355942810861777645007886712854),(1520,8560262140434175893637),(1521,118761685901513),(1522,574473094970082794893887996036),(1523,8560329690579020873862),(1524,8560262138234951311495),(1525,8560262142083443769477),(1526,574473094970082798742581878982),(1527,65289669010057028514799751),(1528,38387896273767753061204000),(1529,210015244632158),(1530,255046176679795867854066466838),(1531,66498484090639526938181777),(1532,140754602672303),(1533,936844940499099788),(1534,17181958319),(1535,6493974569610130817159),(1536,886461786031288140784654999584),(1537,13134550210374361784393),(1538,140202162569366),(1539,11437445232199360462895),(1540,3456759802611396243640586916833859183545827332),(1541,3456759802610970293228846808983953707041439748),(1542,2398355982999265476630),(1543,7674638256168252850309),(1544,1117012568382750917),(1545,11806208974138261053457),(1546,1148538315999994054),(1547,140203236335814),(1548,1711434935858372661),(1551,12986944728737324933137),(1554,1035950524204638342),(1555,65289927228437014676447380),(1556,1117009815845118086),(1557,15101255833),(1558,1013428677844238471),(1559,127007486189734),(1560,9445602261633315635357),(1561,954873081829203977),(1562,972895730301067417),(1563,8486475169636828758150),(1564,7969898764533436194951),(1565,972878684850626695),(1566,29319919527919613383016470),(1567,1148524020201029785),(1568,1121527164670107745),(1569,55616491367525793297211525),(1570,68009936535594184767242373),(1571,12618036868861838041110),(1572,4501419914291262627881),(1573,465523892125557326400555437718122614956036),(1574,633900564306683885593407455384),(1575,272378244514564324466885181462),(1576,3800421132487614603289),(1578,1148554809076883646),(1579,15200585535083281694728),(1580,9445795942809799827632),(1582,9445746397715669524640),(1583,9445746396616224612497),(1584,1387141674270367764),(1585,18135842874288826065534996),(1586,67),(1587,1585320400517308441),(1588,21103644608690191010825628886476464148),(1589,9408825870374407446678),(1590,10330505479785952755729),(1591,9445746397716005183689),(1592,8117540287063193264261),(1593,732891939054826197901163962393),(1594,8302034753247350694048),(1595,15503843529),(1596,8301967182757513920662),(1597,140202162692249),(1598,8302034753247350743200),(1599,1153061707440578750),(1600,7969862735735947444372),(1601,1153061708313141438),(1602,140754602811582),(1603,17114603710),(1604,13134550210372281212969),(1605,77379554463065167384551569),(1606,1607818055877165076),(1607,69823472874997517238272169),(1608,1013430327178879111),(1609,10330415388002196004872),(1610,19647332235249081641074710),(1611,6267579037547715788584909581811756),(1612,8301958157414907936913),(1613,1121523865665151129),(1614,8302034753246813757597),(1615,9445881507353825247377),(1616,122060287959175),(1617,999917878962151559),(1618,9187518998432269648040),(1619,968375087236694169),(1620,118761685573767),(1621,9445746394417000456352),(1622,1121523315305422983),(1623,9445746397716004708497),(1624,10330613570575056158737),(1625,14093884482798926438455),(1626,14905446628856175190060),(1627,123709488226505),(1628,17114652897),(1629,1013430876934512785),(1630,77380661308244735987212496),(1631,77379554490087314971697305),(1632,1878051626175340580),(1633,11437553318590417354774),(1634,38387453493361538668937248),(1635,62871706577752443885592712),(1636,7563957791726800871560),(1637,11806353092076257116189),(1638,69521425955105635424600198),(1639,886471457400942560273295024160),(1640,30528586917451534510006291),(1641,8302007711856162185364),(1642,7969961814377993674887),(1643,2150165702038093076343659325390877),(1644,140200014823574),(1645,1441187619047645216),(1646,4685909879623900373030),(1647,119860996194508),(1648,15053034108739421585474),(1649,9445746396616225054880),(1650,8486475169636828758163),(1651,2576128490155799620174094440783916),(1652,262474421489161483201370275844),(1653,9445854479157984428201),(1654,8486484173537817460935),(1655,62266801009150399167463567),(1656,1711434934784532525),(1657,58488181990143065556479070402932736032),(1658,1878051625705553965),(1659,1000352270494106844473351020576),(1660,1144037465621446861),(1661,65289410570969868984828037),(1662,8301827550826086908040),(1663,10330613552982870097937),(1664,3579060206902842753046),(1665,1950088878576943126),(1666,4686022490505305563183),(1667,11474446838077608960055),(1668,1720444884026662999),(1669,77379554481079565759815833),(1670,767611684168060962188527058950),(1671,257506036793989633953746829320),(1672,140754602958911),(1673,9445854489604955381913),(1674,1585320400316342304),(1675,9445746397714998100125),(1676,237503035179068),(1677,1153045214162247825),(1678,38385793119740276307787798),(1679,7969961819877632319624),(1680,309073252423254391814554184356967377116581897896837164),(1681,136904298913975),(1682,7932987261437885997188),(1683,136903760986136),(1684,1116979029519540358),(1685,8276094660117651752209828521984032),(1686,1040449724912836774),(1687,2150098845719631841347876782391300),(1688,119697677108546770211029024),(1689,140202833838225),(1690,2398315440155648008200),(1691,76775349870719781553152165),(1692,3984960646211910934569),(1693,1000352269719158943043713048608),(1694,999917878961954963),(1695,954848886466486293),(1696,257520847020764166044382339080),(1697,8744747577974843482260),(1698,1121500773102198934),(1699,990909029500002437),(1700,11437373172956055117849),(1701,136905171460193),(1702,1153049061915754607),(1704,7969822190145161552008),(1705,11437445230550093045801),(1706,38387195256937462955900969),(1707,215419702752330945951726510088),(1708,257522055762161382530610438152),(1709,15237433991081509568537),(1710,103367843486942513972305945),(1711,15385134050510213890067),(1713,1540282755446136851),(1714,65289853400915678338400403),(1715,5192853998655932791576338931908764),(1716,77379554490085665703985309),(1717,15089914069593136472110),(1718,124826276812127629019258942),(1719,8117414157133615939717),(1720,250083535267882063511752671273),(1721,31133049917338539434254358),(1722,792366256702272364231193239577),(1723,999917878962077849),(1724,89464347903039054343864345),(1725,569517707998534876020811677844),(1726,1035941177416278183),(1727,38387453524891685003911241),(1728,12987079838376689066064),(1729,122105418783589787157012497),(1730,9445854480257496129705),(1731,180758892994059742028555821076),(1732,11363649245956354228265),(1733,68010268698597898839072796),(1734,126457260597391),(1735,140203236532443),(1736,9445602261634725052576),(1737,2150098843603716468584700197396484),(1738,169328750534692),(1739,14093884496543895789647),(1740,1013428127954239645),(1741,4237626167425694378096510758657176719948038148),(1742,12618144960200965808201),(1743,32947139744644019507281964),(1744,3991977687542609296293890848427492571015880708),(1745,2150098845719447346883892655210500),(1746,1950091627691679780),(1747,871608923411475771952847912968),(1748,2150098843603716459575852614696964),(1749,210015244501039),(1750,15089828501747556081668),(1751,11806353092076257058841),(1752,106113677393948),(1753,119989097659022580941733892),(1754,262474118076930293647676858374),(1755,14905541226988472623148),(1756,8117540287059971874949),(1757,99135754568056224639950865),(1758,1022569908321486752808014635049),(1759,14647106643980540108804),(1761,9445854468160720486557),(1762,1148554809278275741),(1763,140203236532407),(1764,1711434935388610605),(1765,869295895434592406),(1766,14093884496544365289527),(1767,93091014645392451370721300),(1768,11363649248705133256724),(1769,402911604467305548626650698080924291088388),(1770,8276168942867201505423600160178242),(1771,89464532510089730620424200),(1772,8302007727800557510816),(1773,65289115526649130328965268),(1774,1117016417478811854),(1775,1153061707238965410),(1776,13134568225872583925796),(1777,140200551743650),(1778,10330505465492771381255),(1779,14905446628856040955950),(1780,1441187617906565137),(1781,88520953921552),(1782,140200082071575),(1784,10330320810210796642311),(1785,105015642783906),(1786,1153061707239252167),(1788,9445602264933327044641),(1789,9445804946159153053865),(1790,11363649248705133297709),(1791,17114456257),(1792,631419546145666184945985667229),(1793,11363685274753373192237),(1795,8301904129064732737693),(1796,549700692219197857197966205078),(1797,8560329690579020873879),(1798,8301904129063793213597),(1799,262470492037476336092465086485),(1800,9372022476213258363054),(1801,1012719580152844817852717539348),(1802,136351724003460),(1803,828762948294164630),(1804,1013423728363749521),(1805,995412629462950021),(1806,136349710737540),(1807,127558852403366),(1808,1117016417478754461),(1809,12986944727637813633041),(1810,136354543165644),(1811,140204377366732),(1812,1116971878934913049),(1813,136904298537113),(1814,2150175607069896720337864199553028),(1815,14093884496541143916583),(1816,614085362469514625425823998102),(1817,257515709381291294091886362632),(1818,10330505479785952739345),(1819,1148554259522642124),(1820,1387137824704405529),(1821,9408852904619978334365),(1822,574473699433001609407595872390),(1823,63477573957288180182837350397078986774),(1824,1116971876787429401),(1825,8080633258976881049740),(1826,17613609734229285804612571495567343620),(1827,3579082731498989207584),(1828,999917878961782916),(1829,1117016417277452492),(1830,127005875363990),(1831,1153061708984229942),(1832,9445795942808457650352),(1833,239478005721006349672821270983615739864671376789094404),(1834,15348154995619142377510),(1835,9445854489054595784873),(1836,38085074311363111414013996),(1837,9445777926209985183919),(1838,633883637574105654933947916441),(1839,208913585365052),(1840,9150409305613543809165),(1841,9445746397715736666272),(1843,11437553318590417379350),(1844,824253300950188182),(1845,8117288054694178087052),(1846,10330469431197724491796),(1848,1121523866067132513),(1850,28320028710927873761723731219455199240286527176710),(1851,1391626030229389320),(1852,77378373754336013234471069),(1853,837764099563708551),(1854,1117018058960478249),(1855,1117003218775326857),(1856,8302007727800288780421),(1857,1117018055470555173),(1858,18135842811238431282331656),(1859,15638257736),(1860,614084758006532751171349880980),(1861,63473212966837899587181743815665393708),(1862,1441187618107924497),(1863,60147527905544420282515464),(1864,67102135271651103980306574),(1865,12986944728737727643665),(1866,7969822202790015082632),(1867,8301904128513567596697),(1868,1013430327178879126),(1869,10330568516987066195975),(1870,2150158270771006118239079124811820),(1871,9445777913566272553133),(1872,1387137825644060713),(1873,9150274191577006022788),(1874,11363433067675876753413),(1875,123709958086813),(1876,65287897924442826694860933),(1877,77379554490089513927573649),(1878,77380403053827703516528797),(1879,9445602261634724921489),(1880,136898996650116),(1881,16711745608),(1882,250085952787434856848778534932),(1883,1000352270494106844473351045152),(1884,101167352086678),(1885,66498779238544706290983045),(1886,8191286718314249896081),(1887,70126220910792832437321897),(1888,633883637795466583818462560413),(1889,586853704731351957705168593062),(1890,589329584920738304981307015302),(1891,1724914395437727776),(1892,1022608598670229528097451335705),(1893,9150544413602230616196),(1894,631418941461512557183219908808),(1895,1022613736604962890271443836953),(1896,1540282755714834454),(1897,10367642179909597126688),(1898,3468379739159299039239),(1899,1540300897656692758),(1900,11437553313092724973609),(1901,7674566190327542120583),(1902,1076480171736342663),(1903,122406174444905658178486278),(1904,11363649245956488470569),(1905,11363649242107862032389),(1906,18135916674775919785852948),(1908,232759023736076107084845989908),(1910,1117002668414541833),(1912,108202661339699891323461673),(1913,9445602264932320280729),(1914,26296350433634148407255060),(1915,421971238626555051005072979392653101989910),(1916,30527775260712291088408584),(1917,8191250689517230932103),(1918,123314344747334449559576642),(1919,2150158270771006118245676664365097),(1920,1387190602873348132),(1921,70125556787483128968192145),(1922,77378373754333265394868369),(1923,1148554809748283489),(1924,1148541614534762649),(1925,10330415394599735599109),(1926,1010191112170163810792387452994),(1927,1365185175439622160390),(1928,812186592599971416576866459718),(1929,3657466509564589099473720602013188220797894722),(1930,15089733919008555704326),(1931,9445746397716005126289),(1932,93696436884977388666396697),(1933,31133308234798268361678855),(1934,122406174444903459155230726),(1935,12618036868861837647879),(1936,67128589915620850930703460413957505056),(1937,2039915),(1938,107),(1939,1013431976379195590),(1940,9187347846800405168281),(1941,140754602909886),(1942,136903627645111),(1943,1121527164602753222),(1944,1720444883154165807),(1945,4501442454829589045273),(1946,589386673542727774707744133008072867201028),(1947,6973441270347375239200),(1948,136904701542526),(1950,8191340761509778399374),(1952,1153027619828285597),(1953,4685909891718998056985),(1954,14647043593583743614985),(1955,71334740861516989435453573),(1956,7674566194725924208775),(1957,12987079838376689000521),(1958,584377824726676274136057512110),(1959,1040450275608019079),(1960,4381532833944209120299887758671880),(1961,8302034753247350751377),(1962,2150158270771006118240176891420676),(1963,7674638256168252833927),(1964,140203236507841),(1965,4685909891719199383577),(1966,8117540287063461625989),(1967,9445746396616225120464),(1968,37364062443766697590314098054029955729333051080708),(1969,12986944728737727979552),(1970,9408879935014238224577),(1971,2251609940124851405077418514858030),(1972,4685909873026494922781),(1973,41210449345230768672756609262206222481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570054,get4 s2570054 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570054 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff2259ca6108e9 0x23cc38e83ff01fe 0x1ab415882bf113e 0x2efc45d42bf8d5e) (w 0x23c44ff8587107e 0xff40e980ff0746 0x1a74708869487fb 0x1a1c4f6865a87ff)) (q (w 0x2402282c50308f2 0x141434d86850916 0x1bf41b0898307fe 0xc8c1898b870db6) (w 0xff464786490d5a 0x361467583131432 0xff637e83611306 0x1c03f82390769))) (q (q (w 0xafc1fe82b087ff 0x33ac47e43fd9d66 0x35122bcc6fd06c2 0x9941ea8b490372) (w 0x12d423f468780fe 0x2cbc32d83ff184a 0xb7c34383b50576 0xc4c2828ec30d36)) (q (w 0x260c6c286490952 0xd8414d86ad0dfa 0x8e479584f685bf 0xadc5e943cf879e) (w 0x1a7423c83b5079e 0xff42bc86ad05be 0xd8418984a91306 0xac47598649057e)))) (q (q (q (w 0x253c52683230dfa 0x212471c42b195a6 0xafe18c83cc856f 0x26d216fc5b71d4d) (w 0x269a1dac5c513ca 0x2a4c74943cd8b26 0x137c0e343cf8912 0xc746af43fd8396)) (q (w 0x18ec2258bea87ff 0x12d669f88b088f3 0xd0a26fc30d1d3d 0x11ea024c049008e) (w 0x5440a48d250832 0x5462d98c6e8293 0x22c21e6c5510799 0x2f417345058d6a))) (q (q (w 0x1e841e340bd84b6 0x15e6154832c84b7 0xc045d58a8b1629 0x161c43b459383de) (w 0x96e396825a8d0f 0x1ad622a8e0b1e9d 0x1c7c3f08a450649 0x1c76684884d108e)) (q (w 0x1f4e1fa8de719ed 0x1fca3f0c10910d1 0x14da424c5e11982 0x1a8c60c485b8682) (w 0xbe01788e690f3 0x3d82448ca6f0a51 0x22d608080f91b66 0x11ba43cc879064d))))) (q (q (q (q (w 0x1da2237c225138a 0x2c3245bc46f0afe 0x22d470943d187a2 0x160427287d10912) (w 0x38b42f085e5093a 0x1fcc74d8da71576 0x1c445b873d0f86 0x12761128b730c66)) (q (w 0x47c5c488af14cd 0x22c2457c0711ea2 0xf4c5ec48b59726 0x236e0ee8b5e9177) (w 0x1ae460c86710f05 0xe6c3d6883f192e 0x373c0eb89c50e3e 0x1e0e361839701fe))) (q (q (w 0x151c017c02f11dd 0x1ab4480cb030cde 0x1abc01749838d5e 0x27960a789a78d5a) (w 0x30bc16f8af90019 0x279437d850b0aba 0x21da4f6c9830682 0x23cc47b88d90f06)) (q (w 0x11e447787e11192 0x27b44f2850b0aba 0x1ac4458898306a6 0x22e431c86af0d5a) (w 0xd5c44f47838d5e 0x24043c189e58d5e 0x1abc45c86af0d5a 0x22e23c1c6af1e72)))) (q (q (q (w 0x5143d449ed8d5e 0x1e0c357862500a6 0x27b448083410c72 0x1e0e24b86af0d5a) (w 0xba480c983092d 0x197c50249838d5a 0x20fc5288c190afe 0x142c4e2871f0f5a)) (q (w 0x337a502c3970d86 0xb7e25a8af905be 0xb7c1968225113d 0x142c4588397140a) (w 0x1abc28584491192 0x1bec2ae86ad0c72 0x23f435786ad11e6 0x1ac435789a70536))) (q (q (w 0x24041ab8353092e 0x1f8424b8783132e 0xb7e35788b90d5e 0x130c2f089451ecd) (w 0x1b0c2d58d091e62 0x20f44c6883512aa 0x8fc0a982388893 0x112c2388309139e)) (q (w 0x3afc0dd89e100a6 0x95c36087fd0c4a 0x27b435886ad06ae 0x3b1c68440538c72) (w 0x23f447781e5072e 0x101c60c415392ca 0x1b0c17a844910b2 0x23f4477889f03ca)))))) (q (q (q (q (q (w 0x23cc47b88d912ca 0xac44b4815305d2 0x1ab43058c4d08c2 0x14c35888b10baa) (w 0xb7c62086710536 0x42431c86c10d5e 0xcb20a9c6af13da 0x1c7c3e98e9b1e3a)) (q (w 0x213466887b50e8a 0x34240f28397044a 0x23f447788c9113e 0x1f8447988f711b2) (w 0x22c4356815306a6 0x1abc02989ed0d62 0xb7c62086710536 0x369c5e341538c72))) (q (q (w 0x1f4c1fa823f99e6 0x101e03881e51a82 0x36542038f2d1191 0x27143e4898d0f62) (w 0x9cc3b3876d0ed6 0x239c3198071044a 0x23cc46c88fd113e 0x152c0dd823b0fc2)) (q (w 0x22c416f86ad0d82 0x14c31c89ed0d62 0x54c792829b0d5e 0xb7c137885a80a7) (w 0x2e8c6d741bb93da 0x168c1db87e111fa 0x23240a785350696 0x14c1a986bb0376)))) (q (q (q (w 0x1abc4f686b11162 0xb7c62086710536 0xa42029c1530c72 0x36546398daf080e) (w 0x1dac3e387b30ff6 0x1d043a18745138a 0x18cc0388d410e7a 0x1f746f28dd282a7)) (q (w 0x2d920ddc0710c66 0x188a137c7f3108a 0x11d2238c67d08a2 0x284402942d385a6) (w 0x31940dd46bb8d5e 0x1e0e112873d0ece 0x1f244c687b1080d 0x54c0dd876d0ed6))) (q (q (w 0x27144008d951912 0x3a1407c81010f06 0x1c40f28633044a 0x1abc47941bb872e) (w 0x182c5c988b10376 0xb7c35d8f250d5a 0x1abc3f041bb9732 0x6ee75989ed0376)) (q (w 0xd5c48889a713d9 0x24a20ddc1bb13da 0x16ac1abcdaf133e 0x1c4474d8e52880f) (w 0x1f5a3b6c10101f2 0x1db40b18ee9007a 0x36dc5ae89711da6 0x271420383c10776))))) (q (q (q (q (w 0x29a46e4858104de 0x16ac0f289450892 0x1f8447b88d911e6 0x9be1cb86c311de) (w 0x522203c7e113d9 0x14744ca8479083a 0x3104458868b04de 0x6ec35886af0d6e)) (q (w 0x18e4356860b0d76 0x14b402989ed05be 0x395a029c0530dde 0xac20a4c5470dfe) (w 0x169476841bb88c2 0xc64138827684df 0xb7e34f86d484ef 0x268220eccb51929))) (q (q (w 0x27346254449931a 0x1ade14d852c88f3 0x1aee0068e1b1eb9 0x14a23b6c39718c1) (w 0x1dc23c1c12d087a 0x120a42dc17b0d8e 0x240624086231dba 0x8561f882c70429)) (q (w 0x255431086711b99 0x294450488350476 0xd9452642c78d86 0x1a1c0638acc9223) (w 0xf2416386fb11e2 0x14c18c88ef1a4e 0x24441cb8a4d0d5e 0x1ccc42c40c78c82)))) (q (q (q (w 0x8ec42688ad0f6a 0x1bec4788cdd1966 0x14c06383bf072e 0x3372063ca4d0d5e) (w 0x344c3fe88f10476 0x14c06386ad0d82 0x19044888a4d0d5e 0x4b40138710818f)) (q (w 0xc941938dfd196a 0x1c7c52383390642 0xc8618c8c650f2e 0x31e56980c70d6d) (w 0x21a444789110829 0x34221e4c0c71192 0x27fc41a89551ce2 0xa6c29686b11162))) (q (q (w 0x23c41e4887711de 0x190406388c91936 0x153c56843c990d2 0x21a446483c9082b) (w 0x31e35780c71222 0x18e424b8c9b1499 0x1cce35788c88793 0xa6c029852d077e)) (q (w 0x35c433347fd8792 0x25d440b828b05d6 0x15bc25384cd0f3a 0x2c74369899d0dbe) (w 0x9a441f884d14a2 0xe5c18c8c650d86 0x25d42b987708517 0x1ada175c4cd08ea))))))) (q (q (q (q (q (q (w 0x182c02987fd0516 0x15be56980c71732 0x29d413082930fed 0xf242b7873284c3) (w 0x9c44ec838c8793 0xc6463287970e3e 0xe84722438d844a 0x15ce192856f98ca)) (q (w 0x10523b8c13d1651 0x156c477841586c6 0x30c41c688768ffb 0x23cc426863303ea) (w 0x19c468488f7113e 0x444588d4b0a5a 0x18e435886fd0536 0xd8c1e480c700a6))) (q (q (w 0x1ff42ad8563082a 0x1ccc15886ad0e66 0xe36399836315a2 0x293220acf070a59) (w 0xa2c569438d871a 0x158e14d852d077e 0x38a3fec1f31e91 0xefc14548178d1a)) (q (w 0x182c2b188a4915b 0x1ab41c680c700a6 0x22962e48bc08ac7 0x244618c82251425) (w 0x12c434d84d10f9d 0x1bbc5e088a50cf6 0xa2c6b8852d05d2 0x31c45085630c16)))) (q (q (q (w 0xe5c02983190c72 0xefc20a44d1871a 0xe341e4841580a6 0x134456947cf8c72) (w 0x1ed410a44d18f9e 0x3374145884d114e 0x1adc1cb8c651966 0xf2406380530c16)) (q (w 0x1f3c2688563071a 0x41c444421595a6 0x1ff406f848d0382 0x3aa428480a90a6a) (w 0x153c4a9813d0bf2 0x2194429887308e2 0x182c66e828b0476 0x332c31c82150c06))) (q (q (w 0xba41f981e703a6 0x22c41cb83c907e2 0x31c1c687cf0d62 0xb3c17540df80a6) (w 0x24a436f8dfd0932 0x254c4aa89c50bf2 0x21943d587ad08e2 0xa2c06f823b114e)) (q (w 0xa6c29686c319ba 0x1ac44588319072e 0x14c0638c650c16 0x18e410a838d0792) (w 0xa2c3e240df8f9e 0x31c30586b11162 0x37c3e7838d00a6 0xfa40e640c78d6e))))) (q (q (q (q (w 0x13d45f540df817e 0x113c58b8480839b 0x11c0288900842b 0x36c15980b4808f) (w 0x382c26e405181c2 0x8846bc40b588a2 0x26206dc63316ce 0x2660338abb1522)) (q (w 0x8863ca874302bd 0xa2e2968bcb1781 0x2a6a04cc1010131 0xce2159c1250482) (w 0x271449d81b302ae 0xc643ee87670eca 0x39dc0d942cf80e2 0xe360fe8aec85d7))) (q (q (w 0x14b447786e31191 0xf2614d80c700a6 0x114647883e99ce2 0x2fb2238c3c911e1) (w 0x134631f8f2f0d16 0x1bf472b8cad17cd 0x137631f80530662 0x85600384330429)) (q (w 0x189413d84d10d81 0x1ab4357821517ce 0x85631f80530662 0x3423885c70a61) (w 0x134c26e821517ca 0x1abc7978bed0ce2 0x114210ac63f0d5a 0x310447844338c7e)))) (q (q (q (w 0x19c41f583c888a3 0x23221e4c63f08a2 0x11841e484518562 0x1abc10a844b11e2) (w 0x22c0a3848c842b 0x34b44ca8b510436 0xc8c357881f0866 0x6ec10a86ad15a6)) (q (w 0x34b413d8b508437 0x6ec10a86af0866 0x341c73342158436 0x1abc1f4421b8d86) (w 0x85424b81bb194a 0x85631f80530662 0xba444f86fb1bf5 0x4a410d8d1d0ce2))) (q (q (w 0x2b4c4568397018e 0x854477860b00a6 0xf2635788c90d6e 0x3294312827b044d) (w 0x44c0e686af17ca 0xcc41e4844b0d5a 0x6ec10a863f00a6 0x6ee2c286d68227)) (q (w 0x23ba0e6c2b112c9 0x856089854b0aae 0x23c435b8f5b0399 0x15740638053042a) (w 0x44e23081130aae 0x1e5c38f85730671 0xde44fb41cd8632 0x49400e80050e96)))))) (q (q (q (q (q (w 0x5744f481990242 0x1e243a1875102c6 0x31944ad83a30b0e 0x2b4c07f80530632) (w 0x337a002c0c703b2 0x3a6437f8aed1916 0x23c447788590a8e 0x47c0e981d71192)) (q (w 0x3fc1d3815f02c6 0x144ad87890e86 0x31c0298ad30632 0x39b408f8996803b) (w 0x1c444f81491192 0x7447888ef11ce 0x1e243a180ff0226 0x2b4c18c800512b6))) (q (q (w 0x7635780c700a6 0x30c20a4c6fd1cad 0x34ba10ac1ef0dfa 0x244415980f91a82) (w 0x1c43198eb5044a 0xc640f2809918ca 0x9ee361828a844f 0x1c4c4198de50675)) (q (w 0x160426484890fa2 0x29dc0dd86d50c02 0x26447b8c6504f6 0x3e4509811311ce) (w 0xc640f2839714c6 0x25043d5893b00a6 0x1ebc39f8a2f0f5a 0x31c6d787b3131a)))) (q (q (q (w 0x9ec53b41bb95a6 0xc6450981bb0bfe 0xe5c06381e500a6 0x190420a41bb95a6) (w 0x23cc113889f0376 0x31c02988f711ce 0x1ab4357811315a6 0x1c417541bb8e66)) (q (w 0x9dc6ca8d9284f7 0xa84426871f04e2 0x19c41db895f0dbe 0x14b41308e790d86) (w 0x2b4414d81ef06fa 0x23dc43b86390dfa 0x31940388633044a 0x2b4c02983190662))) (q (q (w 0x6c00580c707d6 0x23cc357889f0562 0x26b44af400b8d5e 0x293c73c8181002e) (w 0xb0a13bc14703de 0x257c1fd84b90976 0x293c73c8277002e 0x1ad43d4814703de)) (q (w 0x2b441be8261016a 0x223c43b86390dfa 0xc8c11b80530662 0x524357800b15a6) (w 0xc4c3c288768017 0x19041b084a90dfa 0x223c10a40b58d5e 0x11d41c786d48293))))) (q (q (q (q (w 0x2de436f80db0bb2 0x25543b5883f1252 0x1e1c38f823d0666 0x3ad40d982cf0f02) (w 0x36e361831904f6 0x1ddc4aa884302f5 0x36541e1878112f6 0x9863618319071e)) (q (w 0x2de436f8a4308e9 0x201441f83b71db2 0x1c7c204893b12aa 0x3b8417487810f0e) (w 0x3b6213bc6c31ab2 0x15bc3ba87dd0f1a 0x1d2413082770742 0xaca130c633044a))) (q (q (w 0x9841ae8241059e 0x1c406d80f90202 0x319447b88f3113e 0x1af435f888f06fa) (w 0x21dc0f782b10292 0x14c305852d016a 0x2c06386af15a6 0x740dd86ad0536)) (q (w 0x29c457d8cde8017 0x151c1048afd0d5e 0x1abc43b40b58dfe 0x2d624b80b501b7) (w 0x30342bf81d30bdd 0xc641cb83bf058e 0x1f3443a85ee8293 0x29c429a811f0292)))) (q (q (q (w 0x14c31c86fb0b7a 0x2d406d854715a6 0x7400584970d6e 0x27cc630400b94da) (w 0xb346da401d8da6 0x57439d893b0672 0xc6400180f9127e 0x14540be80ea8007)) (q (w 0x2aa4111888d104a 0x1dd43bc852f0e9a 0xce411e893318ca 0x2d618c81291276) (w 0x36e07f8e7712b5 0x7607f83a30039 0x55432083611899 0x2c28e8113018e))) (q (q (w 0xdf431b8a8a81d7 0x44c62680111cf2 0x147406381550baa 0x1f9441241498016) (w 0x4a463287750a5e 0x1bf40a4417d8202 0x2d540be887f0c72 0x2c56980050562)) (q (w 0x2d520a4c0c700a6 0x52446388d102fa 0x1e044d58ea110ae 0x44c56983190e76) (w 0x2c00280530252 0x16ac7ad8ecf018e 0x3d0c1e283c3076e 0x1602980c70016)))))))) (q (q (q (q (q (q (q (w 0x3432075c6fd01d5 0x19c02f88250fca 0x130476241498252 0x375411d817d8ce2) (w 0x10f44258a7f1a12 0x20941ae87150076 0x3194305877b0eea 0xf141e181290a3a)) (q (w 0x1b0c41a849f1e86 0x3e476487f10b56 0x380c36941bb8202 0x5240af42418742) (w 0x16ac094860b0376 0x1cb43ae87750e76 0x3b2441a87810482 0xf0c1e283190d86))) (q (q (w 0x234446381499e86 0x229c0a441bb9eb6 0x18e40dd82b101d6 0x14c56985d5000a) (w 0x160058113018e 0x1a7407186ad0979 0x227c61983150a22 0x1bec3578113018e)) (q (w 0x5740e980eb80b2 0x14c0948b5502be 0x3aa0a4c0c70016 0x31c25a81f100e2) (w 0x3ae3578ad30646 0x35320ddc3611c19 0x216410d82e90a22 0x9861cb81e11a3a)))) (q (q (q (w 0xba449d8ad70811 0x18cc7708d590f02 0x9de63288f306fa 0x23cc13b856f059d) (w 0x8540dd889f0d5a 0x3ac0b082611192 0x3e408084b503e2 0x4a456983230292)) (q (w 0x14b479180c700a6 0x2c28e81130022 0x2d2075c6fb0d5e 0x2d618c895b1d42) (w 0x21dc46481bb113d 0x352478c83c3016a 0x1cec4e2893b12b6 0xc6435780eb0e7a))) (q (q (w 0x3c8c063805315a6 0x147408980110a5a 0x14b400284970016 0xa6c0898eb30c72) (w 0x14c46fa8ade800b 0x654193400b8b76 0xe7418c872f14a2 0x14e3618a788023)) (q (w 0xb64149865b18b1 0x142c5f68a730cba 0x17cc101859e816b 0x31e249848b0bd6) (w 0x298a075c3bf1819 0x1c3a089c319077e 0x10ac71e41498772 0x6ee15e8c0e832b))))) (q (q (q (q (w 0x2a130c3ab1161 0x3202005c0050a8e 0x4445004277827a 0x81418b8cc684f7) (w 0x166429f8b4e8517 0xa6e5d58b3e8527 0x1dc2163c5d11d79 0x2ca166c4470a9a)) (q (w 0x7bc3ad8e43075a 0x12c26740b3891e 0x3634053871b01b2 0xbae70d8eba85b3) (w 0x2c8219dc50901c5 0x173c6ef43799cbe 0xeae2c08e46873b 0x12b21e4c5a91ec5))) (q (q (w 0xfdc354831b0592 0xc9c1c985811b5e 0x271438b89330f66 0xe5c39e873b0e86) (w 0x161438b43e983ca 0x3b321fdc73d07d2 0x58a20ac4930b8a 0xc9a1f4c1e507d2)) (q (w 0xfdc16483931d3a 0x1604534443387e6 0x13b44a144718d8a 0x1bbc642448f8cc2) (w 0x77c3518a628953 0x209a256c39514be 0x3caa25ac555022a 0xd6c45844b987ce)))) (q (q (q (w 0x75c07f839286b7 0xe961d288b08993 0x22c21d4c3a91161 0xc8c1b74117822e) (w 0xdb6191836c86df 0xdaa1b3c32306cd 0xc8c1b4436b8646 0x8ce191823286d3)) (q (w 0x8e211bc323046d 0xc8c11a42398646 0xec619183b0846b 0x47214cc3230531) (w 0x2b74458411d8646 0x3b619180ec89a3 0x1e62197c32f1161 0xc8c1d744d38646))) (q (q (w 0x13764d988b0875f 0x23d2191c3231ed5 0x13d647d84ed800a 0x17c2297c5490829) (w 0xcb20b4c5eb02d2 0x1b46494563843e 0xce476c8d9280db 0x88419c45738632)) (q (w 0x167e0808ea48443 0x87c52383c30ae5 0x24ec3b58bb10446 0x27da2b9c7810f0e) (w 0x1eb474645c58d86 0xae01589e28ba3 0x1c422fcc5cf1aed 0x3b2a030cda900c2)))))) (q (q (q (q (q (w 0x163c231460198e2 0x14fc49844638b6a 0x3de07b89488b1f 0x21e22dac6a110d5) (w 0x321a31bc9c51282 0x18dc3d683f3076e 0x1b0c48e81d701fe 0x20fc36c85871212)) (q (w 0xe54351895b0e3e 0x31c4086848c8c73 0x11345f785368c7f 0x42c30184188c83) (w 0x180c24644199a8e 0x12fa246cd470216 0xb401984850d1e 0x16f408d8b1301da))) (q (q (w 0x1094320848d0a0a 0x36641e685450a02 0x15f400640338a02 0x32dc58980ed035e) (w 0x16f42828c750066 0x59448d411b8a8a 0x30b420c84170a6e 0x42c6a380330a8a)) (q (w 0x142c6cc41658c06 0x207208dc1650236 0x46c616851b0856 0x15f208dc5450066) (w 0x5c2d9853501e2 0x15140198cb70236 0x1abc65b8ddc8067 0x7c468b40338066)))) (q (q (q (w 0x145c71f852881e3 0x313208dc9551266 0x102c2f489b913de 0x192c0d883db18aa) (w 0x23f437b831306c2 0x59647d82b108c2 0x365c2c285811709 0x6be36186d50da6)) (q (w 0xa5442f8893161d 0x105e10f8dd68363 0x1f42a6814102dd 0xc641ca8c948283) (w 0xa9454184688833 0x18c43dd8711087e 0x3c8450e446980e2 0x40407c84690fa6))) (q (q (w 0x11a603886311d0a 0x1eb44aa8941035d 0x129c33341af8f56 0x12361cb86d51832) (w 0x8fa25fcbc719e5 0x20ec41e8a2f131a 0x2da43bd8819091a 0x87c0d783f50fa6)) (q (w 0x1b0c0f2807108d2 0x33720d7c631072e 0x29b4481423f8486 0x9cc0118a4888d3) (w 0x5260a487568047 0x80472e8e5b1de5 0xe5c390448d8626 0x2924014803e8a03))))) (q (q (q (q (w 0x134201fc3190366 0x318446041b383fa 0x161c38b44d186a2 0x18444df45178746) (w 0x16ac0948d5b1aba 0x3bd22bec9551266 0x16ce0ec83a301fe 0x3c522f4c9851181)) (q (w 0xcb2308ce131d36 0x25ac4e28197004a 0x24cc2d58998804b 0x2e64454419792aa) (w 0x196e37a8c7e8c83 0x1e9c2928129078d 0x14964ba8dd50a26 0x25422cdc4ef0b35))) (q (q (w 0x16645fb46679072 0x1a862888f168d1f 0x116a358c2a31481 0x151c22dcacb1922) (w 0x119627484648d6b 0x2e146cf84cd16f5 0x1424986b4899b 0x13141cb83788d6b)) (q (w 0x33c06883f686f3 0x1316392809e819f 0x240a35bc5c11d55 0x190235ec8eb188e) (w 0x34fc434435f86be 0x319403087788d7f 0x1b5e094892c80c3 0x24ec4aa8e2f148d)))) (q (q (q (w 0x1c443e946df878a 0x1dc47146e39e16 0x3a2a387c6410106 0xc6c1bd44cd899a) (w 0xdee31988b68637 0x7ac1fe804d1345 0x4040328e84809b 0x1dbc15286e28e43)) (q (w 0x3c22152c7b50e8a 0x7cc75e47258abe 0xd6c2a182768e97 0xa243204117822e) (w 0x150e18986408513 0x251a282c50511f5 0x26d429b47579786 0x1dde05d88e28ee3))) (q (q (w 0x2b4c234811711f5 0x33e470e81ce822f 0x45c28e802b0376 0x278c05f83a504c2) (w 0x3cda015c1f51132 0x45c44081dd0b0e 0x28f20ddc91d04c2 0x6ec42f802b09c6)) (q (w 0x22044af86c30b0e 0x22641c282610752 0x247408b85ab0baa 0x86479485048057) (w 0x6ca08bc1f5065e 0x6ce569835b1132 0x278c180835b1371 0x24220ddc1170c06))))))) (q (q (q (q (q (q (w 0x257c26e402b8056 0xea41ad802b0c06 0x7d40dd81b3022e 0x866359890c8377) (w 0x6ec0d986f70055 0xae0dd86fd022e 0x30e208bc7e111f5 0x26bc01541b383ea)) (q (w 0x1ec320402b95a6 0x6ee325864080f7 0x342a130ce2b0c81 0x4dc67243018b2e) (w 0x347a197c54f000a 0xd8c002813d05ae 0x74c3f542d78a9e 0x2d7c34a87f7076e))) (q (q (w 0x21dc2d586711252 0x12344788d7f0c0e 0x192c71583131a4e 0xd8c01581651156) (w 0x18b437e81550c06 0x5964a784f511e6 0x1dbc138877d00c1 0x4ac034806f071e)) (q (w 0x2fd440489d71026 0x18b418c843b1de2 0x34e433182250486 0x349c16b86c080c3) (w 0x1bf41b1815508d2 0x594030864084e3 0x23dc01583eb0bf6 0x253c08488b909ea)))) (q (q (q (w 0xae3578ab904e2 0x1861d185870db1 0xfdc1dd82f10ef5 0x5961fa8d6b07e6) (w 0x39a138c30d0585 0x2e744a840e7804e 0xc362a88e8085af 0xc4e431887b10d9)) (q (w 0xd6e42781e510b9 0xd8e0f081e710d9 0x12471280a91db5 0x2ec53d8df3163e) (w 0x21c21d2c5111132 0x19021d4c88103ae 0x1bd465e448d9b86 0xcd60fe833489bb))) (q (q (w 0x1902282ce5f08e1 0x173465146078c9a 0xd6e1b1835a8c97 0x310a0c4c29d0311) (w 0x7b403c429d83fe 0xd8e37a85be80f3 0x1aea2dfc1451579 0x7ec27e464d8232)) (q (w 0xa2e284828a89fb 0x31ca34ac1fb0d6d 0x81441646b78c66 0x1e2e37e878a8d77) (w 0x36f23c6c6531b3d 0x19544ba47998c62 0x194e3298b848f4f 0x383a210c40f0841))))) (q (q (q (q (w 0xf5c0d047a9881e 0x18de1cb86368343 0x11ca012c1030049 0x18bc00f447387ba) (w 0x1eee3618b38803f 0x13423acc1f90eb1 0x88c44644d18056 0xdf6200837c8f8b)) (q (w 0x19023e6c31917bd 0x1f3e360836586ca 0x1902182c3050c81 0xc243204307860e) (w 0x8be11786408613 0x190217dc2fb0c81 0x193c32043118622 0x191e32386408c9f))) (q (q (w 0x190231ec63d0c81 0xd8432046438c86 0xd3e1a7864086c3 0x190218ac3150c81) (w 0x9e432042fd85fa 0x236046864084f3 0x1902049c0930c81 0x20c3204087810e)) (q (w 0x1de03b86408107 0x190203fc07f0c81 0x9f4320435586aa 0x946128864084fb) (w 0x1902129c2530c81 0x95c320425984b2 0x8c6118864084af 0x1902045c08b0c81)))) (q (q (q (w 0xa04320425584aa 0x9fe13f86408503 0x1902143c2870c81 0x99c13142838506) (w 0x8ce133823284c7 0x8d211bc267046d 0x99c04b423584ce 0x2561338094812f)) (q (w 0xdb21b7c26706dd 0x99c1b3436d84ce 0x99e133836886cf 0xfea001c1210005) (w 0x150c1434369872e 0x189612b862487f7 0x238a1ecc35f07b1 0xe5c55b46419d62))) (q (q (w 0x36540208d9a8fbb 0x89454a86b71316 0xd3c1a1404180e2 0x94454547e584ae) (w 0xf4c4f583430806 0x1fae198834f029e 0x20662a1834f0815 0x20760f08de91d6d)) (q (w 0x13a42c286651285 0x207e3888489196a 0x34c417b8585079d 0x1c241ae87130efe) (w 0x14143eb810101f2 0x36bc16481e5072e 0x14161038b26879f 0xca2413c0a1062a)))))) (q (q (q (q (q (w 0x86080815f0042 0x20b612b863d0505 0x329a1fdc34f07f5 0x20c071483986aa) (w 0x1902421c0a3060e 0xc5419d484f84aa 0xea407f8ee48677 0x214e1cb88711102)) (q (w 0x258a42bc6470d2d 0xbf414f485d8ce6 0x113461a48638612 0x50c0b9844d9a52) (w 0x21961aa80930a9a 0x5c40b782670125 0x1c2ac819490db 0x24c3038482832b))) (q (q (w 0x5665a9815890e7 0x74c2f98c5d099d 0x14d4298811f01d6 0x2b4c4ce85a31942) (w 0x133e2a386fb000a 0x5c009800d0c81 0x4e2a38b4a801b 0x182200bc5bd11dd)) (q (w 0x1a72298c669085a 0x19a42a187010c8e 0x2ec13148758a0e 0xbfe17f8f5690f3) (w 0x25243dc1191c29 0x21c622402d805a 0x3a54024864090ff 0x222608386408093)))) (q (q (q (w 0x8046138b01027e 0x222209fc14306a2 0x50c0ba817119aa 0xdcc1df893c9113) (w 0x3e418e8328911b 0x224e70d8c70911f 0x224c60a85910769 0xd4452943b58b1e)) (q (w 0x20e612b88389133 0x1f3244fc8630d2d 0x146a3e6c79d1b7e 0x251a450c599085a) (w 0x1c7c4ea883f05be 0x1bbc3e742df8f02 0x113c12c86228f9f 0x188e0dd87ce889f))) (q (q (w 0xafa452cca904c9 0xd7c45148a78252 0x36340e748a380f6 0x1d5c6a948a98a66) (w 0x22ae69b82328eaf 0x22c621386451445 0xa0c06e82b90471 0x2fa418a804f00aa)) (q (w 0x98a06ec0070a1e 0x71453d423985b6 0x39ec32041c59be6 0x72c0e781810306) (w 0x204c3b78a4a8573 0x1aac77889d707da 0xb6e21d86310486 0x24221f6c49b0fb1))))) (q (q (q (q (w 0x2340b646ab892e 0x95c31e82868fb3 0xe7e1c7839e918f 0x2ffa477c4a70f19) (w 0xc1c053890180ee 0x7b455f8b1f0c82 0x246e12a83489223 0x19d61e08675105d)) (q (w 0x1902496ce770659 0x8a4302493d9126 0xe8433189f90cc6 0x253e38f8ee0928f) (w 0x9fa4a8c22f0505 0x9541fd427f843a 0x113a03fc07f0c0e 0x387a227c6070cf6))) (q (q (w 0x39424b2c63d04a6 0xc2434e496b8c0e 0x31a4bac6470cd6 0x2c8c66640c789f6) (w 0x1bac26c897b8b76 0x13662dd853d1e4e 0x3b024cbc2091a2d 0x13ec00649998412)) (q (w 0x18f42a18b590962 0x32fa4cec67b1b1e 0xa64342499f8aaa 0x324d3c4090d32) (w 0x32ac2f784fb0b1a 0x16362aa820f133e 0x2bb45778af70019 0x7f629e81fd0bdf)))) (q (q (q (w 0x364243cc0bf10f1 0x14f42f742118422 0x144c2cf8c4a8bdf 0x322cfc91f0d52) (w 0x324cfcaef0b82 0x83c57b8afd0602 0x97406182e68603 0xf4c30189990cfe)) (q (w 0x37644cf85f28187 0x1ec043864085cf 0xad415d8288810f 0xd24117884e856b) (w 0x1f6607a87d8909f 0x31c1018e630019 0x16ec37a85490a5e 0x196c795800c8a5f))) (q (q (w 0x304006465b8dea 0x1b1c18f87729333 0x1dfc3a3872d02f6 0x1e3431b417b85ee) (w 0xb1c006431f873e 0x29aa3a3c1f318d6 0x826104840b05f6 0x231a17dc25715fd)) (q (w 0x4d41ef808710c6 0x95c1aa8349068a 0xd16283800c826b 0xf7e37a85bb1631) (w 0x7b4053830701c5 0xbf41298286860f 0x53402b42538c7a 0x53622a825900ee))))))))) (q (q (q (q (q (q (q (q (w 0x3c12024cb010091 0x29c138425987aa 0xbf618c8ea084e3 0x289a1eac38f1669) (w 0x4ec3a3440b872e 0x9a61cb826888ab 0x167a3a3cf470465 0x19023b9c07116d6)) (q (w 0x1dc04181a50302 0xc5466485990152 0x26b63408d7c933f 0x2b6401981b709b1) (w 0x6de1ef86f50bde 0x19021efc88f0081 0x7fc66444d9822a 0x181c0498a24935f))) (q (q (w 0x121630384849367 0x12bc218863f01d9 0x120423d80470116 0x109429f844b16e2) (w 0x266407040478c06 0xc54076c1ed1992 0x32225c08d084b 0xc5466480ed09fe)) (q (w 0xc140a78dca88f7 0x12062b6879a860b 0x12be30182a11c2d 0x100a31fc1830099) (w 0x3a421afc20106be 0x13fc0608a7b0b9a 0x1e6e30181ed029e 0x13a42ed81650911)))) (q (q (q (w 0x36243c641658b4e 0x4f40ba45db9d42 0x29c6f182b89333 0x26624dcc6030142) (w 0xcbc043899983d6 0x2344cc49bf86ca 0x1c7c1c949cd86ca 0x7b423d49cf8f6a)) (q (w 0x10ca4f1c05913c3 0x1cf43a189c50f66 0x58c4f1885e8867 0x19cc66249e39c6a) (w 0x2d5a4f5c5ad09ca 0x1fec409884d16ee 0x4c439f8af093e7 0xfcc5cf831d0f5e))) (q (q (w 0x112c42f413194c6 0x217a18ec4e309de 0x10965de8091084a 0x3c944f587390261) (w 0x21a469389cc8263 0x14740f381e510b2 0x1ed43a28d748897 0x9601287ac8e73)) (q (w 0x273647d8c7b10e1 0x27de3b68a9113c5 0x16477681ed0675 0x2bc46e811f14ce) (w 0x27e62e788eb000e 0xf84509886304fd 0xa1a13fc603076e 0x1ba437686890d1a))))) (q (q (q (q (w 0x237402a804b04fe 0x1fa44fc8b37180a 0x1f4426084e50872 0x2434316809906ba) (w 0xdac47089170d66 0x173c4f8815507d6 0x244c54789f701f2 0x79447588c10632)) (q (w 0x220447d85810b0a 0x2bfa025c587139a 0x2e542e78aa3135a 0x2474025891d0b9e) (w 0x180450087e88097 0x14fc56d8931076a 0x8ec28040558c06 0xc64509821d0502))) (q (q (w 0xedc5b7427f83ca 0x23041b5827f07c3 0xbec31e815507d6 0x19ec2e78ac110c6) (w 0x24744e680550096 0x161c44088fb0afe 0x7ac6bd404b8c06 0x21c42a08111027a)) (q (w 0x4047aa427f8a3a 0xefc08980eb13d6 0x12c217dc1e5072e 0x94413e82790d0a) (w 0xd5c1db834b068e 0x1b6c2d1899b0b9a 0x185a13cc14f04fe 0xd742fb862d1bca)))) (q (q (q (w 0x1f4432989d50e7e 0x40407c87ab0f5e 0x36bc4f58a770542 0xe5c1db8df30262) (w 0x180c17d81e50d86 0x9f432e829686d7 0x218c1a5834704a2 0x7440c181850c06)) (q (w 0x14ec21a8d8d06d6 0xbec460814f04f2 0x245c28e891304fe 0x74647586db11c2) (w 0x293c326888b0c81 0x44409e88df09ae 0x9e628e88710a82 0x3ac1ab81010de5))) (q (q (w 0x7941cb83bf0226 0x33141db834a84fb 0x12c434e867109c6 0x53c2d1899b0cda) (w 0x119c2fe846a852f 0x36bc53b87af145e 0x217c2778b5b076e 0x8bc41680590106)) (q (w 0x14ec3dc84350c82 0x1acc184890d052e 0x95c55f814f1cd2 0x9e40f2827d1182) (w 0x245c47581d10c7a 0x180c361839711c2 0x7ac432886c83a3 0x190214bc53f0222)))))) (q (q (q (q (q (w 0x23045cb82fb957e 0x2cdc14b887104fa 0x1c0c0e8853f18e2 0xfac2bf804b0db6) (w 0x161447089170baa 0x23ec2c388810b02 0x22e44f286c08097 0xd2e4f28bd0852f)) (q (w 0x216a1b5c0991065 0x24ec4198c0b0e92 0x1eac0908027048e 0x3034509850114c6) (w 0x10e61cb831919b6 0x2f2c1ce82a11662 0x23dc2c0834b1172 0x1bbc343844b11b2))) (q (q (w 0x180c2c386af11fa 0x21a469387ce8697 0x1abc27a88fd0696 0xd2e02581bb0a3a) (w 0x93229dc9b706ad 0x10fc23584670c5a 0x1ebc7a2835d145e 0x4c46d7810101f2)) (q (w 0x175c5e487b7136e 0x22e44f2814f0a76 0x16141cb851d04fa 0x4c646c88f70b02) (w 0x4c44348d27137d 0x1a1c27a88e70896 0x12c28e834b0d5e 0x168c1db83568263)))) (q (q (q (w 0x27940a78535068e 0x23dc2a5827d1172 0x24c4cc443f91b2 0x1a1c21f886906ca) (w 0x4c42a5834b0d5e 0x227a025c04b0b0a 0x37cc281866d0cba 0xd1c00683e307ba)) (q (w 0x53c29b84d7149e 0x152c0dd800513ca 0x89c10c41318c06 0xdbc1a5cbd11182) (w 0xf7648b83eb02aa 0x22546f28a950431 0x3c2c55a816301f2 0x238428e8a390e7e))) (q (q (w 0xbc425f443f80e2 0x2da41fb87d307ea 0x9f421f87af0fea 0xe5c0f283dd123a) (w 0xf7647588e1122e 0xf7413fc27904fd 0x230455f877087bb 0x2dc448e8913003e)) (q (w 0x31c44868b3700aa 0x22041ee86b30a7e 0xf76301839711f6 0xfd61128c8d1491) (w 0x2ae2225c6ef1675 0x2f2c22588b9044e 0x1abc47b88e711fa 0xa944098b52844f))))) (q (q (q (q (w 0x1c8455a80f9112a 0x8942fb81531d0a 0x1c4113827d035e 0x23dc46c88e70c62) (w 0xe5c28e86af09ea 0x12c2c3858507ba 0x1b020a9c1e50afe 0x1b041b381af867e)) (q (w 0xfac2e786490dde 0x203430a42278a96 0xe6c7458a61108e 0xa96361862f0bee) (w 0x18a433480b10e8d 0x140c15288f3084e 0xd5c00683b70776 0x53c0f285a30b9a))) (q (q (w 0x23dc46c827d1172 0x197c17a80528163 0x2f8427b8f4710b2 0x26a429986411706) (w 0x293c32480b10a72 0x23f413e88b9029e 0x13d447b88d9044e 0x54c2a586af0d0e)) (q (w 0x16041ee815503ca 0x15fc02585870b0a 0x275c55c40b18c06 0x26d20a9c43511ce) (w 0x17e400a815319f6 0x23f45e581eb027a 0x21a408b88b9047e 0x349c357868709ea)))) (q (q (q (w 0xe5c2c283dd0162 0x12c2bf851d0b0e 0x4f44ca404b8c06 0x173c22540b18a9a) (w 0x54e4a78806822f 0x54637d81510d69 0x190469e81c516b5 0x2f8403c8bfb04c6)) (q (w 0x1e6c0f6800d0152 0x53c52786030a1e 0x17aa03cc649000a 0x5440068507002e) (w 0x151c28e80130df6 0x12c2bf86af11e2 0x342838f5e802f 0x4e00986fb02a2))) (q (q (w 0x25ea0a8c2ad1181 0x71641486f51632 0x141c27d845b0fd1 0x14f4019860b1b32) (w 0x5c025890911f6 0x3924546864c844f 0x89c4898a710b7a 0x12c48488fb0a7a)) (q (w 0x2472113c603002e 0x1dc32041b7836e 0x1bd4078800c84c7 0xd1213ec1f106c6) (w 0x4f42f6861b1d32 0x80c2a485bd13a6 0x1cbc0a888fa854b 0x220448b804b1212))))))) (q (q (q (q (q (q (w 0x23ea19fc017044e 0x5c02589090a7a 0x89c1d4833e868b 0x71448e433f802e) (w 0xd1447d8033067e 0x5c02589090b7a 0x16f448441c58afe 0x217a19fc0170096)) (q (w 0x74c0ed85ed0a22 0xcfc17288c10e5e 0x7142a489170afe 0x220447d804b1212) (w 0x1052113c017044e 0x142c283800d1b1e 0x247419fc4dd1052 0x24240e28549044e))) (q (q (w 0x5e2bf804b002e 0x74c42c84ef115d 0x16843c586bb0376 0x180c37e82b106a6) (w 0x22e41b9848c8097 0x1bf4479862d0096 0x23c443486ad0562 0x1abc43b88c909ea)) (q (w 0x23c2025c603002e 0x12c0c986af0d0e 0x7161b086c08097 0x102113c6fd0376) (w 0x1dbc38f88011282 0x1fec3f9810101f2 0x13bc60f8bdd1712 0xd1610a86868083)))) (q (q (q (w 0x8521b1c2430ae5 0x23cc1b988b906a6 0x13d447886870d5a 0xf7630188c91a4e) (w 0x5c464834511e1 0x23241ee83610c06 0x5c28e86af0096 0xd161d089b08097)) (q (w 0x158a1eecc61073e 0x2ee447e44158742 0x12c00b87330d5e 0x1c641eb81ca8097) (w 0x180c0f781470302 0x1024056895e828f 0x180c0f78f4106fa 0x24fc1d08ce6815b))) (q (q (w 0x90477b44279dca 0x1cec4e289411276 0x3e47a281610e7a 0x1b0c04c8833084e) (w 0x14e4320444b8632 0x112c475853f18e2 0x51c46086b3121a 0x16b45e481ef0fd6)) (q (w 0x23542bf85a30bb2 0x16144708917002e 0x161c44088fb0b02 0x13944bc8d9688b7) (w 0x1d0c4bf8426891b 0x1f4478a83dd0f12 0x27c4682848d0912 0x14ca1eec3190d86))))) (q (q (q (q (w 0x14fc6388147136a 0x221c51244278c06 0x2cdc213899b0526 0x12fe29f8c710c0e) (w 0x582225c44b0fa1 0xc3ba8f451066 0x255436f82410d96 0x1fc43a2871f1282)) (q (w 0x13942f287fb0fe6 0x1b0c04c83dd0896 0x20c3ac40038632 0x180c0f78ebb0142) (w 0x1c640d081a487bb 0x180c0f7810d0302 0x257c4cd8f3c89af 0x1dc0d8828b08f6))) (q (q (w 0x2cdc26b86410176 0xc0f1885f07ba 0x1acc48684bf11d6 0x180c470891703de) (w 0x1de0f787ea8007 0x23ac42f8eed10cd 0xeb410281a88363 0xc03b88c08353)) (q (w 0x116c2a1890911f6 0x5c46a857f0a86 0x161c44085810b0a 0x6c1ef40039212) (w 0x19043b7871f1002 0x299c02787cb0f86 0x20ec21a81cf16c6 0x10fc5ca83d3029e)))) (q (q (q (w 0x1c4319844b1182 0x13e11288e1122e 0x14fc6388b37084d 0x1acc486804f11d6) (w 0x17642d681ef028e 0x23542bf85a30bae 0x23ec2c08585002e 0x2e52027c5871102)) (q (w 0x2a417f41479df6 0x81630181ef0a12 0x13945c48bdb1465 0xbfe31980710896) (w 0x3aec54583d7160d 0x78c167885f0476 0x245c446891305fe 0x1acc48681ef11c2))) (q (q (w 0xbfe30181190b26 0x2bc0d68e4d1515 0x6146c684db0fd2 0x53c5ca82e3039e) (w 0x118417f88c107a6 0xb8e301811903de 0xb8c475853f18e1 0x23041e9814685c7)) (q (w 0x19043dc891306e6 0x24340f782e3166e 0x161c440804f0d66 0x23542c2858111f6) (w 0x25a0a3c57f002e 0xeb411a80391702 0x19340d5853f1516 0x7bc08c80af085e)))))) (q (q (q (q (q (w 0xe630185c70b9a 0x1ac0f186330081 0x23ac29f89ba8083 0x1904102885f0082) (w 0x245c0a3899b0072 0x13c359890d11c2 0x23ec2c388810006 0x242400b88d510e2)) (q (w 0x222a001c04b0afe 0x161c4408003021a 0xe025890911f6 0x3bb201cc1871705) (w 0x2eea027c0590516 0x12c00b88d50006 0x1c040fe88fa8007 0x12e00b88d50006))) (q (q (w 0x25e301834f1c0d 0xc02585470025 0x4dc04340038afe 0x5c44d817702e2) (w 0x1b3c0a940138006 0x244a025cd391492 0x2434009804b04f2 0x146c46086b30836)) (q (w 0x15040888201027e 0x24242c388fb1102 0xc0aa857f0a3a 0x17ba009c01711aa) (w 0xc10788fb0e02 0x4e009801711aa 0x12e2a487010601 0x4c09bc02b0e65)))) (q (q (q (w 0x1352001c0170006 0x73c59b80a10106 0x4e18881ef0182 0x5e1a7830500ed) (w 0x190c4cd85c7008d 0x135c32040479682 0x2e9a03bc3dd166e 0x3bb209fcbbd17d6)) (q (w 0x72c33681f912d6 0xe7479581790fd2 0x6642e783db1bfe 0x1bdc3a1875102c6) (w 0x318c48e8789023e 0xc1d185c512b6 0x220407f81d90a86 0x23120a3c6030632))) (q (q (w 0x24240a388c1069e 0x27ec630414790e2 0xc641b5893e82a7 0x16642c8800c830f) (w 0x2a5a11ac0770357 0x23ac42f8eed09de 0x164405d80768517 0x266c009800d1e7a)) (q (w 0x81403b401383de 0x146403b42e38b32 0x191c33582310c12 0x47c48689010a66) (w 0x24fc0c382d9014e 0x266c00983b712be 0x2384001828b05c6 0x180c47581ef0a86))))) (q (q (q (q (w 0x342c88076830f 0x257c0538b7d1202 0x78c42f82e30026 0x180c0f78543030e) (w 0x34141d0877511f6 0x1b0c0a9838f1226 0x2ee448e89170006 0x1de4388909028e)) (q (w 0x16642c88b83027d 0x180c30384bf0a7e 0x61e0458950827f 0x51c03b813f11f5) (w 0x4e171801280ef 0x2dfc0a6823511f5 0x21c4001828b0463 0xb6603b8909028e))) (q (q (w 0xb640f1823110bd 0x1dc4388909028e 0x8c402388fa8463 0xe843ba404780ee) (w 0x13a45e44077871e 0xd7403b8a69147e 0x1b0c18c8d0513e2 0x32c441980768463)) (q (w 0x1fec3f887450dbe 0x1b0c2778a3f0bce 0x2dfc0a6823480ef 0x8c4489807710be) (w 0x247447089170006 0x4fe09f88eb1772 0x29c0a6cb7d0fd1 0x4c1eb895f0eb6)))) (q (q (q (w 0x4fc0f1885f05c6 0x3d408080f911f6 0x150c4848871008e 0x4e301814703de) (w 0x163c1da85990019 0x11e301853f00aa 0x10ac249844708f9 0x230202ac8930116)) (q (w 0x4e0a38013002e 0x3f435c82a71969 0x4843d6873d0c72 0x12b428b8153024a) (w 0x238448b800310a6 0x3fc46a839503ca 0x1cf200bc8711102 0x1d444d040fd8a2e))) (q (q (w 0x147444a80e90332 0xf403388e10006 0x79407e8e6d02c6 0x5c46a80ff072a) (w 0x242443880131102 0xc3ee401791d6 0x2a3c4f1403d83ca 0x3a61cb87170e7a)) (q (w 0x1fec2f083790bcd 0x1d0c3a289410f66 0x26e45be413f8e7a 0x267c041800d166e) (w 0xc5454781ed01da 0x179c42f85a309c6 0x51e0018e230bc2 0x2dbc489423183ca)))))))) (q (q (q (q (q (q (w 0xedc1de8c0b0b9e 0x250467a8daf07aa 0x1fec3f987b50f2e 0x3d408080f90462) (w 0xc01e891d01d2 0x23540f288e1122e 0x23ac47d83191212 0x169c27481d081d3)) (q (w 0xe5c3618a69147e 0x79400186db0e06 0x746475890911aa 0x168c27183071749) (w 0x1fcc02c85e10bce 0xe5c145871702c6 0xc47081e5027e 0x2d3472c42318c06))) (q (q (w 0x25046d783f707aa 0x51c3fd87f30f6a 0xe5c0f289170006 0x74411880f5123a) (w 0x2304475890911aa 0x4c00b88fb01d2 0x25f448e401790e2 0x14fc41b8113023e)) (q (w 0x23ec0f280ff072a 0x168c5af40e991aa 0x172a0a3c14f168e 0x47c02c8b47144a) (w 0x247407e8e6d02c6 0x23540f2853f028e 0x23ec07488c101fe 0xf446a40e98c0e)))) (q (q (q (w 0x4341498038807b 0x2e5c56a86410a6e 0x247402a803d1182 0x3a444080470a7e) (w 0x21c400b88fb0c06 0x2352009c0131212 0x40bf40179772 0x2e34393874d013e)) (q (w 0x1b1400b8b610d72 0x6741c880610daa 0x1c7c3a8883f0332 0x38e44d087ad123a) (w 0x8941d18517056e 0x76407f86b3121a 0x21c448b80031102 0x194a000c0131212))) (q (q (w 0x1b4468a89b10d6e 0x1dac3fd8415073e 0x1d043a289c51282 0x58c2d385ad0e7a) (w 0x5e36180710e1a 0xe6460836d0ccd 0xc6409281211ce9 0x238448b88c10072)) (q (w 0x8ec54a403990e2 0xf63598b05121a 0x1dac1cf83850072 0x1d044e287171276) (w 0x21c4001873d0e76 0x2ee448e81ef11d6 0x3a0c1964055862e 0x1b5441f871f0d66))))) (q (q (q (q (w 0x2ee448e86c30006 0x257c10e8270813f 0xdb418c84030652 0x180c18b81ef1182) (w 0xec175864081d3 0x18cc4478399112a 0x1e6c359890d044a 0x197c0748331157e)) (q (w 0x271440089410da2 0x23ac47080030a3a 0x2ee448e86c303de 0x3a6438809f070a) (w 0x100c1b18475150d 0x23041b680391db2 0xf443888e1122e 0x1d9c3f988451e96))) (q (q (w 0xe3c1d080e90f1e 0x1540af809f070a 0x5c0f1885f062e 0x2ee40f7891d0d86) (w 0x23ac03888e1122e 0x21c448480130002 0x2f8c49e40178006 0xe629f8abf172e)) (q (w 0x2dc45f18893166d 0xe446083731226 0x2474359890d0a7e 0x235400b803d808e) (w 0x5e000801310e2 0x1c402ac13f02c5 0x794470800311d6 0xe43ee88c0813f)))) (q (q (q (w 0xe6023891d0006 0x21c400b81e5013e 0x5e00080131212 0x1dd454a86df0ec9) (w 0x11e07c81011b52 0xa341c782f91ab1 0x1c241ae877f008e 0x1acc48686330566)) (q (w 0xc18c80771892 0x3e408088e1122e 0x247436188eb00e2 0x1fd2023c8d51772) (w 0x23ac00185e7087e 0x19041c282ea80ef 0x22543b3803b0ed2 0x243411d8a9b152a))) (q (q (w 0x217c3cd86b3160a 0x230455f807709de 0x2384001851d008e 0x7bc47580f90202) (w 0x20fc1ea404791aa 0x89416781cd1b52 0xc6462486b3121a 0x23ac47089170006)) (q (w 0x23545dc891d0d86 0x1d6c34787e880ef 0x2a543b38769070a 0x1acc582890d0476) (w 0x217c03b88c10f36 0x7bc02381e302ae 0x3e408080f50006 0x242401e88eb11aa)))))) (q (q (q (q (q (w 0x13943da8164807b 0x294451f8a69107e 0x2472023c3970d86 0x245c00180470696) (w 0xe447581e511c2 0xf41f581e506de 0x24244388001002e 0x1fa2000c8fb0026)) (q (w 0x4e2a289591d32 0xa7a00bc5bd15d1 0x180c4af40398c06 0x1de3018784807b) (w 0x262204fc6031515 0x180c57940e98c06 0x436301849081fb 0x2eb2092c6031755))) (q (q (w 0x180c1f2414f8c06 0x66630182dc82cb 0x37ca0e6c60311f1 0x180c70441d18c06) (w 0x8d63018e688463 0x2c7a138c6031c01 0x180c74b428b8c06 0xa4e3018380851b)) (q (w 0x1e2a14fc6031bc5 0x180c15e42b38c06 0xb3e3018f40857b 0x68216cc6030b25) (w 0x180c1be41a18c06 0xb8e301839c85bb 0xa6a10ac6030429 0x180c4da429b8c06)))) (q (q (q (w 0xae630182b885d7 0x244209ac6030269 0x180c10442f98c06 0xbfe30183d88413) (w 0x2c92180c6031131 0x1c0410843058c06 0xce01988fa8423 0x446a870103f9)) (q (w 0x1cbc0a841fd91f6 0x22041d48001122e 0x23ec00081b703fa 0x399c0ab87dc82a3) (w 0x1c7c15688c10eda 0x2474528883f0f2e 0xc29e8595067e 0x7f41cb88710002))) (q (q (w 0x21a000c15111f6 0x258413b81518216 0x15344e041fd827a 0x150444d81fc84ef) (w 0x8620fec51d02aa 0x23ec1d181fd003e 0x230446a88810002 0x31ec00042ad9226)) (q (w 0x99219fc91d0623 0x1ee140828900f6 0x235400081fd11f5 0x99663d891c83fb) (w 0x1acc48682251ed2 0xc6448488810002 0x7f646081fd11f6 0x4140c3511189))))) (q (q (q (w 0x359a0fec8d503fa 0x16f409e838d149e 0x1c042f7820f0a92 0x446a81fd041e) (w 0x3ec081812e83fb 0x1cbc132412f8632 0xd2e0ef8001122e 0x7f41b1c8fb1102)) (q (w 0x1c7c097876c86d7 0x282441f82490f2e 0xc641ca83bf14a2 0xc28e81b7025f) (w 0x2204000815511c2 0x1bd4063897a836f 0x6dc097891d0b76 0x55447080030a3a))) (q (q (w 0x24242a481fd1102 0x31e000891306d6 0x220451d83b716b5 0x5542a085a31952) (w 0x436682e50a3a 0x413280c71182 0x2422063c8fb1212 0x7f447d88810696)) (q (w 0x6dc41c88c0836f 0x11a063c0c70002 0x23ac48b88e10006 0x7f4063888103be) (w 0x11e47d833f1212 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136353871495221),(1,14429167669),(2,2040039),(5,9445881520548568817864),(6,14631420108),(7,1013423726082072711),(8,940927521830949747390333493277),(9,9150598488687287804054),(10,999920074092650643),(11,123709555400887),(12,1008906931979452512),(14,4501491972985013379097),(15,38387195256940211869229097),(16,93097618525725993520513029),(17,59156649663194098976360092661241380869),(18,97018510872071210799415301),(21,16711688345),(22,7379382258549992243241),(23,9187505487084370067639),(25,136354543100105),(26,66497856797758229383905413),(28,12483674284),(30,12953575596),(31,7261984144513478249273217291558953),(32,17614319707708884206334880813940940817),(33,520008283728142271108881156262292670218312),(35,9150593985087391629365),(36,534847527736942039470343110802),(37,1013428126611644569),(38,57430138351365318950174864),(39,74960964882003268630421513),(40,515044717463179285298995593348),(41,4685959419219667189792),(42,1967621532471114880172802552528904),(43,7305658333200229924999),(48,1711427238538682397),(54,10330505473189151449105),(57,178283314408939000453610389508),(59,1153027619828400285),(60,616559429491383842711257882665),(61,4706088536082561923127191144701992),(63,905329640255578152),(65,79723788017704),(66,65289853509024612403519621),(67,84122438541352),(69,110510113595432),(70,84122371432488),(72,1117003217700716560),(73,110511187370024),(74,7379382251952721133609),(75,1013416031312650280),(76,30528070408622418444886021),(79,106115557081245),(86,42540001956142570159460586485468790917),(88,127008023060633),(89,66196547806157397262729348),(90,42540448171630335332982523550735368393),(92,1216014784571498502),(94,71938096854073946101915783),(97,5192868854842950934829979118469277),(103,11806281034482084618249),(109,1955580067739177500680),(110,4706083593994512175165444792426536),(111,9408839372927153684625),(115,1365185175439756402694),(116,1153027620096901280),(117,4685765758938131988502),(118,8043717261627418091656),(119,7010483406423381401742),(120,1153045214564819101),(123,3468379716619109343251),(126,1153061707238981804),(132,136903426236569),(134,1148544912331448513),(137,38385793119740276307656724),(139,140204444410039),(141,1022608598670229526448183894038),(142,954848892909838389),(146,12953534641),(151,21103583749081677173296270703094636568),(152,9372067503962657841192),(154,1148544910854660136),(155,16711360576),(156,828746454008995975),(159,84930617910645453140434976),(160,7933005263191407755399),(163,4361245487997119229122342325321757),(164,2150183025642303247206571399487492),(166,74961444515354237941719180),(167,140203236270257),(168,959350843269783592),(169,4501419918139888934932),(172,59488632143586669407084212438557589511),(178,1153061707239055532),(180,77379554490089513994887321),(189,38091568484944134254295981725026645924534653435920),(190,574474001590606467129653715023),(195,70125113921494776686878760),(196,8080543201829485658269),(202,574473699359210129510244614277),(203,15237582622516415488022),(204,67103500263154165560295572),(208,7121294479103190245517),(212,8117436682278578372753),(213,121510330744989),(215,633902378322638639239433740471),(216,5030532801246495283043705444106265),(217,7969898769482849132679),(218,7674638251220450508936),(221,16712015912),(223,66497967581805463070761108),(226,9445854489604351598632),(230,7121289990348714901657),(232,12819292332),(258,8117490736469223022727),(260,77379554359468630515884072),(261,7674714813513627435144),(264,8301904129064732852369),(265,421971238626495623837783361260723659489286),(266,136902151176349),(267,30226798351064124178899015),(268,16644743268),(269,4685968426419056189462),(272,16624574865259053319356424),(275,136903694753832),(278,3456759802112935742742340370331298469932892181),(279,95118829854760),(280,67102135280663800793243798),(281,774709854475821097),(282,100616858026134),(283,1026911433608568873),(284,1035932928863944745),(287,38387195238928562138816553),(288,14020912671778255814701),(290,76775349870719781284741294),(293,8377363106487111451337596602859560),(294,1459221259950268420),(295,6004321182859828938078344638955526),(296,100617059360808),(297,1040432680737505320),(298,100616522227752),(299,127005875298344),(300,77380661164109204261380241),(301,32038895686787773938122796),(303,591766774650192435390859231254),(304,136904298405928),(305,657605269384101928),(307,9150449853405432553513),(308,15975173135896802664489),(311,1540284404982276118),(312,77077581316609641717039261),(314,38385793119740276307787796),(315,140202162593945),(316,9150625510285655646232),(317,7969952819276588228761),(318,9408852909568586104989),(319,9150553451591233675288),(320,118210453495961),(321,8560081975006121230376),(322,26296424243129542303227924),(323,8560118009300832550952),(324,8560118009300698333224),(325,8191178622027387027601),(326,1013416031312650393),(327,17614096561584327188257083269163991089),(328,38085074311363111413989420),(329,8301967162414870962312),(331,77380439978838849571176488),(332,103915594154037),(333,1148524020469547165),(334,6789108968389319204997),(335,17114325164),(338,1013430876867109017),(341,89767428043307229095829545),(342,614087780653096150125230161973),(343,1013431426018943123),(344,16711688264),(345,1121502422369566877),(346,8744801627218558124072),(347,4685909873025555341337),(348,67102393526067036201074820),(350,12483698833),(351,31133566345106709893292054),(352,130302598029444),(355,9408771827179080302737),(358,118211393167513),(359,140750441873565),(360,15237452002731508555814),(361,4095636594410694066220),(362,42207532655818064186526375102639046791),(363,38387896201690914952224790),(364,990898032773144724),(365,255046176679795873351960272937),(366,70126220960337376543449245),(367,765078380150118639083020804137),(368,33249260523575288963399721),(369,140754602877100),(371,77379554463064067940032672),(373,968384434159108228),(380,549709759494818799651061268520),(381,959367336481046660),(382,1387138925357015081),(383,77380661164105354695614504),(384,9445602261083425579161),(385,5152286701149666038394332898271368),(386,1148519072331563158),(387,7674624743720103247912),(388,11879686184),(389,1148544913472233662),(390,1013427027636887685),(392,1148554258851471413),(393,1008892088639037473),(394,11879456808),(397,130870721258093759498199066),(398,614084151735684356859524358184),(399,8458527406012896049263390790877204),(400,8782545832198088765692615363829798),(401,41210449345230767934855319467030880309),(407,1121514518138265747),(410,1148541614803255489),(413,7563885725885284810792),(418,2150158270771006118243477641142318),(422,255041944922882352690147565590),(423,106115288719400),(426,101717107744808),(427,38386973864488879211847705),(429,1008889889078911009),(430,1787965337157812228),(431,58337681405927364815429672),(432,136902151184424),(433,74961333618673576485249077),(434,136901614051368),(435,7084382990301290471465),(436,46691283542408124866755894926242947092),(438,9150418326556760252457),(439,9150449853403419287593),(440,11806208974137992618001),(443,1013431975439507609),(445,1032507282617034218340138524713),(451,140203236270270),(452,1000352269719158940293994381341),(453,208914457567291),(457,96725429056282854917668884),(461,4501460453284643151904),(463,169328750534676),(466,5030594710340632617528804766785671),(467,1955580067739177459720),(468,1116978479695929377),(469,436899197473046560),(471,544751652071309446774061629493),(472,105565801119797),(473,869295895434543127),(484,12986944724889437282336),(485,8302034753246813757468),(486,1013427027905683604),(487,19084547268777612042464108115845945061534406016227072576528390),(488,1040437629144195247),(490,208913383776309),(494,66498779261061054354989096),(496,140203236507711),(500,144296839352532795393407993016485148786696),(502,262472305868950137101928120336),(506,31133566403657354145243156),(509,8560158545545769582632),(510,932349587209011350),(511,15385134050510213914643),(515,136903425179672),(517,4501419920888533762084),(520,1540300898059345987),(521,38386973832963681350492182),(522,1387137825308483604),(523,89464532510094128935411720),(524,19647332212729982784610326),(526,8194355942810861777645007618179094),(528,32039854985043498058162180),(529,8117526769666905841817),(530,9150566955790159380496),(536,66498890031626076663390340),(537,382494994515688989014953727337641728540692),(540,1182079706812448205713430045888460563857768473),(546,1648386740299874350),(548,1589821250023628820),(550,614083549412813082161459699861),(551,1148544912062472232),(552,136903425327168),(553,8191327264457945718919),(554,77076548127799228436258961),(555,1035945575865450695),(556,9408879935014238273736),(558,1035945575462789254),(559,1035945575865442438),(561,1148541614735728785),(562,99135754568058423864770628),(564,1753174),(567,8458309563629885174702225714749481),(568,436900847008841760),(569,62266579616683673146015888),(570,4095636594410358423596),(572,465523892125557326400481637227177852452868),(573,8043501078399138463784),(576,14500127188533453094978),(578,7969930299079092404264),(580,15053020595190753755202),(582,314473646016451016044577366048),(583,30528956027993187256893457),(586,1148545463630962895),(587,16711942240),(590,19732647277627339952648167053411237651606610903065),(591,14021110830164813267021),(594,1639370194458026028),(596,140204444344510),(597,15385039463372227321873),(598,3578961118363849564180),(599,101167351906349),(600,1153052362061488304),(601,2576140869556192473976843096408108),(602,1013427027905290373),(604,140754602909879),(606,15906668685),(609,124834577955048838641868832),(610,1783485376896278532),(612,96725429056282854917644313),(614,34894767854671321805733466409742792947035095285804),(615,115461603265173915722850359),(616,93094409386788946069331988),(617,41210429085107108116559043130914144309),(619,66498779261061054690648209),(620,959350843269857414),(623,9445777913566272692397),(630,16711843942),(632,262470492148165809933201719312),(633,14942295089804420415504),(635,119860794826885),(636,534852666298923245296348700805),(638,1013430876934627473),(640,2398355982999265525792),(642,8301827553025110147208),(651,1878054374484451348),(658,19184919452284423765732367536347693461026026544252730653130777),(659,1540298698364862486),(661,15237433991083321770006),(662,17047691390),(663,631418941572175005026937446553),(664,1044961021927202980),(673,12953460776),(695,262461726476630302804435681284),(696,20937430271891785886033951411335774216),(698,77075810226458299862294551),(699,129661795582611912733114394),(700,11363685274753373151252),(701,5152286703870634715870868393869454),(702,1022576859423557065249462099972),(710,9445746397715535241369),(717,12986944728737325260817),(718,8265136754348713410696),(719,31243031957005462884253126987209399862195376168985),(729,3579060193707361017881),(730,436900846472011805),(735,100615851245715),(738,4685909873026494865433),(744,1873533182335492113),(749,6247252051825083146680399672229929),(756,1148554256770580534),(764,1148536666665304217),(771,15638011944),(776,1012719580152844824450391343129),(780,108202919607636518030991401),(782,106115221610649),(785,1148554808673902632),(786,1044962120432017448),(787,1148545463832068262),(788,125907840344228),(795,1878060422603907092),(798,15638257704),(799,57430876266165912873386128),(800,9798992004),(805,118761685901447),(806,8043753310768690602117),(807,136904835670056),(808,9150634525732254580777),(812,210015244607582),(813,140202833707198),(823,136904298799288),(826,1720444883556638767),(827,1648378493358686254),(828,1148536666665328775),(834,1144045712428351662),(841,633902075611568394063201288385),(842,1153045214430617745),(848,1153045214564941969),(850,71334740884036637108084869),(853,1835104),(856,11363464595622852960301),(860,1441187618107924505),(862,103372308125991632708026390),(863,954848893110493205),(868,269902968640626434001976442908),(869,1720444882952609847),(875,28412966809694823700963348),(878,115465919361883271307444302),(879,15237582629110666403887),(881,3568500369119495685656052648375407914512433158),(888,75263934301249864729862270),(892,51177427936563469212387985891740778502),(898,1751936540138848260),(899,8191210140627708854419),(900,14499438108649850052614),(901,886396201694690895436865437737),(903,1116972981668618280),(904,1823994134176776196),(905,1842008532686258180),(906,3514711),(907,1878051626175340564),(908,8117526762517664342163),(909,62870636653085369849487502),(910,314470019017586194080850157604),(911,3547445),(912,18135842833758628912242693),(913,51177306242105847302383458256748167174),(914,140202833682585),(917,3481873),(918,1769972931565568044),(919,38387305775272318627741725),(920,3252501),(921,16711680064),(922,3350805),(923,65289853441461269392728214),(924,130872972229247861686247449),(929,3514649),(930,3547417),(933,8191286718313780134033),(934,3318043),(935,2629917),(936,3514653),(937,3547421),(938,3318049),(939,257522661627091298389806456873),(941,8080633274370245238932),(943,3252519),(945,68010268680581851062206621),(948,15385039471617692311593),(949,3481897),(950,1387144423049437204),(951,3547433),(953,2096699366778591360436673902787746598918488887900959481881),(954,1783483730447679532),(955,1116972981668667524),(956,1819512527466643500),(957,1842030525603495980),(958,32038895664264827462058000),(961,12617996332615961337863),(966,4021840609816753848364),(968,3137847),(971,3547447),(972,124825391327875845084078121),(973,968387731620339857),(974,14942340130748496445506),(975,1878068121400131634),(977,968384431072116881),(978,7748194933777994114737284500135990),(979,33551455035463848864268334),(980,32039854985043498058162197),(986,3547457),(987,3252549),(989,14094753694018206924847),(991,9445881507353825190033),(994,51509734987502575441508606129801043986),(995,3481929),(996,3514697),(998,297080352262427933156668006664191605575200020611039236),(999,9408961001456932167720),(1000,14610298737421724516418),(1001,1000352270494106844472881258528),(1002,126034354072493372836585513),(1003,51177428023221085793878941840464576518),(1004,55616491349509745183883285),(1005,51177427936563469212387987541813526534),(1006,4685887361625763520544),(1008,136903426236440),(1010,8523265061247782141992),(1012,136354073264332),(1015,1116993323170717828),(1019,9445804950009255690412),(1020,4685896380920115945494),(1022,936832844864520327),(1024,3416421),(1025,7121298999747529670801),(1026,3481957),(1028,255046176679795866753950859272),(1031,3481959),(1035,77682302390743850795761800),(1036,9445602264933259804712),(1038,1000352270494106844473350889489),(1039,2501112050171349155636760941938077218268548106326229696516),(1042,119998505593084561550655492),(1043,8301741978034516303912),(1045,19647258416744840498020384),(1047,210015244632126),(1048,2150190453584585897409895756611588),(1056,3137845),(1057,7674624745369370665000),(1060,29319919527904769506312224),(1063,55617339989817375044288552),(1067,8781713154505847472168),(1070,108203546796935026236317766),(1074,74961333821382844891734056),(1077,549492487161913373),(1078,41210449367516711768229467078165430325),(1081,7969930299079226761256),(1082,1031448023484866600),(1084,1035919733248090153),(1085,9150544427896418787477),(1087,68009936535594184767217704),(1090,8052809885368284702762095335383058),(1092,534855083523314630902953484420),(1093,118208037290131),(1094,38387195256937462955843609),(1096,29319919527919614054105110),(1099,140200686092433),(1101,101715093749800),(1102,4685909895569302077472),(1104,8449581680390233628820),(1105,534848433287459985336807456808),(1106,8486475169635620995239),(1107,31133566489222998286213145),(1108,569519521424225362099119063190),(1109,5152306513026551402355797151621161),(1110,4685932397622037225513),(1112,1031443075682607240),(1114,52),(1115,1032507282617047744532183425065),(1117,869295895434543239),(1123,8523224525002375233576),(1129,8376949633909195151592244694401028),(1133,4685909895566684561425),(1137,136349240836228),(1140,17114579137),(1143,4021840619162602684460),(1151,124825649627337670324174870),(1152,6493974569610130808872),(1155,936844940499099784),(1164,93702598165064096694992915),(1165,828762946817548328),(1167,12618036868861838114889),(1168,71334740861516989099909253),(1169,140204444491959),(1170,2892057),(1171,9408839379524223475862),(1172,210015244501054),(1173,945889557857517472536567668761),(1174,18135842811234582790307848),(1175,28412966809682178847457288),(1177,3383639),(1178,2810185),(1179,255044061059611549399232200712),(1180,31133308234815862091358230),(1181,3383607),(1184,3416445),(1185,3984933619668022165536),(1186,4501460470880117825568),(1187,4501473983878291431469),(1188,3468379716618840866835),(1189,4685896380920317272089),(1190,9150274186628532019249),(1193,136903896260761),(1194,3383679),(1195,116558501437572),(1197,1387137825643929625),(1198,11363568183911840456729),(1200,7969862735735947444360),(1201,13208364209916567396422),(1202,15503581224),(1203,14563876936),(1204,14563213336),(1206,2892061),(1207,136350247157824),(1208,11843381705806361255968),(1209,436899197472735254),(1210,1153047412648288296),(1211,3137889),(1216,115758705980227952252215369),(1217,1121513969188143287),(1218,140200082071702),(1219,29319919527919614859722784),(1221,89464237222577361335427080),(1222,3514721),(1223,2892097),(1224,250093206785087918140614320157),(1225,15827743316089871400992),(1227,9445746397714998370461),(1228,7969961814928018055304),(1230,9445881510652963987496),(1231,64382863780211486444625960),(1232,1927591222076416020),(1233,7010469897823791005838),(1234,1153058407294894233),(1235,2854841151513602780504632006087298004716585013),(1236,122060287959187),(1237,10330613552982870114321),(1239,7563957790077264994440),(1240,262470492037476332793191841836),(1241,7969952819276588195880),(1244,77077212075463599038013581),(1246,12986944728738600427593),(1248,140202229817497),(1249,8560262140434176327816),(1250,3416373),(1251,29319919505397767626555414),(1252,15237474523479968129046),(1253,127006345191559),(1255,15975173130948329078804),(1256,8301994186211859808392),(1257,123709488152729),(1258,3383655),(1259,255046176163273525740431646761),(1260,11437373169107428777991),(1261,1148541614534819993),(1262,7674552683927042113669),(1263,13208332683068834390054),(1264,981871040161447976),(1265,46528010429843071326261450809010233364),(1266,136901614297128),(1267,115465033918152339079282710),(1268,85837312131222542831747084),(1270,16711598134),(1271,140204444410049),(1272,31132533327436932286980103),(1273,130568674459805665699946528),(1274,1715904446934171668),(1275,337596332632975161379326110693165199728660),(1278,4501419918139754577940),(1279,1711437683899146269),(1281,7969898747490334834833),(1282,6267898462954479821070139384143925),(1283,1071984268623085677),(1285,84930433299070833855250452),(1286,11437553318590417354790),(1287,93393320049403090404974596),(1289,2398355981899552555040),(1290,93092785694959711948185629),(1291,4685887361626233339936),(1293,65289410679057909577621637),(1295,68010268667072701447536797),(1296,176479804293180),(1298,8560262144832491298952),(1300,4501442432289399406621),(1301,1121514518205350023),(1302,3137879),(1303,3449161),(1304,140203236270263),(1305,257520848090832965900962103304),(1306,38387896201690914952200230),(1307,99135717629532080812924953),(1308,3449129),(1309,4685909895567288737821),(1311,4501442453731889610784),(1312,1387141674270367780),(1318,16711352344),(1320,208915732856892),(1322,66497856833787026402869393),(1323,945824577910268267328631742508),(1324,1860038328989663302),(1325,29319919527907518889558048),(1326,9445602257235134111805),(1327,549492485215731741),(1328,314470321470415540720478142508),(1329,19647332235247982129446932),(1330,1013427027301343385),(1331,257515709381291294091886379016),(1332,4501442454832206544928),(1334,16711860310),(1339,4501491978483175751712),(1341,7674624745370176069774),(1342,28412966863738020437475350),(1343,28412966809694825110355993),(1344,1157562006184059030),(1346,208915397189701),(1348,96718751479049957876768785),(1350,122060489269405),(1351,140202431127709),(1353,119687567288493311217205314),(1356,314465182133603519358027694100),(1358,1585320401456832537),(1359,257522661221262924919569956886),(1360,1022608598670481767612419940439),(1361,140203706269879),(1362,140203706245310),(1363,2629913),(1365,250079908047615781915729231880),(1366,628943061603883831368224251945),(1367,11437445226701668032534),(1368,15237402456538739040278),(1369,19647258394216945212899336),(1370,10330505466592283009046),(1372,16711843940),(1373,10330415389651463372805),(1374,86321730322579),(1375,117110270566547),(1376,140203706269883),(1377,29319845655362830996938769),(1378,8191075030989150511246),(1379,136904835760200),(1380,140754602672223),(1383,11806353092076122742801),(1392,7674750854955835465861),(1393,124825428261900238379884582),(1394,8560302678878136598664),(1395,74961075566961964667256977),(1397,1148524020469465248),(1398,9445746394417134674080),(1399,9445746396066469290144),(1402,9445746394417134698656),(1404,9445746394416664912029),(1412,101167351193623),(1416,104466222637213),(1421,10330505474288394600455),(1424,63144820398664843545641655221726183456),(1429,1116971876787560489),(1430,1148524020133732502),(1433,140200082071705),(1438,9445881489759759892637),(1439,1148524020469465245),(1441,13208364209366677250121),(1442,8458022326779099100543935393898502),(1451,886471457437845056170932953120),(1455,4685909895566684586013),(1456,1441187617638162449),(1457,99135754491495030974652441),(1460,1441221704109482016),(1461,99135754568063921825587208),(1462,10920940888539839766533),(1463,140203236507838),(1465,3209972179399069605907),(1466,257506036793989633953746812936),(1470,932341890627543180),(1477,140203236335782),(1478,14905446628855839596585),(1479,436893148682518557),(1480,38387896201692564689485856),(1485,732917933985560745725237952520),(1488,19647332235236435579535368),(1491,9150557956290641444996),(1492,17114341471),(1495,99135754586070623149301765),(1497,1153027620231151761),(1498,9408852909568586064073),(1499,12618036865013211799574),(1502,136354073288905),(1503,4685909894469454888992),(1505,2941239),(1506,140754602934447),(1507,122408425186410819356295234),(1510,29319919527907518755242016),(1514,1585320400316006417),(1515,1585320401457127453),(1518,29319919473846178935898120),(1524,8560262138234951311495),(1528,38387896273767753061204000),(1529,210015244632158),(1532,140754602672303),(1533,936844940499099788),(1534,17181958319),(1536,886461786031288140784654999584),(1537,13134550210374361784393),(1539,11437445232199360462895),(1540,3456759802611396243640586916833859183545827332),(1541,3456759802610970293228846808983953707041439748),(1542,2398355982999265476630),(1543,7674638256168252850309),(1544,1117012568382750917),(1545,11806208974138261053457),(1547,140203236335814),(1548,1711434935858372661),(1551,12986944728737324933137),(1556,1117009815845118086),(1557,15101255833),(1559,127007486189734),(1563,8486475169636828758150),(1565,972878684850626695),(1566,29319919527919613383016470),(1567,1148524020201029785),(1572,4501419914291262627881),(1575,272378244514564324466885181462),(1576,3800421132487614603289),(1579,15200585535083281694728),(1580,9445795942809799827632),(1583,9445746396616224612497),(1584,1387141674270367764),(1586,67),(1587,1585320400517308441),(1588,21103644608690191010825628886476464148),(1590,10330505479785952755729),(1595,15503843529),(1596,8301967182757513920662),(1597,140202162692249),(1598,8302034753247350743200),(1601,1153061708313141438),(1610,19647332235249081641074710),(1612,8301958157414907936913),(1614,8302034753246813757597),(1615,9445881507353825247377),(1621,9445746394417000456352),(1623,9445746397716004708497),(1624,10330613570575056158737),(1625,14093884482798926438455),(1626,14905446628856175190060),(1628,17114652897),(1629,1013430876934512785),(1632,1878051626175340580),(1633,11437553318590417354774),(1636,7563957791726800871560),(1637,11806353092076257116189),(1639,886471457400942560273295024160),(1641,8302007711856162185364),(1643,2150165702038093076343659325390877),(1644,140200014823574),(1645,1441187619047645216),(1648,15053034108739421585474),(1649,9445746396616225054880),(1651,2576128490155799620174094440783916),(1652,262474421489161483201370275844),(1654,8486484173537817460935),(1655,62266801009150399167463567),(1656,1711434934784532525),(1657,58488181990143065556479070402932736032),(1658,1878051625705553965),(1661,65289410570969868984828037),(1662,8301827550826086908040),(1663,10330613552982870097937),(1664,3579060206902842753046),(1665,1950088878576943126),(1666,4686022490505305563183),(1668,1720444884026662999),(1671,257506036793989633953746829320),(1672,140754602958911),(1674,1585320400316342304),(1676,237503035179068),(1677,1153045214162247825),(1678,38385793119740276307787798),(1680,309073252423254391814554184356967377116581897896837164),(1681,136904298913975),(1683,136903760986136),(1684,1116979029519540358),(1685,8276094660117651752209828521984032),(1687,2150098845719631841347876782391300),(1689,140202833838225),(1690,2398315440155648008200),(1692,3984960646211910934569),(1693,1000352269719158943043713048608),(1695,954848886466486293),(1697,8744747577974843482260),(1700,11437373172956055117849),(1704,7969822190145161552008),(1706,38387195256937462955900969),(1707,215419702752330945951726510088),(1709,15237433991081509568537),(1713,1540282755446136851),(1714,65289853400915678338400403),(1716,77379554490085665703985309),(1718,124826276812127629019258942),(1719,8117414157133615939717),(1721,31133049917338539434254358),(1727,38387453524891685003911241),(1728,12987079838376689066064),(1729,122105418783589787157012497),(1731,180758892994059742028555821076),(1732,11363649245956354228265),(1733,68010268698597898839072796),(1734,126457260597391),(1738,169328750534692),(1739,14093884496543895789647),(1742,12618144960200965808201),(1744,3991977687542609296293890848427492571015880708),(1745,2150098845719447346883892655210500),(1746,1950091627691679780),(1748,2150098843603716459575852614696964),(1749,210015244501039),(1750,15089828501747556081668),(1751,11806353092076257058841),(1752,106113677393948),(1754,262474118076930293647676858374),(1755,14905541226988472623148),(1756,8117540287059971874949),(1757,99135754568056224639950865),(1759,14647106643980540108804),(1762,1148554809278275741),(1763,140203236532407),(1764,1711434935388610605),(1765,869295895434592406),(1768,11363649248705133256724),(1769,402911604467305548626650698080924291088388),(1772,8302007727800557510816),(1773,65289115526649130328965268),(1774,1117016417478811854),(1776,13134568225872583925796),(1781,88520953921552),(1782,140200082071575),(1784,10330320810210796642311),(1788,9445602264933327044641),(1791,17114456257),(1802,136351724003460),(1804,1013423728363749521),(1805,995412629462950021),(1806,136349710737540),(1808,1117016417478754461),(1809,12986944727637813633041),(1810,136354543165644),(1811,140204377366732),(1812,1116971878934913049),(1816,614085362469514625425823998102),(1817,257515709381291294091886362632),(1819,1148554259522642124),(1820,1387137824704405529),(1821,9408852904619978334365),(1824,1116971876787429401),(1825,8080633258976881049740),(1829,1117016417277452492),(1830,127005875363990),(1831,1153061708984229942),(1833,239478005721006349672821270983615739864671376789094404),(1834,15348154995619142377510),(1839,208913585365052),(1840,9150409305613543809165),(1845,8117288054694178087052),(1846,10330469431197724491796),(1854,1117018058960478249),(1855,1117003218775326857),(1858,18135842811238431282331656),(1859,15638257736),(1860,614084758006532751171349880980),(1863,60147527905544420282515464),(1866,7969822202790015082632),(1869,10330568516987066195975),(1873,9150274191577006022788),(1878,77380403053827703516528797),(1879,9445602261634724921489),(1880,136898996650116),(1884,101167352086678),(1892,1022608598670229528097451335705),(1897,10367642179909597126688),(1898,3468379739159299039239),(1899,1540300897656692758),(1900,11437553313092724973609),(1903,122406174444905658178486278),(1904,11363649245956488470569),(1905,11363649242107862032389),(1906,18135916674775919785852948),(1908,232759023736076107084845989908),(1910,1117002668414541833),(1914,26296350433634148407255060),(1916,30527775260712291088408584),(1918,123314344747334449559576642),(1919,2150158270771006118245676664365097),(1920,1387190602873348132),(1921,70125556787483128968192145),(1926,1010191112170163810792387452994),(1927,1365185175439622160390),(1928,812186592599971416576866459718),(1929,3657466509564589099473720602013188220797894722),(1930,15089733919008555704326),(1932,93696436884977388666396697),(1933,31133308234798268361678855),(1935,12618036868861837647879),(1938,107),(1941,140754602909886),(1942,136903627645111),(1944,1720444883154165807),(1945,4501442454829589045273),(1946,589386673542727774707744133008072867201028),(1953,4685909891718998056985),(1954,14647043593583743614985),(1957,12987079838376689000521),(1958,584377824726676274136057512110),(1961,8302034753247350751377),(1964,140203236507841),(1965,4685909891719199383577),(1970,9408879935014238224577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570054 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11e0238c2b0001 0x2434063c6b311f5 0xa04156891c836f 0x23ea0fec8d50002) (w 0x7f60fe82658622 0x22040ef8147008d 0x18a404488aa828f 0x23ea140c6451162)) (q (w 0x24741b188c1028e 0x402381fd04ee 0x402380b11212 0x21a019c0470066) (w 0x11e0ba8171020e 0x2c66cb89771e95 0x9fa0a3c6f705fd 0x401988fb02aa))) (q (q (w 0x4e414e88e283fb 0x59c2df88e284ef 0x44447d407d80fa 0x238a0b3c0010066) (w 0x33ec0b381411116 0xcc46a8201027a 0x50600081fd0a9a 0x41c17589c3174d)) (q (w 0x7ac09e84d319f6 0x2194000854d0066 0xcc00086070126 0x286c175410787d6) (w 0x143c0ff8d510906 0x243442f8645011e 0x203c3d5803f1512 0x24ec4e288010ed6)))) (q (q (q (w 0x99c506878f0f26 0xcc19883190486 0xfe1f580010a9a 0x222403e844d02dd) (w 0x153401981eb19f6 0xfc46080010286 0x7f40a08107123a 0xfe13289131212)) (q (w 0x38840b7864b1a51 0x80c2a482a5027a 0x21a03ec0010066 0x274c03e8d8d158a) (w 0xcc101813d0b7a 0xfa03ec001007e 0x12e00080330096 0x99c1f8879b1655))) (q (q (w 0x4f44548171076e 0x38842dc84531a52 0xe5c528883f0f6a 0x1654297891d0006) (w 0x12c46a807d054a 0xfc00085490406 0x1d8c009404b8066 0x80c2a4813d0b7a)) (q (w 0x4019803f0096 0x23ec0aa82788027 0x600980330002 0x22e2009c3951b0d) (w 0x2bb467640338212 0x346201fc9d315ea 0x12e1df839704d2 0x1c2a01fc1f7007d))))) (q (q (q (q (w 0x1cca03ec80b0d8e 0x21da083c00106c2 0x23f469383190b8a 0x150c11386fd00ee) (w 0x147408386af1192 0x3cb445c40778002 0x403b87330d5e 0x1abc2a388f080ef)) (q (w 0x403b8733044e 0x1abc4f788c880ef 0x203bc00100ee 0x223447e41078d5e) (w 0x59e47988690283 0xd4c15b82cf10ed 0x23cc11288b911fa 0x13b20fec8690dfa))) (q (q (w 0x59e35786ad02ce 0x1abc0b386ad03f9 0x23ca0b3c00100ee 0x22e20a0c4ed0282) (w 0x5044788547002e 0x1abc43486af0d5a 0x1ccc03b800102ce 0x5e00089ef0002)) (q (w 0x1cca005c6ef0015 0x26c200bc001002e 0xeec1e084e90b4e 0x2c451f8a69128e) (w 0x18b41cb86c3142e 0x13b446c88f30bee 0x239c47e81e51e4a 0xa5a03bc6ad0d5e)))) (q (q (q (w 0x23c42a386fb099e 0x294441a89550376 0x2c635788fd072e 0x5a0a0ca4d00ee) (w 0x1de001800100ee 0x151c37d8d1b10b1 0x20fc3da837111e2 0x41c47e839714a2)) (q (w 0xc000814100ee 0x41c4344077802e 0x484697407780ee 0xe5c18c8ee514c6) (w 0x1eb44a08e5e820f 0x32d46d78a5b0872 0x41c07f80f90e22 0x23dc4798099072e))) (q (q (w 0x2660f2831913e2 0x22e404c82a105c5 0x23d408b88e718ca 0x1abc37780050d5a) (w 0xc000801700ee 0x1abc00588f08133 0x293400080770132 0x348c1b3400b8002)) (q (w 0x7943ee88fc80ef 0x26409888b88133 0x562058c0b10d5e 0x1f6c135826d0d4e) (w 0x1e435f89fd064e 0xdc41fb885905e2 0x1ed43a2871f13aa 0x285c41f88350782)))))) (q (q (q (q (q (w 0x23f446c8a510d86 0x794058854b072e 0x22e4792800511ea 0x19ba03cc6af0132) (w 0x1e435788f100ee 0xac400180170162 0x2934000800b08c2 0xc240c340178002)) (q (w 0x22941b38eb100ef 0x19e45fe81af1352 0xac400282e30b9e 0x192437786c108c2) (w 0x400580170a96 0x30dc08e81728017 0x21c357813d1332 0x14197854f06ca))) (q (q (w 0x1d5c34f8a34802f 0x22e411f88ac80f3 0x1abc09b801711fa 0xfa00bc6af0212) (w 0x254c2a780050df6 0x31ec00bc017092e 0x26601588c8807f 0x1d5a058c03f09d9)) (q (w 0x17e43748435076e 0x23cc2fb862f0b9e 0x188c356803f0dde 0xcc058854f002e) (w 0x266443b4017807e 0x319428e88fd025e 0x24c00288f502aa 0x153c00b83650d5e)))) (q (q (q (w 0xce3578033026e 0x3444088bc71325 0x9cc3858779019a 0x3554155838f0efa) (w 0x2334112862f003e 0x254c00684990502 0x90c6828c49059a 0xcc632854f0632)) (q (w 0x1b0c4688005119e 0xfe00b802b11ae 0x28ac54082390691 0x140a18359134a) (w 0xac01f88b28163 0xfe00b80330162 0x8943b4807d0815 0xa04556890f0cc6))) (q (q (w 0x24541668953001a 0x1418c83970096 0xcc01f80170a9e 0x1e8c1128f0080fb) (w 0x2b3c1408855117e 0x254c3da871f001a 0xe5c36a883f059a 0xfc03e88c30d86)) (q (w 0x153c00280330162 0x30ac465403f802e 0x30ac485402b8056 0xcc01f802b0096) (w 0xac61588bc8057 0x5c01f80330162 0x4005854f1382 0x7540ad40018006))))) (q (q (q (q (w 0x73a001c85f1dda 0xe2005c34110f2 0x38947a940178306 0x24a46d5825a8057) (w 0x11e2019c5af12aa 0x27143a187150042 0x6c201fc78f0f2a 0x3ba203ec85f03c6)) (q (w 0x3b5468084891e2a 0x3361b4815c8163 0x12247a28f1507d1 0x7941d585a91526) (w 0x1aa44e440d18876 0xffc60541078e76 0x1b2c12080210c1e 0x250436183190672))) (q (q (w 0x12043d0410997e6 0x16403883c708f6 0x5a08bc15f073e 0x385447183fd017a) (w 0x13fc0608a7b181e 0x38540d08e42802f 0x267c1ee84030fd2 0x146c20d8a37069e)) (q (w 0x45c07a80170356 0xc5c08488c1157e 0x365c42f8671076e 0x307c7988bf31252) (w 0x1fc442581ef093e 0x1d1438f89410f8e 0x24cc38a88810f2e 0x3ccc3f387df0fc6)))) (q (q (q (w 0x17542d5856b0d7a 0x21c446a891711c2 0x448189130d86 0x1a544d340bd91d6) (w 0x3bb41db857f0a22 0x36c14281530cbe 0x220407f83a3003a 0xc64380891d0d86)) (q (w 0x23ac4388c510a86 0x42600089031226 0x27145588a5d18c1 0x45e0af873d0e76) (w 0x47624584fb1d59 0x18b43cb89471815 0x24343f383c30bee 0x168c43a86bd05ae))) (q (q (w 0x245c4708c9d1d5a 0x1b0c68283190e02 0x448188eb18a2 0x48643880f90202) (w 0x141c7128a8d0fd1 0x3bb408b8121025f 0x21c462885430876 0x474000890311d6)) (q (w 0x45a098c7010b2a 0x14447568121009e 0x150c08485950262 0x244c21d887118a2) (w 0x247447580011206 0x41c06d41098e02 0x23ac4818eed0006 0x57a001c0ff0002))))))) (q (q (q (q (q (q (w 0xd3c03880db020e 0x3fc00183170422 0x21c400088eb1206 0x11ac2758a60820f) (w 0x1f1c1cf84151b3a 0x1d044e2893311fe 0x10ec0af873d0e76 0x97a090c63100e2)) (q (w 0x243432887f70bee 0x10ec1e585a30d66 0x18c444085950e02 0x4bc098c8eb1226) (w 0x3d416c8409075a 0x240c470885f0242 0x244c438800111d6 0x1c044408595023a))) (q (q (w 0x2ecc1d681308243 0x25c09083170a22 0x23041e981071102 0x24244b787010212) (w 0x240c48988d5017a 0x32ba04bc91d0002 0x2f6776804f1c4a 0x7644848ddd1a65)) (q (w 0x3fc1d180031dea 0xe43880011206 0x2424497899f1c51 0x45c64185a301ea) (w 0x27c0278683178a 0x7bc5478b3f0fd2 0x31442a180031102 0x4481843b10e2)))) (q (q (q (w 0xf6c6ff86f711d6 0x1bdc56488908007 0x240c21d81d90b0e 0x21c41ed88eb0002) (w 0x37742838334820f 0x81471441099bfe 0x19342d188e3125e 0x2afc0d588e9009e)) (q (w 0x24242b581071102 0x230425c87e90212 0x25c37b8dff0006 0x235448189130876) (w 0xe438800111d6 0x13e6588925183d 0xce453e8513007d 0x127c58d82411b6a))) (q (q (w 0x20d439d87810fe2 0x182c634863d0236 0xf142d586c30632 0x5f201fcf430786) (w 0x1b745f9823b0c7a 0x1e5c4258a7f13b2 0x1f9c38a803b087a 0x1dec412835d1046)) (q (w 0x20d43c082410eea 0xfc08080f911a6 0x16ac7a183c50786 0xee18c860b0d86) (w 0x2cf4138836d0c79 0x1bdc7b2814f059e 0x16cc440803b123a 0x23ac48b88e11182))))) (q (q (q (q (w 0xee000890310e2 0x149201fc63d0c49 0xe7c24f89e71e62 0x24cc4aa81970ff6) (w 0x1cec3a289c51282 0xfc038815f0e7a 0x1b0c3058435086e 0xd3c463403f8b56)) (q (w 0x1d140af805900e2 0xc5c01f85290fce 0x245c470804f10be 0x16ac43888eb11aa) (w 0xfe0008903123a 0x231c45d80830c81 0x25e18b834f04ae 0x122436e8a2d1dad))) (q (q (w 0x10f43848f151036 0xf5423a4107886e 0x119c2ee84e519e2 0x5c0d5851b0836) (w 0x212c7988bf30ce2 0x2ad408385290e2a 0x1fc424f809700e2 0x234c41a873b0f82)) (q (w 0x217c07a8101062e 0x7bc55f804f007e 0x1b0c2d58f331102 0x23ac48b88e1123a) (w 0x15ac481860b10e2 0xec1e980010baa 0xec51888d50006 0x1a7201dc00311aa)))) (q (q (q (w 0x74776865f0a22 0x76438831901b6 0x1b7c1cf82411b69 0x1cf439d89c51282) (w 0x45c110815f087a 0x744408595017a 0x1c044758903122e 0x21c446083190002)) (q (w 0x182c31e85430d86 0x36c1678880803b 0xc64475807106da 0x2b201fc8711182) (w 0x13e31e85430d66 0x265c65780b30fd1 0x25e3808595023a 0xb7434e84bd0359))) (q (q (w 0x25c71286b30a0e 0x22041678595009e 0x1c0443880f501fe 0x2472027c63d0a86) (w 0xfc027899d003a 0x89410c401d8e02 0x1cf44e288711c72 0x47443d8472807f)) (q (w 0x165418b812505b2 0x13e38080010186 0x220407f803f02bd 0xf4c40c8071009e) (w 0x24244b78701003a 0x23ac46a80030076 0x100a001c8fb10e2 0x247200ec1ef013e)))))) (q (q (q (q (q (w 0x161c0ec8bbf0aea 0x94400e88810746 0x47c2a1834f0686 0xc09488c107a6) (w 0x448188d510e2 0x1f1c54987728077 0x1d041ae89c51266 0x88c274873d0e76)) (q (w 0x7647428e3302c6 0x18c4038843b0746 0x2fc2bd828a807f 0x2ecc00b809f075a) (w 0x35fc03e8671062e 0x17541e9891d0b56 0x7bc47589030876 0x13bc0f18e32812f))) (q (q (w 0x1fa4471820510be 0x37fc79581ab0c9a 0xfc4408abf012e 0x15ac1e9891711c2) (w 0x4481843b0baa 0x23ac318887100e2 0x10243288270807f 0x6ac3f482d91142)) (q (w 0x2afc04b8dff1e56 0x3d407f888103de 0x15ac1e98871007e 0x244c31880010baa) (w 0x814471403f91d6 0x25e0d5864d0fd2 0x71c05f81890071 0x6ac04b81850352)))) (q (q (q (w 0x7e455f8017012f 0x1f43388881062e 0x1b0c2d58d7f1e66 0x18c401f86f7123a) (w 0x23ac489843b0076 0xf4c0918127023e 0x21c400181291182 0x17542b588d51206)) (q (w 0x3d94486403b8002 0x3a145df8225123a 0x3fc1d1858703b2 0x23ac03880011206) (w 0x393404f403f90e2 0x2b60f783d30812 0x4940c183fd08e5 0x2ce0f783d3062e))) (q (q (w 0xf4c04b867d002d 0x5e0598abf03de 0x24742d580410431 0x4481891711c2) (w 0x5c42f86f710e2 0xfc44080b3015a 0x17542b5803b0fca 0x23041e9811f11d6)) (q (w 0x240c43880030252 0x368200bc8d50002 0x1a9c111821f13aa 0x1b41d38e850e76) (w 0x3fc318807103aa 0x34cc342403b8746 0x2ecc32882990962 0x1a8471286b3062e))))) (q (q (q (q (w 0xec42f8e191bba 0x21c448b88e11102 0x240c489843b0e02 0x38c201dc8eb0002) (w 0x167a01fc701132e 0x1c7c49989d510ba 0x197c30288070ffe 0x19442fb82250d26)) (q (w 0x126428386b3121a 0x168c2e18e25123a 0xec2ca811d007e 0x2384489843b0c62) (w 0x44758903122e 0x1b201dc70110e2 0x5e42bf81d51416 0x38641fe85f110be))) (q (q (w 0x21c407f84fb0b82 0x73c2988e24807f 0x393448680c90c6a 0x3a1410e82251396) (w 0x21c407f885f03aa 0x10dc27940418746 0x107c5d7876108da 0x1dac3e38dd3049e)) (q (w 0x8943198e390f0e 0x389424c86b3121a 0x377402080cb0d42 0x13c44083a3007e) (w 0x2064038803b0c16 0x5c484896f0e02 0x49c08f88eb11c2 0x4a446083d30246)))) (q (q (q (w 0x448188710006 0x2302001c8fb11aa 0x5e00089030b66 0xffc01082411815) (w 0x20d439d87810f2e 0x34240cb884d108a 0x19c43618f430786 0x9c416287f7123a)) (q (w 0x2384204809f075a 0x23040948319122e 0x17dc000890310e2 0x25141a2403b921a) (w 0x10940f18ef512e6 0x245c47084930982 0x240c43888c10252 0x3b4c4d8403f8002))) (q (q (w 0x5744b989450742 0x16ac36181291dea 0x1067a183c3078a 0x217c28784d715cd) (w 0xfc0d5804103c6 0x24342a1891711c2 0xf142d586c30d66 0x1bdc48e8f430786)) (q (w 0x230443880011206 0x1e5438a8f1e809f 0x9043bc8c0b0e22 0x3e42be88350f02) (w 0x16ac36183190202 0x25e7a183c3078a 0x6d448384bd1e99 0x78c42f80910a1e)))))))) (q (q (q (q (q (q (q (w 0x25c01f8041009e 0x3d0c2d583c50786 0x238437b891d0d86 0x23040008903122e) (w 0x150c303891310e2 0x13e0f786b3121a 0xedc1ed8f431239 0x22040f7804f0076)) (q (w 0x448186b3002e 0x181c48988711182 0x5e46a85430006 0x1acc00b82bf1219) (w 0x21c4460812911f6 0x5e48980011206 0x1c04285855105cd 0xee484896f11f6))) (q (q (w 0x5e00188d5002e 0x2474027c3b71e85 0xb3c16e8aeb0812 0x143c573409783de) (w 0x6ac42f8719015b 0x10401f838503c6 0x220448b88e118c2 0x23ec359890d0b66)) (q (w 0xf0c1e285ab0d86 0x21c400089031e86 0x78c6f8403f9182 0x1d6c483809e8083) (w 0x217c21280910a1e 0x3d407c87110082 0x841208779007e 0x3b2441a873b0f02)))) (q (q (q (w 0x1b0c7a183c50786 0x150c04b86f7123a 0x4a418c891711c2 0x23ec35984611d0e) (w 0x23042d9888103de 0x86000890310e2 0x362442f83851005 0xedc39d87811356)) (q (w 0x1bdc48e8f431d92 0x2434010836d059e 0x23ec44086b303de 0x230409483190b66) (w 0x240c2308e8710e2 0x235400b803b0002 0x22c1fd40178006 0x6e407e402184a2))) (q (q (w 0x3cac3f484df060a 0x161c5df891d1bfe 0x206420283850532 0x181c1e980011206) (w 0x220446a834f0a86 0x24742d58b5e807f 0x22040ec803f0dee 0x21c400b800311aa)) (q (w 0x190201fc0011206 0xfc55f801d0042 0xd3c2a1860707a6 0x5c00188d500fe) (w 0x13144f4402191f6 0x1d440358de1110a 0x3a1439088050e86 0x38e41d187870f12))))) (q (q (q (q (w 0x8940ec8b7301fe 0x448188e1007f 0x1fe010891310e2 0x197c42f850f0d31) (w 0x34246f08cff0ce2 0x1e244aa88050e86 0x21c419687810f0e 0x25e11280011206)) (q (w 0x1c746d686730911 0x25142388ce9125e 0x1b0c11281e300d6 0x2b442f40bd8b56) (w 0x40407c80bd015b 0x23842048385012e 0x240c0f78871122e 0x47c68740978002))) (q (q (w 0x217c0f1806b0166 0x2472061c2e9062e 0x102404b809f17f2 0x18bc43883d30186) (w 0x7bc359890d044a 0xcc4d84097957e 0x1cec769838f05da 0x78c67f8e8516ea)) (q (w 0x27cc3d240c380d6 0x1d943b789550066 0x2f41c7883104e6 0x2dcc4a280c30202) (w 0x16ac11281e300d6 0x17dc31786c3128e 0x143c18b8ae6817b 0x1bdc48e80bd10be)))) (q (q (q (w 0x1fc4408abf012e 0x245c47086b3121a 0xcc400188d510e2 0x44818913002e) (w 0x3852010c8fb0042 0xd3c3f288c70116 0x35ba03fc3d30a86 0x60c70a8c771c36)) (q (w 0xb7420481250166 0x118474383d3059e 0x10a04bc6b303de 0x1aa449989550066) (w 0x2aac39d838f0742 0x1ac1128cff1d0a 0x16ac36181e3128a 0x19fc74480388067))) (q (q (w 0x60c25e86970cfa 0x1d6c0d381ad177a 0x10e35984611d0e 0x2f620083d1013d) (w 0x13041c783a105a5 0x6ac5df889d17e2 0xcc07a80430afe 0x182c198891703c6)) (q (w 0x1acc486807f03de 0x3ccc4408097017a 0x28c448e86c30b56 0x1184000890310e2) (w 0x235400b80210006 0x3ccc4408abf015a 0x28c448e86c30b56 0x8446a80170006)))))) (q (q (q (q (q (w 0xce000890310e2 0x47c0f1806b1d1d 0x1a34059885f0c3e 0x220404b8033062e) (w 0x247436185ab1e66 0x21c42308e871462 0x8403f80011206 0x23ec46a8003002e)) (q (w 0xe46a80030076 0x25540cb8f310f4d 0x2a4a00bc73b1da6 0x1fcc7a28a9d1a2a) (w 0x48c1b4851702c6 0x245c47080ff069a 0x79400088eb1206 0x2aea010c8710006))) (q (q (w 0x36b478a806706d2 0x3b542c284890162 0x1b0c2d58bbf091a 0x207a019c39703ca) (w 0x40407c8f151a02 0x27dc0948c0d13e2 0x247454783970632 0x79421d83ab0066)) (q (w 0x245c000890311d6 0x21c400188fb11c2 0xee48980211102 0x2a8a03fc1e50199) (w 0x228404bc7e90d02 0x278477640ad951e 0x168c05640b380b2 0x15c449780f5121a)))) (q (q (q (w 0x79448b88e100fe 0x2cc47589030876 0x15ac47d891d151e 0x8444080030002) (w 0x25a05ec8711212 0x23842d180d10932 0x44758903122e 0x21c400188fb151e)) (q (w 0x278a061c0211102 0x240c48b88e106d2 0x21c40f2800111d6 0x32600180211102) (w 0x2b64508e270159 0x1f4065c70f13c1 0x3d4056890d0c5a 0x49c09180c30192))) (q (q (w 0xec4608abf017a 0xeac019891d151e 0x2384010888111f6 0x24240f2856b122e) (w 0x244c21d88710006 0x8647580011206 0x1ce42d2883f1641 0x95c54e83c918ce)) (q (w 0x145c46087ad0fe6 0x238407f85b30b0e 0xe5c43881e511d6 0xee00180011206) (w 0x1fc411a82a119e5 0x95c0588aa1023e 0xeec46084710b0a 0x16ac5df83570782))))) (q (q (q (q (w 0x23ac48b88e11eb6 0xe5c31e887103ca 0x1f600180011206 0x5843ce8585027d) (w 0x23040948c0d196a 0x4481891711c2 0x2b6001887103ca 0x2b405ec2570c41)) (q (w 0x259456080390542 0x18f42d185a50b52 0x30e33d80011206 0x4a461e85850161) (w 0x240c48b88e11182 0xe5c0f2847111d6 0x2f443880010006 0x19ec54780b30186))) (q (q (w 0x23ec31e807d123a 0x8401d888110e2 0x161c02a40219212 0x2aca01dc1e501fe) (w 0x2304056812905e2 0xc1cb887103ca 0x448185a90b4a 0x23ec24e821880ab)) (q (w 0x15ac1cb891703ca 0x242447580211206 0x238443880030002 0x24cc4ae85228043) (w 0x58c39e873b138a 0x240c44083a901fe 0x1f643880030002 0x29443dd84c919ad)))) (q (q (q (w 0x25041cb85af0b62 0x1d0c3d9873b12aa 0x1cf44e280ff073e 0x25d45a1890c815b) (w 0x196c37585070ce2 0x1bd40b283e71226 0x2754056891d1972 0x23ac48b88e10e76)) (q (w 0x3bd446085a30042 0xea4481888101fe 0xc1cb88710002 0x26843a8819c8163) (w 0x16bc2d887d10b12 0x2ac32d40b3872e 0x247437a816507ce 0x3d14071809b0166))) (q (q (w 0x1640fd8511062a 0x5740b1885f0246 0x245c47080b100da 0x23042d1802111d6) (w 0x240c44080ff1dea 0xe5c43880010752 0x2a3c13e406d8006 0x3ac47d891d0b2a)) (q (w 0x448188c10252 0x2c6001802110e2 0xfdc67082a70ef5 0x1b4c33a8b69017b) (w 0x25044aa87b314a2 0x1b0c39e873b0e86 0x3361f18c788193 0x36dc50b8ce114ed))))))) (q (q (q (q (q (q (w 0x1fa406682310542 0x1c442448499151a 0x47c0938dad11f6 0x58c0b08abb01f2) (w 0xe5c438891711c2 0x168c058802103e2 0x16c42d780030d86 0x2f2066c0011206)) (q (w 0x29443698b690f76 0x1d0c4a089550f66 0x16c4066873d0e76 0x240c48b88e10d86) (w 0x2f600183970002 0x1bd41f380f10cb5 0x241c70a8230819b 0x3bb44138511060e))) (q (q (w 0x33448e80bd00b2 0x7c42d188710162 0x5ea068c02100da 0x27144a080f90482) (w 0x86c3c782850596 0x4a478c83bf1a3a 0x36e36183970632 0x23ec55f8a8d0195)) (q (w 0xaa43dd877a8197 0x25543d9839f19c2 0x1d0c4e287170c6e 0x57c496873d0e76) (w 0x15a42f64107872e 0x1c3c06082f9055e 0xa2c183871b1086 0x36c06588c08213)))) (q (q (q (w 0x448189170b5e 0x217c03681930b46 0xc43880d103c2 0x4766b48568822f) (w 0x14440f886f5193e 0x48408b891c8243 0x406881e110be 0x168c010800310e2)) (q (w 0x4742f9406d80da 0x3fc056816281a3 0x245c47088810752 0x1c400080031206) (w 0x45e43888eb00da 0x1b4a08ecc511159 0x4be3618a510d92 0xfac1d78e610515))) (q (q (w 0x1fa435280948263 0x350c07680c10176 0x2a34098830f0e36 0x168c07a88fb0b2a) (w 0x78442f851103e2 0x840388117017a 0x23ac036811d1182 0x448188710006)) (q (w 0x61449087e88263 0x2546a181a50062 0x3042828e21005a 0xb6187871b014e) (w 0x41c08f828b074a 0x144408e88c10262 0x7c405e81e110be 0x245c47085b1022e))))) (q (q (q (q (w 0x168c01080011206 0xdbc43888eb00e2 0xc600183eb00da 0xea407f8ef51c9d) (w 0xe5c00089031102 0x247437a88710006 0x256010803100db 0x3340908e410161)) (q (w 0xc448e80950163 0x8400188710002 0xa8452b40318b46 0x371c21b8235123a) (w 0x1a8c489807d04ae 0x25544ae895b123e 0x1cf439d89c51266 0x3ba40b188c1023e))) (q (q (w 0x22041d480ff1dea 0x21c400088eb1206 0xc400183970042 0xe4c3eb88ee80fb) (w 0x271438b86370f66 0xe5c0b1873d0e86 0x35c26380b8812b 0x25543958bf301a6)) (q (w 0x207417987ab0f62 0x2e441dd83c10ef2 0x267c71240b98d86 0x26c05c885f0196) (w 0x16543bc82a1075e 0x1c2447d87110e52 0x25407a810101f2 0x3b545c883c10776)))) (q (q (q (w 0x23ac1f5891711c2 0x8403e81f1072e 0xc44a588c10d86 0x4481800310e2) (w 0x385438788268173 0x7c408440bd828a 0x1c3c55f88fa8197 0x2f40658e251992)) (q (w 0x78442f8511062a 0x240c4a588c10172 0xc400188710002 0x2e6010807d03e2) (w 0x2474058c5c30161 0xc43880010172 0x368a03ec07d0042 0x4c11180b98776))) (q (q (w 0x34d407b8ed51722 0x238444083a901fe 0xe5c43888eb122e 0x4481807d0062) (w 0x19da009c0030d86 0x162c5f98a37090e 0x2554517824d1982 0x1ebc1cd821f0cca)) (q (w 0x36dc02987ab0f5a 0x1ef43f68b8d0fa6 0x1c2478a87111036 0xeec04a810101f2) (w 0xe5c76a8b910782 0x89418f40cb8d86 0x105419684a71b56 0x271438b863712aa)))))) (q (q (q (q (q (w 0x3361cb873d0e76 0xb628881f10059 0x34e0f883a51d72 0x23ea066c0cd02bd) (w 0x33407a81a50b2a 0x2845fd80390306 0x47c0a58e15005a 0x78442f851101a6)) (q (w 0x4c0c981f10196 0x245c470894b1182 0x21c400088eb1206 0xdbc01880210baa) (w 0x4e00183eb00fa 0x2c2016c02100da 0x8400188710002 0x4e0168013123a))) (q (q (w 0x197c486867110ad 0x21343698dc917e6 0x1c446db89cf107e 0xea407f80f71722) (w 0xe5c48b88e11102 0x1444033805f0062 0x1c477683150042 0x240c43888eb0026)) (q (w 0xb600186c30002 0x2f402fc5b70515 0x230401689e1060e 0xc00089031296) (w 0x23ac03880590062 0x21c40098eed0a22 0x37742b4402d8042 0x34cc64f83e7058e)))) (q (q (q (w 0x3ba4460811f03f6 0x22041d480ff1dea 0xc1cb80011206 0x4c77685110062) (w 0xb448e86f510e2 0x38dc06840318042 0x1bd401882071992 0x144418a802d123a)) (q (w 0x4c02c8eed00e2 0x21c400088eb0042 0x122404e80b28027 0x16bc0318dad06ba) (w 0x3fc05681630b62 0x3772010c123024e 0x7ec01580510182 0x2894215802110be))) (q (q (w 0x39b447d855115ca 0x2b40b180590a16 0x245c00985ab1212 0xea444080ff11c2) (w 0x448188710006 0xb612b82348043 0xfd44fe84a30841 0x24344898065044a)) (q (w 0x84322863b0c0e 0x16c436180ad02c6 0x240c48b88e10b5e 0xea400984610002) (w 0x220407f8003072a 0x1284278402190e2 0x1eb44f48c67019e 0x268438b8751131a))))) (q (q (q (q (w 0x16942d485870076 0x1252018c0ff072a 0x24346ee8ef90c0e 0xc47d86b3176a) (w 0x1ba201dc8710026 0xaec15a8283067a 0x594303830918b2 0x15443df40518dea)) (q (w 0x144035885f11f6 0x3bd4460803b00b2 0xe5400980011206 0x1bd443880ff0006) (w 0x247401889090077 0x238444083a90042 0xc0008903122e 0x168c009846110e2))) (q (q (w 0xc61cb84328043 0x142c0f88a1f11f5 0x168c48185ab1212 0x14600080130042) (w 0xc609f85850061 0x2a4c2c2844917a9 0xaf2033c06306ba 0x217c0f68ae7124e)) (q (w 0x47c093812300ce 0x2afc018816302ba 0x245c4708ef51182 0x16940f283970b46) (w 0x23ec5478bbd0b52 0x14448e88710006 0x4c00089030042 0x36542ff861280cf)))) (q (q (q (w 0x149c14884451832 0xbbc65a88211b5a 0x304c3ce848919d2 0x1ecc2c28daf07ee) (w 0x27144a0893313aa 0x1cf439d8743027e 0x1b62fb81e5072e 0x1f62448585091d)) (q (w 0x244c03681611b5a 0x245c47084250186 0x16a42d281e5072e 0x240c028891d151e) (w 0xc47d86b3121a 0x40400980010042 0x2b6438806701f2 0x16146ca8eff07ed))) (q (q (w 0x1d0c09f89c50f66 0x582058c3970e7a 0x89402a80b11bda 0x245c47080ad06de) (w 0x16a42d281e507d6 0x24344818051123a 0x400188fb0d66 0x3c5403e405590e2)) (q (w 0x1614660405b80b6 0x3c541fb84890f5a 0x3b402e822505d2 0x16402d885f084a) (w 0x24345de806700aa 0x16a447d86b3151e 0x245c47081e50b4a 0x841cb88711206))))))))) (q (q (q (q (q (q (q (w 0x247400180010026 0x16545da405580a2 0x15448488fb00bb 0x168c0108051123a) (w 0x11245eb40218026 0xc1ca80210b0e 0x146438888101fe 0x19c41748607140d)) (q (w 0x2fcc35c86e31832 0x25543a187ad107e 0x1e043c489c50e3e 0x23ec359890d0fae) (w 0x24743618a990782 0x2424285891711c2 0x48c093801300a2 0x841d480ff1dd2))) (q (q (w 0x240c0018881072a 0xea02ac8710002 0xea444080550b86 0xee02889090006) (w 0x146287831515cd 0x2fcc2618dc90965 0x1c7c4aa898d107e 0x25143eb87810f12)) (q (w 0xd5c36183c10776 0x11c448b88e1123a 0x840f28ee9024e 0x24340008903072e) (w 0x21c400188fb0d66 0x58c273803080ab 0xe5c0f2847117ba 0x37441e783f68063)))) (q (q (q (w 0x27144a087b30ff6 0xe5c39e87430e8a 0x33a452c406783ca 0x1aa472989450f56) (w 0x11c4193839f0d46 0x3ba409380670246 0x1792033c39703ca 0x27144c687ad019e)) (q (w 0x19c489407d8f12 0xc403e8dd100c6 0x2a3c21288e1122e 0x240c0f2803b00aa) (w 0x243401083970002 0x4c43888fb0d66 0x95c66c40318006 0x47c77a88c10062))) (q (q (w 0x840f28ee900aa 0x44818003072e 0xdbc4c2403190e2 0x230408f80550062) (w 0x240c0f28ef51dd2 0x8443883eb0002 0x15e2018c003072e 0xbcc3d68053138a)) (q (w 0xd743888775103a 0x17a02ac39700c6 0x217c2858425060e 0xd74257877480bf) (w 0x15402f836f00ca 0x47c093809500b2 0x245c4708ee91292 0x4481801307d6))))) (q (q (q (q (w 0x230401889090076 0x2a641dd83c10226 0xc010839710e2 0x2f402f4055923a) (w 0xbea02fc85f0122 0xe94031c8fb061a 0x17c1b7885f03e2 0x240c48e894b1182)) (q (w 0x21c402a81e10002 0xec01889090042 0x15600183eb0026 0x230402a814b00c5) (w 0xc4484803b1296 0x8400089030026 0x1560018871123a 0x4c2858e3b11f5))) (q (q (w 0x15401889090076 0x3c541378d2a8063 0x3b4c22189330ff6 0x584497873b0e8a) (w 0x17e3da80ce80ab 0x2a8438887ab1039 0x244c00b82570082 0x23040f2891711c2)) (q (w 0x139c02d40179eb6 0x33a402a8041938e 0x40448b88e1002e 0x25141cb847101f2) (w 0x4481891d0d86 0x2434010800303ca 0x21c401888fb0d66 0x207200bc0130c0e)))) (q (q (q (w 0x36b4388848912e2 0x14442f8017024e 0x3e4080891711c2 0x794361894508e2) (w 0x4c359890d0042 0x230401d8397157e 0x240c001891d1eb6 0x21c401888fb0002)) (q (w 0x1c447698e9a802f 0x5c1cd8db71362 0x11c44a283c10776 0x7941cb86c306ae) (w 0x84001891711c2 0x1acc48680f90202 0x2474438803111f6 0x287a00bc0011206))) (q (q (w 0x142c1e681f11c4a 0xec00980171212 0x5e01888fb01ea 0x10d42208c171225) (w 0x2302028c4e7138e 0x244c3138d5b04ae 0x1cec0368435008a 0x12240b0892f1e2a)) (q (w 0x30f42c2805100b6 0x3e4080891711c2 0x79401084710db6 0x1acc48680011206) (w 0x10943038003072e 0xc447d8a8f0026 0x11601d801710e2 0xb412b807711c5)))))) (q (q (q (q (q (w 0x25a016c607089e 0x17fc6ca40519c4e 0x304c16487750716 0x25041258daf07ee) (w 0x1fcc3f887b50e3e 0x33a427385e50ff6 0x244c02884990912 0xd7455f875d005a)) (q (w 0x49c6d688c10e12 0x1094022811f0252 0x3e4080891711c2 0x240c0f2802108e2) (w 0x4c359890d0002 0x23ec5478003072e 0x5c01d88710062 0xdc455389aa805b))) (q (q (w 0x16417480ec808b 0x14618c8d571056 0xc3c75c8e61075d 0x1444608abf15ce) (w 0x2a3c5de80f503da 0xfac1b780170076 0xb411288490afe 0xc447d86b3121a)) (q (w 0x448180210026 0x21c400181e5072e 0x355c08f85e88043 0x8442f806b008a) (w 0xfac016836f044a 0x5c47d86b3121a 0x7940008903072e 0x24ba001c00310e2)))) (q (q (q (w 0x172010c4710082 0xc48483cd1c6e 0xc407a88fb002e 0x3872001c0130076) (w 0x7d44b08177022a 0xc641218a9e8027 0xb61ee8e1c802f 0x36ac26589bd0f4d)) (q (w 0x263435e85291dae 0x20f44998955032e 0x23842c389ff106a 0x240c48e85ab11d6) (w 0x18341ff40318002 0x1edc19581051e22 0x1f4433182a90e6a 0x2fcc6cb8ce70912))) (q (q (w 0x1f1c42586d31252 0x1f8c38a871f1282 0x10ec35e87e70fbe 0xc0aa891711c2) (w 0x448185ab11d6 0xd201dc3190d86 0x18f41298289013e 0x217c277803b1226)) (q (w 0x15fc2c08585005a 0x387400d891d11d6 0x4440b6813b1182 0x150c61f80311102) (w 0x234a016c00303ea 0x1b5441a89330d7a 0x5b470e801b005a 0x16ac0fa88eb11c2))))) (q (q (q (q (w 0x247436180011206 0x30fc01888810222 0x2af2016c0030a86 0x44401680870266) (w 0x150c61f80311102 0x51a016c8fb0006 0x259c00940358a86 0x1184049803b91f6)) (q (w 0x2354001889b005a 0x1061fc8a54805b 0x2202022c0171181 0x236c47d89670e6e) (w 0x4481891d0b56 0x3d6448e40518006 0x1b9a02ac5a30b56 0x16e37b867b07b6))) (q (q (w 0x1fc4369849f0bb5 0x312202ec8350f02 0x132c3d384750b0a 0x24cc0cb826f0a52) (w 0x1fe41e283c300ba 0x2472031c3190d86 0x154470806300b6 0x230418c8d731226)) (q (w 0x240c475800306a2 0x2ccc02240658002 0x2474489843b0c62 0x448185ab00aa) (w 0x24e403140458006 0x5b409d88c100cf 0xc444088fb0222 0x23ac00188e1123a)))) (q (q (q (w 0x30f2035c0011206 0x220442f858703ba 0x1bdc61f82cf062e 0xc0fa806b00db) (w 0x44818065008a 0xc5c12c406b91d6 0x1dc6dd885e80ef 0x5c3f188c10f8e)) (q (w 0xc21d86310d7a 0x5e000890311d6 0x10ec3188ae318ad 0x7412e891300ef) (w 0x217c0c184ef024a 0xd0c13b823b009a 0x230409d83d3157e 0x220447d811100ce))) (q (q (w 0xc470891d0062 0x194022806b00b2 0xc647580011206 0x30fc00b814f1225) (w 0xc02280310dee 0x6da00bc06511d6 0x2abc3c789c51dc2 0x244c00183511182)) (q (w 0xba417081b68063 0xc45998c3f1182 0x19c402a89130006 0x1bdc2d183db0dd6) (w 0x448185ab123a 0x434713830a808b 0x18c48e804d87b6 0xd4401888c10c16))))))) (q (q (q (q (q (q (w 0xc000890311c2 0x142018c045002e 0x23c044885f1c3a 0x1b423080030076) (w 0xc00089030062 0x238a00bc045002e 0x6cc0448e1d1aca 0xb2009c1f50026)) (q (w 0x5b200bc8d5002e 0x21c0b6402d9852 0x11655e80868063 0x23ec440811102da) (w 0x14600181f50b0e 0x13bc19387d910bd 0x20f438f898d0bbe 0x16ac36186d5107e))) (q (q (w 0xc642a18c3f123a 0x7d4000890311d6 0x47c001889b00a2 0xb2031c8d5002e) (w 0x236c47d885f011a 0x7448e88810b56 0x9541288543187e 0x18c46083d30686)) (q (w 0x5c08f88d503ea 0x448180031136 0x24c01d8002805b 0xc44d802d08c2) (w 0x90c03c402d91aa 0xee18c843b0c62 0x10ec318879918ad 0x1b72031c4ef00de)))) (q (q (q (w 0x1e743cf8821108a 0x19621b851f042e 0x1b72033c6330431 0x3b84410878112aa) (w 0xc6421b80650f3a 0x106020803c80cb 0x1b2c36986631a41 0x255436f87c7107e)) (q (w 0x3b843c087870e3e 0x238403280c7121a 0x16ac47588c1122e 0x247436180011206) (w 0x34141e1805c80cb 0x16ac18c87990076 0x39f4032403b8d86 0xec2c08585018e))) (q (q (w 0xd4446088eb123a 0x17600089030006 0x255452086cb0425 0x20fc41a87970e3e) (w 0x1b0c02e806b8daa 0x245c470891d0b56 0xd44460812d0256 0x17600089030006)) (q (w 0x228442f816b135d 0x16c489865100c6 0x1a0c5e284b10b46 0xb643f48aeb013e) (w 0x23ec4408111151e 0xd44460857f0b0e 0x1bdc48188eb03ea 0x1294232405b9bfe))))) (q (q (q (q (w 0x1c4c36c88150912 0x88c4a087c90e0a 0xbf4520880b1022 0x19c431882df0c32) (w 0x1484375891313ae 0x168c2d285a900aa 0x4b4095891711c2 0x448183db0dee)) (q (w 0x1b143898efc80ab 0x134436a8b6d0bbe 0xb7c41a87650fe2 0x10ec31882430f32) (w 0x16c02a83871226 0x245c470805d07b6 0xd44460812d0256 0x448188eb0006))) (q (q (w 0x15646a8017005a 0x11dc48982dd0085 0xb64486816f003e 0x220435984230222) (w 0x15fc2c388fb12ce 0xc0fa83511182 0x1b2c3e2401f88c2 0x1c7c4aa86df1482)) (q (w 0x1b5441f88350f2e 0x245c2d586c3003e 0xd4446080011206 0x2a3c3f4401f8006) (w 0x23ec4b3888104f6 0xb7a021c4610b0e 0x1c2a02dcee10c5e 0x202c331851f05a2)))) (q (q (q (w 0x34e42fb805b0f02 0x6dc1218ee10ed2 0x37fc021804d1226 0x47c095801f123a) (w 0x448183511182 0x5c46a80550006 0x19c47d401f805a 0xec198806511d6)) (q (w 0x23ac48e85850b02 0x1b0c03580011206 0x245c470891d0b56 0x4481812d0256) (w 0x72c2d180628077 0x53c42f837f1226 0xf6c0748317024a 0x7d401d86f7187e))) (q (q (w 0x240c475811f0006 0x13bc03b403b8002 0x8ec12e885f1226 0xb641a1801d04ee) (w 0x5b402c83d3157e 0x23ec44082010222 0x24742d5857f0b0e 0x23ac46a803b1182)) (q (w 0x5c08f802d003e 0x7600089030006 0x1cb2021c63115c5 0x15dc40d82a106ea) (w 0x1e9c33b8dcb0a26 0x13a41a1823b0086 0x36ac6c08f4b076e 0x25544c6892917e6)))))) (q (q (q (q (q (w 0x7436a8835107a 0x238448e85ab0d86 0x240c475811f122e 0x7c01d88c10002) (w 0x2cb446a8017005a 0x2354001803b1182 0x7c0168017023e 0xc2ac8012802f)) (q (w 0x5c00f88d511f6 0x5e70e82b88027 0x174c74487e9015e 0x23841db8ce70982) (w 0x760d6891d122e 0x10dc272802908cd 0x26c403482230652 0x8f42b7871f145e))) (q (q (w 0x28d4095884d108e 0x161400e87f91252 0x245c470857f0b02 0xe3c36183190b56) (w 0x2204088875b0742 0x23ec1c280030746 0x240c48e85d511d6 0x18ac5b5401d8002)) (q (w 0x255408d8a2f0dba 0x13bc6c087f10fea 0x7e2d5893900de 0x7a4680847517e1) (w 0x1de44118755003e 0x1fe448983c50ef6 0x16ac47589171272 0x1b7200fc91d0d86)))) (q (q (q (w 0x13bc0318d8112ee 0xb5401c40298b56 0x217c02080a700ea 0x1c4400d86410052) (w 0x23843bd87791046 0x4440fa85d5122e 0x23ac1a888c111f6 0x3b62016c91d1206)) (q (w 0xae201dcf310f22 0x13042e98e89007a 0x6b40d38183005a 0x4443ad85d50e32) (w 0x1c4400d88fb03ea 0x6e47089170ef2 0x3040d1803d038d 0x217c18b8b7d014e))) (q (q (w 0x6c0d584c10052 0x4b401d877b1046 0x7400f811f0256 0xe8c1c783a11102) (w 0x230447d81f50d86 0x55448b889b06a2 0x4c1c288d50006 0x4481891d11d6)) (q (w 0x15fc0df80508037 0x4443ad831d1b02 0x263447d83a31102 0x100c1db89291096) (w 0x23542a1800303ea 0x16ac00d8013070a 0x4481891d11d6 0x3a242608028805b))))) (w 0xb6413b81cd10be 0x4440fa86c30e32 0x1ec8eb11f6 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,16644243509),(2,2040039),(5,4665503911648129457602633107906601),(6,14631420108),(7,1013423726082072711),(8,940927521830949747390333493277),(9,1116946038197289013),(10,999920074092650643),(11,614085361879074683386166714500),(12,1008906931979452512),(13,76775940031411149341196341),(14,42208019398977160904984926812652347433),(15,190088020437194456401099280153296609113320006697025558),(16,79327843672022517256893425487865961877162786038128657),(17,59156649663194098976360092661241380869),(18,97018510872071210799415301),(20,498194489141381155871491864638288979894289),(21,74961702841850857367634065),(22,76775940031362768614891560),(23,9187505487084370067639),(24,55616491349509745386078248),(25,172881056756109266322494697055827215687705),(26,1148524018388901928),(28,12483674284),(29,38386973832958183658086441),(30,18380874281430555589956058477901885089180004933674702545018921),(31,2089338282383718856872394670448665),(34,5792966772361092210728),(35,65288783381671362860073000),(36,534847527736942039470343110802),(37,4685887361625763520553),(39,7047228246641877639193),(41,4685959419219667189792),(43,7305658333200229924999),(47,15975245195140443283465),(48,1711427238538682397),(49,255044968012293730547548889105),(51,1117009812623269929),(57,178283314408939000453610389508),(61,4706088536082561923127191144701992),(62,765076264197771317465816637449),(63,17614360272525975631232482474752917524),(65,79723788017704),(66,65289853509024612403519621),(69,110510113595432),(70,84122371432488),(73,110511187370024),(76,136903425990720),(90,42540448171630335332982523550735368393),(92,21103644531931259114162261711701196804),(100,46691709480439255471478450337119436832),(101,95042365984715678741376919120295913932949208028094472),(109,172881056492413175117270219640576531439632),(110,4706083593994512175165444792426536),(111,9408839372927153684625),(115,1365185175439756402694),(117,4685765758938131988502),(119,7010483406423381401742),(120,1153045214564819101),(126,1153061707238981804),(146,12953534641),(151,7707630118197689647706457076367388),(154,1148544910854660136),(156,828746454008995975),(164,2150183025642303247206571399487492),(166,74961444515354237941719180),(167,140203236270257),(168,959350843269783592),(178,1153061707239055532),(180,77379554490089513994887321),(202,574473699359210129510244614277),(204,67103500263154165560295572),(213,121510330744989),(218,7674638251220450508936),(221,16712015912),(226,9445854489604351598632),(230,7121289990348714901657),(232,12819292332),(260,77379554359468630515884072),(261,7674714813513627435144),(264,8301904129064732852369),(266,136902151176349),(268,16644743268),(275,136903694753832),(278,3456759802112935742742340370331298469932892181),(279,95118829854760),(281,774709854475821097),(283,1026911433608568873),(290,76775349870719781284741294),(304,136904298405928),(305,657605269384101928),(307,9150449853405432553513),(308,15975173135896802664489),(314,38385793119740276307787796),(315,614073875866217661653094383761),(317,7969952819276588228761),(321,8560081975006121230376),(322,26296424243129542303227924),(323,8560118009300832550952),(324,8560118009300698333224),(325,8191178622027387027601),(326,1013416031312650393),(327,17614096561584327188257083269163991089),(328,38085074311363111413989420),(329,8301967162414870962312),(333,1148524020469547165),(335,17114325164),(344,16711688264),(345,1121502422369566877),(350,12483698833),(352,130302598029444),(355,9408771827179080302737),(359,140750441873565),(365,255046176679795873351960272937),(367,765078380150118639083020804137),(381,959367336481046660),(382,1387138925357015081),(384,9445602261083425579161),(385,5152286701149666038394332898271368),(388,11879686184),(393,1008892088639037473),(394,11879456808),(397,130870721258093759498199066),(398,614084151735684356859524358184),(400,8782545832198088765692615363829798),(401,41210449345230767934855319467030880309),(413,7563885725885284810792),(422,255041944922882352690147565590),(426,101717107744808),(427,38386973864488879211847705),(429,1008889889078911009),(430,1787965337157812228),(431,58337681405927364815429672),(432,136902151184424),(434,136901614051368),(440,11806208974137992618001),(443,1013431975439507609),(445,1032507282617034218340138524713),(452,1000352269719158940293994381341),(469,436899197473046560),(471,544751652071309446774061629493),(472,105565801119797),(473,869295895434543127),(486,1013427027905683604),(496,140203236507711),(502,262472305868950137101928120336),(515,136903425179672),(520,1540300898059345987),(521,38386973832963681350492182),(523,89464532510094128935411720),(524,19647332212729982784610326),(526,8194355942810861777645007618179094),(536,66498890031626076663390340),(546,1648386740299874350),(552,136903425327168),(554,77076548127799228436258961),(555,1035945575865450695),(556,9408879935014238273736),(558,1035945575462789254),(559,1035945575865442438),(561,1148541614735728785),(564,1753174),(567,8458309563629885174702225714749481),(568,436900847008841760),(570,4095636594410358423596),(578,7969930299079092404264),(580,15053020595190753755202),(583,30528956027993187256893457),(587,16711942240),(596,140204444344510),(597,15385039463372227321873),(598,3578961118363849564180),(602,1013427027905290373),(604,140754602909879),(614,34894767854671321805733466409742792947035095285804),(620,959350843269857414),(630,16711843942),(635,119860794826885),(636,534852666298923245296348700805),(638,1013430876934627473),(640,2398355982999265525792),(642,8301827553025110147208),(661,15237433991083321770006),(662,17047691390),(673,12953460776),(710,9445746397715535241369),(717,12986944728737325260817),(718,8265136754348713410696),(730,436900846472011805),(735,100615851245715),(744,1873533182335492113),(771,15638011944),(776,1012719580152844824450391343129),(782,106115221610649),(785,1148554808673902632),(795,1878060422603907092),(799,57430876266165912873386128),(800,9798992004),(807,136904835670056),(808,9150634525732254580777),(812,210015244607582),(826,1720444883556638767),(853,1835104),(856,11363464595622852960301),(875,28412966809694823700963348),(878,115465919361883271307444302),(881,3568500369119495685656052648375407914512433158),(888,75263934301249864729862270),(892,51177427936563469212387985891740778502),(899,8191210140627708854419),(900,14499438108649850052614),(901,886396201694690895436865437737),(904,1823994134176776196),(906,3514711),(907,1878051626175340564),(911,3547445),(912,18135842833758628912242693),(913,51177306242105847302383458256748167174),(914,140202833682585),(917,3481873),(919,38387305775272318627741725),(920,3252501),(921,16711680064),(929,3514649),(933,8191286718313780134033),(934,3318043),(935,2629917),(937,3547421),(941,8080633274370245238932),(943,3252519),(949,3481897),(950,1387144423049437204),(951,3547433),(954,1783483730447679532),(955,1116972981668667524),(956,1819512527466643500),(957,1842030525603495980),(961,12617996332615961337863),(966,4021840609816753848364),(971,3547447),(972,124825391327875845084078121),(974,14942340130748496445506),(980,32039854985043498058162197),(986,3547457),(989,14094753694018206924847),(995,3481929),(998,297080352262427933156668006664191605575200020611039236),(999,9408961001456932167720),(1001,1000352270494106844472881258528),(1002,126034354072493372836585513),(1005,51177427936563469212387987541813526534),(1008,136903426236440),(1012,136354073264332),(1015,1116993323170717828),(1022,936832844864520327),(1024,3416421),(1028,255046176679795866753950859272),(1031,3481959),(1035,77682302390743850795761800),(1045,19647258416744840498020384),(1047,210015244632126),(1056,3137845),(1057,7674624745369370665000),(1060,29319919527904769506312224),(1063,55617339989817375044288552),(1077,549492487161913373),(1078,41210449367516711768229467078165430325),(1081,7969930299079226761256),(1087,68009936535594184767217704),(1099,140200686092433),(1101,101715093749800),(1105,534848433287459985336807456808),(1107,31133566489222998286213145),(1114,52),(1115,1032507282617047744532183425065),(1137,136349240836228),(1152,6493974569610130808872),(1164,93702598165064096694992915),(1165,828762946817548328),(1167,12618036868861838114889),(1169,140204444491959),(1171,9408839379524223475862),(1172,210015244501054),(1173,945889557857517472536567668761),(1175,28412966809682178847457288),(1177,3383639),(1178,2810185),(1179,255044061059611549399232200712),(1181,3383607),(1184,3416445),(1185,3984933619668022165536),(1186,4501460470880117825568),(1189,4685896380920317272089),(1190,9150274186628532019249),(1194,3383679),(1195,116558501437572),(1201,13208364209916567396422),(1203,14563876936),(1204,14563213336),(1206,2892061),(1208,11843381705806361255968),(1209,436899197472735254),(1216,115758705980227952252215369),(1217,1121513969188143287),(1218,140200082071702),(1219,29319919527919614859722784),(1221,89464237222577361335427080),(1223,2892097),(1224,250093206785087918140614320157),(1233,7010469897823791005838),(1240,262470492037476332793191841836),(1241,7969952819276588195880),(1244,77077212075463599038013581),(1250,3416373),(1251,29319919505397767626555414),(1253,127006345191559),(1256,8301994186211859808392),(1260,11437373169107428777991),(1261,1148541614534819993),(1262,7674552683927042113669),(1263,13208332683068834390054),(1264,981871040161447976),(1266,136901614297128),(1270,16711598134),(1272,31132533327436932286980103),(1274,1715904446934171668),(1281,7969898747490334834833),(1282,6267898462954479821070139384143925),(1287,93393320049403090404974596),(1289,2398355981899552555040),(1290,93092785694959711948185629),(1293,65289410679057909577621637),(1296,176479804293180),(1298,8560262144832491298952),(1300,4501442432289399406621),(1303,3449161),(1305,257520848090832965900962103304),(1306,38387896201690914952200230),(1307,99135717629532080812924953),(1308,3449129),(1309,4685909895567288737821),(1311,4501442453731889610784),(1312,1387141674270367780),(1318,16711352344),(1320,208915732856892),(1325,29319919527907518889558048),(1327,549492485215731741),(1330,1013427027301343385),(1331,257515709381291294091886379016),(1334,16711860310),(1341,7674624745370176069774),(1343,28412966809694825110355993),(1346,208915397189701),(1351,140202431127709),(1353,119687567288493311217205314),(1361,140203706269879),(1362,140203706245310),(1367,11437445226701668032534),(1368,15237402456538739040278),(1372,16711843940),(1374,86321730322579),(1375,117110270566547),(1377,29319845655362830996938769),(1379,136904835760200),(1380,140754602672223),(1383,11806353092076122742801),(1392,7674750854955835465861),(1397,1148524020469465248),(1399,9445746396066469290144),(1404,9445746394416664912029),(1412,101167351193623),(1416,104466222637213),(1441,13208364209366677250121),(1442,8458022326779099100543935393898502),(1451,886471457437845056170932953120),(1455,4685909895566684586013),(1456,1441187617638162449),(1457,99135754491495030974652441),(1463,140203236507838),(1470,932341890627543180),(1477,140203236335782),(1479,436893148682518557),(1485,732917933985560745725237952520),(1488,19647332235236435579535368),(1492,17114341471),(1499,12618036865013211799574),(1502,136354073288905),(1503,4685909894469454888992),(1505,2941239),(1510,29319919527907518755242016),(1515,1585320401457127453),(1524,8560262138234951311495),(1529,210015244632158),(1533,936844940499099788),(1534,17181958319),(1536,886461786031288140784654999584),(1537,13134550210374361784393),(1539,11437445232199360462895),(1540,3456759802611396243640586916833859183545827332),(1542,2398355982999265476630),(1543,7674638256168252850309),(1544,1117012568382750917),(1548,1711434935858372661),(1559,127007486189734),(1565,972878684850626695),(1566,29319919527919613383016470),(1575,272378244514564324466885181462),(1583,9445746396616224612497),(1586,67),(1590,10330505479785952755729),(1598,8302034753247350743200),(1610,19647332235249081641074710),(1612,8301958157414907936913),(1621,9445746394417000456352),(1625,14093884482798926438455),(1626,14905446628856175190060),(1629,1013430876934512785),(1632,1878051626175340580),(1633,11437553318590417354774),(1636,7563957791726800871560),(1637,11806353092076257116189),(1639,886471457400942560273295024160),(1641,8302007711856162185364),(1644,140200014823574),(1645,1441187619047645216),(1649,9445746396616225054880),(1652,262474421489161483201370275844),(1655,62266801009150399167463567),(1658,1878051625705553965),(1662,8301827550826086908040),(1664,3579060206902842753046),(1665,1950088878576943126),(1672,140754602958911),(1674,1585320400316342304),(1684,1116979029519540358),(1693,1000352269719158943043713048608),(1695,954848886466486293),(1700,11437373172956055117849),(1713,1540282755446136851),(1718,124826276812127629019258942),(1721,31133049917338539434254358),(1729,122105418783589787157012497),(1731,180758892994059742028555821076),(1733,68010268698597898839072796),(1739,14093884496543895789647),(1742,12618144960200965808201),(1746,1950091627691679780),(1748,2150098843603716459575852614696964),(1750,15089828501747556081668),(1752,106113677393948),(1756,8117540287059971874949),(1759,14647106643980540108804),(1762,1148554809278275741),(1772,8302007727800557510816),(1773,65289115526649130328965268),(1774,1117016417478811854),(1781,88520953921552),(1788,9445602264933327044641),(1804,1013423728363749521),(1806,136349710737540),(1808,1117016417478754461),(1809,12986944727637813633041),(1810,136354543165644),(1811,140204377366732),(1820,1387137824704405529),(1825,8080633258976881049740),(1829,1117016417277452492),(1834,15348154995619142377510),(1845,8117288054694178087052),(1855,1117003218775326857),(1866,7969822202790015082632),(1873,9150274191577006022788),(1879,9445602261634724921489),(1884,101167352086678),(1898,3468379739159299039239),(1903,122406174444905658178486278),(1905,11363649242107862032389),(1906,18135916674775919785852948),(1908,232759023736076107084845989908),(1914,26296350433634148407255060),(1921,70125556787483128968192145),(1926,1010191112170163810792387452994),(1927,1365185175439622160390),(1929,3657466509564589099473720602013188220797894722),(1930,15089733919008555704326),(1932,93696436884977388666396697),(1933,31133308234798268361678855),(1941,140754602909886),(1945,4501442454829589045273),(1946,589386673542727774707744133008072867201028)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570054 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xc5c5be80a70399 0x6ac260802910be 0x1dec08f8823007a 0x7401d8881003e) (w 0x1b0c1d1838f0742 0x55448b88fb03ea 0x4c1c288d50006 0x4481891d11d6)) (q (w 0x49200ec02d0036 0xd0c20183170c7e 0x7e10083d30276 0x7446083a31102) (w 0xe1446a80030036 0x18c489401b8026 0x2bac44b814f10be 0xd418088c11752))) (q (q (w 0xe8c44082010dee 0x448188eb0036 0x4c1c288d50006 0x42c08a87768037) (w 0x28d200eca03039e 0xd7c14383b70476 0x226c2a180930c0e 0xe8c440801b070a)) (q (w 0x16ac00188d50026 0xc6436180011206 0x1c2c5e18aae8053 0x213411d8d02805b) (w 0xb448986dd185e 0x39fa016c4c10632 0xb408f816f157a 0x9ec486875b0fd2)))) (q (q (q (w 0x8042ac86b30222 0x235447d891d0006 0xe8c440801b070a 0x1dec41186c30b56) (w 0x240c48e80290076 0xe3c48b83a10002 0xd4400f401b8026 0x22041c2801b1182)) (q (w 0xc46a80130746 0xa6c1ed8b108037 0xe8c440801b11aa 0x39a009c013070a) (w 0x104c3b68325025a 0x32cc51d884d0e3e 0x55418c83bf072e 0x24742d580130006))) (q (q (w 0x136200dc0011206 0xa605d801f8216 0x16ac00981df16bd 0xb60008903123a) (w 0x4ec0f58abf0061 0x23ec018c11106aa 0x2204001801b1182 0x263c5674035805a)) (q (w 0x204751403b8b36 0x1062ce81aa807b 0xebc1878cc90299 0x10e00181111c86) (w 0x10a026c3e30605 0x4c1f585d50082 0x2ec0c189a28083 0x29c47181d10072))))) (q (q (q (q (w 0xf402680410142 0x37ac09d88fb157e 0x16ac001803b10be 0x23ac00d88c1123a) (w 0xd42ea80011206 0xe5c01688810026 0x39fc0b740358026 0x23ec4b38abf0222)) (q (w 0x10e0f5813b08c2 0x2304001802d1102 0x52200dc0350036 0x33042558cdb0206) (w 0x1b1c4d887b50e2e 0xbcc17787fb0fe6 0x161c5c78e23147e 0xe540ef891711c2))) (q (q (w 0x16a42d280131182 0x23ac27780011206 0xd6052833a805b 0x138c161865f1285) (w 0x13642180a3045e 0x1fa405f818f0071 0x7cc3a581cf0396 0x179c4b6819a80a3)) (q (w 0x303c06c84e30136 0xe202ac179037a 0x14402a80df0706 0x7cc01a804d053e) (w 0xd618a8587011a 0x5e40cd874f07e5 0x73c0e4809b076e 0xcea026c0bb1202)))) (q (q (q (w 0x63401c87e90156 0x73c0e580bf0316 0x15604681f30e96 0x18ac5498c030e45) (w 0xa0c1ae89c51002 0x4b43d681030476 0x1404150869f043a 0x284c64a83f3095a)) (q (w 0x1541db829f14be 0x3874026864101ca 0xec42c38315006a 0xb442f81f3011a) (w 0xc48b88e10b46 0x77c0c9801b07d6 0x4c4608319072a 0xb6000890311d6))) (q (q (w 0xa8c38f83210e45 0x1fec095812d0666 0x30f452d8bcd1092 0x2384016858717ae) (w 0xc641ca81df122e 0x448180131182 0x10641f08912805b 0x240c475801b1ae6)) (q (w 0x4c18c81df0002 0x36fc0128388809b 0x1fa424c8a930f3a 0x7c0b6803d031a) (w 0x73c0e580bb02f2 0x77c48b88e10e96 0x16942d18013072a 0x7cc00089030b52)))))) (q (q (q (q (q (w 0x36a2012c11f0006 0x140415086c70446 0xedc14f8a5f1426 0x217c026812b004a) (w 0x23842d185871586 0xe540ef801b122e 0x23ac46088fb0632 0xb413380011206)) (q (w 0x3cd2012c01307d6 0x1fec09583bd0446 0x30f452d88490d8e 0x942c3886b17ae) (w 0x240c48b88c1005a 0x4c1ca81df0002 0x4ec1aa8984804b 0x142440b8aa2805b))) (q (q (w 0x7cc0b28051014a 0x13604083e70276 0x38c25c868b1549 0xa5418780a30322) (w 0x72c0048081009a 0x261f3813b03e6 0x19b422c82370585 0xaf43f4800b0156)) (q (w 0x6344c28cd90072 0x2ec00486410316 0xb1c0e781cb017e 0x161c561885f03e6) (w 0xf9c0c983eb0762 0xe54012802d0276 0x23ac00980030036 0xbc414840098002)))) (q (q (q (w 0x296c5e686c70592 0x242d1858710d6 0x245c0128331005a 0x77c00d86db0006) (w 0x261a004c013072a 0x2e0ef85870b6a 0xe5c66d8d8307ed 0x14545db8918804b)) (q (w 0x29040138dbf020a 0x24ec49989c50eda 0x1d7c01287ab0f5a 0xe5c549879d0e62) (w 0x3302013c5a90b4a 0x19943cb8717045a 0x250c3fd87f30cc2 0xb61cb85851a2a))) (q (q (w 0x3c3a01cc08d13c1 0x1db45208d630f06 0x1fec3f8871f1266 0xe442f80270bca) (w 0x2384547831d005a 0x6c0018155122e 0xe5c004888111d6 0x23ec00980011206)) (q (w 0x88c3e68a92804f 0x2b0c4158585043e 0x16941cb831905ea 0x39c20e402d8b52) (w 0x276417e876d1482 0x1eac3d6893b138a 0x1361cb83191a76 0x277453d83b7002d))))) (q (q (q (q (w 0x1fec27f80c104d2 0x1e7424c8d150fd2 0x16942d4802d10be 0x7ac47588e10b46) (w 0x2204013804d151e 0x4c00488c10036 0x4481800302aa 0x39ac13b4017922e)) (q (w 0x1fa40d5811f0152 0x4440f584c11a02 0x4b40738716805b 0x345461e88490fe6) (w 0x217c016879d0b0a 0x13400b803b08e2 0x55448b88e1151e 0x99c1cb88eb0006))) (q (q (w 0x240c0048881004e 0xfac46080010036 0x23ea00bc8fb0026 0x6c0018039151e) (w 0x79c42f80091102 0x6aa013c013002e 0x249c00a82bd16fa 0xb608889b904ee)) (q (w 0xc04080a10081 0x4c0f3885f03a6 0x692026c0091102 0x60471380a90b32) (w 0x13470e88e3005a 0x6c00181110272 0x217c0e980091102 0x9c133801703ce)))) (q (q (q (w 0x5e47d801307d6 0xc00488810062 0x1cac05b80d4804f 0x2b3c2d187b1039e) (w 0x1bc27782f50076 0xf40548040805b 0x2afc016885f08aa 0xc0f583e70276)) (q (w 0x220400b839711d6 0x4c013801b0012 0x13417d402791f6 0x115428480a90ffa) (w 0x220400b801b07ce 0x9c0f3885f0012 0xf2016c0030026 0xb42b2816f0b7e))) (q (q (w 0x2a428487fd1a52 0x217c1f3813b08aa 0x5c01381d303ce 0x175400180091102) (w 0x2600080130036 0x26c465a86c714bd 0x36fc20c40178f3a 0x271467a8ee3196a)) (q (w 0x2a4c3ce80250f5a 0x161c1ca8319091e 0xc8a012c5a90b4a 0x7cc06e8e1d003e) (w 0x2384012885f006a 0x230448183eb122e 0xe54359890d0002 0x26cc71380930026))))))) (q (q (q (q (q (q (w 0x2430380030ab2 0x3ec0bf40258036 0x1c7c3a983270336 0x2743a68061107e) (w 0xc6400b8cb50cc2 0x5e1de8587072a 0x9e67a82f30ba1 0x5e2c38319002e)) (q (w 0x6d478180371c39 0x7cc18a850f003a 0x301c489401d90be 0x1c4449d8b8b0ef2) (w 0x8ec114822b0d8e 0x297c095812d0f56 0x106466585011426 0x4481891711c2))) (q (q (w 0x1acc48688c10632 0x240098881072a 0x36fc295402d8036 0x21cc1158835086a) (w 0x144c5de8a290daa 0x240c470856d0d8a 0x156446083190002 0x24359890d0006)) (q (w 0xc62c38013072a 0x244c77180fb1811 0x2dbc3cb871f0e2e 0x139c2f187fb0fe6) (w 0x23843ba8031002e 0x4481801b122e 0xe54359890d0632 0xee41de83b70b0e)))) (q (q (q (w 0xc6401380131182 0x742c380131182 0xec4012802d076e 0x24c4d986071c4e) (w 0x156400d801307d6 0x5e44080030012 0x7cc61d801f02ed 0x264417a885f011e)) (q (w 0xfac440801704ce 0x156446083190026 0x24359890d0006 0x10ac1338484802f) (w 0x2ef470e80891436 0x4440f58a8f10da 0x6c00983eb002e 0x5e00180090ab2))) (q (q (w 0x1fa470e842b09f1 0x44413d8a8f10da 0x79c0ef885f1102 0xc2ac801703a6) (w 0x2400d801307d6 0x246c00f401791f6 0x181c0ca87ef02e6 0x4049813506aa)) (q (w 0x242ac801b002e 0xa4070401b8006 0x7609d81f302de 0x217c174808f0a1e) (w 0x33043d68b6107ee 0x22040ef83950b0e 0x89400980030ab2 0x24359890d0036))))) (q (q (q (q (w 0x240018043002e 0x5c2004c8fb002e 0x83c70e88a3003e 0x226c484887f0aaa) (w 0x2400188fb11aa 0x17d46718c108027 0xa4191401795de 0x155418a808d19fa)) (q (w 0x2bbc725401b83ee 0x155437a89db1956 0x37742f6402583ee 0x33f400d81c30182) (w 0x217c2888315011a 0x9448e872f03b6 0xfac460891703ee 0x2448485550026))) (q (q (w 0x392c2f640138006 0x12d401b8e251c86 0x29942ca82030aaa 0x1144e8401b8222) (w 0x24484801b1c3a 0x4c44080030222 0x6e0c281988027 0x3a52009c01311f5)) (q (w 0xd540fb8cd302a2 0x4c00489090aaa 0x722009c8fb0006 0x1632013c19f018a) (w 0xa63808dd91c4a 0x244848555041e 0x7dc001402d8006 0x9d2018c0091212)))) (q (q (q (w 0x5c407a801f129a 0x99c1ca803102ea 0x4c440802d11aa 0x2448485551182) (w 0x10c42fa40358006 0x36e40b882670e02 0x80c4e885950222 0x24242aa8013006a)) (q (w 0x4201ac0030012 0x330c3c789c51282 0x245c440802d11aa 0x1c0400b40118632) (w 0x29942ca82030aaa 0xb61bd8218802f 0x23541cb8cc30f1e 0xd408f8011002e))) (q (q (w 0x230418c88eb0026 0xc00489090aaa 0x2401289088023 0x46008891d0006) (w 0x5e712801b0fd1 0x23ea00dc0271a51 0x155447d40118022 0x9e00489090006)) (q (w 0x242401888fb0052 0x1332014c0030012 0x294420b85830b12 0x250445b8a390cea) (w 0x1eac3d687af12aa 0xbd40ed8b6100a6 0xe8c361802911aa 0x9c48b88e111f6)))))) (q (q (q (q (q (w 0x220448e89130c62 0x217c475801300de 0xd4418b8210806b 0x24342378e54806f) (w 0x8ec34882330c12 0x7416080ab096e 0x7c01e87fd00ae 0x4400089030216)) (q (w 0x317c47580130c62 0xc288802b096a 0xaf201dc0091212 0x2fec12280f30316) (w 0x5bc25b8651007a 0x115c01d851b0d66 0x4c00084fd0056 0xe8c01a8511004e))) (q (q (w 0x2448489130062 0x20ba018c8810006 0xedc4aa84e10ce2 0x3864060883508ba) (w 0x3774528800f0b82 0xe8c09d80310afe 0x220448e800111f6 0x242400880350a22)) (q (w 0x1872007c0030012 0xc6008800306a2 0x2d843d6802d11f5 0x4c42f803111aa) (w 0xb647583a3004e 0x7c0b780591735 0x211437083b71396 0x894319837b0ece)))) (q (q (q (w 0x17b435985a3121a 0x14441d1813b0d86 0x4c48e801111f6 0xb4106802711d6) (w 0x244848881001e 0xc6c23a40278006 0x20bc15081790f76 0x7440e487b512aa)) (q (w 0x30441f8835076e 0x294426085c11c32 0x4ec013857f1bba 0x83401b88d511f6) (w 0x182c1d186c3005a 0x2424001891d001e 0x3e44080110012 0x9e4c5846f0ecd))) (q (q (w 0x242400780250005 0x5a007c8fb0012 0x4ec2168e2518fa 0x4441cb8027121a) (w 0x80c2aa859514ca 0x4c17a88eb00de 0x2424007828d11aa 0x5e00180110012)) (q (w 0xf4053830f0a09 0x5609d80150516 0x38940608a7b0515 0x962cb8e210276) (w 0x4c4758067002d 0x29ea00bc85f11f6 0x34a464c83af0382 0x5471280a90ffa))))) (q (q (q (q (w 0x3c1018011051a 0x242400b85110006 0x5c28880250012 0x24484800f0406) (w 0x122007c0030022 0xf4c6ed8cef01de 0x2432008c13b06a2 0x387400d4015942a)) (q (w 0x76c3974017821e 0x6c01488d48037 0x2474440885f122e 0x15fc5108b608037) (w 0x157c1bb85ed11aa 0x541e640258a16 0x1eb44e288fb0d66 0x235417a81db07ee))) (q (q (w 0x9471285c10022 0xe8c361801b1182 0x3c2af801303ee 0x247400489090006) (w 0x1c1a008c88110be 0x5bc1f88e7f076e 0x230441f813b0f6a 0xe5c0258a51002e)) (q (w 0x23542bf8e2105ea 0x157c00983771b16 0x242410181930a16 0x56001800f0012) (w 0x54712827b11f5 0x4442f891d0abe 0xc00780091212 0x82c25d8e248023)))) (q (q (q (w 0x14342af83771976 0x7c47d4015811e 0x541338c3b02ee 0x3c047855f0026) (w 0x244848011041a 0x377447d40138006 0x23c009813b0526 0x244848011001e)) (q (w 0x1a4400e40158006 0x17d401588fb144a 0x14342af8013002a 0x44106800f011e) (w 0x1c9400180091212 0x244848003001e 0x2611187208007 0x712007c09910d1))) (q (q (w 0x462ae86ff0c9e 0x34044e38f151e19 0xc6409486d713e2 0x184466784888027) (w 0x5639e87f31016 0x5e37f83610411 0x36a00dc941025d 0x252c07585af03c2)) (q (w 0x260c45c401d8252 0x26140a28640803f 0x11c50d8956804b 0x92013c1eb06ca) (w 0x5a012c9850296 0x390c4f0401787b6 0xa014c0830142 0x852015c00114da)))))))) (q (q (q (q (q (q (q (w 0x159c113402d86c2 0x1abc00140319192 0x11843578030806b 0xc6000800302aa) (w 0xc01882b10e65 0x3bd41db8df88063 0x13c6d84037850a 0xe141d1840d080a)) (q (w 0xa244278eb88077 0x20c131403d862a 0xb469f403d807a 0xd842a1803b006e) (w 0xda016c0030056 0x5c69f88770746 0x260c45c802d11fa 0x150c1b080110aa6))) (q (q (w 0x1bec0158001044e 0xc01887330006 0x213449584968023 0x3c643ca87970e2a) (w 0x5e01580110006 0x1c8c4ef824705ed 0x1e0440783ef18da 0x2ac43c987ab0e76)) (q (w 0x10ec0948cb51a92 0x1ca016c31913e2 0x271c12487e700be 0x29fc294892f0026) (w 0x3424c8ce91592 0x3e41db84a91e56 0x1fc60689730202 0x23dc47888fd03ca)))) (q (q (q (w 0x441cb803511ea 0xac00b812918ca 0xa009c003000a 0xfba009c01313da) (w 0x2ac43d587810d62 0x1c443bf802d1a22 0x3b9408080f90e12 0xe5c094831913e2)) (q (w 0x3200bc43b11ee 0xc54231869b0d02 0x21642e180f10a22 0x21dc47e801703c2) (w 0x23d447b834d003a 0x319400881bb006a 0x4a40098003000a 0x371469f40178056))) (q (q (w 0x4a40758ee511fa 0xc00883970056 0x4c00b803511ce 0x743788876805b) (w 0xb40e981d70bea 0x23dc473855d0a16 0xac0088017006a 0xc4f680130006)) (q (w 0x216418a8ae08027 0x33a44e3802109c6 0x3ba4320810101f2 0xd1c08f81450296) (w 0x11c44a28877076e 0x16ac5af86c306ae 0x7941cb88d911ee 0x117c214847e802f))))) (q (q (q (q (w 0x12a4003808b001a 0x12e41f3802509ee 0x23f44f281bb000a 0xbc2ae88f1002e) (w 0x1ab435788f311ea 0x400989e50d82 0xc0dd802b000a 0x4a407540078022)) (q (w 0x10ec1d580328027 0xac00989ec802f 0x22f2009c0110006 0x7940eb8905003a) (w 0x1c37d80110026 0x1bbc29680030056 0x7a009c003000e 0xcc40008461006a))) (q (q (w 0x23d200ec0030026 0xa3a010c0050d5e 0x1ed442583f71b2e 0x271c29487e70e2a) (w 0x1fc08080f919d2 0x2efc2c284710d86 0x16ac1ab83bb072e 0x23dc46c8b09004b)) (q (w 0x27942d58357006a 0x4c00e80210056 0x1bec24b80030022 0xa200ec003000e) (w 0x2afc01e80190232 0xcc4230801e8033 0xd6c00c88f0803f 0x27940e981550626)))) (q (q (q (w 0x740f281bb0026 0x4400180070df6 0xc00386ef0a5a 0x46359890e800f) (w 0x2ae2009c0210005 0x1c001802b114e 0xd445c80350026 0x1c444b887d28033)) (q (w 0x3ccc43e401d8912 0x24ba014c2cf0d86 0x8ec21d85ab0766 0x2142016c0711012) (w 0x78c0ec82b31d5e 0x1ab4014802d03a6 0x6400186fd06a6 0xa601580070b56))) (q (q (w 0x103c2088935146d 0x195c4c08658805b 0x16ac01680170caa 0x1e7200bc63103ca) (w 0x1ecc51b87d30936 0x5843a087430f8e 0x10ec318807114ce 0x2e82016c5b10b5e)) (q (w 0xe546c380090172 0x1eb2018c07101fe 0x49c37180310036 0x16c401680c90246) (w 0x6e1cb80170b5e 0x24bc06581230061 0x10ec038801b1daa 0xfb45b1401b802e)))))) (q (q (q (q (q (w 0x4bc41d8a2f146e 0x10ec31885af0b62 0x105c1dd878c805b 0x306454287bb1252) (w 0x1ed43b789411096 0x14a43f387df0e2a 0xe5c21d8631126e 0x1aa44fa40318d86)) (q (w 0xe5c6ce891f025e 0x105c3dd87da8067 0x1dbc38f86371096 0x1f9c3ef87150f6a) (w 0x21045f94037872e 0xcc3548673064e 0x49c0ab8037123e 0xe5c00b863100e2))) (q (q (w 0x2fa4320403383ae 0x7201bc50f010a 0x48c09385851b5a 0x945df84710012) (w 0x262d581e5072e 0x232200ec4ed0005 0x7601a801d0052 0x1400e801711e9)) (q (w 0xd4003802b0006 0xac401a88c8802f 0x2200ec003002e 0x7447a88f711b2) (w 0x1c0018005002e 0xa004c0350056 0xd40008019003e 0xd40018451002f)))) (q (q (q (w 0xb40198030803b 0xe5c00d81d703c2 0x23dc46c802f0bf6 0xc002800111ea) (w 0x7400480350032 0x1c038802b08c2 0x38e457c88768037 0x2d44798225140a)) (q (w 0x142c37d855d0d5a 0x144738ac711e2 0xd436d8003000e 0x2600d801d0012) (w 0xda00dc6ad0005 0x111455f8963086a 0x18445ab88611046 0x1fcc4058c0106e2))) (q (q (w 0x22dc44187ad0e7a 0x18bc2fb8397007e 0x23b400886490aae 0x8400388e511fa) (w 0xc00c8009002e 0x4600e81e50056 0xcb200fc5a508e1 0x1f5478d85a90f52)) (q (w 0x18bc00a89c5168a 0x126400d88f3044a 0xf9c25c84a9001a 0x4437780190042) (w 0x7941cb801f0006 0x7400b88f711b2 0x1e01a802b000e 0xd447e892311e1))))) (q (q (q (q (w 0x240018019000e 0x26357800e800f 0x2902006c0070006 0x4618c83271e1e) (w 0x35b4095812d0f02 0x2c1cb83bf0826 0x1c234843b0b56 0xd447e84070002)) (q (w 0xc0038013001a 0x1be476f8cb4802b 0x140416f83bd05fa 0x90c1cb81df0b0e) (w 0x662eb8f12802f 0x21bc47a855b0f9d 0x1b9a00dc1bb000a 0x19c43cb8337076e))) (q (q (w 0x1bbc2948c4f0fce 0x4234843b0006 0x204a00ec5f70632 0x1ec5a1821d1b4a) (w 0x3f437283090ce2 0x6ec0008469000a 0xc1b286ef17fa 0x13bc03e8a32803f)) (q (w 0x4b442c801103ce 0x21dc00e80390256 0x7c2d185c90016 0x101c3f084690876) (w 0x6c35688f30c5a 0xd40008869072e 0xc00380150012 0x1f1c2c280188013)))) (q (q (q (w 0x5c008878705be 0x10ec3188c65072e 0x4b409582db11ee 0xc64004800d1ae6) (w 0xc01a84070026 0x2e000800708d2 0x1e041cb80170021 0x4ac096800b0f32)) (q (w 0x23dc20383191ae6 0x4c318843b006a 0x31940018009001a 0x26000800708d2) (w 0xefc0138a3b10ed 0x239c43484070b56 0xac401a88fd1192 0x11a400489690006))) (q (q (w 0x2932005c001000e 0x25a4001800b0c46 0x8a005c0070012 0x1e1c50788070ed6) (w 0x18bc1cb8a410642 0x90c35688f3044a 0x232447a88f7080e 0x24158800b006a)) (q (w 0x1c2348003000a 0xb6c55c40098002 0x1447a8407001e 0x21a4130800108d2) (w 0x5a2000c003000e 0x1b0c2bf8a350b46 0x2e18c83bf0096 0x142c005872511f9))))))) (q (w 0x456388e70d82 0x101c2b082610486 0xd447a800f10d2 0x1400486ab0df6) (w 0x45a80070006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h42 h44 h58 h59 h62 h64 h79 h120 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570054 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R u1 Z5 1),(R u1 Z5 1)⟩,Z815,Z1645,Z2560⟩,⟨⟨Z178,(R Z3958 u60 60),Z178,Z178⟩,Z1037,Z1868,(R u120 Z2840 120)⟩,⟨⟨Z473,Z4128,Z473,Z473⟩,(R u120 Z1217 120),Z2048,(R u120 Z3310 120)⟩,⟨(R u79 Z645 79),(R u85 Z1487 85),(R u62 Z2332 62),Z3563⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,Z896,(R Z1734 u42 42),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z284,Z4024,Z284,Z284⟩,Z1076,(R u37 Z1909 37),(R u57 Z2924 57)⟩,⟨Z515,(R u57 Z1251 57),Z2188,Z3341⟩,⟨Z705,(R u62 Z1518 62),(R Z2381 u126 126),Z3608⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3880,(R u1 Z102 1),(R u1 Z102 1)⟩,Z944,Z1782,Z2682⟩,⟨⟨(R u79 Z335 79),(R Z4062 u60 60),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1112 85),Z1958,(R Z3103 u123 123)⟩,⟨Z547,Z1375,Z2252,Z3436⟩,⟨(R u79 Z765 79),Z1562,(R u79 Z2417 79),Z3652⟩⟩,⟨⟨⟨Z151,Z3917,Z151,Z151⟩,Z983,Z1818,(R u62 Z2770 62)⟩,⟨⟨Z404,(R Z4097 u60 60),Z404,Z404⟩,(R u85 Z1169 85),Z2009,(R (R Z3234 u59 59) u64 64)⟩,⟨(R (R Z590 u28 28) u44 44),Z1438,Z2268,Z3505⟩,⟨Z794,(R u79 Z1595 79),(R (R Z2458 u44 44) u64 64),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,Z819,Z1656,(R Z2590 u113 113)⟩,⟨⟨Z182,Z3988,Z182,Z182⟩,Z1041,(R u37 (R Z1888 u5 5) 37),(R u120 Z2890 120)⟩,⟨⟨Z488,(R Z4138 u60 60),Z488,Z488⟩,(R u120 Z1221 120),(R u120 Z2053 120),Z3319⟩,⟨Z654,Z1503,(R u62 Z2349 62),Z3569⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,Z901,Z1751,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z288,(R Z4031 u60 60),Z288,Z288⟩,(R u21 Z1083 21),(R u37 Z1915 37),(R u57 Z2928 57)⟩,⟨Z522,(R (R Z1312 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3384⟩,⟨Z721,Z1537,Z2387,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R u65 Z117 65),(R u65 Z117 65)⟩,Z956,Z1797,(R u120 Z2690 120)⟩,⟨⟨(R Z349 u69 69),(R Z4068 u42 42),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1131 21),(R u37 Z1969 37),(R u57 Z3117 57)⟩,⟨Z554,(R (R Z1391 u89 89) u123 123),Z2256,Z3445⟩,⟨(R u79 Z772 79),(R Z1579 u15 15),(R u79 Z2424 79),Z3658⟩⟩,⟨⟨⟨Z157,(R Z3929 u42 42),Z157,Z157⟩,Z990,(R Z1842 u44 44),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z417 1),Z4105,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1182,Z2022,(R (R Z3260 u123 123) u125 125)⟩,⟨Z610,Z1442,Z2273,Z3510⟩,⟨(R Z798 u15 15),(R u79 Z1599 79),Z2468,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3791,(R u65 Z26 65),(R u65 Z26 65)⟩,Z823,(R u37 (R u1 Z1672 1) 37),Z2613⟩,⟨⟨Z186,Z3998,Z186,Z186⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1892 101),(R u120 Z2903 120)⟩,⟨⟨Z498,Z4148,Z498,Z498⟩,Z1225,(R u120 Z2057 120),Z3325⟩,⟨(R Z669 u69 69),(R u62 Z1510 62),Z2362,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,Z922,Z1761,Z2657⟩,⟨⟨Z293,(R Z4047 u60 60),Z293,Z293⟩,(R u85 Z1104 85),(R u101 Z1934 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨(R Z538 u15 15),Z1341,(R (R Z2217 u105 105) u123 123),Z3415⟩,⟨(R u79 Z753 79),(R Z1549 u126 126),Z2399,Z3617⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3896,(R u65 Z128 65),(R u65 Z128 65)⟩,Z967,Z1808,Z2697⟩,⟨⟨Z372,Z4073,Z372,Z372⟩,(R u21 Z1143 21),(R u101 Z1986 101),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨Z558,Z1426,Z2260,Z3456⟩,⟨(R u79 Z776 79),Z1584,(R u79 Z2428 79),Z3665⟩⟩,⟨⟨⟨Z161,(R Z3937 u60 60),Z161,Z161⟩,(R Z1011 u28 28),Z1853,Z2806⟩,⟨⟨(R u65 Z443 65),(R Z4115 u42 42),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1193,(R Z2034 u56 56),Z3296⟩,⟨Z614,(R u21 Z1449 21),(R u37 Z2287 37),Z3517⟩,⟨(R u79 Z807 79),(R (R Z1628 u28 28) u64 64),Z2485,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3817,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1698 65) 101),(R Z2619 u59 59)⟩,⟨⟨Z193,(R Z4012 u60 60),Z193,Z193⟩,(R u85 Z1066 85),Z1905,(R u120 Z2909 120)⟩,⟨⟨Z503,(R Z4157 u60 60),Z503,Z503⟩,(R u57 Z1239 57),Z2154,Z3333⟩,⟨Z694,Z1514,Z2373,Z3589⟩⟩,⟨⟨⟨Z87,Z3875,Z87,Z87⟩,Z934,Z1771,(R u120 Z2678 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z4054 u42 42),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1108 85),(R u101 Z1939 101),(R u122 Z3091 122)⟩,⟨(R u79 Z543 79),(R (R Z1365 u28 28) u59 59),(R Z2221 u123 123),Z3430⟩,⟨(R u79 Z757 79),Z1554,Z2413,Z3635⟩⟩,⟨⟨⟨Z141,(R Z3907 u42 42),Z141,Z141⟩,Z972,Z1813,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z400,(R Z4081 u42 42),Z400,Z400⟩,(R u85 Z1159 85),(R u101 Z1996 101),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨(R Z586 u28 28),Z1430,Z2264,Z3491⟩,⟨Z790,Z1588,Z2439,Z3689⟩⟩,⟨⟨⟨Z174,Z3951,Z174,Z174⟩,Z1020,Z1862,(R Z2830 u56 56)⟩,⟨⟨Z462,(R Z4119 u42 42),Z462,Z462⟩,(R Z1206 u56 56),Z2044,Z3300⟩,⟨Z618,(R u21 Z1467 21),(R u101 Z2304 101),Z3524⟩,⟨(R u79 Z811 79),Z1633,Z2511,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3778,(R u1 Z9 1),(R u1 Z9 1)⟩,Z816,Z1653,(R Z2562 u58 58)⟩,⟨⟨Z179,Z3960,Z179,Z179⟩,Z1038,Z1869,(R u120 Z2841 120)⟩,⟨⟨Z476,(R Z4130 u60 60),Z476,Z476⟩,(R u120 Z1218 120),(R u120 Z2049 120),(R Z3313 u126 126)⟩,⟨(R u79 Z647 79),(R (R Z1496 u89 89) u125 125),(R u62 Z2339 62),Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,Z897,(R Z1737 u42 42),(R Z2643 u113 113)⟩,⟨⟨Z285,Z4025,Z285,Z285⟩,(R u21 Z1077 21),(R u37 Z1910 37),(R u57 Z2925 57)⟩,⟨Z516,Z1288,(R (R Z2191 u44 44) u59 59),Z3351⟩,⟨Z706,(R u62 Z1519 62),Z2382,Z3610⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,(R u1 Z103 1),(R u1 Z103 1)⟩,Z945,Z1785,Z2683⟩,⟨⟨(R u79 Z343 79),Z4064,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1128,(R u37 Z1959 37),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z548,(R Z1388 u89 89),Z2253,Z3437⟩,⟨(R u79 Z768 79),Z1566,(R u79 Z2418 79),Z3653⟩⟩,⟨⟨⟨Z152,Z3918,Z152,Z152⟩,Z985,Z1822,(R u62 Z2771 62)⟩,⟨⟨Z405,(R Z4098 u60 60),Z405,Z405⟩,(R u85 Z1170 85),Z2011,(R (R Z3236 u59 59) u64 64)⟩,⟨(R (R Z591 u28 28) u44 44),Z1439,Z2269,Z3506⟩,⟨Z795,(R u79 Z1596 79),(R Z2459 u64 64),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,Z820,Z1657,Z2594⟩,⟨⟨Z183,Z3992,Z183,Z183⟩,(R u21 Z1044 21),(R u101 Z1889 101),(R u120 Z2893 120)⟩,⟨⟨Z489,Z4140,Z489,Z489⟩,Z1222,(R u120 Z2054 120),Z3321⟩,⟨(R u79 Z656 79),(R u62 Z1504 62),(R Z2351 u42 42),Z3570⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3841,(R u65 Z62 65),(R u65 Z62 65)⟩,Z903,Z1753,Z2647⟩,⟨⟨Z289,(R Z4039 u42 42),Z289,Z289⟩,(R u21 Z1085 21),Z1931,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z528,(R Z1313 u58 58),(R Z2196 u59 59),Z3395⟩,⟨Z722,Z1538,Z2388,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,Z957,Z1799,(R u120 Z2691 120)⟩,⟨⟨Z353,Z4070,Z353,Z353⟩,(R u21 Z1133 21),(R u37 Z1970 37),(R u57 Z3118 57)⟩,⟨(R u79 Z555 79),(R (R Z1393 u89 89) u123 123),Z2257,Z3446⟩,⟨(R u79 Z773 79),Z1580,Z2425,Z3660⟩⟩,⟨⟨⟨Z158,Z3930,Z158,Z158⟩,Z1001,(R Z1843 u44 44),(R u120 Z2792 120)⟩,⟨⟨Z429,(R Z4111 u60 60),Z429,Z429⟩,Z1187,Z2024,(R Z3261 u125 125)⟩,⟨Z611,Z1443,Z2274,Z3512⟩,⟨(R u79 Z804 79),Z1606,Z2482,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3792,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1677 1) 37),(R Z2615 u59 59)⟩,⟨⟨Z187,Z4000,Z187,Z187⟩,(R u85 Z1060 85),(R u101 Z1895 101),(R u120 Z2906 120)⟩,⟨⟨Z499,(R Z4151 u60 60),Z499,Z499⟩,(R u120 Z1226 120),(R u57 Z2076 57),Z3327⟩,⟨Z671,Z1511,Z2366,Z3577⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,Z930,Z1763,Z2663⟩,⟨⟨(R Z296 u69 69),Z4050,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1105 85),(R u101 Z1936 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨(R u79 Z539 79),Z1358,(R Z2218 u105 105),Z3418⟩,⟨(R u79 Z754 79),(R Z1551 u126 126),Z2409,Z3618⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3900,(R u65 Z129 65),(R u65 Z129 65)⟩,Z969,Z1809,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z374,Z4074,Z374,Z374⟩,(R u21 Z1144 21),(R u101 Z1987 101),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨Z562,Z1427,Z2261,Z3458⟩,⟨Z777,(R u79 Z1585 79),Z2429,Z3668⟩⟩,⟨⟨⟨Z164,Z3943,Z164,Z164⟩,(R Z1013 u28 28),Z1854,Z2823⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z4116 u42 42),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1196,(R Z2035 u56 56),Z3297⟩,⟨Z615,(R u21 Z1452 21),(R u37 Z2291 37),Z3519⟩,⟨(R u79 Z808 79),(R (R Z1629 u28 28) u64 64),Z2486,Z3759⟩⟩⟩,⟨⟨⟨⟨Z35,Z3820,Z35,Z35⟩,(R u85 (R u65 Z868 65) 85),Z1712,Z2630⟩,⟨⟨Z247,Z4019,Z247,Z247⟩,(R u85 Z1068 85),(R u37 Z1906 37),(R u120 Z2910 120)⟩,⟨⟨Z506,Z4161,Z506,Z506⟩,(R u57 Z1242 57),(R Z2165 u105 105),Z3335⟩,⟨Z695,(R u62 Z1515 62),(R Z2378 u126 126),Z3591⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,Z936,Z1773,(R u120 Z2679 120)⟩,⟨⟨(R u79 Z331 79),Z4055,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1109 85),(R u101 Z1940 101),(R u122 Z3094 122)⟩,⟨(R u79 Z544 79),(R (R Z1366 u28 28) u59 59),(R (R Z2222 u105 105) u123 123),Z3432⟩,⟨(R u79 Z760 79),Z1557,Z2414,Z3639⟩⟩,⟨⟨⟨Z146,Z3908,Z146,Z146⟩,Z979,Z1814,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z401,(R Z4082 u42 42),Z401,Z401⟩,(R u85 Z1166 85),(R u101 Z1997 101),Z3211⟩,⟨(R Z587 u44 44),Z1432,Z2265,Z3495⟩,⟨Z791,(R u79 Z1589 79),Z2444,Z3694⟩⟩,⟨⟨⟨Z175,Z3952,Z175,Z175⟩,Z1023,Z1865,(R u120 Z2837 120)⟩,⟨⟨Z465,(R (R Z4121 u42 42) u60 60),Z465,Z465⟩,Z1213,(R u120 Z2045 120),(R u120 Z3307 120)⟩,⟨(R (R Z640 u5 5) u15 15),Z1470,(R u101 Z2317 101),Z3525⟩,⟨(R u79 Z812 79),Z1637,Z2541,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3780,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z817,Z1654,(R Z2563 u58 58)⟩,⟨⟨Z180,Z3982,Z180,Z180⟩,Z1039,Z1870,Z2858⟩,⟨⟨(R Z481 u42 42),Z4135,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1219,Z2050,Z3317⟩,⟨(R u79 Z648 79),Z1500,(R u62 Z2343 62),Z3566⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,Z898,Z1749,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z286,Z4026,Z286,Z286⟩,(R u21 Z1078 21),(R u37 Z1911 37),(R u57 Z2926 57)⟩,⟨Z520,(R (R Z1310 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),Z3375⟩,⟨Z719,Z1527,Z2383,Z3611⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R u1 Z104 1),(R u1 Z104 1)⟩,Z946,Z1788,(R u120 Z2685 120)⟩,⟨⟨(R u79 Z344 79),Z4066,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1129,(R u37 Z1960 37),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u79 Z550 79),(R (R Z1389 u89 89) u123 123),Z2254,Z3439⟩,⟨(R u79 Z770 79),Z1571,Z2420,Z3654⟩⟩,⟨⟨⟨Z155,Z3922,Z155,Z155⟩,Z988,(R Z1839 u44 44),(R u62 Z2773 62)⟩,⟨⟨Z406,Z4101,Z406,Z406⟩,(R u85 Z1171 85),Z2016,(R (R Z3258 u123 123) u125 125)⟩,⟨Z593,Z1440,Z2270,Z3508⟩,⟨Z796,Z1597,(R (R Z2460 u44 44) u64 64),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,Z821,Z1658,Z2595⟩,⟨⟨Z184,(R Z3995 u42 42),Z184,Z184⟩,(R u21 Z1050 21),(R u101 Z1890 101),(R u120 Z2894 120)⟩,⟨⟨Z492,(R Z4145 u60 60),Z492,Z492⟩,(R u120 Z1223 120),Z2055,Z3322⟩,⟨(R u79 Z657 79),Z1506,Z2356,Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,Z906,Z1755,Z2650⟩,⟨⟨Z290,Z4040,Z290,Z290⟩,(R u21 Z1086 21),(R u101 Z1932 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨Z532,(R (R Z1314 u28 28) u58 58),Z2201,Z3401⟩,⟨Z723,Z1540,Z2390,Z3615⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,Z959,Z1800,(R u120 Z2692 120)⟩,⟨⟨Z370,Z4071,Z370,Z370⟩,(R u21 Z1140 21),(R u37 Z1972 37),(R u57 Z3124 57)⟩,⟨(R u79 Z556 79),Z1421,Z2258,Z3447⟩,⟨(R u79 Z774 79),(R u79 Z1582 79),(R u79 Z2426 79),Z3661⟩⟩,⟨⟨⟨Z159,Z3931,Z159,Z159⟩,Z1002,(R Z1844 u44 44),(R u120 Z2795 120)⟩,⟨⟨(R u65 Z434 65),Z4113,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1188,Z2026,(R (R Z3263 u123 123) u125 125)⟩,⟨Z612,Z1444,Z2276,Z3514⟩,⟨(R u79 Z805 79),Z1608,Z2483,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3810,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1678 1) 37),(R Z2616 u59 59)⟩,⟨⟨Z191,Z4008,Z191,Z191⟩,(R u85 Z1062 85),(R u101 Z1896 101),(R u120 Z2907 120)⟩,⟨⟨Z500,Z4153,Z500,Z500⟩,(R u120 Z1227 120),(R u57 Z2080 57),Z3328⟩,⟨Z684,Z1512,Z2368,Z3578⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,Z931,Z1765,(R u120 Z2674 120)⟩,⟨⟨(R Z298 u69 69),Z4052,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1106 85),(R u101 Z1937 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z541,(R (R Z1363 u28 28) u59 59),(R (R Z2219 u105 105) u123 123),Z3420⟩,⟨(R u79 Z755 79),(R Z1552 u126 126),Z2411,Z3619⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3902,(R u65 Z130 65),(R u65 Z130 65)⟩,Z970,Z1811,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z378,(R Z4076 u60 60),Z378,Z378⟩,(R u85 Z1156 85),(R u101 Z1988 101),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨Z565,Z1428,Z2262,Z3473⟩,⟨Z788,Z1586,Z2435,Z3670⟩⟩,⟨⟨⟨Z172,Z3946,Z172,Z172⟩,(R Z1014 u28 28),Z1857,Z2824⟩,⟨⟨Z459,(R Z4117 u42 42),Z459,Z459⟩,Z1199,Z2042,(R u120 Z3298 120)⟩,⟨Z616,(R u21 Z1461 21),(R u37 Z2296 37),Z3521⟩,⟨(R u79 Z809 79),(R (R Z1631 u28 28) u64 64),Z2487,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3821,(R u1 Z36 1),(R u1 Z36 1)⟩,Z883,Z1724,Z2639⟩,⟨⟨Z262,Z4021,Z262,Z262⟩,(R u85 Z1069 85),(R u37 Z1907 37),(R u120 Z2911 120)⟩,⟨⟨Z510,(R Z4166 u60 60),Z510,Z510⟩,(R u57 Z1245 57),Z2170,Z3337⟩,⟨Z697,(R u62 Z1516 62),(R Z2379 u126 126),Z3593⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3878,(R u1 Z90 1),(R u1 Z90 1)⟩,Z941,Z1774,(R u120 Z2680 120)⟩,⟨⟨Z332,Z4056,Z332,Z332⟩,(R u85 Z1110 85),(R u101 Z1941 101),Z3097⟩,⟨(R u79 Z545 79),Z1372,Z2250,Z3433⟩,⟨(R u79 Z761 79),Z1558,(R u79 Z2415 79),Z3641⟩⟩,⟨⟨⟨Z149,Z3909,Z149,Z149⟩,Z980,Z1815,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z402,Z4084,Z402,Z402⟩,(R u85 Z1167 85),(R u101 Z1998 101),(R (R Z3232 u59 59) u64 64)⟩,⟨(R (R Z588 u28 28) u44 44),Z1435,Z2266,Z3500⟩,⟨Z792,(R u79 Z1591 79),Z2450,Z3716⟩⟩,⟨⟨⟨Z176,Z3953,Z176,Z176⟩,Z1024,Z1866,(R u120 Z2838 120)⟩,⟨⟨Z470,(R Z4123 u42 42),Z470,Z470⟩,(R u120 Z1215 120),Z2046,(R u120 Z3308 120)⟩,⟨(R (R Z642 u5 5) u15 15),(R u85 Z1475 85),(R (R Z2325 u105 105) u125 125),Z3545⟩,⟨(R u79 Z813 79),Z1638,Z2553,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3783,(R u65 Z19 65),(R u65 Z19 65)⟩,Z818,Z1655,(R Z2565 u58 58)⟩,⟨⟨Z181,Z3986,Z181,Z181⟩,Z1040,(R u37 Z1879 37),(R u120 Z2888 120)⟩,⟨⟨Z486,Z4136,Z486,Z486⟩,Z1220,(R u120 Z2051 120),Z3318⟩,⟨Z651,Z1501,(R u62 Z2345 62),Z3568⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R u1 Z43 1),(R u1 Z43 1)⟩,Z899,Z1750,(R Z2645 u123 123)⟩,⟨⟨Z287,Z4028,Z287,Z287⟩,(R u21 Z1080 21),(R u37 Z1913 37),(R u57 Z2927 57)⟩,⟨Z521,(R (R Z1311 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),Z3378⟩,⟨Z720,Z1529,Z2385,Z3612⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R u65 Z116 65),(R u65 Z116 65)⟩,Z954,Z1796,(R u120 Z2686 120)⟩,⟨⟨(R u79 Z346 79),Z4067,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1130 21),(R u37 Z1961 37),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u79 Z551 79),(R (R Z1390 u89 89) u123 123),Z2255,Z3443⟩,⟨(R u79 Z771 79),(R Z1574 u15 15),(R u79 Z2421 79),Z3656⟩⟩,⟨⟨⟨Z156,Z3928,Z156,Z156⟩,Z989,(R Z1840 u44 44),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z408 1),(R Z4103 u42 42),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1180,Z2020,(R (R Z3259 u123 123) u125 125)⟩,⟨Z605,Z1441,Z2271,Z3509⟩,⟨Z797,(R u79 Z1598 79),(R (R Z2461 u44 44) u64 64),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,Z822,(R u37 (R u1 Z1666 1) 37),Z2607⟩,⟨⟨Z185,(R Z3996 u42 42),Z185,Z185⟩,(R u21 Z1052 21),(R u101 Z1891 101),(R u120 Z2896 120)⟩,⟨⟨Z496,Z4147,Z496,Z496⟩,(R u120 Z1224 120),(R u120 Z2056 120),Z3323⟩,⟨(R u79 Z660 79),(R u62 Z1507 62),Z2359,Z3574⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,Z921,Z1756,Z2651⟩,⟨⟨Z291,Z4041,Z291,Z291⟩,(R u85 Z1103 85),(R u101 Z1933 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨(R Z534 u15 15),(R Z1335 u89 89),Z2205,Z3412⟩,⟨(R u79 Z751 79),(R Z1548 u126 126),Z2394,Z3616⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3895,(R u65 Z127 65),(R u65 Z127 65)⟩,Z962,Z1801,Z2693⟩,⟨⟨Z371,Z4072,Z371,Z371⟩,(R u21 Z1142 21),(R u101 Z1985 101),(R u62 Z3178 62)⟩,⟨(R u79 Z557 79),Z1425,Z2259,Z3452⟩,⟨(R u79 Z775 79),Z1583,(R u79 Z2427 79),Z3663⟩⟩,⟨⟨⟨Z160,Z3933,Z160,Z160⟩,(R Z1010 u28 28),Z1849,(R Z2804 u126 126)⟩,⟨⟨(R u65 Z437 65),(R Z4114 u42 42),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1190,Z2029,(R u120 Z3295 120)⟩,⟨Z613,Z1446,(R u37 Z2278 37),Z3515⟩,⟨(R u79 Z806 79),(R Z1627 u28 28),Z2484,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3816,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1692 65) 101),(R Z2618 u59 59)⟩,⟨⟨Z192,(R Z4011 u60 60),Z192,Z192⟩,(R u85 Z1064 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2908 120)⟩,⟨⟨Z501,(R Z4156 u60 60),Z501,Z501⟩,(R u120 Z1228 120),(R u57 Z2083 57),Z3331⟩,⟨Z692,(R u62 Z1513 62),Z2370,Z3579⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,Z933,Z1770,Z2675⟩,⟨⟨Z300,Z4053,Z300,Z300⟩,(R u85 Z1107 85),(R u101 Z1938 101),(R u122 Z3090 122)⟩,⟨Z542,(R (R Z1364 u28 28) u59 59),(R (R Z2220 u105 105) u123 123),Z3427⟩,⟨(R u79 Z756 79),Z1553,(R u79 Z2412 79),Z3620⟩⟩,⟨⟨⟨Z139,Z3903,Z139,Z139⟩,Z971,Z1812,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z379,Z4078,Z379,Z379⟩,(R u85 Z1157 85),(R u101 Z1995 101),(R u62 (R Z3183 u58 58) 62)⟩,⟨Z566,Z1429,Z2263,Z3488⟩,⟨Z789,(R u79 Z1587 79),Z2437,Z3672⟩⟩,⟨⟨⟨Z173,(R Z3950 u42 42),Z173,Z173⟩,(R Z1015 u28 28),Z1860,(R Z2829 u56 56)⟩,⟨⟨Z460,(R Z4118 u42 42),Z460,Z460⟩,(R Z1205 u56 56),(R u120 Z2043 120),(R u120 Z3299 120)⟩,⟨Z617,(R u21 Z1462 21),Z2299,Z3522⟩,⟨(R u79 Z810 79),(R (R Z1632 u28 28) u64 64),(R u57 Z2490 57),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,Z894,Z1728,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z270 u5 5),(R Z4023 u42 42),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1908 37),(R u57 Z2923 57)⟩,⟨Z512,(R u57 Z1248 57),Z2185,Z3339⟩,⟨Z704,Z1517,(R Z2380 u126 126),Z3596⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,Z943,Z1775,Z2681⟩,⟨⟨(R u79 Z334 79),Z4057,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1111 85),Z1957,Z3098⟩,⟨Z546,Z1373,Z2251,Z3434⟩,⟨(R u79 Z762 79),Z1560,Z2416,Z3645⟩⟩,⟨⟨⟨Z150,(R Z3915 u60 60),Z150,Z150⟩,Z982,Z1817,Z2753⟩,⟨⟨Z403,Z4086,Z403,Z403⟩,(R u85 Z1168 85),(R u101 Z1999 101),(R (R Z3233 u59 59) u64 64)⟩,⟨(R (R Z589 u28 28) u44 44),Z1437,Z2267,Z3501⟩,⟨Z793,Z1592,(R (R Z2456 u44 44) u64 64),Z3718⟩⟩,⟨⟨⟨Z177,Z3955,Z177,Z177⟩,Z1036,Z1867,(R u120 Z2839 120)⟩,⟨⟨Z471,Z4124,Z471,Z471⟩,Z1216,(R u120 Z2047 120),Z3309⟩,⟨(R (R Z644 u5 5) u15 15),(R u85 Z1481 85),Z2329,Z3546⟩,⟨Z814,Z1643,Z2554,Z3775⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
