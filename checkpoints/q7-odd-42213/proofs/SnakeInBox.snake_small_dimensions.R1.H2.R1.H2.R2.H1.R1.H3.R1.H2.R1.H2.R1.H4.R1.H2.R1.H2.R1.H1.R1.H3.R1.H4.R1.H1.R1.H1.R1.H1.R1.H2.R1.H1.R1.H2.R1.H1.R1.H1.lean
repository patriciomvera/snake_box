import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2733475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643981419) (lf 57349) (lf 57349)) (lf 128104984289445) (lf 14027448521) (lf 3473689)) (node (lf 7379454317793297612932) (lf 12282388627) (lf 68725987057755) (lf 3539301)) (node (lf 118209782161559) (lf 69823350956087) (lf 66527500754985) (lf 117658213859356)) (node (lf 53330676293661) (lf 8486430125394151096454) (lf 1024101) (lf 109963377180726))) (node (node (lf 13221568645) (lf 15906250925) (lf 1728659) (lf 3260715)) (node (lf 6493974569610265067656) (lf 170428463505430) (lf 69825364451415) (lf 3506553)) (node (lf 88520954929289) (lf 1144019871287689398) (lf 893035) (lf 819230)) (node (lf 1008911880453062808) (lf 8560262142083443769540) (lf 139105067180221) (lf 15772155968))) (node (node (lf 13355786375) (lf 11745419407) (lf 119311441649815) (lf 3547567)) (node (lf 29138736029701) (lf 35738222026781) (lf 53332555735073) (lf 117657408552976)) (node (lf 120409073868947) (lf 106115489988768) (lf 13503584176538449985582) (lf 16643981347)) (node (lf 98967322140804) (lf 6241755205) (lf 140203706269886) (lf 17047249022))) (node (node (lf 40134926082057) (lf 11879702673) (lf 15101272217) (lf 3359063)) (node (lf 6641530511650192507012) (lf 139101174472885) (lf 61029808136231) (lf 117657945423896)) (node (lf 86441664369572614550798358) (lf 56630687899719) (lf 130857723298000) (lf 100067638165556)) (node (lf 127005875364007) (lf 14966989007) (lf 3326211) (lf 139652339056726)))) (node (node (node (node (lf 1597573) (lf 138555109113976) (lf 1597573) (lf 1597573)) (lf 1044928033423917192) (lf 123709085556937) (lf 3490079)) (node (lf 112710479093893) (lf 1387141674136010772) (lf 68725987057693) (lf 3539303)) (node (lf 963853893275631750) (lf 69823216705591) (lf 57731139051561) (lf 136349911810076)) (node (lf 53330676293649) (lf 44535120453641) (lf 206716776947816) (lf 126456051843126))) (node (node (lf 13221666949) (lf 15906349229) (lf 14497235140) (lf 3391797)) (node (lf 7674638256168252850312) (lf 104465887019174) (lf 140202833862875) (lf 3416479)) (node (lf 119307817394313) (lf 1581121) (lf 1925347) (lf 17046683678)) (node (lf 1351717) (lf 8560262142083443753096) (lf 139105000063164) (lf 13422362691))) (node (node (lf 11208417415) (lf 16040452239) (lf 999917878962077846) (lf 3375433)) (node (lf 99516339626131) (lf 68723839311917) (lf 12987084341976316379168) (lf 136349106503696)) (node (lf 33537051025429) (lf 1630403) (lf 17114718415) (lf 100066832859176)) (node (lf 30239321546759) (lf 13758931085) (lf 70927023841345) (lf 126457259802696))) (node (node (lf 92919001325703) (lf 106114751766673) (lf 136904298930377) (lf 3490135)) (node (lf 17044108140551) (lf 103915996946589) (lf 131407277777063) (lf 15771828248)) (node (lf 18144022470681) (lf 98531217785703672605851654) (lf 130857454665904) (lf 109963242962996)) (node (lf 1035923583082487942) (lf 13893165199) (lf 3514795) (lf 138553498501216)))) (node (node (node (lf 106662426886276) (lf 1433773) (lf 14027432081) (lf 3227943)) (node (lf 9961593105863934074886) (lf 103366241173668) (lf 69825498701915) (lf 3285391)) (node (lf 1253401) (lf 106115691405495) (lf 15638257833) (lf 12080021534)) (node (lf 123705863938193) (lf 119310502125765) (lf 16712007896) (lf 139650191573046))) (node (node (lf 2617319431) (lf 4228259887) (lf 14497120404) (lf 3506487)) (node (lf 10134659219) (lf 855784546461073558) (lf 140202699612375) (lf 3506559)) (node (lf 972861642219094152) (lf 11806492703664705503264) (lf 16980484301) (lf 12885426211)) (node (lf 55528894308389) (lf 1794253) (lf 1720445434923434078) (lf 819267))) (node (node (lf 1122313) (lf 35737416605737) (lf 16711885015) (lf 3539273)) (node (lf 10537345173) (lf 106115557187765) (lf 123709958062288) (lf 10200834072)) (node (lf 103914654638235) (lf 55530505183301) (lf 140203773452463) (lf 109962437656616)) (node (lf 88858040197222780681601030) (lf 7449747535) (lf 70926889590881) (lf 139651399532616))) (node (node (lf 92919001325701) (lf 12953460905) (lf 9150593986187843141784) (lf 3277149)) (node (lf 47830433718279) (lf 7084401006900703232156) (lf 1044962122311188646) (lf 10469228572)) (node (lf 35736342749209) (lf 113812943986823) (lf 2056371) (lf 126455917625396)) (node (lf 57727649128487) (lf 8781650092566125265038) (lf 3211535) (lf 1925220)))) (node (node (node (lf 4630683653) (lf 4094042157) (lf 15101206673) (lf 3457321)) (node (lf 113261375774854) (lf 103366241058964) (lf 53332690001951) (lf 3252619)) (node (lf 1261021641035644936) (lf 140200686117039) (lf 16712016041) (lf 1597470)) (node (lf 123708011454617) (lf 119311039013061) (lf 16980598971) (lf 123158187999296))) (node (node (lf 4764917767) (lf 12819243183) (lf 188022327394326) (lf 3375425)) (node (lf 1220629) (lf 12685107355) (lf 1144037465621479630) (lf 9663922192)) (node (lf 17044376608787) (lf 106115624304816) (lf 1957999) (lf 15033172003)) (node (lf 99517145063557) (lf 1794243) (lf 140203773386943) (lf 16643981379))) (node (node (lf 40133852209157) (lf 106114751783081) (lf 123709622509721) (lf 3260747)) (node (lf 99516339626117) (lf 139100906021045) (lf 123709555343520) (lf 105563317338136)) (node (lf 846764701413228692) (lf 13490495621) (lf 16040960233) (lf 126455112319016)) (node (lf 100616656707719) (lf 5302181903) (lf 3227907) (lf 14362173526))) (node (node (lf 110511187435657) (lf 12282405043) (lf 16846151899) (lf 3490145)) (node (lf 84023517546408279781031942) (lf 35738356244511) (lf 66527500755045) (lf 100066027552796)) (node (lf 18143888220177) (lf 127007486173319) (lf 137454121795762) (lf 139650057355316)) (node (lf 10920940892388331929608) (lf 53331750395921) (lf 3277079) (lf 15435915366))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644923512) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447385737) (lf 15101206735) (lf 3490073)) (node (lf 86321394720901) (lf 12550824083) (lf 53332555816989) (lf 3359079)) (node (lf 118209782145171) (lf 35738356146207) (lf 57731273269289) (lf 123155772080156)) (node (lf 35736342700049) (lf 8486466154191170060422) (lf 1024053) (lf 117659958689846))) (node (node (lf 11074117765) (lf 12684992677) (lf 14698602707) (lf 3309867)) (node (lf 7674566190327676371080) (lf 170427993604118) (lf 69825364418639) (lf 3539321)) (node (lf 119307817394327) (lf 1144019871287689390) (lf 909419) (lf 15435874334)) (node (lf 1008911880453062800) (lf 7969930299079227113608) (lf 16980590828) (lf 136352327729216))) (node (node (lf 10134610055) (lf 16040452263) (lf 999917878962176198) (lf 3342661)) (node (lf 10182836931262867980292) (lf 68723839311931) (lf 12987084341976450695248) (lf 123154966773776)) (node (lf 102265051635858) (lf 565315) (lf 17114718439) (lf 16912449571)) (node (lf 98967590576260) (lf 14027432133) (lf 1148555359906676926) (lf 117661166649416))) (node (node (lf 79791760605864921497911300) (lf 106114751766697) (lf 16711885001) (lf 3408215)) (node (lf 1237015) (lf 106115557073053) (lf 1612349146718330950) (lf 123155503644696)) (node (lf 86441664369572614550798350) (lf 47833655336967) (lf 130857723297968) (lf 105565196386356)) (node (lf 127005338427527) (lf 16040730831) (lf 3350935) (lf 15033204832)))) (node (node (node (node (lf 1204359) (lf 139654620758136) (lf 1204359) (lf 1204359)) (lf 1044931881915957384) (lf 14027432137) (lf 3522847)) (node (lf 112711552966797) (lf 103915996995749) (lf 12839492372788972978204) (lf 3309933)) (node (lf 963870386017198226) (lf 69823216705567) (lf 66527500509225) (lf 139648446742556)) (node (lf 88521223381137) (lf 12101532526851584983048) (lf 16712007896) (lf 12214689846))) (node (node (lf 13221798021) (lf 15906218125) (lf 14497235092) (lf 3359031)) (node (lf 7674638256168252833928) (lf 104465887019158) (lf 123710025162959) (lf 3359103)) (node (lf 720660063086346376) (lf 11806208975238779502624) (lf 2056427) (lf 11274616867)) (node (lf 24741763391493) (lf 12175328519692063703106) (lf 16980476092) (lf 14362001475))) (node (node (lf 13355901063) (lf 8781505959783715618958) (lf 999917328870719638) (lf 3424585)) (node (lf 10537312403) (lf 68723839311901) (lf 123710025179345) (lf 139647641436176)) (node (lf 51131384569883) (lf 1728707) (lf 17114718383) (lf 105564391079976)) (node (lf 56628540153895) (lf 15906480269) (lf 70927023808609) (lf 13422649416))) (node (node (lf 110511187370119) (lf 12953460909) (lf 123709622395033) (lf 3539287)) (node (lf 30238650343447) (lf 139100905971885) (lf 128108608413863) (lf 136349643374616)) (node (lf 35736342749213) (lf 98531217821735768159698950) (lf 129757943038128) (lf 117659824472116)) (node (lf 1035927981531652230) (lf 16040845519) (lf 3547567) (lf 139653010145376)))) (node (node (node (lf 1089541) (lf 1532077) (lf 15101206729) (lf 3309863)) (node (lf 96216999387271) (lf 103366241173652) (lf 53332690034719) (lf 3309935)) (node (lf 10330320810210796666888) (lf 140200686117051) (lf 136904835915945) (lf 12214255646)) (node (lf 123708011454621) (lf 128106595147973) (lf 16712007896) (lf 13087801408))) (node (node (lf 2617368583) (lf 7449485359) (lf 1761367) (lf 3522871)) (node (lf 10403111059) (lf 4094124059) (lf 140202699579599) (lf 3539327)) (node (lf 972865490711134344) (lf 11806492703664571285536) (lf 16980484269) (lf 1597475)) (node (lf 55528088969221) (lf 1695939) (lf 1720445434923434046) (lf 1597540))) (node (node (lf 22541666164743) (lf 35737416605713) (lf 14564384921) (lf 3162443)) (node (lf 99516071190661) (lf 106115557187741) (lf 123709958062240) (lf 92369177608216)) (node (lf 103914654638229) (lf 55530236715013) (lf 131407143362735) (lf 117659019165736)) (node (lf 100617059377319) (lf 5436465167) (lf 70926889394241) (lf 123159664394326))) (node (node (lf 110511187370117) (lf 11879653521) (lf 1794139) (lf 3318163)) (node (lf 47832447000599) (lf 9298023808194401632412) (lf 1071984270166769830) (lf 10469269532)) (node (lf 53328528793625) (lf 127008023060679) (lf 1859795) (lf 12080472116)) (node (lf 26940786647049) (lf 1712209) (lf 3293455) (lf 16643981412)))) (node (node (node (lf 9463472261) (lf 7315365933) (lf 8265082710607389065360) (lf 3506473)) (node (lf 1187857) (lf 1499191) (lf 69825498701903) (lf 3375481)) (node (lf 1261025489527685128) (lf 140200551866551) (lf 15638012073) (lf 13422362654)) (node (lf 123708011454609) (lf 128107668906181) (lf 17114816731) (lf 12885721152))) (node (node (lf 9597689991) (lf 11879702671) (lf 1540282755446259734) (lf 3440961)) (node (lf 15944596496403) (lf 12819325107) (lf 1144037465621446862) (lf 9663963152)) (node (lf 32437673631771) (lf 106115624304800) (lf 69826438291535) (lf 819235)) (node (lf 99517413499013) (lf 1053962173398220994) (lf 140204511707358) (lf 16644595832))) (node (node (lf 22541666230281) (lf 11879702697) (lf 136903762043033) (lf 3293515)) (node (lf 10537312389) (lf 139100906021021) (lf 128658297348290) (lf 10201096216)) (node (lf 846764701413228684) (lf 918844288368394372) (lf 16040960177) (lf 136350717116456)) (node (lf 127005875314855) (lf 7449862223) (lf 3252619) (lf 15772336214))) (node (node (lf 110512261177481) (lf 12550840499) (lf 14967070875) (lf 3514795)) (node (lf 100615582834835) (lf 69823350956091) (lf 57731273498697) (lf 105563585773596)) (node (lf 35736342732825) (lf 127008023044231) (lf 1024121) (lf 105565330604086)) (node (lf 10920940892388331913224) (lf 53331750363153) (lf 3375385) (lf 136354877866086))))) (node (node (node (node (node (lf 1106053) (lf 16913358972) (lf 1106053) (lf 1106053)) (lf 792726454291169416) (lf 123709085573265) (lf 3522841)) (node (lf 95118293082253) (lf 837769598330101906) (lf 68725987057741) (lf 3457383)) (node (lf 118209782145159) (lf 69823350956079) (lf 66527500738633) (lf 10469802012)) (node (lf 53328528744465) (lf 8486466157489704943750) (lf 827445) (lf 123157516910646))) (node (node (lf 13221601413) (lf 11611185293) (lf 14430134419) (lf 3326251)) (node (lf 7674638247921714299016) (lf 1396149973036613654) (lf 69825364418591) (lf 3187075)) (node (lf 119307280507017) (lf 1144019871287656622) (lf 1941739) (lf 16643981342)) (node (lf 303139) (lf 8560226109437932765320) (lf 139105000063164) (lf 138551351017536))) (node (node (lf 11208351879) (lf 12819226767) (lf 999917878962176150) (lf 3227975)) (node (lf 99516071190675) (lf 35738221977629) (lf 12987084341976450695200) (lf 9664495632)) (node (lf 119859250946194) (lf 581699) (lf 16040911055) (lf 17046683683)) (node (lf 1368103) (lf 15906513101) (lf 70927023841401) (lf 123158724870216))) (node (node (lf 92918464454791) (lf 97318390276241) (lf 14564270233) (lf 3424599)) (node (lf 30238247673875) (lf 139101174472877) (lf 1612345848116068390) (lf 10201366552)) (node (lf 86441664369572614550765582) (lf 56630687948871) (lf 1071986469257216176) (lf 12080144436)) (node (lf 127005875298439) (lf 14966972615) (lf 3449251) (lf 126458870415456)))) (node (node (node (node (lf 1597575) (lf 139654889193596) (lf 1597575) (lf 1597575)) (lf 1044931881915941000) (lf 15101206733) (lf 3178789)) (node (lf 918828892453707908) (lf 103915996995733) (lf 1826911) (lf 3211631)) (node (lf 963870386017198214) (lf 69823216672815) (lf 16712016103) (lf 286750)) (node (lf 106113677893785) (lf 12101532530700077023240) (lf 2040040) (lf 136351656640566))) (node (node (lf 1105927) (lf 1433647) (lf 118761350267028) (lf 3424567)) (node (lf 1543675923) (lf 100617260679318) (lf 140202833862871) (lf 3383707)) (node (lf 7969714099905612644488) (lf 11806492703664705601568) (lf 1941613) (lf 12080021539)) (node (lf 55528357437477) (lf 1695949) (lf 2089087) (lf 14362894422))) (node (node (lf 13356032135) (lf 1450033) (lf 15101272279) (lf 3457353)) (node (lf 12147925139) (lf 68723570810909) (lf 123710025179297) (lf 85772107743256)) (node (lf 51129505521685) (lf 1859779) (lf 16040714415) (lf 11274838056)) (node (lf 56627600613383) (lf 1695823) (lf 70927023808577) (lf 136352864600136))) (node (node (lf 110512261111943) (lf 11879686289) (lf 136904298930329) (lf 3359067)) (node (lf 47830836387863) (lf 139100905971869) (lf 1071984270166999238) (lf 138548666662936)) (node (lf 53328528793629) (lf 118211393167559) (lf 2056419) (lf 123157382692916)) (node (lf 1384489) (lf 14966972559) (lf 3383707) (lf 15435874404)))) (node (node (node (lf 1409359877) (lf 1532079) (lf 123709085524113) (lf 3375401)) (node (lf 113809185431687) (lf 99517749035156) (lf 53332690001999) (lf 3342703)) (node (lf 10330320810210796666888) (lf 106115691372719) (lf 128108608430249) (lf 12885426206)) (node (lf 106113677861009) (lf 110514274869385) (lf 17114833147) (lf 109964048269376))) (node (node (lf 4764852231) (lf 7449468967) (lf 188022797295686) (lf 3277117)) (node (lf 14161207443) (lf 12819341499) (lf 1008928926708973774) (lf 83572547584016)) (node (lf 972865490711117960) (lf 106115691421857) (lf 15906480301) (lf 13422362659)) (node (lf 88255274414894044026257412) (lf 1794255) (lf 1720445434923302974) (lf 15435874371))) (node (node (lf 40133852209159) (lf 35737416572945) (lf 123709622509769) (lf 3195211)) (node (lf 10268876933) (lf 139101174472891) (lf 123709957996704) (lf 98966247473176)) (node (lf 6936696433977169445004) (lf 11953940561512599404548) (lf 140203773255855) (lf 123156577386536)) (node (lf 96218610196615) (lf 6375989319) (lf 70926620958785) (lf 14362116182))) (node (node (lf 110512261111941) (lf 12953460881) (lf 1558297154291458074) (lf 3375457)) (node (lf 47832447049751) (lf 1564735) (lf 1071983720075411622) (lf 92369446043676)) (node (lf 35736342749201) (lf 118210990497927) (lf 1859763) (lf 136351522422836)) (node (lf 10920940892388331929636) (lf 53331750412361) (lf 3326223) (lf 16912449636)))) (node (node (node (lf 10000343173) (lf 11879686309) (lf 1761491) (lf 3522857)) (node (lf 44533509398537) (lf 34638307581975) (lf 53332689936415) (lf 3424633)) (node (lf 1261025489527668744) (lf 140200551833775) (lf 136904835670185) (lf 14362001438)) (node (lf 864779649611399312) (lf 119310502109321) (lf 17114816699) (lf 126456722931776))) (node (node (lf 10134560903) (lf 16040468655) (lf 1540282755446259734) (lf 3506497)) (node (lf 15944596496389) (lf 9224227824150620029082) (lf 1144036915530088654) (lf 105562780467216)) (node (lf 50029859676187) (lf 869299194305052832) (lf 69826438291503) (lf 15435874339)) (node (lf 98967590600869) (lf 5436448837) (lf 140204511707326) (lf 16913031292))) (node (node (lf 40133852274697) (lf 106114751783057) (lf 15101272265) (lf 3342667)) (node (lf 12147990677) (lf 106115557138605) (lf 13134568226422339960868) (lf 13087473688)) (node (lf 846763051944411276) (lf 1630279) (lf 15906709713) (lf 138549740404776)) (node (lf 127004935774343) (lf 7449731087) (lf 3260675) (lf 136353804124246))) (node (node (lf 110512261243017) (lf 12148170899) (lf 16846119067) (lf 3539297)) (node (lf 100615582834823) (lf 35738356211759) (lf 57731273498665) (lf 13087506460)) (node (lf 53328528777241) (lf 8486466157489772093634) (lf 991333) (lf 12214362166)) (node (lf 92919941079177) (lf 12396576851988690042896) (lf 3408153) (lf 138553901154406))))) (node (node (node (node (node (lf 1204357) (lf 17046683755) (lf 1204357) (lf 1204357)) (lf 1044931881915957412) (lf 14027448465) (lf 3359007)) (node (lf 112710479126669) (lf 1482805) (lf 53332555702301) (lf 3506535)) (node (lf 819738705199775878) (lf 69823350956063) (lf 66527500738601) (lf 126454307012636)) (node (lf 53330676293657) (lf 1646665) (lf 2039929) (lf 12214632502))) (node (node (lf 11074183301) (lf 15906218149) (lf 14161584277) (lf 3326257)) (node (lf 7674638256168252850316) (lf 105015642742935) (lf 123710025195735) (lf 3219847)) (node (lf 119307817394325) (lf 1144019321196298414) (lf 1958123) (lf 16912449566)) (node (lf 319523) (lf 8560262142083443769480) (lf 16980590780) (lf 139650862661696))) (node (node (lf 13355835527) (lf 16040583343) (lf 972895731106496662) (lf 3293511)) (node (lf 10268876947) (lf 35738221912093) (lf 12987084341976450596896) (lf 126453501706256)) (node (lf 1286173) (lf 1614019) (lf 16040911023) (lf 98967321215016)) (node (lf 56628003282983) (lf 15906480325) (lf 70927023841377) (lf 13422592072))) (node (node (lf 110510650499207) (lf 11879686313) (lf 16711884953) (lf 3473751)) (node (lf 47830433718291) (lf 139101174472861) (lf 131407277777095) (lf 126454038577176)) (node (lf 1318945) (lf 56630687883271) (lf 130857723101360) (lf 13087703092)) (node (lf 819750800968704134) (lf 16040714439) (lf 3482023) (lf 136354475212896)))) (node (node (node (lf 1597587) (lf 10994736881380318609442) (lf 123709085556881) (lf 3326245)) (node (lf 1171471) (lf 103915996881045) (lf 53332690034775) (lf 3244399)) (node (lf 963870385950048390) (lf 69823216672799) (lf 15638257865) (lf 11274616862)) (node (lf 123705863938201) (lf 12101532530700077006856) (lf 2040024) (lf 138550679928886))) (node (node (lf 1006706695) (lf 3288719399) (lf 14094467220) (lf 3473719)) (node (lf 1812111379) (lf 104465886920854) (lf 140202833862863) (lf 3441023)) (node (lf 972865490711134356) (lf 96718788228421268288176160) (lf 13429788191944845393964) (lf 12214255651)) (node (lf 29139809902597) (lf 1679555) (lf 70927023726655) (lf 15033983072))) (node (node (lf 7305658333200028598407) (lf 35737416622121) (lf 14564384969) (lf 3490121)) (node (lf 99516339658901) (lf 95509714816837451367415836) (lf 123709622460577) (lf 10200793112)) (node (lf 51131384569877) (lf 1613893) (lf 140203773452495) (lf 13087604776)) (node (lf 56628540137479) (lf 5436465223) (lf 70927023611969) (lf 138551887888456))) (node (node (lf 84122371432581) (lf 106114751733905) (lf 136903761928345) (lf 3178845)) (node (lf 30238247673863) (lf 139100905906333) (lf 1071984270166999206) (lf 139648178307096)) (node (lf 18144022437905) (lf 127007486189767) (lf 2056403) (lf 12080414772)) (node (lf 26940786663433) (lf 16040714383) (lf 3211529) (lf 876644)))) (node (node (node (lf 2483200005) (lf 128655344124076) (lf 14027399313) (lf 3424553)) (node (lf 113811198713999) (lf 846776247694688404) (lf 69825498701911) (lf 3482023)) (node (lf 1261025489527685140) (lf 140200686117047) (lf 16712016073) (lf 548894)) (node (lf 123705863905425) (lf 119310502125705) (lf 16980599003) (lf 117660629778496))) (node (node (lf 2617434119) (lf 11879702695) (lf 188022797295638) (lf 3350935)) (node (lf 12013756563) (lf 12685107379) (lf 1144037465621479638) (lf 85771570872336)) (node (lf 1269787) (lf 106115557105825) (lf 1135037413930401964) (lf 14362001443)) (node (lf 99517413531813) (lf 1925327) (lf 14093889002892771967038) (lf 15436636262))) (node (node (lf 22541666164741) (lf 11215841098488869093392) (lf 136904298930391) (lf 3244363)) (node (lf 12147957909) (lf 103916399665309) (lf 1013431976446263456) (lf 100065759117336)) (node (lf 720662262378037388) (lf 13758963909) (lf 9372022478413690945710) (lf 11275108392)) (node (lf 127005338443943) (lf 7449731143) (lf 3195139) (lf 126458199326806))) (node (node (lf 92919001391241) (lf 7084346957107568115856) (lf 14967070931) (lf 3440993)) (node (lf 47832446984199) (lf 35738356244535) (lf 1908841) (lf 98966515908636)) (node (lf 53330676293663) (lf 127007083520135) (lf 1728691) (lf 138550545711156)) (node (lf 10920940888539839889416) (lf 53331750395977) (lf 3277077) (lf 17046683748)))) (node (node (node (lf 11074084997) (lf 12685025453) (lf 1794259) (lf 3244331)) (node (lf 114910844559501) (lf 170428463505446) (lf 69825498701855) (lf 3449251)) (node (lf 119307280507029) (lf 864796144299327662) (lf 1117020816129196200) (lf 15033171998)) (node (lf 1008894837687255184) (lf 128107668971721) (lf 2072701) (lf 12885778496))) (node (node (lf 11208302727) (lf 12819226791) (lf 122610110881943) (lf 3522881)) (node (lf 29139004497941) (lf 1548349) (lf 1843297) (lf 13087408144)) (node (lf 120409073885339) (lf 106115624206496) (lf 13503516619794991923246) (lf 1925155)) (node (lf 94569275629700) (lf 6241787981) (lf 140204511576254) (lf 17046683715))) (node (node (lf 40134926016521) (lf 12953460911) (lf 16711950553) (lf 3178833)) (node (lf 12147925125) (lf 106115557138589) (lf 1892455) (lf 109961363914776)) (node (lf 846764701413179532) (lf 47834058006599) (lf 15906709681) (lf 139649252048936)) (node (lf 100617059360903) (lf 14027448519) (lf 3293443) (lf 138552827412566))) (node (node (lf 7379382255801213173892) (lf 12550856883) (lf 1126021967331868826) (lf 3391845)) (node (lf 118207768879239) (lf 35738356211743) (lf 66527500755017) (lf 109961632350236)) (node (lf 35736342732817) (lf 7896134315035445444742) (lf 991285) (lf 13087719478)) (node (lf 97318121808009) (lf 123709085573321) (lf 3424537) (lf 139653412798566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x203e0b582ff0659 0x19da408c3610869 0xa62409c5ff0d3e 0x6ee06c81bb05d2) (w 0xa6240ac2790555 0x16d240bc0d90372 0x8940aa4819861e 0xc6410b481b8446)) (q (w 0x1aa433f43138626 0x17b4330843a8cff 0x126440ec11b0bf6 0x208624c843a903f) (w 0x1924411c6ad0cc1 0x140c1c5843b104b 0x1a14272482786c2 0x10ec2f3c6670bce))) (q (q (w 0x20a61b085030396 0x17ec415c6ad0c55 0x45c417c2a1105b 0x127c2e388189063) (w 0x20ce2ba84ee9033 0xeec04680950149 0x20d62b785ba812b 0x10a4215802906b5)) (q (w 0xae40a24837883e 0x17ea41cc15702be 0x20f621b883b9046 0x1abc2da483f8236) (w 0x10aa2f2c6650bca 0x210e2d188418ade 0x168a422c0f50541 0x1ab435548478b2a)))) (q (q (q (w 0x212e2f284369093 0x1122426c0f5094a 0x10b2427c4ab06da 0x15bc428c0df06b2) (w 0x2086076882090a7 0x21563ba84630ed1 0x215e23384650f99 0x215c37584630dbd)) (q (w 0x11bc23687c490b3 0x1f9c23587cc90b7 0x11a4371485b90b6 0x216e42d86eb0dbe) (w 0x169a42ec4650ed1 0x35c215485f8b2a 0x218e170885e90c3 0x1aac432c6ad0ce9))) (q (q (w 0x131a434c4c710cf 0x17342da486b8baa 0x165417585a690db 0x118423287c490df) (w 0x1a1434b866690e3 0x21d6232879490e7 0x10d4432c8650cc1 0x19e633d867890ef)) (q (w 0xcbc26388798c7a 0x21ee1b98446865f 0x169243ec3570851 0xc042da487f8b2a) (w 0x220e35686389103 0x164a442c82b0c71 0x35c37b48878a2e 0x222e13182169113))))) (q (q (q (q (w 0xd02446c3570861 0x104c26c488f84e2 0x22e045815a9123 0x1de20adc0d70ee9) (w 0x19cc32d489381ae 0x225610783ab0c46 0xab244bc58f0f99 0x9f4149489983b2)) (q (w 0x9c419c489b819a 0x227e0db8298913b 0x169a450c2e10b4d 0x178c31248a3857e) (w 0x10742154625841e 0x229e0268208914b 0xb840db83130671 0x22ae17685a69153))) (q (q (w 0x2222456c599042d 0x87410b488981a2 0x22c63548628915f 0x10c23ddc7bb0021) (w 0x22aa459c3570196 0xbb414948b58b2a 0xaba45cc0dd116f 0xc6c10b48bb83a6)) (q (w 0x1aae44186aa917b 0x220e3e981990f2d 0x1a7631d869f0d39 0xab245fc6ad0d05) (w 0x165c23f48c18aee 0x188e311820e9187 0x231628a81dd0415 0x231e29982670ad5)))) (q (q (q (w 0x19862f68661086d 0x232e26388c98cea 0x22da38cc7190021 0x3ec00848b784f2) (w 0x125c46548cd81fa 0x146c138820a9197 0x1f044668790919f 0x2216442832c8f83)) (q (w 0xcca466c5850f8d 0x1b92468c24d02ce 0xc0414f48d38b02 0x235e31c832c91ab) (w 0x23661808885053d 0x236e30b869f0c75 0x23761ab840b0751 0x1b9246fc4630b15))) (q (q (w 0x5dc36748e18b0a 0x17a4334843491c7 0x125c14f85e98c62 0x1a7c33248e58602) (w 0xcc2474c6af11cf 0x192a475c177060e 0xe34325c6770d3e 0x16ea477c4c711db)) (q (w 0x1a7c31648f18b2a 0x18b62da829f0d5e 0x85a479c0f50d9d 0x1a7c30b48f585d6) (w 0x23d616c88f48c2f 0x9e414a48f78526 0x23ee275858c91f3 0xcc247ec4970869)))))) (q (q (q (q (q (w 0x16642bc48ff8602 0x21c05142838506 0xb6c17782169203 0x240e43385b485b7) (w 0x2416183849f098e 0x15e22f0c5e30bc1 0x19e426145e384fe 0x130e40c849f0d62)) (q (w 0x18c4334c67b0cd1 0x206613f82168d63 0x15e2483c0d9116d 0x21e419649098b2e) (w 0x21dc262490b898a 0x15a4110856090ef 0x243e43284c4921b 0x15e2488c4510b15))) (q (q (w 0x243429b42bb8576 0x167410b490d8ac2 0x1ac635882a29227 0xcca40fc0ed103d) (w 0x193a48ac569049a 0x17ac302464f8cf6 0x176c2ec80028c0b 0x8fc11b83388bb3)) (q (w 0x15a41e285368bb7 0x16c08d49178ac6 0x246e07181169233 0x247637a80610dfd) (w 0x187248fc2790521 0x17ac319461d8bd6 0x85a319c29f0bd7 0x192c264492183ae)))) (q (q (q (w 0x187e30f820e9247 0xeaa492c0610715 0xb4410b46578cae 0xba416b8216924f) (w 0x18a435485fc85af 0x1aa601382928c53 0x1932494c2230525 0x24ae300864d8d2e)) (q (w 0xa92496c63b0661 0x5f437d492f81d6 0x20b408d4931830e 0x24d6187892e9267) (w 0x1862358c6b10871 0x24de30086198d2e 0x10ea49cc83b0871 0x14ac489493b81c6))) (q (q (w 0x24f6077811a9227 0x17fa40fc173103d 0x24fe31d85ff8d3e 0x23f24a0c2ff0549) (w 0x16f2487c497121e 0x3b438949438b2a 0x251e02c811c928b 0x23da4a4c5850e41)) (q (w 0x46a47bc1e704f2 0x14240fb494b80c2 0x18ac15141b18362 0x18440e45ed8bda) (w 0x10ec43284c68c57 0x24ae495811a929b 0x253e21082810af1 0x18522c8c4670b21))))) (q (q (q (q (w 0x1dc05449518d5a 0x2136187884c92a7 0x23f24aac41d0889 0x1996357869f0cca) (w 0x10e234fc2410141 0x954199495781c6 0x249e16e892692b3 0x254a4adc22305e5)) (q (w 0x117c2c5495384e6 0x129418385b492bb 0x15a41e2856292bf 0x3ac499892e92c3) (w 0x2596120809892c7 0x259e1b084a50875 0xa4222bc4570b1d 0x8842d28571043a))) (q (q (w 0x25ae41d811492d3 0x97c19f496d92ce 0x17ec05c811492df 0x25ce20a83a292e3) (w 0x16324bac45f0b1d 0x84c19149778a1a 0x1408449798422 0x1aa448f497b800e)) (q (w 0x109422346a984f2 0x40c3dd497d8206 0xb4c171821692ff 0xb8e302811485a7) (w 0xd024c0c26b042d 0x3b438a498384d6 0x9ec0df8290930b 0x13415649878426)))) (q (q (q (w 0x9c3dd404d8096 0x9e4149891f0162 0x14ec29e88949313 0x263620983a89317) (w 0x221a4c7c02b037d 0xfc099499188d2 0x4d400f82949327 0xc54169499581a6)) (q (w 0x249a4cbc33f0682 0xb744c1499984be 0x266e20484d89307 0x135a342c6970d09) (w 0x12ac26b46978806 0x2544341499d8806 0x8dc07e81e88d07 0x13d24a8c2a90556))) (q (q (w 0xaa24cfc53906ba 0x13a618b85bd09d2 0x26860e280e30559 0xa5414982b512b5) (w 0x268e11b833e92b7 0x26024d2c5710525 0xcec1a08311062a 0x269e0f082a89303)) (q (w 0x85a4d4c8230d35 0x23a421b49ab8622 0x26b618b82a891d3 0x22ba4aac44d12a9) (w 0xa6413d88af8472 0x10b24d7c3410526 0x15b42de49b181ae 0xc4c4b749b389ea))))))) (q (q (q (q (q (q (w 0x26de2a185ba936b 0x2324dcc5750529 0x178400143cb8796 0x26ee0e587fa8bc3) (w 0xaa24dec4a70891 0xab24d1c3151346 0xc5449349bf83ca 0xc8a4e0c341067e)) (q (w 0xc7445e4323856a 0x270e10a82f2917b 0x16f44e2c2430551 0xab24e3c595063a) (w 0x272613c8815047e 0xc8a4e5c599042e 0xa52191c8151392 0x190431f49299252))) (q (q (w 0x273645e88148c7f 0x13924e7c02302bd 0x23a44af49d186c2 0x274e2e488e9894a) (w 0x275613c83230525 0x23d24ebc3171029 0x16f24e3c279138e 0x6fc14a49d99226)) (q (w 0x104c28783a693b7 0xfc02280a093bb 0x434005810a93bf 0x43602482a88217) (w 0xb5410b831512dd 0xb5410b496f85ca 0x15c42de49e185ca 0x2796010842c93c7)))) (q (q (q (w 0x2772305c6410c15 0x152c489464186ee 0x1c1a4eec5c10b7e 0xa524f3c7fd0596) (w 0x210c2bb8533131e 0x35c23088610862 0x27044cc898093d3 0x15c429285a49333)) (q (w 0xb8419d8293135e 0x8c11281be935f 0x259602289649383 0xe12293c5270aad) (w 0xd241be43858692 0xe061a4838086fb 0xdfa26dc34d09b5 0xd1c1ad437f8692))) (q (q (w 0x155e22a884e86b7 0x14da1c1c3490705 0x148429745378a4a 0x7460d381d08a43) (w 0xdaa1aac34306a9 0xd141b4436b868a 0x14be291854086d3 0x6d229fc5230a7d)) (q (w 0x1b446241b5834a 0x213e27d89d08a83 0x2502462c0ed12cd 0xbac4b4496781ea) (w 0x130e2e384c292d3 0x241241bc3b9106d 0x172446c49058b9e 0x262e291898a93a3))))) (q (q (q (q (w 0xa04ac00d0129 0x175c00145df8bbe 0xe2ee80028baf 0xeaa107c621041d) (w 0x19541d545dd8ca6 0x194e32c83aa8c43 0xeaa32ac65b0755 0x19b423a43ab8cba)) (q (w 0x181e356860688eb 0x180a23ac6ad08e9 0x19ec30446038cf6 0x177635285dc8c13) (w 0x18822ebc6a70bad 0x1a6430846218d4e 0x191634c86448c23 0x83a001c6910005))) (q (q (w 0x1a44329420f8d22 0x17ce33985f28ca7 0x177a323c6730c8d 0x19cc32a45df8ce6) (w 0x17d631b85f48cab 0x189a307c6370c1d 0xecc00846278c6e 0xd2e1a580108767)) (q (w 0x421a3c3470021 0xd2400846378e66 0xd361a680108693 0x421d7c3af0021) (w 0x1d3c00843b98772 0x196e3d980108cb3 0x4232ec7930021 0x1eb4008466d8f7a)))) (q (q (q (w 0x19ee3bf80108ce7 0x42348c7b70021 0x1ebc00846998dba 0x1a9e3b380108d4b) (w 0x42356c6bf0021 0x3c1dd40118dfa 0x2600483ba801f 0x257a006c00d0775)) (q (w 0xec441b43bb8b92 0x1b762e588ca8d7f 0x25237ec1771209 0x241a54095800a) (w 0x20d42a48733801a 0x12bc399474f8842 0x107c29285310e9e 0x1cce21588430842))) (q (q (w 0x10c421083590695 0x141c3e3474f8856 0x7c0df47678a16 0x1eea3bfc2951252) (w 0x200c004800d001e 0x3f407d83468f27 0x3f407d87ba8f5b 0x1ece17f88448f5f)) (q (w 0xa823dbc1db09e1 0x21323dec6b30bd6 0x12bc00648378b8a 0x8740e149058952) (w 0x77428a85410412 0x24a4179829283bb 0xaaa179c5710b3a 0x1a741964541917a)))))) (q (q (q (q (q (w 0x104c28d83a693d7 0x1da41b0877093db 0x16fc123831e93df 0xa524f8c59511e2) (w 0x27d613c89f38372 0x27de3e885050fed 0x27e639085050e35 0x27ee3c385050f01)) (q (w 0x15ec4fec57d0fe9 0x280620184d093ff 0x10841a34a03895e 0x281e2188861140b) (w 0x28262be857f0edd 0x282e15080eb0e49 0xcec12e82691355 0xc5419f42698682))) (q (q (w 0x9a44f0825d1357 0x9a64ef82ac84bb 0x2824efc2bf0665 0xa42506c239048a) (w 0x261c13d8a0f804e 0x25a411c8217130f 0x28464d783410676 0x22b2491c923071d)) (q (w 0x8862d585a70442 0x16fa456c4510b1d 0xb845084a138b2a 0x9c11381be9423) (w 0x169c2b882910526 0x261c1494a158b56 0x3942ec498784f6 0x286624885b4942f)))) (q (q (q (w 0x47250dc56f088d 0x124c2624a1d817a 0x46c14e81f8943f 0x17e214ec61d0c0a) (w 0x262207cc0f90006 0x3bc2f045f9820a 0x15c02985e09313 0x288e43384c49443)) (q (w 0x1784512c0e50541 0x7ec0fc81b30392 0x13120e4ca251442 0x268408b4a218922) (w 0xc5c39441f583ea 0x12c43c94a278e26 0x2e40d482969453 0x28b62cc85a69457))) (q (q (w 0x83e167820f0c69 0x17fc08e8a2b03f5 0xc2fb42cf8c2e 0x5c06180ef0007) (w 0x47408d81fb144a 0x187430285eb053a 0x17de2418a20802f 0x7d231ac3c90119)) (q (w 0x247c14981a90172 0xac1ad41f584f2 0x113c1e382971443 0x16ac215842f0ae2) (w 0x28be20e80dd0b4e 0x39607280bb022d 0x1392518c3c71441 0x7241d54a338396))))) (q (q (q (q (w 0x17ac30e81c8946b 0x28de06e842a8393 0x177a51cc0df0855 0x3c32e4a3b8176) (w 0x16d251ec009001a 0x3a408d430b8616 0x3bc50b40e980a6 0x46c05e8988942f)) (q (w 0x16d24c4c11d01ca 0x941ad4a3f9092 0x57c21783c91483 0x113c2154a4381ba) (w 0x25fe082897e948b 0x291e11882330b65 0x8c611882330b6d 0x7da524c0b90239))) (q (q (w 0x1814029811b006e 0xb845174a4b8c3a 0xff42ee865e949b 0x197e13c829287fb) (w 0x293e20e844f0889 0x17ac08d81ef0545 0x6408e41ef8c0a 0xce416e89dc8033)) (q (w 0x189c1d54a51862e 0x69c0d281f68c4f 0xe00180c294a7 0x1392061c1a90531) (w 0xf6c2714a558072 0x15c00c43d587aa 0x46c05685e08033 0x7ce0f981b3023a)))) (q (q (q (w 0x29521edc2e10cbd 0x18143514a55806e 0x29662a1856894af 0xce252dc2e1123d) (w 0x2ec2454a5d862e 0x195c32985d90ce2 0x298620e8a4494bf 0xb8414b85710b4d)) (q (w 0x299629185b094c7 0x1622533c2fb10d9 0x150c2e04a5794ae 0x29ae20e842e94d3) (w 0xbe419682b302c5 0x3a607485d90c3e 0xf442d8416381f2 0xe32536c49b098e))) (q (q (w 0x2b40014a6f87ea 0x3a41e984c694e3 0x178407c83ab093a 0xac1a340e9830e) (w 0xb0c17c832c87a7 0xf1c28f856a85f3 0x4c1b5835b09be 0x195c01c8a710c8a)) (q (w 0x13041fa811b023a 0x1841c7838b07e6 0x29ac227834f0f8e 0x37421586050c9e) (w 0x1c1435186a1083a 0x121424084890b12 0x9340f682870ba2 0x15f43d8873b0fde)))))))) (q (q (q (q (q (q (q (w 0xdae1768a2e8027 0x196a260c1e10561 0x21442158375019a 0x191620e844f088e) (w 0x47405680bd01d1 0x38c32287c700c2 0x3a63d8873b0fde 0x18405c8a450f8d)) (q (w 0x291620e811b022e 0xe3430683f50bb9 0xe452587c7036a 0x3a4322800100a6) (w 0x120c2438a4501c6 0x193c33c836b0e0a 0x1a8431f86050c16 0x93c12885890d46))) (q (q (w 0x1ec43f782870baa 0x16ac29981be8003 0xb8452d83db004e 0x1e1c000879b01d3) (w 0x38c322400183da 0x3ac390436b948a 0x1a8c3028a450c1b 0x2622538c5d50b12)) (q (w 0x195c1d585d900ae 0x29140728a6d01de 0x1a8430288490cf2 0x121c2c486a30d36) (w 0x1fdc38285cb0906 0x1e6c170885f145e 0x1cec3f7800114e2 0x28ac08e40018f62)))) (q (q (q (w 0x39630280531496 0x1fd249ec0531279 0x5cc39040018002 0x15f400980011457) (w 0xe2c00c83548003 0x1f1c1ae806107ee 0x4e20e8a4f0896 0x1843e3844f10a1)) (q (w 0x414081811b0cb6 0x1782517c41d01c6 0x6405681b51496 0xe2c307811b023a) (w 0x1f1c1ae864300c2 0x28bc527844b0026 0x18143d8873b050e 0x18340f74013883a))) (q (q (w 0x61c00987870033 0x1a8432786a304a2 0x132424685d50b12 0x16243508679098a) (w 0x1fda009c5d5030e 0x28bc26289d7093e 0x1a8c35086050cf2 0xb8452e41b58b12)) (q (w 0x17442e587f50fee 0x1e6c3c38721036a 0x162400c86a2836b 0x661268013036a) (w 0x24007800d0cb5 0x1fd443187f6836b 0x27fa0f7c5d10b96 0x640be8705149a))))) (q (q (q (q (w 0x4009879b03de 0x12c40da40018afa 0xc4c4a18a1307d6 0xb8443f85310a66) (w 0x17442e587f50fee 0x15c0fd40138fe2 0x113c43d40198366 0x193c35041ef883a)) (q (w 0x183e2a184f28c1b 0x4740fd80b90185 0x107406e842e8187 0xccc34e858890f7) (w 0x1874061469d8baa 0x1e8451e40c38c0a 0x28f62a488f0945f 0x27fa522c987042d))) (q (q (w 0x61c34e82bf10be 0x293600783489497 0x15f43cd80011495 0x1fdc18387209497) (w 0x1a8c31f83311496 0x1e6c2ea81870b12 0x27fa525c57d0002 0x1843e34a4f90c6)) (q (w 0x10ac3c3844f002e 0x1c1416f80dd03ea 0x18143d8873b050e 0x14fa00bc41d0c3a) (w 0x16cc0e58a5d8d2a 0x18414e81f91312 0x1cec00b836b0f8e 0x8b430e86050f62)))) (q (q (q (w 0x14cc2cc8a6d042e 0x1e1c3f885ab0b4e 0x187430282e103ea 0x293c3fb857b0fea) (w 0x19e434d88490d46 0x28ac00985890d42 0x6000857d1496 0xf426383f3074d)) (q (w 0x2c41a38677091a 0x17fc428842b0886 0xdac22786450852 0xdcc27b8017883a) (w 0x17543b385010fda 0x7d600085070f36 0x5a14ec8130235 0x13dc0fa801306e6))) (q (q (w 0x1d9c28385010fda 0x42838a2b0002 0x4e2a588f48003 0x5e12782510c45) (w 0x7d62a381e109dd 0xc5c528826b13b9 0x24006867286d7 0xce22d9c7db001e)) (q (w 0x15f43ea4645862a 0x292000c0011313 0x192c1c74a2b8132 0x28fc31c464b898e) (w 0x292e5118880947f 0x1fca527c8671101 0x29c60008a518b02 0x3344edc92913b5)))))) (q (q (q (q (q (w 0x110a539c85104fa 0x123453987bb06ea 0x111a539c41d10a2 0x10aa53ac375020a) (w 0x29d43dd8a77819a 0x16fa53cc41d10a2 0x29ee2ca886f117a 0x30a53ec63f0659)) (q (w 0x1322061c63f13be 0xb1c31148ed91da 0xcc419982fb060a 0x29fe24f872493bf) (w 0x200c2468a7b1016 0x43c68a711012 0x250c009885e9503 0x200c009c86f117a))) (q (q (w 0x28fc1964a839012 0x122c542c2c1147f 0x177444a866f05f6 0xac40e281f6950f) (w 0x6fc32889790c3a 0xd3c0d4802b0716 0xbb406e887b052e 0xfd454384830e12)) (q (w 0x112c1ae88ef077e 0x1ee4400874103da 0x9e43f985091012 0x93c541880b0b9e) (w 0x2a2620e87a304a2 0xcb40a582b3041d 0xc1c303863b02c2 0x46c39285fb0bfe)))) (q (q (q (w 0x83e400874101c6 0xd3c3028a4914d5 0xace263864b0cfa 0x12e414b83ad1441) (w 0x1c2417680dd10f6 0xfd454384730906 0x12fc54482b3077e 0x20243dc88010e82)) (q (w 0x83c13c87f30a12 0x202c2e7824f04a2 0x1e8c3e680611506 0xdc52f420f850e) (w 0x46c08e801903f2 0x277c31d85ff0c2e 0x177432a866f0916 0x24b200cc0610a12))) (q (q (w 0xbb439282cf060e 0x1d0400c84830e12 0x142440487b91002 0xfd42e780610fe6) (w 0x30c33e84c7077e 0x1843f98509041e 0x202c2e782790f9a 0x24200cc7a31506)) (q (w 0x175c0b185f107b2 0x248c47683530072 0x2b4305863f0a12 0x19f4302811b023a) (w 0x16d201bc061098a 0x11d20b1c89505f6 0xa5c4e0815d026e 0x13943fd413785da))))) (q (q (q (q (w 0x39401c88f503c2 0xc1c15880f9038a 0x1ee4401874105ea 0x38c3c682790a12) (w 0x181408d811d015a 0x52423a403980c2 0x18fc05e8039065a 0x184302811d117e)) (q (w 0xe409b87088073 0xdc1fa83f702c6 0x95412782510172 0x18140618849023a) (w 0x64262867d0cea 0x2a04541880b0b9e 0x1d040f6878d04f2 0x1e8c3ee87b91002))) (q (q (w 0x1fcc2848a711012 0x6600087cd00c2 0x168a01bc8f51489 0x12c425987930a62) (w 0x21bc01b854b11e2 0xde40488030b2a 0xe6128824f150d 0x286435985eb1415)) (q (w 0x1ee440087410072 0xdc40583010b9e 0x185c51a403983da 0x18e431d8a191056) (w 0xe406183310d66 0x1d0415983bf07ea 0x1fcc28487b91002 0x1e8c18085cf00c2)))) (q (q (q (w 0x7b401b880b14fe 0x202c2e78a7f1496 0x7b43e68019006e 0x453887a30fba) (w 0xe649f811c8033 0x16da061c44f14f1 0x1aac2db40e59092 0x30c3c640f98662)) (q (w 0x6400087dd0187 0x7b42278a72826f 0x5840a5832c841f 0x17ec2ff86070c76) (w 0x2e439280eb022e 0x292c227841d0856 0x10742278a370e12 0x4dc10783010b9e))) (q (q (w 0x29c401b880b0032 0x43d181ed0fba 0xde41582a08033 0x277209bc4f51375) (w 0xc4c4ec420f8626 0x2022159c26b04be 0x44058a5110c6 0xd4c1c542cf8032)) (q (w 0xb7c06e865e88e7 0x12e6417811a88eb 0xab22eec5330b55 0x18640fb81c50bf2) (w 0x2e40d4811d0c02 0xb8413c83db14b6 0x14fe349853e8be3 0x1c9418780eb0971))))))) (q (q (q (q (q (q (w 0x29c440485f10f1a 0x1f342848061059e 0x6400087dd0fe6 0x17c62c088088973) (w 0x1eea2fcc9330549 0x14cc0668597012a 0x200c2d5842b0b4e 0x2024170887d146e)) (q (w 0x107422788510b02 0x105c13a80510fe6 0x643ee805b0d92 0x24200cc4b90002) (w 0x24d22fac1650bea 0x1692325c11b105a 0x3ac325455b8ab6 0x17ec18780368c97))) (q (q (w 0x111c071811b0e4a 0xdce1b9841d089e 0x19be200840b0f25 0x1fec0e5864b0e49) (w 0x12e4061801906e6 0x6616780010fba 0x400c81730e49 0x6651185b48003)) (q (w 0x247a061c8ad0001 0xb3e48382ed037e 0xdce48f86a9037d 0xcc225cc54709e5) (w 0x14cc2d2464b8072 0xc8c4bc83728d27 0x241ad4323902a 0x16ec2b684ee905b)))) (q (q (q (w 0x16d243dc50d0a86 0x13b2491c5cf093e 0x150c47d85bb0ada 0x195243dc50d10f6) (w 0x7da496c49b0922 0x18740e4893d03e6 0x124432b41c98c0a 0x285c31681f38936)) (q (w 0x17e42e7835306a2 0x18cc328461d8602 0xc0428483f7071e 0x86c46c46338c3a) (w 0x6cc34084dd0a42 0xeac3458a170392 0x1244319892d03e6 0x17e42e785090936))) (q (q (w 0xc04316861d0602 0x39433a41b38b9e 0x726228842881cb 0x1f3a0d9c5810365) (w 0xbfc4b141f38b02 0x124643c84c48437 0x14860fc89370235 0x584196814b0989)) (q (w 0x17fc303863b0cee 0x122426246078bf6 0x9ac12f82168c3b 0x18ce437831284d7) (w 0x194608e8813098d 0x29321bdc37b088d 0x1c9a33bc36d06ea 0x27040aa46818b02))))) (q (q (q (q (w 0x984053468b852e 0x21e62c087f69027 0xd22499c0370c71 0x10744284935819a) (w 0xde180803690a3 0x13c4276824303cd 0x20162c0880483cf 0xcc226dc52909b5)) (q (w 0x14a618080370c72 0xa4a49bc0cd0859 0x1524486493d941e 0x1f542c087de92c7) (w 0x14c442349bb8186 0x277e2c6800093b3 0x1c721b9c9c706e5 0xdcc3c181cb0436))) (q (q (w 0x14343eb89bb10de 0x1840c387db03da 0x30c3cb87c313be 0xb5c14947db8002) (w 0x16043ea49bb81ba 0x181c08d4a0b8186 0xc8c24f830701c6 0x1840c381ed0e3a)) (q (w 0x1f6c3f085cf0f86 0x22e438080c30f2e 0x1e0c13c8a0b0fbe 0x72c0d946078186) (w 0x277c28687d70c0e 0x1f643d587370002 0x1f543e18061030e 0x30c3cb87db0fc2)))) (q (q (q (w 0x181e28b88de8367 0xdcc2d28227123d 0xa5a1b9c595138e 0x22d2c9c10aee) (w 0x6cc28b81b311be 0x3ac38e40018002 0x1f661708a148367 0x30c0f68a0b0fbe)) (q (w 0xbfc15040018002 0xf1c1ad40c381d6 0xf561ea84c68fb7 0x22e607582ff02c9) (w 0x237e1e883cf09c5 0x1a3429743d587aa 0x282e129833293bf 0xaa224ec49d098d))) (q (q (w 0x3ac4a04a0f83a6 0x13b447d84ee9283 0x139c1f3838091f7 0x285e059814489cf) (w 0x131a22dc45b0b1d 0x232511c18507f6 0x6e05380a90036 0xc921f4c3e90709)) (q (w 0xe12190c321042a 0x34c09a432587ca 0x11b42c7407380e6 0x25be4b78980946b) (w 0xaca4c0c3df06fd 0xfc0984a458a86 0x23242624a49855a 0x293603781349497)))))) (q (q (q (q (q (w 0xcea535c06b0695 0x4d2538c9830626 0x6fa539c12f007a 0x24a40df4a7986b2) (w 0x2a0620f842e94ff 0x111a4e2c2471389 0x29e42184a83883a 0x9e4086881494f3)) (q (w 0x2a1e1b0843a821b 0x7842a889e31359 0x2a2602481e893c7 0x1782545c2e710bd) (w 0xeac21b80e701e2 0x2a3e43984e2951b 0x117453c4a918876 0x2a4e22688a494f3))) (q (q (w 0x7a253cca790529 0x104c2b54a95846e 0x9760cd825c952f 0x292a54cc1051505) (w 0x10e254dc481091e 0xa42154a9d81e6 0x2fc08b40298852 0x2a860c38116953f)) (q (w 0x14643da8a330e99 0x1a141a284f70a1a 0x163a551c6670b1a 0xd1454e4aa588ce) (w 0x2aa62a585c0954f 0x10c2555c46110c1 0x1ec206dc0db06b2 0x106426a4aad8afa)))) (q (q (q (w 0xdbe1b784ec955f 0x20e2276c2bf10bd 0x12bc2e040898112 0xe2a559c5491563) (w 0x2ad61a183450a16 0x13d255bc2e70b55 0xd145194ab98a9e 0x2aee17385a69467)) (q (w 0x142c55a860d0b11 0xae42d3460d80c2 0x2af620e8028956b 0x6241dc83b022d) (w 0x10f255fc18705fe 0x119c215483b9076 0x2b0e139820a9583 0xcc2562c9330659))) (q (q (w 0x18e44074ac784aa 0x2b2e2e488809593 0x17a617f85e91089 0x1a1e34386691539) (w 0x1112566c50d0f69 0x2b32567c4430096 0xe2c32488bf1466 0x2b3630486309467)) (q (w 0x3ac06182ff02c2 0x2b4e20684d895a3 0xd6a56ac54311f5 0x17408d4ad78a62) (w 0x23960e588e495b3 0x2b2a358c1cb0d61 0x1a41054adb892e 0x2b7e2b785a695bb))))) (q (q (q (q (w 0x2b4255acab50285 0x5ec1964ad182e2 0x2b8e0b8832c95c3 0xb844474ae585fe) (w 0x2ba6210842a95cf 0x230a21ec0f50879 0x166c23f48c3894e 0xf8c2e04aeb8952)) (q (w 0x107c57543e387c2 0x2bbe2b785a295db 0x2bc61e183c50852 0x16da579c5190b25) (w 0x1f43bf486990d2 0xc042e785e495eb 0x2a8c5534af7892e 0x2a8e55286db0efa))) (q (q (w 0x1eae55189110f55 0x1843d584f71465 0x1b6c3be8343068a 0xd0e30387a9154a) (w 0xd0c3a685190f55 0xd0c55687b88687 0x1d360f6851e8687 0x13123bec1810659)) (q (w 0x114c45247ab8932 0x108c222491181ae 0x3f403581329467 0x292607e8a489547) (w 0x1ee2553c2350a5d 0x2be63d8857d154a 0xa5257dc1db0559 0x35c1ed4afd81ae)))) (q (q (q (w 0x255e411895695ff 0x4c2580c2550655 0x12bc51e4af595ea 0x2c0e13c82ac947b) (w 0x183657c860d0db5 0x258e1d6840312c5 0x222a582c08702ad 0x96c105488b84b2)) (q (w 0x1041c24b0783ae 0xe861d083a907ce 0x742584c2ed0df5 0x2c2e27184e5046a) (w 0x2c3613c80dd0529 0x2c3e0c481770d71 0x1a62471c18711c5 0x1ba4004800d001e))) (q (q (w 0x230e21188c28dd3 0xa82588c8bd1285 0x2c564158b1381e6 0x168c11482b5042d) (w 0x17542624b178b4e 0x2a7e0b48a9e9633 0x2c6e013801d0409 0x2c7603e84650269)) (q (w 0x1dfc035827d0c6d 0x1ce237813500e6 0x10da58fc497086d 0x2c8607a86310cd2) (w 0x21cc21d4845908a 0x85a439c361109e 0x8042cc82270c8a 0x296c2d385ab142a))))))))) (q (q (q (q (q (q (q (q (w 0x80639f82e10b1a 0x46c05c80e313a9 0x186e30d8603023a 0x1464395806103ee) (w 0x16b40d281a709ee 0x2c8e0c383290b1a 0x2c8e59186070e69 0x1aa414980b10c6d)) (q (w 0x43415481d311ea 0x2c9613c873f102a 0x1cf258dcb1b13e9 0x1cec593c73510e6) (w 0x1cdc28e8513094a 0x69c01e81050416 0x144c5934b2981c6 0x12942c681a70a3a))) (q (q (w 0x18dc08187370e76 0x2c6e0718b1b1652 0x68c1fd80730e69 0x1dfc01180a50d76) (w 0x1bf406983f311f2 0x1b4407e80fb0c6e 0xb3c4ba87391646 0x1cc438687451636)) (q (w 0x8fc1228239063a 0x9e410883151392 0x22f40db837280e7 0x1cfc03988f50522) (w 0x25d439c42cf84f2 0x1cc406b86d11646 0x23d414987450402 0xb3c13c873f00e6)))) (q (q (q (w 0x1b44591873880e7 0xdcc3a2846f08d2 0x163c0398b250e7e 0x18430d8a528403) (w 0x2c9439f83730e56 0x1cd42c684f700e6 0x21ca167c7310402 0x1c3439c8737093e)) (q (w 0x38c0d38a350202 0xb3e0bd82ce88d3 0x80439a84690da2 0x1cc40f086f30e7a) (w 0x20541ed88f7116e 0x1cec13c82a9021a 0x2c9439f83730e8a 0xb3c398420180e6))) (q (q (w 0x1aa448382e10de6 0x2c408f86370da2 0x2054086858f0402 0x160439d407380e6) (w 0x1ce039811f8e86 0x8060308361103d 0x192a167c5170e69 0x27ca234c05b04aa)) (q (w 0x41444c446f81be 0x18de22788508c37 0x1d04325c57d0e75 0x27d2039c0730d53) (w 0x7410446bb81a6 0x173447446f38372 0x65c054470d81da 0x125c2d847318832))))) (q (q (q (q (w 0x1d0e06b82928e7f 0x21fa3a2c05b0239 0x12b450948518a62 0x164c28c89e891d3) (w 0x241e2bb829491ef 0x136247bc8f70d51 0x23da4f9c1970832 0x3cc39b48f788c2)) (q (w 0x13dc4ae4a538546 0x1d0258dc64b0e82 0x1d024aec64b12ba 0x2c8e4ae864b0a2e) (w 0x1854415845714a5 0x2c8c39a806103ee 0x1cc39781a5034e 0x192c3a088f70da2))) (q (q (w 0xd8434346159636 0x1cec39e8737109e 0x147428984570e6a 0x1d044ae86150e56) (w 0x69c47b86d10c96 0x163228ec0730e5e 0x18416746158a32 0xa8c317861903ee)) (q (w 0x1cac0d281a701e6 0x1cbc2c684f70c2a 0x2a94368407380e6 0x4368407380e6) (w 0x1cac28e873908b6 0x1ce03987370c2a 0x1aa20d2c5431285 0x12e2039c11f00e6)))) (q (q (q (w 0x26d4493411f83ae 0x1eaa0d3ca711306 0x11ac44841f782e6 0x12e62b7842e859f) (w 0x1cec03985850e59 0x14762a589e080e7 0x18be2308adf0855 0x1362325c3e109b1)) (q (w 0x10da343c41308ba 0x143456a46a981c6 0x14c4206856a8da3 0x1cb62a589428e57) (w 0x139236dcaf90db5 0x144458344e589f2 0x1cd60c88b048e5f 0x1d3a08fc511023d))) (q (q (w 0x1654179473788ba 0x1ce60b888b885e7 0x1cfa1dbc3b712c5 0x140ee473b8b8e) (w 0x1cf606b8a0683bb 0x29e2234c18308d1 0xed425d473f9252 0x108453b44b7896e)) (q (w 0x77603681dc8977 0x1fb23a0c31d13c5 0x1b1a280c5010a0e 0x296a283c6c509f2) (w 0x2f451d474f836e 0x2694455489180e6 0x15aa455c0dd05da 0x1c5245cc53304da)))))) (q (q (q (q (q (w 0xf1c2d548f78932 0x258e456879692bb 0x1dec4e488f51429 0x23dc40e80e301e6) (w 0x1e844ba87991262 0x1e744b183611156 0x145c3ca80610a1a 0x2a9436c85190e96)) (q (w 0x105426c47a18b1a 0xd84073843891ef 0x260e41e811692c7 0x7c3bf80690695) (w 0xd8427149b58aee 0x466079811893c7 0x281e3f185cb0fed 0x6d251dc4a50e41))) (q (q (w 0x16542bc41b58fe2 0x14cc17585aa94a7 0x8a458b89dc94e3 0x6d425488f10a96) (w 0x28f442f85a30a62 0x13424eec5950fe2 0x10da53bc41308ba 0x64c26c4a7981ce)) (q (w 0x1fda56ac41308ba 0xd8421c4adf8afa 0x20964128a9c95f3 0x293249ac0df1269) (w 0x29fc57e4a4d81a6 0x38c4394a7f81ae 0x11bc2bb8028960b 0x2c6e2c087ec960f)))) (q (q (q (w 0x1fca591c9ff1011 0xb84591858113fe 0x2c1c23381b90532 0xd1c2174b0781ae) (w 0x2c9e1ad842e964b 0x2ca624f84990fc1 0x2ca438e84970e51 0x2cae17089fe9653)) (q (w 0xb84596ca511011 0x2cbe170846713fe 0x26d606b89b51649 0x119c3f8857d1005) (w 0xdf41d68b269663 0x281a1becb25009e 0x219421d4a078afa 0x914397837c90cb))) (q (q (w 0xce42ed81230252 0x9c45988217111e 0x15dc13e827b036e 0x35c59782930532) (w 0x4a62298465160e 0x10da1bec57d0fc5 0x1f9a592c0f5094a 0x155425a4b2f86fa)) (q (w 0x15e42de85bf083e 0x2cce2bd87e89663 0x15dc4304b3585c2 0x4a459bc0d70526) (w 0x1f9a59acb351673 0x10aa59acb35154a 0x130c4054b3b8aee 0x15cc20e83fb1662))))) (q (q (q (q (w 0x146c43087cd0ade 0x202438482170912 0x1b2439288030f1a 0x65419a8aa50f5e) (w 0x35c10181350262 0xb7c16882e105ba 0x4a459a8b370516 0x2b744da4131960e)) (q (w 0x4d2261cb070416 0x130a19bc33703fe 0x35c09483370976 0x85c12189168987) (w 0xcdc26185931006 0xb8416e80d70262 0x4c60948b3705a2 0x35c0988b3b0529))) (q (q (w 0x15ec3ef41298252 0x2ce459581288263 0xcde32584d28253 0x282a261c44d0851) (w 0x3d415245938306 0x15cc217464b861e 0x200e0b8811a8f5f 0xefc26249b581da)) (q (w 0x1cc4c543bf898e 0x175e03985d69317 0x17622f0c0730bc1 0x1cc2ef45d980e6) (w 0x188e03986228bbf 0x187a312c0730c49 0x1cc0b1461f80e6 0x2256039889482c7)))) (q (q (q (w 0x297a00bc073002d 0x1cc0014a0b80e6 0x1ce0398a8c8007 0x2b8a52fc3f51129) (w 0x114c3ee4a8d860e 0x119c37044538dd6 0x114e2298add88a2 0x1e22491c3071245)) (q (w 0x19c2571c78709f2 0x2bc0b046538ca6 0x94c44a40ad815a 0xfbc052467187fa) (w 0x2c1e29982250aca 0x248c53eca7d0d65 0x8742b24923860e 0x17841d54565844e))) (q (q (w 0xccc17b80169657 0x60430e4b31865a 0x2cd62be86ea8c3b 0x1b3a59bc4af0dd1) (w 0x40c2224b3982da 0x17542c44b3d884a 0x147628e8942967f 0x2d06105801f040d)) (q (w 0x260a5a1c92109e5 0x2d1e0b88b4581da 0x2d26108821505e1 0x2d2e24a848f0cad) (w 0xabc2a081d31031 0x170e45e85c29033 0xd6406a84650861 0x10c400e83a2969b))))))) (q (q (q (q (q (q (w 0x37c2174b4f86b2 0x2d4e020837e96a3 0x4ce09980b10269 0x24ba5aac1cb053d) (w 0x2a24155492f8396 0xd843154a898552 0x2d5e3018a9e8c57 0x24ea52ec62514b9)) (q (w 0x24ee27a82b106ba 0x168a0dac57d0369 0x264a292c5250a56 0x3cc294452b8092) (w 0x2bdc21d4529830e 0x21244364993892e 0x29fa436c3310c72 0x208c54e4b5984f2))) (q (q (w 0x10742614b5b8d36 0x2d7613c82a88987 0x23525afc8231021 0x2d8635185eb0396) (w 0x187a5b1c2c91129 0x38c1584b658a7a 0x61c1984b6785ea 0x5c4076881c96d3)) (q (w 0x22164428b1296d7 0x3cc18087bd0b6d 0x177c3094b6d892e 0x18b25b8cb0b16df) (w 0x2db424b899309c2 0x10a25b9c0f30602 0x239c4084b7586b6 0x1abe24b873b0d5e)))) (q (q (q (w 0x26d2248c4910665 0x2b2a39dc331127e 0x239e18080f30f7a 0x14963f885251009) (w 0x1fc619988db03f5 0x201624d853b0b61 0x6b60d6825103f5 0xfdc1c783c10991)) (q (w 0x39c07885e0871f 0x3cc01882a28783 0xc1417d86228547 0x24fe03e89ec91b7) (w 0x8124f5c9eb0b11 0x62456349ed80e2 0x2dde16388da9597 0xf042f083670871))) (q (q (w 0x1fd44ee87f68873 0xf5c2d845e18fc6 0xb8458445b1886a 0x2c26128861e93bb) (w 0x1fd25bccaaf0d79 0x14fa5bdc78707b6 0x1bb21b4c3690c8e 0x1b5437786cd116a)) (q (w 0x191e06788b68a7f 0x1b5437688630ddd 0x272e29289ca916f 0xaac1888315042d) (w 0x151c27a4b7d8a4a 0x2c462928b1096ff 0x1e1a45ec5251179 0x2e06292876f1332))))) (q (q (q (q (w 0x16f20a4c1490655 0xc5c2df4b838a86 0x53c0a6832c8b7f 0xc4e2928312829b) (w 0x25210bc525042d 0x149445440958a4a 0x245e29289169153 0xb5a16dc52505b5)) (q (w 0x149449342d78a4a 0xb4e29282d2924f 0x265a486c5251219 0x14944cc49978a4a) (w 0x22be29288ae9333 0x23d24f0c52513c1 0x14944e348f58a4a 0x273629289cc938f))) (q (q (w 0x222a0c5250a81 0x149450840098a4a 0x88629282209423 0x3a006c5250019) (w 0x1494482400f8a4a 0x29ee2928a7a920b 0x83a159c5250565 0x1494416420f8a4a)) (q (w 0x26ee29289ba905b 0xdca135c52504d5 0x149400943738a4a 0x69e29281a68027) (w 0x2912319c5250c65 0x14944b74a458a4a 0x19de292867692df 0x2c5a12ec52504b9)))) (q (q (q (w 0x14944454b178a4a 0x170e29285c29117 0x24825a1c5251685 0x149428e49218a4a) (w 0x149629288188a3b 0x188a353c0090d4d 0x3c33d481985fa 0x34348467b8012)) (q (w 0x183a348c009001e 0x343534b858a22 0x98c18946a7801e 0x4ba131c33b0682) (w 0x9ec4454b8781c6 0xb8414c82931152 0xb84319889c9153 0x2400786589713))) (q (q (w 0xc4c445833e8cb3 0x98e13182e505aa 0xd0419d83111115 0x278444589aa9717) (w 0x197a16acb8b05aa 0x9ec4f849ab938e 0x2e3e4d58293171b 0x243252aca551615)) (q (w 0x11ac49f490d8a86 0x138c55384e4927f 0x1bc40c586b889cb 0x9cc28d820a954f) (w 0x283e45e8a0e9723 0xc7445e82d7113d 0x2e4e0ba86b4913f 0x2e5612d8267042d)))))) (q (q (q (q (q (w 0x1b625cbc0ed153d 0xf9c2dd4b99916e 0x12d21c2c38507ca 0x2e6e509894307d6) (w 0x211a292c8bd0a49 0x340084b9d8a66 0x1a625cfc009001e 0x2e8636680c901b2)) (q (w 0x1b1244cc2791131 0x146c2b446c580ee 0x289c1554ba38826 0x289e07680e3130a) (w 0x158a5d2c28115f5 0x2e9e288854304ce 0x19ea32cc00d0cb1 0xc4410b467b801a))) (q (q (w 0x15d428887b68623 0x9e457d4ba995f6 0xb844d288a09757 0xc4618a8310934b) (w 0x8125d6c1c30409 0x13525d7c8f50472 0x70c1034bb18806 0x9641694bb39682)) (q (w 0x1792169cb8b132e 0x27524cbc43705ea 0x2e2e13c892916fa 0x2eba5dac0ed13a5) (w 0x2d4c1054baf851e 0x144e289858c976f 0x13ba5c8c07b1721 0x179c54e4bb98a8e)))) (q (q (q (w 0x96c0ea820a8bcf 0x26064c085689777 0x16ac2cb85310f25 0x125c57b8436977b) (w 0x24fc28d88a695ef 0xb5c14c48a780fa 0xb844f84bbf819e 0xa825e0c29905b2)) (q (w 0x16542de8bc385ea 0x1cbc1cb811e978b 0x9ec0db8216872f 0x2bda5e3c2930532) (w 0xb9c3b14bc981e6 0x15345d146f78dee 0x14c45ca82170f26 0x169c2d585990b2e))) (q (q (w 0x2f2e28d8413118e 0x2c5a557c191155d 0x2f3650988f1048e 0x128c29d8a8f0869) (w 0x64c1694a8f86ca 0x12a4257879285a7 0x82c11f85c0979f 0xb6447a8b950a96)) (q (w 0x24845dc4b8f971e 0x24862b68599042e 0x20cc1f38b95176d 0x76c57d8ba904fe) (w 0x128c1b28a9084ff 0xffc204879286cb 0xffe026834887cf 0x1e4a0f5c23703d5))))) (q (q (q (q (w 0xe419644098952 0x128e0b881168073 0x266a419c9770f11 0x2bee3f387cd10b6) (w 0x16ac5d4c533042d 0x2ee60d287fa976f 0x2d1a40cc2f71031 0x12643924bd1894a)) (q (w 0x128e07684a297a7 0x8825eac2db0b4d 0x14343f64bd78472 0xfac5094bd98b0a) (w 0x1d8a5edc5950b7a 0x61448c4bdd8f42 0x12940b48982830b 0x2a225efc0ed1233))) (q (q (w 0xc4a5f0c2a90bb6 0x82a5f1c87f0a66 0x15444a14be59116 0x2fa6076872497cf) (w 0x1d3c5f5c3110551 0x2f9a5f6c27903b6 0x2f9e4f082e50626 0x1fa3a7c74f0621)) (q (w 0x3cc4a2407f807a 0x2ece0e98bb2928b 0x2e9a314c6290511 0x151c10b4ba78a66) (w 0x14cc2b6859911f6 0x16640fa8bb691f7 0x1f325dbc5a70ada 0xdba5f7c50d0a1e)))) (q (q (q (w 0x152c588436f8a8a 0x1da2177c2db05de 0x2c8432545458c0e 0x15645884b21894a) (w 0x2fce0bd870297e3 0x2fc25fac5970b51 0xd844724bf18a66 0x14e40e284f297ef)) (q (w 0x23f42db835d11aa 0x85a46ac8231092 0x2fe62b6859903ea 0x46a5fdc65511b5) (w 0x2c542fd4bfd80a6 0x102620484d297ff 0x11ba012c0250c69 0x113455e463584f2))) (q (q (w 0xdbe287836e957b 0x23aa30ec5d30c39 0x143447d48eb8b9e 0x2e3613c8b8c91f7) (w 0x2c1a436c5cd10d9 0xa6c5134b0784da 0x9fe288827e944f 0x14a24f1c4fb13c5)) (q (w 0x173c5b945298b9e 0x2c1e2038b0696e7 0x462513c5ad144d 0x17b42fd4c0180c2) (w 0x2f0e4158bc29807 0x169c2d585991751 0x15a2602c2db1753 0x1dc2603c4010a9a)))))))) (q (q (q (q (q (q (q (w 0x1ac1d34c0992ee 0x302e0bd811680d7 0x1f9c57d83370811 0x6040c386cc8813) (w 0x261e16c898695f7 0xc7a606c40509a9 0x5240b04c0f856a 0x18c441586090c72)) (q (w 0x664508414982d6 0x2c860e58b209823 0x82a609c3011095 0xb6447a8b9503a6) (w 0x23d45e34c158cbe 0x30663b38750982f 0x14043ab84f90eb1 0x306428287568a03))) (q (q (w 0x142c3ab47678ece 0x2e9c45e4c198a0a 0x13e43ff4ba7834a 0x13e43b84c1b8fee) (w 0x16da60ec57f0ede 0x15d429c82b105ea 0xd7407184f109e6 0x208c42488fd086e)) (q (w 0x1aec3e044f1892e 0x13e437346bb8536 0x1cbc60b47c18dca 0x28b410b4c1f80fa) (w 0x13e43e44a2d91ea 0x13fc3f64c218a0a 0x1c62610cc210f8e 0x12a459b4c23801e)))) (q (q (q (w 0x1cbc5a98b42966f 0x169a5a1c2150a8e 0x16143f94b538ada 0x131a613c775184b) (w 0x16143f14c298712 0x39e07389829857 0x2ba2616c0270861 0x16143cd4ae98196)) (q (w 0x30c62c28786985f 0x184a619c9750ed9 0x2f9c42f4c358be6 0x30de2a3856897cf) (w 0x1b2261ccbe9022d 0x1c9426c816f082a 0x10560b387e708ba 0x47261dc977184d))) (q (q (w 0x295e030850b14ae 0x30ea5a2c4991689 0xe2447e4c3b9412 0x23de22e88f6987b) (w 0x2f5e19d8bd70681 0x81c5a082270385 0x310611c8216987f 0x310e2ca8b171425)) (q (w 0x1e4a47dc8fb0b4d 0x31162b7859710fa 0x311e42f895f1015 0xa41d4841f07cd) (w 0xcb21f3c35900ea 0x2d9e0bd8c0b16ce 0xd361a683490f6d 0x188a3dbc3790019))))) (q (q (q (q (w 0xd6a311c2c1058e 0x129433043c38786 0x14c4577887c9893 0xbfc0b8888495df) (w 0x312e3d98724910b 0x15bc2cb882d085d 0x7ee12a81fa989b 0x20b4007834b085d)) (q (w 0x13c2416c00d0012 0x61c4f544f183b6 0x314628884f0989f 0x2072629c3450869) (w 0x2f5a1b1c05506c6 0xef41c54c558326 0x2ff60788bfc98af 0x30921b1c0f106c5))) (q (q (w 0x28243ba4c598afe 0x315262ecc5918b7 0x23ec55b4c5585ce 0x245615f891491f7) (w 0x5a47dc2e711f5 0xd5c2174c5f85f6 0xeb41d884b498c3 0x1286250843698c7)) (q (w 0x2352278c51509e1 0x235618084971056 0x10d2632cb49162d 0x3ec5d24435933e) (w 0x10d621a85b6933f 0x3c1a583470851 0x1afc206800d0012 0x118416784d9066e)))) (q (q (q (w 0x2e962e78778859f 0x17b2633c41f0851 0x20f45cb4c698396 0x2fc5a34b9781da) (w 0xc742ca8b16968f 0x31b64f0885e98d7 0x2e7401487ad0a49 0x233a292c41f18ce)) (q (w 0xd845484c6780fa 0x31c605f898298df 0x31ce08e8b5f0bf5 0x211624b830f1089) (w 0x31a2638c0ed18e1 0x173c3d14c6981ea 0x172c3d34c759016 0x18c263acc750baa))) (q (q (w 0x2c4e07a8b1316ae 0x136c17882b714a5 0x15a2529c41f173a 0xb8450443998732) (w 0x31de2be878696af 0x1fb263ccb5710bd 0x15f43904c7b8afa 0x2d4c5bf8a2c98fb)) (q (w 0x281a5bfc2e114e2 0x1e6a503c4bf18f2 0x17545038c7f8afa 0x2442f98016940f) (w 0x10ec09d83d9006a 0x19a412a816102ca 0x18e4318832b0c12 0x3d40e58c6912ce)))))) (q (q (q (q (q (w 0x20ac3d9403585fe 0x26e42ae84ee87b3 0x1f6c010802b014a 0x21842178465004a) (w 0x157405245f381ae 0x2bf43bf84ef0046 0x17cc2bb857314fe 0x152c43788ab01ae)) (q (w 0x694122823f0472 0x105c3e644ef908e 0x68408d801b00c2 0x95436484ef0dd6) (w 0x69411c82450656 0x23d411680350ff6 0x126440084bf057e 0x2764455870902da))) (q (q (w 0x18e417f80f510de 0x1e8c3ad83d90bf6 0x217c39280130f1a 0x11943ed40358eea) (w 0x35c430846f085e 0x11c428d839889df 0x23d21ccc42f0856 0x1f6a2f9c7750e5a)) (q (w 0x13bc232828b13da 0x13be06b8861085e 0x1f341a883531655 0xf3427b851b09ba) (w 0x6a401680691776 0x2bf423787bb0f26 0x13bc2bb8421083e 0x19fc0b08139027a)))) (q (q (q (w 0x10dc33586630c16 0x20043dc88470a5a 0x3d44ec88ab0e12 0x2e5447a80130f1a) (w 0x4e63ba87f305b2 0x1376364805d0f99 0xf842b4801b0a36 0xe6420f88350f26)) (q (w 0x17ec251811b0172 0x4e437581a1162a 0x22ac384816d0866 0xbfc07a886f13b2) (w 0xb645ca80130f1a 0x17cc122823f0a96 0x1c9424c87a3006a 0x217c3ba88f5097e))) (q (q (w 0x281c62c877510c6 0xb6606b89a48273 0x9d419c8a710621 0x2c843c68999033e) (w 0x1d6c17087251156 0x22e42a38a2c8733 0x1f345f784170ad2 0x46c364806104ea)) (q (w 0xc3c58a85fb030a 0x3b4455870902da 0x7940268b7e830b 0x9e406680df0f76) (w 0x1fec0c2878d07b6 0x1d6c16c86eb0732 0x22820c2c725097e 0x25213ac2e1177a))))) (q (q (q (q (w 0x33406f87bb00ca 0x9c44558a71134a 0x9d420383b5075a 0xf6e02080948733) (w 0x9f40dc83f10f76 0xa641088247048a 0xed41d68bc70526 0x844109832689df)) (q (w 0x37c3dd8065012a 0xed420384ef019a 0x67c3a78275075a 0x4a4138888f113a) (w 0x12dc40582e1030a 0x12fc219813918ea 0x316450387751156 0xb94189851c812b))) (q (q (w 0x2f8a193c85f0273 0xd2c15d44ef8272 0x3c004800d13e2 0xaee5cd8595096a) (w 0x1c3c3a883610bd1 0x14b63ed842e8a3b 0xa1417880070196 0x2e744238579056e)) (q (w 0x181c26d82bb083e 0x32e4ec859512ee 0xa160d28a531735 0x32c1778b49162e) (w 0x32e2ca84bf0866 0xaee5a48c0f0509 0x32e2ca80cb0b4d 0x17a6299821f0acd)))) (q (q (q (w 0x1f1a28ec51d0e95 0x18c433485851022 0x14645ec851d16aa 0x3b4315451d8a2e) (w 0x1b5c3a4878111c6 0x1474419877b0e26 0x8e42b485190a2e 0xbc417782f5063e)) (q (w 0x2f6c55282b50bd2 0x152447883e1091a 0x2542ca85a70196 0x2f5414240cb864e) (w 0x16544a1854b0b4e 0xf862ca8c64850b 0x15143b088291811 0xf8443f45178e8e))) (q (q (w 0x22f418e853317aa 0x2bc56843e18b2a 0x51c15d85a6815f 0x5402a80af0006) (w 0x162c25189b510aa 0x145c1ec85190bf6 0x3b414283e10ec2 0x1c4436a87630932)) (q (w 0xc9c55280cb0eca 0x16542c384bf0866 0x84c18f40cb812a 0xc3c58942bb8422) (w 0x1fdc4228720863f 0x23143a843e18b0a 0x25dc30388230eb2 0x1b4c0768a9f0bf6))))))) (q (q (q (q (q (q (w 0x145e3af870f0dea 0xaa415581c51609 0x162e30387c68a3b 0x23842c287210402) (w 0x25dc3f645178a2e 0x145e28b85e98b0a 0x1d242f9c31117c1 0x198e2f986d68c57)) (q (w 0x19a638982010f01 0x198c30385f30f12 0x169c29985710c56 0x145c47d82e7156e) (w 0x1fb21f0caa507c2 0x2a9404a45178b0a 0xc09e8b2a8be7 0x182c08a8161015a))) (q (q (w 0x14ec1a883530c0a 0x209c33581cd0b5e 0x18446288731522 0x30243b489ef09fa) (w 0x3b40b989770c0e 0x125c3b28773012a 0x1b5438880cb0ef2 0xf843a3876f0be6)) (q (w 0x1e6a09ec0cb012a 0x1f421a8c7f70b9e 0xd4e39486ef0402 0x6c642786830361) (w 0x4f4065858506a1 0xf86314811c86a3 0x4f41a88ba50ec5 0x24ac1c640cb8196)))) (q (q (q (w 0x25430a80ca827b 0xd461b086b08197 0x28b22d7caa50da5 0x25dc37345f3847e) (w 0x1b7c2d780f51052 0x2a9436784990c0e 0x18a41b986d68c53 0x18a655286ef154a)) (q (w 0x19ac29c85eb1789 0xd84079843b1522 0x1c3a315c75709f6 0x3cc1a8862b0932) (w 0x4ec00b43518c52 0x1824448814902c2 0x17ec31880531542 0xbfc1ec89410bf2))) (q (q (w 0x1bfc0e5871b0932 0x181c1a887510f96 0x3cc3d088ab1262 0xa6c31488630686) (w 0x4ee4bb875880a7 0x2c520a4c1a50e45 0x17ec1ec814905ea 0x24c409d80610236)) (q (w 0x218c07987a11156 0xdfc0028b268277 0x2a8427980b907ca 0xf642b985fb0be6) (w 0x143436881a50a86 0x4ec3e4871b10f6 0x181c43789d90866 0x4ee43180f30f42))))) (q (q (q (q (w 0x1d22029c62900a6 0x183a0a4c3730cd2 0x1c4c40f835d0be6 0x1e04030850d034a) (w 0x5241b987490f12 0x18a4437860700a6 0x5264bb87fe80a7 0x163428683530ffd)) (q (w 0x14c3af80950c0e 0xd4604a80cb154a 0x173c2f9c7d90f41 0x1854065809506a2) (w 0x30ac3b64095812a 0xd460cc82ce8197 0xa12315c56f0851 0x12a44db4663917a))) (q (q (w 0x1b241838b008cd3 0xb3c0cb81670e4a 0x1a0e03089b48cff 0x72c42746b18f9a) (w 0x296c49e81be8da3 0x2cba37ac2e104f2 0x218c56f472d812a 0x1dfe2be87568ecb)) (q (w 0x1e8600680091845 0x15bc531898f085d 0x300438d47b39142 0x2e448c8720904f) (w 0x1b943c380f30f66 0x22ac3b2857d0e0a 0x317453886f51822 0x2ffc61c47658e5a)))) (q (q (q (w 0x1fea414c169061e 0x1c92419c82b125e 0x1e343d980b91052 0x1d9440587090dd6) (w 0x22ac60888630dea 0x1d9662e872d14e2 0x35c230873315bd 0x1c066852c9053)) (q (w 0x12a45758a770286 0x211c51e86e9083e 0x20a4377898713b2 0x173463f452d9156) (w 0x21160158afc9053 0x2114218485596b2 0x35c230827916b2 0x10bc5188bc0908b))) (q (q (w 0x1174416841f0952 0x211c4ec8a3d0e66 0x50c57681b490f7 0x3344ec88ab147a) (w 0xa6c56f898710f6 0x167c2be85e09173 0x1d9404a88290bc3 0xa940e2813691f7)) (q (w 0x21543c6413781ea 0x20ac26883e5026e 0x1e4c31c84030a9a 0x14c440583070cfe) (w 0x15dc2b9841f057e 0x210c39984310e4a 0x35c2308aab0c5e 0x4de5388a2d0eb6)))))) (q (q (q (q (q (w 0x33420f814315d5 0x4c51e887b0f26 0x28b410a88ab13b2 0x288414a42a594e2) (w 0x10c42bb85310e7e 0x29233fc42b1086 0x1cfe13080670126 0x104c2148025033a)) (q (w 0x3b441e86b090ab 0x1e8c392883d894a 0x10ac22e86eb0eb6 0x1e8c09b82a51016) (w 0x3174396876511f6 0x14401280a490f7 0x10c40ce83ed049a 0x1a1c53b832b136a))) (q (q (w 0x20f431f860508ba 0xc1c07684370cd6 0x1bac0bd8725094a 0x1d6c20187090f46) (w 0x1e8c09b82a51016 0x169c15f88ab0eca 0x15bc2d185310f26 0x29c447d887b083e)) (q (w 0x1a1a41ecc5d0e5a 0x1c9242ac45d10aa 0x20f405c887b97be 0x4dc37582a51016) (w 0x1d9447d87a30e12 0xa9662e872d1156 0x2ea23b2c2610339 0x2684427483d93c2)))) (q (q (q (w 0xd8441188bf0876 0x2e7c5cb871891f7 0x1ba43538009001e 0x170424684a9120a) (w 0x2e24545854b0632 0x2b7c41e835113b2 0xc6618c8ab08d4f 0x20f4353854d15be)) (q (w 0x24660bc8ad88d4f 0x146c4bd807f1759 0xc445d981d31176 0x1fe108827104ba) (w 0x16ac2cb85310369 0x97650482e11142 0x28ea495c57d0dc9 0x24ac079883b0afa))) (q (q (w 0x80c027835d18ee 0x33406f82910766 0x15c40b382450172 0x19144d285db0216) (w 0xb844508ae7113a 0x100c2a685691412 0x10cc41e86a704ba 0x1cb41a882a504e2)) (q (w 0x1fec41188c4809f 0x15a408a85110bf6 0x15343e680b900ba 0x251436481670806) (w 0x2f2c3928645134a 0xe6457382751016 0x20f46138b8905c2 0x9c41a8804f0dd6))))) (q (q (q (q (w 0x20b2027c72d054a 0x42e35f88430a62 0x2c9a101c40d09a1 0x50e0a18007019a) (w 0x6d412ec41f15d6 0x28b410a88ab13b2 0x35c08541b594e2 0x6d456f410b88c2)) (q (w 0x2e8c2a58ade836b 0x29c4516825b036a 0xd2213aca09036b 0x107c21580c7114e) (w 0x24fc5a684bd0386 0x5e45bc41c388ba 0x20a413a417982ce 0x15dc237835a84eb))) (q (q (w 0x118455580d70862 0xfc41ed83828733 0x2ec40ce824507b7 0xed41d684af0b82) (w 0x29c4516854d0806 0x15a42888adf08df 0x10cc516825b0a9a 0x22ac1cc8a710806)) (q (w 0x672322c3ad1412 0x9cc11082db85b6 0xf945d1893f04b6 0x19143438a7707d6) (w 0x19160148b748443 0x9d613a88290441 0x54461f855d09a9 0x9720a8c2b905e2)))) (q (q (q (w 0x170411f81511156 0x310c15c825b0a96 0x1e4c20f84a915d6 0x2764423885f173a) (w 0x12f4101879282a3 0x55a101c4610d7e 0x260c05c842f1482 0x1afc23d8709099a)) (q (w 0x3b45a383b1083e 0x1bac39284bd02e2 0x97624684330406 0xd741b0811f0ff5) (w 0x2abc364805d103a 0x3b45a38709180a 0x9743928171094a 0x202c3e687a30eea))) (q (q (w 0x10cc0a882030dd6 0x174448811484bb 0x6c0e886c90c26 0x59404780330186) (w 0x19ac2f586050c16 0x14443fd88c510e6 0x1c240bd87b903da 0x31ba047c0ed060e)) (q (w 0x14e42a387fb09f6 0x1334265808f0ad2 0x12f407683b10d7e 0x1f343d187f30e4a) (w 0x54410186eb1016 0x96c11688ab0866 0x9d412e8a71145a 0x1234152872d009e)))))))))) (q (q (q (q (q (w 0x107c0a1847e8573 0x1fea0a1c7930b2e 0x13dc288853918de 0x14c4206872b0ace) (w 0x1c9425280ed0286 0x96c10a88ab0f9a 0x97415c8a71145a 0x54440582030dd6)) (q (w 0xa9439682750866 0x1ec5154143809e 0x3840ce800b04e6 0x54c20981c31692) (w 0x33442a87ba80f7 0x23403d8a2d1556 0x107c254842b02a6 0x231c2d185310f26))) (q (q (w 0x146c53b8c4507ce 0x117420986871796 0x13c13a84330286 0x309a03dc2a50e5a) (w 0xa94396804f04ea 0x24461a8b0a8287 0x26c06181650066 0x6742f5860b0d0a)) (q (w 0x23c439866b0cce 0x1c9418380ed118a 0xf341d681ed091a 0x1e8c384817b0806) (w 0x1fec1b084f70dd6 0x25c1ed408f8a22 0x46a04dc3b5075a 0x26c0ce41519272)))) (q (q (q (w 0x11bc405808f1762 0x96c2a685690a22 0x29c41cc8a2d045a 0x10cc3e681431156) (w 0x13c15282750fe6 0x1cb403d8403075a 0x96c13982da811f 0xfac1f28ba3127e)) (q (w 0x23c3438bcb14ee 0xa94027827500f6 0x72c2f3404f8e5a 0x72c1b085e680f7) (w 0x11840cc8336811f 0x80e2aa83188287 0x154c0f1837909e9 0x97605880e083c7))) (q (q (w 0x1db213ac08f0f99 0x18543f187d90b0a 0x26d2152c095009e 0xae60308b150bf6) (w 0x1c7c17f8aa50dc6 0x1f9216dc7990eaa 0xb6c02742f18396 0x13c1528615012a)) (q (w 0x32a16dc0950f8a 0xd840a840cb812a 0x5ec3f280e302a3 0x28b4381850d1392) (w 0x32c4558a710b1a 0x1d5455286e300c2 0x13c16d87850c2a 0x25415287990f8a))))) (q (q (q (w 0x32e1ae8a9c812b 0x252152c0370bf5 0x1b6204ac04f0c0e 0x15bc32242db954a) (w 0xc662d585a70a62 0x13e02789750129 0x128a04ac00d0695 0x25ba1ccc2ff17fe)) (q (w 0x208c06543db8332 0x46c0e285fb09e6 0x28b2065c0f30bf2 0x12945b543e794e2) (w 0x11ee281808e88df 0x27aa23fcc7918fd 0xbd4378818109da 0x1c444fc81a51156))) (w 0x4cb8e46 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,815204864639705113),(1,19949194611137382822494212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(9,140204712583349),(11,14905446628855839596585),(12,38690312137563702892675104),(13,515044718053547161499015979150),(18,108313439338637),(20,14497235077),(26,5172640921551539483027675940577332),(27,1860056469454905366),(28,316932297389292586809755336712),(38,109413689344135),(39,16979599447),(41,631425893780928358101197529175),(53,70125667467947571359719559),(57,56826646987983072070380302455355416580),(61,31435871731111196889522201),(63,5132006767426203655235171515703448),(68,65894021054729772913016965),(69,7564011842069356322970),(71,31435871731112846156963865),(74,8043730788922128744580),(77,2654101775293129250961359343008973535396987025),(86,86441664369572614550757395),(87,28412155085388391460806675),(97,1396151622303997977),(101,4827787959666002072814074915397640),(109,118760745967749),(114,13023977846617617973310),(115,3468379716618840866835),(116,1139516820879220904),(124,316951037510537185169835950112),(133,9335065924476312395929),(134,104465887043719),(140,10330568524683177787400),(143,127006881996969),(148,1008912431551160473),(152,138552827387990),(153,972865490711109768),(155,5132063715992113997241436567429185),(156,140204712665277),(157,42374274431822766977448476831484665881),(158,257515709381291294091886379016),(161,123708951240857),(164,139654687866982),(166,96718788354523707256053781),(168,31133049917325893372657672),(173,1116976830227611700),(177,4259616578594857141790073091914923799635935276),(188,68010268572417933160194073),(194,5132063706320707440310109518700631),(210,140204712976574),(211,140200686035104),(214,89464348029149190027550728),(216,255046176679795866753950859272),(217,963817602948472855),(218,76472860053299504981459065),(221,99517413433477),(225,42207552960517843244134128422323822745),(228,136903627784388),(232,10846928735012546469894),(238,1040442026922156167),(241,1040455772629491847),(243,70126220951332925597876358),(245,1035927981732978822),(247,127008023060630),(249,138551887700040),(250,1044962122311065775),(251,106390194929469984247898137),(253,89464347867006408698503176),(256,31133418915280303409061913),(257,1148541613930717359),(263,140202632290476),(267,12483674284),(269,19647073881740212246355976),(272,626465669593572572551432839255),(280,14093889002891697856559),(302,6641530511650326749316),(305,1148557006153785504),(308,453139858071396603970599354503),(309,12953534641),(314,5030532793992940392373678862835737),(319,8523359642337515217046),(321,1139534964633067667),(322,77078356061857884082258100),(334,1589788262325731336),(337,11437373169105750794247),(338,1265581318641999894),(345,140203706032305),(348,215423632130220117813346164761),(349,105565935550637),(359,15100805273),(361,1013416031312748701),(362,1139516820879122592),(363,103915996954781),(364,139101174407321),(365,136902083084312),(369,15975024496765919461384),(375,1148557005885464733),(376,8486511133003174191143),(377,9408969986663605567636),(380,96718788498638895130607647),(389,14093889002891697938463),(392,106115691372716),(393,140200686117036),(396,139102718066876),(399,38386604753960420403027993),(400,139650863194294),(401,9371810781190369378454),(402,1035950524204638342),(403,17114833089),(407,2596388618047743710802222395031584),(411,123709555335328),(417,1491011),(419,108311694327940),(420,109411205955716),(421,116008275722372),(422,70126220757662196286144644),(424,15101075609),(425,628933991856331619699601891369),(426,1459221259950268420),(429,112163609419908),(433,3468379739159299039239),(434,38387453524891684332757014),(436,33551454981417354465230854),(437,1148539963723669685),(439,127008761307337),(441,1148557005482795176),(445,8523368657784918950023),(446,15033376864),(447,963883583378350214),(448,1035941177416278150),(449,1035945575462789254),(450,9408965503956914069638),(455,7140220307840622786016731407319048),(459,1040450824424513705),(460,3210026233039891406868),(464,591805464962424588981524570308),(469,15053020595190753755202),(471,112709740839044),(473,113809252466820),(475,1148556459015676111),(476,120406322233476),(477,14093884498192089227295),(479,12987084341976450572320),(480,15089828501747556081668),(481,114912388489348),(485,1067447680156934276),(489,108312969494662),(490,886471458323293278057397870624),(492,1860034479222349855),(493,1139534413736370329),(496,18135842811238431282331656),(497,140201759989950),(499,16980025518),(500,1035945575395221638),(510,262470492148165809933201719312),(511,896316943107244164),(516,631424381406074128967431421976),(522,9150490350062179459097),(538,63477573954810790385991253689264431166),(540,1012738319093439244299231444996),(542,12617996332615760011295),(553,119305065381912),(555,16711950551),(557,16711868569),(564,38688024583643434395533329),(567,38386604821521011883319304),(569,99135754586070623149162501),(570,106115154485405),(573,3800421132487614603289),(575,140204712075328),(584,316941969976585257892931043360),(590,106390194929463386641268767),(592,1540300897656692758),(593,10330568530181138620436),(603,139653010940118),(604,16845930644),(605,14496997523),(608,8523251546600273993878),(609,15101255876),(613,42374274310488623126377373124631363614),(621,1884387),(622,9150485859658302169097),(626,7424248318090267605799171332358214),(627,1076488417469587590),(628,77078245421935184387170482),(630,17114832957),(631,140204712665279),(632,8377207155361564435922026194804823),(640,126455112474729),(643,1035907087253446672),(649,16711999657),(651,15435874357),(654,470472529852196690280275697737),(656,257506036793998641153001570312),(658,77078356039340984852881561),(659,1144045712428351662),(660,38386973832963681350451225),(661,972869339471618183),(662,76472859940702364585893912),(663,1648386740299874350),(667,138554371571884),(671,5608377720133963186200),(672,1148518522240204950),(674,136901277843508),(683,1013428127551529110),(685,1139548160718766257),(690,1071984268623061157),(709,16710926408),(712,16712007833),(713,96718788228420167769726993),(722,7785372775352454250637),(727,136900472274968),(728,115465033922674081118478415),(729,981902380337037398),(735,1148555358832697527),(737,9408965508355497320620),(747,1769950938648330244),(748,1787965337157812228),(749,106115489980583),(750,16980082861),(751,1823994134176776196),(752,139096677621856),(753,1126024165750956215),(754,1544805049455853630),(755,31435871731111196889497625),(756,16710942773),(757,3547447),(758,227052842434582),(760,138555109081189),(761,1139547607070474304),(762,556749474090244277097970156648469169831942),(763,106390195064580722116526109),(767,3449113),(769,3514649),(770,3547417),(771,2040009),(772,3514655),(773,3547423),(774,576527277656399913),(775,1148545463832068262),(776,3252519),(778,2039977),(779,3449129),(780,3481897),(781,968374537145360519),(782,12987070831177568362525),(783,1783483730447679532),(784,14499618272979467206722),(785,14905446628856040898589),(786,1842030525603495980),(787,11252991316006586122306),(788,626472922189151458461081067544),(789,16846094532),(790,4722938491703528972326),(791,1139534413400580244),(793,1148557006153965749),(794,100617462030469),(795,118210990350469),(799,3547457),(800,8523409190730717003911),(802,118761350332616),(803,1139511323186667673),(805,11437553330685045162015),(806,3481929),(807,3514697),(808,316941969976531196553111699464),(809,12876304794493026664514),(810,14942340130748496445506),(811,14610298737421724516418),(812,981897982156013608),(813,80273342496868),(814,864771401797632064),(815,103366375415956),(816,227055460081686),(817,631425892858739786401388593324),(818,1724948482781536326),(820,1148555359436939483),(822,1134987379439861884),(823,1117012568382709880),(824,144294679032498808326202026140991415001134),(825,963850593599782998),(827,8043748802220925706372),(828,3514721),(829,981897982156128310),(831,9335065929972595359892),(832,16912261150),(833,84628017435291377369079833),(834,3481959),(835,15101141152),(837,465520165232438128281692356756),(840,1035947774888738918),(841,139104999669933),(843,1013431976446255264),(844,684627416702812184),(846,36573843402994766131363872),(847,53199193175658590463164552),(850,1008886589873487968),(852,188026622558295),(853,3137857),(854,657604719426961424),(855,38388006954235494054682697),(856,5679688767732671858479633814249497),(861,76773541869104381845233790),(863,14698610888),(866,761192458859872272),(872,108202661339699891323461673),(877,548888),(878,38387859321727311988129814),(884,981897982155882520),(889,8560104494653659848837),(890,9334921796642577678504),(891,9334903780586948034588),(894,572010484359241759),(902,4686017978110256078873),(908,80273342496798),(917,1139538264174731440),(919,127005338443912),(920,8301827550826086908040),(921,1148557008301654164),(922,8301958157414907936913),(923,123708548219014),(924,86441664383096057816621070),(925,2596363850481581651626321066008584),(926,972877035583094916),(927,7674750854405274304647),(928,1148544911525994671),(929,103366241173657),(930,10330361346455935025169),(934,1117020816129196073),(935,9334921801040758481065),(946,7084346957656585633944),(947,109962438058089),(958,96718788372538105765789725),(959,11275280424),(969,1117012568181407864),(976,119860593524766),(981,106390194929469984247906335),(982,887309742174822532),(983,15235317908),(985,9334921795542462038164),(987,1040451374381850759),(989,1116972980930379896),(990,210560637919254),(992,1035911485299957784),(1004,139101174407336),(1005,130305551278212),(1016,2596405940442843567584320935952392),(1025,10330469432297236119560),(1026,14093889002892302229583),(1031,96718788228420168440864797),(1032,1540287703718486089),(1033,7674633752568625479820),(1034,104465887043734),(1035,846776247090651269),(1036,14905446628856175190060),(1037,6383316631413488566420),(1038,28412966809682178847457288),(1039,3579060201952221798408),(1040,12618009843414641926169),(1041,3383639),(1042,1481732110858772505),(1043,693306871500774874749214072852),(1045,3383607),(1047,154485544902678),(1048,2287643980713353723924),(1049,8377249254085287559378848803184665),(1050,140203706269907),(1051,4686036011201939824671),(1052,8043501078399339872396),(1054,16980123822),(1055,3468379716618840883208),(1056,16846094484),(1057,139104060375188),(1058,1013410533620383897),(1059,17114833132),(1060,3383679),(1061,4722938491705206751254),(1062,576530577130709023),(1063,13208332683068834390054),(1064,140204712763580),(1065,1130522267216158853),(1067,119307280253000),(1068,119305065267224),(1069,977347096280104984),(1070,977380085454143540),(1071,17114833084),(1072,118761350144153),(1073,140204712665269),(1074,1589822351347335190),(1075,3137889),(1076,316951037510550711912844738592),(1077,106389936675054051356319776),(1078,38387859308204417270284320),(1079,140204712566957),(1080,119307280056392),(1081,31133566520765789206003734),(1082,977386682523910208),(1083,38689205319407381590360096),(1084,17046683773),(1085,74958086829581517044523028),(1086,118761350340809),(1087,140204713017532),(1088,14093889002891697987639),(1089,7895931627206777421888),(1090,38688836253903923871735833),(1091,16711876809),(1092,84122639171612),(1093,106115355779241),(1094,118761014763668),(1095,106115489931424),(1096,14942159953224739758086),(1097,1143998427991883828),(1098,262470492037476332793191841836),(1099,118760678555720),(1100,824258248953741447),(1101,12617949331),(1102,106115624304809),(1103,77076068480927015890034836),(1104,139104999710901),(1105,16980590653),(1106,14497276052),(1108,9408978994412616229012),(1109,16980025501),(1110,2040023),(1111,105015844151461),(1112,3416373),(1113,972890232944042131),(1114,140204712566941),(1115,7121127828872801714200),(1116,76472859940702364585893943),(1117,855784546259771542),(1118,140200551833772),(1119,3383655),(1120,116010759012502),(1121,1139534415481462938),(1122,103367843513964111937658905),(1123,1139538263033618601),(1124,194070111248406),(1125,38690312137559853796425750),(1126,13422362677),(1127,905329639316308104),(1128,11806713432827434115132),(1129,10201571352),(1130,8377209640306557322775957288263735),(1131,15200693613227263098912),(1132,38690311993429820635922464),(1133,14905541226988472623148),(1134,1044953874564718728),(1135,1612345848116158543),(1136,10200981528),(1137,83569393803297),(1138,314467903397401868480129982505),(1139,38388006882169101775986713),(1140,1148557008301646014),(1141,11806488217657465503775),(1142,2596405950115430860254854288506888),(1143,2596405950115504647231149126713352),(1144,140204713033950),(1145,684594975807307799),(1146,139100905971886),(1147,123708548317329),(1148,100617461989524),(1149,1022593787373476292885285101641),(1150,1540300898059345990),(1151,96718788507646094117044256),(1152,62871706505693199774892168),(1153,1589841045729558590),(1154,1148541615004549255),(1155,116010624778388),(1156,1139534965237235890),(1157,316941969976585257893065359392),(1158,9408974512256821362892),(1159,38690312137562603045568544),(1160,14429888665),(1161,140204578291884),(1162,792353564789136549207498825760),(1163,1135037963551768748),(1164,10330505459994743455761),(1165,1261090910939324436),(1166,7379454319985005109257),(1167,103366375415972),(1168,9335183032362355490985),(1169,38690312137547757826342943),(1170,99135754459968184181399577),(1171,106115557138606),(1172,99517749108884),(1173,10201538584),(1174,122408425186410819356295234),(1175,93695551328666361425813529),(1177,176475777458198),(1178,109413554888838),(1179,972892981387763859),(1181,56829324605287432133439569433671221335),(1182,103366241173637),(1183,1013420430365892761),(1185,140204713033918),(1186,100061396803607),(1187,10330505461644010881029),(1188,434206),(1189,10330505466592283009046),(1190,316941969976562748141802356758),(1191,137454121574547),(1192,69520245214845787398537369),(1193,7674606730971398152334),(1194,123709958054038),(1195,227059285286982),(1196,96718788228420167501348881),(1197,76169411045732989051043988),(1198,139101979844796),(1199,14093889002891228225567),(1200,130857454641328),(1201,12618036865012607426579),(1202,13825794191),(1203,11437373174605322436639),(1204,139100369068205),(1205,12654610563498200170504),(1206,21103583736698346516996984514950627336),(1207,139101174423712),(1208,15200788170675012681736),(1209,68010047252095123510665352),(1210,2040033),(1211,2040039),(1212,139650863194285),(1213,117657945956485),(1214,972895730301067411),(1215,9150553435095270719608),(1216,71939646520200921903136902),(1217,3468379716618840883220),(1218,864738961506115607),(1220,14362288214),(1221,314470321470415540720478142508),(1222,8560302678878136598664),(1224,16711950537),(1225,38386973832966430800666646),(1226,7969808689242353901701),(1227,7047232766734649450518),(1228,106115154485408),(1229,1013428677173125280),(1230,1013428677844263072),(1231,1040432130579177619),(1233,869295345343258784),(1234,139101174407316),(1235,1040435979809603759),(1236,3088727),(1237,1148557005482795156),(1238,1148524020133937318),(1239,1139516820744831124),(1240,972892981387763865),(1241,9408911461310067622054),(1242,10330568530181138620424),(1243,140204511650014),(1245,99517749117085),(1246,8302021240249378193558),(1247,1040432131183132807),(1248,11275640973),(1249,9298023808193663434908),(1250,131403921899695),(1251,1148557005885464757),(1252,100617462079638),(1253,9335183005420965167254),(1254,1148518522441531542),(1255,6936718953624775065733),(1256,38388006751549868504039456),(1257,4686035992508765560854),(1258,9371810781190369230996),(1259,1148524020133961878),(1260,17114833101),(1261,815249400364433540),(1262,1139514621720789020),(1263,1765480330611507246),(1264,139101174472878),(1265,13208364209366677250121),(1266,972892978166177925),(1267,9298194926832661831741),(1268,1139534412930941081),(1269,38690090808144070837764128),(1273,123709554892945),(1274,824258248953725061),(1275,1144024264971591785),(1276,109959283810334),(1277,900819989153259574),(1278,16912449657),(1279,2064505),(1280,123709958062287),(1281,140202833805519),(1282,116011698274436),(1284,1474681),(1285,168797668150216573936684183442075429158916),(1286,7047444454062500708488),(1287,9408663734191960457385),(1288,1139516820744896672),(1289,140204712902846),(1290,139100838863016),(1291,119859250946199),(1292,14093889002891899527230),(1293,1130522268155822230),(1294,10330320812410021150725),(1295,106390194929469984516341791),(1297,106390194929471082819952657),(1298,1396149973036507155),(1299,77075773310452154306338839),(1300,77078171589914098054824056),(1302,139100369043628),(1303,981897982156210240),(1305,999919528296767638),(1306,16711950489),(1307,118761350144157),(1308,118761350144133),(1310,140204712927439),(1311,38690312124036959078678560),(1313,7748533334249726804125),(1314,140203236270257),(1315,1720445434922934319),(1316,7969817696441138839687),(1317,38689205319407381590048790),(1318,7969808679346279424133),(1319,13023977846616543993911),(1320,16644022392),(1322,886453928013460628651850924055),(1323,38690090668519286236192788),(1324,1148545463832150192),(1326,33551602663459632861003820),(1327,17614238560735380151456110419145769004),(1328,14430052500),(1330,1720445434923409502),(1331,14093884495993535733819),(1332,140203236507838),(1333,7785431306752970793092),(1334,115465402857555555510771744),(1335,99135754568059523376398344),(1336,16980025517),(1337,972865490711117959),(1338,7969961829224622252167),(1339,15101313225),(1340,1540282755445891091),(1341,1148557008100057269),(1342,14130782456952109105184),(1344,14698446996),(1345,118761685827734),(1346,316951036920110768772467654685),(1347,12618036868861838041110),(1348,8486358058452854882472),(1349,140204712665245),(1350,96718788507646094452449305),(1351,572014334193623119),(1352,33249297426092078395867158),(1353,15101255828),(1354,1035925232349929606),(1355,1062977070509400240),(1356,972895730301067399),(1357,38690238350585758451236886),(1359,10330415389101976133654),(1360,10330613566177009647636),(1361,7969898763983680381063),(1362,2039961),(1363,725163654659670032),(1364,140202632265903),(1365,123709152469145),(1366,991299),(1367,123709957578897),(1368,1148548761964372158),(1369,140202833731774),(1370,1139548155148460178),(1371,139104060186781),(1372,9408879933364501004454),(1373,139104999710877),(1374,15101255813),(1375,2596462895357311828762590961721369),(1376,136903291773076),(1377,1044928033423761544),(1378,38688024583653881769361430),(1379,96718788228421267012976657),(1380,124524082079556639459106845),(1381,96718788372538105765634065),(1382,2547999),(1383,999917878962176135),(1385,123709555318944),(1386,123708548587677),(1387,1139541011276013700),(1389,115457101809195093984813111),(1390,136903760986136),(1391,17046683769),(1392,96718788228421268288020505),(1393,1035927977974374454),(1394,96718788228420168440864793),(1395,1139516820744904864),(1396,14496800915),(1397,1148541614736162970),(1399,139102718107849),(1400,139102718140621),(1401,16711876777),(1402,65289410665557006031700116),(1403,4685909891719199383574),(1404,1540287703248609302),(1405,702645111263600673),(1406,99517749035161),(1407,1139516820879220889),(1409,100617462005910),(1411,76473118312215738227761288),(1412,119687567144357779625852969),(1413,886453928013460628651850924038),(1414,100617461989533),(1415,79171347292193),(1416,1148557009173799084),(1417,26296424220610443178385433),(1418,1860034479021023257),(1420,106389936675054052161626144),(1421,15436062822),(1422,905316444572688532),(1423,1540300898059345942),(1425,16913465468),(1426,1540300897387995167),(1428,139652338819167),(1430,16913465464),(1431,16644833376),(1432,8194885800189954724829349793832992),(1433,138553498476640),(1434,136349643218968),(1435,9408852910117267636248),(1436,684600471889092632),(1437,14496981140),(1438,999917878961954963),(1439,1693419987324903489),(1440,1044931881915957381),(1441,574474001590633507421867573417),(1442,3579060181061500870676),(1444,864795044384989340),(1445,119687567288493311217205314),(1446,13490135173),(1447,972891882211819653),(1448,115461875736709),(1449,16980402364),(1451,139101174472825),(1452,824258248886657156),(1453,1697904892972556313),(1454,104465887043750),(1455,1860043277261791305),(1456,13909417045358889328681),(1457,20771337592410081520240230993746149422),(1458,119688342114800850189107244),(1459,435607956350775419586056586976927666085908),(1460,96718788372538105765691417),(1462,316951037510550708063547351065),(1463,1328598175166021636),(1464,59485062437010571816014483202435497988),(1465,38387195238940657437827097),(1467,122106193731489567728967709),(1469,7121258445356623757366),(1470,869295345343234198),(1472,869282695724056628),(1473,140204511649982),(1474,1148544911861424294),(1475,972865490711117847),(1476,1148557006153883817),(1477,1144014922813980820),(1478,9408979010356273127603),(1479,5172640916716943117333512808726664),(1480,110512261349521),(1481,5608458752490387791896),(1484,5608377720134768689176),(1486,17114833069),(1488,6678405983748827086872),(1489,1071980419862626473),(1491,1148557008704037033),(1493,1040432131384615062),(1495,626455393059973521956687487112),(1498,4686035992508765560857),(1499,1139538264577245367),(1500,9408979024649789571174),(1501,1044931332159897735),(1503,815247201072816281),(1505,227061969379350),(1507,846776247426293908),(1508,4685909891719199383577),(1510,140204713132254),(1511,9408956494009484279928),(1512,4685864843626015825940),(1513,1116958684795887703),(1515,139101174464672),(1517,140204712779966),(1518,1139547607807819828),(1522,8560158547195238596744),(1523,140204712976577),(1524,1116958684124225559),(1525,869295345343234214),(1526,9335092938926110187689),(1528,1148557009107099831),(1529,8264843959344669401113),(1530,139104060399804),(1531,314467903397401870129397424169),(1532,9335183032362355581100),(1533,2576128490155799620174094575067180),(1534,10330568516987066195975),(1537,154485075001366),(1538,16979968157),(1539,1044948926493753519),(1541,10330469431197724491796),(1542,1013431975841890449),(1545,38690312124049053907869718),(1546,76473118204133745485840520),(1547,1139510223205376148),(1548,92367097765961),(1549,1144040757646008425),(1550,126455917781097),(1551,76473081391710391359447188),(1552,126457259958377),(1554,16643981365),(1555,16644472952),(1556,871548476862227110464139296777),(1557,15033172021),(1558,118760410488965),(1559,12885426229),(1560,12214255669),(1561,136901278040116),(1562,2416911),(1563,1044962121103048879),(1565,1892532),(1566,103367843486942514710650889),(1568,105015844151468),(1571,7748506941215153872772401411399711),(1572,1860056470931103766),(1573,11438098284384046555191),(1574,9335183018066892619924),(1575,316949223900460345140441481241),(1576,1022608294668076361593505194071),(1577,188022797295683),(1578,139103321989277),(1579,99135754496000829826842632),(1581,16644472884),(1583,122106193731489567728869417),(1584,115462479880340),(1585,123160269340877),(1587,905329639316308121),(1589,140204712648887),(1590,140204712665262),(1592,28412966733120985584869401),(1593,255044061059611529606949142536),(1594,1144050657679908961),(1595,12214804534),(1596,140204712665209),(1597,15436030054),(1598,991262),(1599,12885893184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733475,get4 s2733475 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733475 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162434d83d90e41 0x13c2be87c71832 0x1e1c1b9876e8a1b 0x15fc23f850d0afa) (w 0x143632a801688ff 0x1b9a00dc5310035 0x188a2a9c70702fa 0x29c45168b31045a)) (q (w 0xefc1fa84830caa 0x17e60c084c7098a 0xfdc353c4870991 0x20a612783308e5b) (w 0x17c0fd42fd85fa 0x2c9439041fb8352 0x13c2c4869b1046 0x295c372482d9832))) (q (q (w 0x2dec57f81670172 0x167c41687871702 0x20b63b78757009e 0x8b441dc6230d39) (w 0xfd432a83e7002e 0x299c1df84c70bee 0x1a6c35088490cf2 0x20b43cd81810b12)) (q (w 0x306445584970e0a 0x1f1c3ab876f0fee 0x15f43f187ef0f62 0x5e027847f0afe) (w 0x10ac096842114d5 0x11fe0798436825b 0x4b2416c86318fd 0x2d62096c465169a)))) (q (q (q (w 0x31e43fb4855969a 0x3d442548a78f36 0x24c6390884b861e 0x1b9249cc497009e) (w 0x2bfc05c8721168a 0x167c49c878716f6 0x24e40b38a109273 0x1e6c453857f0ede)) (q (w 0x1aa453c37d0afa 0x198c3b0406b88ca 0x1eae0bb87aa8cc7 0x138411a83d706d1) (w 0x3dc2db829f11fa 0x3de24b8b1f0602 0xff444a82c70b25 0x5dc390436994da))) (q (q (w 0x13861ec8ac887af 0x152c58887870e42 0x13c42f83e7057e 0x16de382859390de) (w 0x15fc3b789399156 0x3da4a0c8a70afa 0x3de41588231092 0x1a6c2c481f10c59)) (q (w 0x125c180886d01ee 0xefc2fb836881ef 0x1a8431f867910d6 0x125c4248a670d46) (w 0x1b94386872083e3 0xf5c07b878710aa 0x1dbc02783870eae 0x15f44a087f70afe))))) (q (q (q (q (w 0x2d4200bc8a7002e 0xc1441440f786b2 0x5e00b837c86d3 0x85a1ebc9c907cd) (w 0x22f45ed482984c2 0x1bde4ee86f690ab 0x2da2315c62b0b4d 0x229e0c0869d16ee)) (q (w 0x1ce61e8a1d00e5 0x169652185a502bd 0x4b2245c6530915 0x15c50e412d8d52) (w 0x1aa64248a6c8ca7 0x250635086790d36 0x19924c3ca65100d 0x125c4358a6d079e))) (q (q (w 0x208c42485b08ccb 0x16c624b86650cea 0x199616382510665 0x10ea096c0d10259) (w 0x120c58c486b94aa 0x12fc00b498f891e 0x15a42a3883c9343 0x2b7a4dcc4c707e6)) (q (w 0x4a450449dd98f2 0x1fb24f6c9a1097e 0x31fa4f7c78718a2 0x132c39449f187b2) (w 0x2d7c2bf89f10e2a 0x16244f6869b070e 0x2eec39e44cb809e 0x119403e851b169a)))) (q (q (q (w 0x281e388871b07ce 0x2684265857f13e2 0x13c2c489ed0d36 0x60445586f08997) (w 0x284638a89f18e22 0x27b402788810e29 0x1624425869b1092 0x31fa265c4cb009e)) (q (w 0xa14394488193da 0x287640887fe850b 0xa14378831d1809 0x20443c442858e26) (w 0x271c19682f5034a 0x2e742d38663057e 0x204602784330b2a 0x1de435d8bab1439))) (q (q (w 0x204625f88110f22 0x208c4084a1d82ee 0x22042bf8a1d1422 0x208c351863f1342) (w 0x27b402785890d36 0x15f44f748118996 0x20442c4869b16be 0x2046265804f1342)) (q (w 0x15fc42a886f0ec5 0x1dec4ec8525145e 0x14964d087a710ea 0x198a142c2850e51) (w 0x1e02331c779173a 0x152c4d585690a36 0x119457a485584b6 0x1e443e882790d76)))))) (q (q (q (q (q (w 0x198c06b8c1710aa 0x13c21984c707e6 0x198e3508679097e 0x6044448b1d0e35) (w 0x15fc331816702ee 0x13c2c489a10a4a 0x149640884cb13da 0x146c331c0d71829)) (q (w 0x1e543bd876300fa 0x286411886708d77 0x2994185830711d6 0x1dc41ae886a8617) (w 0x1f428d84f1074e 0x7b43b4885d0ec2 0x20ea278c8bf1046 0x35c60b822d0ce2))) (q (q (w 0x195c32a861109e2 0x299408886db0bee 0x131c1f983bf1282 0x1aec53386a10cf2) (w 0x27b426588110afe 0x162434d88491342 0x22ea278c525009e 0x10dc17a86f901c6)) (q (w 0x1c4450c88ab182e 0xc2c27888890916 0x13141df857f0d76 0x26842cf8941098e) (w 0x1a8c31f81110db6 0x27b435086791046 0x149453288110996 0x13c2c4869b1092)))) (q (q (q (w 0x4cc06a865c8617 0x1dec03e8b1d1546 0x1bc2099c79510ea 0x5dc0c0871b025a) (w 0x204418581670266 0x1a6c41189a10996 0x4b64f6804f0b12 0x1e6a099c1290e21)) (q (w 0x4a43ca430b8252 0x278c3fc44cb8ed2 0x35c60b44f18a46 0xbd42e0854b0e22) (w 0x13c42f82bf065a 0x188411a89de8a4b 0x13c627889e3109e 0x94c39780770d95))) (q (q (w 0xcb44f188190ffe 0x1a34311852f0d3a 0x8b439686210caa 0x1fdc4558c170e16) (w 0x149440387791126 0x123408886db1342 0x12642478495092e 0x22fc351863f025a)) (q (w 0x162435086790d36 0x14962bf804f1102 0xa14391872d09e1 0x12fc02784330e42) (w 0x22fc33c8595136e 0xa1c59f869b0d42 0x125c24681110db6 0x4b424c848f092a))))) (q (q (q (q (w 0xa1629288810652 0xa143898a7b0e21 0x4b424684990a4a 0xa16096849715be) (w 0x59c4f882630e29 0xa144d0812d0932 0x60438542638afe 0x4cc3bc87a71156)) (q (w 0x268425f82630afe 0xa140968499092e 0x15fc099871484c7 0x4b424c89a1097e) (w 0x146c06b8b8e8267 0xca438d871100fa 0x4b424c848d1342 0x4ce2bf813304c6))) (q (q (w 0x98e3b488ab0dfd 0x4b421981331651 0x5f454586f0825b 0x2d6a099c6cf0e2a) (w 0xe2421d428586c2 0x22a43b94525898e 0x2d2c29246118f3e 0x120c50545258e5a)) (q (w 0x13141df843b079e 0xfe435343cf898e 0x149403183cf1696 0x2ec2ec85d70bde) (w 0x1bdc42f4063802a 0x2e4151861100c6 0x13c2cf81170236 0x3cc14d834303da)))) (q (q (q (w 0xf3c0b98132879f 0x17ac30288230cf2 0x1624351869b0d42 0x13c2cf857f1732) (w 0x4ce2d6812d1342 0x162434d83d90d9d 0xf3e0968133009e 0x167c031857d0fdd)) (q (w 0x1a6c41189a103da 0x181408d86a10cf2 0x18e02785890d46 0xfe638888b50de1) (w 0xa8c1ec834300c6 0x2a8408d869b0bd6 0x3cc2c486a30c0a 0x4cc14d857f079e))) (q (q (w 0x22d43664063809e 0x18c0c381810daa 0x18e09681330afe 0x125c027884b0d9d) (w 0x4ce09680630dde 0x1a6c4118b29086d 0x10cc09980f30b12 0x24aa031c063009e)) (q (w 0x283c47a4133825a 0x21da151c27905d6 0x126436743cf890e 0x25600480948a4b) (w 0x7c432a8231114d 0x2124351863f131e 0xefc34d882318a6 0x16c42c486a10cf2))))))) (q (q (q (q (q (q (w 0x8c65c4877a83e3 0x165411882a30b4d 0xfe42be85928463 0x18c5048231050e) (w 0x10dc09980ed1342 0x13c2c4869b1046 0x19ec5c8809a87f3 0x165c2ed82470a62)) (q (w 0x228441e8a710b56 0xfcc170889d04e2 0x12dc4a2819f0dba 0x1dec170888f1156) (w 0x268425f84330f22 0x28240998063025a 0xb843a7889c8137 0x1624330869a825b))) (q (q (w 0x28240968c7e886f 0x26e26f809b1342 0x26a25bc12d1309 0x18c63b409b87f2) (w 0xbd445d88f487f3 0x169a2c9c2bf189e 0x164c48f81b71396 0x26c21b80e307f2)) (q (w 0x282409989a1009e 0x18c24c87128137 0x246c2a045938136 0x197c48f80b9036e) (w 0x164c2ebc2790546 0x28242c486a30c0a 0x2ca402781331342 0x7c204dc4330136)))) (q (q (q (w 0x18142d8898f00e6 0x131c34d88230d46 0x16243508679077e 0x7c6096879c80e7) (w 0x2fb415489970f4d 0x8c425b81f103b6 0x26c0998063009e 0x18e50482791342)) (q (w 0x1ffa0f8c2a310bd 0x38c5d5870700e6 0x21240f88987086e 0x1ce02785890d36) (w 0x162435186050bad 0x4cc03980628463 0x28241fc88ab0136 0x8c459440639342))) (q (q (w 0x13c21983f900c6 0x18e50481331342 0x16245d589570d35 0x18c1a283430f6a) (w 0x26840278a090136 0x1c540b3896e80c7 0x4cc0318173030e 0x30ec60e406387f2)) (q (w 0xc2c372407380c6 0x18c27c85b70137 0x4ce45584bf1342 0x8c63fb84971261) (w 0x13e402787870266 0x13c118413380c6 0x137c4168ae30463 0x24e2151c06309f2))))) (q (q (q (q (w 0xc2e151806309f2 0x3cc27c8af70fed 0xc2c09982a300c6 0x18c26f8ae300e6) (w 0x1b9c094879c8267 0xc2e26586de8253 0x1b5a1a2c0d7183d 0x26e433a8823164a)) (q (w 0x2e6413884970d9e 0x4a418583450db2 0x13c2cf809b0a0a 0x18c27b89a1097e) (w 0x4a60998073050e 0x1ffc24b884b0e45 0x15f411843f9809e 0x10de4ee87a68463))) (q (q (w 0x125c4a288c91371 0x1dec3c8878904e2 0x13c41681290462 0x1cc03184f71342) (w 0x228c19641298266 0x27e2118c04f0c72 0x8c41ec86cf068a 0x165463d81a505ea)) (q (w 0x1b1225bc0631342 0x714263820b07f6 0x1f1c46a862d0cea 0x21b4126857d0dca) (w 0x13dc4fb84970602 0x132c1a2892a8997 0x31ec03189a1009e 0x4a40998073096e)))) (q (q (q (w 0x1e241a289fa896f 0x18c4d084b70dae 0x304a25bc13300e6 0x2c5411844cb892e) (w 0x8c62ca81a505ea 0x8c456f80f30995 0x12dc63b804f18f6 0x1e6a094c1330252)) (q (w 0x18a099c79d09f2 0xa8c1fc4231983a 0x18c5718231105a 0x1e6c28287948463) (w 0xd1459c86cc8547 0x26c28288ab0616 0x4a461d84bf050e 0x26e11889a100c6))) (q (q (w 0x4a404d817318f9 0xe9c02383e88137 0x119403e841712a6 0x13dc61087c10a0e) (w 0x59c03189a10866 0x4a404d8189030e 0x98c2828704808f 0x24ac14383451156)) (q (w 0x61c0c080471412 0x4a403189a10136 0x4cc0968a08808f 0x26e02380631342) (w 0xd345a082710545 0x76c27b827f01fa 0x2d3432e4129933e 0x4a41a28c6703ba)))))) (q (q (q (q (q (w 0x30da094c1db133e 0xfcc099c3e704b6 0x1e9c071817d1196 0x4b45d586fb0db2) (w 0x10cc0948c3b1156 0x2e9c03184f7009e 0x26e4d080470136 0x268403e86631411)) (q (w 0x18c610804709ee 0x7763868c7c8253 0x1f0450481f11836 0x11c03189a10252) (w 0x3f41a641298136 0x156a0f8c4f7133e 0x82c60a8baf17f2 0x12c01e897909e6))) (q (q (w 0xaa45d58ba7069a 0x12ec118c1db04f2 0x10b2131c63508e2 0x305c1cb811f072a) (w 0x8c421080cd182a 0x2eac0f882630c6a 0x161c21980730c6a 0xca403184f7097e)) (q (w 0x268402381290136 0x18e1a88c7e808f 0x3132039c0171256 0x45c2b480b90a9a) (w 0x19140b38945099e 0x26e12f872b0ade 0x196433d892f0d21 0x91c2b484030f42)))) (q (q (q (w 0x1cac04d833d05ea 0xb84450825f0b2e 0x1e7404787948137 0xf9c04d874b0ef6) (w 0x1a8c2f586051412 0x13c00b80730b12 0x59c48a40738a02 0xb3c201854d0c5e)) (q (w 0x1b92047c10b01ae 0x1b4c36b86e70da2 0xa143a8409b8dbe 0x27aa08fc7590e92) (w 0x2d84180870702f6 0x178408f8c770b12 0x23c50a809b057e 0x1a8c34d863f117e))) (q (q (w 0x22ac023804f0b12 0xf9c5048501002e 0x12f2039c0731412 0x218c12f8597180e) (w 0x28241f38c7f1142 0x1cc219801714ee 0x26e023837c811f 0x107c03583710979)) (q (w 0x35c55587370e66 0x1ae53b841308ba 0x16841d084270af1 0x104c22e8a970ad2) (w 0x285433f828d0eca 0x1a1c45583e700d6 0xca4504809b08ba 0x136c2198073011e))))) (q (q (q (q (w 0x18e031809a80e7 0x26a453b848d08fd 0x18c4958c770b12 0x1cc28f8501009e) (w 0x14b2047c09b0b0e 0x71463b804f11b2 0x157c25e83ed0496 0x107c19082bf0ab2)) (q (w 0x2aac31788430e66 0x59c219811101ae 0x27aa08fc3e70652 0x140402788b90602) (w 0x59c50a82bf18ee 0x147c0478a090d0e 0x1ce04d858700e6 0x27ac199889118bd))) (q (q (w 0x181431f817b023a 0x31fa047c5890d46 0x282453881298dea 0x3541ad407380e6) (w 0x16ac317862b0a62 0x27a449541f1857e 0x1f1a118c0171412 0x1174577424b8afa)) (q (w 0x24ac0ee85e084c7 0x5c0398a0913d2 0x22443114017808e 0x1e1c42687f680e7) (w 0x1dbc09688630e42 0x5c027857f0afa 0x42c388427f98fe 0xca418082ff0442)))) (q (q (q (w 0xa140f8832c850b 0xb3c0b38461009e 0xd74246843c83e3 0xe1c49f8a77140e) (w 0x1a8c31f857f03e2 0x13c2c4869b1046 0x7c604d827f002e 0x24aa0dac2210369)) (q (w 0x6d450441f183e2 0x88607a8036836b 0x24fa142c0df0d31 0x1cf2146ca77064a) (w 0x35c13c86351492 0x5c2be8a090f0e 0x1ac0e142a388c2 0x24fc14688c706e2))) (q (q (w 0x1ae28d841314ee 0x7c404d82a31255 0x1ac482828c8387 0x30843e0826314ee) (w 0x5c219809b0386 0x1004205800880d7 0x26c19481b48387 0x11ca00bc01704fe)) (q (w 0x77400b41b580b2 0x2dc200bc27f00d6 0x2be2035c36112c6 0x46a0eec82301e6) (w 0x79a0f8c0ed02d2 0x134400283e5023e 0x42c2d184030fb6 0x10c44228017059e)))))))) (q (q (q (q (q (q (q (w 0x15cc2b7846101ae 0x18c04d8a091556 0xdbc39984bc80c7 0x107c031846114ee) (w 0x10cc06b8aab0ae6 0x18e04d8a09002e 0x198408d848d02f1 0x1d2c3ca86fb00c2)) (q (w 0x181434d80f30f66 0x22ac02785890d46 0x26c031892b14e2 0x4a463b410b9412) (w 0x2824538810b023f 0x4a645c809a8217 0x4a41808b151255 0x13c03185890d36))) (q (q (w 0x1782094c10b1412 0x3c408d4047808e 0x5ec15f808f811e 0x1e0437c8a1500c2) (w 0x181436b87490f16 0x3c602785890d46 0x1b3a0bcc3070d9d 0x5e44f581e782d6)) (q (w 0x234426a41798d9a 0xdfc20183e50ad2 0x1ebc15f87db000a 0x7d45db84f30b46) (w 0x151c027843317f2 0x18438d41f583c2 0xbd415880e30236 0x1a8c302816713d6)))) (q (q (q (w 0x5ec047427f8b12 0x261c3e3870500c2 0x9fc26a848d0afa 0x169c2ae82bf0e1e) (w 0x212435186050b46 0x16b402785890d36 0x1c6a047c70d03c2 0xd741a7877f124a)) (q (w 0x15b42b784f5085e 0x8c438681f5011e 0x18fc1f3854703c2 0x1624350864f0d46) (w 0x9e400b8a71009e 0x42c094804701e2 0x282404d80631156 0x15f44138756811f))) (q (q (w 0x24ac08f8047164a 0x1a6c41186a30c0a 0x29c402780630b12 0x247408c410b9412) (w 0xc044f5892b02f6 0x181450a82bf008e 0x13c03185890d46 0x2e40858a091156)) (q (w 0xafc0bc4119811e 0x14c40f186e8823f 0x169c2d58b530b2e 0x47e34c83e7023e) (w 0x2e415f8b670de1 0xd22094c1e104f2 0x165c29884f50f6e 0x4a42d385ab16a6))))) (q (q (q (q (w 0x2f441f3854703c2 0x46402380f1023e 0x2e406680df0216 0x282400b88ab011e) (w 0x162435186050c7e 0x177a023c04f00c6 0x11a031c891128e 0x117433f4047955a)) (q (w 0x3c62be865a811f 0x37c08e80510c82 0x181404780b9019a 0x59c11885890d46) (w 0x282400b804f0d0e 0x11e04d804708ba 0x4ca085c21507cd 0x2d0a08cc5150826))) (q (q (w 0x14441f381330806 0x26c00b843314e2 0x4a6023811f9412 0x4a2099c1db16b9) (w 0x5c50480470232 0x47c3b340478136 0x30ec00b411f808e 0x13cc1bb89348253)) (q (w 0x151c0478569046e 0x46427b841307ce 0x26c08f80470252 0x11e6138017802e) (w 0x23e00b8591184d 0x23e0478aa50a3d 0x309204dc5850ead 0x8043884119802e)))) (q (q (q (w 0x1b543b687690e8e 0x22fc035411f8ee2 0x8044a4406b9046 0x30ac04d851711c2) (w 0x21da04dc8cd011e 0x2f41e083ab0906 0x26c08f40bd98e6 0x25d43d1408f811e)) (q (w 0x309208fc0170137 0x4a6047801712ea 0x23c09489750ee9 0x16bc3ad408f802e) (w 0x5e60c2880a8253 0xd20c2c01710c6 0x235a01ac287002e 0x78e28e88fb05ea))) (q (q (w 0x5c3848181009e 0x9e449e82bf1156 0x125c472878d16b2 0x6143d180351016) (w 0xd843f387f30dd6 0x61600b808f0252 0x25ec054803d0101 0x272412282390342)) (q (w 0xfcc1fd83e70d6a 0x147447d8675098e 0x125c47286d704f2 0x1b9436681810c52) (w 0x2a942f987d90dc6 0x13c2198129030a 0x23c4558361002e 0xfdc05e881c8253)))))) (q (q (q (q (q (w 0x5f45e988ef07ea 0x1d6c38484fd00c2 0x1f9c3dc88010fe6 0x22ac1b08017009e) (w 0x1d7a0c2c129011e 0x3cc4c941f580a6 0x78c15f8a148463 0x125c118874904f2)) (q (w 0x1d543ab818703ea 0x78e2f98361009e 0x7d6088805306a5 0xd0c3c580bd0df1) (w 0xfdc1fa881d00f6 0xd84281849711de 0x38c1918061030e 0x7d42d68497103a))) (q (q (w 0x22ac1b0804f030e 0x1c7a05ec061011e 0xdcc3f581f588de 0x1843ec80bd0f0a) (w 0x78c1b0850300f6 0x23c0c285f30252 0x4ec57b87fe817b 0x1fec55286e701e6)) (q (w 0x38c41f4129802e 0x58a09dc0b91716 0x6b41b485f707ea 0x212430c863d0cfa) (w 0x1804301860507ee 0x4ec08e86510bf6 0x1e241b987ff092e 0x1ed402785f30252)))) (q (q (q (w 0x154c3f685090ff2 0x18445587070fca 0x5c3fd8aa50dce 0x2f605e808f0eb2) (w 0x2252029c5ad00a5 0x5f441f412985f6 0xf441b2413b892e 0x17dc26383bf07fa)) (q (w 0x38c09d805b1192 0x125c5b9878107ae 0x13c2f980530fa2 0x1f1c27e87a90f96) (w 0x22ac37f817d0ea2 0x5c3e68aa50dbe 0x2f43e4808f0f8a 0x4dc1a8811e80a7))) (q (q (w 0x5c029808f0dd6 0x1e8c2378724817b 0x1e3400986f51016 0x29c405e806104ea) (w 0x1d6c3f984fd011e 0x5c3e687fb06c2 0x5e2029c05312ea 0x6b2047c01717ce)) (q (w 0x185c47e81630712 0x18ec1fa88231092 0x17dc26383bf0c72 0xf9c1168a4f0bf2) (w 0x125c0c08509009e 0x22ac38488010f72 0x198446b40bd802e 0x1c9415f80e3060e))))) (q (q (q (q (w 0x202c06b82931716 0x3b441f411f84f2 0x47c37580610e4a 0x202c24b80bd0f1a) (w 0x23c3d180350302 0x1c243ad87f3009e 0x14c02380171156 0x5c3f380170f9a)) (q (w 0x11e311832c806b 0x23e1fd8a0d0d91 0xd405ec97700a5 0x47e1108638806b) (w 0xd443d18137184d 0x4c4054137802e 0xafc5728a8d0f1a 0x180c424863d188e))) (q (q (w 0x1c9402786b10bf6 0x30ec375875b0f46 0x5c05e8053026e 0x14c61d87d9006a) (w 0x14e18485b48027 0x16344e38bf110fd 0x102c2938564817b 0x1cea09bc211075a)) (q (w 0x1afa09dc2ff02e2 0x1e5a0bcc4d10826 0x5c435c4185802e 0x5bc35e41e38306) (w 0x2ad2110c1e30e2a 0x130410b42318b2e 0xb942ee42378622 0x112c1c082370473)))) (q (q (q (w 0x2c0598141016e 0xed40c980b78462 0x5e422a84231186 0xed405b4141894e) (w 0x5e422a88c30846 0xc4419e40b7894e 0x2adc09f826b0a66 0x50446180b705ce)) (q (w 0x50625485be816f 0x15fc118c9750fb9 0x165c05b88a10ed6 0x8de4ba8708816f) (w 0x1baa13ac9750e49 0x30cc3ba427f92ea 0x9d4252827f18e2 0x165c45084bf046e))) (q (q (w 0xa3605b819902ce 0xa34151c9751015 0x165c0a080b7002e 0x2de2cb8abb12de) (w 0x50661980170ee9 0x1fe096807f1079 0x12fc3f985850281 0xce20a0c975002e)) (q (w 0xb843a785991116 0x504074c8a101d2 0x16ac0f787da8283 0x84417281e90986) (w 0x1c0818b7d055a 0x1f52146c2810016 0xb963b582cf8b0a 0xa363ec8141051a))))))) (q (q (q (q (q (q (w 0x113455e80e10855 0x31541728309883a 0x5063ec8141051a 0x2574007407f80fe) (w 0x2cf415584ab066a 0xb5418482810206 0x1134261812d05a6 0xf6c0a080b700fe)) (q (w 0x2de1a384c280ff 0x168a096c4a702f1 0x171c40441419436 0x18414e428d809e) (w 0xb4e2208382853b 0xb560828103068d 0x5608d8015022d 0xb960e783670bcd))) (q (q (w 0x94416485d30fe1 0x2b344b34309830e 0xbe01780310e72 0x4d438d80790d71) (w 0xc2e28889208063 0xa7a190c0dd1525 0xd2c221422f845e 0x49c5c5429f8692)) (q (w 0xadc27441278246 0xcec10f82171226 0xade18b8741067e 0x12642e984891215) (w 0xfec477432382d6 0xcb60588108864b 0x2f1a19ec18312b1 0x43a94345924e)))) (q (q (q (w 0xd3625689548693 0x1d121a7c4a709a5 0x114421641838306 0xcec457834086a7) (w 0xd96230843086b7 0x2b3a1b3c4ab159d 0x7641024373894e 0x5c2bd86ec86ef)) (q (w 0xe0e06a842c8703 0x9e44eb80491359 0xe5607e88988713 0x20321cbc4fd07a9) (w 0x7743f043a18b02 0x714594887283bb 0x1b2c13785190416 0x4543d3805100ba))) (q (q (w 0x1fdc0ee85fb1542 0x1f8407984630fa2 0x117c3f5817d08a2 0x14e45948a9083bb) (w 0x7760ee86ee84df 0x77438588ab0741 0x15a20eec7f70ef2 0xd841f9851904de)) (q (w 0x14645f2426f8fc2 0x13ec02885e7038a 0x11443f083610fee 0xd1410a84630fa2) (w 0x20941c642158172 0xd1412c826f042a 0x117c3f587790f4e 0x1f441b087f709f6))))) (q (q (q (q (w 0x11443f080f308c6 0x22fc27842158172 0xfd41fb85fb091e 0x137c09e811b103a) (w 0x2b0a09ec36109f6 0x14402e86cb0a32 0x61c2f381c5027a 0x1efc07981dd042a)) (q (w 0x13ec22f87eb0dde 0x11443f083610fee 0x1aa09ec4630fa2 0x242035c05900aa) (w 0x15402e81d1186a 0x7440568b6e80bb 0x19340198115036a 0x5941ee805d0c0a))) (q (q (w 0x199c17a82350c16 0x14744398a910cd6 0x2ca40b980ed1042 0x4f43c882790e52) (w 0x1bbc3df84fb06c2 0x1f443fb877903da 0x1f8422f87eb08c6 0x144c405403388a2)) (q (w 0x2a9457980330ffe 0x25dc40540339016 0x2e2c4bd89da80bb 0x140c1b0807b0f22) (w 0x163c3f084630fa2 0xa2c02e87ff115a 0x1d7c377880b051e 0x2d7c2fd811480bb)))) (q (q (q (w 0x1f843948b2901da 0x2e406e870b02fa 0x1ec3c882790526 0x117c3f5850306c2) (w 0x1f4403084510fc2 0x1bbc0a4875f08c6 0x12541af881c80f7 0xfdc24284c88123)) (q (w 0x4f623d87d0815b 0xcc02e807b0b1d 0xce4058779154a 0x17614380270381) (w 0x174218802b0381 0x52622f807b850e 0x5120b2c02b1859 0xac217815d083e))) (q (q (w 0x7041098223000e 0x1ca20a2c9c1037a 0xb34406804f03ee 0x1814458867d0512) (w 0x2fc0be811d0bfa 0x57624486ef00c2 0x20340ae81450e15 0x1fac3af82870352)) (q (w 0x1f8423187d10292 0x1f8401a805d08a2 0x52403d846308a2 0x174c40640359016) (w 0x119c03d405d809e 0x202a01ac80b006a 0xfd44a6407b954a 0x117c5794145892a)))))) (q (q (q (q (q (w 0xac01383528293 0x185401a4027883a 0xce56f880b0066 0xd5201ac421126d) (w 0x129c519415d877a 0x6f61ac83828353 0x28120e0c0d106c9 0x29cc09a842b0042)) (q (w 0x2b1a010c18f0382 0xdb400441d182ea 0xa7426341dd8cee 0x2261d88088842b) (w 0x1dba04cc2490131 0x19d40fb42238b02 0x77422341f7962a 0xe1c30a801284b3))) (q (q (w 0x382137c7770a8a 0x11443b540e1800a 0x16d2137c58f04de 0x11e42bc42898f7a) (w 0x2661f780988517 0x16602c80550bb1 0xa3e2a484b311e1 0x9be2cf826f18b5)) (q (w 0xa7614081030559 0x88e13782230eed 0x225206ac0d513c9 0x2c070426f8926) (w 0xccc1818b6281c3 0x174c0c382f916d2 0xc0e2ca8bcc859b 0x2b2a199c3f50939)))) (q (q (q (w 0xb540f743538602 0x87c62041ef86b2 0xad6102821f856a 0x1c021aac50b0b11) (w 0x13c21b2c6e1017e 0x64447b436d89be 0xe0e21189088323 0x26fa1d0c1710de1)) (q (w 0x15044ea43ad81fa 0x1c7a1d8c2791252 0x2ae21dac6c302ea 0xa120f2c1e506f2) (w 0x2ff42ec4285819a 0x216401843798ca6 0xef62568aae8063 0x1314263848114bd))) (q (q (w 0x12c16943d7877e 0x1762e7805c85a7 0xa120bcc4a902f1 0x117443e428581ae) (w 0xdce211837287b7 0x2221eec5cf16d9 0x148c52e4007800e 0xf9642d84088113)) (q (w 0x8ba0a2c35f0289 0xb2c191422f861a 0xc60888030861b 0x1aa191c0dd0b49) (w 0x104c52c406b80c2 0xfb62cd866887d3 0x270a1f7ca4514b1 0x1aac54643f98422))))) (q (q (q (q (w 0x204a200c5c90776 0x12ac50044098832 0xe340ae838a8817 0xae617f82b882bb) (w 0xadc4d181e91359 0xb5c0af42b781fa 0x181433e86a88717 0x48c15b44238bf6)) (q (w 0x16342c7827913ae 0x21401f80a0856f 0x2c8a213c04504da 0x15dc4ca442d954a) (w 0x107c55540d581aa 0xe8e0e183a2887b 0x1f72220cb290989 0x315c1c644438afa))) (q (q (w 0x1a34347862100b2 0xd7c53740598a5e 0x118e24b88e6888f 0x20a2239c2c31589) (w 0x18fc1a9426d84da 0x19e435443538d66 0xc2223cc6390c7a 0xd4c56d41ab8356)) (q (w 0x21943d543098ba6 0xc043be43538932 0xfd41af88ee88ff 0x124e247887686bf) (w 0x178a24ec68506d9 0x131a253c2171226 0x21c05344b787ea 0x8ae11583ca897b)))) (q (q (q (w 0xb641e5c57b0859 0x132430a87dc8993 0x132e25786968993 0xcdc1e281790b65) (w 0xf16423845d09b2 0x88a0d3c1a70445 0x143c1f744cf924e 0xb8411143ef8826)) (q (w 0x13c600b89fe89d3 0xd9e1b983670019 0x8521a7c44d069d 0x2f5a10ac1730932) (w 0x160c3fa42e185c2 0x173c0c38ac486e7 0x141e20c80a88a03 0xdea259c4b31451))) (q (q (w 0xbcc111437b81fe 0x49409080d485e7 0x48613c8afc81ab 0x18544cc82b7024d) (w 0x44e0b78112824b 0x7ca093c4971495 0x181c30a87c70026 0x181c45687c282df)) (q (w 0x64c269416f82de 0x11ac06b888c83e7 0xc3c24f8288856f 0x2664111446b81d6) (w 0x144e03f81308a17 0x40c4be81a903b9 0x1174446451588aa 0xdae1b582228a2f))))))))) (q (q (q (q (q (q (q (q (w 0x88a28fc57b0f9d 0x10b4376447588ea 0x122e1df848a8a5b 0x1f52297c0170fa5) (w 0x25d43f44541802e 0xde22a6c5830a8b 0xb24312455394f2 0x156618e89a68593)) (q (w 0x852000c0010445 0x16043c3421581da 0x15762c0879a8ab7 0x11ca2afc0f31815) (w 0x153c55842f785ee 0xc3c0b6801888e7 0x3cc0d9454f893e 0x37c0b289068367))) (q (q (w 0xd243e945659472 0x3cc0c381268693 0x164607588028af3 0x123e24784831495) (w 0x18a2c9c14d022d 0x1312077c62301de 0x22b43a940e581ca 0xb7e16f82228b43)) (q (w 0x16822d2c5810ead 0x5bc3ae83870026 0xe145a745a18b4a 0x16be43182228b4b) (w 0x11c22d8c93d0445 0x1d6a2d9c42b18c2 0xfa22d0c5a10efe 0xc8411143e98a1e)))) (q (q (q (w 0x16de06e82228643 0x12da2dfc4810925 0x33c11145d7892a 0x176e40a8222819f) (w 0xe2a13ec27d0445 0xba411140dd81ba 0x6de0db822285d3 0x88a148c2910445)) (q (w 0x6ec1114295852a 0xa4e14982228377 0x88a168c2d10445 0x35c11142dd85ba) (w 0xa5e14b822281af 0x88a14cc2990445 0x364111438b902e 0x326064822281b3))) (q (q (w 0x88a062c0c50445 0x34c11140cd819a 0x37e06f822281a7 0x88a0dcc1b90445) (w 0x9ec111427984f2 0x1776429822284f7 0x88a176c2ed0445 0x218411142eb85d6)) (q (w 0x178648f82228bbf 0x88a16bc2d70445 0x275c11145e791f2 0x17ce4d882228bdf) (w 0x88a2fcc9690445 0x256c11145fd9252 0x185e47a82228c23 0x88a310c9d50445))))) (q (q (q (q (w 0x27341114625938e 0x18b64e482228c53 0x88a317ca370445 0x26bc111465193ea) (w 0x197643782228cb3 0x88a331ca430445 0x12ec111465f8cbe 0x19a64dd82228977)) (q (w 0x88a086c10d0445 0x18cc11146718d16 0x19de45082228c67 0x88a33dcaab0445) (w 0x1bcc111467f9222 0x1a2e57e82228d0f 0x88a31bc6370445 0x29c4111468d961a))) (q (q (w 0x1a4652682228d1f 0x88a34bc8ab0445 0xa1c5a446358c6a 0x191e32382228d3b) (w 0x88a353cb030445 0x2e3411146a99716 0x1aee5d082228d57 0x88a35ecbab0445)) (q (w 0x227c11146c595ce 0x1b4e4d282228d97 0x88a36acbbf0445 0x4cc11146db8e86) (w 0xc8e19182228267 0x88a085c10b0445 0x2f411143e787ce 0xd161a28222817b)))) (q (q (q (w 0x88a12ec28704b9 0xd41114395872a 0x1b7644d8222806b 0x88a1c4c3890445) (w 0xa1411143b18762 0x38614380e0850b 0x88a143c43d0445 0xb8411141218242)) (q (w 0xb6616c822285c3 0x88a21ec4c90445 0x35411140f781ee 0x3a6074822281ab) (w 0x88a15bc2b70445 0x15941114125824a 0xd261a482228993 0x295a06ec0dd0445))) (q (q (w 0x90c1a2416982d2 0x14405c8ba3119e 0x46c08b8a9f0f86 0x1f7a028c2711232) (w 0x15fc2bd889d09d2 0x6cc028882f05ea 0x64c36087010e3a 0x144c3c181670336)) (q (w 0xd045ab813080a3 0x10f2028c27100a2 0x14437042238afe 0x4ca028c7530446) (w 0x118401041338d96 0x88e4af87248043 0x10ac0588acf053d 0xd34256841d157a)))))) (q (q (q (q (q (w 0xb221a2c44d053f 0x72c4e842c38586 0x11a42118bfa8593 0x5ec163814f0306) (w 0x154a0c1c4870906 0x18e431d88230bfe 0x1df433288da869b 0x60432a8657069a)) (q (w 0x121c24184970b9e 0x176444880e6887b 0xbec46d861f17fa 0x1df433283690ca6) (w 0x60421e84790846 0x58a21ec4970b9e 0x212433e85f7077e 0x19942fd86050846))) (q (q (w 0x39a0b1c5cf06d2 0xe5c5dc40bb8176 0xcf43be83fd05ea 0x1fcc00982bf070e) (w 0x7b43dc880110be 0x131c1df8483009e 0x1874404804f098a 0x58c45f867d1016)) (q (w 0xd341bc85fb0c0a 0x39e05d87b91002 0xf6a0b1c8490445 0xcf628a8223883a) (w 0x2dc20e84550051 0xcf422a841d14ea 0x41c0d482588053 0x3205bc45506ce)))) (q (q (q (w 0xdd422a8557137a 0xa420e80b6820f 0x6a400740298446 0x88c22a80b10aae) (w 0x3fc08340298052 0x2d340638429068e 0xa4111841d08aa 0xa620e84550856)) (q (w 0x16ea05bc195034d 0x21ca07fc59b0962 0x130a083c0f50932 0xa42d58abd15ae) (w 0x4c616c8130832b 0x163a0d3caa50fb9 0x19940944125824a 0x6042e7877d06d2))) (q (q (w 0x69c2bf81308253 0x4c40d341a98f2e 0x25d416783488263 0x1b844c487dd0c2a) (w 0x25d41a441a98352 0x9664c487dc8447 0x17b2111c2cf0446 0x17143f542d981ea)) (q (w 0x1744406433d8fd2 0x243a19ec33d0b96 0x6cc3c143498b8e 0x107c04a434d928a) (w 0x14bc59943678842 0xe5e2bd872686eb 0x10f20d9c1b311e5 0x22f42de41838306))))) (q (q (q (q (w 0xeec1838a7c87fb 0x108e30380128777 0x11a604180d902bd 0x5c22e858f1015) (w 0xd2a289c0290fc2 0xf6c07084210b4a 0x80c3c98af10a2e 0x16bc5f389e102f2)) (q (w 0x165442f845d1516 0x6a20bcc1110c0e 0x144c0bc80170652 0x220c1e241798052) (w 0xca425f80170dc2 0x12b420984d0878b 0x264437543db88aa 0x26441f24455878a))) (q (q (w 0xf6c1e284550332 0x1bba1e2c387097e 0x5e60bc83c506a2 0x1b8400b816f0dd5) (w 0xf16014838706a2 0x1b24359805b05c5 0x1294187819b0b6a 0x105402780f3066e)) (q (w 0x12fc3ee87930e4a 0x165c01483c502f2 0x163c274862b06ae 0x19dc2b7842b0172) (w 0x26220bcc5a108ba 0xa40bc82e3802e 0x2e8c1f5800c82f3 0x5e4138834714ee)))) (q (q (q (w 0x18ac2cb85dd06ae 0x117427484bb0cee 0x5bc08c82ce82f3 0x4660bc8029070e) (w 0x25d42bf89830fb9 0x12ac14d834d02ce 0x11220bcc337091a 0x5e450043c584ba)) (q (w 0x21ec38441798172 0xf6e2bf880b0fba 0x2fc1b280170e11 0x2f6c4ba83db06cb) (w 0x15bc20e85a7066a 0xcdc0c981790856 0x80c63641798286 0x15fc392830f1016))) (q (q (w 0x64c1a683651062 0xa6c22f814302ce 0x1352101c179089a 0x202c17a84af07c6) (w 0x1c24392831f1626 0x5e422f844d0fba 0x1c92101c57f0406 0x202c027830f909a)) (q (w 0x80c545857f0fba 0x5e60bc845f089a 0x80e3e68a870fb9 0x134421583df0789) (w 0x2af420e844d03e6 0x1bac00b86e10956 0x50e0a1817912ea 0x69c0bcc2230dc1))))))) (q (q (q (q (q (q (w 0x30920f9c1190026 0x5020f9c1f30c2a 0x14c4395856709ce 0x1e4c070825d15e2) (w 0x4b421582e704be 0x10742268195107a 0xd440a18119157a 0x15fc0f9845703e6)) (q (w 0x66406b865881c3 0x4c0bc414181c2 0x14602887dc8287 0x1f3426e896d0ff5) (w 0x5c0d986eb0e4a 0xa4405c803300a2 0xc2c0b3819b0da6 0x117c0a181ed0d8a))) (q (q (w 0x65411c85310c8a 0x217c2d581410232 0x19dc2b8856f09d2 0x5c375405181c2) (w 0x169c2b7867b0dc2 0x15403940e18c2a 0x46c57088ff148e 0x180c31c86b30abe)) (q (w 0xd0c318882b0bd6 0x5ec18080f30536 0x202c38483010542 0x5c07988010f46) (w 0x217c12c8697009e 0x1ce070861500a2 0x312a070cae504e9 0x38431c89751056)))) (q (q (q (w 0x5c13f804f057e 0x14400b809b00e6 0x1f544ba844281c3 0x15f40d340e181c2) (w 0x9d2070c0e10faa 0x13c03982bf09c2 0x8da08cc2e301c2 0x61404d4141802e)) (q (w 0xbb407081410232 0x1e8a039c05100e6 0x280c3c9409b8292 0xc3c40540e193b2) (w 0xe1c35f80e10233 0x221439240e1809e 0x464027885f057e 0x52407084610dd6))) (q (q (w 0x5243ee40e1809e 0x15fc028809b01c2 0x4c118407380e6 0x1ce1718073070e) (w 0x59421887ad0761 0x124a04dc12101ae 0x1e400940e18906 0x1b2c154407980ee)) (q (w 0xad4154411984f2 0x50e18a883c8283 0x50e0a188d30dd9 0x5261eb833304dd) (w 0x59622c89d30fb9 0x15e060805707c1 0x69c37082cf0001 0x25d43e980c18b0e))))) (q (q (q (q (w 0x6ce30a85a082f3 0x173c23f417982f2 0x4c633f813083e7 0x1682020c0411505) (w 0x13a41e5420d841a 0x8c613885a08447 0x8de062827d0529 0xd0419d827b115d)) (q (w 0x976080862c8473 0xa4a12fc27b0579 0x2944216426f8ae2 0x9d655285af04e3) (w 0x9d613a85af0795 0x9f636d85771581 0x1c7c3c288370fcd 0xa6411c86da856b))) (q (q (w 0x1c24244854e8473 0xaf62e3878d0e4a 0x63401982b50af6 0x9e409882750472) (w 0x169c216418d8532 0x636149826f031a 0x8e63f382bd1015 0x63213ac1cb020d)) (q (w 0x9ec149418d84fa 0xa640c6819906b6 0x43c05a842a831b 0x4bc53981310866) (w 0x245a087c4610332 0x13a416e84cf0a96 0x634168826b031a 0x11dc1cf85de8333)))) (q (q (q (w 0x318c1f184b50836 0x9f429b856684fb 0x2dc2a58aa918c6 0x4c421984cf0626) (w 0x43c0c684e905ba 0x634168826b0332 0x4c6111818c816f 0x13a421682df0472)) (q (w 0x2a9405b810f031a 0x13a413840b7824a 0x35c098818d016e 0x1a603485a0816f) (w 0x82087c5190b41 0x8242d0402181a2 0x1f9c5f38b3281a3 0x14143ea412592ee))) (q (q (w 0x6364bb87d68263 0x7430b81d30281 0x6e413c86510b62 0xaa40e982d6803b) (w 0x1bc050414184f2 0x3ec12087190106 0x5044a882a901fa 0xba416b88bd0c52)) (q (w 0x1ae413c829304f2 0x62447186f1019e 0x2860b3818102ee 0x12f20ccc45d01b5) (w 0x12bc3748209881e 0x90c12085c10952 0x9e41588a9503d2 0xc740f482ac8447)))))) (q (q (q (q (q (w 0x88e36682790446 0x2142f0821d04d1 0x87613c88bd05d2 0x2acc20c89010019) (w 0x244c10b825f027e 0x1140ef82d7084e 0x11610e82b1007e 0x4fe36682790446)) (q (w 0x84411e847d0b85 0x3740ab8839120a 0x16dc005809f081e 0x21c4828aae813f) (w 0xf4283809f0146 0x4fc366809f8086 0x1b3c0b581750d6a 0x55e0b380a10dc6))) (q (q (w 0x77e174808502bd 0xfc2051c4190145 0xb4c20284af0aaa 0x2bac22e82d70dd2) (w 0x2cc05a8ae902b2 0x28c04380830d32 0x20422e8ae8810f 0xb5a040c6e30d32)) (q (w 0x20c00f82970812 0x1b8c13c80870102 0x244c04b86e88103 0x12b42e180878b36) (w 0x170a003c97b000e 0x2cc39a8087166e 0x20404c80070d32 0x4fc0ab86bb03be)))) (q (q (q (w 0x1b3405086e302ce 0x1b3c0ba86b502d6 0x1a64059825e800f 0x77c1c5826f042e) (w 0x4642ed814103a6 0x20636686bb0d96 0x22f413281b706ed 0x2040ec80650552)) (q (w 0x5ac0ba86b5000e 0x1e0b382790d9e 0x20613c81b70d15 0xecc13989650e61) (w 0x3ec31a80770d4a 0x20445e86290552 0x1c1ca80a104f2 0x1ab40ba871880ef))) (q (q (w 0x3ec06283b08103 0xe5419486350102 0x14aa03bc00700ee 0x18b435381e908c2) (w 0x21e23086908103 0x20407e80fb0e32 0x5fc0b5871f0d72 0x1dc00380a102ce)) (q (w 0x14b42c087208103 0x70204bc6f10c8e 0x3ec07e80110f5a 0x222409a809981aa) (w 0x59c04080a388c2 0x1a7c5444119800e 0x1bc45e89510552 0x1a94067808303be))))) (q (q (q (q (w 0x3ec08c87030d86 0x25c0ba827901fa 0x28400380770102 0x35c095408182ce) (w 0x18b435381e9007e 0x59c00380770102 0x1c0bd83a0800f 0x12bc10487a0807f)) (q (w 0x90412185c10952 0x1de0f48a95063a 0x21418e816701b9 0xac4040c1e3117a) (w 0xfc0f1816700ee 0x114003817104f2 0x1c0b3827903c6 0x32438c4045807e))) (q (q (w 0x18a436581d90376 0xfc02285db055a 0x1c7c003817104f2 0xfe0038171030e) (w 0x3032022c48d0a39 0x1cd457587a1095e 0x1c6419680b3016a 0x78c1de809f12f6)) (q (w 0x61c0b8803f0e3e 0x1bc40b380070222 0x1e003817102f6 0x9bc50b821307f9) (w 0x1b5416b89c102aa 0xfe13c80cf0ab2 0xba450b808b1209 0x15b445e831b0b76)))) (q (q (q (w 0x12402584f51366 0x150c1f6803f0212 0x194201fc00702ce 0x2e1428883ff0d0e) (w 0x1c01f81db04f2 0xb5c40d8298807f 0x1b3a024c31d117a 0x3c39a82211726)) (q (w 0x15442e084a9095e 0x4cc024867105ae 0xfc05880fb0166 0x1c0b3832904f2) (w 0x1260bd81e6807f 0x12e02483a10d99 0x12c0b3816b0145 0x21c35c4077807e))) (q (q (w 0x59c378871902fe 0xeb407d80770096 0x1c13c803f0096 0xb5c2a885c0807f) (w 0x15ec29f407788d2 0x16b40b880838dd6 0x404024800712ee 0x22f403b4049807e)) (q (w 0x1c640f180d903be 0x41402580490d9e 0xfc08084ad0206 0x1b8a01fc00702ce) (w 0x126471871f02e2 0x19a203bc92b0dd5 0x21600382790ab2 0x21e0c081770de1)))))))) (q (q (q (q (q (q (q (w 0x21c38f816b0e05 0x1b8a01fc085007e 0xb5a042cafb17e6 0x64419180810982) (w 0xfc35e827903c6 0x16b40418167000e 0x12c0a3800712ee 0x33c1d840818092)) (q (w 0xca401f83b08107 0x440b587188117 0x20c04580d3018a 0x1c01f8081075a) (w 0x1ae2003c32904f2 0x1bc438c817f00de 0x4403786b6807f 0x3ec01f816b02ea))) (q (q (w 0x59c0978a73026a 0xf2a008c46101ae 0x188201fc0110c8e 0x440038329019e) (w 0x1be00881470132 0xfc39281651015 0x4ac09a80e308da 0x191c067842d00de)) (q (w 0x4600381670022 0x1fac32389d30a89 0x5ac0bb87030fce 0x1c9201fc011000e) (w 0x69c071803f08ce 0x5dc38c403f8202 0x2c3c1da406f8d4a 0x5dc29783ca8103)))) (q (q (q (w 0x204348803f0202 0x4407e80fb00de 0x1a4401f8c7d02ce 0x3f407d806f0102) (w 0x1aa2008c01102ce 0x1e06b8011000e 0x1241c083210dc1 0x1c9a008c171000e)) (q (w 0x46008857b0d2e 0x1baa01fc0070091 0x25d4037c72502e2 0x460038011007e) (w 0xfe384817b0dd5 0x1e00380110095 0x1782008c57b0a59 0x22f4312887f044e))) (q (q (w 0x115c38f408191d2 0x168400980010e3a 0x2a4a009c6070c2a 0xa438d40838172) (w 0x1ca42e6808314ae 0x5c38e80070102 0x1c9c00987250b42 0x204000871e8103)) (q (w 0x1c9c0098725002e 0xa0c10b40818b42 0x185c2f081b709b6 0x40c212862d0d7a) (w 0x20430d801d0e32 0x4c39280170e3a 0x1ea2009c2790e4e 0x5c3c1401d8c1a))))) (q (q (q (q (w 0x20e2c0865a8103 0x5c3c986150845 0xecc1dc83af0cda 0x72407887ba8117) (w 0x22c33983470696 0x25e28d85a08117 0x5e204ac00f0129 0x2dc45b4099809e)) (q (w 0x2862e5828c813f 0x266a051c5cb08d5 0x11940de40b188ba 0x2d613c8bea8167) (w 0x1402062c5cf0af1 0x12541af40c98602 0x3762e483ba819f 0x139204dc0b70135))) (q (q (w 0x99c2d0411989f2 0x4be0db85a08257 0x1682099c5110b41 0x96c2d0413f84e6) (w 0x5560ff85a08283 0x168203ec07d0b41 0x1942d0407180e2 0x1b603685a080cb)) (q (w 0x16820abc1b90b41 0x7542d0415983a6 0x5d60eb85a082cb 0x16820bfc1db0b41) (w 0x7f42d0407580ea 0x6de0ec85a08323 0x16820dcc2070b41 0x82c2d041bb840a)))) (q (q (q (w 0x7060f681e8837b 0x9da0dfc1ed037d 0x61c07341c983da 0x166291805881cf) (w 0x1b6a0e9c481143d 0x89c0dc41d584f2 0x14e40e28563122e 0x20e041808a83af)) (q (w 0x22fc08c84390d29 0x22e411896306c2 0x111208cc45d12e5 0x1fe20ecc44b0722) (w 0x2afa0edc80112ee 0x2a9437341df893e 0x4ac10641e392ee 0x4ac0a0821683cf))) (q (q (w 0x1f404b83a68257 0x2ac01d80a683d3 0x29e00b86ec8077 0xab417a85750869) (w 0x5fc33080e3055e 0x1a92055c8491046 0x77201ac637006a 0x2a0c26d82810516)) (q (w 0xb540f781d90d4a 0x107453a835906ae 0x496092879883b3 0x77620e8c2b0c5d) (w 0x18441fc81c10551 0x2dc13c81d51492 0x55c09041ed81ae 0xd60ec803483df)))))) (q (q (q (q (q (w 0x34e06981570531 0x7661ff8a990105 0x9e06f80270bcd 0xd620e8a750069) (w 0x702020c03d0081 0x40c14e82ab047e 0x7ac06841fd8502 0x3ec04141eb841a)) (q (w 0x10cc1ba40fb81fa 0x2d20ffcaa50fce 0x2d616e84cf02b2 0x31fc09cc13910a1) (w 0x284c2bf8632840b 0x81400782078962 0x826147808318fe 0x12c41c1820f0d55))) (q (q (w 0x15fc32e89d90012 0x2624104828f09b6 0x82e1be85d5009e 0x150c07f82050011) (w 0x262414782090416 0x8161be85d5009e 0xa3c09c82070019 0x31fc0278989040a)) (q (w 0x4e64ff837d0baa 0x6e2102c43f0855 0x175421b41b9825e 0xdf42e58139067a) (w 0x159c3a6812a8273 0x10405242078ac2 0x19fc25d819d0106 0x149c124869d047a)))) (q (q (q (w 0x168c0a98599040e 0xf0c4ec8ad30792 0x65420586450fb6 0xa4549841d0b0e) (w 0x262422684c3157a 0x3c2103c139009e 0x113420e837b018e 0x151c2bf83e6818f)) (q (w 0x31c0ce826d0ace 0x54c3ed85a30b32 0xf0c549831909b2 0x130c55e8029040e) (w 0x4e40278989089a 0x31c5ab8194818f 0x27fc09c804f1312 0xe3446f808a818f))) (q (q (w 0x22fc035864f036a 0x13fc1b0869b0d42 0x22e11d81c880d7 0x1e3a078c46113e5) (w 0x135209cc7fd08f6 0x2404141c98952 0x100c004c00f001a 0x103429a8566801b)) (q (w 0x10a4266833e801f 0x9ac2068567078e 0x11cc2b7859d0012 0x150c1f68a691706) (w 0xd3c5698008840f 0x22104c44d133a 0x104c0e484d7095e 0x1782058c45d0162))))) (q (q (q (q (w 0x414353420b825e 0xbac1054105836e 0x83e0ff87d28417 0x1b5a108c9d90011) (w 0x79a109c187000e 0x87c0dd41e7825e 0x12c400441bb854e 0x88610786e2843b)) (q (w 0xa3c4ec80ff0011 0x88e13d829081ff 0x4cc0a081750379 0x84651e82108473) (w 0xc6c45e812b0371 0x4cc13c817f0552 0x3644e7829682ff 0x2b6056814881b3))) (q (q (w 0x5263bd80b70dad 0x6e614789d90439 0x2dc372421d9426 0xc0c4ff423b8f36) (w 0x23720dcc9ff0372 0x1c5211ec09700fa 0x5b604386fb02da 0x126c1fa853b10d1)) (q (w 0x19f434483d4847f 0xc0c4ec84b28483 0x19d442488048487 0x9261fa849b098e) (w 0x2a4c10481530329 0x25dc00581fc82a7 0x101420780088017 0x90e121880a83fb)))) (q (q (q (w 0x1f3436484dd0649 0x14403f878c84b7 0x16e02d811284bf 0x7e2089c5d31011) (w 0x30920e3c1c7148e 0xbbc42f41f9915a 0x1a141fb836c84cb 0xd842478667129a)) (q (w 0x1ee43e68203028a 0x140c47742678fba 0x17c1fd826986c2 0x44a0c4c18900bf) (w 0x122443b4113809e 0x178c10b426b8302 0xd9c2a58b9d09b6 0x16540d28bdb1286))) (q (q (w 0x20240d2cc6b13b2 0x136425481fc84df 0x5ac06e41fd89a6 0x15e0d7805681bb) (w 0x1b820b5caa50dc9 0x122c26241a7834e 0x1d40368082835f 0x12141fb88ec80eb)) (q (w 0x4f609e87fe84e3 0x30920fcc1f9059d 0x11ec38942738366 0x1f1213bc1730e46) (w 0x309213ec9750c0e 0x11ec61842818bd2 0xa0e13981f90502 0xa0c145c5850b15))))))) (q (q (q (q (w 0xcd43494283984a 0xab415785710622 0x38c39081b1038a 0xa0c4b78167103a) (w 0x9cc100836100c2 0x7e424b8c2f03f2 0x80434041b18502 0x6c40fc827306e6)) (q (w 0x1fc61541b18502 0x15340d88c2f0506 0x1c820d8cc250362 0x6c4030836108de) (w 0x16140fc82730502 0xa3620880088363 0x6c661281b102dd 0x258c0ae84390c85))) (q (q (w 0x17ec30088230c9a 0x5f42c28057023a 0xd842818061017e 0x1fdc19387f480af) (w 0x160c0d885850f36 0x25dc4ba87e4817f 0x15e162805682bb 0x2fa148c1b10fed)) (q (w 0x7e4139828100ae 0x1fd4132870480af 0xa442c180570506 0xa0410087170b0a) (w 0x1c8202bc27303f2 0x1234025881d01da 0x153408882650606 0xd841398061017e)))) (q (q (q (w 0x15c3fb81f90502 0x161461282830362 0x5aa025cc250516 0x12e0258c250b0a) (w 0x51433384870939 0xd8421d8353091e 0x12e2bf804a80af 0x4aa05fc1590551)) (q (w 0xf0c2d1856b0b32 0x4c42618abd0fb6 0x1faa095c4f7070e 0x46a098c7d30372) (w 0x208424c81731852 0x1034006414581da 0x5ae00b87e8801b 0x1e92040c0810f1d))) (q (w 0x12dc32a4185830a 0x60439685f7125a 0x1f8c03f87f48363 0x1fdc0dc87d480ff) (w 0x45c05c8a6083f3 0x9ce00b87c284cb 0x263432083590105 0xa0622e809700ea)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,436896446344929305),(1,19949194611137382822494212),(3,100609676443681),(4,14631420108),(5,1121514516997365801),(6,15101280465),(7,1071980420131061933),(8,16912424984),(9,6752066813069107642393),(10,1261025489527685125),(11,16979533911),(12,38690312137563702892675104),(13,5132036476173130536090726915252366),(14,900790302338998313),(16,15100780697),(18,108313439338637),(19,1121514516997251124),(20,15101255881),(23,232759023920552554471440326663),(24,48362678154870442491625488),(25,17047003262),(26,67707815860243509394800692),(27,1860056469454905366),(28,316932297389292586809755336712),(29,7674638256168252833927),(31,9150287705672744706081),(32,118761685328007),(34,552178688250021325833803325513),(35,8194885800189954724830448701407261),(36,123155503390753),(37,53),(38,109413689344135),(39,16979599447),(40,139103321989175),(41,14093889002891697938487),(43,95792481778137902427236904961761042193359799633289238),(44,3657493733317098383164714666171748146913419282),(45,84626320145663420233056273),(46,1143985230362370113),(47,2596403474235426107995794773901329),(49,8215069157966257656968425051930630),(50,79723788034088),(52,84121834545192),(53,62642425184586843694616584489724723225),(54,110510113611816),(55,1116976278525190177),(56,84121834528808),(57,1139534415144755255),(58,110510717607976),(59,16644243480),(60,1139494828096168023),(61,139648245416056),(62,110511187370024),(63,869295341718765664),(64,963870384137904182),(65,9798992004),(66,1008892088639037473),(67,85768417058849),(68,4095636594410358423596),(69,7084346956006177234985),(71,41209942242894065477437570340572766281),(72,240186664672854735527751106568),(74,119860929085644),(75,15638011944),(76,139104932774017),(77,118759537975348),(79,869264005636980760),(80,1116963634611494999),(81,4686017983607143129113),(83,684615321202122776),(85,1022608294667891713456812515368),(86,3925105400284590803143310207775232528530800671),(87,28412155085388391460806675),(88,140202833682592),(89,115462211051653),(90,869298644212678696),(91,12953264180),(93,3468379716619109343251),(94,1148557009911996468),(95,855784546461147176),(96,1121513961469689897),(97,1396151622303997977),(98,38386973855493774786355225),(99,1056889),(100,38386973733881740769042454),(101,4827787959666002072814074915397640),(102,10000425012),(103,316944085707427537635560914952),(104,1044926384022028328),(105,846760851511083048),(106,689133765310586932),(107,10268876852),(108,6936777500419930759220),(109,118760745967749),(110,38388006850631809420746781),(111,10000310324),(112,38689205305893832788017181),(114,316951037510550711913650044960),(115,65967969625543085155113219779864010777),(116,139101174423604),(119,25577460692159741781977912399438903222636397125650),(120,15100747921),(123,115462210887732),(124,316951037510537185169835950112),(125,100615582834820),(127,140204713033943),(130,968374534258720808),(131,255046177048793809618980880415),(133,16980074548),(134,104465886666804),(135,16712015912),(137,9150166090889076334657),(140,8301940165559205372040),(143,11843381700307326525471),(144,100616321048628),(146,1148544913605656640),(147,38690312137562603045257238),(148,3568292112821534100119627774984186879459794973),(149,76472859670451749642641448),(150,123709756735703),(151,95118829191208),(152,1008875593884500054),(153,15638257704),(155,76775349870719781553152165),(156,623991299749632836744430034969),(157,316938946591958422510832394248),(158,628943060570866151695617171481),(159,11879456808),(160,11879702568),(161,869299743725125656),(162,7140255016101789365741372838240281),(164,819690320177823768),(166,96718788354523707256053781),(168,31133049917325893372657672),(169,139103322169501),(170,97317853143080),(171,90718635196456),(172,100617059360808),(173,1116976830227611700),(174,16710942816),(177,124830741036801601571577921),(178,96218475716648),(180,316949222756509992297403981844),(181,1008874494372872279),(182,105563586043937),(183,2039880),(186,127005338427432),(188,16711860310),(191,1148544910853832744),(193,1427420573762594285962558770676960469885067281),(194,963875881696043072),(196,2596403474235426107995796384587793),(198,136903559790678),(200,91820295004200),(202,139103322169532),(204,123708548292741),(210,17114833079),(211,117655797940248),(212,14362001472),(213,2535558721303479567159450054754309),(214,89464348029149190027550728),(215,479138842787895178671453060272098629648412),(216,67299307011742888816721209636501856285),(217,2039848),(218,99135754586070623149301765),(219,100616522227752),(220,17114521721),(221,57733181580107307199561768),(222,1044931881714384936),(223,94569074032681),(224,1035923583015108649),(225,119860794826885),(227,7748613367788507216164435339321352),(228,1148541614736146592),(232,96718788228421267012968465),(233,106390195055573522861785119),(234,103366375186484),(235,9298203945027636625447),(236,7969961814379671470212),(237,8053940326),(238,1008925078216482912),(239,316951037030912832053662965785),(241,16710942744),(242,9408879933364500881543),(243,1044930230432989224),(244,7969930299079226761256),(245,70126183859667699789512744),(246,623991301004277184073214361641),(247,824242853374230568),(248,10330568511489306730504),(249,96718751479049958212427805),(250,554635524536789841438188969992),(251,316941969902775761950352859161),(252,69277353541718),(253,89466598545441380863647761),(254,1148541614534426769),(255,123155570753623),(256,31133418915280303409061913),(257,846825948168123464490605592598),(258,1004420928497705108),(259,1148544913673560254),(260,15101255840),(261,1139511322648936488),(262,1044931881580167208),(263,123159664861280),(264,140204712927450),(265,5608247083309310836769),(266,316941969718276802062240178201),(267,12483674284),(269,19647073881740212246355976),(270,140204712845502),(271,12819341489),(272,123159664394264),(273,103366643712052),(277,130302598029444),(279,1396185707164606511),(280,12953460776),(283,90170222338100),(284,127005338173480),(285,54979876782104),(286,972890232944009256),(287,316951037252296286634104045600),(288,130568711353293813119049760),(289,1139547059596017784),(292,38690312164586949052014624),(293,13422764104),(300,16644751446),(301,337593341606449510499999752254651862614041),(302,968374536943902772),(303,1139547060267655288),(305,139103322087625),(306,10331145065700299841558),(307,22655661830612401749397335456729206001490228125718),(308,21269737260936610676733093577981427720),(309,316950432568012044033965170717),(310,12483698833),(311,1148554256703258744),(312,2596457945712885484481939320864776),(313,1139528366891671624),(314,255046177048793809618980904991),(315,569507427775127595683206668313),(316,12282388532),(317,12550823988),(318,16710893640),(319,123705259655192),(320,1040455222470787112),(322,81922609283096),(323,123709756219444),(324,4722938491703528972310),(326,119860794867857),(327,140204712845519),(330,97867541938228),(331,846774597487591476),(332,103365100077108),(335,140202833805527),(337,139653077254264),(338,1265581318641999894),(345,140203706032305),(347,1013422629590343732),(348,26296830094017161244958745),(349,105565935550637),(353,15089999660526313381934),(356,314474552710671593135073992736),(358,3568289390562598732611920067987327424508715033),(364,1860034478551121951),(365,136902083084312),(367,106115556941876),(368,139101174235188),(370,3837386685925652897799),(372,103915459944500),(374,139100905775156),(376,8486511133003174191143),(377,9408969986661927780404),(379,38690238206452976041852950),(380,96718788498638895130607647),(382,96718788228417419125006368),(385,17114833118),(388,314474552489409746191140593681),(390,37782510923156367232720925),(391,9150161591139283165239),(393,140200686117036),(403,17114833089),(407,2596388618047743710802222395031584),(417,1491011),(418,17114603735),(420,38388006895682650913685536),(422,117659958190103),(426,1693423836756254761),(433,3468379739159299039239),(435,14161658060),(436,96718788507646093580116000),(437,1148539963723669556),(439,127008761307337),(444,8052809885368284702762095335383058),(446,15033376864),(447,963883583378350214),(449,1139534965237276850),(450,9408965503956914069638),(452,1148524020133584948),(455,7140220307840622786016731407319048),(459,16912424990),(460,3210026233039891406868),(465,65894427067769522454855813),(469,15053020595190753755202),(472,864791743836618804),(475,1148556459015676111),(479,12987084341976450572320),(480,15089828501747556081668),(487,316941969976562746492534915101),(489,108312969494662),(492,1860034479222349855),(494,38387453493357689371549721),(499,16979968052),(500,1148544913673625776),(502,140203236532443),(503,1148544913673625793),(508,1135012671898640540),(512,38388006850631809420746777),(542,172881056634404904272801227475779668123673),(544,106394844035917507338141728),(545,136353803968598),(547,99135754568063921825587208),(553,119305065381912),(555,16711950551),(557,16711868569),(561,38388006895679900658098201),(570,106115154288692),(572,11843386225899334131744),(573,3800421132487614603289),(584,316941969976585257892931043360),(592,1540300897656692758),(593,10330568530181138620436),(595,9408857406568660320428),(604,16845930644),(605,14496718900),(609,15101255876),(612,14496604212),(613,1148541614534811808),(615,106115557081140),(621,1884387),(622,9150485859658302169097),(628,139101174472756),(630,17114832957),(631,140204712665279),(632,991319),(645,106115154313268),(646,2150158270771006118245676664365097),(651,123708817088660),(654,470472529852196690280275697737),(655,138551887863880),(656,257506036793998641153001570312),(658,684600476050317336),(660,38386973832963681350451225),(662,16912449560),(667,138554371571884),(672,139102583201892),(674,138555176222816),(685,12214837302),(686,12885925952),(709,16710926408),(712,10330469445491778330632),(713,53174799223026417364590348497332674582),(728,103366039478324),(729,74961665921337813447671956),(731,10537312308),(735,38690238350585758451548192),(747,106390194929467234932301856),(750,1130522267215765556),(751,118761349914676),(752,103366375276596),(754,1544805049455853630),(755,100616321007668),(757,3547447),(759,1148524020133707828),(760,138555109081189),(761,972892981387534388),(762,556749474090244277097970156648469169831942),(763,106390195064580722116526109),(764,139100100599860),(766,97868145918004),(767,3449113),(769,3514649),(770,3547417),(771,2040009),(772,3514655),(773,3547423),(775,1148545463832068262),(776,76169411045731338307141684),(779,139100905914420),(780,3481897),(783,1783483730447679532),(785,14905446628856040898589),(786,1148557005885464628),(787,11252991316006586122306),(790,100617059221556),(791,118761349947444),(795,118210989957172),(799,3547457),(800,8523409190730717003911),(802,118761350332616),(805,11437553330685045162015),(806,3481929),(810,14942340130748496445506),(811,14610298737421724516418),(815,103366375145524),(816,227055460081686),(817,7748533334248317493300),(820,97868213100596),(823,1117012568382709880),(827,139104999710772),(828,3514721),(831,14429659188),(833,84628017435291377369079833),(834,3481959),(838,100616321081396),(839,16979959860),(843,16979828788),(852,1144014920733589556),(853,9408979010356273111092),(855,38388006954235494054682697),(856,5679688767732671858479633814249497),(872,108202661339699891323461673),(877,103366039642164),(878,12617670708),(894,572010484359241759),(918,106390194929461736971173917),(921,1148557008301654164),(923,123708548219014),(927,7674750854405274304647),(981,106390194929469984248176671),(983,15235317908),(1005,130305551278212),(1031,96718788228420168440864797),(1038,28412966809682178847457288),(1039,3579060201952221798408),(1040,12618009843414641926169),(1041,3383639),(1045,3383607),(1049,8377249254085287559378848803184665),(1050,140203706269907),(1054,16980123822),(1056,16846094484),(1057,139104060375188),(1060,3383679),(1062,576530577130709023),(1067,119307280253000),(1068,119305065267224),(1075,3137889),(1076,316951037510550711912844738592),(1080,119307280056392),(1081,31133566520765789206003734),(1084,17046683773),(1091,16711876809),(1098,262470492037476332793191841836),(1099,118760678555720),(1106,14497276052),(1110,2040023),(1111,105015844151461),(1113,972890232944042131),(1118,140200551833772),(1119,3383655),(1120,116010759012502),(1122,103367843513964111937658905),(1129,10201571352),(1133,14905541226988472623148),(1151,96718788507646094117044256),(1153,1589841045729558590),(1157,316941969976585257893065359392),(1158,9408974512256821362892),(1169,38690312137547757826342943),(1173,10201538584),(1177,176475777458198),(1181,56829324605287432133439569433671221335),(1186,100061396803607),(1189,10330505466592283009046),(1191,137454121574547),(1200,130857454641328),(1201,12618036865012607426579),(1203,11437373174605322436639),(1205,12654610563498200170504),(1208,15200788170675012681736),(1210,2040033),(1211,2040039),(1213,117657945956485),(1215,9150553435095270719608),(1216,71939646520200921903136902),(1220,14362288214),(1221,314470321470415540720478142508),(1235,1040435979809603759),(1241,9408911461310067622054),(1242,10330568530181138620424),(1243,140204511650014),(1250,131403921899695),(1260,17114833101),(1267,9298194926832661831741),(1269,38690090808144070837764128),(1278,16912449657),(1279,2064505),(1281,140202833805519),(1285,168797668150216573936684183442075429158916),(1292,14093889002891899527230),(1297,106390194929471082819952657),(1298,1396149973036507155),(1299,77075773310452154306338839),(1306,16711950489),(1311,38690312124036959078678560),(1316,7969817696441138839687),(1320,16644022392),(1323,38690090668519286236192788),(1339,15101313225),(1344,14698446996),(1346,316951036920110768772467654685),(1351,572014334193623119),(1352,33249297426092078395867158),(1353,15101255828),(1357,38690238350585758451236886),(1362,2039961),(1363,725163654659670032),(1367,123709957578897),(1369,140202833731774),(1385,123709555318944),(1386,123708548587677),(1389,115457101809195093984813111),(1390,136903760986136),(1391,17046683769),(1394,96718788228420168440864793),(1411,76473118312215738227761288),(1412,119687567144357779625852969),(1413,886453928013460628651850924038),(1418,1860034479021023257),(1421,15436062822),(1425,16913465468),(1430,16913465464),(1431,16644833376),(1434,136349643218968),(1437,14496981140),(1446,13490135173),(1455,1860043277261791305),(1458,119688342114800850189107244),(1460,96718788372538105765691417),(1465,38387195238940657437827097),(1473,140204511649982),(1475,972865490711117847),(1498,4686035992508765560857),(1505,227061969379350),(1508,4685909891719199383577),(1511,9408956494009484279928),(1518,1139547607807819828),(1524,1116958684124225559),(1530,139104060399804),(1531,314467903397401870129397424169),(1532,9335183032362355581100),(1537,154485075001366),(1552,126457259958377),(1572,1860056470931103766),(1594,1144050657679908961),(1595,12214804534),(1598,991262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733475 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2c409f88b30339 0x117414083b70012 0x25c1f683ef07d2 0x2b4c26580088503) (w 0x2b4c0e480088507 0x65c0fe41c98996 0x188c094419788c2 0x40435441298362)) (q (w 0xa2e025867e83fb 0xa4602582ed0b51 0x3ba149c857112d 0x23fc11782a1144a) (w 0x1a8c31f85eb0c0a 0x5ec063858913d6 0x28c38a40ef8602 0x18bc2bb829682f7))) (q (q (w 0x8be02585b705da 0x4a214ec8410521 0x9040e385f70e5a 0x212430c863d0cfa) (w 0x17ec30086030c0a 0x38432b41298a06 0x61c3dc880101ce 0x16dc14e40e1892e)) (q (w 0x2dcc3c041c78096 0x252a120c7c90f8a 0x604164429d854a 0x143419842a18596) (w 0x19d41df82f90bae 0x12640bb8a9b0c72 0xd0c10785d307b2 0xbfc07a84330536)))) (q (q (q (w 0x12c06b81fc82ef 0x113c014803483fb 0xd841a440358096 0xc20bec48902fa) (w 0x2fdc32586df154e 0xa22018c5870396 0x1b9c363818b170e 0x25dc0a385b70062)) (q (w 0x125c18483010b92 0x12c56d86b30bd6 0x2fdc15086fe8063 0x1c1c4f381f2828f) (w 0x1acc31f8031028e 0xc64bb859f15b6 0x8820a3c04b0c5d 0x10cc42c86e717ee))) (q (q (w 0x28fc0d588da8317 0x19541d583c10586 0x16fc138881d0a7a 0x61c24b86af0492) (w 0x1724281836100c2 0x20c03881ea8357 0x185c111821683d7 0x83406885f902ca)) (q (w 0x185a0f9c04b00d2 0x1c406980d102ea 0x8dc0f9808303d6 0x12c17440718096) (w 0x34e025829481a3 0xa620f5c04b052d 0x12c2db41f38096 0x33602580cc841b))))) (q (q (q (q (w 0x9e206fc04b01bd 0x12c13d420f8096 0x8de02585dc8447 0xbb2124c04b09d1) (w 0x12c2ef42718096 0x56e025815a84f3 0x179a13dc04b0bc1 0x12c26742898096)) (q (w 0xa5e02585ee852b 0x142a14cc04b0be5 0x12c2fe42a18096 0xa9e0258610854b) (w 0x1892155c04b0c2d 0x12c17942b18096 0xaf60258662856b 0x12ea161c04b0cbd))) (q (q (w 0x12c1b542c58096 0xe02580028593 0x19a2000c04b0001 0x12c08642cf8096) (w 0xb4602585b0821b 0x18da169c04b0ced 0x12c34642d58096 0xb76025868e85af)) (q (w 0x2f72171c04b0d2d 0x12c04f42e78096 0xba602586a8813f 0x18b2175c04b0d55) (w 0x12c08542ed8096 0xbbe02583e68217 0x1b6a05ec04b0179 0x12c36e42f38096)))) (q (q (q (w 0xc2e02583888613 0xa12188c04b0761 0x12c09042858096 0xb8602582e08243) (w 0x35207bc04b01ed 0x12c07440d58096 0xade02582b681d3 0xa1a18cc04b08e9)) (q (w 0x12c06b42878096 0xc7e02584c881af 0x2da16fc04b05bd 0x12c00940b78096) (w 0x55e02581568027 0x26a003c04b000d 0x12c097409b8096 0x976025825c825f))) (q (q (w 0x82a0eac04b03a9 0x12c0f3420b8096 0x7b602581ec83cf 0x2d2082c04b0209) (w 0x12c01340b58096 0x7be02581ee804f 0x8ea109c04b0425 0x12c0a4423b8096)) (q (w 0x36602580d88293 0x86a025c04b02fd 0x5fe088871f0092 0xc863ee847b0f99) (w 0x2022191c2930dbd 0x6343ee43258a8a 0x7fc09887e6831b 0x101c14641ff8dc6)))))) (q (q (q (q (q (w 0xbd408640a5814a 0x7061fc81c0851b 0x1da196c989034d 0xdbc00440778516) (w 0x1de03b832c8667 0x31da19bc57b14a1 0xa19dcc7d0146 0x53c05787cd00aa)) (q (w 0x164400a811704ca 0x18e42fd8ae503be 0x1c94075849f006e 0xd0c0c3833b0f1a) (w 0x1dec0bd87a280ab 0x1f74051871c81d7 0x31d407580550f06 0x15659780770b5a))) (q (q (w 0x1de2d681fd1255 0x28e18482d10105 0x28c15f892318f9 0x83c03b8001020a) (w 0x37c0414077800e 0x55c06940eb819a 0x334188411781be 0x41408b897f0106)) (q (w 0x1dc0fe86eb0002 0x16b463a8055041e 0x40c188407784b2 0x41408b8083019a) (w 0x1dc59740cd841e 0x33400086d880ef 0x1dc3cc879703fa 0x46a02ac5ad00aa)))) (q (q (q (w 0x17ec2638331013a 0xc0401b89030c72 0x219c0294077830e 0x8c419c4053898e) (w 0x55c0f9409d8492 0xc2414280830207 0x41405a80a2829f 0x15f411d40b5841e)) (q (w 0xcea0abc329020b 0x37c08140b5816a 0x2d40ab41038106 0xc2408140b580aa) (w 0x2d605a837c8207 0x4120abc02b037d 0x2d402a83290002 0x2cb405ac98906fa))) (q (q (w 0x2920efc2e302f7 0x16ac12285970456 0x14032883d05a6 0x27411882490206) (w 0x5ec05b82e1033e 0x1bac00081df00aa 0x15405b80b50fce 0x76202ac1b3000b)) (q (w 0x9e228820f004e 0x9a032c8ad0009 0x30402a400b8016 0x1600280650fa6) (w 0x1fcc008c0170021 0xd9c1b88082804f 0x2d340f48279058a 0x17d202ac465047a))))) (q (q (q (q (w 0x8d40e783ab0c16 0x8fc1fd866b1522 0x80c1b084fb020e 0x1bf41f980550f9a) (w 0x125c2198483090e 0x200414d83430142 0x1e8c18087090302 0x49c002872501ea)) (q (w 0x9c050872501ea 0x1e8c17187090302 0x5c3758005002e 0x9c2c080050a5a) (w 0x16040c24065800a 0x1945b9879b0f46 0xbca032c0050866 0x79c15582170446))) (q (q (w 0xdfa05ac1330472 0x94c2798089079a 0xcbc11681750a8e 0xafc155805310d2) (w 0x1b240a787cd07f6 0x2d403c806900fa 0x1fec0c083010266 0xb8c00b87090f46)) (q (w 0x19405084970866 0x14b400b86eb000a 0x140138581000a 0x10cc5e48184804f) (w 0x12841e8862680a7 0x17942638257077e 0x1dc10c82331206 0xf7418081870192)))) (q (q (q (w 0x125c40087a30a52 0x3cc14d83430142 0x1942bd805280cb 0x14b2013c005004e) (w 0xbb41554065802e 0x1e340f781d501f6 0x1429680650dd6 0x27f2032c337004e)) (q (w 0x91c2b44077802e 0x1e604b82ef0282 0x9412d813f0075 0x10a41b084fb0106) (w 0x1e423887cd058a 0x1fcc08882af1182 0x83c219811705c6 0xaac08140258416))) (q (q (w 0x9201dc159036e 0x1c940d086fd07e6 0x61c08880a1092e 0x1401d82e30f46) (w 0xb141ce842e804b 0x1b403a80eb0842 0x25c1778141037a 0x1a140168b0a80db)) (q (w 0x6c433381090c26 0x80c162836109f6 0x19d403684710f9a 0x125c01280e302c6) (w 0x20043dc81110142 0xb8c38487a30fe6 0x1e3400284330076 0xf409f80a8804b))))))) (q (q (q (q (q (q (w 0x288c08486c90086 0x1b423887cd058a 0x19d40d084c707e6 0x943fd80ab055a) (w 0x61c10782e30076 0x1dc3d188090f1a 0x9c05084970866 0x9600280650222)) (q (w 0x6cc0128a510af6 0x1f1c1b0826a804b 0x9e2c087ed0e0a 0x71c1178533037d) (w 0xd5c199402d81b6 0x9e42188573083e 0x10c429981568077 0xc3a021c1c7045e))) (q (q (w 0x19600280170142 0x2a0405282450a39 0x17c3648261041e 0x1f340ea82ab0fe6) (w 0x23c37e405f802e 0xbb44d387250246 0x1f34218805f0ff6 0xac011801f169a)) (q (w 0x48415282ab037e 0x1e34107800703aa 0x1e8c375815b00ca 0x9424b852d002e) (w 0x1c22011c0050142 0xc0431c85fb0b26 0xdc1718187018a 0x14c07987a31012)))) (q (q (q (w 0xde432b40378142 0x14e0c383bf035e 0x242c24882fb1611 0xafc155843d045a) (w 0x1b2202fc187092e 0x241ce8183160e 0x165c25c88410032 0x16b429981370b52)) (q (w 0x125c073805f030e 0x28400b87b91002 0xd741e780e08033 0x2a043378a8f074a) (w 0x640df802b003e 0x137c0c380a1092e 0x6600b87f309fa 0x169c25c839b1081))) (q (q (w 0xb1c21e8490803f 0x1960c3849704a2 0x39c02f801f0031 0x5c3dc8801092e) (w 0xb045b240198142 0x187a00fc90b01ca 0x6403ac30505f6 0x39c02f81eb00ca)) (q (w 0x28424b82e30e12 0x83c00b88010f72 0x187c12780f88033 0x10f424182c11316) (w 0x7c0c38497090e 0x7e0328187092e 0x1c24073806500ea 0x28424b8019041a))))) (q (q (q (q (w 0x6600b88010f72 0x2a04298836f0129 0xac07b82910f5e 0x7ac28781bf17f2) (w 0x2202fc20f04e2 0x15b42b7836f0b66 0x17c2998bf50522 0x2864029405f84e2)) (q (w 0x11e442485ff0cf2 0xda431c863b0c7a 0x125c05d8a850c3e 0x19403a8065030e) (w 0x1ee4050849701ce 0x17c3fd40539002 0x83408884330032 0x1400b80530e12))) (q (q (w 0x6423880428033 0x1e340298709041a 0x4442198b23002e 0x5c3d24019800a) (w 0xdc00c80438f46 0xcdc01280050046 0x8e15281be8033 0x159a01bcaa50dbd)) (q (w 0x271412281a10036 0xb7408582ef04da 0x2d7c33a84c707e6 0x84c35a820f0a3a) (w 0x2fdc0c482e30dae 0xdc55286e50dce 0x1424b852d0c0e 0x173c00c8977004a)))) (q (q (q (w 0x3cc14e82408037 0x14e0c380050536 0x1e3c3e782010025 0x7a02fc9770ffa) (w 0x4a4031837911b6 0x1841b180bb00ca 0x1e043c587890df2 0x61c2e784970686)) (q (w 0xa944bd81be803f 0x16b4144806585d2 0x1d610781110866 0x6fc51f82bf04f5) (w 0x3ac08682dd05ea 0xb8c00f807501be 0x61c2e78977092e 0x6c303805300be))) (q (q (w 0x644bb8025000a 0x6c17387a48037 0x181c00c401b8032 0xc4233818a803f) (w 0xc62c38977000a 0x48452483d30861 0x35c162855b041e 0x7c01888d308ce)) (q (w 0x7e00d8019004a 0x1e043c581ab0f11 0x9a018c4630686 0xb5a013c5c7092e) (w 0x83c013820d00ca 0x7c08886070062 0x9400284330b5a 0x157400d801912ee)))))) (q (q (q (q (q (w 0x29c37540198036 0x2c8c00b87248037 0x1e3200fc0a1109a 0x3a459140258102) (w 0x64219801f004a 0x43a00fc337000a 0x2dc2c686cf04ea 0x9e194823b03c6)) (q (w 0x1472018c5810a59 0x9c0a4820f0286 0xca424b81e30476 0x1c8a013c16f016e) (w 0x25dc0d9847b109a 0x2a42029c02702de 0x21cc118810f03ae 0x1ff409c836109f6))) (q (q (w 0x25dc21980990fea 0x125c02980f30536 0x7c0b78005004e 0x171c029405f8032) (w 0x1400c801f00be 0x1fd4074878680a7 0x21cc0e68a0a80bf 0x110408a81b50bee)) (q (w 0x17ec3248675128a 0x33c13483f716be 0xb8c13b83610df2 0xd0c3c7878b0f12) (w 0x18424b84330b5a 0x3b44b840658a12 0xcd43938b5f0586 0x18424b87fd0a3a)))) (q (q (q (w 0xa840748167041e 0x19602f897700ca 0x231403ac0b912d5 0xcd439382c301da) (w 0x83c150851d02ce 0x19404c87fd0272 0x25dc24b843300be 0x9c0b781b300c2)) (q (w 0x14c0028019003e 0xc640be870480bf 0x9c2c087ed0f0e 0x14c02f897702de) (w 0x660028019003e 0x7e3f985410fe9 0x9f4030836103e9 0x1f9421982210366))) (q (q (w 0x140b587e712ee 0x3a43c240278032 0x1e640b781b308f6 0x1fa42198221004e) (w 0x5ac3f389770fca 0x1f8c2c08019000a 0x30c39040058032 0x1a8c2f5828b0dca)) (q (w 0x1443cd80c70b12 0x308200cc7d5000a 0x1f5400280190052 0x115c3f9401989be) (w 0x143ea8019004f 0x295c09580ee8033 0x59c38287c70172 0x82417180291526))))) (q (q (q (q (w 0x31c3ea87ef0f62 0x1b9400280510f36 0x1fb44bb87f30516 0xbba00cc7d50032) (w 0x2e40b4405184ba 0x2a4c39087c70e0a 0x12fc01a80cd05c6 0x14437280c70f0e)) (q (w 0x643c3807f0faa 0x9c3fa8005097e 0x7a00cc0050faa 0x1400c843312ea) (w 0x25d400240198af6 0x15f400cc0190fe6 0x69c145827e804f 0x1cda01ac005004e))) (q (q (w 0x984052405181d6 0x3ac0ce80410126 0x82432282ab0792 0x10740ca84c31526) (w 0x1e8a020c44d025a 0x54c020405385ce 0xca401484bf064a 0x97a020c0050222)) (q (w 0xd4020805308ae 0x1425f8027064a 0xd40bc87dc806b 0xd600c8581004e) (w 0x152020c2cb01b9 0x210c18f87db0826 0x14e06b84610862 0x1c9402980410a59)))) (q (q (q (w 0x1e8c00280210e12 0x9c01a86eb016e 0x1062c080188043 0xbbc028816500d9) (w 0x17ec031804680bf 0x198405d83630c72 0x1c9425280ed060e 0x1c2401f805f0f9a)) (q (w 0x1e8c17782e3045a 0x12fc192825f009e 0x1ee44008111000a 0xd401080270082) (w 0x1b3c05b87148043 0x7ac11281be807f 0x11e106815f01b2 0xc1c0e8811f0f19))) (q (q (w 0x118439286c90136 0x1e8c002804f01e2 0x1042964063816e 0x1bac01a802100c6) (w 0x23439f4041804e 0x11a031c31f033a 0xb7c56a82bd0aee 0x97c2f840478326)) (q (w 0xbbc16e806280cb 0x104c131805109b2 0x2024165840080a3 0x2022028c70900a2) (w 0x1422e802d176a 0x17ec358845d00a2 0x3b408880051892 0x34a016c7a30e4a)))))))) (q (q (q (q (q (q (q (w 0x19401640238046 0x8401a8019000a 0x144ba8041004e 0x1e8c05b86ea800b) (w 0xaa40e080a28033 0x861078977021a 0x143f984f103f1 0x1b840dc86ee804f)) (q (w 0x1412181a6805b 0x106013857d006b 0x4d40d1841700a9 0x1264133807d08ca) (w 0xb8c0ff80870e12 0x56c392805301ea 0x6c0278017004a 0x9c19480410866))) (q (q (w 0xb2020c0050a5a 0xbac1c1402d800a 0xa3c4ec85b90012 0xca4028c0ff043a) (w 0x14e40584df09b6 0x202202ac57d004d 0x15400287dd00a6 0xe6431c814c80a7)) (q (w 0x18e17f81f707b2 0x1c24031805f0fcd 0x17e02782e30e4a 0x17ec05780150005) (w 0x126403183d90732 0x102001c18701e6 0x2024029878d00be 0xc392401580aa)))) (q (q (q (w 0x1cc27d82e50fce 0x10cc02780150f9a 0x1543c6880900a6 0x5601383430082) (w 0x51c28b8a0306cd 0x52020c45d041a 0x253a00ac0270b02 0x7a013c083056a)) (q (w 0x5419480cd0afa 0x83c18e80be80a7 0x9e075802680ab 0x9ea029c57b00a5) (w 0xf445e812f0376 0x9c0db82ad0552 0x1541078117059e 0x136c00a880b004f))) (q (q (w 0x14029832909be 0xf60028ade802b 0x14e002857d03f1 0x2584486405589e2) (w 0x4cc2a183ed001a 0x150c07f85f080bf 0x202c00a87fb0fe6 0x18e00280550fba)) (q (w 0x19606b84650075 0x13b4407406d8dd6 0xf6418686391012 0x14089880b05fe) (w 0x5544c0860e80ef 0x2d403880690322 0x1b42f885430266 0x543fd880b0fe6))))) (q (q (q (q (w 0x15437580630866 0xbc0654069800a 0x61c17f84990006 0xd0c09985430e4a) (w 0x44c40580150ff6 0x18c03480550f1a 0xbc2c8406d800a 0x126400183d90bf6)) (q (w 0x4fc26e813a8007 0x1c942b48281049a 0x150c1f6800d0422 0x543fd878d0266) (w 0x1b43f380631016 0x14034811100aa 0x137417f80ca805f 0x150c09f872500de))) (q (q (w 0x13c140805f0266 0x202c0348111005e 0x18c00a87fb0f1a 0x1402a806d0fce) (w 0x136c01387fe805f 0x12c56f4027800a 0xca400a8027000a 0x12c3fd4027805e)) (q (w 0x5401780271016 0x202a00ac1b3000a 0x6a2013c00515be 0x54017c1b909e2) (w 0x13bc04e404b804e 0x5402587a3165a 0x202a00ac1b3004e 0x1f4430380278afa)))) (q (q (q (w 0x7a025c0050fee 0x7e2c587f30372 0x17e21981b90069 0x584407814b0f55) (w 0x20ac30486790c72 0x259c07a84990c62 0x1c240c0872505fe 0x110c00b8043009e)) (q (w 0x17c0ff809f0396 0x10e00280150a5a 0x1b843eb80650f85 0x1fec06b803a80c7) (w 0x5c00d88590526 0xb8c02f804300c6 0x6e025801f0a5a 0x9200fc607006d))) (q (q (w 0x12c00f805f0036 0xb4375401b8a5a 0x7c19b801a804b 0xea427583848037) (w 0x8dc20f81c30746 0x1f0c15484650166 0x3f408080d5117a 0xc4401182a50056)) (q (w 0x83c05b80d70242 0x13c4012c025002a 0x1f32015c01b0096 0x35c011802b169a) (w 0xae00a801b041e 0x9401584f10dd5 0x6e00f804b0036 0x7e143818f0505)))))) (q (q (q (q (q (w 0xfc2012c1b90659 0x14dc1c985670116 0xedc41a82bb0532 0x2dc0cb8ab30a92) (w 0xadc00484af0826 0x5c015c015050e 0x6c25f8871004a 0x21c404d824b0096)) (q (w 0xaa012c01b097e 0x7b2015c0d70e66 0x1ccc1db802b0a1e 0x9419182b70012) (w 0x35c4388287003e 0x54025801b097e 0x6642bb8022803f 0x5422e820d028e))) (q (q (w 0x11744438b34804b 0x6c00f86df0dca 0x7e27880008037 0xae1be80150036) (w 0x1c92016c0010029 0xd0c01bc1130006 0xee00d802d0c0e 0x29443d183271011)) (q (w 0x1e3401d804b0c0e 0x1f9a01dc02b0c0e 0xee015803b0c0e 0x2942021c60704dd) (w 0xac02580430c0e 0xb544bd403b8076 0xa5c18580eb0046 0x5410786070f46)))) (q (q (q (w 0xac0b787cc8087 0x25ec188402b8076 0x54107820d0046 0x17e01482588077) (w 0x29da031c60709e2 0x181c28b8065979e 0x17ec320883280d3 0x2e407584a300ce)) (q (w 0x1c940ce82ff00d2 0x9402f80630f1a 0x6c08886070162 0xca4015845d0096) (w 0x300c02d4025802a 0x1b240e580690172 0x3cc1f7819b0ff6 0x13c43c687250f46))) (q (q (w 0x940d486070162 0xac014804b0036 0x6944ff4025802a 0x16e02580250053) (w 0x46202fc35700c9 0x3ac033805f009a 0x1040ce805b00d2 0x83c00d81110162)) (q (w 0xac025802512ea 0xa402140418652 0x6c08880250082 0x9cc28f401b8096) (w 0x25d43e640258372 0x6c015804b004a 0x9617e80148037 0x14377803d00f5))))) (q (q (q (q (w 0x4f44bb80268057 0x1fdc1c3802b0002 0x5400287910fd6 0x3ac14680388057) (w 0x9ec14482bf0172 0x184003800100ba 0x5400281210dde 0x3ac18a810c8083)) (q (w 0x1e9c13d80d3052a 0x1fac015820f0082 0xae002801b0066 0xac27881b91311) (w 0x69c22988a48083 0x20043c6872502ee 0xb8c296820d154a 0xb8c29688d3002a))) (q (q (w 0x1dc01a80308087 0x1fcc3c687250e12 0x140218aa503fe 0x69c0288030806b) (w 0x136c37381cb020e 0x1b5c36786eb12ee 0xca401a86e50dc6 0xac00d8041002a)) (q (w 0x75415889fe806b 0xc43f940419256 0xc60ea8aa50562 0xd84366852504d5) (w 0x14b456e803b0ba6 0x2f4373858f115a 0xc437186eb12ee 0xac00d80350082)))) (q (q (q (w 0x1244a540318652 0x1a8c3028111069a 0xd600a80c706aa 0xc7c00a8b3b0045) (w 0x6e401a4041841a 0xd0c01b878c806b 0x1c8a01bc0150002 0x54000800308f6)) (q (w 0xc0a887888007 0xdc4bb81390ba6 0x6c0308001128a 0xbc2021c0150686) (w 0x1e143f3817f12ee 0x44402480430097 0x10e00a801b00c2 0x2252020c4710081))) (q (q (w 0x19f40d6838f004a 0x142430c864d0c7a 0x1fb430086030c0a 0x24417b8a9b03b6) (w 0x184079847b1296 0x542e981870002 0x1044bb81390ab6 0x4441c380010866)) (q (w 0x5417180350686 0x1f4c22881dc804b 0x1f9c4bb87e508f6 0xc401a80250f0a) (w 0x9600a801b0056 0x1c4c37c80570f11 0xc0c001848d0f0e 0xdc027894512ee))))))) (q (q (q (q (q (q (w 0x141a1801b0002 0x184021804b002a 0x21400d802b006a 0x540188111004a) (w 0x4c4341871e8007 0x31c1aa86a30c0a 0x6c00f8005002a 0xb3200fc0150062)) (q (w 0xbe40e980ad049e 0x186431e867d035a 0x1804301860507ee 0x14244da8215019e) (w 0x44c3dc87251012 0x403088010fe6 0x1642714025802a 0x258c38b80130b7e))) (q (q (w 0x279c127820106c2 0x22fc411803916d2 0x111c301863d0bf6 0x1c08e86010c9a) (w 0x5400280610002 0x4c10087fc806b 0xa9c05c80350ba6 0x163401084f705ea)) (q (w 0xca401289770076 0x10cc003820f0222 0x542000c0150002 0x1f9445687d301da) (w 0x43f3871f12ee 0x540d2800700c2 0x6c0188003003e 0x41c01f40018056)))) (q (q (q (w 0x1b8c0e5858f15ba 0x41400c8aa503c6 0x400d81490476 0xbd44d94003802a) (w 0x17ec16c8b15038a 0x207c2a1811b06ba 0xc8439287fb02e6 0x54219834d0f1a)) (q (w 0x1c4c10087888027 0x5423d8b1a803f 0x4c4bb8015003e 0x7e00a838700c2) (w 0x7c09c832705cd 0x1841c3801312ee 0x4e017802d002a 0x1f94228847b0351))) (q (q (w 0x1e143f381250b1e 0x6c001802f0026 0xe00a80010056 0xb22009c0010209) (w 0x2b7400fc317008a 0x640f1858f05b6 0x400d823b0026 0x4e0158003041e)) (q (w 0x6a40a28017072d 0x208c35186050372 0xd5435086790d36 0x1f9200bc015018e) (w 0x5c3f1812500d6 0x6e400e81a906aa 0x1414d8387018e 0x3ac1024017802a))))) (q (q (q (q (w 0x107414b830b0592 0x1e8c0058014803b 0xb14084400b803a 0x1e8c23882970616) (w 0xc6401d401d8016 0xa9c03a8820804b 0x1e74010816d06c2 0x25dc030820f0e2a)) (q (w 0x3ac0114021802a 0x8414b830b12f6 0x541078a270222 0x1e6400f815c8043) (w 0x7401280210fc6 0x5c0d2800b0352 0xc10780130222 0x6c1c3802b0002))) (q (q (w 0x1f8422d80268003 0xe00287f70dde 0x1cc296800510f1 0x6c3c880030866) (w 0xa7a001c0050002 0x2e02981a708a6 0x24cc19540118022 0x3d417f87090596)) (q (w 0x1c940b3818f04aa 0x7243c688090d92 0x28d40cb8733001a 0x5406b828708c2) (w 0x17ac4b386ce8027 0x1b9c0e586d10d12 0x1b9436b86eb12ee 0xc00580110026)))) (q (q (q (w 0xe00a80010036 0x1401981210ddd 0x234c230809a8017 0xc00581a50a5a) (w 0x2f0c2e040038002 0x25d400c400b8a86 0x4001823b0afa 0x401e82a28007)) (q (w 0x5c410d4005800a 0x1c7400a81cb00c2 0x461a28783031a 0x4e00a82b90e49) (w 0x11ec00989771635 0x12fc0398325002a 0x4c4ba878c8027 0x6c02a83450022))) (q (q (w 0x4600080050006 0x12009c24d001d 0x54200bc0110052 0x25d403087fb17d2) (w 0x4c2534019802a 0x24ec0e281e10a42 0x24246856d0ade 0x83c55985c11706)) (q (w 0x4e00a83ed0a86 0x2abc0f581fb0d91 0x1fcc284820d01a2 0x3ac0f5401d802a) (w 0x24113822903ca 0xcac126800f0ace 0x15b400e87090596 0x25d4003820f136e)))))) (q (q (q (w 0x150c25f81a5064a 0x9ea004c3ed001a 0x2f3c00788af043e 0xbd418d88bd0012) (w 0x208c30c863d0026 0x26d42fd86010c06 0x642a1872501da 0x1fcc28483450fba)) (q (w 0xc0308975002e 0x1c00080050036 0x1fea003c0150022 0xe1c4ba878d0642) (w 0x2c2fd4009802a 0xc4c29a81f1179e 0x81c39285670e12 0xacc00680f3008e))) (q (q (w 0x150c1f6878d0f46 0x6a4278800912ee 0x1400a8061068a 0x1c00180010036) (w 0x12b44bd80228013 0xa5c18582c901d6 0x4444ba80290f46 0x240028015041e)) (w 0x8003000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h79 h81 h92 h106 h110 h114 h120 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4156,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1028,(R u120 Z2043 120),Z3436⟩,⟨Z191,(R u121 Z1277 121),Z2332,Z3783⟩,⟨Z548,Z1560,Z2656,Z3951⟩,⟨Z793,Z1814,(R u58 (R u57 Z2951 57) 58),Z4053⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1106 85),(R u121 (R u106 Z2100 106) 121),Z3522⟩,⟨Z400,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2394,Z3863⟩,⟨Z596,(R Z1602 u79 79),(R u37 (R u21 Z2710 21) 37),(R (R Z3973 u79 79) u114 114)⟩,⟨(R Z826 u79 79),Z1865,Z3193,Z4074⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1167 85),Z2205,Z3620⟩,⟨Z473,Z1503,Z2450,Z3908⟩,⟨Z663,(R (R Z1658 u92 92) u128 128),(R Z2830 u56 56),Z4011⟩,⟨(R (R Z933 u81 81) u114 114),(R u37 Z1910 37),(R (R Z3262 u123 123) u128 128),Z4102⟩⟩,⟨⟨Z161,(R u120 Z1218 120),(R u106 Z2262 106),Z3716⟩,⟨Z506,Z1539,Z2613,Z3930⟩,⟨Z747,Z1773,(R (R u120 Z2906 120) u128 128),Z4034⟩,⟨Z980,(R u101 Z1986 101),Z3327,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4165,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1039 u92 92),Z2048,Z3465⟩,⟨Z291,(R (R Z1309 u25 25) u28 28),Z2345,Z3792⟩,⟨(R Z560 u79 79),Z1566,Z2663,Z3958⟩,⟨Z797,Z1825,(R (R (R Z3077 u28 28) u44 44) u59 59),Z4058⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1111 85),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3564⟩,⟨Z404,(R (R Z1389 u92 92) u123 123),Z2411,Z3875⟩,⟨Z609,Z1606,(R u101 (R u85 Z2745 85) 101),(R Z3980 u79 79)⟩,⟨Z883,Z1870,(R (R Z3209 u110 110) u122 122),Z4079⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1171 85),(R Z2221 u123 123),Z3652⟩,⟨Z491,Z1515,(R Z2461 u44 44),Z3915⟩,⟨Z677,(R u101 (R u65 Z1698 65) 101),(R u120 Z2840 120),Z4018⟩,⟨Z944,(R u101 Z1938 101),Z3268,Z4107⟩⟩,⟨⟨Z175,Z1222,Z2266,Z3722⟩,⟨Z517,Z1543,Z2627,Z3935⟩,⟨Z778,Z1788,(R (R u120 Z2910 120) u128 128),Z4038⟩,⟨(R Z985 u81 81),(R u101 Z1997 101),Z3337,Z4139⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1060 85),(R u120 Z2053 120),Z3501⟩,⟨(R Z323 u5 5),(R (R Z1336 u92 92) u122 122),Z2385,Z3823⟩,⟨Z565,Z1580,(R u120 Z2680 120),(R Z3964 u79 79)⟩,⟨Z818,Z1846,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4064⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1131 21),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3578⟩,⟨(R u65 Z434 65),(R Z1393 u123 123),Z2420,Z3885⟩,⟨(R Z615 u92 92),(R Z1631 u28 28),(R u120 Z2793 120),Z3987⟩,⟨Z898,(R u101 Z1891 101),(R (R Z3232 u59 59) u61 61),(R Z4087 u114 114)⟩⟩,⟨⟨Z141,Z1193,(R u106 Z2252 106),Z3660⟩,⟨(R u106 Z498 106),Z1527,(R (R Z2482 u110 110) u128 128),Z3920⟩,⟨Z700,Z1724,Z2850,Z4022⟩,⟨Z957,(R u37 Z1961 37),Z3276,Z4113⟩⟩,⟨⟨Z181,(R u120 Z1226 120),Z2274,Z3746⟩,⟨Z521,Z1547,(R Z2644 u123 123),(R Z3940 u79 79)⟩,⟨Z783,Z1798,(R u121 Z2941 121),Z4043⟩,⟨Z996,Z2009,Z3384,(R Z4143 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1078 21),(R u120 Z2057 120),Z3512⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1340 u92 92) u122 122),Z2389,Z3854⟩,⟨(R (R Z589 u28 28) u44 44),Z1588,(R u120 Z2691 120),(R Z3968 u79 79)⟩,⟨Z822,Z1855,(R u121 Z3138 121),Z4070⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1157 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3614⟩,⟨Z459,(R u85 Z1481 85),(R Z2432 u79 79),(R Z3897 u79 79)⟩,⟨Z619,(R (R Z1654 u92 92) u128 128),Z2806,Z3999⟩,⟨Z923,(R u101 Z1898 101),Z3257,Z4097⟩⟩,⟨⟨Z156,Z1213,Z2256,Z3666⟩,⟨Z502,Z1533,(R (R Z2487 u110 110) u128 128),Z3925⟩,⟨(R Z720 u110 110),(R u106 Z1753 106),(R u120 Z2886 120),Z4027⟩,⟨Z970,(R u37 Z1971 37),Z3321,Z4127⟩⟩,⟨⟨Z185,(R u121 Z1265 121),(R u101 Z2316 101),Z3762⟩,⟨Z538,Z1556,Z2649,Z3945⟩,⟨Z788,Z1810,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4049⟩,⟨(R Z1014 u28 28),Z2026,Z3427,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4157,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1031,(R u120 Z2045 120),Z3437⟩,⟨Z284,(R u121 Z1280 121),Z2333,Z3784⟩,⟨Z554,Z1561,Z2657,Z3952⟩,⟨Z794,Z1815,(R u58 (R u57 Z2953 57) 58),Z4055⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1107 85),(R u121 Z2102 121),Z3524⟩,⟨Z401,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2399,Z3864⟩,⟨Z598,(R Z1603 u79 79),(R u37 (R u21 Z2716 21) 37),(R Z3974 u79 79)⟩,⟨(R Z827 u79 79),Z1866,(R (R (R Z3205 u110 110) u122 122) u128 128),Z4076⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1168 85),(R Z2217 u123 123),Z3641⟩,⟨(R Z484 u42 42),Z1504,(R Z2456 u44 44),Z3909⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 (R u1 Z1666 1) 37),(R u120 Z2837 120),Z4013⟩,⟨(R (R Z934 u81 81) u114 114),(R u101 Z1932 101),(R Z3263 u123 123),Z4104⟩⟩,⟨⟨Z164,Z1219,(R u106 Z2263 106),Z3718⟩,⟨Z512,Z1540,(R (R Z2615 u49 49) u59 59),Z3931⟩,⟨Z748,Z1774,(R (R u120 Z2907 120) u128 128),Z4035⟩,⟨Z981,(R u101 Z1987 101),Z3328,(R Z4133 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4166,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1040 u92 92),(R u120 Z2049 120),Z3467⟩,⟨Z293,Z1319,(R Z2354 u42 42),Z3816⟩,⟨(R Z561 u79 79),Z1569,Z2667,Z3960⟩,⟨Z814,(R Z1842 u44 44),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4059⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1112 85),(R (R (R u106 Z2166 106) u110 110) u122 122),Z3572⟩,⟨Z405,(R (R Z1390 u92 92) u123 123),Z2413,Z3880⟩,⟨(R Z612 u92 92),(R Z1627 u28 28),(R u101 (R u85 Z2746 85) 101),Z3981⟩,⟨Z895,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3210 u110 110) u122 122) u128 128),Z4083⟩⟩,⟨⟨(R u65 Z129 65),Z1180,(R Z2222 u123 123),Z3654⟩,⟨(R u106 Z492 106),Z1516,Z2466,Z3917⟩,⟨Z681,(R u101 (R u65 Z1703 65) 101),(R u120 Z2841 120),Z4019⟩,⟨Z945,(R u101 Z1941 101),Z3270,Z4108⟩⟩,⟨⟨Z176,(R u120 Z1223 120),Z2267,Z3724⟩,⟨Z518,Z1544,Z2630,Z3937⟩,⟨Z780,Z1791,(R (R u120 Z2911 120) u128 128),Z4040⟩,⟨(R Z988 u81 81),(R u101 Z1998 101),Z3339,Z4140⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1062 85),(R u120 Z2054 120),Z3505⟩,⟨Z332,(R (R Z1337 u92 92) u122 122),Z2386,Z3824⟩,⟨(R Z586 u28 28),Z1583,Z2682,(R Z3965 u79 79)⟩,⟨Z819,Z1847,(R (R (R Z3104 u92 92) u122 122) u128 128),Z4066⟩⟩,⟨⟨(R u1 Z100 1),(R u21 Z1133 21),Z2170,Z3579⟩,⟨(R u65 Z443 65),(R u21 Z1455 21),Z2425,Z3886⟩,⟨(R Z616 u92 92),(R Z1632 u28 28),(R u120 Z2794 120),Z3990⟩,⟨Z899,(R u101 Z1894 101),(R (R Z3233 u59 59) u61 61),(R Z4088 u114 114)⟩⟩,⟨⟨Z149,Z1196,(R u106 Z2253 106),Z3661⟩,⟨Z499,Z1529,(R (R Z2484 u110 110) u128 128),Z3922⟩,⟨Z709,Z1728,Z2851,Z4024⟩,⟨Z967,(R u37 Z1962 37),Z3280,Z4124⟩⟩,⟨⟨Z182,(R u120 Z1227 120),Z2276,Z3756⟩,⟨Z522,Z1550,(R Z2645 u123 123),Z3941⟩,⟨Z784,Z1799,(R u121 Z2942 121),Z4044⟩,⟨Z1001,Z2011,Z3388,(R Z4145 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1085 21),Z2059,Z3514⟩,⟨Z353,Z1341,Z2390,Z3858⟩,⟨(R (R Z590 u28 28) u44 44),Z1592,(R u120 Z2692 120),(R Z3969 u79 79)⟩,⟨Z823,Z1858,(R u121 Z3143 121),(R Z4071 u114 114)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1158 85),(R (R Z2195 u44 44) u59 59),Z3616⟩,⟨Z460,(R u85 Z1484 85),(R Z2433 u79 79),Z3898⟩,⟨Z621,(R (R Z1655 u92 92) u128 128),Z2823,(R Z4001 u114 114)⟩,⟨Z926,(R u101 (R Z1904 u69 69) 101),(R (R Z3258 u123 123) u128 128),Z4098⟩⟩,⟨⟨Z158,(R u120 Z1215 120),Z2259,Z3668⟩,⟨(R u106 Z503 106),Z1536,(R (R Z2537 u81 81) u114 114),Z3926⟩,⟨(R Z721 u110 110),(R Z1761 u114 114),(R u120 Z2889 120),Z4031⟩,⟨Z971,(R u37 Z1972 37),Z3322,Z4128⟩⟩,⟨⟨Z186,(R u121 Z1268 121),(R u101 Z2317 101),Z3763⟩,⟨Z541,Z1557,Z2650,Z3946⟩,⟨Z789,Z1811,(R u58 (R u57 Z2947 57) 58),Z4050⟩,⟨(R Z1015 u28 28),Z2029,Z3432,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4159,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1036 u92 92),Z2046,Z3439⟩,⟨Z287,(R Z1282 u81 81),Z2343,Z3789⟩,⟨Z558,Z1562,Z2661,(R Z3953 u114 114)⟩,⟨Z795,Z1817,(R u58 (R u57 Z2955 57) 58),Z4056⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1108 85),(R u121 Z2106 121),Z3525⟩,⟨Z402,(R (R Z1366 u28 28) u59 59),Z2401,Z3866⟩,⟨Z600,(R Z1604 u79 79),(R u101 (R u85 Z2736 85) 101),(R Z3978 u79 79)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1867,(R (R Z3206 u122 122) u128 128),Z4077⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1169 85),(R Z2219 u123 123),Z3645⟩,⟨Z488,Z1512,(R Z2458 u44 44),(R Z3910 u114 114)⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 (R u1 Z1672 1) 37),(R u120 Z2838 120),Z4015⟩,⟨Z936,(R u101 Z1934 101),Z3265,Z4105⟩⟩,⟨⟨Z173,Z1220,(R u106 Z2264 106),Z3719⟩,⟨Z515,Z1541,(R (R Z2618 u49 49) u59 59),(R Z3932 u114 114)⟩,⟨Z749,Z1782,(R u120 Z2908 120),Z4036⟩,⟨Z982,(R u101 Z1995 101),Z3333,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4167,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1041 u92 92),(R u120 Z2051 120),Z3488⟩,⟨(R Z298 u69 69),Z1320,Z2382,Z3820⟩,⟨(R Z563 u79 79),Z1571,(R u120 Z2678 120),(R Z3961 u79 79)⟩,⟨Z815,(R Z1843 u44 44),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4062⟩⟩,⟨⟨Z88,Z1129,(R (R u106 Z2167 106) u122 122),Z3575⟩,⟨(R u1 Z408 1),(R (R Z1391 u92 92) u123 123),Z2414,Z3881⟩,⟨Z613,(R Z1629 u28 28),Z2753,Z3983⟩,⟨Z896,(R u101 Z1889 101),Z3211,Z4084⟩⟩,⟨⟨(R u65 Z130 65),Z1182,(R u106 Z2250 106),Z3656⟩,⟨(R u106 Z495 106),Z1519,Z2468,Z3918⟩,⟨Z684,(R u101 (R u65 Z1704 65) 101),(R u120 Z2842 120),Z4020⟩,⟨Z946,Z1958,Z3271,Z4111⟩⟩,⟨⟨Z177,(R u120 Z1224 120),Z2268,Z3733⟩,⟨Z519,Z1545,(R Z2641 u123 123),Z3938⟩,⟨Z781,Z1796,(R u121 Z2939 121),Z4041⟩,⟨Z989,(R u101 Z1999 101),Z3341,(R Z4141 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1066 85),Z2055,Z3508⟩,⟨Z333,(R (R Z1338 u92 92) u122 122),Z2387,Z3825⟩,⟨(R Z587 u44 44),Z1584,Z2683,(R Z3966 u79 79)⟩,⟨Z820,Z1848,(R u121 Z3132 121),Z4067⟩⟩,⟨⟨(R u1 Z101 1),(R u21 Z1142 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3602⟩,⟨(R u65 Z447 65),(R u85 Z1475 85),(R Z2430 u79 79),Z3895⟩,⟨(R Z617 u92 92),Z1635,(R u120 Z2795 120),Z3993⟩,⟨Z908,(R u101 Z1895 101),(R (R Z3234 u59 59) u61 61),Z4089⟩⟩,⟨⟨Z150,Z1199,Z2254,Z3663⟩,⟨(R u106 Z500 106),Z1530,(R (R Z2485 u110 110) u128 128),Z3923⟩,⟨Z718,(R Z1737 u42 42),Z2852,Z4025⟩,⟨Z968,(R u37 Z1969 37),Z3283,(R Z4125 u114 114)⟩⟩,⟨⟨Z183,(R u120 Z1228 120),(R (R Z2299 u41 41) u61 61),Z3758⟩,⟨Z531,Z1553,(R Z2646 u123 123),Z3943⟩,⟨Z785,Z1800,(R u121 Z2943 121),Z4047⟩,⟨(R Z1011 u28 28),Z2016,Z3390,(R Z4146 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1103 85),(R u121 (R u106 Z2093 106) 121),Z3515⟩,⟨Z372,Z1358,Z2391,Z3860⟩,⟨(R (R Z591 u28 28) u44 44),Z1597,Z2693,(R Z3971 u79 79)⟩,⟨(R Z824 u79 79),Z1859,(R u121 Z3144 121),Z4072⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1159 85),(R (R Z2196 u41 41) u59 59),Z3618⟩,⟨Z470,Z1496,(R Z2434 u79 79),Z3903⟩,⟨Z622,(R Z1656 u128 128),Z2824,Z4003⟩,⟨(R (R Z931 u81 81) u114 114),(R u37 Z1906 37),(R (R Z3259 u123 123) u128 128),Z4100⟩⟩,⟨⟨Z159,Z1216,(R u106 Z2260 106),Z3670⟩,⟨(R u106 Z504 106),Z1537,(R Z2564 u49 49),Z3927⟩,⟨(R Z722 u110 110),Z1765,(R u120 Z2897 120),Z4032⟩,⟨Z972,(R u37 Z1974 37),Z3323,Z4130⟩⟩,⟨⟨Z187,(R u121 Z1271 121),(R u101 Z2322 101),Z3764⟩,⟨Z546,Z1558,Z2651,Z3948⟩,⟨Z790,Z1812,(R u58 (R u57 Z2948 57) 58),Z4051⟩,⟨Z1018,(R Z2034 u56 56),Z3433,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4160,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1037 u92 92),(R u120 Z2047 120),Z3460⟩,⟨Z288,Z1288,Z2344,Z3791⟩,⟨(R Z559 u79 79),Z1563,Z2662,Z3954⟩,⟨Z796,Z1818,Z3052,(R Z4057 u114 114)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1109 85),(R u106 Z2152 106),Z3551⟩,⟨Z403,Z1384,Z2409,Z3868⟩,⟨Z604,(R Z1605 u79 79),(R u101 (R u85 Z2742 85) 101),(R Z3979 u79 79)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1869,(R (R (R Z3207 u110 110) u122 122) u128 128),Z4078⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1170 85),(R Z2220 u123 123),Z3649⟩,⟨(R u106 Z489 106),Z1514,(R Z2460 u44 44),Z3911⟩,⟨Z671,(R u101 (R u65 Z1692 65) 101),(R u120 Z2839 120),Z4017⟩,⟨Z943,(R u101 Z1937 101),Z3267,(R Z4106 u114 114)⟩⟩,⟨⟨Z174,(R u120 Z1221 120),(R u106 Z2265 106),Z3721⟩,⟨Z516,Z1542,Z2626,Z3933⟩,⟨Z777,Z1785,(R (R u120 Z2909 120) u128 128),Z4037⟩,⟨(R Z983 u81 81),(R u101 Z1996 101),Z3335,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 (R Z1059 u5 5) 21),Z2052,Z3496⟩,⟨Z300,Z1331,Z2383,Z3821⟩,⟨(R Z564 u79 79),Z1572,(R u120 Z2679 120),(R Z3963 u79 79)⟩,⟨Z816,(R Z1844 u44 44),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4063⟩⟩,⟨⟨(R u1 Z89 1),(R u21 Z1130 21),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3577⟩,⟨(R u1 Z411 1),(R (R Z1392 u92 92) u123 123),Z2416,Z3883⟩,⟨(R Z614 u92 92),Z1630,(R Z2777 u56 56),Z3985⟩,⟨Z897,(R u101 Z1890 101),Z3220,Z4086⟩⟩,⟨⟨Z139,Z1187,(R u106 Z2251 106),Z3658⟩,⟨Z497,Z1525,Z2479,(R Z3919 u79 79)⟩,⟨Z690,Z1712,Z2849,Z4021⟩,⟨Z956,(R u37 Z1959 37),Z3274,Z4112⟩⟩,⟨⟨Z178,Z1225,Z2269,Z3742⟩,⟨Z520,Z1546,(R Z2642 u123 123),Z3939⟩,⟨Z782,Z1797,(R u121 Z2940 121),(R Z4042 u114 114)⟩,⟨Z995,(R u101 Z2000 101),Z3352,(R Z4142 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u120 Z2056 120),Z3510⟩,⟨Z336,(R Z1339 u122 122),Z2388,Z3830⟩,⟨(R (R Z588 u28 28) u44 44),Z1586,(R u120 Z2690 120),(R Z3967 u79 79)⟩,⟨Z821,Z1853,(R u121 Z3137 121),Z4069⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1156 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3613⟩,⟨(R u65 Z449 65),(R u85 Z1478 85),(R Z2431 u79 79),Z3896⟩,⟨Z618,Z1646,(R Z2804 u114 114),Z3997⟩,⟨Z920,(R u101 Z1896 101),(R Z3236 u59 59),Z4090⟩⟩,⟨⟨Z155,(R Z1205 u56 56),Z2255,Z3665⟩,⟨(R u106 Z501 106),Z1532,(R Z2486 u128 128),Z3924⟩,⟨(R Z719 u110 110),(R u106 Z1749 106),Z2858,(R Z4026 u114 114)⟩,⟨Z969,(R u37 Z1970 37),Z3319,Z4126⟩⟩,⟨⟨Z184,Z1229,(R u101 Z2313 101),Z3760⟩,⟨Z532,Z1554,Z2647,Z3944⟩,⟨Z787,Z1801,(R u121 Z2944 121),Z4048⟩,⟨(R Z1013 u28 28),Z2022,Z3417,(R Z4147 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1104 85),(R u121 (R u106 Z2096 106) 121),Z3521⟩,⟨Z395,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2392,Z3861⟩,⟨Z595,(R Z1600 u79 79),(R Z2697 u114 114),(R Z3972 u79 79)⟩,⟨(R Z825 u79 79),Z1861,Z3158,Z4073⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1166 85),Z2203,Z3619⟩,⟨Z471,Z1500,Z2435,Z3905⟩,⟨Z654,(R (R Z1657 u92 92) u128 128),(R Z2829 u56 56),Z4006⟩,⟨(R (R Z932 u81 81) u114 114),(R u37 Z1907 37),(R (R Z3260 u123 123) u128 128),Z4101⟩⟩,⟨⟨Z160,(R u120 Z1217 120),(R u106 Z2261 106),Z3689⟩,⟨(R u106 Z505 106),Z1538,Z2594,Z3928⟩,⟨(R Z723 u110 110),Z1770,(R u120 Z2898 120),Z4033⟩,⟨Z979,(R u101 Z1985 101),Z3325,Z4131⟩⟩,⟨⟨Z189,(R u121 Z1274 121),(R Z2325 u110 110),Z3776⟩,⟨Z547,Z1559,Z2655,Z3949⟩,⟨Z791,Z1813,(R u58 (R u57 Z2950 57) 58),Z4052⟩,⟨Z1027,Z2042,Z3434,Z4153⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
