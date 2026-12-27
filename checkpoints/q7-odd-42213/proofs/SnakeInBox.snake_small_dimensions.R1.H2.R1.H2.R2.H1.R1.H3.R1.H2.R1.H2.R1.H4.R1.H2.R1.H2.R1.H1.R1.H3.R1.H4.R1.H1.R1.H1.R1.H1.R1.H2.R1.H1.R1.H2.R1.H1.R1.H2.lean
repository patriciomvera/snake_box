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
private def s2540566 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 123155772080156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351717) (lf 127008023109831) (lf 16980484301)) (node (node (lf 84122371432581) (lf 109963377180726) (lf 84122371432581) (lf 84122371432581)) (lf 12685025453) (lf 16040714439) (lf 140204511707358)) (node (node (lf 10182836931262867980292) (lf 16644923512) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 103366241058964) (lf 136903762043033) (lf 3178801)) (node (lf 32437673631771) (lf 69823216705567) (lf 15906660517) (lf 3342703))) (node (node (node (lf 9463472261) (lf 15435874334) (lf 9463472261) (lf 9463472261)) (lf 56627600613383) (lf 12101532530700077023240) (lf 131407143362735)) (node (node (lf 95118293082253) (lf 15772155968) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 14027448465) (lf 3187075)) (node (lf 12147925125) (lf 12819341499) (lf 1126021967331868826) (lf 3440961)) (node (lf 103914386186381) (lf 11806492703664705601584) (lf 1612345848116068390) (lf 3441023))) (node (node (node (lf 2617434119) (lf 16643981347) (lf 2617434119) (lf 2617434119)) (lf 1035923583082487942) (lf 1679555) (lf 1859763)) (node (node (lf 113811198713999) (lf 16644595832) (lf 113811198713999) (lf 113811198713999)) (lf 35737416572945) (lf 14430134419) (lf 3293455)) (node (lf 118207768879251) (lf 33538661785629) (lf 53332689936415) (lf 3162443)) (node (lf 18144022437905) (lf 565315) (lf 1908967) (lf 15771762704))) (node (node (node (lf 22541666164743) (lf 139649252048936) (lf 22541666164743) (lf 22541666164743)) (lf 1044928033423917192) (lf 15906480325) (lf 16980598971)) (node (node (lf 1543675923) (lf 15772336214) (lf 1543675923) (lf 1543675923)) (lf 12953460881) (lf 122610110881943) (lf 3490079)) (node (lf 1261025489527685128) (lf 139100905971869) (lf 1144036915530088654) (lf 3375457)) (node (lf 88521223381137) (lf 1630279) (lf 16712016041) (lf 126454038577176)))) (node (node (node (node (lf 1204359) (lf 138548935098396) (lf 1204359) (lf 1204359)) (lf 99517413531813) (lf 8486466157489772093634) (lf 69826438291503)) (node (node (lf 110511187370117) (lf 12214689846) (lf 110511187370117) (lf 110511187370117)) (lf 15906218149) (lf 8781650092566125265038) (lf 1148555359906676926)) (node (node (lf 99516339626131) (lf 17047576702) (lf 99516339626131) (lf 99516339626131)) (lf 170428463505430) (lf 16711885001) (lf 3424565)) (node (lf 120407060603027) (lf 106115691405495) (lf 15906414757) (lf 3375481))) (node (node (node (lf 10000375941) (lf 16912449566) (lf 10000375941) (lf 10000375941)) (lf 100617059377319) (lf 119311039013061) (lf 15906513073)) (node (node (lf 112711552966797) (lf 13422362691) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 15101206733) (lf 3260675)) (node (lf 30238247673875) (lf 16845889723) (lf 68725987057741) (lf 3547567)) (node (lf 846764701413228692) (lf 11806492703664571285536) (lf 128108608413863) (lf 85771570872336))) (node (node (node (lf 10134560903) (lf 100066832859176) (lf 10134560903) (lf 10134560903)) (lf 26940786647049) (lf 1794255) (lf 991285)) (node (node (lf 1187857) (lf 17047249022) (lf 1187857) (lf 1187857)) (lf 106114751783057) (lf 14497235092) (lf 3277079)) (node (lf 118209782145171) (lf 139101174472891) (lf 69825364418591) (lf 3342667)) (node (lf 53328528793617) (lf 1728707) (lf 16712016103) (lf 85772107743256))) (node (node (node (lf 22541666164741) (lf 13087703092) (lf 22541666164741) (lf 22541666164741)) (lf 10994736881380318609442) (lf 5436465223) (lf 2072701)) (node (node (lf 10403094675) (lf 126458870415456) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 972895731106496662) (lf 3227943)) (node (lf 119307817394327) (lf 9298010295745849426076) (lf 12987084341976450695200) (lf 3514795)) (node (lf 123705863938193) (lf 47833655336967) (lf 1941739) (lf 138548666662936)))) (node (node (node (node (lf 1089541) (lf 12080021534) (lf 1089541) (lf 1089541)) (lf 11342749829) (lf 8486466157489704943750) (lf 17114718439)) (node (node (lf 110512261243017) (lf 139650191573046) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 53331750363153) (lf 70927023808609)) (node (lf 99516339658901) (lf 100617327796375) (lf 136904298930329) (lf 3408183)) (node (lf 119859250946194) (lf 140200686117039) (lf 129757540286628) (lf 3506553))) (node (node (node (lf 13221666949) (lf 12214255651) (lf 13221666949) (lf 13221666949)) (lf 127005875314855) (lf 7969930299079227113608) (lf 1071986469257216176)) (node (node (lf 918828892453707908) (lf 15033172035) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226767) (lf 123709085524113) (lf 3449251)) (node (lf 47830836387863) (lf 35738222026781) (lf 1826911) (lf 3342661)) (node (lf 86441664369572614550798358) (lf 106115557105825) (lf 1044962122311188646) (lf 98965710602256))) (node (node (node (lf 11208351879) (lf 109962437656616) (lf 11208351879) (lf 11208351879)) (lf 10920940892388331929608) (lf 1679437) (lf 206716776947816)) (node (node (lf 114910844559501) (lf 13422649416) (lf 114910844559501) (lf 114910844559501)) (lf 97318390276241) (lf 1761367) (lf 3473689)) (node (lf 963870385950048390) (lf 106115557138605) (lf 140202833862871) (lf 3473751)) (node (lf 53328528777241) (lf 13758963909) (lf 128108608430249) (lf 98966247473176))) (node (node (node (lf 40134926016521) (lf 126455917625396) (lf 40134926016521) (lf 40134926016521)) (lf 1532079) (lf 6375989319) (lf 16980590780)) (node (node (lf 14161207443) (lf 138553498501216) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 14564384969) (lf 3457321)) (node (lf 119307817394313) (lf 69823350956091) (lf 123709958062288) (lf 3457383)) (node (lf 123708011454617) (lf 98531217785703672605851654) (lf 1941613) (lf 92369446043676)))) (node (node (node (node (lf 1409392645) (lf 1597470) (lf 1409392645) (lf 1409392645)) (lf 810742502202318980) (lf 57729796874249) (lf 17114718383)) (node (node (lf 1155085) (lf 117660629778496) (lf 1155085) (lf 1155085)) (lf 7449485359) (lf 14027448521) (lf 70926889590849)) (node (lf 12147957909) (lf 100617260679318) (lf 14967070931) (lf 3522871)) (node (lf 85837127663781805736280084) (lf 1144019871287689390) (lf 57731273252903) (lf 3391869))) (node (node (node (lf 1006706695) (lf 14362001443) (lf 1006706695) (lf 1006706695)) (lf 127005338427527) (lf 8560262142083443753096) (lf 2056419)) (node (node (lf 9961593105863934074886) (lf 1925187) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1450033) (lf 1761491) (lf 3383707)) (node (lf 47832447049751) (lf 68723839311925) (lf 53332690001999) (lf 3424585)) (node (lf 18144022470681) (lf 869299194305052832) (lf 66527500755017) (lf 13087408144))) (node (node (node (lf 13356032135) (lf 11275165736) (lf 13356032135) (lf 13356032135)) (lf 128104984289447) (lf 6241755205) (lf 16712007896)) (node (node (lf 7674638256168252850316) (lf 139651399532616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686289) (lf 188022327394326) (lf 3375389)) (node (lf 10330320810210796666888) (lf 139101174472877) (lf 1008928926708973774) (lf 3277149)) (node (lf 35736342700049) (lf 13490495621) (lf 16712016073) (lf 13087473688))) (node (node (node (lf 110510650499207) (lf 138550545711156) (lf 110510650499207) (lf 110510650499207)) (lf 3288703013) (lf 14027448519) (lf 1720445434923434078)) (node (node (lf 29138736029715) (lf 136354877866086) (lf 29138736029715) (lf 29138736029715)) (lf 103366241173668) (lf 136904298930391) (lf 3195179)) (node (lf 972861642219094152) (lf 35738356146207) (lf 1013431976446263456) (lf 3309933)) (node (lf 1008911880453062808) (lf 113812943986823) (lf 1941677) (lf 10469531676))))) (node (node (node (node (node (lf 1106053) (lf 126454307012636) (lf 1106053) (lf 1106053)) (lf 29140078370853) (lf 118211393151111) (lf 16980484269)) (node (node (lf 92918464454789) (lf 117659958689846) (lf 92918464454789) (lf 92918464454789)) (lf 15906250925) (lf 13893165199) (lf 140204511707326)) (node (node (lf 86321931657363) (lf 16912449643) (lf 86321931657363) (lf 86321931657363)) (lf 1499191) (lf 15101272265) (lf 3211569)) (node (lf 50029859676187) (lf 69823216672815) (lf 15906709701) (lf 3482023))) (node (node (node (lf 10000343173) (lf 876574) (lf 10000343173) (lf 10000343173)) (lf 56628540203047) (lf 12101532530700077006856) (lf 140203773255855)) (node (node (lf 112710479126669) (lf 136352327729216) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 123709085556937) (lf 3195139)) (node (lf 6641530511650192507012) (lf 12685107379) (lf 68725987057755) (lf 3473729)) (node (lf 103914654638229) (lf 11806492703664705601568) (lf 1612349146650951718) (lf 3506559))) (node (node (node (lf 4764917767) (lf 16912449571) (lf 4764917767) (lf 4764917767)) (lf 1035927981531652230) (lf 1794253) (lf 1728691)) (node (node (lf 113259362508934) (lf 16912449603) (lf 113259362508934) (lf 113259362508934)) (lf 11215841098488869093392) (lf 14698569875) (lf 3440913)) (node (lf 100615582834823) (lf 68723570810909) (lf 69825498701855) (lf 3244363)) (node (lf 35736342749209) (lf 581699) (lf 16712016103) (lf 136349106503696))) (node (node (node (lf 40133852209159) (lf 100067638165556) (lf 40133852209159) (lf 40133852209159)) (lf 1044931881915957384) (lf 13758931085) (lf 17114816731)) (node (node (lf 1812111379) (lf 136353804124246) (lf 1812111379) (lf 1812111379)) (lf 7084346957107568115856) (lf 119311441649815) (lf 3522847)) (node (lf 1261025489527668744) (lf 139100905906333) (lf 1843297) (lf 3408225)) (node (lf 106113677893785) (lf 47834058006599) (lf 15638012073) (lf 10201423896)))) (node (node (node (node (lf 1597575) (lf 139648446742556) (lf 1597575) (lf 1597575)) (lf 11611218085) (lf 7896134315035445444742) (lf 69826438094895)) (node (node (lf 110512261111941) (lf 15772074038) (lf 110512261111941) (lf 110512261111941)) (lf 12684992653) (lf 1712209) (lf 70927023841401)) (node (node (lf 10537312403) (lf 138555109113976) (lf 10537312403) (lf 10537312403)) (lf 170427993604118) (lf 14564270233) (lf 3506485)) (node (lf 120409073885339) (lf 140200686117051) (lf 129757943185604) (lf 3424633))) (node (node (node (lf 11074117765) (lf 17046683678) (lf 11074117765) (lf 11074117765)) (lf 96218610196615) (lf 128107668971721) (lf 15638077617)) (node (node (lf 774704907479523460) (lf 13423370312) (lf 774704907479523460) (lf 774704907479523460)) (lf 12819226791) (lf 123709085556881) (lf 3293443)) (node (lf 47830433718291) (lf 9224227824150620029082) (lf 53332555702301) (lf 3178821)) (node (lf 846764701413179532) (lf 106115691421873) (lf 131407143297191) (lf 9663922192))) (node (node (node (lf 11208302727) (lf 105564391079976) (lf 11208302727) (lf 11208302727)) (lf 10920688686960707141640) (lf 1925327) (lf 1024053)) (node (node (lf 82208726765350394861289480) (lf 117661166649416) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12953460911) (lf 118761350267028) (lf 3375385)) (node (lf 118209782145159) (lf 103916399665309) (lf 123710025195735) (lf 3178833)) (node (lf 53330676293663) (lf 1859779) (lf 15638257865) (lf 10200793112))) (node (node (node (lf 40133852209157) (lf 109963242962996) (lf 40133852209157) (lf 40133852209157)) (lf 1433773) (lf 6376005711) (lf 14020102025498287898684)) (node (node (lf 12013707411) (lf 15033262176) (lf 12013707411) (lf 12013707411)) (lf 12550856883) (lf 999917878962077846) (lf 3309863)) (node (lf 119307280507017) (lf 1564735) (lf 12987084341976450596896) (lf 3539297)) (node (lf 123708011454621) (lf 56629748359175) (lf 1958123) (lf 139648178307096)))) (node (node (node (node (lf 872488965) (lf 12214255646) (lf 872488965) (lf 872488965)) (lf 99517413499013) (lf 1646665) (lf 16040911055)) (node (node (lf 7379382255801213173892) (lf 12885450816) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719399) (lf 12396576851988690042896) (lf 70927023808577)) (node (lf 10537345173) (lf 105015642742935) (lf 9150593986187843141784) (lf 3424567)) (node (lf 1286173) (lf 140200551866551) (lf 129757942939812) (lf 3539321))) (node (node (node (lf 13221798021) (lf 12885426211) (lf 13221798021) (lf 13221798021)) (lf 127004935774343) (lf 8560226109437932765320) (lf 130857723101360)) (node (node (lf 1171471) (lf 15033983072) (lf 1171471) (lf 1171471)) (lf 16040583343) (lf 14027399313) (lf 3482023)) (node (lf 30238247673863) (lf 68723839311931) (lf 53332690034775) (lf 3227975)) (node (lf 86441664369572614550798350) (lf 869299194305052832) (lf 1071984270166769830) (lf 100065222246416))) (node (node (node (lf 13355835527) (lf 117659019165736) (lf 13355835527) (lf 13355835527)) (lf 10920940892388331913224) (lf 5436448837) (lf 16712007896)) (node (node (lf 6493974569610265067656) (lf 15772221512) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686313) (lf 52232641372183) (lf 3490073)) (node (lf 1253401) (lf 106115557138589) (lf 140202833862863) (lf 3490135)) (node (lf 35736342732817) (lf 13758963909) (lf 2040041) (lf 100065759117336))) (node (node (node (lf 40134926082057) (lf 12080472116) (lf 40134926082057) (lf 40134926082057)) (lf 1925295) (lf 7449731143) (lf 139105000063164)) (node (node (lf 7748434236364146507923) (lf 139653010145376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387141674136010772) (lf 16711885015) (lf 3506473)) (node (lf 720660063086346376) (lf 35738356211759) (lf 1013431976446263456) (lf 3506535)) (node (lf 123708011454609) (lf 98531217821735768159698950) (lf 1639370194860736556) (lf 98966515908636)))) (node (node (node (node (lf 2483200005) (lf 13422362654) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 12101532530700077023300) (lf 16040714415)) (node (node (lf 9887797121270329483268) (lf 123158187999296) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243495) (lf 114912858284177) (lf 70926889394241)) (node (lf 99516339626117) (lf 104465886920854) (lf 16846151899) (lf 3350935)) (node (lf 85837127663781805736230924) (lf 1144019321196298414) (lf 61029808136231) (lf 3416479))) (node (node (node (lf 1543577607) (lf 15033172003) (lf 1543577607) (lf 1543577607)) (lf 127005875298439) (lf 647245) (lf 2056403)) (node (node (lf 9961593105864873598982) (lf 1597547) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 35737416622121) (lf 1794259) (lf 3490055)) (node (lf 47832446984199) (lf 35738221912093) (lf 69825498701911) (lf 3457353)) (node (lf 18144022470673) (lf 106115624206496) (lf 66527500754985) (lf 109960827043856))) (node (node (node (lf 7305658333200028598407) (lf 15771959336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 792726454291169416) (lf 14027432133) (lf 16712007896)) (node (node (lf 7674638256168252850312) (lf 123159664394326) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751733905) (lf 1540282755446259734) (lf 3391773)) (node (lf 10330320810210796666888) (lf 139101174472861) (lf 1144037465621479638) (lf 3293533)) (node (lf 53328528744465) (lf 1679557) (lf 16712016041) (lf 109961363914776))) (node (node (node (lf 92919001325703) (lf 139650057355316) (lf 92919001325703) (lf 92919001325703)) (lf 4094042157) (lf 14966989007) (lf 1720445434923434046)) (node (node (lf 15944596496389) (lf 138553901154406) (lf 15944596496389) (lf 15944596496389)) (lf 103366241173652) (lf 123709622509721) (lf 3244331)) (node (lf 972865490711134344) (lf 69823350956079) (lf 123709555343520) (lf 3244399)) (node (lf 1008911880453030032) (lf 127008023060679) (lf 16980484301) (lf 13087506460))))) (node (node (node (node (node (lf 1204357) (lf 15771861020) (lf 1204357) (lf 1204357)) (lf 29139809902597) (lf 127007486173319) (lf 1957999)) (node (node (lf 110510650499205) (lf 123157516910646) (lf 110510650499205) (lf 110510650499205)) (lf 12684992677) (lf 16040845519) (lf 140204511576254)) (node (node (lf 99516071190675) (lf 16913358972) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973036613654) (lf 16711950553) (lf 3375413)) (node (lf 10404369013426366930962) (lf 69823216672799) (lf 15906709669) (lf 3309941))) (node (node (node (lf 11074084997) (lf 1925150) (lf 11074084997) (lf 11074084997)) (lf 88858040197222780681601030) (lf 114912455614661) (lf 9372022478413690945710)) (node (node (lf 112711552868493) (lf 138551351017536) (lf 112711552868493) (lf 112711552868493)) (lf 12819243183) (lf 14027432137) (lf 3227907)) (node (lf 1237015) (lf 12685107355) (lf 53332555816989) (lf 3506497)) (node (lf 103914386137229) (lf 96718788228421268288176160) (lf 131407277777095) (lf 3539327))) (node (node (node (lf 79187223900077411688054791) (lf 17046683683) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1384489) (lf 1925325) (lf 137454121795762)) (node (node (lf 927837190414786694) (lf 16913031292) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751783081) (lf 14564237461) (lf 3457297)) (node (lf 118207768879239) (lf 106115557187765) (lf 69825364451415) (lf 3260747)) (node (lf 53328528793625) (lf 1614019) (lf 15638257865) (lf 138548129792016))) (node (node (node (lf 40134925950983) (lf 105565196386356) (lf 40134925950983) (lf 40134925950983)) (lf 1044931881915941000) (lf 15906480269) (lf 17114816699)) (node (node (lf 1812127763) (lf 138552827412566) (lf 1812127763) (lf 1812127763)) (lf 12282405043) (lf 999917878962176198) (lf 3178789)) (node (lf 88520954929301) (lf 7084401006900703232156) (lf 12987084341976450695248) (lf 3440993)) (node (lf 123705863938201) (lf 56630151028807) (lf 893035) (lf 15771828248)))) (node (node (node (node (lf 1597587) (lf 286750) (lf 1597587) (lf 1597587)) (lf 99517145063557) (lf 8486430125394151096454) (lf 13503516619794991923246)) (node (node (lf 92919001391241) (lf 136351656640566) (lf 92919001391241) (lf 92919001391241)) (lf 15906349229) (lf 53331750412361) (lf 70927023841377)) (node (node (lf 12147925139) (lf 139654620758136) (lf 12147925139) (lf 12147925139)) (lf 1396149973036613654) (lf 16711884953) (lf 3522869)) (node (lf 102265051635858) (lf 106115691372719) (lf 129757943185572) (lf 3449251))) (node (node (node (lf 13221601413) (lf 11274616867) (lf 13221601413) (lf 13221601413)) (lf 127005338443943) (lf 119311039013001) (lf 130857723298000)) (node (node (lf 918828891648401540) (lf 14362001475) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745419407) (lf 14027432081) (lf 3326211)) (node (lf 17044108140551) (lf 1548349) (lf 68725987057693) (lf 3227973)) (node (lf 52228882882575) (lf 106115691421857) (lf 1071984270166999238) (lf 9663963152))) (node (node (node (lf 13355786375) (lf 11274838056) (lf 13355786375) (lf 13355786375)) (lf 10920940892388331929636) (lf 1794243) (lf 204517485248564)) (node (node (lf 82209907356971112272592904) (lf 123158724870216) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879702673) (lf 14094467220) (lf 3408153)) (node (lf 819738705199775878) (lf 139100906021045) (lf 140202833862875) (lf 3359063)) (node (lf 18143888220177) (lf 1613893) (lf 15638257833) (lf 10200834072))) (node (node (node (lf 22541666230281) (lf 117659824472116) (lf 22541666230281) (lf 22541666230281)) (lf 1532077) (lf 7449747535) (lf 16980590828)) (node (node (lf 10403111059) (lf 15772418144) (lf 10403111059) (lf 10403111059)) (lf 12282388627) (lf 999917328870719638) (lf 3375401)) (node (lf 88520954912905) (lf 35738356244535) (lf 12987084341976316379168) (lf 3359079)) (node (lf 106113677861009) (lf 56630687948871) (lf 1925347) (lf 10469228572)))) (node (node (node (node (lf 1409359877) (lf 12885426206) (lf 1409359877) (lf 1409359877)) (lf 12148121765) (lf 57729796874311) (lf 16040911023)) (node (node (lf 7379454313395251101828) (lf 13087801408) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228259887) (lf 12396644407632502292496) (lf 70927023611969)) (node (lf 99516071190661) (lf 104465887019174) (lf 1794139) (lf 3473719)) (node (lf 51131384569877) (lf 140200551833775) (lf 1892455) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 1597475) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059360903) (lf 8560262138234951729288) (lf 130857454665904)) (node (node (lf 17043571204103) (lf 15435874371) (lf 17043571204103) (lf 17043571204103)) (lf 16040452239) (lf 15101206673) (lf 3514795)) (node (lf 47830433718279) (lf 35738221977645) (lf 69825498701915) (lf 3293511)) (node (lf 86441664369572614550765582) (lf 106115624304816) (lf 1071983720075411622) (lf 105562780467216))) (node (node (node (lf 11208417415) (lf 123156577386536) (lf 11208417415) (lf 11208417415)) (lf 97318121824421) (lf 6241787981) (lf 2040040)) (node (node (lf 7674566190327676371080) (lf 136352864600136) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766673) (lf 188022797295686) (lf 3522841)) (node (lf 18143619768341) (lf 139101174472885) (lf 140202699612375) (lf 3539287)) (node (lf 53328528777233) (lf 1646789) (lf 1908937) (lf 105563317338136))) (node (node (node (lf 84122371432583) (lf 15772057652) (lf 84122371432583) (lf 84122371432583)) (lf 128655344124076) (lf 5302181903) (lf 16980476092)) (node (node (lf 1220629) (lf 15435915366) (lf 1220629) (lf 1220629)) (lf 103915996995749) (lf 14564384921) (lf 3522857)) (node (lf 7969714099905612644488) (lf 35738356211743) (lf 123709958062240) (lf 3539303)) (node (lf 864779649611399312) (lf 118211393167559) (lf 2072813) (lf 100066027552796)))) (node (node (node (node (lf 4630683653) (lf 14362001438) (lf 4630683653) (lf 4630683653)) (lf 56628003282983) (lf 12101424440460528091144) (lf 140203773452495)) (node (node (lf 86321394720901) (lf 126456722931776) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 15101206735) (lf 70926620958785)) (node (lf 10537312389) (lf 855784546461073558) (lf 14967070875) (lf 3375425)) (node (lf 103914654638235) (lf 1581121) (lf 1612349146718330950) (lf 3359103))) (node (node (node (lf 2617319431) (lf 15435874339) (lf 2617319431) (lf 2617319431)) (lf 819750800968704134) (lf 12175328519692063703106) (lf 2056371)) (node (node (lf 96216999387271) (lf 1925315) (lf 96216999387271) (lf 96216999387271)) (lf 35737416605737) (lf 1728659) (lf 3178765)) (node (lf 84023517546408279781031942) (lf 68723839311917) (lf 53332690001951) (lf 3490121)) (node (lf 35736342749213) (lf 106115489988768) (lf 57731273269289) (lf 117657408552976))) (node (node (node (lf 1122313) (lf 136350717116456) (lf 1122313) (lf 1122313)) (lf 1044931881915957412) (lf 15906513101) (lf 17114833147)) (node (node (lf 7674638256168252833928) (lf 126458199326806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460905) (lf 1540282755446259734) (lf 3440925)) (node (lf 1261025489527685140) (lf 103915996946589) (lf 1144037465621479630) (lf 3342685)) (node (lf 53330676293657) (lf 13758931077) (lf 15638012073) (lf 117657945423896))) (node (node (node (lf 110511187370119) (lf 105565330604086) (lf 110511187370119) (lf 110511187370119)) (lf 7315267629) (lf 16040730831) (lf 1720445434923302974)) (node (node (lf 29139004497941) (lf 139653412798566) (lf 29139004497941) (lf 29139004497941)) (lf 99517749035156) (lf 136903762043081) (lf 3309867)) (node (lf 972865490711117960) (lf 69823350956063) (lf 1892579) (lf 3285391)) (node (lf 303139) (lf 118210990497927) (lf 16980484269) (lf 109961632350236))))) (node (node (node (node (node (lf 1597573) (lf 136349911810076) (lf 1597573) (lf 1597573)) (lf 10773132750418740527108) (lf 127008023044231) (lf 69826438291535)) (node (node (lf 92919001325701) (lf 126456051843126) (lf 92919001325701) (lf 92919001325701)) (lf 11611185293) (lf 16040714383) (lf 140203706269886)) (node (node (lf 10268876947) (lf 17046683755) (lf 10268876947) (lf 10268876947)) (lf 170428463505446) (lf 15101272217) (lf 3391797)) (node (lf 10404369013426501148690) (lf 69823216607263) (lf 15637979301) (lf 3252619))) (node (node (node (lf 13221568645) (lf 16643981342) (lf 13221568645) (lf 13221568645)) (lf 88859811084653856798556166) (lf 119310502125765) (lf 16040960209)) (node (node (lf 112710479093893) (lf 139650862661696) (lf 112710479093893) (lf 112710479093893)) (lf 11879702671) (lf 114912724066449) (lf 3252619)) (node (lf 17044108140563) (lf 16845873339) (lf 68725718605853) (lf 3522881)) (node (lf 720662262378037388) (lf 11806492703664705503264) (lf 131407277777063) (lf 83572547584016))) (node (node (node (lf 9597689991) (lf 98967321215016) (lf 9597689991) (lf 9597689991)) (lf 57727112241161) (lf 1695939) (lf 1024121)) (node (node (lf 113261375774854) (lf 17046683715) (lf 113261375774854) (lf 113261375774854)) (lf 11879702697) (lf 14497235140) (lf 3277077)) (node (lf 118209782161559) (lf 106115557187741) (lf 52232909938719) (lf 3293515)) (node (lf 35736342749201) (lf 1630403) (lf 15638257833) (lf 139647641436176))) (node (node (node (lf 13745036271621) (lf 12080144436) (lf 13745036271621) (lf 13745036271621)) (lf 385069) (lf 1062963875027648652) (lf 16846119099)) (node (node (lf 10134659219) (lf 139652339056726) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 999917878962176150) (lf 3326245)) (node (lf 88520954929289) (lf 9298023808194401632412) (lf 12986944728738600452128) (lf 3490145)) (node (lf 106113677893777) (lf 56630687899719) (lf 909419) (lf 136349643374616)))) (node (node (node (node (lf 106662426886276) (lf 11274616862) (lf 106662426886276) (lf 106662426886276)) (lf 12148088997) (lf 8486466154191170060422) (lf 13503584176538449985582)) (node (node (lf 110512261177481) (lf 138550679928886) (lf 110512261177481) (lf 110512261177481)) (lf 15906218125) (lf 53331750395977) (lf 70927023841345)) (node (node (lf 86321931657349) (lf 139654889193596) (lf 86321931657349) (lf 86321931657349)) (lf 1396149973036613654) (lf 123709622395033) (lf 3359031)) (node (lf 119859250954395) (lf 140200686117047) (lf 127558517031076) (lf 3473785))) (node (node (node (lf 11074183301) (lf 12080021539) (lf 11074183301) (lf 11074183301)) (lf 100616656707719) (lf 8560262142083443769540) (lf 130857723297968)) (node (node (lf 918828892453732493) (lf 14362894422) (lf 918828892453732493) (lf 918828892453732493)) (lf 16040452263) (lf 15101206729) (lf 3350935)) (node (lf 30238650343447) (lf 35738222026805) (lf 12839492372788972978204) (lf 3293509)) (node (lf 86441664234464075638292494) (lf 106115691323553) (lf 1071984270166999206) (lf 92368640737296))) (node (node (node (lf 10134610055) (lf 13087604776) (lf 10134610055) (lf 10134610055)) (lf 10920940888539839889416) (lf 1053962173398220994) (lf 2039929)) (node (node (lf 82209907429036952849055752) (lf 126457259802696) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751766697) (lf 14497120404) (lf 3424537)) (node (lf 963853893275631750) (lf 139100906021021) (lf 123710025162959) (lf 3424599)) (node (lf 35736342732825) (lf 1459208065340948484) (lf 136904835915945) (lf 92369177608216))) (node (node (node (lf 40133852274697) (lf 123157382692916) (lf 40133852274697) (lf 40133852274697)) (lf 1925293) (lf 5436465167) (lf 139105000063164)) (node (node (lf 12013723795) (lf 136354475212896) (lf 12013723795) (lf 12013723795)) (lf 12550824083) (lf 15101272279) (lf 3424553)) (node (lf 119307817394325) (lf 35738356244511) (lf 123710025179297) (lf 3424615)) (node (lf 123705863905425) (lf 56630687883271) (lf 2056427) (lf 10469269532)))) (node (node (node (node (lf 4630585349) (lf 548894) (lf 4630585349) (lf 4630585349)) (lf 12148056197) (lf 44535120453641) (lf 17114718415)) (node (node (lf 7379454317793297612932) (lf 109964048269376) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3288719375) (lf 123709085573321) (lf 70926889590881)) (node (lf 10268876933) (lf 104465887019158) (lf 6241869851) (lf 3506487)) (node (lf 85835946946058649289785356) (lf 864796144299327662) (lf 61029942616103) (lf 3219847))) (node (node (node (lf 1105927) (lf 13422362659) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 8560262142083443769480) (lf 129757943038128)) (node (node (lf 25840603766799) (lf 15436636262) (lf 25840603766799) (lf 25840603766799)) (lf 8781505959783715618958) (lf 8265082710607389065360) (lf 3547567)) (node (lf 47832447000599) (lf 35738221977629) (lf 53332690034719) (lf 3375433)) (node (lf 1318945) (lf 106115624304800) (lf 1908841) (lf 9664225296))) (node (node (node (lf 13355901063) (lf 126455112319016) (lf 13355901063) (lf 13355901063)) (lf 97318121824393) (lf 5436448781) (lf 2040024)) (node (node (lf 7674638247921714299016) (lf 138551887888456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953460909) (lf 188022797295638) (lf 3326235)) (node (lf 13745439023113) (lf 106115557073053) (lf 140202699579599) (lf 3178845)) (node (lf 53330676293661) (lf 13490495621) (lf 1908905) (lf 10201096216))) (node (node (node (lf 92918464454791) (lf 136351522422836) (lf 92918464454791) (lf 92918464454791)) (lf 1417261) (lf 7449862223) (lf 2089087)) (node (node (lf 15944596496403) (lf 15772467302) (lf 15944596496403) (lf 15944596496403)) (lf 103915996881045) (lf 123709622509769) (lf 3162411)) (node (lf 972865490711134356) (lf 69823350956087) (lf 123709957996704) (lf 3178861)) (node (lf 1008894837687255184) (lf 127007486189767) (lf 1941709) (lf 105563585773596)))) (node (node (node (node (lf 4630814725) (lf 15033171998) (lf 4630814725) (lf 4630814725)) (lf 56628540153895) (lf 12101532526851584983048) (lf 140203773452463)) (node (node (lf 112709673787525) (lf 12885778496) (lf 112709673787525) (lf 112709673787525)) (lf 4228243471) (lf 123709085573265) (lf 3162371)) (node (lf 12147990677) (lf 4228358203) (lf 16846119067) (lf 3408193)) (node (lf 86322065875085) (lf 11806208975238779502624) (lf 1612349146718330918) (lf 3383707))) (node (node (node (lf 4764852231) (lf 1925155) (lf 4764852231) (lf 4764852231)) (lf 1035927981531660455) (lf 1695949) (lf 1859795)) (node (node (lf 113809185431687) (lf 16643981379) (lf 113809185431687) (lf 113809185431687)) (lf 35737416605713) (lf 14698602707) (lf 3211535)) (node (lf 100615582834835) (lf 68723839311901) (lf 69825498701903) (lf 3539273)) (node (lf 53328528793629) (lf 1597507) (lf 66527500509225) (lf 123154966773776))) (node (node (node (lf 13745036271623) (lf 138549740404776) (lf 13745036271623) (lf 13745036271623)) (lf 8560081976655523119240) (lf 14027432077) (lf 16980599003)) (node (node (lf 1204243) (lf 14362173526) (lf 1204243) (lf 1204243)) (lf 11879653521) (lf 122610110881991) (lf 3522845)) (node (lf 1261021641035644936) (lf 139100905971885) (lf 1144037465621446862) (lf 3318163)) (node (lf 53330676293649) (lf 1613957) (lf 16712016073) (lf 123155503644696))) (node (node (node (lf 110512261111943) (lf 12214362166) (lf 110512261111943) (lf 110512261111943)) (lf 11879686309) (lf 14966972615) (lf 14093889002892771967038)) (node (node (lf 29138736029701) (lf 16643981419) (lf 29138736029701) (lf 29138736029701)) (lf 846776247694688404) (lf 119311441666201) (lf 3326251)) (node (lf 17044376608787) (lf 69823216705591) (lf 15906660549) (lf 3309935)) (node (lf 319523) (lf 127007083520135) (lf 15906480301) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24460de83750745 0x19ca489c3e709a9 0x1e343b24915865a 0x24662b489178d9e) (w 0x46c109835d0601 0x246e17283168427 0x247608d820d0601 0x9d248fc3850cf9)) (q (w 0x136a1c5c38b0722 0x58436586b90e9a 0x2b2491c53d1243 0x14f426d446388c6) (w 0x249e1a982fa924b 0x1d32494c55709c9 0x24b639b892b8f3e 0xf9c2de841f09b6))) (q (q (w 0x1acc3b885a0925f 0x87c26d86b38ea2 0x1c3a498c3e70b7a 0x24d636589338f3e) (w 0x24e60ae89378612 0x16ba3ccc79b0f31 0x4dc0ae493b8c82 0x2c405f80d6927b)) (q (w 0x18ec34040bf889e 0x25062fa866c927f 0x3a40c649438cbe 0x6ac192819081d3) (w 0x24ac365418d834e 0x5844a2c4d70323 0x1e8433e494780de 0x1322358c74f0d62)))) (q (q (q (w 0x252e33689498c76 0x19b24a6c1390611 0x1e7c3ce494f8cba 0x254e09c84d892a3) (w 0x15244aac6b109ad 0xf5c26549578272 0x4c449249598242 0x256e2fa8878924b)) (q (w 0x225a4aec3550cdd 0x23524afc8a30a12 0x1f6a4b0c50d0a16 0x258e4b087e70a12) (w 0x25961ea820f0b25 0x21aa36dc79b0db5 0x197433849678a16 0x25ae08c84c892d3))) (q (q (w 0x229c4b6c5f5129d 0x25b442f496f914a 0xd544b4497190c2 0x25d63cf876092e7) (w 0x25e62b589778f3a 0x19f24bdc69d0ad5 0xd7c338497d8d26 0x1e34384497f8cba)) (q (w 0x1dc43c187508e13 0x260e2fa858a9303 0x142c44b498587aa 0x26262ee858a930f) (w 0x13544bac9750e99 0x1d9e3b487669317 0x263e2b5898d8e4a 0x1e8a4c8c3fb09d1))))) (q (q (q (q (w 0xf4426349938d6a 0x265e32e866e932b 0x19f24ccc50b1101 0x1e7c38e499b86ee) (w 0x267e499871c933b 0x9d24d0c1190fe5 0xf4426749a3859e 0x269616e83bc87a3)) (q (w 0x19d24d3c11910d5 0x18f433749a98bea 0x26b608c887a9357 0x10f437e875f0e8d) (w 0x195c46a49af84d2 0x26ce11783189363 0x26d608682e905f5 0xc024dbc2dd0769))) (q (q (w 0xd5433849b98412 0x9a435786fe9377 0x26f625c84c88dff 0x9d24dfc22f0635) (w 0x44c4d049c18cc2 0x15ac4c683a69343 0x271613f82749387 0x3a4e3c79b0e0d)) (q (w 0x17ec33a48c19182 0x272e176800e9393 0x47c4e6c36105f5 0x2746114831a939f) (w 0x1e721c9c39304e9 0x26761d3879d933a 0x274e43781f110c9 0x27560f281e31135)))) (q (q (q (w 0x1c843c5c78d0f15 0x1db63cf876c93af 0xc624ecc5f50c59 0x17d431749db8c86) (w 0x1bf637e826893bb 0xc624efc4810c49 0x272e11883ff1396 0x135a4f0c20f04bd)) (q (w 0x1d843a6c6b90e9a 0x5f24f2c56b13c7 0x3a4f3c1e30222 0xb944e648199032) (w 0x279629d89e4939b 0x27a62f182dd04c5 0x27ae0f1835b0779 0x132a4f6c99f0745))) (q (q (w 0x267c18249ef87be 0x27c61bb8306860b 0x27b61bb89ed060d 0x27ce377878d0e41) (w 0x1c6426e86b70ea9 0x27de1ea858e93eb 0x194a4fcc6670c89 0x72c3e549fb8a12)) (q (w 0x27fe3c6874e93fb 0xdf41d34a018f42 0x1ce2502c1cb1407 0x1d963b287398f1a) (w 0x28262b58a078842 0x1c4a505c65d0d01 0xc1c389c7a10f1a 0x4e43e54a0d8cfa)))))) (q (q (q (q (q (w 0x284603887a6941f 0x437d87870d49 0x28561af82749427 0x2852377c78d0ddd) (w 0x285e17d8a15869a 0x195250cc2e505f9 0x14ec26a45a98b52 0x2876300858a9437)) (q (w 0x35250fc377074d 0xd8c13a4a218146 0x25dc33e434f869e 0x288e1be85430ad6) (w 0x3ca356c6af0d59 0x1e543a046af85d2 0x191235ec43d0d7a 0x1d4a512c66705d6))) (q (q (w 0x28a638b8a278ed2 0xeda515c2eb04e9 0x1c5c1834a2d8712 0xe8a35ac7530d6a) (w 0x28be2b48753931a 0x162a4c5c98b0ad1 0x17fc2274a318bee 0xf1c31a862f08f2)) (q (w 0x18d4141862c9467 0x28de4ba8568946b 0x9d251cc4f30ca5 0x28a41854a3b8cca) (w 0x28fe23c8634947b 0x1cf2491c1311245 0x1adc36a473d8ed2 0x290609281608dab)))) (q (q (q (w 0x1a9635386a50001 0x1a9e15582a30769 0x58a521c4b70c59 0x1b40b049199232) (w 0x291e25f89f8948b 0xc5a524c48b0c61 0xbe2525c2371456 0x1adc37a4a4d85ca)) (q (w 0x1c6635b87188deb 0x8b413a4a4f860e 0x1ade35b870c94a3 0x2932386ca1304d1) (w 0xf342c74a13842a 0xbbc3224a538402 0x1bec13442ef8cca 0x2956039841e8df7))) (q (q (w 0x9d23a1c7430879 0xd2c13a4a57868a 0x17d42c64a5986ba 0x1c1c3cd86cc94b7) (w 0x1e6e14282188e0f 0x1cea52ec28505f5 0x297e368873b8f06 0x1eba530c09d0355)) (q (w 0x15b2531c07300de 0x299e0b18a65922e 0xc32534c6030b19 0x7443fb4a6b825e) (w 0x24d40b04a6d83ba 0x1a8434f800094df 0x1a861c28a6a8d3f 0x1bc2538ca3d09b1))))) (q (q (q (q (w 0x29ce36886f18f06 0x15a253ac19109b1 0x49426d4a7783a2 0x28ee2f78a3a94f3) (w 0x248a53dc13302c1 0x1e343674923838a 0x57253ec7210d9f 0xdd41864a7f81ea)) (q (w 0x14ec51b8a1a9503 0x2a1632e86829507 0x58a543c1311025 0xf7c2c74a8980d6) (w 0x2a362c486309517 0x58a547c07302c1 0x1c3c1854a9181fe 0x25d42b546b98d72))) (q (q (w 0xf7c2674a9389b6 0x2a5e07a84cc952b 0x2a6625e82ed0c89 0x196254dc98d0ad9) (w 0x1e7c3764a9d8a1a 0xe144ab470f8e1e 0x255e25c84e68f3f 0x1e843c6874f1435)) (q (w 0x2a7e15680d28e9f 0xea2062c2ad0189 0x28a426c4aa18582 0xd4452b4a29861e) (w 0xc1618283a694af 0x132a551c5050ca5 0xdf433e4aa58972 0x11743174aa78a92)))) (q (q (q (w 0x29bc5354aa98c6a 0xab40634a6b825e 0x2ab653981629557 0x136a557c07304a1) (w 0x1952558c3e70a92 0xb541c54ab38ba6 0x195a55ac3b7077a 0x6440ad44f989f2)) (q (w 0xb2c1dd4ab19562 0x2ae62828656956f 0x264e36989930cf9 0xe6255dc5c90ca9) (w 0x53a55ec26b04da 0x9d255fc0050006 0x153c2724ac18c3e 0x12fc2a584e49587))) (q (q (w 0x52426084e8958b 0x2b260a488c0958f 0x2b2e1de827f0601 0x2b361c785510d09) (w 0x2b3e039806d0f75 0x2b461aa890514ad 0xd1e1a3835704e9 0xef21abc2d704e9)) (q (w 0x16418c4ad385ae 0x18244d74ad580ae 0x12bc21c4ad78c0e 0x2b6e2e4865a95b3) (w 0x16ba496c92d083d 0xaac1204add8afa 0x2b7e32189db062e 0xbf2570c04b02f5))))))) (q (q (q (q (q (q (w 0x2b8e08a817d004a 0xeec1de838d068d 0x9d41a38a2c95cb 0x28b657282d70596) (w 0x2b4a573c2cb14ad 0x128c2bd4ad386a2 0x1dc63c1877095d3 0x15e2575c49d0af1)) (q (w 0x902576c49d0a9e 0xc5418b82a30286 0x2d405b870c95df 0x6c40da818102fe) (w 0xf842da40b78376 0x19f2386c6050377 0x169c18a4af186d6 0x20a22d3c38f0d06))) (q (q (w 0x2bce472890f0a92 0xbea57ac2a30775 0xe341ab4af78c7a 0xd5e1db83bd0712) (w 0x2be610d83e10b61 0x9d257dc2370629 0x280426b4afd8712 0x2c061c7831495ff)) (q (w 0xc02581c4ef12ad 0x233a582c023004a 0x19ba583c5bf0b76 0xa944e24b098bea) (w 0x2c2e02685b0938b 0x132a565c3511595 0xe2c55b4b0d8232 0x2c4632082f8961f)))) (q (q (q (w 0xbf2589c6110d01 0x12e45864b158c82 0x2c661548682962f 0x2c6e2ea84af0c69) (w 0x258ec4650161 0x17042d846ad8d5a 0x1c42114b1f8afa 0xe3457a83149643)) (q (w 0x2c9611d83189647 0xef41dd838d14ad 0x28a61f38a28964f 0xe4a594c3210731) (w 0x85c17e4393872a 0x2cb615783149657 0x2cbe32e83950d06 0xb9448d82ab0631))) (q (q (w 0x2ca648d8b291663 0x139a52eca5d05f9 0xc0a84b338aa2 0x1ca43934b35800a) (w 0x2cde1c9891a8e4f 0x2a9a59cc3e70b41 0x1a3c59dc54915fe 0xb9459482fa967b)) (q (w 0x2cfe14486749653 0x28525a0c38f1235 0x1a0a5a1c2e5165e 0xf542654b459476) (w 0x12c02880d2968f 0x2d2e02a83149693 0x2ada3b7c78d0edd 0xd641a48275071a))))) (q (q (q (q (w 0xd641a482748f1b 0x9ac1388368956f 0x2d3e31e8682969b 0x132a5a8c57d0b59) (w 0x1ca43714b53804e 0x1a1430c8a3a8dc7 0x17d44a54b558d0e 0x26725abc1190a0e)) (q (w 0x223a4cecaa706fa 0xd5a5acc8290272 0x1642573cb2715ce 0x2d6e3368b278c72) (w 0x2d7617282e902a1 0x118a5afc5490cf9 0x144555402d805a 0x31602880c488c7))) (q (q (w 0x1042312c5eb0c49 0xf1c2044411878e 0x10361e3840c8813 0x103a205c3c70815) (w 0x17ac4ef440f878e 0x2aae27a8b1693bf 0x17ca493c111124d 0x7fc11245f38bca)) (q (w 0x89e0ff8226844b 0xfca1e7c3c1079d 0xf0c1f843f38786 0x183e2f3860e87e3) (w 0x81a306c5e70c19 0x4e4540420783fa 0x28ce1378a32962f 0x288a4e5c3c71395)))) (q (q (q (w 0x1a3c4f64a238d2a 0x2b5e2f38ad696c3 0x205fc00b017d 0x1a8c00046ab8d56) (w 0x635480008d47 0x9a2022c6bb0089 0x1be413446a98dee 0x1aee3a0843c84d3)) (q (w 0x10f237bc7450879 0x1d2421e46f98e8e 0x19363c2864c887b 0x1b4a362c7830d89) (w 0x1da437046d38ed2 0x1163b480448dc3 0x1aa236fc7290dbd 0x1e5435d46a98f2a))) (q (q (w 0x1a8e3cb86a28d77 0x1ba2134c79704d1 0x1e1c39646e98f0e 0x1cb63c387328e53) (w 0x1bda000c77d0001 0x1d7c36046f78efa 0x1cbe3af872e8d83 0x1d6a399c75f0e69)) (q (w 0x1d7c35547358ebe 0x1be63af86f88d57 0x1b5a373c71b0dcd 0x22f400746d78e36) (w 0x111e223800e8e37 0x3a1e4c3c9001d 0x20d400743c5878a 0x1d1645d800e8e83)))))) (q (q (q (q (q (w 0x3a1dfc3bf001d 0xf2c00743c7878e 0x1106220800e8797 0x3a226c44d001d) (w 0x22ac0074747909e 0x1d6e44a800e8e93 0x3a3afc8c5001d 0x22bc00747699192)) (q (w 0x1e0e45b800e8efb 0x3a3c2c7d9001d 0x21a400747879166 0x1e5e3dc800e8f2b) (w 0x113a007c7fb001d 0x1c227400d801a 0x2e005844e800f 0xc6a227c68f154d))) (q (q (w 0x72c51147b99496 0x1fee347899c8fb3 0x10e205fc003017d 0x12bc41ac5d507aa) (w 0x2c00688c0909f 0x10e2434c901000e 0x22562ea84af07b2 0x22ae0a1813f0789)) (q (w 0x22be0a1813f1181 0x16c2459c3751299 0x1c6418448b78462 0x1e7a45ec7a51177) (w 0x17e41b348c58d16 0xc0417e858d05ce 0x23262eb820f162a 0x26762fb84a90c59)))) (q (q (q (w 0x288e2a685530015 0xbea525c3851299 0x18f43328a5d06ce 0x83c17482fc96c7) (w 0x2d9e1c9831696cb 0x21c25b4c9d70745 0x18ba5b5c86b07ce 0xe5a5b6c5cd0c22)) (q (w 0x197450586850566 0x2dbe10682fc872f 0x1a4c4874b7185ca 0x8bc1e44b738d32) (w 0x12742b849db93b6 0xf125bbc55316eb 0x133c4b58b79897a 0x2df6097882696f7))) (q (q (w 0xedc16482d515f9 0xe341dd4afd877a 0x2bf455b82c916ff 0x2d265a4831895fb) (w 0x2e0615282b101a5 0x27025c1c02f05f1 0x270633a86710506 0x1a125c2c4f30cad)) (q (w 0xb2413a4b878cba 0x4a435242d585aa 0x2e2e29a867c9713 0x15a25c6c0fb02c5) (w 0x7f41264b8f8a6e 0x4364424d83fe 0x25dc2b4413d827a 0x25de09483088d93))))) (q (q (q (q (w 0x15a25c8c6f10f1d 0x15544344b938a6a 0x2e5e3308670972b 0x2e4a000c0010d8d) (w 0x4bc0b046c78a4a 0x2e6610f85a09727 0x2e6e1c285430cfd 0x2e760868121077d)) (q (w 0x1aaa5cfc3f51251 0x343ad4ba181ee 0x3725d1c0070016 0x2c3b44ba5813a) (w 0x19f25d3c909000e 0x4cc5c443818702 0x2ea609783089713 0x2eae3d286e30361))) (q (q (w 0x13225d6c9510cf9 0x52c5644baf89e2 0xa5414c867a9593 0xa5414c867e9763) (w 0x2ed607a81629767 0x124c3a5c6bb0e95 0x2ede1fd84e48927 0x225a5dcc2e505f5)) (q (w 0xd445aa4bbb8922 0x1d7a5dec38f076a 0x4025dfc14b0292 0xa4c2cf40018002) (w 0x11dc2ce41018532 0xd4c404447788e2 0xd545dc4bc186aa 0x2f1636a87929787)))) (q (q (q (w 0x93a5e3c6110c69 0x285417f4bc980e6 0x2f3624687429797 0x14ba5e7c3551499) (w 0x1bdc352875901ee 0x12e45d74bd18e86 0x2f5631e867097a7 0x179c33c4bd785fe)) (q (w 0x2f6e5e2865097b3 0x231a5eec6110d0d 0xfec2d64bdf92e6 0x13325f0c6110b96) (w 0x11b433c4be38972 0x25f2c53f0ad6 0xcc1e24be781c2 0x2fae039816297d3))) (q (q (w 0x2fb6199836f0745 0x29ea5f7c4910845 0x6c1274a7b80c2 0x2fce1e68be297e3) (w 0x2fd625c84f11321 0x19425fbc1210ebd 0x94a5fcc6f10f1e 0x1e425fdc16314e6)) (q (w 0x18442d94bfd8e7a 0x12e408f84cc97ff 0xea44eb86509803 0x22845d149d78d3a) (w 0x1a7434b88a49747 0x3016097830a9807 0xf1a3c7c7710f1d 0x1de42f94c07801a)))))))) (q (q (q (q (q (q (q (w 0x1e0430647798df2 0x302e48b81609813 0x1bf2606c6191429 0x16ba607c2bb057a) (w 0x2d52608c615046e 0x2ef61c78bbd05ae 0x108a609c38d0769 0x1c723b2c56b0eca)) (q (w 0x27cc1284c15975a 0x18e43444c17874e 0x306e19f88069833 0x2d1a60ecac909cd) (w 0x4342644c1f821a 0x25fc1c986849843 0x1c9c1d14c238cba 0x309e25c84ec984b))) (q (q (w 0x25a2503ca070ad9 0x25fc1c98a85181a 0x305660a83a2981b 0xf3436a8bb517c5) (w 0x2ed62b587650ed6 0x30a64d783710cf9 0x30ae36787210745 0x19fa616ca7d02c5)) (q (w 0x1e7433f4c2f92a2 0x1984339479d874e 0x30ce49983089863 0x108a61ac38b16a9) (w 0x2d1261bc6d10e76 0x2d1616b82cb0716 0x30e61a9811f1771 0x19d261dc65f0ce1)))) (q (q (q (w 0x87c1274c3d8bfa 0x31063bf860c987f 0x21a2537ca6f0619 0x12e45db4c438cbe) (w 0xfd42724bb789e2 0x311e3028678988b 0x31260b089350d41 0x16c42d682af04e9)) (q (w 0x19c42fe86390cc2 0x4bc6244c4b8cea 0x126425288689893 0x313e2788994989b) (w 0x19f2628c1c5104d 0x150c48746c98d92 0x30b41d34c539052 0x264e4c9816098ab))) (q (q (w 0x107a62bca73049d 0x2c5f44c59879a 0x31761bb830898b7 0x1a5462fc5430cf9) (w 0x14fc29a86f898c3 0x14fc29a874298c7 0x319e4f9839e98cb 0x345d34c6984a2)) (q (w 0x10042d94ba79212 0x30bc3b04c6b8c26 0x31b627984c6985f 0x582535c37514d5) (w 0x12043444a7394e6 0x31c6296856898df 0x31ce16b82cb04e9 0x13b263ac63d05f9))))) (q (q (q (q (w 0x31e60928c7787c2 0x3a63dc40709d1 0x301a63ec11f0242 0x362603c3f507fa) (w 0x30cc38e4c7f859a 0x320e08683c69903 0x30ca63ec10d18f9 0xabc11e4c8586ee)) (q (w 0x10ba643c5b10b5a 0x132a21bc437004e 0x87c60b4c89821a 0x2e0e5c182fa982f) (w 0x322e1fe814b09d5 0x1a0a646c6d50ee9 0x17ec4a74c8f8c32 0x315e10d8c569923))) (q (q (w 0x2072649c5df13f5 0x1bc5f74c95825e 0x106c238856a97df 0x4041d34471891a) (w 0x4bc1ba83088203 0x32661f084e4992f 0x6d223bc4770ad5 0x167264dc12f06ea)) (q (w 0x11dc64ec46d08d2 0xf0420d88a888ef 0xafc1d44c9f8786 0x328e2a0856a9943) (w 0x1392652c2290629 0x4bc5404ca78aaa 0x16b42d485ae9503 0x140628086568b53)))) (q (q (q (w 0x15aa654c7670f21 0x2c2655c1db0922 0x8606c80db0042 0x1042656c1250635) (w 0x4540be4caf88fe 0xe6418b4cb18112 0x1e363c683569967 0x2c2a65ac6111689)) (q (w 0xf9c5044b0b8096 0xc640258178996f 0x32ee4f185689973 0x5f265ec2350635) (w 0x1af404d4cbf8102 0x1af603e83c88137 0x13a4273847f0819 0x2b4c1c583b69983))) (q (q (w 0x21442dc88569987 0x33162e98a9c90af 0x331e0bb804902f9 0x1332664cb150b1d) (w 0x19244234ccb8976 0x17e410a858c999b 0x72c29e856a999f 0x334e2be858c99a3)) (q (w 0x170c66ac57d0b15 0x2cb61598b2c99af 0x133a66cc4b909d1 0x2d2c48d4cdb87aa) (w 0xf9c26d4b4b85ca 0x187c5a78b0099bb 0x1541204b4f846e 0x33861ad896899bf)))))) (q (q (q (q (q (w 0xc5407380550e8d 0xa0c1da4ce3862e 0x136c4c0859c8507 0x339625c84c69303) (w 0x13f62ec84fd0cb1 0x1a1c3428b2d1475 0xf5426345d98726 0x13bc4de4ce78a06)) (q (w 0x33ae49584d899d3 0x902676c3891389 0x33c618d8cef8546 0x18da676cced1499) (w 0x7cc57e4cf3895e 0x33660a58cd895fb 0x33d629185331975 0xc1a67bc4af0af1))) (q (q (w 0x4dc26c4cf983fe 0x33f6499878899f7 0x132267fc57d0c89 0x15b2680c4c70062) (w 0xba45f44d0383a2 0x205a682c30105f6 0x33ec3aa87191166 0x3f40ae4d078786)) (q (w 0x342e0ee815c9a13 0x178445a8b991099 0x1dc41e185b70b92 0x33ea686c7510caa) (w 0x18643434d0f8786 0x344e283896a9a23 0x219a68ac6471185 0x12d42bb4d178c92)))) (q (q (q (w 0x254e1e189529a33 0xc0268dc3f70b59 0x14ec3584d1d841e 0x63268fc3c31436) (w 0x2ff420f4d21814e 0x34962a986869a47 0x1c1df4d278c2e 0x34ae24e8d29801a)) (q (w 0xf041e185bf083d 0xfec2be8c869a5b 0x16fc2dd88a9116a 0x862697c84d0b6e) (w 0xd6c33a4d318512 0x34d604881789a67 0x19c269bc3c31731 0x12a46954d3986b6))) (q (q (w 0x1a445ef88c29a57 0x2ff43284bdf8d2e 0x2ff603985bf1a5a 0x19ba69dc5890999) (w 0x34f6301865d06b2 0xbea69fc5d71515 0x164a6a0c3a3065a 0x34026a1c8a907aa)) (q (w 0x6440ae4d458972 0x139c23f84e88323 0x35260f881769a8f 0x352e0ee83750d91) (w 0x13220c8c19109b9 0x16f469b4d4d8a1a 0x354664083a29a9f 0x34aa6a9c2c1074d))))) (q (q (q (q (w 0x1a3c4cd4d2b9172 0x355e39d841e9aab 0x194a6acc3851751 0x172445a4d5b8ba6) (w 0x139402b84e69abb 0x1db469b8d5c9abf 0x1c5a69bc41f0e6e 0xdd40d88d5d8dc2)) (q (w 0x13a26b0c12f192e 0x12a42bd4d6380aa 0x133c2c186529acb 0x1bc0b04d679296) (w 0x35ae1ea858a9ad3 0x18143db82df0c69 0x106c2ce848b0922 0x13226b6c3c10786))) (q (q (w 0x12e427a8d6f8226 0x35ce24c84389ae3 0x13d4324896b10cd 0x19426bac8bf0972) (w 0x13c42634d778f12 0x35ee0e285689af3 0x22b26becd15117d 0xd643384d079a0e)) (q (w 0x35860e18d609aff 0x36062038233163d 0x6a26c1c5b9116a 0xe8a6c2c1eb06a6) (w 0x36261ba8d878386 0x341a6c5cc97102d 0x18da683c87f09de 0xd544d44d8d85ba)))) (q (q (q (w 0x192446188671b1f 0x341c44986471b23 0x341c28387d69a0f 0x17d408c88c89a0f) (w 0x7c40f2820f0b1a 0x16fc038892c9b27 0xf5445688a912a6 0x46468984cf0972)) (q (w 0x205c3db8d93109a 0x21fc1e083c303de 0x3d44a549539a0e 0x230c36a85f502c6) (w 0x1cc20f86470e7e 0x364e1e083c30b7e 0x10bc25e804d0791 0xf5467389f7004a))) (q (q (w 0x364c45484af109e 0x17d468a4d93836e 0x364c426820f0b1a 0x254e68389530fae) (w 0x19b432f800b1a55 0x127432388c30bea 0x34ae45c857b0952 0x34aa6c9c11919b5)) (q (w 0x34524a9cd0712a6 0x18fc263857f0cda 0x15fe68389530c72 0x1f5c3db81ef0af5) (w 0x327c03980710916 0x1dcc39e88a91a5a 0x22d4454884d1a9e 0x16dc2e085d50bae))))))) (q (q (q (q (q (q (w 0x15fe683887f0afe 0x31ca3b9c4bd0991 0x2c69447b78cc2 0x12f45a349539172) (w 0x341e2be858e993f 0x1482694c3770741 0x1a1a695c54d0cc6 0x345a696c47b08fa)) (q (w 0x357c1e3457f8afe 0x36561fb842e9a9f 0x27d609c89f51495 0x131c525c63b0cd9) (w 0x366622d845d1b2f 0x196a6cdc3850611 0x195c45f4d9d8bc2 0x15fc45f85050afe))) (q (q (w 0x367e3b685a08aff 0x19fa6d0c4c11321 0x1a54358497992f2 0x244a358c53b06ee) (w 0x34346874da38a76 0x343666287d710fe 0x12b46d2c0a301b9 0x36a61b089a89b4f)) (q (w 0x34366868a391159 0x1cc68685b71a6d 0x1f5c43f83c10786 0xf0664988a9198a) (w 0xf0442685e11a19 0x343624c86348783 0x17544268bfd1151 0x364445f4d378bae)))) (q (q (q (w 0x22fc32388930782 0xf7c2c94d918782 0x36b632388be9b57 0x362a6d7c5b70ca1) (w 0x362e6c8887f1266 0x230c10685f51b55 0x194432385b71a5e 0x364434e8d8b0f12)) (q (w 0x15fc45883c1117e 0x34bc10782fe9b57 0x1e246c48651065a 0x22fc34e887f0e3a) (w 0x34be2bf88b10782 0x205c6978933192d 0x2e746d583bf05d2 0x350a5cecd9110fe))) (q (q (w 0x34be2db820f1b06 0x22a445a83d519a9 0x34bc4268bfd0b76 0x191c2db88c30bea) (w 0x2e746c587890ca2 0xf0445f8d910d3a 0x27825cec57f1162 0x91c50a884d058e)) (q (w 0x5843288b0900ba 0x1e2432e821b1a6e 0x231c53888c30daa 0x1ac432387551256) (w 0x2e744568d0f026e 0x1a7443f88b90786 0x36440ee83c1117e 0x22fc68b857f1162))))) (q (q (q (q (w 0x186c31742478782 0x2e760eb83a293c3 0x27ba66ac6170c69 0x14f42b449ef822e) (w 0x34be20684e49a1f 0x35f26a1c50b1b25 0x205a6bec96d0782 0x35f44638d1f070a)) (q (w 0x21fe2bf88b110fe 0x1a744498bdf1a2d 0x15fc458887f17bf 0x26f22bfc3c1117e) (w 0x35f608c887f89ea 0x35d2672c3d519c9 0x22b412387d70782 0x12fc27342478afe))) (q (q (w 0x15fe31f858a8783 0x34c62c78d310b15 0x14f440b4d758c7e 0x327e0838c9e9b07) (w 0x362e0a1807d02f5 0x19244338119099d 0x364432c88be9b23 0x32e60a18cb88cb3)) (q (w 0x2caa32cc5d30cb1 0x219c6c9c11705ca 0x4fc1df82470c92 0x364445f4dab8286) (w 0x36ac12346598cb2 0x36ae55988be9b23 0xe4c3dc4d919b22 0x164a6d8c2471172)))) (q (q (q (w 0x141c4584db38bf2 0x191c4c188c29b6b 0x163a6dbc5c10afa 0x170c66b8db10512) (w 0x15f46c88db7117e 0x347c27a88ac8b87 0x170c463865917be 0xdac6da8abb117e)) (q (w 0x364432c88b90f72 0x162c2c78289048e 0x35da2e1c5c10afa 0x360c26a4cd79256) (w 0x2f7c2dc83c319ae 0x141c27a88b1115a 0x2f7c28588a897bf 0x36ac2e188b50cb2))) (q (q (w 0x196666288be8b87 0xc625efc0910871 0x46417e4cd78462 0x36466628dac9b07) (w 0x46452e8b371651 0x22e4324886705ca 0x2f0a6d5c39d048e 0x224c68b8dad8232)) (q (w 0x91c6c888c31b56 0xa0e14189969b23 0x22aa32ccd910cb1 0x170c123865907be) (w 0x83c08282fc8b87 0x36462a886808cb3 0x25926d5c5f90b19 0x16ec454884d0bea)))))) (q (q (q (q (q (w 0x205a6d8c5b70b72 0x1e2449584d90262 0x191c4618db10ca2 0x22b42e187d70786) (w 0xc626d8c64910ce 0x26144544db585ca 0x1f5c118884d17fa 0x15f42db82470b86)) (q (w 0x16bc30f8a169b6f 0x230c6db88c70afa 0x3d42db8647154e 0x1e243d1815d0ca2) (w 0x1d544958a270daa 0x205c09881c309b2 0x219c1728db1116a 0x22e41e188ad0c92))) (q (q (w 0x205e2e187d7048e 0x9d44a986671531 0x162c10583db17d2 0x285e12388b90b1a) (w 0x17dc13a8a2512a5 0x101c30a8a170bf2 0x15f458f85af0802 0x8c42e684b91172)) (q (w 0x1f5c5fe884d048e 0x34dc6b649538b86 0x1e243c8876d0e7a 0x254c45a85b90ca2) (w 0x22c44548bfd109a 0x170c3eb84ef09e2 0x83c50c4817902e 0x16ec3dc88b492a7)))) (q (q (q (w 0x1e240ae8651024a 0x1d54495836b0daa 0x7444638a1b1a3e 0x22b43fc89731162) (w 0x22a42788c390a06 0x85407a884d17fa 0xf0c5e78bc3041e 0x205c44982471172)) (q (w 0x1fe668b85c30fae 0x205e2e18bfd0fad 0x3452449c4c50b1d 0x28c0d347f98ff2) (w 0x83c17382f89163 0x268e16289a2918f 0xd3c30a82c70c5d 0x1342084a178cea))) (q (q (w 0x289621784390902 0xa145fec0330431 0x18e42c68d158b16 0x345e2fa89a90cda) (w 0x89268fc3610fed 0x8962ce85a1053a 0x27f269bc57d116d 0xd3c61849fd83ba)) (q (w 0x343c24c3184ea 0x35b63f280070016 0x36c625e810d0d5d 0x36de24b84a30015) (w 0xc226dcc3931509 0x36f64998dbb826e 0x19b4146832104e9 0x6e46844dbf8ce2))))) (q (q (q (q (w 0xc6c02780c29b83 0x8c12d40c3818a 0x12fc65340c5805e 0x244285817c994f) (w 0x12440e4856a9b87 0x34de2e38d369b8b 0x135a6e3c53b09ad 0x4e46e4c717144e)) (q (w 0x2a9a4a6c94d1b97 0x373e38e8dcd92a2 0x4fc3a081151655 0x20326e8c2e50286) (w 0x30ac0ae4dd38386 0x375609087409857 0x375e03983e71245 0x315603682c118a9))) (q (q (w 0x2f226ecc50d1619 0x20b25e4c1fd03fe 0x175441b8bc90bae 0x376e3c986f50b6e) (w 0x26ca5b7c12116dd 0x191c4204ddd8296 0xdf44064ddf9566 0x19443c987270746)) (q (w 0x20cc17d81d7065a 0x273c6d681190fde 0x2acc42082e50d22 0x1f346ef88430b6e) (w 0x20fc5a18b088fdf 0x378642289cf8cba 0x1fbe6ef88430fde 0x378e6ef89cf1085)))) (q (q (q (w 0x21143488ddb0ca1 0x2acc42087ef1bc6 0x161433a47ef8b6e 0x1e340f887cc9bc7) (w 0x7f40ff824f00da 0x379641f8afd0f5a 0x210c1aa8de3179d 0x2d5c3e64de39bbe)) (q (w 0x21143498daf1bb6 0x210c5598841139e 0x20cc3f7883b1bbe 0x2dbc3a047ef9bc6) (w 0xc64117810d1b5f 0x8c1304ddb85ca 0x1a4c59d4de3841a 0xe4c41988451bcf))) (q (q (w 0x203417b820919da 0x12441c826104c6 0xc4c6f187410296 0x1fbc5598841107e) (w 0x210a3a0c0e7024a 0x1546d74ced8d32 0x376c0738741062a 0x191c421474185ca)) (q (w 0x376e152825c9b5f 0x254a6f1c1311bcd 0x3b40a747418e82 0x16242194de7845e) (w 0xf843d684b30c62 0x1684160805d106e 0x1db4126824f1792 0x19443c987890dea))))))))) (q (q (q (q (q (q (q (q (w 0x20b40fe81ff0d26 0x2cc46e887cc9bd3 0x2b7611b8adc9bd7 0xa941ca8de91089) (w 0x37a459788449bdb 0x20f46f683150546 0x210c5e1883315ba 0x2cb46f5864705fa)) (q (w 0x21043f7874105ca 0x2b7441e4b2f9566 0xb945968b2f0b76 0x20b43f78ab31082) (w 0x2cb456e4b2f8e82 0x375256ec7ef05ca 0x2cc459780e7046a 0xbe41968c2a9bab))) (q (q (w 0x21146e98ded0d26 0xdac1c683951066 0x37443e68dd5062a 0xb945968b31024a) (w 0x16ec59780f50fde 0x2acc4208add107a 0x2f2256ec741105a 0x17d46d74b2f97f2)) (q (w 0x191c4c288429793 0x20f42be87ef17f3 0x20b42df88370b76 0x374e55988410e82) (w 0x375625a81ef01b5 0x6dc0f68d411065 0x20345af88389a83 0x20dc5a084ff108a)))) (q (q (q (w 0x1eb416080711066 0x4640bc81731a82 0x1c9c172891b06d6 0x174126878912a2) (w 0x19443c986f5049e 0x7f40ff8ab31082 0x37443a0882d1ba6 0x1fbc259863696bf)) (q (w 0x2cbc41b824d0572 0x2d7c3e6806d0f5a 0x19443c986f5049e 0x20b46e981fd03fe) (w 0x2f2455988410e82 0x20ca126cab31082 0x20fc52b8a1519da 0x93456e8ab31082))) (q (q (w 0x2b7608c82fa8fdf 0x3782597c7ef05ca 0x93455988410d22 0x33b6036816296bf) (w 0x1bcc0db87ad0da6 0x20cc6f2835715fa 0x20ec4e788450d26 0x20fc17d80f516be)) (q (w 0x1fbc1268dd305ca 0x21043a0882d0f9a 0x21045978daf1566 0x1c3c4f8424d9566) (w 0x83c2fa8cd286af 0x1c3e2db85b9107a 0xdac3a0c551170d 0x7fc4f88cf9108a))))) (q (q (q (q (w 0x1fbe32182fc8f5b 0x273e0f784b50af5 0x2bf618581371071 0x33923d6c1ff0f5a) (w 0x14c426b4b2f8a06 0x4dc257857116bf 0x289c2818b2f1072 0x2d5c3e687ad0e2e)) (q (w 0x20b241cc24d1062 0x20dc387c70f0b7e 0x2f244a748399072 0x20e43288693108a) (w 0x1f343d689330f12 0x1eb6126883116ae 0x1eb63d68d8f1065 0x1eb442085b71545))) (q (q (w 0x1eb455188409073 0x1eb42ef88409a83 0x13e457e45df9a82 0x1cc12786ed1266) (w 0x7f40ff85df106e 0x2d5c3e6824d1062 0x7f641c87ad1082 0x35040fe85db1059)) (q (w 0x19520fec7ad1082 0x28f426b45db8bc2 0x1eb610a8a688bbf 0x20dc41e857d17f1) (w 0x19442db870f0b76 0x20e63088a848f9b 0x93441883751019 0x20b44b28836901b)))) (q (q (q (w 0x1f342db870f1792 0x2034419470f8ca2 0x1f36422865d1376 0x20363878cfd19f1) (w 0x7f441d869d0f9a 0x210442289731066 0x1f3612688311566 0xed20ffc1ff13e1)) (q (w 0xd5441f89bb0f6e 0x24cc3c4870e8f6f 0x1edc1b5880c8e1f 0x1f34348824d1062) (w 0x2acc42081fd1076 0x20cc38781fe8f6f 0x20c43e686910f6e 0x21040fe883b049a))) (q (q (w 0x1c4c33d41fd9566 0x2e4412741ff86ee 0x1c3e25e8c1e849b 0x58a389c345118d) (w 0x2c3c52b47b7839a 0x210a3e6ccc315a6 0x102a0fec1fd1bbe 0x1332406c5af0902)) (q (w 0x203445b482d87aa 0x20c630b8d0c901b 0x1332419c5c91539 0x186455b48378c76) (w 0x20f623d857a9077 0x20fe349837d0745 0x15ea421c4550a5d 0x25ea422c4af0a06)))))) (q (q (q (q (q (w 0x192442049658916 0x7f60fe882f1566 0x3682417c12509ad 0x11f431248418282) (w 0x18da51ec62f0c6e 0x264257ec5fb0952 0x12d42bc499189fe 0x27225abc1ef161f)) (q (w 0x18645424b9186b6 0x170e2e187d69793 0x327a3ebc4f119c9 0x13fc4204bf98a16) (w 0x213e281884e9083 0x2d8a458c1e91161 0x70c64d4b638cba 0x2dee08c8b7a983f))) (q (q (w 0x285a62ac1d918a9 0x11242af4a178b9a 0xba432c455b8ab6 0x196625e8c208abf) (w 0x345a5a7c395169d 0x276c2744c218ba6 0x8245e749db958e 0x7f407d8ba09937)) (q (w 0x2f5c31d8d3a9743 0x316a5ebc6710cea 0x2c1c42b4c5b801a 0x2b3c50887da90af) (w 0x884030824e9423 0x17f416c8636959f 0x330e10f830a993f 0x339658486390b19)))) (q (q (q (w 0x136267cc4610ce9 0x57267ec3e70256 0xa642cf4d0d928a 0x350609b815e9a2f) (w 0x36862fe835f0ce9 0x36be25785030ae1 0x15ea6e8c12b09ad 0x374e257850303d6)) (q (w 0x320a6efc3e709b1 0x109c2644c838242 0x81a6f0cc83099a 0x45465f420784f2) (w 0x32fe3238900822b 0x4641068b151a7d 0x37961e284cc9a7f 0x37a62a1853d11cd))) (q (q (w 0x37a440e853b1055 0x37ae65f8ad09bd3 0x15412d82c51346 0x83c17e86431bca) (w 0x34fc08c816b0abe 0x295a6f6c3450a1a 0xec412d822b1bd6 0x190c6f2807b02e6)) (q (w 0x4642af820f05fa 0x34fe6f6850d1a7e 0xad430d840900b5 0x1ea429687c480b7) (w 0x25d64ba84da8813 0x34fe08c8d3f1a39 0x379609c854909ad 0xe3411481690635))))) (q (q (q (q (w 0x37b632388f09bd7 0x13226f7c64312d5 0x37ce17d8df18c86 0x34fc08c8df105f9) (w 0x37c632388e49a7f 0x1fb269fc20f1a7d 0x1ea26fac7ab03aa 0x37d66fa81bf0392)) (q (w 0x2b062da85eb1581 0x2c003800d0f2d 0x20f42ba47c18f82 0x37de27784c6907b) (w 0x13aa650c1d91941 0xc326fcc05500b2 0x135a6fdc3850272 0x13322a3c1310a8e))) (q (q (w 0x70c0b04dfd8c7e 0x11542b44dff8262 0x7f405b4e018ad6 0x2b5e0fe8ad6816f) (w 0x1a8a34fc1fd0d3d 0x7f435646a383fa 0x1a960fe86a48d5b 0x1bf2355c1fd0d55)) (q (w 0x7f437f46fd83fa 0x1bee0fe86fa8dff 0x9a2354c1fd0d51 0x7f409e426983fa) (w 0x30a60fe8c28827b 0x303a4d7c1fd135d 0x7f45e84c0f83fa 0x60fe800097a3)))) (q (q (q (w 0x2e225f3c1fd17cd 0x122c31b41fd83fa 0x12344d74b898572 0x361e1be8d869c07) (w 0x38163f384f511c5 0x3814279850d0fb9 0x31861be8c609c0b 0x210c37bc6f70eb1)) (q (w 0x18fc2ea89f68eb3 0x381e35586fc9087 0x382607080e30361 0x124e24982bf135d) (w 0x15f411885c70b5d 0x292615c8a489c17 0x383646b84910f89 0x3184612cc250f49))) (q (q (w 0x72c34a8c6186fa 0xa2413f86309c1f 0x384e29d867e9c23 0x34003800b0f0d) (w 0x1ab421e4e1591da 0xea41b68c0e9c2f 0x75c6384e198746 0x386e0f383b898e3)) (q (w 0x139a70ec5531ad9 0x2a1270fc4c10292 0x18f4336483b9076 0xa3c14681aa9c43) (w 0x389652885b29c47 0x3432713c14712ad 0xd92714c1c30262 0x16c2715c26b04e2))))))) (q (q (q (q (q (q (w 0x28aa716c233080e 0x28ae18d8b670452 0x2ba717c3930d11 0x267c48840af851e) (w 0x38ce1ba83091c63 0x45c71ac50b099d 0x8c2184e3787ae 0x133271cc3d7099e)) (q (w 0x19041954e3b8242 0x17bc3374e3d8c72 0x134205466f8bd2 0x39062e085ae9c7f) (w 0x19be33786471209 0xbec68286431619 0x16b2586c119198e 0x17ac721c5af00b2))) (q (q (w 0x293c3c94e458bda 0x392632488749c8f 0x392e0bd80e702f9 0x290a726c21f060d) (w 0x112c22285eb05c2 0x17a46b544458bd2 0x14142224a438bda 0x162c316865b0852)) (q (w 0x17b42f485eb0ba6 0x24144ae8874888b 0x17a42f786470c92 0x25760e081608cb7) (w 0x1116222865b1201 0xc3232dc2410629 0x2094445821f070a 0x9426b5c125028e)))) (q (q (q (w 0x337c18b4e4f843e 0xb9432d4cdf862a 0x1b4c6e0465b9696 0x394608b817c9697) (w 0x17b42f784b90c89 0x3f41794e5385ca 0x395e09b86b89cab 0x302272cc5cb0a25)) (q (w 0xf8453c4c098dfe 0x241253cc5b5063a 0x17bc3364e5b8ce6 0x2ff42c54e5d8bd2) (w 0x17a41378e5f8b1a 0x1545704e618bda 0x398e25a862c95c3 0x17ac2d44e6591da))) (q (q (w 0x17ac7314e678bda 0x9bc1718e638bd2 0x1f92734c44504e6 0x1bd4128807309ea) (w 0x234c2df86510f26 0x109c2c54e6b87f6 0x17b42f4844b0816 0x1a7442d82b91cd6)) (q (w 0x399c4808e6911da 0x391410d84451142 0x109e2f585ed0b5e 0x39ae1d381cb1049) (w 0x16b2736c4b30c59 0x136a737c5ed0bd6 0x2092738c53b0d62 0x1e4c3938e73940a))))) (q (q (q (q (w 0xfec46985bf0ca2 0x23b434e885b0572 0x228473389011cd2 0x39d64848e6f088a) (w 0xe9c38e895112f9 0x39e6736840a9cef 0x112c2f58e451cea 0x9cc13782e30bd2)) (q (w 0x39e273ace6f088a 0x39142f4844b09a2 0x40c1e34e798bd6 0x40e0f08175021e) (w 0xdac41c833f1209 0x20140eb83a70752 0x1cc3f281470206 0x1c9c37a825100ba))) (q (q (w 0x234c2df86510f26 0x8f473c88e107f6 0x39d42d78e450436 0x23b434e8e6f084e) (w 0x17ac73389011cd2 0x216c45082b90bda 0x9cc222826f05c6 0x109e3498d288207)) (q (w 0x1734081c5c10205 0x17a4107858c900b 0x34a632488750bda 0x20142d489010206) (w 0x391a081c5ed0bd6 0x24ac67d45a986ee 0x12e46fb48058f12 0xcb419c8e5a9bef)))) (q (q (q (w 0x1a22722c5e90bde 0x391e2f585ef0aa2 0x364272dc3751049 0x24026c8c5eb0bde) (w 0x34a66948e678caa 0x39a619783350dfd 0x1c74737c92b1225 0x39e672e89049ceb)) (q (w 0x238265bc53b196d 0x77434a8cb71472 0x23dc2de84451142 0x1f9446980730206) (w 0x122c3164cb78a1a 0x216c2f485eb196e 0x17ac7368d290ca6 0x111413782e30bd2))) (q (q (w 0x17ac7328d2904e6 0x9bc69482e30bd2 0x27c265bc273088a 0x1e4c38c8e6d843e) (w 0x39f619e89ae9cf7 0x17ac7324e7f8666 0x9cc13782e30bd2 0x4f2732c4451a52)) (q (w 0x58c11080e10036 0x393c128825302c2 0x6e2dd81dd00e6 0x3922727c2e51cc1) (w 0x393c18c4e4985ca 0x134400d87e51ad6 0x1b5437a8727140a 0x1e4c38c88b90572)))))) (q (q (q (q (q (w 0x399452188d30ca2 0x1a4c694885b0b76 0x11144508cb71202 0x222a00dc10311ee) (w 0x1e4c38c801b1cda 0x23dc42d85bb0ca2 0x24043498d290206 0x6e22288a1196e)) (q (w 0x24ac00d8da311c1 0x290c46986510f12 0x24042dd86931cca 0x23dc22288a1196e) (w 0x6e694885b0206 0x228415c836b1cd5 0x1c9c45cc683088a 0x17bc34e86510f26))) (q (q (w 0x32de22288a10bd6 0x23dc694885b0b76 0x23b400d89090206 0x9bc69482e31cc6) (w 0x270a6b5c44504e6 0x77472e89050d36 0x14c42458a9d0fca 0x1a0c340862d06d6)) (q (w 0x398c4768d6b1202 0x34a4171801b1212 0x9cc2f585ef04de 0x111445082b90bd2) (w 0xe9a4e1c5d30037 0x32dc4804a9d83ba 0x32de00d85b71386 0x6a694c5d511a5)))) (q (q (q (w 0x37fc4124d6b8bae 0x238422288a100e6 0x24c2412c6d51b22 0x141c2bd4d918272) (w 0x25044824da383de 0x20943c986510d32 0x17544698da30fca 0x35ac42d82e30c56)) (q (w 0x228413985ef04de 0x23b400d85b7088a 0x4c4490462b996e 0x18ac55c8900904b) (w 0x1942315ccb711da 0x1a4c00d85b70b52 0x270c480862b1212 0x216c10f84451142))) (q (q (w 0x16a608188f71ad6 0x21d265bc07304a5 0x222c6d1c6491ca6 0x16a64e189010b52) (w 0x34a2727c09d01a9 0x19ba694c1251bbe 0xc741b583a1065a 0x40c47b82b91a52)) (q (w 0x1e2449587930e4e 0x16dc2d488e10ca2 0x270c48086930036 0x18ac48484451142) (w 0x16a61b58cac8743 0x216c337ce7b0ca1 0x16dc1d0888b1ad6 0x1a4c08188f70036))))) (q (q (q (q (w 0x111445089c31202 0x222a1d0c62b1212 0x216c3288e7b1c92 0x40c47b801b0b6e) (w 0x22844e189010d26 0xe843158909088a 0x90200dc01b0bae 0x336212bc04b04ae)) (q (w 0x8fe120823f00b2 0x90a1d0c0591ac5 0x13bc5998df90626 0x40c13985511c8e) (w 0x275a189c4b90036 0x2dbc4fe88751c8a 0x13a438d81470622 0xe84121840d158e))) (q (q (w 0xae42258273047e 0x16e400d84451142 0x12e408188f711a6 0x222a11fc31311da) (w 0xe9c72d864505ca 0x1e4c722872710ea 0x1f940ee865113ae 0x23b434e823f09ea)) (q (w 0x17b42f784b90626 0x16e422288a10572 0x8fe08188f711a6 0x16e400d821b1b3d) (w 0xc4608188f707ce 0x194434c894f1209 0x8fc47083110f12 0x16e422288a10bd2)))) (q (q (q (w 0x8fe08188f711a6 0x1db400d821b1671 0x242434986510f12 0x16e422288a1047e) (w 0xc4608188f711a6 0x6c10d89f11115 0x1e4c38c84451142 0x228434986511b46)) (q (w 0x23dc46985b9088a 0x238411f89090206 0xf54218423f8622 0x9bc17184b304ae) (w 0x9cc11f824100b2 0x9be08184450036 0x9bc2818e7311d9 0x8fc22288a10572))) (q (q (w 0x16ec32887930e4e 0x9be08188f710b6 0x40c00d8257109d 0x23b212bc273047e) (w 0x9bc48482571172 0x17bc32887930e4e 0x23dc42d85bb0bd6 0x95c47641038206)) (q (w 0x111445081030d3a 0x964521823e8207 0x103200dc01b0206 0x6c733410380b2) (w 0x6e00d89010ba6 0x6c2f485eb0c5d 0xddc45e867e8037 0x283211fc53b026e)))))))) (q (q (q (q (q (q (q (w 0x8fc29d8e710b36 0xbca11fc13706ee 0x22f46aa42578402 0x6a12cc377026e) (w 0xf34267401b8ba6 0x9ce1bb8c1684df 0x862171c9f304a5 0x6c65f4311805e)) (q (w 0x14fc30386788037 0x10c600e8be68627 0x1252222c6a90eed 0x11642b6444b8e96) (w 0x39e224ac48f0846 0x1a8c381401b8036 0x13a6161806b00c6 0x1ab22f4c0730845))) (q (q (w 0x102a2f5c12b026a 0x14b453b45ed80ae 0x4dc01e830a8bdf 0x1c6e1b583a28c57) (w 0x1d2e1bd83710df9 0x26ba3bbc11d1529 0xa842cf446d88da 0x2da4328429b8536)) (q (w 0x216e08b81788fcb 0x354a43ac4ff1a69 0xd5468f488b83be 0x22e634586789143) (w 0x202a469cd190f69 0x26a44a083610cba 0x93c103825091c3 0xfc43998c4091db)))) (q (q (q (w 0x172c257842e87e3 0x23de03e875e8e67 0x21ea480c1111399 0x242643c890592da) (w 0x1f443f489730fd5 0x27361c783169387 0x28364878b41111d 0xc5a521c23b0b61)) (q (w 0xe3413a4a7795e2 0x2b1e00d83170712 0x16d259cc01517e1 0x17542174b698c2a) (w 0x1a4c34588a497e3 0x1f445e187d2982f 0x17043088b509883 0x32fe00d8db8995b))) (q (q (w 0x164a1c9c01b0725 0x20e266cc5f50baa 0xde437d4d1f86d6 0xcc41d14d2986de) (w 0x35564b688a49a6b 0x358e43d8bc31121 0x6c4328bcb1149 0x358e6b1890e9797)) (q (w 0x26a4196825716b5 0x143c67b42578bea 0x33de1c78b868a1f 0x80e101834105e5) (w 0x39021a0c6110d05 0x1a126b5c57d0c22 0x19420f4d9f871e 0x50c3af4da387d2))))) (q (q (q (q (w 0x297459b813f1b73 0x223c48782e51656 0x37e600d88790fd2 0x162a720c6390b15) (w 0x35ac4384e458b82 0x35ac47d4e4790f6 0x862724c21b043e 0x15f47224e538c06)) (q (w 0x396e438895b1c8b 0x9d21c5c01b0715 0x6c05f42758036 0x1ee600d87b8817f) (w 0x29621a7c01b069d 0x6c52b4a598036 0xd1e00d834694af 0x2b9a572c01b15c9))) (q (q (w 0x6c4e24ae78036 0x2ade00d8ab6938b 0x2d0a50ac01b1429 0x6c59b4b438036) (w 0x2d9e00d8b66966f 0x2ad2003c01b000d 0x6c4e04ab58036 0xb5600d82d49383)) (q (w 0x32005c01b0015 0x6c511400d8036 0x308e00d8c229447 0x2d12625c01b1895) (w 0x6c61a4b458036 0x31ce00d8c72986b 0x1f32606c01b1819 0x6c65a47cd8036)))) (q (q (q (w 0x1e3600d878c996b 0x301a516c01b1459 0x6c2ec4c078036 0x36fe00d8dbe8bb3) (w 0x285a4d1c01b1345 0x6c6db4a178036 0x30c600d8c309b6f 0x38ba62dc01b18b5)) (q (w 0x6c7124e2f8036 0x294600d8a509c4b 0x28aa41dc01b1075 0x1c3ca401b8036) (w 0x3976006875e9457 0x128c24b8db7000e 0x83c2eb8cc89b6f 0x398e1148a569cc3))) (q (q (w 0x28ae006800b1455 0x9726d5c20b1b55 0x82c6d94e658bae 0xe4c5aa4db38bae) (w 0x1c006874696ab 0xedc1c489a29ccf 0x268c5bf4e6b877a 0x2dfe7358349156e)) (q (w 0xbac1958de70629 0xd200dc01b04ea 0x17746644de7813a 0x171c6834cc9841e) (w 0x1c0058e5c9a0f 0xcbc19a86fc9cbb 0x175c2fa85929cdb 0xb7c2f182629ce3)))))) (q (q (q (q (q (w 0x39e61078d069ce7 0x26e2652c3931949 0x26e61ca839314b2 0x26fa02fc05f02c1) (w 0xb4c13a49bf8286 0x4c46e04e7b858e 0x3a061078a4c9b83 0x6a741cd3711f9)) (q (w 0xe3c1da82c5059e 0xb3e50688788037 0x3a742c5fd129d 0x3a1e003800d0016) (w 0x1f24084811b0f09 0x26ce17289b28237 0x223a744c2ed0f29 0xbb466b4db99b72))) (q (q (w 0x1844169862e9d17 0x2c7334e8d8b9a 0x3a3e1c482749ccf 0x335c32085cd116d) (w 0x3a4e1728cd69d23 0x174466b8641116d 0x1f5462087e89d2b 0x3a5e07387949883)) (q (w 0x2bde1aa8af71375 0x1c4c2ee89a304c9 0xe347474e99841e 0x3a6e2eb82629d1f) (w 0x256c74ec5d70c5d 0x8cc2e382609d3f 0xa86150860c9d43 0x1352306c49d0aed)))) (q (q (q (w 0x3902496c3e7125a 0x39064a085d70bea 0x272c74a4ea38fd2 0x3a56245856a9397) (w 0x28b2752cc730771 0xb141a34a2d83d6 0x2cda1a3ce6b15ca 0x2b1c5944ae5915e)) (q (w 0x2cf2735c2e514ba 0x38fc1314ea78262 0x3aa62e786549c7f 0x39ca755c20b14d1) (w 0x18542d74e73811e 0x127c25588689d5b 0x3ac651a8a3a9d5f 0x32ea359c6b319f5))) (q (q (w 0x3ace09c853d0396 0x19d432f85fb10d1 0x3ade30d86329d6b 0x1ac629d86b109ad) (w 0x163275cc04b1181 0x9d275dc5f50bae 0x29a413a4ebd8c06 0x2cee09c8b3a94d3)) (q (w 0x28544638b1114d1 0x231e13082650546 0x29a6043807b0ebd 0x3afe0888a590601) (w 0x231a760c0590485 0x82413a48c7841e 0x3b0e17d830105ce 0x71465d4ec594b2))))) (q (q (q (q (w 0x1ac609b86b09d8f 0x2d966648b650789 0x1ec2664c53d1d8d 0x30dc0b04ec7896a) (w 0x3b260f48d18986f 0x2e1c50582b31b7d 0xd1e0f583469b7f 0x3aec043807b0795)) (q (w 0x83c2af85d7118e 0x3b3630e8a0a9d97 0x3b3e2a6855310d1 0x3aea768c57d1d75) (w 0x29447564ed3841e 0x3b5631c866104ea 0x24ec2408e7b1c7d 0x8c466b8e9105d6))) (q (q (w 0x15b44c683a899af 0x3a4610d830a9c7f 0x355a222c4450be5 0x1a9469445f387ce) (w 0x355e25286369a53 0x572616cc2d0745 0xf842194ed78386 0x50c3a44ed980ba)) (q (w 0xfb470b4edb827e 0x122c20d43ef87de 0x3b7e75e86749dbb 0x2432770cead04e9) (w 0x3b8e298854919ee 0xed2772c53d104d 0x3b9e16e85fd1d1e 0x3b5a00dc65d0035)))) (q (q (q (w 0xd3c3384ed78262 0x3bae15289c09dd3 0x16b410d83e114e1 0x12445904eed8b5e) (w 0x1a1469e838a9ddf 0x1a0c2428b869a7b 0x76c5224ef18cba 0x3bce19682f2948b)) (q (w 0x4c42a481b91a19 0xc543538cde9deb 0x3be630985b29def 0x16341ac835517f9) (w 0xa8c2d94bfd8b16 0x162c729858e9df7 0x3bf609c88269ca7 0xf661ec82170b1d))) (q (q (w 0x18da77fc0550b61 0x31cc1e98c5b0932 0x3c062c6858b0cbe 0x98c048816719ad) (w 0x268c1314f038462 0x2e5c31c8f009e0b 0x2a12780c5f51612 0x187c2d74a858c3e)) (q (w 0x3b461078ed09e0f 0xb7455b861513b9 0x3c2e780881a9e13 0x209a16ac2d50159) (w 0x3a3c18a4f0d8262 0xd641c58a849e1f 0x17547804a85956e 0x326e64d8e8e9e03))))))) (q (q (q (q (q (q (w 0x34003800b0e91 0x3c4e09b89549e23 0x236278ac137150d 0x1c1c1794f179e02) (w 0x3c665cb8c728e0f 0xd5410a8e8f076a 0x184c5d14f1b979e 0x33e4584862f0cbe)) (q (w 0x397c2c5828504fe 0x22742fa857d0b1a 0x3c762db82450b76 0xc5277cc3f71df1) (w 0x3c7e73d83230642 0x3c1a746c5fd1d19 0x2872783c27514a2 0x12643164a1d87a6))) (q (q (w 0x197c13a8ba30c2a 0x2c262fa8b09172e 0x18b431784251df5 0xf4c5848a150c2a) (w 0x22742be87ad0b16 0x16dc2df85bb112e 0xfdc62544258bea 0x9d2584c65f10d2)) (q (w 0x184c5d34c4b8c2a 0x304476f4ba78c22 0x3b7e33886390cc2 0x17262e485cb11a9) (w 0x18ba68dc6131a35 0x3c867568efb8546 0xd3c1b18619197d 0x3bee1578efa9e47)))) (q (q (q (w 0x372e2a48dcb1bf5 0x19ca6fdc1cf1001 0x86c2d94f258cbe 0x19fc1f089f10c0a) (w 0x27c649589511436 0x18e43308c1104e9 0x334e2e08cd29e4f 0x3af265fc61f197d)) (q (w 0x18043364ebd8cc2 0x3cae37c874a9e53 0x3cb633686391cbd 0x19d2030c06102c1) (w 0xd3c75ec6711d7a 0x3cc619083649e5f 0x5ca799c2850b21 0x36f43654f3583c2))) (q (q (w 0x43e0878a609e6f 0x2ba032c06504a1 0xb945b740af88ca 0x298627a8e2688cb) (w 0x3be25b7c4ef1a89 0x172c68d4e278b96 0x31c634d8c709a37 0x396a502c6951409)) (q (w 0xf0c1f74e5b8cd2 0x16e30a805a8787 0x39da1f7c2231a2d 0x18f453b4d178d26) (w 0x335e2e68cd694ef 0x16a212c4251e39 0x1a5411f405b855e 0x33260988cc8847f))))) (q (q (q (q (w 0x1b2a73bc0731a81 0x11e42d64ef98d72 0x126430d86349e3b 0x194e2e786529e73) (w 0x3cee0ec806f02c5 0xc72512ca250c59 0x18e43394f3d8c7a 0x335c24085ec9e7f)) (q (w 0x260a2f6ce0b1a6e 0x2fac42e4cd78baa 0x382e0e7815c97d7 0x3d060eb81dd0f91) (w 0x3d0e0b0805d0865 0x3d1641c82ab1ad5 0xb946c98a5d15c9 0x3d1e24f857695cb))) (q (q (w 0x372a514c21f1451 0xddc4aa4dcb843e 0x15f468a8cd29e93 0x20e474683929a2b) (w 0xc741b5867e9d1b 0x16c42d986410c0a 0x286c26b83e1024a 0x3d2e29d892b12a2)) (q (w 0x334c6b5825516d9 0x272c2f642558bea 0x17d450b49cb9156 0x2db65e2815c942f) (w 0x2f1650a8b9704e9 0x38727a6c00d1031 0x18e43384e1d8a9a 0x8a46ed83149e9f)))) (q (q (q (w 0xd7c172820f178a 0x1ec1e24ddb9d02 0x27ee4fd890c9ea3 0x21a2095c12b1a19) (w 0x17144c24f538976 0xbc26749858afa 0x27dc2818e531eab 0x3d5e2be85c507aa)) (q (w 0x17042fa8d151351 0x3d6e08587729eb3 0x4c42b5891702b9 0x2a144b44f5d8a7a) (w 0x3d8630a86349ebf 0x3d8e1ef8f551515 0x3b7c55b83b11ec1 0x211625788450b96))) (q (q (w 0x27061dc82c91381 0x15ec0e084b10f85 0x6dc4778503104e 0x12c65ed81628383) (w 0x218a7b2c0730b7e 0x19244324f678c92 0x396c1ea886a9ed3 0xb2c1dc4f6b8c92)) (q (w 0x20427b6c35b1e5e 0x16fc7b54f6f8c92 0x19243e84f718ca2 0x3dc67b88ccc9ee7) (w 0x3dd62be85c513ed 0x3dde30083db0b21 0x20427bcc64910dd 0x3bac1de4f7b8262)))))) (q (q (q (q (q (w 0xa9413a4eeb876e 0x3dfe7548f0c9efb 0x2432406c2311019 0x3a341968f819b0e) (w 0x2a9c4864e8d9dbe 0x14c46864f8392d2 0x24341b5865d0d0a 0x3e0c1968d871856)) (q (w 0x1b2c36989510e4a 0x3dfc4138ed70386 0x2a8a615cea91146 0x30ac7ac4d878b9e) (w 0xb7477386369857 0x6c48689e50916 0x203200dcea909a2 0x3c1404780770afa))) (q (q (w 0x6c1ad834903ee 0x3aa4477823116fe 0x4c40e285cd09a2 0x6e75488ef104e) (w 0x134400d88450bd9 0x6c754888c8037 0x2a2a00dcf591856 0x22da047c57d0422)) (q (w 0x1362406c3cb078e 0x1b2c4958d3707c2 0x192440881311dae 0xb7c25a8f60908b) (w 0x21147b448b79e5e 0x34a422cf590036 0xcec37e41a18342 0x15243a649e58662)))) (q (q (q (w 0x3d7c0ae887b0d96 0x6dc32488110262 0x15c7444c2b96fe 0x23c747831b062a) (w 0x8c42be8d371d56 0x3d6461588449a6f 0x292c4ca48458036 0x21147b34a4b8bf6)) (q (w 0x21167b9801b8036 0x6c42285db0fcd 0x22dc3d8401b9eb2 0x17347058f3b0fe6) (w 0x36f43658d0b10de 0x4dc324886506ee 0x30ae76b8810908b 0x2114324825510f5))) (q (q (w 0x13642be8af8908b 0x1b2c499892b0616 0x21944358c2b0ba2 0x6c09b88450c92) (w 0x316c55b8c3a8ba3 0xb7474f86130c2a 0x396c2be8ebb07b6 0x1924422c5950cd2)) (q (w 0x379440845d18ba2 0x48a57cc7891256 0x133c31d84bd1a72 0x30ee1ea850319ce) (w 0x2be2085c10b0f29 0x2a1455a4c5b8c92 0x30ac4328c5b10f6 0x1924423806d0f62))))) (q (q (q (q (w 0x1b546a0815d036e 0x16542e88f710f26 0x201a2e8c01b026e 0x173455187c3116e) (w 0x6c09b85d11c16 0x2a166c388a2916f 0x57c03785d1116e 0x2a1245bc01b026e)) (q (w 0x22dc365893318ba 0x22de2e8801b026e 0x19ec302857d1dd9 0x1c6447787a50b9e) (w 0x4dc62e8d0b06ee 0x30ae09b874c956b 0x226c62dc1c51029 0x2ad609b815d156a))) (q (q (w 0x24ac62e8dc71135 0x22dc55a86cb1266 0x22de00d85d1026e 0x2a8e2e68aa3104d) (w 0x22cc5514ab59dae 0x2a1455a86cb1266 0x3b5c685881e950b 0x20e44864aa3826e)) (q (w 0x2e1a55acdbb06d6 0x35064798b5f96be 0x15b41f484590839 0x26bc374848f044e) (w 0x107629985390df6 0xcd417982790751 0x18ac20e84d69b0f 0x91c37d86e9044e)))) (q (q (q (w 0x241a20ec1370606 0x7746c3841d1072 0xdac09b830b0b2a 0x35046dd837306da) (w 0x1dac6dd836b026e 0x24cc495873b0e4a 0x1b4436986d5138e 0x91455186cd0d96)) (q (w 0x6c2e888b7150a 0x24cc68f8dba883b 0x229c62d815d0d96 0x22dc542841d1136) (w 0x107600d85d1026e 0x6c2e88a851545 0x24cc62e8ab48c57 0x4dc31586e98d96))) (q (q (w 0x236245bc01b0ba2 0x2d7c09b8c5d13f6 0x36ec1b588b70b9e 0x18ac36589331256) (w 0x107400d85d1026e 0x18ae29d8c2a8b9f 0x173c451895f0ca5 0x19f220ec5d1083a)) (q (w 0x36ec2a487190f4a 0x173e4e0836b104e 0xd6c4038dc1104d 0x5740db87c30b9e) (w 0x4dc0af806f026e 0x379441345cf9d52 0x3aa42e786cb1256 0x1b2c1c28dbc8b9f)))))))))) (q (q (q (q (q (q (w 0x23540e0815d104e 0x4dc2b18ea90b9e 0x173e628815c8383 0x194e0e088ef026e) (w 0x194c45bc62b0d95 0x24320e0c1c111de 0x3aa40e086539ebe 0x70600d85d1083a)) (q (w 0x17440e08ea910ed 0x39dc7ab88d48383 0x107642e87170da6 0x27ee20e88b3104d) (w 0x27ec47786e91a15 0x6c55d81371146 0x31ca374c1c10ba2 0x27ee77583bb0692))) (q (q (w 0x10746dd8385104d 0x194a20ecf5f121a 0x4dc365892b1b8e 0x4dc20e88ef0b9e) (w 0x1ba400d81c10ba2 0x6c0e08c208037 0x1f4432487e68037 0x308200dc01b0383)) (q (w 0x102a00dc01b1d52 0x16c42d784810016 0x197c2668a5107b6 0x171c2be863b0cc2) (w 0x18f46238a78883b 0x24ac4a88af10c72 0x18ec673841c8b9f 0x17463248806883b)))) (q (q (q (w 0x389c26484bb0ac1 0x1742329c5031b5e 0x1ba600d80fd142e 0x23bc44d8de3103d) (w 0x2a1632488ee94f3 0x2a8e2a48649104d 0xf6c005800d0789 0x25146ff4ab587be)) (q (w 0x3cba578c8270262 0x1cc5784b5f846e 0x3cbc11b865311aa 0x192444688a310ba) (w 0x2a8c2e8867709a2 0x29e400d80f501fa 0x8c47a545d18dd2 0x1ba650b87f48ca7))) (q (q (w 0x19244518e8d104d 0x173437486530e3a 0x194e2e8801b01fa 0x1d32374c1dd0fc9) (w 0x39642644a799e1a 0x1722551c6431276 0xa946ff863500e6 0x122c5518315104e)) (q (w 0x29e436587610ad6 0x7745af8f2f0c2a 0x223440388a310ba 0x3d426886530c92) (w 0x14ec2b1801b01fa 0xfa449045d18ba2 0x3a3c4e043e980c6 0xd6c0d58e23005a))))) (q (q (q (q (w 0x7ac68d8512805b 0x132467c8869005a 0x19c431d865f099a 0x201c1ad8d331e9e) (w 0x3d42688649111a 0xb62e8801b01fa 0x21942e8cde31021 0x182329c02d10ee)) (q (w 0x4d41f44061826a 0x27062a4881087d3 0x3a522e7c2370b9d 0x173469b4a798ec2) (w 0x27047bd84d69547 0x2a8c7b887891256 0x21dc43186530b2a 0x4dc6e3402d805a))) (q (q (w 0x201c50b8f588ca7 0x25024e0c0fd0c92 0x289c329886f083a 0xc242be8eab0e2e) (w 0xddc09b84d10b9a 0x194e6428788883b 0x21dc432841d1ee2 0x6c07a85951382)) (q (w 0x26a220ec02d026e 0x192440389c186b6 0x285e20e801b01fa 0x21dc4228af91ee1) (w 0x1654016841d142e 0x107625e83c6805b 0x35a2016cabb0059 0xdc4607484583b2)))) (q (q (q (w 0x2a8e1d483a3142f 0x3ba2578c4bb1569 0x2be632e8e85197e 0x36225afcf231391) (w 0x209c6de832d0e3a 0xdac33888a3111a 0x197441c8ce115f2 0xb4324890d100e)) (q (w 0x6e55d801b01fa 0x20e621f84430ab1 0x6e00d802d1209 0x2f32016c32506c9) (w 0xd96700856b0d8e 0x27c20e0c01b0381 0x27c61bb853b1266 0x70457cc5db1841))) (q (q (w 0x135638684d48383 0x19fa386c13f1d15 0x6f468b44d589aa 0x20325e6c54906fa) (w 0x250c254800b000e 0x1734283857b107a 0x3c7c781470d8e1a 0x1734118870d1dbe)) (q (w 0xf241e284c68e1b 0x12a40058007001a 0x141c2bd883d1286 0xcdc6e783a2901b) (w 0x228c413880706fa 0x7c40db8649121a 0x30860e0880d03ca 0x2a12623ce8f0f71)))))) (q (q (q (q (q (w 0x1c344234c219842 0x2cec5e688630582 0x20440f787b109a2 0x70440681e50fe6) (w 0x21bc43b880d13a6 0x20cc0e08c2110f6 0x12ec264470d8382 0xef41558ab69067)) (q (w 0xd647964b3b8776 0x2f362ea85f51e02 0x230456f81070991 0xeb465e4adf915e) (w 0x18f45634c21956e 0x308433a86710bfa 0x1e3471b88af15be 0x17542bf8b4695bf))) (q (q (w 0x131a2bfc5f507aa 0x87c35c4c218976 0x4c44a28dc098a3 0x316e07e8e28928b) (w 0x2772642cab712d1 0x37246dd49dd8b6e 0x2444f44cbd8272 0x23541f38980997f)) (q (w 0x260630282af197e 0x12ec29080e90991 0x8ac74d40e98cbe 0x1324083816d1182) (w 0x186c15b416d9a02 0xc3c0da821b0166 0x1d5443487190dc6 0x18ec33684d70bf6)))) (q (q (q (w 0x4e41dd80e902da 0x14ec1c28cbd0fce 0x6fc1a48c73156e 0x3a6413835b100e) (w 0x21744988bcd11a9 0x23e429d82f101d2 0x2172074c8270272 0x41c7a845219b96)) (q (w 0x131c68084c91d36 0x33e431d894099f3 0x156c55b80e90556 0x148416e856309a2) (w 0xe1465e87e711f2 0x209c4b6890d0a76 0x19c431d816c81d3 0xe6a0b6c2dd077a))) (q (q (w 0x3a44db816d172e 0xe1465e87e70a42 0x23e4486853b104e 0x3432074c96d0606) (w 0x174558416d81fa 0x3f47398e9b11aa 0x201c41387e703ee 0xcc2674521824a)) (q (w 0x59c0b288af04b6 0x2dfc11489d10a42 0x3a3c55b88f90ac6 0x6fc1a48c7306b2) (w 0x1486413835b100e 0x1cda4a2c9450fcd 0x1244558c4211cde 0xf9c2de8cbd80e2))))) (q (q (w 0x1f0c56f88d519f3 0x21744a2878d03da 0x14ec1ad88070a42 0x19d2290c82711f2) (w 0x30f47474adf9dce 0x148478c8d1f876a 0x25b4074888d121a 0x14861c2894c81d3)) (q (w 0x120c2da494d8a76 0xadc0f686410186 0x3a3c11b878d062a 0x209c4a2894d111a) (w 0x201c1ac890d0a76 0x18541a48c7306b6 0xc3956e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949194611137382822494212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(13,76473081297118853514059801),(16,515044718053547161499015979150),(22,7084401003601631346843),(34,129659876868988179732037639),(45,72241213829253783685759111),(47,10330320810210796642311),(48,10330568516987066195975),(50,89464347903039054343880711),(71,127558852354181),(77,2150158270771006118234128973406212),(87,130302598054029),(91,389300641935207681905832873525591345864708),(95,4422080338314117699579800034803847),(97,42208120929888884910238952761949085749),(98,792726454291046533),(116,5132063717504562656416729903325237),(128,7261894958421904269491016485429280),(129,1035941177416278183),(133,6641535013599545688116),(135,6936696433977102311557),(138,7969808679346279424133),(141,6678405983748827086872),(149,3468379716618840866835),(158,212945636025492529259076435972),(182,28412966733120985450618902),(198,8043501078399339872396),(200,28412966809682178847457300),(208,467994533489602041545992814728),(221,1071983720075149383),(224,9335092931777203798103),(254,14647012062339038109700),(255,11474451344426015399991),(257,11363433064927097757716),(259,1315079681783144452),(265,99517413433477),(274,886453928013460628651850924038),(275,10847144907794660253702),(287,38387195238940657437827097),(291,1491011),(294,13909313428480787251208),(298,140204712976553),(299,1387247786604797972),(300,38388006882169101775986713),(308,1769972931565568044),(311,14496727109),(313,21270224056100978138143382098443239432),(314,12483674284),(321,9408978994413220364461),(333,1612345848116011055),(336,1648378493358686271),(359,76169447754543311553478708),(362,61662338081325388810788996),(369,11843278096073809494024),(375,1148542163887808659),(386,316932297389270077608584019990),(392,810742502202318997),(393,14093889002892302229583),(416,140204511649982),(419,1013416031312748701),(423,139100905914525),(427,1337638912679927846),(434,539065757831043960501898758054120083685405),(448,14093889002891697938463),(453,140200686117036),(457,140200551833772),(459,9408979010356273168566),(464,972895731106242695),(479,80273342496835),(480,999919528296767638),(481,262474421489161483201370275844),(482,108311694327940),(483,109411205955716),(484,116008275722372),(485,124804368744580),(487,178125984538628),(488,118761014763668),(492,1044959371854258309),(500,3468379739159299039239),(503,13208337187765825708079),(504,33551454981417354465230854),(505,12027736550504854511622),(516,9297861653862831333392),(517,963883583378350214),(518,1035941177416278150),(519,1035945575462789254),(520,1035945575865442438),(526,116011832492164),(530,9334917258952988688425),(531,96718751587136349269319728),(536,20856405592772658254225414),(539,8560262142083443769477),(542,15053020595190753755202),(544,112709740839044),(546,4021867631414518071340),(547,113809252466820),(549,262472305868950137102397882384),(550,120406322233476),(551,14093884498192089227295),(561,13825794191),(562,100617462030469),(566,2251609936497483573855380341899308),(568,7140220307840622786017830919241760),(571,886471458323293278057397870624),(585,144294679032498808326202026140991415001134),(586,7140220307840622786016731407319048),(600,38690090808125926412550152),(618,63477573954810790385991253689264431166),(628,12130544221903226470881691335905116169),(636,16711950551),(638,16711868617),(640,16711868569),(647,1013431975439237273),(656,572008835561480223),(675,1540281106178498585),(685,139653010940118),(687,99517144965267),(703,139102718075028),(723,77078245421935184387170482),(724,100616454529047),(737,548888),(740,128108607766600),(743,8377256682030079525264338734268503),(744,54406347900636423118028825),(748,1148539963052540076),(749,2039977),(751,423386197419933718),(756,99135754491495030840434713),(757,15089828501747556081668),(758,1040449175090028713),(759,106390195055573523063087129),(761,128452205720740276673740808),(774,123709957988512),(775,1648386740299874350),(786,1144045712428351662),(789,15237582615368918556697),(806,222109671292980),(809,1697926882869567510),(812,14496997523),(813,8486358058453056209064),(823,316951037916410611678642102313),(847,1751936540138848260),(848,11437553313091718209561),(849,1769950938648330244),(850,1787965337157812228),(851,106115489980583),(852,1751958533056086060),(853,1823994134176776196),(854,1842008532686258180),(855,7748447747163028619411),(856,4685909891719199383577),(857,31435871731111196889497625),(858,188570405363750),(859,3547445),(860,227052842434582),(861,14352044320389790793794),(862,7785431306752970793092),(864,3318031),(866,3481873),(867,106390195064580722116526109),(868,38690312137563702892675104),(871,3449113),(873,3514649),(874,3547417),(875,3350811),(877,3416349),(879,3547421),(880,3514655),(881,3547423),(883,3350821),(884,316949223900460345140441481241),(887,3449129),(888,3481897),(890,3547433),(891,12876304794493026664514),(892,14942340130748496445506),(893,1783483730447679532),(894,1819512527466643500),(895,1842030525603495980),(899,1265544484197007380),(900,3449141),(902,76776124638460728186765399),(903,118760746164371),(905,106115422920873),(908,3547447),(909,11806776465076047544352),(915,3547457),(916,3252549),(918,3252551),(919,3318085),(921,8523409190730717511876),(922,3318109),(924,3449161),(925,3481929),(926,3514697),(928,1148557008301646014),(929,14610298737421724516418),(930,80273342496875),(931,756685010740740136),(932,900800198816596040),(933,14905541226988472623148),(934,227055460081686),(935,1724948482781536326),(937,13023977812529536008224),(940,2515281262251981717995589676318748),(941,864771401797632064),(943,1134987379439861884),(946,2596405950115504647231148992495624),(947,3514721),(948,1143994578694602878),(950,3383655),(951,3449191),(952,3481959),(953,14496727187),(955,14496800901),(956,32947139699609123953328172),(958,963850593599782998),(961,1035908187637710950),(962,684627416702812184),(963,1008886589873487968),(965,3449209),(966,139101174423712),(967,3088743),(970,810728206269186100),(971,657604719426961424),(972,3416445),(973,851279296895164548),(974,316951037510537185169835950112),(975,576530577130709023),(982,1139538264241643693),(987,10330307299411780313096),(988,1040435979809554582),(992,981897982155816976),(998,140200686035104),(1003,1761481),(1004,572010484359241759),(1010,38690090808144070837764128),(1015,116010624778388),(1020,119305602539587),(1021,38388006850631808615448607),(1026,1697904892972556313),(1030,139103321718937),(1035,576527277656399913),(1036,80273342496798),(1042,28412966809682179250135048),(1046,14094508180),(1047,188026622558295),(1048,1148545462221480112),(1049,14698610836),(1050,118761216090248),(1051,16845930644),(1052,123160269340877),(1053,1148557006153957565),(1054,123709555335328),(1055,96718751587136349269131295),(1056,1040449724912705683),(1057,14161617060),(1058,10330505479785952755729),(1063,15101141128),(1067,1035937876733272169),(1069,972861642218995845),(1076,1117012568181407864),(1082,7933005268139210096788),(1087,14429659284),(1093,96718788372538105765634065),(1097,1044959372927860885),(1098,1013428676904157317),(1104,1139514621720789020),(1109,887309742174822532),(1111,9150409303414520447096),(1112,8301958157414907936913),(1113,1396163717603188767),(1115,10367642179909596930073),(1116,14093884498194371297374),(1117,238048428613654),(1118,210560637919254),(1120,1116972980930379896),(1122,4686036011201939824671),(1123,1139538261221646472),(1124,9298023803795214139540),(1129,8302034737850428686352),(1136,139100368650268),(1142,732948758678933967724783665156),(1147,76169742915970285777748092),(1152,1139511323186667673),(1154,139100301541428),(1156,98964503232564),(1160,96718788228420168440864797),(1161,1540287703718486089),(1162,139105000063037),(1163,2892057),(1164,316941969976585239748640145416),(1165,104465887043734),(1166,846776247090651269),(1167,14093889002891697905695),(1168,28412966809682178847457288),(1169,3579060201952221798408),(1170,12618009843414641926169),(1171,869294245831483545),(1172,9408812373322977894598),(1173,3383639),(1174,31435871762645741338132488),(1175,255044061059611549399232200712),(1176,31133308234815862091358230),(1177,3383607),(1178,2547993),(1179,154485544902678),(1180,2287643980713353723924),(1181,1071984270166614182),(1182,10330568524683647590420),(1183,140203706269907),(1184,2072826),(1185,2072795),(1187,28412966823192977729568785),(1188,16846094484),(1189,139104060375188),(1190,572010484828921887),(1191,17114833132),(1192,3383679),(1193,100617462030484),(1194,4722938491705206751254),(1195,122060287959190),(1196,972892981723308165),(1197,130304208502836),(1198,10330316306611169271816),(1199,977386680309317696),(1200,119307280253000),(1201,119305065267224),(1202,106393183410099065501261856),(1203,977380085454143540),(1204,17114833084),(1205,118761350144153),(1206,2089213),(1207,105561572999232),(1208,92367433465896),(1209,140204712665269),(1210,1589822351347335190),(1211,1396149973036507155),(1212,316951037510550711912844738592),(1213,106389936675054051356319776),(1214,14093884495993535733822),(1215,140204712566957),(1216,2765617746631748925183213646807438859923283990),(1217,139103792021700),(1218,16980435145),(1219,977386682523910208),(1220,1062973770363863209),(1221,38689205319407381590360096),(1222,2892097),(1223,11843386209406458396704),(1224,8523364151435908554902),(1225,316951036920097241478629343240),(1226,118761350340809),(1227,140204713017532),(1228,977381184965771318),(1229,14093889002891697987639),(1230,130857454805197),(1231,2629943),(1232,84122639171612),(1233,106115355779241),(1234,106115489931424),(1235,900804048113434676),(1236,2072764),(1237,139104060145843),(1238,1143998427991883828),(1239,262470492037476332793191841836),(1240,118760678555720),(1241,824258248953741447),(1242,12617949331),(1243,106115624304809),(1244,77076068480927015890034836),(1245,139104999710901),(1246,14497276052),(1247,855784545856987271),(1248,16980123805),(1249,7121127828872801714200),(1250,105015844151461),(1251,3416373),(1252,16980222140),(1253,69823362176518125775954052),(1254,1148524020133937302),(1255,123709554892945),(1256,855784546259771542),(1257,6641553030194527731764),(1258,725165861937872960),(1259,36573843402994766131363872),(1260,139104194724048),(1261,65289927250955013417255044),(1262,139104194265193),(1263,1144045712428294318),(1264,1062977069301235887),(1265,194070111248406),(1266,14905446628856040898589),(1267,7969862734086948462728),(1268,905329639316308104),(1269,1139516820409262233),(1270,38690311993429820635922464),(1271,118761349914757),(1272,8377209640306557322775957288263735),(1273,2629929),(1274,4685896380920652816415),(1275,127558517072036),(1276,1017933926403367090),(1277,139101174481056),(1278,83569393803297),(1279,3449175),(1280,3137879),(1281,96718788507646093647151135),(1282,11806488217657465503775),(1283,2596405950115430860254854288506888),(1284,2596405950115504647231149126713352),(1285,140204713033950),(1286,76169447894168094276288566),(1287,684594975807307799),(1288,900803498021822473),(1289,103366375415981),(1290,139100905971886),(1291,122106193731489567728869417),(1292,100617461989524),(1293,1540300898059345990),(1294,1139538264241840329),(1295,96718788507646094117044256),(1296,62871706505693199774892168),(1297,1148541615004549255),(1298,584377824726712307332129824964),(1299,3514711),(1300,31133049917342388060495894),(1301,981897982156111924),(1302,123708011634845),(1303,316941969976585257893065359392),(1304,127558517104836),(1305,8781695134059420057773),(1306,130857454665901),(1307,12655042948649678766112),(1308,16712007895),(1309,140204578291884),(1310,9372008966515296960686),(1311,1071984268556165296),(1312,1261090910939324424),(1313,8560329705973257527431),(1314,10330613552982870114321),(1315,1017933926738911410),(1316,1071986469256175665),(1317,139102718107849),(1318,103366375415972),(1319,238048428613670),(1320,1040433780048076967),(1321,127558515990565),(1322,99135754459968184181399577),(1323,106115557138606),(1324,103915996954781),(1325,139103792021668),(1326,99517749108884),(1327,2695449),(1328,122060220588185),(1329,756683907134595081),(1330,10367646683509560049696),(1331,316941969902744220258273493000),(1332,9297920205609078169724),(1333,19647073881740212246355976),(1334,864776896871931929),(1335,18740379517029239962648584),(1336,391851654179504150),(1337,1337586683192983560),(1338,154487222747158),(1339,115461676862963292151210078),(1340,15201058439434045472800),(1341,10330424401798990340103),(1342,2629913),(1343,1261089811427696662),(1344,11437274089914821238809),(1345,38690312137562603045568544),(1346,136354475016245),(1347,819702964561322007),(1348,10330505461644010881029),(1349,127558516768901),(1350,8781695128561727701157),(1351,10330505466592283009046),(1352,10330415389651463372805),(1353,316941969976562748141802356758),(1354,14496727173),(1355,14094467093),(1356,137454121574547),(1357,11843386209406324178976),(1358,96718788372538105765691417),(1359,53199193175658590463164552),(1360,96718788228420167501348881),(1361,8194885800190729672730779431804960),(1362,118761685811348),(1363,14093889002891228225567),(1364,130857454641328),(1365,118210654806169),(1366,1337586683192967176),(1367,89464347903039054343880729),(1368,257522661479593916890608091144),(1369,249),(1370,14631420101),(1371,139101174472878),(1372,2040033),(1373,2040039),(1374,139650863194285),(1375,117657945956485),(1376,77077544414117043620905126),(1377,8302007728900404797638),(1378,1013430327178879174),(1379,869295345343234198),(1380,9150553435095270719608),(1381,869294245495963796),(1382,9408965501208202059959),(1383,89464348038143194538647559),(1384,869298644079460476),(1385,106115020202144),(1386,109413689344135),(1387,314470321470415540720478142508),(1388,8560302678878136598664),(1389,16711999704),(1390,103366241173657),(1391,1139516821214781609),(1392,972869339471618183),(1393,7969808689242353901701),(1394,77078171409751417705103480),(1395,106115154485408),(1396,1013428677173125280),(1397,1013431976446255264),(1398,1013428677844263072),(1399,69520245214845787398537369),(1400,14161658053),(1401,1144052858179518559),(1402,869299193432563872),(1403,139101174407316),(1404,16980582580),(1405,1040435979809603759),(1406,1139538264174731440),(1407,210562785665046),(1408,1148524020133937318),(1409,123709958054038),(1410,103366240837765),(1411,1035937873579024425),(1412,5132071150585555023957541598494840),(1413,1044962122310688903),(1414,972880885753053337),(1415,1013431976445870225),(1416,124807187701924),(1417,140204511650014),(1418,124806717800596),(1419,11437373174605322436639),(1420,1148555356685082799),(1421,130856984846512),(1422,1067447680156934276),(1423,15503769766),(1424,99135754491495030840434705),(1425,869295345343258784),(1426,1040432131183132807),(1427,138004548583588),(1428,9371810781190369230996),(1429,99517748904069),(1430,131403921899695),(1431,15101255881),(1432,100617462079638),(1433,9408852906269715611798),(1434,117659959222405),(1435,1148518522441531542),(1436,10920940888539839766533),(1437,1139516820409344160),(1438,4686035992508765560854),(1439,139100838797477),(1440,1148524020133961878),(1441,1148557005885464757),(1442,140203706032305),(1443,118761350307988),(1444,453139858071396603970599354503),(1445,15827545123067422515222),(1446,1135011022027219100),(1447,1148544911525994671),(1448,130857454854342),(1449,972892978166177925),(1450,140202632208556),(1451,1013431976445812881),(1452,1135007169977704471),(1453,139104060211364),(1454,963869838073323654),(1455,1148557006959206557),(1456,38388006751549868504039456),(1457,9408969986663605567636),(1458,7416406362082459566212),(1459,1148518522240204950),(1460,1040455772025512102),(1461,8486403092793753395252),(1462,1697874653382623252),(1463,15101255813),(1464,824258248953725061),(1465,1144052852475240513),(1466,123709958062287),(1467,140202833805519),(1468,116011698274436),(1469,972877035583094916),(1470,1116958681976741911),(1471,1139516820879122592),(1472,7047444454062500708488),(1473,103366241173637),(1474,2040023),(1475,140204712902846),(1476,129757941997617),(1477,14093889002891899527230),(1478,10330320812410021150725),(1479,106390194929469984516341791),(1480,139101979811997),(1481,10330424396851120906248),(1482,77078171589914098054824056),(1483,16980082875),(1484,13208337187766832390185),(1485,115457138711697588155244575),(1486,96718788372538105765789725),(1487,9408812373322977894601),(1488,14942159953224739758086),(1489,981897982156210240),(1490,62870636594536924620849285),(1491,1076487319165960318),(1492,1396149973036556313),(1493,115758115495227372037423126),(1494,1860057023371788350),(1495,118211594494100),(1496,1720445434922934319),(1497,14093889002891697856559),(1498,35725598792669729588937045891610779656),(1499,127008492937417),(1500,103366375415956),(1501,7379562373944026071057),(1502,1148539963723669685),(1503,9298127387684947132540),(1504,869298644079050780),(1505,1139516820879220884),(1506,139100369043628),(1507,1148545463832150192),(1508,140204712640687),(1509,475422778704764485921533329460),(1510,1139521219596812456),(1511,1139516820879220900),(1512,168797668150216573936684183442075429158916),(1513,14430052500),(1514,16980082867),(1515,139100838862996),(1516,1720445434923409502),(1517,154489974628456),(1518,140203236507838),(1519,70125667467947571225632921),(1520,1148544913740849353),(1521,14430011540),(1522,115465402857555555510771744),(1523,19949194611138482535448580),(1524,108312969494662),(1525,693321381599275541808357253140),(1526,96718788498638895130607647),(1527,99135754568056224505602065),(1528,972891882211819716),(1529,14429618245),(1530,127008023060630),(1531,9297974246605583335548),(1532,13490135187),(1533,257506036793989633953746812936),(1534,76473265998787457525981352),(1535,1148545463832068262),(1536,118210654806173),(1537,1135012667871666273),(1538,1396146123605008409),(1539,8043748802220925706372),(1540,33551602663459632861003820),(1541,1589788262325731336),(1542,140204712583349),(1543,14905446628855839596585),(1544,1044962122311065775),(1545,869298094457880751),(1546,38690312124036959078678560),(1547,1135012667871715449),(1548,1148548762098712766),(1549,9150287690829337731133),(1550,614085362838499057492575682680),(1551,86441664383096057816621070),(1552,14698610884),(1553,1148557008100057269),(1554,14130782456952109105184),(1555,122060220711062),(1556,4259616578594857141790073091914923799635935276),(1557,1860038328989442073),(1558,316932297389292586809755336712),(1559,13023977846617617973310),(1560,1139540459775164573),(1561,227053312335894),(1562,140202632290476),(1563,257515709381282286892631638024),(1564,106115154485405),(1565,76472860030788104652783748),(1566,16980082861),(1567,89464348038150891455676424),(1568,45944641940083268456448024),(1569,9335183041156771053688),(1570,8191327264458147487945),(1571,1040437629076996246),(1572,38385424085766964454301704),(1573,131407143190700),(1574,1117012568382709880),(1575,118211594526921),(1576,1860043274644168726),(1577,1144052852139499615),(1578,38688024583643434395533329),(1579,10367822327739895283720),(1580,12101951378659562012680),(1581,28412966787175725985407001),(1582,1396185707835744278),(1583,14093889002891899289631),(1584,38690312137547757826342943),(1585,122408425186410819356295234),(1586,119688342092277903713206338),(1587,10957658747848140128288),(1588,2109531549725444853037173026586632),(1589,1044962121573064870),(1590,136903627784388),(1591,9408965499558397796542),(1592,12987070831177568362525),(1593,12953534641),(1594,138000857333908),(1595,999917328870326343),(1596,999917328869679127),(1597,8523368657784918950023),(1598,99515802632220),(1599,7674633752568625479820),(1600,176475777458198),(1601,109413554888838),(1602,140204712665262),(1603,70126220951332925597876358),(1604,972892981387763859),(1605,8191327264457543311495),(1606,2941209),(1607,140204511314095),(1608,17114833101),(1609,2040009),(1610,963817602948472855),(1611,1396151622303997977),(1612,999917878962176071),(1613,9334921801040758481065),(1614,1612345848116158543),(1615,1139538263033618577),(1616,96718788228420167769726993),(1617,106390194929463386641268767),(1618,9408663734191960457385),(1619,1148538315999994054),(1620,3088737),(1621,106390194929471082819952657),(1622,17114652870),(1623,1035950524204638342),(1624,7969898762884168753285),(1625,76773873933023405013319830),(1626,140203236270257),(1627,89464347903039054343864345),(1628,7969817696441138839687),(1629,38689205319407381590048790),(1630,2109625643747786017821062689267729),(1631,905329639316308121),(1632,69521204589670402100478086),(1633,1396172513025007638),(1634,2039961),(1635,972865490711117959),(1636,4722803382616873754649),(1637,14698446996),(1638,98967321780264),(1639,127558516908205),(1640,106390194929467234999345183),(1641,15839584420),(1642,1148545462288638128),(1643,139103389163716),(1644,139101711401124),(1645,14497161364),(1646,12618036868861838041110),(1647,8486358058452854882472),(1648,140204712665245),(1649,57430728741758966143418408),(1650,1139540463667609764),(1651,15101214921),(1652,15101255828),(1653,227054990180374),(1654,10330361346455935025169),(1655,1035925232349929606),(1656,69520245214845237038596230),(1657,1062977070509400240),(1658,38690238350585758451236886),(1659,1148557008100139191),(1660,31133418946813199529615377),(1661,1540278906014588953),(1662,12618036865012607426579),(1663,137454457340082),(1664,14497235077),(1665,106390194929469983778119705),(1666,887312492832915590),(1667,127006747730084),(1668,10330415389651731947542),(1669,10330613566177009647636),(1670,3468379716618840883220),(1671,106390194929469984247906335),(1672,140202632265903),(1673,123709152469145),(1674,8707908164910736375976),(1675,38387859308204417270284320),(1676,123709957603473),(1677,127008761307337),(1678,103366241099924),(1679,1139516821214781616),(1680,65894021054729772913016965),(1681,13909313446075121041416),(1682,1148548761964372158),(1683,140202833731774),(1684,2150098845719631791801134055735300),(1685,1148541614736162970),(1686,140201759989950),(1687,569519521424225367597751271558),(1688,8560307171481238175876),(1689,139104060186781),(1690,96718788228421268220936221),(1692,139104999710877),(1693,130306222104724),(1694,1148557009979424961),(1695,106115020169369),(1697,13490364569),(1698,14497276037),(1699,972895731106570390),(1700,8302007716801951219860),(1701,2596462895357311828762590961721369),(1702,136903291773076),(1703,67103352950441143683924100),(1704,38688024583653881769361430),(1705,96718788228421267012976657),(1706,140200618459200),(1707,1062977069167222960),(1708,1396185707164459033),(1709,2040024),(1710,2547999),(1711,999917878962176135),(1712,3468280650071825137689),(1713,76773910655343426886090804),(1714,123709555318944),(1715,139104932790420),(1716,10330505461644010897425),(1717,17114652838),(1718,981897982155882520),(1719,118761349947545),(1720,14429692057),(1721,8560262141533687939208),(1722,8560239617486827618436),(1723,226507986247784),(1724,118211594494148),(1725,106390194929471084095070233),(1726,14429888665),(1727,139104999710893),(1728,127008022798471),(1729,99517749035161),(1730,8301904127413720400020),(1731,792374717153412948367394471956),(1732,96718788228420168440864793),(1733,7969898763983680381063),(1734,1062977069368484009),(1735,16980123829),(1736,31133308234815862091358239),(1737,100617461899397),(1738,70126220906302428560302276),(1739,139104060375236),(1740,139102718140621),(1741,1396185707164459030),(1742,16711876777),(1743,1148555358832697527),(1744,16980025517),(1745,99135754523020228232028167),(1746,62871706577752443885592712),(1747,7563957791726800871560),(1748,16980025501),(1749,127558516842665),(1750,1139516820879220889),(1751,15101313225),(1752,99516138307731),(1753,13154754729),(1754,100617462005910),(1755,9298172442926567202940),(1756,76167972019532010070442038),(1757,1396163717401862169),(1758,1860034479021023257),(1759,140204713132254),(1761,905316444572688532),(1762,106390194929471082820001809),(1763,1540300898059345942),(1765,4685936913316292403231),(1766,15237587135461220425759),(1768,1540282755445891091),(1769,123708548587677),(1770,8301827550826086908040),(1771,31133418915280303409061913),(1772,1121511769090990233),(1773,1139538261355962537),(1774,968374537145360519),(1775,1540287703248609302),(1776,945866436022542470),(1777,4686017978110256078873),(1778,1540300897387995167),(1779,59243416400319521383055493),(1780,139652338819167),(1781,65591346981561035033682073),(1782,138553498476640),(1783,118759403970713),(1784,138552827387990),(1785,118759873749140),(1786,85771571437601),(1787,15101255876),(1788,76167787439489182427676696),(1789,8264843959344669401113),(1790,15235317908),(1791,10330568530181138620424),(1792,12987084341976450572320),(1793,17614238560735380151456110419145769004),(1794,119305065381912),(1795,262463237744553761983627837444),(1796,86441664369572614550757395),(1797,10330469431197724491796),(1798,9298059812248247607377),(1799,572010483352567839),(1800,1071984268623061157),(1801,115457138711697588155506750),(1802,1008926177124515936),(1803,262470492037476332790507159556),(1804,8194885800189954724829349793832992),(1805,7121298999746992775313),(1806,9408852910117267636248),(1807,999917878961954963),(1808,16980476083),(1810,71939646596761015184359593),(1811,127007486189734),(1813,864795044384989340),(1814,8560329705974398263431),(1815,9408965508355497320620),(1816,93998705134287252797775901),(1817,38688024574643932124913686),(1818,110514073182356),(1819,13490135173),(1820,972891882211819653),(1821,115461875736709),(1822,1022421581635739802),(1823,316941969902744238402564390944),(1824,16980148393),(1825,1071984270166999175),(1826,15839584452),(1827,810739200848347188),(1828,9408974452871380934695),(1829,972865490711109768),(1830,1396172513494884393),(1831,62870046285209169761992837),(1832,972865490711019653),(1833,76473118397796776538341508),(1834,11363464594522200317977),(1835,1860034478551121945),(1837,1139518469944688692),(1838,1135026966690889852),(1839,8707908162161353261224),(1840,107764287611028),(1841,7121294493398921978023),(1842,96768366002340),(1843,981897982156013608),(1844,15089914069593136472110),(1845,1144014922813980820),(1846,14905446628856040955950),(1847,1860043277261791305),(1848,139101375635620),(1850,1445712111543705673),(1851,84628017435285879810891796),(1852,127006747828393),(1853,12483698857),(1854,20771337592410081520240230993746149422),(1855,2535563670948496279326200072478766),(1856,103366375415977),(1857,9371837802787327950950),(1859,981897982155915292),(1863,106115691372716),(1864,170435509936150),(1865,1040432131384615062),(1867,6641507992001781465140),(1868,905329640121639048),(1869,96768366002312),(1870,130857722839209),(1872,1040424433662099591),(1873,882798445898727448),(1874,869299194305134752),(1875,4686035992508765560857),(1877,1139538264241578153),(1878,1044962122311000230),(1879,9150598490336890331256),(1880,9408970011955795984558),(1881,38689205310397432080031775),(1882,9335183041156770922616),(1883,1062963875161702575),(1884,9150337241971252297848),(1886,16980082862),(1887,815247201072816281),(1888,1035937327917416615),(1889,846776247426293908),(1890,815247201408360596),(1891,1013424827203485712),(1892,123709957578897),(1893,139100369002649),(1894,1148557008704356559),(1895,9408956494009484279928),(1896,139103724544169),(1897,139103388999849),(1898,9335183032362355490985),(1899,10330568530181138620436),(1900,8560226109437797523465),(1901,7379521872338403491912),(1902,12102005421855090458692),(1904,8560329705972452130982),(1905,626472620400485963268558086175),(1906,1116958684795887703),(1909,139101174464672),(1911,99135754568056224505733137),(1912,140204712779966),(1913,1387212592636002324),(1914,4685864824934183936020),(1915,69520355926840925008314536),(1916,154485075001366),(1917,129757942767783),(1918,1116958684124471319),(1919,8560329705973257265287),(1920,139101711376572),(1922,8560158547195238596744),(1923,77077581330138582339649705),(1924,9335097463417129640105),(1925,9335097442526072209438),(1926,1116958684124225559),(1927,869295345343234214),(1928,981897982156275784),(1929,38690312124049053706543129),(1930,100061396803607),(1931,9372085506265666535496),(1932,139101174464689),(1933,139101174423733),(1934,8781695141208057848015),(1936,8781713156156658827439),(1937,1148557005885464733),(1938,139104060399804),(1939,9335183032362355581100),(1940,16980590797),(1941,2576128490155799620174094575067180),(1942,9335115478364522381480),(1943,16979968157),(1944,7084410015749225414812),(1945,1062973770028261549),(1946,5792966772361092276360),(1947,1265559328208117785),(1948,1044948926493753519),(1949,10330505479785952739345),(1950,1130507972356915350),(1951,139104060465340),(1952,702645111263600673),(1953,5679649156072255238051612384763926),(1954,140204712976559),(1955,1013431975841890449),(1956,38690312124049053907869718),(1958,8043708269819782529054),(1959,16980402364),(1961,1117008719890710648),(1962,118760410488965),(1964,139103724535976),(1965,14496800915),(1966,316941969718276779521580670996),(1967,140204712976577),(1969,127558517194885),(1970,38690090668519286236192788),(1971,100067638714422),(1972,105565196853312),(1973,1139509669892243528),(1974,1139516821348810909),(1975,12080586782),(1977,98966248038424),(1978,15503794340),(1979,139103389196452),(1980,123157382897760),(1982,105015844151468),(1984,6491000021666615231900341082775577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2540566,get4 s2540566 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2540566 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25162fa85c11a29 0x14ec2908d1f1119 0x24344138f191a2b 0x30e4b680e90186) (w 0x18ca074c13918a1 0x30a628c7c70942 0x1a5445140c38c92 0x1a444534d1f921a)) (q (w 0x30c68fcd1f0d3a 0x2d2c38b40c392da 0x22325a5c1391b76 0x32f43e14d379b22) (w 0x16f469b878d03da 0x144a65ec96107ce 0x134442e8cbd179a 0x2f3629d82f10ac6))) (q (q (w 0x3a725bfcdeb16fd 0xb7429d89810bea 0xeec159862e9303 0x16dc78281710bea) (w 0x1c64187821b1302 0xe1409c84db0eaa 0xd2455b8b7f111a 0x25841f382dd0a76)) (q (w 0x201a187cbcd1352 0x714098835b02da 0x310a0b6c8270fce 0x2e4479786711e72) (w 0x22341c28b4b100e 0x144c2f1816d15be 0x2f3416e830f0fce 0x209c29d856309a2)))) (q (q (q (w 0xe340b487b8861f 0x2adc290888d0f1a 0x148647c853b06b2 0x345416b83af0f71) (w 0x2534446878d02d2 0x209c187852111f2 0x17ec5844521921a 0x172c0b686750ce2)) (q (w 0xc3c47c85210a26 0x243429d856309a2 0x30e061896d0c92 0x30e061896d1a3d) (w 0x3c5a0b6c4290c69 0x2f12187c1391262 0xd546d08f4f16d2 0x57407a8d1c8853))) (q (q (w 0x1fac1b58dbd0d96 0xc3c4308d3f136e 0x312a187c13906aa 0x3c645cb862f0f5a) (w 0x23f42fa857d0b82 0x202c0df8355061e 0x3a3a187c87b1b52 0x7dc17083b5042a)) (q (w 0x22445e78ae71b5a 0x20ac6d48355061e 0x13444b6887b1bd2 0x148634880c30ac6) (w 0x347c3d6c6691aa9 0x2912290c69d0a42 0x1b0460747b9826e 0x60423a803f0172))))) (q (q (q (q (w 0xb040d881b509b6 0x1c5c1cf86e1144e 0x87c0748b170e3a 0x22ca01fc3750272) (w 0x3d1447c40e99266 0xcb450a8291007e 0x201c0df853d11fe 0x2234451885d1b52)) (q (w 0x21dc4b48827181a 0x144c2f1816c807f 0x28520b6c4cd0992 0x21da0c0c8771792) (w 0x1bc46a44759d96 0x842f186e18f86 0x24fc434847b0c6a 0x58407a816d0976))) (q (q (w 0x7e46de86cb1dae 0x6fc26884750fce 0x25fc6488da9100e 0x303444683750272) (w 0xac430c834d1cf6 0x209c451803f0302 0x25a443b8a150ac6 0x1484061887712e6)) (q (w 0x5b608c8af6807f 0xb841da8da11d1d 0x372c4468ae703ee 0x21741aa88271b52) (w 0x327c30a8bc48303 0x23542e484b30c6a 0x5843e1807305c2 0xe146de86cb148a)))) (q (q (q (w 0x4c46d48807037e 0x8ec56a842888eb 0xb9408681211182 0x23e423a888d1786) (w 0x21740b687e70302 0x26ea0c0c8270ac6 0x2fa214c3551d6a 0x83424488c1009a)) (q (w 0x9ac15982b105d2 0x10fc76182fb0602 0x9b41cd44758892 0x230403b80bf04d6) (w 0x128423a810d0242 0x326c214843f0892 0xb744d289b703ee 0x24341aa81811a7e))) (q (q (w 0x134401f8d1f0ab6 0x148443b8da90ac6 0xe2c41d403f8186 0x30e4b480bf86b2) (w 0x6062fe82810c65 0x358201fcab3007d 0x48c266426d81c6 0x34003800b0792)) (q (w 0x2d2a1cdc601156a 0x1c1c0b14429870a 0x390432f8ab488eb 0x3a442d845219282) (w 0x17f6542886e8b93 0x2032383c64910f5 0xfc2fe483b83e2 0x25fe31d84c6929b)))))) (q (q (q (q (q (w 0x260626680f504ad 0x18344d2c4850c65 0xc44266460d893a 0x31cc75b43118b22) (w 0x12741a4c349156e 0x197c1888a85956a 0x19b41ac86390c76 0xfc2fa85fd0cea)) (q (w 0x2b7e2a68b1295ab 0x37fa57bcbeb11a9 0x2da646a8b0980e6 0x3da25bfc96d0e0d) (w 0x39325c8cb7f0d26 0x71c446839f133e 0x209c3e1831506fa 0xae415182cd054a))) (q (q (w 0x2ad430d849d0c66 0x2174196831104ea 0x297c57b42a59146 0x1f9c03980fd083e) (w 0x6dc24285710a0e 0xf3424e860d0302 0x201c7bb8b5b10d2 0xa941b182850502)) (q (w 0x23e446a85bd07ce 0x2e4442e8877121a 0x18ec330865f19ce 0x26a47ac8e210c72) (w 0x25342fa896d1282 0x25b4479418195aa 0x23bc6c7889b0d26 0x3d3201fc181007e)))) (q (q (q (w 0x209a142c00b000e 0x161c17e42a59dea 0x2ad424e861b0c5a 0x17ca1b1c63b099a) (w 0x2d6c36888fd079a 0x3d417b816319a6 0x73c2df807306c6 0x25c43f588d9178a)) (q (w 0x368433488e112de 0x197c2fa8e2112da 0x339c68989a906aa 0x7d24a6c9410c76) (w 0x186c41e8633059a 0x2d6c5d184c5093a 0x2f141b182f71eee 0x36846d4894d0d26))) (q (q (w 0x197c31c85f51c42 0x18ec68989a906aa 0x131601f81811282 0x23e41e685b70be5) (w 0x334c5ad858d0da2 0xd8c07a82f715ee 0x23545e281cf00e6 0x217445188070fce)) (q (w 0xd546898ce7098a 0x388431c863b0cbe 0x36842fa89411352 0xfe0c08da9007e) (w 0x9d20c0cab71d79 0x19847558e7b13c2 0xd8e2eb85f50c72 0x131616e89e1156d))))) (q (q (q (q (w 0x35a22f9c3911a49 0x15244fa499f839a 0x27d6254857093c3 0x7360db81cd11a5) (w 0xd8e4a083630a41 0x142c4ca403f807e 0x297e1e484c691a7 0x34ac6898d6f0059)) (q (w 0xb628389690976 0x2b5610f83e70d65 0x2bde28381f11079 0x3cc22f9c6230be5) (w 0x11f4696893f1a26 0x141c41e857103ca 0x10142da4b918aa6 0x15c2202c6210472))) (q (q (w 0x188628185b5892e 0x3d4a5cbc0e70245 0x15c2310cce70c42 0x2ada251c5030946) (w 0x1b2c6ff4bc38452 0xf8467d4bc99b7a 0xfe559803e979b 0x25fa5f5c5051acd)) (q (w 0x160e33a86710b06 0xe6e55a839b1b2d 0x3ca4621c00b0791 0x131c7ad87770c76) (w 0x3b5a1cdcab50736 0x1e32625c3751e6e 0x154c7664c9b83e2 0x2f261bb8bc8993f)))) (q (q (q (w 0x1b2c2d9892b1799 0x4dc53781610436 0x32f66d08bc4979b 0x1e3268ac5bd15a9) (w 0x1be46074d3783da 0x37a4187882a9a83 0x7443f0430f89a2 0x7443fa4d559006)) (q (w 0x36464f28e189acf 0x365e247852b0ad9 0xdcc6d0c2bb074d 0xdc469a4d919b22) (w 0x5d425e86bc9a6b 0x25cc3d641758992 0x142c71b81748f5b 0xe1409c895482eb))) (q (q (w 0x25ce0e58d0e92ab 0x166c14e847307e1 0x4ec33f83071436 0x254429d8dc706ee) (w 0x38ea09dc9331256 0xdec6d0429d87ae 0x26a41aa8ccc87e3 0xd5438344739096)) (q (w 0x25bc4b68d0f9352 0x2dac76e4da18cd2 0x17541e6863310d6 0x2514796831118e6) (w 0x26a42fa835506b2 0x2504330863b0c72 0x18cc2508ab496d7 0x1ed408c82cd099a))))))) (q (q (q (q (q (q (w 0x128653681d50faa 0xb342ea8bbb0f69 0x15ac24586330c5a 0x36a465e88a10942) (w 0x18143248b6b10ca 0x26a431d865f0cf2 0x368429d85f51282 0x1d9c39e878912a2)) (q (w 0x128601f86510f22 0x18b61aa83491455 0x25044d4863917f9 0x16dc21287b58bea) (w 0x1332212c4730942 0x3142250cb5b05ee 0x16fc4eb82b90582 0xf5455a88d90c36))) (q (q (w 0x32f447081d70942 0x17d4334897110f6 0x250432f863b12da 0x18ca470c9a9065a) (w 0x1e4415c876712ca 0x215a4b2c65113ae 0x186c4b285b71e42 0x1fc41ea8ab503ae)) (q (w 0x211c6d48cbd0942 0x18ec31c85f5007e 0x26a419689410cbe 0x25c632488e10a76) (w 0x1fcc6b78e6f12cd 0x25940ee81d70fa2 0x1e244a886790c0a 0x251443885bb0ca2)))) (q (q (q (w 0x250431d85f5007e 0x238429d89a9065a 0x1fb24a2c9710c92 0x19e4302896503ae) (w 0x19443c48951154e 0x3c824b2c53b007e 0x16dc42b8cbd0c26 0x12841ea8ab512ca)) (q (w 0x192447089451b52 0x18e431d865f065a 0x10942fa89411352 0x193c6c785fc884b) (w 0xb3413a45fd884a 0x2544553881e859b 0x23342df86510f12 0x192443784a107aa))) (q (q (w 0x17d401f89410c76 0x23cc2fe889b10aa 0x17f64d4842512da 0x23863e481d50f4d) (w 0x38dc0f68d8b1031 0x1eac3e5850b17f2 0xeea4a2c8131036 0x142c263496583da)) (q (w 0x25fc338496787aa 0x25fe2df87e492e3 0x1332536c50b168d 0x4c0cb4b5b8232) (w 0x1b7c36a80fb02c6 0x65e37b852e8027 0x5ca0bac82f02e9 0x1a45c646f780ea))))) (q (q (q (q (w 0x1a60348a90905f 0x1e24548c95117c9 0x241a5b5c7910ece 0xaf41d44b8d97b2) (w 0x14ec7374bbb8676 0xa86150867897cb 0x1caa5fec113099d 0x44c0ba4c518d3e)) (q (w 0xf542858bfc82eb 0x35be46c880b17fb 0x38d26d0c64910d5 0x14ac5e84dad87aa) (w 0x18540c04bd18a4a 0x15ac24586351b77 0xc3e4b6830e9b83 0xe1c33f4dc98c92))) (q (q (w 0x2e2c5d984929b97 0x2f641c0837d140a 0x392c08b875a8927 0x21f40488dc31b16) (w 0x1fb25ecc897130e 0x75c0bac81b02ea 0x23479a4d8b8396 0x25ba6e1c7bb0ffa)) (q (w 0x19a407489551b92 0x3b2c7b7496f807e 0x19443c4842512de 0x17b4438496f807e) (w 0x1344489864910c6 0xfc32887891256 0x25bc2128ecb0826 0x372674188908bdb)))) (q (q (q (w 0x225c4c383d517bd 0x2f7e2eb85f51b1a 0x142c04885dd0871 0x126c7434dcf87aa) (w 0x142c6e784a71842 0x126e3fe87a907aa 0x26fa253c48b17bd 0x269c3a483370e36)) (q (w 0x368238dc117020e 0x1e4c393871b12a6 0x122c6e78881094e 0x1e443b3856b12de) (w 0x109401f86510bda 0x35bc5b584928e37 0x1c9c0a985c312da 0x15ac3c489510f26))) (q (q (w 0x1e443b3803f1c02 0x373c253871b1036 0x1d9c212856b0916 0x17b401f86510f22) (w 0x2f640a989448927 0x129e0db81bf03aa 0x22043dd809d1db5 0xd6c6d68dc30356)) (q (w 0x5d40e4849b0226 0x362c0db8bd9094e 0x17b44b78493036e 0xfc32887891256) (w 0x11f42904175884a 0x72616e8d8d0c5e 0xf3a249c5f50bae 0x5e210841b002e)))))) (q (q (q (q (q (w 0x2412253cca90ca1 0x14ec21286491d96 0x134c2e4417582ea 0x18fc50e44d387c2) (w 0x21ac6d487fc8b93 0x1c6e09b8d088bdb 0x1eee07f80f90d59 0x14ec01f89550f95)) (q (w 0x24160ba896d0fd6 0x1e244958de909ad 0x134448281370ca2 0x1e22482c96d007e) (w 0x3a024a2c6511856 0x10943ea87d106aa 0x19240ba89050fa6 0xd7c6528a1492df))) (q (q (w 0x1f4c2128e8105ca 0x1f6a4d3c90502ea 0xf341ea805d125a 0x83c2eb8e71118e) (w 0x5d421286490fa2 0xdac57f897c918f 0x3a4c1188315024a 0x10944b788c70fc2)) (q (w 0x1fac48287d305ca 0x5d432487d1134e 0x231c29e87ca918f 0x124c212417582ea) (w 0x21c2249c64910ca 0x1c62148c78c92 0x19242e8887a925b 0x124e0ba849312da)))) (q (q (q (w 0x39ec114820f1cc9 0x124c740834d142a 0x14f4409434d884a 0x25be2ee89f68927) (w 0x1e244958a8709ad 0x24140ba803f0ca2 0x5d61a689050926 0x3b021a6c03f12a9)) (q (w 0x2444f48435055e 0x22044cc89dd07aa 0xb742dc85950b6e 0x24477d89e88927) (w 0x3c2c40d85f5156e 0x16dc2128493069a 0x3a8a1a6c1750b72 0x19a41a687db07aa))) (q (q (w 0x1c1c21281750b72 0x3084005434d92da 0x45c24c84a50eb6 0x15fc5ef8bf907aa) (w 0xd343ea8987112e 0xd360ba85b9084a 0xd361a6853b16fd 0x221c410895511f9)) (q (w 0x16dc78489a88aff 0xfc2688de90afe 0xd344b6842502ea 0x1314290434d9ed2) (w 0x256c4358f01098b 0x19242dc85b70cd2 0x6c4638175084a 0x3da41a68153007e))))) (q (q (q (q (w 0x15fe33b8b7e869b 0x241622e845b0b15 0x14ec09d8a791b9d 0x1924431887b10d6) (w 0x16e41a68425007e 0x4ee2bf8f7302ea 0x15ac4ff84151435 0x27c44cd87610f42)) (q (w 0x21ec438853b1ed6 0x16dc01f864910c6 0x4ec2bf834d02ea 0x218c11f887a8277) (w 0x4ec1a6857f0c92 0x4ec0a9801b118e 0xd54588413b807e 0x3b2c1078ed30faa))) (q (q (w 0x1f6c1ea8cd8869b 0x16e42128ecb041e 0x2554785441582ea 0x225c46c83550a76) (w 0xfc1078e7107aa 0x15fe0ba85b7084a 0x21f444083551e01 0x5d42dc87ad0afe)) (q (w 0xf5411f88d892fb 0x16e4212820f1ce2 0x25b420a897d02ea 0xf5473849878276) (w 0x16e44c38881041e 0x261e09d8175084a 0x266609d834d0849 0x23f429d89551041)))) (q (q (q (w 0x10642bf4955807e 0x1b2c3b081610ad6 0x5d401f853b0c56 0xc3c453457f826e) (w 0x3702187c2f10afe 0xb7429d8f1513c6 0xc3c43e8891110e 0x109401f87ad1332)) (q (w 0x261c09d81750b6e 0x15fe0748788861f 0x3b444cccecb0fc1 0x269e4c3813b084a) (w 0x25b447e853b1e91 0x10947688137007e 0x26fc7688886937f 0x10944c3830f134e))) (q (q (w 0x166426d413b8276 0x32fa187c92b0d72 0x36822ccc2dd1676 0x2e8a4c3c1750b72) (w 0x16644698c210932 0x16661ea850b1b9e 0x363469984b31be9 0x162c31f85990faa)) (q (w 0x16dc463898707aa 0x10940db85f502ea 0x225c69987fc8b33 0x22746998d54930f) (w 0x34cc25987a8934f 0x16e44c388151b1a 0x7440e281db134e 0x10942fa859902a6)))))))) (q (q (q (q (q (q (q (w 0x25522ccc1750b6e 0x4ec2cc87ad12fa 0x1f4c6998d668b33 0x21f444384930bea) (w 0x4ec0ba84250b32 0xb7478483bc8927 0xd340db85b71ed2 0x124c21281750276)) (q (w 0x54c768801a869b 0x109401f8493069a 0x126c5fe8da08037 0x231c2dc8f73084a) (w 0x4ec0ee81df03ae 0x26621a6c01b02ea 0x774212834d082a 0x266a1a6c13b0036))) (q (q (w 0x185471283e10e9e 0x1fcc29d8c3104e2 0x15f4755864910f6 0x16dc21282550bea) (w 0x3d9c01f81d702ea 0x3b441a6813b0036 0x234a00dc425069a 0x11e4208800b0b92)) (q (w 0x2446e78c21086a 0x72209dc3d50a16 0x16e444b41c98bea 0x4ec0e48255913a) (w 0x5d42db842509a2 0x2c1e5858a8393 0x11f40068ab5000e 0x363431789431b32)))) (q (q (q (w 0x144c12a85f505ba 0x3c0212ac5b70c9e 0x3da474783151786 0x36cc6ed858b0c82) (w 0x7242fa825507aa 0x16dc212856309a2 0x7020e4c01b02ea 0x23c768858b1396)) (q (w 0x72412ac5f50afa 0x16dc212803f09a2 0x23620e4c01b02ea 0x21aa138c8fd0b72) (w 0x1f6a1a6c8710b72 0xd3220ac7e10b72 0x1f42249c1750c92 0x126e38386490ba2))) (q (q (w 0x37f433980f51de5 0x25b424d45998c72 0x16dc26884930276 0x376c21281c902ea) (w 0x6c0ba85b7084a 0x109401f84d104aa 0x6e00d81750b6e 0x6c406864913a5)) (q (w 0x208209dcf730bfa 0x4ec239881b15aa 0x19443c4892b1bca 0x18ec6738857007e) (w 0x17f45bf85f50cda 0x2b543ea413b9ece 0x212c43e889d112e 0x19d409d83551a26))))) (q (q (q (q (w 0x19b431d8ce710ae 0x28aa09dc5fd0bea 0x15dc55a84a91302 0x266c15c85310c1a) (w 0x1c9c35b8951084e 0x1f943c98789036e 0xcb401f83770ca2 0x19b431d865f0cea)) (q (w 0xf3452a41758bea 0x2dfc0ba8f668393 0x19b431d8ce710ae 0x5d609d85fd0bea) (w 0x1f9415c81b70c19 0x1e4c3938377084e 0xf9c52a42558ca2 0x221c44087d3084b))) (q (q (w 0x1e4439e82551092 0x12841e68ab50ca2 0x4ec0ba894d1a26 0x18ec32f8ce710ae) (w 0x17f433a866d065a 0x3de209dc03f0bea 0x2e8450b41758036 0x73c0b187e50752)) (q (w 0x19443c986d50e4e 0x19840b28cb284ab 0x25b4710894b1c56 0x5962fa89a91282) (w 0x20ec283880d13aa 0x1274324862c884f 0xd6418883db156a 0x18ec31c89a90bea)))) (q (q (q (w 0x2602249c9410cbe 0x21941f3807318b2 0x250431d8493112e 0x1adc39e8f73199a) (w 0x109c32887930f22 0x17f409d801b007e 0x16244a5442790ae 0x4642838d83099e)) (q (w 0xf9c0e4449b85ca 0x18ec44b87d50942 0x26a44a0847306aa 0x19443c8873d0bea) (w 0x4ec01f84270936 0x22720e4c8570bfa 0x109e2fe81c90926 0xb2c21383551825))) (q (q (w 0x4ec0e4889d0302 0x20340f281648393 0x206a0b2c39d0a0e 0xc42213c3cd084a) (w 0x109c41043119e66 0x2a9c4078f730622 0x25045bf86390c76 0x254439e85f51352)) (q (w 0x59432887890f22 0x215c2fe813b007e 0x368c12a41658392 0x23d4467880300e6) (w 0x203c3e58427116a 0x18ec2508aa7079a 0x26a44a0894d065a 0x1e444a8873d0bea)))))) (q (q (q (q (q (w 0x36a424d86510f12 0xfc42b81c902ca 0x289209dc5fd0276 0x5962fa83d50baa) (w 0x2a9a0e4c5031495 0x12bc0b24255807e 0x13442fe813b0a06 0x5963c786508277)) (q (w 0x35d2213c5eb0e61 0x2e844f24473822e 0x120e24180da8927 0x126e21c804d085d) (w 0x9522e4c1210f09 0x1294003425592a2 0x7420f45d18932 0xb455a84ce8bd7))) (q (q (w 0x180c4b485071722 0x2ad452f460d929e 0xb408381170016 0x25a4283860d1722) (w 0xb64a786030c02 0x194209dc3630275 0x6e40b0460d900a 0xfc386462d8262)) (q (w 0x1e3e1bb8dbc8e9f 0x1d340b085310399 0x212c44b87f700e6 0x1eb60de87ca839b) (w 0x2f12410c4051ad9 0x1aaa44eca15167e 0x19ca45acba11512 0xc0431e86431a76)))) (q (q (q (w 0x5d2463c35515ba 0x5d609d85fd1da2 0x19ca2fecf590275 0x101450a8bcb0b12) (w 0xf6c1ef875b1746 0x18ec32184bd0976 0x46468988c7099e 0xbc42be86690a0e)) (q (w 0x1e2436a81cc918f 0x16fc09b86510f26 0x2f5c1aa884b0faa 0x5d42fe88c7007e) (w 0x2f5a0e6c1930276 0x7362fe81cd1142 0x1f542df8bdb1ced 0x20843c248d39096))) (q (q (w 0x3d46c788d29043 0x17f4463803f039a 0x20520e6c13b02ea 0x1e4c36a88d38c5a) (w 0x212c2df80730ca2 0xfc5eb83551142 0x19a409d88c71882 0x5d42fe82f1039a)) (q (w 0x338c1c6889c9143 0x212c42482e5179e 0x3d940db8eea929b 0x180430182751042) (w 0x26ec33a86610cbe 0x208601f857d06aa 0x1f543fb807311a5 0x19443c986d51042))))) (q (q (q (q (w 0x3d401f894d0b7e 0x22840868121023e 0x4ec0ba85fd118e 0x10145e241cd839a) (w 0x180430187491e22 0x19d432f810d0242 0x225c1aa89bb17ae 0x4ec2be85fd039a)) (q (w 0x704016870c839b 0x6e09d801b007e 0x17042fa8efb1d59 0x6c09d8a150afa) (w 0x26a40ba81cd073a 0x24ec154825e8037 0xf1452882751616 0x6a016c2e905ce))) (q (q (w 0x6e09d898506c6 0x4ee16186a90e01 0x9d20bac371135d 0x199460885ad1466) (w 0x32d434186390cc6 0x240a0e6c38f0c22 0x1924439425f8c8e 0x17f6044885a880b)) (q (w 0xb94300c1211655 0x52c3a2864910e6 0x208646f88890292 0x854322835f1621) (w 0x197425c82e5166e 0x191c324890310e6 0x237c4448821120e 0x20845c288fe9043)))) (q (q (q (w 0x13bc272482191be 0x246c202485b8972 0xc421a48a1828e 0x13fc43a809113b6) (w 0x16ec2dc885911a2 0x168c2cf83e10b6e 0x1012018c1470bce 0x86c27fc31905ca)) (q (w 0x1a018c1470062 0x287425f87451a36 0x23444c888410afa 0x19440a385b70b7e) (w 0x13fc118823b10b2 0x1e2c3b7803111ea 0x22841b5867b0f42 0xc612f81470bce))) (q (q (w 0x1a4444f8c9b11d5 0x222412f80310d26 0x160a018c50111fe 0x13bc6fb8943150a) (w 0xd8c3da425f8bea 0x240c44f88eb04be 0x23fc34586930d22 0x184c5a8425f970a)) (q (w 0x5245b7874489ff 0x222446f8b030296 0x152c55a8df68a03 0x140646f85010a9e) (w 0x19dc5c685431045 0x3d40928e6a8b07 0x208c0e2816302c2 0x1cc2c187a50daa))))))) (q (q (q (q (q (q (w 0x176c42c84fd11a2 0x23d227ec67711be 0x16fc2dc88591da2 0x1e244a885828b47) (w 0x1f5c46885a30ca2 0x13f447f86471206 0x237c12f88eb11be 0x1404202825f8fc6)) (q (w 0x222446f88210062 0x2be43258902880b 0x97c20288ff10e6 0x237c41080310a02) (w 0x11cc26340319112 0x213c46b425f899e 0x77c2b5440591e2 0x13f61558af488e7))) (q (q (w 0x1082280c01b1131 0x1b5439e816118f2 0x7022c1c7930f22 0x1924436478b807e) (w 0x7640e187aa9043 0x210602c831c9047 0x227243ac54d1b3d 0x1c344dd8bcf0b9e)) (q (w 0x248436583e711f2 0x2354486806f133e 0xfc2b7850319ee 0x201c0f987c3036e) (w 0x3b8c3f3813103d6 0x2ae400d8563104e 0x19d42c489708b9f 0x38e2386cbcf06aa)))) (q (q (q (w 0x188461d849708fe 0xf9c4904621887e 0x23e431088d500de 0x250c38681c10736) (w 0x6c55c87e7007e 0x1f0c0988ee30b9e 0x6c55c88270fce 0x7063c681f3036e)) (q (w 0xe6a2dac54f0b69 0x13bc5b78c1d0a9e 0x353a2e7c8e30972 0xe6c2a7885b1c3e) (w 0xe6e25c84ef16de 0xe6c55c88210b9d 0x7060e08f1b1286 0x31121cdc4810c65))) (q (q (w 0xf222e7c54f09ee 0x173c6458e1f086e 0x153c27b849707ea 0x298c5088850892f) (w 0x1886036895c8b9f 0x28aa0e0cc9b0381 0xc0a6470d8952 0xfc346890a9043)) (q (w 0x103e271840e9113 0x227630e84010b59 0x22860a581490789 0x560b0801502b9) (w 0x231e1bb868f1aa1 0xf460f8d5d162d 0x540b080010072 0x3a462586cb04da))))) (q (q (q (q (w 0x35aa01cc1370a7a 0x131a01eccad00b2 0x173476a4059956a 0x85c58a8a8a8b9b) (w 0x23d6291843c91a7 0x3ca49dc11f19d1 0x3ce26082ed0292 0x1392260c293060d)) (q (w 0x1d1a4a6c3c70792 0x16fc3af87831da2 0x194432387950b72 0x5bc735494f8c92) (w 0xcdc707416f82d2 0x28ec19185a692ab 0xeec1db828104ea 0x94a2d3c38f169e))) (q (q (w 0x2576160807118ce 0xeec4b8c2eb18e5 0x39c0a7497d99be 0x261613f83b49303) (w 0x244a4c3c1d91541 0x295c76145458a8a 0x155c2aa8a2a9323 0x21b600d886c9333)) (q (w 0x334a2e9c5d31a61 0x13ec2bc499b8bea 0x26ee0e587e4934f 0x106a4dfc3770cf5) (w 0x23021f2cc9d07ca 0x11e4206441b8c92 0x15962a08564881b 0x1d2a4d3c551134d)))) (q (q (q (w 0xdfc33d49cb98c6 0x27565b6865086ff 0x15d24edc5511605 0x76467649dd8a96) (w 0xedc4e283bc93d3 0x14b463e84cc93e3 0x285e17286449423 0x133a50ec50d098d)) (q (w 0x152c6af4a258a0e 0x292e0e387fa9467 0x10c60b0843102c5 0x1fa252ac22f04b5) (w 0x29e600d8a638c8e 0x357c0a089ef0795 0x27be31f84f509ce 0xb945a080551601))) (q (q (w 0x26ce0a189b2950b 0x2a1e09f81430ef9 0x2a2603d80870ef9 0x402351c0f90d45) (w 0x1e6433541018536 0x2a860ef8aa08537 0x2b5616081c70751 0x94a57acab31219)) (q (w 0x14a42b64a7394e6 0x100427f4af9891e 0x9fc1448a3c89ff 0xcc7aa4a3d84d6) (w 0x124454d8aa08067 0x14e42468a929537 0x2b1c175827495ff 0x15f471688609617)))))) (q (q (q (q (q (w 0x23642db82710b7e 0x21841088768962f 0x2c5e46c85bf162e 0x8c413a83290639) (w 0x52460882ed1532 0x2cfe323890e9533 0x2d3e430820f0e0d 0x1f5c46c8b518b7e)) (q (w 0x20aa5b5caf50ca2 0x2bd47b28b6d8372 0x20aa5bfc7d711b2 0xdac74788911752) (w 0x1b2c15c8933076a 0x2db65b6816317f6 0x2db445389a916e5 0x202c58b807316fe))) (q (q (w 0x47c08682f710c2 0x3d4100820f042a 0x2c5e57a87d711b2 0x2db634b89a9121d) (w 0x2bd43f58b170e0d 0x1c1c32489ac8e0f 0x21fe43f870795ea 0x30fa4d6c7071379)) (q (w 0x31dc20f4b1780e6 0x1f5c46c83cd16ff 0x1cc5a74b8d8972 0x236443f87eb171a) (w 0x1ed25c6caf50fae 0x193c68f8b6d098a 0x21ec72a880a898b 0x2db6196835506b6)))) (q (q (q (w 0x7744eb8b890ad5 0x8041968b6d114e 0x18c470882cc93af 0x197c55a848508f6) (w 0x1d9c4eb86730cc2 0x2dac3c987910d6e 0x2bd443f87eb098a 0x14c42c484ef11e6)) (q (w 0x1f1c5c68b3f135a 0x1fac3eb88d917de 0x13bc4798af510fe 0x243a242c9ad079a) (w 0x1212262c697098a 0x2dac3c8873d16a2 0x1f5c46c8589098a 0x26b427788f315ea))) (q (q (w 0x18c0208160890b 0x1c1c2428be28083 0x13160398582890b 0x1c1c242858717c5) (w 0x2dac6b18d1e890b 0x19243788791162e 0x58436886d30c8e 0x1c1c327820100e6)) (q (w 0x20ac0e285b9024a 0x2bd43eb88d9090a 0x1fac4d684ef11e6 0x1c1e57a8b4f10fe) (w 0x1e24487869716d5 0xc2c32289330cc2 0x1da410d8a5101de 0x171c6e48e2d0b62))))) (q (q (q (q (w 0x2bd425c82110416 0x138c09284ef11e6 0x23f42be89ad090a 0x3bfc64340ef8e0e) (w 0x58462b85b08f8f 0x1cc41581c50b82 0x15f407788610b7e 0x494271870711fa)) (q (w 0x26b427788f3090a 0x1f5c46c887f0fd6 0x2b0a077caf50402 0x12f464444018802) (w 0xffc03c8432890b 0x2e846c844e38966 0x4d402f82c28e0f 0x1bf413486ab0e06))) (q (q (w 0x17e1d483a3052a 0x2cfa09ac5bf196d 0x2bd407788e70036 0xecc1738c7281df) (w 0xf3a134c353124e 0x74c1d4429588a6 0x152c1e04453867e 0x1c0e16e825c8783)) (q (w 0x289243fc3df1bcd 0x9c5bc49ad8226 0x26b4663817d0992 0x71c6a9402783ca) (w 0x28962ff8d5693af 0xfd660383f5000d 0x294629689a10991 0x3482561c3db099d)))) (q (q (q (w 0xad40634af58886 0x292e1608a4a856b 0x2d3e0a281410f29 0x3cea159c2b304e9) (w 0x48a532c49114ca 0x2e5c2644b518006 0x1c3624e870c96d7 0x1c325b6c1b91891)) (q (w 0x2de62ba857b0a96 0x280a5c6c1b91725 0xa341594a038386 0xace19086370c6a) (w 0x2de25c8c0f51ec9 0x191c43c4b7989de 0xed25d4c7b51727 0x2acc43b497192e2))) (q (q (w 0x22f645e867c9787 0x2e4a5e2c53b1e25 0x2adc78c4bcb90da 0x13d412f4bd78596) (w 0x21bc4e98b7897b3 0x139c28d864493a7 0x12e426480e701d6 0x17dc72240eb8afa)) (q (w 0x28ac5edcab516f3 0x23c3ca80eb09fe 0x16fc2be88471c5a 0x1f5c2db886b069a) (w 0xe14097899297bf 0x2fbe72d8b929327 0x21e44ad85cd0cd9 0x211c2db8dab0c8e))))))))) (q (q (q (q (q (q (q (q (w 0xd342be886b0b7e 0x3c1a2e6cbdf09e2 0x340474b42ef85de 0x1641e08a330992) (w 0x317a5efc4b90802 0x13bc4378811070a 0x254425c82ef10f6 0x2a6443186510f12)) (q (w 0x36ac716808f0f2a 0x2a662e6857d0b82 0x2a640758ab517dd 0x23c3ca84ff0b2a) (w 0x2a662be85c11c5a 0x1a2c5fdc36310f1 0x3ac55a84ca97fb 0x132e25c84f5020e))) (q (q (w 0xbbc43d8bfd1531 0x36ac716808f0f2a 0x23e2e0857d0972 0x397c177c64712b5) (w 0x256e04785c10afa 0xe0454ccbb3135d 0x1d9c238849504a6 0x150c37a89510e7a)) (q (w 0x1e4c3c48791038a 0x13bc328886f1022 0x21ac28a80eb00e6 0xf341ea8ab50402) (w 0x9dc2fc858b19a6 0x1734439886712b6 0x211c2e084ff0afa 0x294c20f40eb811e)))) (q (q (q (w 0x1e4437a873d049e 0xf8403986510f26 0x2f84656821b10d6 0x15f42ca887b1c8e) (w 0x16545f742778b82 0x9e45d886fa88e3 0x93c431837f0e5a 0x8ec30283f304a2)) (q (w 0x2c7c2d684690436 0x101c039841f0bd2 0xf543ca886b006e 0x1cf423883cd07be) (w 0x1e243c886f512a2 0x134443986510f26 0x3ac2e0857d0b2a 0x1734047884704ee))) (q (q (w 0x21947af887881d7 0x1a4434e869710f6 0xdfe2778bde84ef 0xdfc437827701d5) (w 0x132c63d844c81d7 0x12e41ef8ab5169e 0xdfe2e08bd884ef 0x1f441bf84f504ed)) (q (w 0x170427f808f01d6 0x3ae4cc84e6811f 0x27bc2c68a3d1cbd 0x2d3c07582ef011e) (w 0x12e41ed84f507be 0xbbe4a1887884ef 0x1e443b3856914a2 0x26840df86910ca2))))) (q (q (q (q (w 0x21bc408837f8992 0x21ec13b85310a96 0x12e427a8b4f01d6 0x2ad41ed83df0b9a) (w 0x1a440e28b9084ef 0xfce43788110992 0x107a238c4b90a96 0x19443c8873d1932)) (q (w 0x173425c86910997 0xf544358073079a 0x76476385728e5b 0x3d43498f65036e) (w 0x21bc5d484c910ca 0x211c25c84710e5a 0x21ac13b87d1156a 0x714408447187aa))) (q (q (w 0x256e0928c268e5b 0x2ce4297859b1171 0x14c43528569105e 0x5844ad8f6501c2) (w 0x1d0c35d87570e5a 0x11a424783e107d6 0x1cf43b385e9083e 0x1e4436a86f512a2)) (q (w 0x1a4432887930f12 0x219c23884ef10de 0x23c43885cd10e6 0x1cc55a8515079a) (w 0x21ac42382770fa2 0x191c484427787aa 0x218a13bc27708d3 0x11c609288a11986)))) (q (q (q (w 0x2ce413c8bb31c0d 0x19e213cc24f04a2 0x58407082790b36 0x20440e283811eca) (w 0xfac2388c270a62 0x254439e841f07c2 0x1e4438c86d50dea 0x1a4432887930f12)) (q (w 0x13bc3e8886f00e6 0x1734439886709ea 0xf7c1e6808f10e2 0x11a442383d510d6) (w 0x166e07a84c888e3 0xfce25c854f07e5 0x2ea443286930995 0x173425c807307e6))) (q (q (w 0x211c1ea886b079a 0xfce238827708d2 0xfcc3e88b4f1a8d 0xf7c25c827708e2) (w 0x9dc3238bfa84ef 0xad624382b484ef 0xfce03580630d49 0x102a234c4a70ad9)) (q (w 0x24a2238ccad007a 0x121e23e8479127e 0x19c066801902c5 0x3362fc8e448033) (w 0x132e2a1837d0cfd 0x2acc43b87d710d9 0x150c0e2856a8d77 0x1af604486bc8eaf)))))) (q (q (q (q (q (w 0x282a436c2e11c35 0x13fa45cc6170aae 0xa8433e44ff8b82 0x1c3638685708543) (w 0x2e92494c4a70ad5 0xe14431493f8106 0x16fc6c0884692b7 0xd921a6c413069a)) (q (w 0x2e2c54c49998d4a 0x1e2413d89510702 0xdf468b86510dd2 0x27be2a181c50d22) (w 0x282e3288bad0f11 0x1ab407d86470eb1 0x10f40b1816101c2 0x211c1178e9a947b))) (q (q (w 0x218c51e805d00e6 0x21cc4338a0b070a 0x19443c986d5006e 0xdac0f38f6c94a3) (w 0x148c5c587f310f2 0x1e244a88a510a4a 0x150c0e286910ca2 0x12344f7886505c2)) (q (w 0x15a41a6886710e6 0x37143d881c51c02 0xd3634887570a86 0xbb617681490631) (w 0x31412d8be917c5 0x20e17687950106 0x316296818110f1 0x21e4176c6471785)))) (q (q (q (w 0x2d4a528c86b0d76 0x13d46a24a53822e 0x14dc4d74a99969e 0x351c2aa8058969f) (w 0x2a6427a84b909ce 0x131c1bf8ab489cf 0x14c42a5886f1022 0x2ad4273887b0b9a)) (q (w 0xdfe25c84f5098e 0x87c42385d704ed 0x23c43885cd0b42 0x13ac43183e102ca) (w 0x12e4263837f14c2 0x351c2e68a9909ea 0x23e54c84f50972 0x274c599869310f5))) (q (q (w 0x13d454c808f10de 0x324407541658972 0x1a5c348887910f6 0x13d425c808f02ca) (w 0x42a047cbc31532 0x150c6bd40eb823a 0x5961ed84c68217 0xd3440842778972)) (q (w 0x1d9c4de80eb14a2 0x1f4434886510f22 0x2acc43b85cd011e 0xdfe0048b5081d7) (w 0x7444ea812512ad 0x3d42e687d10fe6 0x3ac55988770d22 0x2662273c08f137a))))) (q (q (q (q (w 0x49c35d886b00d6 0x14c4323881110f2 0x27540b1803b09ce 0x1d9c07587f303a2) (w 0x19443c987910daa 0x1f4443988670d22 0x2acc43b85cd011e 0x28aa075c9bd01ea)) (q (w 0x2c0a273c54b0a9e 0xbbc38646bb824a 0x1bc76342ef8d16 0x19443c8873d0846) (w 0xf342b8848b05de 0x21bc2738a51098e 0x21dc2e6827701d6 0x23c3e884b91566))) (q (q (w 0x1a441bb86e881d7 0x1d9c3ab881084ef 0x1f442e686510f22 0x13cc43b8691011e) (w 0xbbe07584ef10de 0x8c408181e70905 0xd9427680830fe6 0x1ac16d88630d4a)) (q (w 0x4bc01d812700ba 0x58c4328847024a 0xd344f78f6513aa 0x1ec44088543038a) (w 0x122c2478491091a 0x1e4436a876705de 0x21cc43386510f26 0x21ac04787d10972)))) (q (q (q (w 0x21bc34885cd09e2 0x3ac279887709de 0x1fcc0f3893e85b7 0x20c3ca8229018a) (w 0x218a041c2df0292 0x211c43280831b36 0x122c24689ef0f62 0x42c7008cab151e)) (q (w 0x150c0e2834d0eae 0x1b5438c887310ce 0x19443c887670f26 0xe9a041c1250d22) (w 0x194c32842ef84f6 0x35a2241c6910847 0x20c40844e783b6 0x13c4435808f0fa2))) (q (q (w 0x21dc2e684ef10de 0x393a041c0eb09e6 0x6bc3ca848b0166 0x20442a1834d0eae) (w 0x1743c887670dc6 0x407180df0fe6 0x540b0806310ce 0x21ac27387b10e5a)) (q (w 0x19443c986d509e2 0x1734277886f0d22 0x1f4407584f310ee 0x3822059c2db011e) (w 0x2044432854306fa 0x1fcc00080b303ce 0x18c00a86e310ce 0x139c3d8872d02c2))))))) (q (q (q (q (q (q (w 0xb6c32887930daa 0x1734277886f0d22 0x13c443584f310ee 0x2ce04787d101d6) (w 0x1a94071cc6506c9 0x18c05980f71b2e 0x219c396801502c2 0x21ac04787d110e6)) (q (w 0x1d9c3c986d509e2 0x1a4416d86510f22 0x21dc2e684ef10de 0x107a059c0eb09e6) (w 0xd36352804317e6 0x3d4439886718ca 0x5540ab849501c2 0x1d9c04787d10166))) (q (q (w 0xb6c32887910e7a 0x1734277886f0d22 0x13c443584f310ee 0xd341b2465381d6) (w 0x13c4435887310ce 0x13bc43786910b9a 0x194c07584f310ee 0x55c07080f501f6)) (q (w 0x23c3e880b302aa 0x19443c8873d0ece 0x13bc437869105b6 0x3ac27988770b9a) (w 0x194e0968810869b 0xd34329843116fd 0x20c059815702aa 0x1e4c3c886d50e7a)))) (q (q (q (w 0x12e443382db0ca2 0x13c4435808f0fa2 0x13bc43786910b9a 0x20e07584f310ee) (w 0x21bc34885cd094d 0x3ac279887709de 0x191c06287588167 0x219c1b5838d1716)) (q (w 0x282a062c69110e6 0x3cf469c41558d22 0x9e4363821b0fe6 0x2a3c09680e1147a) (w 0x274442380731eca 0x1e4c37a86d50302 0x27bc43280c50702 0x3804246886710e6))) (q (q (w 0x25443ab810b038a 0x2e4c34886510f12 0x2cc3e8815512b6 0x1734041853109c2) (w 0x21ac277886f10ee 0x23c07584f309e2 0xf7c5f140839022 0x2ce002818c811f)) (q (w 0x31632888bb0f25 0x2a741d483791cf9 0x3ae34d81dd17da 0x328a0aac65d1b7d) (w 0x137c3444279891a 0xd3670284c885b7 0x3df2218c0ff0d45 0x96c140c3210502))))) (q (q (q (q (w 0x137e2df8650894f 0x1ffa0afc5cf02bd 0x37e2279c7dd01fa 0x24cc4a888b3154e) (w 0x11fc63745cd8e3a 0x27c23345cf8816 0x4b4694409f87ba 0x58415e8653824e)) (q (w 0x1e4c39386d50752 0x16fc0e184df0fca 0x49c09686a48d47 0x1cb61ff8a428e1b) (w 0x1d5e2e2857d199d 0x397413a84c313f1 0xb942fb8d1b1822 0x15f439683d90ebe))) (q (q (w 0x2ee2261c7570b8a 0x12f43228327021a 0x9d23abc2e50afa 0x1d5c2be8237199e) (w 0xb940738318846f 0xa3417f4795846e 0x1e5477082150b1a 0xb942be8757046e)) (q (w 0x1d5e32388c0846f 0x28c400547958ebe 0xca432284bb156a 0x16ac2058057063a) (w 0x3044667827505ca 0x1e52194c6130afa 0xf122d5c23b042e 0x16aa3cac58f1516)))) (q (q (q (w 0x8ec3ca85f50caa 0x15f411b83290b62 0x8ec3ca8be90b16 0x8dc2be83290b62) (w 0xf1c10b87948653 0x15f42d785ad0476 0x19543ab423b846e 0xf542c585f50986)) (q (w 0x8ec194872d07b2 0x157211dc2370afa 0x11342238cad0e66 0xfec1ea84f1176e) (w 0x8dc2be872d07b2 0x9344a743298476 0x1954460868b0b7e 0x1d7c3c2821b00e6))) (q (q (w 0x2aac58f85ad174e 0x1d24220844d1e4e 0x8545f48747078e 0x1e54100820f042e) (w 0x8ec25c8645046e 0x8de194857d05ca 0x1cc2df8d2309bd 0x8dc2038a42849b)) (q (w 0x8de2e0857d0476 0x8ee10a835f05fd 0x284a194c6651581 0x1fb21afce8f14ae) (w 0x52c59244c38386 0x29745b38b288b57 0x2ad42c545b185ca 0x1d26325890a8e5b)))))) (q (q (q (q (q (w 0x1d5e0838117088d 0x17223cac64710bd 0xb0422945c9821a 0x17f628585fc88a7) (w 0x1eda066c3d50199 0x18435247b181fa 0x154476447b7905e 0x15ac2918e028fa3)) (q (w 0x103a3f9ce010ad2 0x51c543440f80ae 0x172608c85c89023 0x234a087c1e1021d) (w 0x140c4ca48478242 0x21960f889a690c7 0x16d2433c66310e9 0x12fc51945b589ee))) (q (q (w 0x138e2e584e2897f 0x132a243c557090d 0xe341af44cb8d2a 0x21be0028af486bf) (w 0x1092438c11d10fd 0xa0415944258b7a 0xca631c83288567 0x2bfa439c5e71811)) (q (w 0x16f458b487587c6 0x21fe0e28f5c90f7 0x19d2374c69d0dd1 0x11543ac44a18942) (w 0x13061c184c08eb3 0x299245dc69d1375 0x54c0af48d383b6 0x24fe0ef8a9a82bf)))) (q (q (q (w 0x31a351c0730d45 0x31e06e80d5054e 0xa9e46b85b911f5 0x253e44085b9110d) (w 0x143a3c7c78f121d 0xf4c5bc450f83e2 0x256e3318ade92af 0x229a4d3c33d1941)) (q (w 0xa8c2d749bb96e6 0x200a4dec6391476 0x217a4e8c7fd0b72 0x21aa4e9c8d70b7e) (w 0x357a435c881046e 0x261417c49ef8aa2 0x187c31e832914ae 0xca634386850b4a))) (q (q (w 0x2dd22d2c4b518fd 0x6c42f461f8a9e 0x108414a841e930b 0x198c4ab8e5c852b) (w 0x2c8c1208b0093f3 0xa522d3c1430b4e 0x4c44144a0b98a2 0x256410b88429427)) (q (w 0x210e1ea84850ebe 0x21e2515c4bb19cd 0x1344218a318c92 0x2ae44858503109e) (w 0x28ac6db8bf0809b 0x136281804d07aa 0x177e2ef853d1051 0x972381c7031805))))) (q (q (q (q (w 0x1a1448748439346 0x135c1b585310a76 0x1e2438c892b0612 0x18e438186510f26) (w 0x217c10785dd12de 0x21e42ef821b043e 0x210a2efc8f10c92 0x21e2381c20f0e26)) (q (w 0x1c0a421c649041e 0x213e32488790bae 0x300c06283751051 0x29a2062c137114a) (w 0x29640d548798cb2 0x1b543b58a909347 0x4dc1674a338d96 0x8441324a3d824a))) (q (q (w 0x1a9e5a686a69487 0x169a044c08911ed 0x195c1728b4102d2 0x12c06945a78caa) (w 0x195602882d90142 0x232247bc13f1b71 0x141c6a448c99a7e 0x24c430a88fa94a3)) (q (w 0x235c15b888f16b2 0x12c03e80470636 0x25203ec8290a7a 0xeb403e875f17f2) (w 0xbec3008ad10762 0x5e452888f110be 0x1f66f7817703da 0xf34777874d0e6d)))) (q (q (q (w 0x190c1728b5916b6 0xada04ac8290a7a 0x170411c85b300a6 0x29861f38ab08b67) (w 0x298447d805b0b65 0xbec56883b1075a 0x274c268875f012a 0x1f140388e0d02e2)) (q (w 0x142c46b885f03da 0x23c4414853d00fa 0x2bc2c8405b94a2 0xf7c10b857d006a) (w 0x232403e81ed02e2 0x161c2c48636806b 0x112422184b71996 0xbf4192818f0762))) (q (q (w 0x12f417486af136a 0x298447d803500b6 0x383441480710a7a 0x23c442f81ed0f8a) (w 0x142c4e988d714a2 0x24a201ac8c900fa 0x16e3e6890f0d22 0x14ec04ac7cd121d)) (q (w 0x1f1470681d500b6 0xf345ad405b93a6 0xf9c7378737083e 0xb3c11b853b11f6) (w 0x274c46b82f1111e 0x2043af84bd00ba 0xd40b9805b00ea 0x2944478807d0a16)))))))) (q (q (q (q (q (q (w 0x20a202dc8091192 0x1f3448786910f3e 0x294401a805b11e2 0x16e662890a806b) (w 0x5a466d4035806a 0x9bc590407d806a 0x383426b87510e76 0x16c03e88d713a6)) (q (w 0x23c43e288290a7a 0x217c0f8816903da 0x1f601a81251192 0x13445ae8ae316f5) (w 0x2be03e8cc7006a 0x5a6529864315c5 0x133204ac6910129 0x5c6300864307be))) (q (q (w 0x1e7a0eac8f7111d 0x7543e6890f0d22 0x141c47881711052 0x1f603e8035015e) (w 0x1c3c6588cc70ebd 0x1f402d40af8a16 0x5c66638b7a80fb 0x1d604080750ebd)) (q (w 0x86425e810d1059 0x3347ba80850ebe 0x23ec4e983d509c6 0x332a042c85f0b76) (w 0x20b2137c3d51906 0x9bc10c82cf805e 0x10cc1fb8e5d0976 0x3344ab84e3010a)))) (q (q (q (w 0x23ec2db8f7507aa 0x217c4e984b30b76 0x12ec0178b46810b 0x12641ff8e5d0ebe) (w 0x2fe40448439086a 0x255c1ea8f750a16 0x12ec1678f748113 0xb3e4ab84991cba)) (q (w 0x18ac48789f90d05 0x1ee45e686cb06d6 0xb3c10c8237111e 0x126431388f103b6) (w 0x39140668f75095e 0x2143e2806d07aa 0x16ec47d80890fd2 0xb3e2db89d310be))) (q (q (w 0x32b41f089231051 0x1fa404287c500da 0x217c2dd88fb0112 0x1ee221cc5b713a6) (w 0x12ec67f4449916e 0x9d472e82eb0cce 0x3342be8c111a36 0x112448740cd92ae)) (q (w 0x1fa404287c50872 0x23ec066888f0112 0x16dc4e9885f0b76 0x140c6ca8e5c810b) (w 0xb3c04288f11456 0x274c2db83d512ae 0x21642f85bb11f6 0x15f45fa80cd0f8d))))) (q (q (q (q (w 0x23942db82cf87f6 0x217c2dd88fb010a 0x1bb4127408593a6 0x10cc02e84398d72) (w 0x112671384990436 0x23c4348862b1aed 0x4dc2248e5d1456 0x2244ab82010fd2)) (q (w 0xb3c4728f7507aa 0x32b448780cd111e 0x28c2044c08510be 0xffc4ab8e5d04de) (w 0x1d7a044c08907ee 0x37ca066c1450282 0x24cc38e8911065a 0x1942137c375061a))) (q (q (w 0x242c167c0850afe 0x9bc10f88fb15b6 0x232442f8829024a 0x7540c980cd11ca) (w 0xffe25d8d1284df 0x20a43e2837512b9 0x235c0db81ef111e 0x217c04281711972)) (q (w 0xcc5f4832d07aa 0x2b7446488a50402 0x242c013807d1b06 0x46426786591572) (w 0x239468986430a0e 0x79441e41719afa 0x5c60b888f08893 0x138e08c887902f9)))) (q (q (q (w 0x1f22bfc3751175 0x2142bf88a5124e 0x24bc47d8adb1216 0x1214414853d079a) (w 0x1d7c0ea88e516ba 0x5a446b832d019a 0x2bc586812500ba 0x4640bb8cc702fa)) (q (w 0x2be271885f02e2 0x1d2271cd7d11c9 0xe8c3e2832d136a 0x138a03ac1711116) (w 0xdd403a871d01d2 0x217c41480af036e 0x138a03ac11902f2 0x46405781e3006a))) (q (q (w 0x5c4601805a806b 0xd445280750b67 0x1964534817880eb 0xd42d8462b8232) (w 0x4643158075111e 0xb940198d82806b 0x1d601a888f03aa 0x2aac0a2832d1a09)) (q (w 0xb3c64088e50746 0xdd42d981250232 0xb0418241d5914a 0x23ec0f0821f0f8a) (w 0x2cd41378adb1012 0xdd40ea890b1afa 0x6dc08c88a50b66 0x2bc01a81251052)))))) (q (q (q (q (w 0x75642f80750606 0x7544f3807d09c5 0x2bc01a81670232 0x2aac1ef80cc83ab) (w 0x133c1ea8e0c819b 0x784074876112f6 0x334472853d1192 0x2bc01a81b70232)) (q (w 0x5c40ea8d3f114a 0xd602d80751052 0x239402dc2cf1051 0x242c0b8869d09ea) (w 0x16a03ac0350a1a 0x13d447281191192 0x143448581710d3a 0x3a4414405b806a))) (q (q (w 0x2be01a84f511ca 0x341c17e88470059 0x210c2db82a70afa 0x9ac05787890ca2) (w 0x1a7402d80751d8a 0x242c28581710232 0x1f32016c0350a1a 0x13d4472807d03c6)) (q (w 0xd401688a50232 0x286c0dd88fa80b7 0x384c737821b0c0a 0x9a429d836b060e) (w 0x24ac4a8805b121e 0x137c3c987890e32 0x249c0f18641012a 0x229469f807d10be)))) (q (q (q (w 0x235c0b88119005a 0x2394286890b0a16 0x20fa016c03509ea 0x54c41481cb0b9a) (w 0x13d4472811905e2 0x223c1728add065a 0x5c460188a5005a 0x243c01a850d1216)) (q (w 0x16c33b8df880b7 0xb941788153124e 0x1d608c802d111e 0x4943c4853d0e99) (w 0x2145b386511052 0x1f44648c0300b6 0x223c1728a5d00ea 0x13d448588e5005a))) (q (q (w 0x4640b880350a1a 0x2e8409489d4805b 0x20bc3938d910d56 0x73c32887930daa) (w 0x12c403382c2806b 0x1aa43558ba10e02 0x1c6450f84c113ca 0xcec09981290e4e)) (w 0x9dc24187930662 0x2dc1dd0ca2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19949194611137382822494212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,130868433726703586047631365),(10,1261025489527685125),(11,99143871166977702927867974),(12,693328631907169929454030012421),(13,16979533911),(16,515044718053547161499015979150),(19,1013428673951506580),(22,138550613057660),(24,7181353014),(25,14496866437),(26,174244678587149669610748241213924783104006),(28,16118654181955354913900530910475026457),(30,17114652807),(31,16979599447),(32,10330505465492771381255),(34,129659876868988179732037639),(38,138553566240892),(44,119861264662734),(45,1427420576255079346983412076232824551209410585),(47,1961803824876260653513014481622999430490919507541960572932),(48,10330568516987066195975),(50,89464347903039054343880711),(52,10330415394599735599109),(65,118209580621876),(66,1134999473396588649),(68,76170886965413865354920057),(71,14429618309),(77,2150158270771006118234128973406212),(79,1062963875027230853),(89,8043501078399339823237),(91,389300641935207681905832873525591345864708),(95,140204712665277),(97,17114833089),(98,5111642626576471521407304114561049),(99,62871743399174749788635270),(113,539065757831043960501898676989326791016477),(116,1860034479222349855),(117,3568289390562598732611920067987327424508715033),(119,17047003262),(121,968374535534575763),(128,886461786916736361021852475424),(129,1035941177416278183),(133,106390195064580722183626777),(135,846763051877277829),(138,7969808679346279424133),(141,6678405983748827086872),(149,3468379716618840866835),(154,89464975092337560468619289),(157,32038674262801896899411984),(158,212945636025492529259076435972),(170,17114833118),(175,84632186827337429963423764),(178,14497235149),(180,7969808679346279358597),(182,139101174407321),(183,9371923371181053583513),(186,21103644591356310488466182758950354988),(192,16980123822),(198,8043501078399339872396),(200,28412966809682178847457300),(203,307041169708493860410606764060),(208,467994533489602041545992814728),(224,139103321989303),(228,139103322087625),(230,1148545463832027319),(254,14647012062339038109700),(255,11474451344426015399991),(257,11363433064927097757716),(259,1315079681783144452),(265,99517413433477),(274,886453928013460628651850924038),(275,10847144907794660253702),(283,15503646901),(285,1139510223473844372),(287,38387195238940657437827097),(291,1491011),(294,38690090668535231570845721),(298,15238150085414641737759),(299,1387247786604797972),(300,38388006882169101775986713),(303,8560262135484964470937),(310,28412155085388391460806675),(312,9371981927318366920809),(313,21270224056100978138143382098443239432),(314,12483674284),(316,106390194929462836482801695),(320,12819341489),(321,9408978994413220364461),(322,119860593524766),(330,99143871166973854233985028),(333,15385161086952794718268),(334,115462211281029),(336,115465919366389619713884238),(338,74958086829581517044523028),(339,9298194951023394496617),(345,127557309030589),(346,16040190086),(358,102266461061265),(362,61662338081325388810788996),(365,77078245444445487419154622),(369,11843278096073809494024),(374,12080619572),(375,96718788228421268355260448),(391,124825465155388385798840342),(392,71334962231448124597371048),(393,14093889002892302229583),(404,631419848487932159634693333158),(416,140204511649982),(419,1013416031312748701),(420,9335115465172194959549),(422,945837293662027800),(423,139100905914525),(427,1337638912679927846),(431,106115691372725),(433,2072745),(434,539065757831043960501898758054120083685405),(447,810733705035423879),(448,14093889002891697938463),(453,140200686117036),(457,140200551833772),(459,9408979010356273168566),(461,1062963875161890992),(464,972895731106242695),(479,80273342496835),(480,1013430327178879126),(481,262474421489161483201370275844),(482,108311694327940),(483,109411205955716),(484,116008275722372),(485,124804368744580),(487,178125984538628),(488,118761014763668),(492,1044959371854258309),(498,108210962388052655999623236),(500,3468379739159299039239),(503,13208337187765825708079),(504,96718788507646093580116000),(505,14647043593583743614985),(506,981902929958609095),(511,123709756448921),(512,8523409190731657134287),(514,1134981881210339400),(516,9297861653862831333392),(517,963883583378350214),(518,1035942826683719814),(519,1035947224730230935),(520,1035945575865442438),(522,8486403077402872586264),(525,1116972980930379829),(526,116011832492164),(529,38690312245655589695709206),(530,99135717629532080812924953),(531,11990775497364351410180),(532,38386604753960420403027993),(536,14499438108649850052614),(539,8560262142083443769477),(540,31434100636496944452255752),(542,15053020595190753755202),(544,112709740839044),(546,4021867631414518071340),(547,113809252466820),(548,1013428677306982553),(549,262472305868950137102397882384),(550,120406322233476),(551,14093884498192089227295),(553,96718788498638893922623505),(561,13825794191),(562,100617462030469),(564,38690090808161665037238304),(566,2251609936497483573855380341899308),(568,1148544912935469256),(569,106390194929471083290042385),(570,18135842811238431282331656),(571,886471458323293278057397870624),(577,38387859353258005931417622),(578,118760410620051),(579,1148536666665394383),(585,2150098845719558013830939430526982),(586,7140220307840622786016731407319048),(587,8560302678328783478967),(589,8560262142083443753095),(592,1139540462191280309),(593,123709957972169),(595,7047507509406495703176),(600,38690090808125926412550152),(607,1013430327178879111),(608,1396185707164606511),(609,702597278212522009),(610,62644372528673860516952405680494739481),(613,14093884489946423107615),(617,767592950577887046731829927991),(618,63477573954810790385991253689264431166),(623,1693423836756254761),(627,10330613570575056158737),(628,12130544221903226470881691335905116169),(633,7895909108658213396501),(636,16711950551),(638,106114617499808),(639,15503909071),(640,1139528366354800704),(647,1013431975439507609),(656,16980230313),(674,12618144960200965808201),(675,1540281106178498585),(685,139653010940118),(687,99517144965267),(690,106390194929469983778529311),(703,36573843402994766131421215),(705,62644372528673860516952405679890702344),(716,93096623225802063268454436),(717,14497234965),(721,9334867719357222166601),(722,8301823051074750234764),(723,77078208348276662788751513),(724,100616454529047),(725,1040449723704950919),(728,864791745917010068),(730,123709488226505),(737,548888),(740,99515802632216),(743,77078245336349749439611014),(744,119860794826885),(745,9187496469987362930820),(748,1148539963052540076),(749,2039977),(751,41875225624665444928356307426628526102),(756,99135754491495030840434713),(757,99135754459968181027012613),(758,1139520661719777308),(759,106390195055573523063087129),(761,1148541613930717359),(766,110511187476613),(768,12148162693),(774,38690090808156166002499609),(775,1648386740299874350),(783,123709555400911),(784,10330361345906179227665),(786,1144045712428351662),(790,10330568511489306730504),(806,222109671292980),(809,2150098845719631791801134525636612),(810,6383325638612743233671),(813,8486358058453056209064),(823,316951037916410611678642102313),(847,1751936540138848260),(848,11437553313091718209561),(849,174244678587072917328312570154879308472324),(850,1787965337157812228),(851,9298028306845488439452),(853,1823994134176776196),(854,1842008532686258180),(856,4685909891719199383577),(857,31435871731111196889497625),(858,188570405363750),(859,3547445),(861,123709958053911),(862,950370032562618505),(864,3318031),(866,3481873),(867,106390195064580722116526109),(868,38690312137563702892675104),(871,3449113),(873,3514649),(874,3547417),(875,3350811),(877,3416349),(879,3547421),(880,9150485859658302169097),(881,3547423),(883,3350821),(884,36573843402994766265679897),(887,3449129),(888,3481897),(890,3547433),(891,5903647236803349586055),(892,14942340130748496445506),(893,1783483730447679532),(894,1819512527466643500),(895,1842030525603495980),(897,1044941228570124454),(899,3568293473950372967271813847542449038474518534),(900,3449141),(902,14647012049144898576388),(903,118760746164371),(905,106115422920873),(908,3547447),(909,84628017354219986402648089),(915,3547457),(916,3252549),(918,1062977070576648398),(919,3318085),(921,8523409190730717511876),(922,3318109),(924,3449161),(925,3481929),(926,3514697),(928,1148557008301646014),(929,14610298737421724516418),(930,80273342496875),(931,756685010740740136),(932,138555109081141),(933,14905541226988472623148),(934,227055460081686),(935,9372085527155850346583),(937,13023977812529536008224),(939,113809722351750),(940,307041169708493862060008423452),(941,864771401797632064),(943,1134987379439861884),(946,2596405950115504647231148992495624),(947,3514721),(948,1143994578694602878),(950,3383655),(951,3449191),(952,3481959),(953,14496727187),(955,14496800901),(956,32947139699609123953328172),(958,963850593599782998),(961,1035908187637710950),(962,684627416702812184),(963,1008886589873487968),(965,1139537711398584407),(966,139101174423712),(967,1022615248536987143355796742169),(970,138549740380200),(971,657604719426961424),(972,3416445),(973,851279296895164548),(974,316951037510537185169835950112),(975,576530577130709023),(982,684582879703048216),(984,10330415388002196004872),(986,139103791751336),(987,8052809885368284702762095335383058),(988,84628386433217748785111057),(989,15089733919008555704326),(992,981897982155816976),(998,140200686035104),(1000,1148541614467293329),(1003,1761481),(1004,572010484359241759),(1010,38690090808144070837764128),(1015,116010624778388),(1017,3925105400284590803149657326618661757854777376),(1020,119305602539587),(1021,38388006850631808615448607),(1026,1697904892972556313),(1030,139103321718937),(1032,824242854582845526),(1035,576527277656399913),(1036,80273342496798),(1040,819738705199775877),(1041,79169199546393),(1042,28412966809682179250135048),(1046,14094508180),(1047,10330361346456203501573),(1048,1148545462221480112),(1049,14698610836),(1050,118761216090248),(1051,16845930644),(1052,123160269340877),(1053,139103321989273),(1054,123709555335328),(1055,96718751587136349269131295),(1056,7342659925882862485639),(1057,1135000025903890553),(1058,10330505479785952755729),(1059,15570739333),(1063,9298028300797570154617),(1067,1035937876733272169),(1069,123709958054086),(1073,123709152665801),(1074,9408852905719489896601),(1075,1148541614736023735),(1076,1117012568181407864),(1077,1040441469917642804),(1078,869299194304897169),(1079,923325895078477957),(1080,738676660283441285),(1081,4095636594410358423596),(1082,38689205287875036433350678),(1085,89464311009554755215458329),(1087,38689205287875583370534932),(1092,9150166094738910617687),(1097,1044959372927860885),(1098,1013428676904157317),(1102,9408884439714182652111),(1104,968382234062151812),(1109,887309742174822532),(1111,9150409303414520447096),(1112,8301958157414907936913),(1113,1396163717603188767),(1114,8215069157966257656968425051930630),(1116,140204712845519),(1117,36573843402994766265679903),(1118,4722938491703528972310),(1120,1116972980930379896),(1122,4686036011201939824671),(1123,38388006751549868503990294),(1129,316941969902712713202823757841),(1136,5756068777312087449624),(1142,732948758678933967724783665156),(1146,1010196854899879905402200621122),(1152,1139511323186667673),(1154,127558517137613),(1156,98964503232564),(1161,1540287703718486089),(1162,139105000063037),(1163,2892057),(1164,316941969976585239748640145416),(1165,104465887043734),(1166,846776247090651269),(1167,14093889002891697905695),(1168,28412966809682178847457288),(1169,3579060201952221798408),(1170,12618009843414641926169),(1173,3383639),(1174,981900731069595794),(1176,31133308234815862091358230),(1177,3383607),(1178,2547993),(1179,154485544902678),(1180,2287643980713353723924),(1181,123709488013469),(1182,10330568524683647590420),(1183,316941969902712713205172740113),(1184,2072826),(1185,2072795),(1186,38690090808160015434047513),(1187,28412966823192977729568785),(1188,16846094484),(1189,139104060375188),(1190,8191327264453851922564),(1191,8486403093895547002934),(1192,3383679),(1193,100617462030484),(1194,4685909879623765975069),(1196,972892981723308165),(1197,140203236532443),(1199,977386680309317696),(1200,119307280253000),(1201,119305065267224),(1202,869299193499558033),(1203,14094508185),(1204,17114833084),(1205,118761350144153),(1206,2089213),(1207,124258304204964),(1208,869299194305110195),(1209,106390194929469984248176671),(1210,1589822351347335190),(1211,1396149973036507155),(1212,316951037510550711912844738592),(1214,69520355926838175625183392),(1215,316949222756618095732971610144),(1216,963853893275656326),(1217,139103792021700),(1218,756672915240050728),(1219,96718788228420167501291537),(1220,1062973770363863209),(1221,38689205319407381590360096),(1222,2892097),(1223,11843386209406458396704),(1224,869294245563146388),(1225,316951036920065716281640427528),(1226,118761350340809),(1227,140204713017532),(1228,32154463441853626794769500527366956876862576443396),(1229,16980435108),(1230,130857454805197),(1231,10330505459994743455761),(1232,84122639171612),(1233,6678505068989487677580),(1234,1062972121566273712),(1235,96718788498638894191026193),(1236,2072764),(1237,139104060145843),(1238,123708212748441),(1239,262470492037476332793191841836),(1240,118760678555720),(1241,824258248953766023),(1242,12617949331),(1243,106115624304809),(1244,77076068480927015890034836),(1245,9372081002112323928185),(1246,77078282337941882249027756),(1247,14093889002892771729463),(1248,16980123805),(1249,7121127828872801714200),(1250,105015844151461),(1251,3416373),(1252,16980222140),(1253,2576128492272046993798201755557932),(1254,1148524020133937302),(1255,123709554892945),(1256,8486403079601895841820),(1258,38690090808125926412566548),(1259,96718788228421267012968465),(1260,139104194724048),(1261,140202833797270),(1262,1013430327178879136),(1263,1144045712428294318),(1264,572004986129932319),(1265,194070111248406),(1266,14905446628856040898589),(1268,10330469437794794242065),(1269,1139516820409262233),(1270,38690311993429820635922464),(1271,9408852906269715611783),(1272,869298094659117216),(1273,2629929),(1274,123709958062285),(1275,127558517072036),(1277,139101174481056),(1278,83569393803297),(1279,3449175),(1280,3137879),(1281,96718788507646093647142937),(1282,11806488217657465503775),(1283,2596405950115430860254854288506888),(1284,2596405950115504647231149126713352),(1285,6652887863591398307536650763288580),(1286,76169447894168094276288566),(1287,684594975807307799),(1288,63475837468670134038831197),(1289,1134975281656963095),(1290,139100905971886),(1291,1126024165750923445),(1292,100617461989524),(1293,1540300898059345990),(1294,136903292125337),(1295,96718788507646094117044256),(1296,62871706505693199774892168),(1297,1148541615004549255),(1298,1044947826982125741),(1299,3514711),(1300,31133049917342388060495894),(1302,123708011634845),(1303,316941969976585257893065359392),(1305,10367646700002570002464),(1306,130857454665901),(1307,12655042948649678766112),(1308,16712007895),(1309,140204578291884),(1310,623980115119766065167684804631),(1311,1071984268556165296),(1312,1261090910939324424),(1313,1044931881915711621),(1314,10330613552982870114321),(1315,1017933926738911410),(1316,1071986469256175665),(1317,38388006850631808145678353),(1318,103366375415972),(1319,238048428613670),(1322,6752301057431852613767),(1323,106115557138606),(1324,103915996954781),(1325,139103792021668),(1326,99517749108884),(1327,972885281450541188),(1329,138548666638360),(1331,316941969902744220258273493000),(1333,19647073881740212246355976),(1334,115462211051668),(1335,18740379517029239962648584),(1336,391851654179504150),(1337,257506036793989633953746829320),(1338,154487222747158),(1339,115461676862963292151210078),(1340,83571004596248),(1341,10330424401798990340103),(1342,2629913),(1343,1261089811427696662),(1344,11437274089914821238809),(1345,38690312137562603045568544),(1346,1148524020133961863),(1348,7895967656007152246870),(1349,127558516768901),(1350,8781695128561727701157),(1351,10330505466592283009046),(1352,124834577959568931614744608),(1353,316941969976562748141802356758),(1354,14496727173),(1355,14094467093),(1359,53199193175658590463164552),(1360,96718788372538105631416337),(1361,8194885800190729672730779431804960),(1362,118761685811348),(1363,14093889002891228225567),(1364,130857454641328),(1365,118210654806169),(1366,1337586683192967176),(1367,89464347903039054343880729),(1369,249),(1370,14631420101),(1371,139101174472878),(1372,2040033),(1373,2040039),(1374,139650863194285),(1375,117657945956485),(1377,14497194132),(1378,1013430327178879174),(1379,869295345343234198),(1380,9150553435095270719608),(1381,869294245495963796),(1382,9408965501208202059959),(1383,89464348038143194538647559),(1384,869298644079460476),(1385,106115020202144),(1386,96718788228420167501340689),(1387,314470321470415540720478142508),(1388,8560302678878136598664),(1390,103366241173657),(1392,972869339471618183),(1394,77078171409751417705103480),(1395,106115154485408),(1396,1013428677173125280),(1397,1013431976446255264),(1398,1013428677844263072),(1399,69520245214845787398537369),(1400,14161658053),(1401,1144052858179518559),(1403,123708951240857),(1404,106390195055573521922596896),(1405,1040435979809603759),(1406,1139538264174731440),(1408,1148524020133937318),(1409,123709958054038),(1410,103366240837765),(1411,1035937873579024425),(1412,84628017435291377369079833),(1413,869295345074798742),(1414,972880885753053337),(1415,1013431976445870225),(1416,124807187701924),(1417,140204511650014),(1418,124806717800596),(1420,1148555356685082799),(1421,130856984846512),(1422,1067447680156934276),(1423,15503769766),(1427,138004548583588),(1428,9371810781190369230996),(1429,99517748904069),(1430,131403921899695),(1431,15101255881),(1432,100617462079638),(1435,1148518522441531542),(1436,10920940888539839766533),(1437,1139516820409344160),(1438,4686035992508765560854),(1439,139654889193593),(1440,1148524020133961878),(1441,1148557005885464757),(1442,140203706032305),(1444,453139858071396603970599354503),(1445,26296424220610443178385433),(1446,1135011022027219100),(1447,17614238573113873849913672600012554271),(1450,140202632208556),(1451,1013431976445812881),(1455,1148557006959206557),(1456,38388006751549868504039456),(1457,9408969986663605567636),(1458,7416406362082459566212),(1459,1148518522240204950),(1460,5679688767732671858479633814249497),(1461,65289742702434638481252484),(1462,38385424085766414564270088),(1463,15101255813),(1464,824258248953725061),(1466,123709958062287),(1467,140202833805519),(1469,972877035583094916),(1470,1116958681976741911),(1472,7047444454062500708488),(1473,103366241173637),(1474,2040023),(1475,140204712902846),(1476,129757941997617),(1477,14093889002891899527230),(1478,10330424396301230874632),(1479,106390194929469984516341791),(1482,77078171589914098054824056),(1483,6641530511650326749316),(1484,13208337187766832390185),(1485,115457138711697588155244575),(1486,96718788372538105765789725),(1487,9408812373322977894601),(1488,14942159953224739758086),(1489,981897982156210240),(1493,115758115495227372037423126),(1495,118211594494100),(1496,1720445434922934319),(1497,14093889002891697856559),(1498,35725598792669729588937045891610779656),(1499,127008492937417),(1500,103366375415956),(1501,96718788228411921164140573),(1502,1148539963723669685),(1503,9298127387684947132540),(1504,869298644079050780),(1506,38690312137559852588654617),(1507,1148545463832150192),(1508,38386604798997516188327944),(1509,117659824758836),(1511,1139516820879220900),(1512,168797668231353639991157475904853425307652),(1513,14430052500),(1514,16980082867),(1515,16980123825),(1517,127008224428237),(1518,140203236507838),(1521,14430011540),(1522,15237582618668124790857),(1523,19949194611138482535448580),(1525,139104932864148),(1526,96718788498638895130607647),(1530,127008023060630),(1531,9297974246605583335548),(1532,13490135187),(1535,1148545463832068262),(1536,118210654806173),(1537,1135012667871666273),(1538,1396146123605008409),(1541,1589788262325731336),(1542,140204712583349),(1543,14905446628855839596585),(1545,869298094457880751),(1546,38690312124036959078678560),(1547,1135012667871715449),(1548,1148548762098712766),(1549,9150287690829337731133),(1552,14698610884),(1553,1148557008100057269),(1554,14130782456952109105184),(1555,122060220711062),(1556,4259616578594857141790073091914923799635935276),(1558,316932297389292586809755336712),(1559,13023977846617617973310),(1560,1139540459775164573),(1561,227053312335894),(1562,140202632290476),(1563,257515709381282286892631638024),(1564,106115154485405),(1566,16980082861),(1571,1040437629076996246),(1573,3210026233039891406868),(1574,1117012568382709880),(1575,118211594526921),(1577,1144052852139499615),(1578,38688024583643434395533329),(1581,28412966787175725985407001),(1582,1396185707835744278),(1584,38690312137547757826342943),(1585,122408425186410819356295234),(1588,2109531549725444853037173026586632),(1589,1044962121573064870),(1590,136903627784388),(1592,12987070831177568362525),(1593,12953534641),(1594,138000857333908),(1601,109413554888838),(1602,140204712665262),(1606,2941209),(1607,140204511314095),(1608,17114833101),(1609,2040009),(1610,963817602948472855),(1611,1396151622303997977),(1614,1612345848116158543),(1615,1148557008704381135),(1619,1148538315999994054),(1621,106390194929471082819952657),(1622,17114652870),(1623,1035950524204638342),(1626,140203236270257),(1629,38689205319407381590048790),(1630,16980025518),(1632,69521204589670402100478086),(1633,1396172513025007638),(1634,2039961),(1635,972865490711117959),(1636,4722803382616873754649),(1637,14698446996),(1639,127558516908205),(1640,106390194929467234999345183),(1642,1148545462288638128),(1643,139103389163716),(1644,139101711401124),(1645,14497161364),(1646,12618036868861838041110),(1647,8486358058452854882472),(1648,140204712665245),(1650,1139540463667609764),(1652,15101255828),(1653,227054990180374),(1655,1035925232349929606),(1656,69520245214845237038596230),(1657,1062977070509400240),(1658,38690238350585758451236886),(1660,31133418946813199529615377),(1661,1540278906014588953),(1662,12618036865012607426579),(1663,137454457340082),(1664,14497235077),(1665,106390194929469983778119705),(1666,887312492832915590),(1669,10330613566177009647636),(1670,3468379716618840883220),(1671,1144053406526062713),(1672,140202632265903),(1674,3800421132487614603289),(1675,38387859308204417270284320),(1676,123709957603473),(1678,103366241099924),(1679,1144050657679908961),(1682,1148548761964372158),(1683,140202833731774),(1685,1148541614736162970),(1686,140201759989950),(1687,569519521424225367597751271558),(1690,96718788507646094385348637),(1691,1139516820878991505),(1694,1148557009979424961),(1695,106115020169369),(1696,2150158270771006118245676664365097),(1697,13490364569),(1698,14497276037),(1699,972895731106570390),(1701,2596462895357311828762590961721369),(1702,136903291773076),(1704,38688024583653881769361430),(1708,1396185707164459033),(1709,2040024),(1711,999917878962176135),(1712,3468280650071825137689),(1714,123709555318944),(1717,17114652838),(1718,981897982155882520),(1720,14429692057),(1721,8560262141533687939208),(1722,8560239617486827618436),(1724,118211594494148),(1726,14429888665),(1727,139104999710893),(1729,99517749035161),(1730,8301904127413720400020),(1731,792374717153412948367394471956),(1732,96718788228420168440864793),(1735,16980123829),(1737,100617461899397),(1739,106390194929461736971173917),(1742,16711876777),(1746,62871706577752443885592712),(1747,7563957791726800871560),(1748,16980025501),(1751,15101313225),(1752,99516138307731),(1753,13154754729),(1754,100617462005910),(1757,139104261824705),(1762,106390194929471082820001809),(1763,1540300898059345942),(1765,115457138711697587953852447),(1766,15237587135461220425759),(1768,1540282755445891091),(1769,123708548587677),(1770,8301827550826086908040),(1771,31133418915280303409061913),(1772,1121511769090990233),(1774,968374537145360519),(1775,1540287703248609302),(1776,945866436022542470),(1777,4686017978110256078873),(1780,139652338819167),(1782,138553498476640),(1784,138552827387990),(1786,85771571437601),(1787,15101255876),(1789,8264843959344669401113),(1790,15235317908),(1791,10330568530181138620424),(1792,12987084341976450572320),(1794,119305065381912),(1797,10330469431197724491796),(1799,572010483352567839),(1802,1008926177124515936),(1803,262470492037476332790507159556),(1806,9408852910117267636248),(1808,16980476083),(1813,864795044384989340),(1815,9408965508355497320620),(1816,93998705134287252797775901),(1817,38688024574643932124913686),(1820,972891882211819653),(1821,115461875736709),(1822,1022421581635739802),(1823,316941969902744238402564390944),(1824,16980148393),(1825,1071984270166999175),(1826,15839584452),(1828,9408974452871380934695),(1829,972865490711109768),(1832,972865490711019653),(1833,76473118397796776538341508),(1835,1860034478551121945),(1838,1135026966690889852),(1840,107764287611028),(1841,7121294493398921978023),(1843,981897982156013608),(1844,15089914069593136472110),(1845,1144014922813980820),(1846,14905446628856040955950),(1847,1860043277261791305),(1850,1445712111543705673),(1852,127006747828393),(1854,20771337592410081520240230993746149422),(1855,2535563670948496279326200072478766),(1856,103366375415977),(1863,106115691372716),(1864,170435509936150),(1868,905329640121639048),(1872,1040424433662099591),(1874,869299194305134752),(1875,4686035992508765560857),(1878,1044962122311000230),(1879,9150598490336890331256),(1880,9408970011955795984558),(1881,38689205310397432080031775),(1884,9150337241971252297848),(1887,815247201072816281),(1892,123709957578897),(1895,9408956494009484279928),(1897,139103388999849),(1900,8560226109437797523465),(1906,1116958684795887703),(1909,139101174464672),(1912,140204712779966),(1914,4685864824934183936020),(1915,69520355926840925008314536),(1916,154485075001366),(1917,129757942767783),(1918,1116958684124471319),(1926,1116958684124225559),(1927,869295345343234214),(1928,981897982156275784),(1930,100061396803607),(1934,8781695141208057848015),(1937,1148557005885464733),(1938,139104060399804),(1941,2576128490155799620174094575067180),(1943,16979968157),(1944,7084410015749225414812),(1947,1265559328208117785),(1949,10330505479785952739345),(1950,1130507972356915350),(1951,139104060465340),(1952,702645111263600673),(1953,5679649156072255238051612384763926),(1955,1013431975841890449),(1965,14496800915),(1967,140204712976577),(1969,127558517194885),(1970,38690090668519286236192788),(1978,15503794340),(1984,6491000021666615231900341082775577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2540566 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a033c84313ed 0x120c099869d006a 0x15a201ac303048e 0xd64141405b9bd2) (w 0x1f6323808880eb 0x96204ac0731231 0xccc6a840af8a76 0x5c61ee84ce819b)) (q (w 0xb320ddcb2d19bd 0x29d46ff41d585b2 0x150c36442598262 0x2a42134c37d0396) (w 0x9be38e87250ece 0x75c19f852d1c7d 0x25d44b942778d36 0xddc5ce42838a7a))) (q (q (w 0x1be43bf82a08587 0x2acc5e58876859b 0x7362e081cc859f 0x15aa16cc52d1a05) (w 0x20c1674305891a 0x374400a83c28107 0x14f40e289250262 0xd6625e882c859f)) (q (w 0x290a1e1c0a301b1 0x4c426d408b8116 0xa3e1478b1c8907 0x20e04182ed1211) (w 0x1e22121c04b0485 0x117c05842ed9cae 0x9ac1648b8101b6 0x364c408891a8163)))) (q (q (q (w 0x15ac13d846c8593 0x2ecc5c583811c02 0x25443b3883f0996 0x1e4c3c487910e4e) (w 0xdf40e58d170d26 0xe062a98aea84f7 0x20a22fc6490105 0x295c041446d8f9a)) (q (w 0x138e6c780828997 0x14366f884f58c92 0x23922d9c7130105 0x1a4c34c88e712da) (w 0x20a286c50d1132 0x26d45fb435586aa 0x213a2e6ca571322 0x8b42e6462b8036))) (q (q (w 0x29c41f388fb0466 0x1fa409b862b0436 0xf2a119c01b005a 0x19c0458b65021a) (w 0x8ac11988d70bba 0x19e315801b058a 0x12c1198e9911ad 0x18ac00d80670b9a)) (q (w 0x8a411785cc80cf 0x6c3158067111e 0x243c77a882880cf 0x2e0c07a875f150a) (w 0xb9452b89b51772 0x1fa44478c391012 0x1a442024233805a 0x18b4328805d00e6))))) (q (q (q (q (w 0x1d5449586d50f12 0x494414854909ae 0xb94580831b121e 0x1fa44478c391012) (w 0x251c46b45cd805a 0x7cc58d85490f8a 0xeec47881b71052 0x174202462b8d22)) (q (w 0x24ac1278dc71bbe 0x19443c987890dea 0x10161008a130c56 0x167c3bd83ed0c1d) (w 0x1b543b887b70b42 0x14c426b87550ea2 0x28f441481b90bb2 0x230c1788405121e))) (q (q (w 0x1fa407b85cd0436 0xbf461c8809005a 0xa4444782e501ea 0x23ec2e682a3055e) (w 0x223c1c682e515f6 0x8cc42f808504d6 0x58c0db84fc8547 0x86c12786f30da6)) (q (w 0x10160868bf687db 0x2afc20283590ebd 0x235c4148ef5141a 0xbf410083ed00e6) (w 0x173411a82a3080a 0x217c0428233071a 0x2024172802d0fd2 0x8ce268888f1872)))) (q (q (q (w 0x8ce1198ab31215 0x23941728601177d 0xa8c1af891a8547 0x20a2119c88f0466) (w 0x24dc49e82a38372 0x5721acc36b026e 0x6e449c43ed8546 0xfb227ec829025e)) (q (w 0x4bc414459f926e 0x1fa407a84fc8b9b 0x235a27ec36b005a 0x24dc0b0807317a6) (w 0x13f4414812f0372 0x13f61b5802d0fd2 0x20a434881c51325 0xe2c039890f18a6))) (q (q (w 0xc045e9821511ae 0x202449d811f11e2 0xb43f484fd1782 0x1f140f98aca89fb) (w 0x14f4310838b11e2 0xb43f4882915e6 0xd6440445d991ca 0x135c2ec80f5023e)) (q (w 0xc2449b8717144e 0x1fa427e88e5026e 0x8cc42f836b005a 0x1d7c1ef8e3a86b3) (w 0x22227ec64305d2 0x177c47d40898b8a 0x2f4c47281370112 0xb43f4870f0a06)))))) (q (q (q (q (q (w 0x301441445c5810a 0x87c43d86ed1266 0x29cc5c48c368bb3 0x16242c382a30b9a) (w 0x171426688d7079a 0x1fa4300875f097a 0xbf41008bc1005a 0x8cc04284fd05f6)) (q (w 0xf22151c40510be 0xf5426684bd0c02 0x1fa4151807311ae 0x101442f84fd005a) (w 0x4bc1c2859e8547 0x243c264882901ea 0x13bc49d89ef1012 0xa8c119802d0fd2))) (q (q (w 0x392418544fd8972 0x1a44499859f921e 0x7441f689d50d96 0x47c40485cd07db) (w 0xb43f488f101ea 0x1d9c24a80e28b8b 0x1a4432887910e7a 0xb42e687e88c1f)) (q (w 0x86c2038b1e8b9b 0x8042ec843911f6 0xb43f480730602 0x24cc307859e880f) (w 0x3dc07d86cb0d4a 0x2f040e883ed151e 0x235c03985cd080e 0x13f447885c517a6)))) (q (q (q (w 0x1fa442f88c31206 0xdc1198085005a 0x35ac48743ed8546 0x24ac1858dc70436) (w 0x2a3c47d86cb1266 0x177a203c1371a2a 0x74420388d7026e 0x22447d44fd91e2)) (q (w 0x101c46b84fd0113 0x21442f88f103a2 0x2394026802d0fd2 0x134a026c23307da) (w 0x243c10d85310652 0xe141858cfb09ae 0x1b2c49b89331256 0x23ec2be88290c5a))) (q (q (w 0x13446b80731a2a 0x239409b835910be 0xb43f4823307da 0xf6c14382d4809b) (w 0x7ac26681ab0766 0xbec17386430602 0x87c04442d5823e 0x1f1446b806d0872)) (q (w 0x3a940db81e7080e 0xb9c10082d511e2 0x202408f82fb0602 0x239409b804d1782) (w 0xd64151800307da 0x21401687e910be 0x1704667404d8466 0x13bc4ee40898afa))))) (q (q (q (q (w 0x1b540fe8a8e8547 0x137c7b2879301f6 0x1cc0e886910c1e 0x345455d88fa85ab) (w 0xb43f4885f11ae 0x324c119804d1216 0x2392194c04d1216 0x1344858329170a)) (q (w 0x2c4444983008653 0xc9e193827486b3 0x22fa1d9c4b501b5 0x155c5ca43ed8ff2) (w 0x10e65b18082880f 0x59e0b5816702d1 0x5ba0b4c2e51b05 0x5ae2ed8ae70b4e))) (q (q (w 0x4dc18589350f71 0xc2e03684b082df 0x10ba269c1eb0ae9 0x341455244fd87f2) (w 0xe142a188bc8b3f 0x398c38145a7825e 0xb742f1808a8b8b 0xc6c3538b0a8117)) (q (w 0x337a2e6ce8f1236 0xc8e5a683690646 0xc8a1b4c9711ded 0x18cc2e581bb05ca) (w 0x12bc0e083b119e6 0x172c1fd84368bb3 0x125c312863487f7 0x153c42d4437895e)))) (q (q (q (w 0x18cc2edc62513be 0x3a3c1c683ab051a 0xec44be43ab895e 0x9ac2ed43b18596) (w 0xeec25786330bb2 0xeae51683ab0762 0x2b34343863d0375 0x28621d8c38f0aa2)) (q (w 0xc8c10b88950046 0x7041b483ab051a 0x12bc1fd83b1145a 0x10da146c4f70116) (w 0xe241c68c730baa 0xfec04583b1051a 0x2892146c4af09ee 0x172c56c432385ae))) (q (q (w 0x38e426784110046 0xf5c2818003095e 0xeae1fb87328713 0x2afc58d83af19e1) (w 0x32bc240850f0af2 0xeac0458003095e 0x38e428183d70712 0x22e14684af0a06)) (q (w 0xc6a146cae70105 0x117a1c4c04b0092 0x8cc22f43ab80ce 0x70418186470756) (w 0xeac0e08df08757 0x22841e3842e8757 0x10ba1d7c14b0292 0xfd4005800d078a))))))) (q (q (q (q (q (q (w 0x13dc24b83af0782 0x22c1d584af0baa 0xc8c1d785cc8757 0x12bc0e085e3068e) (w 0xec4312432389ee 0x28942ff85cb0c66 0x28b42e6826b05ae 0xc8c21f84af0382)) (q (w 0x52c0a484408647 0x140c1e843238646 0x1584542814e868f 0xd1c0f880e7172e) (w 0x140c6e984a315d2 0x20a0a7c443087e 0x12f443143af977a 0x7c42b08b410246))) (q (q (w 0x374c2518ae9068e 0x110c191814f0a06 0x22e04583ab087e 0x20a0a7c64711ad) (w 0x2f415b43239872 0x14dc21e40bd846a 0x53e27a814e856f 0x1321a3c5c51d01)) (q (w 0xd1a026c8e500ce 0x191c18182330bc6 0x1fa2033c083029e 0x32d4677414f805a) (w 0x19a119c3b5136e 0x1924033c0831b1e 0xeae00d88dc868f 0x2a8a1d8c01b11b5)))) (q (q (q (w 0x136a1e8c3f11cda 0x37443db43d7946e 0xfde19e86fe87eb 0x28121fdc38d15f5) (w 0x1d2217c543131e 0x7145474075871e 0x25221bc8d71052 0x43417f40958a86)) (q (w 0x9f41d4445f85d2 0x1b4c3cc87250cd6 0x33224bc33d0d9a 0x187469240cd86da) (w 0x12be2cf80828947 0x150c1c281bf0d91 0x33fc17a8672837f 0x10ba17ac65f0976))) (q (q (w 0x3252217c6950396 0xcfc3ff44db826e 0xcfc5b044f79132 0x86c5ff450f839e) (w 0x158609784368a6f 0x32ea2bcc68d1789 0x22d2299c5330a4a 0x15a22cfc9e50266)) (q (w 0x182c4bc45c5985e 0x1e9438c8d588b97 0x17662a58e668b9b 0x399a1a9c3530105) (w 0xd4417c45db8aaa 0x2c3404145df842a 0x17362e68b9a8c1f 0x217443080c30f29))))) (q (q (q (q (w 0x191c4c240c39566 0x3692310c8530c3b 0x20a315c1e705c2 0x2e0c04146599422) (w 0x1a2c3cf880e8ccf 0x21240618853130a 0x22e559885d0116 0x2acc42e81c90f29)) (q (w 0x7242ec8dae8393 0x22e04585b50116 0x21740e4c7d70c41 0x13fc42b45b59566) (w 0x9ee2a1827a8bb3 0x22e40aa8c910bb5 0x142c1ea825e8bb7 0x1a9e49d808284bf))) (q (q (w 0x399a354c11f0105 0x217a357caed1aca 0x2174061883b0d16 0x27d473346b99572) (w 0x21844a185511172 0x217434c869310be 0x2ad472246c99572 0x24dc4cf46ed8bea)) (q (w 0x1ebc380c12f070a 0x7ac0f9880f0fe2 0x22c42486af10a2 0x1f3c42f81c11286) (w 0x212c06186b90d16 0x13bc55c885d0d92 0x30e061884a8117 0x214a357c6990d16)))) (q (q (q (w 0x1abc42f803f0116 0x30a045cab910ba 0x22c42a869d0d22 0x30e559885c8117) (w 0x14e4182408b8116 0x44608880828a73 0x20a357c91b0105 0x47c4d142e985d2)) (q (w 0x141c08b8170823f 0x1b2600d89028d73 0xbb610f82ed0ca1 0x18361f385b90c19) (w 0x1c0e0e780fd1b0d 0x20a243c48710c9 0x824041435d86ba 0xbe617c80828413))) (q (q (w 0x20a17ec2fd0105 0xbec04142138426 0xd161a2808285f7 0x20a1a8c3510105) (w 0xbfc04141198232 0xc06180808285ff 0x48a387c91d0105 0x424041412385e2)) (q (w 0x41608280828213 0x20a086c10d0105 0x83404141218242 0xb961728082841b) (w 0x20a173c2e70105 0x83c041434b8696 0x85610a8082841f 0x86210bc2170105)))))) (q (q (q (q (q (w 0xbdc041421985e2 0xd861b0808285ef 0x20a389c96b0105 0x29640414733949a) (w 0x1dee50c80828e6f 0x20a3bfcad30105 0x2aac0414795960a 0x1f1e52e80828f5f)) (q (w 0x20a3e6ca150105 0x2d0c04147d79652 0x204659b80828ff3 0x20a41dcb310105) (w 0x2c5404148439656 0x21461788b4c909f 0x20a431cb710105 0x2f3c041486596f6))) (q (q (w 0x21e6611808290ef 0x20a445cc010105 0x2564041489395a2 0x22de5e08082912b) (w 0x20a464cd430105 0x361404148f79a3a 0x24466be80829213 0x20a48ccd830105)) (q (w 0xbc46ba491b9b62 0x249e4a98082923b 0x20a2afc55f0105 0x36a404149299bc2) (w 0x24d669f8082925f 0x20a08ac1150105 0x1194041493b9906 0x196e32d808288cb)))) (q (q (q (w 0x38aa49ecd930105 0x2404041494785e2 0x254e6da80829203 0x20a4abce6b0105) (w 0x46c04149599d32 0x257673c80828237 0x20a4b5ce610105 0x26e404149719d02)) (q (w 0x25ee75f808292eb 0x394a4becc0d0105 0x2b94041498585e2 0xf661ec8082931f) (w 0x20a4c8ced30105 0xbc4798499395ba 0x1d3e178874e933f 0x20a188c2f10621))) (q (q (w 0x32f404144a18942 0x211e42380829347 0x20a2e9c2f10ba5 0xbc43c545a38b46) (w 0x26e61788b968f17 0x20a4e9ca170105 0xbc43cd49dd9bb2 0x26ce4d980828f37)) (q (w 0x20a242c4850105 0xbc45b549b5936a 0x279e542808293bf 0x20a11bc2370105) (w 0x16c4041435f86be 0x27e666780828b63 0x20a11dc23b0105 0xbc41bf45c98b92))))) (q (q (q (q (w 0x1806300808286ff 0x20a1ffc3ff0105 0x31d4041402d805a 0x1fbe3f78082940b) (w 0x20a164c2c90105 0x53c041416982d2 0x5b60b68082829f 0x20a026c04d0105)) (q (w 0x117c041435986b2 0xa7614e808288bf 0x20a0b3c1670105 0x5ac0414405880a) (w 0xca6194808282d7 0x20a044c0890105 0x177c04142f585ea 0x97e178825e8bbf))) (q (q (w 0x1ec2041c11f0105 0x25a4473411f80de 0x18dc22d859285e3 0x331c3be47b18bee) (w 0x19941738644941b 0xb9c1a582fe8c8b 0x2846427858e8697 0x209a013c507004d)) (q (w 0x1be43264a13954e 0x262c29c8d970a4a 0x75c638802d007e 0x1d841f388bf11fe) (w 0x24f4457464d9256 0xb943e38e8f0636 0x2e642d0888d0436 0x228c49a885d0b7a)))) (q (q (q (w 0x1dc41f388ef0c9a 0xccc1fb464d8ea2 0x12e42788b9e87ef 0x262e08b8a94926b) (w 0x27a462a8a331e55 0x14940e7833b032a 0x1b3c1fa41958a56 0xcee38e87211256)) (q (w 0xcec5ce8bbb0e95 0x1a540eb86f90e86 0xfd629585250a76 0x1843528ba10255) (w 0x20bc1b8874b0df6 0x28cc5ce8bbb07e2 0x1a540eb83f504de 0x380461440618a76))) (q (q (w 0x28cc4a8876b0d8e 0xfc45dd86cb0daa 0x3dc095426f8d2a 0xfd64b6890a8257) (w 0x9bc3b5890d18e2 0x23fc19d87b70daa 0x2232137c12b117e 0xcee01f897d1d66)) (q (w 0xcec485869b1991 0x494357433b98b6 0xcee19d88268d4b 0x26e23dbc9511425) (w 0x7b4236497d9a02 0x198c2aa86809427 0x285e2dc8650942b 0x207c40981c11029)))))))) (q (q (q (q (q (q (q (w 0x192419448139052 0xe1c1c188129433 0xf0455a438386f6 0x12e42778df71a8e) (w 0x17dc2ea858a870f 0xcdc6a843d387a6 0x177410785929027 0x4640a9834c944b)) (q (w 0x5b60b68df09457 0xbec3218a2b1132 0x33144714a2b8232 0x2394518c647145b) (w 0x28ae44c8a2b06aa 0x5d20b5c16b0cad 0x1a545ce83f11776 0x262c432417583ae))) (q (q (w 0x195e08c8507198e 0x236c51581cb1039 0x3542013c119004e 0x141c09288db0396) (w 0x2a241ba817d02e6 0x23dc2af8883065a 0x28ac08c850d124e 0x9c3ff498b945a)) (q (w 0x232a013ca2b037a 0x220c536837512fe 0x46428681690fde 0x28323f7ca2d1456) (w 0x37c24bfc50b17f2 0xb22506ca2d125e 0x15fc45d888306d6 0x195c46d42c9945a)))) (q (q (q (w 0x25fc46585bf0592 0x214c5158119145a 0x85c3f746579316 0x9c4c588530cae) (w 0x1ef409286f6804f 0x1c9c38c89d70612 0x232c1ba84df0f26 0xb94285877d1106)) (q (w 0xbec30789b5042e 0x214c013832d0602 0x28ac08c850d1316 0xf7c4b54027945a) (w 0x23742dc87e48c1f 0x25bc3be88cb1d42 0xcb43078a8906ea 0x23dc2af8883109e))) (q (q (w 0x4642868927041e 0x9c0db8a2d1456 0x6dc3f7455f903a 0x157c429881d004e) (w 0x1c41718ad48c1f 0x236c0f787bd0582 0x28ac28685bf0592 0x214c40e8027145a)) (q (w 0x9e30782010abe 0xcb401388c91195 0x236c13d82f08593 0x2394389850709be) (w 0x232c0138a0d09ee 0xb2417d864314da 0xe7440e855f10a6 0x22b446f81191456))))) (q (q (q (q (w 0xda2013ca2d0a1a 0x5b451642c9936e 0xb562df82d482db 0x2fe435e850b1069) (w 0x97e2ea825e85c7 0x10d422e84791259 0x142c1ea85dd1312 0x2fe435e84bb0c7e)) (q (w 0x259c464825f05c6 0xb8e60b89ba84bf 0x48a178ccd90e91 0x133c31f84bd1ec6) (w 0x175412f83d5098e 0x1fc6b9800a8247 0x12ec48e83c907a6 0x131c3bb8f5b0c7e))) (q (q (w 0x48e09185d507aa 0xda6005849909f9 0xf54091848514bd 0xda4252849a886b) (w 0xf6431f889486d3 0xf541b4843488bb 0x48e2ea812308ba 0x11a41b4c6470109)) (q (w 0x1176323888e886b 0x11a6478868b11e5 0x11a43488697121d 0x3c5426d888288d3) (w 0xda61b484b08937 0x3bc451838b0d0d 0x1b453388890d36 0x217447181d10fce)))) (q (q (q (w 0x1f9c48588ef0f86 0x308409144f7900e 0xca4601412387aa 0x10d432483298d2e) (w 0x12ec354882c886b 0x13f612f8d6d11c2 0x13f40ed86470f89 0x332a21ac4350c92)) (q (w 0x76c3d487c10d52 0x19241ea84fd03a2 0x13f625984a50932 0x3472e83c90cb1) (w 0x126425285d10016 0x1fc403683688a17 0xc2c42f43698f92 0xda4296814f010a))) (q (q (w 0x332c07a86a90812 0x13f432483290a16 0x122c12f83d5086a 0xc2e24c84a50966) (w 0x76c41680f50961 0x1ef42dd863f00da 0x162c28687dd10a6 0xc2c2fa801b0756)) (q (w 0x13c42ea825f07aa 0x1f2185c4b30246 0xf541858e450bea 0xe2c4db407d8baa) (w 0xca63248a248617 0x1b2a1b4c3d50bea 0x68c416430f861e 0xe2c18583bb03ee)))))) (q (q (q (q (q (w 0x97c2348c0305ba 0x36cc25981230a06 0x20a2185c3d500fa 0x19244b580f510fe) (w 0xf5447287e90616 0x13c4323807d0916 0x1f41b4825f0246 0x12f425d892c80fb)) (q (w 0xda61d88dec8617 0xc2c03e840989e2 0x48c28184a50932 0x48c281840880fb) (w 0x12c024831c8813 0x15c42044358866 0x17e410a859280af 0x8e611c8eac8977))) (q (q (w 0x1a4432380851289 0x1024531853b0bea 0x37c227ec25f0bea 0x142e09184f10bea) (w 0x48c27884fd1be1 0x13445244fd8bea 0x19244ae88fb047e 0x13f428586470fd2)) (q (w 0x13c412f83d50bea 0xca411fc4090246 0x3b642d0432987aa 0x1e2437a876d049e) (w 0x16ec10f86510f26 0xbb227ec85311ba 0x191c47d42ed8b76 0x6c2da869105da)))) (q (q (q (w 0x142e3548dfc85db 0x13f400d82ed14c5 0x39142c982010652 0x97c1ea8691047e) (w 0x1f409184f10baa 0x2864062423f8812 0x97c5318647010a 0x37c2042c01b0812)) (q (w 0x13c411f88e712da 0x21604280c58246 0x283a176c6471051 0x3d46fe432989b6) (w 0x13f60e2815d09b7 0xca449b82ed14c6 0x298a2afc01b06d6 0x1686062801b04be))) (q (q (w 0x136c0ae830f13a9 0x16840e2864711f6 0xf54194857d0036 0x14f412f812309e2) (w 0x16ca187c409018a 0x1a0c30c82750c92 0x157c00d830f1806 0x18e420480851b66)) (q (w 0x48c27880c507aa 0x31400d82ed04be 0xc3e324820e85db 0x6c11f82ed167d) (w 0xc3c4fb40c5818a 0x21606280850baa 0x13c4441801b08b9 0x2292042c123010a))))) (q (q (q (q (w 0x15c21a40c58c8e 0xbb66f4867c80af 0x1f14404819500c1 0x2394481885f114a) (w 0x37d432385c50fd2 0x7ec244818d0c0a 0x156c03c8047015a 0xe4c21980ef1bd2)) (q (w 0x15c1fc83ed06d6 0xc2c2fa83c91806 0x162c1e983d9097a 0x20b4665892713ee) (w 0x140c284825f1bfa 0x175425d840900fa 0xb94209806707aa 0x48c27880850c92))) (q (q (w 0x243c1c9805680c3 0x101445288291bc6 0x13c412f87e911ca 0x175425d807d0246) (w 0xb94209806707aa 0x19e03080850c92 0x33642c582f71e7d 0x19242ea83d50bea)) (q (w 0xbb4077406180c2 0x19a03ec36b0726 0x209a030c0610c8e 0x24344af80679d4e) (w 0x258c02b83931d1e 0x238c1ea84bb0826 0x48c28484f100c2 0x2162ea89f70c82)))) (q (q (q (w 0x209c07486cb09f9 0x222445e4195826e 0x228c1c5890d1bd2 0x140c477836b032a) (w 0x4dc1ea85d50976 0x13c428488e3111a 0x104c091806112c6 0x7ee03f8958832b)) (q (w 0x35c06d81e7051d 0xb8403c843300a6 0x217410f816f0f86 0x23bc209896303f6) (w 0x164c27888e30a06 0x3dd447c85d507aa 0x48c284888d0006 0x14b414d400380c2))) (q (q (w 0xcb468588070d9a 0x28441ac80f50d52 0x1e634d85930be2 0x257a01cc52d0071) (w 0x223409b800300f2 0x23bc2098963010a 0x142403088e30a06 0x17541ea812309e2)) (q (w 0x23040868dfc8007 0x184001829d00f3 0x18fc1ea81230a12 0x2172001c5d513ee) (w 0x1dac0fd86d50f72 0x14ec057856b1146 0x654341890d1112 0x13c4471888d00f2))))))) (q (q (q (q (q (q (w 0x164c313848b0c72 0x104c4b187c303b6 0x140c284806111de 0x18fc00184b3053a) (w 0x48c1ea85d513ee 0xdac3528160810b 0x1d8436a89510cfa 0x76c29d856b0ed6)) (q (w 0x1a0a06dc96300da 0x36c42e416f8726 0x243403c888914aa 0x1f0c14e808502de) (w 0x12cc21686290c4e 0x18e431f80030916 0x23bc20989f70b26 0x142403088e30a06))) (q (q (w 0x175425d812309e2 0xf5403c400387aa 0x1842848003042e 0x8d478740798246) (w 0x92a042c2e50cb6 0x257c16082530b2e 0x1f433c8079010a 0x1dac3b086f512a2)) (q (w 0x12ec444853b0ad6 0x23e410083d50baa 0x122c27888e3046e 0x1b428188ef03b6) (w 0x83c42e84b30f86 0x1844b185090006 0x228a036c4130246 0x14c419d81f708da)))) (q (q (q (w 0x142c403852d16aa 0x258c12f806d121a 0x12ec28188ef0826 0x13c447183d50baa) (w 0x48c28480610966 0x13dc28d89d280db 0x3d435488070a5a 0x189c41688ef0cd2)) (q (w 0x3134185806d0b16 0x122c25984a50932 0x1424030850304be 0x175425d812309e2) (w 0x1b6001820f07aa 0x1a6c4718cc9104d 0x23bc278841312c6 0x48c281850900c2))) (q (q (w 0xe4c033890c80f3 0x20b425e88c100ae 0x1e429688070d52 0x140c477841312c6) (w 0x13c4471806d05ca 0x12ec00182170a12 0xf542ea812300c2 0x10cc4da8eb880cf)) (q (w 0x4941f0832d0636 0x1e6465d8a830cd6 0x222429d85ef0ec6 0x18d203cc52d03a2) (w 0x1e448681bb168a 0x228c191835f100e 0xf542c585f100ce 0x23bc20989630baa))))) (q (q (q (q (w 0xc10b820f0a06 0x184471823705ca 0x1b4091850909e2 0x6ec165863080cf) (w 0xb9411b835f0cb6 0xc54677863080f3 0x8dc1ea80570376 0x1b4033858105ca)) (q (w 0x15e2ea8003041e 0x209c31b82b90ff5 0x77402b8393121a 0x19c2c0807912be) (w 0x23bc209896300da 0x12ec27888e30a06 0xc10783d50baa 0x15e03081230a12))) (q (q (w 0xe634d80391d65 0xe2c4af882713fa 0x258c1b58579121a 0x77401c4067917e) (w 0x22344b188bf104e 0x23bc27888e300ae 0x48c28480610a06 0x30d448640398826)) (q (w 0x175425d85310a76 0x23bc27888e307aa 0x48c28480610a06 0x1e636a8f4280db) (w 0x15a41eb876b07c2 0x14c14780d680fb 0x2f1c31b88310822 0x1f0c02e82e10866)))) (q (q (q (w 0x238c09b87b902c2 0x87c6b588f880a7 0x14c3658e570436 0x14b403e8889121a) (w 0x4dc2ea819303a2 0xfe403c405391c6 0x135c460892d0eaa 0x37f466584bd07a6)) (q (w 0x201c3548137105a 0x228c036821700a6 0x22341ea85d50072 0xc107885d00ae) (w 0x140c47784f111c6 0x1424030841312c6 0x21b43e140798246 0x201c1a9807903b6))) (q (q (w 0xe4451806d00a6 0x21740338963042e 0x15c4468003041e 0x238c1ea85d50976) (w 0x18428188ef09e2 0x104c12f81230a12 0x1b434d895e8073 0x76c24585670ada)) (q (w 0x1f0c52286d50ed6 0x83c42e80390966 0x15c44681370006 0x142447784f111c6) (w 0x104c03089630a06 0x1aa440340038246 0xc2c001852d105a 0x23bc01c84a50932)))))) (q (q (q (q (q (w 0x48c281850900c2 0x20b417b86728007 0x33642c586390c7e 0xf54001890b0bea) (w 0x48c28480610baa 0x37f41e9830a8007 0xa01cc3d5105a 0x1edc38240538c96)) (q (w 0x25b42c58599121a 0x14c48585f5007e 0x104c2ea83d512be 0x13c4284806111c6) (w 0x14e10080030246 0x14c3a48e410f69 0x142403085d507aa 0xf5417880030246))) (q (q (w 0x18409185090006 0x14e2a382ce8007 0x215c2ec8bdb1ccd 0x19e324891080af) (w 0x340426480e71299 0x15c1e084bf0a96 0x1b627784b9165e 0x5740af81b7161d)) (q (w 0x48203ec59b00f3 0x5243a381710c92 0x399c48f88490296 0x15442a78861101e) (w 0x1e244a884ef0a62 0x216045806d0ca2 0x166c2778b2f00f1 0x19443c986d5024a)))) (q (q (q (w 0x19c3e7808b00da 0x1e604284ef0972 0x49403c854b00f9 0x1e4c36a84ef0972) (w 0x19c3e7806d0ca2 0x19e581808b165e 0x19c2a7854b00b1 0x19e31084ef0972)) (q (w 0x11ca036c21505fd 0x15c42940798922 0x138c42f40578c3a 0x214a03ec6490c8e) (w 0x191c42f861d0bb6 0x35e17a899a810b 0x217c42b80570bea 0x203a02bc6490c8e))) (q (q (w 0x218402b865104f6 0x216403e884b010a 0x19c42a884d0116 0x204a02bc0c30392) (w 0x3092033c3750272 0x1f9203ec44f06fa 0xd8433a408585de 0x1962df80648117)) (q (w 0x238a002c0051041 0x6dc55c86491a1a 0x14c42a783030936 0x26e427540c3907a) (w 0x3d40618b7481b7 0x238c15288068187 0x201a073c649121a 0x48e07e84f30036))))) (q (q (q (q (w 0xeb47788ab901ce 0x132431d84b90ce2 0x2bdc41e81eb0186 0x24342f98c848187) (w 0x24e43248827070a 0x6dc0f5849b0246 0x13bc181850515ee 0x34b42bb40e78186)) (q (w 0x2d2c486836b0aa6 0x238c40388270852 0x39c061850509de 0x1e7c41340e78c92) (w 0x24340afc03f0247 0x39c670864911c6 0x30e061850509de 0x39e46a8cdd11c5))) (q (q (w 0x15c4264847901b5 0x2dbc25c84ef09a6 0x1f9c00d87dd0a9e 0x30e57b80c31572) (w 0x18ec32f8ab50621 0x17d44d489410c72 0x30e06185210186 0x3c7206dc54b10d1)) (q (w 0x30c271416f88fa 0x8406082748187 0x22ac2d84021887e 0x5a408c8033099e) (w 0x19e0de80668067 0x71409783851271 0x1a435583d082e3 0x656375822480d3)))) (q (q (q (w 0x6ee17289750629 0x5a0e4c4a70629 0x5e3a1844b0e52 0x6020fdc47b1349) (w 0x191c3f34225871a 0x8943f48ab30497 0xa3e4b88056844b 0xa6e3f98279169d)) (q (w 0x4a609481330d3d 0xa7627d8b3d11c5 0x1a2021c0430279 0x1c9c36a86f5159e) (w 0x1cc556887a854b 0x1ac0fe80e28597 0x1d9c0b1815d1b2e 0x1a5416140e38da6))) (q (q (w 0x30c0e088828587 0xbb65d5867c859f 0x16fc40e837d0fc9 0x239c19682ef9196) (w 0x6dc4b689a90812 0x70c40e42f18ac6 0xb3c44c880d0fba 0x1024177805685eb)) (q (w 0xb3c44c856306c6 0x239c55988e30a1a 0xbbe17a832d12da 0x22641b182f100ad) (w 0x2acc471850d059e 0xb3e2fa867505de 0x15a0b6c91102d9 0xd4c180426584ca))))))))) (q (q (q (q (q (q (q (q (w 0xbc6502868285df 0xd5417ac6470059 0xc4610082f8861f 0x15a16ec2dd00ad) (w 0xba417e420f841e 0x1aba19dc1050653 0xb9c4e2435986be 0x23021b1c3bd076e)) (q (w 0xcaa0a0c141028a 0x18f417d414585ce 0x9d458c83b48657 0x1b8c05b438d8716) (w 0xcac10a838c816f 0x85617d82e70602 0xe364c986431a99 0x23ba1d6cd9d00ad))) (q (q (w 0xede40f8885118a 0xd8e18083631325 0x209c403852d037d 0x191c0dfc68d111a) (w 0xd8c0f180ef076e 0xc04172816d042a 0x78c338802c83c7 0x24320f1c2fb0656)) (q (w 0x78a10ac8ef037e 0xb9c17d41e3871a 0xc040f181f113e2 0x54407884c883c7) (w 0x5dc663816d09a2 0x12da0a8c50703e2 0x2aa431a8d2d0072 0x132c1c58a130c32)))) (q (q (q (w 0x31cc0a881e306a2 0x1c4a01cc1e3068a 0x156425b85190856 0xbc21b1c8391a5a) (w 0x34441b186330b0a 0x132c1c58a130c32 0x78c1a8816d09a2 0xd14639803902a2)) (q (w 0x8fc466403983c6 0x78a11fc8f3110a 0xd4c10a82f1861e 0x5440f18355005a) (w 0x5ac01cccc50072 0x23544b18cda82a3 0x5ae0a882f102a6 0x3bc6f4864d1435))) (q (q (w 0x201c0b484d1131e 0x54447c83e706a6 0xb940f184cb07f6 0x5b40b582f10072) (w 0x546178815111de 0xe40a881f10519 0x1ec02b40398232 0x5462f0805680f7)) (q (w 0x28fa0b4c26100ad 0x32b43088471196a 0x18e4589416b8b82 0x16ba0b6c557113a) (w 0x14da0f1c1371d22 0xdac402830d07c2 0x184409b81e31832 0x1bfa0f1c7930e32))))) (q (q (q (q (w 0xe8c1d48371057a 0x121a10ac3f11cd2 0x8a40e4426189f6 0x218c33380230f9a) (w 0x1cda0e4c20d05ca 0xaf617283150452 0x206404e808101a5 0xc540a1813f055a)) (q (w 0xe4c40882bd15de 0xbec172835d0e6e 0x1fb408887ab05ca 0x75c0e581df13fa) (w 0x12ac1e140d3836e 0x15342a98d6d03bf 0x90415782ad0d0e 0xbc6172831d19de))) (q (q (w 0xbc41ca82410631 0x2d22178c7c905ca 0xd74050873304fe 0x2a13fc2e50726) (w 0x62c69384b51442 0x195451d8275028a 0x12c02882350e6e 0xbc4028c27f063a)) (q (w 0x38ba0c5c7c905ca 0x288c13582a90a3e 0x12ac04181a7031a 0x26354800901a2) (w 0x3540518a231d91 0x13c02483b30012 0x1e9c0c587c90013 0x1f7c3e581bd038e)))) (q (q (q (w 0x6aa027c1b701a6 0x352068c35d0142 0x188c24440d5896a 0x35b4207849f0aa6) (w 0x6a469585030e6e 0x1e1407680f11eb6 0x35606a80a3013a 0x1e1404b85031eb5)) (q (w 0x169439b418d8fbe 0x63404e802505fe 0x963ef82e501aa 0x198c51d80c11ad9) (w 0x21bc2a88e2f0183 0x387471740d5957e 0x1e1407688b10182 0x34401282b501aa))) (q (q (w 0x6dc0c5804f0236 0x6f43e480d30fbe 0x963e581c70f4e 0x9d43c280ed0289) (w 0x8a4068870f0656 0x25d40dd86af057a 0x2952027c7c90236 0xc541c982d10412)) (q (w 0x94027822f00ee 0x1f2c0de81c70f4e 0x2462012c1b705ca 0x3752027c2e50412) (w 0x1e1c22382df08c6 0xc5409f8465011a 0xb9402783931022 0x13e01289b301a6)))))) (q (q (q (q (q (w 0x3063cb81c71031 0x30409f81050b61 0x13c4d9839d08ca 0x141c570404f804a) (w 0x30641d89530482 0x4fc40c85070229 0x207c3d580c10286 0x34c0db81d3037a)) (q (w 0x206206ac04f004a 0x3040a1813f127a 0x22ac4d640c1903e 0x59c09f8143001e) (w 0x141c4d0817d020b 0x45601281b701aa 0x2bbc18a8a9f19bd 0x27406880810726))) (q (q (w 0x20043df87870222 0xb940a1813f022a 0x13c06a80c1038e 0x2760db80d3004a) (w 0x904025811902e5 0x13c04e883b12a6 0x130a012c1b7004a 0xa12027c025039e)) (q (w 0x1a1c2a6855303be 0x33bc1ca82ad055e 0x6dc041409d8482 0x208c1c980a1072a) (w 0x208c0db809d063a 0x940e182e5009e 0x6dc172882300a2 0x2062028c04f004a)))) (q (q (q (w 0x25d411782130212 0x14435783191022 0x940e182e5009e 0x940e181dd103e) (w 0xa142a98f46809f 0x3b407888b11a56 0x2455f88191302 0x13c40f88230fa2)) (q (w 0x940a981dd0386 0x70c0e787ed036e 0x1eb2004c237004a 0x130c3e44025839e) (w 0x70c3ef4025804a 0x1f7a027c9fd103e 0x1eaa028cf411bf6 0x1fb440c81d30102))) (q (q (w 0x3c04087a88107 0x4fc04181bd038e 0x6dc0bb8cc702fa 0xbd2007c5070232) (w 0x1f5a040c00f1202 0x3c004839d0222 0x20e0078193020a 0x204413829d1219)) (q (w 0x5cc0be81250a22 0x2404088802d0106 0x3e00481b7001e 0x24f43c381cb1031) (w 0x3e0078143027e 0x464007800912ad 0x29e435387dc8013 0x3e0e18009009e))))) (q (q (q (q (w 0x3c323892f1051 0x13e004804e801f 0x20641381c30fcd 0x24007804f1572) (w 0x201c0e787e6801f 0x240078024809f 0x3e323814e8013 0x1fe44cb82890e65)) (q (w 0x33a2012c7410726 0x2cbc40d408381ea 0x20ac34980831eca 0x6c40e8009004a) (w 0x20a4559882700ae 0x3d94030881a804b 0x207c34e80570012 0x965598827004a))) (q (q (w 0x210c0a581491031 0xb9401280f50b62 0x209c00d881d073a 0x25c2012c8291566) (w 0x20640a4883b0f9a 0x20740128ddd0392 0x20a455988270036 0x3ec351402585ca)) (q (w 0x205c45440619eca 0x27600d88828107 0x1d7a060c5d71305 0x2acc43440d189ea) (w 0x111c22680d101a7 0x174c20d40d18882 0x1d7c1e283cb0182 0x1df400d88c081ab)))) (q (q (q (w 0xf1406a87af13ba 0x34a06ac3c90ebe 0x1104223844d0036 0x335c78840d38ebe) (w 0x3b634e81dd1eca 0xf2c076899100ad 0x2304220844d088e 0xf2406a878518da)) (q (w 0x3443ad8df70f0e 0x34c3be875f078a 0x3b61e283c9152e 0x3e43c982a50ed1) (w 0x3d9426f878312d2 0x3914100879b0b6e 0x17d42c8898500ae 0xefc1e587450182))) (q (q (w 0x230434e81dd078a 0x1df46fb878718da 0x3b4068875b01a6 0x1d7c1e480d50f0a) (w 0x35e478840c1878a 0xf14069877d0182 0x110422684470792 0x3462f180568183)) (q (w 0x2222069c0391385 0x1a442d340d58d22 0x3c621f8bda81db 0x323a082c4ad0c55) (w 0x197469e41098722 0x46e1728f0e822b 0x9a209fc5e50889 0x17943bc41458d2a))))))) (q (q (q (q (q (q (w 0x2c615880b082cf 0xca03ec68f00f9 0x1a4c0ff40338072 0x1f1c193832a82ef) (w 0xb4c02b417d8c7a 0x63610480568317 0x15a0d3c2c500ad 0x171c02b41bb8bae)) (q (w 0x72616f8056838f 0x15a0e9c2c700ad 0x24402b408d811a 0x21e04380568123) (w 0x15a03bc07700ad 0x83402b407f80fe 0x7fe114805683bf 0x15a104c22b00ad))) (q (q (w 0x8c402b420d845a 0x82e10580568427 0x15a108c21100ad 0x97402b4229845e) (w 0x8b612d80568457 0x8f202bc26300ad 0x914120422f848a 0x86612282188463)) (q (w 0x9ba04bc245012d 0x191c060423583ba 0x9062918b8e847b 0x302122c20f0b1d) (w 0xb7402b425b8c96 0x98e1c782c884bb 0x264a117c2ab045d 0x6ec122426985ca)))) (q (q (q (w 0xf141e48a1c848b 0x230211ec23d1182 0x54451c426f9566 0x304323826e82a3) (w 0x9fe5d8813a8183 0x235a142c4bd0999 0x305c211429d8006 0x192402642a5914a)) (q (w 0x352a152c2a50553 0x74c13a42af8a86 0xf9c24142b18316 0x36a15ac8d511c6) (w 0x47426640db8a9e 0x164a08ec4b907ba 0x83a15ec5f707b6 0xaf40788b070c92))) (q (q (w 0xb162db85030886 0x3c2163c2dd0c6d 0x72431b42c98886 0x1c2c3698f3b0f86) (w 0x1f9c451833905e6 0xb1c168c0f50952 0x18e46fe866d1216 0x17dc100820f0e5a)) (q (w 0x23e42de84a9057a 0x16dc16288d50592 0x141c1ed8443087e 0x18da162c5050a06) (w 0x33aa163c2dd0376 0xb1a169c3e70262 0x2aa163c4a90bee 0xb7e01582190646))))) (q (q (q (q (w 0x6940cf8e3d1d49 0x37f401480ab03d6 0xa674782df0b22 0x181408f8c8d0b39) (w 0xa2c31988070e66 0xa416b80a9050e 0xb143e184a908ce 0xb1c68a888d07ce)) (q (w 0x140c46a85070fce 0xf6c6fb88e311f2 0x8c2014c5f70a0a 0xee41bf831d10a2) (w 0x37f4170828d1372 0x70428385910c82 0x864146411f83e6 0x28c0528e8f023e))) (q (q (w 0x7cc255809f08ce 0x345444685f70052 0xf6c6fb88e3058e 0x140c46a85070fce) (w 0x5a014c50511f2 0x66c2108527193a 0x1b6c3b6873b067e 0x1b3436586d11216)) (q (w 0x3d417b81631392 0x22fc47f856308a2 0x5a08fc07307ce 0x244c210852708d6) (w 0x1b6c495873b0336 0x58c36686cb0da2 0x2da4413401787ce 0x1cc414a873f0daa)))) (q (q (q (w 0x5c07d80f70d5a 0xf244858037067e 0x20dc266866d097a 0x158c2288219023e) (w 0xf9c45f88ff058a 0x1f9c03980291146 0x23e428188d50a0e 0x14141ed8df711c6)) (q (w 0x242c19f8016823f 0x2c9c6fe866d01ea 0x13c403811f0b22 0x119c04c80a3014a) (w 0xb142b18451013e 0x238c47c88bf11fe 0xa445183db1bee 0x1f9c28188d500e6))) (q (q (w 0x12ac06485050a0e 0x88400f8a0a802f 0x1bbc67e8aaf04a6 0x109403983e713fe) (w 0x17dc00b401f8e72 0x29cc09880ba802f 0xbfc1378201006e 0x1aa405386c1050a)) (q (w 0xce440386fd05ca 0x27244858453134e 0xe9c196831f053e 0xb040ec88ff130e) (w 0x14c47868920806f 0x2d5405481f4813f 0x1a3c486809f0aee 0x11bc01b803f1216)))))) (q (q (q (q (q (w 0x119c04c80cb019e 0x1c8436184a90bee 0x1f0c0ec82c1003e 0x1cc68a888d002e) (w 0x141c3f388bf058a 0x37dc47188f907ce 0x228c28188d507b6 0x242a00bc5050052)) (q (w 0x804107866d05a2 0x1cb42c986391bfa 0x110c21f85f70376 0x140c46a83db0a0e) (w 0x5e00b80290a0a 0xa606e804701b1 0x86200bc2c9002d 0x164423382870056))) (q (q (w 0xde35482ee8057 0xae25485f70055 0x302011c023012d 0x11e725817b0286) (w 0x135204cc01b0fd1 0xc6c18c836b0c82 0x24ac109874d024a 0x844545409f92a2)) (q (w 0x3852052c1c70afa 0x24d425c8ca7132a 0x29c1fe8928814f 0x12e46af40a78972) (w 0x2a40fd855c8153 0x11a054c5f517ae 0x12e466040479ca2 0x32e00188cc8177)))) (q (q (q (w 0xbac18d81ff04e9 0x1dea067cb670726 0x13441b440d9841e 0x15a06eccc511de) (w 0x30208fc213038e 0xa0411541439236 0x182433d417b862a 0x16e4065419f86f6)) (q (w 0x11e41cd40cb91d2 0x76616e89ea834b 0xb944f382330629 0x7fc08d41fb871e) (w 0x37b208dc3510996 0xc844b4423189ea 0x15545c38879072e 0x22e43248c911c2a))) (q (q (w 0x1a4c47888f30762 0x8c6118889b0d32 0x1f345d186191429 0x192405f88b91922) (w 0x1a7401f850d12d2 0x6341c542338462 0x9be32480d284a7 0x1fc068822904b9)) (q (w 0x9d40c6826480ff 0x8aa12ec2090096 0xb7410782650096 0xa160dd8c030c92) (w 0x2f8a143c6971051 0x3be421b428b956a 0x223c10f82c5825e 0xc137864913ce))))) (q (q (q (q (w 0xa14143803d11f6 0x8cc60186970d22 0xaa460142858462 0xa1e11886970466) (w 0x104c10f82c51051 0x1322154c26f11f6 0x10141d786af09c2 0x223c1c784b90c92)) (q (w 0x392460242a98552 0x104c2b086cb1266 0x734447882904de 0x1a44143829d0552) (w 0x8c41198c030d2e 0xc15341cd850a 0xed4129830084df 0x77c270814284a7))) (q (q (w 0x155450284c9031e 0xd444498c350212 0x12e4129834506a6 0x1a5c3248405009a) (w 0x300c0e682dd050a 0x20aa084c2310466 0x2f5417c4143838a 0x11ec276418f86aa)) (q (w 0x1a7468788a6839b 0x8c4348810908d2 0x71c1068eac8213 0x18cc0e386248463) (w 0xa1661e8b548467 0x250c6fb861f1569 0xfc286828789de 0x62c31b42a98212)))) (q (q (q (w 0x164a0c5c1bb0bf2 0x34ba162c1bb041e 0xb2163c55113de 0xb1a164c6990c92) (w 0x13bc59782d196ee 0xaa417181090972 0xb2615482c885bf 0x18fc055802b0315)) (q (w 0x17dc26384670232 0x1ae44e78ab51586 0x141c6b281e50952 0xaa416480c48057) (w 0x1c6445988288157 0xf9c09b84d90eaa 0x1a6447d82df0a1a 0x12d43e242c98552))) (q (q (w 0x964039806f0316 0xb8c0848b551052 0x23ec16f850d07ce 0xb2444782a90d32) (w 0x362175c6990552 0x64403980f50c92 0x20a40e1813104b2 0xb2444782eb0a62)) (q (w 0x23ec46b809907ce 0x143405582a90d32 0x17dc162409985be 0x26406240ab956a) (w 0x397204cc0030552 0x70e2e084ff133a 0x102c23c82ab1d61 0xf46568d6b0386)))))))) (q (q (q (q (q (q (w 0x1a1c589895b0b82 0xb8c04c86990c22 0x11c20e1c2a90212 0x2640e185510aa6) (w 0xc154810905c6 0x70e2e0899c8133 0x18445e38a351379 0xaa404c80c484b3)) (q (w 0x17cc0be86808133 0xb1c4f784811276 0x154425c84ef10b6 0x23ec68a888e818b) (w 0xaae3ca809282fb 0x98400289df0189 0x13bc4ed82c709a6 0x26408485510972))) (q (q (w 0x24e1048092800b 0x132062c25d0455 0x26415486490c8e 0x1c0604005800a) (w 0x18ca003c00d0016 0xeea005c4a90bfe 0x18cc23084c70ade 0x19940038c730952)) (q (w 0x2f741a084a30c76 0xbe2006c61112b6 0x18cc58982890c7a 0x192424e855306a2) (w 0xe2c16b800b000e 0x144ad8611001a 0x18ca002c0990212 0x132c63986190bee)))) (q (q (q (w 0x12a432481fb068a 0x219c1c78d27000e 0x160848099000a 0xaa446c868b11ad) (w 0x1a2c3f5400b800a 0x1a006c2a90fd2 0x1a2c44841fb9aca 0x1f1212ec2a9111e)) (q (w 0x243c41488b70e02 0xe4006800b0552 0x7cc32380050132 0x42416e83b50776) (w 0x2db441442618132 0x87c28686a71012 0x42448788fb02fa 0x2c039825d0552))) (q (q (w 0x2643248039001a 0x572144c647000a 0x4bc0dc89370b36 0x13bc35388291012) (w 0xaa4084804d0972 0x2640028039001a 0xa24323826106d6 0x6e6002825d0c92)) (q (w 0x13bc57682a303f5 0x9863008bbe83f7 0xe8405d428985ca 0x12e4277828912a6) (w 0x6e41548109009a 0x2ee32380990c92 0xef4265857d0461 0x16ac15541b985ba))))) (q (q (q (q (w 0x223c172811b023e 0x7cc40487c50e02 0x13441481b903d6 0x2c1548109121e) (w 0x2ec0028039001a 0x191c324809905ba 0x143409b82a48237 0x34005811b0b7e)) (q (w 0x243c04c86490072 0x9740fd80050552 0x2643248109051a 0x1014257411b800a) (w 0xfec2d584ef0996 0x42405d82e5009a 0x2ee15480990c92 0x1f1405d870104b9))) (q (q (w 0x7ac0f988291012 0x34154890f0236 0x1404c86490072 0xc323800b0212) (w 0x180c105858c800b 0x1ec043825a8017 0x1ee0ef82fc801b 0x266114814b12a5)) (q (w 0x30205dc0dd11b5 0x74c0628265010e 0x6ec088897b0696 0x1592043c20f0676) (w 0x127466a40c5891a 0x6ec10787b1000e 0x1c2aa82848213 0x44645c8b5f1e46)))) (q (q (q (w 0x33444b9845500a5 0x1e2449587930daa 0x1a029c7910ece 0x18e412c889d0952) (w 0x46e4ad85511626 0x184450a816d000d 0x324450a8006823f 0x2aa408f414b9172)) (q (w 0x1961108064823f 0x1f520b6c64504e9 0x31a0dcc815038a 0xd7403640c7812e) (w 0x82e1738a4680db 0x23b2110caf90535 0x2ce409481570dca 0x96e1c789648253))) (q (q (w 0x8be6b5803d045d 0x349c3428663000d 0x18643e6425d8aa2 0x1a0a5c9690296) (w 0x70e308895b0386 0xf8420b8a41184d 0xa2603784e8850b 0x3a146c3ef13c9)) (q (w 0x20a214dc64902aa 0x19443c98719192e 0x554002826f111e 0x154276429b8536) (w 0x83c11641038206 0x13b402a8049054b 0xa142f540498806 0x584258858317ce)))))) (q (q (q (q (q (w 0x1e4c36a84b9000a 0xa6a02ac7910e7a 0x5546f6429b8c8e 0x84610888708553) (w 0x191c0aa829b1149 0x357c49484e48537 0x8b2155c4b909e2 0x1a0403b86170206)) (q (w 0x7dc090863d0182 0x26d4129803705f2 0x30d41a8818d0efe 0x244425c829b05ba) (w 0x5b20c6c6490556 0x35ac2be8089041a 0x12e40c6864902db 0xbf40ef8bbe831b))) (q (q (w 0x26417284050b62 0x16c449d84ec83bf 0x48403d41f78972 0x2640fb81490182) (w 0x63432483af05ca 0xb440e3811a80f7 0x12e403d8b2f09de 0x29ec383805480f7)) (q (w 0x1c9c2df81dd1eca 0x1426f87930daa 0x2294447807b00e6 0x19240aa814f1206) (w 0x55446b4055848e 0x81c567405580aa 0x1cc434f86e700ca 0x93400e83cf0e56)))) (q (q (q (w 0x1bd40b0828501c2 0x13143c9848f0daa 0x2426f88fb1eca 0x230c4528073046e) (w 0x142df8155029e 0x235a032c07b0972 0x192402a806510f2 0x1b542b0882880ab)) (q (w 0x45446b84df0f26 0x1ec33b80d3000a 0x223a032c64900aa 0x15408a8065075e) (w 0x191c32482ab0c92 0x24ec67440558552 0x13bc25c89ef0c92 0x8f202ac05510b6))) (q (q (w 0x2ac0034065822e 0x192402a85570aaa 0x2ae0ee81b880f7 0x1c6488649001d) (w 0x3e02a85570aaa 0xa406380230165 0x12b417081050146 0x71405587ab0fda)) (q (w 0x54c00381b703a2 0x3d9407a828a8047 0x1e443b38cab0046 0x14c4002800f0ca2) (w 0x104c02a85550aae 0x37b2011c07b0b7e 0x155c2aa80071922 0x8e02a85510046))))) (q (q (q (q (w 0x2c1a014cc9111ad 0x17bc01440a381e2 0x1e443b3888b0ffa 0x1c29880050ca2) (w 0x8c0078649156a 0x28c02a85570aaa 0x155c2aa800700f6 0x1c25c8c4f00aa)) (q (w 0x3e02a85570aaa 0x23342788649014d 0x1542a88023001e 0x6cc0728184801f) (w 0x26fc0184023836a 0x17d467240298bce 0x26ba02ac5b7054e 0x361a03dcad71b96))) (q (q (w 0x293a051c7270d6e 0x19fc3ce87a50526 0x29e1bb853f0c16 0x1e9414b86e30045) (w 0x99c304807b0f3a 0x123430389788047 0x1dd423b40ab8a7e 0x18e400540b38ed6)) (q (w 0xd3c2fa86731862 0x186c48280068017 0x31e31b862f0c72 0x34e0aa8c91080d) (w 0x14d428b8d61104d 0xcd41368288820b 0x383c0b8842f0eca 0x1d4a08ac1dd0a86)))) (q (q (q (w 0x29c3ae856b1cd2 0x65c297853f091a 0xa6408a40a786ee 0x123c41385cd085e) (w 0x19a408280a708b2 0x77445f88ff0326 0xe740698d1f121a 0x29e6b887e711aa)) (q (w 0x172a082ce0f104d 0x41419a8e690e96 0x14fc246875d0e6a 0x22fc47f81970a5e) (w 0xcd4197813a822b 0x1d9c1d183a700f2 0x2e2c3d287a30e4e 0x12445da41178a6a))) (w 0x46e46a87c30dc2 0x1e84393876f0201 0x23fc5c581170f4a 0x203)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,19949194611137382822494212),(1,201),(2,1056889),(3,14631420108),(4,100609676443681),(5,1139538260751786024),(6,689131016530862120),(7,17114521721),(9,130868433726703586047631365),(10,1261025489527685125),(11,123709622427768),(12,693328631907169929454030012421),(13,16979533911),(15,8539151965798574524923558423240729),(16,515045625116864774940935815313),(17,116014499821909124719225305884511696774471886719910612438710738972),(18,6752066813069107642393),(19,117658012532788),(20,14093889002892570574913),(21,1013429776751894681),(22,138548733771828),(24,7181353014),(25,118759537975348),(26,2576165633193640785307732891901977),(27,106113879220276),(28,12953264180),(30,17114652807),(31,16979599447),(32,10330505465492771381255),(33,212947147625596995554257289220),(34,129659876868988179732037639),(35,972878135564640392),(36,549710364954077981220312350760),(38,9298122889581065871412),(39,9150287705672744706081),(40,1008892088639037473),(41,7646785365267071493142342181052441),(42,69520614172237559587872873),(43,1044931881714384936),(44,119861264662734),(45,106394844035917507338141728),(47,1961803824876260653513014481622999430490919507541960572932),(48,1427412406985301338753536574708771845163950105),(50,84122639941766),(51,38688836253901174958448669),(52,29233155025191528159365936206876821515287971119110),(54,801735851965055028),(58,1148557006153900205),(59,79723788034088),(60,106390194929471082820280337),(61,34894779011849069888095872348997663481071233499167),(62,38388006850631809420754975),(63,905329640255578152),(64,1116976278525190177),(65,900790302338998313),(66,792320315233451520006277144608),(67,86321930862632),(68,15503564852),(69,139104059891764),(70,84122371432488),(71,14429618309),(72,110511187370024),(73,495228912380657396922425835560),(74,21270224038766493337228964007430529044),(75,7379382251952721133609),(76,968374534258720808),(77,2150158270771006118234128973406212),(78,1139528365683712054),(79,1022608294667891713456812515368),(81,130870942632529593664536596),(82,15503237160),(83,23112760225375589627902463140107936239819447246888),(84,628950012780187053446386950279),(85,316951037252296286634104045600),(87,38388006895679900658098201),(88,477902587829124472164515381380),(89,130568711353293813119049760),(91,589386673684719498422297142695471054200836),(93,123159664861280),(94,71938096854073946101915783),(95,140204712665277),(96,9798992004),(97,139103321989175),(98,106390194929469983711371295),(99,9261328502072234344623),(101,1035951067718557792),(102,38690238206452976041852950),(103,1148518521837371432),(104,15638011944),(105,1148557009845149816),(106,1116963634611494999),(107,1139540463600754740),(108,100615246479400),(109,9150598493086072537208),(110,123155570753623),(113,4783684090760326793038664329484627715110936596),(115,846825948168123464490605592598),(116,1860034479222349855),(117,3568289390562598732611920067987327424508715033),(118,4686017983607143129113),(119,17047003262),(120,15503933645),(121,968374535534575763),(128,185587325331088049090046608328580860173294462881300512),(129,569519521387309359252769136775),(130,9150157083689821413436),(132,9408852907366608699432),(133,106390195064580722183626777),(134,10000425012),(135,846763051877277829),(136,1148557007630295197),(138,185587325331093496266251630552383674930632840282636316),(139,1427420573762594281006567336259795820086624288),(140,10268876852),(141,337595835044796161521454089369198056964121),(142,118211258589317),(143,9408911461862038233264),(145,9150161591139283165239),(148,49183545378065376905500901325257498645),(149,3468379716619109343251),(154,89464975092337560468619289),(157,32038674262801896899411984),(158,212945636025492529259076435972),(159,490934144717930540),(160,9150553418602596302968),(161,1143983581094486041),(162,572010485164548127),(165,140204712845364),(168,16711868456),(170,17114833118),(175,9335169463831663140919),(178,14497235149),(179,4021795574921199894572),(180,1044926384022028328),(181,1148544912935420097),(182,1148544912665772072),(183,1044962122311278799),(184,4685909874124731392020),(186,3568292112821534100119627774984186879459794973),(187,11474446837527853146167),(189,70124671231164953828556840),(190,623991299749632836744430034969),(192,16980123822),(197,13960060968),(199,139101174267956),(200,28412966809682178847457300),(202,1000363754440829448009365651462),(203,307041169708493860410606764060),(207,14093889002892301967407),(208,467994533489602041545992814728),(210,129756265242800),(211,106114751782952),(221,1908776),(223,74960116133581208356323425),(224,139103321989303),(225,140203236532430),(227,15638257704),(228,11879456808),(230,7933045822529713258646),(233,11879702568),(234,12483698833),(236,1139516819134160936),(239,76170259600465075204685864),(241,933483867202506863650611322905),(253,15101255840),(254,14647012062339038109700),(255,100617059360808),(257,11363433064927097757716),(260,96218475716648),(261,1017933926738911284),(263,11073388584),(264,707144865218076712),(265,127005875298344),(266,8296297848208988024850515218472992),(267,11074052148),(268,774709854475821097),(272,3925105400284590803143310207775232528530800671),(274,869299743725125656),(275,10847144907794660253702),(276,100616522227752),(277,1044931881714614312),(278,792724804889280552),(279,1148544911391768617),(280,127008761045032),(281,628944875177450043102717132840),(282,65967969625543085155113219779864010777),(283,15503646772),(284,1044962122311000199),(285,1139508573870653492),(287,9371954895824662298696),(288,106390195055573522861785119),(289,1035927981531652233),(290,124257967702056),(291,1491011),(293,136349643415576),(294,38690090668535231570845721),(298,15238150085414641737759),(299,1387247786604797972),(300,1148555909259911376),(301,9408708772937080184977),(302,1148541614467678398),(303,1646745),(304,76170259559929931591811124),(305,1148544361770221751),(306,1044931881580167208),(308,103366375186484),(310,28412155085388391460806675),(311,1135033558257049705),(312,9371981927318366920809),(313,21270224056100978138143382098443239432),(314,12483674284),(315,4612122911576070422557),(316,106390194929462836482801695),(317,933445177480538992479193014303),(319,7748197419632300903042046264410128),(320,12819341489),(321,316941969902775766349070458902),(323,16980386007),(324,1480779323962796200058800211902473),(325,119861197521044),(326,67133275152251083079786674996017242141),(327,103366374359080),(330,99143871166973854233985028),(334,16912449608),(336,115465919366389619713884238),(337,123709756727456),(338,792724803009544232),(339,9298194951023394496617),(343,316951037030912832053662965785),(344,12483698728),(345,127557309030589),(346,6937198167393267421107041014636569),(347,1010191112170186327141122588703),(350,15570935972),(353,96718751479049958212427805),(354,129755525840936),(355,631418941572179510276503748808),(357,255037713018322819097787834388),(358,63473233261627810621236608759038050370),(359,139103322161238),(361,15237474523479363805209),(362,21103948867120188807617410311779491865),(364,106390195055573522123563033),(365,77078245444445487419154622),(366,12953460776),(370,12282388532),(371,12550823988),(372,12013690932),(374,316951036920097241479032029206),(382,97867541938228),(383,846774597487591476),(384,103365100077108),(386,106390194929471083222999072),(389,14161658060),(392,103366038814757),(393,14093889002892302229583),(401,106115154288692),(404,90169886793780),(416,140204511649982),(419,106115153993800),(420,9335115465172194959549),(421,842263300809064500),(422,945837293662027800),(425,106115556941876),(426,139101174472756),(427,1337638912679927846),(428,106115154231348),(431,106115691372596),(432,139100905775156),(434,539065757831043960501898758054120083685405),(448,1148541614534811808),(449,572025328839942191),(451,15101255830),(452,104465886683271),(457,140200551833772),(469,1139537163924217958),(470,16711876648),(483,109411205955716),(498,108210962388052655999623236),(500,3468379739159299039239),(504,96718788507646093580116000),(505,14647043593583743614985),(506,140204376555640),(507,15089999660526313381934),(511,123709756219444),(512,8523409190731657134287),(514,1134989028707237940),(515,9408956492909435781240),(518,1035942826683719814),(522,8486403077402872586264),(526,116011832492164),(530,99135717629532080812924953),(531,11990775497364351410180),(535,4685909887870908629023),(536,14499438108649850052614),(540,9408969986661927780404),(542,15053020595190753755202),(548,1013428677306982553),(551,14093884498192089227295),(559,103365100068916),(568,1148544912935469256),(570,18135842811238431282331656),(578,118760410341428),(585,2150098845719558013830939430526982),(586,7140220307840622786016731407319048),(587,84931761757411104486957088),(592,1139540462191280180),(593,1148544913673674942),(607,1013430327178879111),(608,1396185707164606511),(623,1693423836756254761),(625,16980123700),(627,10330613570575056158737),(636,16711950551),(639,15503909071),(640,1139528366354800704),(647,38388006751547118584045593),(665,38689205305893830237855766),(668,106390194929467234932301856),(674,12618144960200965808201),(703,36573843402994766131421215),(705,62644372528673860516952405679890702344),(719,25577460692159741781977912399438903222636397125650),(721,9334597495682864062516),(724,100616454529047),(728,864791743836618804),(737,548888),(738,316951037510550711913650044960),(740,81922609283096),(743,77078245336349749439611014),(751,106114818875444),(756,99135754491495030840434713),(758,1139520661719777308),(766,110511187476613),(768,11946467380),(774,38690090803652566576455705),(783,123709555400911),(790,10330568511489306730504),(809,2150098845719631791801134525636612),(823,316951037916410611678642102313),(847,1751936540138848260),(848,11437553313091718209561),(851,123709487816756),(852,10537312308),(853,1823994134176776196),(854,1842008532686258180),(856,4685909891719199383577),(857,31435871731111196889497625),(858,188570405363750),(861,123709958053911),(866,3481873),(867,106390195064580722116526109),(868,68177841971287),(871,3449113),(873,3514649),(874,3547417),(875,3350811),(877,3416349),(879,3547421),(880,9150485859658302169097),(881,3547423),(884,36573843402994766265679897),(886,139103724847310),(888,3481897),(890,3547433),(892,14942340130748496445506),(893,1783483730447679532),(894,1819512527466643500),(897,792374717153412948367394447385),(900,3449141),(902,14647012049144898576388),(908,3547447),(909,84628017354219986402648089),(915,3547457),(919,3318085),(922,3318109),(926,3514697),(929,14610298737421724516418),(932,138555109081141),(933,14905541226988472623148),(935,9372085527150213128245),(939,113809722351750),(940,307041169708493862060008423452),(946,2596405950115504647231148992495624),(947,3514721),(950,3383655),(952,3481959),(953,14496727187),(955,14496800901),(965,1139537709519003701),(966,139101174423712),(967,1022615248536987143355796742169),(972,3416445),(975,576530577130709023),(989,15089733919008555704326),(998,139100905914420),(1004,572010484359241759),(1010,38690090808144070837764128),(1030,139103321718937),(1042,28412966809682179250135048),(1047,10330361346456203501573),(1049,14698610836),(1053,100617059221556),(1055,96718751587136349269131295),(1058,10330505479785952755729),(1059,15570346036),(1063,124805576818740),(1069,123709958054086),(1074,972861641145221172),(1076,1117012568181407864),(1077,1040441469917642804),(1081,4095636594410358423596),(1082,38689205287875036433350678),(1083,1139516820879081524),(1085,89464311009554755215458329),(1093,118210654609460),(1104,968382234062151812),(1111,9150409303414520447096),(1113,1396163717603188767),(1114,8215069157966257656968425051930630),(1120,1116972980930379896),(1123,38388006751549868503990294),(1129,316941969902712713202823757841),(1142,732948758678933967724783665156),(1146,1010196854899879905402200621122),(1152,1139511321576022068),(1156,8301904114219379490868),(1160,14429659188),(1162,139105000063037),(1163,2892057),(1168,28412966809682178847457288),(1169,3579060201952221798408),(1170,12618009843414641926169),(1173,3383639),(1175,16979828788),(1176,31133308234815862091358230),(1177,3383607),(1179,154485544902678),(1181,109411407282228),(1183,316941969902712713205172740113),(1184,2072826),(1185,2072795),(1187,864795044049289269),(1188,16846094484),(1189,139104060375188),(1191,8486403093895547002934),(1192,3383679),(1194,4685909879623765975069),(1195,1144014920733589556),(1200,119307280253000),(1206,2089213),(1211,1396149973036507155),(1212,316951037510550711912844738592),(1214,65289742594346048333979701),(1219,96718788228420167501291537),(1222,2892097),(1223,77078171409736024206540852),(1228,32154463441853626794769500527366956876862576443396),(1229,16980435108),(1231,7084410015748688412725),(1233,16979968052),(1236,2072764),(1237,139104060145843),(1238,123708212748441),(1239,262470492037476332793191841836),(1240,118760678555720),(1246,77078282337941882249027756),(1247,14093889002892771729463),(1248,16980123805),(1251,3416373),(1252,16980222140),(1253,2576128492272046993798201755557932),(1254,1148524020133937302),(1256,8486403079601895841820),(1258,38690090808125926412566548),(1260,139104194724048),(1261,140202833797270),(1264,572004986129932319),(1265,194070111248406),(1266,14905446628856040898589),(1268,10330469437794794242065),(1270,38690311993429820635922464),(1271,9408852906269715611783),(1273,2629929),(1274,123709958062285),(1276,127558516842548),(1277,139101174481056),(1280,3137879),(1281,96718788507646093647142937),(1283,2596405950115430860254854288506888),(1284,2596405950115504647231149126713352),(1291,1693423836756500553),(1293,1540300898059345990),(1295,96718788507646094117044256),(1299,3514711),(1300,31133049917342388060495894),(1302,117658012811350),(1303,316941969976585257893065359392),(1304,117658012852310),(1306,130857454665901),(1314,10330613552982870114321),(1316,1071986469256175665),(1317,38388006850631808145678353),(1325,139103792021668),(1333,19647073881740212246355976),(1335,18740379517029239962648584),(1338,154487222747158),(1339,115461676862963292151210078),(1342,2629913),(1343,1261089811427696662),(1344,11437274089914821238809),(1349,127558516768901),(1350,8781695128561727701157),(1351,10330505466592283009046),(1353,316941969976562748141802356758),(1360,96718788372538105631416337),(1369,249),(1370,14631420101),(1371,139101174472878),(1374,139650863194285),(1377,14497194132),(1378,1013430327178879174),(1379,869295345343234198),(1380,9150553435095270719608),(1386,96718788228420167501340689),(1400,14161658053),(1404,106390195055573521922596896),(1406,1139538264174731440),(1411,1035937873579024425),(1412,84628017435291377369079833),(1417,140204511650014),(1423,15503769766),(1431,15101255881),(1437,1139516820409344160),(1451,1013431976445812881),(1463,15101255813),(1470,1116958681976741911),(1474,2040023),(1477,14093889002891899527230),(1478,10330424396301230874632),(1486,96718788372538105765789725),(1495,118211594494100),(1496,1720445434922934319),(1499,127008492937417),(1501,96718788228411921164140573),(1508,38386604798997516188327944),(1512,168797668231353639991157475904853425307652),(1513,14430052500),(1515,16980123825),(1521,14430011540),(1522,15237582618668124790857),(1525,139104932864148),(1526,96718788498638895130607647),(1530,127008023060630),(1541,1589788262325731336),(1543,14905446628855839596585),(1545,869298094457880751),(1546,38690312124036959078678560),(1549,9150287690829337731133),(1558,316932297389292586809755336712),(1560,1139540459775164573),(1561,227053312335894),(1562,140202632290476),(1571,1040437629076996246),(1573,3210026233039891406868),(1581,28412966787175725985407001),(1582,1396185707835744278),(1584,38690312137547757826342943),(1585,122408425186410819356295234),(1588,2109531549725444853037173026586632),(1589,1044962121573064870),(1611,1396151622303997977),(1615,1148557008704381135),(1621,106390194929471082819952657),(1622,17114652870),(1626,140203236270257),(1633,1396172513025007638),(1634,2039961),(1637,14698446996),(1640,106390194929467234999345183),(1648,140204712665245),(1652,15101255828),(1658,38690238350585758451236886),(1660,31133418946813199529615377),(1661,1540278906014588953),(1664,14497235077),(1669,10330613566177009647636),(1670,3468379716618840883220),(1674,3800421132487614603289),(1676,123709957603473),(1679,1144050657679908961),(1683,140202833731774),(1685,1148541614736162970),(1690,96718788507646094385348637),(1691,1139516820878991505),(1696,2150158270771006118245676664365097),(1698,14497276037),(1699,972895731106570390),(1704,38688024583653881769361430),(1708,1396185707164459033),(1709,2040024),(1720,14429692057),(1727,139104999710893),(1732,96718788228420168440864793),(1739,106390194929461736971173917),(1747,7563957791726800871560),(1757,139104261824705),(1762,106390194929471082820001809),(1766,15237587135461220425759),(1771,31133418915280303409061913),(1787,15101255876),(1792,12987084341976450572320),(1794,119305065381912),(1797,10330469431197724491796),(1799,572010483352567839),(1803,262470492037476332790507159556),(1808,16980476083),(1816,93998705134287252797775901),(1817,38688024574643932124913686),(1825,1071984270166999175),(1826,15839584452),(1846,14905446628856040955950),(1847,1860043277261791305),(1850,1445712111543705673),(1854,20771337592410081520240230993746149422),(1855,2535563670948496279326200072478766),(1878,1044962122311000230),(1879,9150598490336890331256),(1884,9150337241971252297848),(1892,123709957578897),(1895,9408956494009484279928),(1906,1116958684795887703),(1909,139101174464672),(1916,154485075001366),(1917,129757942767783),(1918,1116958684124471319),(1938,139104060399804),(1943,16979968157),(1947,1265559328208117785),(1950,1130507972356915350),(1967,140204712976577),(1970,38690090668519286236192788),(1984,6491000021666615231900341082775577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2540566 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198430a83991e79 0x47448a86311592 0x31ac43485fb095a 0x40447c81c70426) (w 0x724413837d1c1e 0x77428a85350236 0xe740698d1f121a 0x4066b887e711aa)) (q (w 0xcbc06486090275 0x10bc08d8979066a 0x77447f85431c1e 0x35c43f3882706fa) (w 0xe740698d1f121a 0x47614c88728193 0x10bc4bc8335065e 0x209c2a1837d1c1e))) (q (q (w 0x45421d848f0192 0x2354053888d0202 0x1f9c0ee81930cd2 0x34c68f890d1ae2) (w 0x254418940a7873a 0x123429f856b0ec2 0x24343ec88268193 0xc46a848f01a6)) (q (w 0x4861be88268203 0x23fc0058291022e 0x347c00188d5121a 0x1f9c0ee839d01a6) (w 0x40408a85b71ae2 0x347c00188d5014e 0x19a41ce80d3121a 0x35c43f381dd0326)))) (q (q (q (w 0x38c392400b82a2 0x209a053c1d70586 0x34c48680e392aa 0x38ca08ac8070203) (w 0x45208bc337025e 0xd32005c1510016 0x2c3a4413b8226 0x3c4434400b82a2)) (q (w 0x303c21740f189fe 0x65c297848d0e6a 0x25e408e842e8293 0x4761be843b091e) (w 0x52428a80f111f1 0x383c19a832f023a 0x24340ee88bf11fe 0x242c29880d31a3e))) (q (q (w 0x2c46a839d0c96 0x242a0a7c003104e 0x53c0c2c64b02aa 0x52428a80f0831b) (w 0x383c19a832f023a 0x6344868d1f0a86 0x22fc47f864b073a 0x53c5db88d503ba)) (q (w 0x476413800b11f2 0x5243ac84590ec9 0x1c9c36a80688293 0x1e94096812700d3) (w 0x52428b8b8b05da 0x383c1be832f0156 0x5262de807303ba 0x34c4868d1f104e))))) (q (q (q (q (w 0x22fc47f839d0a62 0x2c46a864b1216 0x150c0a4414f823a 0x6144868d1f104e) (w 0x2c1ce88d5029e 0x47432588bf11fe 0x8044cd411d8006 0x77446a807308ea)) (q (w 0x2fd20a4c0fd066e 0x5245e984f112fa 0x5260c984b902a6 0x243468f80b302e9) (w 0x1b4c36a80d30e4a 0x235403985bd02c6 0x77445f88ff073a 0x3f40a488f90006))) (q (q (w 0x4742958525066e 0x2e325890b0016 0x192c4858d710229 0x2e5c2800b0fce) (w 0x33a40fd81a31351 0x27a453e8986822b 0x23bc08a8748823b 0x4ea08acb850016)) (q (w 0x2af44cf413b8972 0xc5c5b78ac88293 0x53e06d85fb1c42 0xbcc0ac8249073d) (w 0x24cc4e386d30e3a 0x356409787110e2e 0x5241be814f111a 0xcdc02788271392)))) (q (q (q (w 0x3f43a480db121a 0xe742a888070fce 0x7241198afc8293 0x251c0a481fb03ea) (w 0x1d2425485fb1392 0xe742a7855101b6 0x2c27788ee8293 0x187c003414f970a)) (q (w 0x1d240c2c9f51286 0x23bc08a8149029e 0xaa08acb850016 0x61406d854b0a9e) (w 0x23bc08a802b89f6 0x2e143a4800b170a 0x25042fa80c68017 0x2c4e088a2818f))) (q (q (w 0x6940e68348822b 0x197c1ef8ab51142 0x17d45eb894104ae 0x1b344e384b91352) (w 0xc46a807302c6 0x74407e800b1146 0x1f9c4778115100e 0x1b4c5224115970a)) (q (w 0x1f0c6ac812f0e2e 0xd6c77581e7104e 0x3f40b888268293 0x4544468149100e) (w 0x1f9c00588a311de 0x69c6094115970a 0x6ec32f80c68293 0x31e0c082dd1282)))))) (q (q (q (q (q (w 0x454005814f9146 0x34c4864115970a 0x58208acb85022a 0x1d220b8c3f303fa) (w 0x223208acb85022a 0x6063a480c30382 0x2e00581859146 0x45608a84f9022a)) (q (w 0x131c55a81411a8d 0x18ec32f8e051a02 0x242c0a984d11282 0x4ec4034141822a) (w 0x134447781410a5a 0x7ea09dc11502a6 0x2c09d414183e2 0x1d22005c115198a))) (q (q (w 0x45c4134115818e 0x45e3f388071146 0x1a6c68f80d31215 0x45e45181170277) (w 0x2e742b48d971395 0x271c392876b0e06 0x77436686d30daa 0xdc413f418d866e)) (q (w 0x1c7c3818b9d0752 0x1b7436d89510e12 0x4f407281990db2 0x382c0b1803b00d6) (w 0xcdc0ee8955031a 0x552072c0fd11a6 0x1dac48585690a62 0x4f600586d50c96)))) (q (q (q (w 0x15a46cb80c5056d 0x28c3298b9c818b 0x1ab4062876b0e4e 0xec0358827024e) (w 0x243409e8e0b02c6 0x23fc00584d101ca 0x3f419b81dd117e 0x201c08b88a30276)) (q (w 0x235447787e7022a 0x2c15788268077 0x243406987488147 0x23bc45180a3018b) (w 0x28e47788a30276 0x58c14c81270511 0x1c9c36a83a702ba 0x42c19a85c50ed6))) (q (q (w 0x774707837d0a86 0x235445f800b104e 0x1bec386816081cb 0x1b5450182990512) (w 0xcbc2e2876b0e4e 0xdf42a1810b066a 0x3e441381dd1c1e 0x23fc00580e501fe)) (q (w 0x235447788a3117e 0x2434088874881cb 0xec051888d01ca 0x242a072c7e7022a) (w 0x39434d8d1f0222 0x1f9c01d80a3111a 0xc08a88a311de 0x243408588268077))))) (q (q (q (q (w 0x58c36a813d0ed6 0xec00588d500e6 0x1f9c07e88ef03a2 0x252051c8070006) (w 0x34c413890d038a 0x23bc01d88d50e92 0x256001800b0fce 0x39645189c10e91)) (q (w 0x3fe0e28c0b0215 0x3fc3b5812d00d1 0x209c06281dd0216 0x23fc00588d500e6) (w 0x3e40728baf117e 0x12e4051809501ea 0x1a601d88ef0fce 0x66c10281830135))) (q (q (w 0x80c36d84750332 0x3f40b186cd138e 0x25419689a8812b 0x159c247848d0922) (w 0x34c48688270a86 0x1dac45f88ff0016 0x74403981630daa 0xc46a874901fa)) (q (w 0x1f9c477803b100e 0x2e3a488a31382 0xe7434d83f51a3d 0x2e03488ef0016) (w 0x13bc1518eaf0af5 0xa1c005403b83e6 0x1d5c4a5400b8e92 0x59443480a90bea)))) (q (q (q (w 0x12e433b88a31286 0x134400581531c0a 0xbc05840698e92 0xef40b9822d156e) (w 0x7b40468b3b13f6 0x1a4062402f85ba 0x1a6451800b0282 0xae3a4802b0015)) (q (w 0x1d24403810100d1 0x2a015c02b11de 0x47a005c02b1ae2 0x942015ccb50c22) (w 0x992034c21d1762 0x2a04ac22b0486 0x5c434400b970a 0x5c561405980b2))) (q (q (w 0x10f43dd8d0c802f 0x32aa04dc3e910ea 0x1d22051c4e7122e 0x60447740a98f16) (w 0x1be420c81948163 0x365c43a8a930a66 0xf9c47f88bf007e 0x115c2468e16818b)) (q (w 0x66c2b3818302fe 0x242c1a1852d0332 0x56c031806b018a 0x23fc45f80fd0e36) (w 0x14f43f381c50262 0x31600588e3104e 0x27844868ce10e91 0x2c47183e7104e))))))) (q (q (q (q (q (q (w 0x52479740d39146 0x34c446874906b6 0x375c45180c5100e 0x1b5436f87710ec2) (w 0xad43aa87511256 0x209c29e87e711f2 0x2a400588d511c6 0x316001800b11c6)) (q (w 0x316062818511dd 0x6bc0d8829f0171 0xa0c70081970a2e 0x22fc485803f10ea) (w 0x26a05cc53d11fe 0x2e434d8cf51c02 0x10c437187610d7e 0x6443aa892b00de))) (q (q (w 0x316c492892307d2 0xf9c41381310a7a 0x238c47f88bf11f2 0x23bc0ee800b11aa) (w 0x238c05487e7018a 0x25b4486409b8016 0x242c41385490153 0x3e0205cc00b11c6)) (q (w 0x1aac1488ecf1cda 0x3b240f481c91b4e 0x1ac07c8f2f0e4e 0x201c3aa805d0dc2) (w 0xad41f489210322 0x209c040813118b6 0x1f9c06288ff117e 0x23e41f3809b007e)))) (q (q (q (w 0x2c471890b0f16 0x209204dc0b911aa 0x26c03988270102 0x1e2c47c83e70172) (w 0x235406288e31216 0xc32587e70016 0x261c53e8a448137 0x2c77288e28173)) (q (w 0x43c4578172818b 0x36ec317408d811a 0x23e45eb85f50b82 0x235400588e31262) (w 0x1f0c4f18dc481a7 0x34c4468d37104e 0x14ec01f809b11aa 0x34e001800b11c6))) (q (q (w 0x39a05fc0bf04c5 0x1c5c5138003018a 0x23e405f888d1986 0x53c069890d1ebe) (w 0x192c451800b1216 0x316170825a817f 0x4e44468075019d 0x1d64858125104e)) (q (w 0x1d8404f8e6f11f1 0x4e43e1888d1b8a 0x24340ec8827005e 0x242c01f8ee500ea) (w 0x26c05f81251146 0x192c00588e311aa 0x230403f888c805f 0x5e441381070272))))) (q (q (q (q (w 0x2c47189610bfa 0x26c0488413024a 0xbe05f88a3005e 0x1d60058efd11c5) (w 0x1fe1f385bd1411 0x1fc47c8d7f188d 0x37143b0895114ee 0x209c3e180710922)) (q (w 0x242c3c68d37036e 0x243406a853b1146 0x2354092809b0c96 0x1d4446800b11c6) (w 0x23e203fc0bf005e 0xd043e1853119f2 0xe3c062863d0d0a 0x1d4446807f139a))) (q (q (w 0x26c00588e311aa 0xbc05f81251146 0x347c091402f8006 0x243401788e3073a) (w 0x39d45ce40758016 0x41c032407f8a76 0x2434071802e80cb 0x1f0c0f0808c8123)) (q (w 0x3734196876100f2 0x347c08988271c1e 0x243429d802f073a 0x223400588e311aa) (w 0x244403809b00ea 0x238c5f288d480eb 0x10f2046c90d0016 0x8546cb86c70a72)))) (q (q (q (w 0x2460eb871d0ec2 0x1e603c898d1541 0x365c36385390599 0x2444a881d70a76) (w 0xa841f18a1a813f 0x254410a87810a76 0x27c3b587271256 0x22fc47f8091011a)) (q (w 0xe7468f88d500ea 0x238c486802f03ae 0x414486408d8016 0xb042174091805e) (w 0x8644cd409f8922 0x78408781ab0142 0x2434413809f0f86 0x44c196807511aa))) (q (q (w 0xbc04883391216 0x1d604d808d100e 0x1d642a28a011715 0x2ac3b0805b19a2) (w 0x209c0e5837d1b9a 0x24419c807511f2 0x23fc45f88d5011a 0x2434017839d1a3e)) (q (w 0xbe001800b11c6 0xbc02dc64b07e9 0x1d645180b1005f 0x15d42bd845b1d9d) (w 0x19c01f8748811b 0x1d400588e3104e 0x2344864067911a 0x22cc38c87a5089e)))))) (q (q (q (q (q (w 0x26b4406890b104e 0x141c033880703ca 0x23bc04d800b11c6 0x19e03a888d005e) (w 0x19411481bb00ad 0x1d5202bc50702f2 0x22bc0738011016e 0xae415f8057024a)) (q (w 0x23e4737871d074a 0x24343a7837d0a92 0x23fc45f803f12da 0x6dc413800b11c6) (w 0x201c19b81ef0f86 0x19c283804703ca 0x228c04d802f11de 0x463a488d5022a))) (q (q (w 0x4400681070ee5 0x26c01788ef0a0e 0x20343a4400d8006 0x242c12a871c8023) (w 0xdf452582c1073e 0x228c41387c3066e 0x238c0db81f103de 0x23bc006809b0016)) (q (w 0x4404d400b805e 0x2434005802f11de 0x6f403e400b900e 0x2e02d800a801b) (w 0x23bc00581e50021 0x1f72005c09b005e 0x123c5034011945a 0x7c390402f8a52)))) (q (q (q (w 0x2e559800a803f 0x296a023c26b0129 0x236202bc9410c72 0x29d4584405b8006) (w 0x28d41c940658262 0x1f6a033cd270c2e 0x192400540758006 0x32ac29885828017)) (q (w 0x2461d588fa811b 0x240c4df80c3113d 0x26e2f38031120e 0x2860ab84270529) (w 0x37dc5b788a1070d 0x76c248808c8163 0x220c0078890811b 0x584021841e816f))) (q (q (w 0x243c00788e48087 0x86c1f08b1e817f 0x8041e6824f049a 0x16fc2fa899b1c8a) (w 0x137c3c986f500e6 0x3c41540c3800a 0x3c44c40c5903a 0x1bc04640cf914e)) (q (w 0x23ca037c7910ece 0x1ea046c8db001e 0x7142a1824115f2 0xfac14a407b8626) (w 0x1bec39786ab07e6 0x1e4439e85b90dfa 0x223a069c005142e 0xc1437c409d813a))))) (q (q (q (q (w 0x3566cb86c718c6 0x13fc37640e383ae 0x128c033822e81cb 0x19e23885c1093a) (w 0x39e44b83471101 0x237a018c6c90061 0x26c47540f98d92 0x18241c1867a8137)) (q (w 0x2c444040fd800a 0x40600d88ca81ff 0x416465800f11b1 0x41e405800f0ffd) (w 0x2c4a085c52911e9 0x70c24e855304b2 0x4462cb89be821f 0x44e2678af10991))) (q (q (w 0x83c0dd884f14b5 0x27940ba41158016 0x51c4ab411781c6 0x49e0058910823f) (w 0x4c600285bf0cdd 0x49c016801b004d 0x25b447340278016 0x2c1b086728277)) (q (w 0x2c08c8114827b 0x5064b089b0822b 0x8dc47c812100fd 0x9a4403832d0016) (w 0x33140af888d1202 0x2c01f825f0282 0x1fc66280a880ff 0x327c47c407f945a)))) (q (q (q (w 0x4e41ba890d1452 0x235444688270f3e 0x141c5f581130066 0x46408a807f0176) (w 0x2c516803f04be 0xcc55988a28067 0xe40168127004e 0x2c10540278016)) (q (w 0x91455a8275005b 0x15f404484ff0462 0x3b441440338016 0x2fc01387e900ff) (w 0x45613d80248227 0x223c11b82a70ca2 0x240c46180050226 0xc05f80270fd2))) (q (q (w 0x2f943c441138016 0x24400288d7142e 0x27411b800309a2 0x134401387e90d62) (w 0x1832090c00b0226 0x10740b64141800a 0x2c01e8cad014a 0x17040f184de814b)) (q (w 0x11c4656847f014a 0x1fa400281410122 0x243c08984d1004e 0x48600188d70242) (w 0x24450b80531051 0x235c090809d046e 0x1fa448180050006 0x2c08984d1004e)))))))) (q (q (q (q (q (q (q (w 0xc244bb859e80a7 0x1c6436a8a1f0982 0x19443f287930e4e 0x44e1bb81cf000a) (w 0x235c13785bf0065 0x3d9407b80d28243 0x77c5d88331105e 0x280c41f808511f6)) (q (w 0x1b544a8823706fa 0x1e2444788290e4e 0x48432881130f26 0x2cbc40488d7039e) (w 0x1447280bf0d4e 0x9c48188c30fd2 0x2c02988f1073a 0x33ec1f085ac810b))) (q (q (w 0x1c5c0bb8a270c0a 0x1834048857d0612 0x134400181bb11ae 0x1fa4042813706ee) (w 0x242090c005004e 0x6ec46b810f0c1a 0x14c47880050006 0x9c3f4808509a2)) (q (w 0x1e22087c121121e 0x5f426f80670f1e 0x23c4002800311ae 0x1fa404284d100a6) (w 0x14e0878303004e 0xe8c4ea82290b51 0x36419680f5080a 0x1e4c3938009051e)))) (q (q (q (w 0x27411b826f0ca2 0x1fa404284d100a6 0x43e0058005004e 0xf9c0b0801d0141) (w 0x1b5403984251eca 0x19443c8873d0f26 0x9bc087829d000a 0x27411b80090122)) (q (w 0x1fa404284d100a6 0x7600588c3004e 0x12c20283290181 0xb74423822b04ca) (w 0x2294005820f0376 0x2e34414404b803a 0x1fc47886a71012 0x1cc26f87930daa))) (q (q (w 0x1fa4002800311ae 0x12c01380bf11ca 0x9841ac404b8016 0x2394025888f05ca) (w 0x12e005801d114a 0x7445284d10099 0xe9a00ec00b0096 0x14407182c3051a)) (q (w 0x63c3ea404b86ee 0x1c9c3b687670096 0x1e4c3c487910f92 0x1f8431c8651027a) (w 0xcc52d87df082a 0x1414385f50376 0x1fac3f185c3041e 0x1f7400187db001e))))) (q (q (q (q (w 0x9c00e800b0036 0x2642e480d88097 0x9c3ee804b0fa6 0x12e005801d0036) (w 0x24cc4a88111060d 0x15419682c30e3a 0x1360028377006a 0x1ff4026818f112d)) (q (w 0x8fc4678639027a 0x17d40dd803314b6 0x3c025820f050e 0x7400d81050606) (w 0x136005800311a2 0xc1c3758041044d 0x24cc367876701aa 0x274406585b90b46))) (q (q (w 0x1f9438e87210e4a 0x141bb80510746 0x1060058303048e 0x10444d80ed1029) (w 0x4f401982870006 0xd543e68291065a 0x6ec52d86390ce6 0x106005820f0bea)) (q (w 0x234138857f0189 0xcb41aa8041019e 0xcc52d86390ce6 0x6c14385f50376) (w 0x2c001800f041e 0x12c00e8027009a 0x2c450883a8083 0x82403b82a4809b)))) (q (q (q (w 0x10a029c00b03a6 0x1b5c1f981870026 0x365c363843d0e86 0x14413d86e906e2) (w 0x1cf43c986d5000a 0x37c43e87910ece 0x1cf41f280530182 0x1e243c887b30eda)) (q (w 0x22144a78a1700de 0x220444380b70fea 0xd543e6804d048e 0xf7c09e8673065a) (w 0x296c1628639079a 0xa1c2fa81bb0066 0x12e4107801b000a 0x302009c00b0006))) (q (q (w 0x26406c8601021a 0x4a021c00b05ca 0x7401380410062 0xc08040138096) (w 0x2072020c01d0026 0xd5438c8501192e 0x18e450b86730f26 0x6ec4cd8a5b0122)) (q (w 0x4c10780050bea 0x12c020801d0036 0x3440bd40418016 0x2c14782e5041e) (w 0x1f942d489d4809b 0x7fc02681010b72 0xcb43e680f50012 0xa3c06c80910a02)))))) (q (q (q (q (q (w 0x10404e823710ee 0x14107804b0026 0x1d2009c00b003a 0x35c0724041804e) (w 0x17b2025c00b0bea 0xd600588d1006a 0x2c1c01a84e3112d 0xc02d823f0096)) (q (w 0x2c181800f050e 0xd6009801d0082 0x22a4018811501cd 0x2204466801b020a) (w 0x21ac58380ff0ca2 0xd401380750006 0x2c002801d0026 0x4c427187d4806b))) (q (q (w 0x3c3f5804b0fc2 0xd541da40418016 0x2c3e9822517ae 0x1f5413d87ca809b) (w 0x1fac3f185c3009a 0x142df8651001e 0x4c01a801d0082 0xa1c3ef4041804e)) (q (w 0x10600e80270082 0x24bc094821f1005 0xa47b28a8f05aa 0x104c041801b03ba) (w 0x25443c986f50daa 0x142df86510f12 0xb543fb40298016 0x138c005889f125e)))) (q (q (q (w 0x1420980830052 0x4a454740298016 0x1b5420980831eca 0x16fc32887930dea) (w 0x87c0a1800b000a 0x102014c02911fa 0x1ba2012c00b004a 0x38c5dd89e50e96)) (q (w 0x1e443b384130106 0x1e4c39381dd07e2 0x13600285bf0ca2 0x94005892f0fe9) (w 0x104c041827b009a 0xc400285bf0ca2 0xd402080c30052 0x14600e8013001e))) (q (q (w 0x2662029c00b0115 0x4b402987f7105e 0x150c7b28a8f01c2 0x1b542098083038a) (w 0x19443c887670f26 0x17d440a80050b7e 0x15600584e280a7 0x154018805100a5)) (q (w 0x10400780c30052 0x14600e80350026 0xcb41b08061020d 0x947b280f505fe) (w 0x224406782e50012 0xc402a805101de 0x7400d80c30052 0x1042098083001e))))) (q (q (q (q (w 0x2c0028013006a 0x44c4978800804b 0x104c00280830b7e 0x138c44d40298016) (w 0x4d2014c00b0052 0x8042c385e91492 0xbfc1e68ab50c36 0xd844458f251862)) (q (w 0x2c11d85f50b7e 0x2eec69a80d28063 0x3840188801105e 0x247b2816101ea) (w 0x1c9c209808300e6 0x1cf43c986f50daa 0x142df86510f22 0x30c474800f11e6))) (q (q (w 0xc600582e5050e 0x2f5c1aa835f0769 0x2214018889b00a3 0x23cc47480fd0052) (w 0x9404d82870186 0x104328878912a2 0x3c00980350b7e 0x2c002801d0036)) (q (w 0xb5449787fe801f 0x2c00d88ad0fba 0xa64a4813c804b 0x1347b287ff01ea) (w 0x1600d800503ba 0x27400280510a01 0x6c3ee8013004a 0x7408085f501f2)))) (q (q (q (w 0x193c00780030a26 0x4ec0058563004e 0x1600e801b001e 0x3c00282cf11b5) (w 0x242a002c01d0036 0xeb2007c005170a 0x1401387e71c0a 0x54446a401389a2)) (q (w 0x365c0b887428037 0x254436787671716 0x1c8439280f701f6 0xcb45ce80a70e3a) (w 0x2ac09e8673100e 0xcc52d88f90c72 0x7741bb85f50376 0x91c10788ff1146))) (q (q (w 0x2c001801b0086 0x22340a5890d1a3e 0x4c005804302a2 0x3c0638005001e) (w 0x6e14388ee8027 0x3c00281510026 0x1f9c7028d5a8027 0x762688005004e)) (q (w 0x804165849313d9 0x16f413982bb0602 0x77410f8a6f0266 0x96005807306ee) (w 0x3d416589ab0621 0x9600581dd004a 0x29c16189f30251 0x24bc4038025065a))))))) (q (q (q (q (q (q (w 0x23fc10f837714de 0x228c0ee8073117e 0x347c48685f5003a 0x12c47c85bd0296) (w 0x1400188d5001e 0x18c2012c00b0026 0x1f6408d848b03aa 0x30c430d88270a86)) (q (w 0xf6c2c3866110d2 0x4f4792806d05fe 0x77435483611116 0x347c2fa801d1146) (w 0x23e42de814b121a 0xc46a800f0096 0x9444682e50026 0x82018c00b000a))) (q (q (w 0x1f6443481d50916 0x2f8c32f866107b6 0x52c48685f50ce6 0x7e404f87c30016) (w 0x158c0098027104e 0x243400188d51146 0xb9411d80310296 0x3c0028025111a)) (q (w 0x365c08b40218016 0x1dac05980690d8e 0x1b544a886f10e4a 0x16f436586d10da6) (w 0x28bc0558bd0804b 0x7742a1837d025a 0x3d4010832d104e 0x944178163151e)))) (q (q (q (w 0x347c47c8031100e 0x3c0a5804b121a 0x4c03988bf11fe 0x235400e88a303ba) (w 0x6c00580050006 0x4e5c2800f000a 0x3e0098055001d 0x2c10781bb00ad)) (q (w 0xa2009c0051216 0x305200dc00b0d52 0x58c45a84930e96 0x1c9c36a8bbb07e2) (w 0x8d409583650ed6 0x22fc47f853b07d2 0x201c05481dd00e6 0xc46a85f50036))) (q (q (w 0xc2b18513007e 0x3c47180270fce 0x4c00288a31216 0x23e400f83a88037) (w 0x18cc2db85c10572 0x2ad424e861b13b2 0xcb431d865f0942 0x26a44a089a3009e)) (q (w 0x235445f85f5125e 0xfc01387e70006 0x4c451800f11c6 0x14485801b11de) (w 0x1448580550016 0x3e32380059566 0x25413281f30125 0xb740fd88470456))))) (q (q (q (q (w 0xc10780330376 0xd9a009c00b024e 0x2c0dd808713f2 0x213c18082fd05ce) (w 0x83c00286690232 0x14125800b0037 0x7e00787e6803b 0x1400e80390495)) (q (w 0x49c518401d8016 0x191c4134021800a 0x96002868d0f3e 0x15cc2988efd09b9) (w 0x209a013c50703ca 0x36403833f001a 0xf9c10f86b5004e 0x127446a837711f2))) (q (q (w 0x9e00583ff000e 0x141c3bb8e4310c9 0x1704006800b0afa 0x3c00280270c26) (w 0x2b0c1ff800704be 0x9406e85070232 0x141c224400d8016 0x3400788a2804b)) (q (w 0x3600f801d0042 0x2c0068039003d 0x2c01c801a801b 0x2c48880108037) (w 0x14e46a083a68023 0x1c743b08e0117da 0x3a429e81cb19ea 0xc0c12380bb0d36)))) (q (q (q (w 0x761ba813909a2 0xb0410f85bd18d1 0x6dc47c833f00e2 0xe0403388070f86) (w 0x21a4767802516ae 0x7428383ff002e 0x23fc08c800506ea 0xe4451825f11aa)) (q (w 0x7600584d1121a 0x8600582171515 0x3c008801d104d 0x3600f800d0036) (w 0x46174810d05f9 0x2df200dc00b006d 0x209a00ec00d001e 0xcf43b387a500f6))) (q (q (w 0x31746a887170e32 0xc0c123801d019a 0x23e400188d511fe 0x774002868d0066) (w 0x7e0078377001a 0x2e2c1d18af91cfd 0x9e5be800c804b 0x1c943b5819f0049)) (q (w 0x1b2c36986d512a2 0x23ba012c68d0192 0x6fa00fc00f003e 0x1400f88a30036) (w 0x83c00788ef0606 0x124081401b8016 0x84415280df1182 0x17403186e10002)))))) (q (q (q (q (q (w 0x91c0b0815d002a 0xc46a800d0606 0xd2c15880330972 0x83c00788070d52) (w 0x88c73e401f8016 0x2a046c4824104f2 0x1a6c57c8303048e 0x1c943b5882703ba)) (q (w 0x1b2c36986d51266 0x23fc01380cd003e 0xcc47c800311aa 0x83c0dd82bd080e) (w 0x774002869b001e 0x2a0200fc00b001a 0x3410d88271c62 0x9e002833f001e))) (q (q (w 0x17437081c90549 0x740b040298016 0x7c013802903ba 0x3c00180050d36) (w 0xdcc09f401d801a 0x19ac5ce8af906da 0x125c3cc87250ed6 0x7436686d30daa)) (q (w 0x77400f852d067e 0x3446a80050d36 0x30d200ec00f0006 0x7445182dd008e) (w 0xcc00d890d080e 0x83c18181bb057a 0x6e005800f11de 0xaf406d86bb118d)))) (q (q (q (w 0x54c027820f0376 0x4c451833f001a 0x1a9c40380050606 0x2c00788e30036) (w 0x1034159845e8027 0x9744f7885b1182 0xcc06d8013121a 0xc10781bb057a)) (q (w 0x6c2778d450972 0x4e005800f11c6 0x9b41f4806b0001 0x91c29e89231896) (w 0x209c00581dd0606 0x26ba000c8ef11aa 0xa40b0802f092e 0x91c359821b0446))) (q (q (w 0x33d406688ff0606 0x4dc0ee869b10ea 0x19aa00dc8d507ce 0x1c9c3cc805f04fa) (w 0xb6413b876b0ec6 0x54685841901ee 0x334181824702c2 0x14b409b869b03ba)) (q (w 0x2be40b34015867e 0x125c3cc876b0cd6 0x6c00a86cd0daa 0xf9c000852d067e) (w 0xc0c12380a511f2 0x33d4057890d11fe 0x774002869b10ea 0x23540068013026e))))) (q (q (q (q (w 0x600788ef0006 0x8aa008c00b0021 0xb7442382651d72 0x2c10780110376) (w 0x3c00080159146 0xdd449b88448003 0x3b3c76488270f86 0x4dc46a8123121a)) (q (w 0x761ba88268037 0x4dc00d8c1b1aa1 0xbfa00dc1530102 0xb9c19281b714fe) (w 0x9d41858d191a56 0x186430b8ecf0212 0x1a3c0c58635121a 0x1f0c0e484b50036))) (q (q (w 0x1461986cb108a 0xc009813711aa 0x83c15e801d001a 0x2c00780010376) (w 0x302000c00f002a 0xb40c482750472 0x1aa41a9828b0352 0x15f42e080210112)) (q (w 0x4a2009c00b09fe 0x94537816306ae 0xc0c123821f0b7a 0x2c1bb81dd00e6) (w 0x23042c48010802b 0x18547568e431df6 0x211c0168ccb04ea 0x15f404485c101e2)))) (q (q (q (w 0x23fc002801511f2 0x1a9c47786a911aa 0x34000800f0006 0x29ac41340158016) (w 0x446a8073043e 0x1a9c47781dd0006 0x6e005800f001a 0x8bc33182db1065)) (q (w 0x23e40788cad0c22 0xc0c00a890d0036 0x2c354800f0002 0x58410f8ef8802b) (w 0x1cc413812f038a 0x2c40386a711de 0x150c34680a28037 0x209c3e1890d025e))) (q (q (w 0x4c2e081e70056 0x54451801b11f2 0x23bc46a8001000a 0xc00688070d4e) (w 0x2e32009c00b001e 0x1cc413812f1df2 0x235410f800d0026 0x56000800f0006)) (q (w 0x8bc33185550d11 0x6fa00dc0f10c22 0x4c00281930606 0x243200ec00f11c6) (w 0x5447c801d0036 0x3c47180010606 0x6e10f850e802b 0x1a7c05a83eb0089))))))))) (q (q (q (q (q (w 0x3dc07d88ed0dca 0x1c5c37886d302b2 0x6dc09786a10e2a 0xec0fd88270f86) (w 0x87c0398303048e 0x6c451800b0b7a 0x804008401b91aa 0xc3438a86f110f6)) (q (w 0x53410f8d2706d6 0x276c4f782c7024a 0x142ca801b121a 0x400681530606) (w 0x4c25c800311aa 0x238c00a88ef09de 0x24ec5624013801e 0x100402c84c9097e))) (q (q (w 0x23bc277801311f2 0x3c47184b9002a 0x1a3409140138016 0x12144de8a8c802b) (w 0x5bc1e385cf0022 0x243401e8cad045e 0x17043098021002a 0x15f418180050112)) (q (w 0x23540008d1511f2 0x144c5618833000e 0x54c00984d10ac6 0x1aa40078003001a) (w 0x2f2441340158016 0x1344033890d00e6 0x345447c801511de 0x2354000800d0026)))) (q (q (q (w 0x1a00dc00f0006 0x3b2431a851d0c26 0x6ac05682e1096a 0x228c1a981eb1212) (w 0x2242e080210036 0x4c68a88f90afa 0xc46a8001001a 0x3c00a88ef002e)) (q (w 0x2e32003c00b0d52 0x201c41383851e6e 0x23540398013000e 0x3c00680010006) (w 0x24ec21c85ce802b 0x5ac01e8cad045e 0x13441818015121a 0x340098d1511f2))) (q (q (w 0x3c00188d50002 0x47a000c00b000e 0xe22003c00b0232 0x8a411581690502) (w 0x1f4413400d8376 0x2434134832d000a 0x238c01c88a30012 0x223408c898f000e)) (q (w 0x2c00787e70002 0x180400688c0800f 0xb94107828f0022 0x2c0078001111a) (w 0x1b5c01183f6801b 0x14a4291810b0666 0x150c1be814518c2 0x22fc47f88270d36))))) (q (q (q (q (w 0x2411b88f90192 0x23bc002869b11aa 0xc000888d0162 0x209a008c00b001e) (w 0x24008833f18c2 0x238c05888ef0d36 0x140078001111a 0x6435640118016)) (q (w 0x4b40d686cf0d8a 0x1c8c2a0810b01c2 0x24fc05c811d0e42 0x1a6c2488ad500f2) (w 0x2c354808e8027 0xab40ce81a0802b 0x230404b831d01e6 0x75405e80151592))) (q (q (w 0xcb430c80130f86 0x141a582ff04ea 0x54c46a88bf11fe 0x1c05888ef001a) (w 0x1b41c980090006 0x3c44686a905ca 0x3aa009c00b0002 0x90413c8bed1a82)) (q (w 0x1cf43b38723092a 0x86c12786f30de2 0x80410b8ac9063a 0x1cc45f88ff0026) (w 0x23e446a800d0b7a 0x240018007046e 0x1405888ef0d36 0x1aa4172806d0726)))) (q (q (q (w 0x2c000800f111a 0x882009c00f104e 0x125c1bc836f0ed6 0x1a6c0b18c2d0daa) (w 0x16c200ac52d067e 0x5407a86011592 0x24340098807104e 0x22fc47f80050022)) (q (w 0x2354006807305ca 0x1c47180b111de 0x2234004839d0006 0x160058001001e) (w 0x177c56386011591 0xb9447180051146 0x2c000800f111a 0x209c1f38064800b))) (q (q (w 0x23540028007001a 0x223411b88f90006 0x26005800f0002 0x209c31682d30d95) (w 0x244518323100e 0x23540068073000a 0x223411b88f90006 0x2c003800f0002)) (w 0x1566 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h44 h58 h79 h81 h92 h106 h110 h114 h120 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u50 := (R u114 Z2541 114)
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
  have good : Claims4 f s2540566 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3952,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z883,Z1808,(R u114 Z2796 114)⟩,⟨⟨Z178,Z4053,Z178,Z178⟩,(R u85 Z1104 85),(R u101 Z1996 101),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z484 u42 42),Z4157,(R Z484 u42 42),(R Z484 u42 42)⟩,(R (R Z1340 u92 92) u122 122),Z2259,Z3545⟩,⟨Z621,Z1569,(R u114 Z2574 114),Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3974 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,Z946,(R Z1843 u44 44),Z2851⟩,⟨⟨Z287,Z4074,Z287,Z287⟩,(R u21 Z1144 21),(R u120 Z2047 120),Z3318⟩,⟨(R u106 Z505 106),(R u85 Z1475 85),(R Z2325 u110 110),Z3616⟩,⟨Z705,(R Z1628 u28 28),(R (R Z2618 u49 49) u59 59),Z3883⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4011,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z985 u81 81),(R u101 Z1890 101),(R u121 Z2943 121)⟩,⟨⟨Z336,Z4098,Z336,Z336⟩,Z1199,(R u121 Z2106 121),Z3388⟩,⟨Z542,Z1517,Z2391,Z3661⟩,⟨Z782,(R u37 (R u1 Z1666 1) 37),(R u120 (R u114 Z2674 114) 120),Z3913⟩⟩,⟨⟨⟨Z149,Z4033,Z149,Z149⟩,(R Z1039 u92 92),(R u101 Z1937 101),(R u121 Z3138 121)⟩,⟨⟨(R u1 Z408 1),Z4128,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1228 120),Z2203,Z3465⟩,⟨(R (R Z590 u28 28) u44 44),Z1545,(R Z2434 u79 79),Z3758⟩,⟨Z814,Z1765,(R u120 Z2691 120),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,Z920,Z1812,Z2824⟩,⟨⟨Z182,Z4059,Z182,Z182⟩,(R u85 Z1109 85),Z2009,(R Z3263 u123 123)⟩,⟨⟨Z491,Z4161,Z491,Z491⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u106 Z2263 106),Z3566⟩,⟨Z651,Z1580,(R u114 Z2586 114),Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3979 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,Z967,Z1855,(R u120 Z2901 120)⟩,⟨⟨Z293,Z4079,Z293,Z293⟩,(R u85 Z1159 85),(R u120 Z2051 120),Z3323⟩,⟨Z515,(R u85 Z1488 85),Z2343,Z3620⟩,⟨(R Z720 u110 110),(R Z1632 u28 28),Z2630,Z3896⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4018,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1001,(R u101 Z1895 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z353,Z4102,Z353,Z353⟩,Z1216,(R (R (R u106 Z2166 106) u110 110) u122 122),Z3427⟩,⟨Z554,Z1530,Z2401,Z3670⟩,⟨Z786,(R u101 (R u65 Z1703 65) 101),(R u120 Z2678 120),Z3918⟩⟩,⟨⟨⟨Z155,Z4037,Z155,Z155⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),Z3158⟩,⟨⟨(R u65 Z437 65),Z4134,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1271 121),(R Z2220 u123 123),Z3501⟩,⟨Z598,Z1551,(R Z2458 u44 44),Z3763⟩,⟨Z818,Z1774,(R u101 (R u85 Z2736 85) 101),Z3938⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3964 u79 79),Z35,Z35⟩,(R u114 Z925 114),Z1817,(R u120 Z2837 120)⟩,⟨⟨Z187,Z4064,Z187,Z187⟩,Z1129,Z2029,Z3270⟩,⟨Z497,Z1381,Z2268,Z3574⟩,⟨(R (R Z670 u69 69) u79 79),Z1588,(R (R u114 Z2592 114) u122 122),Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3985,(R u65 Z70 65),(R u65 Z70 65)⟩,Z971,Z1866,(R u120 Z2908 120)⟩,⟨⟨(R Z298 u69 69),Z4085,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1169 85),Z2055,Z3333⟩,⟨Z519,Z1503,Z2382,Z3641⟩,⟨Z747,Z1646,(R Z2644 u123 123),Z3901⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4022,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1014 u28 28),Z1905,(R (R (R Z3077 u28 28) u44 44) u59 59)⟩,⟨⟨Z395,Z4108,Z395,Z395⟩,Z1220,Z2170,Z3436⟩,⟨(R Z564 u79 79),Z1537,Z2414,Z3721⟩,⟨Z790,(R u106 Z1749 106),Z2683,Z3923⟩⟩,⟨⟨⟨Z160,Z4043,Z160,Z160⟩,(R u85 Z1066 85),(R u37 Z1969 37),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4139,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1288,(R u106 Z2251 106),Z3512⟩,⟨Z609,Z1557,(R (R Z2482 u110 110) u128 128),Z3789⟩,⟨Z822,Z1788,Z2753,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3968 u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z930 u81 81),Z1837,(R u120 Z2841 120)⟩,⟨⟨Z247,Z4069,Z247,Z247⟩,(R u21 Z1133 21),(R u120 Z2043 120),Z3277⟩,⟨(R u106 Z501 106),(R (R Z1391 u92 92) u123 123),(R u101 Z2313 101),Z3579⟩,⟨Z694,(R Z1603 u79 79),Z2604,Z3874⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3997,(R u1 Z89 1),(R u1 Z89 1)⟩,Z981,Z1870,(R u121 Z2939 121)⟩,⟨⟨(R Z323 u5 5),Z4092,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1182,(R u121 (R u106 Z2093 106) 121),Z3341⟩,⟨Z531,Z1513,Z2387,Z3654⟩,⟨Z778,(R Z1656 u128 128),Z2655,Z3905⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4028,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1022,(R u37 Z1910 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z403,Z4113,Z403,Z403⟩,(R u120 Z1224 120),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3451⟩,⟨(R Z586 u28 28),Z1541,(R Z2430 u79 79),Z3746⟩,⟨Z794,(R u114 Z1754 114),(R u114 Z2687 114),Z3927⟩⟩,⟨⟨⟨Z174,Z4048,Z174,Z174⟩,(R u21 Z1077 21),(R u101 Z1985 101),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z462,Z4151,Z462,Z462⟩,(R (R Z1336 u92 92) u122 122),Z2255,Z3519⟩,⟨(R Z615 u92 92),Z1561,(R Z2486 u128 128),Z3816⟩,⟨(R Z826 u79 79),Z1798,(R u120 (R u114 Z2792 114) 120),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3954,(R u65 Z19 65),(R u65 Z19 65)⟩,Z894,Z1809,(R u114 Z2797 114)⟩,⟨⟨Z179,Z4055,Z179,Z179⟩,(R u85 Z1106 85),(R u101 Z1997 101),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z486,Z4158,Z486,Z486⟩,Z1341,(R u106 Z2260 106),Z3546⟩,⟨Z622,Z1571,(R u114 Z2579 114),Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3975 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,Z954,(R Z1844 u44 44),Z2852⟩,⟨⟨Z288,Z4076,Z288,Z288⟩,(R u85 Z1156 85),Z2048,Z3319⟩,⟨Z506,(R u85 Z1478 85),Z2332,Z3617⟩,⟨Z709,(R Z1629 u28 28),(R (R Z2620 u49 49) u59 59),Z3885⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4013,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z988 u81 81),(R u101 Z1891 101),(R u121 Z2944 121)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4099,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R Z1205 u56 56),(R u121 Z2109 121),Z3394⟩,⟨Z546,Z1519,Z2392,Z3665⟩,⟨Z783,(R u37 (R u1 Z1672 1) 37),(R u114 Z2675 114),Z3915⟩⟩,⟨⟨⟨Z150,Z4034,Z150,Z150⟩,(R Z1040 u92 92),(R u101 Z1938 101),(R u121 Z3143 121)⟩,⟨⟨(R u1 Z411 1),Z4130,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1229,Z2205,Z3467⟩,⟨(R (R Z591 u28 28) u44 44),Z1546,Z2435,Z3759⟩,⟨Z815,Z1770,(R u120 Z2692 120),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3960,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u114 Z922 114),Z1813,Z2826⟩,⟨⟨Z183,Z4060,Z183,Z183⟩,(R u85 Z1110 85),Z2011,Z3265⟩,⟨⟨(R u106 Z492 106),Z4165,(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u106 Z2264 106),Z3569⟩,⟨Z654,Z1583,(R (R u114 Z2588 114) u122 122),Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3980 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,Z968,Z1861,(R u120 Z2904 120)⟩,⟨⟨(R Z294 u69 69),Z4080,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1166 85),Z2052,Z3325⟩,⟨Z516,Z1496,Z2344,Z3632⟩,⟨(R Z723 u110 110),Z1634,Z2639,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4019,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1010 u28 28),(R u101 Z1896 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z374,Z4104,Z374,Z374⟩,(R u120 Z1217 120),(R (R u106 Z2167 106) u122 122),Z3432⟩,⟨Z558,Z1532,Z2409,Z3689⟩,⟨Z787,(R u101 (R u65 Z1704 65) 101),(R u120 Z2679 120),(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z156,Z4038,Z156,Z156⟩,(R u85 Z1060 85),(R u37 Z1960 37),(R Z3182 u61 61)⟩,⟨⟨(R u65 Z440 65),Z4135,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1274 121),(R Z2221 u123 123),Z3505⟩,⟨Z600,Z1553,(R Z2460 u44 44),Z3764⟩,⟨Z819,Z1775,(R u101 (R u85 Z2742 85) 101),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3965 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,Z926,Z1818,(R u120 Z2838 120)⟩,⟨⟨Z189,Z4065,Z189,Z189⟩,(R u21 Z1130 21),(R Z2034 u56 56),Z3271⟩,⟨(R u106 Z498 106),Z1384,Z2274,Z3575⟩,⟨Z671,Z1592,(R (R u114 Z2593 114) u122 122),Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3987,(R u65 Z71 65),(R u65 Z71 65)⟩,Z972,Z1867,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z300,Z4086,Z300,Z300⟩,(R u85 Z1170 85),(R u120 Z2056 120),Z3335⟩,⟨Z520,Z1504,Z2383,Z3645⟩,⟨Z748,(R Z1653 u92 92),(R Z2645 u123 123),Z3902⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1015 u28 28),(R u37 Z1906 37),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z400,Z4109,Z400,Z400⟩,(R u120 Z1221 120),Z2188,Z3437⟩,⟨Z565,Z1538,Z2416,Z3722⟩,⟨Z791,(R u114 Z1750 114),(R u120 (R u114 Z2684 114) 120),Z3924⟩⟩,⟨⟨⟨Z161,Z4044,Z161,Z161⟩,(R u85 Z1068 85),(R u37 Z1970 37),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z455,Z4140,Z455,Z455⟩,(R (R Z1309 u25 25) u28 28),(R u106 Z2252 106),Z3514⟩,⟨(R Z612 u92 92),Z1558,(R Z2483 u110 110),Z3791⟩,⟨Z823,Z1791,(R (R Z2776 u50 50) u56 56),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3969 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,Z936,(R Z1839 u44 44),(R u120 Z2842 120)⟩,⟨⟨(R Z270 u5 5),Z4070,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1140 21),Z2044,Z3280⟩,⟨Z502,(R (R Z1392 u92 92) u123 123),(R u101 Z2316 101),Z3613⟩,⟨Z697,(R Z1605 u79 79),Z2613,Z3875⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3999,(R u1 Z90 1),(R u1 Z90 1)⟩,Z982,(R u37 Z1873 37),(R u121 Z2940 121)⟩,⟨⟨(R Z326 u5 5),Z4093,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1187,(R u121 (R u106 Z2096 106) 121),Z3347⟩,⟨Z532,Z1514,Z2388,Z3656⟩,⟨Z779,(R (R Z1657 u92 92) u128 128),Z2656,Z3906⟩⟩,⟨⟨⟨Z139,Z4029,Z139,Z139⟩,(R Z1036 u92 92),(R u101 Z1932 101),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z404,Z4124,Z404,Z404⟩,Z1225,(R (R Z2195 u44 44) u59 59),Z3452⟩,⟨(R Z587 u44 44),Z1542,(R Z2431 u79 79),Z3747⟩,⟨Z795,(R u114 (R u106 Z1755 106) 114),(R u114 Z2688 114),Z3928⟩⟩,⟨⟨⟨Z175,Z4049,Z175,Z175⟩,(R u21 Z1078 21),(R u101 Z1986 101),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z470,Z4152,Z470,Z470⟩,(R (R Z1337 u92 92) u122 122),Z2256,Z3521⟩,⟨(R Z616 u92 92),Z1562,(R (R Z2487 u110 110) u128 128),Z3821⟩,⟨(R Z828 u79 79),Z1799,(R u120 Z2793 120),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3956,(R u65 Z21 65),(R u65 Z21 65)⟩,Z897,Z1810,Z2806⟩,⟨⟨Z180,Z4056,Z180,Z180⟩,(R u85 Z1107 85),(R u101 Z1998 101),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z488,Z4159,Z488,Z488⟩,(R (R Z1362 u25 25) u28 28),(R u106 Z2261 106),Z3563⟩,⟨(R Z643 u5 5),Z1572,(R u114 Z2580 114),Z3848⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3976 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,Z957,Z1845,Z2858⟩,⟨⟨Z289,Z4077,Z289,Z289⟩,(R u85 Z1157 85),(R u120 Z2049 120),Z3321⟩,⟨Z512,(R u85 Z1481 85),Z2333,Z3618⟩,⟨Z714,Z1630,Z2626,Z3886⟩⟩,⟨⟨⟨Z113,Z4015,Z113,Z113⟩,Z989,(R u101 Z1892 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z349 u69 69),Z4100,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1213,(R u106 Z2158 106),Z3395⟩,⟨Z547,Z1527,Z2394,Z3666⟩,⟨Z784,(R u101 (R u65 Z1692 65) 101),(R u114 Z2676 114),Z3916⟩⟩,⟨⟨⟨Z151,Z4035,Z151,Z151⟩,(R Z1041 u92 92),(R u101 Z1941 101),(R u121 Z3144 121)⟩,⟨⟨(R u1 Z417 1),Z4131,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1265 121),(R Z2217 u123 123),Z3488⟩,⟨Z592,Z1547,(R Z2456 u44 44),Z3760⟩,⟨Z816,Z1771,(R u37 (R u21 Z2710 21) 37),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3961 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,Z923,Z1814,(R Z2829 u56 56)⟩,⟨⟨Z184,Z4062,Z184,Z184⟩,(R u85 Z1111 85),Z2016,Z3267⟩,⟨⟨(R u106 Z495 106),Z4166,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1366 u28 28) u59 59),(R u106 Z2265 106),Z3570⟩,⟨(R (R Z665 u69 69) u79 79),Z1584,(R (R u114 Z2589 114) u122 122),Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3981,(R u65 Z68 65),(R u65 Z68 65)⟩,Z969,Z1862,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z296 u69 69),Z4083,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1167 85),(R u120 Z2053 120),Z3327⟩,⟨Z517,Z1500,Z2345,Z3635⟩,⟨Z742,Z1635,(R Z2641 u123 123),Z3898⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4020,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1011 u28 28),(R u101 Z1898 101),(R u58 (R (R Z2972 u42 42) u50 50) 58)⟩,⟨⟨Z375,Z4105,Z375,Z375⟩,(R u120 Z1218 120),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3433⟩,⟨(R Z559 u79 79),Z1533,Z2411,Z3716⟩,⟨Z788,Z1712,(R u120 Z2680 120),Z3920⟩⟩,⟨⟨⟨Z158,Z4040,Z158,Z158⟩,(R u85 Z1062 85),(R u37 Z1961 37),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4136,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1277 121),(R Z2222 u123 123),Z3508⟩,⟨Z602,Z1554,(R Z2461 u44 44),Z3784⟩,⟨Z820,Z1782,(R u101 (R u85 Z2745 85) 101),(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3966 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u114 Z927 114),Z1824,(R u120 Z2839 120)⟩,⟨⟨Z190,Z4066,Z190,Z190⟩,(R u21 Z1131 21),(R Z2035 u56 56),Z3274⟩,⟨Z499,(R (R Z1389 u92 92) u123 123),Z2276,Z3577⟩,⟨Z690,Z1597,Z2594,Z3866⟩⟩,⟨⟨⟨Z87,Z3990,Z87,Z87⟩,Z979,Z1868,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z305,Z4089,Z305,Z305⟩,(R u85 Z1171 85),(R u120 Z2057 120),Z3337⟩,⟨Z521,Z1511,Z2385,Z3649⟩,⟨Z749,(R (R Z1654 u92 92) u128 128),(R Z2646 u123 123),Z3903⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4025,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1016,(R u37 Z1907 37),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z401,Z4111,Z401,Z401⟩,Z1222,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3439⟩,⟨Z566,Z1539,Z2420,Z3724⟩,⟨Z792,(R u114 (R u106 Z1752 106) 114),(R u120 (R u114 Z2685 114) 120),Z3925⟩⟩,⟨⟨⟨Z172,Z4045,Z172,Z172⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1971 37),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,Z1319,(R u106 Z2253 106),Z3515⟩,⟨Z613,Z1559,(R (R Z2484 u110 110) u128 128),Z3792⟩,⟨(R Z824 u79 79),Z1796,(R u120 (R u114 Z2790 114) 120),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3971 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,Z943,(R Z1840 u44 44),Z2849⟩,⟨⟨Z284,Z4072,Z284,Z284⟩,(R u21 Z1142 21),(R u120 Z2045 120),Z3283⟩,⟨(R u106 Z503 106),(R Z1393 u123 123),(R u101 Z2317 101),Z3614⟩,⟨Z700,Z1606,(R (R Z2615 u49 49) u59 59),Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4003,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z983 u81 81),(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121)⟩,⟨⟨Z332,Z4094,Z332,Z332⟩,Z1193,(R u121 (R u106 Z2100 106) 121),Z3372⟩,⟨Z538,Z1515,Z2389,Z3658⟩,⟨Z780,(R (R Z1658 u92 92) u128 128),Z2657,Z3908⟩⟩,⟨⟨⟨Z141,Z4031,Z141,Z141⟩,(R Z1037 u92 92),(R u101 Z1934 101),(R u121 Z3132 121)⟩,⟨⟨Z405,Z4126,Z405,Z405⟩,(R u120 Z1226 120),(R (R Z2196 u41 41) u59 59),Z3454⟩,⟨(R (R Z588 u28 28) u44 44),Z1543,(R Z2432 u79 79),Z3749⟩,⟨Z796,(R u106 Z1756 106),(R u114 Z2689 114),Z3930⟩⟩,⟨⟨⟨Z176,Z4050,Z176,Z176⟩,(R u21 Z1080 21),(R u101 Z1987 101),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z471,Z4153,Z471,Z471⟩,(R (R Z1338 u92 92) u122 122),Z2257,Z3524⟩,⟨(R Z617 u92 92),Z1563,(R u121 (R u114 Z2516 114) 121),Z3823⟩,⟨(R u21 (R u1 Z836 1) 21),Z1800,(R u120 Z2794 120),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3958,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z908 u50 50),Z1811,Z2823⟩,⟨⟨Z181,Z4058,Z181,Z181⟩,(R u85 Z1108 85),(R u101 Z2000 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u106 Z489 106),Z4160,(R u106 Z489 106),(R u106 Z489 106)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u106 Z2262 106),Z3564⟩,⟨(R Z644 u5 5),Z1573,(R u114 Z2583 114),Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3978 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,Z959,Z1846,(R u120 Z2888 120)⟩,⟨⟨Z291,Z4078,Z291,Z291⟩,(R u85 Z1158 85),Z2050,Z3322⟩,⟨Z513,(R u85 Z1482 85),Z2339,Z3619⟩,⟨(R Z719 u110 110),(R Z1631 u28 28),Z2627,Z3895⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4017,(R u65 Z115 65),(R u65 Z115 65)⟩,Z999,(R u101 Z1894 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4101,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u120 Z1215 120),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3417⟩,⟨Z548,Z1529,Z2395,Z3668⟩,⟨Z785,(R u101 (R u65 Z1698 65) 101),(R u114 Z2677 114),Z3917⟩⟩,⟨⟨⟨Z152,Z4036,Z152,Z152⟩,(R u21 Z1044 21),(R Z1957 u110 110),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z434 65),Z4132,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1268 121),(R Z2219 u123 123),Z3496⟩,⟨Z596,Z1550,(R Z2457 u44 44),Z3762⟩,⟨Z817,Z1773,(R u37 (R u21 Z2716 21) 37),Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3963 u79 79),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u114 Z924 114),Z1815,(R Z2830 u56 56)⟩,⟨⟨Z186,Z4063,Z186,Z186⟩,(R u85 Z1112 85),Z2022,Z3268⟩,⟨⟨Z496,Z4167,Z496,Z496⟩,(R (R Z1367 u25 25) u59 59),Z2267,Z3572⟩,⟨(R (R Z668 u69 69) u79 79),Z1586,(R (R u114 Z2591 114) u122 122),Z3862⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3983,(R u65 Z69 65),(R u65 Z69 65)⟩,Z970,Z1865,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z297 u69 69),Z4084,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1168 85),(R u120 Z2054 120),Z3328⟩,⟨Z518,Z1501,(R Z2354 u42 42),Z3639⟩,⟨Z746,Z1640,(R Z2642 u123 123),Z3900⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4021,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1013 u28 28),(R u101 (R Z1904 u69 69) 101),Z3052⟩,⟨⟨Z379,Z4107,Z379,Z379⟩,Z1219,(R (R (R u106 Z2169 106) u110 110) u122 122),Z3434⟩,⟨(R Z560 u79 79),Z1536,Z2413,Z3719⟩,⟨Z789,(R (R Z1737 u42 42) u50 50),Z2682,Z3922⟩⟩,⟨⟨⟨Z159,Z4041,Z159,Z159⟩,(R u85 Z1064 85),(R u37 Z1962 37),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4138,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1280 121),(R u106 Z2250 106),Z3510⟩,⟨Z604,Z1556,Z2468,Z3787⟩,⟨Z821,Z1785,(R u101 (R u85 Z2746 85) 101),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3967 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u114 Z929 114),Z1825,(R u120 Z2840 120)⟩,⟨⟨Z191,Z4067,Z191,Z191⟩,(R u21 Z1132 21),Z2042,Z3276⟩,⟨(R u106 Z500 106),(R (R Z1390 u92 92) u123 123),(R u37 Z2285 37),Z3578⟩,⟨Z692,(R Z1600 u79 79),Z2601,Z3868⟩⟩,⟨⟨⟨Z88,Z3993,Z88,Z88⟩,Z980,Z1869,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z308,Z4090,Z308,Z308⟩,Z1180,Z2059,Z3339⟩,⟨Z522,Z1512,Z2386,Z3652⟩,⟨Z777,(R (R Z1655 u92 92) u128 128),Z2647,Z3904⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4027,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1021,(R u37 Z1909 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z402,Z4112,Z402,Z402⟩,(R u120 Z1223 120),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3449⟩,⟨Z567,Z1540,Z2425,Z3742⟩,⟨Z793,(R u106 Z1753 106),(R u120 (R u114 Z2686 114) 120),Z3926⟩⟩,⟨⟨⟨Z173,Z4047,Z173,Z173⟩,Z1076,(R u37 Z1972 37),Z3211⟩,⟨⟨Z460,Z4149,Z460,Z460⟩,Z1331,Z2254,Z3517⟩,⟨(R Z614 u92 92),Z1560,(R (R Z2485 u110 110) u128 128),Z3810⟩,⟨(R Z825 u79 79),Z1797,(R u120 (R u114 Z2791 114) 120),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3972 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,Z945,(R Z1842 u44 44),Z2850⟩,⟨⟨Z286,Z4073,Z286,Z286⟩,(R u21 Z1143 21),Z2046,Z3317⟩,⟨(R u106 Z504 106),(R u21 Z1449 21),(R u101 Z2322 101),Z3615⟩,⟨Z702,(R Z1627 u28 28),(R (R Z2616 u49 49) u59 59),Z3881⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4006,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z984 u81 81),(R u101 Z1889 101),(R u121 Z2942 121)⟩,⟨⟨Z333,Z4097,Z333,Z333⟩,Z1196,(R u121 Z2102 121),Z3384⟩,⟨Z541,Z1516,Z2390,Z3660⟩,⟨Z781,Z1659,Z2667,Z3909⟩⟩,⟨⟨⟨Z146,Z4032,Z146,Z146⟩,Z1038,(R u101 Z1935 101),(R u121 Z3137 121)⟩,⟨⟨Z406,Z4127,Z406,Z406⟩,(R u120 Z1227 120),Z2201,Z3458⟩,⟨(R (R Z589 u28 28) u44 44),Z1544,(R Z2433 u79 79),Z3756⟩,⟨Z797,(R u114 (R u106 Z1758 106) 114),(R u120 Z2690 120),Z3931⟩⟩,⟨⟨⟨Z177,Z4051,Z177,Z177⟩,(R u85 Z1103 85),(R u101 Z1995 101),(R Z3236 u59 59)⟩,⟨⟨Z473,Z4156,Z473,Z473⟩,(R Z1339 u122 122),Z2258,Z3525⟩,⟨Z619,Z1566,(R u114 Z2573 114),Z3824⟩,⟨(R u21 (R u1 Z842 1) 21),Z1801,(R u120 Z2795 120),Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
