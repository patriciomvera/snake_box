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
private def s2728202 : Store4 := (node (node (node (node (node (lf 286725) (lf 11745419407) (lf 14564270233) (lf 3318163)) (node (lf 13892706439) (lf 9224227824150620029082) (lf 61029808136231) (lf 98966515908636)) (node (lf 972865490711134356) (lf 1597507) (lf 16040960233) (lf 13087801408)) (node (lf 1026919682631049348) (lf 6375989319) (lf 3162371) (lf 17046683755))) (node (node (lf 13221601413) (lf 11879702673) (lf 53332690034775) (lf 3375481)) (node (lf 29139004497941) (lf 106115557138605) (lf 66527500738601) (lf 1597475)) (node (lf 846764701413228692) (lf 56630687948871) (lf 137454121795762) (lf 15033983072)) (node (lf 26940786663433) (lf 14027448521) (lf 3277077) (lf 26940786663433))) (node (node (lf 7305658333200028598407) (lf 12282388627) (lf 140202699612375) (lf 3539327)) (node (lf 1237015) (lf 69823350956087) (lf 16712016041) (lf 125355600674856)) (node (lf 53328528744465) (lf 114912455614661) (lf 16980598971) (lf 1638507)) (node (lf 1044931881915957384) (lf 14430134419) (lf 3309867) (lf 1044931881915957384))) (node (node (lf 110511187370117) (lf 1396149973036613654) (lf 123709555343520) (lf 85772107743256)) (node (lf 12282159239) (lf 140200551833775) (lf 130307497500845) (lf 136351522422836)) (node (lf 123708011454617) (lf 1925325) (lf 14093889002892771967038) (lf 138553498501216)) (node (lf 12685025453) (lf 999917878962176198) (lf 3506497) (lf 12685025453)))) (node (node (node (lf 1204357) (lf 8781505959783715618958) (lf 9150593986187843141784) (lf 3490145)) (node (lf 7674638247921714299016) (lf 35738221977645) (lf 1612349146650951718) (lf 13087506460)) (node (lf 1269787) (lf 1728707) (lf 130857723298000) (lf 125357211287616)) (node (lf 88859811084653856798556166) (lf 14966989007) (lf 3252619) (lf 88859811084653856798556166))) (node (node (lf 7231862348606289805445) (lf 106114751766673) (lf 69825498701903) (lf 3506553)) (node (lf 99516339626131) (lf 139101174472877) (lf 128108608659625) (lf 15301640227)) (node (lf 14966595735) (lf 113812943986823) (lf 1024101) (lf 15436636262)) (node (lf 10920688686960707141640) (lf 123709085556937) (lf 3490073) (lf 10920688686960707141640))) (node (node (lf 22541666164741) (lf 103915996995749) (lf 17114587351) (lf 100065222246416)) (node (lf 47830433718279) (lf 12953575611) (lf 1941739) (lf 138549740404776)) (node (lf 10805813393) (lf 119310502109321) (lf 2072701) (lf 17047289982)) (node (lf 1433773) (lf 14497235140) (lf 3522869) (lf 1433773))) (node (node (lf 110512261243017) (lf 100617260679318) (lf 13134568226422339960868) (lf 10201096216)) (node (lf 1253401) (lf 11806492703664705601584) (lf 69826438291503) (lf 12214362166)) (node (lf 319523) (lf 1794243) (lf 140203706269886) (lf 15772450916)) (node (lf 15906218149) (lf 999917328870719638) (lf 3162443) (lf 15906218149)))) (node (node (node (lf 1597587) (lf 35737416605713) (lf 16846119067) (lf 3359079)) (node (lf 10403094675) (lf 68723839311901) (lf 1071984270166999206) (lf 126454307012636)) (node (lf 12550627475) (lf 125907840344261) (lf 130857454665904) (lf 136352327729216)) (node (lf 100616656707719) (lf 13893165199) (lf 3350935) (lf 100616656707719))) (node (node (lf 10134560903) (lf 12953460905) (lf 140202833862875) (lf 3375485)) (node (lf 99516071190661) (lf 139100905971869) (lf 136904835915977) (lf 16912449571)) (node (lf 999903581216882830) (lf 127008023109831) (lf 206716776947816) (lf 16912449603)) (node (lf 10920940892388331913224) (lf 15101206729) (lf 3227943) (lf 10920940892388331913224))) (node (node (lf 92918464454791) (lf 103366241173652) (lf 12986944728738600452128) (lf 13422952464)) (node (lf 10268893331) (lf 140200686117047) (lf 1941613) (lf 13087703092)) (node (lf 12953329817) (lf 8560226109437932765320) (lf 139105000063164) (lf 15772336214)) (node (lf 1925295) (lf 14497120404) (lf 3473719) (lf 1925295))) (node (node (lf 95118293082253) (lf 12819341499) (lf 130307497435301) (lf 125354526933016)) (node (lf 1261025489527685128) (lf 106115691421873) (lf 16040911055) (lf 123157516910646)) (node (lf 125905692598437) (lf 7315529805) (lf 70927023841345) (lf 15772467302)) (node (lf 3288719399) (lf 14564384921) (lf 3342667) (lf 3288719399)))) (node (node (node (lf 10000343173) (lf 97318524493969) (lf 53332555702301) (lf 3285391)) (node (lf 1220629) (lf 139101174472891) (lf 1908841) (lf 11274616867)) (node (lf 51129505521685) (lf 15369609413) (lf 2056371) (lf 1638595)) (node (lf 127005875298439) (lf 1712209) (lf 3547567) (lf 127005875298439))) (node (node (lf 13355835527) (lf 12282405043) (lf 15101321431) (lf 3359103)) (node (lf 10537312389) (lf 1564735) (lf 15638241481) (lf 11274838056)) (node (lf 53328528777241) (lf 7896134315035445444742) (lf 16712007896) (lf 14362935382)) (node (lf 792726454291169416) (lf 1761491) (lf 3522857) (lf 792726454291169416))) (node (node (lf 110512261111943) (lf 1499191) (lf 123709958062288) (lf 15771762704)) (node (lf 100615582834823) (lf 12819325111) (lf 16980484301) (lf 125356405981236)) (node (lf 15101075617) (lf 12175328519692063703106) (lf 2089087) (lf 125359358771296)) (node (lf 4094042157) (lf 188022797295638) (lf 3350935) (lf 4094042157))) (node (node (lf 9731956871) (lf 12819325083) (lf 1062975421309026468) (lf 138548666662936)) (node (lf 88520954912905) (lf 106115624304800) (lf 16040714415) (lf 136351656640566)) (node (lf 125906229502117) (lf 13758931085) (lf 70926889590881) (lf 16643981419)) (node (lf 11879702695) (lf 15101272265) (lf 3473751) (lf 11879702695))))) (node (node (node (node (lf 286727) (lf 16040452263) (lf 16711884953) (lf 3375457)) (node (lf 13892968591) (lf 1548349) (lf 1612349146718330950) (lf 100066027552796)) (node (lf 972861642219094152) (lf 581699) (lf 16040960209) (lf 13423345728)) (node (lf 1368103) (lf 7449731143) (lf 3187075) (lf 138555109113976))) (node (node (lf 11074183301) (lf 106114751766697) (lf 69825498701915) (lf 3424633)) (node (lf 10182836931262867980292) (lf 106115557138589) (lf 15638257893) (lf 1638435)) (node (lf 846764701413179532) (lf 56630687883271) (lf 1024121) (lf 15301640259)) (node (lf 57727649128487) (lf 114912858284177) (lf 3375385) (lf 57727649128487))) (node (node (lf 1122313) (lf 837769598330101906) (lf 14967070935) (lf 83572547584016)) (node (lf 30238247673875) (lf 69823350956079) (lf 15638012073) (lf 126455112319016)) (node (lf 53330676293657) (lf 119310502125765) (lf 17114816731) (lf 1925320)) (node (lf 1044931881915941000) (lf 14698569875) (lf 3178801) (lf 1044931881915941000))) (node (node (lf 110512261111941) (lf 105015642742935) (lf 15504023779) (lf 10200834072)) (node (lf 14429642887) (lf 17114325175) (lf 9298226494919463764140) (lf 138550545711156)) (node (lf 123708011454609) (lf 1695939) (lf 140204511707358) (lf 139653010145376)) (node (lf 15906250925) (lf 999917878962176150) (lf 3522881) (lf 15906250925)))) (node (node (node (lf 1597573) (lf 1450033) (lf 16846151899) (lf 3514795)) (node (lf 7674638256168252850312) (lf 35738221977629) (lf 128108608413863) (lf 13423050780)) (node (lf 10537361555) (lf 1859779) (lf 130857723297968) (lf 126456722931776)) (node (lf 100617059377319) (lf 16040730831) (lf 3260675) (lf 100617059377319))) (node (node (lf 2617319431) (lf 12953460909) (lf 69825364451415) (lf 3539321)) (node (lf 10537312403) (lf 139101174472861) (lf 16712016103) (lf 15435874339)) (node (lf 855771900466610318) (lf 127008023060679) (lf 1024053) (lf 1925187)) (node (lf 10920940892388331929636) (lf 14027432137) (lf 3522841) (lf 10920940892388331929636))) (node (node (lf 22541666230281) (lf 103915996995733) (lf 17114587343) (lf 105562780467216)) (node (lf 47832447000599) (lf 140200686117051) (lf 1958123) (lf 100067638165556)) (node (lf 12953329821) (lf 119311039013001) (lf 14020102025498287898684) (lf 123159664394326)) (node (lf 1532077) (lf 14497235092) (lf 3359031) (lf 1532077))) (node (node (lf 7379454317793297612932) (lf 104465886920854) (lf 130307497681093) (lf 13087473688)) (node (lf 13745439023113) (lf 11806492703664705601568) (lf 13503516619794991923246) (lf 13087719478)) (node (lf 1351717) (lf 1925339) (lf 1148555359906676926) (lf 136354743648356)) (node (lf 15906349229) (lf 15101272279) (lf 3244363) (lf 15906349229)))) (node (node (node (lf 106662426886276) (lf 35737416572945) (lf 1126021967331868826) (lf 3457383)) (node (lf 12013756563) (lf 95509714816837451367415836) (lf 1044962122311188646) (lf 136349911810076)) (node (lf 14698373275) (lf 15369576645) (lf 129757943038128) (lf 138551351017536)) (node (lf 127005875314855) (lf 16040845519) (lf 3449251) (lf 127005875314855))) (node (node (lf 11208302727) (lf 11879653521) (lf 15101321435) (lf 3391869)) (node (lf 10268876933) (lf 139100905906333) (lf 136904835915945) (lf 17046683683)) (node (lf 1318945) (lf 118211393151111) (lf 16712007896) (lf 16913031292)) (node (lf 97318121824421) (lf 123709085524113) (lf 3375401) (lf 97318121824421))) (node (node (lf 110510650499207) (lf 99517749035156) (lf 12987084341976450695200) (lf 117657408552976)) (node (lf 100615582834835) (lf 12953575599) (lf 16980484325) (lf 13423247412)) (node (lf 15100813465) (lf 8560262138234951729288) (lf 16980590780) (lf 136353804124246)) (node (lf 1925307) (lf 1761367) (lf 3506487) (lf 1925307))) (node (node (lf 95118293049477) (lf 12685107379) (lf 1062977070778040516) (lf 126454038577176)) (node (lf 1261025489527668744) (lf 106115557105825) (lf 16040911023) (lf 125356540198966)) (node (lf 99517145063557) (lf 14027432133) (lf 70927023808609) (lf 136354877866086)) (node (lf 4228259887) (lf 123709622509769) (lf 3178833) (lf 4228259887)))) (node (node (node (lf 11074084997) (lf 11879702697) (lf 68725987057693) (lf 3309935)) (node (lf 15944596496403) (lf 103916399665309) (lf 66527500755045) (lf 12080021539)) (node (lf 51131384569877) (lf 15369543813) (lf 1859795) (lf 14362001475)) (node (lf 819750800968704134) (lf 53331750395921) (lf 3383707) (lf 819750800968704134))) (node (node (lf 11208417415) (lf 12550840499) (lf 140202833862863) (lf 3383707)) (node (lf 12147990677) (lf 35738356244535) (lf 15638241449) (lf 13087604776)) (node (lf 53328528777233) (lf 8486430125394151096454) (lf 16712007896) (lf 15034024032)) (node (lf 1044931881915957412) (lf 1794259) (lf 3162411) (lf 1044931881915957412))) (node (node (lf 84122371432581) (lf 170428463505446) (lf 1013431976446263456) (lf 136349106503696)) (node (lf 12282159251) (lf 140200551866551) (lf 16980484269) (lf 126455917625396)) (node (lf 123705863938201) (lf 1695949) (lf 1720445434923434078) (lf 126458870415456)) (node (lf 7315267629) (lf 188022327394326) (lf 3375425) (lf 7315267629))) (node (node (lf 11745239183) (lf 16845889723) (lf 1062977070777794724) (lf 139648178307096)) (node (lf 119307817394313) (lf 869299194305052832) (lf 140203773452495) (lf 138550679928886)) (node (lf 125906229436549) (lf 15906480269) (lf 70926889590849) (lf 16644923512)) (node (lf 12819243183) (lf 16711950553) (lf 3490135) (lf 12819243183))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819226767) (lf 136904298930377) (lf 3408225)) (node (lf 44533509398537) (lf 35738222026781) (lf 1612349146718330918) (lf 105563585773596)) (node (lf 972865490711134344) (lf 1614019) (lf 15906709681) (lf 117660629778496)) (node (lf 56628540153895) (lf 7449862223) (lf 3195139) (lf 139654620758136))) (node (node (lf 13221666949) (lf 97318390276241) (lf 53332690001999) (lf 3449251)) (node (lf 99516071190675) (lf 139101174472885) (lf 136904835916005) (lf 14362001443)) (node (lf 10805797015) (lf 12027736546106338197510) (lf 991333) (lf 15302418532)) (node (lf 57727112241161) (lf 15101206735) (lf 3408153) (lf 57727112241161))) (node (node (lf 22541666164743) (lf 1482805) (lf 17114587355) (lf 85771570872336)) (node (lf 47830433718291) (lf 69823216672815) (lf 9150634525732254580904) (lf 15771959336)) (node (lf 53330676293649) (lf 119311039013061) (lf 17114816699) (lf 16644636792)) (node (lf 385059) (lf 14161584277) (lf 3326257) (lf 385059))) (node (node (lf 92919001391241) (lf 104465887019174) (lf 1053968771944571074) (lf 98966247473176)) (node (lf 14429905047) (lf 17114325167) (lf 1957999) (lf 139650057355316)) (node (lf 8265006124671490523280) (lf 1794255) (lf 140204511707326) (lf 126459138850916)) (node (lf 12684992677) (lf 972895731106496662) (lf 3547567) (lf 12684992677)))) (node (node (node (lf 1204359) (lf 35737416622121) (lf 14967070875) (lf 3539297)) (node (lf 7674638256168252833928) (lf 35738221912093) (lf 131407143297191) (lf 123155772080156)) (node (lf 12550643867) (lf 1613893) (lf 1071986469257216176) (lf 12885778496)) (node (lf 96218610196615) (lf 14966972615) (lf 3293443) (lf 96218610196615))) (node (node (lf 2617434119) (lf 11879686289) (lf 69825364418639) (lf 3187075)) (node (lf 12147925139) (lf 103915996946589) (lf 15638257865) (lf 1925155)) (node (lf 999887088542466190) (lf 118210990497927) (lf 827445) (lf 16643981379)) (node (lf 10920940888539839889416) (lf 114912724066449) (lf 3522845) (lf 10920940888539839889416))) (node (node (lf 9739988966106397196292) (lf 103915996881045) (lf 9371954918371161194702) (lf 9664225296)) (node (lf 47832446984211) (lf 106115691372719) (lf 1925347) (lf 105565196386356)) (node (lf 15100813469) (lf 8560262142083443769540) (lf 139105067180221) (lf 125358687682646)) (node (lf 1925293) (lf 118761350267028) (lf 3408183) (lf 1925293))) (node (node (lf 1155085) (lf 855784546461073558) (lf 130307497681061) (lf 13423018008)) (node (lf 1261025489527685140) (lf 11806492703664705503264) (lf 13503584176538449985582) (lf 13423263798)) (node (lf 88255274414894044026257412) (lf 1053962173398220994) (lf 70927023841401) (lf 138553766936676)) (node (lf 15906218125) (lf 14564384969) (lf 3260747) (lf 15906218125)))) (node (node (node (lf 1089541) (lf 11215841098488869093392) (lf 68725987057755) (lf 3539303)) (node (lf 14161240211) (lf 106115557187765) (lf 1071984270166769830) (lf 138548935098396)) (node (lf 981886983818403986) (lf 13490495621) (lf 2056419) (lf 139650862661696)) (node (lf 100617059360903) (lf 16040714383) (lf 3482023) (lf 100617059360903))) (node (node (lf 13355786375) (lf 12953460881) (lf 123710025162959) (lf 3416479)) (node (lf 12147957909) (lf 7084401006900703232156) (lf 128108608430249) (lf 98967321215016)) (node (lf 18143888220177) (lf 127008023044231) (lf 2040040) (lf 17046683715)) (node (lf 97318121808009) (lf 14027399313) (lf 3457321) (lf 97318121808009))) (node (node (lf 92919001325703) (lf 846776247694688404) (lf 12987084341976450596896) (lf 125353990062096)) (node (lf 10268893319) (lf 140200686117039) (lf 15906676941) (lf 117659824472116)) (node (lf 12953329809) (lf 8560262142083443769480) (lf 139105000063164) (lf 138552827412566)) (node (lf 128655344124076) (lf 52232641372183) (lf 3522871) (lf 128655344124076))) (node (node (lf 918828892453732493) (lf 12685107355) (lf 1062977070778040484) (lf 15771828248)) (node (lf 119307817394327) (lf 869299194305052832) (lf 17114718415) (lf 126456051843126)) (node (lf 125906229469349) (lf 15906513101) (lf 70927023808577) (lf 138553901154406)) (node (lf 7449485359) (lf 136904298930391) (lf 3359063) (lf 7449485359)))) (node (node (node (lf 13221568645) (lf 106114751783057) (lf 12839492372788972978204) (lf 3482023)) (node (lf 29138736029715) (lf 139100906021045) (lf 57731273498665) (lf 12214255651)) (node (lf 85837127663781805736280076) (lf 8412634141899923931268) (lf 1859763) (lf 14362894422)) (node (lf 1035923583082487942) (lf 1513254010252525584) (lf 3178761) (lf 1035923583082487942))) (node (node (lf 13355901063) (lf 12148170899) (lf 15101321423) (lf 3441023)) (node (lf 12147925125) (lf 69823350956091) (lf 128108474212521) (lf 13423149096)) (node (lf 53330676293661) (lf 8486466154191170060422) (lf 17114833147) (lf 15302459492)) (node (lf 8560081976655523119240) (lf 1728659) (lf 3244331) (lf 8560081976655523119240))) (node (node (lf 110510650499205) (lf 170428463505430) (lf 123709958062240) (lf 138548129792016)) (node (lf 14429642899) (lf 17114325179) (lf 139104127590605) (lf 12080472116)) (node (lf 106113677893777) (lf 1679555) (lf 1720445434923434046) (lf 15772418144)) (node (lf 4094009381) (lf 1540282755446259734) (lf 3408193) (lf 4094009381))) (node (node (lf 13892722831) (lf 12550824091) (lf 1892455) (lf 10469269532)) (node (lf 720660063086346376) (lf 106115624206496) (lf 140203773452463) (lf 139650191573046)) (node (lf 810742502202318980) (lf 5436465223) (lf 70926889394241) (lf 16912449643)) (node (lf 16040468655) (lf 15101272217) (lf 3539287) (lf 16040468655))))) (node (node (node (node (lf 1106053) (lf 16040583343) (lf 123709622395033) (lf 3440993)) (node (lf 6493974569610265067656) (lf 68723839311931) (lf 1612345848116068390) (lf 10469531676)) (node (lf 972865490711117960) (lf 1630403) (lf 15906513073) (lf 123158187999296)) (node (lf 88858040197222780681601030) (lf 14027448519) (lf 3227907) (lf 139654889193596))) (node (node (lf 13221798021) (lf 11879686313) (lf 69825498701911) (lf 3473785)) (node (lf 10268876947) (lf 106115557073053) (lf 128108608659657) (lf 15033172003)) (node (lf 10805764239) (lf 127007486189767) (lf 991285) (lf 15435874371)) (node (lf 57727649128457) (lf 14027448465) (lf 3424537) (lf 57727649128457))) (node (node (lf 13745036271621) (lf 1387141674136010772) (lf 14967038159) (lf 9663963152)) (node (lf 30238247673863) (lf 106115691405495) (lf 909419) (lf 136350717116456)) (node (lf 10805813401) (lf 128107668906181) (lf 16846119099) (lf 16913072252)) (node (lf 10994736881380318609442) (lf 14564237461) (lf 3391797) (lf 10994736881380318609442))) (node (node (lf 110512261177481) (lf 104465887019158) (lf 1876069) (lf 105563317338136)) (node (lf 118209782145159) (lf 1581121) (lf 69826438291535) (lf 105565330604086)) (node (lf 303139) (lf 1925327) (lf 140204511576254) (lf 15301697636)) (node (lf 11611185293) (lf 999917878962077846) (lf 3293511) (lf 11611185293)))) (node (node (node (lf 1597575) (lf 35737416605737) (lf 14698569883) (lf 3391845)) (node (lf 10134659219) (lf 68723839311917) (lf 1071984270166999238) (lf 125354795368476)) (node (lf 14698127515) (lf 13758963909) (lf 130857723101360) (lf 15772155968)) (node (lf 127005338443943) (lf 16040714439) (lf 3326211) (lf 127005338443943))) (node (node (lf 4764917767) (lf 106114751733905) (lf 123710025195735) (lf 3219847)) (node (lf 10537345173) (lf 139100905971885) (lf 15638257833) (lf 16643981347)) (node (lf 999903581619536014) (lf 127007083520135) (lf 2039929) (lf 16644595832)) (node (lf 10920940892388331929608) (lf 15101206733) (lf 3178789) (lf 10920940892388331929608))) (node (node (lf 9740061023700435124228) (lf 103366241173668) (lf 1843297) (lf 13087408144)) (node (lf 47832446984199) (lf 12953575607) (lf 2056427) (lf 12080144436)) (node (lf 10805780625) (lf 7969930299079227113608) (lf 16980590828) (lf 126458199326806)) (node (lf 1532079) (lf 14094467220) (lf 3424567) (lf 1532079))) (node (node (lf 86321394720901) (lf 4228358203) (lf 128108474179749) (lf 117657945423896)) (node (lf 1261021641035644936) (lf 11806492703664571285536) (lf 17114718439) (lf 117659958689846)) (node (lf 99517413531813) (lf 6241787981) (lf 70927023841377) (lf 139653278580836)) (node (lf 1433647) (lf 16711885015) (lf 3293515) (lf 1433647)))) (node (node (node (lf 1409359877) (lf 106114751783081) (lf 53332555816989) (lf 3162479)) (node (lf 7748434236364146507923) (lf 106115557187741) (lf 1071983720075411622) (lf 139648446742556)) (node (lf 1286173) (lf 125907571875973) (lf 2056403) (lf 1638467)) (node (lf 127005875364007) (lf 8781650092566125265038) (lf 3514795) (lf 127005875364007))) (node (node (lf 11208351879) (lf 7084346957107568115856) (lf 140202833862871) (lf 3539325)) (node (lf 99516339626117) (lf 9298023808194401632412) (lf 16712016101) (lf 105564391079976)) (node (lf 35736342732825) (lf 8486466157489772093634) (lf 2040024) (lf 17047249022)) (node (lf 128104447385737) (lf 8265082710607389065360) (lf 3506473) (lf 128104447385737))) (node (node (lf 110511187370119) (lf 103366241058964) (lf 12987084341976316379168) (lf 126453501706256)) (node (lf 12282175639) (lf 17114341567) (lf 15906676909) (lf 123157382692916)) (node (lf 15100813457) (lf 8560262142083443753096) (lf 16980476092) (lf 139652339056726)) (node (lf 1417261) (lf 188022797295686) (lf 3277117) (lf 1417261))) (node (node (lf 918828892453707908) (lf 16845873339) (lf 1044961022799544484) (lf 136349643374616)) (node (lf 119307280507017) (lf 106115624304816) (lf 17114718383) (lf 15772074038)) (node (lf 125905424130181) (lf 15906480325) (lf 70927023611969) (lf 139653412798566)) (node (lf 7449468967) (lf 136903762043033) (lf 3424599) (lf 7449468967)))) (node (node (node (lf 11074117765) (lf 12953460911) (lf 1826911) (lf 3252619)) (node (lf 15944596496389) (lf 139100906021021) (lf 66527500754985) (lf 12885426211)) (node (lf 103914654638235) (lf 1630279) (lf 1728691) (lf 15033172035)) (node (lf 1384489) (lf 123709085573321) (lf 3211529) (lf 1384489))) (node (node (lf 13356032135) (lf 12550856883) (lf 17114603743) (lf 3506559)) (node (lf 6641530511650192507012) (lf 35738356211759) (lf 16712016073) (lf 117659019165736)) (node (lf 35736342700049) (lf 8486466157489704943750) (lf 16980599003) (lf 15436677222)) (node (lf 1044928033423917192) (lf 14698602707) (lf 3260715) (lf 1044928033423917192))) (node (node (lf 92919001325701) (lf 170427993604118) (lf 123709957996704) (lf 139647641436176)) (node (lf 118209782145171) (lf 12819292335) (lf 139104127590573) (lf 15772057652)) (node (lf 106113677861009) (lf 1794253) (lf 1720445434923302974) (lf 136354475212896)) (node (lf 11879686309) (lf 1540282755446259734) (lf 3440961) (lf 11879686309))) (node (node (lf 11745222791) (lf 16845856923) (lf 61029942616103) (lf 92369446043676)) (node (lf 7969714099905612644488) (lf 106115489988768) (lf 9372022478413690945710) (lf 12885450816)) (node (lf 1026915284316102788) (lf 7449747535) (lf 70926620958785) (lf 16913358972)) (node (lf 12819226791) (lf 16711885001) (lf 3277149) (lf 12819226791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x181a3c4c2830aa9 0x99a3c5c5a70c4a 0xb540ea478d8472 0x18d430742cb8596) (w 0x166c2fa83dc8c1f 0x17d23c7c0f10b46 0x184c24347918c76 0x172a2cac5f90b2a)) (q (w 0x1e562d187938c76 0x18d4319479784ba 0x1e6628e84908c67 0xc723cdc0cb01d9) (w 0xf241e584d3004a 0x1e761dd853f0a9e 0xf643cfc7910b45 0x157a3d1c0f10f43))) (q (q (w 0x164e2fb85930c7a 0x153c3d2c5170795 0x1ea629e854e8f4f 0xf623d5c63b0c71) (w 0xc541e647ad8b26 0x134c36c47af817a 0xa942a847b18dc6 0x1d840ac87128f67)) (q (w 0x1ede0a981048f6b 0xb2616482d303a9 0x1c0a3dcc1510209 0x1d123ddc71107fe) (w 0x19b23dec4030802 0x1efe3de867707fe 0x1f06189817508f5 0x154a3e1c4010da5)))) (q (q (q (w 0x2d41e547c58a7a 0x1d7c0ac87108f8f 0x1f2e26987a88f93 0x1c4c38a87cd8e12) (w 0x1f4615287c48f9f 0x18e43e9c63b0c05 0x1f5e2bf84548fab 0x154a3ecc5750abd)) (q (w 0x159a3edc53d055e 0x18742fc47dd85ae 0xc4c1a947df8c26 0xc4c26984728fc3) (w 0x1f9620087028fc7 0x17d23f3c4bd08e5 0x1fa61eb87d38fa6 0x1784304c60b0c11))) (q (q (w 0x1fb619583e48fd7 0xf222cbc5970c7d 0x14f42a8463f861e 0x5d43b481d48fdf) (w 0xcb41f347f182de 0x1fd620086ec8fe7 0x176a3fbc2c10abd 0x126c3ac47f98c76)) (q (w 0x1ff605a86808ff7 0xbfa3ffc22303a9 0xec423048018462 0x201605a86d29007) (w 0x155a403c0b50dc1 0x2d4372480989a6 0x170430085ee9017 0x1d12406c1c706b2))))) (q (q (q (q (w 0x8f4128480f8a6e 0x8c417b4811815a 0x205615285529027 0x205e0a882d705f9) (w 0xf2a40cc2830aa5 0x644135481b8772 0xbda40fc2cf103b 0x2086152816f0596)) (q (w 0x752411c2b10aa5 0x2bc3fe48258a82 0xd4c1b983548ffb 0x20a60ef81d4904f) (w 0x4a2e3c6350b8d 0x13642ab46358e5e 0x20ae29e88228e5f 0x9aa416c2b104a1))) (q (q (w 0xb6c0ea482f8316 0x18e63fc863885b7 0xc4c12a851f079d 0x189431147f982ea) (w 0x1842418c5df0c47 0x147c13446118c76 0x17062e081c68c77 0x70a419c1750379)) (q (w 0x144a41ac22302de 0xf6241bc4db044e 0x180c2fac59b0bea 0x130c11881c09073) (w 0x20f6160825a9077 0x11da226c40d0899 0x151c290483f8626 0xc3c1d583569083)))) (q (q (q (w 0x21161ff85329087 0x173a423c53d0ac5 0x157c12d863d0c4a 0xa7415781d48b9f) (w 0x212e11c82529093 0xf5a245c48b0a69 0xb04176484d884e 0xa7c15981d4909f)) (q (w 0x21463ea855e853f 0x7522c7c5910b1d 0x94c12882d903ca 0x17ea2c8c2390f1a) (w 0x21562e988538c16 0xbaa42bc23f03a9 0x114a42cc4530fd6 0x135423947e98fd2))) (q (q (w 0x1f4e3e9845290b7 0x97a42ec54503a9 0x82c177485590aa 0x16642d5485f8a22) (w 0xbf415382c88b57 0x12153c14b05fe 0xbda2c3c5890b0e 0x14222c4c1ff03f2)) (q (w 0xdd42714861876e 0x3c2271c50b0a22 0xefc42048638096 0x219e11c824e90cb) (w 0x17522dcc5990b71 0x21a612d85d58b32 0x1722435c18f03a9 0x5e443345998b32)))))) (q (q (q (q (q (w 0x16f62de81c68b93 0x7522f5c5eb06b1 0xa6c0ea486d852a 0x134c23a429b855a) (w 0x21be0f28250855b 0x1e2e079878b08ad 0x1a12438c4df08e9 0x3c2439c1430272)) (q (w 0x160400248758f2a 0x21541ed45818b06 0x16d630e85b48b07 0x21de3cd879f07b5) (w 0x165e2fd85970ab5 0x21722fdc13908a5 0x31c078485d899e 0x169e31285a690f3))) (q (q (w 0x1f4c426487b8bbe 0x14f42b2487d884e 0x16be31685ae90ff 0x11da440c3ef1035) (w 0xb8c2b548838636 0x166c2e5825e910b 0x172e08581208b37 0x1482443c31b07a1)) (q (w 0x25a444c3bd0482 0x15aa445c0ab0216 0x100c29c488d85ba 0x2246032808a911f) (w 0x2132449c3b907c5 0x17de31e86250bee 0xbba312c5451119 0xa84436463d8426)))) (q (q (q (w 0x2236119889090db 0x14ca202c4050a65 0xee41e6489187f6 0xa4409b82ee912b) (w 0x226625b8534912f 0x93a1fac3f50a6d 0x78c2a8851903be 0x227610f82fc9137)) (q (w 0x14da44fc07b0115 0x12ac29a48a187f6 0x229627e81d49147 0x16ea44ac3eb1129) (w 0x5b60e3816d0b5e 0x21b22d7c04b0ca1 0x752453c2a50efe 0x8ac17f48a98456))) (q (q (w 0x8ec0bf824e9157 0x13a440641cb8396 0x9c0bf48ad89ce 0x22c62318490915f) (w 0x18ec13381ff0339 0x6c12948b38a3e 0x22aa45ac0b1020e 0x12fc3a148ab8542)) (q (w 0xbfc11582c8916f 0x187430948b985f2 0x129625285388c27 0xb2230ec1f905f9) (w 0x22ee17c82ff0452 0x22a245ec51904a1 0xbe417f82c7059a 0x22fe0cb82649153))))) (q (q (q (q (w 0x752460c7910c41 0x43414048c3858e 0x231e1688264918b 0x23260b182290115) (w 0x95a449c3eb1125 0x1cfa465c0190036 0x134c2a848cd893e 0x20a60fd8828919f)) (q (w 0xbfc12882570476 0x1fe03f812e91a3 0x1592469c0b50799 0x147412748d58a2a) (w 0x158e277856291af 0x1da46cc51d04a5 0x163c002437b86f6 0x236e03c808a8b1f))) (q (q (w 0x94a16dc2e105b5 0x80c13248dd82f6 0x14f4170856511bf 0x1e340ff826891c3) (w 0x15040ea88e38472 0x21be437825291cb 0x1e322f1c5e50bc5 0x238c2c848e785b6)) (q (w 0x23a6168878c8b23 0x23ae11c88e11091 0x5fa476c85d0ac9 0x94c1e688ef8626) (w 0xec4256835491e3 0x23d616482fc91e7 0xec13248f782b2 0x754166889c91f3)))) (q (q (q (w 0x75244ec2a90532 0x21fa47dc2a90532 0x123a47ec8fb03fa 0x741e648ff88c6) (w 0x240e167826a9203 0x2172482c32f11e5 0x241e2b4856709ee 0x136c26988af04a5)) (q (w 0x1f1c1e887a70a3e 0x11e2457c0b507fa 0x242e2a789098a2a 0x21740ea82dd0acd) (w 0x14642648550921b 0xa9417c825111a2 0x7c0f3817e91a3 0x13fe26584fe921f))) (q (q (w 0xcda19fc307067d 0xc1c19d4337860e 0x119618584648677 0xc7219cc3070671) (w 0xc1c19e431d860a 0x61e0b48186867b 0xc920c4c1690311 0x131c27643258606)) (q (w 0x13ae26384ea89db 0x226a40fc0e1103d 0x55445d489b855e 0x1e761b4879c9177) (w 0x12456c4c71159 0x1614002458d8b1a 0x162c580048b0b 0x71a2c5c5bb038d))))))) (q (q (q (q (q (q (w 0x17a41ac41c78b7e 0x16fe2f683588b77 0xd622f4c5ef06b1 0x182c2d443598be2) (w 0x16b62f285ac8b53 0x162a2f2c62d0c2d 0x18b42dd458b8c5a 0x161631785848b77)) (q (w 0x122d8c61f0b61 0x18640e340058c32 0x16fe30c85be838f 0x16322f3c6010bcd) (w 0x18042f4458d8c02 0x17162ec85c48bd3 0x4a1b1c3630025 0xc1400943098612))) (q (q (w 0x17663508012860b 0x4a180c3010025 0xc2c0094307860e 0xd761ae80128617) (w 0x4a1b4c3690025 0x1c9400945ed8d76 0x17c638c80128bdf 0x4a300c7010025)) (q (w 0x1cdc009460b8e66 0x186638e80128c2f 0x4a30fc6eb0025 0x19ac009462d8e52) (w 0x19ae39080128c5f 0x4a350c6d10025 0x1a24009464f8c9e 0x46008836c8027)))) (q (q (q (w 0xdb2005c00b06d9 0xd7c3ce400f801e 0xdb617888fc86bf 0xc22344c0571209) (w 0xf2c1e883bd062a 0x1b46250873c8d77 0x1bae25c831306ad 0x6c0bf47018762)) (q (w 0x18d238cc25310de 0x1dec005800f0022 0x36406983048e3b 0x1c960c984928e43) (w 0x1904394c5d504b9 0x150411382b48e67 0x134c2ab854f0a26 0x135c15b42b58976))) (q (q (w 0x95c12984750476 0xade25d817511b2 0x1cde0ba823d04a5 0xbaa3cec2db04cd) (w 0x13bc28548fd9062 0x5cc1294911895e 0x1db248ac2391227 0x246629189178a4a)) (q (w 0xc1248dc3a508b1 0xf443e3891d877a 0x248629386d8923f 0xb5417e49238a4a) (w 0x230a16ac8fb06da 0xbfc17c821d0452 0x230e16682fc86db 0xdb61b688fb043a))))) (q (q (q (q (w 0xf3216ac2d505f1 0x8c127492587da 0x72e0e5823b124f 0xbe444d81fb03aa) (w 0x2092494c8d105fe 0x78e2ab855303c6 0x159a412c3ef0a6d 0xa94494492b8a7a)) (q (w 0x8c0f4817e9253 0x154c28c824f04a2 0x72c128492d8aae 0x8740ea41cb8476) (w 0x108c2af42298452 0x24c604f80f2925f 0x1504499c23b1189 0x6aa49ac2fb0452))) (q (q (w 0x25a49bc16902ce 0x8f41e0809781ba 0x163a054c0a90216 0x1f5422943c1818e) (w 0x39416782668fab 0x108c22949398472 0x24ee224892a8847 0x175a49ec5410aa5)) (q (w 0x24aa0e3c293038e 0x142d0429385ae 0x108e20b8422800b 0xc7203bc37900ed) (w 0xddc12a8379804e 0xf2c1e7851907da 0xee405d85530aae 0x30c04d80ec8b43)))) (q (q (q (w 0x24fe0c284868baf 0x250605680bd0601 0xf2a4a1c0bb0795 0x110c38e4945817a) (w 0x26c2c64947888e 0x3744a283069293 0x251c1f083e3065a 0x180206ec3b90c7e)) (q (w 0x2516005800f0022 0x236037805d0119 0x21a46dc05311b5 0x1bca4a3c07900e2) (w 0x1fca49cc7091272 0x27c1e047f381c6 0xf0607985d701e2 0x157a06ec3ed01b9))) (q (q (w 0xfb41e5494b8f56 0x7cc0fa8560929b 0x1c603882c883e7 0x17ca4a7c2a50b41) (w 0x9421cec39d0b76 0xfb41f145bb8472 0xb8c49545f38772 0x3c40d0825e92a3)) (q (w 0x182a4a9c5ab0baa 0xd624aac0e701be 0x1405145c58b8a 0x28e0b58256800b) (w 0x120a017c02f090d 0x1a521c0c381070a 0x16ea1c2c2a50546 0xb40174957854a)))))) (q (q (q (q (q (w 0xbe2d5862a805b 0x14424acc4490f0d 0xa94433495b89de 0x17fc04d841c92bb) (w 0x257e2f585bf0b0e 0xb224a6c3b91299 0x14642a9496189b6 0x131e263855a92c7)) (q (w 0x14c24b2c2bd0fb1 0x1f4439a4967805e 0x25ae1dc83ce92d3 0x10a422a837f0ab5) (w 0x25b601383048853 0x25be1e583ed0e79 0x106c34783b90176 0x2b42f749718a4a))) (q (q (w 0x1ebc1e5832d12e7 0x25d61dc83ed07ca 0x25ba4bbc0c10e7a 0x25be1dc80ed0132) (w 0x14c431585ab12ee 0x5fa4bcc57f12ef 0x255c011855709b6 0x25e438482a512ba)) (q (w 0x25d24bdc19f0de6 0xf024bec96f0182 0x17ac1ac85870092 0x25bc2eb8429018e) (w 0x18a42d587ab0c12 0x1064298862b0c42 0x1dbc3478573082e 0x1c2415287c50b42)))) (q (q (q (w 0x1aa43b3897b12f2 0x11443c43c18e46 0xf061e0876c8baf 0x21e62ab89611269) (w 0x1a3c38486550562 0x4cc09c81430282 0x1da44b8876d0782 0x17cc39e43c18a4a)) (q (w 0x1cf41f687ae8be7 0xee407380df0bde 0x3042f949358be6 0x24d437989530be7) (w 0x15fc298862b0286 0x18a43048453083e 0x24d62bf81430a62 0x114c4a9841f0be5))) (q (q (w 0x14c431586290c12 0x17ba2f9c9351272 0x24e60058011001e 0x15cc3b687d10edd) (w 0x253c48c49538af2 0x254c2f981390d1e 0x14941e089350e12 0xe4c22089388783)) (q (w 0x136c165887f1256 0x1dbc15287ef09b2 0x1da42bc85730eda 0x17ce277856a8883) (w 0x24d61dc83ed0fd9 0x28a4a7c0bd0c15 0x28e07981b10132 0x15fc17788310a61))))) (q (q (q (q (w 0x254e072826c9063 0xf9e060841f07cd 0x28e2d585b90145 0x1c4a387c70f1289) (w 0x1f724a2c57f0af2 0x211a3eec78712b2 0x72c0ea496f89ea 0xa0c3e2891892e3)) (q (w 0x1c241e081431062 0x7740b649798a4a 0x9b402481830356 0x1bcc11c80e50146) (w 0x25e43b782c10586 0x16e417682b904de 0x14c4141862b0bc6 0x1c242bf81431062))) (q (q (w 0x1aa43b383c1048a 0x11044bb40a38a4a 0x23446d85ee82db 0x21e43b6408d876a) (w 0x195415187690a46 0x4cc09c868f0282 0x28e29280a302da 0xc422a839906a9)) (q (w 0x23c1828607083e 0x169c3d783cb07c2 0x25f41f689750792 0xcac24c816d8772) (w 0x15fc368849f0eca 0x6ae05184a10e12 0x5b6220832b02d9 0x77617d89610a25)))) (q (q (q (w 0x1d9424c816d0355 0x28c36884a1093e 0x2a411a808c82db 0x50434787090caa) (w 0x5b409981390286 0x23605186d10942 0x28e106820f0b81 0x5b627981970921)) (q (w 0x44005800f0c31 0xb3c17b41ab8ea2 0xf06292874c84df 0x252c2ed408d811a) (w 0x1d4628a856a8883 0x23c243cc5290ed5 0x1ebc11e80ad10de 0x23c605683ca91b7))) (q (q (w 0xa14220c44105d5 0x203415e855e9297 0x25c6424897092c3 0x25d62d385df05d5) (w 0x3ca4bbc08d0e89 0x1eac2b0487b90f6 0xbb431c856092f3 0x25ee2a085548c73)) (q (w 0x2343a980dd12ed 0x3763c9825c811b 0x23b24bbc2cb120d 0x23b6115821f0596) (w 0x16ea4bec2d70ad1 0x13aa4bfc2a30176 0x14a43c144eb8c36 0x21d643a82608c37)))))))) (q (q (q (q (q (q (q (w 0x7724c0c53f0e39 0x77611a83b502aa 0x260e1d083ab0e39 0x26161dc83ed0c7d) (w 0x24323eac7d50abd 0x1f6c4958847040e 0x2626412808c930f 0x154243dc87b05d9)) (q (w 0x262e0ea884909b6 0xc724c6c00f12d9 0xb0412e498f8016 0x25e64bc86029323) (w 0x114a4c9c5290e8d 0x106c22947eb8fd6 0x8ac10f81d4932b 0x8ae3ed82ca843f))) (q (q (w 0x4a4cbc21f05ed 0x176a4ccc0bb017a 0x2b4183499b81ba 0x267e1dc87ae933b) (w 0x3724ccc0ad1331 0x80c0cd40dd8582 0x1dfa0cdc493091e 0xed41aa49a18a52)) (q (w 0x133423249a380a6 0x3742ed82ec88cb 0x2b41e649a58582 0x249e4938250934f) (w 0x2324d4c4d90f51 0xb942b249ab8a6a 0xb7c45f49ad89ee 0x26264c48738917f)))) (q (q (q (w 0x26aa4d7c4bf1089 0x2360468989097e 0x24b20e5c1cb132d 0xe0422a4989854a) (w 0xdfc1be84828703 0xbba1c0c381132f 0x62c13249ab8422 0x123c24584909363)) (q (w 0xfde1fb85368917 0xcfa4d9c6090c51 0x2c408349b58722 0x134c2a749b780c2) (w 0xb5616882d49373 0x114a44ec89d1151 0x15c18449bb9072 0x26fe06a8104937b))) (q (q (w 0x11be013846f02fd 0x27060808031020d 0x11da477c31511dd 0x21bc0bf49c391b2) (w 0x271e1dd83ce938b 0x11d24e4c5270d69 0x11d24e5c4d702f2 0x118c23949cd88c6)) (q (w 0x237e10388de939f 0x17b606d80e10bd9 0x1e324e8c8ef07a1 0x67247cc23911f2) (w 0x8a415349d38076 0xaac3e24297852e 0x1f7e3ef8482854f 0xee41e449d587ba))))) (q (q (q (q (w 0xa5e14b88ba93af 0xf2200fc01f010d 0x274245dc3f90626 0xfac40d49d187f2) (w 0x27464e8825293b3 0x144a4edc1f90339 0x58c1b649dd8762 0x105421089ba82c7)) (q (w 0x10560b4825a86db 0x18824efc0cb07b5 0x118c29049e18f26 0x2796296872293c7) (w 0x961e480250795 0x95c128823d12d9 0x43e087868693cf 0x43a4f4c14301d9))) (q (q (w 0x14a4391410f8272 0xf2a4f6c31b13d7 0xfec1e549ef9282 0x27ce1ff802493e3) (w 0xf2c4fac0910601 0x1c5c20783ff13e6 0x1c9c49f86b893e7 0xc0c24c84ab0982)) (q (w 0x17e429a893f8c26 0x27e6201853693ef 0x277a4fdc52b0d9d 0x1ca42fe49fd8606) (w 0x280627b856893ff 0x1cb24fac0b313e9 0xff43e34a038a4e 0x281e2918730940b)))) (q (q (q (w 0x19a2504c5270d9d 0xfb4200871b13be 0x14943914a0b8606 0x153c507c4d3141b) (w 0x1cc4509c4111423 0x149c4f786ce942b 0x27cc50a872c93df 0x27ce4f9872d0a46)) (q (w 0x14f429388230d9d 0x1c8a50ac2c10e6a 0x1b3c292825502f6 0x28044c54a178a4e) (w 0x123a50cc53d0e56 0x13ee27d8a1b864e 0x1cc450ec53d1421 0x287e16087350a46))) (q (q (w 0x288611d823d0229 0x1c9a511c17504ad 0x289629e849f0ac6 0x289e13a82b10229) (w 0xc0c42684270b25 0x287650e87349453 0x1bfc2bf8a1f1452 0x263a50fca070dd2)) (q (w 0xfc44f74a2b8636 0x1c7c50f871b0772 0x247c18d872293df 0xf4429386cf0a4a) (w 0x27be4f789f507fa 0x287e008800b0601 0x28b613a82a30229 0x28b412b817b1419)))))) (q (q (q (q (q (w 0x281a517c9f50602 0x28bc0498251054a 0x118c0cd4a2f93ea 0x1c5c39387230656) (w 0x1ae424c849f0942 0x28ce0f4817c9463 0x40a51ac2ab0aad 0x25a43984a3780d2)) (q (w 0x1b3a4b4c5790ae6 0x27cc4f78527145e 0xf3c238855693df 0x149439185230e62) (w 0x28e60d28530945f 0x5ec1808095145d 0x148c39882a51282 0xf3a517c5250e46))) (q (q (w 0x147c11e83010636 0xa944a08a2f04aa 0x148c29287310e46 0x28ee18983cc945f) (w 0x28f627a844b0ad1 0xc0251fc2750aa5 0x2822520c0910172 0x12ec4414a2f945e)) (q (w 0x24c048882c9487 0x262c1728a18905b 0x14f4088843f1433 0x15d42bf87350e3e) (w 0x1cac50c41118e56 0xa0c1284a198a7a 0x291e37f8a4585d6 0x11ea50ec2c11439)))) (q (q (q (w 0x134c524c7170626 0x1c6c24c8a3102ea 0x1e4431189df0a62 0x287452385db0bbe) (w 0x4dc08885250e46 0x19a4181882d0d0e 0x28bc37f86e913de 0x28240498091140e)) (q (w 0x285c51386ce8127 0x290450885190a4e 0x942088c3010d0e 0x9f413a8a091282) (w 0x24c4f98117022a 0x27cc50380930222 0x44651f81148127 0x26b414f482d8a7a))) (q (q (w 0x1cac29e882d0aa6 0x27be1dc8024905b 0xc04514871b07de 0x20b439a85770582) (w 0x10f41ba8a2a905b 0x117423086bb07a2 0x9d408a814d1482 0x9428b85530a9e)) (q (w 0x285e180872b07f6 0x1c7a50ec52d0d9d 0x26b2416ca17105a 0x289e39a8a178a7a) (w 0x27fc4fe4a2b8aee 0x20b437449ff8196 0x1bfc049872d13e6 0x48c01083ce905b))))) (q (q (q (q (w 0x154c28b814b1482 0x20b641682ab0602 0x3b24f2c8cf13c9 0x2794367479f8f3e) (w 0x9f413a827f124e 0x27cc180882d022a 0xf8c1c683e484ff 0x1e7e3cf83da871b)) (q (w 0x17e2416c0911101 0xc0c29a884d127e 0x24fe4f8871e8bf3 0x17e629e87350bf2) (w 0x17e44f2c8810e35 0x17e62a98091012a 0x28be0a7806501f9 0x25404884030795))) (q (q (w 0xbac1608a26947f 0x21243674a279456 0x16ac4f480a1144e 0x32c141872b0bc6) (w 0x1c7c4ef85fd026e 0x42c181868713e2 0x254048882d0e36 0xc0c09c88768217)) (q (w 0x28449f882d8196 0xa9434386cf13ca 0x19a408586ff0556 0x24404a85f9147e) (w 0x24c39686e904fe 0xa40bd89ea8123 0xf2c04a8309062a 0x3c4021871707fe)))) (q (q (q (w 0x47403680cb0b56 0xc0c4ef85fd0b5a 0x1b3c4a088810e36 0x1cc420d81090a56) (w 0x1b6343871f0272 0x1b41418a2104a1 0x1cc429586cf1282 0x9d412889fa80db)) (q (w 0xf2c28f8095022a 0x1b433489f50806 0x27b41e8406d8e62 0x1b41808a410e62) (w 0x27cc049872d0122 0xffc38b41098dd2 0x426049872d0212 0x1c6c33489f713bd))) (q (q (w 0xf2c18183ef0806 0x1b45208109012a 0x24c39689f30dd2 0x266c175406d8122) (w 0x4262b887f68123 0x24c085c8a10e59 0x32c1ef406d80da 0xf8401e83e28127)) (q (w 0x9fe1c4800e823b 0x12521efc03b07c9 0x10f422c43e589ca 0xb040c285ce87df) (w 0x16b61608a288ae3 0x7022fcc9af0e2d 0xee4492487780aa 0x1fc0ea48818626))))))) (q (q (q (q (q (q (w 0x45203fc72b0592 0xf2a492c5410822 0xe841ab493f815e 0x149c3e386ce9337) (w 0x154a4f2c3b907e2 0x279439649eb8a2e 0x103408849e58bf2 0xf2a088c53d001a)) (q (w 0x9d450c440d881e 0x20ac26981110aa2 0x15fc2d687350a7a 0x1bfc0a888d08223) (w 0x1c8c36780b50222 0x148c29285270e62 0x1cb403689e50e36 0x14c2468c6e90bf2))) (q (q (w 0xa9451149ed8c42 0x148c29287310e46 0xf1c13e825093e3 0x268c13ec86d03aa) (w 0x20d401f818d06a2 0x1cac261883b076a 0x1f8439149a380b2 0x1c6c2928499065a)) (q (w 0x188c4fe8a0b0a62 0x181e30186070f22 0x6341aa827d06a1 0x130c41d8835007e) (w 0x50430384550732 0x1cac02c89a30c9a 0x160a13ec9690e2e 0x1e3c3c886211472)))) (q (q (q (w 0x181e18180cb13fa 0xee4311c3ed0791 0xbea303c6070e36 0x8a4029808700e2) (w 0x1a1c3268079021a 0x43c09c8141145a 0x181c006872b0266 0x9f435c8a0d0626)) (q (w 0x19a450489690e2e 0x34492881480e3 0x155c26f807e810f 0x21c0a5810d0b42) (w 0x281c20f82a501c6 0x27c203fc5270d9e 0x289441686b90132 0x1b3c15385310d0e))) (q (q (w 0x149c39a86210e62 0x27f421387910a46 0x1fe20f807f0e36 0x15e439a82930e61) (w 0x1c420f807f0ae6 0x281c39640718cd2 0xac4367407f8bf2 0xccc007872f0a4e)) (q (w 0x249428b872b07d2 0x1cb4208800d01c6 0xbac141872e810f 0x1fdc00786410bc6) (w 0xb04043841f088e 0x1cac29e84110e6a 0x1c437f81430afe 0x1fc50886690e5a))))) (q (q (q (q (w 0x17e439686e911a2 0x444367408780da 0x1c6c29285270e46 0x1c437f807f010e) (w 0x17e4396806d11a2 0x284c08a40718dd2 0x34492855304ea 0x17e4396806d010f)) (q (w 0x11741bb827e821f 0xf4428b854f08c2 0xff4057840d0796 0x43c036872b02b6) (w 0x27fa088c0710e3e 0x20245064229942a 0x19a411486ff0556 0x17e4396810f0222))) (q (q (w 0xfac38d410f8dd2 0x446038871f021e 0x154a114c5170239 0x444114845d023e) (w 0x1c7c087871b010e 0x1b42fc872d00e2 0x1c6c038871f0872 0x10e43f9406d821e)) (q (w 0x1cb40368a0680e3 0xfe438b406d8bf2 0x43e1188512810f 0x1b3c088c2a51011) (w 0x149429387310e46 0xc2208fc6ff0a46 0x6c1a683bd006a 0x1c0418988bb107e)))) (q (q (q (w 0x9d604387170762 0x2d413ec31307a1 0x11ac2a78a0684ff 0x9d428a851b0792) (w 0x12e438b4087810e 0xf2a043c08704eb 0x21c5064293877a 0xcce2a0821e810f)) (q (w 0x25ea206c00f143d 0x1cac206441189a6 0x11ae1de8a3a881b 0xba22d0c46308ed) (w 0xe2c2b442e98582 0xc9c1a6464d8712 0x1cbe28b854e8d0f 0xdce1b983750792))) (q (q (w 0x42a3f0c0a70601 0x2cc3f04087810e 0xb042bb85928217 0xe8428847e1884e) (w 0x1ba4505899e905b 0x17e408f872c906b 0x234618d847a823f 0x20d63c888350e2d)) (q (w 0x24962fc8a110e59 0x1c8c0b98a0f11a1 0x149424c8a310e62 0x20d431085310a46) (w 0x17e4396811f0afe 0x25a41ac0870e3e 0x250441a8301047a 0x1fb204bc3b900da)))))) (q (q (q (q (q (w 0x1fb638b87271416 0x103420f82290825 0xd541cc83a108aa 0xcb42618059104e) (w 0x21c38f806d1416 0x181a036c3b90dd2 0x282c18987f3083e 0x1cb42bf86e90e2e)) (q (w 0x1c7c08f81430bf2 0x1b438b4229810e 0x149439182290d72 0x1cb42bf86290c12) (w 0x1c7c08f81430bf2 0x1b63c88097010e 0x8a624c81751491 0x8a435c849f0fd9))) (q (q (w 0x1cc439184d301c6 0x1b429885230a4a 0x47c2bf86e90f22 0x21c38f85f90e5a) (w 0x273a036c0970772 0x127c38b87270626 0x1c8c26982290d72 0x148c29284990e62)) (q (w 0x15fc03686210a62 0x1c7c2fc872d023e 0x86c419406d810e 0x10c0d288490d72) (w 0x9d40788531119e 0x16ac310853d0306 0x1cd42c187310e46 0x148c29285fd0f22)))) (q (q (q (w 0x1c6c4fe80cb0fc2 0x1ba4395830300da 0x50c2fc872d0afe 0x2824043871f023e) (w 0x142a036c5f90e5a 0x4f4175409789f2 0x8a6200827e823f 0x249213ac5f91405)) (q (w 0xbe213fc07f0a7a 0xae4152840d82a2 0x1cd42d68a290dfe 0x1ba413a86cf04fe) (w 0x1c7c03f806d0cd2 0x25a4504407f810e 0x1c7c03f857f0dfe 0x1fe2fc872d010e))) (q (q (w 0x21e05a83f11035 0x19a213ac31313ad 0x1fc38d806d13ca 0x1fe1df83e280db) (w 0x146c23b8a3308e5 0xefe053846a84ff 0xf8e06c80570209 0x149c36780b507a1)) (q (w 0x11ac29c872c88d7 0x22ca29cc4b708d7 0x234c081863b0066 0x128c504806d016a) (w 0x14e4396846b0976 0x2cc11c88dc88d7 0xc0403685270d9e 0x1b423580d901a6))))) (q (q (q (q (w 0x11ea180c5390e5a 0x100438b446b89ae 0x27e439643018602 0xc0439185250a73) (w 0x16b603483568603 0x94a2fcc19304d1 0x2d42c84607816a 0x1b439585270d9e)) (q (w 0x212c50e45398a72 0x25b4085831b0e46 0x14e406c80d30e42 0x94a085c30100da) (w 0x412180c175014a 0x10ec4b7453980d2 0x18ee0ba884a8877 0x24ca35cc3c708ed))) (q (q (w 0x8ec12746cf85ba 0x85c3ff46e982ea 0x13cc10d850a8dff 0x70238dc557053e) (w 0xcfa38fc18f0436 0xd341ab838f006a 0x1c9e013817c8e43 0x11d4395c47303ca)) (q (w 0x134c404854f0a2a 0x1fb615886848e6b 0x1ffe0e181f9037d 0x61a40dc849049a) (w 0x61e241848703ee 0x25ea413c4630e49 0x18ba419c1d5053e 0x19d4005800f0022)))) (q (q (q (w 0x9e613c81148c5f 0x20d61cf83a9001d 0x1e4c459c0cb04b9 0x7ac13881d491a3) (w 0x114a469c5530a9e 0x640dc49258afe 0x9e409649338046 0x1a42008106825b)) (q (w 0x1386270847884f3 0xf62413c4a9104d 0x5d43544941884e 0x25be4d786a292d3) (w 0x34c2ec80b111b9 0x1762069c23901b2 0x4dc33e80e1016e 0x25d407640b7811e))) (q (q (w 0x25d605e85d88cfb 0x17624bdc5290d51 0x84c43d49a381c2 0x12dc4bd487b8096) (w 0x12e4351497b8d62 0x244e05e8912939f 0x267a4ebc5230d5d 0x17942ce499f87da)) (q (w 0x84c1c1804d09da 0x1aa2026c485090e 0x179625d84ed8a4a 0x1ab405a80d70b21) (w 0x1f6c467897093cb 0x8e435688eb11c2 0x13b2475c6b30a7a 0x25c64b786af139e))))))))) (q (q (q (q (q (q (q (q (w 0x12c44e81610cc5 0x191c0b38169035a 0x13b24e7c6ad02c6 0x2c42ec49f18c76) (w 0x244c2ec49f3814a 0x9a40c880ad13eb 0x640df49f78472 0x25c413189a302e6)) (q (w 0x15ec3584019811e 0x99401d89f484c7 0x8e44fb808f0032 0x268e29186b08033) (w 0x27c24fac1fb0375 0x664b786af0032 0x243a4f8c0d309d9 0x224286835108e2))) (q (q (w 0x1a8c18f8647076a 0x6b424382130086 0x18842dc8611126e 0x5a42ba85310c56) (w 0x6b2238c69902ce 0x22c2026c937009a 0x11c435948b1832e 0x243e0fd820505c2)) (q (w 0x7e423888e10d65 0x1aac48782650402 0x1aa44ab869f1162 0x148c29282530d62) (w 0x25c400c823911be 0x1aa2238c96f0d5e 0x127c25086ab1162 0x1abc11c88df08e2)))) (q (q (q (w 0x6434c897112de 0x237c45884ec88e3 0x25c44b786af0472 0x25bc29286ae89db) (w 0x23c0ca89749163 0x19f2470c8e308e2 0x243c2ba824f0506 0xb8434f86b3016e)) (q (w 0x238413282b9059a 0x22c435480d30cc6 0x8e446f88e30182 0x127c238809912e2) (w 0x25bc35784ed0d56 0x268a05bc0190d32 0x34e29286a909a6 0xb8629187e30d61))) (q (q (w 0x1284354846312e2 0x11c6351849f0d56 0x25bc35780190d32 0x57c522869e89db) (w 0xb3c34f415f8266 0x3f40af86470426 0x8e43c682b9016a 0x6b402189370bc6)) (q (w 0x1abc298862b0b72 0x13b40b3816912de 0x1abc4f880190d32 0xed4289415f92de) (w 0x1a8c49b820b12e2 0x57c331804b0c8e 0x14c431585b9035a 0x1a64276816702d2))))) (q (q (q (q (w 0x34c4b786af0032 0x1a7a0afc96f0d5e 0x1ab4436884904c6 0x57c05b896f0d5e) (w 0x98e05a8250816f 0x25bc357857311d5 0x1f1233ec15f0032 0x12c07947e3816e)) (q (w 0x4cc32385a91163 0x273c45481630b6e 0x1f8c35985750d3e 0x94404c867d0d4e) (w 0x57c27682390d5a 0x6434c8663016e 0x27944d1896f0d5e 0x1fba00cc96f0d5e))) (q (q (w 0x10dc49540b789b2 0x20f420a86b30572 0x184c242415f82d2 0x130445741638ba2) (w 0x3043db44378a76 0x1abc2f288ae89db 0x27cc08045d1886e 0x304276805502a6)) (q (w 0x181c234896889db 0x1e9c28f830d09a2 0x183c05a83cb07a2 0x59c0b4825f0b9a) (w 0x22bc27680190d3a 0x21244f989e6861b 0x1a438f868906ae 0x126c35186ab0762)))) (q (q (q (w 0x174421b86af0d5a 0x1a440d4469861a 0x11d435188d911ae 0x1aa40ba86ad09a6) (w 0x11a62e8846909db 0x11cc279884913cd 0x1a24269850913e6 0x1aac35483b108c6)) (q (w 0x1a6424f84a10d46 0x1ab42e8830d08d2 0xc361fe84370d5e 0x57c12f80cb0d49) (w 0x164482415f82d2 0x2b434c86ab0bb2 0x1aa41e584a10936 0xfe413a83b9133e))) (q (q (w 0x11a620f83d8886f 0x1a9406583b108b2 0x174c42983f9086e 0x1a74186866302be) (w 0x1ea221bc6a30032 0x14c42ba86b301a6 0x57c3c98621086e 0x6434e830d0cc6)) (q (w 0x149440486a882bf 0x57e0af869f054a 0xc360af88910d5d 0xc340af84bf0d5d) (w 0xc3615c841482bf 0x14d20afc15f0d45 0x21541ec44378982 0x17360bc88708983)))))) (q (q (q (q (q (w 0xb86354846305c1 0x21fa238c4710a61 0x127c02645d189de 0x59c001800102d2) (w 0x184431585b9038a 0x51432340018c42 0xe1cc83b50fae 0x130c00180d30a11)) (q (w 0x121c27283d50d46 0x18843088169090a 0x13b2001c6290c12 0x1a6400184990936) (w 0x1a9406586630002 0x1acc0af86a71276 0x18ac2ea825f0572 0x6434e896f0d5e))) (q (q (w 0x8c40e5400182d2 0x1ab415282f7119e 0x1a8c3e086a88007 0x126424d80d30d32) (w 0x15fc026c53108e2 0xae4001869f0002 0x25bc357815f0d4e 0xa000c6b30a7a)) (q (w 0x34e29e86ad0456 0x59e02689e10829 0x57c353857f0002 0x1abc35980d30d3e) (w 0x600c869d12de 0x126429282e10d45 0x1e4c31081c58a62 0x1aac2e882b9082a)))) (q (q (q (w 0x34c34f857f0002 0x1abc0af86a70d66 0x600c869d12de 0x1abc00085730389) (w 0x34e0af86a712de 0xbda0b4c1691079 0xa9435680030666 0x5a434f830d0007)) (q (w 0x1a74069862b0baa 0x132069c0010032 0x59a026c7930c42 0x6434e80030572) (w 0x57c35380010ae6 0x34c355896f0d5e 0x1a7c02681688007 0x15cc06986ab0006))) (q (q (w 0x1a9c00c869d0002 0x64b786af02be 0x236a001c53512f6 0xa543744019877a) (w 0x1ac400189d6809b 0xc4c1e740018002 0x34e27a882c8007 0x200a0afc4ab111d)) (q (w 0x145c1e74167880e 0x71610c889e82d3 0x72e1fe89eb0795 0x107210cc38908c1) (w 0xfe423042e186de 0x8fc462430d8762 0x10561cc87d68667 0x1a6c4b785270d5d))))) (q (q (q (q (w 0x3041ec40018002 0x13641d7851288e3 0x42e0858668890b 0x9d2038c3f300e1) (w 0x10041df427587da 0xfce1fc8700877f 0x1c7a203c4070d11 0xfe435d44ed895e)) (q (w 0x176605a891e8ba7 0x27422f2c13f10f5 0x12bc38d460f90de 0xc0611e83008c8f) (w 0x1cd2331c3bd11e1 0x12843b24669896e 0x126c32b467d893e 0x5bc4ae46558caa))) (q (q (w 0x404f89488caf 0x1a66008898c8d13 0x2ec15888bd1045 0x1a7646686bc8d37) (w 0x11d234fc5af0cd9 0x155a351c8cf0a2a 0x12fc381437786ee 0x3141ed44bf8a6a)) (q (w 0x1a9e3d080ec8d4b 0x6c38c80550611 0x32c07746a98a3e 0x1ab629e85f28d57) (w 0x155a357c7691271 0x241a358c4db055e 0x211c27b81eb11a6 0x153c26c86af0862)))) (q (q (q (w 0x14f43b4843b0f8a 0xec41fc84588863 0x1ace06283d88877 0x267235dc5250edd) (w 0xd0c1e54701817a 0x97a1a1c701079e 0x27143034719819a 0x147c012471b816a)) (q (w 0x24643c1471f9226 0x14a448c876a8e6b 0x1dea3d0c2a50e6a 0x1f063bf87b78a46) (w 0x290c0b987a104ad 0x5cc46c871f0806 0xc141e7471f816a 0x1f8e18e83ce8f43))) (q (q (w 0x1e0a3f7c2a51231 0x100c48c82a510f2 0x1edc4534803854a 0xec0dc82170dfe) (w 0x5d4129851f0f42 0x2d407b88030602 0x3de14a84030e3e 0x1f0615284030f81)) (q (w 0x3dc05a815101f9 0x2d435487a081ef 0x191420d865c8d53 0x3dc07d88f49007) (w 0xa8414a87c10dfe 0x1f06292877a81ef 0x3dc511881b8ed2 0x1f8a411c403016a))))))) (q (q (q (q (q (q (w 0x1e84020833706b6 0x3d407d820509da 0x75440082f70b12 0x8ec0b782311046) (w 0x94412b851f047a 0x1c7c05a80f71446 0x1d62020c3f10802 0x3de3af80f58a4a)) (q (w 0x1f1a07dc5230ec1 0x81605a82510a3e 0x147c1e543378082 0x6dc0a8810687e3) (w 0x1aa20dbc041016a 0x5d438f81c110ee 0xbcc0da81068b13 0x6d43318588836b))) (q (q (w 0x138a2c4c0b50082 0x14ec3bd81d50406 0x5d40db81b50b12 0xa5415282a1016a) (w 0x94a0dac041040a 0x2d40da81b787e2 0x2d40db41b58082 0x148c3aa40418082)) (q (w 0x5d43f781b4836f 0x2292020c041066e 0x193a0dac4970996 0x1964007800b0022) (w 0x86610c845c840b 0x26aa19bc3eb0791 0x10ac2ad43f1827e 0x162628d83ce89c7)))) (q (q (q (w 0xdbe22a836f08a5 0x160232cc0011159 0x42c245818002 0x163e000858e8b0b) (w 0x16322c3c0010b0d 0x42e0458d8002 0x16f600085bc8b83 0x25822c5c0010b15)) (q (w 0x440646a98002 0x28e00080a28e3f 0x257a0e3c001038d 0x400247a18002) (w 0x1bcc24d86f48003 0x16fe2df85fe800b 0x84438f42e185c2 0x12a42484211873a))) (q (q (w 0x2222ffc4630326 0x136c0f3850d072a 0x7a40ef850c83cf 0x13c2c0859c872b) (w 0x2c007866a8b03 0x14222cec75d0022 0xd62335c4d90756 0xaec05143598b1e)) (q (w 0x2652051c2eb05de 0x57417d458f827a 0x70400d81ba8ebb 0x1fbe28c854e8fc7) (w 0x452406c86b0929 0x17aa04ac095081e 0x215a08ac4250842 0x103e135879d0316))))) (q (q (q (q (w 0x2cc3cec40107a1 0x2f41e74823862a 0x13242678550905b 0x215601a833890a7) (w 0x1dfa42bc4a30921 0x21a4315487b8a46 0x414047810690d3 0x132c11a8860911f)) (q (w 0x2186264836706c2 0x21ee43d82f110a5 0xbc617888531341 0x11cc1a283fb076d) (w 0x8d425b85090a76 0x21ec3bd82f10ed2 0x13241b383610996 0xfec43042f1899a))) (q (q (w 0x11cc284853b068a 0x133426484cb096e 0x1dfc3d986de868b 0x132426785230a4e) (w 0x1da41a283b78ef6 0x14ee0ce8264868b 0x1b7a3d9c5250689 0x274c13348538a5a)) (q (w 0x2342ce486184ca 0x119c1fb83f50c5e 0xd841b3836b0356 0x1dec1a286c510a6) (w 0x8e429d41ab8f66 0x166c2d943f591f2 0x1274065804b035e 0x100c33a41af830a)))) (q (q (q (w 0x8d41028537035e 0x74410583f50dee 0xbc41b5836706c2 0x6ac1a286c508fa) (w 0xd1442983450f82 0x12ac3b841ab8462 0x1334265848b0356 0x166a0d5c1ab0ee2)) (q (w 0x6ac1db41af8196 0x1324267854e8357 0x11d4393847285e3 0x33606683d8868b) (w 0x14221b0c31f07ad 0x32c4d24367876a 0x1f841ee436b8286 0x1eac3ec43b7884e))) (q (q (w 0x1c6a1fbc2ed0bb6 0x15d417444038472 0x1da43f8847485d3 0x133426481d303a2) (w 0x74e29385250dbe 0x122e310879113bd 0x1dea19bc3b9066d 0x1dfa0e9c1d30a6a)) (q (w 0xd9c3a142f185e2 0x73411b84c90996 0x6ae0e981d10356 0x18ac2ea81851079) (w 0x74627485bc839b 0xbb20e9c9970739 0x12e440d42378286 0x6ae0d58743116e)))))) (q (q (q (q (q (w 0x142a1b3c03f07bd 0x6ae0d584c90996 0x32c16087330ac1 0x12042e743df884e) (w 0xb041ef8427076e 0x5ac12343b78196 0xc7618e83c88993 0x422265c7eb05dd)) (q (w 0x42616080cb0e66 0xcea0d5c8b70355 0x8c0be44cd8072 0x24e2138092899f) (w 0x222a0d5c1ab0f6d 0x9061de824101b6 0xce20d5c1ab05e1 0x106c2fd42f1807a))) (q (q (w 0x32c015825e89d3 0x14de15c82ea8057 0x14ee16182bd0b81 0x14c22cec0b9110d) (w 0xe641a745fb91fa 0x1b16146853a8ceb 0x1d643b684310edd 0xf5c1c1855a8863)) (q (w 0xe4403c833e8dbf 0x1fb237bc3510116 0xb5c356471b854a 0x1cce10785bc8d5b) (w 0x9823a1c9030df5 0x179c27542618902 0x15c3054325864a 0x1b943e586d889d7)))) (q (q (q (w 0x1f4433d45e78dc6 0x1bea3b4c6650cf2 0x23923b8c78711d2 0x664249477b8356) (w 0x125e27984968eff 0x1ece25184ef11fd 0x1ede34182ab0dcd 0x11ea16dc1ab05b5)) (q (w 0x1c4a3e0c4d30972 0x132448547cd8f9a 0x132626988090506 0x1f6623184ef10ad) (w 0x1b2a3f5c51508e5 0x211a3f6c6e512a2 0x128c23947f189fa 0x20f626f817c9037))) (q (q (w 0x46608d811905d5 0x1ec440dc4631035 0xb2a423c6d90db6 0x6ac0ea42cb8356) (w 0xb260d582c883ab 0x1642410c1ab1041 0x6ac14f45918356 0xa6e0d5829a853f)) (q (w 0x22e2429c1ab10d9 0x6ac41448578356 0x21b60d588f69053 0x212243dc1ab11f5) (w 0x6ac48648498356 0x222e0d588e6910f 0x24a2005c1ab0015 0x6ac0f1489f8356))))) (q (q (q (q (w 0x3e0d5800e83c7 0x772008c1ab0021 0x6ac4c341dd8356 0x22a60d588ec914b) (w 0x25da456c1ab1315 0x6ac4c748af8356 0x87e0d5821e916f 0x2272115c1ab0455)) (q (w 0x6ac16a489d8356 0xa5e0d5829685ab 0x1bfa45cc1ab11a5 0x6ac32346ff8356) (w 0x20d60d588348c8f 0x1a62419c1ab1065 0x6ac40646998356 0x21ae0d5886a901b))) (q (q (w 0x1b6a0d5c1ab081d 0x103e36686e50d5a 0x1a82356c0d10c15 0x38413548c58016) (w 0x236e008860a91a7 0xea41cf88350016 0x44007862c8753 0x12ec4e1462d8016)) (q (w 0x62c429483582ea 0x4400788c491c3 0xbfc11182ca918b 0x12ec0dd48e585f2) (w 0x12ec0b8846a91cf 0x23ae16d890688d7 0xbd616486ff05e9 0x944410823b0dfd)))) (q (q (q (w 0x1bfa410c2a504ae 0x54440b88e50532 0xa941158812902f 0x239637f82fc8457) (w 0xbfc17c82c70dfd 0x21ec37f88c291db 0x221a461c8ed0532 0xb945004887935a)) (q (w 0x23c617281d491db 0x354040812d025d 0x8fc09282808103 0x61a092c1ab03aa) (w 0x12f44e1402d805a 0x12a42d0412d82ea 0x2c00788da830f 0x38406d85ee8357))) (q (q (w 0x12ec269847a8503 0x236e17285688b43 0x26c20c3c175030d 0x36440e48f585b6) (w 0x86c11381d481b3 0x6f626181bd103b 0x75247bc17510cd 0x199a16cc2df05b2)) (q (w 0x88c09247698ed2 0x49616882f7042e 0x3cc22a80430ce9 0x19d626d87a885a3) (w 0x23ee222844b0e1d 0x2c008800f0025 0x2294222844b11fb 0x10fc45249079352)))))))) (q (q (q (q (q (q (q (w 0x13bc113850a921b 0xb1c0ea490f895e 0x14742578724858f 0x43417a47258bf2) (w 0x38406d860085eb 0x21240c582df04d6 0x234a48ac9150b76 0x22f440a48d38322)) (q (w 0x1bfc0e148bd854a 0x247e0ba804d097a 0x3f602a80d501f9 0x103417f82230591) (w 0xa6437f886c8447 0xb34163440d8552 0x24a616f882e858f 0x1faa49bc3a508bd))) (q (q (w 0x1fae4dc84bb09a6 0x24e63f181810375 0x18d249dc39908a9 0x1b824a4c0e101b6) (w 0x21540e04951886e 0x2586259853492bf 0x12420b8c17110e1 0x2174367496989e6)) (q (w 0x130c3ff46cf83aa 0x16562ca89de8fff 0x217610d818d0381 0x24da4b7c43d0e39) (w 0x136438e4971887a 0x143a4bac5570a7e 0x111438e497789f2 0x109c3f083d892f7)))) (q (q (q (w 0x261e01986348fc3 0x11d2028c051128d 0x7524a3c4d30976 0x212437488d710e2) (w 0x6fe0df81c303f2 0x17ba374c0d10c3d 0x5d40df487181a2 0x8ec0b781d4837f)) (q (w 0x1424c5c25104ae 0x32c3f04051844a 0x4b439b8304844b 0x21b40f282fe825b) (w 0xaac366473782b2 0x1f7c1eb498d8d02 0x139e190842d09ce 0x251c02f80550615))) (q (q (w 0x5d418084bb037e 0x1354188847a80ab 0x6fe231894680bf 0xc0609b87970f35) (w 0x257a3efc44b12f5 0x8fc3cc838f103a 0x17e60c985f90e4a 0x2752356c0d50d59)) (q (w 0x11ea216c42d0642 0x1c9625e8177062e 0x182a374c0d50dd1 0x1c723ccc0db01c2) (w 0x117410c8433075e 0xb7c136495f88c2 0x10c18f835085bf 0xc8c190835892f7))))) (q (q (q (q (w 0xd6618f83e48643 0x7521f2c07d0115 0x26562ab898f89b6 0x21fa4cbc5d10ee5) (w 0x23924cec4fd05ca 0x88c15482990592 0xebc4c0422382a2 0x251a472c9711372)) (q (w 0x20724a3c9b90a2a 0x23944dc85130a82 0x78a472c4bb09a6 0x25a40ea49a1842e) (w 0x9b428e823f1347 0xebc34c49a585b2 0xad43f5853f074a 0x49215ac9b9128e))) (q (q (w 0x1802092c8c30a7a 0x1bda4a3c0d101aa 0xa7c2a946f780ce 0x56420688009357) (w 0x20060fd81e2881b 0x123c0c1831f0b05 0xe4c49545838922 0x218a4d6c53d0aca)) (q (w 0x12c420248638282 0x91e1418246880b 0x7124d8c4f10929 0x136c164406780ce) (w 0x1c9a0e2c55105ee 0x11cc23a82a9054a 0x270e0fc84948e4f 0x20f6239883d08ed)))) (q (q (q (w 0xc5e18b817b08ed 0xbea4e2c03b0925 0xe8428949cf90f6 0x14fc10f83110d32) (w 0x104428a847508e6 0x21fa34cc4d3119e 0x5d40df44fd89fa 0x19c443b8338837f)) (q (w 0x142c40684d3070e 0x8c443d84f30a22 0x21ae14c82a910d6 0x13f243bc2c704c9) (w 0x13f643d82a90596 0x97a34cc4b90d31 0x195c163416382c6 0x2c00785f08caf))) (q (q (w 0x268417d487f8022 0x24e60c589389343 0x1c3a4e8c411043d 0x233c285853f09e2) (w 0x11cc0f281df06ee 0x134c2318475068a 0x128424f87090e16 0x26c20efc499033e)) (q (w 0x136c4874377864e 0x13cc1d08508921f 0x104429f81d50e1e 0x270a208c4d3119e) (w 0x13cc284850b0682 0x11cc18884111092 0x1c0c38584630b9a 0xd062698499093e)))))) (q (q (q (q (q (w 0x2652208c21b0a19 0x154c28a854102da 0x12ac25687448b9b 0x269407083388957) (w 0x5340cb8971092a 0x13c450d414d853e 0x26c60fc850a932b 0xccc0ea49c392d2)) (q (w 0x80e10189b08667 0x15524d8c9af0da5 0x60c1ac49d38a7e 0x23c616e88f086b3) (w 0x7524eac1830929 0x275e28a854102da 0xa7c15984f30299 0xace25189cc829b))) (q (q (w 0xcca1cfc39f07dd 0xcce2aa84df05b2 0x137e222844b10fd 0xd124e6c5e90a75) (w 0x3c21a2c54f0a2a 0x267414f49e1808a 0x18b6222862c933b 0xb7a4cec99d0aa5)) (q (w 0x79423c49e5832e 0x86010807683cb 0x27ba03bc2391225 0x35c374491387d6) (w 0x17e25c805e8dd3 0x26521bbc4ad06ed 0x11244524995895a 0x163e2be858e93cf)))) (q (q (q (w 0x1b3a423c549108d 0x255c48a429b8536 0x3600680808d9f 0xfda040c3030641) (w 0x8b40f343218aea 0x8b60a582f483cf 0x77a17ac4af0bf1 0x52402841df8682)) (q (w 0xd062bb836a80a3 0xeda006c3650019 0xe9c0f3436b8aee 0xcce14f833283cf) (w 0xede49587f11171 0x18ba1fbc59b0b45 0xb7445645f9888a 0xb9629e82e505bb))) (q (q (w 0x263a3f8c43308b1 0xa7c2a985570a82 0x15040b881d4853f 0x14ca199c3330a2a) (w 0x228c36d48ad8966 0x255e3908508922b 0x25ba4c7c51904d9 0x3044d2496f8866)) (q (w 0x27be28a855493d7 0x209c17a838f05e1 0x1f8c4a442f18bfe 0xe3e09b80ec85eb) (w 0x27c6078804306a1 0x221c42480b709bd 0x2de3ed853d142e 0x1f6e14d87df11b5))))) (q (q (q (q (w 0x19a443c15312bd 0xb043d64067876a 0x20740c581c08f5b 0x236e2dd829d1092) (w 0x1af24afc8491315 0x126c36146d18da2 0x158233ec67d0d82 0x109c426886906b2)) (q (w 0xd6631087ab0f22 0x1172361c7f10d5d 0xb041ac44338866 0x99e28e826686b3) (w 0x1176231872b0565 0xb6a395c32f060d 0x1b6a3f8c5d1121e 0x149c487c6d90936))) (q (q (w 0x1d6e3fd875a93e7 0x139413682b90ac1 0x30424984950a3a 0x1eac42683d9063e) (w 0x24423fdc4270f22 0x134c15987d90366 0x244626986468367 0x3b24fbc0e10c2d)) (q (w 0x126c339402f805e 0x13b44af49fb8ce2 0x24f40ea49fd80d2 0x126c39f493d9092) (w 0x215440649ff8e7a 0x13b60e784f309da 0x3c008800b0615 0x280e28a855290ab)))) (q (q (q (w 0x24f40c589f504c9 0x23dc157823902ea 0x281e422878493eb 0x1b84504c52d0ed5) (w 0x108c1be839c9417 0x1cea506c36f08aa 0x1a9a507c7451122 0x22443ac40c5818a)) (q (w 0x36c3504a118ed6 0x14f44ce46a181c2 0x284e01183d0933b 0xc4c41f83f9107a) (w 0x202241ec463094e 0x285625184d308ba 0x103a149c0ab0525 0x2112207c41f084e))) (q (q (w 0x13f43e244b18962 0x286e27985109433 0x284e18d8a131105 0x173443d82f31435) (w 0xbce1d8830d095a 0x1b8450aca151411 0xbec10e81e2943b 0x8764518a1c83c7)) (q (w 0x1b2a4b3c96701e5 0x149c3664a1d8a4e 0x211c18986d2943f 0x211e29285271246) (w 0x87610e8a2188fa 0x48a511c5270cc9 0x20fa037c06f0172 0x22a05cc463094e))))))) (q (q (q (q (q (q (w 0x1f603e812f0712 0xe2626e831908f1 0x137617c880105fd 0x6ec3f181e90301) (w 0x1e7c0c989ea8303 0x12a44138171063e 0x1c443b5814308c6 0x7a610e852d086e)) (q (w 0x1d7a0fdc1fb03a9 0x254410e81e9086e 0x22e449541e9843a 0x211437644a98a7a) (w 0x7a43cfc6f90966 0xec441b41e9843a 0x1c72400c193134a 0x211628b853f0c7e))) (q (q (w 0x153c24283a51301 0x26940f58227106e 0x12164b081930b9a 0x4a618681290875) (w 0x4a40a682b51411 0x1b841e985cd090a 0x224215ac4af12c2 0x7a415a86f90966)) (q (w 0x25b40dc41e9843a 0x12d420483cd003a 0x8fc37f87e31266 0x99406d89490a3e) (w 0x64c40f82cf1206 0x21ea15ac96107a6 0x8c417882a91272 0xad425782f30b9a)))) (q (q (q (w 0x8740f4879f07a6 0xad63fd860283d3 0x275c4dc85250db1 0xad43eb8399106e) (w 0x1b5c3728143084e 0x287c3f881930a4e 0x118c0bb8882856b 0x87415a81e885e3)) (q (w 0xbce40086d2856b 0x4a41c7814d0d01 0x4a62e682f30182 0x168c3c889eb07b5) (w 0x209c0b8831f0252 0x64c1e9892308c6 0x8740f48a1f0a4e 0xa342e04129856a))) (q (q (w 0x12bc094414d850a 0x13f40924129843a 0x13942cb884c824b 0x248c41385ff063e) (w 0x149c36b840f0dca 0x49420682e708fa 0x4960f4821d0252 0x4a626c872f0c7d)) (q (w 0xad629e843f076d 0x4960f481251439 0x10dc33b41e99446 0x49610e812503d2) (w 0x172a0f4c1b31245 0x118c2c140ab8156 0x14b42ae8a1109ca 0x17543af86410966))))) (q (q (q (q (w 0x32c4c889e90582 0xbce06585f4843b 0x12bc44882b50f09 0x1a344ce8762856b) (w 0xe3e065838f13d2 0x22cc15c85d10f09 0xf36234892a876f 0x116c1ab830f12dd)) (q (w 0x196c25783f90766 0x1014507440d8e8a 0x288410e840d0966 0x4cc077804313d2) (w 0x49406580ed027e 0x87415a838e843b 0xeda10ec1251442 0xad62d187931322))) (q (q (w 0x49451080cb043a 0x26445038748871f 0xe3c25983cd0196 0x1e4c3c888b30572) (w 0x2884065821d0b46 0x109c179421d824a 0x1c443dd88ac871f 0x1daa10eca21043a)) (q (w 0xb9c3e4852d11ca 0x26821dbc961089e 0x18d4028c0510592 0x196c155806f0156) (w 0x4cc09c81410d26 0xedc3af80cb01da 0x10161c785a2879b 0xede1db875f079a)))) (q (q (q (w 0xedc1e6ca190f09 0x494510821d12c2 0x8744b086e0843b 0x20f4504421d9442) (w 0xad44f443b78e8a 0x32c38883b70ebe 0x87451081251146 0x1e444a083cc856b)) (q (w 0x1a4a1e6c0cb0b46 0x218c09c865b052e 0xedc3af83cd01da 0x87451080cb0d8e) (w 0x1aba1dbc2b5024a 0x10cc230821906e6 0xfec252852d02b2 0x1af21b9c3b7056a))) (q (q (w 0x12c439d43cd8962 0x16bc14b868a87f7 0x3bc07681390962 0x1e444a040ef8196) (w 0x32c07785a3052f 0x12c450c874881df 0x8741e683fb01de 0xdcc15a83b7024a)) (q (w 0x1b8423e891481df 0xd62077c0ef1442 0x149c33b4125895e 0xad6077821d8cca) (w 0xd6629686690ce1 0x3bc15a866512c2 0xad6293875e81df 0xc6400780110609)))))) (q (q (q (q (q (w 0xc241e743738636 0x3c00588b70022 0x64e0c987fa876f 0x17ea0c0c21b0301) (w 0xc0c1eb43cd8286 0xfee06489e08607 0x602206c6031275 0x244414f8647031e)) (q (w 0x32c4a04181895e 0x1a4c0c08a14881f 0x18820c0c0a10a4e 0x211c370443381ba) (w 0x228c077847d0302 0x606141885e81df 0xf3a22dc5a301e1 0x10ac1ec4469861e))) (q (q (w 0x64e25a81928857 0xd6210ec0ef0439 0x8740778665086e 0xc2418283c8843b) (w 0xebc007800b0022 0x59c230821906be 0x8660a9816787fa 0x118615a8359843a)) (q (w 0x57c23083590dad 0x1f2c504415f843a 0xbfc0ff887a86b3 0xaa41a2446185fa) (w 0x121625c84d30d32 0x3b2252c3bb0791 0x149c1ac43f787ee 0x12c6034883a86b3)))) (q (q (q (w 0x14b43a284850ed5 0x4e405086a6890b 0x91424240a18196 0x28433b82230967) (w 0x1e1421382ab0d26 0x52c050869289fb 0x88c33b84dd084e 0x1e1412284fd090a)) (q (w 0x14043d3448586b2 0x252410489330fc6 0x230c0c5882f024e 0xa6410f887b059e) (w 0x202450441278966 0x49e24286f9024e 0x82626984a308b9 0x1c42093c527024d))) (q (q (w 0x1c5222ec7850aee 0x117622e857f0ae6 0x4ba093c359024e 0x1ec03e812b089a) (w 0xb2410f82fc80f7 0x13740a882a90532 0xbd4481407d82a2 0x1be4259818b0986)) (q (w 0x21ec349821f0142 0x28633b82ab0532 0x102405086991411 0x149c3c2842700fa) (w 0x49c22783d306b2 0x28647684a880fb 0x1172093c9a90fbe 0x248a03ec07d06b2))))) (q (q (q (q (w 0x1bca095c2a50f96 0x4ac3e242f58a4a 0xd6629287648257 0x1ac450184971279) (w 0x14943e6444d854a 0x149438444858a92 0x75422288ec892f 0xa941548299118a)) (q (w 0x26a43e282d7147a 0x12ce06588628953 0x1dba27ec16f049d 0x1b9415285251012) (w 0xb2428c84fc8a03 0xa941188813038a 0x13f60a8889e838b 0x5fa254c4a90a01))) (q (q (w 0x12a2280c89b13a2 0x2292254c57300fa 0x1b3422e89a911f6 0x12a603e857f0952) (w 0x205228cc0b51179 0x22922c1c2a512ea 0x1b842cbc9a90fbe 0xf922d7c07d0952)) (q (w 0x196c0218155046a 0x168c4c1886301e2 0x32c0c2859b0e8a 0x249c280436586ca) (w 0x7144ae823904de 0x60c226426f854a 0x1a7c07885a30b36 0x32c1d083a7070e)))) (q (q (q (w 0x1136255851087cb 0x141418f89d50b35 0x218c2a8878f0b46 0x87c32d85410096) (w 0x13c41f2844d046a 0x1be406583650ee6 0x146433b813904de 0xa942c184270d8e)) (q (w 0x16bc22e8785038a 0x12a4370869b0d26 0x9cc290407d80fa 0x2c00781d50612) (w 0x28f422284650022 0x285c29e892b0ba2 0x1f2c33a85531172 0xd9650b89a90a7a))) (q (q (w 0x13721f2c9af0e79 0xf92226c14b0556 0x26c422ec6690a5a 0x12a603e843700fa) (w 0x26e43f5853f06e5 0x2de4d780b68957 0x1f4280c9af0e91 0x1e3435882d88a0b)) (q (w 0x12a405b85048a33 0x22644c4450580fa 0x14142bb8551897e 0x1f421b84a900fa) (w 0xad615a86d680fb 0x59a254c5270dc9 0x1f415a416182c2 0x160e4918a088a0b)))))))))) (q (q (q (q (q (w 0x160e2c189230dc1 0x13261e780990991 0xe9449b83930a1d 0x11e426783ce8727) (w 0x21ec10f897688f3 0xdcc1d282998532 0x145428b853f08f2 0xad42ab854f0552)) (q (w 0xad603e858309a6 0x287a267c7cb0951 0x22ec3a284cf0aea 0x14142c189b90a2e) (w 0x249c0bf42b5856a 0x1416152823912ba 0x23b207bc07d01ed 0x1f2c3b145838896))) (q (q (w 0x3dc08887070aea 0x44615a807d0ebe 0x1b022d7c15912e1 0x56426e45cb8a4a) (w 0x14942d786ae8b9b 0x155c26c88150a7e 0x16be08882b5054a 0x16bc17387c909b9)) (q (w 0x137615a807d054a 0x1aea2d7c575092d 0x10f409845ff921a 0x149421841318106) (w 0x1f42d784318a92 0xff4443464189ba 0x19a61fc87448c8f 0x1364307837904a5)))) (q (q (q (w 0xf2c3d383d10a3e 0xb04065830086f3 0x1be433483790132 0x1e1434d86930cee) (w 0xc0638886470b2e 0x44432086690795 0x38445f833c8b2f 0x20c21d8131072e)) (q (w 0x8e41e9896f05b2 0x1a6c04a84dd0602 0x1c7427c83a5039e 0xeec28b854f09b2) (w 0x1ac4320893d0b2e 0x9aa041c2b50222 0x18d40ca82d91292 0xc0404180ad017a))) (q (q (w 0x1ac426e8641127a 0x94a041c2b50222 0xe9427c850908de 0x25628b83cf06e6) (w 0x145c45d87cb0e91 0xe941f741319372 0x242c38783c70603 0x24f404a824d0712)) (q (w 0x1fbc35881310aea 0xa9429f851509a6 0xad404189b91012 0x145c45d87450222) (w 0x20e08880831372 0x75204ac2d71479 0x15040b8881d012e 0x44625d84d30a2a))))) (q (q (q (q (w 0x25e118809710f5 0x142c32682711039 0x15d43b184f50a12 0x44446780970e0e) (w 0x3dc26984bb0956 0x25e041807d0ebe 0x248a07bc5250ce1 0x282a15ac083038a)) (q (w 0xad604182b5038a 0xd7c3d384d9076d 0xe261d78458867b 0xcf61fe80b50679) (w 0x16bc1cbc5ff1245 0xfbe1fc839e876f 0x1d12012c0250639 0xc7615a8097076e))) (q (q (w 0x21142a784d912dd 0xedc18e83f90876 0xc7215ac097056a 0x25e04b82b507de) (w 0x4464dc81110955 0x18fa041c083012e 0xc241e440978802 0xc760c28594856b)) (q (w 0x277a03ec07d0e75 0x26bc03e43b7863e 0x1f604188a10106 0xeda041c00f0611) (w 0x60c2d184950f22 0xede065887501e2 0x18b21f7c6b11279 0x26a436d88a50896)))) (q (q (w 0x1abc22288a48897 0x1b64172c2e5147a 0x11be29389a90a4a 0x115a051c14d0145) (w 0x83417644dd8832 0x28e05182bf0a83 0x1cf22cac14d1061 0xef44de45978a4a)) (q (w 0xf6207fc3cb01fe 0x1f4424245af8196 0x100441180fe890b 0x354068830481ff) (w 0x208c20080ff07a2 0x100e41184028c1f 0x4ae384812b0edd 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949194611137382822494212),(1,125908175888532),(2,8486529194685113376822),(5,119860593524869),(6,8191286701821307068551),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(12,972888032578699411),(15,53198824209243672341971077),(16,108313439338637),(18,1026939476390805704),(21,11437373169105750794247),(22,886453928013460628651850924055),(23,1697874653382623252),(32,106115020169369),(38,1031430430090764457),(40,626455997485935792979920953479),(42,1139536611954204825),(47,125907840344228),(51,905319743711608977),(54,1491011),(55,846764701413154949),(56,123709488177287),(59,100617462030469),(61,42207532655818064223487422742362464392),(62,16979599447),(63,999919528296767638),(64,262474421489161483201370275844),(65,8043730788922128744580),(67,14429888665),(70,8412530502476195242009),(72,38688024583653881769361430),(73,103367843486942513972305945),(74,17114456257),(75,115462479880345),(80,17114833118),(81,8194885800189954724826600075165725),(84,118209647976595),(85,103364831715475),(91,140204713124021),(92,127008962584740),(98,3468379716618840866835),(102,1540282755446136851),(105,1148545462221480112),(108,855784545856987271),(110,1860056469454905366),(119,76473081297118853514059801),(122,125359358943328),(123,125354527105048),(125,138553498476640),(126,761196308224704647),(127,905311496300576916),(132,38388006882169101775986713),(133,548888),(135,1062977069368484009),(136,16980418729),(138,119687567288493311217205314),(140,96718788354523707256053781),(142,999917878962176135),(143,96718788372538105765789725),(146,7647040399956668412726554235772983),(147,140204713115768),(148,139102718107849),(149,9335079391289427132480),(150,69218419579299602711494788),(152,139103590686846),(166,14905446628856040898589),(175,9335092931775592923223),(176,139103321989273),(177,4058752127205888016406),(179,139103321718937),(180,16845930644),(182,1044962122311065775),(184,9335097462319832473769),(192,792353564789136549207498825760),(195,1040457421158785193),(196,10847144907794660253702),(201,8377207155361564435922026194804823),(205,70126220951332925597876358),(213,1135026966690889852),(215,1860034478551121945),(217,1148557008704413865),(218,77077544414117043620905126),(219,138552827387990),(222,7416428880081804624008),(223,1139537714687156393),(226,139101174407337),(227,307041168527758110209454997532),(229,1139534413400580244),(230,13909417045358889328681),(232,119688342114800850189107244),(233,7261365112831498257019439069806608),(234,12483674284),(238,9335097446924455215249),(239,76473007564168710230376489),(241,9334921800491338039441),(242,8707894651363545030829),(243,76473118312215738227761288),(244,9408979015303270047865),(249,14093889002891697856559),(253,105015844151468),(257,129757942767783),(258,981897982155816976),(260,9335092958717722132648),(264,17614096561584327188230061121174118446),(268,16980385945),(270,9335092931777203798103),(271,12953534641),(273,139101174309017),(274,4685909891719199383577),(276,125907571744921),(277,1148557006153883817),(278,7121289983751175250075),(283,96718788372538105765691417),(288,12282208403),(291,1387212592636002324),(304,93695846661227923003334678),(305,103366241173657),(307,124807321936022),(311,139101174423733),(314,15369691337),(316,905316444572688532),(318,125908578541716),(319,70126147096801536703266948),(320,1026921330488934500),(329,14496800915),(331,1860056471602651158),(332,9335115465172194959549),(333,1148517422460141725),(335,16979968157),(339,140204712665245),(342,1139538264443338916),(345,129757876101284),(346,972885281450541188),(347,76170776109298042581254292),(355,106115691372716),(356,12953575596),(357,140200686117036),(360,3925312307085574264795925594679528632835317780),(362,1148557006153900192),(364,12819292332),(365,140200551833772),(366,9408979025749368807598),(367,824256600089084054),(368,2515281262251981717995589676318748),(370,9408979013655613317220),(372,96718751587136349269319728),(376,1044962122512277637),(377,1860038328989442073),(378,125356540370998),(384,15101264079),(385,188022797295683),(386,108311694327940),(387,109411205955716),(388,116008275722372),(389,124804368744580),(390,15101141152),(395,8560320698774204096645),(398,31435871731111196889522201),(400,38387859308204417270284320),(402,4095636594411230838790),(409,76473118411300428192227485),(411,15101255876),(412,963883583378350214),(413,1035941177416278150),(414,76472970819346086134980761),(415,1035945575865442438),(416,38386973832963681350451225),(417,945866436022542470),(418,76473265998789105920868520),(428,126459139006566),(430,112709740839044),(431,139102919524552),(432,188029843783767),(433,113809252466820),(434,2089213),(435,972895731106242695),(436,120406322233476),(437,38387195238940657437827097),(438,38690238350585758451236886),(439,12987084341976450572320),(441,125908712800453),(443,127007486189734),(444,76472970819351582417944724),(445,1067447680156934276),(448,886471458323293278057397870624),(450,869298644079050780),(452,123709958062285),(454,972895731106570390),(455,15237582615368918556697),(457,1062973221010538656),(458,1071984268623061157),(459,1139536065150828665),(462,32039854998555396720312336),(463,123709555335369),(468,9298172442926567202940),(475,4827787959666002072814074915397640),(479,125907571515539),(480,125358687854678),(486,316949223900460345140441481241),(495,316951037510550708063547351065),(497,7969898763983680381063),(498,16711975012),(499,972895730300346391),(503,16980025518),(504,96718788228420167769726993),(505,125909182521480),(506,8486358058453056209064),(507,2029313002487754702868),(509,10330568516987066195975),(513,8412620621754119028889),(514,10367642179909596930073),(515,1040455222470844551),(518,15201058439434045472800),(519,12618144956902162227225),(520,8781713156155114905769),(522,106393183410099065501261856),(529,106390195064580722116526109),(532,115465402857555555510771744),(533,1540300897656692758),(534,38387453524891684332757014),(536,1139536058507010144),(537,1697926882869567510),(539,2039977),(541,15101313225),(544,38690312124036959078678560),(549,1148557008636264500),(550,16980123805),(557,1855500640340590600),(558,1139547607003365429),(560,1139516820409344160),(562,15436906723),(564,115462479880340),(565,125907236135081),(567,140204712951929),(568,188026622558295),(572,584376917884746612275324223656),(578,1148557005348085824),(581,1697904892972556313),(587,125357211459648),(594,14698610884),(596,139650057355385),(597,139103590531241),(600,905329639316308121),(601,84628386433217748785111057),(607,16711680064),(608,423386197419933718),(611,1720445434923409502),(612,11364333886018984378421),(613,316941969976585257892931043360),(614,1035941177416278159),(615,1139536611886743673),(622,106390194929463386507051037),(623,140202699489480),(624,8449626711987856973988),(625,14093889002892771942487),(627,572014334193623119),(628,106390195055573523063087129),(629,76169742915970285777748092),(630,574474001590633507421867573417),(637,9408884439714182586569),(638,9335079428127093751961),(639,1144045712428351662),(640,17047691390),(642,76472970675218252400263336),(652,139100503318678),(667,11806776465076047544352),(668,7969898756287098986646),(669,14905541226988472623148),(672,96718788228421267415703584),(680,1139547607070474304),(689,140204511650014),(696,38690312164585298844901417),(704,19948751844240868136501252),(705,17114456239),(706,1769950938648330244),(707,1787965337157812228),(708,15235317908),(709,1751958533056086060),(710,1823994134176776196),(711,12987070831177568362525),(712,100617461874836),(713,1544805049455853630),(714,67128468221175017412535263465518137373),(715,15302459513),(716,3547445),(717,227052842434582),(718,125908578181253),(720,1139536612960837796),(723,3449113),(724,3514649),(725,3547417),(726,70125667467947571225632921),(727,1540282755446136857),(728,3252519),(730,3481897),(732,3547433),(733,103366375415956),(734,1783483730447679532),(735,12876304794493026664514),(736,1819512527466643500),(738,11252991316006586122306),(739,3416373),(740,1031427681043259565),(741,125355600846888),(742,139103321989308),(743,4722938491703528972326),(744,140204712976574),(745,123708548219014),(746,3547447),(747,10330424401798990340103),(748,972877035583094916),(753,3547457),(754,38688024583643434395533329),(755,810717210481557556),(756,14942340130748496445506),(757,14610298737421724516418),(758,824251100920053800),(759,1026900988382969956),(760,109960961769604),(761,1148555359436914878),(762,227055460081686),(763,1724948482781536326),(764,9408843893572164059160),(765,38690090808144070837764128),(767,9335079445719279452281),(768,864771401797632064),(771,99517749035161),(772,3514721),(773,1134987379439861884),(775,110511657263252),(776,3383655),(777,3481959),(779,1143994578694602878),(780,963850593599782998),(781,138555109081189),(782,869299193432563872),(783,819735405523927094),(785,118211594494148),(786,140203706269883),(791,981897982155882520),(793,3416445),(794,1116972980930379896),(796,316951037510537185169835950112),(797,1031424932129874068),(798,96718788228420167501348881),(807,657604719426961424),(810,8486529173794392449040),(811,9334921801040758481065),(812,314470321470415540720478142508),(817,14496997523),(821,1139541563179376841),(826,17114833069),(830,1035953269896061033),(835,70126220906302428560302276),(836,14942159953224739758086),(845,16980025501),(846,1035937876733272169),(848,824257697989820468),(849,9335115478367810846884),(850,1540278906014343187),(852,4259616578594857141790073091914923799635935276),(853,10330568524683177787400),(854,1134991228871409788),(856,16980025517),(857,1540282755445891091),(860,8560320698775277699221),(861,139653278580857),(865,68917073725758914803892324),(866,122106193731489567728967709),(871,9334876759545986842688),(872,1026930677478531177),(879,115465033922674081118478415),(884,84122774044726),(885,1031443075883933832),(891,38552277361872608571644550916405985425),(895,106115355779241),(896,109413554888838),(903,981897982156210240),(908,1396163716931960851),(909,1139514621720789020),(910,1117012568181407864),(911,262470492037476332793191841836),(912,591805464962424588981524570308),(914,1062975419631083653),(915,626468995062080380993931813032),(916,238048428613654),(917,1040442028197036164),(921,119687567144357779625852969),(922,138555109965948),(923,123708011577509),(929,9298028299147228971062),(936,1148548762098712766),(941,8486529217774857560160),(942,7121298999746992775313),(948,5608377720134768689176),(952,76169447894168094276288566),(957,9335183005420965167254),(959,8560329705973257527431),(964,139105000063037),(965,316941969902744220258273493000),(966,104465887043734),(967,28412966809682178847457288),(968,3383639),(969,3383607),(970,2547993),(971,154485544902678),(972,1135007721545826428),(973,10330568524683647590420),(974,110514073182356),(976,168797668150216573936684183442075429158916),(977,3468379716618840883208),(978,16846094484),(980,17114833132),(981,3383679),(982,38690312124049053907869718),(983,972892981723308165),(984,1067452076055625780),(985,140203236565190),(986,1134995625105686592),(987,9334903781686459678748),(988,972883632652992648),(989,119309897498688),(990,14563876984),(991,14563606552),(992,1139536613296603300),(993,119309092462644),(994,17114833084),(995,118761350144153),(997,17114833125),(999,864760406010003520),(1001,12655042948649678766112),(1002,38690312137563702892675104),(1003,106389936675054051356319776),(1004,140203236565158),(1005,631424382217929060134461612152),(1006,9298285031266909667452),(1007,1148554259388268664),(1008,4685909891719199383574),(1010,119309897769024),(1011,8707894651363880632489),(1012,38689205319407381590360096),(1013,139103590449321),(1014,9335052399378812026932),(1017,999917878962102407),(1018,119309226680374),(1019,14093889002891697987639),(1020,8449514112650317209748),(1021,8377209640308586640281495921238103),(1022,84122639171612),(1023,905319743711641736),(1025,9297861653862831333392),(1026,109961431654452),(1027,1116976830227611700),(1028,16980418748),(1029,1143998427991883828),(1030,71939646596761015184359593),(1031,14497153144),(1032,12617949331),(1033,106115624304809),(1035,1148557006153785497),(1036,16980590653),(1037,129757876101316),(1038,12483698857),(1039,106115154387079),(1040,9408978994412616229012),(1041,13490135173),(1042,2040023),(1044,105015844151461),(1045,140204712566941),(1046,115461875736709),(1047,855784546259771542),(1048,36573843402994766131363872),(1049,1139540459775164573),(1050,1031432078955454612),(1052,194070111248406),(1055,1044961022799585444),(1056,1017933926403367090),(1057,1044953874564718728),(1059,139100301500518),(1060,139100905971886),(1061,100617461989524),(1062,1540300898059345990),(1063,96718788507646094117044256),(1064,1589841045729558590),(1065,106115557138606),(1066,124809201172684),(1067,12953551008),(1068,316941969976585257893065359392),(1069,1044961022799618244),(1070,1044931332159897735),(1072,8486358058452854882472),(1073,10330613552982870114321),(1074,1017933926738911410),(1075,103366375415972),(1076,207262103035942),(1077,42041541457718994728883251835000619032),(1078,123708011577516),(1079,99517749108884),(1080,8412404431376664789092),(1081,864776896871931929),(1082,18740379517029239962648584),(1083,869295345343234214),(1084,136354743689336),(1085,139101174472878),(1086,38690312137562603045568544),(1087,119860593524936),(1088,125908511432852),(1089,1044961022799282309),(1090,1148555359906676919),(1092,137454121574547),(1093,1148518522441531542),(1094,7674606730971398152334),(1095,972865490711109768),(1097,123709958054038),(1098,123709488136340),(1099,96718788498638894392385561),(1100,2040037),(1102,139101174423712),(1103,9335079428127093751968),(1104,2040033),(1105,2040039),(1106,140204712902837),(1107,869298644079460476),(1108,140203706032305),(1109,106115020202144),(1111,140202632290476),(1112,10330361346455935025169),(1113,1396163717401862169),(1114,7969808689242353901701),(1117,125909182595273),(1120,3088727),(1122,981897982156111924),(1123,1148524020133937318),(1124,68009752068147399820951688),(1125,103366240837765),(1126,1035937873579024425),(1127,139105000005820),(1128,1860034479021023257),(1129,104465886945415),(1130,140203706310846),(1131,124807187701924),(1132,124806717800596),(1133,76473118204133745485840520),(1134,1031423832416747653),(1135,131403921899695),(1136,7121294493398921978023),(1137,100617462079638),(1139,1031421083033845924),(1140,1148524020133961878),(1141,140202632208556),(1142,17114579119),(1143,905331838540906661),(1144,17114325164),(1145,8523409190730717511816),(1146,9408663734191960457385),(1147,1031427681043259561),(1148,104465887043719),(1150,981897982155915292),(1151,1071984270167023814),(1152,972892978166177925),(1154,8523409190730717003911),(1155,1148557005348372508),(1156,1130533264211607716),(1157,1139540463466348708),(1159,8486529193585601749044),(1161,15101255813),(1163,138553766936697),(1164,16913301625),(1165,123709958062287),(1166,116011698274436),(1167,8449514115399096279176),(1168,125356406153316),(1169,15302295673),(1170,106389936675054052161626144),(1171,103366241173637),(1172,100617059377302),(1173,140204712902846),(1174,1139536062668251304),(1175,14093889002891899527230),(1176,10330320812410021150725),(1178,127008023060630),(1183,118761349947545),(1184,1540300898059345942),(1185,118761350144157),(1186,1135012667871666273),(1187,864775251229179968),(1188,1116993323036344440),(1189,316951036920110768772467654685),(1190,14430052500),(1191,9297974246605583335548),(1193,968378385771675814),(1194,9298127387684947132540),(1195,584377824726712307332129824964),(1196,1135029716073300092),(1197,1148545463832150192),(1199,1139510223205376148),(1201,16980082867),(1202,14093884495993535733819),(1203,38690090808125926412550152),(1204,1044962122311000230),(1205,14430011540),(1206,108312969494662),(1207,1117016417612955768),(1208,15101190304),(1209,8412530531066719535204),(1212,13023977846617617973310),(1213,8560226109437797523465),(1214,140203706269889),(1215,106115154485405),(1217,1117012568382709880),(1218,14430085321),(1219,9150337241971252297848),(1221,846776247426293908),(1222,9334903780586948034588),(1223,1130507972356915350),(1225,16913072229),(1226,127008761307337),(1227,9408979024649789571174),(1228,99515802632220),(1229,8560262141533687939208),(1231,118210990350469),(1233,8560329705972452130982),(1235,972892981387763859),(1236,17114833101),(1237,139104999555229),(1238,140204712779966),(1239,2040009),(1240,16711581748),(1241,3088737),(1242,1035945575395221638),(1243,7969898762884168753285),(1244,16980590821),(1245,38689205319407381590048790),(1246,7785431306752970793092),(1247,972865490711019655),(1248,972865490711117959),(1249,8781713156156658827439),(1250,8560329705973257265287),(1251,14698446996),(1252,98967321780264),(1253,1044961022799421613),(1254,2576128490155799620174094575067180),(1255,9334921800490532847776),(1257,139104060399804),(1259,9335183032362355581100),(1260,15101255828),(1261,1035925232349929606),(1262,1062977070509400240),(1265,1126026915805282482),(1266,1040432131183337622),(1267,140204712845493),(1268,10330613566177009647636),(1270,226507986247784),(1271,139104060465340),(1272,5679649156072255238051612384763926),(1273,1035953270701367401),(1274,9335097462316946858153),(1275,9371770231199187894398),(1276,2039961),(1277,8486529178192438960152),(1278,76473081391710391359447188),(1279,1035953272043544681),(1280,140202632265903),(1282,123709152469145),(1284,136354743648309),(1286,479138842848742407482407985968948111974416),(1289,1044961022799708293),(1293,1044962121103048879),(1294,100067638714422),(1295,105565196853312),(1297,98966248038424),(1303,761192459732680849),(1306,139104060186781),(1307,7969898756286629200020),(1309,1031443076018151572),(1310,17114456254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728202,get4 s2728202 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728202 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18244318a0d0125 0x188431485ab0f22 0x24e06584270c56 0x13041c781a508b5) (w 0x19c406580930a62 0x1c8c3b3807d09fa 0x1bca049c4270d82 0x1a6c347809304de)) (q (w 0x24c099889e8127 0x1c2409585270db2 0x183a049c0f50a4a 0x160c16e412b828e) (w 0xc920d2c53d147a 0x213424081f70706 0xb04067856104b6 0xfc2067c4271282))) (q (q (w 0x10a41ce871f051a 0xb76057860e83ef 0x50c09e86710d1e 0x1eac06743258266) (w 0x173a1c1c7930f22 0xe0c31085310346 0x68e21382c10642 0x1f5c1b7842303ed)) (q (w 0x18ac31485e30c12 0x7de21387ab12ca 0x126433e81970ff5 0xc860f781f70a62) (w 0x146c07083430929 0x5b44f284f3032e 0x188429884990cfa 0xfbc20186710642)))) (q (q (q (w 0x1a6c34787230ece 0xc940d186f30472 0x149c36c807d0d82 0x165c292846f0ede) (w 0xc5441640938126 0x68e161854081c3 0x2722049c09301e9 0x24c35b8809054a)) (q (w 0x202415284a88643 0x119c2a487cf0f96 0xd1425c86d2864b 0x202426982a50552) (w 0x143c1d38372868b 0x192c05a8221079e 0x886439813b0cce 0xe6428484b90e05))) (q (q (w 0xfbc38d822108aa 0x149c1a286cd0d36 0x145c29f855b09ca 0x109c26989b91012) (w 0x182431087ab064a 0x88603e85310c52 0xa6615282991189 0x26e440485150e4d)) (q (w 0x12640ef832589a6 0x77e04983210442 0x886485824d079d 0x1b9411083130e91) (w 0x26e428b87cb09a6 0x105428743219012 0x20c4314820b0c12 0x270c34e43458a62))))) (q (q (q (q (w 0x4f427c83450932 0x88433f831306e6 0x1f435a869b07de 0x14fc28b851509a6) (w 0x109c40482831372 0x24fa1d3c5270642 0x4f433286810f86 0x156c27283450286)) (q (w 0x127c29886210f56 0x134c03e82090db6 0x202414189b90a2e 0xe9c2938321084e) (w 0x198437485188413 0xd140a1813d0d06 0x1eac2ad87f709ca 0x109c03e85310c42))) (q (q (w 0xfbc27889c2868b 0xdcc1a284990d3a 0x1a6c11083130636 0xa0c29383210412) (w 0x202428a85170a7e 0x24c0ef84d31372 0x884189873a83bf 0x26e428b85270dae)) (q (w 0x20240ef809309a6 0x4e43cd40938126 0x198409d864283bf 0xc8638d898c8413) (w 0xd1618984010791 0x4f441886c5046d 0xe9e2df841c846f 0x1d24405847101fd)))) (q (q (q (w 0x12602489308807 0x188420ac7ab0851 0x1b4a20ec6290c12 0x1e02095c6810256) (w 0xdf42fb445b898e 0x10a621387d70852 0x180c3c887ab0dbd 0xbba214c4270852)) (q (w 0xf42237c28d041e 0x12a61898401015e 0xf7227ec7490d2e 0x105c492402d805a) (w 0x149c36945098842 0xc7c1ea89f08a83 0x160e189879c87ab 0x4a2dfc44f0125))) (q (q (w 0x104491401381aa 0x1ec4e745cf8b7e 0x1ba2032c22f00ca 0x1a413c81050166) (w 0x41609986ed0fea 0x130c411885d0bb1 0x17661f7840100d2 0x137e36984df1149)) (q (w 0x1a4261836106a9 0x26a426f840106c3 0x1d22307c6210f22 0x149c30786e50bb2) (w 0x182422a83990b7e 0x176603e85310c52 0x137a242c4850d99 0x121409e87fd04f2)))))) (q (q (q (q (q (w 0x100c09985bf1352 0x1e442ec81330a4e 0x173c03e85310c42 0x1c0c3f283608807) (w 0x16fc22a83990706 0x173c31486090f22 0x1f429886210806 0x251c05380fe86c3)) (q (w 0xd5c03c8315060a 0x4ec32583b5111a 0x1a426182dd0d0a 0x4cc1c187030fca) (w 0x18842df840306c2 0x3fe2e7807d0a62 0x1a426180b511b5 0xd8638186e70d9a))) (q (q (w 0xd5436d831f0059 0x1b2c03484c30326 0x1e440cf86d30f86 0x8442ca402d8c22) (w 0xb405a895f03de 0x108c2f585e90b62 0x107426380e90216 0x182422a839906de)) (q (w 0x149c1b089650c52 0x1eac2df85cf01fe 0x100c03e85310c42 0x1a0c060882e805b) (w 0x1a6c4af83d90572 0x1ff41d3812b125e 0x114c1b78527005a 0x42c2df8549083a)))) (q (q (q (w 0x18a4304879101d2 0x1eac20184c701fe 0xb603e85310c42 0xf8c44780b30c01) (w 0x1f94373806904f2 0xb74376410b8e06 0x2bc517412b8d06 0x14e20c9c6510d16)) (q (w 0x4ac06b81930802 0x42c095c13d028a 0x16fc07f802d0266 0x11c4081402d8b9e) (w 0x28ba07fc40100d2 0x3fc376865101ae 0x1c0c16e868481ff 0x1540878a1e8327))) (q (q (w 0x11541cc84bb09a6 0x16fc314860900fa 0x84603e8531005a 0x287c111c2230b7d) (w 0x4f401685bf00aa 0x1f9418985ac85bb 0x12ec269810f0e06 0x1a425e835686c3)) (q (w 0x1d221f1c3130802 0x100e03e87cb019e 0x11541cc83e30422 0x1e4431585d50b7e) (w 0x18a430486210f56 0xb74016807d0a62 0xf8c20183608423 0x1f422a83990b7e))))) (q (q (q (q (w 0x33c3e584fc85bb 0xb7409982230326 0x18a4304802d0422 0x175431087910f56) (w 0x33e03e85310c56 0x1a441180130f71 0x4e3458401077e 0x2ac11680730be1)) (q (w 0x160c07e81230242 0x4e00980af0556 0xeb425283a311f9 0x1914189840107c6) (w 0xe641b040738d16 0xa2c29b80d881fb 0x2cc05388050be2 0x36431d854081b3))) (q (q (w 0x1bb407e862b0bc6 0x1154067839907c6 0x14c401686290c12 0xcca06cc5bf00fa) (w 0x1a2c25d80d71252 0xe641f186ed01b2 0x18a430485bf08aa 0x33c016807d0a62)) (q (w 0x29c032864e81b3 0xb3c06b881f0166 0x42c16a83d301fe 0x4cc227813b020a) (w 0x4ac099810b0026 0xb406780d90266 0x1f429886210f22 0xe2c25540138b7e)))) (q (q (q (w 0x12ec118810f0a16 0x104381402d89a6 0x100451b40658da6 0x10440b86e4819f) (w 0x3664d9853081af 0x149c06b88a50d99 0x4c213841f0b7e 0x3f645286d281af)) (q (w 0x140c1aa831f0905 0xbac15c856909ca 0x10043e287a90506 0x112c07e80690986) (w 0x16fc29e807d0ac6 0x18ac2f18013083e 0x35c29886210c22 0x1a2a07ec52700fa))) (q (q (w 0x9e407fc6d30d36 0x3f4099813d0ffa 0x35e2df80d70a4e 0x35430b81730ffd) (w 0x202c4af810301a2 0x100403485270dca 0x109c2df80d70e92 0x208436e40138026)) (q (w 0x105c3d040d78e1a 0x114c1b783dd06fa 0xe6c26e40fd88aa 0x167c02780fd022a) (w 0x5c04d85870b0a 0x13c19087c4809f 0x3c404c802b01ae 0x67c03e854901da))))))) (q (q (q (q (q (q (w 0x35e065825900da 0xa9c17d822f0c89 0x20ac36640fd85ae 0x50419080fd0d0a) (w 0x182406b81330272 0x18a42ea85ab0f22 0x1da4298862b0c42 0x16fc03e85490a4e)) (q (w 0x17e206bc5590026 0x19944d488a5034a 0x20c207ec5270026 0x42c0811b010a) (w 0x1b4066845508a6 0x1824310879104b2 0x41600b85310c52 0x13c3e585250ecd))) (q (q (w 0x1e442df819f0a92 0x3c431486090c42 0x1f4298862b0b56 0x4564d586808217) (w 0x23b408a869b120d 0x107c036810b0a7a 0x3c42ea802b020a 0x14c431585ab13d2)) (q (w 0x96429380fd0196 0x1f42df819f01ae 0x1994415866081fb 0x149c07e8143027a) (w 0x199206bc01301ae 0x199c2df8527038a 0xae417d40fd8026 0x48408688b30dfe)))) (q (q (q (w 0x13c34b82ab0296 0xf6421387810e2a 0x3b407880990056 0x17542d587910c12) (w 0x14c431586210c52 0x1f42a480fd0196 0x96403685bf033e 0x21ec0ee410581ae)) (q (w 0x130c226820900ce 0xbcc310410b8266 0x1f407e810d8a62 0x22cc15c81e2822b) (w 0x1c5434b865f0556 0x18ac2ea8115084e 0x3f409c81410a62 0x35c03e81050266))) (q (q (w 0x1204092867281fb 0xb04434856107ae 0x35c2df867b084e 0x14c431087ab0f22) (w 0x41603e801301fa 0xac43a487f90d75 0x13c34b85270dca 0x3c404c87810056)) (q (w 0x50c06589e9081e 0x16ac3c88609020a 0x18ac31086290baa 0x1b406b80fd0a62) (w 0x67c03e854904b2 0x23d4424404f8b7e 0x1fa206bc239055e 0xc4c33640fd8832))))) (q (q (q (q (w 0x19c4082c1750b42 0x16fc29386650a4a 0xb449141158026 0xb629386cd0b7e) (w 0x20a090c5270db5 0x111429080838016 0x26b427b81d504e6 0x222415c892b0aca)) (q (w 0x19d41418465079a 0x8744d487c50f96 0x14f408a801300fa 0xb402785270d96) (w 0x17a40f982368027 0x18ac2f1850903ee 0x18843c883030f56 0x14c4314860906de))) (q (q (w 0x104419941238852 0x14942a486d90f62 0x1a0417084e309ca 0x11541cc84c30246) (w 0x1eac21486cb08a6 0x18241b786d30a92 0x18843c883030c52 0x149c372807d0a62)) (q (w 0x13c2df801308b6 0xb429886210f56 0x1fb2009c07d022a 0x109c20f804f0a4e) (w 0x8ac37340138026 0x49406b8552824b 0x149417240d78a7a 0x49600989a90f96)))) (q (q (q (w 0x13c2df81c50dcd 0x195c409412b8026 0x17d4310413b854a 0x5d4473414b8a62) (w 0x20740c585250e12 0x64e09d829d1092 0x4ec0c988f7092d 0x4ae09585bf0026)) (q (w 0x2ec15887f905e9 0x1bf409186ed0d06 0x18843d5845b009e 0x4c092812b0a62) (w 0x48e08a807d0b7e 0xf3415c882f1091 0x1dec2a9413b8506 0x4ee09d886702de))) (q (q (w 0x4ac0a580c10246 0x4c08a85bf00fa 0x207c05686168247 0x1bf438a80770d9e) (w 0x12f441f40d781ae 0x4ec06d89f68257 0x35c09286fd00ee 0x16fc03e8123084e)) (q (w 0x4e0098115009e 0x1bc05580510c3d 0x1b9c34187b70c92 0x50c099804f0b7e) (w 0x45400981410272 0x146099889c809f 0xa7c09980670e05 0x16fc02886850c96)))))) (q (q (q (q (q (w 0x4c0a081390286 0xd4a009c04f022a 0x1a41df83130e56 0x179a027c2f10802) (w 0x126c2ac85490a4e 0x7a409040518026 0xf8a037c0510b7e 0x1b4c2138383081a)) (q (w 0x149c365890f0dca 0x11f401685bf00fa 0x211c0378a230026 0x1b2c1b586e480df) (w 0x1bc01680510a4e 0x1bc07480ef0242 0x154082402d80fa 0x21740b9887080a3))) (q (q (w 0x1a44af81030ffe 0x19c44ff80b50802 0x11f424c85bf00a2 0x1c22028c0130936) (w 0x714381406f838a 0x1bc0ba85a10626 0x4c24d80ab8b7e 0x1f2c4d482e481af)) (q (w 0x1dba06dc0130936 0x416065849b0fc2 0x1684189836b0e91 0x4c2df810502ea) (w 0xb406d805101ae 0x5d418985a081b7 0x11f406d80050dda 0x1601680130b7e)))) (q (q (q (w 0x27f2032c0650cd9 0x71438540db816a 0xb429280aa820b 0x176c40c82ea8157) (w 0x1541ac411580fa 0x36c07b41218ce6 0x4840df85bf0b2e 0x486002802d0b7e)) (q (w 0x1eb2091c7cb06b1 0x48c3bb8125884e 0x452091c0cb00fa 0x14f42e882b911a2) (w 0x4960658124822b 0x49429281bf0edd 0x16fc03e8123022a 0x14940df86f2822b))) (q (q (w 0x2ac09081150dea 0x1601685bf000a 0xb611884610961 0x1c3a055c9f30025) (w 0xb404b84a50742 0xb6189840107c6 0xb404bc10b0ccd 0x150418984730a36)) (q (w 0x2ac26980130932 0x1a2a016c5bf0266 0x1912085c703146a 0x43e0878a35076a) (w 0x192c11983b50ded 0x5040858313021e 0x2ac269802d0272 0x4c24c85bf07a6))))) (q (q (q (q (w 0x35c082402d8266 0xb600285bf005a 0x91403280db012d 0x8c443582fe80cb) (w 0x248c0278467143e 0x874099849907a6 0x16fc009800500ca 0x1ba027c02d00fa)) (q (w 0x3a407781bf0a4a 0x16fc03e802d009e 0xd5401c89b4805b 0x100403483b5111a) (w 0x12644ff89fb0caa 0x1cc2548540809f 0x13c09e8a230b7e 0x140998143028a))) (q (q (w 0xb41e985bf0026 0x14402a867280cb 0x16fc1e9804f00ca 0x5140a181330026) (w 0x1fda027c005005a 0x13cc406831f0bee 0x1a042138833039e 0x118c0b885270dca)) (q (w 0x16fc49181b309a6 0x1f409e80130932 0x13c002802d143a 0x91406d80fe80a3) (w 0x13c02881bf01ee 0x16fc0168143027a 0x86c50d4005800a 0x25cc4af402d87de)))) (q (q (q (w 0x13e03b818b0322 0x1dc027828104d1 0x248c292804f8472 0x99a028c0050b7e) (w 0x15629382d90d42 0x16242aa8099048d 0x15423940658a2a 0x1504189872508d6)) (q (w 0x134c00280130932 0x1444fa85bf00a2 0x1400984990b7e 0x4e0b08496800b) (w 0x248c38182a50b99 0x4cc0c040518126 0x59c1d284f90396 0x17ea02ac33d016a))) (q (q (w 0x7341608691026e 0x10c435e82f50a62 0x154496866d0506 0x1f4298862b0bc6) (w 0x19f4049869b000a 0x14449183ef1246 0x15600280f480a3 0x153439083c50a41)) (q (w 0xec41fc89dd0a22 0x149418086c280e7 0x1cc0fe866b00ef 0xfbc49683790496) (w 0x248c02a83f90762 0x14623283d300a2 0x16ba009c01300a9 0x14c4460843b083e)))))))) (q (q (q (q (q (q (q (w 0x1f400980f705ea 0x14bc02884c50cfa 0xb042fd401380aa 0xbd433e807d0bfe) (w 0xc34099892d0506 0x14426280131246 0xdca009c0550a5e 0xaa40ac847912e2)) (q (w 0x14fc28a8557143e 0x4c269854f0a2e 0xa9438140518126 0x22ec2ab805100e7) (w 0x4c269854f0a2e 0x132446240518126 0xe4c22f8373075e 0xba43fb820b083e))) (q (q (w 0x4cc2f185990f56 0x14c42fd862b0c42 0x155c141807d0582 0x134c2a785170a7e) (w 0x22ec34e84cf143a 0x4c269854f0a2e 0xe4a04bc0510126 0xba42fd820b0266)) (q (w 0x14c431585e30582 0x4c411083730dda 0x22ec34e8051012e 0x153c14185170a7e) (w 0x4c26980930aae 0x149c14c401380fa 0x11e418c8373074a 0x145440484d30552)))) (q (q (q (w 0x1c0c4dc853f0a2e 0x125a028c0931246 0x4c02886b10a0a 0x25c0398808812f) (w 0x84c328405180a2 0x25c4099815705de 0x2024141807d06e6 0x11e2039c9b90a7e)) (q (w 0x145c35e807303ca 0x134c40489b90a2a 0x14c431585e31246 0x14434e809300fa) (w 0x13e40fc850e812f 0x17b41f782d9131e 0xdcc1d280730d62 0x145c29f82210636))) (q (q (w 0x165c26988091372 0x25c298862b0bc6 0x4c03e869d00a2 0x12e44ab40138126) (w 0x4a2028c4d30626 0x14403b807387f2 0x24c00983f90762 0x2cc13f401387a6)) (q (w 0xd5c01a834c80a3 0x149403786d8806b 0x152037c0130a4e 0x157203bc0f70432) (w 0x32c160848b04c2 0x18843d5862b0baa 0xe841d5800a8127 0x2ae1cb8054812f))))) (q (q (q (q (w 0x1cc1d8839f0d85 0x13c49040d787f2 0x2ac04985250de6 0x1dc009807d0a62) (w 0x35c4ff404f80de 0x14027875b0936 0x13c0888012809f 0x4e009811106b2)) (q (w 0xde2027c07d02bd 0x14942f7406f87f2 0x2f40798043120a 0x16ac0378099015a) (w 0x4cc03b85310c56 0x248c009807d061a 0x1de02a859707f2 0x24e25a83b10059))) (q (q (w 0xfbc01683a509d9 0x4c1e986b1095e 0x1dc016c92300aa 0x4c49180770126) (w 0xb4368407780aa 0xc1c479402d80ee 0x101c2e980a701f2 0x87441183f9061a)) (q (w 0x4c02a802d00fa 0x12541978700814f 0x13cc037851103f2 0x24c24c83b107de) (w 0x1540168077014e 0x14027402d8026 0x80c4b440058026 0x212423184a309a6)))) (q (q (q (w 0x2024002802d0026 0x11745048005805a 0xc8c3c740138da6 0x1e8a016c0c9008a) (w 0x10b2022c4270272 0x11541b7839d06fe 0x11402588390846 0xdac37685190182)) (q (w 0x154405b8749084e 0x127438b874100fa 0x1a2c09c86bd0e7a 0x1d144fc866d0d36) (w 0x1cfc009873b000a 0x11600287448027 0x11445180131142 0x13e05e88dc8027))) (q (q (w 0xcda02ac4f111fd 0x13fc1ca406f86e6 0x1de0e4835b0756 0x1461e880510791) (w 0x1d843b683f30e8d 0x29e14a821e8127 0x2ae455885710da 0xd7a05bc1ff0c39)) (q (w 0x1c12064c4590762 0xfc13640d7800a 0x32621780c881b7 0x3de03e856f0f05) (w 0x37e07380df0609 0x5e078801701d9 0x3e63d9803f0fb1 0x96a082c0bb13b1)))))) (q (q (q (q (q (w 0x4fc31e410b83e2 0x446429898a821f 0xaca08ac0050da9 0xb042ae412189a6) (w 0x4961c3833a8247 0x22c2017c02f0a61 0x26641e74129827e 0x8e429041318836)) (q (w 0x4fe1fe83d08277 0x3621e81530019 0x19e20a5c1910371 0xec46341538a46) (w 0x152a01dc23911d2 0x51431e41578c66 0x57e24e8380828b 0x1520b0c5010f09))) (q (q (w 0x226400940558662 0x5c6221807e82cf 0x3b20c0c5230f0d 0x64e09c82d107ce) (w 0x66a0d2c2750e91 0x69435d419b938a 0xef44d341a582c2 0xcbc02983508367)) (q (w 0x140c041b9876a 0x5860b081a50eae 0xdca03fc42f00fd 0x8c40dd41a58886) (w 0x2be057813e837f 0x41c1e5801d1239 0x760ad80af1382 0x752057c31907a1)))) (q (q (q (w 0x10dc0b3413f840e 0x14440f5813e82b7 0x1b8209fc2710a26 0x135440d41679362) (w 0x72607283e8838b 0x206a06cc0d908ad 0x9d408a41cb89ae 0x26f208ac9b10dc2)) (q (w 0x8d43ae41cd80c2 0x1b8408a892283c7 0x128c02a41159362 0x1b8c291816680ab) (w 0x240208ac6d3022a 0xb041e640b38166 0x10cc29841678ae6 0x1ca431541e58ae6))) (q (q (w 0x7840fd41e98a62 0xcbc3bf41e184e2 0x129c23189ca83e3 0x7541e1884083e7) (w 0x13544ca816d0356 0x7c418b860b0472 0x7ce0f984a708c6 0x148413b80ad0b75)) (q (w 0x7de11c8463077a 0x118c0cb89cb03a9 0x23c134419783ee 0x952047c1970472) (w 0x268c0bc847503d6 0x118c0fb8197011e 0x148c31a408f8472 0x3a0f5c60b032f))))) (q (q (q (q (w 0x14841dd837310b6 0xce401e826d04f6 0x272c0ea8239091a 0x7de278846302da) (w 0x7ae0cc817b03d5 0x7ee23b88830609 0x7ec269853503d5 0x23c0fb84930332)) (q (w 0x7ec4b6847308c6 0x118c0fb84930332 0x5ec0fd41eb811e 0x12442478199060e) (w 0x65a0fbc08f08c6 0x11cc26981f30a6a 0x7ac0f883170626 0x65e047846303ee))) (q (q (w 0x7ae0cb80e51269 0x23c0fd817b0be1 0x1dfa047c1eb08c6 0x118c0cb808f066a) (w 0xabc12a408f8946 0x15140da419782f2 0x7ae0bc84e0836b 0x7c616388530b91)) (q (w 0x72a0f9c52b0f05 0xfec2c341cb8626 0x12b40dc41f78092 0x7c616681f08373) (w 0x3ba0fdc57707bd 0x78409f40ef80fa 0x6d628a81b4827f 0x42a0fec0cb07ed)))) (q (q (q (w 0xc440e2410b858a 0x1db425086c8838b 0x1bb404786d283ff 0x50c06589ba8407) (w 0x82e48488ce840f 0x1b22108c4351235 0x7140d54219800a 0x26bc3a3421d8a86)) (q (w 0x8861dd88ba843f 0x2512111c5270dc5 0x18843c3853112fa 0x13943c9841f084e) (w 0x58e0b1825f0982 0x6ea0dfc1bf1289 0x159c3c3422b8dfe 0xf6415c841f084e))) (q (q (w 0x18842ea879104ba 0x14540df85310c56 0x1b240ba84bd0256 0x1b8c0b18183030a) (w 0x4ae3b085271232 0x1360ba804d0455 0x1b8a0b1c1410cb9 0x6fe293891902ea)) (q (w 0x246437184bb0099 0x5d40de422b8a4e 0x6143b687470d92 0x175438c81830a4a) (w 0x17ca0dec5310c56 0xc7c0de8775036a 0x73c1ed8183083e 0x414d8719019a))))))) (q (q (q (q (q (q (w 0xa2414686e30d2a 0x1c4c065873103ae 0x18843c8862b0baa 0x2740e340018a62) (w 0x42e0858d0d12 0xafc15c87310efa 0x1d1a000c7130576 0x1c640d081890256)) (q (w 0x17042de858d0b62 0x417782bb057e 0x3c402185d50056 0x7943c385ab002e) (w 0x1cc406581e9005e 0x18ac2f1844f0efa 0x1c4c4a281430a62 0x5240338746819b))) (q (q (w 0x27434a86e30536 0x1b2432e85810136 0x3340eb820f07e2 0x10c015800105de) (w 0x17542d580f1002e 0xbc3c3862b0bc6 0x50c0f2853103d2 0x32c3988713128a)) (q (w 0x1b8c0bd89188003 0x19e20087468057 0x51432e814f020e 0x1b2401582570506) (w 0x18ac2f182e7128a 0x512015c0b1048a 0x16c465865d0506 0xb9c4a286c90056)))) (q (q (q (w 0x1052015c62b0bc6 0x16e2d185ab0c1a 0x13aa04ec1770385 0x11142b3406180c2) (w 0xadc48c40b18a86 0x10602089f90f06 0x22d2066c9f90f05 0x41c35680b30a3e)) (q (w 0xef405680028167 0x2e402e860b02fa 0x7fc18981b90396 0x1b2424f87750e8e) (w 0xc4c38089c680bb 0x5160118002820f 0x6ac1dd810702fa 0x6e402e8351064e))) (q (q (w 0x2e418981cb038a 0x127c3ba81ff0932 0x1763648747076a 0x182c1dd80231475) (w 0xd4c1d0832f0356 0x10041df806106ae 0x5260e283130172 0x6ac1dd81450171)) (q (w 0x15920a2c1c50742 0xae41c78787043a 0x1bec25983b70b46 0x5040a2817d011e) (w 0xec41d085030ec2 0xc4c40d81cb0172 0x19e402e865d0096 0x1b2424f87750292))))) (q (q (q (q (w 0x51624c81ff0e8e 0x111431288850485 0xeec0be89e30012 0x13bc10e81ab020e) (w 0x118c27d80f90f66 0x1dd40e281cb0172 0x7fc3a386c9093e 0x101425940098932)) (q (w 0x151c1dd89e281f3 0x26540ea81ab047e 0x7140e5846302da 0x2407c878682db) (w 0x52433c805d0cba 0x127c3ba816d0df6 0x12640ff87470d92 0xfe434381aa8013))) (q (q (w 0x51400487610442 0x7fc24c8313038a 0x1b2424f87750e8e 0x24d40b6819a8013) (w 0x126402ec32b08c6 0x1dd40ff80090eaa 0x263a386c9093e 0x10c2cd85b30359)) (q (w 0xddc1d0818306a2 0x15cc1c789ec81f3 0x3e40d582210ec2 0x7140b586790196) (w 0x1d5405c83130292 0x1e1c0b686fb00ba 0x17600486c90f66 0x7140d581070445)))) (q (q (q (w 0x17602e8327065e 0x281207cc8a710cd 0x2bc48c41078776 0x22843c183fd016a) (w 0x181c006896c815f 0x41c05781ab003a 0xff405a83d10cc6 0x363b08a050a3e)) (q (w 0x7605a80b30201 0x40c067801900c1 0x25140664061816a 0xac29840af801a) (w 0x2bc4fc87830012 0x3405a86ad0082 0x740a88713028e 0x340308746801b))) (q (q (w 0xc640f5400d80ce 0x145445781ab003b 0x1f744ac80950162 0x30c017402b8f0e) (w 0x178c051858d0d12 0x14c431585ab0092 0x11c10a402f826e 0x163434485c312ce)) (q (w 0x213c085814d0b16 0x31c06185e30baa 0x7943158285051a 0x1060a1853102ce) (w 0x102023c1bf107d 0x794063857f005e 0x172017c25900da 0x109c08440418a46)))))) (q (q (q (q (q (w 0x19e143809080c3 0x105204ac8df10c1 0x2be2ed85e10c12 0x1fa2059c2c1023d) (w 0x18c04e40c38842 0x2760f6837a80c7 0x1332063c1af0c41 0x29c17e40cd8722)) (q (w 0x149c08a40a785f2 0x41e3e583c0819f 0x45415288090781 0x1d52084c1b70a4e) (w 0x15d42bd8757020e 0x452083c1090e0a 0x20444a74109854a 0x8aa085c8530222))) (q (q (w 0x1448c4111800a 0x4b4056830a828b 0x1d1c25e804700c6 0x1410b818d028a) (w 0x247c3a340478222 0x11c08581450066 0xd3a023c111000a 0x18e1fc82210752)) (q (w 0x108c1b7861303a5 0x189c025860908aa 0x4e429889670c52 0x18c3b08573084e) (w 0x1df40bc874711de 0x244bf86950e62 0x3e400686790d92 0xec3c385bb0132)))) (q (q (q (w 0x6643ba8033007e 0x204411c89270c16 0x1d0a01dc91910a6 0xec01fc6fb0f32) (w 0x1bec11c8853124e 0x2464027803e8077 0xbf201fc6fb0472 0x18e17385730f6a)) (q (w 0x6b44a080430125 0x18ac31085b90f22 0x18e29280630a62 0x14c42b987370ec1) (w 0x3ac0d685b50c4e 0x1dc2031c16b00c6 0x246402780630f32 0x3433c803f0306))) (q (q (w 0x1bec11c809904a6 0x7e0aa801e80c7 0x7e403140938f32 0x2437d82cd007e) (w 0x1ea031c03b0d92 0x197400c815507f2 0x19e4364804b0e8e 0x4cc05b407b801a)) (q (w 0x6b42db85a901e6 0x1e6403d40b78306 0x1ee02182cd0c16 0x12c03d801f0cb9) (w 0x1b240b580b70086 0x654004800d0cf2 0x253a00fc1f90402 0x24c474407b815a))))) (q (q (q (q (w 0x10c0fc8201003e 0x5ac05b804b0cba 0x8e40ca807b04a6 0x1b2400686790012) (w 0x1bec01d803f00c6 0x87c3c1401f87a6 0x1d8200fc01f0077 0x94c0468027112a)) (q (w 0x39c4aa807b009e 0x1d5411c800d0cf2 0xd9c1f58760807f 0x16440f8807b011a) (w 0xee401f878d04d2 0x1bec11c801f0eaa 0x7e00686790d92 0x77a01fc3ed0e8d))) (q (q (w 0x1d1a031c0cb0f2e 0x1d54031876107f2 0x2640068679007e 0xb2201fc0bb0d2a) (w 0x197403c83b31192 0x1aac09a80430e8e 0x18c3b087970f36 0x1d82031c2b90196)) (q (w 0x3b409c874700e2 0x93c0bc891680e3 0x1e616982c910a6 0x232038c79700e1) (w 0x5c43b0800f003a 0x3041c682c90872 0x26401f811d00e2 0xf4c15c800d0cf2)))) (q (q (q (w 0x1d8421c8892803b 0x214c12b8179011a 0x3433c82d30592 0x7600e80e307a6) (w 0x95c04681790591 0x1a5408280bb0ec2 0x19e41e9801d070a 0x5e412b401d801a)) (q (w 0xfe16982c910a6 0x26405d80630d29 0x743aa8919007e 0x246200ec00d0cf2) (w 0x147c00e807b007e 0x7c36480790a3a 0x246418d882c803b 0xfe28f823d0c16))) (q (q (w 0x1dd202ec4a700b9 0x1d54065805d0256 0x19e400c83f91102 0x182c3a38009001a) (w 0x1ec00f803f009e 0x10e408e40199232 0xfe1dc801907d6 0xc4c2d586090325)) (q (w 0x18ac314832d07da 0xac2b985310e8e 0x23404c80bb0d2a 0x3433c83d30ec2) (w 0xac44087468057 0xf4c01f8761011a 0x2400686790d92 0x4aa00cc019003a))))))))) (q (q (q (q (q (q (q (q (w 0x246200ec7470196 0x1d1c00e877500ba 0x7600686790012 0x113c17387b50155) (w 0x7c00c8755003a 0x118c25189ca8033 0xae00c803a803b 0xee46b86b904ad)) (q (w 0xfe2bb81430121 0x181a027c57d040d 0x15c4df405d8472 0x97c3ca84b280af) (w 0x109c4dd40638196 0x1cf4009899280e3 0x1e64d78899086e 0x1e44d788250e71))) (q (q (w 0x246025896680f3 0x132049c3290699 0x148c3a3404d91c2 0x38e4bf8114816f) (w 0x33e05b826f019d 0x62026c04d11ed 0x246200cc755008e 0x96400f84c3009a)) (q (w 0x7e08a80cf0a46 0x7a023c00d0cf1 0x7e293811504de 0x1d3a026c36f074d) (w 0x143a540cf800a 0x3ce002874c81d7 0x7da07cc7d307b9 0x23408a41058d66)))) (q (q (q (w 0x152c0ed82ee811b 0x16942d486330bc2 0xaec033410b851e 0x4460ba803a80cf) (w 0xeec4f182490aa9 0x50c038412b8a7e 0x105c4dd40718196 0x464076412d8842)) (q (w 0x4664bc845281db 0x452099c4390e99 0x148c10c41358546 0x4c408a41498d7e) (w 0x53649381148263 0x5561e584690811 0x1e436382750b95 0x1e436381498292))) (q (q (w 0x1004189805082cf 0x2ee05d811480a3 0x5b626983731035 0x4520b8c0790d8d) (w 0x31c29841778f1a 0x5bc08a40c7830a 0x5f6127811482df 0x4520c4c2530229)) (q (w 0xa8408a418d84a2 0x2d605a81148327 0x4520ccc2550229 0x91405f419b84ae) (w 0x2960528114817f 0x452056c0ad0229 0x5cc08a40bd817a 0x68611c811482e7))))) (q (q (q (q (w 0x4520dac23b0229 0x5e408a417582ea 0x5ee0bd811482f3 0x4520dcc24d0229) (w 0xabc08a41bd8562 0x7163e38114837f 0x4520e3c8670229 0x21bc08a41cb9096)) (q (w 0x74e4248114839f 0x4520ebc88b0229 0x236408a41db91c6 0x7964a1811483bf) (w 0x452054c0a90229 0x1ebc08a41e993ce 0x7b647c811483d7 0x4520ffc9b70229))) (q (q (w 0x21c08a42078452 0x85e122827e810f 0x45210cc99f0229 0xd0c08a421d8d62) (w 0x88634d8114843f 0x452111c3f50229 0x247c08a42298ef6 0x61e0c381148457)) (q (w 0x452116c8350229 0x23dc08a422f8536 0x8de3ed81148467 0x45211cc3170229) (w 0x914077423b84c6 0x2ae055811481df 0x45209dc13b0229 0x204408a41b38366)))) (q (q (q (w 0x23e0478114847b 0x4520f8c1f10229 0x3408a4197832e 0x17602e8114801b) (w 0x452023c0470229 0x6408a40a7814e 0xee01d81148033 0x452070c0e10229)) (q (w 0x9bc08a407b80f6 0x4460888114847f 0x452015c02b0229 0x4ac08a401d803a) (w 0x1461228050822b 0x6ea095c1df08ed 0x64411988d303c2 0x27320ddc4bb02ea))) (q (q (w 0x46c09485e500b6 0x106420b8137051a 0x1e442d381048237 0x14ea082c5db0bbe) (w 0x17ac082811f08de 0x109c2bb813d0bd2 0x312094c419082e 0x16f41fd85870d12)) (q (w 0x68c02482bd0a76 0x2bc02d811f08de 0x109c2bb813d0252 0x108c1b786a88093) (w 0x16ac02d87ab0c1a 0x15dc0d1846f0b46 0x26e04d80c480b7 0xe7415c815f132d)))))) (q (q (q (q (q (w 0x1dac141810f023e 0x1cb43bc87cb0f8a 0x11541b7841700fa 0x163c3c1807d08a6) (w 0x16c308860d0f0a 0x4140fb85a30b56 0x16e04d872d0ef2 0xf64062c0c102ed)) (q (w 0xb8c2c786030f22 0x13e295804f0df2 0xaa082c4390875 0x1fc1b9410f8a4e) (w 0xee41f58337071a 0x135425c847280ff 0x5d423d411f8622 0x27e43a94129897a))) (q (q (w 0x2d413e8738826f 0x4f42008738827b 0x2ae0ac80aa827b 0x1baa0acc3c10ea5) (w 0x57e1df81cd0802 0x20a028c4b900a1 0x1f9c1a98375070e 0x146c2008313097a)) (q (w 0x57c1df81cd0776 0x1461a2820700a2 0x2fa0afc7c103e5 0xf4428d83bd1426) (w 0x12e402883130792 0x1644cd800e817f 0xeec10b8309023e 0xf242ce82930a36)))) (q (q (q (w 0x2fe05f84b90626 0x24e00783a10125 0xc4c05f81b30569 0x24c1d5803482ef) (w 0x8e428d81ea806b 0xc4c01a81768127 0xd625c80bf0126 0x364049c5230011)) (q (w 0x36629186fa817f 0x5de3b0856d0ec5 0x5dc2b985790f0d 0x24e049896682ef) (w 0x58438882cb0ad1 0x12c3c580f70afa 0x1b1c3a981390cee 0x19dc3c1875f0cb6))) (q (q (w 0x129401a41b38d26 0xac4a240358626 0x2fc293802b8af2 0xeec05d8002817f) (w 0x736028862f0412 0x7340a085230cb9 0x271a05fc0bf0a4e 0x50432282050176)) (q (w 0x149c18981cd0272 0x7361da83ab0742 0x440d583090261 0xe841d58097001e) (w 0x19fc0258092812f 0x24436440938cc2 0x24c20d80470012 0x271c04c80bb1006))))) (q (q (q (q (w 0x734293802b012e 0xe640288313017e 0xae1d083ab076a 0x504001809912cd) (w 0x194c24f851b0096 0x11cc083866f0d7e 0xac2698005019e 0xfb425c80510626)) (q (w 0x102015c3b5006a 0xc4c015881b09a6 0x58c33c402b8972 0x19bc0a086528083) (w 0x4a2020c041000a 0xc4c26980918a4e 0x44c50081d48127 0x1e1c2a188f10826))) (q (q (w 0x24c3aa81ab084e 0xeac1cc8455083e 0xc4c015846b0742 0xfb41da85230082) (w 0x22ba04bc051006a 0xfe40bb8945088a 0xc4c015846b006a 0x148c1d583a10356)) (q (w 0x1bec0dd807a817f 0x149c11680990f36 0x2fc04b860d0b56 0xac18987550cf2) (w 0xfb41da85230082 0xac0498051006a 0xef41dd80828057 0xfb407580fa8083)))) (q (q (q (w 0xe84020802b0127 0xae01a83f90756 0x24e01a83f90125 0xd44019803104d9) (w 0xce01e80da8063 0xf626b817908f5 0x15cc29180090219 0x24c0a9842709a6)) (q (w 0x6da04bc05109a6 0x2fe01a83ed09a6 0xd41f68097036d 0x64389409789a6) (w 0x149c0c3877506d6 0x25c05f85230cf2 0xfb4028831309a6 0x24404bc093006a))) (q (q (w 0x25ec24340918626 0x18842dc8611035a 0x127c0c285310c56 0x31a05fc6bf0e9e) (w 0x148c3ba40c7893e 0x140b38573018e 0x24405f800502a6 0x25c40d847b02d6)) (q (w 0x12e402883130ae6 0x24c015803507da 0x2408780008123 0x24c02881530a46) (w 0x1f2c0db4001800a 0xd41f680910eae 0x2352000c0010013 0x149c088409389ea))))))) (q (q (q (q (q (q (w 0x12e40158035027e 0x2152049c0930002 0x23c402f80930162 0x17e189800108d6) (w 0x17c049c52702e9 0x1404881810002 0x24c41f40098012 0x600480010972)) (q (w 0xfb4377800501b1 0x1c4a000c0350002 0xcc01840098a46 0x17e08d80488063) (w 0xc24049c2d90061 0x16240018239077a 0xc4c25c803d0056 0x25e00085270342))) (q (q (w 0x12e401e802b0125 0x149c00081a10626 0x604b852700f6 0x1f0423981b913dd) (w 0x149c25c831309a6 0x148c000402b812e 0xf404940018056 0x12e441f851d0626)) (q (w 0x18447887848057 0x1ec164871080f7 0xf41fc875f00f7 0x1d4c37c83130972) (w 0x43df83ed07fe 0x1641154097806a 0x22c0ae809c80b3 0x14c1a880390112)))) (q (q (q (w 0x614031865b046a 0x1d7c3df80590d8e 0x11ec1f6875307f2 0x2e43b984b90626) (w 0xd41ff86f9000e 0x106c0ab40078002 0xa0c4f486930b4a 0x4ac01d80990176)) (q (w 0x1eec2be847b09a2 0xac37c80cb000e 0x1d4c1fc875f0f7e 0xd41f683ff0002) (w 0x1622003c4b90626 0x384015c635015a 0xd41ff8001000e 0x12e441f851b0626))) (q (q (w 0x16ac25986c6800f 0x1154388860d00b2 0x1e1407b842700c2 0x1be401580970aca) (w 0xe6428a83ed0ea6 0x196c0a0847b0a06 0xffc000875f0f7e 0x1c1da80e107f2)) (q (w 0xc4c25c883f0a36 0x314078403b806a 0x16ac3d5855f0572 0x109c22a860d0c06) (w 0x14e3df804b0282 0x1b1a02cc2db0ac9 0xac07b814b00a6 0x38401d80590f0a))))) (q (q (q (q (w 0xd2c28385030cb6 0x146c0038399076a 0x1d7c41f847b0a2a 0xffc000875307f2) (w 0x12e401e803507da 0xc4c01540078626 0x41ff800702f6 0x65443b402b806a)) (q (w 0x6a201dc1a10446 0x1eec10981b108fe 0xb642ad802b0076 0x183430185b90f56) (w 0xf407b842708aa 0x1dcc0b583130972 0xe641f68753011e 0x12c1fc875f0282))) (q (q (w 0x5d436383b50cb6 0x43df83ff000e 0x1f7c475402b806a 0x12e401e802b0f0a) (w 0xffc00083ab0626 0x102c09d402b806a 0x2ec349841b0366 0xc3af85490132)) (q (w 0x10401584730a06 0xed41d583a11306 0x41fc80510732 0xf401a83ed07fe) (w 0x1c0ba83130972 0xc412086348057 0x75a01dc1a105b2 0x114c21387851292)))) (q (q (q (w 0x12e401e83ed0ea6 0x1efc0a1817b0626 0xfe41ff80010ebe 0xec349404b806a) (w 0x1814319854b0522 0xac23984d10096 0x12e401e800702f6 0x43af857d0626)) (q (w 0xee01a83f907fe 0xc1de80930c69 0xec20d86930176 0xac0d083f90ebe) (w 0xf4003817b07fe 0xc4c25c80350002 0xd4411e89868077 0x30418f828304d6))) (q (q (w 0x18cc4dd887d0a96 0x3dc21384e90c0a 0x1442025c41b0272 0x12c3c280951152) (w 0x1c4407181f10d26 0xc4c23984d10076 0xfe43af87bf0972 0x684003817b02ea)) (q (w 0xfb40008753011e 0xee015803507fe 0x25413289db0a19 0x68404783130062) (w 0x5d4015803b08da 0xf416c84b9000e 0x1efa015c3130972 0x1f7c2b5403180f6)))))) (q (q (q (q (q (w 0xc27b811f0a2e 0x1a4c05d822f0b12 0x12e401e80310836 0x1be403087850626) (w 0x1d7c1f687530056 0xd41ff87bf07f2 0x47c11b403b8002 0x12e401e822f09ee)) (q (w 0x1be403087850626 0x1efc1f687530056 0xd41ff83f90ebe 0xc4c05d85890002) (w 0x152c1b884568097 0xafc319860d0e3e 0x21d42d285ab0216 0x14e0a1857d01e2))) (q (q (w 0x69c30a85e3112d 0xd4418f831d0912 0x13940c280530086 0x1cb423187510ee6) (w 0x50c1b680670ef2 0x1843c280cb0afa 0x1a942c640538522 0x28c2eb801707aa)) (q (w 0x18c42f185ab0f22 0x11cc268854b0c6e 0xa4420f842500a6 0xec0258693009e) (w 0x15f40a180610f0a 0x1efc06587790e5a 0x1c0ba86c70062 0x12e401e802b0df2)))) (q (q (q (w 0x1d7c1f687530626 0xd41ff800107f2 0x109c4578784802f 0xc4c25c803d083e) (w 0xfe43af83ed0ea6 0xee01a83ff0002 0xc7c025c5ab13e1 0x13e22980f90c1a)) (q (w 0xcfc01c809d0111 0xd444ad851301a6 0x3c432d8043046a 0xe63a980cb0966) (w 0x60c0c287d90ee5 0x1e1401c85a3035e 0x4e420d804f01ee 0x1d4c06584b9022e))) (q (q (w 0x17f4194804a8073 0x47c1ec86350106 0xc2c489c7077a 0xe434980bb0196) (w 0x5c388803b02f6 0xac37c83130972 0x1d4c00381750d8e 0x1efc1fc875f07da)) (q (w 0x10e01a83ff0002 0x10c0a081e30cb5 0xec01c8693026a 0x1efc0bd80170e22) (w 0x1c0ba86c70062 0x12e401e802b0df2 0x1d7c1f687530626 0xd41ff800107f2))))) (q (q (q (q (w 0xec2be87ba802f 0x5041cc845108ae 0x196c43185ab0c1a 0x5d43638017076a) (w 0xac37c80cb000e 0xffc3af83ed0ea6 0xd400087bf07f2 0xc05d8692800f)) (q (w 0xe8402080070836 0x43af80170756 0x1e01a83f907fe 0x146c00181b90aa9) (w 0x134c3e084730a2a 0x12e418980070f06 0xe01a83ff0002 0xae413340078a56))) (q (q (w 0x177437c894905d6 0x171c1b587890046 0x1dcc3c285150b12 0x1f43e5847300ca) (w 0x1c3c184d301de 0x14418987bb0286 0xfe43af87bf0972 0xfb41ff80010ea6)) (q (w 0x1e0b58003006a 0x1c0f987eb0649 0xffc00084b90626 0xc4c0af8003006a) (w 0x401a83ff0006 0xe08488088003 0x1af2003c1150241 0x4a00bc1710292)))) (q (q (q (w 0x4e4d78533096e 0xb7a011c4170185 0x5a015c0e7032a 0x15dc0594031886e) (w 0xe60e18016806b 0x5a01dc231002d 0x6d4414403d82ea 0x66c11d82ff05f2)) (q (w 0xb24053404182a2 0x1060a880410326 0x1d8c37880910e75 0x10605a80408087) (w 0x1bba025c523008d 0x14a42f7404f800a 0x1c741ff815a80a7 0xd741b18369000a))) (q (q (w 0x10dc00940598c16 0x182c002871d00b2 0x4e1b1836906ba 0x4c30c862310fd) (w 0xda41b18309060a 0x130c00b401386ba 0x186008808280b3 0x1c2031c57301ed)) (q (w 0xb0401f40658aee 0x19e1138016807f 0x5a038c16f002d 0x12bc00b407b8976) (w 0x22e10d80168107 0x5a034c069002d 0x62c00b408f82e6 0x24e0c780168123)))))))) (q (q (q (q (q (q (w 0x5a04ac191002d 0x67c0ce40178382 0x2660cf817e812f 0x16a035c19f00d5) (w 0xf423b405b8286 0x2264029409d80f6 0x4c29186350026 0x14e1b780808027)) (q (w 0x62040c0011231 0x43a340198a4e 0xe603380388147 0x4a033c0050cf1) (w 0x1d62053c0d501a2 0x149c08485251012 0x149c0f440b181f6 0x1d843b180eb0167))) (q (q (w 0x2c4383857b0aea 0x1f405981068163 0x1494051876c8167 0x2c405985790173) (w 0x4244b1817c8167 0x15cc0598160817f 0x24c4b440b18162 0x10e41c440b38106)) (q (w 0xee41088373004a 0xfac0648337020a 0x96058807d020e 0x1f603d803d08f5) (w 0x24012857b0e8d 0x260128081004a 0x44007800b0025 0x2405580b08017)))) (q (q (q (w 0x1c40e340098a4e 0x1c401c400f837e 0x22c04980168023 0x80404b40178106) (w 0xe60da8864804b 0x1d1a012c0370049 0x87c1f040378142 0xdc1dc83ed023a)) (q (w 0x12a01bc5230a4e 0x112401b404b8a4e 0x1640348842806f 0x1d1c26986a28103) (w 0x2822045c49913fe 0x2a049c7450002 0x111c0d240a18886 0x324108800a8157))) (q (q (w 0x43a240b18712 0x10bc21a806e8183 0x147c012826c80df 0x2c2012c0cd0392) (w 0x4ba037c3eb00de 0x114a061c0e5004a 0x26bc39d404d809a 0x1d24000876e818b)) (q (w 0x14b444c83e48193 0x1fa049c5270126 0x1fe19b891301be 0x1d82058c3eb0161) (w 0x13c37d40cd800a 0x33e06b8712809f 0x1d32068c05502d9 0x254a069c76f006e))))) (q (q (q (q (w 0x1fc39e40d585b2 0x1439c407f8dda 0x28622380a081af 0x36639c80370e91) (w 0x21a06dc47f0245 0x1409e40878126 0x360498087001a 0x21e04981bd0aa9)) (q (w 0x3402887bd101d 0x7540498038801b 0x154059809d06e6 0x760498463003a) (w 0xe600680010cd9 0x1e4c3d580db04b5 0x22c14180350bb6 0x2600482c1005e))) (q (q (w 0x1a2c00480bf0e05 0x10c39f8515010e 0x134c03d801d055a 0xdc01c803d00de) (w 0x28c00280d904b2 0x2604980010e82 0x1bb404980df03b5 0x145418d855503a6)) (q (w 0x134c03d82ad00fa 0x240498001007a 0x406b40098146 0x662004c0a30012) (w 0x2ec0de81e50a3e 0x1c068401d8126 0x3fa003c09309a6 0xbe0498741005e)))) (q (q (q (w 0x233401780030e05 0x40648043000e 0x96401b846700de 0x2405180390126) (w 0x8404481648007 0x1ac04b80a903f2 0x9401981250026 0xc6c05581c90186)) (q (w 0x35416c80e50772 0x65c4b580930342 0x472003c0930342 0x4c1dc83c70156) (w 0x8604980ad017a 0x82c2aa81790451 0x4c01581d30042 0x39400380ad017a))) (q (q (w 0x1bb40d084d3003e 0x4101846700fe 0x28c0048003001a 0x1e9404340038126) (w 0x406b80a2800f 0x24c05f40018006 0x600080c08007 0x1de402d80230bd5)) (q (w 0x2621381430e5a 0x1e04980bb000d 0x1bb2000c8990001 0x3639f873b06d6) (w 0x226406085230001 0x8604981888003 0x662011c0930319 0x24c05d40258126)))))) (q (q (q (q (q (w 0xbe04980a48057 0x2f2019c0930159 0x24c0d040358126 0xf604981b48073) (w 0x6f2021c0930211 0x24c0e240518126 0x1ae049880680ab 0x72a037c093038d)) (q (w 0x24c0e7407b8126 0x1fe04981d280fb 0x7b2044c0930119 0x24c0ff408b8126) (w 0x25e049814c811b 0x87204ec0930431 0x24c11040a38126 0x2a6049823a814b))) (q (q (w 0x172055c0930479 0x24c023405d8126 0x2b604980e0808f 0x2d2059c093047d) (w 0x24c02040b58126 0x23e049808e8083 0x3a038c09300e1 0x24c008400f8126)) (q (w 0x4c01781008023 0xbe02b808d014e 0x21e202bc9950015 0x24e000808d8a46) (w 0x2741f687f30025 0x23c18a8028813b 0x51c0a780a700ea 0x20401781030022)))) (q (q (q (w 0x2d4200806900b2 0xcc050809c8053 0x1cf2017c94d130a 0xbc29280598002) (w 0x1d4017874480eb 0x4a017c00102b2 0x4a03ac0ab012e 0x82009c033006a)) (q (w 0x1d2010c035011e 0x9ac048809500fe 0x3e01c800f05b2 0x1154176808501e1) (w 0x37442885db0b46 0xbda019c1430582 0xb2201dc0430076 0xe001803b00e2))) (q (q (w 0xba01dc0270131 0x209401740718062 0x4dc044866e80eb 0x1d43a580710a5e) (w 0x12a017c001005e 0x12e000876b000a 0xbc00280290e89 0xbc02380050cee)) (q (w 0xa6017804b0a52 0x1c243888529019d 0xbc1e9802906d6 0xf405440298002) (w 0x5c008807f03aa 0x1a43a240118106 0xa400287730022 0x11c0028677005e))))) (q (q (w 0xbc0258529005e 0xf4c11280ce8023 0x10ac1bf85c4802f 0x164c22a821506de) (w 0xcc0ec81f510a2 0x7ec1608143007e 0x109c3bc87110682 0x32c12c806d00c6)) (q (w 0xa429180168053 0x2e2008c02f0022 0x25240074029800a 0x1e0c37c80390042) (w 0x3e01780110052 0x400788790a46 0xf8062 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229),(1,16980123688),(2,16979533911),(3,139104060375197),(4,22654702799205083975420843068465084143945170264089),(5,14631420108),(6,569520125296690700128210133017),(7,1008911878170877992),(9,1220742),(11,475407363055696309204594122777),(12,1135024766794563705),(14,139102717771933),(15,12953510009),(17,12617924756),(18,103366039732372),(21,1286293),(22,31133308234798268361678855),(23,1835094),(24,2039848),(26,1220741),(27,17114521721),(28,1499315),(29,1026929028479885353),(32,1581209),(33,16980123837),(34,139104865550423),(35,16912449560),(36,172881056634404904272801227475779668123673),(38,479138842787895178671453060272098629648412),(39,963870384137904182),(40,16980091037),(41,3925105397127613465931671800744729392120479748),(42,14497235097),(43,1040455773367926985),(44,1638500),(45,65967969625543085155113219779864010777),(46,12282265753),(47,1427420573762594285962558770676960469885067281),(48,119860929085644),(49,1116963634611494999),(50,38386973855493774786355225),(51,684615321202122776),(53,136349710721144),(55,12617965732),(57,139103322087625),(59,76775349870719781553152165),(60,249),(61,12282265748),(62,11946795156),(63,16980091054),(67,139105000063133),(68,1026874047126118425),(69,12752183431),(70,16644866173),(73,2031741),(76,1026915284114505769),(77,3468379716619109343251),(81,2072749),(82,2072733),(86,14094508165),(87,11843386225899334131744),(88,139103322226903),(89,16980123831),(91,16913072249),(98,16711942240),(99,38690090803652565368381465),(102,1008874494372872279),(105,1026889992394014806),(107,139102583849081),(110,1860056469454905366),(118,53174799223026417364590348497332674582),(121,1139536064412590180),(122,125359358943328),(126,316941969976562746492534915101),(140,316951037510550711913650044960),(147,140204713115768),(150,38689205305893830237855766),(153,1026944425064693846),(162,15301812311),(170,74961665921337813447671956),(176,2080894),(180,16845930644),(209,96718788507646093580116000),(232,119688342114800850189107244),(238,9335097446924455215249),(243,76473118312215738227761288),(251,8052809885368284702762095335383058),(254,3209981187697835974676),(331,1860056471602651158),(398,31435871731111196889522201),(434,2089213),(439,12987084341976450572320),(541,15101313225),(544,38690312124036959078678560),(601,84628386433217748785111057),(607,16711680064),(613,316941969976585257892931043360),(627,572014334193623119),(696,38690312164585298844901417),(707,1787965337157812228),(708,15235317908),(723,3449113),(734,1783483730447679532),(757,14610298737421724516418),(762,227055460081686),(772,3514721),(781,138555109081189),(796,316951037510537185169835950112),(812,314470321470415540720478142508),(921,119687567144357779625852969),(922,138555109965948),(978,16846094484),(981,3383679),(1002,38690312137563702892675104),(1041,13490135173),(1068,316941969976585257893065359392),(1104,2040033),(1105,2040039),(1175,14093889002891899527230),(1189,316951036920110768772467654685),(1207,1117016417612955768),(1217,1117012568382709880),(1226,127008761307337),(1239,2040009),(1251,14698446996),(1257,139104060399804),(1259,9335183032362355581100),(1276,2039961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728202 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x15a008c52900b1 0xf4428d83bb061e 0x10042b8877300aa 0xf4426d803a8043) (w 0x1e0008007003a 0x18c21380210e89 0x76017800500d6 0x1f404c88230089)) (q (w 0x7437c803900ba 0x14388867700d6 0x4017800f008e 0x168c0768692803b) (w 0x50c03282c10bb6 0x1c443c180dd014a 0x5e03180170196 0xdbc02681f70bd5))) (q (q (w 0x439a40218286 0x132c15e87328053 0x1fc02481ef10b2 0xce0a184270506) (w 0xd2402f81e70cb5 0x5a43d287d50016 0x136c03b85550a7e 0x16c01981430ab2)) (q (w 0x143968779084e 0x3f4004403b80c6 0x260c2738351063e 0x264013801b138e) (w 0x50c03184270076 0x143b5849d08fa 0xd1c3d240098002 0x132a00dc55302d2)))) (q (q (q (w 0x109c107828d0092 0x6c004403b8286 0x1de4213805b0066 0x2603180050e5a) (w 0x216408c828503a1 0xb0c15e85bc8037 0x9401d8009007b 0x294349805b0066)) (q (w 0x1de43968063084e 0x18e2004c039000a 0xa1432c85bd041a 0x109c20c8049082e) (w 0x50c213801b0286 0x16c01d803d0076 0x109c004802b0d26 0x143bc872d00c6))) (q (q (w 0x13644ca80608013 0x2b40438589138e 0x12b404c89d7004e 0x401c8051004a) (w 0x26540aa800a8037 0x274c04385150a2e 0x2e028801b09b6 0x169c304892f0041)) (q (w 0x177c2f080af0f56 0x252c2de81a30bb6 0xec0a184270136 0x109c02d803b007a) (w 0x6e3bc872d00c6 0xf4c004800b0ee5 0x6c349802b01d2 0x1a004c02f000a))))) (q (q (q (q (w 0x1a4c01580090812 0xa400286f90036 0x1e01780e907a6 0x1c38880050e25) (w 0x3c017801d002e 0x27e433640078126 0x2e0038009935e 0x3601782590019)) (q (w 0xb404d85870065 0x1c5c39f87410d16 0x540a18577084e 0x1ec03e80230132) (w 0x5600080391146 0x264220828300dd 0x4c04580a30572 0x2943768015006a))) (q (q (w 0x40a18577084e 0x2c4d7800d0e8e 0x1c451800f005e 0x42005c007097e) (w 0x1e0058007135e 0x1e0a005c0670ced 0xbc1e980030032 0x1e0c06387748007)) (q (w 0x7f404f8052801b 0x4e4065809b025a 0x61414b831d0c06 0x1dac3498773093a) (w 0x3400280a50ef2 0x2c0658063084e 0x196a006c0010082 0xa4021800503ba)))) (q (q (q (w 0x12b42fa85a30966 0x2c21380cb001a 0x13c37c40058082 0x7c05987828017) (w 0xf4c00180050016 0xa2001c02f000e 0x2340178003008a 0x1db2001c0790002)) (q (w 0x16000876b01e6 0xbc06680c50ebd 0xc3ac85290006 0x4cc05840038002) (w 0x1db4000874d0006 0x228400240078002 0x148c001800707a6 0x1dac4508002800b))) (q (q (w 0x1494002c001000a 0x1cc4b7843a800f 0x1c00180050c36 0xc45080070e8a) (w 0x1dac0a280d28007 0x1e12002c0030002 0x12003c003024e 0x1c3c1400b8a4a)) (q (w 0x1600285290016 0x1e3b583650c35 0x582002c0310009 0xd9402340038006) (w 0x2600480930006 0x1400481450111 0x1600080f50002 0x400189af000d)))))) (q (w 0x1e43a24001800a 0x10ea000c001000a 0x160008003087e 0x1e01b80d7016d) (w 0xc00388a10e89 0x50002 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h44 h58 h79 h81 h92 h106 h110 h120 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2728202 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1167 85),(R u106 Z2264 106),Z3756⟩,⟨(R u79 Z344 79),Z1496,Z2613,Z3944⟩,⟨(R Z614 u92 92),Z1659,(R u120 Z2886 120),Z4066⟩,⟨(R Z934 u81 81),(R u37 Z1969 37),Z3317,Z4160⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1218 120),Z2383,Z3858⟩,⟨Z471,Z1537,Z2662,Z3990⟩,⟨(R Z720 u110 110),Z1782,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4086⟩,⟨Z995,(R u120 Z2043 120),Z3417,Z995⟩⟩,⟨⟨Z139,(R u121 Z1277 121),Z2420,Z3886⟩,⟨Z512,Z1560,(R u120 Z2691 120),Z4026⟩,⟨Z795,Z1845,(R u121 Z3138 121),(R Z4108 u36 36)⟩,⟨(R Z1040 u92 92),(R u121 Z2106 121),Z3524,(R Z1040 u92 92)⟩⟩,⟨⟨Z182,(R (R Z1366 u28 28) u59 59),(R (R Z2487 u110 110) u128 128),Z3918⟩,⟨(R u79 Z555 79),Z1597,Z2798,Z4047⟩,⟨Z822,(R u101 Z1892 101),(R Z3236 u59 59),Z4139⟩,⟨(R u85 Z1104 85),(R Z2217 u123 123),Z3618,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1180,Z2274,Z3762⟩,⟨Z402,Z1511,(R (R Z2620 u49 49) u59 59),Z3948⟩,⟨Z618,(R u101 (R u65 Z1703 65) 101),(R (R u120 Z2906 120) u128 128),Z4071⟩,⟨Z959,(R u101 Z1986 101),Z3322,Z959⟩⟩,⟨⟨Z87,Z1222,Z2390,Z3863⟩,⟨Z491,Z1541,Z2677,Z4001⟩,⟨(R u79 Z757 79),Z1798,(R u58 (R u57 Z2951 57) 58),Z4090⟩,⟨(R Z1010 u28 28),Z2048,Z3437,(R Z1010 u28 28)⟩⟩,⟨⟨Z155,Z1319,(R u79 Z2427 79),Z3902⟩,⟨Z521,(R u79 Z1582 79),(R u101 (R u85 Z2736 85) 101),Z4032⟩,⟨(R u79 Z805 79),Z1859,Z3158,(R Z4113 u36 36)⟩,⟨(R u85 Z1060 85),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3570,(R u85 Z1060 85)⟩⟩,⟨⟨Z187,(R (R Z1391 u92 92) u123 123),(R Z2564 u49 49),Z3926⟩,⟨Z565,(R Z1628 u28 28),Z2824,Z4051⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1898 101),(R (R Z3262 u123 123) u128 128),Z4143⟩,⟨(R u85 Z1109 85),(R Z2222 u123 123),Z3661,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1196,(R u101 Z2322 101),Z3784⟩,⟨(R u65 Z437 65),Z1516,(R Z2642 u123 123),Z3954⟩,⟨(R u79 Z656 79),Z1750,(R (R u120 Z2910 120) u128 128),Z4076⟩,⟨Z970,(R u101 Z1997 101),Z3328,Z970⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1226 120),Z2411,Z3873⟩,⟨Z499,Z1545,Z2681,Z4013⟩,⟨(R u79 Z776 79),Z1808,(R (R (R Z3077 u28 28) u44 44) u59 59),Z4099⟩,⟨(R Z1015 u28 28),(R u120 Z2054 120),Z3501,(R Z1015 u28 28)⟩⟩,⟨⟨Z173,(R (R Z1337 u92 92) u122 122),(R Z2457 u44 44),(R Z3906 u36 36)⟩,⟨(R u79 Z539 79),Z1586,Z2753,Z4037⟩,⟨(R u79 Z809 79),Z1867,(R (R Z3206 u122 122) u128 128),Z4128⟩,⟨(R u85 Z1068 85),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3577,(R u85 Z1068 85)⟩⟩,⟨⟨Z287,(R u85 Z1475 85),Z2586,Z3932⟩,⟨(R (R Z590 u28 28) u44 44),Z1634,(R u120 Z2838 120),Z4056⟩,⟨Z922,(R u37 Z1908 37),Z3268,Z4149⟩,⟨(R u21 Z1130 21),(R u106 Z2253 106),Z3670,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1214,Z2344,Z3823⟩,⟨Z459,Z1530,Z2647,Z3981⟩,⟨Z684,(R u106 Z1755 106),(R u121 Z2941 121),(R Z4080 u36 36)⟩,⟨Z982,Z2011,Z3339,Z982⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1265 121),(R u79 Z2415 79),Z3880⟩,⟨(R u106 Z503 106),Z1553,(R u120 Z2685 120),Z4020⟩,⟨Z790,Z1813,(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4104 u36 36)⟩,⟨(R Z1036 u92 92),(R u121 (R u106 Z2093 106) 121),Z3515,(R Z1036 u92 92)⟩⟩,⟨⟨Z177,Z1341,(R (R Z2482 u110 110) u128 128),Z3913⟩,⟨Z546,(R u79 Z1591 79),(R u120 Z2793 120),Z4042⟩,⟨(R u79 Z813 79),(R u37 (R Z1888 u5 5) 37),Z3211,Z4133⟩,⟨(R u21 Z1078 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3613,(R u21 Z1078 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u85 Z1487 85),(R Z2592 u122 122),Z3938⟩,⟨Z602,(R (R Z1655 u92 92) u128 128),(R u120 Z2842 120),Z4062⟩,⟨Z927,(R u101 Z1938 101),Z3276,Z4156⟩,⟨(R u85 Z1156 85),(R u106 Z2260 106),Z3721,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1168 85),(R u106 Z2265 106),Z3758⟩,⟨(R u79 Z346 79),Z1500,(R (R Z2615 u49 49) u59 59),Z3945⟩,⟨(R Z615 u92 92),(R u37 (R u1 Z1672 1) 37),(R u120 Z2888 120),(R Z4067 u36 36)⟩,⟨Z936,(R u37 Z1970 37),Z3318,Z4165⟩⟩,⟨⟨(R u65 Z69 65),Z1219,Z2385,Z3860⟩,⟨(R Z484 u42 42),Z1538,(R u120 Z2674 120),(R Z3993 u36 36)⟩,⟨(R Z723 u110 110),Z1785,(R u58 (R u57 Z2947 57) 58),Z4087⟩,⟨Z996,Z2044,Z3432,Z996⟩⟩,⟨⟨Z141,(R Z1282 u81 81),(R u79 Z2421 79),Z3895⟩,⟨Z515,Z1562,(R u120 Z2692 120),Z4027⟩,⟨Z796,Z1846,(R u121 Z3143 121),(R Z4109 u36 36)⟩,⟨(R Z1041 u92 92),(R u121 Z2109 121),Z3545,(R Z1041 u92 92)⟩⟩,⟨⟨Z183,Z1384,(R u121 Z2516 121),Z3920⟩,⟨(R u79 Z556 79),(R u79 Z1598 79),Z2804,Z4048⟩,⟨Z823,(R u101 Z1894 101),(R (R Z3258 u123 123) u128 128),Z4140⟩,⟨(R u85 Z1106 85),(R Z2219 u123 123),Z3619,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1182,(R u101 Z2316 101),Z3763⟩,⟨Z404,Z1512,Z2630,(R Z3949 u36 36)⟩,⟨(R u79 Z645 79),(R u101 (R u65 Z1704 65) 101),(R (R u120 Z2907 120) u128 128),Z4072⟩,⟨Z967,(R u101 Z1987 101),Z3323,Z967⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1223 120),Z2394,Z3864⟩,⟨(R u106 Z492 106),Z1542,(R u120 Z2678 120),Z4003⟩,⟨(R u79 Z771 79),Z1799,(R u58 (R u57 Z2953 57) 58),Z4092⟩,⟨(R Z1011 u28 28),(R u120 Z2049 120),Z3439,(R Z1011 u28 28)⟩⟩,⟨⟨Z158,Z1320,(R u79 Z2428 79),Z3903⟩,⟨Z522,Z1583,(R u101 (R u85 Z2742 85) 101),Z4034⟩,⟨(R u79 Z806 79),Z1862,(R Z3182 u61 61),Z4124⟩,⟨(R u85 Z1062 85),(R (R (R u106 Z2166 106) u110 110) u122 122),Z3572,(R u85 Z1062 85)⟩⟩,⟨⟨Z191,(R (R Z1392 u92 92) u123 123),Z2573,Z3927⟩,⟨Z567,(R Z1629 u28 28),(R Z2829 u56 56),Z4052⟩,⟨Z883,(R u101 Z1901 101),(R Z3263 u123 123),Z4145⟩,⟨(R u85 Z1111 85),(R u106 Z2250 106),Z3665,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1199,(R Z2325 u110 110),Z3789⟩,⟨(R u65 Z449 65),Z1525,(R Z2644 u123 123),Z3958⟩,⟨(R u79 Z660 79),(R u106 Z1752 106),(R (R u120 Z2911 120) u128 128),Z4077⟩,⟨Z971,(R u101 Z1998 101),Z3333,Z971⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1227 120),(R u79 Z2412 79),Z3874⟩,⟨(R u106 Z500 106),Z1546,Z2682,Z4015⟩,⟨Z777,Z1809,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4100⟩,⟨Z1016,Z2055,Z3508,Z1016⟩⟩,⟨⟨Z174,(R (R Z1338 u92 92) u122 122),(R Z2458 u44 44),Z3908⟩,⟨Z541,(R u79 Z1587 79),(R u120 Z2790 120),(R Z4038 u36 36)⟩,⟨(R u79 Z810 79),Z1868,(R (R (R Z3207 u110 110) u122 122) u128 128),Z4130⟩,⟨(R u85 Z1073 85),Z2170,Z3578,(R u85 Z1073 85)⟩⟩,⟨⟨Z290,(R u85 Z1478 85),(R Z2588 u122 122),Z3933⟩,⟨(R (R Z591 u28 28) u44 44),Z1646,(R u120 Z2839 120),Z4057⟩,⟨Z923,(R u101 Z1932 101),Z3270,Z4151⟩,⟨(R u21 Z1131 21),Z2254,Z3689,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z1215 120),Z2345,Z3824⟩,⟨Z460,Z1532,Z2649,Z3983⟩,⟨Z690,(R u106 Z1758 106),(R u121 Z2942 121),Z4083⟩,⟨(R Z983 u81 81),Z2026,Z3341,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1268 121),Z2416,Z3881⟩,⟨(R u106 Z504 106),Z1554,(R u120 Z2686 120),Z4021⟩,⟨Z792,Z1814,(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z4105 u36 36)⟩,⟨(R Z1037 u92 92),(R u121 (R u106 Z2096 106) 121),Z3517,(R Z1037 u92 92)⟩⟩,⟨⟨Z178,(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2483 u110 110),Z3915⟩,⟨(R u79 Z550 79),Z1592,(R u120 Z2794 120),Z4043⟩,⟨Z816,(R u101 Z1889 101),(R (R Z3232 u59 59) u61 61),Z4134⟩,⟨(R u21 Z1080 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3614,(R u21 Z1080 21)⟩⟩,⟨⟨(R u79 Z334 79),(R u85 Z1488 85),(R Z2593 u122 122),Z3939⟩,⟨Z609,(R Z1656 u128 128),Z2849,Z4063⟩,⟨Z929,(R u101 Z1941 101),Z3277,Z4157⟩,⟨(R u85 Z1157 85),(R u106 Z2261 106),Z3722,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1169 85),Z2266,Z3759⟩,⟨Z372,Z1503,(R (R Z2616 u49 49) u59 59),Z3946⟩,⟨(R Z616 u92 92),(R u101 (R u65 Z1692 65) 101),(R u120 Z2898 120),Z4069⟩,⟨Z945,(R u37 Z1972 37),Z3319,Z4166⟩⟩,⟨⟨(R u65 Z70 65),Z1220,Z2387,Z3861⟩,⟨Z488,Z1539,Z2675,Z3997⟩,⟨(R u79 Z751 79),(R Z1788 u36 36),(R u58 (R u57 Z2948 57) 58),Z4088⟩,⟨Z999,(R u120 Z2045 120),Z3433,Z999⟩⟩,⟨⟨Z149,Z1288,(R u79 Z2424 79),Z3896⟩,⟨Z516,Z1571,Z2697,Z4029⟩,⟨Z797,Z1855,(R u121 Z3144 121),(R Z4111 u36 36)⟩,⟨(R u21 Z1049 21),(R u106 Z2152 106),Z3551,(R u21 Z1049 21)⟩⟩,⟨⟨Z184,(R (R Z1389 u92 92) u123 123),(R Z2537 u81 81),Z3923⟩,⟨(R u79 Z557 79),(R u79 Z1599 79),Z2806,Z4049⟩,⟨Z829,(R u101 Z1895 101),(R (R Z3259 u123 123) u128 128),Z4141⟩,⟨(R u85 Z1107 85),(R Z2220 u123 123),Z3620,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1187,(R u101 Z2317 101),Z3764⟩,⟨Z405,Z1514,Z2639,Z3952⟩,⟨(R u79 Z647 79),Z1712,(R u120 Z2908 120),Z4073⟩,⟨Z968,(R u101 Z1995 101),Z3325,Z968⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1224 120),Z2399,Z3866⟩,⟨(R u106 Z495 106),Z1543,(R u120 Z2679 120),Z4006⟩,⟨(R u79 Z772 79),Z1800,(R u58 (R u57 Z2955 57) 58),Z4097⟩,⟨(R Z1013 u28 28),Z2050,Z3458,(R Z1013 u28 28)⟩⟩,⟨⟨(R Z163 u36 36),Z1331,Z2429,Z3904⟩,⟨Z528,Z1584,(R u101 (R u85 Z2745 85) 101),Z4035⟩,⟨(R u79 Z807 79),Z1865,Z3193,Z4125⟩,⟨(R u85 Z1064 85),(R (R u106 Z2167 106) u122 122),Z3574,(R u85 Z1064 85)⟩⟩,⟨⟨Z247,(R Z1393 u123 123),Z2574,(R Z3928 u36 36)⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1631 u28 28),(R Z2830 u56 56),(R Z4053 u36 36)⟩,⟨Z908,(R u101 (R Z1904 u69 69) 101),Z3265,Z4146⟩,⟨(R u85 Z1112 85),(R u106 Z2251 106),Z3666,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨Z35,(R Z1205 u56 56),Z2332,Z3792⟩,⟨(R u65 Z450 65),Z1527,(R Z2645 u123 123),Z3959⟩,⟨(R Z669 u69 69),(R u106 Z1753 106),(R u121 Z2939 121),Z4078⟩,⟨Z979,(R u101 Z2000 101),Z3335,Z979⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1228 120),Z2413,Z3875⟩,⟨(R u106 Z501 106),Z1547,Z2683,Z4017⟩,⟨Z788,Z1811,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4101⟩,⟨Z1027,(R u120 Z2056 120),Z3512,Z1027⟩⟩,⟨⟨Z175,(R Z1339 u122 122),(R Z2460 u44 44),Z3910⟩,⟨(R u79 Z543 79),Z1588,(R u120 Z2791 120),Z4040⟩,⟨(R u79 Z811 79),Z1869,(R (R Z3209 u110 110) u122 122),Z4131⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2188,Z3579,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R Z297 u69 69),(R u85 Z1481 85),(R Z2589 u122 122),Z3935⟩,⟨Z598,(R Z1653 u92 92),(R u120 Z2840 120),Z4058⟩,⟨Z924,(R u101 Z1934 101),Z3271,Z4152⟩,⟨(R u21 Z1133 21),Z2255,Z3716,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1216,(R Z2354 u42 42),Z3830⟩,⟨Z462,Z1533,Z2651,Z3985⟩,⟨Z695,Z1761,(R u121 Z2943 121),Z4084⟩,⟨(R Z985 u81 81),(R (R Z2034 u36 36) u56 56),Z3351,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1271 121),(R u79 Z2417 79),Z3883⟩,⟨(R u106 Z505 106),Z1557,Z2689,(R Z4022 u36 36)⟩,⟨Z793,Z1815,(R u121 Z3132 121),(R Z4106 u36 36)⟩,⟨Z1038,(R u121 (R u106 Z2100 106) 121),Z3521,Z1038⟩⟩,⟨⟨Z180,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z2484 u110 110) u128 128),Z3916⟩,⟨(R u79 Z551 79),(R u79 Z1595 79),Z2796,Z4044⟩,⟨Z817,(R u101 Z1890 101),(R (R Z3233 u59 59) u61 61),Z4136⟩,⟨(R u21 Z1081 21),(R (R Z2195 u44 44) u59 59),Z3615,(R u21 Z1081 21)⟩⟩,⟨⟨(R u79 Z335 79),(R u85 Z1490 85),Z2594,Z3941⟩,⟨(R Z612 u92 92),(R (R Z1657 u92 92) u128 128),Z2850,Z4064⟩,⟨(R Z930 u81 81),(R u37 Z1959 37),Z3280,Z4158⟩,⟨(R u85 Z1159 85),(R u106 Z2262 106),Z3724,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1170 85),Z2267,Z3760⟩,⟨Z400,Z1504,(R (R Z2618 u49 49) u59 59),Z3947⟩,⟨(R Z617 u92 92),(R u101 (R u65 Z1698 65) 101),(R u120 Z2901 120),Z4070⟩,⟨Z957,(R u101 Z1985 101),Z3321,Z4167⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1221 120),Z2388,Z3862⟩,⟨(R u106 Z489 106),Z1540,Z2676,Z3999⟩,⟨(R u79 Z755 79),Z1797,(R u58 (R u57 Z2950 57) 58),Z4089⟩,⟨Z1008,(R u120 Z2047 120),Z3434,Z1008⟩⟩,⟨⟨Z152,(R (R Z1309 u25 25) u28 28),(R u79 Z2426 79),Z3898⟩,⟨Z520,Z1580,(R u37 (R u21 Z2716 21) 37),Z4031⟩,⟨(R u79 Z804 79),Z1858,(R u121 Z3150 121),(R Z4112 u36 36)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u106 Z2158 106),Z3564,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z186,(R (R Z1390 u92 92) u123 123),Z2541,Z3925⟩,⟨Z558,Z1606,Z2823,Z4050⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1896 101),(R (R Z3260 u123 123) u128 128),Z4142⟩,⟨(R u85 Z1108 85),(R Z2221 u123 123),Z3649,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1193,(R u101 Z2320 101),Z3776⟩,⟨(R u65 Z434 65),Z1515,(R Z2641 u123 123),Z3953⟩,⟨(R u79 Z648 79),(R u106 Z1749 106),(R (R u120 Z2909 120) u128 128),Z4074⟩,⟨Z969,(R u101 Z1996 101),Z3327,Z969⟩⟩,⟨⟨(R u1 Z103 1),Z1225,Z2409,Z3868⟩,⟨(R u106 Z498 106),Z1544,(R u120 Z2680 120),Z4011⟩,⟨(R u79 Z775 79),Z1801,Z3052,Z4098⟩,⟨(R Z1014 u28 28),(R u120 Z2051 120),Z3488,(R Z1014 u28 28)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1336 u92 92) u122 122),Z2435,Z3905⟩,⟨Z532,(R u79 Z1585 79),(R u101 (R u85 Z2746 85) 101),Z4036⟩,⟨(R u79 Z808 79),Z1866,(R (R (R Z3205 u110 110) u122 122) u128 128),Z4126⟩,⟨(R u85 Z1066 85),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3575,(R u85 Z1066 85)⟩⟩,⟨⟨Z284,(R u21 Z1449 21),Z2583,Z3930⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1632 u28 28),(R u120 Z2837 120),Z4055⟩,⟨Z920,(R u37 Z1907 37),Z3267,Z4147⟩,⟨Z1129,(R u106 Z2252 106),Z3668,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1213,Z2333,Z3818⟩,⟨Z455,Z1529,(R Z2646 u123 123),Z3960⟩,⟨Z671,Z1754,(R u121 Z2940 121),(R Z4079 u36 36)⟩,⟨Z980,Z2009,Z3337,Z980⟩⟩,⟨⟨(R u65 Z126 65),Z1229,Z2414,Z3879⟩,⟨Z502,Z1550,(R u120 Z2684 120),Z4019⟩,⟨Z789,Z1812,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4102⟩,⟨Z1031,Z2059,Z3514,Z1031⟩⟩,⟨⟨Z176,(R (R Z1340 u92 92) u122 122),(R Z2461 u44 44),Z3911⟩,⟨(R u79 Z544 79),(R u79 Z1589 79),(R u120 Z2792 120),Z4041⟩,⟨(R u79 Z812 79),Z1870,(R (R (R Z3210 u110 110) u122 122) u128 128),Z4132⟩,⟨Z1076,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3602,Z1076⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1482 85),(R Z2591 u122 122),Z3937⟩,⟨Z600,(R (R Z1654 u92 92) u128 128),(R u120 Z2841 120),Z4060⟩,⟨Z925,(R u101 Z1937 101),Z3274,Z4153⟩,⟨(R u21 Z1142 21),Z2259,Z3719,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u120 Z1217 120),Z2382,Z3854⟩,⟨Z470,Z1536,Z2656,Z3987⟩,⟨Z700,Z1765,(R u121 Z2944 121),Z4085⟩,⟨Z989,Z2042,Z3352,Z989⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1274 121),(R u79 Z2418 79),Z3885⟩,⟨Z506,Z1558,(R u120 Z2690 120),Z4024⟩,⟨Z794,Z1817,(R u121 Z3137 121),(R Z4107 u36 36)⟩,⟨(R Z1039 u92 92),(R u121 Z2102 121),Z3522,(R Z1039 u92 92)⟩⟩,⟨⟨Z181,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2485 u110 110) u128 128),Z3917⟩,⟨Z554,(R u79 Z1596 79),Z2797,Z4045⟩,⟨Z820,(R u101 Z1891 101),(R (R Z3234 u59 59) u61 61),Z4138⟩,⟨(R u85 Z1103 85),(R (R Z2196 u41 41) u59 59),Z3616,(R u85 Z1103 85)⟩⟩,⟨⟨(R u79 Z343 79),(R u85 Z1493 85),Z2601,Z3943⟩,⟨Z613,(R (R Z1658 u92 92) u128 128),Z2858,Z4065⟩,⟨(R Z932 u81 81),(R u37 Z1961 37),Z3283,Z4159⟩,⟨(R u85 Z1166 85),(R u106 Z2263 106),Z3746,(R u85 Z1166 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
