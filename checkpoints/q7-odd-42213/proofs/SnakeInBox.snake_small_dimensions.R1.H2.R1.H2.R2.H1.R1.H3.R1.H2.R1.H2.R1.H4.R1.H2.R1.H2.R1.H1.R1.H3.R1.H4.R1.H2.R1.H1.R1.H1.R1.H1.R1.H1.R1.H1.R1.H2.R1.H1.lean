import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2339985 : Store4 := (node (node (node (node (node (lf 155655) (lf 117111478853765) (lf 9003074085041039229092) (lf 3408231)) (node (lf 7748434236364146507923) (lf 15906513101) (lf 131957436039342) (lf 138551887888456)) (node (lf 6912532487) (lf 14698569875) (lf 1711436586065690684) (lf 6912532487)) (node (lf 483379) (lf 123709890978005) (lf 3391797) (lf 483379))) (node (node (lf 13221601413) (lf 47834057990151) (lf 1071983720075411622) (lf 3482023)) (node (lf 5838725143) (lf 100949364644900102929432590) (lf 141303419347153) (lf 131956697071716)) (node (lf 1433773) (lf 9003002018649834291348) (lf 210014909087806) (lf 1433773)) (node (lf 4094124059) (lf 6510338127) (lf 3342661) (lf 4094124059))) (node (node (lf 1122313) (lf 40136939708425) (lf 68727060930637) (lf 3408255)) (node (lf 1270064576834289691) (lf 62128917192781) (lf 2007267) (lf 1270064576834289691)) (node (lf 15906218125) (lf 123709622509781) (lf 3350935) (lf 15906218125)) (node (lf 16912982202) (lf 1843297) (lf 3359055) (lf 16912982202))) (node (node (lf 927837191354310790) (lf 8560262142083443753096) (lf 139104127393965) (lf 1884262)) (node (lf 123705863954577) (lf 123709085524113) (lf 2105589) (lf 123705863954577)) (node (lf 401455) (lf 14832853147) (lf 3326235) (lf 401455)) (node (lf 175926021586976) (lf 8302034753247350751392) (lf 3342685) (lf 175926021586976)))) (node (node (node (lf 1204359) (lf 125907840311429) (lf 1892455) (lf 3539303)) (node (lf 5704425491) (lf 15906611405) (lf 62129722499121) (lf 126458065109076)) (node (lf 15503515783) (lf 1531274456545771540) (lf 141304224768221) (lf 15503515783)) (node (lf 4094058533) (lf 139103322218709) (lf 3522869) (lf 4094058533))) (node (node (lf 1543577607) (lf 118211393167559) (lf 16175145191) (lf 3252619)) (node (lf 14429642899) (lf 14966972615) (lf 8892402629997261095088) (lf 138554572243056)) (node (lf 1417261) (lf 1540282755446358038) (lf 17249050849) (lf 1417261)) (node (lf 12550824091) (lf 6376054863) (lf 3375433) (lf 12550824091))) (node (node (lf 73733) (lf 1477224663142154248) (lf 68726792233005) (lf 3539327)) (node (lf 86441664369572614550798350) (lf 62128917192721) (lf 2056403) (lf 86441664369572614550798350)) (node (lf 4228259887) (lf 15101272279) (lf 3547567) (lf 4228259887)) (node (lf 516155) (lf 1585320401457348640) (lf 3424597) (lf 516155))) (node (node (lf 7674638256168252850312) (lf 1794253) (lf 7584211047) (lf 116558836432926)) (node (lf 6778363941) (lf 8855378520966094717072) (lf 2056315) (lf 6778363941)) (node (lf 401453) (lf 9224371956933029675162) (lf 3375401) (lf 401453)) (node (lf 55530505183301) (lf 9445746396616225063072) (lf 3440993) (lf 55530505183301)))) (node (node (node (lf 4630585349) (lf 1026937276964839556) (lf 1612349146650951718) (lf 3211631)) (node (lf 5704425477) (lf 5436465223) (lf 1657386792661942320) (lf 125358687682646)) (node (lf 3288637449) (lf 119311307530437) (lf 9445872513900345131228) (lf 3288637449)) (node (lf 169328146415636) (lf 1135028616763703500) (lf 3440961) (lf 169328146415636))) (node (node (lf 2617434119) (lf 127007083520135) (lf 132506789388489) (lf 3375485)) (node (lf 1543675913) (lf 14966972559) (lf 1007715) (lf 1543675913)) (node (lf 7315365933) (lf 122610110881991) (lf 3162371) (lf 7315365933)) (node (lf 499771) (lf 123710025195679) (lf 3490121) (lf 499771))) (node (node (lf 4899086345) (lf 119311039013063) (lf 139104396091621) (lf 123154966773776)) (node (lf 8191210140077751713934) (lf 132505178595529) (lf 1728691) (lf 8191210140077751713934)) (node (lf 11879702695) (lf 14564368585) (lf 3277079) (lf 11879702695)) (node (lf 12819325087) (lf 141302345490653) (lf 3359063) (lf 12819325087))) (node (node (lf 82814444134824463330082835) (lf 5436448837) (lf 7584210991) (lf 126454441230366)) (node (lf 6778363941) (lf 5704933395) (lf 1007707) (lf 6778363941)) (node (lf 401425) (lf 68725718605909) (lf 3506473) (lf 401425)) (node (lf 55531042086981) (lf 15436906723) (lf 3539297) (lf 55531042086981)))) (node (node (node (lf 10000343173) (lf 56630687899719) (lf 1071984270166999238) (lf 3375473)) (node (lf 1237015) (lf 7449731143) (lf 132507192107185) (lf 125359358771296)) (node (lf 162730942447624) (lf 8117540287063797563540) (lf 9445872510601273245884) (lf 162730942447624)) (node (lf 1564839) (lf 53332690034719) (lf 3547567) (lf 1564839))) (node (node (lf 13355786375) (lf 1035941177416278150) (lf 1941613) (lf 3506557)) (node (lf 153933775552532) (lf 62127843434569) (lf 811059) (lf 153933775552532)) (node (lf 12684992677) (lf 999917878962176150) (lf 3252619) (lf 12684992677)) (node (lf 1024061) (lf 122610245099679) (lf 3244363) (lf 1024061))) (node (node (lf 112709673787525) (lf 8560262142083443769540) (lf 139104396091565) (lf 1736788)) (node (lf 6509830175) (lf 132505178579145) (lf 2007253) (lf 6509830175)) (node (lf 16040452263) (lf 6376087635) (lf 3473689) (lf 16040452263)) (node (lf 4228259873) (lf 123709890961569) (lf 3490135) (lf 4228259873))) (node (node (lf 14161191059) (lf 7315497029) (lf 132507192058063) (lf 123158724870216)) (node (lf 125355869642884) (lf 14698586323) (lf 16846119099) (lf 125355869642884)) (node (lf 132503030833297) (lf 68725718556749) (lf 3244331) (lf 132503030833297)) (node (lf 11953940565911115702276) (lf 1603336999258325028) (lf 3457381) (lf 11953940565911115702276))))) (node (node (node (node (lf 141838207991812) (lf 125907571875973) (lf 8707908163813707907236) (lf 3424615)) (node (lf 1220629) (lf 14832738501) (lf 131407076245678) (lf 117661971955796)) (node (lf 1324114368627269638) (lf 981902380739747986) (lf 1711436586065559612) (lf 1324114368627269638)) (node (lf 417811) (lf 139103322218715) (lf 3424565) (lf 417811))) (node (node (lf 11074183301) (lf 56630687883271) (lf 132506789404901) (lf 3506545)) (node (lf 5838659591) (lf 14027448519) (lf 141303419117745) (lf 138553766936676)) (node (lf 1532077) (lf 1761367) (lf 210014908956734) (lf 1532077)) (node (lf 12819341499) (lf 6510338079) (lf 3211591) (lf 12819341499))) (node (node (lf 73735) (lf 44535120437257) (lf 68727060930605) (lf 3441023)) (node (lf 1270064576834265106) (lf 62128917192777) (lf 2007251) (lf 1270064576834265106)) (node (lf 8707709976289488437388) (lf 119311441764553) (lf 3416479) (lf 8707709976289488437388)) (node (lf 16912982188) (lf 53332690051153) (lf 3211601) (lf 16912982188))) (node (node (lf 7674566190327676371080) (lf 745551) (lf 1080994217999302828) (lf 1966192)) (node (lf 10805821584) (lf 132505178546321) (lf 2105577) (lf 10805821584)) (node (lf 7583703087) (lf 16846151899) (lf 3359007) (lf 7583703087)) (node (lf 175925887369248) (lf 9445746397716005191840) (lf 3318163) (lf 175925887369248)))) (node (node (node (lf 9798992004) (lf 125908377182341) (lf 1612349146651181126) (lf 3178861)) (node (lf 172037) (lf 15906480269) (lf 1657386792662171728) (lf 131955623329876)) (node (lf 126455515504774) (lf 1531270608053633044) (lf 139105067180221) (lf 126455515504774)) (node (lf 4093943829) (lf 139103322218701) (lf 3350935) (lf 4093943829))) (node (node (lf 2617319431) (lf 127007486189767) (lf 132506789404873) (lf 3449251)) (node (lf 14429708439) (lf 16040714439) (lf 9445818464107209818288) (lf 14429708439)) (node (lf 3288703013) (lf 1540278906820018198) (lf 141304224686305) (lf 3288703013)) (node (lf 16845856923) (lf 6376054815) (lf 3408201) (lf 16845856923))) (node (node (lf 4899020805) (lf 1477224663142137864) (lf 13429734148748914294828) (lf 1179664)) (node (lf 88521357615255) (lf 101553901283135817486237712) (lf 2056371) (lf 88521357615255)) (node (lf 7449485359) (lf 14564384969) (lf 3383707) (lf 7449485359)) (node (lf 4228243487) (lf 12986944728738600452128) (lf 3473749) (lf 4228243487))) (node (node (lf 7674638256168252833928) (lf 1794255) (lf 62129856897103) (lf 117658348077086)) (node (lf 303109) (lf 1728595) (lf 1024123) (lf 303109)) (node (lf 7583703085) (lf 1810525) (lf 3408169) (lf 7583703085)) (node (lf 55531042054213) (lf 1859683) (lf 3473761) (lf 55531042054213)))) (node (node (node (lf 4630683653) (lf 1630279) (lf 128108608413863) (lf 3244399)) (node (lf 10000416900) (lf 6376005711) (lf 1657386792527724592) (lf 126458199326806)) (node (lf 1333091880531165192) (lf 121510599237829) (lf 9445872513900345131196) (lf 1333091880531165192)) (node (lf 169328817504276) (lf 1826911) (lf 3473729) (lf 169328817504276))) (node (node (lf 4764917767) (lf 127008023109831) (lf 15638241481) (lf 3391869)) (node (lf 2214780937) (lf 16040714383) (lf 1007699) (lf 2214780937)) (node (lf 11879686309) (lf 119311441649815) (lf 3187075) (lf 11879686309)) (node (lf 8389107771) (lf 123710025162959) (lf 3539273) (lf 8389107771))) (node (node (lf 598025) (lf 114912455614601) (lf 132507057823949) (lf 131951059927056)) (node (lf 1318945) (lf 132506252353743) (lf 1126034062429536434) (lf 1318945)) (node (lf 11879702671) (lf 15101272265) (lf 3375385) (lf 11879702671)) (node (lf 12819226783) (lf 123710025212065) (lf 3408215) (lf 12819226783))) (node (node (lf 10134659219) (lf 6241787981) (lf 7449927759) (lf 131951999451166)) (node (lf 6778298373) (lf 6107619411) (lf 1007675) (lf 6778298373)) (node (lf 925745) (lf 53332555767885) (lf 3522857) (lf 925745)) (node (lf 55531042021381) (lf 1876069) (lf 3375461) (lf 55531042021381)))) (node (node (node (lf 11074084997) (lf 47833655336967) (lf 1071984270166999206) (lf 3408241)) (node (lf 2080563219) (lf 5302181903) (lf 141303419363537) (lf 126458870415456)) (node (lf 162730942431240) (lf 9003002018649834406036) (lf 8255168575) (lf 162730942431240)) (node (lf 1368215) (lf 53332690001999) (lf 3178821) (lf 1368215))) (node (node (lf 13355835527) (lf 1035945575865442438) (lf 68727060930661) (lf 3539325)) (node (lf 153933104447496) (lf 62128917192783) (lf 679987) (lf 153933104447496)) (node (lf 11611185293) (lf 972895731106496662) (lf 3260675) (lf 11611185293)) (node (lf 8389107757) (lf 122609976598687) (lf 3260747) (lf 8389107757))) (node (node (lf 112159850864772) (lf 7969930299079227113608) (lf 132507057627309) (lf 1753174)) (node (lf 270353) (lf 132506252353741) (lf 16980549861) (lf 270353)) (node (lf 16040583343) (lf 14967087323) (lf 3490073) (lf 16040583343)) (node (lf 1441185969645944864) (lf 141302345474209) (lf 3539287) (lf 1441185969645944864))) (node (node (lf 10403111059) (lf 7315628109) (lf 132507192058031) (lf 125357748158536)) (node (lf 15302172804) (lf 14295916691) (lf 138555311210682) (lf 15302172804)) (node (lf 97318457409680) (lf 12839366271999406669900) (lf 3309867) (lf 97318457409680)) (node (lf 117111747322053) (lf 1603340847750348836) (lf 3506533) (lf 117111747322053))))) (node (node (node (node (lf 1106053) (lf 125908377247941) (lf 9003056068993060733092) (lf 3457383)) (node (lf 172051) (lf 15906480325) (lf 1974385) (lf 123159530176596)) (node (lf 11745419399) (lf 1744981) (lf 1711436585126035516) (lf 11745419399)) (node (lf 1532083) (lf 139103053766869) (lf 3473717) (lf 1532083))) (node (node (lf 13221666949) (lf 12027664488512367419398) (lf 15638257893) (lf 3539313)) (node (lf 10256777031044682629126) (lf 14966989007) (lf 9445818464107210014928) (lf 131956831289446)) (node (lf 1532079) (lf 52232641372183) (lf 210014103650366) (lf 1532079)) (node (lf 12685107355) (lf 6376087639) (lf 3227975) (lf 12685107355))) (node (node (lf 4899020807) (lf 1477224663142154308) (lf 68726792429645) (lf 3473791)) (node (lf 102265185853586) (lf 53331750363153) (lf 2007219) (lf 102265185853586)) (node (lf 1433647) (lf 14564384981) (lf 3449251) (lf 1433647)) (node (lf 1564735) (lf 53332689952801) (lf 3375445) (lf 1564735))) (node (node (lf 7674638247921714299016) (lf 181425459019852) (lf 1135039063399170220) (lf 2064508)) (node (lf 1351717) (lf 132506252353681) (lf 2105561) (lf 1351717)) (node (lf 3288719377) (lf 14698569883) (lf 3211559) (lf 3288719377)) (node (lf 1613893) (lf 9445746397716005126304) (lf 3375457) (lf 1613893)))) (node (node (node (lf 1089541) (lf 954875284611965060) (lf 1612349146651181094) (lf 3309933)) (node (lf 5704425477) (lf 8707854109071898083468) (lf 1657386792662171696) (lf 138552693194836)) (node (lf 2617548809) (lf 1531274456545656852) (lf 139105067049149) (lf 2617548809)) (node (lf 169328817618980) (lf 139103053717709) (lf 3375425) (lf 169328817618980))) (node (node (lf 4764803079) (lf 127008023060679) (lf 15638257865) (lf 3187075)) (node (lf 14429642887) (lf 13893165199) (lf 9445818464106941382832) (lf 14429642887)) (node (lf 4094042157) (lf 1540282755446259734) (lf 17248952545) (lf 4094042157)) (node (lf 9224227824150620029082) (lf 6375989279) (lf 3424585) (lf 9224227824150620029082))) (node (node (lf 139273) (lf 114912455614661) (lf 13429788193594314162220) (lf 86871082516496)) (node (lf 122606352326799) (lf 101553901350691461298487312) (lf 1859795) (lf 122606352326799)) (node (lf 4228243495) (lf 123709622493385) (lf 3522835) (lf 4228243495)) (node (lf 516143) (lf 1585320401457250336) (lf 3490133) (lf 516143))) (node (node (lf 1543675923) (lf 14631420108) (lf 62129856897071) (lf 123155906297886)) (node (lf 827429) (lf 5839167571) (lf 8389615707) (lf 827429)) (node (lf 3288702993) (lf 53332555817045) (lf 3424553) (lf 3288702993)) (node (lf 46734143692805) (lf 6913040483) (lf 3490145) (lf 46734143692805)))) (node (node (node (lf 4630814725) (lf 47834058006599) (lf 127008828350631) (lf 3285391)) (node (lf 14228299922) (lf 7449747535) (lf 141303419363565) (lf 131955757547606)) (node (lf 162730942447652) (lf 119311307415701) (lf 9445872513900345000124) (lf 162730942447652)) (node (lf 1466535) (lf 53332690034775) (lf 3506497) (lf 1466535))) (node (node (lf 4765048839) (lf 127008023044231) (lf 16175145161) (lf 3416479)) (node (lf 2214764553) (lf 1712209) (lf 1007667) (lf 2214764553)) (node (lf 12685025453) (lf 122609976631495) (lf 3195139) (lf 12685025453)) (node (lf 8389107771) (lf 123710025162911) (lf 3162443) (lf 8389107771))) (node (node (lf 79174032212100) (lf 119310502125705) (lf 132507057823917) (lf 1294366)) (node (lf 270367) (lf 123709085573265) (lf 2072821) (lf 270367)) (node (lf 16040468655) (lf 1008925627905638600) (lf 3408153) (lf 16040468655)) (node (lf 4228358193) (lf 141302345490593) (lf 3424599) (lf 4228358193))) (node (node (lf 10403094675) (lf 7315529805) (lf 7449927727) (lf 116561655005256)) (node (lf 11544076420) (lf 5839151123) (lf 16980599003) (lf 11544076420)) (node (lf 7583703057) (lf 68725987057749) (lf 3162411) (lf 7583703057)) (node (lf 11953868503918762827780) (lf 59930162274341) (lf 3391845) (lf 11953868503918762827780)))) (node (node (node (lf 13221568645) (lf 56629748359175) (lf 1044962122311188646) (lf 3441009)) (node (lf 5838659603) (lf 7449862223) (lf 132507057856721) (lf 131956428636256)) (node (lf 385069) (lf 9002984002601856041108) (lf 7449862207) (lf 385069)) (node (lf 104465551376534) (lf 6510338135) (lf 3227973) (lf 104465551376534))) (node (node (lf 13355901063) (lf 1646665) (lf 62129722662989) (lf 3359103)) (node (lf 153933775552520) (lf 53331750395977) (lf 1666398938913718322) (lf 153933775552520)) (node (lf 15906218149) (lf 999917878962077846) (lf 3293443) (lf 15906218149)) (node (lf 8389107757) (lf 1008928926708973774) (lf 3293515) (lf 8389107757))) (node (node (lf 112161729912964) (lf 8560262138234951729288) (lf 139104127590605) (lf 1835104)) (node (lf 6509830161) (lf 123709085556881) (lf 16980549845) (lf 6509830161)) (node (lf 16040452239) (lf 14832853203) (lf 3522841) (lf 16040452239)) (node (lf 175926021685296) (lf 123709622460577) (lf 3178845) (lf 175926021685296))) (node (node (lf 14161207443) (lf 14027432133) (lf 131407143362735) (lf 126457259802696)) (node (lf 1368103) (lf 14698602707) (lf 2072701) (lf 1368103)) (node (lf 131953275027628) (lf 12839492374438441861196) (lf 3326251) (lf 131953275027628)) (node (lf 125907840344261) (lf 130307766132933) (lf 3539301) (lf 125907840344261))))) (node (node (node (node (lf 1204357) (lf 117111747289221) (lf 9003074085041038983332) (lf 3506535)) (node (lf 5704425491) (lf 13758931085) (lf 62129856946257) (lf 125358553464916)) (node (lf 15503581351) (lf 1531274456545771588) (lf 141304224768237) (lf 15503581351)) (node (lf 1466515) (lf 123709890928845) (lf 3506485) (lf 1466515))) (node (node (lf 13221798021) (lf 12027736546106405347334) (lf 128108608659657) (lf 3359091)) (node (lf 10671546515) (lf 16040730831) (lf 9445818464107210014896) (lf 138553901154406)) (node (lf 12483674284) (lf 1540282755446358086) (lf 17249050865) (lf 12483674284)) (node (lf 16845889723) (lf 6376087583) (lf 3342663) (lf 16845889723))) (node (node (lf 4899020807) (lf 1477220814650114056) (lf 68726792429613) (lf 3506559)) (node (lf 86441664369572614550798358) (lf 62127843385361) (lf 2056419) (lf 86441664369572614550798358)) (node (lf 3288719399) (lf 123709622509769) (lf 3514795) (lf 3288719399)) (node (lf 4228341791) (lf 1585320401457348688) (lf 3391829) (lf 4228341791))) (node (node (lf 7674638256168252850316) (lf 1695949) (lf 1957999) (lf 109961766567966)) (node (lf 368677) (lf 8855446076609906966728) (lf 140753864818904) (lf 368677)) (node (lf 7583703087) (lf 16846119067) (lf 3309863) (lf 7583703087)) (node (lf 46734412161093) (lf 9445746397715736690848) (lf 3408225) (lf 46734412161093)))) (node (node (node (lf 2483101701) (lf 1026932878649892996) (lf 1612345298024710182) (lf 3342701)) (node (lf 696341) (lf 1695823) (lf 13577312605488510795824) (lf 123159664394326)) (node (lf 3288653833) (lf 121510599237843) (lf 141304224653533) (lf 3288653833)) (node (lf 169328817618964) (lf 1135030266232520908) (lf 3408193) (lf 169328817618964))) (node (node (lf 1543626759) (lf 118210990497927) (lf 16175145189) (lf 3219847)) (node (lf 2214780949) (lf 16040845519) (lf 9445818463007429755056) (lf 2214780949)) (node (lf 7315267629) (lf 119311441748167) (lf 141304157569248) (lf 7315267629)) (node (lf 1548349) (lf 123710025195735) (lf 3457353) (lf 1548349))) (node (node (lf 4899086345) (lf 119310502125765) (lf 13429788191944442740780) (lf 109960827043856)) (node (lf 8191075032088930599054) (lf 123709085573321) (lf 1859763) (lf 8191075032088930599054)) (node (lf 7449600047) (lf 15101272277) (lf 3211543) (lf 7449600047)) (node (lf 516127) (lf 1585320401323032608) (lf 3539285) (lf 516127))) (node (node (lf 5570224147) (lf 1679437) (lf 7584211023) (lf 125354929586206)) (node (lf 6778298373) (lf 6107603027) (lf 8389615675) (lf 6778298373)) (node (lf 7583703085) (lf 68725987057755) (lf 3457321) (lf 7583703085)) (node (lf 55530236715013) (lf 15504023779) (lf 3514795) (lf 55530236715013)))) (node (node (node (lf 9463472261) (lf 56630151028807) (lf 131407143297191) (lf 3342703)) (node (lf 14228299908) (lf 6375989319) (lf 132507192107217) (lf 138552827412566)) (node (lf 162730271342600) (lf 9003002018649834406084) (lf 9445872513899808129212) (lf 162730271342600)) (node (lf 1466519) (lf 6510338139) (lf 3522881) (lf 1466519))) (node (node (lf 11208302727) (lf 963883583378350214) (lf 1080992019110461640) (lf 3441021)) (node (lf 1261025489326342152) (lf 53331750412361) (lf 811091) (lf 1261025489326342152)) (node (lf 15906250925) (lf 999917878962176198) (lf 3227907) (lf 15906250925)) (node (lf 499757) (lf 123710025097375) (lf 3195211) (lf 499757))) (node (node (lf 109960357789828) (lf 119311039013061) (lf 139104396091597) (lf 1638472)) (node (lf 6509830175) (lf 123709085556937) (lf 2007269) (lf 6509830175)) (node (lf 11745419407) (lf 6376104027) (lf 3424537) (lf 11745419407)) (node (lf 4228358177) (lf 123709890961617) (lf 3473751) (lf 4228358177))) (node (node (lf 12013707411) (lf 6241755205) (lf 13503521126143398363182) (lf 117661166649416)) (node (lf 15302230181) (lf 14430150867) (lf 16980598971) (lf 15302230181)) (node (lf 132503030849681) (lf 68725987057741) (lf 3195179) (lf 132503030849681)) (node (lf 11953940561512800755716) (lf 1603340847750594596) (lf 3424613) (lf 11953940561512800755716)))) (node (node (node (lf 11074117765) (lf 56630687948871) (lf 1071984270166769830) (lf 3457393)) (node (lf 2080563207) (lf 7449731087) (lf 132507057856689) (lf 126459138850916)) (node (lf 163831125229612) (lf 9003002017000365523092) (lf 210014909087838) (lf 163831125229612)) (node (lf 4228358203) (lf 53332690001951) (lf 3293509) (lf 4228358203))) (node (node (lf 13356032135) (lf 44535120453701) (lf 62129722662957) (lf 3383707)) (node (lf 153933775536136) (lf 62127843418185) (lf 2056437) (lf 153933775536136)) (node (lf 15906349229) (lf 999917328870719638) (lf 3326211) (lf 15906349229)) (node (lf 12685099180) (lf 1008928926708908190) (lf 3342667) (lf 12685099180))) (node (node (lf 96217938927759) (lf 8560262142083443769480) (lf 139104127590573) (lf 1867876)) (node (lf 794657) (lf 132506252353737) (lf 16443547861) (lf 794657)) (node (lf 1450033) (lf 16846135515) (lf 3162395) (lf 1450033)) (node (lf 175926021685280) (lf 9445746397716005191888) (lf 3277149) (lf 175926021685280))) (node (node (lf 14161240211) (lf 14832771277) (lf 131957436235982) (lf 131954818023496)) (node (lf 6912598055) (lf 14430134419) (lf 1711436586065690716) (lf 6912598055)) (node (lf 1466419) (lf 12839492372788973043788) (lf 3375413) (lf 1466419)) (node (lf 125908377215173) (lf 9003074085041039229124) (lf 3359079) (lf 125908377215173))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc9a355c219064d 0x17a2356c21f0736 0x1ac62ab86af8c56 0x13ac29146b38792) (w 0x1ade17683288d6b 0x17d235cc4b30a45 0x1aee30d85f58c6a 0x154c2a585d10659)) (q (w 0x1afe1cf86bd817a 0x12fe28c84bf0a2d 0x63a28bc39f0659 0x18fc2e84519811e) (w 0xcb42d4c5a90d83 0x18ca361c219048e 0x1b1e2f386c58c6a 0xddc364c3c909fe))) (q (q (w 0x12400146cb888a 0x130420346cd8086 0x133c20d44038806 0x1b3e2348520880f) (w 0xc6c2288025041d 0x137427a8511062e 0x1d406246d185f2 0x1b5636085528da7)) (q (w 0x12ec19446d78652 0xc8426183188db3 0x1444264831a8633 0xbb4184432189ba) (w 0x1b7631f863c8db7 0x149228bc0a10a2d 0x149236fc54b0c7a 0xfb420546e18c82)))) (q (q (q (w 0x76c36f858c8dc7 0x174431f85c48dbf 0x1b9e31a858e8dcb 0x1792374c62f0b6d) (w 0x1bb631e86eb8c7e 0x189c25e46ef879a 0x135427344bd8a96 0x1bc626c84e68c4f)) (q (w 0x16342a5863d0a45 0x1bd631585828de7 0x175a37bc62f0aed 0x171a2ebc6050c42) (w 0x1bee2f386f98c6a 0xc9c375c6eb0ba1 0x1bfe2a5857e8dfb 0x17b2380c22d0839))) (q (q (w 0x1c162ca87038bde 0x1b9c2c04707879a 0x1c2e116833a8e13 0x642386c4eb0a3d) (w 0x1c3e2e685470b0e 0x147a388c3b50671 0x1c5619387138966 0xf3a38bc5470c8d)) (q (w 0x1c662e385430bce 0x148238dc1fb062d 0x163c0f1471d89d6 0x1c8631f858c8e3f) (w 0x18f42a5858d03c1 0x64a392c5210e47 0x76e0ed85910dea 0xf32393c2df07d1))))) (q (q (q (q (w 0x1862394c5430bce 0x1cb62ff872b8c7e 0x16f2397c451097d 0x47c132857b0bc6) (w 0xa6c14f87148e63 0x47c2a0857c8537 0x15f635c8326853f 0x149238ac4b907f1)) (q (w 0x18d42c0473388d2 0x1cde22b84be8e6b 0x1ce62e685ef0b0d 0x172a39dc70f0615) (w 0xfe418585f90c42 0x1c86390863c8e7b 0x78a391c7230a49 0x1c64186473f8e12))) (q (q (w 0x1d062f785cc8e33 0x14523a1c4d10675 0x10e425f43d587aa 0x1d1e31f85fe8e8b) (w 0x148a3a4c4f10a45 0x13d41b4474b896a 0x1d3e25d830a8e9b 0x18f22bdc57b023d)) (q (w 0xa0c136472b8e56 0xaa43a9c35b0ea3 0x14423aac3e707d2 0x12d40c84757898a) (w 0x150c31e85810a46 0x1d662c6858f0a96 0x1d6e119822b0ced 0x63c37ac6f50c6d)))) (q (q (q (w 0x1d7e31586368ebb 0x1d860c986f50a05 0x3b40b9873f0325 0x1d9627585028ec7) (w 0x1d9e0af80d303c5 0x1da615a804104c1 0x1dae21c84eb0a01 0x1d4e18e87530635)) (q (w 0x4943b6c36309f5 0x1b9e37386328edf 0x18d42b5477183be 0x18ac2c847738b02) (w 0x1dde0f187758ada 0x1de626985090635 0x9b23bdc1ff0809 0x13e4269477d85f2))) (q (q (w 0x1e061ce83268eff 0x63a3c1c54b0ba2 0x1cc00547858976 0xc6c19c80250f0f) (w 0xbdc1af8363062e 0x1e2e09284fa8f13 0x11dc13286e90c21 0x17523c6c1cd0dd3)) (q (w 0xc9c32185d58c56 0x1e4631585ac8f1f 0xf3412485e98bd2 0x1e5631485368f27) (w 0xffc202813d08c9 0x1e66315856c8f2f 0x99400187950b71 0x147c0e684768f2b)))))) (q (q (q (q (q (w 0x13ea3cdc4eb0d6a 0x6ac27d41a7834e 0x1b1e36385028f3b 0x82c3cb479f879e) (w 0x1e8e31985008f43 0x17123d2c6290b71 0x18d42d547838f06 0x117420047a78b8e)) (q (w 0x1eae07683f88f53 0x134a29fc5410a7d 0xf042974541830a 0x1ebe2f785d88f5b) (w 0x134a3d8c0ed0229 0x3b41fd47b389ea 0xf2438281de8f6b 0x1bf637e83c88f6f))) (q (q (w 0x1ee60c7870903bd 0x9b23ddc2c3079d 0x12b425382a308b6 0x1b1e36383c88f7b) (w 0x145e33985170d29 0x1efe25681370949 0x1f0626c834509cd 0xd4412884ad0d15)) (q (w 0x1f1637385008f87 0x1f260dc87c783c6 0x12940af843901be 0x1ddc08c47cb895a) (w 0x14c06f81730372 0x13ac07e87cb0d2a 0x1f360b981188f97 0x9242d885470ae2)))) (q (q (q (w 0x1f4602987cf8586 0x8dc33b82a30f95 0x105c01f868306a2 0xf323e5c41309ce) (w 0x17b428f8501090e 0x150c2a3863d0c66 0x16342c785950a96 0x5cc0f1448789d6)) (q (w 0x121e0dc84870bdb 0x1f4e0dc84430a01 0x121e1ce80df090d 0x78a35fc0a10d7d) (w 0x198c0dc84ad02be 0x1e7426947d58b1a 0x152c2e8832705d6 0xa8c15480d10faa))) (q (q (w 0x84c11e823704d6 0x10e43e3479d89fa 0x19fc25684a502be 0x105c20982a30456) (w 0x10e42a187a28f8f 0x1a2c0f184a50b1e 0x9443e1835102be 0xfc0dc87c7046e)) (q (w 0x1afa128c4170826 0x174428b47a380a6 0x10e42c684a50a96 0x6e406f87c903c6) (w 0x12b43d186728a2f 0x145e06f851702be 0xa8c28b82ad0f39 0x37c128823d046e))))) (q (q (q (q (w 0x6640cd8195090e 0xfc10984eb073a 0x105c27387cb082a 0x17bc2d842518826) (w 0x157228bc571090f 0x1f0432c455d8a92 0x1962128c41304a2 0x922128c25109b2)) (q (w 0x12cc184479d80a6 0x151c31b85cd0a06 0x151e2c185870a8a 0x14e42c1c579023d) (w 0xa2e6c0030a6e 0x1f0e29c87a38a6e 0x12ec2a285c90611 0x151c281818f0c6e))) (q (q (w 0x172626b83fe8a8b 0xc223e3c555017d 0xc223c1c2ed0f06 0x14c32b47cb8976) (w 0x1ace35980be8fab 0xdd43ebc1b90a89 0x9462758251011e 0x1a823ecc3670101)) (q (w 0xe8c33547db8fa2 0x9f410647dd873a 0x1f8617e877e8fbf 0x91a3f1c02701e9) (w 0x23c3eb47e580a6 0x185e14f86168faf 0x1f9e15a84390951 0xc308862f0a69)))) (q (q (q (w 0x13ac3eb47e988ee 0x13fa3f5c3750faf 0x1abc2b644ff84f2 0x15242b946af879e) (w 0x1fb616182488ae7 0x15242c447ef80a6 0xb1435781128a93 0x14c3e7865302e2)) (q (w 0x151c0c742c581be 0x16e41324547896a 0x1abe37385048ca7 0x18cc18384b30a05) (w 0x187a183c5430b8e 0x187e2f585c78c42 0x7ac1e785e90489 0x13dc2a047cf8586))) (q (q (w 0x12b43df8151024e 0x1fc602080be8f7f 0x1fce2c086350aa9 0x3d23fac0270419) (w 0x83414184bf0272 0xb123fbc5c9004e 0x129c1b5827f00ca 0x17d42d542c5897e)) (q (w 0x1a840f587e507f6 0x7c162843908ae 0x1f4407280f90036 0x129e22e87f6858b) (w 0x49c0ab81510589 0x13dc07e84610a16 0x1f6c3e7866282af 0x84c1b5827f094a))))))) (q (q (q (q (q (q (w 0x12fc09c80f6858b 0x9b42538157058a 0x37c0ca84d309ea 0x135418280fd0426) (w 0x104c273832f0cae 0x8cc1168415082e 0x5cc3d840f789aa 0x16cc2b9811682af)) (q (w 0x1f4432b42c58fca 0x3dc29386630426 0xb1207bc0fd045a 0xb1602987db03d6) (w 0x16ba253c08f0321 0x16be2ac850b8c42 0x1e9c18547cf817e 0xb0c164864e8fef))) (q (q (w 0x1fe610987d08593 0x1fee10980fd0fa1 0x1fb602987cf0fd9 0x1ff629c85370d99) (w 0x195a3ffc45f0801 0x12fa3fdc7fb045a 0x1ef613f87bd026a 0x13dc136812708ae)) (q (w 0x41c0ca84d309ea 0x149c273832f0f7e 0x105420b84130cfe 0x200626a8233045a) (w 0x1ef623087bd0f7d 0xb163ed80ed0589 0x9b409387a90f7a 0x65426984f509ee)))) (q (q (q (w 0x135407e821309ca 0x105420b84130672 0xb123dec1070466 0x139c293826d0f52) (w 0x135410982fd065e 0x141c20082c4865f 0x139c293819509a6 0x1ef2162c4d501fa)) (q (w 0xcbc16283310666 0x105420980fd0426 0x3dc3fd88010466 0xb1637c855481ef) (w 0xcbe29985310005 0x3de3f580f70cc9 0x1564199c6210add 0x1ea636a832a8adf))) (q (q (w 0x17662ec87170a3d 0xf3425a8781052a 0x994076839b094e 0x14e42cd85b903ee) (w 0xc29885370a66 0xc2c0218049013a 0x17142f280bf0172 0x23c17685530afe)) (q (w 0x14c61b6837301be 0x129a299c0990659 0x18cc3b247178a92 0x1e0c32d47bd8a86) (w 0x14c23c1c08f0426 0x2fc18583cd0486 0x152c2a985c50bca 0xbb41ce87810ba2))))) (q (q (q (q (w 0x1e0c04780df0426 0x14c631585568487 0x1e0e05c85578b22 0x90c32d47db83c2) (w 0xe7437e40f781ee 0x1bf61a882368487 0x6943fdc13f037d 0x134c18785150a22)) (q (w 0x11dc0e48616861f 0x200628f8523029e 0x1962401c22b0cad 0x200c11b880586a2) (w 0x139c2f283cd0586 0x201e26a8413007e 0x202605f87f30321 0xc366808b01d6))) (q (q (w 0x47c2bc85390a6e 0x13dc093812901be 0x28c26981c9039a 0xbac25d82f50d72) (w 0x174431e8327065a 0x84c1ce88070a96 0x65419180f7082a 0x14de08380df09aa)) (q (w 0x195c02986bf0ca9 0x1efc264830f01a2 0x6640ca819b0cc6 0xab415182a901be) (w 0xf041098355046e 0x1054402803f0646 0x135420984e701ee 0x1962187c537082e)))) (q (q (q (w 0xd1432d40f781ee 0x104c273830f01ee 0xe7432d430f89aa 0x14e61c2826c8a6f) (w 0x15e618e831b0506 0xc5c29cc38d0a71 0x15e4039800b004a 0x8cc1a282f70672)) (q (w 0xe4c29b84d5007e 0x15e617b83388a6f 0x19da366c19b0cb6 0x200a3dfc6950fa2) (w 0x8dc07e87d18ff2 0xd141a88663007e 0x1fe618780f70a4e 0x198c19187d1046d))) (q (q (w 0x14c3e787e48fa3 0x20c18b81e501be 0x195c26987790a12 0x1f4436687bf066a) (w 0x105401f80fd0426 0x65418780f70a4e 0x9b219ac4d50ff2 0x134c27a85090e36)) (q (w 0x2fc3b483cc8a13 0xe3418c80df0106 0x1422366c5e50aa6 0x135436687698efa) (w 0x1b340fd87688d9b 0xbac28446cd89aa 0x1b342a585d10f02 0xcd4116822b0cb6)))))) (q (q (q (q (q (w 0x104c10987f9032a 0x3dc29b84d5082a 0x82c202430f861e 0x1426013800a866b) (w 0x2f229bc5570179 0x22c05f46cd80a6 0x14040af87e68ed3 0x179431881e3079a)) (q (w 0x3b408b47798b1a 0x1efe25a85028efb 0x150c2c08633031e 0x157e316855e8f9f) (w 0xcb4375c6eb0799 0x16be2d780bc8fa3 0x1df23f3c30f0cc9 0x14c32f80bf0ade))) (q (q (w 0x1b1c1b58317040a 0x1e243a9826d0106 0xce4269839309d2 0xbdc32b819b032a) (w 0x3f41168233068a 0x3dc26c8415007e 0x1d4e3f381b901be 0xef615483630779)) (q (w 0x18cc02085430f8d 0x9fc041850304c2 0x7ec18b831d06d6 0x1ca22a1c4e90992) (w 0x200428f8581052a 0x152c076863d0326 0x20c0ff87790cbe 0xc5c242839d0252)))) (q (q (q (w 0xd7c29781270636 0xd442a1826d09f2 0xfc1e082370cb6 0x13240dc80df09b2) (w 0x34432a435f89d2 0x14c00586bf00ea 0xc6c32d8657004a 0xe3a2a1c03f0426)) (q (w 0x150c18b454b8782 0x13640cd81990a96 0xef426484e501be 0xab413582670782) (w 0x1f9c3a9835f0456 0x105c18780f7020e 0x2f21afc4090826 0x1dac25443bd8faa))) (q (q (w 0x163431881e302be 0x20c18f45438372 0xbac1b5854b831e 0xe743c083c90976) (w 0x162431986350bce 0x196a2c4c63b0b32 0x10e428085890466 0x6e40f1815f0952)) (q (w 0x37c2a1863f0ba2 0xf04187852f09d6 0x105c07b84d90546 0x16263f382130826) (w 0x152e25d82eb0a95 0x1a4435fc0530ef9 0xffc2a587810cee 0x1404281843906d6))))) (q (q (q (q (w 0x18ac2c086330ada 0x16242c785910c6a 0x150c31f85d109d6 0x104c10980fd0a5e) (w 0xc3c1e08417082a 0x8cc15180f709b2 0x1f9c0dc80df0456 0x152e1ce875a8a87)) (q (w 0x16ac2f383c90fca 0x150c0f280df0426 0x15b63f381b90f7a 0x160617d818709a5) (w 0x14c3f285170ef9 0x27405187a28b13 0xe742dc86bd0c52 0x14c2c4869104ca))) (q (q (w 0x184431e879a8b13 0x16dc3bc862f0c7e 0x10242a5826509d6 0x342c48485051e) (w 0x1eb42c0800b0416 0x15b41bb836f06be 0x1f9c0dc854303ca 0x104c01f821301fa)) (q (w 0x13641878417082a 0x37c119828f01ee 0xdbc17982428a87 0x150c12886648a97) (w 0x1f0437e4251861e 0x8da187c4d909ce 0x150e01f82510ea6 0xb6432f87630cc5)))) (q (q (q (w 0x6401182610ef6 0x90c1b583190106 0xbac17c820104da 0x196c2c084d30016) (w 0x8b420a821306be 0xc3c0dc80df032a 0x150c1a8803f04a2 0x1f9c07b84d90826)) (q (w 0x9463f183fe81ef 0x33a187c63f0ad1 0x15dc08f40cf80ea 0x185c23b435f8c5e) (w 0x10561ba86588827 0x6a60d581a909a5 0x70a0d5c17103c5 0x12320e0c1c10246))) (q (q (w 0x91a0e1c51f0e56 0x79418c45178a2e 0x15b62b981148a87 0xc722bbc78303c5) (w 0x73c291458985ee 0x12e41fb45b98756 0x46230bc1910ba3 0x12dc205463380a6)) (q (w 0x1bf6234851e8c6b 0x40c08f86f70ac9 0x10941f7841c8def 0x1cae3d3824a8e53) (w 0x1d4e280875f0bed 0x1d7e17e83af066d 0x1dae05482ff0675 0xc22054c0a90015)))))))) (q (q (q (q (q (q (q (w 0x193a3bcc6b70dca 0x181a3c1c053009a 0x12022d8c5b10bde 0x11d439847898556) (w 0x1cb4205479b88e6 0x16a4123472d891a 0x1e8e1f7841a8b53 0x12423d3c62b0c39)) (q (w 0x1b9419547ad8c32 0x1ef617682190db6 0x102a35dc6bb0919 0x12c420547c788d2) (w 0x17de31585f68fcf 0x18f22fdc5ef0bf5 0x1884302463d8dfe 0x1bfe16983e68c0b))) (q (q (w 0x1fe616983b307cd 0x1402187c30f0bfd 0x18842fc45ff8876 0x124c3d385ac8bf3) (w 0x14602882c70496 0x97a2bcc3410af1 0x114428945ad80aa 0xe601c841c8c43)) (q (w 0x1b7a29fc53f0005 0xfb420646df88d2 0x200e3fb82468f4f 0x1b7e1d581cf0dbd) (w 0x103a2cbc5990b2d 0x5f2402c21907da 0x7fc07c48078266 0x17ee2fd855a81f3)))) (q (q (q (w 0xc6a301c62b0c05 0xe4c1f1462b8712 0x1de617687789017 0x16e2406c3fd0a21) (w 0x1e942ce45b989d6 0x1dea2cec1f704ca 0x136c3ff477b89be 0xcd626f83348f4b)) (q (w 0x1e8214dc3a90535 0x5d402847a189be 0x5d629e800280a3 0xa29ac5350005) (w 0x153403840038a76 0x47e2ba811e80e3 0x99229dc5b504c9 0x16ec132453d8b6e))) (q (q (w 0x15d62de82648a9b 0xa82132c5bf04c9 0x18fc2b142a18b82 0xa8631f82a08ac7) (w 0x1c22adc5ef0ab5 0x18b408f40718b32 0x14ee316853a823f 0x14f229ac62f0a69)) (q (w 0x18a42d2453d8c5e 0xe30a80028b33 0x167a2a6c6150a99 0x178c0ba459f8bc6) (w 0x15d62f1857482eb 0x1b422b0c58b0ac1 0x3b430b458b84d2 0x3b438a818c8b4b))))) (q (q (q (q (w 0xbec100800a8b6b 0x16ee0dc86648b6f 0x16f60c181810b99 0x16fe0c9818f01d6) (w 0x16d639a85f50b69 0x15242fb85d10319 0x10ec280863b0c6e 0x4fc28a45c181da)) (q (w 0xa1426485d188c6 0xc8426e831b0632 0x86c3e145e38712 0x17be194832d05ea) (w 0xfda2e8c5d10a21 0x12c430ac5850bf2 0x10ec07685c1031a 0x18a60f2831e8c2f))) (q (q (w 0x17062e084b50c2d 0x1e5230bc0df0f75 0x92a316c2f105de 0xb14186462f8586) (w 0x1d3c0c742c5817e 0x151231fc7350df2 0x4042e645458a8e 0xe5c3a4454781fe)) (q (w 0xaec16082648b9b 0x1c56264833a8da3 0xf321ccc3990791 0x17c431284910a3a) (w 0x29400185508a3b 0x15d4306844e8007 0xdb41cb83c88aa3 0x1d3e1b587448e93)))) (q (q (q (w 0x2e21ccc36d0731 0x1c6a3ddc0870136 0xee4136471b871a 0xfb43e347ff8776) (w 0x10c04f80bc8f8f 0x13be2778502901f 0x1482054c0ad0151 0x170a0a5c1490296)) (q (w 0xb2e165853d8a7a 0x9b22e1c12f0899 0x14fc2d048118452 0x205600981f51027) (w 0x103a277c1b309dd 0x23405f40338066 0xa7420548178092 0xc4019429d852e))) (q (q (w 0x9dc13d83fa8067 0x170c14f860e87f7 0x72427985228b87 0x206e11684189033) (w 0xe841e682950a3d 0x207e0e481de903b 0x5d2410c1070339 0x1bc18448238092)) (q (w 0x12408d406f810e 0xd0c385408781de 0x156c05c482585ee 0x20a62b7811a904f) (w 0x12c440e482b817e 0x20be055819c905b 0x20c610983930679 0x1482309c61308ed)))))) (q (q (q (q (q (w 0xa0c1c7483389e6 0x18342254835863a 0x1ac405e460d8aea 0x6ce0d9881e906f) (w 0x207e0b081690af5 0x20e623d81070835 0xcea41dc5e90495 0x77a117c22f015a)) (q (w 0x1bcc0ef483d8b2e 0x206640c87308de7 0x2fa0e8c1d1024d 0x13d413645578aae) (w 0x2106233851e907f 0xc6c18e8283041d 0x2116135838e9087 0x2fa3b8c7710ec9))) (q (q (w 0x205c3e145fb8bf6 0x91a407c80f0f76 0x13ac363484783ca 0xc6c3a8831c9093) (w 0x1f163e281de8ea3 0x212e1d083970ae9 0x1d6e23c875b083d 0xc6a426c6f90615)) (q (w 0xf22427c2f7068a 0x15bc05e47058e0a 0x21461ba83c88adf 0x214e05f86b10799) (w 0x78a41dc83b078d 0x1b9c0f146af8d5e 0x8a41dd833690ab 0x97c00e825890af)))) (q (q (q (w 0x846108825890b3 0x216e0e783a30e45 0x1bee1e486fb0611 0x147a42ec2ff0015) (w 0x1c8a376c3c90dda 0x180c2c8485f839e 0x218e153848090c3 0x83a432c213066d)) (q (w 0xa741e64867850a 0x89601a8224853b 0x21a614a82910815 0x6e4280429d853a) (w 0x21b61c0826c90d7 0x112e08f860b0895 0x19c034801700b9 0xaa411d401780be))) (q (q (w 0x17e26c831c80bb 0xf52034c22d0ed5 0x14ac28843d387a6 0x182e1c4831887ab) (w 0xe23b5c4510a21 0x105c0854037806e 0x8e201cc03f02b2 0xf3a20bc3390552)) (q (w 0x3e2437c4910c3e 0x166c0fb40f98402 0x3dc20d4871865e 0xfbc20048738832) (w 0x10941f785c890eb 0x21e617b833a90ef 0x3e61a880f90631 0x21ca43dc1090e51))))) (q (q (q (q (w 0x147a43ec42507de 0x28c29f487f88de 0x9942f78881813a 0xa6c15048838ca6) (w 0x1b74360846f042a 0xa862eb840a8537 0xc5a2ebc1e5062d 0x7fc18b488585ee)) (q (w 0xe2425f4887869a 0x222e16f84ae9113 0xfda446c0ad10f1 0xd64184488f87da) (w 0xfbc269435986ae 0x161a449c4d71123 0x6e42e04827904e 0xc5c012831a8b83))) (q (q (w 0x63a44ac4d9004b 0x4f407a48978e72 0x226e0ff831c9133 0x84244ec22d04b9) (w 0x1374315421190b2 0x15b62b685fc913f 0xcea450c5490bf9 0xce2451c3390552)) (q (w 0x15fc0c748a5868a 0xd2438848a7897a 0x22a621684e68e23 0x18ae26a834f0c55) (w 0xc7618d82830639 0x139a41ac8350635 0x109427348ab8852 0xcdc01e8338915b)))) (q (q (q (w 0x22c617b8345115f 0x22ce1a4852d09cd 0xc8430583fd09cd 0x226e26f889a916b) (w 0xd0c38dc4dd0e35 0xd8418d48b785ee 0x35c1e448b986ca 0x1dae26d876a9177)) (q (w 0x77a45ec4c9115d 0x7fc18c48bf81aa 0x5060a084649183 0x18823a6c3af0e99) (w 0x225c185462189b6 0x230e39a818e912f 0xa0418b84c90a21 0x1242462c4dd04fa))) (q (q (w 0x7fc12c48c782e6 0x8a416884311193 0x233611c83369197 0xce2442c1ff1109) (w 0x22641ff48cf85fa 0x130c44cc4cd080a 0xe2426e831691a3 0x235609d80f491a7)) (q (w 0x217246bc1b903bd 0x217619e8339046a 0x99246cc1550901 0x1bc246dc27b06ae) (w 0x13ac36446f1869e 0x172409c87e28d93 0x1cbc28884c70802 0x14fa397c52708a2))))))) (q (q (q (q (q (q (w 0xc1a3f1c0890122 0x1cc067430786ea 0xe0c17e874c819f 0xb3c16b826c8e9b) (w 0x4fc0d18126859f 0x63a0d1c5150a22 0x137c44248dd8b7a 0x1e8e08387a2910b)) (q (w 0xca246fc43907ed 0xd0c44d47138e26 0xacc24048e185ee 0x23961c986fc91c7) (w 0x239e275839d0a3d 0x1d12474c35309cd 0xc4c43b4745835e 0x150e041854291d7))) (q (q (w 0xdfa476c2a507d1 0x12cc3c0437f84e6 0x124a477c81d0522 0xc22478c27b04e6) (w 0x1d9c1f448f38e72 0xa2c0a047679116 0xa2e26c884e8283 0x2212427c2f71149)) (q (w 0x137c44348858686 0x222e13f88c4910f 0x162a452c3431195 0x36442d458b870a) (w 0x1cbe26b872e90b7 0xa6a422c2671089 0x1c04b429b8752 0x10bc3974095812a)))) (q (q (q (w 0xa6e15c829a812f 0x1cbe1b6837304c9 0x6423d5c3ed0f55 0x10c08b48c581e6) (w 0x1ce40c948cb8202 0xdac0d783090e73 0x12fa47ac5110a26 0xa0c3fa48f7850a)) (q (w 0xcaa47dc40111f3 0x23f610c82f5013a 0x23fe0c888a107f1 0x240605c86d50d6d) (w 0xca2481c2190815 0x87c3ca4905813a 0x1adc193809d120f 0x242e10c832a9213))) (q (q (w 0x21fa476c8ed07c5 0xd04469487f8966 0x243e2fa85a4921b 0xe9428f49118a92) (w 0x169c113491389e2 0xea439845a78a7e 0x60428c4915874a 0xb7416a826c8a33)) (q (w 0xf3413983c885ab 0x189e293862685bb 0x22fa48bc2b70e61 0x2ac38848bf839e) (w 0x11bc23986a49233 0x1d2c06c87b89237 0x177a48ec1cf0746 0x32248fc37f0a9a))))) (q (q (q (q (w 0x1f8c06180c7005e 0x15842ee837f0112 0xb7414a82650a76 0x16342b183c9079a) (w 0x3640ef85950e06 0x13cc2e686b50a4a 0x24740e783a30a46 0x22610e840e805f)) (q (w 0x1e0414c821b0fd1 0x5b439840c38d56 0x3b434840c78596 0xbc41e86488193) (w 0x12a2017c0d9039e 0x1bea06cc13d0266 0x23da0b6c39506da 0x3b40c842838506))) (q (q (w 0xdfe2fc87aa852b 0x1962207c4cb0ead 0x17741bd44a9811e 0x28448044f38a76) (w 0x4940df453b81aa 0x79c3ca41258242 0xc6400c825a8ac3 0x3b408d425b8402)) (q (w 0x194c2cc82268ac7 0x166627586ce844f 0x23c05d45dd8dba 0x1f8e2ae80ba8eaf) (w 0xfda3f4c0ed0325 0x1dcc0c6456d8ada 0x6741098532907b 0x1002210c4210a67)))) (q (q (q (w 0xd4c11b425184a2 0xbdc48648f78692 0x137417b8024921b 0x3540f0491d8712) (w 0x1b742be4921839e 0x6dc14f457d8d82 0x1ae435549238362 0x772492c6c10dba)) (q (w 0x60c2a347098e12 0x22bc46649278302 0x24a606f81e0919b 0x1cc2495c0530235) (w 0x62c0f1492d88da 0x1ec418787a6925f 0x24ce0f989089263 0x1bb42f884b50e2d))) (q (q (w 0x5d42b349358792 0x24de10c87c68acf 0x17fc24681d50d9d 0x181436286190c8a) (w 0x11a421d86010e8e 0x23c31f443b89d6 0x181638281e28bff 0x191621f843d0e61)) (q (w 0x1f1a382c78f0df9 0x180c481443b8876 0x1bf43828643096e 0x632382c21908d2) (w 0x1dd408d478f81da 0x1c840ee477583c6 0xec11c45998b32 0x240e0f5830a8077)))))) (q (q (q (q (q (w 0x147a49cc1810319 0xc9a1d0c3a108e6 0x24ee10c82f3074a 0x46a49ec1830005) (w 0xb32074c0e902d2 0x9dc1e742cd8a7a 0x20ca29ec2bd0496 0x11bc248493f8392)) (q (w 0x14c12542938526 0x25060b981dc8497 0xf241e6836f0da1 0x251627586fc9287) (w 0x235a4a3c6d10799 0x177c1be48d781be 0x177e13b854d8a9a 0x15ea4a4c373079d))) (q (q (w 0x1b3a4a5c1cd0392 0x3f4208494d8fce 0x2546258840c929f 0x10324a9c4690dfa) (w 0x124a4aac14d029e 0xdac1e749578262 0x10c05180ba92b3 0x25760ba894a92b7)) (q (w 0x220429f82230655 0xc9c14c870c92bf 0x111c28049618752 0x46c0a3810292c7) (w 0x22043974147822e 0xd601a811692cb 0x1bf24b3c4e90a3d 0x904438496989d2)))) (q (q (q (w 0x9042ce496b8022 0xcac05d82970022 0xc2c13b86b706b2 0x64a120c2ed0612) (w 0x1d2a1acc1b701e2 0x6ec4b1496d83ae 0x25be084841c92c7 0x122a4b8c565028d)) (q (w 0x64a4b9c2910532 0x46a4bac0e7036e 0x74c0e84977825e 0x64c098844c83a3) (w 0xf32098c0ed0b4a 0xb6c136444d8522 0x58c2c1497985a6 0x6d449c416382d6))) (q (q (w 0x71c0e5858282d7 0xc2c13b8870838f 0xb401a41cb8612 0xc40148116806b) (w 0xc2a01ac0350656 0x1532438c3090bbe 0x7c46a48f191e2 0xa4c1ab88f0803f)) (q (w 0x6260c484bc8527 0xd5e1fd835706f9 0x3d21bec42307fd 0xfbc1be43fb88be) (w 0x23560b9849286fb 0x141237bc14d0ded 0xb419545058372 0x23c625a818c805b))))) (q (q (q (q (w 0x24e60d881b70af5 0x12fa478c8f10a05 0x540e541398272 0x25f60f9879492f7) (w 0x14820f6c1ed0ac1 0x13c42a6456188e2 0x9b24bfc21f0dfa 0x52c0ee43b7876e)) (q (w 0x2606238848c8297 0x16a610c85a9064d 0x12424c1c7890835 0x29c32a44918c3e) (w 0x187e23d841a814f 0x15324c2c2e507d1 0x11a43f3498783e2 0x16a61c985a88fcf))) (q (q (w 0x176a4c4c5970c49 0x8343cb47e38fc6 0x263628582489317 0x263e22981fd0805) (w 0x26461c1838b04d9 0x23740a5c1cd0295 0x15240c9835901e6 0x18fc2c786410b9e)) (q (w 0x59c4c049938616 0x984151823a9303 0x6242e2499584ba 0x9020c4c30b0e7a) (w 0x161c360855b0e82 0x12c415042418afe 0xa8638282190d56 0x8324cbc469073a)))) (q (q (q (w 0x1f0c0e3499985b6 0x266e16d83e8838f 0x1c9a2abc55703bd 0x35405c472786a6) (w 0x241e1118906933b 0x6440e580150615 0xc224cfc7350df2 0x261e37c830b130e)) (q (w 0x264a4bec1f112f9 0x25f425c84b50312 0x10f44c041898306 0x14fc3e182650b06) (w 0x6dc0d88549118a 0x25f418588970b9e 0x174c01680ba8b07 0x2592016c0a30aaa))) (q (q (w 0xbb4185830903e6 0x124e0b38492912f 0x6244c3861b0b05 0x23144b283c88b07) (w 0x173c37c85490bce 0x259606f808f112e 0x6c41fa84930af5 0x63c253830b02ea)) (q (w 0x1be42e38359118a 0x17c42f385eb0a92 0xbb44b282bb079a 0x28c04e80df011e) (w 0xc9c36886ea8927 0x274008896b1102 0xeac29d46eb8146 0xaec377851e8757))))))))) (q (q (q (q (q (q (q (q (w 0x124c25a818908de 0x240405182ed02da 0x62604780df073a 0x133c0c2861f024d) (w 0x64a249c1d1033a 0x1cd437c863f12f6 0x187e0f1858f0a77 0x19722efc5df1099)) (q (w 0xafc2a6484d8a52 0xa8623482a0857f 0x242c3de85df0ba5 0x2844ce454d85da) (w 0x1ef630086e28bbf 0x1cea420c84110e5 0xc224b2c0ed03d6 0x11f4136470f8e1e))) (q (q (w 0xaa415183e488fb 0x25ae3c4887a8553 0x28605080d71201 0xdac32389670a29) (w 0x259e35b87790f5e 0x46c2d28489078d 0x15cc2a485f90bce 0x2cc2e785cb0df2)) (q (w 0x3b404789350612 0x192448886408913 0x12fc27484390a3e 0x259c244836b0a2a) (w 0x1226047839d05da 0xdcc0e586e51211 0xbb40b686fb102e 0x241c3e346e5811e)))) (q (q (q (w 0x12e439e49099226 0x1ada49ac9651223 0x3f439447e38fc6 0x10b447449658426) (w 0x3b40f5893492cf 0xea41d281ec926b 0x20a641480ba92f7 0x25f6051809d03d9)) (q (w 0x16921f3c0d307cd 0x173c2e585490bf2 0x2861cf80a09303 0x15242fa84390b49) (w 0xdac2ed85d3097e 0xe7e17687790652 0x3024c3c9810611 0x166c0c781a10abe))) (q (q (w 0x72c0fb818300e2 0x12402186f90616 0xdb42ed85d300a6 0xca43f1824106e6) (w 0x2841ce82ed0ef2 0x2cc3754071811e 0x6862a481928183 0xe7c35b81af0bb6)) (q (w 0x20fc2e8424181da 0x64c3a285a4873f 0x1ade21988e88abf 0x1bae04888f31189) (w 0x1baa3a2c973044d 0x24604881f31222 0x136c1ff83fb0809 0x1d1c36e895287f7))))) (q (q (q (q (w 0xc243a785a48dd7 0x1d3e39a86f90bea 0x1ef20aac1550f45 0x115c13647798e9e) (w 0x1fce3f981928f7b 0x13dc439847b024d 0x1bea23dc459098e 0x11ec28a836b011e)) (q (w 0x1bb223dc0df05da 0x131c274887308ce 0x11ec25f851306d6 0x259c32e839d01be) (w 0x12fc22c812688f7 0x145426384f71072 0x10a423d86568a27 0x1e04226889688f7))) (q (q (w 0x161c36087410e06 0x23c0c989010afe 0x37c1ce82ed01da 0x1974462c1af107f) (w 0x195c23d865f12ce 0x1a6a23dc4d50a4e 0x37c37d48e986a6 0xbb41b588f3811e)) (q (w 0xb441364953873a 0x5640a884ac92e7 0x54609381d1033a 0x1cc43cd821f0ef1) (w 0x49c0a881450ce2 0x5b41b9809912e6 0x23cc0db81b11202 0x23c41f80df0756)))) (q (q (q (w 0x19ba3bcc39d05da 0xeac04c82d102a2 0x1de4047807104da 0x115c26584f509ee) (w 0x254c25f851508b2 0xc8c18283c106aa 0x54629384d509ce 0x17e44af860f0261)) (q (w 0x173c2e581830a92 0x7c40f983090e1e 0xbb407683ed0e7a 0x25d42de4131811e) (w 0x17cc0a28549097a 0x13dc1fb81270bfa 0x145421c845909d2 0x7cc098836b097e))) (q (q (w 0x1d3c39e85d3005a 0x1a6434d80ed07da 0x135424284fd05da 0x195a0a2c08f0a4e) (w 0x139c0a8814506a6 0x195a0a2c52709aa 0x51623d8145086a 0x223a0a8c8e90cf9)) (q (w 0x23d42c284390bf2 0x1b922dec0ed0326 0x28c04e853b0aaa 0x1a7c047807101be) (w 0x6bc176839d118a 0x6740e281da80e3 0xd5c12080990166 0x207c08d811501fa)))))) (q (q (q (q (q (w 0x4c44af81750bc2 0x17e401681830302 0x7cc45386c10666 0x13a42bf85850e6a) (w 0x16f40c9873d0996 0x13f417680ed07da 0x1a62016c08f035e 0x544016867b06a6)) (q (w 0xb433e411589aa 0x45427384350cf6 0x135423d848500e2 0x1d2a038c1450a4e) (w 0x174c49941158e42 0x1cf40b680a306e6 0x37c48088f30e9e 0xfb407682ed011e))) (q (q (w 0x207c2b64145873a 0x6c40c181750a8e 0x15240c98975094e 0x12fc21c888f0bfa) (w 0x7cc27e813106d6 0x174c01a83ed0e7a 0xbb43a7856b01da 0x54609984ae8263)) (q (w 0x76e128840104ae 0x23ec21783ef10ee 0x10bc1f7887709ce 0xd5e4a9809684af) (w 0x76e21781db0b91 0x149c23dc6b70cb9 0x1c41ab865709b6 0x9440a8840080e3)))) (q (q (q (w 0x944099840082a3 0xd5e1aa84e68267 0x148c28f81c90f35 0xbb40478934894f) (w 0x1fd22b6c0710cbe 0x131c2e484010506 0x114429384d50c42 0xacc0314283885e)) (q (w 0x834010801d04da 0x4d40bd80e50806 0x49425284af11ea 0xe0c1eb83d9011e) (w 0xbb419183570716 0x135421784e708a2 0xc14141850d0a4e 0x1c42b6823d012e))) (q (q (w 0xa0e211887480e3 0x46c015809d0b05 0x1a640b9815701da 0xe741d483a50d3a) (w 0x13f417683270656 0x171436085cf0ae6 0xd5e17689868657 0x1b741ce896d0df5)) (q (w 0x1c3c17683090b8a 0xc242e785490326 0xcac44b442385da 0x1024136828f044e) (w 0x11bc44b42278146 0x2082195c4891302 0x89c230812703a2 0x240404c832b0ce6))))) (q (q (q (q (w 0x10e426a80df0142 0x2861b9836d073a 0x3f423381c50841 0x55c24682930a46) (w 0x15ac2e9861b0c82 0x28434e81730e9e 0x132c27484f509ee 0x12fc28a8439098e)) (q (w 0x28626a84fd05da 0x46c14980b30481 0x20fc34e81730ec6 0x64c2c283330b8e) (w 0x13f407680a1035e 0x1be440b81ca8143 0x74632486410aba 0x89e26384e91081))) (q (q (w 0x1a920d0c1af0341 0x1bf43a24145828a 0x186c32080350f02 0x5143a7856b0ba6) (w 0xbb41ce837306da 0x186c246403581da 0x5cc234874f028b 0xd5c01a869d0d36)) (q (w 0x12fc28a843909d2 0xa4c4bf403585da 0x1a7434d81730f8e 0xc2418581f1107e) (w 0x1d1c36e85c70e82 0x64c2bf85850b0e 0xbb40768035035e 0x70a01ac4d509fa)))) (q (q (q (w 0x12fc28a843909d2 0x18540c641c388d2 0x1972120c1af0872 0xdac05042938846) (w 0x1c432f80ed0526 0xa4c1b580348143 0x1c4050865f01da 0xb40984035811e)) (q (w 0x512016c4d50d4a 0x28625f874f0872 0x1d1c36e81831211 0x64c274857f114e) (w 0x7c405081af0b7a 0xfb4234873d03e6 0x2860b980ed05da 0x4c626a89670cad))) (q (q (w 0x10fc0ab85470cc1 0x26040c181810ae6 0xc2438780910b9e 0x284330409181da) (w 0xbb4016809106d6 0x4c432f83c109aa 0x223a016c03500e2 0x23c01640358d76)) (q (w 0x18c0a9817c805b 0x36c415409180d6 0x5d449c404d809a 0x198c0c4865e8143) (w 0xb429480710cba 0x28c04e861e805b 0x1a92098c2ed0aee 0x14542748227094e))))))) (q (q (q (q (q (q (w 0x51626a81af036e 0x179c40c844d0f01 0x14ec0b081690ba6 0x5b40e881450262) (w 0xbb4479837306d6 0x37c480809d0146 0x15d44a54145873a 0x147c291891b02a7)) (q (w 0x13a406f81d1044e 0x4c40d781b70a2a 0xdcc051809d02e6 0x24040a2816d06d6) (w 0x135417680df11e6 0x131c1284145873a 0xfcc0a241898a22 0x70c33e41d18866))) (q (q (w 0x4c41b58425035e 0xbb406f88f3028a 0x5cc1ce83f309aa 0x25720a2c1d10cfe) (w 0x165c0b981e1102e 0x10c3f141c38aba 0x135423d41d18146 0x1c40168657028a)) (q (w 0x3ac4154145811e 0x173c18581cb0182 0xdcc04e81b70386 0x7440b689010262) (w 0xe7417680df11e6 0x3061f9866302e6 0x1542098c29f128d 0x5b6463848d04ea)))) (q (q (q (w 0x23c29480c10cb9 0xb6038802d028a 0x214a060c0430179 0x1fb20a2c0df00a6) (w 0x60439841c381be 0x144414085d08397 0x7c6161814483a3 0x8f41aa88ad0d42)) (q (w 0x24d426a8323060a 0x19820f9c39d05da 0xbb40f98663132e 0xc141aa88ac83e7) (w 0x9d634c823d0646 0x15242e3897502d9 0x21c40b985cf0b96 0x11a415083a9074a))) (q (q (w 0x7cc34e82750d36 0xbb449a84d509fa 0x7ce10683fa82db 0xaac46c80170901) (w 0x1ca420d864b0f4a 0x195407e80db01ca 0xeac31980bf0236 0x5cc1f7842500a6)) (q (w 0x1b6c2e7855d0ae6 0xdac1c583d907ae 0x198c17689350cbe 0x10640848236802f) (w 0x7ca13ac4810836 0x9d41358303000e 0x117409281bf0a82 0xfbc288851508be))))) (q (q (q (q (w 0x117c09c87a484eb 0x117423e87a28273 0x13dc09c8189024e 0xfbc00b827509ea) (w 0xc1432f88ad084a 0x24d411e84d50646 0x200a00bc16d05da 0xbb4029854d12fa)) (q (w 0xea41d2821909fa 0xbb433186610542 0x23c0b683c1002e 0x19741ce81f0802f) (w 0x11bc3d641398a52 0x4e20b6c2b90536 0x5e00b8663011e 0xb209cc1671271))) (q (q (w 0x24b200bc071002e 0x4543dc402d88d6 0x1fc1b2830280e3 0x1cd43a5818e822b) (w 0x7742c6858f0dba 0x150408a81ac8313 0xd0448e4275830a 0xa6e218898e8527)) (q (w 0x1ada195c4d71159 0x4bc2e1435789ae 0x76e26b81da86cb 0xeae26a852912cd) (w 0x34c40543d98cba 0x36c02780be8843 0x1136265819c8847 0x169a22fc4690069)))) (q (q (q (w 0x77a230c46f08d2 0x207c089407180e2 0x28c0ce817501fa 0x1c8a089c0990162) (w 0x2544367446b88e2 0x11c629388aa88df 0xf8a126c24d0fbd 0x149223dc3830762)) (q (w 0x133c233819d038a 0x84c04c841d083e 0x1b0436e87810652 0x130428a447d873a) (w 0xd442734489898e 0x135432c8527094f 0xd92263c0170856 0x14c05f44cb8362))) (q (q (w 0x1e32286c55d099f 0xb7435c851f103a 0x133a29dc5f10c92 0x4ac40044cf81be) (w 0x63c0c981e3096a 0x8541b58513035e 0x16542f887810792 0x157439a86c10dba)) (q (w 0x133c2aa85530ab6 0xe7406f84850812 0x144e259853a899f 0x195c26782f30a1a) (w 0x13541ce80df0812 0x19e2267c527090a 0x1972286c6750de2 0x153632c853b8de2)))))) (q (q (q (q (q (w 0x154602980ed1011 0x133c29380170a99 0x14f40c08364899f 0x142c2f881910b4a) (w 0x15740b087350bea 0x2fc41585550ab2 0x1536076805301be 0x3b439a85f50abd)) (q (w 0x131c21484ce8abf 0x133e36b80b8898f 0x6422b6c7591251 0x15de0c1809d104e) (w 0x12d42c1c81d1001 0x1b742f889750322 0x15542a9855d0e6a 0x252c2b645a581da))) (q (q (w 0x3b40d881b7103e 0x1cd440f871e8b7b 0x16f403881930392 0x2fc4ad804902ea) (w 0x3b42bb839d0b4a 0x10c41145a581be 0x5cc3b1882b0b7a 0x37c07685770b4a)) (q (w 0x1cfc4ba45a5873a 0x5d40e6894b1272 0xe7406f85770ada 0x15ea2b6c0490086) (w 0x133a235c94b08d6 0x622267c2f5013a 0x5d44a5846b0362 0x10c024856d01ce)))) (q (q (q (w 0x37c1ce84cf02e6 0x6c40db846a8313 0x10242d2865e88d7 0x64c07988dc8adb) (w 0x4e423540f386b2 0x16f639a890e88d7 0x170e0f0814d0f61 0x1c8c2c684610af9)) (q (w 0x11861ce80df1252 0x169435081f10cf5 0x153433f41f1873a 0x252c0ef457d8d42) (w 0x17e629486f08b97 0x143230fc68b0d3a 0x24e2286c6790a52 0xfe40f781750ac2))) (q (q (w 0x12d425c818303ae 0x156c0c8819312b6 0x15c439a85f50dba 0x20ac08d856b0ad2) (w 0x5cc076850d00a6 0x158448a450d802e 0x12d40c081d70a46 0x25d40c88193087a)) (q (w 0x15a439a85bd0dba 0x1a62291c11b0ad6 0x14322b0c6870bf2 0x5c2b0861f07b2) (w 0x7c21ecc4c70ada 0x9b20f8c409085a 0x11ec1f488ed1116 0x177c05f867301a6))))) (q (q (q (q (w 0x14a41c4855f0aaa 0x19fc34e8053069e 0x11ee00b868b0d42 0x11ec0b987d51055) (w 0x14c291450d81da 0x148e07681730cf2 0xfa4476888b073d 0x148c1a785290712)) (q (w 0x196423d850d01a6 0x10b432f801709aa 0x7c626383d903e2 0xd7c2b2802b0205) (w 0xae0d881b7029a 0x76a081c4f50ba1 0xfbc238852708a2 0x143c01180f8873f))) (q (q (w 0x129c2e483fb027a 0x4c207cc1ff0ef6 0x1b742f889751226 0x15542a9855d0e6a) (w 0x1c8c05f81c9039a 0x5cc098c39d0312 0x5c1cf80f90d16 0x119c06f842507de)) (q (w 0x23ac1aa418990fa 0xf662388451012e 0xb740a9c2b702a5 0xe7448981450a4a) (w 0x15742f885530dba 0x25d406f8053017e 0x14c05f85550e6a 0x21f423380df0cfe)))) (q (q (q (w 0x5cc06f813087f7 0x119c0c483d907f6 0x4c619183c110fa 0x25c1ec86f104ad) (w 0x626212852708a2 0x197212bc213108d 0x135409886590bf2 0x4c60f88425002e)) (q (w 0xc620f8c4910799 0xcd610583350046 0x169a1ecc8ef0799 0x4e40f043fb8532) (w 0xc9a09cc94b03be 0x26342ac43278bb2 0x13e211804f058e 0x14ca163c16f1295))) (q (q (w 0x714233841f080e 0x11f425986b90a3e 0x108e36e86c1073a 0x78a23dc3890cb1) (w 0x24e2163c1df058e 0x47609c82c7023a 0x6040c7413982ea 0x11f64c18728858f)) (q (w 0x6dc0c9812b03c5 0x124621684a68257 0x2302263c2a304d9 0x814136450d869a) (w 0x2d402181388a47 0x4e205ac0850116 0x21404580a3015e 0x17bc14c86128273)))))))) (q (q (q (q (q (q (q (w 0x1af214cc32d0e26 0x51a10dc0450436 0x734061452581da 0x220c17989130b9a) (w 0x25c2061c39d056e 0x10c1fd45338a6a 0x2f4196871300a6 0x30605180c087f7)) (q (w 0x1ae210dc0a30435 0xa643898329029e 0xd3c19585e28533 0x24bc08d45618a52) (w 0x156c19985950adb 0x19722d3c0bd0ab2 0x158609880830ac2 0x11c42e6c34f0cb9))) (q (q (w 0x169a2b0c4d50ac2 0x144c05a85a782e6 0xfec2ad855d0b2a 0x1b74042808b01be) (w 0x1b041ce832905e6 0xb0c38343298812 0x195c057839d0272 0x14f406183cc87f7)) (q (w 0x30e1ce84870e06 0x51c0c580e70b95 0x5d406185950ae2 0x22c04285350aca) (w 0x10241fd867f0187 0x2c405186dd0d82 0x44a0a3c329015e 0x7244a5879901ce)))) (q (q (q (w 0x5cc09c84610b22 0x214051808b02ea 0x108c0ca81990cc6 0xca40a3823d085a) (w 0xc6c11885b68227 0x10b41a8825f04c2 0x51c05a867e828f 0x104029836b056a)) (q (w 0x37c05e83c9079a 0x17942a9858d0106 0x2d6089839d09aa 0x133417d80370015) (w 0x51c18d8319003a 0x198a01bc42d06a2 0x44c2c680b50272 0x30a05ac5610262))) (q (q (w 0x195c02982990146 0x102436086dd01be 0x1492061c39d0116 0x2c4204865f0ace) (w 0x15a406f83bd0146 0xd440c480c30aa6 0x158405a848508e2 0x21404584d50646)) (q (w 0x2c600b86590262 0x78c0ef81c9103d 0x2860a680a0816b 0x15b2061c0530b4d) (w 0xf32089c5970ae6 0x16cc2f887ef064a 0x37c0b980c30226 0x1fea061c0530586))))) (q (q (q (q (w 0x67428a8511030a 0x20c3144131889a 0x4e626e855f0b6a 0x51e2da85430325) (w 0x64a0a6c20f11a5 0xa0a0c4c11b0ee6 0x1c243c7418b89b6 0xe1417c8316841f)) (q (w 0x1b640c7428389ba 0x15542a987350d82 0x4d425542998172 0x12ec3c0431b88b2) (w 0xef621a84a68653 0x5fc20782410a29 0x1df20bfc19d089a 0x2fa120c805061e))) (q (q (w 0xc4c2e443fb8fe6 0x11362d78248881f 0xc4c29184f50ed5 0x114443e887708f2) (w 0x1ed2189c4dd08e2 0x132421c831f03ca 0x12e446f83d4863f 0x137409c878f0992)) (q (w 0x4e607685f50712 0x6bc444831f0a29 0x13742af80830272 0x64a09cc5f50712) (w 0x1cd409c431f9142 0x3bc0f783f88273 0x162c3de832088b3 0x1374012814c88c3)))) (q (q (q (w 0xbcc3ca40258712 0xbce0398092829b 0xdfa253c4c911a5 0xdfe18b858503ca) (w 0x6340748927022d 0x17f403285490f06 0x7401081af0562 0x14541ef888f001a)) (q (w 0xb4c21c849f10ce 0x1184190860b0992 0x13741c484e70c56 0x4e42b580ed069e) (w 0x13240d083d2801b 0x941ef83e90bfa 0x10e422b849d111e 0x686076838909ba))) (q (q (w 0x6bc264837f0325 0x20c0d0888907aa 0xe2427380ed001a 0x11c433084dd069e) (w 0xf7a006c4dd069e 0xbac16981e50b52 0xe2431584610c16 0x137445a41a1869e)) (q (w 0xa0a158c34f0712 0xc8626e84f5101a 0x222428a83fd094d 0x7821bfc38909ba) (w 0x49a1e9c1cd02c2 0x12cc150417782ee 0x12444042a18e0a 0x1186024876887fb)))))) (q (q (q (q (q (w 0xf6636e86c107b1 0xa4432185d50f01 0x127e1ce83cd103a 0x86417585d7048d) (w 0x11a448944a78d56 0x22c042853e8a27 0x150e3b481748a4b 0xffa2b0c28304d9)) (q (w 0xb9c2b2c28104fa 0x15b610c87e48acf 0x5d22d3c2cf04c1 0x88c19645a98116) (w 0xbd448245af8146 0xa861ce82a085eb 0x223a0e1c0c30385 0x17cc0ef89290996))) (q (q (w 0x3fc07689250b1a 0x8643c982bd0482 0x90a265c05301be 0x7140bf836b029a) (w 0xadc15e80990996 0x86426e87930d7a 0x21407683ed01be 0x13f4242854d0116)) (q (w 0x14c120810101fa 0x536330865f073a 0x5fe10c81c30cc5 0x30e35280c30b49) (w 0x5360a6817f0d3e 0x5cc49b830f0235 0x19720bfc4370c3e 0x1ddc074414d829a)))) (q (q (q (w 0x7244a58939103e 0x21404584cb02ea 0x40406f857d073a 0x1a84029824101fe) (w 0x13f410c85270386 0x149c0614243829a 0x30e0a682430d3e 0x3b4029852702fd)) (q (w 0x534061869b0d32 0x129a061c657002e 0x16ac2e980bf0842 0x68409c80830aaa) (w 0xe2426e834f0cbe 0x4e606180530a56 0x30c09c84370bf1 0x17e400684368273))) (q (q (w 0x4e434f800d8a52 0x3433d41398186 0x3605880c30272 0x18bc46a83f50235) (w 0x142c19982c302e6 0x12ec39e40c38b8e 0x4e607681eb11fe 0x53617b8341066d)) (q (w 0x216a0bfc0990175 0x1e1418441a182e6 0x90e293831283d7 0x362189c42d0831) (w 0x48413382d90906 0xf2e36883ca81b3 0x32c03d81a50189 0x9ac2c582e88197))))) (q (q (q (q (w 0x221c0e843f584d2 0xe0c27a83f505be 0x127431343f585f2 0x1444134826b05d2) (w 0xba627a838309aa 0x742210c989091d 0x129e26a82df06ae 0xba627a838305d2)) (q (w 0xe0c1f180e107be 0xfd626e83f481c3 0x106a265c0170cb5 0x127424b854d8336) (w 0x233c0658489097e 0x9ac17e874d119a 0x118c1c183e307be 0x145425f812309b6))) (q (q (w 0x233c03d80cb018a 0xe0c1f184f504d2 0xba203dc74d01c2 0x165c45f40c585ca) (w 0x1a4c234848b0c4a 0x31423186950656 0x14440d78439027e 0x1ec33584d50a2a)) (q (w 0xf7c15a84f504d2 0x129c00b80e10706 0x3161c183df09ea 0x1b4a065c3f50cb1) (w 0xbe444f8369034a 0x1b7a09fc38309ea 0x1a2c195868902e6 0xf7c273849d03a2)))) (q (q (q (w 0x6bc28883e301a6 0x4fc33486830a2a 0x13d403d84d50a2a 0x1ee06280e10706) (w 0x1ec06282e10195 0x193203dc38307be 0x672062c0db01aa 0x8a419b40cb807e)) (q (w 0xa4c049889e81c3 0x94209fc2f70682 0xa5209dc4010276 0xd1c07041a58c2a) (w 0xebc03d40e18766 0x5a40dd877480f7 0x109420c41d181be 0x134418e422987de))) (q (q (w 0x4431642e1898a 0x2fc18683090052 0x59c16542e58172 0x183c227416582ca) (w 0x10942024167853e 0xbe0dc802e8597 0x59a174c1b903b9 0x5cc2cc43478582)) (q (w 0x6ae06d81aa86d3 0xe0e09c84b71205 0x11f21fac52d1155 0x11440c5444f884a) (w 0x118e13d84f28317 0x219214bc2970e61 0xa8c11c447d8726 0x12262ee858c8547))))))) (q (q (q (q (q (q (w 0x216a1c1c08f0705 0x894205449d88d2 0x5cc4154225881a 0x99c24044a781be) (w 0x136e1c083e2898b 0x1202154c2a9046d 0x13ce20e841902b2 0x60c0c087fd02c5)) (q (w 0x3b414a87b1022e 0x58e1a2805e822f 0x1e5a2bec0530ead 0xc5a2c5c43309ae) (w 0xebc457459986a2 0x14d604285348b4b 0x17b22dac8610bd9 0x8ac10845b78dce))) (q (q (w 0x1efc3c74211885a 0x23c22e5c7350d8a 0x15da2e8c7350d8a 0x178a2ebc08501da) (w 0x46a158c34f0562 0x85435e456f8ade 0xddc1e745d98736 0x177e020825e8bbb)) (q (w 0xffa2f1c1ff11a1 0x226a1ffc42f08a6 0xee446745e38bc6 0xba60b982e88bdf) (w 0x17ce1cd82b70fa1 0x58a2fcc2f702c5 0x58e17b80270046 0x182e20c82af066d)))) (q (q (q (w 0x183e15582af0679 0xc602280310179 0x11603280cd00d5 0x266a035c3ed11fd) (w 0x9c40fc40cd870e 0x1ae076806a8c27 0x24030805700c9 0x4fc09280e3026a)) (q (w 0x12fc3aa84f7037e 0x219c1c484dd0a22 0xa1c13e82670526 0xed419d890d004a) (w 0xafa012c2f70672 0xebc46740618572 0xb4c29683de81c7 0x135c1f782ca826b))) (q (q (w 0x6fe1dc8522827f 0xafe1a584350c4d 0xb2e1e9884b0af5 0x2122169c4331191) (w 0xa9c10843b9873a 0x84618984f304ce 0xf34189c6b10d99 0x14460e78770897f)) (q (w 0x3f410987430339 0x191230ac40d0816 0x1e9c419848d01fe 0xeb43a386dd0b8e) (w 0x1c8c2c68593074e 0x5cc06a81cf03c2 0xeb629383bc874f 0xac230fc0050125))))) (q (q (q (q (w 0x14a4149802505e6 0x23441540258692 0xebc4bc408d81de 0x15e2077c3e307d2) (w 0x33443645798156 0x3be1a080ef0ff2 0x6a2310c2351119 0x13641de4115822a)) (q (w 0xef626c84908353 0x8a420d803f0551 0xfe1ab842507de 0x1dc19c836309a5) (w 0x85c0f6407380e6 0xbdc19b4077843a 0x1ab43984217868a 0x7fc266858a8453))) (q (q (w 0x25321b1c3511136 0x124623487470dba 0x22dc0ff881104b1 0x84c20543438686) (w 0xbae17584b7066e 0xfbc21381590839 0x56623f8481045a 0xce410983930f25)) (q (w 0x1e1c427440b8676 0xe1c136447f9162 0x18ae1d188ba8c53 0x1662004c0090c3d) (w 0x11fc145459989b2 0x187e17b8345112a 0x2092316c15b0901 0x832317c2010152)))) (q (q (q (w 0x15d2143c021050e 0x140c1d4894b04f6 0x244c38685210a02 0x15fc2a486dd0c76) (w 0x22c29a464589d6 0xf661ce83d88a6b 0x1344109894f105d 0x19360558339067a)) (q (w 0x16610380590519 0x26e04d809f038d 0x1dfa0e3c23112dd 0x56c0ce42078602) (w 0x25ba0adc1070f46 0xbf43d94235846a 0x19ae29b85ec851b 0x1a4e27d826b0901))) (q (q (w 0x1952350c7cd0d29 0x35432a46a5839e 0x1ac60d785ec8d5b 0x14de49080d50a6d) (w 0x1a72265c4cb0cb1 0x2417046b7918e 0x1aee3c587888d73 0x6443984cd00bd)) (q (w 0x974171849b00aa 0x10ae1a8842b04b2 0xb660fd82d904c1 0x11441be88f90315) (w 0xdf626f88908317 0xf241e6836f122d 0x59c24546cd85ba 0x1ad40a7870c82cf)))))) (q (q (q (q (q (w 0x122e39c830a829f 0x15e2238c4d508e1 0xbf42d24579876a 0xffe26b83fe8b4b) (w 0xb4a158c5290561 0x13541d642d386a2 0xde26c8036875b 0x182a190c3850641)) (q (w 0x13541cf460b8466 0x113e1f7844e873f 0x1322f9c2150be5 0x2142bb404d82e2) (w 0x9ce139891e82e3 0x23207cc4d701f1 0x594063408d8092 0x16e439088be818f))) (q (q (w 0x15de296898482cb 0x10122dcc2bd1291 0x1c02367c4270406 0x22ca213c3ef084e) (w 0xb5c11c46d3885e 0x99c1ef88bd066e 0xc4c30b42d78992 0x184c123431381be)) (q (w 0xec426d46138492 0x136e21a88b28763 0xbb448586d50af9 0xbb43fb856c8c2f) (w 0x173c25c87168dab 0x23c07683830272 0xe0e40986128273 0x1cea309c23709e5)))) (q (q (q (w 0x9a418146d79222 0x1334468858b000e 0xe04443458b8866 0x17c41ec46d985f2) (w 0x7b236dc5530aba 0xc3418482ef05e2 0x1b9617780608dbf 0x2fa359c0530d65)) (q (w 0x1aba1fec0b907fa 0x1abe0b481bb088e 0xe5413286d10bb9 0x53a1cac9430736) (w 0x3fc20645dd873a 0x95c09f440d88da 0x24ac07e80e50e52 0x14c3c887990232))) (q (q (w 0x5de0bc817684af 0x20620bcc4d70da5 0x1b741e9896312c2 0x17942cb86c50d82) (w 0x11b627585f10bce 0x6ec0b4885512c5 0xf4c39085dc8377 0x165438183d88bbb)) (q (w 0x14bc19543d98b1a 0x231c12b861c8da3 0x5cc161887d08ce 0xadc10a87928da7) (w 0xee156803a842b 0x1c0627883971001 0x1bf213bc27709fd 0x10cc27344ff8fce))))) (q (q (q (q (w 0x126409946fd89ae 0x12cc14a899e8933 0x203c329881d096a 0xe641d182dd0f76) (w 0x27e06b80b9013e 0xe6608480390b59 0x196a1d1c0190015 0x81423245ad8162)) (q (w 0xfbc26b813f0802 0x1bd40c94205884a 0x3d410246f590d6 0x62e0c58096840b) (w 0x78a382c0271331 0xca40c644218842 0x192432185490baa 0x135c0c5418d91ce))) (q (q (w 0x90e121839f0317 0xb2c39882b70289 0x1462165c0df07a6 0x16e43a482cb0362) (w 0x1cd42ca85f112ea 0x2fc2aa855b0aba 0xb2e02980df011e 0x2d61e989390169)) (q (w 0x1602034c34b00d1 0x9b418a83110fb2 0x9f401780a7041a 0x76c25780270a12) (w 0x21cc24c84790802 0x29e26b842507de 0xd520edc20704d9 0x82c101826d0fc2)))) (q (q (q (w 0x114c09381db0016 0xf0426b80a708aa 0xfbc43984791072 0x63432d40a7884a) (w 0x10e420080e503b7 0xc441be84e90f8a 0x6741aa8213038a 0x71c11a887b007a)) (q (w 0xf0426b80a70212 0xfbc43981b908ce 0x29e27280df084a 0xbe436e88e70d05) (w 0x13e443584d30c62 0x9b409384eb0fc2 0x21dc1ff843908aa 0x20e423384d7014e))) (q (q (w 0x10941f7887308f2 0x8d40ed40a78fd6 0x1724200850901ca 0x49c39484550426) (w 0x29c0c38185032a 0x21cc0dc883908ce 0x199426b842507de 0xf34148860c814f)) (q (w 0xddc36287030a02 0xee4320864706de 0x13ac473839d031a 0x224c3b6833883b7) (w 0x2a4284818705fe 0x37c0ed865b046a 0x39401381230252 0x12542e4840104a2)))))))))) (w 0x19940dc80a70656 0x119c26b83f3090a 0x29e21283ef10e6 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3172975101312455720964),(4,1220743),(6,1139536064346128471),(11,16979255381),(15,1351821),(18,76473413554725100413690056),(21,459401800702025737),(22,34156250045217882449068076),(23,8389402655),(24,1261048030455660551),(25,1612345298024325127),(26,34156213174254881670037540),(27,8523386671083783004308),(28,16040648871),(29,126457260597391),(31,633897239723808981262551138464),(34,67405289081771194986889352),(38,2416082961),(39,508946894765064209),(40,508966136420270097),(44,71334740884036637108084869),(46,1035950524204638342),(47,972894631594852500),(48,37480869804610860333277257),(52,127008023060627),(53,463926291520176148),(55,1531274456545288211),(56,423372453860081684),(57,604183051560720600715033223315),(59,31133160651856074234175506),(61,9445872500154771898583),(67,162734499299333),(68,13208332681418627137543),(70,454910294830088197),(72,72543223797119520225722504),(74,1736853),(75,139104396026076),(77,283750967860715524),(79,69293758032360220088844508017820164116),(80,2324564494306357854212),(83,1135039612752535649),(84,14429642884),(88,16980435031),(90,27114602528),(96,153937466621959),(97,15680241424942859100168),(98,10604380193),(99,277325772619590373231991144497),(100,125358687567909),(101,896320791397974151),(102,77380144799408472895103136),(103,8191075032088595030158),(108,72846340956972236735357093),(112,1013428127752904905),(113,1013430327178879126),(116,162734499274760),(119,9445818456958974992544),(121,11363649245955884220422),(123,127006949040225),(124,9335097462319832801481),(129,633901773675297423283573186764),(137,1950085029078147080),(138,9003029039148019703963),(139,11364527477023970738196),(142,222122824572960),(143,213858904293420),(146,1548463),(149,1441321208569397268),(152,77380587606836832323813526),(153,9003074085041039229105),(154,8892344075504718643407),(156,6778691657),(157,9003074085041039229069),(159,127008962543780),(160,138554573168781),(162,436900846270750740),(163,1032535088169657762768803561508),(165,1720550987703746607),(166,1013431976379195590),(167,210015110283311),(168,633899053481504813726790598864),(169,29319771904421381364244524),(170,1044962122512343215),(171,162735305039910),(172,8855513641600037798089),(173,8560329707621182726294),(177,118211795525765),(178,68725315698719),(179,61147003104704680988952183158996320300),(181,169333179768868),(182,508954591950872624),(184,47831171989523),(186,222652312633348),(187,132503634845841),(188,132506520920279),(191,153941761490952),(196,270242368337379336),(197,9335137995816192082120),(198,37782990583550375119781924),(208,62129789739039),(209,77380587633871626241040558),(210,3984951637363053068308),(211,138555311210687),(212,140753663336649),(213,21475328017),(217,175930249535520),(221,563017030408970272),(223,69219231389185426411004063),(224,2064573),(225,508960090045882438),(227,1044962122311213191),(229,3320765255823518973996),(232,563003282755452936),(245,12545173129390964834324),(246,27203967239142594794635270),(248,34156213124710336557350944),(249,626467786025566783427774578820),(258,76171182113334440890826884),(263,454897651251822640),(264,4868352778878508134169617167360198),(266,29319919505397218072068104),(267,122060220833990),(269,423386198627844103),(274,886463599641378489965073776712),(275,14094443003379419193438),(276,56826586148181901351099326660969087020),(279,972895731106521223),(282,1044962122311327879),(288,3800484190580187119624),(289,1139543212379906145),(293,180325276262468),(294,954878033323925636),(296,9003074085041039229100),(299,1896142452084514864),(301,66498890031625530464845957),(306,224306412503116),(313,4575211414528975315022),(314,619043772456578838027178574011),(315,1711436586065436741),(321,1139531116745236676),(323,116561655931021),(325,120960709206164),(326,9335151503865624060082),(329,1139534415213011077),(330,169331569082388),(331,28715308972093318854197292),(332,3468379732012473434132),(333,1085493418036633764),(334,108211847827261846859669536),(335,224854020571180),(336,508963389251969097),(337,1035942826683719814),(340,633893310308999296356407574662),(344,1139542662221308052),(351,139104395911369),(354,3394583752916426981384),(355,169328817692692),(356,900799097895395409),(357,6510256201),(358,33853465129440271045066768),(359,123709689569481),(361,1031441426616492230),(362,123709689569425),(363,5192918373956085552022920585994445),(364,72846340893926240267346056),(366,1585320401457225760),(368,972894631259168916),(370,841883854916015369390571913236),(372,175930249977918),(373,108207052182773762571952211),(377,10134659204),(378,188022797295635),(387,15385147560759206117436),(391,2941225),(393,508960090381426710),(396,990910679573102740),(397,77380587593335930254500013),(398,9002984002601856114836),(399,196266852384788),(400,77380587557302186171629781),(403,4501501001627026997318),(405,140752992379096),(407,213856219611140),(409,3481897),(410,70126147164368727669645445),(417,626467786025530756280627101897),(419,2515298598248603998718671251161132),(427,140752858128585),(428,169331569041428),(431,216057927548972),(433,76171182104318444939321492),(434,37480832969660160073408558),(436,563012082741002300),(447,633901773269419512416526049468),(449,6652877963395740726913522567528452),(458,123323420671532149682921504),(460,4848070369274413660814858236592260),(463,1139543212379906249),(464,1720442134777831503),(465,81923415285894),(467,508967237945434143),(469,139103724904649),(470,139104395894985),(472,77379554476576516424859807),(475,1013432526336262303),(476,4612122918174616682528),(478,140752992248009),(485,1010265461698397453190494371872),(489,21475221536),(490,76473782561672966145056988),(492,1445708812538994720),(499,9445746397715736690721),(506,1099010815733539032),(509,270235770999177224),(510,1842126185061154836),(513,1062977070777794724),(515,1071984270166614182),(517,4381532852079793514974106658013192),(518,1612350795918622767),(519,71335183677961896854233301),(521,33854018585804027250196524),(522,116556621946973),(523,569517707998579934010404946054),(528,34156213174242234534854688),(529,15238055567002373464151),(531,1040457422434017446),(533,5213176025060740153299569973706849),(541,563012082741321798),(549,33853944789819433645621292),(550,2951807853051380940808),(551,1080990919531282598),(556,1603336999258365957),(559,4169450606049741897764),(560,18790744069),(561,4021822604766240997454),(565,1819516378173382688),(566,7160000105627706343249149264756768),(567,115465624150921100168511526),(568,139104396042456),(573,139103322218580),(574,972895731105652807),(575,999917329071644804),(579,3514697),(580,1445724207446810686),(581,3136315825087490326548),(584,1860048775423770686),(585,72846340961457692071944342),(590,508963389251649567),(591,106389973568538350619058208),(595,508960086622896136),(596,1736725),(606,1860053722890649650),(607,3579091732649990160406),(610,131957436031150),(611,119860794851527),(613,16980295892),(615,423386195876282387),(621,1099010815330803913),(631,208915598639163),(633,8855482117502896029894),(639,14094924823110016024646),(642,208915598770268),(644,108312969494662),(645,3481929),(646,8449622216635707891860),(648,563000534982983711),(649,1720437186975457367),(651,1337609226201628680),(654,130568157919433757775233056),(657,1031444175731146949),(658,27447697414),(664,3449113),(665,89464273949413078403694596),(666,26373955590),(667,26390359621640),(668,139103053717710),(669,140753059356768),(670,106397573627091220791820296),(671,224851335888900),(672,1126034062429536443),(673,14943123725193794617350),(674,563000536660934676),(675,3800290512154428325892),(676,3547445),(677,4612122917624860950560),(678,1071984270166999191),(680,454903697894539284),(683,279256164393451528),(685,3514649),(686,3547417),(687,15385737618081358585876),(688,9335025395928359600324),(689,162734499299336),(690,9003056068993060839629),(691,4949502224636011730346007116497096),(694,1477237308465422404),(695,216192575470747656),(697,3547433),(698,222657145061452),(699,8892344074404938121361),(700,123709488275615),(701,222105241501740),(702,153937332740118),(704,1126034062429560979),(705,7748752015258965038000574357143584),(708,9002984003701568995476),(709,623994323798581208941267067076),(715,3547457),(716,990909030104375492),(718,30226466255621554296102916),(719,3318085),(722,1013430327178879111),(723,70125999554385140944240776),(724,222652514058246),(726,16980435158),(727,1540287703718486023),(728,2941257),(730,197369920978976),(731,209464548884512),(733,2064445),(734,229255422976020),(735,11363464590674446417926),(736,8389533797),(737,11807249328192373514272),(739,3481969),(741,1878069770868981820),(742,14564368480),(744,1878069770264739876),(746,3449175),(747,55531175936019),(748,29319661214948087832952840),(750,563003285574115360),(751,8560262142083443769353),(753,70126147119328882098077828),(756,2892105),(758,175929444237344),(759,986407080079646870),(761,3579060206902842753046),(762,3416421),(763,3449189),(764,118211795779732),(765,196264973205512),(767,229253879201852),(769,3449191),(770,3579091739246187642912),(773,70126220951342823417462991),(775,1076479072627450006),(777,594281345077933873674881400966),(778,886430358055547184898269569122),(779,463918596079820822),(783,122060556394709),(784,1040450275608535175),(787,139104396050648),(788,1013431426824708302),(789,193520556802079),(790,131957436039359),(791,1040449725718405317),(793,162732620251174),(794,1612349146651058246),(798,3137845),(799,1878047778421571604),(802,11400650847984902701100),(806,886432171481282706973655941223),(809,217709342736460),(821,508939745389363208),(841,9298289548613519884462),(848,10921553473200139321352),(850,1294399),(853,12618036868861838114889),(854,1294369),(855,563005484932898848),(856,175934544945184),(857,3579091739247059927060),(858,210015110283326),(859,13577884625313483980880),(860,972894631259168903),(861,9298289548613520146631),(862,3468379737510031573000),(863,162734499504166),(864,3383639),(865,31133308234815862963617800),(866,3416445),(867,37783433305411993916112928),(868,4612172460519766851616),(869,37783433323428041827393568),(870,7139717694815128776633433838682144),(871,73752998423703006441930885),(872,9298240004069145706712),(873,1040457415588061257),(874,3800421139085892550676),(875,3726625153942196355092),(876,1031448024424554697),(877,1265564827444174880),(878,3383679),(879,102762089251001896586608646),(880,228705801322558),(881,1612349146651205702),(882,307043285439372165101562503241),(883,3121473),(884,33854018585810625662386222),(885,1860048775423967270),(886,4501501003276764282912),(887,1724931989905735712),(888,140753059455189),(889,549490835746947104),(890,4612235516959581831188),(891,3763419549702063185926),(892,3416405),(893,29319919527918515347783700),(894,140752858054857),(895,77380144799411771631329440),(896,115456548303290091537285164),(897,3514721),(898,72846082621492610465308837),(901,8523368657784919367830),(902,210015110414430),(904,1013428127752511638),(905,14094852763866106617878),(906,1130522268155822230),(908,29319845709414273399390228),(909,9335025395928628043977),(910,210015110414398),(912,3137857),(913,495447640218402848),(914,549499631839871008),(915,9445818456959310438560),(916,127008962560166),(917,1535771458297954312),(918,34156213174254881468891184),(919,1837521980522930254),(920,3320765255823988736044),(921,1720437186975481918),(922,3416373),(923,9445872508950931939516),(925,3136315825086819237908),(928,3514709),(931,3383655),(932,1585320401255964704),(936,73752518749803148616515732),(937,1607853794636169276),(941,72846340961476933524832328),(942,209460992032788),(943,1013430327178879174),(944,4612235508163488808980),(945,508962287256862740),(946,208915598639164),(947,435603969843311442845647254391972897038396),(948,153933775437829),(951,138555311251631),(952,563000535117430816),(958,162734499217416),(964,131957435981998),(967,169331569164338),(968,3449161),(969,29319919473868721944264712),(971,623995533130310267332200071364),(972,3449129),(973,4095641104608263618604),(974,180325276262470),(975,37783433305410893599178784),(976,623994323909329235074650570885),(977,1071984270167023791),(978,9335097462319832473764),(979,1612349146651205670),(980,1265559329550417942),(981,195719982784580),(983,3514711),(987,3579091739246321958944),(992,140753059373269),(993,218254266122244),(996,563017030878756896),(997,1531274456545517588),(999,1878069770264739860),(1000,29319919505397767626555414),(1001,1711436586065731629),(1003,8389361749),(1005,279249567323701268),(1006,117658348167263),(1012,169331569164308),(1013,8389402709),(1015,1477242806694649926),(1016,153940822065172),(1023,122609976574111),(1027,131953275027621),(1032,981902929958609095),(1034,25390246441303524251942918),(1037,8781695141208057897161),(1039,27112456241),(1041,222652312657926),(1044,216192574799642632),(1045,216192575470731272),(1046,14094897793815267631136),(1048,972895727079120967),(1049,210014103388219),(1050,623995532539951399431013286036),(1051,194065949966344),(1052,1085495069049110703),(1053,29319919527915765965029384),(1054,163281503666212),(1057,604183655912936430039030988932),(1058,138553499295951),(1061,222657614962764),(1062,17249050720),(1063,122060220833942),(1064,12987070831177568526368),(1065,3579091732647238598664),(1067,7969961829225025052831),(1068,8560262142083443769477),(1070,8523395679932774531204),(1071,495447639278747679),(1073,131957436063918),(1076,1612345298024800335),(1077,208915598884972),(1079,34156213124709237045723168),(1081,1071984270166999137),(1083,129757876101316),(1084,972895731307823254),(1085,127008962560135),(1087,1720437186371412047),(1088,224855966539780),(1090,1031445275377049801),(1091,8449622216635707965641),(1092,9445872506202488479932),(1095,1603340847884836900),(1097,1126026915805282482),(1098,990910679573217413),(1100,9003056068992054100100),(1101,8449581680390569533588),(1102,70126220906306276448305288),(1103,9335065929974743187604),(1105,972895731106570390),(1106,8892362086054467592393),(1108,1153055660529352905),(1109,1153055661200564440),(1115,1139528917520589001),(1116,9002997515050206584980),(1119,21475328031),(1121,229252201332756),(1123,202317723713616),(1125,162734633418759),(1127,999919528296767638),(1131,175930249846846),(1133,1837528577726980174),(1134,93089501926805065055649796),(1136,1031442526463664276),(1137,131957435777167),(1138,1720497661390233703),(1139,1720443784515035223),(1147,1013429226996031622),(1150,1540287703248609299),(1155,31133160660864922755940356),(1162,3505273228957730586668),(1164,123709488251039),(1169,27448025134),(1171,463898802118778884),(1172,175928370511920),(1173,162732620251172),(1176,495452590637973542),(1181,1540287703517159497),(1182,3173069680753256742916),(1183,25636487227),(1184,175929444253756),(1186,1720443784716410974),(1189,27112497196),(1194,1612345298024652847),(1195,13577312588992682000429),(1196,1585388571379499040),(1197,153937466523655),(1202,127008961519655),(1204,1720513053948960862),(1205,8855513642700488687751),(1210,20669898772),(1211,1333125416105574408),(1213,28715198332162373492817926),(1216,187473981120532),(1221,41875631369449486008200261808541991044),(1224,139103322218702),(1226,574473699433001609407595872390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2339985,get4 s2339985 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2339985 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d416181730841 0x76e10582030d16 0x1e84105828910ed 0x2c21283ef066a) (w 0x81e1f784d70b02 0x9f605383c10da1 0xfbc26b86930b01 0xa2610281230242)) (q (w 0x484144896b0015 0x21cc1e08355040a 0x9f4053842507de 0xa262328250840b) (w 0xa4621c84150d91 0xc561e485d10bcd 0xa4420080e5082a 0x66406887dd01be))) (q (q (w 0x120420e82af0566 0x1fc2c5815b049e 0x10941f7887300fa 0xd4433281b9030e) (w 0x1f626b80a704fa 0x48c27982670511 0x1f426984fb0d76 0x61c21283ef10e6)) (q (w 0x1e5a03ec4d7014e 0x9ac13484f3049e 0x8140e3800b00fa 0x29c21283ef09ae) (w 0x13144c5407d84fa 0x2a4005818702b6 0x1f41a58345046a 0x10941f7887309ae)))) (q (q (q (w 0x1a2a03ec27d014e 0x1f2203fc6a90fd6 0x81606f815b89d6 0x814127c6d30d01) (w 0x9f41a2807f02e6 0x82443b8439014e 0xfbc133861300fa 0x1f400280a7084a)) (q (w 0xfbc47188728523 0xa9c1734329884a 0xb9c194806485cf 0xf0421283ef10e6) (w 0x6e43f581da85cf 0x119c03f80df049e 0x100421c87a110e6 0xfbc14887970a12))) (q (q (w 0x1c05384d7084a 0x8120edc07d000a 0x199443b843902e6 0x76c1a8820300fe) (w 0x1f6053827d00fa 0x196c03fc34b1139 0x80c367801b084a 0xfbc03e80b109ae)) (q (w 0x2c03485ac814f 0x10940e3807d014e 0x256428a406987de 0x188c3818421035e) (w 0xb2406f80a7891e 0x201c0e3c2e702e6 0x4fc21c801f0036 0x21cc23384d710ee))))) (q (q (q (q (w 0xfbc212807d03e6 0x10e40be81c683b7 0x7401084010f4a 0x132417f81db0a12) (w 0xabc19f81f309ca 0x41c0cd82670c1e 0x119c26b841d09e6 0xfbc11a807d10e6)) (q (w 0xd84098417d884a 0x5cc05340d181a2 0x4c60d08666814f 0x37c06880a70586) (w 0x29e27a84e50662 0x17ac2e38173091d 0x37c09882c3079a 0x29c46785ef0726))) (q (q (w 0x1174136828d032e 0x4840ae82510872 0x8cc01c87890c5a 0x21cc23384d702fa) (w 0xe603e842507de 0xe4053c6d30ced 0xe603e80b100d2 0x183a034c2cb0cfd)) (q (w 0x109c0ac80d18336 0x1a5434580690696 0xfbc43980b10072 0x2a01cc07d084a) (w 0x141c2878581066a 0x182c240812104a2 0xd143e0823505ee 0x1a61f7842509ae)))) (q (q (q (w 0x1f405880a70d29 0x21cc01c80f900d2 0x90c03e842507de 0xbfc449403980fa) (w 0xfbc11a8509030e 0x66c19d4069884a 0x99c002861280fb 0x4fc3cb813d01ea)) (q (w 0x10941f784d710ee 0x21ac12b8636814f 0x12d441e40f982e6 0x6e40b980f91256) (w 0x6e427586f481f3 0x5663458131811e 0x199407c81310ce9 0x6c03f866502b2))) (q (q (w 0x39409e80f502c6 0x109443b8439027e 0x14a41a4807a81f3 0x566027865080f7) (w 0x19e42b3808f00ca 0x57403d869d0d0a 0x150409381550f46 0x117413684f505fa)) (q (w 0x58c00f84d707de 0x4f407a801b00fe 0x84c212813f10ee 0x13203fc0f90466) (w 0xd243428651011e 0x218c159806501a2 0x1064083880709e6 0x58c00d807f083a)))))) (q (q (q (q (q (w 0x39400f813d01ea 0x10941f78877027e 0x1e240908288803f 0x1ca4119826d051a) (w 0xfbc26b81970336 0x2a4104854d084a 0x13600f842507de 0x1fe14680e30a5d)) (q (w 0x562068c20904d9 0x19e41df808f008a 0x13ec294869d0d0a 0x134c09982510246) (w 0x93442e82ff050a 0x344005820d00ae 0x65403f8523050e 0x7c26b82350656))) (q (q (w 0x84c20d881b009a 0xfbc21284190466 0x14c28b8632808b 0xd2434e867902e6) (w 0x106407e8213008a 0x10941f7881b0836 0x1ada022c01f03ca 0xc340dc82ef00c2)) (q (w 0x16ac37c863f0616 0x1b9202bc69d011e 0x18fc185830d0372 0x3f4319856b0df2) (w 0x92c1238213083a 0x14c12b861d00ae 0x1a1433c8173011e 0xd241a583450d3a)))) (q (q (q (w 0x1c5202bc42507de 0x94403481210f12 0x10941f784d70802 0x19b406a885e80c3) (w 0x9b446785ef0726 0x1e22034c69d02e6 0x14a414484f30242 0x183c030828500d2)) (q (w 0x11423380570656 0x135c00f81e5009a 0x7e01c842507de 0x1f242c784b51185) (w 0x198c0dc81730bda 0xe6403380d30952 0x134c18180071316 0x65413582b3040e))) (q (q (w 0x1204431869310f6 0x48c09b8789089e 0x19940a082890242 0x10941f784d70a52) (w 0x14ba022c4390656 0x112026c68f0162 0x6e40c94045850a 0x12a405f85550e6a)) (q (w 0xe64020806701a6 0xacc103898b04be 0x218c349887b04ce 0x48c3c4844f0902) (w 0x4ec07280270242 0x114099840104a2 0x135c02685290cca 0x116212832b07de))))) (q (q (q (q (w 0x10e4026c4b510d5 0x152431c8401031e 0x122c2e7874101ca 0x6e404782ed0616) (w 0xa0413080a680af 0x10941f784d70f2e 0x21dc09e80f50036 0x14a43474061827e)) (q (w 0x25404040678162 0x2c180889306ce 0x7f4101822b04da 0x1c4c5406983fe) (w 0x13ec26982070606 0x99c13582890246 0x66c0ca8069046e 0x11420d84190212))) (q (q (w 0x135c195806700c2 0x134a022c42507de 0x48c18184fb032a 0x9ac1068289000e) (w 0xd4c47b80a704ce 0x42420c84d7069e 0x19741f784250836 0x1443314061808a)) (q (w 0x4dc03286570c96 0x9c00e84010872 0xa9c15982891316 0xfbc26b84f304ce) (w 0x29c14381e5084a 0xa22013c353069e 0x1e240908251050a 0x135c1a980a7004e)))) (q (q (q (w 0x1942013c42507de 0x34c06d82550122 0xa1414087c9014e 0x94414484390282) (w 0xfbc26b87890242 0x13ac34e8173084a 0xc4426940518cca 0x48c02b86930d0a)) (q (w 0x99c3cb828903ca 0x10742798107032a 0x135c030802700a2 0x1994022842507de) (w 0x91a013c039003e 0x15ac2d586a112ca 0x29a028c0530bfe 0x1a0c33b805103ca))) (q (q (w 0x1a3c0dc834f06a6 0x199400f8045004e 0x7e00f85ad0072 0x25c1cf840f0315) (w 0x10941f7845108e2 0x11627c8274804f 0x10e407281310cb1 0x9c3328877027e)) (q (w 0x1c140a840518b9a 0x125c01f40578802 0x14b41a483d707ba 0x9b40cc804480c3) (w 0xaa40e082af083a 0xfbc26b83e5007e 0x1f2201fc005084a 0x34423c84ad02be))))))) (q (q (q (q (q (q (w 0x11621284e909f2 0x66413588f70e51 0x11444981ad0606 0x9c01f80d30382) (w 0x1400381850872 0x4540308453041a 0x14b402b8455024e 0xd2421283531072)) (q (w 0x224a003c4d707de 0x1c1c884f906ba 0x11542298127030a 0x135c1a9852d00ae) (w 0x9c1f784251072 0x19942e680510cba 0xfd432e4007804e 0xe400f84d7000e))) (q (q (w 0x7e425811c800f 0x197a013c04d031d 0xfe00380398b82 0x5cc2af856b0ac5) (w 0x195c029813908f6 0x197c1d584a90a52 0x11601f8665000e 0x24aa012c3ab0049)) (q (w 0x19dc2af81730ad6 0x20c01286910192 0x1141588389001a 0xfc33283ab0a52) (w 0x1cd40a3400d800e 0xdac2e5402581da 0x343314025804a 0xf34192866a801b)))) (q (q (q (w 0xb0c02981c30e06 0x17b433d86910b2a 0xfe06f85c10372 0x15bc19285eb0799) (w 0xb0c02981c30186 0x1a8c34b868101da 0x16b401f80df02e6 0xda01fc0070cc6)) (q (w 0xf241e6836b056a 0x1160588664806f 0xe52026c65b0b82 0x14c438180c10a7e) (w 0x6e42f685910b2a 0x13434880b10d46 0x136042808b01be 0x14c438183fd0729))) (q (q (w 0x6e42f685910b2a 0x7d2022c0df008a 0x60c1fc8003013e 0x16f414a843d0972) (w 0x163c36e87350bea 0x1bdc0ab40518b1a 0x60c0c885850666 0x1440f0809b0006)) (q (w 0x6dc0d881730172 0x10c02480df0ec6 0x60c0504003894e 0x165414a811703c2) (w 0x15642ad87350666 0x1243b181730aaa 0x163c2e140518086 0x6442c287350666))))) (q (q (q (q (w 0x5cc197811f0306 0x15e3b181b70362 0x78414a809b1279 0xc2f885970a92) (w 0x14405c80570b36 0x5cc25380490086 0x1a4406f8763036e 0x102402680450192)) (q (w 0xfc11e8663000e 0x55c015811a8007 0x163c2b585ed03c2 0x842015c17301da) (w 0xfe216834b045a 0x66c13682af083d 0x24a2022c33b066e 0x44c061851d0b26))) (q (q (w 0x5cc06f82c300a6 0x2ac35287da809b 0xfc266870b0132 0x197a028c0df0696) (w 0x14402bc6570272 0x1c254865902e6 0x195a028c0030cc6 0x11404c842d0626)) (q (w 0xe3429c82331146 0x794141831706d6 0x17d414a84b907f2 0x197c076802b0e6a) (w 0x135433180070812 0xc02882f7068a 0x13432b402b81be 0x20c2fc865f0c5e)))) (q (q (q (w 0xc33180070056 0x1704340402b80a2 0x11f422640458cf6 0x14c2058099097e) (w 0x1a1c2e0868c809b 0x1fac09c86a280a3 0x22a2028c04500a2 0x1441a5803f0982)) (q (w 0x114161804c807f 0xd1417b83bd01be 0xc3318007007e 0xe015800d0a5e) (w 0x6040d881c9041d 0xc006865c8057 0x1c02b86588007 0xc214852d0de2))) (q (q (w 0x10e43b3400d8cba 0x18ec3b2886b06d6 0xb7c39a85490b1e 0x1fa201fc1b909d6) (w 0x1bc40dc803f0952 0xd4c1d586650852 0x1c32f80030a5a 0x127a006c65d001a)) (q (w 0x1fac32c404588da 0x135426c80518cca 0x14f44254061801a 0x74405a83d30d9a) (w 0x1f2032c05301be 0x32033c00d01ee 0x22ac1a286590596 0x1a632b800300c2)))))) (q (q (q (q (q (w 0x1a603485ad0cc9 0x6a41a584cb0cc9 0xc03088ab00d2 0x1960b5806480d3) (w 0x1cd428585950be2 0x15542ac855b0aba 0x1df4018853280fb 0x164c032403180a6)) (q (w 0xccc39a84870e06 0x1f4018856b0ae2 0xc61fd80850116 0x6a433b806580a6) (w 0x6e43f580df0d06 0x1c20486910192 0x1f60018069001a 0x1a1c33a80ed00c9))) (q (q (w 0xd2c0dc87eb01be 0x1c204807d068a 0x1a403088ab001a 0x19042c140618006) (w 0x8840ba40658bce 0x64c2bd87310116 0xdbc032873502d6 0x1b1c0dd85dd0d96)) (q (w 0x13ac0dc80df0bae 0x11203ec0ed073a 0x5ac3c784130976 0x6ec36580650e6a) (w 0x1774076807d031a 0x6e406f86c706de 0x19ea022c39d09d6 0x102402286870352)))) (q (q (q (w 0x1843f58485000e 0x196001800d00d2 0x1ba405a872111cd 0x2d203ec5dd0aea) (w 0x1b6c0a2806d0a86 0x1f415b85d907b2 0x1b1c10d837706de 0xe7427581b901be)) (q (w 0x1024032806d80a6 0x340348061090a 0x1fac00640618006 0x2c24d805880cb) (w 0x61c203864f06d6 0x18ec0ce81ab0eca 0x1cd42a481c50b1e 0x116c041819300e2))) (q (q (w 0x213c13687510726 0x199c05584930bde 0x1d6c01781b901da 0x13641a280670c42) (w 0x19dc33a80df05ee 0xc21480070cf6 0x1660328061001a 0x14c06f80ed0061)) (q (w 0xdbc0a940318372 0x20c363814500e2 0x1d441c9812904de 0x228c19c849304da) (w 0xbdc05580670bde 0x1a1c33784d9068a 0x102401781b90062 0x13ac0018429000e))))) (q (q (q (q (w 0x16400680df00ca 0x194018869080cb 0x16400680070812 0x18429386648063) (w 0xc601880598006 0xc242840900d9 0x196006803100b2 0x102403280450cf5)) (q (w 0xc0068485000e 0x1ad2018c0590062 0x32022c8d70e42 0xc030852700a2) (w 0x1884317842a80a3 0xd44030800d045a 0xc4028865b0006 0x97c04187f080b3))) (q (q (w 0x154c2f2849b006e 0x4241188423083e 0x10a4028835100c2 0x37c1ce80310006) (w 0x2d2032c00d00b2 0x133c05c80291046 0x179401b8083017e 0x144211858d0aa6)) (q (w 0xe7401880030852 0xa6006805901be 0x20c15a85df017d 0x154c2f28037079a) (w 0xc2148351001a 0x6b40a18126806f 0x16e03a81c100b6 0x9b402d88b90101)))) (q (q (q (w 0xb4417184a30942 0x22e441a405b85f6 0x2c17d83c10102 0x654032842b0402) (w 0x3dc03085270336 0xd44001800d0052 0x31a033c03100a2 0x78c16e87010392)) (q (w 0x16542f8812903be 0x156c2ae86db024e 0x214c0e085bb035a 0x19c0418075017e) (w 0x89c02d825f0082 0x3ec00580370dba 0x654215820103f6 0x41c07b81990336))) (q (q (w 0x102406f80650052 0x1842938485000e 0x10a40288351047a 0x341ce80310006) (w 0xe03084e100b2 0x136417b8345062d 0x2e1c98216800f 0x194a006c3490cb9)) (q (w 0x4e432c402983d2 0xde00186608063 0x1060e78489117d 0x14626a852909cd) (w 0x1660ff86d90b4d 0x5bc21f80f10069 0x186291831680b7 0x40a032c2f701c1)))))))) (q (q (q (q (q (q (q (w 0x1bb2033c38504d2 0xecc09a40698966 0x6040a4822880db 0xdbc46b81e30976) (w 0x1b042ca818f0256 0x154c2ad87350f9e 0x1c606f81b90aaa 0x155403883770f9d)) (q (w 0x4ac0e5818e80e3 0x1d60ef81e30292 0x1f6276836f0d8d 0x1fe1f684690449) (w 0x7a040c0e70325 0x137c03040918b2e 0x9a030c34105ee 0xe8a013c7350d8a))) (q (q (w 0x16428682fb0012 0x7ec2cc4059910e 0x9b41d7861e812b 0x25617b809500ca) (w 0xe1c1c0806504d9 0x5c3324065812a 0x1cd437c81ea802f 0x25e0738976812b)) (q (w 0x237204dc27f071d 0x39c07584b9081a 0x15204fc193031e 0x9b417c889b0032) (w 0x96413f82e305a2 0x15621881ff04ba 0x22940ff88b70ac1 0x100c25087c08143)))) (q (q (q (w 0x7fc00c802304c2 0x238423f88e10862 0x10c406c80f48047 0xa6c130801b0536) (w 0x8c1ad838f0136 0x7fc032822d0142 0x6a2011c0550862 0x149c252409b8a5a)) (q (w 0xaac04d884508a2 0xc4ca823b04a6 0x10c40ff80550046 0x1400485e28047) (w 0x24a011c4310046 0xc6426682fb066a 0x7fc26f8023062e 0xf406540238862))) (q (q (w 0x8e1a88022807b 0xe541fe80c10a49 0xe74234871280ab 0x2e42a986c10dba) (w 0x43449381908143 0x191431d87d2814f 0x8e2058c4eb0a92 0x30e1a4875f0b4a)) (q (w 0xcdc1ef82d7098d 0x9ac06140c98992 0x239417540c38006 0x1cda065c4690966) (w 0x5d405a40d18716 0x74c0ce40d988c2 0x11ba056c0ad020a 0x38623487470dba))))) (q (q (q (q (w 0x3ac04f85470111 0x64c25c81810306 0x10543324089831e 0x22c02483fa813f) (w 0x15cc46580d881cb 0x7da07ac5970aba 0xdcc39d879b0f4e 0x7240b4810f0b3e)) (q (w 0x1d240c1806f05e2 0x3640ef81e3016a 0xfec029804301ca 0x1c0c3a0857f0e8e) (w 0x156c05c87350b1e 0x10e06f81930b0e 0x231c0f880910c49 0x39c021409182e6))) (q (q (w 0x15d4391894b08d6 0xdb404882bb0786 0x11a406f817306e6 0x1a437d4091811e) (w 0x1be429882e480d3 0x1a400f858f0b22 0x1a643782c10576 0x20ca07bc2a10cad)) (q (w 0x5a414f40f9833e 0x248c0ef81e30392 0x35433640fb87a6 0x14ac06840fd81be) (w 0x19e26e806681a3 0xd8a081c851002d 0x1e403941058046 0x1e61cd821480e7)))) (q (q (q (w 0x52a013c1b9004d 0xd3402c410789d6 0x42623483a680b3 0x692038c1b900e1) (w 0x260418484bb096e 0x11cc371410d81da 0x44e1ba8504821f 0x1b205bc033016d)) (q (w 0x541c1406d8692 0x23f4319811b0202 0x14c10c85d50f32 0x64208ac7910ada) (w 0x21e208bc0850306 0x2411c411d882e 0x162208fc267063a 0x32c25e41218416))) (q (q (w 0x2a065c7470dba 0x20c4248400b8426 0x462091c6dd0e66 0x48c2c641198ad2) (w 0x1400488428253 0x189c21784d905ee 0x47617b811c8263 0xb3208cc6eb0231)) (q (w 0x34c2f6413384e2 0x2c623480b0826b 0x112a09bc1b5058d 0x11d438e413984f6) (w 0x21446e413b839a 0x1ea44ad40018002 0x62209ec0a30446 0x151a09fc04901d6)))))) (q (q (q (q (q (w 0x163436e80e1127e 0x11a40b9894b03ba 0x46c05980d881c3 0x1cd4199855b0b1e) (w 0x39c4ba85850b0e 0x5cc09f817501c2 0x1c344aa82968167 0xfb43cd85210dc6)) (q (w 0x3c41fb40e189d6 0x6f42238753088e 0x46e1ce85ae81e3 0x120c18d817b0955) (w 0xb6c22d84aa8283 0x61c04982e08287 0x51e1d883b6828b 0x9a0a5c12d12ad))) (q (q (w 0x59a09bc1370896 0x9e4225402d805a 0x11e02381ec82a3 0x44c18384ef02a1) (w 0x44e0dc86c506ea 0x1cba090c4df0241 0x3ec132415181f6 0x54e1cb82bd078a)) (q (w 0x11e12280470491 0x1d200ac0150b39 0x15542ad87350b2a 0x64c1ac801480eb) (w 0xa7200ac7350c7e 0x17c43048649105a 0x9b41f8807282ab 0x228c45b888500e7)))) (q (q (q (w 0xbcc0048093023a 0xc7c3d5415785ee 0x180c30a415981da 0xeec0df415d8c86) (w 0x56432f802f0caa 0xa2c0f280830cc2 0xc0dc861f000e 0x5661b583750cb2)) (q (w 0x57e2cb855d01b1 0xac02d85471261 0x55a0b1c46902e6 0xbdc1a2828b112a) (w 0xdac0abc4d50006 0x5660ac86650cb2 0x3fc2a481550e61 0x2344158931014e))) (q (q (w 0x1b82046c79b01da 0xd940ea884b0b7a 0x1e6c0468161103e 0x37c02181b70362) (w 0x5540a8404381da 0x37c2ad855d0b2a 0x5640488662811b 0x55c32c4091806e)) (q (w 0x37c04680be814f 0x12ec36b408d80a6 0x232035c0ed00d6 0x27c15f8657011e) (w 0xdc0488159060a 0x14542cb86b0811b 0xad446380c90c4a 0x2461f183df01a6))))) (q (q (q (q (w 0x133426384e30ac9 0x2ac38880e3067a 0xed41a483e107c6 0x7ec039409f89ae) (w 0x24c08e88a3110a 0x225426c800905e6 0xbdc00383450516 0x1ce32c80078006)) (q (w 0x49c24181770285 0xf54092814109ee 0x9b422b82db01a2 0x14a426a800300da) (w 0x2b40d1406d80f6 0x132426882a3007a 0xf7c19c833d059e 0xd2400183b50156))) (q (q (w 0x2b603d852909aa 0x1b61b5806d0cc5 0x2441c986a50e45 0x1354001836b08d2) (w 0x5cc1a4807b0a52 0x1ab403680030cc2 0x1974332836b015a 0x10d401f87e880db)) (q (w 0x5e429680570cbe 0x16d201fc1b90692 0x27c1da864d01a6 0xe42348655038a) (w 0xfc331804106d2 0x19840dc834906d6 0x1974047806d0006 0x15e046836b00e6)))) (q (q (q (w 0xee01d82a300c5 0x17ea031c1bd0101 0xe82036c7ab00a6 0x182039c2b70dde) (w 0x1cb2030c3af0766 0x100c202843907d6 0x216413082130036 0xbbc03b401b8406)) (q (w 0x1f2c14a407785e2 0x54a03dc7350df2 0x16542f883cf056e 0x1acc05f855b0aba) (w 0x35c41b862a8103 0xadc2cb8152811b 0x1d943cf86c70c76 0xba204fc1b909d6))) (q (q (w 0x6e40e787650dce 0xb9400f887e815b 0x157437c86dd0612 0x17c42f385e50b2e) (w 0xb0c38c83cf03ce 0x7e32c808f01be 0x5cc03440c9868a 0x195a034c08f01be)) (q (w 0xb2064c6630192 0xc2407c814b05de 0x1be404a86dd0b8e 0x79c2aa85530ab2) (w 0x11a404782c5017e 0x256395830c805b 0x1be43a386350611 0x2fc11f85550aa6))))))) (q (q (q (q (q (q (w 0x32400640d1858a 0xc2403b879c801b 0x15542ac86f90a16 0x11a03bc053012a) (w 0xbbc10e80330b62 0xc2403786df096e 0x104418786328067 0xc3436f823f0202)) (q (w 0x15c00640478572 0x1fbc00583c6801b 0x15642ae850b0be2 0x17a41e3400b8586) (w 0x213c10983930fde 0x2a2037c2c310f2 0x26405d80830242 0x256029800b00de))) (q (q (w 0x14c005817f00dd 0x85c01d864a8017 0x84002883b0726 0x17c42181e5003a) (w 0x13404180d301ba 0xbdc26c80950016 0x14c00182c3003e 0x195c00680570cc6)) (q (w 0x6e42db8764800b 0x15e4337400b81be 0x534109843b003b 0x18c436e89450726) (w 0x1a2200fc7650082 0x14dc33640218fae 0x11fa01dc0990156 0x227c149838900c2)))) (q (q (q (w 0x182020c2f70cba 0x19c2026c3b30c52 0x1524044405f815a 0x1d84300863b01ce) (w 0x18627587cf0a06 0x20c33181b900be 0x213c2bc80a90242 0x199432e80c3009a)) (q (w 0x1400680570082 0x6e400f40418006 0x354288401f80be 0x15e400f86730372) (w 0x10dc32e80510cca 0x1400680570082 0x4042df401f8006 0x18cc4ba81cd03ae))) (q (q (w 0x15cc2a48123017e 0x14c2e785c50aba 0x32c30c404182e6 0x12ec25984b7118e) (w 0xec0208309008e 0x1a74234805302e6 0xc34d8685011e 0xad41f380d08077)) (q (w 0xa3c37c80328083 0x1dc4c8861b0afa 0x14c0208091118e 0x1ab4068802c8067) (w 0xe4c1da811901fe 0x14c00186590066 0x11a429484d509fa 0x15c2548173006e))))) (q (q (q (q (w 0x14421b83f30cc6 0x7c01d80c30006 0x1602b800d000a 0x840dc84a900c1) (w 0x1f5c345400d8006 0x15c0028665001a 0x782002c657003e 0xa9410b400d8252)) (q (w 0xa0c29c83431022 0xbdc38d81ff110a 0x14e4003401f8696 0x1e17b834b10ae) (w 0x1d1c36e88e50c99 0xd1c246402188d2 0x15fc30c812b118e 0x7240e680210b1a))) (q (q (w 0x11a40b98725038a 0x1c0c07d83ca805b 0x185430486070b2e 0x340e280338a36) (w 0x2ac01684b109e2 0x5cc24e84690cd2 0xee2348068805b 0x37c01d84a90059)) (q (w 0xca016c4fd0696 0x71423484b109e2 0xda006c173001a 0x10cc297801f005a) (w 0xf041a583f30dfa 0x19bc00386a2803f 0x1c32a402d8d0e 0x57428f40078cca)))) (q (q (q (w 0x2ac391800d038a 0x15ec00386691096 0x16c498843d01fe 0x3b41f6802b006a) (w 0x2c06f803b005a 0x5cc24e84690696 0x1e331801f006e 0x9e42f387490085)) (q (w 0x2e086806b00f6 0x1e0028057000d 0x361a5884d0df9 0x71401b80210ca9) (w 0x18ec31885971282 0x6e427580ad0eca 0x361a5800d0cca 0x186c03f8869118d))) (q (q (w 0x7e1f684690c02 0x4c02480a51051 0x45c3d581630212 0x168c00f87350bea) (w 0x3fc080835f0a9e 0x3b4015805b1262 0xc33084690cbe 0x340b98323047a)) (q (w 0x198c02b8005000e 0x249c19986be800b 0x15440f7812d0ab2 0x1b41fd882b017e) (w 0x197a003c05301da 0x27c332400d8062 0x10bc1a286270027 0x1ae4136401f81be)))))) (q (q (q (q (q (w 0x4742f788a3007a 0x1dc405581c510f2 0x1a0401781b90cce 0xbdc00180df003e) (w 0x7e21783450c4e 0x213c43c811f0ffd 0x165c45f866d0156 0x13ac0dc85030c76)) (q (w 0xd14313801f0cca 0x10bc0bc800305ee 0x37c040401f89ae 0xae254802180a6) (w 0x23c010401f803e 0x8606f809f0d1a 0x197200fc01f0cad 0x1a0200fc01f02f2))) (q (q (w 0x1952016c6750fd6 0x2ac32b8053011a 0xc098811d0132 0xc61a28057000a) (w 0x4e06f80570025 0x252c2b588cb02e9 0x1dc42e8808b010a 0x1abc0dc84eb0ec2)) (q (w 0x19f433d868101da 0x7c00180310026 0x4e06f8057000a 0xae00980570055) (w 0x19ec33a808f0015 0xc27e802b0cfa 0x15c002801f090a 0xb2005c01301be)))) (q (q (q (w 0x4c02b800b0042 0x4e1c480a68017 0x19c2010c3050cba 0x1a62015c69b0af2) (w 0x11642a3401d803a 0x1afc074816b022e 0xac00e80ed07da 0x15cc2a485f7117e)) (q (w 0x1d9431d86370b2e 0x14c01086650372 0x4a00ec00300ae 0x6e42884013860a) (w 0x15e433380130cca 0x19e429680ef01a6 0x15c002801f003a 0x7c006400b8016))) (q (q (w 0x15c002800b0cae 0x1a243f586a68017 0x4e15f8664801b 0x69c3b7810b0339) (w 0x6404981450b02 0x17bc136883505b2 0xafc0558857109e 0xc01183f109b2)) (q (w 0xbdc1a58435045e 0x232c08b85a8803b 0x252c2b985490ec2 0x19c40dd863b01da) (w 0x13ac3b887650cde 0x19940dc80df005e 0xafc0018023003a 0x12e405b401f8782))))) (q (q (q (q (w 0x1d840c785bf0222 0x1d1c0f181690952 0x7342cb855d0a92 0x13ac3b8863b0c62) (w 0x37c00981b90eca 0x7c15f8003001a 0x19b407e8510801b 0x19940dc8065003a)) (q (w 0x1f5c3424013857e 0x19a4047803e803b 0x1d9431d8597117e 0x136c26189190372) (w 0x343328013003a 0x1400582bf00ae 0x9942928298800b 0x2e2005c21b0be6))) (q (q (w 0x5ac2a3400d80e2 0x12c03887688027 0x99400588810a4a 0xee4039821b06ee) (w 0x6e406f84eb073a 0x3606f800c8017 0x1aca005c54b0015 0xaf413982650a4a)) (q (w 0x24ec0af85da803b 0x1af43c9809d003a 0x86400b839d0436 0x7606f805300f2) (w 0x78c46d812f053d 0x1d94280813b0366 0x156c36286dd0b2a 0x7e27585550aa6)))) (q (q (q (w 0x13ac3b284630a01 0x4ac07981388043 0x1cd43e780270b2a 0x6e405f85550ab6) (w 0x15b413184768057 0x7e42e8837b0e1a 0x39c22486dd0f22 0x16342c785910376)) (q (w 0x207c05a894b02b6 0x5d430885a10bc2 0x22c04285350a4a 0x7340e4802b011e) (w 0x13ac0dc821b0de6 0x53c07681368057 0x1b74031819304f6 0x154c39a87cf004e))) (q (q (w 0xb605d81b90aaa 0x155c2aa80151295 0x1d200ac08f017e 0x44245402f8372) (w 0xbc05c8881001e 0xbb404781b9002a 0x1f5c1bc82650aea 0xb7440a87aa801f)) (q (w 0x176c2f885fd0236 0x21404780ed01ea 0x3b4089401181be 0xc542f3814902d2) (w 0xdd408187b70c0a 0x198200ac0170372 0x1432d866301ee 0x392017c65d0006))))))))) (q (q (q (q (q (q (w 0x3ac253403181d6 0x2cc23581750092 0xe7405084cf0146 0x226c00d88988067) (w 0x4432f843303fe 0x7c415a80330106 0x135411e839d08d2 0x19640b983510cca)) (q (w 0x198c0018661002e 0x14c438180548023 0x6e42f685910b2a 0x196c01786630022) (w 0x4632e80df000a 0x1d1c36e891509fd 0x1f242c684430882 0x72427581730bda))) (q (q (w 0x160200dc369039a 0x1a7c04986dd12d2 0x17b43b1825b0b1a 0xf7c069839300ba) (w 0x20c00482cf07d2 0x141c482b100ce 0xc294835707e2 0x26008835309aa)) (q (w 0xab400c80cf0125 0xb4c130810504da 0xb3c1e883db070e 0x1b640ff835700b2) (w 0x4d200cc3530866 0xb5408a83e90b22 0xdfc19083f3035e 0x13c3258051086e)))) (q (q (q (w 0x20c1a7847b0a52 0x86433181730562 0xbe00186610cae 0x2224076843908bd) (w 0x2437e81af0cbe 0x14a41a78173005e 0x196c33280170996 0x198c0018661000a)) (q (w 0x144c01040098022 0x45431b864302da 0x198433181730782 0x17040dc83050006) (w 0x84c00d402f8cc6 0x6416782590d5a 0x195c21986d903fe 0x1432d834f005e))) (q (q (w 0x4401c81b909fa 0xc33086630012 0x4f403188dc8023 0xda40e684a9027e) (w 0x4432c82ed0162 0x198400481b902e6 0xc002865b0cc6 0x16002865a8007)) (q (w 0x2a004c6c50041 0xe84063400b8432 0x1ebc2cb864703c6 0x241c3e8832d0bb6) (w 0x13ac006808b010a 0x6e41dc837700fa 0x361ce80450392 0xec40a386ff04d9))))) (q (q (q (q (w 0x72008c34f019a 0x1524009400b8016 0x3b41f6824101e2 0x2a009c0850bb6) (w 0x9c42ba400b81be 0x142c2ca856d016a 0x113405e85590ab6 0xea41d2821900a6)) (q (w 0x149c217853a8033 0xdc005865f0006 0x43c014401b800a 0x18243e1856d1276) (w 0x40404585b30bb6 0x904003817101ea 0x864029801b01da 0x312003c037000a))) (q (q (w 0xd3c1c480110aee 0x149c00380d30cba 0x1401b800b0006 0x364004858e800f) (w 0x6400f809d0146 0x6e400583a50752 0x2600580530056 0x1e442b681330f39)) (q (w 0xe941d480210c6e 0x72422540198432 0x9dc08386b5012e 0x15cc362864710d6) (w 0x176c2e987af0b2e 0x6e410c86c3065a 0x12ec3ae401b89d6 0x6e449d86ab0042)))) (q (q (q (w 0x25c08385be803b 0x15cc2a480270c8e 0x176c2e987af0b2e 0x18f438640278372) (w 0x7425d8473031e 0x28c05780270d56 0x760dc800b00a6 0xcb400d808b0025)) (q (w 0x36c00c801d005a 0x19940dc84eb0012 0xc140018485000e 0xdc005821900a6) (w 0xeb432b4007800a 0x11cc0c640098006 0x15ec483826501ce 0x7241bb888102ea))) (q (q (w 0xc404e80a3039a 0x3402283b900fa 0x2e1ce80df0372 0x1994004c0070011) (w 0xdc00184850016 0x2005c005000e 0xf4c0f180d902d2 0x8431d85970a92)) (q (w 0xe941d4801f0182 0x1bc2000c1b90062 0x8c21786790a5a 0x19ec04d8698801b) (w 0x16bc0ba400d801a 0x1bcc07a894b0bb6 0x6e4018800102e2 0x1114447400189d6)))))) (q (q (q (w 0x1b742fb816b01c2 0x18c431b85490e8e 0xe941d480210c76 0xfb407880ed0372) (w 0x14b4008401389d6 0x5d2008c6790cce 0x1ad40ec894b010e 0x174c32088cb05ea)) (q (w 0x441a880250ad6 0xc1400080d30026 0x3b400281b902ca 0x1c00683ed01e2) (w 0x199427580370006 0x1962000c00b0012 0x12141ce80df002a 0x1e00080050006))) (q (q (w 0x1aaa000c0010cb1 0xbb400b897b004e 0x185c36a813d013a 0x4176808f006e) (w 0xc9a004c00500a6 0x2e1d48473043e 0x34c32e852d0e4d 0x1c001800f0cae)) (q (w 0x15141b8836b0012 0xdc005808f0372 0x4176801709d6 0xa) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h27 h28 h44 h52 h58 h59 h63 h64 h78 h92 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u91 := (R (R (R Z3945 u14 14) u27 27) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u124 := (R (R (R Z3958 u14 14) u60 60) u78 78)
  have u90 := (R u124 (R u92 (R u91 Z1424 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1427 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1429 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1430 91) 92) 124)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u12 := (R (R (R Z3918 u14 14) u76 76) u78 78)
  have u20 := (R (R (R Z3943 u14 14) u78 78) u84 84)
  have u26 := (R (R (R Z3944 u14 14) u78 78) u90 90)
  have u32 := (R (R (R Z3946 u14 14) u78 78) u96 96)
  have good : Claims4 f s2339985 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1753,Z2589,Z3786⟩,⟨Z455,(R u101 Z1934 101),(R (R Z2856 u117 117) u127 127),Z4112⟩,⟨(R u20 Z946 20),(R u121 Z2109 121),(R (R Z3180 u58 58) u64 64),(R u20 Z946 20)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2356,Z3564,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u65 Z68 65),Z1783,(R Z2646 u123 123),Z3830⟩,⟨(R u12 Z519 12),Z1983,Z2899,Z4144⟩,⟨(R u85 Z1060 85),Z2169,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u85 Z1060 85)⟩,⟨(R u21 Z1455 21),(R u63 Z2390 63),Z3641,(R u21 Z1455 21)⟩⟩,⟨⟨Z141,Z1822,Z2767,Z3882⟩,⟨(R (R Z642 u5 5) u14 14),Z2025,(R u121 Z2932 121),(R (R Z642 u5 5) u14 14)⟩,⟨(R u85 Z1112 85),Z2250,Z3328,(R u85 Z1112 85)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z2435,Z3680,(R (R (R Z1549 u78 78) u90 90) u96 96)⟩⟩,⟨⟨(R Z352 u69 69),Z1870,Z2799,(R (R Z3954 u14 14) u78 78)⟩,⟨Z812,Z2055,(R u124 (R u92 Z3091 92) 124),Z812⟩,⟨(R u32 (R u20 Z1187 20) 32),(R u101 Z2311 101),Z3449,(R u32 (R u20 Z1187 20) 32)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2483,Z3749,(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1757,Z2594,Z3792⟩,⟨(R u26 Z469 26),(R u101 Z1939 101),Z2875,Z4117⟩,⟨(R u91 Z982 91),(R (R Z2140 u44 44) u58 58),Z3187,(R u91 Z982 91)⟩,⟨(R u26 Z1293 26),Z2367,Z3570,(R u26 Z1293 26)⟩⟩,⟨⟨(R u1 Z90 1),Z1796,(R u124 Z2678 124),Z3854⟩,⟨(R u91 Z554 91),(R u101 Z1995 101),Z2908,Z4163⟩,⟨Z1076,(R (R Z2193 u44 44) u59 59),(R u124 Z3302 124),Z1076⟩,⟨(R u85 Z1490 85),(R u63 Z2399 63),Z3652,(R u85 Z1490 85)⟩⟩,⟨⟨(R u20 (R u12 Z155 12) 20),(R (R Z1843 u44 44) u52 52),Z2773,Z3886⟩,⟨Z748,Z2031,(R u121 Z2940 121),Z748⟩,⟨(R u21 Z1131 21),(R u124 Z2255 124),Z3339,(R u21 Z1131 21)⟩,⟨(R u63 (R u32 Z1557 32) 63),(R (R Z2458 u44 44) u64 64),Z3710,(R u63 (R u32 Z1557 32) 63)⟩⟩,⟨⟨Z404,(R u101 Z1891 101),(R u63 Z2811 63),Z3970⟩,⟨(R u20 Z896 20),Z2060,Z3105,(R u20 Z896 20)⟩,⟨(R u32 (R u20 Z1193 20) 32),Z2325,Z3508,(R u32 (R u20 Z1193 20) 32)⟩,⟨Z1724,Z2487,Z3760,Z1724⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1763 u97 97),(R (R Z2619 u52 52) u59 59),Z3820⟩,⟨(R u26 Z479 26),(R u37 Z1959 37),(R (R Z2884 u52 52) u64 64),Z4125⟩,⟨(R u20 Z1001 20),Z2145,Z3205,(R u20 Z1001 20)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z2380 u78 78),Z3616,(R (R (R u26 Z1312 26) u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z102 1),Z1801,Z2685,Z3873⟩,⟨(R u12 Z567 12),(R u101 Z1999 101),(R u57 Z2923 57),(R u12 Z567 12)⟩,⟨(R u21 Z1085 21),Z2201,Z3317,(R u21 Z1085 21)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z2412,Z3658,(R u32 (R u26 Z1501 26) 32)⟩⟩,⟨⟨(R u20 Z160 20),Z1849,Z2790,Z3909⟩,⟨Z776,Z2043,(R u121 Z2944 121),Z776⟩,⟨(R u85 Z1156 85),(R u124 Z2263 124),Z3427,(R u85 Z1156 85)⟩,⟨(R u91 Z1591 91),Z2464,Z3716,(R u91 Z1591 91)⟩⟩,⟨⟨Z429,(R u37 Z1906 37),(R u63 Z2815 63),Z3974⟩,⟨(R u26 Z901 26),(R u57 Z2074 57),(R u63 (R u57 Z3117 57) 63),(R u26 Z901 26)⟩,⟨(R u32 (R u20 Z1199 20) 32),Z2335,Z3514,(R u32 (R u20 Z1199 20) 32)⟩,⟨Z1729,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3764,Z1729⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1773,(R Z2641 u123 123),Z3826⟩,⟨Z512,(R u37 Z1970 37),Z2889,Z4133⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z2165,Z3210,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩,⟨(R u92 (R u91 Z1372 91) 92),Z2386,Z3620,(R u92 (R u91 Z1372 91) 92)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1814 u97 97),Z2753,Z3878⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z2017,(R u57 Z2927 57),(R (R (R u12 Z588 12) u28 28) u44 44)⟩,⟨(R u85 Z1107 85),(R Z2219 u123 123),Z3322,(R u85 Z1107 85)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z2421,Z3665,(R u32 (R u26 Z1513 26) 32)⟩⟩,⟨⟨Z286,Z1865,Z2794,(R (R Z3950 u14 14) u78 78)⟩,⟨(R u32 Z787 32),Z2049,(R u124 (R u121 Z2975 121) 124),(R u32 Z787 32)⟩,⟨(R u85 Z1168 85),(R u37 Z2287 37),Z3436,(R u85 Z1168 85)⟩,⟨(R u32 Z1614 32),Z2474,Z3722,(R u32 Z1614 32)⟩⟩,⟨⟨(R u65 Z441 65),(R u37 Z1911 37),Z2838,Z4105⟩,⟨(R (R Z932 u81 81) u84 84),(R u121 Z2096 121),(R u121 Z3150 121),(R (R Z932 u81 81) u84 84)⟩,⟨Z1224,Z2346,Z3521,Z1224⟩,⟨(R Z1737 u33 33),(R (R Z2565 u52 52) u58 58),Z3780,(R Z1737 u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1754,Z2590,Z3787⟩,⟨Z459,(R u101 Z1936 101),(R (R Z2858 u117 117) u127 127),Z4114⟩,⟨(R (R Z962 u17 17) u27 27),(R Z2112 u97 97),(R (R Z3181 u58 58) u64 64),(R (R Z962 u17 17) u27 27)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2358,Z3566,(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨(R u65 Z69 65),Z1785,Z2674,Z3831⟩,⟨(R u12 Z521 12),(R u101 Z1985 101),Z2905,Z4146⟩,⟨(R u85 Z1062 85),Z2170,(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u85 Z1062 85)⟩,⟨(R u85 Z1475 85),(R u63 Z2392 63),Z3644,(R u85 Z1475 85)⟩⟩,⟨⟨(R u20 (R u12 Z149 12) 20),Z1831,Z2768,Z3883⟩,⟨(R (R Z643 u5 5) u14 14),Z2028,(R u121 Z2933 121),(R (R Z643 u5 5) u14 14)⟩,⟨Z1128,Z2251,Z3331,Z1128⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z2437,Z3690,(R (R (R Z1552 u78 78) u90 90) u96 96)⟩⟩,⟨⟨Z401,(R u37 Z1879 37),(R Z2802 u117 117),(R (R Z3957 u14 14) u78 78)⟩,⟨(R (R (R Z824 u76 76) u78 78) u96 96),Z2056,(R u124 (R u92 Z3096 92) 124),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨(R u20 Z1189 20),(R u101 Z2316 101),Z3460,(R u20 Z1189 20)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2484,Z3756,(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1758,(R (R Z2615 u52 52) u59 59),Z3810⟩,⟨(R u26 (R u12 Z473 12) 26),(R u101 Z1941 101),(R (R Z2880 u52 52) u64 64),Z4120⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z2141 u44 44) u58 58),Z3193,(R (R Z985 u81 81) u84 84)⟩,⟨(R u26 Z1305 26),Z2369,Z3613,(R u26 Z1305 26)⟩⟩,⟨⟨(R u1 Z91 1),Z1797,Z2679,Z3861⟩,⟨(R u91 Z557 91),(R u101 Z1996 101),Z2909,(R u91 Z557 91)⟩,⟨(R u21 Z1077 21),(R (R Z2194 u44 44) u59 59),Z3304,(R u21 Z1077 21)⟩,⟨(R u85 Z1493 85),(R u63 Z2401 63),Z3653,(R u85 Z1493 85)⟩⟩,⟨⟨(R u12 Z156 12),(R (R Z1844 u44 44) u52 52),(R Z2776 u53 53),(R (R Z3896 u14 14) u78 78)⟩,⟨Z751,Z2034,(R u121 Z2941 121),Z751⟩,⟨(R u21 Z1133 21),(R u124 Z2257 124),Z3341,(R u21 Z1133 21)⟩,⟨(R u32 Z1561 32),(R Z2459 u64 64),Z3712,(R u32 Z1561 32)⟩⟩,⟨⟨Z405,(R u101 Z1895 101),Z2812,Z3971⟩,⟨(R u26 (R u20 Z897 20) 26),Z2064,(R u63 (R u57 Z3106 57) 63),(R u26 (R u20 Z897 20) 26)⟩,⟨(R u20 Z1195 20),Z2329,Z3509,(R u20 Z1195 20)⟩,⟨Z1726,Z2488,Z3761,Z1726⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1765,Z2630,Z3821⟩,⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R u37 Z1960 37),(R (R Z2885 u52 52) u64 64),Z4126⟩,⟨(R (R u20 Z1010 20) u28 28),Z2154,Z3206,(R (R u20 Z1010 20) u28 28)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u58 58),Z2382,Z3617,(R (R (R u26 Z1314 26) u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z103 1),Z1808,(R u124 Z2687 124),Z3874⟩,⟨(R u12 Z570 12),(R u101 Z2000 101),(R u57 Z2924 57),(R u12 Z570 12)⟩,⟨(R u85 Z1103 85),Z2205,Z3318,(R u85 Z1103 85)⟩,⟨(R u32 Z1504 32),Z2413,Z3660,(R u32 Z1504 32)⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),Z1851,Z2791,Z3914⟩,⟨Z777,Z2045,(R (R u121 Z2945 121) u123 123),Z777⟩,⟨(R u85 Z1158 85),(R u124 Z2266 124),Z3432,(R u85 Z1158 85)⟩,⟨(R u91 Z1596 91),Z2465,Z3718,(R u91 Z1596 91)⟩⟩,⟨⟨(R u65 Z434 65),(R u37 Z1907 37),(R u63 Z2823 63),Z3977⟩,⟨(R u26 Z903 26),(R u57 Z2076 57),(R u63 (R u57 Z3118 57) 63),(R u26 Z903 26)⟩,⟨(R u32 (R u20 Z1200 20) 32),Z2340,Z3515,(R u32 (R u20 Z1200 20) 32)⟩,⟨Z1732,Z2541,Z3775,Z1732⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1774,(R Z2642 u123 123),Z3827⟩,⟨(R u12 Z513 12),(R u37 Z1971 37),Z2893,Z4134⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2166,(R u63 Z3227 63),(R (R (R u20 Z1015 20) u28 28) u52 52)⟩,⟨(R u92 (R u91 Z1375 91) 92),Z2387,Z3632,(R u92 (R u91 Z1375 91) 92)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1817 u97 97),Z2764,Z3879⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z2019,(R u57 Z2928 57),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R u85 Z1108 85),(R Z2220 u123 123),Z3323,(R u85 Z1108 85)⟩,⟨(R u32 Z1515 32),Z2426,Z3666,(R u32 Z1515 32)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1866,Z2795,(R (R Z3951 u14 14) u78 78)⟩,⟨(R u32 (R u12 Z794 12) 32),Z2051,(R u121 Z2977 121),(R u32 (R u12 Z794 12) 32)⟩,⟨(R u85 Z1170 85),(R u101 Z2304 101),Z3437,(R u85 Z1170 85)⟩,⟨(R u32 (R Z1627 u28 28) 32),Z2477,Z3724,(R u32 (R Z1627 u28 28) 32)⟩⟩,⟨⟨(R u65 Z443 65),(R u37 Z1913 37),Z2839,Z4106⟩,⟨(R (R (R Z933 u81 81) u84 84) u90 90),(R u121 Z2100 121),(R (R Z3155 u117 117) u127 127),(R (R (R Z933 u81 81) u84 84) u90 90)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z2351 u14 14),Z3524,(R (R Z1229 u84 84) u96 96)⟩,⟨Z1749,(R (R Z2567 u52 52) u58 58),Z3782,Z1749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1755,Z2591,Z3789⟩,⟨(R u26 (R u12 Z462 12) 26),(R u101 Z1937 101),Z2859,Z4115⟩,⟨(R u91 Z979 91),Z2117,(R (R Z3184 u58 58) u64 64),(R u91 Z979 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2361,Z3568,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1787 u33 33),(R u124 Z2675 124),Z3832⟩,⟨(R Z538 u27 27),(R u101 Z1986 101),Z2906,Z4150⟩,⟨(R u85 Z1066 85),Z2188,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u85 Z1066 85)⟩,⟨(R u85 Z1481 85),(R u63 Z2394 63),Z3645,(R u85 Z1481 85)⟩⟩,⟨⟨(R u12 Z150 12),(R (R Z1839 u44 44) u52 52),Z2770,Z3884⟩,⟨(R (R Z665 u69 69) u78 78),Z2029,(R u121 Z2934 121),(R (R Z665 u69 69) u78 78)⟩,⟨Z1129,(R u124 Z2252 124),Z3333,Z1129⟩,⟨Z1553,Z2444,Z3707,Z1553⟩⟩,⟨⟨Z402,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2803 u117 117),(R (R Z3959 u14 14) u78 78)⟩,⟨Z883,Z2057,(R u124 (R u92 Z3097 92) 124),Z883⟩,⟨(R u32 Z1190 32),(R u101 Z2320 101),Z3500,(R u32 Z1190 32)⟩,⟨Z1712,Z2485,Z3758,Z1712⟩⟩⟩,⟨⟨⟨Z35,(R Z1760 u97 97),(R (R Z2616 u52 52) u59 59),Z3816⟩,⟨(R u12 Z474 12),Z1957,(R (R Z2881 u52 52) u64 64),Z4122⟩,⟨(R u20 Z992 20),(R (R Z2143 u44 44) u58 58),Z3194,(R u20 Z992 20)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u58 58),Z2372,Z3614,(R (R (R u26 Z1310 26) u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z92 1),Z1799,(R u124 Z2681 124),Z3866⟩,⟨(R u91 Z558 91),(R u101 Z1997 101),Z2910,(R u91 Z558 91)⟩,⟨(R u21 Z1078 21),(R (R Z2195 u44 44) u59 59),(R u124 Z3307 124),(R u21 Z1078 21)⟩,⟨Z1496,(R u63 Z2402 63),Z3654,Z1496⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),Z1845,(R Z2777 u53 53),Z3897⟩,⟨Z759,Z2035,(R u121 Z2942 121),Z759⟩,⟨(R u21 Z1140 21),Z2260,Z3410,(R u21 Z1140 21)⟩,⟨(R u63 (R u32 Z1562 32) 63),(R (R Z2460 u44 44) u64 64),Z3713,(R u63 (R u32 Z1562 32) 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2813,Z3972⟩,⟨(R u26 (R u20 Z898 20) 26),(R u57 Z2067 57),(R u57 Z3111 57),(R u26 (R u20 Z898 20) 26)⟩,⟨(R u32 Z1196 32),Z2330,Z3510,(R u32 Z1196 32)⟩,⟨Z1727,(R u57 Z2490 57),Z3762,Z1727⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1770,Z2636,Z3823⟩,⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R u37 Z1961 37),Z2887,Z4129⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),Z2158,Z3207,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩,⟨(R u92 (R u91 Z1369 91) 92),Z2383,Z3618,(R u92 (R u91 Z1369 91) 92)⟩⟩,⟨⟨(R u1 Z104 1),Z1811,(R u124 Z2690 124),Z3875⟩,⟨(R u12 Z576 12),Z2011,(R u57 Z2925 57),(R u12 Z576 12)⟩,⟨(R u85 Z1104 85),Z2207,Z3319,(R u85 Z1104 85)⟩,⟨(R u26 Z1507 26),Z2415,Z3661,(R u26 Z1507 26)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z1853,Z2792,(R (R Z3940 u14 14) u78 78)⟩,⟨(R u32 (R u12 Z783 12) 32),Z2046,(R u124 (R u121 Z2973 121) 124),(R u32 (R u12 Z783 12) 32)⟩,⟨(R u85 Z1159 85),(R Z2271 u76 76),Z3433,(R u85 Z1159 85)⟩,⟨(R u32 Z1608 32),Z2471,Z3719,(R u32 Z1608 32)⟩⟩,⟨⟨(R u65 Z437 65),(R u37 Z1908 37),(R u63 Z2824 63),Z4103⟩,⟨(R (R (R Z930 u81 81) u84 84) u90 90),(R u57 Z2080 57),(R u121 Z3137 121),(R (R (R Z930 u81 81) u84 84) u90 90)⟩,⟨(R u20 Z1201 20),Z2341,Z3517,(R u20 Z1201 20)⟩,⟨(R Z1734 u33 33),Z2560,Z3776,(R Z1734 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1775,(R Z2644 u123 123),Z3828⟩,⟨(R u12 Z516 12),(R u37 Z1972 37),Z2897,Z4137⟩,⟨(R u21 Z1044 21),Z2167,(R u63 Z3231 63),(R u21 Z1044 21)⟩,⟨(R (R u91 Z1393 91) u123 123),(R u63 Z2388 63),Z3635,(R (R u91 Z1393 91) u123 123)⟩⟩,⟨⟨(R u65 Z129 65),Z1818,Z2765,Z3880⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z2022,(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,⟨(R u85 Z1109 85),(R Z2221 u123 123),Z3325,(R u85 Z1109 85)⟩,⟨(R u26 Z1518 26),(R Z2429 u127 127),Z3668,(R u26 Z1518 26)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1868,Z2796,(R (R Z3952 u14 14) u78 78)⟩,⟨(R u12 Z795 12),Z2052,(R u121 Z2978 121),(R u12 Z795 12)⟩,⟨(R u85 Z1171 85),(R u101 Z2307 101),Z3439,(R u85 Z1171 85)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2479,Z3742,(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R u101 Z1932 101),Z2851,Z4107⟩,⟨Z936,(R u121 Z2102 121),Z3158,Z936⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z2353 u14 14),Z3525,(R (R Z1230 u84 84) u96 96)⟩,⟨Z1750,Z2579,Z3783,Z1750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1756,Z2593,Z3791⟩,⟨(R u12 Z463 12),(R u101 Z1938 101),Z2862,Z4116⟩,⟨(R u91 Z980 91),(R (R Z2138 u44 44) u58 58),Z3186,(R u91 Z980 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2366,Z3569,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1788 u33 33),Z2676,Z3833⟩,⟨(R u91 Z550 91),(R u101 Z1987 101),Z2907,Z4152⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2191 u44 44) u59 59),(R u124 Z3301 124),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1488 85),(R u63 Z2398 63),Z3651,(R u85 Z1488 85)⟩⟩,⟨⟨(R u20 Z151 20),(R (R Z1842 u44 44) u52 52),Z2771,Z3885⟩,⟨Z747,Z2030,(R u121 Z2939 121),Z747⟩,⟨(R u21 Z1130 21),Z2254,Z3337,(R u21 Z1130 21)⟩,⟨(R u32 Z1556 32),(R (R Z2456 u44 44) u64 64),Z3708,(R u32 Z1556 32)⟩⟩,⟨⟨Z403,(R u101 Z1889 101),Z2806,Z3969⟩,⟨(R u26 (R u20 Z894 20) 26),Z2058,(R u124 (R Z3099 u123 123) 124),(R u26 (R u20 Z894 20) 26)⟩,⟨(R u32 Z1191 32),(R u101 Z2322 101),Z3505,(R u32 Z1191 32)⟩,⟨Z1723,Z2486,Z3759,Z1723⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1761 u97 97),(R (R Z2618 u52 52) u59 59),Z3817⟩,⟨(R u26 (R u12 Z475 12) 26),Z1958,(R Z2883 u64 64),Z4124⟩,⟨(R u20 Z995 20),Z2144,Z3198,(R u20 Z995 20)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u58 58),(R Z2379 u78 78),Z3615,(R (R (R u26 Z1311 26) u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z99 1),Z1800,(R u124 Z2684 124),Z3868⟩,⟨(R u12 Z566 12),(R u101 Z1998 101),Z2911,(R u12 Z566 12)⟩,⟨(R u21 Z1080 21),Z2198,(R (R Z3314 u96 96) u127 127),(R u21 Z1080 21)⟩,⟨Z1500,Z2409,Z3656,Z1500⟩⟩,⟨⟨(R u12 Z159 12),Z1846,(R Z2778 u53 53),Z3906⟩,⟨Z772,Z2042,(R u121 Z2943 121),Z772⟩,⟨(R u21 Z1144 21),(R u124 Z2261 124),Z3424,(R u21 Z1144 21)⟩,⟨(R u63 (R u32 Z1563 32) 63),(R (R Z2461 u44 44) u64 64),Z3715,(R u63 (R u32 Z1563 32) 63)⟩⟩,⟨⟨(R u1 Z421 1),Z1905,(R u63 Z2814 63),Z3973⟩,⟨(R u20 Z899 20),(R u57 Z2070 57),(R u57 Z3112 57),(R u20 Z899 20)⟩,⟨(R u32 Z1197 32),Z2332,Z3512,(R u32 Z1197 32)⟩,⟨Z1728,(R u121 Z2516 121),Z3763,Z1728⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1771,Z2639,Z3825⟩,⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R u37 Z1969 37),Z2888,Z4131⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),Z2164,Z3208,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩,⟨(R u92 (R u91 Z1370 91) 92),(R u63 Z2385 63),Z3619,(R u92 (R u91 Z1370 91) 92)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1813 u97 97),(R Z2696 u84 84),Z3876⟩,⟨(R (R u12 Z586 12) u28 28),Z2016,(R u57 Z2926 57),(R (R u12 Z586 12) u28 28)⟩,⟨(R u85 Z1106 85),(R Z2217 u123 123),Z3321,(R u85 Z1106 85)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z2417,Z3663,(R u32 (R u26 Z1511 26) 32)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z1855,Z2793,(R (R Z3949 u14 14) u78 78)⟩,⟨(R u12 Z784 12),Z2048,(R u124 (R u121 Z2974 121) 124),(R u12 Z784 12)⟩,⟨(R u85 Z1167 85),(R u37 Z2278 37),Z3434,(R u85 Z1167 85)⟩,⟨(R u32 Z1609 32),Z2472,Z3721,(R u32 Z1609 32)⟩⟩,⟨⟨(R u65 Z440 65),(R u37 Z1910 37),(R Z2829 u53 53),Z4104⟩,⟨(R (R (R Z931 u81 81) u84 84) u90 90),(R u121 Z2093 121),(R u121 Z3138 121),(R (R (R Z931 u81 81) u84 84) u90 90)⟩,⟨Z1218,Z2343,Z3519,Z1218⟩,⟨(R Z1735 u33 33),(R (R Z2563 u52 52) u58 58),Z3778,(R Z1735 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1782,(R Z2645 u123 123),Z3829⟩,⟨(R u12 Z517 12),(R u37 Z1974 37),Z2898,Z4141⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2168,(R (R u63 (R Z3232 u59 59) 63) u64 64),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u21 Z1449 21),Z2389,Z3639,(R u21 Z1449 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1819,Z2766,Z3881⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z2023,(R u121 Z2931 121),(R (R (R u12 Z591 12) u28 28) u44 44)⟩,⟨(R u85 Z1111 85),(R Z2222 u123 123),Z3327,(R u85 Z1111 85)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z2432 u127 127),Z3670,(R (R (R Z1547 u78 78) u90 90) u96 96)⟩⟩,⟨⟨Z334,Z1869,Z2797,(R (R Z3953 u14 14) u78 78)⟩,⟨(R u32 (R u12 Z796 12) 32),Z2054,(R u121 Z2980 121),(R u32 (R u12 Z796 12) 32)⟩,⟨Z1182,(R u101 Z2310 101),Z3441,Z1182⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2482,Z3746,(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩⟩,⟨⟨(R u65 Z450 65),(R u101 Z1933 101),(R (R Z2853 u117 117) u127 127),Z4110⟩,⟨(R u20 Z943 20),(R u121 Z2106 121),(R (R Z3179 u58 58) u64 64),(R u20 Z943 20)⟩,⟨Z1235,(R Z2354 u14 14),Z3563,Z1235⟩,⟨Z1752,Z2588,Z3784,Z1752⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
