import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2676202 : Store4 := (node (node (node (node (node (lf 155653) (lf 101716973658265) (lf 827491) (lf 92369446043676)) (node (lf 46731190542357) (lf 9445602264933595545776) (lf 1007707) (lf 46731190542357)) (node (lf 53330676293661) (lf 15906611405) (lf 3522857) (lf 53330676293661)) (node (lf 12685025453) (lf 1008925627771322520) (lf 3408225) (lf 12685025453))) (node (node (lf 13221666949) (lf 35738221977645) (lf 7449944135) (lf 98967321215016)) (node (lf 99516339658901) (lf 125908377215173) (lf 210014909087838) (lf 99516339658901)) (node (lf 29140078370853) (lf 53331750395921) (lf 3359031) (lf 29140078370853)) (node (lf 1450033) (lf 53332555767837) (lf 3178861) (lf 1450033))) (node (node (lf 40133852209157) (lf 139100906021021) (lf 1639370194458083372) (lf 138551351017536)) (node (lf 188435) (lf 40136939708425) (lf 3187075) (lf 188435)) (node (lf 335911) (lf 6107586579) (lf 3178821) (lf 335911)) (node (lf 11879653521) (lf 123709890928797) (lf 3416479) (lf 11879653521))) (node (node (lf 110511187435657) (lf 532543) (lf 130857723101360) (lf 110511187435657)) (node (lf 7969822186296669536392) (lf 745551) (lf 3178773) (lf 7969822186296669536392)) (node (lf 828759099802173604) (lf 990910679573102740) (lf 3391829) (lf 828759099802173604)) (node (lf 101716973625493) (lf 778319) (lf 109960827043856) (lf 101716973625493)))) (node (node (node (lf 1204359) (lf 12953526425) (lf 59930430971973) (lf 116558702215196)) (node (lf 29139004465157) (lf 1613893) (lf 68727732019293) (lf 29139004465157)) (node (lf 53330676293649) (lf 6375989319) (lf 3260715) (lf 53330676293649)) (node (lf 15906349229) (lf 104576584825608357357961242) (lf 3539297) (lf 15906349229))) (node (node (lf 4764803079) (lf 68723839311917) (lf 7449665575) (lf 123156577386536)) (node (lf 99516339626117) (lf 954875284611965060) (lf 1720442135247568958) (lf 99516339626117)) (node (lf 55528894341157) (lf 123709085556937) (lf 3506487) (lf 55528894341157)) (node (lf 26941055115281) (lf 68725718556749) (lf 3482023) (lf 26941055115281))) (node (node (lf 40134926016521) (lf 106115557073053) (lf 16980484269) (lf 138551887888456)) (node (lf 10134634630) (lf 12101532526851584983048) (lf 3293443) (lf 10134634630)) (node (lf 11678310534) (lf 1531274456545771540) (lf 3375433) (lf 11678310534)) (node (lf 483379) (lf 121510330736797) (lf 3359103) (lf 483379))) (node (node (lf 1543675923) (lf 12886466746) (lf 1007715) (lf 1543675923)) (node (lf 1270064576834273307) (lf 1794255) (lf 3424537) (lf 1270064576834273307)) (node (lf 828759099802157192) (lf 188021991850006) (lf 3539285) (lf 828759099802157192)) (node (lf 101167217803412) (lf 12986944728738600452128) (lf 138548129792016) (lf 101167217803412)))) (node (node (node (lf 4630585349) (lf 4094124083) (lf 13134568226422340206628) (lf 1376296)) (node (lf 83417800140907063963435012) (lf 46734143692805) (lf 14020088513050138345532) (lf 83417800140907063963435012)) (node (lf 123705863938201) (lf 14966989007) (lf 3211569) (lf 123705863938201)) (node (lf 7449468967) (lf 53332555817045) (lf 3506533) (lf 7449468967))) (node (node (lf 11208302727) (lf 68723570745373) (lf 1612349146718060582) (lf 116560312827956)) (node (lf 6641530511650192507012) (lf 5302198343) (lf 17249050849) (lf 6641530511650192507012)) (node (lf 99517145063557) (lf 15101206729) (lf 3277117) (lf 99517145063557)) (node (lf 11215908654132681342992) (lf 105181121531399715726917660) (lf 3506547) (lf 11215908654132681342992))) (node (node (lf 79791760605864921497911300) (lf 139100905971885) (lf 909359) (lf 125359358771296)) (node (lf 1261025489527685140) (lf 119311039013001) (lf 3449251) (lf 1261025489527685140)) (node (lf 57727112241189) (lf 121510599237829) (lf 3490121) (lf 57727112241189)) (node (lf 29140480991253) (lf 9298167940976811278492) (lf 3473791) (lf 29140480991253))) (node (node (lf 84672462880915) (lf 35738221944865) (lf 811059) (lf 84672462880915)) (node (lf 121506840682651) (lf 7315529805) (lf 3195163) (lf 121506840682651)) (node (lf 1532079) (lf 123709622493337) (lf 3473751) (lf 1532079)) (node (lf 170428463464486) (lf 123710025212065) (lf 98966247473176) (lf 170428463464486)))) (node (node (node (lf 10000343173) (lf 1548349) (lf 15839568068) (lf 1736788)) (node (lf 117108257235091) (lf 11953868503918762827780) (lf 140754468700348) (lf 117108257235091)) (node (lf 123708011454617) (lf 1712209) (lf 3424565) (lf 123708011454617)) (node (lf 16040468655) (lf 51133398294557) (lf 3424615) (lf 16040468655))) (node (node (lf 1122313) (lf 106115557187741) (lf 57731139051561) (lf 109964048269376)) (node (lf 1677910035) (lf 581639) (lf 2105537) (lf 1677910035)) (node (lf 1026915284316102788) (lf 6107603027) (lf 3440961) (lf 1026915284316102788)) (node (lf 106114751766697) (lf 121510733455517) (lf 3187075) (lf 106114751766697))) (node (node (lf 110512261111943) (lf 1564735) (lf 17248919729) (lf 110512261111943)) (node (lf 119307817394325) (lf 972891882211819656) (lf 3383707) (lf 119307817394325)) (node (lf 10920940892388331929608) (lf 120960776315076) (lf 3293515) (lf 10920940892388331929608)) (node (lf 11363464594523139899412) (lf 6510338127) (lf 85771570872336) (lf 11363464594523139899412))) (node (node (lf 29139004465171) (lf 1441187618913386528) (lf 17181638840) (lf 29139004465171)) (node (lf 18143888220177) (lf 14027432133) (lf 3309861) (lf 18143888220177)) (node (lf 7315267629) (lf 15101272265) (lf 3178845) (lf 7315267629)) (node (lf 1396149972701069334) (lf 9445746397716005191840) (lf 123155503644696) (lf 1396149972701069334))))) (node (node (node (node (lf 141838207991812) (lf 12416622761) (lf 1876069) (lf 98966515908636)) (node (lf 29138736029701) (lf 9445602264933595545760) (lf 1007675) (lf 29138736029701)) (node (lf 35736342700049) (lf 5436465223) (lf 3162411) (lf 35736342700049)) (node (lf 15906250925) (lf 1794139) (lf 3440993) (lf 15906250925))) (node (node (lf 13221798021) (lf 35738221977629) (lf 7449944103) (lf 105564391079976)) (node (lf 117108525703317) (lf 117111478853765) (lf 210014909087806) (lf 117108525703317)) (node (lf 29139809902597) (lf 53331750363153) (lf 3408183) (lf 29139809902597)) (node (lf 35737416622121) (lf 68725987057741) (lf 3244397) (lf 35737416622121))) (node (node (lf 40134925950981) (lf 106115557138605) (lf 1639378441399271468) (lf 116561655005256)) (node (lf 188423) (lf 44535120437257) (lf 3227907) (lf 188423)) (node (lf 385063) (lf 1744981) (lf 3227973) (lf 385063)) (node (lf 12953460881) (lf 139103322218701) (lf 3441021) (lf 12953460881))) (node (node (lf 110512261177481) (lf 4362592303) (lf 1153052362329948336) (lf 110512261177481)) (node (lf 7969822190145161576584) (lf 181425459019852) (lf 3277077) (lf 7969822190145161576584)) (node (lf 792726454291169416) (lf 6375923735) (lf 3424597) (lf 792726454291169416)) (node (lf 103915996881045) (lf 1843297) (lf 116557896908816) (lf 103915996881045)))) (node (node (node (lf 9798992004) (lf 12416524441) (lf 57731139018789) (lf 123155772080156)) (node (lf 46731190509573) (lf 46734412161093) (lf 1711436586065690716) (lf 46731190509573)) (node (lf 10625612834976674545680) (lf 7449731143) (lf 3309867) (lf 10625612834976674545680)) (node (lf 3288719399) (lf 14967087323) (lf 3375461) (lf 3288719399))) (node (node (lf 2617434119) (lf 68723839311901) (lf 1612349146718289990) (lf 125355600674856)) (node (lf 117108525670533) (lf 1026932878649892996) (lf 2105597) (lf 117108525670533)) (node (lf 55528894275589) (lf 14027432137) (lf 3522871) (lf 55528894275589)) (node (lf 35737416605713) (lf 51132995575837) (lf 3359091) (lf 35737416605713))) (node (node (lf 40134926082057) (lf 139101174472877) (lf 1135037413527748780) (lf 123159530176596)) (node (lf 1253401) (lf 12101532530700077023240) (lf 3326211) (lf 1253401)) (node (lf 1384489) (lf 1531270608053633044) (lf 3408201) (lf 1384489)) (node (lf 417811) (lf 139103053717661) (lf 3383707) (lf 417811))) (node (node (lf 1812111379) (lf 12886466734) (lf 1007699) (lf 1812111379)) (node (lf 1286173) (lf 14631420108) (lf 3490073) (lf 1286173)) (node (lf 163831125229612) (lf 188022797156374) (lf 3359063) (lf 163831125229612)) (node (lf 846777897163456660) (lf 1585320401457348640) (lf 85772107743256) (lf 846777897163456660)))) (node (node (node (lf 2483200005) (lf 94905178124558541550665754) (lf 13134550210374361710628) (lf 1474612)) (node (lf 83418980732527781374738436) (lf 55530236715013) (lf 1711436585126035516) (lf 83418980732527781374738436)) (node (lf 106113677893777) (lf 14966972615) (lf 3309873) (lf 106113677893777)) (node (lf 7449600047) (lf 68725987057755) (lf 3539301) (lf 7449600047))) (node (node (lf 13355786375) (lf 95507501207548606221221916) (lf 7047258185) (lf 123157382692916)) (node (lf 7822122132367603810436) (lf 598087) (lf 17249050817) (lf 7822122132367603810436)) (node (lf 125906229469349) (lf 14027399313) (lf 3350935) (lf 125906229469349)) (node (lf 106114751783081) (lf 123709890978005) (lf 3539315) (lf 106114751783081))) (node (node (lf 92918464454791) (lf 139100905971869) (lf 16040714415) (lf 138553498501216)) (node (lf 1261021641035644936) (lf 972891882211819716) (lf 3482023) (lf 1261021641035644936)) (node (lf 26940786663433) (lf 121510599237781) (lf 3162443) (lf 26940786663433)) (node (lf 1387141674136125476) (lf 1826911) (lf 3506559) (lf 1387141674136125476))) (node (node (lf 1220629) (lf 1441187619047702576) (lf 679987) (lf 1220629)) (node (lf 103914654638229) (lf 6241755205) (lf 3326235) (lf 103914654638229)) (node (lf 12483674284) (lf 14564368585) (lf 3490135) (lf 12483674284)) (node (lf 170428463464470) (lf 123709890961569) (lf 105563317338136) (lf 170428463464470)))) (node (node (node (lf 11074084997) (lf 35738222026805) (lf 15839568036) (lf 1835104)) (node (lf 99516339626131) (lf 11953940561512800755716) (lf 1153060608667254972) (lf 99516339626131)) (node (lf 864779649611399312) (lf 53331750412361) (lf 3473717) (lf 864779649611399312)) (node (lf 12819226791) (lf 68725718605853) (lf 3457383) (lf 12819226791))) (node (node (lf 22541666164743) (lf 139101174472891) (lf 1941613) (lf 116561118134336)) (node (lf 1677910023) (lf 113812943986823) (lf 17248821441) (lf 1677910023)) (node (lf 1026919682631049348) (lf 5704933395) (lf 3506497) (lf 1026919682631049348)) (node (lf 11879686313) (lf 139103053766813) (lf 3219847) (lf 11879686313))) (node (node (lf 92919001325701) (lf 4362592315) (lf 17248690353) (lf 92919001325701)) (node (lf 119307280490633) (lf 972891882211803272) (lf 3178761) (lf 119307280490633)) (node (lf 101716705222821) (lf 120960776315028) (lf 3342667) (lf 101716705222821)) (node (lf 1387141674136010772) (lf 794719) (lf 1179664) (lf 1387141674136010772))) (node (node (lf 46731190509587) (lf 106115557171361) (lf 1024123) (lf 46731190509587)) (node (lf 35736342732825) (lf 15906513101) (lf 3375401) (lf 35736342732825)) (node (lf 4094009381) (lf 123709622395033) (lf 3277149) (lf 4094009381)) (node (lf 106115288703145) (lf 9445746397716005126304) (lf 125354526933016) (lf 106115288703145))))) (node (node (node (node (lf 1106053) (lf 12416622745) (lf 59930162520133) (lf 105563585773596)) (node (lf 46730922074117) (lf 9445602264933327044768) (lf 8255135803) (lf 46730922074117)) (node (lf 53328528744465) (lf 6376005711) (lf 3195179) (lf 53328528744465)) (node (lf 12684992677) (lf 6376104027) (lf 3490145) (lf 12684992677))) (node (node (lf 1105927) (lf 68723839311925) (lf 7047012391) (lf 109962437656616)) (node (lf 117108257235077) (lf 125907571875973) (lf 210014908956734) (lf 117108257235077)) (node (lf 55528894308389) (lf 12396576851988690042896) (lf 3424567) (lf 55528894308389)) (node (lf 26941189333009) (lf 53332555702301) (lf 3309933) (lf 26941189333009))) (node (node (lf 22541666230281) (lf 106115557138589) (lf 16980484325) (lf 123158724870216)) (node (lf 10201784466) (lf 57729259970569) (lf 3252619) (lf 10201784466)) (node (lf 319495) (lf 51132995510293) (lf 3260741) (lf 319495)) (node (lf 434227) (lf 123709890863261) (lf 3506557) (lf 434227))) (node (node (lf 110512261243017) (lf 516155) (lf 140753461969072) (lf 110512261243017)) (node (lf 7969822190145161560200) (lf 1695949) (lf 3375385) (lf 7969822190145161560200)) (node (lf 828755251310133384) (lf 188022797254726) (lf 3473749) (lf 828755251310133384)) (node (lf 103366442524836) (lf 53332690051105) (lf 123154966773776) (lf 103366442524836)))) (node (node (node (lf 1409359877) (lf 864792845361676440) (lf 59930162274341) (lf 125354795368476)) (node (lf 46732801187861) (lf 55530505183301) (lf 1711436586065690684) (lf 46732801187861)) (node (lf 88521223381137) (lf 7449862223) (lf 3326251) (lf 88521223381137)) (node (lf 4228259887) (lf 14967070875) (lf 3391845) (lf 4228259887))) (node (node (lf 4764917767) (lf 68723570810925) (lf 1612349146718289958) (lf 105565196386356)) (node (lf 117110136348821) (lf 1026937276964839556) (lf 17249050849) (lf 117110136348821)) (node (lf 10773348923201055662084) (lf 15101206733) (lf 3391803) (lf 10773348923201055662084)) (node (lf 35737416572945) (lf 68725718556701) (lf 3391859) (lf 35737416572945))) (node (node (lf 79790579942186610048679940) (lf 139101174472861) (lf 1957999) (lf 125358553464916)) (node (lf 10330320810210796666888) (lf 114912455614601) (lf 3350935) (lf 10330320810210796666888)) (node (lf 26940786663461) (lf 12544200348022960848916) (lf 3424585) (lf 26940786663461)) (node (lf 1482805) (lf 139103053652125) (lf 3408255) (lf 1482805))) (node (node (lf 1812127763) (lf 1581121) (lf 1007667) (lf 1812127763)) (node (lf 33537319477275) (lf 5436448837) (lf 3522841) (lf 33537319477275)) (node (lf 1433773) (lf 123709622493385) (lf 3408215) (lf 1433773)) (node (lf 4228276263) (lf 1585320401457250336) (lf 1245208) (lf 4228276263)))) (node (node (node (lf 4630683653) (lf 12819341499) (lf 13134568226422339960868) (lf 1572928)) (node (lf 83418980840616371454885892) (lf 55531042086981) (lf 140754468831452) (lf 83418980840616371454885892)) (node (lf 123705863938193) (lf 16040714439) (lf 3375413) (lf 123705863938193)) (node (lf 11879702695) (lf 53332555816989) (lf 3359079) (lf 11879702695))) (node (node (lf 13355901063) (lf 95509714830349899919622172) (lf 7047258153) (lf 125356405981236)) (node (lf 1237015) (lf 4899528711) (lf 141304224555201) (lf 1237015)) (node (lf 125906229436549) (lf 15101206673) (lf 3375425) (lf 125906229436549)) (node (lf 11879702697) (lf 139103322218715) (lf 3252619) (lf 11879702697))) (node (node (lf 92919001325703) (lf 139100905906333) (lf 16040706222) (lf 138553766936676)) (node (lf 1261025489527685128) (lf 936859236700815496) (lf 3514795) (lf 1261025489527685128)) (node (lf 10920940892388331929636) (lf 119311307415701) (lf 3244363) (lf 10920940892388331929636)) (node (lf 1387141674136125460) (lf 6510338139) (lf 3539327) (lf 1387141674136125460))) (node (node (lf 29138736029715) (lf 1441187619047702560) (lf 1666398938913718322) (lf 29138736029715)) (node (lf 121506840682645) (lf 7315497029) (lf 3244321) (lf 121506840682645)) (node (lf 3288703013) (lf 119311307448473) (lf 3539287) (lf 3288703013)) (node (lf 170427658059798) (lf 141302345375905) (lf 109961363914776) (lf 170427658059798)))) (node (node (node (lf 13221568645) (lf 68723839311931) (lf 15369535652) (lf 1867876)) (node (lf 117108525670547) (lf 117111747322053) (lf 8255168575) (lf 117108525670547)) (node (lf 1008894837687255184) (lf 53331750395977) (lf 3506485) (lf 1008894837687255184)) (node (lf 16040452263) (lf 53332555767885) (lf 3506535) (lf 16040452263))) (node (node (lf 40134925950983) (lf 103916399665309) (lf 68726792429645) (lf 123158187999296)) (node (lf 1677910023) (lf 13826056326) (lf 17248821441) (lf 1677910023)) (node (lf 1368103) (lf 745555) (lf 3522881) (lf 1368103)) (node (lf 12953460909) (lf 123709890928845) (lf 3375485) (lf 12953460909))) (node (node (lf 110512261111941) (lf 4362592315) (lf 140753462198480) (lf 110512261111941)) (node (lf 6789122479188201341064) (lf 647245) (lf 3326217) (lf 6789122479188201341064)) (node (lf 101716168319113) (lf 118761551593620) (lf 3342673) (lf 101716168319113)) (node (lf 103916265447589) (lf 6510338127) (lf 98965710602256) (lf 103916265447589))) (node (node (lf 46732801122323) (lf 141300197728433) (lf 8389615707) (lf 46732801122323)) (node (lf 53328528777241) (lf 14832738501) (lf 3408169) (lf 53328528777241)) (node (lf 7315234853) (lf 15101272217) (lf 3318163) (lf 7315234853)) (node (lf 106115288703129) (lf 9445746397715736690848) (lf 138548666662936) (lf 106115288703129))))) (node (node (node (node (lf 1204357) (lf 12953526441) (lf 59930162520101) (lf 109961632350236)) (node (lf 46732801155093) (lf 9445602263833815416992) (lf 2072701) (lf 46732801155093)) (node (lf 53330676293657) (lf 7449747535) (lf 3244331) (lf 53330676293657)) (node (lf 15906218149) (lf 6376087635) (lf 3514795) (lf 15906218149))) (node (node (lf 1543577607) (lf 35738221912093) (lf 7449894951) (lf 116559507521576)) (node (lf 117110136316053) (lf 125908377182341) (lf 210014103650366) (lf 117110136316053)) (node (lf 55528088969221) (lf 14027448521) (lf 3473719) (lf 55528088969221)) (node (lf 35737416605737) (lf 68725987057693) (lf 3285391) (lf 35737416605737))) (node (node (lf 40133852274697) (lf 139101174472885) (lf 16980484301) (lf 125357748158536)) (node (lf 10201784454) (lf 12101532530700077023300) (lf 3260675) (lf 10201784454)) (node (lf 96218610196615) (lf 1531274456545771588) (lf 3293509) (lf 96218610196615)) (node (lf 3557187603) (lf 139103322218653) (lf 3539325) (lf 3557187603))) (node (node (lf 6198790635083801870468) (lf 516143) (lf 140753327751344) (lf 6198790635083801870468)) (node (lf 1270064574820999186) (lf 1794253) (lf 3408153) (lf 1270064574820999186)) (node (lf 828759099802173576) (lf 188022797254678) (lf 3490133) (lf 828759099802173576)) (node (lf 103366442524820) (lf 1585320401457348688) (lf 125353990062096) (lf 103366442524820)))) (node (node (node (lf 2483101701) (lf 4228358203) (lf 13134568226422340206660) (lf 138548935098396)) (node (lf 46732801122309) (lf 55531042054213) (lf 1711436586065559612) (lf 46732801122309)) (node (lf 106113677893785) (lf 14027448519) (lf 3178801) (lf 106113677893785)) (node (lf 7449485359) (lf 1810525) (lf 3457381) (lf 7449485359))) (node (node (lf 4765048839) (lf 68723570810909) (lf 1612345847780524070) (lf 109963242962996)) (node (lf 117110136283269) (lf 1630279) (lf 17249050817) (lf 117110136283269)) (node (lf 99517413531813) (lf 14027432081) (lf 3178813) (lf 99517413531813)) (node (lf 11215841098488869093392) (lf 68725718491165) (lf 3424627) (lf 11215841098488869093392))) (node (node (lf 79791760533807327459983364) (lf 103915996946589) (lf 909391) (lf 138552693194836)) (node (lf 10330320810210796666888) (lf 119311039013061) (lf 3416479) (lf 10330320810210796666888)) (node (lf 22542605918217) (lf 1531274456545656852) (lf 3457353) (lf 22542605918217)) (node (lf 33538661834773) (lf 8265136760400524181660) (lf 3441023) (lf 33538661834773))) (node (node (lf 82814444134824463330082835) (lf 35738356260897) (lf 811091) (lf 82814444134824463330082835)) (node (lf 33537319477269) (lf 6241787981) (lf 3162395) (lf 33537319477269)) (node (lf 1532077) (lf 15101272277) (lf 3424599) (lf 1532077)) (node (lf 3422871575) (lf 1585320401323032608) (lf 92369177608216) (lf 3422871575)))) (node (node (node (lf 4630814725) (lf 104466222637210) (lf 130307497435301) (lf 1638472)) (node (lf 99516071190675) (lf 55531042021381) (lf 140754468831420) (lf 99516071190675)) (node (lf 123708011454621) (lf 16040845519) (lf 3391797) (lf 123708011454621)) (node (lf 12819243183) (lf 68725718605909) (lf 3408231) (lf 12819243183))) (node (node (lf 13356032135) (lf 106115557187765) (lf 7047028777) (lf 138550545711156)) (node (lf 1677910035) (lf 647239) (lf 2105569) (lf 1677910035)) (node (lf 810742502202318980) (lf 696403) (lf 3408193) (lf 810742502202318980)) (node (lf 12953460911) (lf 139103053766869) (lf 3449251) (lf 12953460911))) (node (node (lf 110511187370119) (lf 9298023808194401632412) (lf 17248919761) (lf 110511187370119)) (node (lf 101715631349909) (lf 972888033719779464) (lf 3547567) (lf 101715631349909)) (node (lf 10920940888539839889416) (lf 121510330671253) (lf 3260747) (lf 10920940888539839889416)) (node (lf 1387137825643986964) (lf 6510338139) (lf 83572547584016) (lf 1387137825643986964))) (node (node (lf 46730922074131) (lf 1441187619047604256) (lf 1777849) (lf 46730922074131)) (node (lf 1318945) (lf 7315628109) (lf 3178789) (lf 1318945)) (node (lf 4094042157) (lf 14564368537) (lf 3391835) (lf 4094042157)) (node (lf 170428463366166) (lf 9445746397716005191888) (lf 116558433779736) (lf 170428463366166)))) (node (node (node (lf 11074183301) (lf 68723570860085) (lf 7047241767) (lf 2064508)) (node (lf 117110136283283) (lf 125907840344261) (lf 7449862207) (lf 117110136283283)) (node (lf 1351717) (lf 44535388905489) (lf 3522869) (lf 1351717)) (node (lf 16040583343) (lf 68725987057749) (lf 3539303) (lf 16040583343))) (node (node (lf 22541129293829) (lf 139100906021045) (lf 68726792429613) (lf 125357211287616)) (node (lf 204823) (lf 1646665) (lf 3162371) (lf 204823)) (node (lf 3154452519) (lf 679955) (lf 3547567) (lf 3154452519)) (node (lf 12953460905) (lf 139103322218709) (lf 3391869) (lf 12953460905))) (node (node (lf 92919001391241) (lf 4362592303) (lf 140753462198448) (lf 92919001391241)) (node (lf 7969822190145161576596) (lf 745549) (lf 3391763) (lf 7969822190145161576596)) (node (lf 101716705222793) (lf 120960574849172) (lf 3375445) (lf 101716705222793)) (node (lf 103916265447573) (lf 778331) (lf 105562780467216) (lf 103916265447573))) (node (node (lf 29139004497941) (lf 141300197630113) (lf 8389615675) (lf 29139004497941)) (node (lf 35736342732817) (lf 15906480325) (lf 3457321) (lf 35736342732817)) (node (lf 7315365933) (lf 14564270233) (lf 3375457) (lf 7315365933)) (node (lf 12953526453) (lf 9445746396616225063072) (lf 1277980) (lf 12953526453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9232bc2b306c9 0x160a32cc2b707b2 0x160e1f584e90b6e 0x196e054813103d5) (w 0xd9a32ec47b0949 0x11ac252465f866e 0x16362e0858c8cc3 0x139426c856b06d5)) (q (w 0x752332c0d50cc7 0x15aa333c1c5010e 0x19ae2a486698b96 0x14a4217847103e9) (w 0x15cc26984d50b36 0x10dc0a0836b0ae2 0x172c29044d38566 0x3440f984e50cdb))) (q (q (w 0x17042df466f838a 0x122c339c5810ce3 0x19d621e83a307d6 0x5ac133813f03e1) (w 0x131427b8507025a 0xc25f84c30982 0x19e605f80d08cef 0xd6c22280210555)) (q (w 0x139233dc49506b2 0x11b40f9467d8cd2 0x13542e78529094a 0x19fe2b7857309a2) (w 0x2a340c47306cd 0xcdc1a44683813a 0x1a1e2e585c88d0b 0xa8c1ae46898b7a)))) (q (q (q (w 0x1fc0ea468b815e 0x1a3e10586228d1b 0x18de31b84450c69 0x1a4625784ad0c79) (w 0x7f610081fd0c45 0x188e31c83730c75 0x1a4e1bb837f0c85 0x1a4c2fa83730bed)) (q (w 0xdfc1be86448d27 0x17d41bc85f88d2b 0x29c1ad46978d2a 0x1a6e2e5855e8d33) (w 0x170429b469d8ad6 0x1a3e104868e8d3f 0x172c2bf46a188f2 0xd2a352c5c90d47))) (q (q (w 0x16ac23a46a78d3a 0x16a42b845ab89b2 0x1452355c59b0d53 0x17042b046ad8cda) (w 0x15aa358c5810d5f 0x1ace1b286a38d46 0x14ec2c2c5870b09 0x1ad634f85168a77)) (q (w 0x1a3c2f782070be5 0x1ade2db85628d1f 0x17ca35cc46b0941 0x7f60fe85ef03f6) (w 0x129235dc29d06b1 0x80c23c46bd84c2 0x1b062e585348d7f 0x17fa278c5bb09e1))))) (q (q (q (q (w 0x19b429a46c3821e 0x180c05386088d8b 0x1b2605086128d8f 0x18ba365c1b902e5) (w 0xa741b046cd86fe 0x1b3e0df8286853b 0xffa368c52103e1 0x7140eb46d38662)) (q (w 0x1b5e222849a8dab 0xb8c285857d0ab1 0x27c00546d982d6 0x1b760df82808db7) (w 0x126236fc2470931 0x1b8e1c786e18432 0x14360b584cd0a19 0x1262372c66106c9))) (q (q (w 0x28c31846e784a6 0xd6a363c6c70142 0xf2417546e98796 0xbe416c46eb8772) (w 0x170428b42f985ae 0xf34223849a8ddb 0x159c2c3851c8ddf 0x7141a581d70de3)) (q (w 0x163c2d485648de7 0x1bde209834b0deb 0x159a360c6c10b91 0x46431646f98b0e) (w 0x6fc0b446fb8c66 0x444087863c8dfb 0x1c06088861a8dff 0x1652381c43b0935)))) (q (q (q (w 0x1c1e2c587058b96 0x10ba384c4810949 0xeec17547078e0e 0x142e285816a8e17) (w 0x1172386c31508a9 0xbf4175470f85fe 0xff41ff83130716 0x6e409781688e23)) (q (w 0x1c4e33083668373 0xa1a38ac1bf02cd 0x9d238bc10f049a 0x2bc36d47198d8a) (w 0xa761e4829c8db7 0x123c0f8866d0b79 0x18c238dc47b04c2 0x7c2318c5f7040a))) (q (q (w 0x14d413a471d84c2 0x98438c81f08e3f 0x1a7e34f85be8e43 0xa8420e472384ea) (w 0x173c2b986e48e4b 0x149429484d109aa 0x1b9613083db03e2 0x173c2b7c5b70add)) (q (w 0x1af4394c3650e4f 0xf6c372846d08e6 0x15362db854c8dcb 0x14962e785b70a49) (w 0x130a395c4a503e2 0x9440b9472d8b6a 0x1cb42aa4251847e 0x1232396c2e30006)))))) (q (q (q (q (q (w 0x5c0ab472f8876 0x19ce339848e8e63 0x1552399c1c503a5 0xf6c1b247358b6a) (w 0x15842e0854a8e6f 0x1cee13082768e73 0x5ca39ec1c503e1 0x1c2a12ac24104aa)) (q (w 0x49420943cd879a 0x1cfe35284a48e17 0x5a2265c4cd0995 0x80c099841b08b2) (w 0x1d060c28172899b 0x1d0e054809b0015 0x15ca3a2c58507cd 0x1d2629487478b0e))) (q (q (w 0x2c3a5c09b03cd 0x1d3e130873c8e9b 0x1d461d0808d0691 0x9d23a9c47b091d) (w 0x1d561f5853b8a76 0x7da359c6b307d5 0xa3c31c47578a52 0xcdc1b247598c7e)) (q (w 0x1d76391848e8eb7 0x75435ac6b504e9 0x19ce33983ea8ebf 0x60e232818308b9) (w 0x112a3b0c6a307d5 0x12320c1c45d0306 0x1a7e11282790d3e 0xdac3b1c74903e9)))) (q (q (q (w 0x15423b2c0bf038a 0x135c27645518b0e 0x1d9e147834689db 0x170a3b4c0810c05) (w 0x11ac1a446b78d6e 0x13542e18567091e 0x135628c851d09a2 0x1314283c50702d5)) (q (w 0xa28cc0030986 0x1b42261c4c50986 0x158c1a444c589b2 0x7542e1847309a2) (w 0x1cda268c4d5091e 0x136619b83490d3a 0x158e0cd81950501 0x112a2b3c31908b9))) (q (q (w 0xbee22f846505f6 0x4da2e1c04501a9 0xa3c31a46d18046 0x894268476b8c5e) (w 0xbd4245476d810e 0x140626b85008edf 0x7c4295c4d70a55 0x1b5604386d48ee3)) (q (w 0x122a26bc4d70a3d 0xbfc154451f8876 0x1dd625c86148ee7 0x11b426ac4d503a9) (w 0x1db411280870eef 0x1de623881f08edb 0x103a3bdc6b70691 0x1554171477d88d2))))) (q (q (q (q (w 0x1dfe11b81728aab 0x93e127823d02e5 0x16fc1a3846b091d 0x106a267c4cf0ac2) (w 0x170427345bf888a 0x16342a545178a2e 0x1e0e04086068f03 0x79a3c2c58d09f9)) (q (w 0x1ab438e4787830a 0x1e2e25584648f13 0x1da22a7c5a90a9d 0x1ce41a54769810e) (w 0x1e3629c82768e73 0x1e3e08380fd0c09 0x139a3c8c46d0949 0x12fc00147938d5e))) (q (q (w 0x19a428a44bf8982 0x13fe2d484fe8983 0x2fc33c867d06d1 0x12e43204795866e) (w 0x1e661d083ea8f2f 0x3423cdc76306d1 0x1e7e1a4879d8f26 0x3523d0c7930691)) (q (w 0x16dc27447a38176 0x1e961ed86b289d3 0x1cda3d3c3370f3d 0x7140fa47a9866e) (w 0x1cc1c7835a8f57 0x1ebe2bf83ea8f5b 0xda2153c2a70839 0x9843ae47b188e6)))) (q (q (q (w 0xe9c3d747b388f6 0x10e40ab47af81fa 0x1c6439e47b5824a 0x13be2dc84ee8f6f) (w 0x1ee604683a109b1 0x193a3ddc5a10885 0x172c27d47bd8956 0x1352290c5210f7f)) (q (w 0x74a26ac22f011a 0x1bd41a446b58d6a 0x1d241b447c18822 0x1dfa0fcc1f90e93) (w 0x1ab40ea42438486 0x9dc36281f68eff 0x13561d684d48f87 0x12a22e5c5cb0b15))) (q (q (w 0x1a123e2c42b08d2 0xd223e3c081075a 0x16dc2e747c9875a 0x197c34e83488f97) (w 0x8e412481728f9b 0x33e3d080ce8473 0x1dee1d6877b091d 0x5be0b7813903c9)) (q (w 0x165a3d0c117050d 0x1e0416447cf8b82 0x113c22886d88f03 0x1f4e237842e8fa3) (w 0x11e23eac33105b5 0x19ac16447d786f2 0x1a1434e83688cd7 0x11e23ecc3370566))))))) (q (q (q (q (q (q (w 0x167421747db896e 0x15ce2b984710b0e 0x7e2121c1b70485 0xffa0fcc3690ae6) (w 0x12422b9c3c30652 0x103a3eec34d0d6e 0x10ec24b46f58dea 0x1f2e3e585988fbf)) (q (w 0x166a2e4c69b0b91 0x1f3c2b0469b8b52 0xcdc3b5834a8ac3 0x1efc2ca47cf857e) (w 0x163e2d4858e8b2b 0xda22d4c37d0fb5 0x111424b47bf8fa6 0x104c2e5856a8fc3))) (q (q (w 0x1004159828f06d2 0x172e053835c8ad7 0x11923f1c5cd0945 0x132c00147e58662) (w 0x1f9e15981f88997 0x10b212bc17104ad 0x1e1c0f447e98802 0x1c00280c88f0f)) (q (w 0x32639c82c8800f 0x10ba29ec53f0a79 0x197a29fc2b30802 0x3122cdc59b0d52) (w 0x1662062c0c70012 0xefc1ad40c78b6e 0x1aa61e983f88b33 0x8ee125823b02e5)))) (q (q (q (w 0x1f3239cc08d0f91 0x11ec25147cd866e 0x192411586068fd7 0xb8c39a85428fdb) (w 0x91c0f347358536 0x1fc625b87d68fdf 0x14fa0dcc1fb0371 0x1324001453f8866)) (q (w 0xe26380028993 0x5aa037c4df00dd 0x14140b544c78a06 0x5ae284816a89bf) (w 0xb8a109c52d0425 0x155c17145038aa6 0x14262ac82e28a0b 0xe22171c55b05c5))) (q (q (w 0x16b423a43898aee 0x154e2d784748a5b 0x11d22abc5b308e9 0x170403744758b62) (w 0x84e2e0821280df 0x14b21c4c5c10711 0x16dc2a9452d8b82 0x13ae2c384ea8aa7)) (q (w 0x140a263c5b9098d 0x16ec26f45038b72 0x150e2da854289bf 0xa2a2c5a70a89) (w 0x169c0b540038b4e 0x14162d3850482d7 0x13222a3c57d0a8d 0x15f428444c98afa))))) (q (q (q (q (w 0x13ce29984f28a13 0x19ea26ec53309b9 0x10cc2b542e785ce 0xcc415082da8a67) (w 0x1e1c00d81388ab3 0x14ac0f9455b83d2 0x7a22bbc5d50ad7 0xcc416c457d8266)) (q (w 0x5e417a86d88b0f 0x18ba2d3c4110826 0x8ac30145ad8566 0x19fc32f45af844a) (w 0x16ce00f81e48b63 0x150414c416f82de 0xcec19c872c8b6b 0x13463bb84d08b6f))) (q (q (w 0x130a0b7c16f03cd 0xf5c38445b9816e 0x1b603680e68b77 0x14622e0c1410fd1) (w 0xe44171467b8392 0x1dde35283ea8e13 0xf5e1c883d70b76 0x2dc3f9c1cb03e5)) (q (w 0x1fd61c88346816f 0x1abc34386610691 0x1fde1f585810afe 0x138a0b5c16b0a61) (w 0x50421740038006 0x14c6056835a89c7 0x2ec2dc47f98796 0xfbe1cf83ee8177)))) (q (q (q (w 0x8ce263852f0465 0x13e2297c47f091d 0x63c25144f98992 0x2042ff45b9831a) (w 0x1eee28187ba8ff7 0x6c4287c4c70a1d 0x1ff613281f08363 0x1ff23ffc1790885)) (q (w 0x67412847fd8392 0x14be10e852e9003 0x10ba001c0030129 0x62c3f44095805a) (w 0x914307418b831e 0xac04a4803848e 0x2016200840e812b 0xb7e17082df0649))) (q (q (w 0x252170c2f7081d 0xccc16a48078802 0x202e21d84949013 0xf741f683070941) (w 0xf763be848c860f 0x1e8a3bec4490271 0x4c0ab403b8076 0x203627580d08f47)) (q (w 0x128a407c1b702e5 0x169422048118906 0x8a428c45a58a12 0x68c0d3850a9027) (w 0x14d434384a48347 0x14e413a41a784ea 0xa4c164453989d2 0x104c3c28156902b)))))) (q (q (q (q (q (w 0x10ba3c2c4010282 0x100421a85c10616 0x99c28548178282 0x119422684a09033) (w 0xfa618c83e89037 0x2076193832b05d5 0xd6c1ae82fd0555 0x1c8e3918752903f)) (q (w 0x10261a384090915 0x1e2a3bbc7770cb9 0x19ca410c44d0342 0x14ac2cf482388f6) (w 0xe9c115875c904b 0x120c0e4872a8ebb 0x1fd619c87f4904f 0x129a262c4c509f5))) (q (q (w 0x94c37748298baa 0x13ac06646ef8956 0x20b61cf83ea9057 0x2ca0dec1bd101d) (w 0x44c14340b381ea 0x14d433681f28227 0xbe415682d6901f 0x13a6274878c85f3)) (q (w 0x7616c801d05a5 0x1f0a3c6c2ad05a5 0x27c1ae482f8282 0x1ac635883489063) (w 0x16cc0f3483387d6 0x20d622687e88b67 0x12823efc2190fbd 0x1282352c3eb0d4a)))) (q (q (q (w 0x93c0f3483788f6 0x1df40f24839815a 0x103a2d9c4970b66 0xaaa3bec28d087a) (w 0x1be41a3483b85fe 0x50c0f8483d8b22 0x5140fa483f84be 0x142c28384c90176)) (q (w 0x6ae0d582788177 0xd3e14b8085069d 0x1102420c2250919 0x11e2220c4c70b42) (w 0xdcc23c48438972 0xf1c25886e6908b 0x1e660808798908f 0x1732424c0a103cd))) (q (q (w 0x5c4135484b8a5a 0xc4c15e417184d2 0x9ae02b800a84d3 0x1252426c4b10929) (w 0x11bc3ee484f888a 0xcb417547dd88d2 0x214e235836690a3 0x1a8e1f586a306cd)) (q (w 0x150414d485588d6 0x1f4c32b4541897e 0x195c34e87668fa7 0x10ec18c846290af) (w 0x1cfe39f83ea88c7 0x2e605c80bd0995 0x21661b586ab0855 0x1bda42dc6ab085d))))) (q (q (q (q (w 0x1524165485d851e 0x217e19884668597 0xd2a3e5c7cb0945 0xcf435148618dea) (w 0x19ea431c39307aa 0x7dc0f980b70286 0x219619883fc8cf7 0xe1e1c283870691)) (q (w 0x1b3a433c0bf06d1 0x7140ea46cf83f6 0x754406851c90d3 0xd64010835a901b) (w 0x21b603f80d090d7 0x19fa437c10701a1 0x1e92438c3db04c2 0x1e62439c3a10202))) (q (q (w 0x12bc36f479987b6 0x21de37881d490eb 0xd8243cc6690e6d 0x1d4a055c0ab0546) (w 0x2340ea43618456 0x21f60c3813690f7 0x1c5a24dc24d0935 0x93424c487f837e)) (q (w 0x220e150835c9103 0x15d23c6c01d0f19 0x135c2c9456b8ad6 0xdf408c80de910b) (w 0x2043ca48878412 0x222e0ff81e69113 0x1662446c52d0a45 0xbf41ae488f86de)))) (q (q (q (w 0x7040b3489186b6 0x225640782749127 0x1af244bc1ad04ed 0x12ec23c489988f6) (w 0x14b244dc37d0412 0x77420d489d838a 0x14ac38e41dd892e 0x504372489f8b3e)) (q (w 0x22861ed88988dcb 0xb6a051c0a30dd1 0x9d2451c2ad064e 0x91c36748a581f6) (w 0x21de43b834a914f 0x11e2454c26103e5 0x14ac41448ab8412 0x22b6032855a9053))) (q (q (w 0x1b5a457c47703cd 0xa8416946d784a6 0x22ce229845e9163 0x106245ac10104e9) (w 0x220a43ec41d10fa 0xe3c40540998132 0x744296480b881e 0x22de05381e883a3)) (q (w 0x25e099809703d1 0x38245cc06501c5 0xd5420e48ad915a 0x22ee05f868e86ab) (w 0x7d245ec0870cf1 0xf9439548bf8d02 0x98423d87210e36 0x230609981e487cb)))))))) (q (q (q (q (q (q (q (w 0xab20d9c1b30d95 0xb221abc02106ae 0x1b2e29f82b3029e 0x230e13282670db1) (w 0x106c20c81850da1 0x231e255884e918b 0x592464c2530c09 0x1a92465c169032a)) (q (w 0x132a466c39f08f6 0x133a467c07d011e 0xef435d44cf873e 0x9841ed87128d77) (w 0x14ce19b853291a3 0xacc29f86ab06d5 0xe9c115867291a7 0x2356157836a8ce7))) (q (q (w 0x172a29cc53901a1 0x1ae41b348d786ee 0x1d8e3b183668d73 0x98446cc5250945) (w 0x23762b6886691b7 0x237e23d83db0941 0x2302342c39f0d09 0x11e20fdc1fb046e)) (q (w 0xdec36948e186fa 0x1b4e10c870286f7 0xffa381c3cb0931 0xdb41ff43118622) (w 0x11ac39b48e38662 0x123a183c3070606 0xaa2472c47b0b8e 0xcb423340238046)))) (q (q (q (w 0x68438b42a9888e 0x239e12687e0865b 0x2621abc2fd06ad 0xdb42ac409986ea) (w 0x25e10080968ab3 0xb9a45bc205116d 0x4043ae42e7876e 0x1e1621a87848ebb)) (q (w 0xbe22e0c4350b81 0x2a474c2d70042 0x2405948eb80b2 0x1c241a340b3800a) (w 0xc6c01e85b7119e 0x23c16382c9063a 0xe441ce82e2807b 0x1c2e200870a8e13))) (q (q (w 0xd2a36bc3c70dad 0x25428c48ed83a2 0x74c0c6820f00d2 0x1cf40fa815503ae) (w 0x714295850109ae 0x5dc0e9418d8282 0x140426b818d02aa 0x5520bbc141038a)) (q (w 0x10d40c58193098a 0x13220c5c5c10282 0x7d400a809500d2 0x163433681d70826) (w 0x71427e84fb0dda 0x50421a81250802 0x5dc00681d6812b 0x155a0bbc1c509ae))))) (q (q (q (q (w 0x132414c847d0676 0x4416082f50ffe 0x164c20984110b4e 0x55c0aa802902ee) (w 0x131c2a385a1012a 0x10d421788170a16 0x7140c584010282 0xd042ab4095824a)) (q (w 0x16dc2ab418b890a 0x1eec2a1847f0532 0x16d20c6c2f50aaa 0x62c2ab84bf0672) (w 0x5e404a818d090a 0x104c20882c105ea 0x55440b81770b26 0x10d421781570052))) (q (q (w 0x1f420bbc4010282 0x1974250817f041e 0x19c41c485d30916 0x1ac32f856d0e8e) (w 0x2062035c3370182 0x122c32e817f041e 0x15b43a386710ba6 0x62e06184c90cae)) (q (w 0x5fc10782670881 0x19c42e9848b0cba 0x62c32f856d0e8e 0xa44147833700d6) (w 0x19a432b406b8516 0x123c03583488317 0xcdc0c585bd0abe 0xd1c0c5855e80d7)))) (q (q (q (w 0x7d2035c33700d6 0xeec373418b8282 0xa662b0853e831b 0x163c17ac6cb0825) (w 0x157c2b287050a9e 0xce620083370ece 0xcee3368669117d 0xacc069867d10cd)) (q (w 0x12e05f804b0683 0x106420d82fd0045 0x104a011c445118e 0x197a1ddc1d7110a) (w 0x1f62220c0d10cfa 0x1adc3e444c5817e 0x131e2368473091e 0x846107821103e1))) (q (q (w 0x2a28cc7790859 0xacc215405580aa 0xbaa2a1c4010857 0xfda1dac3b50786) (w 0x21221e1c33106da 0xadc39645478402 0x158615983688aaf 0x168629f882503e9)) (q (w 0x15041718397068d 0x72c0fa45a78996 0x1dbc1a345b58182 0x170633886af0752) (w 0xd1c24780151025 0x19f633886af0692 0x24625f84e10121 0xf960e2822507c9)))))) (q (q (q (q (q (w 0x242188c31107f1 0xfe605f80c10186 0x9ca0d5c1030355 0x1dbe13081c5101e) (w 0x1de61ef83e10db1 0xb8c1f682ef07d5 0x1416282857a85df 0x136a3ddc06502d1)) (q (w 0x13e409647d9897e 0x1ffe200885c89f3 0x204220c0bf0881 0x111c195845c901f) (w 0x14b40e780909027 0x3bc2028069005a 0x122c1b2865f002a 0x15bc1a48347091e))) (q (q (w 0x17342e786af0ce2 0xcdc23d88cd11be 0xc0c396440587b6 0x5414a8069005a) (w 0xd1c1b2865f07ce 0x1abc2b785850692 0xcdc2e685cf0ba6 0x96c0d1402d87b6)) (q (w 0xb1a13cc27504f2 0x1e82181c31b0562 0x101c3ee431b8472 0x157c26b85ab03b2) (w 0x1b721a6c34d0ad2 0x7f613685ef03fa 0x1cf236ec31705d5 0x50c228826711b2)))) (q (q (q (w 0x1f7622284668f43 0x2a40bc12503ad 0x6c0b0481980ba 0x1e04207401b82ce) (w 0x75400984f88f03 0xf542aa44f983a6 0x88c43d43d987b2 0xa2e145872c90bb)) (q (w 0x21ee0e280bf03e5 0x1ae23d83db00d5 0x252442c1410e79 0x22140e9826502fe) (w 0x1c1433686ed038a 0x13f42c6841109f6 0x22fe21a8401024a 0x2fc19d48cd82aa))) (q (q (w 0x23be05f836a91b3 0x23c620d86d10831 0xd9a479c33f0a59 0x541fc48f58182) (w 0x21c41b54015868e 0xeac2aa48f787b6 0x23e626180910732 0x195a47dc0350579)) (q (w 0x198633486870cc2 0x12ac23c48fd8a6a 0x50409288cc91ff 0xe7c3b648cd886a) (w 0x1f4e15987d29203 0x1efa027c7d9009d 0x1f4a3dfc2b90186 0x161a3e9c6690e0a))))) (q (q (q (q (w 0x10dc19c47d986da 0x1c6638c887a9207 0x21c43408577094d 0x24161ed80bf04c2) (w 0x23dc34084290e55 0x98448283db10e2 0x47c0ed4905817e 0x195c237842a920f)) (q (w 0x237c2e7856f018e 0xcdc1a3442b87b6 0x19fc34085769213 0x98405f88990aef) (w 0x1ade35b87669217 0xd2a486c12503a5 0x1d405d490f851e 0x23be1ed88ee9223))) (q (q (w 0xacc19e83df06c9 0x49c14b84129227 0x245e1d4848a922b 0xb1a48cc33f0985) (w 0x974285428d851a 0xcdc2e0425d84c6 0x12d41e3849a8b83 0x246e234842c8937)) (q (w 0x130a3e9c1410fa5 0x53439e491d8186 0x5143df414d84e6 0x130c2d184428f7f) (w 0xd1416183e68887 0x42444b403d807a 0x168e06184ca8587 0x2e426582b906d1)))) (q (q (q (w 0xa5417083468173 0x141628283b085c3 0x1232028c10300a1 0x91c4644897887e) (w 0x1b5e25886d69193 0x128a48fc1170c35 0xb042a0492184c2 0xb0439a49238022)) (q (w 0xda406983090022 0xd2c179865f070e 0x8d2160c3370692 0x10a4253416b82d6) (w 0xe1e0438612846b 0xf8423d85c105c5 0xa4028473587be 0x14611488968053))) (q (q (w 0xacc0a087310a81 0xeac39647319246 0x1e8a1ccc08b0732 0x69428343ab801a) (w 0xc2c24082e2834b 0x19da185c4a7094a 0x48609281c50242 0x140c2a282b10535)) (q (w 0xbcc1d885790af6 0x446088837a8537 0xec61d483970aa9 0x16aa0d2c1a90349) (w 0x15020d4c507090a 0xbce1a4834b05e6 0x180a242c46d0915 0x91c3f0450391ce))))))) (q (q (q (q (q (q (w 0x4461e381108a83 0x504442849f0861 0x127e18a845c8863 0x16aa1ccc07b0731) (w 0x3043f94545893a 0x15160e585450af3 0x13c0a987fd0349 0x464305404f8986)) (q (w 0x11342324153821e 0x91408b86ce834b 0xc2418282c68af7 0x180e34e8560860b) (w 0x17b23d1c91f0bfd 0x2340a94387870e 0x100420841538df6 0x124e11284928df7))) (q (q (w 0x74c27c817504e5 0x86c110850a82eb 0x17e4043863289f3 0xad615a83688fe7) (w 0x17c23fec4010825 0x225e3b485eb011a 0x17fa15ac0c30569 0x4342ed47018e02)) (q (w 0x6ec0b9410d8bfe 0x247e0b181bb836a 0x125c233819904a1 0x204e223832b1026) (w 0xe22491c7430bd5 0x16416a438988fa 0x88409481d2924b 0x106c10c872e924f)))) (q (q (q (w 0x229e25a88a68e5f 0x1f061c7843b0f81 0x5a225ec4bd0af5 0x6ce09981fb0366) (w 0x132a0fdc2910515 0xd2c145c077010a 0x1cbe39781ea8af7 0xb82494c0bf0bd9)) (q (w 0x24ae2c686af0802 0x1cc046870101b9 0x24be0be81d2925b 0x1f404784c30761) (w 0xd92498c34b068e 0x1152335c2b30cd6 0x1aac29f4933864e 0x1fc431749358ac2))) (q (q (w 0x1aae3558560926f 0x17e23fdc7fb0bd9 0x8ca49cc60b0102 0x83c0c9817f82fe) (w 0x197441b848f0916 0x1ac2119c47b073e 0x1ac619b87990742 0x1dee23d822b0ef5)) (q (w 0x1f3a49dc45b02cd 0x1de214cc6350532 0x3bc11947cf8392 0x19c42e9848f1132) (w 0x197c351856d0e8e 0xcdc1ed839f0f9a 0x1cc37b423388f6 0x24f60f281e7023e))))) (q (q (q (q (w 0xcdc1a587930cf1 0x216e42d88668f27 0x1e7607d879d0f91 0xc2a49fc2950a09) (w 0xb43d285811256 0x9843cc83d707b6 0x250608083a1066e 0x1abc2c682e10615)) (q (w 0x22c2c084690996 0xf6c01687a5094a 0x984358879907ae 0x250e08083a1066e) (w 0x25161ed88710cbd 0x180e19b86030ecd 0x1abc27587470581 0x7924a3c5230a52))) (q (q (w 0x213a4a4c48f0432 0x944460494b8962 0x23060b28169032a 0x14e24a6c13300ca) (w 0x1e5229cc0fb04c2 0x1adc247494f8566 0x254634488988d6f 0x186c035c39f00d5)) (q (w 0x132a4a9c5a90c2e 0x255632c82e30f7e 0x187a02ac05b00a9 0x1ac328405b92a6) (w 0x228e17288a292a7 0xbe40b38037057a 0x7a41278131036a 0x28603280a10a8e)))) (q (q (q (w 0x65447480370291 0x1943dd816503d2 0x100437b454786fe 0xcdc22d82db0512) (w 0x1dec31f445b86fe 0x9fc19b845b0c1a 0xfd414482da88b7 0x1ac420086530dee)) (q (w 0x116c30786410caa 0x22b4071827f00e6 0xaf401b803502ce 0x47c09882f91146) (w 0x11e426680a10a8e 0xd0c02d806506fe 0x232c1284035866e 0x794255847901b6))) (q (q (w 0x3447c405b83d2 0x1d6c1648767060a 0x164433485510df2 0x104c06080c30b16) (w 0x100415987ff0a66 0x104a050c28f066e 0x32c05040db907a 0x1a543ed427f823e)) (q (w 0xae426543058c8a 0x2504359808b00f6 0xf6c1d081010d62 0x9fc31c8607060a) (w 0xcdc0f3824704a6 0x1ffa045c03500b6 0x22c0398617066e 0x187401a805b023e)))))) (q (q (q (q (q (w 0x22e09988c080b7 0xd402d809700aa 0x1541bf88fe80ab 0x2fc1194035806a) (w 0x11342b340558c8a 0x16e1598543058e 0x8641ee80978876 0xacc433427f851e)) (q (w 0x171413f85fd060b 0x19a4382854f0b1e 0xd2c2af85650df2 0x12dc30b8337051e) (w 0xd40f4807303ca 0x9cc0bc867a84ff 0xa443ac802504c2 0xd2c24682450e86))) (q (q (w 0x14ac35786710c1a 0x15d42b683ad0a7a 0x11ec05f8561098a 0xcdc32386550bf6) (w 0x17e2012c0730432 0xacc3d44291860a 0xd2c2af86690522 0x1922148c337051e)) (q (w 0xa4402ac5f500aa 0x7a4039802504fe 0x7ca012c03503ca 0xa4433427f8a46) (w 0x13ac3a380d101a6 0xa5406d4029817e 0xa2c26182e30762 0x14ca145c077010a)))) (q (q (q (w 0xa4608f80a1017e 0xa2c2b780c70f7d 0x128c1f083df0b9e 0xbec130844d1216) (w 0x8f412281bb0c72 0x1cc04081e70c0e 0x1004324847b066e 0x18e425e86068517)) (q (w 0x11d42af80290f92 0x137405c81cb0b56 0x197c15b83df05c6 0x2fc0a5833710ce) (w 0x248431c40b988f6 0xe5c21f84bd0fa2 0xd2420881c90c0e 0x163429685d30f92))) (q (q (w 0x2e42b687470d5e 0xa2c37b8295052e 0x17d4324847b0802 0xd419b84b70522) (w 0x2e6012812f023e 0x1cd40a281fb0af5 0x2dc0fb83e107be 0x12f431f82610d7a)) (q (w 0x1abc2e987c70c1a 0x15d42b687470a56 0x17ec05f847b0ac2 0xcdc05c86470caa) (w 0xa4401240b9806a 0x9601a80b900aa 0x9432389530ca9 0xe0447f40258172))))) (q (q (q (q (w 0x20407d879280ab 0xa2e03981e88173 0x30400782f10885 0xad42b082c9058e) (w 0x15940be86690a9e 0xa2c1a588610abe 0x121c19b80a1023e 0x5f61598401051e)) (q (w 0x47c357828b0695 0x2fc43385330ada 0xa3c19b82b302fa 0x211c303417d804a) (w 0x91c31c428b8102 0xa4619b893d0172 0xb8c33685450995 0xe141f084e50572))) (q (q (w 0x110433c87950f3e 0xc1605f833701f6 0x18e445383f310e9 0xa4414a8297060a) (w 0x10043ed88470c0e 0x5f42fa80550516 0x5f601280350686 0xa4604088470c19)) (q (w 0x183431f82190a71 0x12b442388750932 0xa44262838f017e 0x5f432385fb00aa) (w 0x9601a8343004a 0x107420d80210ee5 0x5f6099802183d2 0x7e2012c343004a)))) (q (q (q (w 0x20421eec2b9028a 0xfd624181c91096 0x19f221fc7f10049 0x22642e686710a5e) (w 0xb440dc444388f6 0x6fc35f82fb08ca 0x114422185f30972 0x101406080c3089a)) (q (w 0x9419b823307b6 0x17e42fe839f0bf6 0x1a8a202c43f006a 0x1ec08089430186) (w 0x1ee1ed83370742 0x17ac221c25303cd 0x249222dc07300f6 0x248c25ec2bb064e))) (q (q (w 0x6340f382ad05d6 0x94c32d84ab0dde 0x14be35884cd8bd6 0x15162fd834308b6) (w 0xe3c12c80f70fed 0x126403981fd0d9e 0x17cc12384af03ce 0x10140a583db0a8a)) (q (w 0x10fc01280350bf2 0xa429480b683fb 0x251430d40b78996 0x200c0f34405817e) (w 0x20d22a2c0730102 0x6fc38a82fb027a 0x1640dc86550972 0x183c32d874b0016))))))))) (q (q (q (q (q (q (q (q (w 0x15143e683a11006 0x15c434d82330c82 0x101430d83db0cbe 0x7f421f8025017e) (w 0x10161cf879e8373 0x110e03984431271 0x110c2a2c0bf1289 0xa5417b88608887)) (q (w 0x2e414b830485ef 0xcdc20082f70a0a 0x224a17bc651090e 0x17940fb8063027a) (w 0x1e7c2b481030a56 0xf841ef82f70692 0xcdc05f82610b62 0xf6c083844085ef))) (q (q (w 0x1f0217bc44305ee 0x125c43a811f00e6 0x91c0f281e70802 0x110e32886910c7a) (w 0x1cc04088c903cd 0xe3c43a86148aa3 0xf6c2a880bf0f9a 0x7f40dc82f70886)) (q (w 0x9401a8337087e 0xd24039872e8373 0x19742e686af0ce2 0xcdc130847b07b6) (w 0x4cc2fe85f9073e 0x93c0f241fd8fe2 0x2c02c8165028e 0x1e74305809b0152)))) (q (q (q (w 0x1cc19b8653017e 0xbde03185e88153 0x4cc0fe85450151 0x2522054c57d0fe2) (w 0xd2437c847b0b8a 0x4cc2fe85f9073e 0x7f62be80730fe2 0x182c1d680f9019d)) (q (w 0x18c00585e50136 0x6cc01c805900ba 0xcdc329863d017e 0x1d2c47540cf80e6) (w 0x200c30781b30cb6 0x10fe1cf83a10c82 0x1a8c0d9810505ed 0xcdc11983db0c82))) (q (q (w 0x7f4067843f017e 0xcdc3f8857d0152 0x2a60dc8025006a 0x1d52067c4ad0fad) (w 0x3fc2fc83db0742 0x91c49185f304c2 0x7942eb857d0432 0x14e431e40ff8266)) (q (w 0x26c10c82470c16 0x2fc2be81e500e6 0x181204dc1330016 0xe8443a88c90e9a) (w 0x1d342ec41b3871e 0x7f607e81051192 0x2fc0fe83db0d45 0x3fc04d85450366))))) (q (q (q (q (w 0x16402e8063019e 0x940dc80a90116 0x963098035066e 0x1c2201ac6f5068d) (w 0x1abc2a787670606 0x3c2b685710996 0xcdc05086570cd6 0x28640583468137)) (q (w 0x1d5a012c2030049 0x222401480b7005e 0xb8c28284dd01f6 0xcdc14a8297068a) (w 0x1a7415a4029817e 0x122a017c3370ece 0xd437c84690b8a 0x2a621e8295068e))) (q (q (w 0x184a05bc4e901a9 0x16b44334025804a 0x1f120d9c55f0cd2 0x15c43a3869b0ba6) (w 0xadc1f0844f06ca 0x16c21d80348373 0x157c382828f0802 0xcdc3b385650a9e)) (q (w 0xa61ef802883fb 0x5f2119c0fb129d 0xdfc23c417d8406 0x1b3c06c81e685ef) (w 0x80c47f8615048e 0xaf4031880881b3 0xd5c1e782e9023a 0x1f8407a83010166)))) (q (q (q (w 0x91c143849703ce 0x18540df88750702 0x1062059c20311fe 0x23b208ec467059e) (w 0x1584299856d0d5e 0xb3e200828f066e 0x233c1e7c12b0de5 0xea41d882e30986)) (q (w 0x1c9c3ad443f872e 0xac61f082b11132 0xcdc06080c3087e 0x1ab443d443f851e) (w 0xaf2221c2610cce 0xc3e16b82db061e 0x13761f082b710b1 0x7cc29487470ac1))) (q (q (w 0x13a613081c5066e 0x5d629e84d702e9 0x24c43a9839703f5 0xac40ba85690b8e) (w 0x98427480c30182 0xac60e28225066e 0x1d1c0ea87bf119d 0x14a437687350d36)) (q (w 0x7cc2d885230a4e 0x14ce0e2822504c2 0x19a427586f90581 0x199c160c5150a3a) (w 0xc0c1714539817e 0x133c23e88cf0a96 0x2a414786b7005e 0x124a181c337073e)))))) (q (q (q (q (q (w 0x19c426781d3081a 0x7141cf82250dda 0x15740848324881b 0xf5446783eb07ce) (w 0xcdc4aa87bf0cb2 0x1232192c08f00fa 0x19c429681d3080e 0x10fc35b41d38dda)) (q (w 0x59c0328645080f 0x1c740f981a1027a 0x74c29b852304e6 0x19440e2847b04c2) (w 0x1d4a0e9c225066e 0x89421fc3db12a2 0x940e9839f004a 0x22e20e9c20b096e))) (q (q (w 0x1fa223ec6450d2e 0x12dc30d44938f96 0x10342e688a0899f 0x133c48085fb004a) (w 0x215a0e9c02503a6 0x74c30f44cf866e 0x1d44378885c83a7 0xe44964551838a)) (q (w 0x9405a85328acf 0xac4380847c8af7 0x32c0e284d50296 0x11f601284030416) (w 0x17e40ea80bf0581 0x7142bd847d0fe6 0x74c20184b7039a 0x175223ec025044a)))) (q (q (q (w 0x984450802b02ea 0x1f40e283e5128a 0x15ee1cf822509a2 0x11f401284030296) (w 0xd1a0e9c61f03a6 0x16ec28681fb0e12 0x174c110821b107e 0x1d1c0ba852b0d5e)) (q (w 0x30406185750ada 0x98447b87a90372 0x940e2814b066e 0x74c30a447d8566) (w 0x101c15841d38972 0x101e23d8225066e 0xb3c3018489081d 0x15b42c68401051e))) (q (q (w 0xc92167c3370ac2 0x2a42b685810b2e 0xe7c2688337081a 0x113423140a9844a) (w 0xf6c46f848b07ce 0x82c2d4432588f6 0x103e05f8532881b 0x199c43b828f0581)) (q (w 0x14361bc886488c7 0x714043833708c5 0x10342f64463817e 0x15f605f865e8a67) (w 0x1454286866907a6 0x89423186670c2e 0x74c01285330c2a 0x22f428b86668b23))))) (q (q (q (q (w 0x14cc30a8025044a 0x21822c8c59101ee 0x16e200805b0876 0x1e022c8c5910c3d) (w 0x14e22b3c8610ace 0xbdc2f64539810e 0x101c16745a98c2e 0x101e012814b0c8a)) (q (w 0xe7c112830309a1 0x9420380a9004a 0x101e10582f68607 0xafc20380a90bf1) (w 0x2a601281d30606 0x17e420382b10c89 0x74c054857b0296 0x94207814b004a))) (q (q (w 0x4ac26140a98b22 0x1df406d80c107b2 0xa3c20082cf099e 0x1d9c2b2858f005e) (w 0x18e2017c337073e 0x1a3c2f982f700d6 0x2a431e81d30296 0xf6c3e640db8b22)) (q (w 0x36c04382b1817e 0x94054863d073e 0x11e2054c61f0b22 0x8bc1a640db8d2e) (w 0x67c17d4303875a 0xa1c1248239069b 0x54c3058239850a 0x54e13681cd011a)))) (q (q (q (w 0x8e613686ff0471 0x54c11c83030c15 0x3220a9c403037e 0x221c07180730072) (w 0xcdc2f6837d0232 0x2d4159828f040e 0xa3c2b340e3859e 0x7f424481528233)) (q (w 0x38c2fc81c50232 0xa3c15982cf016a 0x38e2008207066e 0x2a40e9820708f1) (w 0x74c01280e30d2e 0xbc01240e38152 0x4661c08478805f 0x185a017c02f01c5))) (q (q (w 0x54e2f680e3880e 0xd32017c1d3005e 0x45c18d828502da 0x157c382805a822f) (w 0xa3c1a585650a9e 0xbc0e98087066e 0x135c333405b804a 0x1ce4117856903fb)) (q (w 0xcdc32281170c0e 0x186a08bc207037e 0x74c08b82070fae 0x9401784030152) (w 0x6fc192405b80b6 0x1a1c05481d3022f 0x171435785810abe 0x16c1cf83490df2))))))) (q (q (q (q (q (q (w 0x9419b802f010e 0x194420685fa805f 0x76608f81d880b7 0x191a11cc5330c35) (w 0x1ac0a94249880e 0x92612485fa82a7 0x54e0e981530471 0xb3e328889b0bf5)) (q (w 0x21ec12c87a30505 0xc0e4a38219045e 0xc6e32887d70c8d 0x74c05f83030a71) (w 0x21c01780a9040e 0xa0a017c02502a6 0x45a181c25901ee 0x1abc2c0855f0d0e))) (q (q (w 0xe7c1a486f90b8a 0x54c0178337010e 0x187c05481d3004a 0x2a615c8556805f) (w 0x19dc08bc00f0591 0x88410d852b0a9e 0xd2c43b85690aca 0xd2a0a9c1c50de6)) (q (w 0x1abc0eb82f3002e 0x13bc27b41d38dda 0x86c096839101d2 0x4060806f0442) (w 0x74c0ea81d70692 0x15440e286ed0d5e 0x24fc1a44001866e 0x1bb4357885d0696)))) (q (q (q (w 0xda400b829a80df 0x21740eb834b0692 0x14a437686af0e8e 0x71419b81f30a46) (w 0x4b614b83ce81d3 0x129c2af842910f1 0xa6e19b802d068e 0x1d3c14d81b90e11)) (q (w 0x30c4678261066e 0xc2a14dc025128a 0x17541a387a9073a 0x14a429586af0e8e) (w 0x1fd2179c3370a46 0xbcc14d85bb0b92 0x251406188cf04c2 0x6e4171429b804a))) (q (q (w 0x15ac32f42f3866e 0x10040a181a8864b 0x14ac26b81f1124e 0x6a60e285690abe) (w 0x19a434382350f51 0x15a42af852b0e9e 0x7c613083370696 0x9fa0d4c1a90691)) (q (w 0xf841ef826100de 0x1e6a13fc1c5066e 0x22a21a6c1450572 0xb7c3a24369838a) (w 0xf5c2dd81090ba6 0xa3c14a834505e6 0x233c2ae82610536 0x984074429b804a))))) (q (q (q (q (w 0x6ec45940e987be 0x11143f0824104aa 0x9bc0fe85748483 0x21c220865f064a) (w 0x22f20fec0bf038a 0x71407d885d0a2e 0x83c0bd816a84df 0x3a613f80e882d7)) (q (w 0x12ac017417b817e 0x37c1be861a84ff 0x234039820b0e02 0x13a416fc0b50bda) (w 0xbce012808707b6 0x1a5c2f6820b11fd 0x21c01782f3068b 0xc92179c3db004a))) (q (q (w 0x21c0e2826105be 0x11f216fc2f3004a 0xbcc4a280c30536 0x9fc071439185be) (w 0xf3442740e38722 0x30c14d82490482 0xe4407185eb128a 0x21c046827f005e)) (q (w 0x38e16f82f3004a 0xb24163831f0099 0x132c2a584db05c6 0x54c096806f097e) (w 0x23fa026c1c503f6 0xd8c026406f8d2e 0xf7c07480c30182 0x940a5833707c2)))) (q (q (q (w 0x54e071802f090e 0x14b425484270e9d 0x1d1c240852b0ba6 0x1d6c02685750ada) (w 0x30c06082b30372 0x9840378153064a 0xcdc065820b038a 0xbc24380250296)) (q (w 0xab2026c5ed01c6 0x5740af85bf0552 0xcc42c3801d05a6 0x1340bd81fc82a7) (w 0xbc0718487004a 0xf6c14781f0805f 0xbc071802508fa 0x1c240d482e2809b))) (q (q (w 0x7c426584c3052a 0x9841ed8337025a 0x5ee4a280c10186 0x17343a782350eb5) (w 0x5ec00085230ada 0x38c0a583370372 0x30c130804d07b6 0xbe012802f128a)) (q (w 0x136357858d0141 0x25a050c2550931 0x134430854b0b2e 0x25e19b8401051e) (w 0x136200828f0099 0x38e31f887f0c19 0x13407188e70c29 0x943dc87370ada)))))) (q (q (q (q (q (w 0x9fc0a5868f0566 0x943dc85ff066e 0xd0c15f80550566 0x6a61f1814b0d1e) (w 0x7620fdc2f70c2d 0x135c3f085bf0432 0x17ac44b87510ad2 0x7140e6833711ce)) (q (w 0x11940cf823a83b3 0x3dc18c8287050a 0x16040df883307ce 0x225c1d087510d5e) (w 0x73413f83370bd6 0x206211ac3db004a 0x1c3403882d500b2 0x3140cf80f101ea))) (q (q (w 0xc9c140828708ca 0x10ec01a8289037e 0x126424b838f079a 0x9242008235049a) (w 0x7ec2f985f503b2 0x1a3c01283370352 0xd611c827f0296 0x4f401c811f02c9)) (q (w 0x135c0fa80d30daa 0xd9c2ba852b09da 0x2fc0e28087066e 0x1b8433340f187b6) (w 0xd9c1c7857509ae 0xcdc1ed80f58f9a 0xcdc07a4165810e 0x22ec0b240f5810e)))) (q (q (q (w 0x185a0b2c14b01e2 0x6a623c861b06f2 0x1e5410c830310f5 0x25c1598463128e) (w 0x2fc043827f0352 0x1b8c2314097804a 0x18f43eb8639098a 0xd40b28087012e)) (q (w 0x185201ac02504fe 0x17ba01ac035040e 0x5da04bc62505ee 0x145414b81658e0a) (w 0x100445f81d70776 0xd220ecc1c5024a 0x147439886f9073a 0x71419b81d510ee))) (q (q (w 0x486091812083f7 0x86414081a102aa 0x1cdc12c826503f6 0x148c27e856d110a) (w 0xcdc06080c303a6 0x48e0ec8141038a 0x55c0bb8825009d 0x71409288cd117e)) (q (w 0x1b0c06f404f8282 0x1cc44b860706fe 0x55647385fa81bf 0x9640ac85211109) (w 0x3740d082830072 0x9340aa8717021e 0x234047804f01be 0x304061812300e6))))) (q (q (q (q (w 0x25c0a08763016a 0x7140e6833707b6 0x25e061834c809f 0x13e01a804f01b5) (w 0x36e30088e70c55 0x4840eb803d02ad 0x22142da809704ca 0x153c2bf80db0282)) (q (w 0x140426b86af009a 0x15b42b886690a56 0xf6c3dc87370aea 0xf615981c5066e) (w 0x1362f7889b0c51 0x19a4382843106c9 0x1b8c1a440db8cda 0xcb40ac40dd83aa))) (q (q (w 0x24b444380390c16 0x3742f6808d00e6 0x36c27d85150abe 0x1340a0879b016a) (w 0xcdc02782b3007a 0x17b201ec1c5006a 0xf630a803d0412 0x164c2c5850102c9)) (q (w 0x71420081250822 0x13e3668478809b 0x1f842d940db848e 0x17c406ec1ff048e) (w 0x1f842d9804e81bf 0x37c10480db0412 0x1fba027c03d006a 0xbd206dc5f103fe)))) (q (q (q (w 0x15c42c6854f0d36 0x1dac39b84010ada 0xcdc31086330c6a 0xce2087c2b3057e) (w 0x48615f86350ed6 0x18da091c0b5110d 0x18841c781210806 0x121c0f384970932)) (q (w 0x48c49a41218412 0x43e19b8635021e 0x48e201863711e1 0x91c3108141021e) (w 0x121c06d81210496 0x1dac19c862081b7 0x1f8415f85b30c6a 0x43e1048499071e))) (q (q (w 0x18840a081230531 0x37c087824b048e 0x121c02780db00e6 0x12ac30a803d006a) (w 0x13e08285c2807b 0x36e1ed80bf01e9 0x10b40e183330349 0x11c4317804f0bba)) (q (w 0xcec3b184d309ca 0x1b5206fc0bf0282 0x148c4a386ed024a 0x7144a3818a821f) (w 0x762090c087017e 0x18dc24d4123810e 0x18ba0aac4870ed2 0x12bc06d404b8096)))))))) (q (q (q (q (q (q (q (w 0x92c3684159807a 0x5963f084190836 0x166c06f41a5888a 0x3741ed8337017e) (w 0x56401e8035095e 0x48206fc0350c22 0xd4308803d0246 0x7fc12385b28243)) (q (w 0x5663098123895e 0x1f5c0e9c1ff0c25 0x55402541d9895e 0x186c0ec8541066e) (w 0xd425781590806 0x184409080df007a 0x91c3094035806a 0x71408781f4807b))) (q (q (w 0xd430a404b817e 0x12e043804a806b 0x1b5206fc28f10c1 0x2fc02582c102a2) (w 0x1a3c2d4404b810e 0x12bc01a8433086a 0x8240d285fa821f 0x48625781ff040e)) (q (w 0x106c12582470da1 0x17ec22287e10832 0x8c3234151895e 0x52c21b815106fe) (w 0x8a0a8c4af08f2 0x5562f7862b06fe 0x12bc22281bf0239 0xd0c1c085fb023b)))) (q (q (q (w 0x566257847907c6 0xacc06c87b90c69 0x11e41bf864701c6 0x5540ac837f0046) (w 0xd0c090847902a2 0x36608784af006a 0x1a5c071c2bf0045 0x364167812108f2)) (q (w 0x3662578343021e 0x1882087c2070c21 0x36e257812301b6 0x184c059c4af0165) (w 0xd0c1f180db01e2 0x10d408784030196 0x6a206dc03501b2 0x18ca078c4af0866))) (q (q (w 0xfcc0594121926e 0x2ce12388750d9e 0x10d408780db01e1 0x18dc0b240db806a) (w 0x12bc243804b0c6a 0x2372078c20703fe 0x1274212841f113a 0x3d44a3887b03ea)) (q (w 0x188405f8087038a 0xcdc0ff820701e2 0x3f440740f1895e 0x18d4090850307b6) (w 0x52c25780dd095e 0x12e07884370096 0x109414180f70f29 0x21ec0fa821904b2))))) (q (q (q (q (w 0x7144a382c103aa 0x8a06ec087017e 0x3d62578479023a 0x36c25780f101b9) (w 0x188206ec03501b2 0x476257862b0a82 0x12bc23c80b30c69 0x32c1a1811d01ea)) (q (w 0x36c078804b01ba 0xd630a803501b2 0x12e15281350839 0x13fc34d891502ed) (w 0x100429185270b1a 0x1f72059c1c5024a 0x111c23340d98662 0x1a1c185873681b7))) (q (q (w 0x75c26585150cd2 0x3040e28337025a 0x3761ed82610b62 0x2212078c19508bd) (w 0x2ce13084350166 0x2212026c4350099 0x10d437d40f58d5a 0x3c60ce80f0823b)) (q (w 0x48630e80b30069 0x1c8413a86c10f21 0x484309412d84c2 0x111446287e08243) (w 0x3ec30541518956 0x18440a8812082ab 0x56615986e48243 0x59609281c502ed)))) (q (q (q (w 0x65606084c909f1 0x4420d2c4350e15 0x12dc28641118962 0x36625880d88353) (w 0x131a0ecc2011299 0x30c1ee41fb875a 0x8d613283f48403 0x5da11cc4330d95)) (q (w 0x12c40a94177824a 0x9062db85a682a7 0x79a125c2530e95 0x11e212ac253015a) (w 0x150a13fc4ad06de 0x80c3f842898866 0xa661478902852b 0x17aa14dc2531091))) (q (q (w 0xa961c783a10dce 0xe3c1d086e70c0d 0xb0635886068553 0x1f5c0eec44503b9) (w 0x197c1c28504859f 0x1d1c1a48915060a 0x14a4357858d1256 0x10d40fb81b90a46)) (q (w 0xcdc32881410802 0xb5605f894504c2 0x197c07b83d30351 0x14a427587470cf2) (w 0xd4130814103ee 0x3dc35442df817e 0x121c16f82d485e7 0x94c3f042d5806a)))))) (q (q (q (q (q (w 0x19e407d860b0956 0x5040fb852909d6 0xd405f894504c2 0xbd625682ce85bf) (w 0xb5630b82d505be 0x17b416fc20505ed 0x185c09082d50956 0xb7e25582de85ab)) (q (w 0x183216ac2d50c21 0xc0e19b865110e6 0xa6a182c1590ca1 0x53c38e430b840a) (w 0xbc406f841508e2 0xb1c02184cb05c6 0x14ac21c828f0192 0x15942c7854f0ad2))) (q (q (w 0xf7c1f082b3121e 0x19a42bc82b50cae 0x243c2b4855f0a56 0x187401a8261066e) (w 0x184415f83430046 0x114c23240c985aa 0x3a40fe40df864e 0x184c074c0bf128a)) (q (w 0x3720a7c035090e 0x5ec0f8840b05ba 0x3764a280c307b6 0x15b439e84250e6d) (w 0xbc06e80010a46 0x30c130814b066e 0x12ac2034001928a 0xd14000803481bb)))) (q (q (q (w 0x23fa000c0c9029e 0x42f8820b0d9a 0xbaa000c0c9029e 0x634156800b097a) (w 0x53e129824b0cb6 0x11043cf83090051 0xa607d80b91112 0x121c18d814f0c16)) (q (w 0x9840a583370686 0x251410180cf1026 0x2e625580bf006a 0x2e605c81330b7d) (w 0xc6c42380290c0d 0x2e432284ad02fa 0xd0c24380bf128a 0x984101814b066e))) (q (q (w 0xb7c2974029806a 0x3fa05cc2030686 0x22c0ec806300b2 0xd41f182030172) (w 0x80c14d82c08117 0x1bc01a808b0bea 0x32400082030052 0xa6219802e8003)) (q (w 0xcdc1a082c50695 0x3a401281b3017e 0xd415f8337090e 0x1be0148034805f) (w 0x5d202ac2bf00a9 0x25c26c80c10dc6 0x1ea40e283250aea 0x8c02d863507b6))))) (q (q (q (q (w 0x52c19b83430956 0xafc159803504c2 0x324000802f00de 0x16e10588e0805f) (w 0x154159829b0605 0xd0c15f817d00de 0x1832045c0350406 0x211c03785fb0466)) (q (w 0x5f404584ad00b6 0x32400082bf005e 0x5da000c343006a 0x17e2017c70509fe) (w 0x10ba037c5f5019e 0xcdc419408b904a 0x40408385ea8173 0x20404283f88193))) (q (q (w 0xd40e680cf928a 0x49c006878481d3 0x1ea07fc091052e 0xf7c1b3414f886a) (w 0x14a449587470152 0x10d40fc81f70a46 0x98419b86510282 0x4b20bdc7e1006a)) (q (w 0x17ac1ed81410202 0x94c49c80cf0bde 0xd403988af0432 0x11c43cd418d839a) (w 0x4820d9c0bf10b6 0x3fa0c6c001031a 0x7742fd843500f6 0x1a40e684ab08f2)))) (q (q (q (w 0x17bc01a89450186 0x12ac0bd407b81d2 0x40c05b40e984a6 0x2fc07440b7808a) (w 0x24e4314808500ee 0x634090807b0bf2 0xb7c090407b8002 0x53c32340e980f6)) (q (w 0xd418581590c0e 0x26a07fc3430046 0x18ac061828f0866 0x32c03480ff0c4a) (w 0xd0c01183db039a 0xe6204dc035128a 0x10dc14c82010372 0x8c18586510c16))) (q (q (w 0x98432283370686 0x48404d8629006a 0x1ee000807b01d2 0x26e19b82b30d65) (w 0x4e2074c2910bf5 0x7a43c380e1000e 0x1e102837d0ab6 0x180207fc7830be9)) (q (w 0x1fea0a7c5ef0102 0x40398847000e 0x1f9a003c12100f6 0xbd407f8141086e) (w 0xd41308337017e 0x12b416785f481ff 0x1b5c0a780ff01c6 0x48403d80010686))))))) (q (q (q (q (q (q (w 0xbdc01140e3800e 0xd0c00380e3040a 0x1e090807b095a 0x9842288829107d) (w 0x38e27c817480f7 0x37407fc3870001 0x38c2ba40dd800e 0x19441ed873700f6)) (q (w 0x38e0e2809704c2 0x48601a8029000d 0x1324090802301c5 0xcdc1a182b3012e) (w 0x23c03e80070296 0x185c01a81c50002 0x10cc31a40e381ba 0x38c012862f0046))) (q (q (w 0x1034003834301ba 0x129a06ec00701fe 0x1e941c18421005a 0xa9422d82eb0202) (w 0x37c1ed8261099a 0x6ec49c80cf0492 0x8fc12982510266 0x23fc457881303d2)) (q (w 0x73419b83430956 0xd400080730406 0x1912016c00701ba 0xd401685f50a8a) (w 0x374101834300aa 0x23ec17c402d800e 0x3842a381311146 0x80c1bf806503b2)))) (q (q (q (w 0x1a1c21084a680ab 0x1e64080857f0f4a 0x12ac14d82a90c0e 0x9841ed8035066e) (w 0xd0c02a8645004a 0x1cc0038203039a 0xb401a80dd0002 0x4041d0809a80ab)) (q (w 0x33e21980248137 0x26e1ed809b0c1a 0xa6c04d80cf0ca1 0xafc0be8203039a) (w 0xd400380dd0686 0x1ba016c055005a 0xf8c000828b00b6 0x12b406e82030fae))) (q (q (w 0x3a202ac007005a 0xd4000805b0052 0x12b43eb834302fa 0x1c06e8203005a) (w 0x18c08d400180aa 0xa633180d0800f 0x1ba2016c25d04e9 0x430c4035813a)) (q (w 0x18e38185ea80ab 0x58400d81870275 0x1be0cb81728037 0x26e1df83c70c11) (w 0x18e10c822300c5 0x234204ec3cb0141 0x149438940a1817e 0xf6c130836910e2))))) (q (q (q (q (w 0x37619e8366819f 0x24e25f84e10125 0x1cf206fc33f11e9 0x1b62070c267027e) (w 0xb9c42840e3874a 0xefc1bd83ff0622 0x5da074c4b106e2 0x13fc34d88170112)) (q (w 0x71429185270dda 0x34428b88688113 0x3f403f880c81ff 0x75208dc1c5017e) (w 0x139437686690d02 0xa32068c0d109ce 0x46c2f64121863a 0x20ec1ac411b8bfe))) (q (q (w 0x22aa09fc49510d6 0x93408d414f86ee 0xeac40b411b8432 0x4742c9850109ae) (w 0x71421a8125009a 0x184430e804d8282 0x54408d84970876 0x1f7c486411b829e)) (q (w 0x1ed208ec1c5009a 0x22020bac53f0b2a 0xd4420c41778796 0x24420bdc445118e) (w 0x21ec437892704b6 0x10429584ed09ae 0x7141b586650aea 0x5f615980bf020e)))) (q (q (q (w 0x22a0c6c477027d 0x22e3cd81f508de 0x65e1bb820508f1 0x6ce0d984730115) (w 0x48a0dcc1ff08f1 0x48e30a81b902f6 0x104a0dcc1410a7d 0x49e21c81270526)) (q (w 0x6ca07fc0bf01fd 0x6ee0a081b3817e 0x7660a082b30365 0xfda0eec33d0e59) (w 0x21ea0f8c36d0652 0xefc0c641f98efe 0xf4c06841fd84fe 0x8061df884e81a3))) (q (q (w 0x472119c3bf0931 0x8fe0dc859f09ae 0x762124c4730ac1 0x3d408e41d9886e) (w 0x47608085fe81eb 0x168a125c0fd0cf1 0xc1c1f640df81be 0xa12128c6870cd2)) (q (w 0x4c049428b81ee 0xa46060891c851b 0x21b212ac2550c25 0x1d42654299817e) (w 0x3c438a429b8106 0xa9605f836881e3 0xaa616d803305a5 0xdaa020c0411029)))))) (q (q (q (q (q (w 0x10ba05ec0bd0572 0x53c31c42b58d56 0x18fc11f862c8583 0xb041bb814f0d42) (w 0x88c3aa42c18956 0xf6c300810104c2 0x40435a42c58c52 0x56431042c78446)) (q (w 0x8fc18242cf8c66 0x3d211fc2cf058a 0x191c312862f04c2 0x28c1c7823f01eb) (w 0xb041bb8479031a 0x76431040a38956 0x18520c6c5f10c5e 0x184c30d84ab0236))) (q (q (w 0xf6c03d817c8237 0x5640e2862b0bde 0x18a40ec85f880f7 0x28c08d80f500f6) (w 0x1ee051818d0956 0x7f2051c50f035d 0x17ba03dc07b0962 0x1b942fc40f5832e)) (q (w 0xacc07a81970246 0x2fc47b40f580f6 0x46e09182b30c52 0x3d408d84370375) (w 0x3d625582b300f6 0x2fc482887110a5 0x17d4091811b87b6 0x3d403d8645032e)))) (q (q (q (w 0x12c40fe807b8956 0x994252407b80f6 0x4541fd40f58906 0x48e3448840822b) (w 0x15541d8839b0125 0x4241f640938986 0x99c0a1849282fb 0x7f61478804831b)) (q (w 0x6ce0a282b90365 0x8fe114821d0ef1 0x39430b80610bb5 0x39609a82a680c3) (w 0x7e209ac39305c5 0xeb43d341f9838a 0x221441281b8854f 0xb1644882aa8583))) (q (q (w 0x146a167c4b905ed 0xbe0e28515005e 0xb5625d82070fad 0x97216ec4c110cd) (w 0x89444a425d8452 0x21426442df838a 0x2941ae42e780ee 0xcdc16e8666814b)) (q (w 0xddc16288d685bb 0xbd601c82d8858b 0x1ad217bc1410f55 0x207416d4303844a) (w 0x504159808a860b 0x5be0b781bc8117 0xd6a052c2a30149 0x50438341bd8772))))) (q (q (q (q (w 0x69621a8401034a 0x24340d28293005d 0xcfc0ee41a5838a 0x3ec03f875e83bb) (w 0xc3425142a3838a 0xac34380931132 0xebc29a801300f2 0x9d4181875f112a)) (q (w 0x11ec0e287210f66 0x4e11582610546 0x9d617282e907a1 0x208a076c0ed091d) (w 0x215435242a387b6 0xe9c363835a85d3 0x2232181c343071e 0x72e0e585b5067e))) (q (q (w 0x21120cfc19f02e5 0xcbc06d43078956 0x2c600280b081b7 0xc2629580c70a31) (w 0x119c2328189033d 0xe7c05c4189842a 0x175418485ce8173 0x15dc32e419f8946)) (q (w 0xc2e1ed80bf0613 0x12cc0db823b0fc1 0x195c48c8554836f 0x142a11dc3db089e) (w 0x2405841918322 0x2c613082c28013 0x1ba128c3db04a1 0x19ca037c2150302)))) (q (q (w 0x201c11d41818202 0x195c1b58293067a 0x15bc063877d0826 0xf6c2e685cf0b1a) (w 0x10cc21582b30802 0x8ec14981168587 0xdac3be802b067a 0x10cc29f86570512)) (q (w 0x16341ed82b30586 0x31c2a6856f0b9a 0x154a08bc4010b9e 0x1a4c19b865f03de) (w 0x173c2b783db08f6 0x1ef8802 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2072661),(1,25389360799403214108672004),(3,60755606746556278678683785),(4,810733705035423879),(9,562985691106246685),(10,841827035144225539691672428565),(13,71637267356225689452093606),(14,972891882211819653),(16,8449563658843489476772),(17,139103590580424),(18,92915712565300),(20,3468303155425175584788),(22,14906410399176231059488),(23,1391667813751791620),(26,1139529467276009619),(29,1261030437799796743),(30,139101174472756),(32,99135754586070623149301765),(37,125907571744901),(38,59380406329385),(39,10330613552982870114321),(40,14020088513049668362285),(42,2072788),(45,140752589234329),(48,65288783381669163500634128),(49,633901772531202884325503049752),(53,68725986992201),(54,1270064574820999191),(55,12819341489),(61,1139536064346128552),(68,1400675013006532637),(69,468414496776724502),(72,15717068780756244143063044),(73,2535531480880623379406947543465988),(74,13208323652227797712937),(75,5503336455),(76,1031441426146336915),(77,1139534415614607388),(78,1153060607123374237),(80,1720563080653971481),(81,2140043014223769698320),(82,972894630990520453),(84,405365752670076932),(85,8117540287063193264261),(88,1441205211434917905),(89,454910295971110953),(91,19647332181198187853430801),(92,4612122919273993863188),(93,767540355626201779705238142980),(94,188022796787719),(98,1245335),(99,3449191),(100,702645111263600673),(103,53330676457494),(104,67399828291512795750645780),(108,1139536614907257008),(109,1153060606586519697),(110,188022797328406),(111,1842160270391304196),(112,170427859460137),(113,240188478467435059386320781341),(114,125908377051269),(116,1139534415078359193),(118,114852565098897933273899035),(120,77379960187834952987254920),(122,25636356155),(127,270245116848054292),(134,88520953921552),(135,12953526312),(136,1139534414273028249),(137,77378373745326615895974033),(138,77379554490089513994657937),(139,1724947383538425929),(140,9445741888617477243032),(141,6510092313),(142,85768417058849),(144,99135754586083817758990406),(145,14130768977492395434037),(147,13134536697924534214661),(150,423374103127572512),(154,15053106167432971141196),(159,77380587534779240031101128),(166,792375319292019495444523851813),(167,140751784124569),(168,139103590318248),(169,626465669925704055467770585257),(170,8264843959344669401113),(172,53331213426729),(178,13209201877794634932228),(181,37479061875055253954797596),(183,68915893008024212008738984),(184,1573055),(186,3726571094801937383432),(187,1153060607123529885),(189,139103590621397),(190,12986944728737795022865),(191,32945590042491546430193692),(192,4612235510914549817373),(193,9445868003702574022860),(196,1153035866635477168),(197,170427658084374),(198,549499634658877487),(200,1819515276245696551),(202,19647295310230787215900676),(203,140751784026265),(207,549499634658557990),(209,1819489987478298665),(210,3726571104149061410857),(211,4501428928088392564768),(212,123709957939360),(213,11806208974138261053457),(216,2361444477154332344336),(217,6979526663),(219,139103590424753),(220,196819359965225),(221,57179302600729),(222,986407079945412756),(229,67076786274323),(232,126035018141776923609833493),(233,12953526324),(236,4899282969),(238,373841655125557252),(247,948327658930456319526355394584),(248,77379554490089514330595529),(252,279256165802778644),(253,4612068857384486019092),(254,13134568226422340100169),(256,1153060608197533909),(264,170428396429350),(265,126035017979635242799349786),(281,1153060607929000124),(282,60479716868155),(284,108210962374525363704635429),(287,4612113902177792532526),(288,56494725369673081465992047972109565956),(289,106115557138609),(292,188021387714582),(293,1261061223924047892),(295,103915996954781),(296,1860180166660710432),(298,1139527816062410804),(299,9298023808193663434908),(302,1819522973297008701),(308,14966907014),(309,905307647540011140),(311,382841706011402265),(314,1135030266232430748),(316,14906410399176231034912),(319,139103322153144),(325,9445602264933327044641),(326,25388807397082652290990086),(328,26642407428),(330,123708548489385),(332,1261037034869596185),(333,1842001386330562566),(334,7969952819276588228756),(337,563003285909766176),(338,170428664815641),(339,37782067953580825005703188),(340,972891882211803271),(344,436899747094274068),(346,31435687241154111931203606),(352,454903698700017705),(354,68916630931828704772522116),(355,29318849481636657039179805),(357,15200585535083281694728),(359,110513872109721),(362,123708548587689),(366,382844455260430361),(367,4611978786491584479254),(368,881516070503235683983752314957),(369,224306412503116),(371,1824004580007124998),(372,4058720597063177076758),(375,123323420545420914286247968),(377,9445746396616224137249),(378,972891882211819529),(379,170427859410966),(380,68916741666347340694356100),(381,9445868003702573760684),(385,65289853261284844677865524),(386,981903479513055368),(387,139102516748472),(388,68725785477142),(389,68725986803737),(391,972888033585070214),(392,9445746396616225054880),(413,227055459680278),(423,12544240884268098854917),(426,1031443625974988949),(427,125359158239381),(432,1711436584052072477),(436,170428664815638),(452,126035128804232467466305562),(469,10920940888539839766533),(474,139103322218702),(477,257522057164172478927826354196),(481,9445746397716005167305),(491,436899197338763296),(498,563003284097769510),(500,12987449133546267705376),(503,12987070831176964505632),(514,309514329408786528776199782420),(515,140750978621593),(516,7708157486397782161131526119137362),(518,15100879001),(533,563010433540956233),(543,563003285909807164),(544,423385096364695572),(545,382841706481360921),(570,1927607717301207090),(578,1711436585126035507),(591,1153051260939264199),(612,222652312633348),(613,224851335888900),(618,562996686222671901),(619,3547445),(622,495453140192714774),(623,216057927548972),(625,1612345847780524073),(629,3514649),(630,3547417),(632,3219739),(633,3350811),(639,3481897),(643,217707194990636),(644,222657145061452),(645,222105241501740),(655,1711498158918287452),(658,3137847),(661,3547447),(662,1878068121400131634),(664,990910679572979869),(669,1589806406750928928),(670,3547457),(679,3481929),(681,1896082519909613618),(684,1031448024021803144),(688,188021991874582),(689,9445602263833815408807),(695,3449175),(697,77380587521266241387438240),(702,188022797279257),(705,1265564827914043424),(706,3514721),(707,1013428676904665224),(710,3416421),(716,1139534415280119956),(720,454903697894588438),(722,4021840617514677665836),(727,810733703222796349),(732,210014908588079),(735,16980418724),(736,1878069772278210637),(741,972894630655205529),(769,454914145604149270),(785,977386677893398592),(792,954864831465685016),(814,210015110283326),(815,188022797279254),(816,227055459967038),(818,3468303155425175584776),(819,1387155418501259289),(820,3383639),(822,3383607),(823,2287634973514098982932),(824,3416445),(826,37783433323428041827393568),(828,153933775577108),(831,188572552904726),(832,188022797000726),(833,959353042293014660),(834,1531292599292960788),(835,3383679),(837,972894630990749829),(838,11363464594523139842073),(841,119302649348120),(843,119303454654488),(844,990910679572979865),(845,3481959),(847,37783433354935644281241632),(849,3579091739247663906838),(851,1544781406935744532),(855,3416405),(857,3579091739247664218144),(860,1720563081526624278),(861,1013428677710029001),(863,140751985352873),(866,2629943),(868,86321931657268),(873,1153060607592603709),(875,1139536614907093149),(877,117110136283270),(878,131406606581964),(879,1153060607593291957),(880,140754468700221),(882,53331012100137),(884,1139529467276009620),(885,121510330744989),(886,3416373),(894,869295894495002760),(897,1153060607123488925),(902,16040648878),(903,1153052360450875589),(904,77379554463061318557016224),(906,869295894495019144),(908,2398355985748044546073),(909,4612100385331260833830),(910,170428664791078),(911,1855518784765788192),(912,292766964483670048),(913,4612100385331395133472),(914,125908377215140),(916,210562785624134),(917,549490835746865190),(921,169328817643556),(925,175926222913568),(927,4501442454832206561312),(928,103916332499109),(931,3514711),(932,170979561619478),(935,170428664815654),(942,4612235510912603635741),(943,19647332235247982129446932),(944,1544788004811014176),(945,423383448305319958),(946,423376851436879897),(950,4612100396326712680473),(951,292766964685078550),(952,238048428572710),(954,2105408),(955,4612122919274463871008),(956,427883749934743596),(958,107599010100150317097787465),(963,101167217877140),(964,169878908977190),(965,139104194527408),(966,68916741666351189388239046),(967,864776896871931929),(971,141304156618816),(975,27808430166941764950343700),(976,8187715631),(977,106113677393948),(982,118761550749717),(983,15200680120022714261529),(984,188021186387990),(985,563000535318757408),(987,2398355985748044595232),(990,141301472264276),(993,2398355979149968146454),(998,423388948212138004),(999,427883749464981548),(1000,499949041762123820),(1001,1860043827017490473),(1002,1013428676904648840),(1004,1013427027637223560),(1005,15101264056),(1007,140754467790909),(1008,140754468774076),(1009,228706606759998),(1010,1153052361591693488),(1013,210015110414398),(1014,9298059818841827450941),(1016,15101141176),(1020,1139529467276206237),(1022,1603338648727093284),(1024,1139542110049312935),(1035,11363649242107862130708),(1037,14094465508179725729886),(1039,8412688192242478907524),(1040,139102180466737),(1042,2941239),(1043,51681207738406),(1045,15827450544176243048456),(1046,12987070831177568526368),(1047,2398355979150169473046),(1048,972894630655205523),(1051,210015110414430),(1052,959367887847800989),(1056,14020088513050138124341),(1057,14497095864),(1058,140751784190136),(1059,139103321890973),(1062,139104060448988),(1063,140754468774108),(1068,4058752124459726454806),(1071,1153051262080065712),(1073,563003285842427926),(1075,188021991850009),(1076,169328817643540),(1080,188572754255894),(1082,139102986444981),(1086,1031432078888337540),(1089,1031443076219478164),(1090,170428463489065),(1093,106115490029716),(1095,139103322153108),(1098,2398355985747843219478),(1100,210015110283329),(1101,15101075609),(1103,197366699671590),(1104,210015110307905),(1106,11806208975238779346969),(1110,564565947324812474808181899412),(1112,8449581680390435315910),(1114,11806353092076257116189),(1115,117110136406169),(1117,101709120864279),(1119,163284255154217),(1121,405366852517617708),(1126,55528894365737),(1129,454915244310183958),(1130,188029843783702),(1132,227055459680281),(1133,170982246301761),(1137,9445746396616023679136),(1138,237502900961340),(1143,188022998482969),(1145,1878068121399869459),(1149,13826056343),(1150,176477925089342),(1151,16980312248),(1155,1387199398966370324),(1156,186923151433796),(1157,68725785501721),(1161,22951977033),(1163,14020088513050138288205),(1165,1612356293946572838),(1167,837762450564874376),(1168,210014909087809),(1172,1245207),(1173,15385052987366054707277),(1175,11363685274753373192237),(1177,131405666918574),(1181,9482567807375242477704),(1186,53332018733078),(1187,11474325220541000237076),(1189,139103590686940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676202,get4 s2676202 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676202 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x73c14b80ef0121 0x154c1a3848f00d2 0x197c1cf82b90692 0x1a4c2178337105a) (w 0x15bc2e686710d5e 0x174c2c285cf018e 0xe7c20440698802 0x7bc0348693066e)) (q (w 0x19c435783db08f6 0x17da034c1170b9a 0x2340fd40918002 0x83c0bf408d89aa) (w 0x3be3498060818f 0x4561c783350229 0x8a413981790919 0x19740c98836822f))) (q (q (w 0x2fc3a481f682ff 0xef40f84193866e 0x7be2568232839f 0x1bf20f8c36d0d75) (w 0xdcc45841fb840e 0x1be0378188841f 0x1372046c22f0119 0x29c1624189889e)) (q (w 0x2de0d680b68467 0x3ba045c4370115 0x20415340ef8196 0x6b6000861e8103) (w 0x60a0d5c2290355 0x2fc3cf423b8e1e 0x95e0b682568513 0xeea149c22f0d19)))) (q (q (q (w 0x55c0178011001a 0x7140a088bf0e66 0x9da006c1250802 0xb9c0d1827904ba) (w 0x13b429e803b0cf2 0x112c0b684548023 0x57c0c1885f062e 0x7c419887d9041e)) (q (w 0xee415851c805f 0x68e19b86a70ac1 0x1bb440b808302c9 0x149c34d84ff0a46) (w 0x8ea12ec1f502cb 0x10a435c42778dba 0x14ac29e814c84f3 0x13b42c48250829b))) (q (q (w 0xf6c0bf425189ca 0xa5e08383ee82ff 0x2252153c3db1215 0x7ca161c21d0392) (w 0x7ce33686690f62 0xc043ea815f10bd 0x14f405842c585fa 0xe7c48440b18baa)) (q (w 0x2c605888a085cf 0x123a18dc2611169 0xbc424540c7818e 0x522178c3a307ce) (w 0x90c142431f8062 0x5ba121c4b90506 0x5be0df8247036e 0x84a001c3ab0005))))) (q (q (q (q (w 0x6de24181c904ca 0xaaa0f5c35503d5 0xa0e1ad835f06e6 0x21c41ed86811129) (w 0xc342d242ab820e 0x171c32e84a31082 0xc3628a84d70d0e 0x53626b814d0e65)) (q (w 0xb3e10482cf0c2d 0x18642e7856f0af9 0x186c1ed861f0cba 0x91c0b78286864b) (w 0x90c12c83248653 0x17b40ff84b90652 0x185c421837906e6 0x10a4477424383fe))) (q (q (w 0xb3c1218612864b 0x11602281b08487 0x1c540fd819b0e81 0xa1c10a806f05a2) (w 0x81c0df8479050a 0xe7c158406f8972 0x8560d6819b810e 0x186212ec14104b9)) (q (w 0xccc40d4285842a 0xac61ed85e70386 0x220c43e801905ad 0xac2194c3730542) (w 0xabc235832902ca 0x175402788ef06ce 0x14a429584eb0e8e 0x7141ed84b9039a)))) (q (q (q (w 0x7c43e404f817e 0xdcc15088830e4a 0x13e027818a8563 0x62e0e682b10c39) (w 0xa140e280bf009d 0x1bc308824300de 0x3841088044809f 0x594006815702f2)) (q (w 0x10d402688cd117e 0x1160a081c5024a 0xb3c2f6804f0c2d 0x9a401987d4809f) (w 0x9da019c3310e22 0xefc01982d3041e 0xde419883ff0716 0x21c3e6406f8352))) (q (q (w 0xe3c1e9861902cb 0xde425c833107fe 0x12e403780bf0352 0x3e401d829280df) (w 0x5942f1860900fe 0x1f5423380390386 0xf1417e83010c3e 0x2fc0378573077a)) (q (w 0xe3c0d483d3038a 0xde425c833107fe 0x90c02785ed0c36 0x97201dc617059e) (w 0x1934027c1c5017e 0x1340c5406f8c4e 0x18042c1829881f3 0xefc07c862907b6)))))) (q (q (q (q (q (w 0x12640bb843b071e 0x1bc422827b092e 0x54425c80f70002 0xcdc144406f839a) (w 0x3dc043839f01f3 0xeb43d141658c32 0x21c0e1c3370f3e 0x59430c80bf01ee)) (q (w 0x185c037861f0076 0x9b4022406f8076 0x185c03786110316 0x2fc040864a808b) (w 0xe9c151406f81ee 0x1be07b822f00de 0x1bc30c819b0f45 0x2e61ed80b880df))) (q (q (w 0x596233893308bd 0x81c42282d500dd 0x4ec0fd406f8972 0xa620c5c00500b2) (w 0x1fc0ed851d09d6 0x76e00086088337 0xb440fd811f0336 0x67410c824d08ca)) (q (w 0x11240c581490ac6 0x6fc0e680f70036 0x81c25c884508f2 0x59416880f08037) (w 0x6a078c1bf08ce 0x1bc30f80f1088a 0x11410384790076 0xb3c2f684b90c2e)))) (q (q (q (w 0x1cc10c888a8037 0x1161cf80b90546 0x17dc04886970c3e 0x12e42fa88451086) (w 0x1cc0e1406f83fe 0x182a05cc0f703ce 0x2fc05c82450102 0x1fc407b806f008a)) (q (w 0x211430c81ff0c3e 0x1cfa022c1ff0972 0x2061ed86a308d6 0xe3c05f864b04b2) (w 0x5bc36f80010502 0x21143f88045048e 0x184c03781ff0972 0xb3c01d861701ee))) (q (q (w 0x71412e401b8036 0x11615d82d28077 0x112a037c1c711e5 0xe2c1ff40b98602) (w 0x1d841b540f187fa 0x52615f801a823f 0x21a206ec3d501b9 0x96c1614165844a)) (q (w 0x251400a868482df 0x10fc2e682250d5e 0x561cf83371142 0x2020c5c0010c95) (w 0x66e05f810704c2 0x1d720cec1a10f85 0x9020e1c26108f6 0x18520e3c077010a))))) (q (q (q (q (w 0x236c1b441fb8036 0x6c31c41ff88f6 0x14dc2e38116841f 0xe5c37684d7061a) (w 0x11ec11286670752 0x24bc246421184c2 0x80c3094241845a 0x9a400387d88487)) (q (w 0x126447180f30012 0xab2003c3bf06b6 0x213442787d5088e 0xaf41f8800500b2) (w 0x1c0a983130066 0xde435f87f1081a 0x11ec34f4007896e 0xcc16e85f28067))) (q (q (w 0x85c0d082190c32 0x10ec20b891f02c6 0x184c003861f081a 0xdc15787d50d7e) (w 0x12dc0b880590b0e 0x106a019c01b06f2 0xe34019846702b6 0xcc43f882ad05d6)) (q (w 0x1643ea8005096e 0x664386400586f2 0xa7c17f823b08ce 0x1643ea8587000a) (w 0x1c1988379096e 0x48c25040058036 0x1afc30983d308f6 0x12dc00d80070c3e)))) (q (q (q (w 0x110431d403386f2 0x1c403980330be6 0x2c175838d018a 0x217c226843b05fe) (w 0xb4c00e815f0fca 0xf4c00282690b0e 0x1fc4198801b081a 0x1f92002c379096e)) (q (w 0xc4c18b858702be 0x3c416282ea803b 0xcc400280f707fe 0x12dc1bc87f1003a) (w 0x5b4225885e800b 0x60c386801d8332 0x1f52019c3310f1a 0xcc4232823b02be))) (q (q (w 0x1c400e845480e3 0xc4c0f880590ab2 0x1c002802f04d2 0x6c25b83790fe2) (w 0x16c04840058c2e 0x10342f94007895a 0x187c1128722803b 0x4c2f54007800e)) (q (w 0x1c1df83c10c3e 0xfdc3098261071e 0x6a419886bf01ee 0x1400e840d096e) (w 0x1e30b837905aa 0x4e30982030fb5 0x3dc1fb838f01f1 0x21c25b81a90662))))))) (q (q (q (q (q (q (w 0x1c30b8379000a 0x4e30b83790026 0x1c6200ec26105bd 0x7430f809b0446) (w 0x3dc1fb8261017e 0x184c25b81a90662 0xb5431d8379052a 0x1c30b80050026)) (q (w 0x714130875e8027 0x3dc2d787b2805f 0x10ec24f858680b7 0x171c06684910072) (w 0xa4c28e84d709d6 0xbac0e2822f00fe 0x184c02d86051176 0x3dc1c783c10766))) (q (q (w 0xcc41e186bf039e 0x11ec25b81a90fb6 0xde400382d50296 0x1e00286170026) (w 0x187c25683bf0785 0x185c0028013000e 0x1e1e580aa800b 0x184a009c2450c25)) (q (w 0x3f4174405b832e 0x7da038c3db017e 0x2b4309409b8286 0x2b609786128157) (w 0x184a062c2050c25 0x79c30940cd83d2 0x3ce11b861281e3 0x184a053c0a70c25)))) (q (q (q (w 0x77c309409f813e 0x2be057861281f3 0x184a091c1e10c25 0x8f4309412f8262) (w 0x4ce09986128263 0x4da0a9c1cd0419 0x73409d4137839a 0x56e0f186128277)) (q (w 0x184a0afc2530c25 0x93c30941718d32 0x73e2e58612832f 0x184a0efc7870c25) (w 0x1a2c30941e18ff2 0x79e400861283c7 0x184a0f4c6db0c25 0x211c30942039072))) (q (q (w 0x8364568612840b 0x184a10bc6d70c25 0x7943094237916e 0x8f643a861283cb) (w 0x542010c0210c25 0x12c3094151839a 0x39607286128097 0x184a119c2330c25)) (q (w 0x73400442459062 0x7360f586128013 0x6020f5c5310c25 0x3143ed424788d6) (w 0x97c0ca424f86fa 0x16840d280270086 0x50415981750582 0x2243a74027838a))))) (q (q (q (q (w 0x9c32181110c12 0x82431d86270282 0x1934206837d0fb6 0x9e127840d02a2) (w 0x2260e282231129 0xd7400f8187026d 0xf9200fc41d0832 0x227c48d41118282)) (q (w 0x4de130819f08da 0x5460a08261033d 0x3c20bac2250f6d 0x38a0afc15f0d92) (w 0x9ac16d40e3872a 0x29404c800a832b 0x82c49d419f86ea 0x6540e7801f080e))) (q (q (w 0xb5c01b8099014a 0x67c150837500ae 0x115c0ae8844806f 0x19c15084190e4a) (w 0xb4c19988830032 0x15e01b82a105ae 0x7a00cc0191105 0x1615082bf000a)) (q (w 0x9d422284ab08b9 0xaf41668315000a 0x161508057061e 0xdc00280091105) (w 0xd62002c2a106b2 0xc9c02240098542 0x1a0c441401f85d6 0x241e483b9003e)))) (q (q (q (w 0xc12022c2a1000a 0x241dc80450032 0xaa2002c2a1000a 0x2112004c01f0656) (w 0x1c9420c812308ae 0x12c00588830552 0x161508005048a 0x2fc46c827911dd)) (q (w 0x66343866907b6 0x1182002c3730009 0xf6c35c401f88a6 0x5f2022c6870cd2) (w 0x88c017404b8646 0x5600a81ac80af 0xdbc188827b03dd 0x1541df84b504fe))) (q (q (w 0x2660ec864280cf 0x296103827f00a9 0x190c01381d90121 0x252c03d40278002) (w 0x52430883b5004e 0x4fa013c0a500ce 0xa2033c36f095a 0xafc0334029817e)) (q (w 0x6b2033c055077e 0x1eb4247406b80d6 0x29621981fc80f7 0x1842091c0010bc5) (w 0xf4078414982d2 0x5760df8610807b 0x138a099c1330c21 0xb9c0d64169904a)))))) (q (q (q (q (q (w 0x656206861082fb 0x226c30d806b059d 0x1ec434419f8c32 0x53a03dc6ed0ce2) (w 0x220a7c19f0972 0x1942004c3b706ae 0x5542fc419f800a 0x41c2f240c98192)) (q (w 0x4242fc41558bae 0x6b20aac1550206 0x11440c641a58b82 0x6fe21b87d2831b) (w 0x320e7c2610555 0x82c308400d886a 0x12240e841ef88f2 0x942008603014a))) (q (q (w 0x1a6c2a782390c22 0x16343fe81a30ae2 0x10cc19b85610ada 0x1842012c28f035a) (w 0x70430840a5815a 0x68e0da8610815b 0x184202fc05f0c21 0x14c308406580ca)) (q (w 0x16602c861080a7 0x1842097c12f0c21 0x1743084147828e 0x6d6121861080bb) (w 0x18420b0c1610c21 0x58c308416782ce 0x4e60a5813882c7 0x18ea0a5c14b02a5)))) (q (q (q (w 0x54e31f8639006e 0x70600a822b087d 0xb608181ab0059 0x219c1f782ed0151) (w 0x15a42ba858902fa 0x10140088077010a 0x2fc431833702de 0x61c0b04011820e)) (q (w 0x113409e845f05f6 0x2162dc80a280ef 0x20c069800f03ad 0x28e03282d8801f) (w 0x16602e80590015 0x11e202ec1691109 0x12ac0f74169818a 0x5f6099823682df))) (q (q (w 0x61e13184510fd5 0xc40b980a50291 0x9c31d40a5828e 0x5ce09985be804f) (w 0x84a052c0a502c1 0x137c073847f0392 0x39e0d7851109e2 0x53202ac0550c3d)) (q (w 0x4cc0b1414d844a 0x72608e86148357 0x5ae0ea816b03ad 0x8420e8c07b0b99) (w 0xe7c32040b38166 0x43c23c41d78c7a 0x75c31d41fd8972 0x134369800c83af))))) (q (q (q (q (w 0x87c1168506840f 0x8940a688e48413 0x88c18d414d84c2 0x84608786148417) (w 0x84e0b0831f0291 0x192a0fdc2bf03f5 0x53c30a422b8eda 0x174234872a845b)) (q (w 0x1a6c04a860c80bb 0x149c110821b0446 0x9840a088850e42 0x1bc05d421b838a) (w 0x3d4120800f084e 0x19c423d81c503ea 0x1d1c05e400f906e 0x142c05d84c90a52))) (q (q (w 0x642de85150482 0x11ec0e2808300ea 0xc2c132826707b6 0x1be12c830a8033) (w 0x19c403a824101cd 0x148c0fc818f0dda 0xa94130876f03fe 0x11ec11281c5017e)) (q (w 0x19a412481d480eb 0x34c27384e50dda 0xa6c06e82ee8107 0x94415c86690b12) (w 0x35433284e509da 0x10dc0a0805c8177 0xb2a02ec1c50566 0x1241598437037e)))) (q (q (q (w 0x1ca425040498646 0x5fc29280e0817b 0x25441282f681ab 0x42429d804a812b) (w 0x13240c884a681bb 0x1e401584830d0e 0x69c29a812b0252 0xb1c02b812d0112)) (q (w 0x71408082230416 0x23f445a402b84c2 0x91c359405787b6 0x190203cc101074e) (w 0x1952044c5fd029e 0x26201bc5fd006e 0x53c31c40e1835a 0x8b449440e78bea))) (q (q (w 0x17b207ac1c50116 0x4a630a8109829e 0x741ef810300e9 0x59203ac0bf1216) (w 0x40e0e281410f12 0x58a041c0bf0105 0x15d409e84d7120e 0x186c1ed88ef0eca)) (q (w 0xe402385db015a 0x199201cc2b30106 0x182c023810507b6 0x41405d40838bb2) (w 0x18f42ef83db008e 0x11c0bb861e808f 0xacc05f807f0106 0x9340878112808f)))))))) (q (q (q (q (q (q (q (w 0x2b430f85ff0c2a 0xe4023c07f008e 0x20e25587968073 0x2ee31d838103f9) (w 0x11c12c80bf0cdd 0x43c143828101ee 0x20c01c821902ba 0x3f426b816a8073)) (q (w 0xa40a185750cfe 0x2fc023876506d6 0x18f41ed82b3038a 0xafc05d80830072) (w 0xc9419d40298196 0xe61ed8669008a 0x75430282190e05 0x1812022c1c50496))) (q (q (w 0x114039807f0dd2 0x22ec01c84e50a2a 0x18f4320863b108a 0xa400d86390c46) (w 0x84413f40298106 0xa6014861f004e 0x7e407f82590515 0xa0403787a2808b)) (q (w 0x11e10c822f050e 0x11c02280190c35 0x3a00cc10f02ba 0x139428a852b0ba6) (w 0xe42ba856d0e8e 0xacc3d080bf11de 0x11ec00c863d07b6 0x18ec1088844801f)))) (q (q (q (w 0xa4007801b0c72 0xdbc30c400f8eea 0x3e007861503fa 0x21c0d680470089) (w 0x3c30a815d021e 0x12e410a863c8033 0x3e0078019096e 0x14ac2ea80a10c35)) (q (w 0x3c15285290e8e 0x51c09d81628033 0x164005816d0346 0x140038035013a) (w 0xa603d8522800f 0xd611282a508f6 0x238c1e180f701a1 0x223c09f821900e6))) (q (q (w 0xdbc1df884f0932 0x2fc00c86190c3e 0xd61b78034808b 0x640228619001e) (w 0x6b413780748033 0x8942214045801e 0x11400c4047835a 0x187c05f801c8033)) (q (w 0x7600780190956 0x187c00e80fb00e9 0x3e00c84ab001e 0x1431f401983b2) (w 0x2fc10a803b0c76 0x3c00c801b0c72 0x52c3f8863c803b 0x7400c801b0c72))))) (q (q (q (q (w 0x46c00ec00f0196 0x9fc42286448077 0x1fc432140458956 0x6b430f80450316) (w 0x1914027819e808b 0x6401d8045006a 0x3c00e826d0296 0x2cc11540358196)) (q (w 0x11c321404f8c96 0x11401a804f0fe2 0x9b40a580190076 0x3e00780cb003a) (w 0xf8422782b70179 0x760bd84788033 0x1cca01ac37703dd 0xee0e281d5051a))) (q (q (w 0x198406080c30a2a 0x1e41128261019e 0x11e00782b307b6 0x33a027c00f0251) (w 0x187a02cc0351252 0x13c02c84ab008e 0x3c2f640478c32 0x13c0ac804680b3)) (q (w 0x89423d81d0808f 0x142fd406f9132 0xdc32440758bea 0x17aa01bc07502de) (w 0x12ac2fa802b000e 0x13c30f800f02de 0x13a003c00f006e 0x1a4c1ed800700de)))) (q (q (q (w 0x1e30c8047001e 0x17f4255814b08f1 0x32015c01b001e 0x2240a9804d0fbe) (w 0xde007801b0106 0x1f8424c83cb0c19 0x14d4105803b0432 0x304291866d0dda)) (q (w 0x1b94067871d0572 0x1c0a0800f038a 0xf2c10d403b8956 0x2334103800d04e2) (w 0xdc255803b0806 0x1c00786930056 0x17ca01bc61f008e 0xa4201dc00f0222))) (q (q (w 0x8240d88095007e 0x1340bc8157043e 0x3540068125086a 0x54c0a088cd117e) (w 0xdc088801b0076 0x1e30c8007008e 0x186c006c1950bd9 0x12dc1004037801e)) (q (w 0x187c01fc0670077 0xbcc0ba40478c36 0x98438d805d071e 0x3d40a08225038a) (w 0xdc023836f096e 0xba01bc0070c36 0x223c471807301ee 0x12dc00783bf00c6)))))) (q (q (q (q (q (w 0x113403d87e2805f 0x187c0c1822508f6 0xcc413081f1005e 0x6542fa85f3000a) (w 0x3c30d836f096e 0x35c2cc402f8036 0x187c022802b01d2 0xae017861b06de)) (q (w 0xdbc23d80290e39 0x504112861b038a 0x1c015804f005e 0x52003c619006e) (w 0x13c00381ad011a 0xea404940158c36 0x53404b807d011e 0x1640ca81c50206))) (q (q (w 0x13c19b8019002a 0x3c00381ad08f6 0xb4c15482bc800f 0x56013864e801f) (w 0x4d2013c1ad0c85 0x66422a40298746 0xbe08680608057 0x16a01bc00702f9)) (q (w 0x187c023c0070956 0xc40f480cc809b 0x4cc0ae81610292 0x51c02981aa8063) (w 0x782027c0070346 0x1342f64053800e 0x6d4255801c809b 0x4cc3924059800e)))) (q (q (q (w 0x16430f405b800e 0x17608d864480b3 0x74c30a806183b2 0xec00284ab003a) (w 0x187c0268059000e 0xc60038030803b 0xee003809f0199 0xa026c1f30e3d)) (q (w 0x11641094003800e 0x33420d80ab04ae 0x4cc0da81e508f2 0x166003801d090e) (w 0x79413e80f30149 0x18e00381b508f2 0x175c027c04f032d 0xf6c02b80dd0bd6))) (q (q (w 0x39401d800b04c2 0x6d409981cd0432 0x186c01b805b0bea 0x9b402c800706de) (w 0x324027815480af 0x4cc01d800b006e 0x13e00381b501ca 0x98402e82b30099)) (q (w 0x68c052404d817e 0x1be00381970262 0x15c10c805b0099 0x4cc0e6836f009e) (w 0x1c0da826d00b2 0x31408680ee809b 0x2ac00381590bea 0x1c058834301d6))))) (q (q (q (q (w 0x5640e18606809f 0xf040f5404f809e 0x5a42f64057800e 0x1c027861b096e) (w 0x1402b805c80b7 0x134002805b03b2 0x1b144524057803a 0x50430387ed03ee)) (q (w 0x15c02ec0bf03b2 0x74026848700b6 0x186a02bc00504c2 0xdbc030869302b2) (w 0x1341a1800500ae 0x11c423982b4809b 0x15e15981410116 0xdc0da80310be5))) (q (q (w 0x5c1644037800e 0x152427d804302ae 0x15b40768388802f 0x42c171833d1226) (w 0xa41f383eb063a 0x5c14884cb09ea 0x6fc22785bd0afe 0x11ec1ed842b0092)) (q (w 0x30c21b81410566 0xdc21b80570182 0x13400e800501ce 0xa60e985f2802f) (w 0x1bc01c87af0c09 0x16400581cd07b6 0x6d4018803b01ca 0x2fc026801d0266)))) (q (q (q (w 0x83a00ec007002e 0x1400e803783b2 0x16200bc017009a 0x4cc01d800b00c6) (w 0x2e00381b501ca 0xc4005836f0c79 0xa2005c007036a 0xdbc25b87db02d2)) (q (w 0x2c0ec80070c36 0x13400b8005041e 0x3f41d3811e800b 0x6b41cf81c08017) (w 0x760028618802f 0xa6338851f0835 0x248404283210fa1 0x16042e6873b052e))) (q (q (w 0x8a41eb80290a6e 0x41c3d98261043a 0xa6003847b0266 0x8e30f80050045) (w 0x74018c0170251 0x1ac00b80e68077 0x1408d863a8087 0xec0d682bf0036)) (q (w 0xe7c01440238046 0x4600e8011003a 0x7615f801b0c2a 0x99c2de80c70909) (w 0xf6c18580390ec6 0xa600380bf08f6 0x7601d801d0045 0x1c0e984b90231))))))) (q (q (q (q (q (q (w 0x141f180cb0c2a 0xec00e80230022 0x7600380cc8023 0x74a011c00701e1) (w 0x1c055403b800e 0x13600380f88093 0x56a02bc007015d 0x1c0b84059800e)) (q (w 0x186003863080b7 0x78a031c00703bd 0x1c0f3406b800e 0x1ce003820280df) (w 0x83203ac0070409 0x1c10b4079800e 0x1f6003823680f7 0x8203fc0070479))) (q (q (w 0x1c1194021800e 0x21600383028107 0x7aa043c00703d1 0x1c12a4089800e) (w 0x23600380c48117 0x29a047c0070d91 0x1c0094093800e 0x256003815e8027)) (q (w 0x4ca04bc0070369 0x1c01e409d800e 0x27e003812e807b 0x186a003c00702e5) (w 0x2343ed40118022 0x2862f6801106fa 0x1e00280070c9d 0x36413081a1105d)))) (q (q (q (w 0x3ec00381d90c86 0x1ec0ed80bf0002 0x1fc2000c0050c3e 0x6940e34007812e) (w 0xae429189470d5e 0x1ee05f819303ee 0x27400280970041 0x2760088021800e)) (q (w 0x6a423280f70339 0x22643f583d3089a 0x2fc0fb852b0baa 0xcc413084b70282) (w 0x640a0807a814b 0x4405280008033 0x6203dc09d0142 0x100c04c833703b2))) (q (q (w 0x11ec13080a1000a 0x44000809d00f6 0x76400d40018142 0x4400086150042) (w 0x4c01140018142 0x4609b8014800b 0x4e02b809f0039 0x1dda00ac0010c39)) (q (w 0x1240024019873e 0x41c1308018800b 0x431f864d0caa 0x860a081368033) (w 0x58202bc09711fd 0x1e2c141806f00b2 0x175c24c80ad01b6 0xfb4025838f0632))))) (q (q (q (q (w 0x324330857f07d6 0xd413086930026 0xf6c255861500ae 0x187c00080970116) (w 0x46c3204035835a 0xd408d861480b3 0x59c0378498806b 0x17c1c783190f16)) (q (w 0x48c1f583ed015a 0x15fc0ed804b0202 0x1a4c2fb8661012a 0x1ef402b811b04c2) (w 0xf6c01a861f0c76 0x7a01ac1ad012e 0x68c37580b9064e 0x1cc0448063103e))) (q (q (w 0x7e00080130092 0x12e1d380850bd5 0x1e4051827511f5 0x16e000809300b6) (w 0xfa202fc3610bd5 0x17c041805b023a 0x17342e986710b0a 0x12c00983db1132)) (q (w 0x404b8487003e 0xddc03485fa8027 0x41ed88990026 0x7c0e482a28027) (w 0x24c0118219010a 0x25c00985f306ee 0x230a009c035090e 0x1c40408231089e)))) (q (q (q (w 0x218c33a83a70546 0x11ec1ed878f0c0a 0x4153863f017e 0x25c1b9801e8097) (w 0x7b40ee8474803f 0x174c3be80410cba 0x15c43a3858d0a9e 0x62447781450ada)) (q (w 0x18e421982b311a6 0x18fc200804b003e 0xf6c00980bf054e 0x401a847b090e) (w 0x2d446a82f88027 0x23c00e8079013e 0x17da00ec00100ca 0x5c304401f802e))) (q (q (w 0x25c1bf801c802f 0x6dc279806c803b 0x1f441b582e3043a 0xacc4898051089e) (w 0x190c32684330856 0x7c00b801d0086 0x19c42b7858505e2 0x6042e685cf0ba6)) (q (w 0x423d83db1132 0x74018863a803b 0xc240f68028803b 0x197c075856d0a5a) (w 0x75c200804b066e 0x2fc15380190c76 0x7423d848707b6 0x1622009c0350026)))))) (q (q (q (q (q (w 0x1cfc1f5846d0ee2 0x1144227822701c6 0x10d40108827025a 0x6608082610282) (w 0x76255808d1089 0x8600085fb0c8e 0x126200ec01d0bd5 0x12ac183804d0012)) (q (w 0x17d2004c001010e 0x6400e4029808e 0xafc1b9802100a6 0x564014401987b6) (w 0x66009861f0032 0x73c1c784ab0dc1 0x6405f819b00b2 0x23401140198c2a))) (q (q (w 0x6140358138803b 0x24c1b9807d003a 0xc24494801d8002 0x6400983db04c2) (w 0xa9c00c8013009e 0x37c17140218032 0x1d1c09081271226 0x16742a4858b11a6)) (q (w 0xf6c0dc81bf0282 0x113c15984350802 0x10d400e86390856 0xbd200ec0010c7e) (w 0xc17580d3064e 0xa740de84e509f6 0x72c15780eb0092 0x50402580390366)))) (q (q (q (w 0xd0c1b980bf0376 0x18fc21a840108f6 0xe000801d0be6 0x17cc00181d90c71) (w 0x4c00c8021003a 0xdfc047802e8007 0x2c400f8017011a 0x11ec1ed8181057e)) (q (w 0x4e009800300aa 0xa9c00980430c31 0xe30a800300aa 0xec03f83530079) (w 0x6c0ec81fd0c3e 0x1dc42c40138212 0x38402b861e802f 0xafc0a780130702))) (q (q (w 0x4e001801b0212 0x430682b30015 0x10cc00b88d28017 0x2c00082b30802) (w 0xf6c25c815d000a 0x6c0ec84870076 0x7f2002c109017e 0x4c002838103b2)) (q (w 0x42400d82bf029e 0x11e2001c61b0006 0x10f448b4005812e 0x7dc21487ea8017) (w 0x4e336868703e6 0x9cc289802d035d 0x144170823f0a12 0x14d42de855f0b16))))) (q (q (q (q (w 0x54200818d0026 0xcdc23d8261017e 0x5e48583df07c2 0x6621184210325) (w 0x17543bc852b0135 0x2c00c8921046a 0x100400985bd00a2 0x5423d8261017e)) (q (w 0x2e00b890b066e 0x1abc495834f0151 0x5040e581f70a46 0x2fc20084350376) (w 0x340014013866e 0x187c0338044801b 0x5e000809707c6 0x1862005c00b0c31))) (q (q (w 0x2fc005820f004a 0x141b78007002a 0xc00b800d096e 0xdbc004888e800b) (w 0x11ec2268150800f 0x7c4003861f0306 0x12dc00a8331086a 0x1e00080050006)) (q (w 0x1c7444c81870f9d 0x174423d877d022e 0x14f4295858d0ce2 0x167c2cb869b0c3e) (w 0x6e40a08261007e 0x1c30b84390802 0x1e0028003002a 0x544007844d0475)))) (q (q (q (w 0x10d4019847b05ca 0x2340308091035a 0x543f883790662 0x40028003096e) (w 0x2e00080668013 0x1c743be87cf1131 0x163433885d1022e 0x165c34d853d0a56)) (q (w 0x6e40a0818d0b3e 0x5423d84390802 0x14004861704c2 0x2430b800b0c3e) (w 0x260948003000e 0x98407d88210f85 0x10d40a08011017e 0x187c0d6807503b6))) (q (q (w 0x1c0048005002a 0x217a006c0030662 0x3c17f823b0056 0x34243803305ca) (w 0xc25b83790662 0x9a000c001000e 0x4a005c61f0016 0xf4c1ef85e1022a)) (q (w 0x190c02e890b016e 0x121c0028003096e 0x98405f801508f6 0x2c004800503b2) (w 0x600180070002 0x24002803703f6 0x2 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h79 h116 h120 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u124 := (R (R (R Z3978 u15 15) u60 60) u79 79)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u27 := (R (R (R Z3965 u15 15) u79 79) u91 91)
  have u43 := (R (R (R Z3971 u15 15) u79 79) u107 107)
  have u51 := (R (R (R Z3974 u15 15) u79 79) u115 115)
  have u63 := (R (R (R Z3980 u15 15) u79 79) u127 127)
  have good : Claims4 f s2676202 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1434,(R u57 (R u51 Z2490 51) 57),Z3943⟩,⟨Z472,Z1654,(R u63 (R u57 Z3117 57) 63),Z472⟩,⟨Z793,(R u101 Z1939 101),Z3515,Z793⟩,⟨(R u85 Z1104 85),(R Z2271 u107 107),Z3759,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1511,(R u51 Z2600 51),Z4017⟩,⟨Z497,Z1752,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z497⟩,⟨Z894,Z2026,Z3572,Z894⟩,⟨Z1182,Z2342,Z3810,Z1182⟩⟩,⟨⟨Z156,Z1536,(R (R Z2776 u53 53) u56 56),Z4077⟩,⟨(R u43 (R u27 Z528 27) 43),Z1822,Z3318,(R u43 (R u27 Z528 27) 43)⟩,⟨(R u51 (R u27 Z945 27) 51),(R u57 Z2083 57),Z3632,(R u51 (R u27 Z945 27) 51)⟩,⟨(R u120 Z1227 120),Z2368,Z3875,(R u120 Z1227 120)⟩⟩,⟨⟨Z185,(R u63 (R u27 Z1560 27) 63),(R u120 (R Z2908 u116 116) 120),Z185⟩,⟨Z615,(R u37 Z1879 37),Z3412,Z615⟩,⟨(R Z1037 u116 116),(R Z2169 u122 122),Z3708,(R Z1037 u116 116)⟩,⟨Z1328,(R u63 (R u43 Z2399 43) 63),Z3906,Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u124 Z1439 124),Z2553,Z3950⟩,⟨Z476,Z1712,Z3166,Z476⟩,⟨Z797,(R u37 Z1969 37),Z3522,Z797⟩,⟨(R u85 Z1111 85),Z2299,Z3764,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1515,(R u51 Z2613 51),Z4025⟩,⟨Z502,(R Z1760 u97 97),(R u63 (R Z3237 u59 59) 63),Z502⟩,⟨Z901,Z2048,Z3578,Z901⟩,⟨Z1194,Z2346,Z3830,Z1194⟩⟩,⟨⟨Z160,Z1540,(R u120 Z2794 120),Z4112⟩,⟨(R (R (R Z564 u79 79) u91 91) u107 107),(R Z1842 u44 44),Z3325,(R (R (R Z564 u79 79) u91 91) u107 107)⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),(R (R Z2140 u44 44) u58 58),Z3652,(R (R (R Z988 u81 81) u91 91) u115 115)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2373,Z3880,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z1602 u79 79) u91 91) u127 127),(R u57 Z2923 57),(R u1 Z408 1)⟩,⟨(R (R Z642 u5 5) u15 15),(R u101 Z1895 101),Z3434,(R (R Z642 u5 5) u15 15)⟩,⟨(R Z1041 u116 116),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3715,(R Z1041 u116 116)⟩,⟨(R (R Z1338 u89 89) u122 122),(R Z2457 u44 44),Z3916,(R (R Z1338 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1452 21),(R Z2563 u58 58),(R (R Z3963 u15 15) u79 79)⟩,⟨Z480,Z1727,(R Z3183 u58 58),Z480⟩,⟨Z816,(R u101 Z1986 101),Z3546,Z816⟩,⟨(R u21 Z1142 21),Z2330,Z3782,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1520,(R (R u51 Z2619 51) u59 59),Z4039⟩,⟨Z506,(R u43 Z1770 43),(R u120 Z3304 120),Z506⟩,⟨Z923,(R u120 Z2054 120),Z3602,Z923⟩,⟨(R Z1206 u56 56),Z2353,Z3840,(R Z1206 u56 56)⟩⟩,⟨⟨Z164,Z1544,(R u63 (R u51 Z2824 51) 63),Z4133⟩,⟨(R (R Z588 u28 28) u44 44),Z1862,Z3333,(R (R Z588 u28 28) u44 44)⟩,⟨Z993,Z2154,Z3658,Z993⟩,⟨Z1296,Z2379,Z3884,Z1296⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z1620,(R u57 Z2927 57),(R (R Z455 u89 89) u105 105)⟩,⟨Z701,(R u37 Z1908 37),Z3443,Z701⟩,⟨(R u85 Z1066 85),Z2262,Z3721,(R u85 Z1066 85)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z2465,Z3923,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1500,(R (R (R Z2588 u113 113) u116 116) u122 122),(R (R Z3970 u15 15) u79 79)⟩,⟨Z489,(R Z1734 u33 33),(R (R Z3207 u122 122) u125 125),Z489⟩,⟨Z822,Z2011,Z3566,Z822⟩,⟨(R u85 Z1159 85),Z2336,Z3787,(R u85 Z1159 85)⟩⟩,⟨⟨Z141,Z1529,Z2663,Z4067⟩,⟨(R u43 Z516 43),(R u51 (R u43 Z1785 43) 51),(R u124 (R u120 Z3308 120) 124),(R u43 Z516 43)⟩,⟨(R Z932 u81 81),(R u57 Z2070 57),Z3616,(R Z932 u81 81)⟩,⟨Z1219,Z2362,Z3866,Z1219⟩⟩,⟨⟨Z177,Z1553,(R u120 Z2900 120),Z177⟩,⟨Z604,(R Z1869 u116 116),Z3341,Z604⟩,⟨(R Z1014 u28 28),(R (R Z2164 u105 105) u122 122),Z3668,(R Z1014 u28 28)⟩,⟨(R Z1313 u58 58),(R u43 Z2387 43),Z3896,(R Z1313 u58 58)⟩⟩,⟨⟨Z465,(R (R Z1632 u28 28) u64 64),(R u124 (R (R Z3104 u116 116) u122 122) 124),Z465⟩,⟨Z788,(R u101 Z1932 101),Z3495,Z788⟩,⟨(R u21 Z1080 21),(R u124 Z2266 124),Z3742,(R u21 Z1080 21)⟩,⟨(R (R u27 Z1367 27) u59 59),Z2484,Z3931,(R (R u27 Z1367 27) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u124 Z1435 124),Z2541,Z3944⟩,⟨Z473,Z1655,(R u63 (R u57 Z3118 57) 63),Z473⟩,⟨Z794,(R u37 Z1959 37),Z3517,Z794⟩,⟨(R u85 Z1106 85),Z2276,Z3760,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1512,(R u51 Z2601 51),Z4019⟩,⟨Z498,Z1753,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z498⟩,⟨Z897,Z2029,Z3574,Z897⟩,⟨Z1187,Z2343,Z3813,Z1187⟩⟩,⟨⟨Z157,Z1537,(R (R Z2777 u53 53) u56 56),Z4103⟩,⟨(R u43 (R u27 Z532 27) 43),Z1831,Z3321,(R u43 (R u27 Z532 27) 43)⟩,⟨(R u51 (R u27 Z954 27) 51),Z2117,Z3635,(R u51 (R u27 Z954 27) 51)⟩,⟨(R u120 Z1228 120),Z2369,Z3876,(R u120 Z1228 120)⟩⟩,⟨⟨Z186,(R u63 Z1562 63),(R u120 Z2909 120),Z186⟩,⟨Z616,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3417,Z616⟩,⟨(R Z1038 u116 116),(R u43 Z2188 43),Z3710,(R Z1038 u116 116)⟩,⟨Z1331,Z2435,Z3907,Z1331⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u124 Z1440 124),Z2557,Z3952⟩,⟨Z477,Z1723,(R (R Z3179 u58 58) u64 64),Z477⟩,⟨(R Z798 u15 15),(R u37 Z1970 37),Z3524,(R Z798 u15 15)⟩,⟨(R u21 Z1130 21),(R u101 Z2304 101),Z3775,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1516,(R (R u51 Z2615 51) u59 59),Z4026⟩,⟨Z503,(R Z1761 u97 97),(R u124 (R u120 Z3301 120) 124),Z503⟩,⟨Z903,(R u120 Z2049 120),Z3579,Z903⟩,⟨Z1196,Z2347,Z3833,Z1196⟩⟩,⟨⟨Z161,Z1541,(R Z2804 u117 117),Z4115⟩,⟨Z565,(R Z1843 u44 44),Z3327,Z565⟩,⟨Z989,(R (R Z2141 u44 44) u58 58),Z3653,Z989⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2374,Z3881,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z1604 u79 79) u91 91) u127 127),(R u57 Z2924 57),(R u1 Z411 1)⟩,⟨Z671,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3437,Z671⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3716,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1340 u122 122),(R (R Z2458 u44 44) u64 64),Z3918,(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1470,(R Z2565 u58 58),(R (R Z3964 u15 15) u79 79)⟩,⟨Z481,Z1728,(R (R Z3184 u58 58) u64 64),Z481⟩,⟨Z817,(R u101 Z1995 101),Z3550,Z817⟩,⟨(R u21 Z1144 21),Z2332,Z3783,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1521,(R u51 Z2650 51),Z4041⟩,⟨Z507,(R u51 (R u43 Z1773 43) 51),(R u120 Z3305 120),Z507⟩,⟨Z924,(R u120 Z2056 120),Z3613,Z924⟩,⟨Z1213,Z2356,Z3841,Z1213⟩⟩,⟨⟨Z173,Z1545,(R u120 Z2842 120),Z4139⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1865 u116 116),Z3335,(R (R Z589 u28 28) u44 44)⟩,⟨Z995,Z2156,Z3661,Z995⟩,⟨(R (R Z1310 u28 28) u58 58),Z2382,Z3885,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z459,(R (R Z1628 u28 28) u64 64),(R u57 Z2928 57),Z459⟩,⟨Z709,(R u37 Z1910 37),Z3449,Z709⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u124 Z2263 124),Z3722,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z2474,Z3925,(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1501,(R (R (R Z2589 u113 113) u116 116) u122 122),(R (R Z3972 u15 15) u79 79)⟩,⟨Z491,(R Z1735 u33 33),(R Z3210 u122 122),Z491⟩,⟨(R Z824 u79 79),Z2016,Z3568,(R Z824 u79 79)⟩,⟨(R u85 Z1166 85),Z2339,Z3789,(R u85 Z1166 85)⟩⟩,⟨⟨Z149,Z1530,Z2753,Z4068⟩,⟨(R u27 Z520 27),Z1798,(R u124 Z3309 124),(R u27 Z520 27)⟩,⟨(R Z934 u81 81),(R u57 Z2074 57),Z3618,(R Z934 u81 81)⟩,⟨(R u120 Z1221 120),Z2365,Z3868,(R u120 Z1221 120)⟩⟩,⟨⟨Z181,(R u27 Z1554 27),(R u120 Z2905 120),Z181⟩,⟨Z606,(R Z1870 u116 116),Z3351,Z606⟩,⟨Z1026,(R (R Z2166 u105 105) u122 122),Z3670,Z1026⟩,⟨(R (R Z1314 u28 28) u58 58),(R u63 (R u43 Z2388 43) 63),(R (R Z3897 u15 15) u79 79),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z466,Z1644,(R u63 (R u57 Z3106 57) 63),Z466⟩,⟨Z789,(R u101 Z1934 101),Z3508,Z789⟩,⟨(R u21 Z1081 21),Z2267,Z3746,(R u21 Z1081 21)⟩,⟨Z1431,Z2485,Z3932,Z1431⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z1436 124),Z2547,Z3946⟩,⟨Z474,Z1657,(R u57 Z3124 57),Z474⟩,⟨Z795,(R u37 Z1960 37),Z3519,Z795⟩,⟨(R u85 Z1107 85),(R u37 Z2278 37),Z3762,(R u85 Z1107 85)⟩⟩,⟨⟨Z88,Z1513,(R u51 Z2604 51),Z4022⟩,⟨Z500,Z1754,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z500⟩,⟨Z898,(R Z2034 u56 56),Z3575,Z898⟩,⟨Z1188,Z2344,Z3816,Z1188⟩⟩,⟨⟨Z158,Z1538,(R u120 Z2790 120),Z4105⟩,⟨(R (R (R Z561 u79 79) u91 91) u107 107),Z1834,Z3322,(R (R (R Z561 u79 79) u91 91) u107 107)⟩,⟨(R u51 (R u27 Z956 27) 51),Z2135,Z3637,(R u51 (R u27 Z956 27) 51)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2370,Z3878,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z187,(R u63 (R u27 Z1566 27) 63),(R u120 (R Z2910 u116 116) 120),Z187⟩,⟨Z617,(R u101 Z1889 101),Z3432,Z617⟩,⟨(R Z1039 u116 116),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3712,(R Z1039 u116 116)⟩,⟨(R (R Z1336 u89 89) u122 122),Z2439,Z3909,(R (R Z1336 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1441 u91 91),Z2560,Z3953⟩,⟨Z478,Z1724,(R (R Z3180 u58 58) u64 64),Z478⟩,⟨Z814,(R u37 Z1972 37),Z3525,Z814⟩,⟨(R u21 Z1131 21),(R u101 Z2317 101),Z3776,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1518,(R (R u51 Z2616 51) u59 59),Z4035⟩,⟨Z504,(R Z1763 u97 97),(R u124 Z3302 124),Z504⟩,⟨(R Z906 u17 17),(R u120 Z2051 120),Z3591,(R Z906 u17 17)⟩,⟨Z1199,Z2348,Z3835,Z1199⟩⟩,⟨⟨Z162,Z1542,Z2806,Z4116⟩,⟨(R Z586 u28 28),Z1851,Z3328,(R Z586 u28 28)⟩,⟨Z990,(R Z2142 u58 58),Z3654,Z990⟩,⟨Z1288,Z2375,Z3882,Z1288⟩⟩,⟨⟨(R u1 Z417 1),Z1606,(R u57 Z2925 57),(R u1 Z417 1)⟩,⟨Z674,(R u37 Z1906 37),Z3439,Z674⟩,⟨(R u85 Z1060 85),Z2260,Z3718,(R u85 Z1060 85)⟩,⟨(R u27 Z1352 27),(R (R Z2460 u44 44) u64 64),(R (R Z3919 u15 15) u79 79),(R u27 Z1352 27)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1475 85),(R Z2567 u58 58),(R (R Z3966 u15 15) u79 79)⟩,⟨Z484,Z1729,(R (R Z3205 u122 122) u125 125),Z484⟩,⟨Z818,(R u101 Z1996 101),Z3563,Z818⟩,⟨(R u85 Z1156 85),Z2333,Z3784,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1524,(R u51 Z2651 51),Z4042⟩,⟨Z512,(R u43 Z1774 43),Z3306,Z512⟩,⟨Z929,(R u120 Z2057 120),Z3614,Z929⟩,⟨(R u120 Z1215 120),Z2358,Z3854,(R u120 Z1215 120)⟩⟩,⟨⟨Z175,Z1546,(R (R (R Z2858 u115 115) u117 117) u127 127),Z4146⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1867 u116 116),Z3337,(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1011 u28 28),Z2158,Z3665,(R Z1011 u28 28)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u43 Z2383 43),Z3886,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z462,(R (R Z1629 u28 28) u64 64),(R (R (R u57 Z2929 57) u58 58) u59 59),Z462⟩,⟨Z710,(R u37 Z1911 37),Z3471,Z710⟩,⟨(R u21 Z1077 21),Z2264,Z3724,(R u21 Z1077 21)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z2481,Z3928,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1504,(R (R (R Z2591 u113 113) u116 116) u122 122),(R (R Z3973 u15 15) u79 79)⟩,⟨Z492,Z1749,(R u63 Z3227 63),Z492⟩,⟨(R Z825 u79 79),Z2022,Z3569,(R Z825 u79 79)⟩,⟨(R u85 Z1168 85),Z2340,Z3791,(R u85 Z1168 85)⟩⟩,⟨⟨Z151,Z1532,Z2770,Z4070⟩,⟨(R u43 Z521 43),(R (R (R Z1817 u97 97) u107 107) u115 115),(R u120 Z3310 120),(R u43 Z521 43)⟩,⟨Z936,(R u57 (R u43 Z2076 43) 57),Z3619,Z936⟩,⟨(R u120 Z1223 120),Z2366,Z3873,(R u120 Z1223 120)⟩⟩,⟨⟨Z183,(R u63 Z1557 63),(R u120 (R Z2906 u116 116) 120),Z183⟩,⟨Z612,(R u37 Z1873 37),Z3359,Z612⟩,⟨Z1029,(R (R Z2167 u105 105) u122 122),Z3696,Z1029⟩,⟨Z1325,(R u63 Z2390 63),Z3901,Z1325⟩⟩,⟨⟨Z469,Z1647,(R u57 Z3111 57),Z469⟩,⟨Z790,(R u101 Z1936 101),Z3509,Z790⟩,⟨(R u21 Z1083 21),(R u124 Z2268 124),Z3756,(R u21 Z1083 21)⟩,⟨Z1432,Z2486,Z3938,Z1432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z1438 124),Z2548,Z3949⟩,⟨Z475,Z1658,Z3158,Z475⟩,⟨Z796,(R u37 Z1961 37),Z3521,Z796⟩,⟨(R u85 Z1109 85),(R u37 Z2287 37),Z3763,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1514,(R u51 Z2607 51),Z4023⟩,⟨Z501,Z1758,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z501⟩,⟨Z899,(R u120 Z2043 120),Z3577,Z899⟩,⟨Z1193,Z2345,Z3823,Z1193⟩⟩,⟨⟨Z159,Z1539,(R u120 Z2793 120),Z4106⟩,⟨(R (R (R Z563 u79 79) u91 91) u107 107),(R Z1839 u44 44),Z3323,(R (R (R Z563 u79 79) u91 91) u107 107)⟩,⟨Z968,(R (R Z2138 u44 44) u58 58),Z3639,Z968⟩,⟨(R u57 Z1245 57),Z2371,Z3879,(R u57 Z1245 57)⟩⟩,⟨⟨Z188,(R u63 (R u27 Z1571 27) 63),(R u120 (R Z2911 u116 116) 120),Z188⟩,⟨(R (R Z640 u5 5) u15 15),(R u101 Z1891 101),Z3433,(R (R Z640 u5 5) u15 15)⟩,⟨(R Z1040 u116 116),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3713,(R Z1040 u116 116)⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R Z2456 u44 44) u64 64),Z3910,(R (R Z1337 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1449 21),(R Z2562 u58 58),Z3959⟩,⟨Z479,Z1726,(R (R Z3181 u58 58) u64 64),Z479⟩,⟨Z815,(R u101 Z1985 101),Z3545,Z815⟩,⟨(R u21 Z1133 21),Z2329,Z3780,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1519,(R (R u51 Z2618 51) u59 59),Z4038⟩,⟨Z505,Z1765,(R u124 Z3303 124),Z505⟩,⟨Z920,(R u120 Z2053 120),Z3598,Z920⟩,⟨(R Z1205 u56 56),Z2349,Z3837,(R Z1205 u56 56)⟩⟩,⟨⟨Z163,Z1543,(R u63 (R u51 Z2823 51) 63),Z4122⟩,⟨(R Z587 u44 44),Z1855,Z3331,(R Z587 u44 44)⟩,⟨Z992,(R (R Z2143 u44 44) u58 58),Z3656,Z992⟩,⟨Z1294,Z2377,Z3883,Z1294⟩⟩,⟨⟨Z429,Z1609,(R u57 Z2926 57),Z429⟩,⟨Z683,(R u37 Z1907 37),Z3441,Z683⟩,⟨(R u85 Z1062 85),(R u124 Z2261 124),Z3719,(R u85 Z1062 85)⟩,⟨(R u27 Z1355 27),(R (R Z2461 u44 44) u64 64),Z3922,(R u27 Z1355 27)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1496 u89 89) u125 125),Z2586,(R (R Z3969 u15 15) u79 79)⟩,⟨Z488,Z1732,(R (R Z3206 u122 122) u125 125),Z488⟩,⟨Z819,(R u101 Z1998 101),Z3564,Z819⟩,⟨(R u85 Z1157 85),Z2335,Z3786,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1527,(R u51 Z2657 51),Z4048⟩,⟨(R u27 Z515 27),(R u51 (R u43 Z1782 43) 51),(R u124 (R u120 Z3307 120) 124),(R u27 Z515 27)⟩,⟨(R Z930 u81 81),(R u57 (R u43 Z2067 43) 57),Z3615,(R Z930 u81 81)⟩,⟨(R u120 Z1217 120),Z2361,Z3861,(R u120 Z1217 120)⟩⟩,⟨⟨Z176,Z1550,(R u120 Z2899 120),Z176⟩,⟨Z603,(R Z1868 u116 116),Z3339,Z603⟩,⟨(R Z1013 u28 28),Z2161,Z3666,(R Z1013 u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u63 Z2385 63),Z3895,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z463,(R (R Z1631 u28 28) u64 64),(R u124 (R u123 Z3088 123) 124),Z463⟩,⟨Z777,(R u37 Z1913 37),Z3488,Z777⟩,⟨(R u21 Z1078 21),(R u124 Z2265 124),Z3735,(R u21 Z1078 21)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z2482,Z3929,(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1507,(R u51 Z2598 51),(R (R Z3979 u15 15) u79 79)⟩,⟨Z495,Z1750,(R u63 Z3231 63),Z495⟩,⟨Z883,Z2024,Z3570,Z883⟩,⟨(R u85 Z1170 85),Z2341,Z3792,(R u85 Z1170 85)⟩⟩,⟨⟨Z153,Z1533,Z2771,Z4071⟩,⟨(R u43 (R u27 Z522 27) 43),Z1818,Z3317,(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z941 27),(R u57 (R u43 Z2080 43) 57),Z3620,(R u27 Z941 27)⟩,⟨(R u120 Z1226 120),Z2367,Z3874,(R u120 Z1226 120)⟩⟩,⟨⟨Z184,(R u27 Z1558 27),(R u120 (R Z2907 u116 116) 120),Z184⟩,⟨Z614,(R u37 Z1875 37),Z3403,Z614⟩,⟨Z1032,(R (R Z2168 u105 105) u122 122),Z3707,Z1032⟩,⟨Z1326,(R u63 (R u43 Z2394 43) 63),Z3903,Z1326⟩⟩,⟨⟨Z471,Z1652,(R u57 Z3112 57),Z471⟩,⟨Z791,(R u101 Z1937 101),Z3512,Z791⟩,⟨(R u21 Z1085 21),(R u124 Z2269 124),Z3758,(R u21 Z1085 21)⟩,⟨(R u124 Z1433 124),Z2487,(R (R Z3940 u15 15) u79 79),(R u124 Z1433 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
