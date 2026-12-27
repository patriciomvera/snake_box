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
private def s2756142 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 12148170899) (lf 53332555817045) (lf 3195211)) (node (lf 46730922074131) (lf 95507501207548606221221916) (lf 1585320401323032608) (lf 3539325)) (node (lf 119307817394325) (lf 1630279) (lf 8389615707) (lf 119307817394325)) (node (lf 3288653861) (lf 1728595) (lf 3219847) (lf 3288653861))) (node (node (lf 11074183301) (lf 846776247694688404) (lf 105181121531399715726917660) (lf 3424599)) (node (lf 99516071190675) (lf 139100905971869) (lf 24025546790) (lf 98966247473176)) (node (lf 6936696433977169445004) (lf 181425459019852) (lf 1711436585126035516) (lf 6936696433977169445004)) (node (lf 4094009381) (lf 1531270608053633044) (lf 3375385) (lf 4094009381))) (node (node (lf 1677795335) (lf 106115288719541) (lf 139103053717661) (lf 3375461)) (node (lf 7822230220957683957892) (lf 140200686117047) (lf 16040714415) (lf 1474612)) (node (lf 88521223381137) (lf 15906480325) (lf 140204578824415) (lf 88521223381137)) (node (lf 7449468967) (lf 1540282755446259734) (lf 3326251) (lf 7449468967))) (node (node (lf 918828892453707908) (lf 16845873339) (lf 12913153249393756520526) (lf 3244399)) (node (lf 118209782145159) (lf 106115557171361) (lf 2023603) (lf 138550679928886)) (node (lf 368677) (lf 16040845519) (lf 17249067233) (lf 368677)) (node (lf 12953460911) (lf 15101272277) (lf 3178813) (lf 12953460911)))) (node (node (node (lf 9798992004) (lf 1482805) (lf 51133398294557) (lf 3342667)) (node (lf 29139004497941) (lf 139101174472891) (lf 123709890961569) (lf 3441023)) (node (lf 7969822186296669536392) (lf 5839052807) (lf 17114833147) (lf 7969822186296669536392)) (node (lf 162730942447624) (lf 6107619411) (lf 3293443) (lf 162730942447624))) (node (node (lf 2617434119) (lf 34638307581975) (lf 123709890977949) (lf 3359067)) (node (lf 86321931657349) (lf 1564735) (lf 8389500973) (lf 117657945423896)) (node (lf 8117414157133615890572) (lf 14631420108) (lf 1153060609606910172) (lf 8117414157133615890572)) (node (lf 12685025453) (lf 121510599237781) (lf 3490073) (lf 12685025453))) (node (node (lf 1677795333) (lf 12416639129) (lf 9298167940976811344028) (lf 3506533)) (node (lf 30238247673863) (lf 864796144299327662) (lf 1958097) (lf 1753174)) (node (lf 123705863938193) (lf 1695823) (lf 9445881521099734106302) (lf 123705863938193)) (node (lf 16040468655) (lf 9076798002144061571270) (lf 3375413) (lf 16040468655))) (node (node (lf 7674566190327676371080) (lf 68723839311931) (lf 140202833862871) (lf 3391859)) (node (lf 1253401) (lf 9445602264933327044768) (lf 137455463973042) (lf 123158187999296)) (node (lf 3557138469) (lf 5436465169) (lf 17249050849) (lf 3557138469)) (node (lf 11879686289) (lf 1008925627905638552) (lf 3408193) (lf 11879686289)))) (node (node (node (lf 2483200005) (lf 1387137825643986964) (lf 53332555767837) (lf 3375445)) (node (lf 46732801155093) (lf 106115557138605) (lf 9445746397715736690848) (lf 83572547584016)) (node (lf 102265051635858) (lf 13826056326) (lf 17114816699) (lf 102265051635858)) (node (lf 163831125229612) (lf 14295916691) (lf 3449251) (lf 163831125229612))) (node (node (lf 11208302727) (lf 1396149973036613654) (lf 123709890928845) (lf 3211615)) (node (lf 117108257235077) (lf 69823350956087) (lf 15906480301) (lf 1277980)) (node (lf 35736342732817) (lf 7315529805) (lf 2089087) (lf 35736342732817)) (node (lf 15906218149) (lf 972894631594852500) (lf 3375401) (lf 15906218149))) (node (node (lf 204809) (lf 12953526425) (lf 1826911) (lf 3424615)) (node (lf 47832446984199) (lf 35738356260913) (lf 2105521) (lf 100067638165556)) (node (lf 123708011454617) (lf 6375989319) (lf 9408965512754617893054) (lf 123708011454617)) (node (lf 12819226767) (lf 9076798002144061472918) (lf 3506485) (lf 12819226767))) (node (node (lf 7674638256168252833928) (lf 68723839311925) (lf 1008928926708973774) (lf 3187075)) (node (lf 10330320810210796666888) (lf 630853) (lf 17114783959) (lf 123159530176596)) (node (lf 3691372583) (lf 15101206735) (lf 141304224555201) (lf 3691372583)) (node (lf 3691421747) (lf 14967087323) (lf 3547567) (lf 3691421747)))) (node (node (node (lf 11074084997) (lf 103916265447573) (lf 68725718556749) (lf 3490133)) (node (lf 83417800140907063963435012) (lf 139101174472877) (lf 23891312676) (lf 123154966773776)) (node (lf 103914654638229) (lf 180325276237832) (lf 1711436586065690716) (lf 103914654638229)) (node (lf 12483674284) (lf 1744981) (lf 3383707) (lf 12483674284))) (node (node (lf 13355901063) (lf 9076653869361651925142) (lf 123709890863261) (lf 3440993)) (node (lf 117110136348821) (lf 11732417495893935570990) (lf 8523735087) (lf 116558702215196)) (node (lf 53328528744465) (lf 100344827939109294114897932) (lf 1720444884831944766) (lf 53328528744465)) (node (lf 1433647) (lf 52232641372183) (lf 3522857) (lf 1433647))) (node (node (lf 86321394720901) (lf 4228341811) (lf 69825498701911) (lf 3178861)) (node (lf 100615582834823) (lf 1441187619047604256) (lf 679987) (lf 105565330604086)) (node (lf 1008911880453062808) (lf 16040730831) (lf 141304359002305) (lf 1008911880453062808)) (node (lf 4362477613) (lf 119311441764505) (lf 3424567) (lf 4362477613))) (node (node (lf 14161207443) (lf 33538661785629) (lf 53332690051105) (lf 3416479)) (node (lf 1261025489527668744) (lf 5704884293) (lf 1777849) (lf 139652339056726)) (node (lf 319495) (lf 123709085556881) (lf 17248821441) (lf 319495)) (node (lf 3691405331) (lf 16846151899) (lf 3457353) (lf 3691405331))))) (node (node (node (node (lf 1106053) (lf 12550856883) (lf 68725987057755) (lf 3244363)) (node (lf 46731190509587) (lf 95509714816837451367415836) (lf 123710025212065) (lf 3359103)) (node (lf 6789122479188201341064) (lf 5839118407) (lf 8389615675) (lf 6789122479188201341064)) (node (lf 2617548809) (lf 5839167571) (lf 3227907) (lf 2617548809))) (node (node (lf 13221666949) (lf 846777897163456660) (lf 105181121517887267174711324) (lf 3473751)) (node (lf 99516339626131) (lf 139100905906333) (lf 196819963920422) (lf 100065759117336)) (node (lf 8117288054694580748428) (lf 1695949) (lf 139105067180221) (lf 8117288054694580748428)) (node (lf 7315234853) (lf 12544200348022960848916) (lf 3408153) (lf 7315234853))) (node (node (lf 73735) (lf 101717107974297) (lf 139103053652125) (lf 3391845)) (node (lf 1237015) (lf 140200686117039) (lf 139654017433774) (lf 1490998)) (node (lf 106113677893785) (lf 13758931085) (lf 140204578693311) (lf 106113677893785)) (node (lf 7449600047) (lf 122610110882003) (lf 3178801) (lf 7449600047))) (node (node (lf 96216999387271) (lf 1548349) (lf 123710025195735) (lf 3285391)) (node (lf 819738705199775878) (lf 106115557105825) (lf 2056403) (lf 139650191573046)) (node (lf 3557072901) (lf 14966972559) (lf 17249067201) (lf 3557072901)) (node (lf 11879702673) (lf 123709622493337) (lf 3244349) (lf 11879702673)))) (node (node (node (lf 1089541) (lf 29140480991253) (lf 68725718605853) (lf 3490125)) (node (lf 46731190542357) (lf 103916399665309) (lf 9445746397716005191888) (lf 3473791)) (node (lf 7969822190145161576584) (lf 581639) (lf 16980599003) (lf 7969822190145161576584)) (node (lf 162730942431240) (lf 5839151123) (lf 3326211) (lf 162730942431240))) (node (node (lf 4764917767) (lf 1396149973036711974) (lf 139103053766869) (lf 3178845)) (node (lf 99516339658901) (lf 35738356244535) (lf 1639378441399271468) (lf 123155503644696)) (node (lf 1318945) (lf 1679437) (lf 1153060609606910140) (lf 1318945)) (node (lf 15906250925) (lf 121510330671253) (lf 3522841) (lf 15906250925))) (node (node (lf 73733) (lf 106115288703129) (lf 9298167940976811278492) (lf 3539301)) (node (lf 47830433718279) (lf 1144019871287689390) (lf 1958065) (lf 1835104)) (node (lf 123708011454621) (lf 5436465223) (lf 9445881521099733975230) (lf 123708011454621)) (node (lf 12819226791) (lf 8191327264458147414166) (lf 3391797) (lf 12819226791))) (node (node (lf 7674638247921714299016) (lf 68723570860085) (lf 140202833862863) (lf 3506547)) (node (lf 18143619768341) (lf 9445602263833815416992) (lf 2089207) (lf 138551351017536)) (node (lf 99517413499013) (lf 6510223437) (lf 17249050817) (lf 99517413499013)) (node (lf 12953460881) (lf 6376104027) (lf 3440961) (lf 12953460881)))) (node (node (node (lf 4630683653) (lf 11363464594523139899412) (lf 68725987057741) (lf 3391829)) (node (lf 46731190509573) (lf 106115557138589) (lf 9445746396616225063072) (lf 1179664)) (node (lf 119859250946194) (lf 4765294601) (lf 1144052860663316666) (lf 119859250946194)) (node (lf 1433773) (lf 14698602707) (lf 3482023) (lf 1433773))) (node (node (lf 13355786375) (lf 105015777091735) (lf 139103322218709) (lf 3318163)) (node (lf 117110136316053) (lf 69823350956079) (lf 138554371571884) (lf 98966515908636)) (node (lf 53328528777233) (lf 6241755205) (lf 69826438225983) (lf 53328528777233)) (node (lf 12684992653) (lf 990909030104334484) (lf 3408169) (lf 12684992653))) (node (node (lf 84122371432583) (lf 864792845495992472) (lf 53332690034775) (lf 3457383)) (node (lf 10256632912558071889926) (lf 11806208975238779502624) (lf 1153052362329948336) (lf 105565196386356)) (node (lf 123708011454609) (lf 7449731143) (lf 17249067261) (lf 123708011454609)) (node (lf 16040583343) (lf 9076798001593970114710) (lf 3522869) (lf 16040583343))) (node (node (lf 1543675923) (lf 35738221912093) (lf 1144037465621479630) (lf 3219847)) (node (lf 1261025489527685140) (lf 696389) (lf 17114783927) (lf 138552693194836)) (node (lf 385063) (lf 123709085573265) (lf 2105569) (lf 385063)) (node (lf 3959857203) (lf 16846135515) (lf 3375433) (lf 3959857203)))) (node (node (node (lf 13221568645) (lf 846777897163571364) (lf 51132995575837) (lf 3539285)) (node (lf 83418980732527781374738436) (lf 139101174472861) (lf 195720318058532) (lf 139647641436176)) (node (lf 121506840682645) (lf 180325276221448) (lf 1711436586065690684) (lf 121506840682645)) (node (lf 3288703013) (lf 51132995510293) (lf 3178773) (lf 3288703013))) (node (node (lf 13356032135) (lf 9076626847213796245654) (lf 139103322218653) (lf 3490145)) (node (lf 117110136283269) (lf 106115691405495) (lf 1648386740299874350) (lf 123155772080156)) (node (lf 53330676293657) (lf 14027432133) (lf 1720444884026638398) (lf 53330676293657)) (node (lf 3288719399) (lf 1540282755446358086) (lf 3162411) (lf 3288719399))) (node (node (lf 95118293082253) (lf 12819341499) (lf 69825498701903) (lf 3244397)) (node (lf 118207768879239) (lf 1441187618913386528) (lf 203417839091762) (lf 116560447045686)) (node (lf 1351717) (lf 14027448463) (lf 2105599) (lf 1351717)) (node (lf 4362477585) (lf 15101272279) (lf 3473719) (lf 4362477585))) (node (node (lf 1220629) (lf 68723570810925) (lf 53332689952801) (lf 3441021)) (node (lf 119307280507029) (lf 5704818693) (lf 140753998905528) (lf 138553498501216)) (node (lf 3691372583) (lf 14027432081) (lf 3162371) (lf 3691372583)) (node (lf 11289668611578937106450) (lf 14967070875) (lf 3490121) (lf 11289668611578937106450))))) (node (node (node (node (lf 1204357) (lf 12282388627) (lf 53332555816989) (lf 3260747)) (node (lf 46732801122323) (lf 106115557187765) (lf 123710025179297) (lf 3383707)) (node (lf 7969714099905612644488) (lf 647239) (lf 8523833435) (lf 7969714099905612644488)) (node (lf 162730942447652) (lf 6107603027) (lf 3252619) (lf 162730942447652))) (node (node (lf 13221798021) (lf 1499191) (lf 123709890978005) (lf 3490135)) (node (lf 117108525670547) (lf 7084401006900703232156) (lf 1941613) (lf 105563317338136)) (node (lf 8117414157133615939724) (lf 1794253) (lf 141304224522429) (lf 8117414157133615939724)) (node (lf 7315365933) (lf 1531274456545656852) (lf 3424537) (lf 7315365933))) (node (node (lf 1140924421) (lf 12416639157) (lf 9298167940976811344076) (lf 3424613)) (node (lf 30238247673875) (lf 140200551866551) (lf 1958125) (lf 1572928)) (node (lf 123705863938201) (lf 15906611405) (lf 140203773386943) (lf 123705863938201)) (node (lf 11879702695) (lf 119311441748119) (lf 3211569) (lf 11879702695))) (node (node (lf 113809185431687) (lf 35738222026805) (lf 140202833862875) (lf 3342703)) (node (lf 963853893275631750) (lf 9445602264933595545776) (lf 2056371) (lf 116561118134336)) (node (lf 434213) (lf 1712209) (lf 141304358772929) (lf 434213)) (node (lf 106114751766673) (lf 14564368537) (lf 3309887) (lf 106114751766673)))) (node (node (node (lf 1409359877) (lf 1387141674136125476) (lf 53332555767885) (lf 3211601)) (node (lf 29138736029701) (lf 139100906021045) (lf 9445746397716005191840) (lf 3506559)) (node (lf 7969822190145161560200) (lf 5839118407) (lf 16980598971) (lf 7969822190145161560200)) (node (lf 483373) (lf 14430150867) (lf 3350935) (lf 483373))) (node (node (lf 4765048839) (lf 1396149973036711958) (lf 121510733455517) (lf 3277149)) (node (lf 117108525703317) (lf 69823350956091) (lf 16980484301) (lf 138548666662936)) (node (lf 35736342732825) (lf 5436448837) (lf 1153060609606779068) (lf 35736342732825)) (node (lf 12684992677) (lf 990910679573217476) (lf 3277083) (lf 12684992677))) (node (node (lf 1677860873) (lf 12953526453) (lf 9298154428528259072156) (lf 3359079)) (node (lf 47832447000599) (lf 1144019321196298414) (lf 1941713) (lf 2064508)) (node (lf 106113677861009) (lf 6376005711) (lf 9445881521099197104318) (lf 106113677861009)) (node (lf 11745419407) (lf 9076798002144061571222) (lf 3424565) (lf 11745419407))) (node (node (lf 7674638256168252850316) (lf 35738221977645) (lf 140202699612375) (lf 3252619)) (node (lf 13745439023113) (lf 1613893) (lf 2023639) (lf 139650862661696)) (node (lf 11544076420) (lf 6510223377) (lf 17249050849) (lf 11544076420)) (node (lf 864788446912544912) (lf 6376087635) (lf 3506497) (lf 864788446912544912)))) (node (node (node (lf 9463472261) (lf 1387141674136010772) (lf 53332555702301) (lf 3424597)) (node (lf 46732801187861) (lf 139101174472885) (lf 23891640388) (lf 100065222246416)) (node (lf 1286173) (lf 180325276237892) (lf 2072701) (lf 1286173)) (node (lf 1532077) (lf 14430134419) (lf 3514795) (lf 1532077))) (node (node (lf 10134610055) (lf 7010591510958326464662) (lf 123709890928797) (lf 3375457)) (node (lf 99516339626117) (lf 69823216705591) (lf 1957999) (lf 100066027552796)) (node (lf 53330676293661) (lf 7315497029) (lf 1720444884832075870) (lf 53330676293661)) (node (lf 15906349229) (lf 990910679573102740) (lf 3424553) (lf 15906349229))) (node (node (lf 84122371432581) (lf 4228358203) (lf 69825498701915) (lf 3506535)) (node (lf 100615582834835) (lf 1441187619047702576) (lf 1007699) (lf 123157382692916)) (node (lf 864779649611399312) (lf 7449862223) (lf 17249067261) (lf 864779649611399312)) (node (lf 1450033) (lf 123709622509781) (lf 3359031) (lf 1450033))) (node (node (lf 10134659219) (lf 68723839311917) (lf 1843297) (lf 3375485)) (node (lf 1261021641035644936) (lf 5704818693) (lf 16577650871) (lf 139652204838996)) (node (lf 3691307015) (lf 14027448465) (lf 2105537) (lf 3691307015)) (node (lf 3557187603) (lf 14832853147) (lf 3408201) (lf 3557187603)))) (node (node (node (lf 11074117765) (lf 846777897163571348) (lf 68725718556701) (lf 3359063)) (node (lf 83418980840616371454885892) (lf 103915996946589) (lf 24025874502) (lf 85772107743256)) (node (lf 103914654638221) (lf 647245) (lf 1711436586065559612) (lf 103914654638221)) (node (lf 4094042157) (lf 1531274456545771588) (lf 3277077) (lf 4094042157))) (node (node (lf 1122313) (lf 9076653869361651826838) (lf 139103053717709) (lf 3514795)) (node (lf 6641530511650192507012) (lf 140200686117051) (lf 17114718415) (lf 138548935098396)) (node (lf 53330676293649) (lf 14832771277) (lf 14093884496544365527102) (lf 53330676293649)) (node (lf 4228259887) (lf 1540282755446358038) (lf 3244331) (lf 4228259887))) (node (node (lf 112710479126669) (lf 12685107379) (lf 69825364451415) (lf 3342701)) (node (lf 118209782161559) (lf 106115691421857) (lf 2056439) (lf 117659958689846)) (node (lf 3557138469) (lf 14966972615) (lf 17249067233) (lf 3557138469)) (node (lf 11215908654132681342992) (lf 123709622509721) (lf 3506487) (lf 11215908654132681342992))) (node (node (lf 15944596496403) (lf 68723570810909) (lf 1585320401457348640) (lf 3473789)) (node (lf 101715631349911) (lf 13691822212) (lf 2056315) (lf 139653010145376)) (node (lf 3691307015) (lf 15101206673) (lf 3187075) (lf 3691307015)) (node (lf 12282405043) (lf 9224371956933029675162) (lf 3539273) (lf 12282405043))))) (node (node (node (node (lf 1204359) (lf 837769598330101906) (lf 68725718605909) (lf 3293515)) (node (lf 15944596496389) (lf 106115557187741) (lf 123710025113761) (lf 3408255)) (node (lf 7969822190145161576596) (lf 712775) (lf 8523833403) (lf 7969822190145161576596)) (node (lf 162730271342600) (lf 5704933395) (lf 3260675) (lf 162730271342600))) (node (node (lf 1543577607) (lf 30239992635415) (lf 139103322218715) (lf 3539287)) (node (lf 117110136283283) (lf 9298023808194401632412) (lf 8389501005) (lf 116558433779736)) (node (lf 8117414155484147122316) (lf 1794255) (lf 139104127525053) (lf 8117414155484147122316)) (node (lf 11879686309) (lf 119311307530389) (lf 3473689) (lf 11879686309))) (node (node (lf 1677795333) (lf 12953526455) (lf 8265136760400524181660) (lf 3457381)) (node (lf 47830433718291) (lf 140200551833775) (lf 16040960177) (lf 1736788)) (node (lf 106113677893777) (lf 8707854109071898083468) (lf 9445881521099734106334) (lf 106113677893777)) (node (lf 12819243183) (lf 122610110881943) (lf 3277107) (lf 12819243183))) (node (node (lf 6493974569610265067656) (lf 35738222026781) (lf 123710025162959) (lf 3482023)) (node (lf 963870385950048390) (lf 9445602264933595545760) (lf 1728691) (lf 117660629778496)) (node (lf 303109) (lf 6510223439) (lf 2105597) (lf 303109)) (node (lf 12953460909) (lf 15101272217) (lf 3375425) (lf 12953460909)))) (node (node (node (lf 2483101701) (lf 1387141674136125460) (lf 68725987057749) (lf 3342673)) (node (lf 46730922074117) (lf 139100906021021) (lf 9445746397716005126304) (lf 3539327)) (node (lf 1270046982634954770) (lf 5839052807) (lf 17114816731) (lf 1270046982634954770)) (node (lf 483375) (lf 14698586323) (lf 3416479) (lf 483375))) (node (node (lf 10134560903) (lf 1396146124410372118) (lf 139103053766813) (lf 3342685)) (node (lf 99516071190661) (lf 35738356211759) (lf 16980484269) (lf 139648178307096)) (node (lf 53328528777241) (lf 6241787981) (lf 1153060608667254972) (lf 53328528777241)) (node (lf 11611185293) (lf 990910679573217428) (lf 3244321) (lf 11611185293))) (node (node (lf 139273) (lf 12416622745) (lf 9298167940976408625308) (lf 3408231)) (node (lf 47832446984211) (lf 1581121) (lf 1941681) (lf 2080894)) (node (lf 123705863905425) (lf 7449747535) (lf 9445881518900173848766) (lf 123705863905425)) (node (lf 16040452263) (lf 9076770979996205891734) (lf 3473717) (lf 16040452263))) (node (node (lf 7674638256168252850312) (lf 35738221977629) (lf 140202699579599) (lf 3449251)) (node (lf 10330320810210796666888) (lf 5704884293) (lf 2023607) (lf 117661971955796)) (node (lf 1368103) (lf 12396644407632502292496) (lf 17249050817) (lf 1368103)) (node (lf 1466419) (lf 104576584825608357357961242) (lf 3522881) (lf 1466419)))) (node (node (node (lf 10000343173) (lf 101716973740181) (lf 68725987057693) (lf 3473749)) (node (lf 46732801122309) (lf 106115557073053) (lf 23891640356) (lf 105562780467216)) (node (lf 33537050976269) (lf 180324605132808) (lf 68726792364093) (lf 33537050976269)) (node (lf 1532079) (lf 981902380739747986) (lf 3547567) (lf 1532079))) (node (node (lf 11208417415) (lf 9076653869361651925158) (lf 139103322218701) (lf 3408225)) (node (lf 117108525670533) (lf 69823216672815) (lf 8523735119) (lf 105563585773596)) (node (lf 35736342700049) (lf 7315628109) (lf 1720444884832075838) (lf 35736342700049)) (node (lf 8707709976289488437388) (lf 1761367) (lf 3457321) (lf 8707709976289488437388))) (node (node (lf 83572078723204) (lf 4094124083) (lf 53332690001999) (lf 3539303)) (node (lf 118207768879251) (lf 1441187619047702560) (lf 1007667) (lf 139650057355316)) (node (lf 1008894837687255184) (lf 14966989007) (lf 141304359002337) (lf 1008894837687255184)) (node (lf 4362477615) (lf 14564384981) (lf 3408183) (lf 4362477615))) (node (node (lf 10403111059) (lf 68723839311901) (lf 53332690051153) (lf 3391869)) (node (lf 1261025489527685128) (lf 565253) (lf 16577667257) (lf 123159664394326)) (node (lf 450599) (lf 15101206733) (lf 17248821441) (lf 450599)) (node (lf 3959873587) (lf 14967070931) (lf 3424585) (lf 3959873587)))) (node (node (node (lf 13221601413) (lf 828761849185206420) (lf 105180088500219139439820828) (lf 3408215)) (node (lf 86321931657363) (lf 139100905971885) (lf 24025874470) (lf 1245208)) (node (lf 121508719763613) (lf 745551) (lf 14020088513050138345532) (lf 121508719763613)) (node (lf 7315267629) (lf 1531274456545771540) (lf 3211543) (lf 7315267629))) (node (node (lf 1677795335) (lf 9076653868811560468630) (lf 121510330736797) (lf 3539297)) (node (lf 7822122132367603810436) (lf 106115691372719) (lf 17114718383) (lf 139648446742556)) (node (lf 10625756967207516209168) (lf 14832738501) (lf 141304358756543) (lf 10625756967207516209168)) (node (lf 7449485359) (lf 1540278906820018198) (lf 3309867) (lf 7449485359))) (node (node (lf 112711552868493) (lf 12685107355) (lf 69825364418639) (lf 3211631)) (node (lf 118209782145171) (lf 141300197744801) (lf 2023635) (lf 123157516910646)) (node (lf 3020201989) (lf 16040714439) (lf 17249067201) (lf 3020201989)) (node (lf 106114751783057) (lf 14564384921) (lf 3522871) (lf 106114751783057))) (node (node (lf 29138736029715) (lf 68723570745373) (lf 1585320401457250336) (lf 3506557)) (node (lf 101715631349909) (lf 14228693124) (lf 8523849851) (lf 139654889193596)) (node (lf 11678310534) (lf 1008921229322190992) (lf 3195139) (lf 11678310534)) (node (lf 12550840499) (lf 1810525) (lf 3162443) (lf 12550840499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeea380c3070775 0x8f2381c30d08ae 0x18e211ac23509c2 0x11f411ec5a50cde) (w 0x5ac14e82228e0b 0x7f411c416b816a 0x1c2627f85388e0f 0x662385c3830779)) (q (w 0x14e2386c2bd0586 0x19e4321470f89aa 0x166430e83c08e23 0x83a389c0f70b42) (w 0x87238ac1f10122 0x11bc1e447178496 0x1a1430e471989e2 0xf0438ec5f30e37))) (q (q (w 0x164c32984a08e3f 0x1c861e085938c46 0x1752391c30702ee 0x1c9e2d087258d0a) (w 0x18dc394c6790ced 0x146623e85190e57 0x1cb601f80470001 0x151a397c0cd01e5)) (q (w 0xbf2398c4df09c6 0xeb4399c3af0046 0x97c0894735871e 0x168212fc1230252) (w 0x1ce61de87378e36 0x177429c84d70459 0x18942c885950d12 0x13641de473b8c42)))) (q (q (q (w 0x14a427183ae8e7b 0x1d0628485288e7f 0x1a0a3a1c383073d 0x14e433a87458d0a) (w 0x137c1e847478a3a 0x154c3a043cb8796 0x1d2626e852887a3 0x1d2e28485590a59)) (q (w 0x1d3630e86850c21 0x18023a7c6790bd1 0x54436547518ce6 0x1d5614a874a8ea7) (w 0x1a0c3abc6850c69 0x17323adc47f0eb3 0x199c31145cd8cde 0x19e4309475d8ca6))) (q (q (w 0x18723b0c6370ebf 0x1d8e1dd87578eae 0x18ea3b2c5990b91 0x1d9e2f6863b8c7a) (w 0x14aa3b4c66f0c29 0xac429c476b8a12 0x1dbe34285e68edb 0x179a069c59f01a5)) (q (w 0x173410a459f8e4a 0x2ac36047718bd6 0x1dd6270821c8ee7 0x8423bbc5d50455) (w 0x13b437c477983e2 0x167c16c46f989d6 0x16fc31986068ef7 0x13ea3bec1910642))))) (q (q (q (q (w 0x13bc27d477f89da 0x1e0e100821c8f03 0x29c0044785814e 0x1e2614a852c8f0f) (w 0x1e2e1ff82630a59 0x17060c8858d0b81 0x8e23c6c38d075d 0x1c3c1dd478f89e6)) (q (w 0x1e4e150852c8f23 0xeba3cac50d0331 0x10fc19447978882 0x69c0cc442d885a) (w 0x1e6633c85ca887f 0x110c3cdc4ad0a5d 0x186431e85d08f3b 0x1e861d082110f3f))) (q (q (w 0x1e8e32386670c2d 0x8723d2c4990742 0xb140cc47a78542 0x1dbe3b786828f53) (w 0x84e10984d90745 0x1ab21d1c63d0c31 0x5143654619881e 0x1eb6252852e8f57)) (q (w 0x19043d7c6850c99 0x1ece28285388f63 0x1ed626f84e70475 0x8ea3dbc7b10941) (w 0x13641d047b989e6 0x16fe2df81908f77 0xca23dec4eb09f5 0x13d411d47bf867e)))) (q (q (q (w 0x1e9e0fe87a68f83 0x1f0e0a1829b05d5 0x8ba2cfc59f05ad 0x19ea3e2c5990baa) (w 0x1f1e10785cd8b9a 0x14723e4c66f0cf5 0x2ec3c345cd8b9a 0x1f2e20b851c8f0f)) (q (w 0x147411587250ce9 0x1a8a3e6c4ff0562 0x1b423e7c6a1048a 0x1f3e3e78249049e) (w 0x1f4635382490db5 0x223e9c2b10455 0x167c115409f813e 0x1d3c33b459f8562))) (q (q (w 0x17aa3eac2d70e9f 0x8322dac5b50cde 0x136410745cd8b9a 0x1f6603a80088faf) (w 0xeb41d783cd0046 0xfce1c683f307f2 0x165434486250f21 0x8ac2ec85dd0b22)) (q (w 0x18822cac2b108b2 0xeec34486218cde 0x165426b84d90eda 0x19bc2fb459588b2) (w 0xc643c8c6390bef 0x151a3eec47f0fb7 0x19bc2ec47df8a12 0x176629c822b0d12)))))) (q (q (q (q (q (w 0x160a3f0c04f0d21 0xa7c0cc466d8cda 0x19b430147e3851a 0x34a336c3210002) (w 0x34e000857f0b02 0x12042c0c72b0a39 0x1f960fe821e8e57 0x17d23f3c4590775)) (q (w 0x8aa3f4c6130cf2 0xa8c0cc47eb83e2 0x59424c428f851e 0x1fbe3ac85388fdb) (w 0x12522c5c58d0b15 0x18922c6c58f0c86 0x190e2ee86258c7a 0x662051c0a30f05))) (q (q (w 0x2d43d347838406 0x1fc615887ea8f4f 0xe7a3f9c50b09d1 0xca23fac411012a) (w 0x13fc28e47f7895a 0x1fee15d82e68ff3 0x1ff623e876705ad 0xe723b1c76308f9)) (q (w 0xe0c1dd47ff89b2 0x1f563ea851c9003 0x11f22c0c58108f9 0x14440cc48038eae) (w 0x190e321822e8a23 0x16aa2fdc63d0bf5 0x201607c85ab8b2e 0x1aca403c2f30739)))) (q (q (q (w 0x1da433d46b38116 0x16f62de81908ed3 0x202600085830b0a 0x202e2c285830001) (w 0x3e23bbc5990eed 0x1d343f3480d8b46 0xb92407c383073e 0x662408c1cb038a)) (q (w 0x1c1407c481383ce 0x205612286c08e0b 0x175430a87ff0455 0x19d433d85990b22) (w 0x185602883168b23 0x86a40bc02505fd 0x165c2dc481983fa 0x177e2cb85de8b73))) (q (q (w 0x174a3bcc0910ef1 0x9143f245978b2e 0x1f963c884808ba7 0x662301c6030641) (w 0xa2c0cc481b850a 0x135428e428b853a 0x163c3098677073a 0x156c2b386fe903b)) (q (w 0x172c33c85a2903f 0x208e38885f49043 0x872412c7110b65 0x6b410e48278042) (w 0xac43bd87d29053 0x17e633385f88ef7 0x244359482b8b4e 0x17e02f81b68d67))))) (q (q (q (q (w 0x1db20dbc7e90741 0x1a0c3e9882d89ae 0x11fc31a85990baa 0x91440c45998276) (w 0x3e411e84808bab 0x20c61228706905f 0x3da419c4d70a71 0x1d7c2d148358e4e)) (q (w 0x15f42bd8000906f 0x15f633385b68af7 0x1cdc1df45b78b4e 0x20ee2ba86ea9073) (w 0xefa41ec12f08f9 0x32407b46438c86 0x160c3968001107f 0x19bc2d245838b0a))) (q (q (w 0x1f9a2d2c5eb0b0b 0x1522396c4591006 0x104435a48038a12 0x3e441082109083) (w 0x211602480f89087 0x3da423c1f1045d 0x14407b48498b4a 0x13fc15887d49097)) (q (w 0x213e04680f8909b 0x1472428c165030d 0x19dc107885389ae 0x11fa2c7c58f0b96) (w 0x3da2e5c3c10eae 0x7a403646779056 0x215602888509057 0x11f403d88050c7d)))) (q (q (q (w 0x196632c84aa900b 0x16c2034c05500d1 0xe341e648578d0a 0xc843a8863090b3) (w 0x1a602c80688c63 0x1ada3a8c1db05b5 0xa4440d485b84fa 0x6b60d682a69037)) (q (w 0xec242ec2ed0769 0x1a14320485f871a 0x1d0c3b4851c90c3 0x1da613e8095083a) (w 0x1d0a431c08b0d69 0x1dfa432c08b083a 0x69c10d477f87b6 0x219e0d5852b09ca))) (q (q (w 0x1a22434c1e105d1 0xf8427d486b8cde 0x64c0ca82ca90db 0xaec15f819890df) (w 0x1400180e490e3 0x1fa63f4831a90e7 0x191243ac5770efd 0x21de28d87c98f92)) (q (w 0x209e0fe88270ba9 0x21e61c984630791 0x69e17581a70445 0xe7a43dc0c301e1) (w 0x66243ec70b0e9a 0xbaa143c287052e 0x15cc27d429783ce 0x7fc0b6821a90ff))))))) (q (q (q (q (q (q (w 0x19e43274881832a 0xe401d823a9107 0x221e4118316910b 0x222625b84b90ef9) (w 0x42a38ec71d062d 0x1d341df488b8062 0x22361c183070e86 0x2bc0868019043d)) (q (w 0x9f420e8212911f 0xafc1434213812a 0x1fea448c2e905d6 0x79c0f08199050e) (w 0x78440d47fb9122 0x22562c983be9127 0x191214bc291052d 0x18f432446458cde))) (q (q (w 0x22663d18494912f 0x14aa341c7650d05 0x21ac3284765894a 0x14f624e853d10d7) (w 0x184a329c6670ca5 0xbcc1d046139106 0x124244dc3831107 0x193244ec37108ce)) (q (w 0x3640bf464d90ae 0x215e11b8239038a 0x1f2624d87c90a3d 0x84e30b85cf0425) (w 0x227e0b780c30475 0x41a323c6670c8d 0x6b2333c10b002e 0x6b610f821d04b6)))) (q (q (q (w 0x14b4450c4e50439 0xe741d083ff00f6 0x13943b2849a9147 0x2296111821d02b6) (w 0x204e15d82bf1025 0x662453c2e705d6 0xb0411b48a98576 0x6411148ab89e6)) (q (w 0x218430e48ad802e 0xc1c17983bf0932 0x218603d82228c3b 0x7fc21fc1c7087d) (w 0x22be175821d0446 0x21a2458c0b30761 0x7242a448b38e1a 0x162e2c580008393))) (q (q (w 0x206a45ac04f0635 0x22de17582e9057e 0x1ea2165c25b0595 0x65c15347a9858e) (w 0x22e60e78236854f 0x13cc28482c70a92 0x1c1c0e5823a9177 0x1c1c16588bd83fa)) (q (w 0x20a6414821e8597 0x39e002800301cd 0x17ba45fc1b7062d 0x1ea438345ef8be2) (w 0x230618384a08be3 0x230e0fe82cb0439 0x1c1a2f8c4f30be1 0x1f8a462c2c109e6))))) (q (q (q (q (w 0x1522463c1fd1176 0x225c2d448c98a22 0x1c00180be912f 0x233601b82369197) (w 0xeba328c66f0ca1 0xafc434466f8866 0x21a614c82890332 0x662467c4510919)) (q (w 0x21f2144c2990512 0x6c1d8487d8706 0x137c058810d11a3 0x235627f853691a7) (w 0x153c2a584bf0a21 0x22dc44988a691af 0xa5445782e69127 0x153426e854e915f))) (q (q (w 0x740d7816c8a9b 0x153e2778830803b 0x209a418c2411189 0x5040344827848a) (w 0x219e14f886680d3 0x22c4c5890001 0x161c000457f8afe 0x6462dd81908003)) (q (w 0xc820fdc5c703f5 0x180419045878bfe 0x171e30283208b77 0xc822ffc6070641) (w 0x182c19c43218c12 0xfbe31483ee8673 0x136a300c66909b5 0x1a141f744db8cd6)))) (q (q (q (w 0x180633c860087df 0xce22d4c63d0b51 0x19c40c843398c7a 0x161e33885868323) (w 0x16ea2bfc6730afd 0x198c00045bb8ce6 0x171e33185c68003 0x17fa2c4c6330b11)) (q (w 0xc9439a45ff8c66 0xfce26e83f28c0b 0xca2303c165092d 0x59424d4609897a) (w 0x9bc13886bc8c17 0x7d40f988088c53 0x18ce10a820f02c6 0x20a431ec01902d9))) (q (q (w 0x1c443f64663843e 0x19ae2ef822c8cd3 0x1e3a338c1b50a59 0xbb41d846738f52) (w 0x152c0e982c88cf3 0x122a342c5090fbe 0x125a39ac46b06e2 0xba23c7c5cf0c8e)) (q (w 0x79445448b78586 0x22a617582e703be 0x86a462c2ed0765 0x22040ff88d98042) (w 0x219c0e381991103 0x219e45782eb05ce 0x236e1c383850cd9 0xe9246ec08b0749)))))) (q (q (q (q (q (w 0x22c41bc0f9106e 0x1f9418d48df8822 0x88c0ad84988fcb 0x1d7c38883a500f6) (w 0x1d7c3dd820e91c3 0x6ac3ca47bb8f32 0x13ea0d5c52f0a5a 0x20223cac4ed07ae)) (q (w 0x152a471c17302f2 0xa5443348e58a12 0x840d8816c90cf 0x14b4272821b043a) (w 0x220410e48e78a5e 0x77c0cc488183fe 0x31440541e583ca 0x1ece22a87b291d3))) (q (q (w 0x3e2475c4e3079d 0x5dc24f48ed810e 0x3dc114818891df 0x59c0fb880891e3) (w 0xc82479c1870456 0x16ac47848f58802 0x51c35a48f18b72 0x11e41cf48f78d2a)) (q (w 0x23ee3ac847c91f3 0x23f620084550f66 0x23fe06281f90459 0x11f2480c4010739) (w 0x2416200890388aa 0x1802483c4f111c9 0x89e07b8189044e 0x242636182c10d9d)))) (q (q (q (w 0x14b2485c46d0651 0x42ce490d8a1a 0x23fc008809d0192 0x23c407c80f70316) (w 0x2762dc85ab0bbe 0x1822cec4051205 0x5dc25048f18686 0x243e05c83ae9207)) (q (w 0x10ac19449118882 0x245605d83ae9227 0x8aa48bc07d0b11 0xbcc18d491989ae) (w 0x5d4117491b80a2 0x23a606488e8923b 0xa060c885e10501 0x14da2f0c5030a39))) (q (q (w 0x1daa48fc1bd037e 0x1c3448349218ab2 0x248e2b78921095e 0x1ac2306c5bb0c19) (w 0x161c32c49258116 0x170a493c19f0cb3 0x12aa0c8c1dd0322 0x90410e45c3833e)) (q (w 0x15543ef492983fa 0x248e49186e29257 0x24b619082ad0b81 0x235a483c555120d) (w 0x90416082e50522 0x59c0c3492f8ac6 0x24ce0de822a9263 0x178249ac19d0a41))))) (q (q (q (q (w 0xac25045e184d2 0x6fc0dd849e926f 0x11c04780f8837f 0xd441aa849c9273) (w 0xa5414986bc9277 0x24fe14a8928927b 0x170a49bc029126d 0x11bc19449418662)) (q (w 0x1dac49183f1068a 0x1b6437182950e96 0x15bc36c49238dc2 0x3142bf49438dc2) (w 0x139429649458192 0x170432e42218442 0x141c29c45c38b86 0x2514117465d855a))) (q (q (w 0x6440ee81f70b8a 0x171619b849483bb 0x14a24a2c26305ad 0x14418c4947894a) (w 0x11fc1a785349293 0xab416b494b88b6 0x253e1b38318929b 0x125a4a8c0250011)) (q (w 0x12bc0b649538952 0x20fe01f883e92ab 0x14b249ac19f1269 0x3ca4abc5090aaa) (w 0x16dc0c549598b52 0x14089495b81f2 0x740b68127824e 0x257e0f0819892bb)))) (q (q (q (w 0xf2a4b0c13b0d89 0x56c24d496388a2 0x259625e87de8937 0x259e14f84af0ed5) (w 0x1df24b4c1e30331 0x8f407b43318662 0x2536134894c92d7 0x25b60eb81d90b7d)) (q (w 0x235a4b7c55512cd 0x13cc160892f03ce 0x1e4418d492f8ac6 0x1d1429c479188fe) (w 0x16d40c449718bce 0x24c4405497385b2 0xaac06282290b7a 0x16e416b883f01ee))) (q (q (w 0x147434085ef0b56 0x5c415789728453 0x259c3d4854a9263 0x12024bac5090aaa) (w 0x9cc2df47db8fb6 0x25c64b882d692ef 0x160a32ec65d0ef9 0x177c2d5860311fe)) (q (w 0x1f9431f82f705e2 0x3e22c1c0510902 0x1d1429d49798b4a 0xb643b7853a92f7) (w 0x25fe2c4896c92fb 0x1c943a2882d0459 0x158c38688d6905b 0x78438688c89303)))))))) (q (q (q (q (q (q (q (w 0x61a464c56303ce 0x20960bb8499104a 0x18d429987af11dd 0x115422d84810b06) (w 0x20d641a82308b07 0x242898261104d 0x13a407080df07e6 0xf5c2b3855b079a)) (q (w 0x7f42768795071a 0xb1c46b43f3848a 0x22024c1c28b053a 0x13a41fc851304c2) (w 0x1e541c685670ab6 0xcfc17e426189da 0x29c1fcc3af0762 0xe407180a7800a))) (q (q (w 0xe341eb83cd0792 0x23ec384498589da 0x1c9e39388fe91f7 0x7f4122826107e5) (w 0x12fc070817e87e7 0x7f42a68707046e 0xfce1f986c6930f 0x20da4c4c7950d8d)) (q (w 0x56c23b85d300f6 0x15f42fc81871236 0x30c0b780f70b4e 0x9140fe8707046e) (w 0x20742f4447785e6 0x1ec10e826305ae 0x1b3440ec40f106e 0x262e12281fd0ace)))) (q (q (q (w 0x126444bc89701f1 0x8744c6c15b00f6 0x7f435e89831032 0x5b440c497592ea) (w 0x1b3435887a70542 0x262c40e897510de 0xbcc46f84770552 0x9140fe84ed07e6)) (q (w 0x103c32e881e8f4f 0x11f40eb81d90802 0x1d142be86390312 0x3dc2d085a70b0a) (w 0x1c1c11b80c302de 0xdac1b3824503fa 0x5b23c8c2f30f22 0x260e1228819104e))) (q (q (w 0xb2c16b80c31091 0x2126437898304c6 0x9142ad87910552 0x25d4154881c8f23) (w 0x207646f81fd130e 0x103c291865d0dfd 0xdac23e84d30802 0x13a40ec836506ce)) (q (w 0x18e44c181891236 0x7143a2857d0bf2 0x16140c981b9039e 0x3dc0bf85a10b4e) (w 0x30c07083c502de 0x7f41548707046e 0xf1612284ed09f6 0x64c2f589451305))))) (q (q (q (q (w 0x38407b817f0b0a 0x13b438382370186 0x2124291c1fd048a 0xbcc3c8881d078a) (w 0x91427687a707e6 0x18e6257852a87e7 0x38a3d3c1990fc6 0x20761e683c90072)) (q (w 0xfce02883f30d85 0x58413a84a90f91 0x212627f85808f93 0x9821f9c3f30d89) (w 0x13a2130c24503fa 0xf0c1e3854f0a86 0x7f4276855b09f6 0x21bc4c143c3848a))) (q (q (w 0x25162a782cb8596 0xb2a130c2610d8d 0x13ec1e28523078e 0x91422884ed0f22) (w 0x98636283c304c2 0xeb41d883ff1009 0xebc3df83b08597 0xfcc13086c2878b)) (q (w 0x8944c2426180a2 0x177c32b43f381d2 0x105c13b87d48a47 0x116c22a85fe8f23) (w 0x1f560eb89308f7f 0x201622d84550c05 0x16ac2dc896d044d 0x1a3c34384d903ee)))) (q (q (q (w 0x180c28287b30bb2 0x1624402859906ce 0x31417b82f111d2 0x89e15888350192) (w 0x177c2dc81d911e5 0xc6c20a85fd013a 0x3143ea836b0b06 0x89c15888350192)) (q (w 0x23a40b38824813b 0xac441a809d100a 0x584479409d844e 0x177c2dc87110932) (w 0x160e29c868f0d0e 0x167c3bd819d0ef9 0x160c26b85070a0a 0x2742cc836706d6))) (q (q (w 0x20d406280c9044e 0x3da04ec7d50562 0x316474880b0e4e 0x89e13083f30d8d) (w 0x16fc19085010f91 0x20404785890b16 0x1f9441b836706d6 0x3da1f9c2f3081e)) (q (w 0x16f42d5858391d2 0x127c0b381610cae 0x1b3c2a684b5104a 0xaa417983f3103e) (w 0x166615782ab0562 0x17fc393c3851201 0x246c4b6836706d6 0x1d7c2be85f90312)))))) (q (q (q (q (q (w 0x1dee17985a30b4e 0xaac3bd883f0b31 0x9a428182288b33 0x8a63ea840f07e6) (w 0x17e424a89411235 0x8ac2eb85db0e22 0x31432d85bd03ee 0x324179882502ce)) (q (w 0x76411487b3906a 0x20d406487d512e6 0x1dde3bb85b08f93 0x1ecc2de818903ee) (w 0x20940b380c502c2 0x1ece41a80c905e6 0xa0c0c485b505a5 0x178c3d9818f03ae))) (q (q (w 0x20940b38161018a 0x31641a80c905e6 0x8a20c7c5990f91 0x63a0c6c3f3031a) (w 0x25ec31a418f82ee 0x184408783ee8453 0xe742d68321100a 0x236c000858b1016)) (q (w 0x12a40ee8188821f 0x169c2c687250afa 0x43c41f85a30b42 0xd9c1b58081011e) (w 0x13fc3f2883706da 0xadc15a88df081e 0x89c0c786c4821f 0xb2a0c7c26100a2)))) (q (q (q (w 0x14720eec38d07ae 0x13f4394841704ee 0x255c27485a30d9a 0x2e41d580f90d62) (w 0xf1410b821900f6 0x156c236846f0f2a 0x7741eb838d09da 0x77636386cf08a2)) (q (w 0x89e1c683d7075d 0x5dc104809d03b9 0x63c13080510d8a 0x1dec2c185bc813b) (w 0x314064818c831f 0x5840c782ab106a 0x237c3ea882502ce 0x11f2062c20905e6))) (q (q (w 0x5dc062418d8ece 0x159c150879c818b 0x27406286c4831f 0x1daa04ec05104c2) (w 0x16dc07b40c58aa6 0x1c1c0b780c30312 0x1bd20eec1fd046e 0xb92130c6db125e)) (q (w 0x153435a84cb0526 0xdb448d4283930e 0xa5c165c5f511ee 0x206c0cc840f11c2) (w 0xb0416182bd1246 0xb3c17988df0506 0x2634494428380a2 0x1afc14982bd9032))))) (q (q (q (q (w 0xa0c37182f311be 0x2622130c05104c2 0x2122141c24d0aea 0xb94131893d081e) (w 0x237c0ee847703aa 0x776126805105e6 0xaec15e82910331 0x14417981dd057e)) (q (w 0x79c4af41dd849a 0x15d40ee86c28577 0x1e5413081dd8506 0x986276824d0aea) (w 0x103c0ad8861106d 0x259c141c6cd104a 0x93427685751302 0x15d43ca86c70d9e))) (q (q (w 0x260435f42d3849a 0x237c16982930522 0x1e5402886c705e6 0xb4e2768575049a) (w 0x14540dc81770f65 0xbcc1128283059a 0xaec17282a900a2 0x6e644086c70a62)) (q (w 0x5dc28e810f0b21 0x237c49e840f09fe 0x98c02882cf05e6 0xb4c087c1b90d8e) (w 0x9342ba879504c2 0xf0c37a41b9813a 0x238416542618db6 0x248c15d840f05d6)))) (q (q (q (w 0x237c1678881057a 0x1afa15ec05105e6 0xa4c14886b50be2 0x14417988df057a) (w 0x13ec1e3879504c2 0x98612684ed0aea 0x1b3c15ec9670e19 0x220415d82e50506)) (q (w 0x1ec272821e8507 0x12fc41b854902b6 0x664207870d104a 0xa14148893d0d7e) (w 0xbcc46f82830526 0x1e5413086c700a2 0x13b404e824d0aea 0x46c05f41b98372))) (q (q (w 0x43c27681dc84c3 0x9342ba87950372 0x8f423f409d813a 0x103c370410f81f2) (w 0x2742ba89608373 0x8f612686c483bb 0xa4c141c1eb05d5 0x4bc09586b10d26)) (q (w 0x7744b0824d0272 0x1d3c16d409d813a 0xa16158882c83bb 0xe7a165c17712e5) (w 0x872166c47d0ec2 0x1e4c35a42d391b2 0x1d921d5c3ff0822 0x1d6429a43c784c6))))))) (q (q (q (q (q (q (w 0x13fc29a43ef88fa 0x11de25f854887e7 0x160e256843d0e81 0x260a04ec09d0d91) (w 0x17522c8c245118e 0x231c2c8852b0362 0x164612285530a12 0x86a265c4cb1191)) (q (w 0x138429582d312aa 0x129c24a459989ba 0xd0417e45ad85e2 0x178e49d847e8b6f) (w 0x12722f8c4bb0939 0x178c1a7c34f0696 0x1d3e32f84ba8bc7 0x1d66037801500d9))) (q (q (w 0x146a3b0c46d0791 0xd7c188476584e2 0x13b41ef84fa86bf 0x113c19284488ecf) (w 0x4e41b6847e8893 0x10ec2b68792889f 0x1bc00a80608ef7 0x30c11a401580da)) (q (w 0x15a427d406182de 0x1f262ae87bc8f67 0x15943868291034d 0x1f562798802834f) (w 0x1eca3f2c56d0a51 0xed2402c3e709de 0x21a445348198866 0x21861f3887e905b)))) (q (q (q (w 0xca2434c0330621 0xf9c3e4487f86ee 0x1ef62af87bc9193 0x236611d80310211) (w 0x1d5e23e87570779 0xf3246fc56709f5 0x131c49048f381ba 0x200c25f828905ca)) (q (w 0x23de257852e898f 0x20b2480c5591005 0x154086482d8ade 0x24a62b584fa9237) (w 0x1ed606e87b5079d 0xf34498c35d0621 0x13b41ca83cf1277 0x250627688de927b))) (q (q (w 0x255614b870d05cd 0x5b24afc3ff0ead 0xbc0864961804a 0x20a40b64967820e) (w 0x13142a34975843e 0x1c043a68806898b 0x22e60e988b88e9b 0x153a4bdc38d079d)) (q (w 0x23360fe84ef119a 0x131a4c2c7af1181 0xbcc46e4987857a 0x262601b817e91bb) (w 0xb923f7c7ef08f9 0x68c32c498b899e 0x31c065858a8347 0x51c0f282ea8cb3))))) (q (q (q (q (w 0x5b4456806a83cb 0xbb41d648ad83a2 0x152c45c8510931b 0x2582288c7a90a9a) (w 0xbcc3d2498f9052 0x264e0f082e49323 0x12724cac3d50f19 0x7140bf49978f5e)) (q (w 0x266e219852e9333 0x25ea435c86b0a6d 0xbcc1d2499d81c2 0x9d449a82da933f) (w 0x268606683be926b 0x83c4acc9590ba1 0xeb401183ae9347 0x87410089508047))) (q (q (w 0x15cc24549a58446 0x1164158873a934f 0x26a625f854c8e77 0x15324d5c37d091d) (w 0x14ba4d6c4bd08d6 0xa6c29649af8536 0x19ae33586269363 0x192a4d9c3730921)) (q (w 0xd741e749b58b2e 0x54408349b7879a 0xf324dcc25107ce 0x8724ddc4ed07ae) (w 0xd7423949bd849e 0x93410e435d879e 0x27061288766937f 0x19ba4e1c5ef05b5)))) (q (q (q (w 0xcfc1d849c587c2 0x11bc4dd49c7875e 0x272e25e854c9393 0x18523b6c4ff0ed9) (w 0xf324e6c6550bf6 0xf5c01cc3c90072 0xf3a4e7c4ed071a 0xddc24949d1806e)) (q (w 0x275625682fc93a7 0x1e5a2cac1770b29 0xe341ec89d7815a 0x276e131879c93b3) (w 0x277626e84e30071 0xeba4efc4690915 0x71c26949e18722 0x119428783fc93c7))) (q (q (w 0xd5c1ac854c93cb 0x279e1c9803886b3 0x89a4f4c75b0a75 0x4d416b49eb815a) (w 0x27be18883c893db 0x1e321acc35909a5 0x8fa3c6c0b307b2 0x36446c49f18552)) (q (w 0x27ce0a2810691b3 0x13ea4fac4f5047d 0xf9427d49f78aa6 0x12541ff894693f3) (w 0x27ee1058600928f 0x87a4fec4330759 0xcc3da49ff8166 0x11ca018c4f50062)))))) (q (q (q (q (q (w 0x15cc43647b5864a 0x216627a88589403 0xb5a4b2c46b12c9 0x2443974a0384e2) (w 0x10e402e81228e5f 0x1f3423c85d88247 0x11e615884ff0b3e 0x23041838183062d)) (q (w 0xcdc1f583208bb3 0xad415b877c8f9b 0x103c27f8518940b 0x91405c821e8a33) (w 0x13fc1f74a0783fa 0x4f434943ef881e 0x282e09d869e9413 0x283614d856f0a5d))) (q (q (w 0x283e04280970b15 0x8b23eac7a90fa9 0x1c6c39280cd0e7a 0x6d412d8198845b) (w 0x1d820dac52d0a52 0x1f2a3b0c4f10726 0x18723e5c4ff04fa 0xc1c390461d8706)) (q (w 0x105c13b85808e43 0x91427788609423 0x284e179849890c3 0x1daa50ac4a5092d) (w 0x139c10f4a17895a 0x1d9e12787669433 0x27e250dc3db0f91 0x116429a4a1d849e)))) (q (q (q (w 0x103c3a14a1f89fe 0xa5c459881a9443 0x80c11b429792aa 0x1eb613187ac9167) (w 0x14b2402c2491009 0x138c1d949558876 0x217603d885c9447 0xa22512c4410a59)) (q (w 0xd5c2494a27897e 0x108e19784229453 0x252c1a584d50fcd 0x19e603d86789297) (w 0x1f0a515c2511251 0xf543374a2d83aa 0x914466466f871a 0x26ee1c689ba919b))) (q (q (w 0x1cd24fbc4eb13ed 0xe344e447358ac2 0x267627a899c9393 0x1812091c1490245) (w 0x1c49e46058856 0x224e1208892927b 0x1e42491c9431245 0x158c14b4791826a)) (q (w 0xaf62b182bc852f 0x14424a1c19b12a5 0x158c4c3451189e6 0x131e2ac84c692a7) (w 0x29a2acc2451289 0x154c50b40a78722 0x15662778558928b 0x986001800704c1))))) (q (q (q (q (w 0x236c50788f50739 0xc5c1b583670086 0xc8247ac097062a 0x245a4c3c401081a) (w 0x25841d94917810e 0x88429784e30362 0x110405c82a10f26 0x1f8602887e092c3)) (q (w 0x20224fdc9fb0741 0x6f412a8073126e 0x8bc0c28211041a 0x177c2dc85970fd6) (w 0x832517c17703e2 0x165c5178185033a 0x28be0bb81f10b72 0x6fc0e187770309))) (q (q (w 0x16223bbc8ef02ee 0x8bc009893700e6 0x1c4439282110932 0x7c42d985b10f32) (w 0x842009c17702ca 0x7c42cb8a2f001a 0x192c1898498945f 0x4c189c187145e)) (q (w 0x1ddc0bb84a10b7e 0x1282009c16503e2 0x1d32189c1770626 0xfc0c3474d8706) (w 0x15844d5477782f2 0xe7c3cf82149357 0x14a429583ff04c6 0x142c21787928f3f)))) (q (q (q (w 0x184e30988c0885f 0x191c2ecc5d90931 0x184430b87af0bf2 0x14ba518c383100e) (w 0x9143c04a338682 0x22c44c789fe8f03 0x2cc27d84df09c2 0x244a4c7c3e5049e)) (q (w 0x1cdc4d04a35887a 0x334028830701ea 0x28e65078986946f 0xc1c1c580c7077d) (w 0x8444da84989477 0x95412b822a947b 0x28fe01282fc84af 0x13a2520c3070939))) (q (q (w 0x14ba521c50909e6 0xca214fc4af053e 0xef2522c427086e 0xc0604a47818e) (w 0xc1c1df40c1800e 0x2304291822e877f 0x13c41c983d29493 0x33c0fc822e87a7)) (q (w 0x15ec2cd809883f3 0x246e057891a8133 0x1b3a525c0c30e41 0x1ac2526c6c908b2) (w 0x11e2099c6930266 0x123223cc1f104e2 0x34404c4a299452 0x27f2527c0cd019e))))))))) (q (q (q (q (q (q (q (q (w 0x117c3be4a5187aa 0xdcc1944a5388ba 0xcbc23e4a5586f2 0xf943544a5788fe) (w 0xf7c3534a5987ae 0x171c31646ef8dde 0xfc423944238846 0x171e52c86ee88e7)) (q (w 0x1fb424b83350955 0x13ac495433582ca 0x18b61ed87b28957 0xb5c16d82ab12d9) (w 0xfc41b083288ddf 0x1d541a289811202 0x25bc15e82951242 0x127a1a2c4eb057b))) (q (q (w 0xcfc51947558f5e 0x24860b28210867f 0x1a9412386a303e2 0x240651389009303) (w 0x1ae2513c4e50a51 0x124a519c0910112 0x125252dc15107ba 0x90c45e4887910e)) (q (w 0x216606e885894bb 0x107e2c3862b083d 0x161e0c981970549 0x237a315c2ef0cd9) (w 0x5940c54a5f89de 0x298e22c874c94c3 0x3d2532c1770fd5 0xe344f74a678122)))) (q (q (q (w 0x4a534c4ed139e 0x299410682b5034a 0x1ebc392879903e2 0x16cc38884970b62) (w 0x262411c4a6b82ca 0xbcc5184a6d846e 0x29c6535818494df 0xef20a9c1530925)) (q (w 0xdc4454a73819e 0x102420d86029117 0x294204cc80b0132 0xe340114a51871a) (w 0x9b42e04a758866 0x1c3c3804a7784ca 0x29c2387c71b0e8a 0x238a538c17702ca))) (q (q (w 0x16f253cc1f303ea 0xbcc3f64a7b8972 0x29fe09d82d894fb 0x412540c7af0941) (w 0x2742434c3cf10d2 0xec18849d18076 0x2a0e20188888077 0x2902542c2fd0759)) (q (w 0x287e50f86890ca2 0x1c023ddc0910f75 0x63416d4a8789b2 0x2a264bc82da831b) (w 0xb2a545c1650419 0x16d40c542cb8562 0x7cc10645b585b6 0x8ae0fb822a951b))))) (q (q (q (q (w 0x2a3e22d84b70a69 0xeea548c9431011 0x2a4e183838908ba 0x5860b081d90315) (w 0x1262306c60d06dd 0x120254ac16705f6 0xcce1b5831b0666 0x5d62de81751015)) (q (w 0x280a54bc38b1015 0x105c41e4a038276 0x2a661788314907b 0x2a6e15982ad0b7d) (w 0x202a54ec1771309 0x28bc0c34a9f81a2 0x32c07a4a2f82ca 0x3442c54aa1807e))) (q (q (w 0xbe42e2839c9547 0xc7e18f84208b8b 0x146a210c5610a99 0x10e41944aa58952) (w 0x14d2554c429154f 0x52c365453589fa 0x9b40b482149557 0x2abe0b08a9a955b)) (q (w 0x1ee2552c2751549 0xd1435747b98486 0x8e2558c6a10d5a 0x129424d4ab390e2) (w 0x19b224dc52f0442 0x2ad604984090836 0xc823dcc1fd0f71 0x14ec29c83530a0a)))) (q (q (q (w 0x14160cf818a86a7 0x141e28382550a71 0x14ee35a829b0db1 0x2ade20c84070c05) (w 0xc7a546c26b1519 0x92c360431d863a 0x2ae61258222863f 0x9e60ae82790429)) (q (w 0x5dc53285330945 0xc2402183168947 0x20e0418ab48a67 0x92c0a881a705cd) (w 0x2ad63a9869e834f 0xc5255dc2af0b7d 0x1a121a8c351069a 0x16fa55ec4e103fe))) (q (q (w 0x1b5255fc26504da 0x1a82560c6ab0122 0x1ace359869d012a 0x1a923d5c7ab0d61) (w 0x20c43624ac39562 0x200c1b08470958b 0x103c366480391ca 0x218e43186a2958f)) (q (w 0x2b1636080c31589 0x1afa1b7c32f06dd 0xd2c1904ac98822 0x11fc4828a570cb2) (w 0xd2e22c80eb011e 0x1e2614a88a10f11 0x1a7a315c2f50c55 0x1d7c2e248a1819a)))))) (q (q (q (q (q (w 0x1eac08145c58e22 0x1fea482c07b012a 0x247c16a4a578af2 0xc1c38e83ba923f) (w 0x2b2e0d881988e3b 0x230252bc14b14ad 0x1a7a566c3bf0eba 0x22c3554925924a)) (q (w 0xd2c1dd4acf8d76 0xe0c312863b0e16 0x20a455988c28697 0x6941404ad183fa) (w 0x25562b489548503 0x294a309c6131135 0xf418b41f783ee 0x164e2c989a094a7))) (q (q (w 0x134a4d0c37d0925 0x1cec38544c18982 0x114438e473b88b2 0x298e2078a6295a7) (w 0x228a56ac3e70f65 0x2623d1c8a50f46 0xc5c4038351001a 0x1c6c2fd83a31002)) (q (w 0x33c06886410c92 0xc1c4c8861d0932 0x2902006c2f30706 0xa843d140998eba) (w 0xc3c0be889486a3 0x1d7644c839c82fb 0xc621cec9470739 0x12bc06248998bf2)))) (q (q (q (w 0x188c329849c9147 0xc3422f84b70776 0xd460558350861b 0xefa452c2f30eb9) (w 0x13ac49584b50132 0x187c3af89fa928f 0xbcc1c183bf0c3a 0xe84105849893f7)) (q (w 0x82e3af87110c02 0x127a1d0c2b3123d 0x264380449f90d6 0x221644280088133) (w 0x1c521dcc3b90941 0x25e416b491f84c6 0x2b5e20e869c92f3 0x2b660a1828705d5))) (q (q (w 0x1c2a007c00f062d 0x12bc0cc466b8cd6 0xaae1558aba95b7 0x13f43af87110739) (w 0xe0c1df89fb0c3e 0x13f41ce49fb85e6 0x82e3af87110416 0x290422884b51255)) (q (w 0x82c30f864f1002 0xc1c275838305e6 0x17d45298102873b 0xbcc4fd820b0186) (w 0x82a081c3070706 0x222429a420b85e6 0x1de413181a10a5a 0x18942cb868d0e2a))))) (q (q (q (q (w 0xffc200840d0c4e 0x19ac43e83bd056a 0x7c4048838308b2 0x14b42cb891e8343) (w 0x21f41de83ff0c4e 0xc4a1dec0910706 0x82c30f44018f5e 0x103618383830fce)) (q (w 0x1c6c3d784a30775 0x71c0d543bb8e4a 0xffc17581ab85ce 0x128e107839f04c6) (w 0xf435d8a2d0311 0x25403d89051372 0x172430884a30d3e 0x30c55a83bb0b62))) (q (q (w 0xc1c20681770c86 0x1a7a01ec1f10706 0xf6362803d04a2 0xedc1cc847507d1) (w 0x10ec0d588908777 0xa6c1dd8ac10296 0x91c49482090d66 0x26420d5c6a309de)) (q (w 0xe0c0d583bb82ca 0x128e1b688b48357 0x1b7c35a853b12a9 0x1b2a29ac4dd09de) (w 0x254206853515aa 0x6ae01e81ab04a2 0x6ac29ac3830775 0x201420686e88357)))) (q (q (q (w 0xf40d586a50db2 0x19042dc8400807b 0x6ae0b284970c96 0x40a200c29b0e95) (w 0x25403d86bf0286 0x133c3e1410384a2 0x40e1ce8102881b 0x1d2c22383f10989)) (q (w 0xe76284876b128a 0xe721f8c70d098d 0x94456a876b081a 0xa6412883f0873b) (w 0x14d21cec399073a 0xf601e869f0206 0x14242a4836111c9 0xf601e86c48207))) (q (q (w 0x1dd4494848907d1 0x93414a88af0f12 0xbcc3d143618d42 0x17e432985d887e3) (w 0x103630f86230e22 0xe0c36a82f30fce 0xe0c1f88447860e 0x1b5a262c25115aa)) (q (w 0x9441c184c507e2 0x176622386d6898b 0x94456a84c5052a 0x190e06189b8898b) (w 0x137429683ff14dd 0x2b323c4c4c50e2b 0x5dc1c184470c86 0x1e2414a86d70da2))))))) (q (q (q (q (q (q (w 0xe641b084c509de 0x12244734361876e 0xfa4223c29510ce 0x166412683b71252) (w 0x1226350824d052a 0x2b5408088670bb1 0x1c54262c2511456 0x1b440bb86128bb3)) (q (w 0x131427785d9052a 0xe641b0807b0912 0xe745614361807a 0x14541b0853109d6) (w 0xf62b386c5007a 0x1c2c27e862509b5 0xe0c06681f1077a 0x1b0c06681a086c3))) (q (q (w 0x13ea0d0c03d0ad6 0xef6123839d87d2 0x3a41db83990342 0x68623a856b007a) (w 0x1c8a244c24d0739 0xe6424486d1019a 0x15ac23a80e9076e 0x1d411d448988b2)) (q (w 0x9840c980bf02fe 0x260c41388e70236 0xa540fe893f10ce 0x122205fc2470ad6) (w 0xe6423a81a1077a 0x15ac01e80e9076e 0x1e640b287788237 0x117431541a18bae)))) (q (q (q (w 0x24429a426188be 0xfa412689288913 0x111c27d44c58daa 0x3345664447849a) (w 0x176636884db82ee 0x1764126829507e1 0x176603d856b0706 0x17642238a370da1)) (q (w 0xe0c1db8399098a 0x1316244856b01d2 0x3a41cc80bf0d81 0xf408d8489098a) (w 0x93414a8598817f 0x8543c5839e8237 0x192c32485970746 0x5943cf84a5092e))) (q (q (w 0x13742b580910706 0x46a262c03d017e 0x176636085998ad6 0x2fa309c24d0d81) (w 0x1cba05fc4c50bb2 0x17442d483a311f2 0xe0c1b081650ef2 0x191c30343618122)) (q (w 0x14ec3a544c58c2e 0x13143fa839f07fe 0x14240b2879f094a 0x204453644c58dc6) (w 0xef4262453b846e 0xe0c1db839906c2 0x11d405f856b01d2 0x18ca1dec03d0122))))) (q (q (q (q (w 0xef4309427984f2 0x3a41db8399073a 0xe7623a856b007a 0x1b5a1dec2950d81) (w 0x13bc37183610236 0x15ac01e839d09d6 0x122401e411b817e 0x1bf422386d686c3)) (q (w 0xaf4360439d8ad6 0xd8408d80bf073a 0x7c40d0822e8237 0x166436b41a1819a) (w 0x13bc37181770342 0x2fc01e811b09d6 0x12fc3ea403d8d8a 0x181a05fc28f0546))) (q (q (w 0x28aa08dc2150f5a 0x54443341a187ce 0xc4a147c24d0ad6 0x5942ed857d0ca6) (w 0xaf606686c28547 0x29921b0c8210429 0x111e158839d8546 0x16e43a28aaf06a5)) (q (w 0x32c32c80ed0b12 0xbe431f86350102 0xb343ab872d05f6 0x12941ff875d08fa) (w 0x11641c1852b0a5a 0x7ea076c03d0276 0x1d14000835304b2 0x32c32c85c50c02)))) (q (q (q (w 0x18dc31a8081011e 0x11f416687570e5a 0x20ca000c4590706 0xac42cf82d70ede) (w 0x17d41d188f483f7 0x29f410583070c92 0x159c29a838305e6 0x96618385948417)) (q (w 0xdba105c20b0d81 0xc5c18a831d009e 0x183c31783071462 0x2542fa8533141e) (w 0xe0c1dd82f30cd2 0x1eac24942f98a2a 0x1b0410582f885f7 0x13bc12484fa8417))) (q (q (w 0xc763c7820c85f3 0x2afa1a9c263094a 0xfc07b436f8b12 0xf9c0a28492807f) (w 0xdbe067836e8777 0x2a22244c25b0549 0x44a262c051025a 0x10c0c443fb87f6)) (q (w 0x14e02980088a67 0xf4a29ac01f11e1 0x13b431643d388da 0x18061ec88588bb3) (w 0x2592307c3d514e9 0x67c2e145578aae 0x18b61eb8a688b87 0x69a05fc555017d)))))) (q (q (q (q (q (w 0x7f455e41a78aca 0x5f6068817c8acb 0x1cca189c1650625 0x137c317c3ad0682) (w 0x1374219852907c2 0x2612321c56910da 0x264445f86110306 0xc1c1c182f31106)) (q (w 0x10443c9869c8307 0x4ac467470b87fe 0x9161228a5e8e2b 0xfc2397c2590d55) (w 0x159c1c182a10156 0x143456d40ab849e 0x28aa1f8c52d0a5e 0x1cce36c86e309d6))) (q (q (w 0x1d763d7857d0625 0x1dbe26e84e5047d 0x12823bcca810c21 0xe0c16647898a46) (w 0x1dac4408aca859b 0x90c45d88c70436 0x1e2e3e285a08437 0x1a7210dc1fd0435)) (q (w 0x1cea3c7c1350276 0x13f4076473b949e 0x196437189870002 0xf409d808f149e) (w 0xe6c24d40018116 0xd2c3ab864907fe 0x1ec1c186e308b2 0x1afa076c03d0276)))) (q (q (q (w 0x22c04786b50e76 0x126e0bb8acc8697 0xca41a4800101da 0xe0c2b3818f085e) (w 0xf4104834b0542 0x1abc39786a28003 0xfa4122803d0002 0x126a000c3b70732)) (q (w 0x1aac36f80cd0706 0x82c1f482450002 0x60c18399076e 0x174c076c15b0c39) (w 0xf416788c30186 0x82c124807b09de 0x2b22122c0010306 0x159c1798a6f06a2))) (q (q (w 0x21021a5c24f0706 0xe0c1798a6f06a2 0x159c01e825906a3 0x20a1a5c34b049e) (w 0x1aec537817d061a 0x1bf436f83830156 0x410582450696 0xeac53740018306)) (q (w 0xe641db83e90f02 0x1f7a041c5530a12 0x2ae2a984eb0c12 0x141cb417d88a2) (w 0x136c3858a6e848b 0x154c28483830106 0x32041c0010416 0x2202006ca4f0022))))) (q (q (q (q (w 0x10445374011851a 0x912006c209001a 0x87c274816d07ee 0xaa4006866b03de) (w 0x12fc342854908a2 0xedc4b783510f4e 0xf416785090732 0x1ec10d84eb01d2)) (q (w 0x20c12780110aa6 0x6000820b0306 0x1b2a006c0550209 0x6c44ae40018002) (w 0x10bc29782210a1a 0x15a421d877b0542 0x424073816c807b 0x1384331821f1052))) (q (q (w 0x93c1f388050f66 0x1ec01e83b7124a 0x610580010306 0xca201ec0950d69) (w 0x20e21384370aae 0x39e3f1890d0331 0xccc0c1c2650b85 0x17e431f82150c0e)) (q (w 0x16ac0eb87990e22 0x3e44ad85a30b4e 0x1440b288428417 0x14409d820a8437) (w 0x1c4408d420b82ca 0x3ca08dc1650f32 0x256410842218e72 0x882122c1f5018e)))) (q (q (q (w 0x18ca110c38b018e 0xe443cb428d955a 0x46c40642a1814a 0xd2e22089ae8667) (w 0x1b1a1a8c0210769 0x19c43a043978002 0x289434e43ab8a12 0x10be44c85a687ef)) (q (w 0xbf224dc26712ed 0x66c16d433b8676 0xfda0cdc26d042a 0x62a1fbc26304de) (w 0xc2438944db83b6 0xcb418b43098082 0xfe065803e8aa7 0x25b2184c0cb0611))) (q (q (w 0x155e16d82d7055a 0xc96191832508e1 0x26e2bd859b0135 0x1faa2bdc38b14e5) (w 0x24722cdc2b702e2 0x181443f45c381a2 0x10cc303c4931452 0x2312304c56d07c6)) (q (w 0x187608d866900f6 0x198e334885d0429 0x1302335c2fd13f9 0xb8e144852705c6) (w 0x13062528711092d 0x149e128824f0da5 0x7c40bb878b01e5 0xd642384671819a)))))))) (q (q (q (q (q (q (q (w 0x4bc04489a286b3 0x83a342c1f1019a 0x16843cc871b0e7a 0x19c2385c0f30b46) (w 0x2a62338c089025e 0x974521472f86d6 0x10ac1c783ab054a 0x2a2c4c285c88e73)) (q (w 0x28aa39dc1f102ee 0x1c34480473d87ca 0x11c446b477b8532 0x1d2c257842b0e1a) (w 0x1d2e275877b018a 0x13ac3bd88a30e19 0x1a54027871c8ef7 0x1e2e0d586c08e3b))) (q (q (w 0xbb42db80690e3a 0x134c1da8381094a 0x71c22080ad13ae 0xbe412d82c90b0e) (w 0x1a6255845107ca 0x29942ed86531181 0x2a1c54542c982ee 0x192c32085970e36)) (q (w 0x1ad40b2826f092e 0x110436082c90e66 0x1a4062852d094a 0x12ac228836306ae) (w 0x200c1548329097a 0xedc1f282f90c0a 0x13ac284853108ea 0x16dc1d940698b06)))) (q (q (q (w 0x81c1528005014a 0xeac3a084e904ba 0x1424194842b071e 0x200a062c58309d6) (w 0x244c0da42078e72 0x31405f8587040e 0x13ac2c18475076e 0x11c405540c58a12)) (q (w 0xedc062852d0856 0x2ae2c1850908ea 0x31625781a909a5 0x29942eb87991515) (w 0x2fc15486c303e2 0x98c12d80c5054a 0x12ac1ab84eb0206 0x1ad20d4c0ab097a))) (q (q (w 0x1a7a103c6d904de 0x14a212dc6b10d0a 0x262c295425d8c5e 0x98c39d86c2854b) (w 0xa9626e8251054a 0x59429584c10bad 0x137439d826314ca 0xbe415282a90d86)) (q (w 0x96a152c3e50e7a 0x6aa1c7c2630536 0xe3c29583ab894a 0xe3e27786c309ba) (w 0xece34f86710d61 0xecc22083ab1419 0x11c626c87e68767 0x19042cb871b1516))))) (q (q (q (q (w 0x5bc52544ab8c96 0xb8a260c2370472 0x10ac21e832906ea 0x125c25284c1144e) (w 0x59413182dd0956 0x14f2171c307105a 0xca41ba84d3096a 0x14ac215843d09fa)) (q (w 0xaa443884af0a5e 0x7ac18382e305ca 0x1a8c123882d02ae 0xedc52684750d5e) (w 0x1c6c238892085c7 0x3e42d185a10f32 0x224097830700a2 0xecc17186cf0d62))) (q (q (w 0x21c429d42e3871e 0x12bc27286c3048e 0x110414d8a0d0a5a 0xa941c783b305c6) (w 0x644022880a85c7 0x166c0cf82b50b7a 0x1fac0c381f90b86 0x29ac53882a30356)) (q (w 0x1160b281f102ee 0x6420fcc42f01f1 0xf1c54542b58376 0x14b21c7c1f10356) (w 0x1dbc0f78a2706a6 0x1934428423f847e 0xd8407c43539182 0xece137808906c3)))) (q (q (q (w 0x1abc0f880cd1491 0x11044d843c78dc6 0x137c27b825c885f 0x19dc18c425d89ba) (w 0x13de3c4822e88e3 0x13dc22884d9128d 0x14be18381770e46 0x1abc2758a1d0d3d)) (q (w 0x334297453d931e 0x1644361452f8a7a 0x136427b452f8a5e 0x166427d45938b26) (w 0x22b40ab4599849a 0x14ac3d384af099a 0x26fc11184e5003a 0x239c15d83a905ca))) (q (q (w 0x263c4b088670022 0x4614a824d0b32 0x28543f2401d8d8a 0x1c44219861d09c6) (w 0xb84303452b82ca 0x26d410a42e18866 0x181e0bb88c08b87 0x126230ec0b30e2d)) (q (w 0xfc2317c16705ee 0x227c46042898512 0xc1c38d87af0782 0x18143fb873e87e3) (w 0x10cc011866a8c9b 0x164e06685928cd7 0xc1c2c9467182ee 0xe24336459382ee)))))) (q (q (q (q (q (w 0x19de03a80bc8cdb 0xeca342c3e505f1 0x13ea38bc12d02ca 0x1a7a38ec4ef048e) (w 0x193c30347238342 0x1b4e39186d30a56 0x6860d0871d0d45 0x1a94391c6850db1)) (q (w 0x1b4a0d0c3e10342 0x9740d08643047a 0x19aa0d0c6430866 0x266c29684ad09c6) (w 0x27f211ec43305c2 0x266c29685b709c6 0x1e2a12ec2190176 0x182407f873f094a))) (q (q (w 0x190c219822504a6 0x1b0a170c3e1059e 0xfdc10a46098d0a 0x19ac32584e30b2e) (w 0x59425284ad092e 0x1ce632387ec8da7 0xa341d685cf05da 0x266c3f2826309c6)) (q (w 0x58453c81868e77 0x1ac2cb87e1041a 0x7c13183630c96 0x122c24b800b0036) (w 0x129426785b70a5a 0x1cfc40c84e306e2 0xf8421989c50c9a 0x2e29585b302ca)))) (q (q (q (w 0xdc41768ad30915 0x271432688190702 0x1aa39ec3e10866 0x122c0aa801b06c6) (w 0x28a426785b70a6a 0x193439f881906e2 0x10cc12e43638866 0xd8e14f836284bb)) (q (w 0xe3e32b8597071d 0x13641df44cf8c0e 0x39e14f80e68a6b 0x19362dc8177145d) (w 0x12bc22087d5040d 0x1424131876b0a5a 0x562568014895f 0x1202296c49b0ddd))) (q (q (w 0xb62377c36b082a 0x1cfe15782d983ae 0x4d4358452d8a5a 0x136e02784da8e83) (w 0x46c294807b1445 0x1dbe4b086c08ed7 0x196216cc2b305b1 0x15ec5514789808e)) (q (w 0x1e2e02388ec8af7 0x11fa3c9c047109d 0x1e5e3a2871b1296 0x1e7e13981d905b5) (w 0xc5a0d9c1b30331 0x1c041838381131a 0xdec1ba83288f47 0x1eae09582e88f4f))))) (q (q (q (q (w 0x2a7a3d9c36b0641 0x7043a747c3819e 0x70652088c10b76 0x1d3e046807f0b15) (w 0x34a3e2c3070c29 0xe2c52340d38716 0x245c42285888717 0x1fae0cb80e68fab)) (q (w 0xa9636b82a50dd9 0x1c041e0893701a5 0xc1c3b5861f0c9e 0x24dc02580d28ed7) (w 0xb440c587010782 0x16e438d87af0e1e 0x59432586410956 0x270a069c459060e))) (q (q (w 0x101431384b7124e 0xc1c39687e70132 0x149a04cc13508b2 0xb4628489f7099e) (w 0xf9416880450549 0xb8a022c6c10ace 0x1b7c36887330a62 0x159c1f282f90db2)) (q (w 0x159c0344045808a 0x14242b384ce854b 0xb4403486d485a3 0x1a602282cf0ace) (w 0x17bc2c481350a59 0x275c32b804b0d7e 0x344067860706a6 0x96426784f709c6)))) (q (q (q (w 0x3460f8830702ee 0x5dc30385230fe1 0x1b5a068c0d10dfa 0x34436a83070b2a) (w 0x1a4022856707ca 0x6341c4892680d3 0x26609a80990692 0x10f410386b50652)) (q (w 0x12943b583ff0882 0x125c31782ed05e2 0x1b8c22c80d30fda 0x1b7c3688165054a) (w 0x1814074851500d2 0xb3c2b383e505f2 0x14242674045808a 0x1aac17186a480d3))) (q (q (w 0x159c02280690b26 0x3462c986a080d3 0x131a034c04500d2 0x40c3a542a58ef6) (w 0x13ac29883b71212 0x1a603485670d8a 0x1a42b382e30d89 0xfda034c6c10d96)) (q (w 0x11f412d8635045a 0xaa41ff844102fa 0x282c193810312ae 0x13ac28480ab0352) (w 0x1aaa0bec583059e 0x1140be822d8b26 0x9641e3417d80d2 0x5f4116822502ee))))))) (q (q (q (q (q (q (w 0x3442b3804500d2 0x12bc3fe40d1808a 0xaa43ef83ff08a2 0x282c08184bd12ae) (w 0xb3c27580ab0352 0x1b2c068804500d2 0xca413780988157 0x1104215843d0d3a)) (q (w 0xbb4178876b07fe 0x125c24c862f094a 0x1abc0b2845901a6 0x16e40b040998a2a) (w 0x12ac3f383350c4e 0x196c3018abf0712 0x202c2c4836706d6 0x2340bc81730fba))) (q (q (w 0x82c1a9845900fe 0x14409d83070dc6 0x29fc0c1849681a7 0x1c3c2f3864105ae) (w 0xdac1a9817302ca 0x14409d83070fba 0xffc336872c8207 0x1b3c08182a9047e)) (q (w 0x1c4c1b3836b0186 0x59409d83070fba 0x1454105808d00fe 0x1441a9817902de) (w 0x34c27783b7149a 0x2ac36585150132 0x159c068804500d2 0xe242028762808b)))) (q (q (q (w 0x1a604386590642 0xab40b0859d1111 0x1c3c2be863f1482 0x16842d385ab0f5e) (w 0x1b02034c06901f2 0xb843044045808a 0x1cea043c56d0342 0x2304369817902e6)) (q (w 0x14ac005864f00f6 0x15b404383e10342 0x1e8a005c0450866 0x17d430f80f90e2a) (w 0x1cf4295807b0b46 0x1442b6843307c2 0x2e360800b008a 0x21cc037802f00ad))) (q (q (w 0x22f40e881c702b2 0xd941b680e70d22 0x18d423e847f07fe 0x7f427784c107e2) (w 0x11642ca87cf0d46 0x1aac34e81350a7a 0xedc4c7801d0022 0x2c4b083070412)) (q (w 0x21e29786ce808b 0x1c4c33880690d69 0x11643ee836b06ce 0x1564028813b060e) (w 0x14c422c87130186 0x2584183813b010e 0x4436580510016 0x159c005801d008a))))) (q (q (q (q (w 0x166412e83628023 0x25841f08643131e 0x15b400884330016 0x91c3de400b8022) (w 0x28f426c87a48023 0x1c7200ec16505e6 0x1f5c1cf40458aee 0x21e0b8817480d3)) (q (w 0x180c55b840b0135 0x5ec24f40999016 0xbd43d0409b856e 0x133429440ab82c6) (w 0x109c245850b084e 0x34e09b869281a3 0xa6447b41038d8a 0xb7431c887082eb))) (q (q (w 0x5ee11d823509ca 0x14442881bb0315 0xbcc24a417d82ca 0x68600086c88307) (w 0x5442b8889d1489 0x21fc52d41a987ba 0x6a424684631452 0x6a62b883dd02a2)) (q (w 0x3420ddc4671365 0x137447540d188c6 0x38e00180e28417 0x16d2116c05112d5) (w 0x8fe09d81d904ea 0x96e49a85e10b79 0x1fea12ec0b91329 0xa6612481430aea)))) (q (q (q (w 0xbe215bc2030575 0x702168c3e70ae6 0x1ebc2d683bf07da 0x16841a687110e36) (w 0x1c4c07b84710b46 0x1d407242e1860e 0xb8e2ba871c81cb 0x250219ac1370ea1)) (q (w 0xcdc20f434987be 0xd8e3188460866f 0x3743008931079d 0xf1e1ec838d09ea) (w 0xd3c182c3050629 0xfb62ba89c0862b 0x721f8c7bf1535 0x1d742e743f78122))) (q (q (w 0x1094246440b8b92 0x10d412e441f88c6 0x204047858884bb 0x23e1eb83b08103) (w 0xbaa212c05114cd 0xeb2213c2e7087e 0x157c3ca442b87aa 0x12561f087c888c3)) (q (w 0xe2255c3e705f1 0xdf40a9446388c6 0x135445241538af2 0x20c401b88aa895f) (w 0x15fa01bc1fd0482 0x28fc1d844c780fe 0x88e11183b1938e 0x1e6439488531515)))))) (q (q (q (q (q (w 0x133e3888a12899b 0x211a1d9c12d0765 0x941a844dd82ee 0x1c41ad806686a3) (w 0x77e0ef828680e3 0x172a143c1771491 0x23a1adc45706ce 0x8404744f7871a)) (q (w 0x2aca010c38d004a 0x10c44e940258f06 0x23c20f8328811f 0x1dc090408f913a) (w 0x9f410a441f80ea 0xfd408944318112 0x5dc151822e8227 0x59451e43f583e2))) (q (q (w 0x8f62b8823c8a4f 0x1eda295c371134d 0x2a2a297c7ed02ee 0x112a29ec1f10816) (w 0x2122225c323064e 0x8b423f457188b2 0x15e643588ee845b 0x15e22bfc14f1341)) (q (w 0x195c2ef81771232 0xc05e457991de 0x165633b83f8817b 0xeb401185b70695) (w 0x15ac1eb838d0882 0xa0e0a382828b33 0xc5a2dac9cd0941 0x103c166430b8616)))) (q (q (q (w 0xade15b82e4859b 0x172e0a188b715b1 0x173e03d82ed09ed 0x77e44881df1151) (w 0x18c63b089e70621 0x10602480411015 0x1df231cc4f511e5 0xc8c3da465b8e06)) (q (w 0x11bc278892a8cdb 0x37c11d4671897a 0x180a350c4f5040a 0x116425b8701152e) (w 0x2c605888d08da3 0x26ea369c66d05f9 0xae236ac9cf0fb2 0x70c283877d04ea))) (q (q (w 0x179427f853907e6 0x1c05e42b98bfe 0x141e2aa8582817b 0x152c0da81d30fbd) (w 0x1b5411341b58a12 0x74e1c683d70046 0xeba29cc5550369 0x23426343af94b2)) (q (w 0x160e22c8796898f 0x1b422f2c1351421 0xf0417b8389126e 0x19442d684990e02) (w 0x1a1c34487110c42 0x1b5650f830708b2 0xe2436882f7001d 0x29041e085ad0052))))) (q (q (q (q (w 0xc1c36a88c10e02 0x1884343871108b2 0x3e34486510bee 0x230a310c3930fe5) (w 0x19460fe88290ce6 0xcc2339c55d0f01 0xb6c16b8521037a 0xa02198c9350bc2)) (q (w 0xfc405428184aa 0x5244d545218f16 0x1b02368c4690d13 0x67c28d425d84ba) (w 0x270216ac27505aa 0x93443a456b8ad6 0xe4e1c984628dab 0xd6a144c56f0511))) (q (q (w 0x1fc122435b8606 0xcbe1978422848b 0x2aa211c9b710d1 0x436640ab812e) (w 0x1b5e20e86b088c7 0xa9a38ac7a91165 0xfac28e41938326 0x15cc4d042a78a02)) (q (w 0x616499818487d7 0xe627884690071 0x2782280c56d1335 0x91c3fd40a5814a) (w 0x1cce233852a8a3b 0x124239dc24f09f5 0xc2a39ec48d067a 0xc5430188db0082)))) (q (q (q (w 0x10923a5c385070e 0x10961c183bf0e6e 0x6de1c181b70f89 0x16842d5863f0b05) (w 0x1d460ed89728e6f 0x2cc05880191431 0x2bc05088848033 0xe1c31540a183fa)) (q (w 0x2be1d2839f070a 0xa5a058c1fd0f81 0x144382424b8496 0x3cc3c480f8870b) (w 0x1042a9831881e7 0x12ec32f86610b76 0xc66181894e8083 0x11120f4c1e912d1))) (q (q (w 0x2a921c3c323064e 0x77613a81d903ba 0x179c2f6863b0b05 0x57e0af823e873f) (w 0x8fe1b383030fb9 0xe2622983890ec5 0x32222c36708fd 0xd3c190400d8152)) (q (w 0x17602e806c8153 0x5c42ef85b90309 0x5c612586c080db 0x10ba0c2c81b0d81) (w 0x1044379424b9446 0x154e1be806e869f 0x160e0fe824313fd 0x1b322ddc04d0321)))))))))) (q (q (q (q (q (q (w 0x95c2dd41a18342 0x14f40c3819f0b36 0x6ac5388a6b0546 0xb3212bc17702ca) (w 0x269442f42cd88b2 0x16ee12086c08b37 0x1b0215bc2b70a75 0x24bc360453b9126)) (q (w 0x23e1ea808e8c57 0x44e09081130251 0x15bc120829511cd 0x16dc00f81268243) (w 0x49e125850d0a16 0x4a620784170d71 0x2a0a120c3970d91 0x2afc2ab424b8826))) (q (q (w 0xf6c068429585b2 0x135c3b243978ad2 0x142e00086f689af 0x14821d9c0510765) (w 0xde4249438b8716 0x9d613a85c08aaf 0x11226bc4d7041d 0xfdc372404587c2)) (q (w 0x5943cc86628cc3 0x1bde22082268cc7 0xcd204ec09d0d81 0x1a7219ac0910ee2) (w 0x1984352470587ee 0xcd619a86928cc3 0x84e0b287390425 0x93436083f70d45)))) (q (q (q (w 0x1d7604886c68e73 0x8a2f2c5e50d69 0x2884366442d885a 0x7c429347618002) (w 0x41400680528ec7 0xe341eb83ac801b 0x41621683f880a7 0x1b1a1d6c50b0de1)) (q (w 0x1b02216c0010016 0x133c2fa450b8b36 0x30c4db459b8946 0x1dae4de86c08ecb) (w 0x1b223b8c40f0d8d 0xd4450c477b819a 0x16821a8c9150176 0x5242ab4285850a))) (q (q (w 0xd561aa83628aaf 0x23fc41f89391011 0x177c2d5894d05b2 0xc621b1c2b10bde) (w 0xc0e22b83030e3e 0x1e4238fc4d90fa5 0x11f23bec2b109fe 0xf5c36342298452)) (q (w 0x2484075822e8f07 0x16cc2d887990e4a 0x8be02881f110a2 0xc72178c2f10c05) (w 0xfdc363431d84e2 0x12440a2844c8b63 0x51619383230916 0x155a191c4ed10f1))))) (q (q (q (q (w 0xa4c360444d8872 0x93612682968527 0x1b02002c00501c5 0xb4c36040e3931e) (w 0x1c2450282b885a7 0x1bc3ac80568573 0xa9e153833080af 0x1cea05cc0b90d81)) (q (w 0x1eec2d143318aba 0x12fc4f185488923 0x152406284888aaf 0x100c1c444898a12) (w 0x7cc0de865a8713 0x100c50182db09b2 0x1c6c2f6820f0336 0x16842d487990b1e))) (q (q (w 0x6f609d82710b46 0x163a2a4c54f0d81 0x6f62d181bd0826 0x153e193846d0c61) (w 0x2362100c2010d81 0x209c360458f8492 0x5d62b781748c63 0x66e09680890335)) (q (w 0x1b0214ec29d0d81 0x87c360424f849e 0x5ae0b586c0843f 0x1b022b7c7070d81) (w 0xa44360421d843a 0x2ce05986c08523 0x1b0205ac0b50d81 0x2ec36042198432)))) (q (q (q (w 0x90e12186c08177 0x1b020fec1fd0d81 0x7fc3604217842e 0x94e104825283ff) (w 0x1b022eac5d50d81 0x174c360428b8516 0x196e41886c08ba7 0x1b02383c8b10d81)) (q (w 0x6b436047899052 0x1e5e3f186c0835b 0x1b023d0c8bd0d81 0x244436047a3911e) (w 0x1ed647086c08f4b 0x1b023dbc9230d81 0x260c36047bb927e 0x63e0c786c08f83))) (q (q (w 0x1b02053c0a70d81 0x1e1c36043c38786 0x1f264a986c08f0f 0x1b023ebc8cd0d81) (w 0xa5c36045598ab2 0x1f664df86c0852f 0x1b023b3c7670d81 0x281c360478d8f1a)) (q (w 0xa7e14f86c08fbf 0x3023f1c91b0d81 0xd1436040c18412 0x1fc652e86c0868b) (w 0x1b022c3c2090b0d 0x1ee436041a7834e 0x1fce56886c08f73 0x1aca2b2c5650d81)))))) (q (q (q (q (w 0x1dd436046b38412 0x28e05186c08eeb 0x1b022c8c5910d81 0x1874360428f851e) (w 0x1fae3f586c08c3b 0x1b02073c0e70d81 0x218436047818f02 0x19de10486768ff7)) (q (w 0x1b02400cab90d81 0x1b5436042238446 0x200e4ba86c08dab 0x16523c2c7850d81) (w 0xdc36045958412 0x19ce33986c0806f 0x2f2328c6510d81 0x2c436040bd8412))) (q (q (w 0x28605086c08163 0x1b0200cc0190d81 0x48436045838b06 0x1cee39d86c08243) (w 0x1b021a8c3510d81 0x9343604805921e 0xcc619886c0849b 0x153a104c2090911)) (q (w 0x3044b3448987ba 0x14dc1aa87088183 0x9a413a435589fe 0x21c299858884d3) (w 0x9d6121856e810f 0x17ac38d85850715 0x1e7c54d438b8bce 0x17fc301838b13da)))) (q (q (w 0x10542028459026a 0x202c48b82208717 0xab454d85bd007e 0x27b43cf82d90f16) (w 0x4d41c5839f0e6e 0x1f4110438b88b2 0x1e6439484d680fb 0x12c157836e8443)) (w 0xb24524853d004e 0x9e0f8817706a6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(2,100065759912069),(5,16980287575),(6,534838459797035636284502196369),(7,1724948484660666455),(8,140202229637303),(9,1612320556127264812),(10,5132036476173130536090726915252366),(12,65289853400911828973822004),(14,5704687636),(16,118211795525765),(17,990910679573217413),(18,74356059178275094559817878),(19,47833118335029),(24,65289927187904617560219783),(27,1148524020133584948),(28,9408852906269715611783),(29,13826056359),(30,6715317451105015078933),(31,1261055726567235591),(32,6652942344438660074442457247588370),(34,123709353894071),(41,120960709206212),(43,62870636594534175841828998),(46,62871706577752443885592718),(47,71334187369106840803901585),(48,855785096551391255),(52,102770058275970783923052564),(54,1950088878577016868),(56,7637744768020833730696),(62,3468379716619109343251),(64,1824004580007124998),(65,1148557009711014109),(67,1002820894471879542148264247300),(71,1153045214095122592),(76,2535531480880623379406947543465988),(77,572024230267772975),(78,53332085735449),(79,707149264137011332),(80,74356280539203977664962612),(81,846777895552704564),(82,990910679572783251),(83,118761551192116),(84,1837665466588995660),(85,382851051860410373),(87,12544200348022692020230),(88,7932928714642998607924),(89,117108257234996),(90,86321663090740),(92,117108525670452),(93,117107988668468),(94,702645114753835061),(95,1148557005885464733),(96,534854176828846334940351094837),(98,9445872507300859060397),(104,9445872500154771898583),(105,79169199546393),(113,140751783796788),(114,963853893275656326),(115,1153060607593136180),(118,90715548459030),(121,15090697708020980457492),(129,105562780213273),(130,7969952822025702842516),(135,29319919473846178935898120),(137,56826376431345253139759244),(141,15385737618081358192660),(144,1139531664957300788),(145,8301958157414907936913),(147,42540427936264568499138914629830549652),(148,954848891298914397),(153,85771571437601),(162,5192920848324896140774745310879897),(169,1013430876934512785),(175,37782510824066177831075845),(176,162732083355656),(181,828757449729155124),(184,1148524018590228532),(186,139102986444973),(189,5192923330550765209224689308934294),(190,162731278065689),(193,23891640405),(194,106115557081140),(198,29319919527907518755242016),(199,139101979516980),(200,2361444477154332344336),(201,1135012671898640540),(205,96725429056282854917644313),(208,14362312789),(209,4575283472122610548773),(211,77077322904563871630131252),(212,1139534415212847257),(213,7248207925),(214,623979815286658157105034461236),(217,103916332499085),(218,9445881522749001416924),(219,391859901389021204),(220,9297978721614351212598),(221,77379554463065167384281233),(222,5699666612955601886088450025922580),(223,24025374767),(224,13208436259812949999692),(228,77380661420849018577494191),(233,122060556394709),(238,563017027993051168),(239,77378373727311666556936337),(242,77378373745327715944472721),(244,12483698833),(251,314465485176778209904411656236),(252,2951794321361308123144),(253,38386863053417298511839264),(254,12282388532),(255,12550823988),(256,12013690932),(259,7084369465202650300469),(260,42540468506038256706775684645290999861),(261,1130522268155822230),(265,562996687229329437),(267,101716839276596),(268,103916265185332),(269,238718270189019156),(270,846777896961998900),(271,828760198978109492),(272,126035128867268016761905172),(273,65289853518024663893180468),(275,120960709206164),(276,38387453493361539474243616),(277,1396149973305188390),(278,3579091732647238639638),(279,247727119113920537),(282,855785096552431766),(286,9335065929974743048377),(287,3579091736498683510792),(288,16980295892),(289,101717107744820),(290,3209972179399069605907),(293,38388006958735794878496812),(294,140200685862964),(295,12416393268),(297,864792845495762997),(299,571992340739563545),(300,572010484829003831),(301,980563370873363775201135149088),(302,1013428127953821748),(303,66498963579883003948712076),(304,38386900045998382567800838),(308,1842040971433844782),(314,9076653868809882615860),(316,93089501958331362562965510),(320,32945590051500394952376348),(321,9445602263833815261329),(322,10367642178258853093398),(323,47832447205398),(324,139102986444974),(325,103915527053364),(326,93089686457301146481623046),(327,1139534413736124468),(328,106115557072948),(329,106115556941876),(330,14906410433261427138592),(331,1148524020200898612),(332,106115154288793),(334,103915459944500),(335,1153060607593127988),(336,1139529467276009619),(337,20871307317),(338,1148557009710751928),(339,63144820480370397701593158669098778656),(341,1819489987813892140),(346,2361444477154198085648),(347,77380329122719726585708727),(348,7748194943147316844747545991684140),(349,12953534641),(350,100061396803607),(357,4685765758937796444168),(358,38388006895679902000087060),(360,15100993689),(361,846777896961876020),(362,114859759342613973703311405),(364,1441221704109383712),(368,38085775395710007836327944),(369,14497095863),(376,217709342736453),(380,140751985369241),(381,633893310309008307950621294620),(385,436896997912526856),(386,180325276311620),(388,423386195876323335),(389,180324470423559),(390,69824827506767),(393,196832446046261),(394,196834593726532),(396,1477234009930588168),(398,4612172442924828999716),(399,106115288473652),(400,224306412503116),(401,1013430327178879174),(402,123160269340877),(407,37480131907821365780660252),(408,9408947486809759359028),(409,633901772789011426849969045512),(410,43524465745386145598177305),(411,32946770778245046251143196),(412,129661279064764051601522700),(413,14027366532),(415,1153060606586691772),(418,140204712665140),(420,139102650826905),(421,9445872506201683009693),(423,9298113844446847803421),(424,8117540287062052216884),(425,47832312889352),(426,945824578020921707974638534718),(428,42540468468897032697223974051252781232),(429,436896997912608790),(430,5152341173534926822957440892027030),(431,16040648838),(432,18135842811238431282331656),(433,8782597832933219882372891819638809),(450,3579091739244308406292),(451,1135030266232471759),(452,4612122917624860950560),(453,314466089861098491197576683545),(455,13245915305533063487541),(457,9076811514592278274183),(459,139103322202327),(462,4161200181),(464,115464222261428487545389103),(465,3514709),(469,15905251381),(470,1139533865390080096),(471,8117526774611486359576),(472,972894631594598548),(473,292763115253375001),(476,1612340899239739415),(477,9445746396615687774361),(478,139101174472756),(479,188022327492630),(481,1148540514955878452),(482,8043753310768959438996),(483,968391030155190406),(485,999917878962077846),(488,140204713017564),(489,1148538315932745878),(501,1013430876934242449),(502,14429986969),(503,38388006954232195318456352),(504,38386973868998526354579500),(505,1720444885033402462),(506,3691421718),(507,5704687641),(508,972894631594459268),(509,122608030015634),(512,1148557007965921437),(517,20737089589),(518,23019053124),(527,6936696433976968110220),(528,1148548761964495038),(529,609131789255712080813857357972),(530,391859900382388246),(531,77378373745327715944538272),(533,8302025743299115630788),(534,2072663),(535,9445872513898264404125),(536,11363757328497979400217),(543,105015844151461),(546,1585320401457242144),(547,69823350890549),(548,1135030266232471708),(549,1135030266232430748),(550,9445746394416463192209),(551,1585320401456799761),(560,1148536116775231672),(561,8322211925),(568,2951794321361308139528),(569,1144037465621504206),(571,9445881521099733713071),(572,38388006895667805359087654),(580,9408947486809961193625),(584,10367453012780516810777),(586,140202833780920),(589,1819489987679600669),(591,572024230267830310),(593,180326417072145),(597,140752589349017),(599,67627213619285),(608,74355948497810652570304599),(610,2398346971950109368340),(611,1769943792292634630),(613,140204242903217),(614,1878069770264739893),(615,27985092644),(621,162732083281937),(622,170427993726998),(635,118211795779732),(640,1139540463198052540),(642,1333125416105574408),(643,140204712829133),(645,534855084593248318369779728436),(648,77380661294714143680905388),(652,38388006945224996063715360),(654,1153027619761160349),(656,119996218165263984652132370),(657,2941239),(659,37386952523796),(661,1013431976714764495),(662,14906410399175895416861),(663,38487470825525),(666,188022327238678),(668,1148557009710989532),(669,1153027619761160244),(670,4026982453),(676,104465886789684),(678,1153061708313116862),(679,1148553159608303831),(681,8301827554674377605256),(683,77380661420849021664755887),(684,1144019870750523444),(690,77380661434346623454306356),(693,139102650900633),(696,38388006895682650913603616),(700,69826370846775),(701,123625283051928447866822660),(702,3481897),(703,9445746396616224612497),(704,37783433305411993916112928),(705,959367336950964276),(707,864795044049289269),(708,222652312633348),(709,224851335888900),(710,27985281092),(711,74356907723996135383269511),(712,140204712583220),(713,5838921753),(714,534854480019513913832874475573),(715,3547445),(716,1139528917520490653),(717,436895897662816273),(718,12987079838376621506589),(719,38385793119740276106379296),(722,2629913),(724,3514649),(725,3547417),(726,23891779661),(728,14227513369),(730,38487470686233),(731,15906414724),(732,3547433),(733,106115288719412),(734,217707194990636),(735,222105241501740),(736,224854020571180),(737,1607818055877165076),(738,229253879316557),(739,119302783664152),(741,77380661164109754017226905),(742,37783433282875301464260644),(743,118211794739221),(745,100616321007668),(746,103366375276596),(748,139103322169528),(751,3547447),(752,1711436584052072507),(753,1612482187155333152),(754,450657327019078901515644575798),(759,3547457),(760,13504629019896458035246),(763,3449161),(764,3481929),(765,3514697),(767,222657145061452),(768,999917329071923353),(770,139102919524565),(771,24025686071),(772,140751783796790),(773,195720318058549),(774,3542180230654153293840),(775,1139534415213011077),(777,12953526324),(778,180324605132825),(780,9297843613625530097688),(782,7859182273494391136308),(784,1139545960353554610),(786,3514711),(788,1134992872366907445),(789,1148539963723669556),(790,122060220833998),(791,2916357),(792,103366375022644),(793,93089501958331363569598470),(796,8191327264458147291289),(797,3514721),(798,11544076425),(801,139103322153144),(802,3449189),(803,3481957),(806,238068292837429),(808,74356022284786945529905204),(809,3481959),(812,1842020078028251140),(813,1148524020133707828),(814,7748194933777994114737284432904236),(816,954868684319883317),(817,15385575468153338036277),(819,7969822190145161576581),(820,27984953397),(821,9335065929974743187660),(822,139653010940109),(823,1139534415213011092),(824,140204712845519),(825,1148541614534615092),(827,5756068781163868618805),(828,972894631593811989),(833,3137845),(834,140751784042649),(836,9408852909568585605265),(848,968375087236694163),(857,702645110458195989),(872,9408852908468738433169),(873,1144037465621307524),(874,123709488111668),(875,85770296336469),(887,1585320400316006429),(891,1139528917520195732),(892,16576921686),(896,188022797295698),(897,1540284404713799759),(898,702645110458195996),(899,7969952822025031721012),(900,1720444885033271358),(901,232759023736076107084845989908),(902,140200686117036),(903,1860056471401324606),(904,3416421),(905,28412966809682178847457288),(906,77078097640791172657283238),(907,292763114783580168),(908,9408812373322977894598),(909,3383639),(910,140751985451191),(911,11437553328486693134374),(912,51682885287958),(913,9445692338023304790070),(914,3383607),(915,1531277205727518788),(916,3416445),(917,37783433305410893599178784),(918,38386973855493775927328800),(919,180326417145926),(920,1153061708313116883),(921,1013430876934693071),(922,1148541614803321039),(924,7121276478448709836854),(925,1153056759033831476),(926,9445746397715736666272),(927,1441187618577834016),(928,85768417058849),(929,1531274456680013844),(930,3383679),(931,38388007008273741445054524),(932,1153060609405583580),(933,886464203181861009505799839748),(934,51683221233749),(935,1842001386330562566),(936,2398355973652007231496),(937,106113677860960),(938,27716861990),(939,29319919527919614859411478),(940,7674638256168252850309),(941,1724931989905735712),(942,116551789518869),(943,3416405),(944,1531277205459083284),(945,37387086766100),(946,9076770979996205965335),(947,140751918014516),(948,4612235505416387600413),(949,846774596749393972),(950,14093884498192558989367),(951,1153060607123234868),(952,116556621946973),(953,86321931657268),(954,1112492474402766900),(955,162730137034759),(956,22884696102),(957,117651435364375),(958,4686035998006323896349),(959,140752589611192),(960,140751985369140),(961,14564384852),(962,959370087072161844),(963,117107988676660),(964,828760199582089268),(966,990910129816936500),(967,702645111263600673),(968,4612235510912603635741),(969,1261037034869563397),(970,140751918506168),(971,139100905914420),(972,3416373),(973,1153060607593390268),(974,1153060606586618013),(975,1441187617906622493),(976,9076626847213594787892),(977,65288783462737805420044340),(978,9335025395928627650612),(979,14631444625),(980,140200551833772),(981,9445602264933327044641),(982,1153060607592603709),(983,3383655),(984,2941285),(985,1837521980321570894),(986,126037453499309720930385972),(987,64986477986650875482259508),(988,9408663727593414115380),(989,1139516820878950452),(990,140202229637304),(991,1824027674583752780),(992,103366375342132),(993,1787976884513071108),(994,180325745983513),(995,1715904446934171668),(996,9408979023550479794228),(997,14020097521897922011165),(998,1837528577726980174),(999,101708449873944),(1000,954864831465701400),(1001,11437553318590417354790),(1002,122414069556793613960232966),(1003,104465886666804),(1004,869298094122106932),(1005,3579082725450534092808),(1006,3579091732649788833800),(1007,959367336950997044),(1008,10201726985),(1009,65288783381669163299807284),(1010,1139548160517742812),(1011,12618144956902162448454),(1012,187472101801992),(1013,1153060607593242676),(1014,23891312693),(1015,38387896215219308503482400),(1016,9076622339214444511284),(1017,76775866172376164510892084),(1018,12544222866021097578525),(1019,139104127500494),(1020,1711437685778513980),(1021,123707340300340),(1022,29319919527907518889558048),(1023,1531274456545656883),(1024,7121289979352054923316),(1025,828760197904236596),(1026,8117540287063797243956),(1027,186923151433810),(1029,218254266122244),(1031,38386973855493776128655380),(1033,106115691372721),(1034,12416639028),(1035,14228693157),(1038,609133602681357536392912240786),(1039,17248010364),(1041,2924873),(1042,37387086626824),(1045,7674624745369370738828),(1046,1139516820946346144),(1047,29319845686869884097691656),(1049,1720444882952634419),(1050,18740379517029239962648584),(1051,27808430103891370167140360),(1052,1265559329550417942),(1053,141304156618816),(1054,12987070831177568067609),(1061,153933775577110),(1062,38388006873149807557795872),(1063,10330415389651463372805),(1066,162731277991961),(1067,74355948497810652570984601),(1069,7084252354570109820981),(1071,972895731307806868),(1073,6715317487940734992405),(1074,12544348967910376710169),(1079,139650863194285),(1080,106115691372716),(1081,117657945956485),(1083,1607853794636169276),(1085,10330856742414945779720),(1087,123709689569486),(1089,186922681647124),(1090,74356280539203979342659716),(1091,59378326077448),(1092,4685972943763988234284),(1093,7969822193993922060423),(1094,414379000178327572),(1098,391858252255903766),(1099,1607802660835196936),(1101,186922815889428),(1102,9445746394417134690464),(1103,9076626847213795205143),(1104,83568722632727),(1107,9445602263833815474336),(1116,9076874545743393079471),(1120,24025686054),(1124,140202833543321),(1125,954848893111279751),(1129,74659139314011080502747269),(1130,1720444885033402430),(1133,3136320334185749331972),(1134,1531274456545337369),(1135,139104731463864),(1137,261232970260692996),(1140,1787959290313760772),(1143,24025874487),(1149,38388006895683750760792096),(1150,4685909893919564873760),(1153,24025546807),(1155,1148557008100319422),(1156,106115690905654),(1157,1148540514956067020),(1170,85772108210197),(1174,314463973687462303789534789676),(1181,74356907868128918732193926),(1182,118761685434515),(1184,139102718189752),(1185,195721458753581),(1188,180325276237849),(1190,11806488233050628382752),(1192,108312969494662),(1195,140204712886460),(1197,1771049578256566222856),(1199,66796730625444760787353622),(1201,972895730300797023),(1203,7969822190145161560199),(1206,222105711362097),(1208,38387896201692564689485856),(1209,2398355979149968146440),(1212,19647332235236435579535368),(1213,9076770979996407218326),(1214,38387453479834795660148768),(1215,2398337965299872088068),(1216,93094114090216050275844116),(1220,11678310551),(1225,9445602264933595545775),(1227,27716862022),(1228,11879637126),(1230,7969961830873688367239),(1231,186923151433748),(1236,1153061707239112879),(1238,1153061707440578750),(1243,9076770979996205965462),(1244,1013416029299327124),(1245,122060220833942),(1252,1148536116775346326),(1253,1153061707239252158),(1255,122060220833927),(1256,9076770979996205637767),(1258,139104127328388),(1259,9335025395928627650713),(1260,1139528917520195737),(1261,1153060606586363965),(1262,1130525566757953671),(1263,77380661308244735987212496),(1266,9408852908469007302810),(1268,38387453493361538668937248),(1269,990910129816969369),(1270,11806353092076257116189),(1271,74357129233564152391909510),(1272,9076622340864584368191),(1273,68010047175511386971357332),(1274,7932955736241568268438),(1276,1153056758832758937),(1280,135255031455928),(1284,79171347292193),(1285,83569393803297),(1286,1139540462862344349),(1287,1842018980395655174),(1289,23891451940),(1291,1153061709319610556),(1293,140202833797304),(1295,572025879535558743),(1305,954848886466486293),(1306,139103053717710),(1308,29319882602901320300142598),(1309,188022327025683),(1314,139103322218702),(1316,391843407506751510),(1318,139652338819167),(1319,26296165952668867930267652),(1320,1139534415213011140),(1322,123709689569425),(1323,1013416031379972253),(1328,162731278073864),(1329,572025878663061589),(1330,170428463505461),(1333,163286000001077),(1335,6174728277),(1336,69822679785520),(1339,1842007985816510510),(1340,238718820750254084),(1341,1783495278876639276),(1342,23891451957),(1343,11806353092076257017881),(1346,8117540287063797629060),(1349,169328817643570),(1350,1387177408666705956),(1351,1720444884831969359),(1352,881451089043096727111910604804),(1353,188025011920983),(1354,23891451909),(1357,1819524072808636460),(1358,27716673591),(1360,1261055726097432583),(1363,1013431426824650909),(1364,123709890871453),(1365,106113677893728),(1368,7121127828872801714200),(1371,1783494178157273166),(1375,1819489987679658030),(1378,1148518514588811287),(1379,138544975421525),(1382,47834259046422),(1383,8264843990133075779605),(1387,5756068766866458976280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756142,get4 s2756142 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756142 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1542157c7af1205 0x5c2164c54705be 0x11b42a342df829a 0x29421b7c4f10a1e) (w 0xe7e280860f13aa 0x87a26bc5730ecd 0x107441b44e189c2 0x1e643af80688a03)) (q (w 0x5760ae850480d3 0x264a23cc17708f1 0x138439d45058ac6 0xbcc10944e1849e) (w 0x5dc158849e8427 0x138426f83b0893f 0x14de32384988a67 0x27b416c879f1259))) (q (q (w 0x156c39d4547826a 0x1ad413e86e08aa3 0xaf43bd86dc8adf 0x11de2b18476857b) (w 0x1d3a13cc17304f1 0x26b201fc0f3007e 0x13ac29c40f38ac2 0xc8c1c983108a73)) (q (w 0xc8e19384ed07b6 0xa9e1a68271054d 0x8f2193c4370f35 0x90211ec64307c2) (w 0x6a634f823d0352 0x6a60d4823d0b61 0x1b1a1a6c0b30d8d 0x6a436a423d847a)))) (q (q (q (w 0x21e04385be8353 0x8f41cc81a90481 0x12420d874a8353 0xe8c07c88dd1106) (w 0x19242d587af0bf6 0x22c179864b0c82 0x8f621686c88117 0x267c17985370c2d)) (q (w 0x10de53184628727 0x14de3c985890529 0x1d4200bc01710bd 0x104434e4585809e) (w 0x6e60dc86da8b7f 0xd3e094834f0d79 0xd820ddc3dd0375 0x14da023c08d008e))) (q (q (w 0x17bc2d585b90eee 0xb601683168bd7 0x87218bc5750ecd 0x4040b8460389ce) (w 0x1af63b886cc8c87 0x10fa291c5231205 0xb9e17582e703fe 0x1b22175c2f30b35)) (q (w 0x180c1e74317862e 0x166e06d81090066 0xb9210ec4e50439 0x72638681990392) (w 0x134c192835706fd 0xd1c19442c98592 0x151425e84c907fa 0x6c40d781110592))))) (q (q (q (q (w 0x205c2e582e50892 0x109c0e487c905be 0x1ef42af84cb07ca 0x1dac27381ff0402) (w 0x8743ba8317076e 0x44640081a7063e 0x139c18f83e50445 0x15d417341a78c3a)) (q (w 0x6be400831f0fb2 0x13fc526834f0fdd 0x10b436686cf0ea6 0x7fc15d82e50552) (w 0x50c3ec8575034e 0xc5c1db81af0256 0x202a088c111063e 0xa0401585bd0126))) (q (q (w 0x1cc0d281c304aa 0xfbc2b8872d0eae 0xe0c47d82cd0a32 0x18f4270402b881e) (w 0xc7c1f38577021a 0x1ce0a881110522 0xd620a8c1e10309 0x11dc192850f0966)) (q (w 0x54427589a9097e 0x1cc1de8317076e 0x444148870d030a 0x4ce09986ca82a3) (w 0x1d1a0d3c0e30d8d 0x13fc1db840f149a 0xba415486cf0d96 0x1b34131831f03d6)))) (q (q (q (w 0x5440398111077a 0x53618b81a7029a 0xedc526802b0d8d 0x4cc07186cb0d9e) (w 0xc5c1678151029a 0x4441de86cd0526 0x29ba015c57500e6 0xa3c36686c70dae)) (q (w 0xac0598773062e 0x4461a6802a80e7 0x203a099c6430f79 0x1ec36584630252) (w 0x44401580b30ee6 0x4a618b830700e6 0xac18f81330df9 0x1ef4526407380e6))) (q (q (w 0xc5c1db831f0202 0x1c6c38081710056 0xac03d87610c22 0x1cc18b81110706) (w 0xae09486cf0252 0xa1a039c40f14dd 0x2324365410183e2 0x1b0a088c07304a2)) (q (w 0x1b8a094c6b10532 0x1da2099c6fd05a2 0xac088813309fe 0x129c0c141338252) (w 0x1ebc38084530382 0x1f2c38186170c8e 0x184438d83a30cfe 0xe0c01581290fea)))))) (q (q (q (q (q (w 0x10dc36741298266 0x44436741338222 0x4ce09986ca8223 0xc343bc8ab70e85) (w 0x30c3e189b900f6 0x2ac0bb8101060e 0x44401581f10706 0xbaa055c1330252)) (q (w 0xfb4364410182ca 0xc4a055c0ab0223 0x29f453586410f5e 0xf7c06b893c8253) (w 0x2ac231811081af 0x4462ba87948157 0x2ac128856b0de6 0x4cc00586c88267))) (q (q (w 0x2e05586c70d9a 0x21a055c0ab0d8d 0x9ac2dc806d0322 0x195c067804b009e) (w 0x181c52483530a7a 0x12a40b2817703e2 0x234c1fc404b8356 0x137c1f28143015a)) (q (w 0x2ac2ba825113f2 0xac29e86c280db 0x21e05583e505c6 0x1b24043804b0add) (w 0x15d4171806d0f2a 0x1454128802b059e 0x2e05583e50016 0xb6c15681d90b81)))) (q (q (q (w 0x12e16c8a7705ae 0x1b60ba8871056d 0x2402c805500cd 0x8dc06c80d5039a) (w 0x194414587a910ae 0x1a4c3b9876b0f12 0x13cc0fe82430d62 0x4ac09a813d1416)) (q (w 0x205424a4055859e 0x1761bc805c810f 0xa7402d841f0225 0xf9c44540ab832a) (w 0x13cc3f887b902fe 0xf9c3f140cf8486 0x33c06c80d50012 0x4ac09886cb0d26))) (q (q (w 0x44e34f824300aa 0xf8c56683830d8d 0x8dc0b786730d96 0x1b24004816b0f52) (w 0x30c06e80d901aa 0x7f436586b1019e 0x1a7c089824309e6 0x1ac202ac12b00aa)) (q (w 0xca2067c055025a 0x1084232846b00ba 0x266416381cd039e 0x205411d405d82fe) (w 0x34c279812b00ba 0x17602a81fd019e 0xca41b980651055 0x19602d84290872))))) (q (q (q (q (w 0x19409283fb0d11 0x1ea4162829d00b6 0x34c02e8549000e 0x1b2c06780550256) (w 0x123a02ec0550276 0xca423583730aba 0x1dc03c812313ca 0x196439800901ca)) (q (w 0x10fc2ea40778fae 0xb1414e805b00ce 0x1dc01a802f0f52 0x1ec446405b80ca) (w 0x20542ae85110156 0x10d419486c708d6 0x7f41ff84290872 0x16e364805b0186))) (q (q (w 0x1ea436880f31551 0x38400480b50156 0x1b2c069805b01be 0x154074813b00ba) (w 0x15409686b10256 0x1ac4096869e80ab 0x17650586ca80b7 0x1b1a032ca090d95)) (q (w 0x3ec1f285d301da 0x1f8c06e86c90186 0x36406a800900ca 0x1963fd82430256) (w 0x1b2a033c4ef0fe5 0x1dcc3a040778ff6 0x90c032807700ce 0x4ec34c406580aa)))) (q (q (q (w 0x4f435540678d22 0x19402e4077826e 0x1f5c43787c080f3 0x15416780a30012) (w 0x10fc2a940ab8516 0x65c01a802f0fae 0x175405180ab0012 0xd609580790c62)) (q (w 0xdf4037802f00ad 0x19409581d1038e 0x2403a880280af 0xc8c52a406f83fa) (w 0x734037875910e6 0x15c3eb8237038a 0x13bc0fe80350516 0xd6032812b00f2))) (q (q (w 0xd406980650d3d 0x1541678558806b 0x2054032805b006a 0x1b242ec86ca806b) (w 0x1b3440a842d013a 0x15e23687f680ab 0x277a032c56d064d 0x13d44f8406f8ac2)) (q (w 0x1e60158ab080eb 0x19a051c86508c5 0x13c42a7406780ee 0x2ae1f3833080ef) (w 0xa9205ac2c30a09 0x51c0ef40cf89d6 0x3662ba851c81ab 0x1222050c2430141))))))) (q (q (q (q (q (q (w 0x13bc2c740e589e2 0x26e25c809a81db 0x1ce2079c457047d 0x9c411040fb848e) (w 0x48e27f83a08227 0x822006c1410019 0x10341df41258aaa 0x6f2098c2f30706)) (q (w 0x1ec4509413384e2 0x13ac2a841439182 0x2a340148a90828f 0x59442a817d14c2) (w 0x250c15a402980a2 0xeca0a6c18b030e 0x227c2da415182ca 0x5c625b849c82d7))) (q (q (w 0x16cc021802d030d 0xc8c194402d8bea 0xf6c2b9873d113a 0x5f61ed873282eb) (w 0x27a0c5c38d0855 0x37408581070062 0x111c12b40318cce 0x1fc0fa8210813f)) (q (w 0x8d429f84fa820f 0x18e412483cf0076 0xca201dc4eb01ba 0x3b4004410b8a0e) (w 0x25ea0cac4e70722 0x184c3de41a79276 0x6940278190835f 0x29c40d58a6b030e)))) (q (q (q (w 0x61e0bb81650a7a 0x64639d80b30a65 0x2cc2c181950761 0x22144ce8008832b) (w 0x2ec01085d2834b 0x6f612989408043 0x13b4070835d139d 0x220e0c605071a)) (q (w 0x2de37b82a1016e 0x25ea0d3c38d034d 0x6c00b40338066 0x6e0178032802f) (w 0x1a8411c81cb02fd 0x262017c20501be 0xce3d785fb062a 0x1c5204cc32d0c19))) (q (q (w 0xaac11540df89e6 0x23520e1c1d912da 0x2a820e2c2b30972 0x71e065830f1072) (w 0x21dc2548169092d 0x920b4c27b0952 0xaec0f380df1312 0x9616082e5016a)) (q (w 0x14a43cb833d0aad 0x2d628484ad142e 0x60c24c83150345 0x68e1b7832881bf) (w 0xa6c1a58441024d 0x1ec04486bf085e 0x7262528a0c824f 0x130c06281ed09a5))))) (q (q (q (q (w 0x72e0d486e4818b 0x394037873510fd 0xdc40a2406f87ba 0x11a401c89ee828b) (w 0x19e410a403989e2 0x195c32785970cd2 0xfdc35641cd82ca 0x12c426941cf8de6)) (q (w 0xd7c1e441df86ee 0x152c2a684e313ba 0xd435141e789e2 0x52434941eb8276) (w 0x20e04181b48293 0x3940378145154d 0x1be234856107ba 0x13c423485610105))) (q (q (w 0x155405a81a28107 0x90436640e58ce2 0xf2c18082ae828b 0x9d20dac4dd0186) (w 0x2d448541ed81ba 0x13c42aa89070ce2 0x7fe13885cc83eb 0x2cc292859b0a15)) (q (w 0x1652100c3d90f1a 0x276435d4205800a 0x826138826f0df6 0x1a9a108c27110b5) (w 0x1d4419421d8b7e 0xfdc348407583de 0x11ec02583208443 0x133a025c45506d6)))) (q (q (q (w 0x37434f422b82ca 0xd9c25b89e88473 0x195c2f1423f88b6 0x15c29c42418c7e) (w 0x69a02bc67107a2 0x1fb205ec677017a 0xd82121c1650b86 0x1ec028825182ca)) (q (w 0x1b1c09d8271044e 0x1ac212ac3ff081e 0x1b1c113869f015a 0xffc207841704aa) (w 0x17bc2d5853684ab 0xf7c124803084eb 0x1bd213dc0dd0063 0x1bfa140c6f300ae))) (q (q (w 0x1e7427489f50a86 0x90c293826303de 0x94c07089d105fa 0xbb403d80ad0012) (w 0x89c01180a50f2a 0xe340e9805307ae 0xa2e276881f0502 0xffc03d82270d8d)) (q (w 0x19043a28074851f 0x149c3f680e113a2 0x114417680090dc2 0xf5c01180a5013e) (w 0x1ab41c681d300a6 0x6f203ac4ed0de6 0x3e2052c0b70382 0x46c2d1813b00a2)))))) (q (q (q (q (q (w 0xa2c14780750ace 0x3861ff82cf04aa 0x1a9a05bc1c1016d 0x3841db85c7014a) (w 0xa2c298847500ea 0x95414783ff059e 0x1d44f586c680eb 0xf5c05b407587fe)) (q (w 0x89c01180bc816f 0x2f6276838d07ae 0x2f435381510d71 0x81c12140e187fe) (w 0x89c176807b0ec6 0x9bc29e411b80a6 0xbe408d86b90fa2 0x3a416785671282))) (q (q (w 0x1ec121415187be 0x81e029822705da 0x3840a886f30c52 0x1d612a83ff00ea) (w 0x17ec01683151471 0x190432487110f5e 0x59400e839b0fda 0x54622386c281c3)) (q (w 0x90a03ac0e100e9 0xbb417e807b13b6 0x14c1eb82270046 0x1b1c070c567071a) (w 0x9c4103425587fe 0xc8c43f428b8d8e 0x5f42b983bb051f 0xa2e14586cc8523)))) (q (q (q (w 0x3ba12ac3ff04aa 0x30c34f80910922 0xbfc00183110416 0x4ac08e834705da) (w 0x98c1dd84930fc2 0x1e741bb844d0a52 0x5f41cb8329095a 0xe642b386cb07b6)) (q (w 0x3be12a807507fe 0x1e2768007005d 0x1a7a017c0750d95 0x11341388165066a) (w 0x5f42b983230652 0x3bc36683db07fe 0xffc148802f04aa 0x14340d9402f805e))) (q (q (w 0xbb43f28587068e 0x90c256837700ca 0x28cc1cb817d0652 0x9bc16780bd0d4e) (w 0x1b1a077c0bd0d72 0xfdc355411d817a 0x130c0f481de8367 0x161c062850d0332)) (q (w 0x12b41bb80650fca 0x15a402b817d0652 0xffc3668065872e 0xa3a062c1b3059e) (w 0x1574234848b0a56 0x1074382419987b6 0x1d41ff811d018a 0x82412140c5805e))))) (q (q (q (q (w 0x14c113807b05da 0xb3c032411d8de2 0x82630486c683bf 0x114409589710562) (w 0xca41bb848b0926 0xf7c0be85730646 0x77c366862909fe 0x9bc10341df823a)) (q (w 0x6640ef86bf0dea 0x25400e411d823a 0x107417d41df8d76 0x19419486cd06ee) (w 0xffc0be85730646 0x4740ef83df059e 0x1d41ff802f018a 0x15b408c808e805f))) (q (q (w 0x1b9203ac66f073e 0xeac36d40a5814a 0x29438e8a0d0b32 0x296017856707fe) (w 0xffc05280bd0d71 0x31609480fa814b 0x14c405283990cc2 0x86a052c02f1282)) (q (w 0x1b6c097808903e2 0x6ca07dc6f10d4e 0x198438e80fb0822 0x159c0528115017a) (w 0x1b4a052c02f07fe 0xffc1c680530046 0x1baa07dc6c70a62 0x6ca08ac6e9081e)))) (q (q (q (w 0xe640e78119881e 0x1b6a07dc0a501f6 0x208c18d411d873a 0x8841b682f30c16) (w 0x1b43f082a9023a 0x129427c81e505ca 0xf5c276829b141a 0x47614481e1032e)) (q (w 0xcca0f2c4110e09 0x1ae40448051025e 0xf5c08e81e50b8e 0x4761ff83b70ace) (w 0x47435583f70de1 0x3ec1eb802f0d8a 0x45608a86e4823b 0x16e42cb87110051))) (q (q (w 0x18fc31b808d00fe 0xdb4227810f045a 0x1b2c56387828053 0x1b2a07dc0fb023a) (w 0xb8c0dc410f8d7a 0x45437886a704ae 0x3ec0e980a5005e 0x2940e7811907fe)) (q (w 0x2961ff80fb03a6 0x98c14d8a3306c1 0x20b415f812b05ca 0x59412b86db048e) (w 0x7842b385c700a2 0xa6c123806c8233 0xfdc09486a280db 0x7940d9406d80da)))))))) (q (q (q (q (q (q (q (w 0x1b14144811900da 0x13b401783b70ace 0x2941ff80fb03a6 0xffc07d81d3021e) (w 0x6ac3d6853c80db 0x3ee30c86a6814b 0xfdc14080e10179 0x872070c3ff0a2a)) (q (w 0x1a943578401017a 0x38601783ff01c2 0x43e3f68051112d 0x149a08cc7630dc5) (w 0x134c2a084e903de 0x16dc19d81190996 0x13b402982ed0aea 0x89c03d802305c6))) (q (q (w 0xe341eb83ff03a6 0xbc07086c50d7a 0x2a3a036c6cb00da 0xa2070c3670eb6) (w 0x532014c04d0272 0x1e64388857d151a 0x1a9a026c5a30b4e 0x9f4128411995ae)) (q (w 0x54c3f0812b0d72 0x6a436681191466 0xddc249814b017a 0xf6c0be83230652) (w 0xfdc1ff806d0ae6 0x2f40d486cd0232 0xca41bb84930296 0xf6c1ff817d0646)))) (q (q (q (w 0xbc362806d0ae6 0xd24124811a80db 0x104420b86e50dd6 0xbc37483ff0d6e) (w 0x1b6208dc06d0016 0x4542b382f9014a 0xf7c1ff811b13d6 0x456017806d0016)) (q (w 0x107429e87230dc9 0x15cc03286cd0422 0xa4400583ff0d6e 0xffc017806d022a) (w 0x11f437783f0805f 0x17b431f819b13da 0x168c2d485ab0f32 0x1202032c26f0276))) (q (q (w 0x17b431f847d054e 0x168c2d485ab0e52 0x1360b2804c80db 0x1a041b385ef0095) (w 0x13fc3fc872b0b02 0x11bc4e5411584e2 0x4761b383048237 0x3621183950019)) (q (w 0x4e60b981bf0311 0xe92025c5a50095 0x272401d414d8fd2 0xee1c683df01ba) (w 0x4a0a9c14104f5 0x12a432781898a06 0x86a0cdc4cd03fe 0x95c11786cd024e))))) (q (q (q (q (w 0x6ce0bb81f10aea 0x10f41fa87650651 0x6cc35680a50c0a 0xf5c1c6857509da) (w 0x20942e7821a814b 0x5dc0f88051045e 0x26c0c341b382ca 0x1abc29e84ff04d6)) (q (w 0x1bd2052c0a50366 0x1a9a04fc3f7013e 0x29404f86af0252 0xf5c17186c2813f) (w 0x15f442a40a5813e 0xbdc0ce85a714f2 0xd844ad80f90436 0x43e0288165021e))) (q (q (w 0xe4c11080d50d65 0x1a9c3518101018a 0x2940b285b10d5e 0x27e2ba802f013e) (w 0x1bf2052c61b015d 0x8144dd40af84ae 0x23c0a580bd0906 0x3561eb838d0aea)) (q (w 0x35436f80af0d55 0x16c4057c3d705c6 0x1a8c52b869c81ab 0x1b3409480c50426) (w 0x1abc35586a70352 0x1b1404f80af01aa 0x26ec2d4887a813f 0x19c408540af8ba2)))) (q (q (q (w 0xf1400289c8818b 0xf5c03b838d07f2 0x42e0d986c281ab 0x42c351840b1301) (w 0x118400880d500f6 0x1a7a008c09f07ae 0x2722008c0110b62 0x156c3ca811b0466)) (q (w 0x4600886c4813f 0x4ec1c2804b01f1 0x4ec417836700a2 0x3563ae804b80a2) (w 0x4ec42580650d61 0x70405b81a70186 0xbc16784ed037a 0x19600883d708ea))) (q (q (w 0x4ec01781150d99 0x212a032c01100ca 0x26dc37f80c300da 0x1b8c35f8105016e) (w 0x43c0d9871700f6 0xe341eb806500a2 0x4ec23a802f09da 0xbc06a40658022)) (q (w 0x1bd2036c01100ca 0x196032806d07ee 0x1aea036c43301dd 0x1d403640b7816e) (w 0xe6438b80b700db 0x1d616783d7037a 0x2a34083862f11c5 0x19140b2885502c2)))))) (q (q (q (q (q (w 0x1a0433d85b90b2e 0x1d436682710ff2 0x1b203ac02f00a2 0x1d4008406d8732) (w 0x10d4145407580ca 0x2bc21840b78732 0x2f435f84830112 0x59409586cd016e)) (q (w 0x1442b9808f00da 0x19400880750dfa 0x26dc1e240658b62 0x196032869e80db) (w 0xf1402e807b021d 0x1dc129809f0072 0xb3c1c683d70f2a 0x4403285b10ab6))) (q (q (w 0x11cc54240118d3e 0x18044db80030cda 0xf7c276838d078e 0x2c362400381ba) (w 0x99432980128073 0x29942cf85db04da 0x1b0c0f882b102ee 0x275c34286cf0e82)) (q (w 0x4e1c683df0ace 0x1b3c36184790d99 0xe423a80130006 0xbe40a886ce8007) (w 0x4e01c83df0ace 0x1fe433d864514f9 0x17636686c704e2 0x1b3c00980030072)))) (q (q (q (w 0x3f407f806c8007 0xc8c2b9808f1402 0x1b2c1c683df09da 0x4a425586d88027) (w 0x1bb437486e50ae6 0x6ec52240658016 0x136c34a857f029e 0x59453e864b0b72)) (q (w 0xbe422386df0db6 0x19402e83df0ace 0x2202ec0030026 0x92401880c10cce) (w 0x1a6c371814f01ba 0x16e43d784db0c9a 0x29f4325864102ca 0x19402e86f50dfa))) (q (q (w 0x35c1ef80030026 0xbb4180852e8007 0x2b408284f70e32 0x2c36c838d07be) (w 0x102c10640318076 0x5940f880310422 0xec00586d90dd6 0x7fc25481888063)) (q (w 0x9c40b281ab039a 0xc436181f10d9a 0x1dc1c6803b018a 0x1b62018c3df0006) (w 0x25432686b702a6 0x1a5c1c9864b0c9e 0x4040b28a7d0456 0x23ba01dc00b0dca))))) (q (q (q (q (w 0x285c09284b5071e 0x15c194833d0886 0x156c27686710a12 0x9c40cd405d80ee) (w 0x1740b281ab0d9a 0xc401d800b03e2 0xe1a01dc3df0006 0x164194825f0ce2)) (q (w 0x36c19080090656 0x283c006811d0e4e 0xb40a085f50746 0xf434a822b0c92) (w 0xbcc53e816500f6 0x35c276801d0202 0xf7c001847500ee 0x36018803b0d8e))) (q (q (w 0x1902016c3df05f1 0x29f423482a3036a 0xc637486e50db2 0xca4378844303bd) (w 0x1dc33880570106 0x1ad201dc3df0026 0x1b1c36f821300de 0xec36682710a7a)) (q (w 0xb400680130062 0x2c1ef80030ab6 0x1c2a001c02f0022 0xc241ad83210e9e) (w 0x165c13c84a0801b 0x28c034861b0c9e 0x118c048827d083a 0x4e54688e28023)))) (q (q (q (w 0x1d3c0248133109d 0x104c190800d0cb2 0x11642b880e10612 0x36138813b09fe) (w 0xcbc190874f0709 0x9d4313402d86d6 0x1f74063802d1526 0x118c22c83090e26)) (q (w 0x4ec02880f3060e 0xbe05f8956805b 0xb6c3e6819f0b81 0x1fe428d81c5129a) (w 0x16a439487450bda 0xc627f85a30b42 0x1e6438d8535041d 0xee07a85a30b42))) (q (q (w 0x13fc3fc83370a35 0x168c3cc828c807b 0x25fa024c27101f2 0x77454d4057855a) (w 0x124046807f0b12 0x9c418489710566 0x59410a404989fe 0x3d413885a30f32)) (q (w 0x17618387dc80b3 0x13e09e804f06da 0x2952017c441005d 0x196246849308ca) (w 0x1a653086630b65 0x7e2036c6850d8d 0x58c023406f80a2 0x1bb400586ae808f))))))) (q (q (q (q (q (q (w 0x104c1b587da80eb 0xe2401f87b280ef 0x1b2201fc05100ba 0xe445040838006) (w 0x1a7a01cc1f1050e 0x27e36280958016 0x382051c7290079 0x159c41d40ad88b6)) (q (w 0xc1c1c4800c815f 0x2de2c986c2801b 0xda455b40bd8106 0x1d7c2fc87431292) (w 0xb8205fc61f0c46 0xe2c02540c1857a 0x5ea025c08904de 0x1c4c061835302de))) (q (q (w 0x13bc123882d0256 0x20c1838051017a 0x20c22c86c50ace 0x134056803e818b) (w 0x116436684ff0052 0x1ac2014c051060e 0xa4095812f01b2 0x4a014c083017a)) (q (w 0x5941a981690b2e 0x1b12009c07f0c4e 0x1b2a014c0c50052 0xa401fc0bd008a) (w 0x12c01640458d8a 0x17fa006c13b001a 0x17b43e28295065a 0x3dc2d385a90bf2)))) (q (q (q (w 0x1174183805108e2 0x15c4bc402d88be 0x22413784c5008e 0x5c4178404780a2) (w 0x195c40587c51526 0x5e404685fd0c4e 0xd4c08782450bd6 0x20c183805102ca)) (q (w 0xfac069404b808a 0x4ac36583e10866 0x20c022800d0096 0x11c05185e88097) (w 0xc406380cb0a6e 0x3422e845f005a 0xb6028804904e2 0x17dc3e280991291))) (q (q (w 0x117422f803d0cf6 0x13643e34031860e 0x9c45498701007a 0x5740918632807b) (w 0x16e42cb81130d1a 0x189c30f86250bde 0x1a0c1f9404784e2 0xf426c84b7041e)) (q (w 0x32c07580470e02 0x4b4138800d00a2 0xf040468012807b 0x4dc018803d00b2) (w 0x9c427f802d025a 0x1441cc804b0d9a 0x20c022800d060e 0x20c00680288027))))) (q (q (q (q (w 0x40e583ac801b 0x1ebc54980a88003 0x1bc07c85a10e36 0x4fa014c30700a2) (w 0x9840088701017e 0xa440585af060e 0xe0c0e382f50b16 0x6dc1778425018e)) (q (w 0x436686c70122 0x4c0018083001a 0x3600986c68003 0x118c13080470e01) (w 0x6dc0e380c70706 0x341c18091084a 0x6000808300a2 0x1441a980610075))) (q (q (w 0x8940418909048e 0x1722006c001017a 0xc0c54584bb132e 0x131c06181ef0cbe) (w 0x5cc0bc8235046e 0x2424006835302de 0x13bc11286c5048e 0xc1c0288001017a)) (q (w 0x91c453400d8106 0x46057812b0d8a 0x91c01281270dfd 0x98c008810f0d8a) (w 0x427780af001a 0x1eaa006c0bd0d8e 0x30c10182e10576 0x91c4848235046e)))) (q (q (q (w 0x1b1427782250aea 0x144000835302de 0x360068083017a 0x1b1c006803f0d89) (w 0x29e4545400d87ee 0x462dc859702c2 0x17f432b83190be1 0x16243328abf0022)) (q (w 0x5cc0bc808d0b16 0x5941a9810f048a 0x3409d80510002 0x192008c083060e) (w 0x1a40ed86930292 0xbc21a86cd04e2 0x2f436586b107c2 0x1b3c2ad8051001a))) (q (q (w 0x3400087170d8e 0x61fb801100a2 0x1d1432e400d813e 0x7fc25385c90806) (w 0x1b2422c831d1516 0x59427f82710006 0x92c266861e8023 0x4426c81f30fce)) (q (w 0x9c400186c902d2 0x287c25b84b909fe 0x4600186c9060e 0x822009c0010d3d) (w 0x4436640298ace 0x3412c80130052 0x4636780030d92 0xa600180390d91)))))) (q (q (q (q (q (w 0x4c03680270d85 0x442ad80030d92 0x824009400d801a 0x4e11e86cc8023) (w 0xc36480270051 0x3436585730022 0x19240bc8032801b 0x21404b81430c82)) (q (w 0xbcc0b28a7d0832 0x342318a6f003a 0x600180010d92 0x16743df84450bfd) (w 0x1c2001c1350dde 0x10c185400d803e 0xc24d85468023 0x93c2768200803b))) (q (q (w 0x38a00fc0010ece 0x692013c0010ace 0x1bbc00e4007800e 0x18fc12081390b3a) (w 0x16ac3d7857d0bda 0x762d085a70b52 0xae2014c2851095 0x18d42c0874504fe)) (q (w 0x2b41c48077107a 0x4bc18384ff08b2 0x136444a402d882e 0xbe1838177050e) (w 0x9a44b8815f1535 0x12e42ff83210cb2 0x2b41c480770e26 0x14409d8459143e)))) (q (q (q (w 0x1a018c4ff060e 0x20540fe84ef07ae 0xc29640078002 0x4f42c24033826a) (w 0x1aa401586e68073 0x1d7c3ff402b8002 0x2201dc5e90b3e 0x1dcc0a089670fc6)) (q (w 0x410f403d8002 0x10e0008612807f 0x2e2022c0010b75 0x410c40478002) (w 0x12e00080ba8093 0x85a026c00103f9 0x42ea40578002 0x186000854880b3))) (q (q (w 0x174a032c0010f9d 0x40c240698002 0x1be000865a80db 0x14ea038c0010e0d) (w 0x43c440778002 0x20e00081ac80ff 0x1e82042c0010f2d 0x43d140898002)) (q (w 0x24600087a4811b 0x1eda04bc0010f69 0x43dd40998002 0x2a6000818e8147) (w 0xf0a053c001014d 0x431540ad8002 0x276000809c815f 0xa5a05cc0010fad))))) (q (q (q (q (w 0x416940bb8002 0x2fe0008766817b 0x1f7a062c0010f19 0x414f40c78002) (w 0x34e0008a4e8197 0xd1206ac0010edd 0x403c40d98002 0x36e00087f280f3)) (q (w 0x2b12070c0010ac9 0x42c840e38002 0x3ce00087ea81df 0x972073c00101cd) (w 0x43c040f58002 0x3f6000822281ef 0x1e1207fc0010da9 0x401b41018002))) (q (q (w 0x41e0008650806f 0x2c2085c0010f0d 0x405040b18002 0x6600080188143) (w 0x482087c0010b05 0x440241138002 0x46e0008814822b 0x932055c0010155)) (q (w 0x412741218002 0x49600087728247 0xd42059c0010165 0x414941278002) (w 0x4b600084d68253 0xd202ac00100a9 0x404340358002 0x4be00081ae810f)))) (q (q (q (w 0x51a099c0010329 0x40c841358002 0x2d600080b4826f 0x7aa010c0010041) (w 0x40fa41398002 0x39600080e4827b 0x2aa000c00103d9 0x1ca42f040ab89d6)) (q (w 0x4fe0e1896d0bae 0x2920a0c72905a9 0x4fc06483630102 0xac44b9883503b2) (w 0x5041b1408180a2 0xd5434786870bde 0x101c20c84ff0562 0x1ae3d3806a814b))) (q (q (w 0x32064c19302fd 0xfe4082885f002e 0x22006c047071a 0x1a92004c101017a) (w 0x17142ff40bd813a 0x11f424d84d50c6e 0xac447e81fb0fde 0x177c38f41018822)) (q (w 0x1efc31f86370b8a 0x126c01d40038006 0x12e408080030a5a 0xac42bc8177047e) (w 0x1a7a001c41105e6 0x17e406f403b813a 0x112c31640df8f5e 0x11c1fc410183a6))))))))) (q (q (q (q (q (q (q (w 0x1a8a09fc38d07ae 0x1a94366869d0efa 0x51e0918141813a 0x2132002c1230009) (w 0x1a9435186cd00ce 0x47c006810d013a 0x1e5407e84d104c6 0x8400b89b7000a)) (q (w 0x45409f810507fe 0xe3427680470122 0x46c0a3400587ae 0x3142258472801b) (w 0x13401081a4802f 0x5c0a083d709da 0x29c2988101001a 0xcfc17e400d87ae))) (q (q (w 0xebc02980230092 0xca00bc3d7071a 0x1774392863b0bce 0x28d44db80c30462) (w 0x159c1588177002e 0x27403286a50d3a 0x7c1eb838d09da 0x13b4002800d11be)) (q (w 0x10c088400587ae 0x148c1184005800a 0xf341e480c30602 0x48c01d400d82ee) (w 0x7e06e80da802f 0xf40bb80390d25 0x1b0c15883df01ae 0x14c42768125003e)))) (q (q (q (w 0x8e00b803b0d8a 0x13fc15887910d61 0x2844b188fa8067 0x374000801f0552) (w 0x1b3429886c3006a 0xd3c1ef84ed0066 0x1b1405f85670d9a 0x224465817e8003)) (q (w 0x1a8c11c80b101b6 0x1e3c353869d0006 0x405e8531013a 0x1427680170046) (w 0xffc0e480fa8003 0x17d438880970306 0xa0c17986910946 0x2c02186a70aea))) (q (q (w 0x25400040038252 0x37a000c6cb013a 0x16842d384090836 0x43644005906e) (w 0x5e02a86e08003 0x4241c080c312bd 0x63200fc3b500e2 0x11640ec82730716)) (q (w 0x99c53d40238276 0x25f2019c7fd0452 0x99c44485bd03ae 0x116420a838b080a) (w 0x4ec22c80330276 0x1fc0b640338046 0x56400a84d28073 0x39c0f488b903a2))))) (q (q (q (q (w 0xffc1b280cb01e6 0x1c3c31a847d08fe 0x13427784c10552 0x19435181390d22) (w 0x159c12c804f01aa 0x422c86cd004e 0x11640668028802b 0xca013c13b0002)) (q (w 0x743ea85211536 0x144184807d0046 0x7609d84590d6a 0x36c03f887302d9) (w 0xedc29880690047 0x46c277804d01d2 0x25c413180588053 0x32c15484fd02da))) (q (q (w 0xe9c1d480b909d2 0xa407b804b0216 0x35400e804d09de 0x5c09d84590ace) (w 0x1b140008015004e 0x5e12c8000802b 0x179401e804f0d29 0x254400c801e803b)) (q (w 0xd408780ed0266 0x2cc053801d009a 0x3c384401987ca 0x13427784c10552) (w 0x5c03280190d46 0x5427f800108b2 0xe044af8126801f 0x36c1d8816d0186)))) (q (q (q (w 0x13bc026806900fe 0x8c06340178236 0xc40074019808e 0xc82007c0150002) (w 0x1cbc3178a930af6 0x17cc32087210c4a 0x181c54e81770caa 0x23200ec30708b2)) (q (w 0x13409980170256 0x287c25b801d0db2 0x14c409183e50166 0x46c00c401788b2) (w 0x1b6435b804d09de 0x1a940288593005a 0x14c400a800f002e 0x512007c001076e))) (q (q (w 0x103c3a64015876e 0x422c80150d8e 0x164c04a400f801e 0x28a00ac00f0002) (w 0xb8c36681130752 0x6843638095016e 0x5e000800f076e 0xd9402c81b109a5)) (q (w 0x12d440982dd10e2 0x116450f84c100ba 0x4ac277804d0086 0x144361857500ee) (w 0x3c00a8017012a 0x1c22000c6cb0002 0x8ec154816f0772 0x46c02680c300c2)))))) (q (q (q (q (q (w 0x3e3a287af09de 0x27ca00ac12d0001 0x5f41944017824a 0x66191843b0152) (w 0x5636480150d3d 0x761c680a71039 0x6c03181e300d5 0xd0c08581550e92)) (q (w 0x23c33580850b6e 0x183c528866f0866 0x15b4068838d073e 0x22c002401b87aa) (w 0x144179892501f2 0x1ac402d801b0d8e 0x5400c86cd01d2 0x1b1400086cd0352))) (q (q (w 0x1b2400086cd0352 0x127c25b8080800b 0x1b1c36280a502ee 0x3fc27f801508ea) (w 0x113419440198002 0x640958103113a 0x3fc002801501ea 0x419183db0ae6)) (q (w 0x14416586c48037 0x65c26184d303aa 0xd0402b84e90a26 0x120c19483c50316) (w 0x23c00e8467090e 0x3a42988019071a 0x8940028515002a 0x15cc3bf80ff09da)))) (q (q (q (w 0x16000832307b6 0x6c002805b0d89 0x407f801501d2 0x560228a56800b) (w 0xf6c2b980f70d85 0x1636480050002 0x7da00cc039007d 0xb543e9876d038a)) (q (w 0x1ca434584ff0b5a 0x1b342f785df0e22 0x8f432b864f0ca6 0x1a8c30381770562) (w 0x141db83e1026e 0x1db200dc0010ae6 0xb543e985ad03ee 0x177c38887290d16))) (q (q (w 0x195c32786530bde 0x1430381770136 0x1ad200fc2b109fe 0x29bc061841d002e) (w 0x1b1c03283e70262 0x8f4366801f0d46 0x141db80010036 0x1d7c069889a8037)) (q (w 0x50c327841d02ce 0x7e303813114de 0x1200dc01b013d 0x226a00dc01b016e) (w 0x3c083861100f6 0x46c27781310186 0x8e0028463059e 0x4c43e2800f0be5))))) (q (q (q (q (w 0x3e179800508c6 0x46c50080230d8d 0x8e00d84ef0002 0x1a9453780150231) (w 0x1b1c011800f08c6 0x13bc08d82d11402 0x600280010036 0x2e411b80c90011)) (q (w 0x16277811b009a 0x151419480e10c41 0x4f42aa8671016a 0x1b3a004c4f101ca) (w 0x158c012400f8002 0x21cc083401589e6 0x13427580470032 0xf9409a401b8236))) (q (q (w 0x272011c00f0d3e 0x1b2c36180258b26 0x10424e40278046 0xc1c51d80550712) (w 0x1ebc38d8a7f03ae 0xc642d485ed0b42 0xd407c85a70bf2 0x1ec0008051013a)) (q (w 0x6c00282a90106 0x13407482cf0236 0x3bc365809d076e 0x160078023004e) (w 0x84003401b813e 0x21cc0858018800f 0x3a4362806f006e 0x6c003804d0236)))) (q (q (q (w 0x1b1c0078005004e 0x3c055869e800b 0x403a4007800a 0x11a4278801c8033) (w 0x2dc07486c907aa 0x1400780070d8e 0x14043800e800f 0x1b8a002c6c7000e)) (q (w 0x1e00086fd004a 0x1b2a00dc3990009 0x156c05f869f013a 0x3200ec00f076e) (w 0x362a687310552 0x8c413b88e90d39 0x1cfc16b825b152a 0x19d432084390bbe))) (q (q (w 0x1d5419486570bce 0x3425a84bd11de 0x141ff846902ee 0x46c05584ed0d86) (w 0x5d409583231436 0x11a40f382a90332 0x2436683db0aba 0x1ada004c00f003a)) (q (w 0xffc25e8aa911ba 0x184405586a50332 0x157400684b50eaa 0x1b640bb846909da) (w 0x240078a1b0236 0x26002801d07b6 0x68436480730d95 0x1b22006c0050012))))))) (q (q (q (q (q (w 0x5c35f401d8012 0x4c453780c3083a 0x68405583e70246 0x14000800d0012) (w 0x140bb801e801b 0x240d0801d002f 0x3434f401f800a 0xc1c0b5400d803a)) (q (w 0x134277811b0262 0x400286e305e6 0xb6c0c084988043 0x3ac28b85ef0e22) (w 0x16d444385fd0bea 0xbcc0288615036e 0x240d08a6f060e 0x4c4002801d001a))) (q (q (w 0x1aba006c005003a 0x4c200ec0010042 0x1b9c00f86d901c6 0x14004800d0dda) (w 0x3616780098002 0x68a005c00b0011 0x7e1bd83750992 0x23bc03680970c9d)) (q (w 0x2400284b5097e 0x236c1b583388043 0x267c28f8093022e 0x19f408e8011100e) (w 0x192432385f50746 0xbcc0c184af0b1a 0x7c0ab4011800a 0x8400884a509a6)))) (q (q (q (w 0x1b2400184cb0d3a 0x10c17980170176 0x1aac07d84eb0abe 0x2400c807901b2) (w 0x3400d800b000a 0x89400340038002 0x2aac09040078006 0x4bc1f483b7013a)) (q (w 0x6c0048003000e 0x2b3c28040198016 0x1b3417980190d76 0xedc095809d00a2) (w 0x4bc1f48121019e 0x1400180070086 0xe00d80090016 0x1e407f80170055))) (q (q (w 0x4004800d0006 0xaf401786c8800f 0x894001800701fe 0x3404f40038012) (w 0x5e0218008800f 0x6e425180970be9 0x5434a86df05e6 0x33c2af81290506)) (q (w 0xc00d8005002e 0x2b405740158012 0x17c38640198012 0x1b41e982e50652) (w 0x12fc25e80c30602 0x134c34a80f10c2a 0xd941b685ab0bf2 0x186c30b84a502b6))))) (q (q (q (w 0x23740088393029a 0xbcc0dc86b510c6 0x5400c86df0132 0x132c09080cf0256) (w 0x1b24028800f0abe 0x1c00b80090df2 0x6c00580050006 0x72002c001001a)) (q (w 0x141db83e9025e 0x6c00480030016 0xc07f80088007 0x302005c013000b) (w 0x4840958485015e 0x1b24028800f025e 0x14003800b0002 0x30012))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h79 h116 h120 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u124 := (R (R (R Z3978 u15 15) u60 60) u79 79)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2684 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2690 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2691 116) 120) 124)
  have u20 := (R (R (R Z3963 u15 15) u79 79) u84 84)
  have u36 := (R (R (R Z3969 u15 15) u79 79) u100 100)
  have u50 := (R (R (R Z3973 u15 15) u79 79) u114 114)
  have u51 := (R (R (R Z3974 u15 15) u79 79) u115 115)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2756142 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u121 Z1271 121),Z2330,Z3663⟩,⟨Z463,Z1521,(R (R Z2461 u44 44) u64 64),Z3879⟩,⟨Z604,Z1765,(R u57 Z3111 57),Z604⟩,⟨(R u20 Z990 20),Z2064,Z3320,(R u20 Z990 20)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1339 u122 122),Z2353,Z3719⟩,⟨Z488,Z1545,(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3923⟩,⟨Z718,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3184 u58 58) u64 64),Z718⟩,⟨(R u21 Z1081 21),(R (R Z2141 u44 44) u58 58),Z3432,(R u21 Z1081 21)⟩⟩,⟨⟨(R u36 Z150 36),Z1421,Z2374,Z3775⟩,⟨Z510,Z1586,(R u120 Z2842 120),(R (R Z3964 u15 15) u79 79)⟩,⟨Z814,(R u101 Z1937 101),Z3251,Z814⟩,⟨(R u21 Z1142 21),(R (R Z2195 u44 44) u59 59),Z3525,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1482 85),(R Z2404 u15 15),Z3821⟩,⟨Z558,Z1644,(R u121 Z2938 121),Z4063⟩,⟨(R u50 (R u20 Z896 20) 50),(R u101 Z1998 101),(R u120 Z3298 120),(R u50 (R u20 Z896 20) 50)⟩,⟨(R u120 Z1217 120),(R u124 Z2261 124),Z3598,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1288,Z2336,Z3670⟩,⟨Z471,Z1530,Z2474,Z3883⟩,⟨Z615,(R u36 Z1774 36),(R u121 Z3132 121),Z615⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R u57 Z2076 57),Z3325,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z102 1),Z1358,Z2359,Z3733⟩,⟨Z496,Z1553,(R u50 Z2771 50),Z3930⟩,⟨Z723,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3205 u122 122),Z723⟩,⟨(R u85 Z1104 85),Z2156,Z3437,(R u85 Z1104 85)⟩⟩,⟨⟨(R u36 Z156 36),(R u124 Z1430 124),Z2378,Z3782⟩,⟨Z520,(R Z1600 u79 79),(R u120 (R u116 Z2891 116) 120),(R (R Z3971 u15 15) u79 79)⟩,⟨Z818,Z1958,Z3259,Z818⟩,⟨(R u85 Z1159 85),Z2217,Z3563,(R u85 Z1159 85)⟩⟩,⟨⟨Z401,Z1504,Z2414,Z3835⟩,⟨Z565,Z1657,(R (R u121 (R Z2945 u113 113) 121) u122 122),Z4070⟩,⟨(R u50 Z901 50),(R u36 Z2018 36),(R u124 Z3302 124),(R u50 Z901 50)⟩,⟨(R u120 Z1224 120),(R Z2271 u100 100),Z3615,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1312 u28 28) u58 58),Z2342,Z3707⟩,⟨Z475,Z1537,Z2486,Z3895⟩,⟨(R (R Z665 u69 69) u79 79),(R (R (R Z1814 u97 97) u100 100) u115 115),(R u121 Z3144 121),(R (R Z665 u69 69) u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2100 121),Z3333,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1366 u28 28) u59 59),Z2366,Z3752⟩,⟨Z500,Z1560,(R u120 Z2795 120),(R (R Z3940 u15 15) u79 79)⟩,⟨Z791,(R u37 Z1908 37),Z3211,Z791⟩,⟨(R u85 Z1109 85),(R Z2167 u122 122),Z3508,(R u85 Z1109 85)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R u124 Z1439 124),Z2382,Z3787⟩,⟨Z532,Z1608,(R u120 (R u116 Z2903 116) 120),Z4034⟩,⟨Z822,(R u37 Z1969 37),Z3263,Z822⟩,⟨(R u85 Z1169 85),Z2221,Z3569,(R u85 Z1169 85)⟩⟩,⟨⟨Z405,Z1513,(R Z2430 u79 79),Z3866⟩,⟨(R Z587 u44 44),(R u50 (R u36 Z1724 36) 50),(R u121 Z3037 121),Z4115⟩,⟨(R u20 Z941 20),(R u120 Z2045 120),Z3306,(R u20 Z941 20)⟩,⟨(R u57 Z1239 57),(R u101 Z2304 101),Z3620,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1326,Z2346,Z3713⟩,⟨Z480,Z1541,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3909⟩,⟨Z709,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z3179 u58 58) u64 64),Z709⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2117,Z3341,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z129 65),Z1390,Z2370,Z3760⟩,⟨Z504,(R Z1574 u15 15),(R u51 Z2824 51),Z3950⟩,⟨Z795,Z1931,(R (R Z3234 u59 59) u64 64),Z795⟩,⟨Z1129,Z2188,Z3515,Z1129⟩⟩,⟨⟨Z284,(R u21 Z1458 21),Z2388,Z3810⟩,⟨Z546,(R (R Z1631 u28 28) u64 64),(R u57 Z2928 57),Z4050⟩,⟨(R Z826 u79 79),(R u101 Z1987 101),Z3294,(R Z826 u79 79)⟩,⟨(R u20 Z1193 20),Z2253,Z3575,(R u20 Z1193 20)⟩⟩,⟨⟨(R u65 Z447 65),Z1517,Z2439,Z3875⟩,⟨(R (R Z591 u28 28) u44 44),(R u50 Z1729 50),(R u124 (R u116 Z3098 116) 124),Z4132⟩,⟨(R u51 (R u20 Z946 20) 51),Z2052,(R u120 Z3310 120),(R u51 (R u20 Z946 20) 51)⟩,⟨(R u57 Z1251 57),(R u101 Z2316 101),Z3656,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1274 121),Z2332,Z3665⟩,⟨Z466,Z1525,Z2465,Z3880⟩,⟨Z612,(R u36 Z1770 36),(R u57 Z3112 57),Z612⟩,⟨(R u20 Z992 20),(R u57 Z2067 57),Z3321,(R u20 Z992 20)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1340 u122 122),Z2354,Z3721⟩,⟨Z491,Z1546,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3924⟩,⟨Z719,(R u101 Z1889 101),Z3193,Z719⟩,⟨(R u21 Z1083 21),(R Z2142 u58 58),Z3433,(R u21 Z1083 21)⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),Z1423,Z2375,Z3776⟩,⟨Z512,Z1588,(R (R Z2858 u115 115) u117 117),(R (R Z3965 u15 15) u79 79)⟩,⟨Z815,(R u101 Z1938 101),Z3253,Z815⟩,⟨(R u21 Z1144 21),Z2197,Z3545,(R u21 Z1144 21)⟩⟩,⟨⟨Z332,Z1500,Z2409,Z3823⟩,⟨(R Z559 u79 79),Z1646,(R u121 Z2940 121),Z4064⟩,⟨(R u20 Z897 20),(R u101 Z1999 101),(R u120 Z3299 120),(R u20 Z897 20)⟩,⟨(R u120 Z1218 120),Z2262,Z3601,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨Z35,Z1296,Z2339,Z3677⟩,⟨Z472,Z1532,Z2482,Z3884⟩,⟨Z616,(R u51 (R u36 Z1775 36) 51),(R u121 Z3137 121),Z616⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R u57 Z2080 57),Z3327,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1363 u28 28) u59 59),Z2361,Z3742⟩,⟨Z497,Z1554,(R (R Z2777 u53 53) u56 56),Z3931⟩,⟨Z777,Z1905,(R Z3206 u122 122),Z777⟩,⟨(R u85 Z1106 85),Z2161,Z3439,(R u85 Z1106 85)⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),Z1432,Z2379,Z3783⟩,⟨Z521,(R Z1603 u79 79),(R u120 (R u116 Z2892 116) 120),(R (R Z3972 u15 15) u79 79)⟩,⟨Z819,(R u37 Z1959 37),Z3260,Z819⟩,⟨(R u85 Z1166 85),Z2218,Z3564,(R u85 Z1166 85)⟩⟩,⟨⟨Z402,Z1507,Z2416,Z3840⟩,⟨Z566,Z1658,(R u124 (R u121 Z3026 121) 124),Z4077⟩,⟨Z926,(R u36 Z2022 36),(R u124 Z3303 124),Z926⟩,⟨(R u120 Z1228 120),(R u37 Z2278 37),Z3616,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1313 u58 58),Z2343,Z3708⟩,⟨Z477,Z1538,Z2487,(R (R Z3897 u15 15) u79 79)⟩,⟨(R (R Z670 u69 69) u79 79),(R u36 Z1822 36),(R Z3155 u117 117),(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1060 85),(R u121 Z2102 121),Z3335,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1373,Z2367,Z3756⟩,⟨Z501,Z1562,(R (R Z2804 u114 114) u117 117),Z3944⟩,⟨Z792,(R u37 Z1910 37),Z3231,Z792⟩,⟨(R u85 Z1110 85),(R Z2168 u122 122),Z3509,(R u85 Z1110 85)⟩⟩,⟨⟨Z172,(R Z1441 u84 84),Z2383,Z3789⟩,⟨(R Z533 u15 15),(R Z1627 u28 28),(R u120 Z2909 120),Z4035⟩,⟨Z823,(R u37 Z1970 37),(R u124 Z3291 124),Z823⟩,⟨(R u85 Z1170 85),Z2222,Z3570,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z408 1),Z1514,(R Z2432 u79 79),Z3868⟩,⟨(R (R Z588 u28 28) u44 44),(R u50 (R u36 Z1726 36) 50),(R u121 Z3038 121),Z4122⟩,⟨(R u51 (R u20 Z943 20) 51),Z2046,(R u124 (R u120 Z3307 120) 124),(R u51 (R u20 Z943 20) 51)⟩,⟨(R u57 Z1242 57),(R u101 Z2310 101),Z3652,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1336 u122 122),Z2347,Z3715⟩,⟨Z481,Z1542,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3917⟩,⟨Z710,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z3180 u58 58) u64 64),Z710⟩,⟨(R u21 Z1077 21),Z2135,Z3412,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1391,Z2371,Z3762⟩,⟨Z505,Z1580,(R (R Z2830 u53 53) u56 56),Z3952⟩,⟨Z796,(R u101 Z1932 101),(R (R Z3236 u59 59) u64 64),Z796⟩,⟨(R u21 Z1130 21),(R (R Z2191 u44 44) u59 59),Z3517,(R u21 Z1130 21)⟩⟩,⟨⟨Z287,(R u85 Z1475 85),Z2390,Z3813⟩,⟨Z547,(R (R Z1632 u28 28) u64 64),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z4054⟩,⟨Z883,(R u101 Z1988 101),(R u124 (R u120 Z3295 120) 124),Z883⟩,⟨(R u20 Z1199 20),(R u124 Z2255 124),Z3577,(R u20 Z1199 20)⟩⟩,⟨⟨Z459,Z1518,Z2444,Z3876⟩,⟨Z595,(R u50 Z1732 50),(R u124 (R Z3101 u122 122) 124),Z4139⟩,⟨(R u51 Z954 51),(R u120 Z2053 120),Z3317,(R u51 Z954 51)⟩,⟨(R Z1256 u17 17),(R u101 Z2317 101),Z3658,(R Z1256 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1277 121),Z2333,Z3666⟩,⟨Z469,Z1527,Z2468,Z3881⟩,⟨Z613,(R u51 (R u36 Z1771 36) 51),(R u57 Z3117 57),Z613⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u57 Z2070 57),Z3322,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z71 65),Z1341,Z2356,Z3722⟩,⟨Z492,Z1547,Z2753,Z3925⟩,⟨Z721,(R u101 Z1891 101),Z3200,Z721⟩,⟨(R u21 Z1085 21),(R (R Z2143 u44 44) u58 58),Z3434,(R u21 Z1085 21)⟩⟩,⟨⟨(R u20 Z153 20),(R u124 Z1424 124),Z2376,Z3778⟩,⟨Z515,Z1592,(R u120 (R u116 Z2886 116) 120),(R (R Z3966 u15 15) u79 79)⟩,⟨Z816,(R u101 Z1939 101),Z3257,Z816⟩,⟨(R u85 Z1156 85),Z2200,Z3546,(R u85 Z1156 85)⟩⟩,⟨⟨Z333,Z1501,Z2411,Z3825⟩,⟨(R Z560 u79 79),Z1654,(R u121 Z2941 121),Z4068⟩,⟨(R u50 (R u20 Z898 20) 50),Z2011,Z3300,(R u50 (R u20 Z898 20) 50)⟩,⟨Z1222,(R u124 Z2265 124),Z3611,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1310 u28 28) u58 58),Z2340,Z3690⟩,⟨Z473,Z1533,Z2484,Z3885⟩,⟨Z617,(R u51 Z1782 51),(R u121 Z3138 121),Z617⟩,⟨(R u21 Z1046 21),(R u121 Z2093 121),Z3328,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1364 u28 28) u59 59),Z2362,Z3746⟩,⟨Z498,Z1557,(R u120 Z2793 120),Z3938⟩,⟨Z789,(R u37 Z1906 37),(R Z3207 u122 122),Z789⟩,⟨(R u85 Z1107 85),(R Z2164 u122 122),Z3446,(R u85 Z1107 85)⟩⟩,⟨⟨(R u20 Z158 20),(R u124 Z1433 124),Z2380,Z3784⟩,⟨Z522,(R Z1605 u79 79),(R u120 (R u116 Z2897 116) 120),(R (R Z3979 u15 15) u79 79)⟩,⟨Z820,(R u37 Z1960 37),Z3261,Z820⟩,⟨(R u85 Z1167 85),Z2219,Z3566,(R u85 Z1167 85)⟩⟩,⟨⟨Z403,Z1511,Z2420,Z3854⟩,⟨Z567,Z1712,(R u124 (R u121 Z3028 121) 124),Z4078⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R u36 Z2029 36),(R u120 Z3304 120),(R (R (R Z932 u81 81) u84 84) u114 114)⟩,⟨(R Z1229 u84 84),(R u37 Z2287 37),Z3618,(R Z1229 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1314 u28 28) u58 58),Z2344,Z3710⟩,⟨Z478,Z1539,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3902⟩,⟨Z671,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3158,Z671⟩,⟨(R u85 Z1062 85),(R u121 Z2106 121),Z3337,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1388,Z2368,Z3758⟩,⟨Z502,Z1566,Z2806,Z3945⟩,⟨Z793,(R u37 Z1911 37),(R (R Z3232 u59 59) u64 64),Z793⟩,⟨(R u85 Z1111 85),(R Z2169 u122 122),Z3510,(R u85 Z1111 85)⟩⟩,⟨⟨Z178,(R u21 Z1449 21),Z2385,Z3791⟩,⟨Z541,(R (R Z1628 u28 28) u64 64),(R u57 Z2924 57),Z4041⟩,⟨(R Z824 u79 79),(R u37 Z1972 37),(R u120 Z3292 120),(R Z824 u79 79)⟩,⟨Z1182,Z2250,Z3572,Z1182⟩⟩,⟨⟨(R u65 Z434 65),Z1515,Z2435,Z3873⟩,⟨(R (R Z589 u28 28) u44 44),(R u36 Z1727 36),(R u121 Z3041 121),Z4123⟩,⟨(R u20 Z944 20),(R u120 Z2047 120),(R u124 (R u120 Z3308 120) 124),(R u20 Z944 20)⟩,⟨(R u57 Z1245 57),(R u101 Z2311 101),Z3653,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1337 u122 122),Z2348,Z3716⟩,⟨Z484,Z1543,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3918⟩,⟨Z711,(R u37 Z1873 37),(R (R Z3181 u58 58) u64 64),Z711⟩,⟨(R u21 Z1078 21),(R (R Z2138 u44 44) u58 58),Z3417,(R u21 Z1078 21)⟩⟩,⟨⟨Z141,Z1392,Z2372,Z3763⟩,⟨Z506,Z1583,(R u120 Z2840 120),Z3959⟩,⟨Z797,(R u101 Z1933 101),(R Z3237 u59 59),Z797⟩,⟨(R u21 Z1131 21),(R (R Z2193 u44 44) u59 59),Z3521,(R u21 Z1131 21)⟩⟩,⟨⟨Z288,(R u85 Z1478 85),Z2394,Z3817⟩,⟨Z548,Z1635,(R u121 Z2935 121),Z4055⟩,⟨(R u20 Z894 20),(R u101 Z1995 101),(R u124 Z3296 124),(R u20 Z894 20)⟩,⟨(R Z1206 u56 56),Z2256,Z3578,(R Z1206 u56 56)⟩⟩,⟨⟨Z460,Z1519,(R (R Z2458 u44 44) u64 64),Z3877⟩,⟨Z597,(R (R (R Z1761 u97 97) u100 100) u114 114),Z3105,Z4140⟩,⟨(R u51 Z956 51),(R u120 Z2057 120),Z3318,(R u51 Z956 51)⟩,⟨(R u121 Z1265 121),Z2325,Z3660,(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1282 u81 81),Z2335,Z3668⟩,⟨Z470,Z1529,Z2470,Z3882⟩,⟨Z614,(R u51 (R u36 Z1773 36) 51),(R u57 Z3118 57),Z614⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u57 Z2074 57),Z3323,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z90 1),Z1355,Z2358,Z3724⟩,⟨Z495,Z1550,(R u50 Z2770 50),Z3929⟩,⟨Z722,(R u101 Z1895 101),Z3204,Z722⟩,⟨(R u85 Z1103 85),Z2147,Z3436,(R u85 Z1103 85)⟩⟩,⟨⟨(R u20 Z155 20),(R u124 Z1427 124),Z2377,Z3780⟩,⟨Z516,Z1597,(R u120 Z2889 120),(R (R Z3970 u15 15) u79 79)⟩,⟨Z817,Z1957,Z3258,Z817⟩,⟨(R u85 Z1157 85),Z2203,Z3559,(R u85 Z1157 85)⟩⟩,⟨⟨Z400,Z1503,Z2413,Z3830⟩,⟨(R Z564 u79 79),Z1655,(R u121 Z2944 121),Z4069⟩,⟨(R u50 (R u20 Z899 20) 50),(R u36 Z2016 36),(R u124 (R u120 Z3301 120) 124),(R u50 (R u20 Z899 20) 50)⟩,⟨(R u120 Z1223 120),(R u124 Z2268 124),Z3614,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1311 u28 28) u58 58),Z2341,Z3696⟩,⟨Z474,Z1536,Z2485,Z3886⟩,⟨(R (R Z639 u5 5) u15 15),(R u51 Z1785 51),(R u121 Z3143 121),(R (R Z639 u5 5) u15 15)⟩,⟨(R u21 Z1050 21),(R u121 Z2096 121),Z3331,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1365 u28 28) u59 59),Z2365,Z3749⟩,⟨Z499,Z1558,(R u120 Z2794 120),Z3939⟩,⟨Z790,(R u37 Z1907 37),(R Z3210 u122 122),Z790⟩,⟨(R u85 Z1108 85),(R Z2166 u122 122),Z3471,(R u85 Z1108 85)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u124 Z1436 124),Z2381,Z3786⟩,⟨Z528,Z1606,(R u120 (R u116 Z2898 116) 120),(R (R Z3980 u15 15) u79 79)⟩,⟨Z821,(R u37 Z1961 37),Z3262,Z821⟩,⟨(R u85 Z1168 85),Z2220,Z3568,(R u85 Z1168 85)⟩⟩,⟨⟨Z404,Z1512,Z2425,Z3861⟩,⟨(R Z586 u28 28),(R u36 Z1723 36),(R u124 (R u121 Z3029 121) 124),Z4114⟩,⟨Z936,(R Z2035 u56 56),(R u120 Z3305 120),Z936⟩,⟨Z1235,Z2299,Z3619,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1317,Z2345,Z3712⟩,⟨Z479,Z1540,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3903⟩,⟨Z688,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3178,Z688⟩,⟨(R u85 Z1066 85),(R Z2112 u97 97),Z3339,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1389,Z2369,Z3759⟩,⟨Z503,Z1571,(R u51 Z2823 51),Z3946⟩,⟨Z794,(R u37 Z1913 37),(R (R Z3233 u59 59) u64 64),Z794⟩,⟨Z1128,Z2170,Z3512,Z1128⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R u21 Z1452 21),Z2387,Z3792⟩,⟨Z542,(R (R Z1629 u28 28) u64 64),(R u57 Z2925 57),Z4049⟩,⟨(R Z825 u79 79),(R u101 Z1986 101),Z3293,(R Z825 u79 79)⟩,⟨(R u20 Z1187 20),(R u124 Z2252 124),Z3574,(R u20 Z1187 20)⟩⟩,⟨⟨(R u65 Z443 65),Z1516,Z2437,Z3874⟩,⟨(R (R Z590 u28 28) u44 44),(R u50 (R u36 Z1728 36) 50),(R u124 Z3088 124),Z4124⟩,⟨(R u51 (R u20 Z945 20) 51),(R u120 Z2051 120),(R u124 Z3309 124),(R u51 (R u20 Z945 20) 51)⟩,⟨(R u57 Z1248 57),(R u101 Z2313 101),Z3654,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1338 u122 122),Z2351,Z3718⟩,⟨Z486,Z1544,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),(R (R Z3919 u15 15) u79 79)⟩,⟨Z713,(R u37 Z1879 37),(R Z3183 u58 58),Z713⟩,⟨(R u21 Z1080 21),(R (R Z2140 u44 44) u58 58),Z3424,(R u21 Z1080 21)⟩⟩,⟨⟨(R u20 Z149 20),Z1393,Z2373,Z3764⟩,⟨Z507,Z1584,(R u120 Z2841 120),Z3960⟩,⟨(R Z801 u15 15),(R u101 Z1936 101),Z3247,(R Z801 u15 15)⟩,⟨(R u21 Z1133 21),(R (R Z2194 u44 44) u59 59),Z3524,(R u21 Z1133 21)⟩⟩,⟨⟨Z289,(R u85 Z1481 85),Z2399,Z3820⟩,⟨Z554,Z1642,(R u121 Z2937 121),Z4056⟩,⟨(R u20 Z895 20),(R u101 Z1996 101),(R u124 Z3297 124),(R u20 Z895 20)⟩,⟨Z1216,(R u124 Z2259 124),Z3579,Z1216⟩⟩,⟨⟨Z462,Z1520,(R (R Z2460 u44 44) u64 64),Z3878⟩,⟨Z603,(R (R (R Z1762 u97 97) u100 100) u114 114),(R u57 Z3106 57),Z4167⟩,⟨(R (R (R Z985 u81 81) u84 84) u115 115),(R Z2059 u100 100),Z3319,(R (R (R Z985 u81 81) u84 84) u115 115)⟩,⟨(R u121 Z1268 121),Z2329,Z3661,(R u121 Z1268 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
