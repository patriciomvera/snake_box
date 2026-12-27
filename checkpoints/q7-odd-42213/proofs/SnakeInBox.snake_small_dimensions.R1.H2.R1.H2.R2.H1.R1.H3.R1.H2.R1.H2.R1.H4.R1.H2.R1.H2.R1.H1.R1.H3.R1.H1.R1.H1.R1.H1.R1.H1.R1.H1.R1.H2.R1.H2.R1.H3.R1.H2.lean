import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2728052 : Store4 := (node (node (node (node (node (lf 155653) (lf 123708011454623) (lf 5839118407) (lf 14020088513050138345532)) (node (lf 918828892453707908) (lf 15906349229) (lf 14027448465) (lf 3522841)) (node (lf 30238247673875) (lf 846777897163456660) (lf 53332555816989) (lf 3408215)) (node (lf 102815008776339) (lf 1564735) (lf 1013431976714698912) (lf 86871887822876))) (node (node (lf 11074117765) (lf 368677) (lf 1794253) (lf 140203773386943)) (node (lf 927837191354318991) (lf 16040452263) (lf 1761491) (lf 3244331)) (node (lf 87421443301523) (lf 106115288719513) (lf 123709890863261) (lf 3440993)) (node (lf 8117414157133615890572) (lf 69823216607263) (lf 1639378441399271468) (lf 1753174))) (node (node (lf 10134610055) (lf 100617059360903) (lf 14832738501) (lf 17248821441)) (node (lf 12013707411) (lf 11879702673) (lf 12617996333166656897094) (lf 3506487)) (node (lf 6715326495144419672198) (lf 33539064504349) (lf 69825364451415) (lf 3342701)) (node (lf 8191210140627843104918) (lf 105015642808479) (lf 1153052362329948336) (lf 8191210140627843104918))) (node (node (lf 10268778631) (lf 3288703013) (lf 14966989007) (lf 3490055)) (node (lf 99516339626131) (lf 12282388627) (lf 189122443157528) (lf 3162439)) (node (lf 828750302635278484) (lf 103916399665309) (lf 140202699579599) (lf 3506557)) (node (lf 35736342732817) (lf 106115557171377) (lf 8523849851) (lf 35736342732817)))) (node (node (node (lf 1204359) (lf 106113677893777) (lf 14430101703) (lf 1153060609606910172)) (node (lf 43432789811215) (lf 4228259887) (lf 1712333) (lf 3522845)) (node (lf 47830836387863) (lf 1396149973036711958) (lf 68725987057693) (lf 3539287)) (node (lf 51129505521685) (lf 35738356211759) (lf 1153045214430625952) (lf 100066161770526))) (node (node (lf 13221798021) (lf 3557138469) (lf 5436448837) (lf 9445881521099197104318)) (node (lf 82209907429036952849072136) (lf 8781505959783715618958) (lf 14430134419) (lf 3391789)) (node (lf 100615985504407) (lf 105565532897432) (lf 16980353181) (lf 3375461)) (node (lf 86441664234464075638292494) (lf 106115691405495) (lf 138554371571884) (lf 2064508))) (node (node (lf 13355901063) (lf 3288637449) (lf 15906480269) (lf 3195139)) (node (lf 15944596496403) (lf 12953460881) (lf 12617996332616565440534) (lf 3309887)) (node (lf 48929945346057) (lf 35738221977629) (lf 69825364418591) (lf 3482023)) (node (lf 18144022470681) (lf 7084410014100092207262) (lf 203417839091762) (lf 18144022470681))) (node (node (lf 10268844169) (lf 7315234853) (lf 13893165199) (lf 3211535)) (node (lf 99516339658901) (lf 33538661834773) (lf 6107586587) (lf 3162443)) (node (lf 1269787) (lf 106115557138589) (lf 9371954918371161194702) (lf 3408255)) (node (lf 53328528744465) (lf 141300197695665) (lf 8523833403) (lf 53328528744465)))) (node (node (node (lf 4630585349) (lf 123705863905425) (lf 117661570228358) (lf 1153060608667254972)) (node (lf 96216999387271) (lf 7449600047) (lf 15101206673) (lf 3522847)) (node (lf 30238650327059) (lf 7010591510958326464662) (lf 139103322218715) (lf 3342681)) (node (lf 85837127663781805736280076) (lf 69823350956079) (lf 195720318058532) (lf 139648580960286))) (node (node (lf 4764852231) (lf 1368103) (lf 6241755205) (lf 141304359002337)) (node (lf 7674638256168252850316) (lf 35737416622097) (lf 14765670548) (lf 3424565)) (node (lf 118209782161559) (lf 12819341499) (lf 69825498701915) (lf 3539301)) (node (lf 105014166282391) (lf 106115691372703) (lf 1648386740299874350) (lf 105014166282391))) (node (node (lf 13745036271623) (lf 162730942447624) (lf 6376005711) (lf 3293443)) (node (lf 29139004497941) (lf 3959857203) (lf 999917328870719638) (lf 3440961)) (node (lf 10330573015638421438472) (lf 68723839311901) (lf 123710025162959) (lf 3252619)) (node (lf 18144022437905) (lf 1441187619047702576) (lf 2056403) (lf 18144022437905))) (node (node (lf 9887797121270329483268) (lf 11879686309) (lf 8781650092566125265038) (lf 3277077)) (node (lf 12147957909) (lf 11363464594523139899412) (lf 16846135515) (lf 3293515)) (node (lf 50029859659795) (lf 139101174472861) (lf 53332555800609) (lf 3539327)) (node (lf 88521357631633) (lf 9445602264933327044768) (lf 16980598971) (lf 88521357631633)))) (node (node (node (lf 9463472261) (lf 8264866511433774596240) (lf 745549) (lf 1720444884831944766)) (node (lf 113811198713999) (lf 11879702671) (lf 6107619411) (lf 3457321)) (node (lf 47832447049751) (lf 9076653869361651826838) (lf 15101305037) (lf 3277149)) (node (lf 103914386186381) (lf 69823216705567) (lf 24025546790) (lf 1490998))) (node (node (lf 9597689991) (lf 450599) (lf 14027432133) (lf 141304358772929)) (node (lf 1812111379) (lf 4362477585) (lf 1761367) (lf 3359031)) (node (lf 100615985488007) (lf 1548349) (lf 53332690001951) (lf 3457383)) (node (lf 122606218076303) (lf 140200686117023) (lf 140203773255855) (lf 122606218076303))) (node (node (lf 1677795333) (lf 1532077) (lf 7449731143) (lf 3449251)) (node (lf 10182836931262867980292) (lf 12282405043) (lf 9076798001593970114710) (lf 3547567)) (node (lf 88520954912905) (lf 68723570745373) (lf 140202833862815) (lf 3375485)) (node (lf 53328528793617) (lf 106115691421857) (lf 17114783959) (lf 53328528793617))) (node (node (lf 112710479093893) (lf 12684992677) (lf 1513262256791076940) (lf 3408153)) (node (lf 12147925125) (lf 846777897163571364) (lf 14967070875) (lf 3244369)) (node (lf 87421711769747) (lf 139100905906333) (lf 12986944728738332016672) (lf 1179664)) (node (lf 106113677910169) (lf 1679557) (lf 68726792364093) (lf 106113677910169))))) (node (node (node (node (lf 141838207991812) (lf 88521223381137) (lf 5302181895) (lf 1711436585126035516)) (node (lf 1171471) (lf 15906218125) (lf 15101206735) (lf 3244315)) (node (lf 47830433718291) (lf 1499191) (lf 68725718605853) (lf 3424599)) (node (lf 981886983952629915) (lf 35738356244535) (lf 1153045214564941984) (lf 98966515908636))) (node (node (lf 13221601413) (lf 3557072901) (lf 1794255) (lf 9445881521099734106334)) (node (lf 927837191354310790) (lf 12819226767) (lf 1794259) (lf 3260715)) (node (lf 100615582834835) (lf 106115288703129) (lf 139103322218653) (lf 3490145)) (node (lf 1302559) (lf 96111964126363120197550110) (lf 16980484301) (lf 139652339056726))) (node (node (lf 11208351879) (lf 12215238823) (lf 13758931085) (lf 1157564759124213952)) (node (lf 14161191059) (lf 106114751766673) (lf 12617996333166656897046) (lf 3522871)) (node (lf 7895918115861830975622) (lf 68723570860085) (lf 52232909938719) (lf 3211631)) (node (lf 8191210140627843104910) (lf 140200551833775) (lf 1007699) (lf 8191210140627843104910))) (node (node (lf 84122371432581) (lf 4094042157) (lf 16040730831) (lf 3244301)) (node (lf 10537312403) (lf 12550824083) (lf 1794139) (lf 3211591)) (node (lf 828746454143238280) (lf 139100906021045) (lf 122609976598687) (lf 3539325)) (node (lf 53328528777233) (lf 106115557171361) (lf 8389615707) (lf 53328528777233)))) (node (node (node (lf 9798992004) (lf 123705863938193) (lf 13893165191) (lf 1153060609606910140)) (node (lf 43432789794823) (lf 7449485359) (lf 14027432081) (lf 3359007)) (node (lf 30238247673863) (lf 1396146124410372118) (lf 68725718491165) (lf 3178841)) (node (lf 51129237020685) (lf 35738356211743) (lf 23891640388) (lf 117658348077086))) (node (node (lf 1105927) (lf 3557072901) (lf 6241787981) (lf 9445881518900173848766)) (node (lf 82209907429036952849055752) (lf 1450033) (lf 14698569875) (lf 3178801)) (node (lf 118208171548823) (lf 105565532881048) (lf 9298167940976811278492) (lf 3391845)) (node (lf 86441664369572614550798358) (lf 106115691405471) (lf 1957999) (lf 2080894))) (node (node (lf 13356032135) (lf 1333091880531165192) (lf 8707854109071898083468) (lf 3227907)) (node (lf 29138736029715) (lf 864788446912544912) (lf 122609976533143) (lf 3350935)) (node (lf 10330320810210796666888) (lf 68723839311925) (lf 123710025195735) (lf 3391859)) (node (lf 18144022470673) (lf 9371810785588751483038) (lf 2056439) (lf 18144022470673))) (node (node (lf 1155085) (lf 7315365933) (lf 16040845519) (lf 3326223)) (node (lf 10537345173) (lf 1387141674136125476) (lf 104576584825608357357961242) (lf 3195211)) (node (lf 17044376608787) (lf 139101174472885) (lf 8265145767599913156766) (lf 3441023)) (node (lf 53330676293657) (lf 9445602264933595545776) (lf 8255135803) (lf 53330676293657)))) (node (node (node (lf 2483200005) (lf 123708011454617) (lf 1630405) (lf 2089087)) (node (lf 113809185431687) (lf 7449468943) (lf 1712273) (lf 3375401)) (node (lf 47832446984211) (lf 9076653869361651925158) (lf 123709890977949) (lf 3359067)) (node (lf 85837127663781805736230924) (lf 69823350956063) (lf 7449665575) (lf 1474612))) (node (node (lf 2617434119) (lf 3691372583) (lf 7315497029) (lf 141304359002305)) (node (lf 7674638256168252850312) (lf 4362477613) (lf 14094467220) (lf 3473717)) (node (lf 100615985488019) (lf 12685107355) (lf 53332690034719) (lf 3359079)) (node (lf 122606352326807) (lf 140200686117047) (lf 17114718415) (lf 122606352326807))) (node (node (lf 1140924423) (lf 162730942431240) (lf 7449747535) (lf 3326211)) (node (lf 29138736029701) (lf 3557187603) (lf 1108007568553951382) (lf 3473729)) (node (lf 88520954929301) (lf 33538661785629) (lf 123710025162911) (lf 3449251)) (node (lf 35736342749209) (lf 1441187619047702560) (lf 2056371) (lf 35736342749209))) (node (node (lf 86321394720901) (lf 12685025453) (lf 1712209) (lf 3211543)) (node (lf 99516339626117) (lf 1387141674136010772) (lf 14832853147) (lf 3342667)) (node (lf 10404224882845128286226) (lf 103915996946589) (lf 106389051217826615441096736) (lf 85771570872336)) (node (lf 106113677910173) (lf 9445602263833815416992) (lf 17114816731) (lf 106113677910173)))) (node (node (node (lf 10000343173) (lf 8265006124671624773784) (lf 745551) (lf 1720444884026638398)) (node (lf 113810124955783) (lf 16040468655) (lf 5839151123) (lf 3522857)) (node (lf 47832446984199) (lf 9076653868811560468630) (lf 16980386013) (lf 3318163)) (node (lf 121508719763613) (lf 34638307647519) (lf 1941613) (lf 139650191573046))) (node (node (lf 10134560903) (lf 319495) (lf 14832771277) (lf 17249050849)) (node (lf 5570207763) (lf 11215908654132681342992) (lf 52232775721031) (lf 3408183)) (node (lf 118208171532423) (lf 35738222026805) (lf 69825498701903) (lf 3506535)) (node (lf 122608365592719) (lf 105015911309471) (lf 2105583) (lf 122608365592719))) (node (node (lf 1677860873) (lf 1532079) (lf 7449862223) (lf 3514795)) (node (lf 86321931657363) (lf 12550840499) (lf 53332287348761) (lf 3227973)) (node (lf 101715631349909) (lf 106115557187765) (lf 140202699612375) (lf 3391869)) (node (lf 53330676293663) (lf 106115691389089) (lf 17114783927) (lf 53330676293663))) (node (node (lf 112711552835717) (lf 11611185293) (lf 1513254010252525584) (lf 3424537)) (node (lf 6641530511650192507012) (lf 846777897163571348) (lf 9224371956933029675162) (lf 3342673)) (node (lf 102815008792731) (lf 9298023808194401697964) (lf 12986944727638820388896) (lf 85772107743256)) (node (lf 123705863954585) (lf 13758931077) (lf 1711436586065690716) (lf 123705863954585))))) (node (node (node (node (lf 1106053) (lf 106113677893785) (lf 5839052807) (lf 141304224522429)) (node (lf 17043571204103) (lf 8707709976289488437388) (lf 14027448465) (lf 3293467)) (node (lf 17044108140551) (lf 34638307581975) (lf 68725987057741) (lf 3473751)) (node (lf 1286173) (lf 35738356244511) (lf 9445746397716005126304) (lf 123155772080156))) (node (node (lf 11074183301) (lf 434213) (lf 14631420108) (lf 9445881521099734106302)) (node (lf 44532435656713) (lf 16040583343) (lf 1728659) (lf 3309867)) (node (lf 118207768879251) (lf 105565532897460) (lf 16980353229) (lf 3514795)) (node (lf 34636696870935) (lf 96114251527134608856825886) (lf 16980484269) (lf 1835104))) (node (node (lf 13355835527) (lf 11678310534) (lf 15906611405) (lf 3162371)) (node (lf 7748434236364146507923) (lf 12953460909) (lf 12617969311018801217558) (lf 3211583)) (node (lf 7896026205551422750854) (lf 68723570860061) (lf 69825364451359) (lf 3285391)) (node (lf 8191210140627843072142) (lf 140200551833759) (lf 1007667) (lf 8191210140627843072142))) (node (node (lf 9731907717) (lf 7315267629) (lf 14966972615) (lf 3293453)) (node (lf 12147925139) (lf 837769598330101906) (lf 6376104027) (lf 3293511)) (node (lf 828750302635278472) (lf 139100906021021) (lf 140202699579551) (lf 3359103)) (node (lf 53330676293661) (lf 106115557105825) (lf 8389615675) (lf 53330676293661)))) (node (node (node (lf 1089541) (lf 123708011454621) (lf 14430036103) (lf 1153060609606779068)) (node (lf 9961593105863934074886) (lf 4228243495) (lf 14027432081) (lf 3408159)) (node (lf 47830433718279) (lf 1396149973036613654) (lf 12839492372788972978204) (lf 3227993)) (node (lf 51131384569877) (lf 69823350956087) (lf 23891640356) (lf 123155906297886))) (node (node (lf 2617319431) (lf 11544076420) (lf 7315529805) (lf 9408965512754617893054)) (node (lf 7674566190327676371080) (lf 4362477615) (lf 14832672917) (lf 3375413)) (node (lf 100615582834823) (lf 4228358203) (lf 1826911) (lf 3424613)) (node (lf 86441664369572614550765582) (lf 140200686117051) (lf 8523735119) (lf 86441664369572614550765582))) (node (node (lf 7305658333200028598407) (lf 162730942447652) (lf 1695823) (lf 3252619)) (node (lf 29139004465171) (lf 1466419) (lf 135804653068439) (lf 3375425)) (node (lf 10330573015638421454868) (lf 35738221912093) (lf 140202833862875) (lf 3506547)) (node (lf 35736342749213) (lf 1581121) (lf 2023635) (lf 35736342749213))) (node (node (lf 15944059559941) (lf 7315234829) (lf 14966972559) (lf 3457297)) (node (lf 99516071190661) (lf 1387141674136125460) (lf 14967087323) (lf 3244363)) (node (lf 32437673631771) (lf 106115557073053) (lf 9371954918371161129118) (lf 3473791)) (node (lf 53330676293649) (lf 9445602264933595545760) (lf 17114833147) (lf 53330676293649)))) (node (node (node (lf 4630683653) (lf 123708011454609) (lf 1613961) (lf 1720444884832075870)) (node (lf 96217938927759) (lf 11879702695) (lf 15101206673) (lf 3408169)) (node (lf 30238650327047) (lf 9076653869361651925142) (lf 16980353243) (lf 3391835)) (node (lf 88521223397525) (lf 34638576148511) (lf 24025874502) (lf 117659958689846))) (node (node (lf 4764917767) (lf 385063) (lf 7315628109) (lf 17249067233)) (node (lf 7674638256168252833928) (lf 3288702993) (lf 120960373522580) (lf 3506485)) (node (lf 118208171532435) (lf 12819325083) (lf 53332690001999) (lf 3408231)) (node (lf 105014166282383) (lf 106115691307167) (lf 17114718383) (lf 105014166282383))) (node (node (lf 1677795335) (lf 163831125229612) (lf 5436465167) (lf 3350935)) (node (lf 29139004465157) (lf 3959873587) (lf 1108003719927611542) (lf 3506497)) (node (lf 88520954929289) (lf 68723570810925) (lf 140202833862863) (lf 3187075)) (node (lf 53328528793625) (lf 1441187619047604256) (lf 1728691) (lf 53328528793625))) (node (node (lf 95118293082253) (lf 11879686285) (lf 53331750412305) (lf 3277079)) (node (lf 10537312389) (lf 103916265447573) (lf 14967070931) (lf 3178833)) (node (lf 10404369013426366930962) (lf 139100905971885) (lf 12986944728738600517664) (lf 86871082516496)) (node (lf 123705863954589) (lf 1613893) (lf 17114816699) (lf 123705863954589)))) (node (node (node (lf 11074084997) (lf 8265006124671624773776) (lf 181425459019852) (lf 14093884496544365527102)) (node (lf 927828394321764486) (lf 12819226791) (lf 6107586579) (lf 3162411)) (node (lf 84022336846697872777953286) (lf 106115288719541) (lf 15101304989) (lf 3375457)) (node (lf 8117288054694580748428) (lf 69823216672815) (lf 8389501005) (lf 1572928))) (node (node (lf 11208302727) (lf 3691372583) (lf 15906513101) (lf 17249050817)) (node (lf 10134659219) (lf 106114751783057) (lf 52232775720983) (lf 3424567)) (node (lf 118209782210711) (lf 35738222026781) (lf 53332689936415) (lf 3539303)) (node (lf 7010483411371519295630) (lf 140200551866551) (lf 2105581) (lf 7010483411371519295630))) (node (node (lf 84122371432583) (lf 12483674284) (lf 7449731087) (lf 3547567)) (node (lf 99516071190675) (lf 12148170899) (lf 189122443157590) (lf 3293509)) (node (lf 6789122479188201341064) (lf 106115557187741) (lf 122610245099679) (lf 3416479)) (node (lf 35736342732825) (lf 106115691323553) (lf 16577650871) (lf 35736342732825))) (node (node (lf 112711552966797) (lf 15906218149) (lf 15101206735) (lf 3473689)) (node (lf 1237015) (lf 828761849185206420) (lf 1810525) (lf 3277139)) (node (lf 120407194837147) (lf 9298023808194401632412) (lf 123709890896033) (lf 1245208)) (node (lf 106113677910161) (lf 1613957) (lf 1711436586065690684) (lf 106113677910161))))) (node (node (node (node (lf 1204357) (lf 123705863938201) (lf 1468220762757849094) (lf 139104127525053)) (node (lf 25840603766799) (lf 3288719399) (lf 15101206733) (lf 3490077)) (node (lf 30238650343447) (lf 1396149973036711974) (lf 53332555702301) (lf 3490135)) (node (lf 51131384569883) (lf 69823350956091) (lf 1153045214564843680) (lf 1277980))) (node (node (lf 13221666949) (lf 303109) (lf 1679437) (lf 9445881521099733975230)) (node (lf 44533509398537) (lf 16040452239) (lf 14698602707) (lf 3326251)) (node (lf 87421443301511) (lf 101717040857240) (lf 14832738461) (lf 3539297)) (node (lf 52228882915351) (lf 96114251522628260181950494) (lf 15906480301) (lf 139653010145376))) (node (node (lf 11208417415) (lf 3288653861) (lf 14832738445) (lf 3187075)) (node (lf 1220629) (lf 11879686289) (lf 12617996333166656798742) (lf 3277119)) (node (lf 1253401) (lf 35738221977645) (lf 69825364418639) (lf 3342703)) (node (lf 1318945) (lf 140200551768223) (lf 679987) (lf 1318945))) (node (node (lf 10268778629) (lf 4094009381) (lf 16040714439) (lf 3326221)) (node (lf 86321931657349) (lf 1482805) (lf 6376087635) (lf 3342663)) (node (lf 828750302635262088) (lf 106115557138605) (lf 140202699514015) (lf 3383707)) (node (lf 35736342700049) (lf 106115288670369) (lf 8523833435) (lf 35736342700049)))) (node (node (node (lf 1409359877) (lf 106113677861009) (lf 118211393151111) (lf 1139548160517701820)) (node (lf 87420906365063) (lf 7449468967) (lf 1843409) (lf 3490079)) (node (lf 47832447000599) (lf 11437260579116744491030) (lf 15101305051) (lf 3293529)) (node (lf 85837127663781805736280084) (lf 35738356146207) (lf 23891312676) (lf 1294366))) (node (node (lf 4764803079) (lf 12080947332) (lf 5436448781) (lf 17249067261)) (node (lf 7674638247921714299016) (lf 3288719377) (lf 14765670596) (lf 3391797)) (node (lf 118207768879239) (lf 4094124083) (lf 53332690034775) (lf 3457381)) (node (lf 105014166282395) (lf 106115691372719) (lf 8523735087) (lf 105014166282395))) (node (node (lf 1122313) (lf 162730271342600) (lf 5436465223) (lf 3260675)) (node (lf 15944596496389) (lf 3691421747) (lf 1108007568553951430) (lf 3408193)) (node (lf 10330573015638421454856) (lf 68723839311917) (lf 123710025195679) (lf 3539315)) (node (lf 53328528793629) (lf 11806208975238779502624) (lf 2023603) (lf 53328528793629))) (node (node (lf 24740957921293) (lf 90673421238059478307602444) (lf 16040714383) (lf 3178773)) (node (lf 10268876933) (lf 1387137825643986964) (lf 14832853203) (lf 3260747)) (node (lf 50029859676187) (lf 139101174472877) (lf 1843297) (lf 3506559)) (node (lf 88521357631641) (lf 9445602264933595480224) (lf 16980599003) (lf 88521357631641)))) (node (node (node (lf 4630814725) (lf 7084274890716363292816) (lf 114362498449544) (lf 1720444884832075838)) (node (lf 113810124972175) (lf 12819243183) (lf 1728595) (lf 3424553)) (node (lf 47830836371463) (lf 9076626847213796245654) (lf 14832853149) (lf 3490139)) (node (lf 121506572230805) (lf 69823216705591) (lf 24025874470) (lf 123157516910646))) (node (node (lf 79187223900077411688054791) (lf 3691307015) (lf 7315496973) (lf 17249067201)) (node (lf 1543675923) (lf 35737416605713) (lf 14765555860) (lf 3522869)) (node (lf 118209782145171) (lf 9224227824150620029082) (lf 69825498701911) (lf 3424615)) (node (lf 87421577519247) (lf 140200686117039) (lf 16040714415) (lf 87421577519247))) (node (node (lf 13745036271621) (lf 1433773) (lf 6375989319) (lf 3416479)) (node (lf 10182728842672787832836) (lf 3691405331) (lf 1108007568553853078) (lf 3522881)) (node (lf 101715094462601) (lf 68723570810909) (lf 123710025097375) (lf 3219847)) (node (lf 35736342749201) (lf 1441187618913386528) (lf 137455463973042) (lf 35736342749201))) (node (node (lf 112710479126669) (lf 15906250925) (lf 53331750395921) (lf 3375385)) (node (lf 12147990677) (lf 101716973625493) (lf 16846151899) (lf 3211601)) (node (lf 10404369013426501148690) (lf 139100905971869) (lf 12986944728738600452128) (lf 123154966773776)) (node (lf 88521357598865) (lf 178125984538628) (lf 2072701) (lf 88521357598865)))) (node (node (node (lf 13221568645) (lf 1351717) (lf 1695949) (lf 141304358756543)) (node (lf 927837190414786694) (lf 11745419407) (lf 1522266157846519826) (lf 3195179)) (node (lf 84023517438318590189256710) (lf 101717107974297) (lf 139103322218701) (lf 3408225)) (node (lf 8117414157133615939732) (lf 69823216672799) (lf 8389500973) (lf 123159664394326))) (node (node (lf 13355786375) (lf 3691307015) (lf 14027432077) (lf 141304224555201)) (node (lf 10403094675) (lf 12953460911) (lf 48934106488855) (lf 3473719)) (node (lf 118209782145159) (lf 68723839311931) (lf 69825498701855) (lf 3178861)) (node (lf 8191075032088930599054) (lf 140200551866527) (lf 2105521) (lf 8191075032088930599054))) (node (node (lf 9731907719) (lf 1417261) (lf 14027448519) (lf 3383707)) (node (lf 10268876947) (lf 12550856883) (lf 189121973370904) (lf 3342661)) (node (lf 720660063086346376) (lf 139101174472891) (lf 140202699612319) (lf 3441021)) (node (lf 53328528777241) (lf 141300197744801) (lf 2056315) (lf 53328528777241))) (node (node (lf 918820095555379332) (lf 12684992653) (lf 1712335) (lf 3490073)) (node (lf 17044108140563) (lf 846776247694688404) (lf 68725987057755) (lf 3359063)) (node (lf 120407060603027) (lf 9298010295745849426076) (lf 1153045214564942032) (lf 139648178307096)) (node (lf 123705863954577) (lf 1630279) (lf 1711436586065559612) (lf 123705863954577))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eb60e6838b07a5 0xd2430785290f0d 0x173c18c47af8672 0x1d4c39043118622) (w 0xb6418a43198cf6 0x1ec62f086188e43 0xedc12e47b3873e 0x170c30c43ad875a)) (q (w 0x1cae3ae872a8f6b 0x19dc32f86ff098d 0x136c26347b7829e 0xc8c17d47b98a72) (w 0x17642b084ce8f77 0x1efe3b386fe8f7b 0x19dc3e0c7670d71 0x1f1629f87b28f87))) (q (q (w 0x1c7c3e3c75d0eb5 0x1f2e2ba85fb0f93 0xa3e6c59d0a0a 0x2ba3e7c05500b2) (w 0x1f4621280810126 0x1f4e2e685d10c45 0x1f5626187bf0ced 0x1f5e30c85c50611)) (q (w 0x196432d876b0d82 0x130a32cc7030e0e 0x174425847d98b8e 0xc223eec6090fb7) (w 0x1f8608c87df859e 0x134a3f1c5ed0c11 0x1f9e09587e58bb2 0x1d643f4c7670ec9)))) (q (q (q (w 0x15242ff86190fd7 0x49c00547ed8bc2 0x173426b41218242 0x154420484d189a2) (w 0x1fc61fe84b28fdf 0x1fd62e887f381f2 0x1ee23fbc0d105d9 0xed412e47b98212)) (q (w 0x7e40b243ab8756 0x17b4319860c876b 0x1fee07884b08ff3 0x1e943c782010f39) (w 0x1ffe3ae86ce8ffb 0x6f2400c48f0afd 0x17b430648038772 0x201e1b587f8900b))) (q (q (w 0x1d94404c7670e39 0x1ac63a986b09017 0x1f9625085650fc9 0x189a026c40d0099) (w 0x1c12406c5650772 0x1ab2382c7390e92 0xf1418a480f8f82 0x202437f48118bb6)) (q (w 0x1c8a404c4c10dff 0x204e36a87238e4a 0x1eaa40ac7ff0d5d 0x18523f2c7a10fca) (w 0x7e440148178b86 0x20661fc84ae9007 0x135a40dc5ed0c15 0x135e2ec8565081a))))) (q (q (q (q (w 0x186240ec40d09a1 0x1d9c366481f871a 0x208e31888049043 0x1b3208ec6730239) (w 0x1ac417946738f82 0x1e0a412c3cf0da2 0x173c17d478381e2 0x20a61fc84b6904f)) (q (w 0x162235cc6b9060d 0x3c43c9482b891e 0x196e32d8686905b 0x1074352871b0de1) (w 0xb7417d468784aa 0x1034005482f81ca 0x20ce1b5860c9063 0x20d60fc83b907e1))) (q (q (w 0x1a9e12a86550d4d 0xc5241bc4a10961 0xddc30648398bb6 0x20f62f8825c9077) (w 0x1eca3f3c5650fcd 0x1e0a41fc5771016 0x14a4258478381d6 0x210e138825c9083)) (q (w 0x1ad2422c75d0d5d 0x38c25b48478e4a 0xbea424c3f90a4e 0xef412e484b86ee) (w 0x1d964108764909b 0x20541eb482187aa 0x81c0f7878c909f 0x214e2cd861090a3)))) (q (q (q (w 0x186242ac7670e65 0x175418b48578bce 0x2fc0de48598b9a 0x1a96352825490b7) (w 0x161a411c51b1045 0x13ea42ec1fb0ab2 0x130a42fc4ab02fe 0x14240c947b58f6a)) (q (w 0x212e16c884a90c3 0x1d7a431c67307a5 0x1d4c3af46b18d62 0xbcc35885fe8ebf) (w 0x219e28485fe90cb 0x20a2278c4f10bad 0x1a40af48698a4e 0x21b6034816490d7))) (q (q (w 0xc1a437c38d060d 0x1d6a438c38d10c6 0x21ce1e987ff8ffe 0x1d8a43ac0e702cd) (w 0x1c0a43bc5ff0cba 0x17b431147038ea6 0x1dac3a986bc90f3 0x21ee30c83070d7b)) (q (w 0xc35087510c95 0x21fe1ba825c90fb 0x21fa34bc7530d2d 0x1d6c2ff436386c6) (w 0x1f242ff487f8cae 0x220e16782ea9103 0xc1a260c5370981 0xde412e4885859e)))))) (q (q (q (q (q (w 0x8942c7436586ca 0x22264058618910f 0x312329c6550ca5 0x9e412e465585ba) (w 0x1c8417e82fb0776 0xb7c2eb488b85b2 0x1c1e3928706911b 0x894126488f8d82)) (q (w 0x224e2f085fe9123 0x178429f839f10f5 0x225e3e4857a912b 0x15d244cc3a907d9) (w 0x21cc2ff48099012 0x227640a83d29137 0x22042ba489f85da 0x228637f85749103))) (q (q (w 0x17f2451c5f504b9 0x197434048a58ffe 0xeaa453c1510d03 0xfcc1f888a986da) (w 0x192c00148ab83e6 0x197c35c48ad8c9a 0xa7414a83ea8cbf 0x22be0bd81c08d73)) (q (w 0x1d1a458c05b029d 0xb6417c47478d4e 0x1a6e32e869a9167 0xc1c361c65d0d85) (w 0x197632e86b6916b 0x95235bc87d04a9 0x1bb420e46a18d42 0x21f61ad825c8ddb)))) (q (q (q (w 0x22de1b9836104b9 0x17cc2af817d09f5 0x1abc3ae86789173 0x22f639586949177) (w 0x207a45fc27905f5 0x192c3e748c18b8a 0x41c186464b8c9a 0x1f3e2e286188c9b)) (q (w 0x191632386450005 0x1932323c1790381 0x1d2434c48c3873e 0x53a462c67d0d33) (w 0x1d4c33d410b8216 0xc32463c6d10cf7 0x17b431248c98716 0x1e2608487889197))) (q (q (w 0x53a466c2cf0615 0x1b5a467c3d7118e 0xe3444d487790ee 0xf1431648d18bc2) (w 0x2356069815091a7 0x2c246bc179033d 0x17142ff48d980ea 0x1d6c46ec2ed11b7)) (q (w 0xbb232bc6570d5e 0x312357c67f108e 0x211e071875b82f2 0x2372453c8a70e4d) (w 0x2b246ec7610d6a 0x1d9c34948df80c6 0x238e0be819e91c3 0xbaa472c38b1109))))) (q (q (q (q (w 0x73c440489d913a 0x128426948e786ae 0x237e03988de91d3 0x27a1bdc33306f5) (w 0xae41eb429f853e 0x21f61b3887c91d7 0xbb213cc27906f9 0x19cc18648ed901e)) (q (w 0x154c2c048ef87aa 0x23ce1fa84b691e3 0x12ca47ac69b0499 0x7741eb48f78942) (w 0xe4c30c48f986a2 0x25405948fb8a92 0x23fe248841691fb 0x24060b6816f0d0d))) (q (q (w 0x50a481c7530ed5 0x1cb20a1c007000a 0x1d7e2fe872d8ebe 0x177409b84a909a9) (w 0x241e09b800a920b 0x9c41804909808e 0xdb412e427187e6 0x8b417c435d86ba)) (q (w 0xc5a485c25905b6 0x1a1a486c0490096 0xbf2487c5ad0b5e 0x24460768167003a) (w 0xc3a3d9c5490f65 0x1dac35f861d0b8a 0x1cdc39c87530e92 0x245615f83f09227)))) (q (q (q (w 0xfc41f983af06b9 0x9741ae8898922f 0x226648b82c5057e 0x147c48bc4870b11) (w 0x244e48985969233 0x884300872d0b19 0x240c39b491b8b3e 0xfcc16283aa9207)) (q (w 0x1d2439c491d87da 0x247e24185868e73 0x1cca48dc3591235 0x19c43a473391c2) (w 0x2386043890090eb 0x5ac04280870d6d 0x72c0d581ad02da 0x1cbe3a4872e810f))) (q (q (w 0x24860b2801b02c1 0xbf417d833104f1 0xfcc16183aa84f3 0xb1412e492387da) (w 0xfb41f983a9075e 0x249e1d4825c924b 0xc4a19bc17b066d 0x67a494c5db0766)) (q (w 0xa5c421492b82f6 0x24b607884b29087 0xa6c312492f8942 0x194e32980028537) (w 0x21f2498c54b09a1 0xebc43e4933857e 0x2ca49ac3f307e2 0xcc41e54937811e))))))) (q (q (q (q (q (q (w 0x24e61c987ec8797 0xdf2426c3c31099 0xa7418b493b84b6 0xf2c49ec2d90e42) (w 0x22fc17e43cb8e42 0x1c0028144917f 0x1b5e36c86d6800f 0xf2a49fc0210341)) (q (w 0xb6417d893d1116 0xecc2ed87208797 0x222e11682fc8e43 0x250610083ab07e1) (w 0xbf239bc7530e6d 0xd7c12e475381e2 0x96c1bf494386de 0x7c259437f84ae))) (q (q (w 0x17340778167128b 0x1a4636c8690928f 0x228a4a4c5e111f5 0x252e31586270b6a) (w 0x20864a483931041 0x253616c81291021 0x24d649a89331249 0x253e1b382c507e5)) (q (w 0x18a631485cb0c55 0x8b2315c5490f61 0x86010895184f6 0x1c82021c043053d) (w 0xc7c4a6429f863a 0x135e09d84d68e43 0x232246fc20311bd 0x7f449148c98232)))) (q (q (q (w 0x239e28488e69247 0xa328c6510005 0x193c00146498c92 0xde33080368007) (w 0x952327c69d04a9 0x1a8c12a46618d3e 0x9be354826e84ab 0x107234ec6e90839)) (q (w 0x1bbc20e469f8dd6 0x1aa6378841c8d47 0x127a20ec6f30839 0x1c4c275449f8dfa) (w 0x1bae38a84ea8dd3 0x1722275c71709d5 0x1d3c2e446ef8e96 0x17263a685c88de3))) (q (q (w 0x1ba2345c7670d15 0x1d7413746e98ece 0x1bae3ae86ea84df 0x19b2377c75d0ddd) (w 0x1c9433f466d8e92 0x1a3e392868e8cff 0x13aa01bc725006d 0x1b6434444eb8e4a)) (q (w 0x1b663aa86e08d13 0x1a72327c7550c9d 0x1d5c324469d8eaa 0x19863ab86608c93) (w 0x1b6a34fc7570d3d 0x1d4438646db8ea2 0xe3a280028dc3 0x1a8a12ac74504a9))))) (q (q (q (q (w 0x1c6c33246a38e8a 0x1a1638d86848ccb 0x1b9236ec71b0db9 0x1c6c38746e58e36) (w 0x194638d86508de7 0x19aa354c71b0d51 0x1b2c333466b8d96 0x1b2e00287d08ccf)) (q (w 0x109237ec2250b19 0xf3a386c7d30b66 0x1c3e1c587e10ce6 0x1c34389c5550849) (w 0x12c43ee84a30b46 0xff4005470d8a36 0x146c25884b7094a 0xb4c16886b68e2b))) (q (q (w 0x88e17982ed0446 0xbf445f801d0459 0x1c6e39588868e2f 0x1c9609681230015) (w 0x1d161c581190611 0x1dc43a4c6c30611 0xb3c1cf87b30e97 0x1534389474d8232)) (q (w 0x1d46140860c8e9f 0x17d445f837d05f5 0x213441c437d8ba6 0xe4c1c5879a8beb) (w 0x1554241857e8eab 0x1d76252800a8eaf 0x2240d588e10359 0xd243874089835a)))) (q (q (q (w 0xb3c47687e08e1f 0xedc1f847678716 0x1f4642782ea8f37 0xfb415e82c3124d) (w 0xebc1f847dd87e6 0x23b601282f8909f 0x20f2485c90b05b6 0x9de308860d04ee)) (q (w 0x20f611a823b0d6d 0x8b2493c5ed0c4d 0xbe417d802504fa 0x2536308860d0ba6) (w 0x242e16d890b05f5 0xaf616182bd04b9 0x84129804f0169 0x14c442b4021843e))) (q (q (w 0x215e2e884d48587 0x165a4a9c0cf02a1 0x14cc2ba49558472 0x256616d833692af) (w 0xc160a7830504a1 0xc1c11382d50d6d 0x4d4062495b849e 0x5e416e895d8952)) (q (w 0x1a04182495f81c2 0x242c15e43058d36 0xec418a42bd87d2 0x177416c831d027a) (w 0x15d21f4c7990f1e 0x176449345318a62 0x22ce18e88b292c3 0x11ac4b1c55b0849)))))) (q (q (q (q (q (w 0x25862ec88cb12c2 0x19c24b2c5f10c19 0x140429846718006 0x259e09d800a8a63) (w 0x25a62e782dd09a6 0x12c24b5c4430101 0x25be294896d81ee 0x25c608080c90299)) (q (w 0xc16182864b0d41 0x105a325c2390b31 0x110421249738816 0xc161cb830492eb) (w 0x206c4b084450c19 0x10243de44458bda 0x258629288188f7b 0x10924bbc0f90961))) (q (q (w 0x134c4bcc5630aba 0x12844b085dd027a 0x25f6064865092f7 0x25fe03980650169) (w 0xfba49bc05f126d 0x120405a49818772 0x1cc03284251307 0x261e18e8314930b)) (q (w 0xc224c4c3990c31 0x4ec40e498b820e 0x3944c6c00b103b 0x128425784b107fa) (w 0x264629f878e931f 0x1c7436187e90fad 0x158c26847d78e4e 0x4ec20684251327)))) (q (q (q (w 0x265e2f285fe932b 0x24dc0054345868a 0x26443d5493792fe 0x135c09a800a9323) (w 0x13b429544d78fca 0x1eac26b87a08fcb 0x259e09a896689af 0x185a483c13f120d)) (q (w 0x206a4ccc2890516 0x16ac2e0499b8c66 0x1a7439f85a0933b 0x260631b89808e7f) (w 0xaee15d864f0d55 0x1a7623d869d0de9 0x1b7a2d0c2650b41 0x54355c3f70ca6))) (q (q (w 0xb6418e82fa933f 0x268e2ee88e89343 0x249a4d2c62f10f1 0x194c37349a7878a) (w 0xfac1b3894a9353 0x26ae31b831d0766 0x265a4d6c2630c05 0x7f44c04997867e)) (q (w 0x36633880d8935f 0x1662338c1f31301 0xa1c2cb4035806a 0x116c2ca428b8516) (w 0xdac4d049b188ae 0xd601980349367 0x11ea4dac42907ed 0x1d0220cc41b0832))))) (q (q (q (q (w 0x186220dc5a10d4e 0x6aa2d0c3870bd2 0x114c30a417582ea 0x25b229dc53b0af2) (w 0xb644c347418942 0x26de05b80d8930f 0xf4a4dcc0290015 0x16324ddc33f070a)) (q (w 0x169411649bd8b3e 0x42e02a810a937f 0x26b24e0c013049d 0x1a6412849ad84ca) (w 0x231412949c38cfa 0xe0430c49c582a2 0x11ec33386fa938f 0xc2a333c42f00e2))) (q (q (w 0x110429546fb820e 0x169440d49c98966 0x9724e5c3751037 0x24c05949cd9216) (w 0xb74005805f084a 0x124c4c2802105fe 0x2c2049c775057a 0x2a4c2c097090a)) (q (w 0x24c4af87f3132a 0x128407b85170a4e 0x11043f289688127 0x110625084b305fe) (w 0x2c206805f082d 0x8422080e5095a 0x1dcc15e84930fe6 0x8625080930f02)))) (q (q (q (w 0xfba049c62f1009 0xee40f9894b058a 0x16d41b142bd8c6e 0xab415986a48883) (w 0x201631789ca8fcb 0xecc4d582c51295 0xfaa4b4c6370bb6 0x1e1a4cac31d0762)) (q (w 0x1d0627e85090e82 0xe9a4d5c1f1126d 0x241c26943a78d8e 0x22fc44546c78bba) (w 0x222e3f982dd01ca 0x13442ec813b1321 0x222c005840d099e 0x1fcc29686c70652))) (q (q (w 0x4fc26a413b8942 0x25d209fc5dd081a 0x12c425984f90812 0x4dc07280c5120a) (w 0xb64363813f0016 0x105a4c8c4a10fe6 0xec212848907f2 0x1ef426784d50ab6)) (q (w 0x273e20684a10bb2 0x11cc2e085ab12a9 0x17ec2bb82ab0b36 0x1f1c39b872307aa) (w 0x1da43b5876f0dae 0x17841c6881f0ee2 0x2c4e787ab0c86 0x26443cc83291116)))))))) (q (q (q (q (q (q (q (w 0x12843f987410276 0x1e842b781470bee 0x110422246438f3a 0x18bc4e5884d1196) (w 0x1a1a220c5dd0f52 0xd8c4e644458b42 0x170421d86088b43 0x158414b84250b46)) (q (w 0x16d443c86250ab6 0x17b431789cb0b42 0x110419487a90bb2 0xf543b2861a8883) (w 0x272e4c887988b43 0x20c4e6c68f0359 0x41c46180b30d82 0xe340a3878f0436))) (q (q (w 0x25e4268421b8f3a 0x8e410d49d192ce 0xae43bc849300be 0xc2210dc79d0556) (w 0x23063e087e91182 0x41c10d83d50d9a 0x2c20689d10f1e 0x1e64194838d1116)) (q (w 0x26443f9896f12c2 0x11043d584a10276 0x51c3ce86430f52 0x252a09dc7a10ade) (w 0x268210dc637075a 0x1862220c36901ee 0x14fc3d546438fd2 0x14b43cc83e912d2)))) (q (q (q (w 0xe541cd82ba87d3 0x25542cd899c9323 0x1cac39c858d133b 0x264418686bb0d7e) (w 0x1092124c2390492 0x1a1c2d985f3084e 0xe541cd86290c4e 0xf6c05a49918702)) (q (w 0x17042e9828305f2 0x87c2d586230c52 0x1a6439c824d12aa 0x264418689d38d7e) (w 0x41c299853d0492 0x1de424989af0f1e 0x97c1e6804f00b6 0x14b410d82c506ce))) (q (q (w 0x135a4eac2390c6e 0x93c10f828500f6 0x109439e85a70d36 0x16ac2d985f312aa) (w 0x18dc1dc86290c4e 0x176410d82c506ce 0xfa429687ab0472 0x1f4c267407b8f42)) (q (w 0x25542cc85ab07fe 0xc3435f873909af 0x41c299853d1322 0x18dc4ea807b0f1e) (w 0x8e42ec821b04be 0x1e841f4852d0f56 0xfa6396858a80f7 0x14ce2ce84290bf6))))) (q (q (q (q (w 0xfba29ec3970d49 0x25d2396c2c903fa 0x39406284b309e6 0x173c204840d0016) (w 0x263c4b388e909a2 0x1e3c4bac4a10fe6 0x14b403d853f1323 0x1c5a03dc13b0f42)) (q (w 0xfec24484170036 0x15842658909084a 0x25a414f89290ab6 0x1662265c2d9063a) (w 0x242611c895508b2 0xb5416b839b0d6d 0x275608386fb061a 0x1de4249824913a6))) (q (q (w 0x13c02c805500b6 0xb141b3825f079a 0x41c31b821b0472 0x31c10f82fe8493) (w 0x1bec0a5824f059a 0x41c36186810d36 0x274c39e84d693a7 0x86c1b386370492)) (q (w 0x86e4c882390bb2 0x88412682650b19 0x1b0c34d872b13aa 0x1722124c73d0e6a) (w 0x178c27f817109d6 0x1a7c3d482d7093a 0x170437185a30c92 0x166448485ab080e)))) (q (q (q (w 0x8e4213824912aa 0x16c3bc82c902e3 0x122431b805900aa 0x22c201803689af) (w 0x93c155822702e2 0x1cf439d869b04a2 0xde11c81071212 0xe6c2d882210e8d)) (q (w 0xc344aa824f05aa 0x1f0442a86990df6 0x8e408386770cfa 0x100e1fc84b282e3) (w 0x17260a580c70942 0x135c2e4803702e1 0x1e3c21281070912 0x86c2ad85650ac2))) (q (q (w 0x1eac31b84cb0f32 0xde03d813b0f42 0xaec01089710609 0xe5c1ce81fd131e) (w 0x1f1430c859f0f1e 0x1a6c3e387e90bf6 0x1c9c38f871d0d02 0x1d0444085750672)) (q (w 0x15bc31e87a90bc2 0x863bc89cb079a 0x1f1c42a899d0bf5 0x1d042ba871f0e3a) (w 0x1b2c00541718bc2 0x18342d280e50bde 0x86e4b786110962 0x12b430589bf05fd)))))) (q (q (q (q (q (w 0x133c20b85cb0b9e 0x86c28a84250812 0x5c43d4836b12c2 0x272c25087f30042) (w 0x1de424982c9009e 0xdc3d0807b00b6 0x19ac04640218276 0x101c34786e7035a)) (q (w 0x24242cc85af0d82 0x8e412489131186 0x5244ba878f073e 0x1e8403d89cb0042) (w 0x16c02a8059006e 0x15d43a087a88043 0x1d042ba43058c7a 0x53c3e188c28997))) (q (q (w 0x26a420344d7820e 0x6ac11380310172 0x93c2cc814b035a 0x1a6439c867f0d1e) (w 0x244c35f86c10b5a 0xe7c08382391186 0x843d089750f1e 0xdc03d87a11396)) (q (w 0xe5c37286a48043 0x18642cf85af080e 0x17ec4aa89090b32 0x1d043e388550fd2) (w 0x1ea438f871d0bc2 0x8e43d0863d060a 0x2bc2d28080860b 0x15b4235846d0b82)))) (q (q (q (w 0x25bc10d89790a2a 0x5c43d4836b12c2 0x15bc25087f3060a 0x124c16486130f42) (w 0x1e8403d80211396 0x4ec02a804f006e 0x18720b8c05b0ef2 0x1224212421b8b56)) (q (w 0x229c265430588fe 0x258425987a9018e 0x1e3c4bc84a107f2 0x272c0b8823909ae) (w 0xdc3d0807b0042 0x122635e87c482e3 0x111c25744cb9186 0x25e40fe83f9016a))) (q (q (w 0x5ac32444d78942 0x25bc0d586e30f0e 0x16643d4868f080e 0x92426586c11212) (w 0x135c3c7839f1186 0x1de416484930472 0x16402a805b0292 0x5263d084a1009e)) (q (w 0x89c4ad86510a79 0x1a6c128824f055e 0x2424203416b8d86 0xd142d786a50dca) (w 0x1cf43b189550b32 0x9262f0891b0472 0x1a040b581010295 0x105c02f87790492))))) (q (q (q (q (w 0x2c48d802b081a 0x149c06380e50f0e 0xc141fc84af0966 0x132c3c7855d12f2) (w 0x12843f985e10e82 0x1ada080c2390f42 0x884064816d0062 0x52c0d581ad044e)) (q (w 0x19fc347824f0b32 0x1b042d786990e72 0x41c46189130d7e 0x25e43c3878f073e) (w 0x4043d4896112de 0x5c425081490472 0x1ec01b80211396 0x24da010c7a10276))) (q (q (w 0x1de44af82c90926 0x7a43c3879d0f1e 0x71c0ef81eb03aa 0x224a010c7a10042) (w 0x1784440403190e6 0x1ee361873c806f 0x40628483511135 0x21ea09dc8a507a5)) (q (w 0x1a4a0a4c5e905aa 0x22f42c7416b8cbe 0x926409857482e3 0x15ea265c8c5029d) (w 0x14242ba44d788ee 0xb1415f825c8a7b 0x54418c85788abb 0x19ae20484248b93)))) (q (q (q (w 0xc22371c2c10161 0x1714372c6cd0f82 0x1b9e1a8810107a6 0xf5a37dc4a10fe5) (w 0x158c267473b8ffe 0xe3446047418812 0x1f0e11c88ee8e8f 0xbea3e2c0e50965)) (q (w 0x202c30a481391da 0x178430a480b8aea 0x226e2da862490e7 0x22962d185250fc5) (w 0x229e16080950161 0x162a45ec1070f15 0xe2c18448c18b3a 0x26c42bc48c5820e))) (q (q (w 0x114c227859491db 0x2c2476c8ed126f 0xf5a00cc0b30032 0x156c267495b856e) (w 0x25d62ab891e92e3 0x59a4c7c4650821 0x9c24c8c06701da 0x9c631c83ad06ce)) (q (w 0x18224cec5db1195 0x157442749a98c76 0x213e492835f1286 0xbc2492c13102c1) (w 0x1f242bb42f18cba 0xc5c01e81628f93 0x272e2e184c29363 0x1bfe2ba86ff0985))))))) (q (q (q (q (q (q (w 0x239a4e9c13109a5 0xc42473c53f0bc2 0x21fc3b449d58482 0x14241ab87b10bc2) (w 0x275e31988ca90ff 0x59a427c63d109d 0x216426a49d980c6 0x18400548598262)) (q (w 0x2776093816493b7 0xfb24efc05d03ee 0x59a4f0c94f075a 0x1bfa4f1c1610076) (w 0x8b24f2c8810b86 0x18dc41a49e787fa 0x225e44b860293d3 0x2d24f5c8bf0459))) (q (q (w 0x128c25a49ed80ea 0x76c29c857893df 0x27ce25084d493e3 0xc424fac0470489) (w 0x14a43fc49f78462 0x22242ba47f986e2 0x131c38285949113 0x1c16382859893f3)) (q (w 0x1bfa4fdc51b0c21 0x13fc29789fd8932 0xd3c4d683d693ff 0x28062478586935b) (w 0x12ba262c10f0989 0x77c2bd4a0387fa 0xbec16e89b8940b 0x3440a649b98602)))) (q (q (q (w 0x28260f5814c940f 0x282e29b838d0cb1 0x12da506c5b50c51 0x2002507c0f507fa) (w 0x12843f34a118c76 0x285619281609427 0x16cc50bc5550c51 0x286e2ea892c9433)) (q (w 0x58250ec2fb1372 0x19c0b34a1f83f2 0x288e1b8860c9443 0x28962d985670c51) (w 0x280a307c5290c1d 0x1cc2513c4a10a36 0x197439848f591ea 0x28ae20484d49453))) (q (q (w 0x262a435c1f710d5 0x2724258498b859e 0x1b9637283d29393 0x207a516c2b907a9) (w 0xe7c4c5481f8bc2 0x133c02484d2945f 0x103e20784d09463 0x6ac519c68f0d81)) (q (w 0x231608388c50716 0x28d639e86c310dd 0xbb251bc537103d 0x181417d4a39859e) (w 0x3c449684b70baa 0x28ee25089608c0b 0x128451ec0eb1081 0x29062e8860c947f))))) (q (q (q (q (w 0xc22521c5631039 0x2072519c1ab1466 0x74c1e945538aa6 0xb7425480c4903b) (w 0x12c206ec12501ba 0x4bc2074a45894a 0x291e2ab8580881f 0x118e23084630c51)) (q (w 0x10f425785d10c11 0xe3418444398872 0x2d2524c2cf087b 0x1fda246c48d00ee) (w 0x7941e947f7859e 0x2936030815e9497 0x1ef2527c5390ae9 0x3c441b4a518942))) (q (q (w 0x295625384d294a7 0x20a252bc0ef02c5 0x4b44d84a598a32 0x296e1d983109363) (w 0x177401e803f10b1 0x2976210856c90b3 0x31252fc71702c5 0x234a0bfc4ab02fe)) (q (w 0xf1418d48d38bb6 0xd2c1e94a618bb6 0x2996032841694c7 0x2562533c7d90615) (w 0x97445188b7077e 0x256616382c11147 0x10d621a84e50839 0x29a61cb839d0d0d)))) (q (q (q (w 0x29ae0f681db0ee9 0x29b61b8863d0c21 0x195625280e50ca9 0xc224cec84d1339) (w 0x1efc3e0810f0fb2 0xa04198825c94df 0x281a198c60d0c12 0x4a404e46098392)) (q (w 0x10c19083110082 0x1040db809c940f 0x17642538970813b 0x17841ab8866836f) (w 0x25c628c881890cf 0xd5417582690c05 0x2202134c7c7108a 0xf4a538c50906a2))) (q (q (w 0x8440594a73839a 0x205c2614a75892a 0x29de02d8150902f 0xbf253cc85902c9) (w 0x1a8c24f4a7b8baa 0x178429b8614893f 0x222e252888a94fb 0x253c43e83ad1229)) (q (w 0x75452749e193c2 0x214e19c8852949f 0x23ca53fc5d10969 0x16d44a148f3818e) (w 0x2a0e23085889503 0x1432542c39307a5 0x8044154a878856 0x146c31f882a9513)))))) (q (q (q (q (q (w 0x113c2e184c09517 0xb7c19b453b8a76 0x84424a8586951b 0x83428e882a951f) (w 0x1d5e31a87569523 0x10e24d7c2c9135d 0x73438744398876 0xdf62f6837c8e1f)) (q (w 0x1c3249ac31d1269 0x794080470d8c6a 0x14ce21585328203 0x23124f0c63713c1) (w 0x9844de48c583a6 0x25f6067897c937b 0x14a407b87db1075 0x2dc01a86b69077))) (q (q (w 0xbbc1758289065a 0x1974442830b049a 0x8e416786c30d36 0x93413182ea9527) (w 0xb3c34d865d1526 0x5ac12642638472 0x255411c828b0522 0xd405b865082d7)) (q (w 0xbbc2c7830b002a 0x1a4c422872b0f82 0x8e411282cf0d2a 0x98c00782ee806b) (w 0xfda131c2cf0cba 0x163c2c680110866 0xd412782630e62 0x5ac11c86a50dba)))) (q (q (q (w 0x1bc201ac225059e 0xfda0b5c5eb093a 0x10cc145c6ed0db6 0x12740b586aa893b) (w 0x16342198265006a 0x242413187310b1e 0x1664127802f049a 0x154127416b8472)) (q (w 0x1efc53342638476 0x12442c4449d8f82 0xbbc514858e8bd7 0x1b762ed89a68d57) (w 0xcbe196832f060d 0xdd62d283750c21 0x5440a780b7133d 0x269e08184c28de3))) (q (q (w 0xc2a533c6411521 0x2762548c11305ae 0x27ac3a949d981da 0x14e43d149eb81e2) (w 0x14dc3c847a38a7e 0x1e023c5c7a30f16 0x1dca3c8c77503c6 0x1e463c881cf03b2)) (q (w 0x1bf23d1ca830b05 0x79c4ad4a838e56 0xc1c019811e92b7 0xfc268411f8612) (w 0x464186403f8076 0xff45324307873e 0x4242a184c294cb 0x15042a386869527))))) (q (q (q (q (w 0x2a5e0e9814e952b 0x2a662bc842b0ae9 0x207254dc4ed0ad5 0xadc23d481d8726) (w 0xade34f86870dee 0x2a7606d80e70015 0x2a1c351c6a30e31 0x15b6276856c8e33)) (q (w 0x2114543c22505d5 0x76c1e98a9f8d9e 0x2a861c9853f0f9e 0x2a8e3b886d707a5) (w 0x2a860ed83931542 0x14f2552c6530839 0x8241f7453d83ca 0x2aa642a8596954f))) (q (q (w 0x275a555c22505dd 0x10ec20b49d79502 0x24f618f893c8877 0x173409883210629) (w 0x4c44d14a818baa 0x476324811c9347 0x192629a852f0dd9 0xe2c18486730f59)) (q (w 0xff407784b6955b 0x12dc00d8416955f 0x43c1844ab187fa 0x278c50e4ab3859e) (w 0x37c0b04a1d81e2 0x59405e8166956b 0x28860778a20956f 0x193255cc2391109)))) (q (q (q (w 0x1514487464d8472 0x53a55dc6170f62 0x9ac01a4abd83a2 0xb3c55c82eb072e) (w 0x1a4c42a87c1108a 0x89434a872b0b1a 0xc4c4fa8314872f 0x23d647a858c957f)) (q (w 0xb644c389f50625 0x27ae3f989ea930f 0x59a4fac3970499 0x43c2634ac181de) (w 0x2b1624d86ee9587 0x2492089c1130985 0x37c0b149258642 0x14742c04ac7824a))) (q (q (w 0x9c05f800a9593 0x14dc50584c6804f 0x99c135858c817f 0x2b2e148868684cf) (w 0x2b3619d83470d4d 0x27d240ac81507a1 0x1a1a4fac239044a 0x7ac1ea4acf869e)) (q (w 0x2b4e098831095a3 0x1cce44887330b2d 0x186a431c8631565 0xe3450587d90e96) (w 0x2ace29b84db021e 0x2fc3ec859310f5 0x2acc26d85371416 0x243a05fc10f071a))))))))) (q (q (q (q (q (q (q (q (w 0x3ac0b0487b89fe 0x92612483d69567 0x19643a5c7d90e95 0xe34087881f15ab) (w 0x2b0e29b8ac295af 0xbaa4c3c31d130d 0x14744784ad985a2 0xb84099884691e3)) (q (w 0x8dc4564847894a 0x4343294adb8d42 0x7ac5314add8206 0xe441c386a494c7) (w 0x2b8624a85c095bf 0x1d12571c0690165 0x1d1629c81190fb2 0x165a26bc50509ad))) (q (q (w 0xbaa572c28d0522 0x19741e88885048e 0x19d2123c6d70d86 0x2aca001c11f0006) (w 0xb843ad411f840a 0x2ace0f68a2c8ceb 0xe92573c59f0bf9 0x18fc4a643a58d8a)) (q (w 0xd241794ae986d6 0xdb44a54aeb844a 0x8a417942bd857a 0xd3c573436d868e) (w 0x2bb616a86a495cf 0x212e074831f1095 0x1a1a52dc32114b5 0xc5211ac401046a)))) (q (q (q (w 0xc52577c3210766 0x271e2e585df138e 0xebe1d483af04b9 0x3c4e04af1862a) (w 0x26262f489889383 0x2bce2f4832d0c31 0x20aa577c5db15dd 0x176c18d4af5840e)) (q (w 0x2be6190816095ef 0x1a8256cc34315b1 0xc0257dc385071e 0x148c57a4afd8646) (w 0x2bfe0fd87808a47 0xfb2580c12d0015 0x9c6191821304e2 0x6360c6818907a5))) (q (q (w 0x29a205bc0b70239 0x190449a411d84d6 0x29a61c486a484d7 0xf1440885d30c4d) (w 0x2832581c5db0252 0x2c161b183c7878e 0x1a92583c5c505d5 0x17fa584c33b068e)) (q (w 0x2bfc3c24b07960e 0x2c14049485190a2 0x4243044aff8c5e 0xf041dd825c8c13) (w 0x11942338622960b 0x178c37544658822 0x4cc09c800a8dd7 0x2c2e32088988267))))) (q (q (q (q (w 0xfba4ccc99907a1 0x7ec0b04b0d8aba 0xf0c1984b0f8252 0x121c1fd84168787) (w 0x22fc57883ca87f7 0x144c2124af185b2 0x153429084249623 0x1c142624b138aaa)) (q (w 0x1c162ab8424898b 0x10922dbc5b70b81 0xffc2644b158abe 0x3a445b8300962f) (w 0x2c660ea86fe81d3 0x2c6258dc59f1529 0x14845884b198a72 0x2c462b38b148a43))) (q (q (w 0x27e24ccc3911331 0x5324fcc5470802 0x11a420b4b159176 0x22be1df88ae88d3) (w 0x1fae44987eb146d 0x53258ec54d0849 0xd741f94b1f83a6 0x10045524b21840a)) (q (w 0xac42d04aa5880a 0x144428f84248b43 0x2c8e48c87a48a3f 0x2c963c781190f31) (w 0x1eaa534c38314d1 0x2c9e29685370dba 0x2c7a594c6770299 0x21540b54b1f8212)))) (q (q (q (w 0x9de14b82769657 0x1cc4394869b1655 0xa5e16782250b1a 0x17b4312846b124d) (w 0x22c60f488b088d7 0x2afa493c1e914ed 0x1bf235cc3130d72 0x2c3237ec2f310a6)) (q (w 0x22ec1794abf8756 0x2cae2d2825c961b 0x23f21dfc3bf04b9 0x19c4ed48fd8582) (w 0xde42da899c965b 0x1d943e7437986ca 0x21c4598c3d3165f 0x2c4436e4b33871a))) (q (q (w 0x2cde23a8578966b 0x2ce602d81e71389 0x1a1a59dc055029d 0x29bc33b4b3d85a2) (w 0x2c7658e8582967f 0x25aa597cb2f113d 0x18ec291496b8046 0x23c60fa88f08a47)) (q (w 0x293a20dc2650835 0x12645494a4f89b6 0x2b0e26d8ac29527 0xde2585c20d1615) (w 0x18e413843798c5e 0x271e2e989c684e3 0x2c6215ec3b90579 0x8940b54b1989b6)))))) (q (q (q (q (q (w 0x2260e5808882d7 0x2c6215ec6370579 0x17c45954b198212 0xd94595c60d0c22) (w 0x215434c816a86cb 0x2d0e25f85989683 0x2d1635d8735061a 0x1c125a3c0730265)) (q (w 0xf1c1b247058a9e 0x166603d859886cb 0x2c72427c321109d 0x155448f4b1d8f46) (w 0x18c45918b1d0a3e 0x2cbc1e9451f8f4a 0x7d43828584923f 0x11f623e8a468b0b))) (q (q (w 0x25961b1896504b9 0x894422872b0df9 0x1f563ea814c8dfb 0xb4c0818b1505dd) (w 0x126c08187d485df 0x1d6e252875a8fab 0x11aa1b6c36d0445 0xc640a64a478766)) (q (w 0xc6629c81090af2 0x160a012c025096d 0x1ff43c789190e0a 0x160e3ce87a50c7e) (w 0x1de448cc2150bd5 0x160c084814b00b6 0x1e743d2863f0a36 0x7442488778963b)))) (q (q (q (w 0x18fc28d85830b12 0x2c8e0e3879d0f4a 0x1d462f687510fc5 0x68222cc4591595) (w 0x71207ac07301ea 0xfca3f1c557012e 0xe9a13bc3ed04ee 0x1494212425584aa)) (q (w 0x258421243a78a2a 0x247a565c5d10bde 0x12f40a54b2f8726 0x18ec28d882a9693) (w 0x25842e889a89697 0xac456845a38b46 0xb4616882ec92c3 0x2a46bc0e311ad))) (q (q (w 0x9841eb49a981c6 0x18625a6c34705e6 0x218a5a7c6c30ee2 0x9da431c38b03a6) (w 0x43459d4b51841a 0xdc431f8b509677 0xf4c1c387e496a3 0x43c3c44b5387ae)) (q (w 0x107c210856a8f13 0x150424c84c296ab 0x191433780d696af 0x44e24d811281af) (w 0x35c05b849b0985 0xe741198884816f 0x19162838686873b 0x12d2337c08f0159))))) (q (q (q (q (w 0x23cc17948858886 0x169455f48f38e36 0x2afe30686110be2 0x2a1a111c02b0445) (w 0xb3c5434815902a 0x2d6e06f84b096b3 0x27564a183d913a9 0x27aa523c5db148d)) (q (w 0x267a4f5c5cd0b9e 0x12ba5aec2f305a6 0x12725afc5150946 0x3540b54b618472) (w 0x211434c87391556 0x2d8e16786bb0d7e 0x28e60a688bb1471 0x77c06886af0299))) (q (q (w 0xbb25b2c2cf021e 0x19dc42287bf0fb2 0x213a5b3c14d0cf2 0x7cc55f4b6983f2) (w 0x3445b34abf8a52 0x17342ea831296d7 0x2d8608c8b6096db 0x22c237ec6fd0cf1)) (q (w 0x1efc3a24b6f821e 0xeb44eb47458f82 0x9cc2e049d786de 0x2312139c4610b4a) (w 0xf22462c2d70172 0xb921e4c25704b2 0xb962eb84b50182 0x2aaa25acb631571)))) (q (q (q (w 0x1cc434d865d1382 0xb3c11282970b1a 0x171c26042978472 0x19dc3df87d88983) (w 0x77c58a8aaa9383 0xa1c15d4b1581a2 0x2c365868150850f 0x2ca2511c5291445)) (q (w 0x1abc5044b29893a 0x1abe167834901a2 0x13142e385990615 0x166603d8954898b) (w 0x12ba504c2131695 0x28a41794b718ba2 0x1e3c0e48b1c9453 0x157435a89410cfe))) (q (q (w 0xce41b7835f05e6 0x1e625b9c0d1079a 0xe041d787c10fc2 0x157458e83eb0cee) (w 0x16942f881c70ffa 0x2dcc4fd860d04ee 0x2d44112878701a2 0x282428d83cd0efa)) (q (w 0x250c2ae85b684ef 0x9cc43c435f86be 0x9ce2d985db133a 0xf1a2f8c0f10f75) (w 0x1f0432643c78ace 0x24604880ae8acf 0x2caa3ddc2c100be 0xee4512499d9286))))))) (q (q (q (q (q (q (w 0x28e60878a3893f7 0x131250bc3b7142d 0x285a262c239021e 0x2f407d45b98b72) (w 0x121e243857e942f 0x1c3a574c31d15d1 0x2cfc58f4b2b8572 0xdd44b24b518716)) (q (w 0x11602281c492cb 0xefe51283c7077d 0x1f921e3c371157d 0x73c3bd4a258d52) (w 0xf523bdc575149e 0x12944ed43d5855a 0x16324edc4b102be 0x2abc4ed4abf8b36))) (q (q (w 0x1ed24edcaaf0242 0xe7c08c86590e96 0x3ac29489da8cb3 0xf561c883d48e97) (w 0x1ed604b848515c5 0x35a571c2c104b9 0x1a420b41138226 0x83c19083f096e7)) (q (w 0x286e50d85f096eb 0x14325b8cb710c19 0xc8c50e450d8d46 0x2a1c5ae871a8d47) (w 0x16456e471b844a 0x254e02c895296bb 0x2aaa46ac05911a9 0xacc1eb4b77933e)))) (q (q (q (w 0x1c940b14b79869a 0x1d2e0f7874a96f7 0x2df606980cb0ca5 0x2d6a1b2c62f06c9) (w 0x3942584b5b894a 0x146c2d14b7f894a 0x22e625188b88b47 0x29ca32cc5490cb1)) (q (w 0x4643a34a738692 0x101426347478a92 0x126c4d34b81821a 0x2e0e0e4814e934f) (w 0x22725c2c63d0f39 0x272a5c3c34903ca 0x136c08780bf1416 0x7b43b940bf8a6e))) (q (q (w 0x2a7c1eb49cb83ca 0x1b32505c1e50692 0x19c52b4a9f8e8e 0x2e26250881894af) (w 0x2e2e28483571101 0x35a56dc23315b5 0x35e45686ed0a06 0x972038c43700e1)) (q (w 0x6fc53a8335058e 0x120c47e87e3012e 0x173c19b43358422 0x24cc4a043378b96) (w 0x2002499c94f123a 0x74c3ba49418a22 0x12c18d494f83ce 0x18fc2a5894094eb))))) (q (q (q (q (w 0x16941b78610971b 0x15bc13b879286df 0x14443d0863f1066 0x183213bcb8d0bde) (w 0x17bc288827707c6 0x144441542778c7e 0x2c7213bc2770c7e 0x18fc3c980d10dfa)) (q (w 0xf3410687870a36 0x2a2c0e3877d0ade 0x133a106c51b15d2 0x241400545118812) (w 0x289c51d813f0cd6 0x8343d082770942 0x9de23385c0841b 0x2af2233c5510a21))) (q (q (w 0x2824106451180b6 0x18462e58856841b 0x1fda37ec5171171 0x3c0a647f786ae) (w 0xb1c05a4857829e 0x11b405048b98926 0x85405940a18376 0x12cc277852a8377)) (q (w 0xc8458544ef896e 0x2a2e2ea8402944f 0x107205bc113016d 0xac434e411389fe) (w 0xb8409b80c48563 0x175426744a98952 0x190c36644cf8b9e 0x2af61a48aa08c87)))) (q (q (q (w 0x1572574c34b1541 0x79c4754b1d85be 0x115e22b8686971b 0x245a358c6b110cd) (w 0x190441549178a32 0x2d043594b8f8a32 0x93a5a0c2cf0d5a 0x147425b4b91872e)) (q (w 0x29de0f38a769727 0x2e56167834b0dc9 0xfb61f6884307e5 0x28c2421c5511461) (w 0x75c4104a318a96 0x18c631889409043 0x12ca48cc6411231 0x11c494494181de))) (q (q (w 0x11e16c831d053e 0x19ba494c0f105f5 0x1f1c301466f80be 0x236c5434b978d9e) (w 0x23aa46dc8450f8e 0x1f1c58348eb83da 0x142c3434b07908a 0x132e26582529733)) (q (w 0x233247ac23911e9 0xa401248cd8472 0x220c45d814e804b 0xd2c44e48bb821e) (w 0x149c28b8424913b 0x3441ab82f29737 0x1f1625287c4973b 0x25aa4f7c50f13dd)))))) (q (q (q (q (q (w 0xdec0d0427b84f6 0x7841eb437b833a 0xc8453c496b86a2 0x2e7e11286aa94f3) (w 0x25025d0c54b14a9 0x145c258494187fa 0x2e4e0758b929747 0xb3c0ee80d1113d)) (q (w 0x207c22d8616974b 0x33401987e901ae 0x1b9428586cd0026 0x23441e9889d113e) (w 0x2e942f082cf10e2 0x1d7206bc351071a 0x278c0b384b1003e 0x7e103851d1726))) (q (q (w 0x14aa22dc1d71459 0xda295c41f0846 0x1e0c25840378a6e 0xc1a3aec4fd0a12) (w 0xa9c05143078d7a 0x22765cb896a8d7b 0x2082516c2110bd5 0x1f5c2bb48218572)) (q (w 0x120423488de8faf 0x104421d446980ce 0x29bc38e8a4e8877 0x1407d48df89b6) (w 0x29be39b8596949f 0x19325c9c6810295 0xb5456d45998b32 0x2c7658e83ea95b7)))) (q (q (q (w 0x1e6e102879b1641 0x29be30b8a6f0ed5 0xd7256acad50f61 0x22ac0f9891d057e) (w 0x13de27b85d69157 0x30605e80c109a6 0x136609e85dd09b1 0x274a237c46f0d79)) (q (w 0x14fc41f45d78bba 0x20fe20f8a5c8d7b 0x2a9a4d2c5d91349 0x15844d249d38592) (w 0x9fc04049a58b66 0x139c05d849e94bb 0xb8409b83168177 0x18f44ce43178bba))) (q (q (w 0xb243208ae0893f 0x2516077894489cf 0x267610782c90169 0x1a920c0c18112b9) (w 0xd3c1d1428f851e 0x21cc1488af30d0e 0x1aa436485e10c32 0x25760048a4e8d93)) (q (w 0x9e257802709f5 0x2b441eb838f159d 0x2292527c1eb1376 0xa9443c48a58c5e) (w 0x18bc2f686270662 0xcc61c68ab2854b 0x20243cc5e11715 0x2a9e05780b30406))))) (q (q (q (q (w 0xed2526c12f1499 0x1efc29d4acf8256 0x14ee29b85790fd2 0x6f2245c48b0cdd) (w 0xb7c0bd831b0086 0x29c60f28a708cdf 0x3fe07f81051159 0x4161c783850c9d)) (q (w 0xe16105851d0bd5 0x9521c7c4ab09e1 0x17d41e544ab855a 0x1e321e5c2d9117e) (w 0x2572278c77703ae 0x175454584af0a4e 0x17d615c896a8bd7 0x180c144842d0d0d))) (q (q (w 0x26b44cb83d707a6 0x107c21085688c9f 0x254c59d88ac8843 0xf4413285fc8ad3) (w 0xa4443945fd869e 0x1464212496b8f62 0x1ffc44949ad8a1e 0x1ffe1c6835107a2)) (q (w 0x291a050c2a30141 0x18dc4fd42a38c66 0x16e631c85b88c67 0x18c2038c26d00e1) (w 0xb8c0c0426d8a9a 0xb8e0ff87e28303 0x206a243c519090d 0x129c51846318c5e)))) (q (q (q (w 0x9ce3178272894f 0x29e21e3c63d078d 0x136c5b747e3825a 0x5ae167816a9037) (w 0xd7a4fcc5ad13f1 0x1904499435f8c7a 0x27ee15c8b389267 0xbba18cc1d50631)) (q (w 0x43c59442ef8196 0x1dee29c877a9463 0xcd2215c42b0e31 0x14e446f43358aae) (w 0x22761a8889c8e33 0xada38dc8450e35 0x84c50042b18562 0x160246fc641056f))) (q (q (w 0x5fa428c56f10a2 0x21344a5417f85c2 0x291e1a7895a9297 0x11c24a5c5db1295) (w 0x14243f644838906 0x24ee12b893a8fdb 0x17fa42ec63510b9 0x2072272c5e309ca)) (q (w 0x112a40ec9490eca 0x163203ec07d0b4e 0xebc189426184c2 0x1dc245444b863a) (w 0x4400786aa8917 0xe5c441824f1682 0x3e11282cf0472 0x1b8a355c0e31489)))))))) (q (q (q (q (q (q (q (w 0x190c54246e3892a 0xb3c44f48838726 0x2aac069816a948b 0x1ce434c86bb108a) (w 0x2a161858a798d7e 0x13ea545c51d141d 0x1cca289c17d0a26 0x1c9c29d47338472)) (q (w 0x22e2568c6770d02 0x88447a48b980ea 0x17cc2af862691eb 0x25142ea891095c3) (w 0x128c28787fa95e7 0x146407888289643 0x2ca618284169053 0x3c44a2801d14f5))) (q (q (w 0x25163c5857481e3 0x2ce60a68b5d02a1 0xd3c2cf8b9707ad 0x123c42e4b5d8566) (w 0xa0c22485a890bb 0x112631a88008507 0x2b5a436c20f10d9 0x1b9256bc4db0a6e)) (q (w 0x2b8a5b7c33f05aa 0x5a40624ae3858e 0x76c29f888882d3 0x1b5c1984b8b8726) (w 0x1a042884b978ee2 0xacc39d8ae6974b 0x1d941ea473b869e 0x1b54391853a974f)))) (q (q (q (w 0x2e5c51b4ba98d9a 0x2eae1c68a4a972f 0x2812544c6411511 0x4242634a058a12) (w 0x15640fa8ac8975b 0xdac485855c975f 0xd7e1af860a9217 0x2ec63c9832313c1)) (q (w 0x9ba43ec87d0f25 0x99c11082b500de 0x1e4a037c72b0b3e 0x210c212426786d6) (w 0x54145426f894e 0x129e1138086856b 0x7c40e18199114d 0xc7c1e54199812a))) (q (q (w 0x145c47141c38b9a 0x229e481864a9087 0x1e4a2b0c56112c5 0x554579437d86fa) (w 0xb5e16b8ada91c7 0x1d4e16c831f0ea5 0xfca481c06113b9 0x2b0a1f9c36b1216)) (q (w 0x16c15d45938b26 0x258e11c8a848577 0x9941ce832f0575 0xe5c53c800f049e) (w 0xb3c112829713ea 0x7440a542bb8472 0xcbe2448a2e83a3 0x14dc37f85c31111))))) (q (q (q (q (w 0xe763588b9c872f 0x144a244c2cf12c5 0x217c41845138a9e 0x2da2adc5f30ab6) (w 0x11b40de40138026 0xc743c940b78382 0xb4e1698ac48d63 0x12e025803d082d)) (q (w 0xfea35ccb1d0d71 0x107c00280670822 0x161c276858887f7 0x161e49a879289db) (w 0xf601e803b0621 0x4dc4828ba10cd5 0x12844b846ff8bba 0x24164b4879290bf))) (q (q (w 0x2be20ddc2c90375 0x1e4a49ac12301be 0x23f44a144418882 0xc741b5894c92c7) (w 0xd74495431d8c7a 0xdae0f982bf0aba 0x2a495c1531391 0x2a64286494d8036)) (q (w 0x25a627e8a0e8a1b 0xe8a43dc50510f5 0xbaa1d1c6610d8a 0x1dac32e87030982) (w 0x2d4a260ca7d0ee2 0x1c7a362c3d51612 0x131a4eec575160e 0x269c2b444c79142)))) (q (q (q (w 0x89442288f29143 0x23cc27e88da91e7 0x86010879291e7 0x207253cc1e310f1) (w 0x74c5974a858696 0x298c3b287b09587 0x298e14085a88ecb 0x2b1616e80e505fd)) (q (w 0x237256dc2cf173d 0xe0c5b74af38e46 0x15c408d80128707 0x292417582ed1126) (w 0x19743e3870307a6 0x1da43b586d70d86 0x28dc550887f0ee2 0x4641c586e48027))) (q (q (w 0xc2416b830c8237 0x91e167824685af 0x264a175c0eb10d1 0x128c5d145718256) (w 0x28de2f08b8a9327 0x29ea45ec10f1179 0x25de4bb80f9004a 0x2cc05682750101)) (q (w 0x9d60838a96815b 0x27f6297850113f9 0x2926517880f1555 0xbb254bc38b1729) (w 0xb3c06b88930312 0x1474355418986a2 0xb3c1c6889e8d57 0x2c762948a0e9613)))))) (q (q (q (q (q (w 0x17bc28a80270961 0xda61b48792965f 0x1e4a558c4651561 0x136c5b24a1d943a) (w 0x287e0958a1e96a7 0x19c2409c8130f25 0x174425946718aba 0x15c6204857096cb)) (q (w 0x1fde4c5880f0fed 0x193a407c13509a1 0x3dc3c944e589ca 0x17043f4821a81ef) (w 0xb743c9421b8cee 0x2d3459e82ec85bb 0xa261e983d70512 0x22062f184ff1101))) (q (q (w 0x262e2ce8477112d 0x4040f285c5113d 0xf14570489f8692 0xdbe31e836e967b) (w 0x2d32191c3230f25 0x1e4a5a6c1dd01a2 0xdcc3c946a38d46 0xbe617c879286e7)) (q (w 0x1e4a17ec2fd0f25 0xd6c3c942fb85f6 0xd9e1b3879286b7 0x1e4a17fc2ff0f25) (w 0xb9c07d43018602 0x3ce079879281f7 0x1e4a070c0e10f25 0x3b43c940e581ca)))) (q (q (q (w 0xbd617a879281db 0x1e4a07cc0f90f25 0xc7c3c942f785ee 0xb6616c8792863f) (w 0x1e4a16dc2db0f25 0x1fd43c9436186c2 0xcae173832a8feb 0xc92193c2e7064d)) (q (w 0xb9c117432585ce 0xdde1bb8792845f 0x1e4a3fdc7fb0f25 0xa7c3c948b7916e) (w 0x1c863908792853f 0x1e4a496c92d0f25 0x22fc3c9492f925e 0x9e613c8792917f))) (q (q (w 0x1e4a1b1c3630f25 0xb9c1bf49119222 0x25be4b7879286ff 0x1e4a4afc95f0f25) (w 0x26cc3c947178e2e 0x201640287929367 0x1e4a459c8b30f25 0x26843c94995932a)) (q (w 0x222e44587929343 0x1e4a3f9c7f30f25 0x26443c94807900e 0x27864f087929323) (w 0x1e4a302c6050f25 0x20cc3c949b99372 0x37606e87929067 0x1e4a52fca5f0f25))))) (q (q (q (q (w 0x1bec3c946558caa 0x294e52987928df7 0x1e4a4acc9590f25 0x27643c9437586ea) (w 0x20ee41d879293b3 0x1e4a4c3c9870f25 0x212c3c9493d927a 0x9c613887929097)) (q (w 0x1e4a578caf10f25 0x228c3c94aff95fe 0x9ae13587929147 0x1e4a413c8270f25) (w 0x17c43c940e981d2 0xb9617382e48be3 0x1e4a4f5c9eb0f25 0x25943c94a1b9436))) (q (q (w 0x24ce499879292cb 0x1e4a50bc2e7142d 0xb9c50a4afd95fa 0x24a64948792942b) (w 0xdea5b7cb7f0f25 0x1f143c9437b85ce 0x20be41787928f8b 0x17aa023c0470f25)) (q (w 0xf2c3c945eb85ce 0xb9e173895c8797 0x1e4a4aecb210f25 0x29ec3c9444b8896) (w 0x3c6078879294f7 0x1e4a3a9c7530f25 0x70c3c943f387e6 0x2b1656287928387)))) (q (q (q (w 0x1e4a471c8e30f25 0xc743c9490b9216 0x20a64148792863b 0x1e4a4bbc9770f25) (w 0x46454b479392da 0x87c19c82fe92db 0xd8417f46018c02 0x13cc0c1436185b6)) (q (w 0x14243e488668307 0x1f2650789a889e7 0x1b443df867b1141 0x2de456f48a18d9a) (w 0x1aa437688a11496 0x140426d853703ca 0x25f43ea49a98a0e 0x2b7c3508b3b115a))) (q (q (w 0x2de41ea8953070e 0x26a45d48ad11496 0x254e26d853703ca 0x1c9c2988a990889) (w 0x19dc3408ad10fd2 0x1f52222c3d516f2 0x23b434e49a98192 0x136c0498339171a)) (q (w 0x15e454c84fd0a02 0x1eac29e87a90aea 0x1a0422288550e4e 0x26a445085690cee) (w 0x170c538444589b6 0x1e3c561877c9143 0x2e2437f4a978f56 0x2c2508a029643))))))) (q (q (q (q (q (q (w 0x2c84250813f16f3 0x1fbc01384249643 0x12842e58a03142e 0x9ec17c402790be) (w 0xca42df80af14ba 0xfc2e784d10082 0x1904247826f081a 0x2e8433584d484f7)) (q (w 0x10920a0c26f0282 0x9be20687ef1262 0x1604320827b042d 0x217c590848f1002) (w 0x133425084af1406 0x280c07d800b04de 0x217c59084a10282 0x152c0138a5484f7))) (q (q (w 0x2dbc05e87ef084a 0x2de2004c85f0012 0x26004827b0aa6 0x37c005812f04dd) (w 0x1092013c85f155e 0x6542dd84fb0906 0x10424788010b02 0x1284206826f099a)) (q (w 0x172c013800910be 0x240718a0f0016 0x123c4784195804e 0x2407181950282) (w 0x217c59084a1004e 0x1fda004c4a10962 0x1eac3c787a9073e 0x9e3be87990f0e)))) (q (q (q (w 0x1b6402a84070c95 0x52c0a684dd0e16 0x19fc35f87390ade 0xa4c48041418d82) (w 0x2ec51981ad0c3a 0xe7c2f0859f0b3a 0x1cac30085908177 0x2ec37741958f8e)) (q (w 0x178455d40bb8bc2 0x1dc40a080bb05aa 0x12e436086c30d1e 0x7243f780fd089a) (w 0x2ee2ce859f073e 0x240434385450dd5 0x230c2e382d5047a 0x167c2ce80bb0612))) (q (q (w 0x9c267844d032a 0x128407e84b307ea 0x1df427e866b0aa2 0x2f428e8787024a) (w 0xe7c28d87a90bc2 0x1eac3f781350f1e 0x143c212879914a2 0x9e00485190dfe)) (q (w 0x1df401386bb0c99 0x4d43c7839f024a 0x1e6452887ab0fde 0x146437f850f084a) (w 0xfc4a640278012 0x166201fc4ad082e 0x1eac3cc878f073e 0x119c2ee8a510efa))))) (q (q (q (q (w 0x1fc400540bb8942 0xfe20484a1007e 0x9c00480bb0aa6 0xfa05dc551091e) (w 0x2ec2d584830082 0x1fbc24780270012 0xfa05dc4090aa2 0x242a880bb081e)) (q (w 0x244d6848f004e 0x9e13282608013 0xfe31183df0c59 0xc2a05dc5cf05f9) (w 0x1b92092c237022a 0xfaa0a0c2cf0692 0x221a0cac637057e 0x165a008c24f0022))) (q (q (w 0xe3453785c5146a 0x1eb433988e4846f 0x221c00a816a84c3 0x1d6a0b5c2cf1556) (w 0xc8435c426585ba 0x9ee100893284df 0xa4e1ab85090cad 0x25ca1efc5010c89)) (q (w 0x6940a544078902 0x1e2445e879488cf 0x133625184248903 0x29d2267c2ab11f1) (w 0x18dc44d40498092 0x261c120844a89bb 0xac41eb444b85b2 0x101e02f840689f7)))) (q (q (q (w 0x52a280c8110f31 0x143e08782391386 0x19ec2b480c91671 0x2ce459d8b7c8a8b) (w 0x1efc29b88168a97 0x187c1e145518fd2 0x123c56443c38bda 0x16022ccc1f50aa7)) (q (w 0x18d450c45bb83fe 0x256403989848b8f 0x180629f89888b97 0x187e1c581190281) (w 0x19164a483931545 0x19ce03980f30341 0x1392158c2b1149d 0xf5a228c4510696))) (q (q (w 0x1c2052c0a5014e 0x2ac400540a78cc6 0x25c417385cd094a 0x16e4212843914b2) (w 0x1fe4403894304da 0x17b431f851b1046 0x9b600487ab028e 0x15bc3be82130a3d)) (q (w 0x10e4504877e8873 0x28243be426d84da 0x1dc402d8b928873 0xe7c10a86190ef2) (w 0x2c8c08787a30a92 0x15bc3d084250b06 0x2421c826d079a 0x2dc41fc85ef0bbe)))))) (q (q (q (q (q (w 0x174425880c704ce 0x9b628d863f1066 0xc0c54484810911 0x9b428d80090872) (w 0x10e64df860a84db 0x70a240c1fb1695 0x20b43fd80250e4a 0x73430f40258ea6)) (q (w 0xb6418f8a5e89cb 0x1944362451f905a 0x164586458391aa 0x98c2c145b981a6) (w 0x98e36b86810d36 0xda41ad818301b9 0x24bc52989b90016 0x17be4168323143e))) (q (q (w 0x17ba305c26705f5 0x1e84030832301e2 0x17bc37d87a081e3 0x58a2f7c7a1025e) (w 0x3c42f78323105a 0xfce31e83f281e3 0x23ba187c07b061d 0x121421245ef8466)) (q (w 0x187e395858e890b 0x23f44ac89ed1145 0x240c4c8800a8c7f 0x198e19181f91116) (w 0xbea351c1f90d45 0xa6c1f546b98ba6 0x255214dc3ad04ba 0xc3e2d58239061e)))) (q (q (q (w 0x17042308a9b0ff5 0x9f41c0830f007e 0x157408c829b07d6 0x1e3c3cc8bb10c6e) (w 0x209c07884b90d46 0x2bf413883230d72 0xb6416d85d5059a 0x1784444403f8be2)) (q (w 0xc8c16c892884e3 0x1de423b80888537 0x1d7412f86bd0f0e 0x71c102820f0d22) (w 0x28743b885d513ce 0xe7c08c85f11436 0x1eac3c787990f66 0x3c425c83230f16))) (q (q (w 0xb343a440898536 0x46430c85f10ee2 0x1e5c2f08549073e 0xa6c04487a70f1a) (w 0xfc35180f115fa 0x17543f98438807f 0xfc3d4863d0c16 0xfe57e83230d72)) (q (w 0x19041f682db05f5 0xc8c57e803f0426 0xc8c4458144807f 0xc8c13d80f10972) (w 0xc8c10989e302c2 0x15ac27a87fa8113 0x17020a2c4631536 0x28345aa81450b52))))) (q (q (q (q (w 0x12e443e83ad0b6a 0xfc133836701e2 0x157419188350112 0x29ea0a2c03f06b6) (w 0x97e25b84b113ce 0x7e443e83ab1229 0xa6e01f83670646 0x1e1c3d5839f0fd9)) (q (w 0x3c43c787a50f32 0x99c3d483690672 0x514044c089007e 0x198c04486370536) (w 0x112c295843a8113 0x97c4f384ef0e2e 0x99c07884b913d6 0xd9c1d7875306d2))) (q (q (w 0x22416c8323007e 0xfc109826a807f 0x240a01fc82d0112 0x14fc279408983f2) (w 0x7e075801e81e3 0x5161ab85090c05 0x4bc12fc83113e5 0x1e62135cac70016)) (q (w 0x12d2135c26b0bba 0x1e1c3c787ab073e 0x47c41889f30bb2 0x2b3c563803f025e) (w 0x46424e426b84d6 0xc3e1908ad28537 0x128451d8b2f0cd5 0xacc3534323881a)))) (q (q (q (w 0x2b341e983d7070e 0x2734360435b87aa 0xd9e29c87e10232 0xfba1d5c2c50509) (w 0x18321f6c637075a 0x1f7a206c3a71596 0x2a2c0054439969e 0x238c392443b8272)) (q (w 0x78403187748897 0x1dca230c7810016 0x7340eb800b00c6 0x278c0b3812308c2) (w 0xc7c41681c702c2 0x75c4168b0e83af 0x22fc58241d7863e 0x582230c2d9007a))) (q (q (w 0x3ac18f8161838e 0x59c18f844b03ae 0xc7c0eb80eb038e 0x112e53584f083af) (w 0x4b4091800b13b2 0x75c18f81c70252 0x1ddc0f0878488c7 0x2ec49e80e91396)) (q (w 0x3b40ae8063003a 0x118c0eb831f038e 0x118433a800a8177 0xc7c075815d0386) (w 0x3b6034815c81d3 0x1e140f08777063e 0x71c23180bb01d2 0x1e3441681d7079a)))))))))) (q (q (q (q (q (q (w 0x7943c140bb83ae 0xc7c23180bb02c2 0x1e1407580ec8177 0x68c0e681db0896) (w 0xc7c0eb84630176 0x74c3be40bb838e 0x2ec3be40e98f1e 0x57603b842481db)) (q (w 0x5863c381dd0ef9 0x3840cf41c38176 0x3dc0cf40e182f2 0x4e4171842483a7) (w 0x3dc0d080770016 0x38433981d302fa 0x1d407b81a080ef 0x57203bc077160a))) (q (q (w 0x25437185570a9e 0xdcc45b8b050332 0x147403b4095892a 0x1de0e381c3012a) (w 0x109204ac5570aa5 0x67403c802313de 0x147409c809d0016 0x2212011c84701ee)) (q (w 0x109418d819d0b9a 0x154c2a780a10372 0x147416c80430046 0xf0445b402381ee) (w 0x1092021c19f037a 0x71c021817d14b2 0x10ec0e180f70a3a 0x1dc42380950046)))) (q (q (q (w 0x7ac3d281c3038e 0x8e05d80e901da 0x1df2021c49316e5 0x176c59e4077807e) (w 0x2560f8848a80f3 0x238a04ec4950375 0xedc0ca40a182ae 0x3861db84dc8177)) (q (w 0xc62076c3e313a9 0x30c060413989b6 0x9601f80248183 0x2662061c3bb0cdd) (w 0x18f41af41578bc2 0x5f60f5844482bb 0x9ba0cac4ff12ad 0xc7c49441998766))) (q (q (w 0x26f4143419f85b2 0x2a920dcc253049e 0x2afc0ae41bb9532 0xec00541c38c22) (w 0x23dc20b80bd0036 0x1ea40e1888707ea 0xd2c54b401b844a 0x4fc3e4403b8f52)) (q (w 0x2f625085291082 0x1dc43618a2f0f32 0x2af43c38ae90f52 0x2d401c80b08387) (w 0x2adc58081648073 0x59401e800a82cb 0x1f8c06d800a807b 0xc8410289251242))))) (q (q (q (q (w 0x1f1400540db8262 0x13dc33541d38df6 0x134c00589f305c2 0x17741fe83f9120e) (w 0x283a0ebc4a1027e 0x145c2ad41dd9736 0x6de52881dd036e 0x192a129c38b1489)) (q (w 0x1f0442a830b097e 0xb3c5ac86ad0472 0x17cc4958aee84df 0xc4a143c5d10ba6) (w 0x9e449d8319848a 0xc7c16c819f1362 0xc6e416803f0bb6 0x9aa0e9c1d703a5))) (q (q (w 0x75e190800510b2 0x74a0b2cac102c9 0x2bc20e9c4a1027e 0xa74122426b863e) (w 0xb8409b8317062a 0xa761708aee826f 0xb4218bc6610749 0x48c14e42d18686)) (q (w 0x21cc57284568247 0x178448786170b2a 0x167c114858c853b 0xd7e1aa859f0ebe) (w 0xdce26d85371701 0xa6a13bc45f04ed 0x384122429b8a72 0xc3c0988aef0ba6)))) (q (q (q (w 0x2ea187c5d90766 0x10fc2e040bb86fe 0xb2a142c5a7050a 0xb7c18c42998532) (w 0xf42ae8005128e 0xb2e49a832107e2 0xc6648b874f1401 0x18921bfc6c30c99)) (q (w 0x10944b885cd0ba2 0xe962e386290a9a 0x10921dbc48d0849 0xa8412243c1812e) (w 0x1754024862d15ee 0x3cc49f82fe8543 0xe541cd86a081e7 0xa8426842d785ae))) (q (q (w 0xa8609885d90bae 0xc5a01ec9210079 0xb56186830b05aa 0xeda185c3b316e9) (w 0x2cda031c5cb00c6 0xd2c12343178a6a 0xc3c540813e848f 0x2124335430f8766)) (q (w 0x29440ee81b71062 0xede0838b828737 0x12321f1c0ef0015 0x20b4201443b8406) (w 0xf0405944038942 0x274a1e0c1f1091a 0xe8a1b8c63d06e2 0x1b5414442918522)))))) (q (q (q (q (q (w 0xa2633c867f108a 0x10fe393873d11d9 0x176415288a50ac1 0x25e419189d0888b) (w 0x1092191ca3b1406 0x3ec5158a3b0182 0x2c22060c4a1142e 0x21a421240fb8692)) (q (w 0x273c3de81b70f92 0x94c3cc444b8942 0x27cc4348907018e 0x1ef41cd81b7084a) (w 0x2a840ed87ab0bb2 0xb7c18a439b8942 0x97a18acb0504ba 0x3c3cc85dd108e))) (q (q (w 0x1e3c4b3844b0f56 0xd2c3c38a0f0736 0x894514888684bf 0x13f4284825e8737) (w 0x12bc1fa8ada84bf 0x20dc05e80c70f32 0x1ea425084fd0f0e 0xfd41cd445784be)) (q (w 0xd2406884af08bf 0x115e27e84a108ae 0x28fc3c3834908bd 0x12c425780c70f52) (w 0x1df412f84fd0942 0xa54121425f88ae 0x29dc4638b8c852b 0x117e32183d288af)))) (q (q (q (w 0x97e12f80090f49 0x118614b8853001d 0x30641b8a030181 0x14fc083839f0871) (w 0x128406044398f1e 0xf1c21c40c18bba 0x2f43cc8a230bbe 0x1e945c2825f0f3a)) (q (w 0x1284191443984be 0x21140c382ec8647 0x41c1cf86bb1466 0x14fc06882cf145e) (w 0x77c27e83230f1e 0xbb4060879885db 0x1df421c87870f4a 0x11143d542ed89fa))) (q (q (w 0x702176c4fd05da 0x4d40bc88d71152 0x11426c41c183e6 0x2c15d87990762) (w 0x7cc2508a0f12ce 0x97c3ce85090f0e 0x20644bc404589fa 0xbb43d484a1008a)) (q (w 0x11627e87a50efa 0x174c4bc844305c9 0x3140e0819d0b9e 0x4d442381790302) (w 0x13f40f9804501c6 0x14243c3825f0f3a 0x1e9417687a90942 0x14244b48786808b))))) (q (q (q (q (w 0x241c47440e38f52 0xcbc3cc85dd01c6 0x1e943be80450f1e 0x19aa071c2ed0f52) (w 0x4fc3e4883102fe 0x20fc507890709aa 0xcbc3cc85dd01c6 0x1e1c27e80450f1e)) (q (w 0x1ea430984a10a12 0x1163d2877d05da 0x1ea4284844b0f0d 0x1eac27e87a505da) (w 0x8343cc4045808a 0x2402240e384da 0x75c56d8798808b 0x31c06f800b07ea))) (q (q (w 0x12842588a03095e 0x97c3ce804509fa 0x134c27c8424808b 0xd5435041359456) (w 0x149c21241798686 0x5fe2258a51036e 0x107c41f81dd0d8d 0xe9c22241818942)) (q (w 0xd2c468419d934a 0x15d4228857a836f 0x1a043e386d50e4e 0x21e20e0c6790cfe) (w 0x25ec47487a90a5a 0x177455e878f027a 0x83615d8798827b 0x102400d425f92f6)))) (q (q (w 0x15dc19c8473081a 0x2114395872705e6 0x89402286790d02 0x6743d5853f0bee) (w 0x30451583a68037 0x3f408387990bba 0x241a083c4a10efa 0xe9c3358a2b14ca)) (q (w 0x1e642ee80c10a2a 0x16c3bc84930912 0x1e3c083801b0296 0x12843ce8b8504be) (w 0x1df406887a503be 0x6743d587871476 0x37 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51509329277412593564895366843241381892),(3,963870386419851397),(4,1843415),(7,69823015346229),(8,13135414875110510985221),(9,1416267477408951249535312181486815401545711640),(12,7674638256168252850309),(13,76472823200330009171984437),(15,123707407442073),(16,53332085735449),(17,100609676443681),(18,120958561230900),(19,23891157037),(24,38388006873149807692054560),(26,1612320556127264812),(27,314474552489432276835808804896),(28,7674638256168252833927),(29,628949708113464627403749236756),(30,57430765657760713921446034),(31,12953264180),(33,108864805740689),(34,14429167669),(35,1148524020133584948),(36,9076694405056833142919),(37,114362363994247),(38,7932847631706153353351),(49,42373564366741046240971477182202290228),(55,1878069767110369297),(56,1207024624592855044),(59,12952436760),(60,1153061707037728927),(61,2941239),(62,8117504253867792375965),(67,5801001898111737049873366395265028),(68,869295893823824007),(72,62870636662084321626095751),(73,140204712886460),(74,923325345322639495),(78,1013416028762390664),(80,689133765310586932),(82,11806281034482084618249),(83,1783485376896278532),(86,515044717463179285298995593348),(91,7637807818416556556438),(93,77078319028741654399123509),(94,139102650818717),(95,4685909891719199383577),(97,4989982850318530796942535959953552),(107,38388006751547119590703133),(108,1918587496001439842308),(109,968380035038945433),(110,968358592548855860),(112,1148555360443310255),(113,16980385985),(114,10000425012),(116,86871619674145),(118,76471679385118692879810695),(120,314474552489378214395135647773),(121,66497856856305024539598900),(122,8117414157133615865989),(123,10537312308),(124,10000310324),(125,38385793097221177249865748),(127,1787946096174227460),(128,4612235510912603635741),(130,1751935993403244575),(133,10330573028283274960903),(137,15053106167432971141196),(141,26296534923593984359268383),(142,314469716527836344293712699447),(143,869295893689606294),(144,87421443301508),(145,1148524020133732499),(146,1396146124410314759),(153,100615985488004),(154,9076766473647396446358),(155,9076766459352335933574),(156,3579060207449779937300),(157,37783433354935644885319712),(158,4361171189226461427796552949432349),(159,118211594346631),(160,19647332212729982784610326),(161,963857191877664901),(162,14020088505352818434077),(164,4685896367176019271718),(171,115464222261430136812830767),(174,9335178530960208158913),(176,85772108046369),(178,828762947488784520),(180,7748434234164989026331),(181,13209472207588038205493),(184,19931889700),(186,389329884951174371177438968872876080545810),(188,1783494176009527342),(190,119989466688488443333550105),(191,17114521757),(192,76775054655260606581686429),(193,995397782834741403),(196,940927521831035315783253532701),(198,11806335077677747380245),(202,106390084249004992301891615),(204,77380661402805482875707545),(206,17114833111),(207,103366375186484),(219,38388006873149807222235168),(220,881502773093816518978897575944),(221,58487999441027784083410263548448882692),(224,695760084589329401503262613536),(225,948327054541315456514635587609),(232,84625951183758698876117000),(233,14429904948),(235,968380035038912647),(238,13825712261),(262,819724955465195545),(269,5699990995260531499331072037732414),(273,93092269001471465819045908),(279,11074043957),(282,27204041017110590128488487),(283,572017630178107430),(291,15975443353524182114357),(292,240188780772721979183956623392),(297,19647258425753687946420244),(298,38083487868852574695555102),(304,19647258425753688349073437),(305,8782597821749918127120981877268498),(306,5866771763054439981108),(307,139101174472756),(308,15385147558008279416877),(309,76775866167856072209104948),(311,400868199618764853),(312,314474552489441286234153926688),(313,1148557007093473463),(314,84628054292745229539942408),(315,1153051260872089776),(316,623979815286658157105034461236),(317,1013416031379775540),(321,16913375373),(322,77380034028856642444304548),(323,5172638446579335981223445030731929),(324,5699579951410048437930096897294356),(325,405366852517666820),(327,1819515276245696551),(328,33550052961306060406489118),(329,15385147560757058314260),(330,12215263399),(331,7248207925),(332,864788446778097807),(333,124825169939925361597136927),(334,945894393560922033492838531116),(335,1148524020133707828),(336,77078245372386792191746201),(337,1148557007093506231),(338,1148557009710989532),(344,435582200813851957788542900651394586632217),(346,405366852517666837),(347,1153045214564720793),(350,9408947485158948462749),(353,1720444883154198590),(357,77378373754333265260707993),(360,1387177408666705940),(361,1878068120661696531),(362,6287858957366760210124871989182486),(363,119695093370896159059656708),(364,12282388532),(365,12550823988),(366,12013690932),(369,8301967182756440096913),(371,702645114753835061),(373,13758603417),(375,26599578003701240913141779),(376,15975150612950527803412),(378,103916265185332),(379,101715899752500),(380,846777896962129972),(381,846777896961998900),(382,828760198978109492),(383,846774597487591476),(384,846777896022474804),(386,1786065),(387,14130777965446639697951),(389,77380661164109204261380241),(391,1148536115432972441),(392,855785096552431766),(394,74355727132373220223869078),(395,106389051190802268293431313),(396,140754602959008),(397,9408974485313752866868),(398,1139531664957300788),(399,101717107744820),(401,139102986625183),(402,105565532897333),(403,101717040627765),(405,105565532651573),(407,38388006895662307666550809),(408,11806488217657465561105),(410,68009715021525870290542728),(411,9113547359708362563741),(418,1711436584052023325),(429,15090877873998522654752),(430,106115557081245),(431,68727664451629),(432,842263300809064500),(433,139100905914420),(434,9408979010358151995549),(435,240186664045584383773675610126),(436,106115556941876),(437,8117436684477735870612),(438,93089686457301146481623046),(439,139102986444973),(440,1139516821348786321),(441,12618144956902161981447),(442,1153060607593127988),(443,139100905775156),(444,1148557005885464733),(445,5111711971772292256281481385705525),(446,77078282130749906077515828),(447,1950092727203127321),(449,4611978784842451255318),(450,140752589136017),(455,1108007019066310803),(459,314466089824209518744547098646),(461,37387422310420),(462,38388006895661207014055961),(465,19345137664825822487609374),(466,1153061708313141438),(467,16980353230),(469,8707732500884695056524),(470,140200686117036),(471,106115691372716),(474,7121271962204766388360),(475,84628054247696038992486408),(479,1153061706232332447),(480,65894131807252909323853960),(481,9408979010907908071607),(483,139101174227101),(484,864796144030818462),(485,74356022284786945529905204),(490,1441221704109383712),(495,29319882571365127322697757),(497,84122639941766),(500,25569361988),(502,9408708775685859410080),(505,1139516820946157620),(509,1013427577661104261),(513,118211258556468),(515,113812608000135),(518,140754468585660),(519,999917328669024391),(524,184724061036560),(525,4575283464424686755886),(526,224306412503116),(528,1144037465621446861),(533,4575211414528773963804),(538,1837528577726980174),(541,7563957790077264994440),(542,11437553318590417354774),(543,1945608371244228640),(544,106115154288692),(548,140202833854684),(555,3246919723935686885393),(556,33551012250551835888664620),(557,1441187619047464977),(559,38387896201692564689485856),(560,9445872497399817494581),(562,77380661420849020188287110),(563,693265463762203131503955836936),(564,7637834838364650610821),(565,9445881522749001294014),(567,131402243891334),(574,1013430876330262687),(576,139103321710745),(577,8781663611061588770958),(578,119860794851473),(579,140752589668557),(580,30240126738454),(590,124825059259460919339827222),(591,139102986444974),(595,5801001898111737076896064140918801),(596,968374535534575763),(597,311980537269035558754561916958),(602,34088551882781),(608,21104030006662124282079054351051431972),(610,396364600662482969),(611,240188780772721991279255486486),(613,26598139081100098409775112),(614,14161658060),(615,11806713413031996661785),(619,106390084249003342296252433),(626,3210026233041367851037),(627,1071986468787331217),(629,129661795582611912733114394),(630,1153045214363517088),(637,6490593926859231785693651566805024),(640,9408668237790513905718),(646,58488547073515932024524567287716642844),(647,26296165934656668578250760),(648,10330573015088665640977),(649,9224385467181551575197),(655,100615582826548),(656,123709890871453),(657,139103321694361),(661,1135030266232430748),(664,106390158035981287140098077),(665,68727664681037),(669,1022644862607760086704482541600),(670,106390084249006641569603613),(674,1042469140390456946421672419353),(677,123622995628641709984055321),(680,124826276843654475745517590),(686,12953534641),(691,1860020734655717401),(692,983009019246983750046728790034),(694,9371954918371362455710),(696,118211392823449),(705,53174799220549026128704537264151216134),(706,77379554481075717401731229),(707,1153027619761160244),(713,846789374361586953867120402457),(716,123709957595293),(720,314470018906806646047871598609),(721,16980385997),(731,9445795929614452129967),(732,26598581879521260597354501),(733,8302034753246813479057),(739,140202833731774),(740,240188780625111979652970348552),(757,7564047874164373119029),(759,19647332212727235012198422),(762,1441220604597608465),(766,114859759342613973703311405),(768,1720444883153936415),(770,9482765972356923072564),(772,84628054391823321830498329),(775,1139548160517439645),(783,27984953380),(788,1153061708313116862),(789,14093884498192089202719),(792,140204712624301),(793,140201625657503),(799,631412290081838163164841181236),(802,38388006850631809420754975),(803,67102393472023290916814995),(804,1783478785128718412),(805,24025546807),(806,1396149973036556313),(807,63144820480369490933441471402379542560),(808,222652312633348),(809,224851335888900),(810,84672462872628),(811,15385147558008749203476),(812,572005537026596895),(813,3514653),(814,3547445),(815,1860020734655873062),(816,216057927548972),(818,3318029),(819,2988723844902211919876),(821,119861197504711),(822,3481873),(824,9408708775686530392221),(829,3449113),(831,3514649),(832,3547417),(834,3318043),(835,3320765255823988736044),(836,3547421),(837,3383583),(839,3514655),(840,3547423),(843,3449129),(844,3481897),(845,3547433),(846,405368501919383568),(847,216060075294796),(848,217707194990636),(850,222105241501740),(851,224854020571180),(852,222657145061452),(853,15100780691),(855,240186966387719751873025220630),(856,106115288719412),(859,2140029502323630850052),(865,3547447),(868,63473212974262819592171896763876556830),(869,4422080338314117699579800034803847),(875,3547457),(877,3252549),(878,9445881522747390484639),(880,3252569),(883,309514328670826706480123846678),(884,124826092304153396034289690),(885,126035128804232467466305562),(886,217709342736460),(887,229256362344498),(888,693273021172060340957357342726),(889,3318105),(893,14429495348),(894,140202430685341),(897,3449175),(898,123710025072799),(899,3514711),(902,140204712927380),(903,26296534901074886576562205),(905,1148541615004664012),(906,139103321620614),(908,29319845718411576177057817),(909,1878042830082318342),(912,1148518520964980788),(913,3514721),(914,100615582834820),(917,3416421),(918,9445602264933595340945),(919,3481957),(921,60476830949424),(923,3449191),(924,3481959),(925,563017027993051168),(927,4575283472122610548780),(928,1108003719927685279),(930,124825169939925362268364831),(931,15237582609869884022815),(933,139098892509337),(934,4686035992508094652447),(935,140202833862860),(936,1153061709319733421),(937,100616321048628),(938,1144014365272825887),(939,140202833838287),(946,314474552489441271389002047513),(947,26296534923593984560586772),(957,871556941372119782221796794399),(968,711654512695975969),(969,120960373202996),(973,77380661164109754017226905),(982,11806208974138932191261),(983,9335178530950610395189),(984,1720444885033271358),(986,7637744768021773361297),(987,232759326963731751916120752136),(988,12618009843414641926169),(989,936844939492425863),(991,3383639),(992,3383607),(993,2398355982998929932310),(995,3416445),(996,120956816367750),(997,309521886043776935682948923424),(998,37783433305411993647816736),(999,1720444882952634419),(1000,19647258416744840498020384),(1001,1153061708313116883),(1002,28413003779731519931842579),(1003,2576106208444534829790038247866390),(1004,12617996333166656643094),(1005,16846127252),(1006,77378373745326616365760657),(1008,11437373172956055117855),(1010,222105711362097),(1011,1148536116573626521),(1012,3383679),(1013,314474552489432276284576596023),(1017,14093951028),(1018,16845414452),(1020,140204712665245),(1021,120960373170228),(1022,88517129011230),(1023,38388006873149807222194205),(1024,140752589668572),(1025,77076142159802075190575246),(1026,140204712501300),(1027,1148557007965921332),(1028,240188780772721991280061104160),(1029,314473646274705433077383626784),(1030,77380661420849020255346847),(1031,999917328065093779),(1032,9408668240540568117398),(1033,846777896961876020),(1034,2398355985748044693552),(1037,10330613578273650843665),(1038,38388006850631809420746777),(1039,14093884498192558989367),(1040,4686035992508765560849),(1042,160950945671151468505186172948),(1044,123708816695348),(1045,140752589652128),(1046,10268876852),(1047,103366442246196),(1051,14765711508),(1052,9408695262688423854230),(1053,140754468184116),(1054,261232970260692996),(1056,139102315061396),(1057,8080520668986331078804),(1058,3416373),(1059,100615985537171),(1061,1139511321576022068),(1062,140200551833772),(1063,1139516820879048857),(1064,68010268698597895616839708),(1066,3383655),(1067,10330573015638421454853),(1069,57429880105953286979477646),(1070,140202833338521),(1072,703187724824897537175839735820),(1073,26296534923593984560586777),(1074,37783433282875301464145940),(1075,14020097521897922011165),(1077,716156463458975889),(1078,869295893421146257),(1079,11437553318590417354790),(1080,38385793119740276106379296),(1081,1720444885033402462),(1082,828750302903738501),(1083,1445724208050700348),(1085,38388006958735794878496812),(1086,106115557081140),(1087,38388006895683748747452445),(1088,37782510954695860020543520),(1089,38387896201692564555038751),(1091,23891312693),(1092,314473645795076575262272897056),(1094,1126035160867233975),(1095,2810167),(1096,162731278073894),(1097,1711437685778513980),(1098,38388006895662307465281567),(1099,309517654397557393561750044704),(1100,9445602261634724921501),(1102,37782916774043986040168465),(1103,37782510824075525559132180),(1104,37782510954694210417598493),(1106,17114833101),(1107,25703268407),(1109,1153027619828261021),(1110,218254266122244),(1111,77077212197062438848536726),(1112,10330613578821393367057),(1113,869298094457782324),(1114,1950092727203282982),(1116,779210707002597512),(1117,1785067464824099328253309839679496),(1119,828760199582089268),(1120,195721458982980),(1122,28412155085388391460806675),(1123,2629913),(1124,11437373174605322436639),(1125,9445881522749001547966),(1126,170427993726998),(1127,217897094172621145327458762760),(1128,38388006873149807557795872),(1129,9408965508355497320607),(1131,8117414157133750182035),(1132,62870636653085369849487502),(1133,1878069770264739893),(1134,15790975927630359339028),(1135,123709957873817),(1136,193141617342545106858202505231),(1139,38388006895680449608409117),(1140,135254830145686),(1141,1441205211435073553),(1142,13209454077177093546016),(1143,19647332212727234408218646),(1145,229256563490869),(1146,59377319280685),(1148,11806479192864883712025),(1149,14093884496542821785631),(1150,7674633752569565028488),(1151,1013418780964036744),(1152,23576857594774246954082331),(1153,828750303037956231),(1154,1148539963723669556),(1155,118209782145156),(1156,24025620535),(1157,1139516820946296884),(1158,9076694401758298259591),(1159,4685972943763988234284),(1160,6789203547829985910836),(1161,38387453479833145922863126),(1163,140752589529248),(1164,123709823656081),(1165,563017029804990493),(1166,9445602263833815285919),(1167,314465182133603519358027694100),(1169,9445602263833815277713),(1171,10330613578821393350673),(1174,115461875507252),(1178,869295344135118995),(1179,24025636943),(1180,38388006873161902521286687),(1184,14094114949),(1186,871586562342371328102878609440),(1188,14093884498192089227295),(1189,1153061707239055532),(1191,711647910324084761),(1192,11074117764),(1193,314466089861098491197576683545),(1194,24025874487),(1196,9408636702147627589684),(1197,11806208974138261053457),(1198,123709756219444),(1199,968361341596360756),(1200,96717644530288697423372305),(1201,626460531142316860569103245448),(1202,1153060607593136180),(1205,1720444885033271343),(1206,37782141889190203077427231),(1207,139102315061300),(1208,15101214925),(1209,936862535100989575),(1210,1153045213557817503),(1211,120958628175924),(1212,122609976574111),(1213,139102650818719),(1214,1823973793681547270),(1215,7674638256169058181253),(1216,9408708775685859311775),(1217,7637744768020833730696),(1218,7637744768021773295756),(1221,309514329667067992147258245137),(1222,999917325447741572),(1223,122609909424262),(1225,14698127508),(1226,77378373745326066140176436),(1227,1711436584052072507),(1229,1148557009039663292),(1230,7674714813513627435144),(1231,342311506240749574),(1232,869298094457651252),(1233,122060220588185),(1235,12617996333166656430099),(1236,28413003779731520200318995),(1237,7674638255619302375569),(1238,15101305038),(1239,1148524020469325969),(1241,1139516820878950452),(1242,178126320082948),(1243,1918587497101152796676),(1245,11806479192865621934111),(1247,139104127066244),(1248,10367493556174091345942),(1250,26598139081100098409758728),(1251,115461676867485035196833886),(1252,9298167939327006572692),(1255,17114521735),(1257,9445602264933595324561),(1259,1148557009710751933),(1261,990879889623294100),(1262,2535541389237231524969841118445600),(1263,828749752879423623),(1264,1148524020200898612),(1266,2535541389237231524984684995149846),(1268,9408708773486836048025),(1272,106389051190802268360810527),(1274,69822679785520),(1275,855785096552300583),(1276,572005537026793494),(1277,3246919710741547352081),(1278,29319808829440770737152022),(1279,37782510941183411803652118),(1280,140752589668512),(1282,106390084249003342497554457),(1283,62266801009150399167463567),(1285,3578961113415846068253),(1286,1153061707239112879),(1288,139103322226908),(1289,140202162249881),(1290,58035154677005093749030965),(1296,101165808427141),(1297,1153060609606557853),(1298,3320765255824458596401),(1299,1013416031312650393),(1301,1108003719927685270),(1302,1153045214430175377),(1304,232759326963664201220714864660),(1305,232751467765222564116929134614),(1307,38388006895682650980753439),(1308,217903743264660562530653118484),(1309,16980304077),(1310,139102315061401),(1311,139102650605721),(1312,1153060607593439420),(1313,118211392823431),(1315,11806479192864682352657),(1316,38385424153330854469509140),(1317,11806353092076257116189),(1318,968361891083747463),(1320,17114521807),(1321,120960708714548),(1323,101165338640517),(1324,15101173908),(1325,9408708772936409096342),(1328,9408663734191356371094),(1329,138554371571901),(1330,114362498031749),(1331,15101075613),(1332,1819489987813892140),(1334,1139540462862344349),(1336,37783433305411993647718429),(1337,11806208975238309601309),(1340,314474552489441284032781590545),(1342,14093884498193632993367),(1343,138003474841748),(1345,27985281077),(1346,38388006850631808950984729),(1347,169328817643570),(1348,123709823656095),(1349,15100780677),(1350,75564874335441879613825181),(1351,1153045214564393105),(1352,1396163716931960851),(1353,12617982822367774367769),(1354,38386900045993434027507756),(1356,12986944728738331992096),(1357,8265145769249180598430),(1358,86321931657350),(1359,11843381700307326525471),(1360,4685909879624235917343),(1362,3320805788221507256324),(1363,4219246330294658315468693994274948),(1364,27716861990),(1365,169328347856916),(1366,19647258425752038611853334),(1367,14765203589),(1369,1441205211435089937),(1370,828750302635278483),(1372,170428463505461),(1374,4685909879623765975069),(1375,23892697124),(1377,314465182133594508309005803540),(1378,103365100068916),(1380,1013431975908999325),(1384,84931724737819969954897952),(1386,314474552378733797443608436758),(1387,38388006895679900658098201),(1388,1387177408666705956),(1390,1842020078028251140),(1391,1819524072808636460),(1392,9445881518898898518175),(1393,12483698833),(1394,24025489455),(1395,1711436586065338413),(1396,4686035998006323879967),(1397,1387144422915022868),(1398,1819484489450373164),(1399,9408708772937214402710),(1401,13023964316573926596628),(1402,1153045214430208153),(1404,7121267459154894831764),(1405,1783461190794838047),(1407,9408979010358151995444),(1409,77380661294714143680749721),(1411,15385147558008749203492),(1412,38385793119740276307656724),(1413,1013416031379972253),(1414,217895582757038166813528195080),(1416,140202699489439),(1417,1148541615004688541),(1418,29319697991330000355401750),(1419,12618469214426065682454),(1420,3579082729299630088217),(1421,314474552932167644853226127406),(1422,16979828869),(1423,84628054391829918900232212),(1426,100066162040855),(1427,77380587332083713707860055),(1428,119860056588424),(1429,26296534901074885435695121),(1430,10268852361),(1432,38386863053418398359117856),(1433,38386863053417298511839264),(1434,9445881522746182525087),(1437,10330573045875461005319),(1439,84930507212178157044424729),(1440,169878237913092),(1441,1612337600704856087),(1442,15348091937526099927078),(1443,6752224489640245207181),(1444,693275137271941077268154187784),(1445,16980385952),(1446,96725429056282854917644313),(1448,232759326963709246562770296852),(1449,29319661129369800717606937),(1451,12618144953603694714902),(1452,169328817659957),(1453,14765203603),(1454,563000535318634528),(1455,16980336836),(1456,15237433991633413005343),(1457,170977749540893),(1458,16845930644),(1459,1906764406486521671394827677384724),(1460,1139516820879040665),(1461,1906764406486521671394827945844758),(1462,950363987329343654),(1463,14765154356),(1467,93090092326203165006512134),(1469,6789226061979496546436),(1470,1842001386330562566),(1472,12617996333166656430087),(1474,17249050688),(1475,29318849481636657039179805),(1478,1441187618913198097),(1479,123708817023136),(1480,4685720721841340055560),(1482,37781330218940160975044630),(1483,38388006895679900658098193),(1484,309513120667416354780671737885),(1485,14832746653),(1486,11363757328497979400217),(1490,15975276701643788435473),(1491,1724948480633724960),(1492,97020982933966261701959712),(1493,96718751479049958212427805),(1494,103366625961301252495368217),(1495,1148541613997547677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728052,get4 s2728052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c243c7897b0f31 0x1eac00d8349157a 0x3443d281df033a 0x203200dc7870efa) (w 0x11d42bb40c18bb2 0x3fc0d386ed020f 0x77c02d806d0296 0x2bc02781b880db)) (q (w 0x1b43bc84930592 0x384060878f0146 0x1ac2ec879d0c6e 0x164233817680d7) (w 0x199434280710002 0x227c2fa88f90fca 0x10dc2ef85e300d6 0x64c1a281450bfe))) (q (q (w 0x273c3978763031e 0x1acc32e865b14a2 0x19e434a871f0f56 0xe745ce88dd0d9e) (w 0x6c3d483570526 0x1e1c0ef80d1044a 0x63d2877d008a 0x248c39683b1064d)) (q (w 0x1d040ee800a8037 0x12842ee8847027e 0x1e62036c20d00d7 0x2f42948b8508c2) (w 0x241a038c17f0f56 0x10941fb8a2b001a 0x5e427186db110e 0x16741d084750d0e)))) (q (q (q (w 0x2aac2fd87cf0aee 0x1cac3e387e90e4e 0x19e433b8681108a 0xd541a1853f0942) (w 0x11411285e110ca 0x12a4005400d8bba 0x4d42b681dd0f92 0x6042ee88e91456)) (q (w 0x52a051c4a1027e 0x29940278779001a 0xff4204847f082e 0x28c07e890703ba) (w 0x1ea419787990302 0x1b43c781d500e2 0x1e943be817f0f56 0x14a4191400d8002))) (q (q (w 0x1ac3cc81b70f52 0x29243cc40af808a 0x1ea40e180bd0f9e 0x1e3c57483930a7e) (w 0x7ac0bf87ab015e 0x43d2877d001a 0x93c300883c801b 0x6a205ec6950ed2)) (q (w 0x21427486930d16 0xad44cf86ef049e 0x221c174859d107a 0x1cac46d8a8315b2) (w 0x1de41af80bd108a 0x11fc5948a65009e 0xff4211844d0812 0x28c07e890703ba))))) (q (q (q (q (w 0x75429f832f0f32 0x89403685e10f1e 0x5fc03887ab0f52 0x32c06987a5008a) (w 0x2bc574878e80db 0x5fc42087ab0f52 0x34063806d03d6 0x1e943be84a10002)) (q (w 0x6c0fe89628003 0x6e02d81d0801b 0xe4058846f09cd 0xec41d7827f0502) (w 0x125410a87dd07e2 0x2400040398c82 0x1b60e780f08003 0xf143f385d10541))) (q (q (w 0x1b8435040718aca 0x2be0f280fa810b 0xb3c06680d50005 0x1b3411f87c1015e) (w 0x2af41c68bab10e2 0x51c25c819d0f56 0x79416783490002 0x9a435b40038f0e)) (q (w 0x8f436780d50bca 0x94c08081150222 0xe2c55682610f5a 0x35c3d58a130f1e) (w 0xb3c1a48001008a 0xc3d440af83ca 0x1e3a001c787015e 0x2ae41d3839f0ae2)))) (q (q (q (w 0x1e1c0008b6308c2 0x1eac3ce863d0f32 0x1ea41ab800e815f 0x1eac3c38799015e) (w 0x295c09b800a815f 0xc842ee813103ae 0x2be3ce8001015e 0x1c6c1ca87350069)) (q (w 0x16742cf8ab9024a 0x1ea414b8b6306ae 0x4509819d0f1e 0xc3c3cc82cf0f0e) (w 0x2be000879d015e 0x236c38886cf06b5 0x4f44bd84df0f52 0x40a380450972))) (q (q (w 0xd24550878f03ca 0x1eac00187990f0e 0x29cc082870a8163 0x2d744ee86cf09be) (w 0x14b43d48225160e 0x11425c89a3033a 0x7941a48001028e 0x1e64038878f0f0e)) (q (w 0x405780b10006 0x1ea2001c0090f4a 0x1160008003147e 0x1c600080eb0005) (w 0x57c02782251721 0x22543c7812b00e2 0x8143d287ab008a 0x36c3cc8239059e)))))) (q (q (q (q (q (w 0x5fc00080030f3a 0x1ce40b540458006 0x1afc422872b0d32 0xb3c11c886f0d76) (w 0x1e64035800280e3 0x28c02287ab00e2 0x1eac03887990262 0x5fc02280010006)) (q (w 0x1f5a000c0090006 0x290c00540038a7e 0xe1cf8002808b 0xd2c12387631125) (w 0xd245d5406b871a 0x1e942cc878e80e3 0x14b4051c5370a92 0x2c638285ba815f))) (q (q (w 0x25ac1d140bd812a 0x1efc3f48a930f62 0xd245b540c18a82 0x30a06dc1eb09b6) (w 0xb242ae817b016e 0x122205bc1f30762 0x1e843be8799021e 0x124c4d540c38002)) (q (w 0xd0420d8a8281c3 0x2c3433c8477055e 0x16c49385c9138a 0x3c60ef80d1044a) (w 0x3419c804f1619 0x3c2006c4930e5a 0x1ea40068779164e 0x43d084db0762)))) (q (q (q (w 0x1df40ef80d1044a 0x15a40538860801b 0x19fc32d805b0b1a 0x1ad458685b90e5e) (w 0x3445ce83570d66 0x136c11281df05de 0x1ea45c2800c814f 0x1df400087a1014e)) (q (w 0x1702006c0c30f3a 0x16ac2cd87790926 0x19fc53e858d124e 0x1acc35a87e90e5e) (w 0x1df426d82f30d5a 0x29e11280010f42 0x130456e85ad0839 0x1f344408aa50f6e))) (q (q (w 0x89426d81e900b6 0x1de2078c5370bc2 0x34c06580f101c2 0x1df41f78339014e) (w 0x29e00087a103e6 0x16c05b80fd0995 0xf843bc833703d2 0xec415582c90aba)) (q (w 0x7a402d8b0c816f 0x26ac53f8779018e 0x18945cd830507f2 0x18cc2ed8ae11622) (w 0xd743d58a0d0b6a 0x2dc1f780a70672 0x1df426d83b11156 0x7cc11280010f42))))) (q (q (q (q (w 0x29e1e387a9108e 0xd0c15780c10d0d 0x2c344e2867715a2 0x16c0f484db124e) (w 0x30421f86c8816f 0x93c349869b0fd2 0x34c0788343107a 0x16c17787cd016e)) (q (w 0x14dc11284db03d2 0x26aa05bc5e106be 0x1de4060c4930592 0x29c31b87ab016e) (w 0x1e1c1e388470f52 0x68c3ce877d001a 0x43d080c30606 0x2a244ba89ac801b))) (q (q (w 0x1e943fe80a78c82 0x363ce81a3001a 0x42458a89c10c11 0x1de205bc53909b6) (w 0x16341b88731174a 0x29b41b7859b075e 0x16745bb40c38a52 0x221c2c68b810fb2)) (q (w 0x19dc422872b0f7e 0xd72070c2250cf2 0xb244e985c1054e 0x27e43e6841c81e3) (w 0x18dc4ff87ab0bc2 0x1d414183af01e2 0xb2410480b50166 0x152c02787790926)))) (q (q (q (w 0x1ea4070814f0a22 0xbbc05b87870186 0x1e7424482250f32 0x1df40ea84db0212) (w 0x1e84006878f0a72 0x11b44d640b58002 0x27410a89191402 0x52c00d804f0ef2)) (q (w 0x8945ce86b50cfe 0x299c3c380d10392 0x1e9407186410f52 0x343c78109016a) (w 0x1df400087a10f3a 0x18bc4528b34801b 0xeec546409d8f56 0x2de5888364816b))) (q (q (w 0x53c35485050381 0x1e640878b9514d2 0x1df40f580010f42 0x7040a840c3801a) (w 0x3860f580d10a12 0x30c08782b3119d 0xd2c3be81eb0f32 0x1e8429a852f001a)) (q (w 0x2d345cc40c38002 0x15042a3889302ae 0x19dc3f487c70696 0x344168867f0daa) (w 0x2842078c679108a 0x2d240a840ff8a36 0x2194218828a8223 0x44402c82250736))))))) (q (q (q (q (q (q (w 0x3fc3d485e101e2 0x14dc2a085470f4a 0x58429680010f42 0x1e1c068800d0692) (w 0x43c35740f18efa 0x14e43c786dd0f32 0x3fc31787a509b6 0x343be80010f42)) (q (w 0x3c43d587870a5a 0x294217869c822b 0x1c8c3678861140a 0x38446e86570cb6) (w 0x136c29785350a12 0x1702052c0d10692 0x1acc155872f157e 0xe041128aeb104a))) (q (q (w 0x26b4070c5b30b8e 0x1e9424786350afe 0x1eac08a87a9014a 0x5841a480d101e2) (w 0x3400087a10f0e 0x1e3a052c52d0efa 0x1e943d5853906ca 0x1ea407f8529015e)) (q (w 0xa22057c52d0f42 0x28c3d040f18696 0x28e00080a50a5a 0x3c60e0850501e1) (w 0x19242828af309ad 0x45626d8057115a 0x7c44d588af15c5 0x43408181150ef2)))) (q (q (q (w 0x3c4088814d01fa 0x14b451c8799108e 0x14bc0f584db0696 0x3437e83050a6a) (w 0x28c3d5877d015e 0x1e8429c878f014a 0x14144c540f18002 0x28941eb4111883a)) (q (w 0x211436a850515b2 0xd2c33c867f0382 0x10942d988d2822b 0x107440884270ba6) (w 0x4540a7854b01fa 0xf3419582250186 0x14bc0f584db0a5a 0x28c3d586fd0a6a))) (q (q (w 0x343d085390f1e 0x1df400080a5015e 0x1445be81108187 0x1b3c2828b0680a3) (w 0xaac5be83d7083a 0x1de41e08055044a 0x3c4061804f00a2 0x14e43c786fd060a)) (q (w 0x136c0f5852f0a6a 0x2bc1a5877d0f42 0x1eac0068001014a 0x147422440518146) (w 0x1eac02887a500ab 0x14629680a50146 0x2a6429d853109f5 0x211439186cf0af2))))) (q (q (q (q (w 0xe1c1b686ad0d6a 0x2741a4891f0722 0x43426d80d102c2 0x1e3c1a48b530f32) (w 0x1e1c02880db0212 0x1df400087a1001a 0x1424579853c813b 0x1e8426d809d0f52)) (q (w 0x341a480510002 0x2763be878701a2 0x1c143d58ac30f1d 0x14407f85a30e9e) (w 0x1e1c068800d0692 0x28e04e87a50efa 0x2b9c2858503121d 0x1fa43b188731126))) (q (q (w 0xe1c2f086ad0cba 0x28c3d487ab123e 0x344006834902c2 0x2bac028877d0f0e) (w 0x1df43c380d1001a 0xd240b080e08147 0x123c3c380d1001a 0x1e9405186350efa)) (q (w 0x263c47f40a5813a 0x1ad433f814b009e 0x296408482e715d6 0x1d3c3c7821707f2) (w 0x2944d688010ab2 0x1e9405186350632 0x1e1c0b080d1013a 0x341e680010f42)))) (q (q (q (w 0x1b3c2c1409d8efa 0xdb435a88450cfe 0x2d9c48f810d0722 0x340f584db0faa) (w 0x14400087a10efa 0x10ac3df8b568147 0x2c7c1cb867715a2 0x136c08481390726)) (q (w 0x16bc2d040a583d6 0x22b432886a115be 0x271c05a405780ae 0x3d44d5813315c6) (w 0x1de43b8849303e2 0xcac11289fb04c6 0xce4052878f108e 0xf3405f87990146))) (q (q (w 0x1f5404e8529030a 0x1df400681eb09b6 0x14400087a10f52 0x2d9c08787988147) (w 0x1eac049833906f2 0x3426d81eb0146 0x14a43d080510efa 0x28e04e80010f52)) (q (w 0x1a0416980570295 0x177c47d87710ed2 0xce41a3833b0c1a 0x1e3c01581091586) (w 0x2c3bc894f0f56 0x1aac1c2874f0b0a 0x3fc31d85a31516 0x14a405187a5091e)))))) (q (q (q (q (q (w 0x3400087a10f52 0x15e04e80510efa 0x1d8c4398ae7121d 0xdb4356865d0fd2) (w 0x17841c883870f9a 0x43444087ab0eca 0x1440f584db16ce 0x3400087a10696)) (q (w 0x26aa051c77d00ae 0x20443bc82df15c6 0x1bf4182832b08ae 0x4243c788470146) (w 0x28e45b3879901fa 0x43d084db03d6 0x274028877d079a 0x28e00680570696))) (q (q (w 0xfe4025832b0621 0x2b24099800b0e0a 0x1e641c08a8b108e 0xd2c1e68b09123e) (w 0xec0fa87ab091e 0x15c2fb800d00a2 0x29605187a5013a 0x2c404a87c914b1)) (q (w 0x2940f387790a3a 0x144006877d0076 0x123c02b85f7013a 0xc4a01dc0a30f4a) (w 0x17ac02585db0656 0x1f43e48799109a 0x1e3c1fc8a590ece 0x147402a8baf0e9e)))) (q (q (q (w 0x28c3d2848f0076 0x43d080570696 0xee04e800d079a 0x12e1e9895b15bd) (w 0xdcc54c899f110d 0x98c38487270e62 0x7ac26d80cb044a 0x1e843d5803b00a2)) (q (w 0x15e006877d0002 0x1a2c2f385e902e9 0x4241c986cd08be 0x1de419c86830096) (w 0x183445686510f1e 0x18ec0158705070a 0x6143d0871501fe 0x12e28e87db14b2))) (q (q (w 0x1f60fa87051591 0x3a40258a850f51 0x123c52c807d0f1e 0x1e843d580570f4a) (w 0x274028800d0002 0xec06580d3018e 0x2dc3c7404b8efa 0xce41bc879910c6)) (q (w 0x1e8429488a50126 0x1df404e800d0002 0x231c45840578096 0xaac1e0407d971a) (w 0xb3c45d87d1009e 0xc545a3837a812b 0x211c4d582c1058e 0x7c404a87990bb6))))) (q (q (q (q (w 0x27437e8305018e 0x13f41e6832b0096 0x14401d822513ba 0xd2c00087a109b6) (w 0x340f580570f52 0xb3428040958efa 0x1f43e888bb01fa 0x2543bc82b900b6)) (q (w 0x12c1e6832b044a 0x43d084db0696 0x15c3d4877d03d6 0x1f64543407d801a) (w 0x19e433b88450f7e 0x28e38d871e812b 0x1ee2052c71b0e01 0x28c2bc80a5089e))) (q (q (w 0x25459d854b083a 0x42411289dd0a0a 0x7ac440807d0f1e 0x14400087a109b6) (w 0x15c3d4834b0efa 0x1d3c02a400d801a 0x12c00687a514b2 0x3604e803b018e)) (q (w 0xed40b380ef0241 0x2c5c594403b83f2 0x25041fe84970946 0x12b423f89728097) (w 0x2c076860d081a 0x1c940b189c701be 0xc843df87e90096 0x2d940ae4051909e)))) (q (q (q (w 0x15600280ef0822 0x2c076840b0819 0x154392816301be 0x166c5af8305082e) (w 0x1ca4443858d07ea 0x411287a100a2 0x146006884f0642 0x96c1d482450621)) (q (w 0x129406284b10306 0x5640aa800b05c2 0xc84028806700c2 0x34427820516d2) (w 0x14dc007879900a3 0x662007c0010f42 0x233202ac5db13ae 0x1e1c02a879916c6))) (q (q (w 0x2e1400787ab0ff2 0x3e3ce800d0f52 0x29e402bc11f0f0d 0x43d087ab0a6e) (w 0x78c4f2407d801a 0xb243c387790a12 0x25631b89e91156 0x2d6204ec2c90615)) (q (w 0x2334051c6bb108a 0x29600683210f32 0x27a43cc82ab0e65 0x16ac00680a51606) (w 0x14e43c783b90c52 0x14dc3d586370a5a 0x1f2057c0010f42 0x1a403387790242)))))))) (q (q (q (q (q (q (q (w 0x29404a800d0076 0x2bc00680010f42 0x21d4392811e80fb 0x1e6404ac787040a) (w 0x1e843d5865911ce 0x2d6205ac00d0002 0x43d08b610d5a 0x30e1028898817f)) (q (w 0x7644f285090f0e 0x2fc3cc809d0ef2 0x1e3c05280b50c6e 0x3400087a100fa) (w 0xbc439e407d815e 0x8c45bd8597018e 0x2bbc52d8061059a 0x2a6c55787250016))) (q (q (w 0x189431385ab0b66 0x41658287044a 0x3409183b30bb6 0x9bc3cc409d8176) (w 0x1e8403e800d0642 0x2ad400540a58002 0x22403380af8242 0x13aa01dc1f90076)) (q (w 0x24dc14e89010932 0xe841cc88550fd2 0x21fc29987590ec2 0x14e4284806d10ce) (w 0x1e6404a85e106be 0x3401d878f04de 0x19e00087a10f56 0x272036c07d014a)))) (q (q (q (w 0x1e8413787990186 0x18dc006803b0002 0x17dc03e80a500da 0x3e3ce856f001e) (w 0x1cbc11c80111681 0x8945ac86b30d32 0x343ce83210f32 0x1b65ad800a8023)) (q (w 0x1b202bc50900ad 0x127c1d783110482 0x166c0ae406d86de 0x1fa403ec58d138e) (w 0x22638f871d0e56 0x1ce4395876d00f9 0x16941d5407d8e6a 0x251204ac3af07b2))) (q (q (w 0x3f4044807d1686 0x25418882310a6e 0xe9c292847f00fe 0x1e64427806d09fa) (w 0x1e443c782250232 0x21b408f803b045e 0x3f400687a914ae 0x1b600087a10f56)) (q (w 0xec3c88067006d 0x3f402b886d023e 0x43d087ab001a 0x44007879d00da) (w 0x15401d8b2480af 0xee31b87a10f52 0xccc4018903013d 0x2474164855d057e))))) (q (q (q (q (w 0x18dc0fc89e90c66 0x15743cd809c80ab 0x4643cc8aef05be 0xec2fb80550f1e) (w 0x3f400880570c6e 0x3400087a1001e 0xaf2007c79d0ade 0x1e3c1dc8671066e)) (q (w 0x28ca008c52d0a72 0x4641cf8003030e 0x11dc4704003859e 0xd4c0018a3306ce) (w 0x1e1c3bc8119073e 0x7e4102820f0f1e 0x1034226879d038e 0x3c19c800d170a))) (q (q (w 0x1e843d585370f52 0x27d2001c2cf0002 0x12d201dc3ef0556 0x1ea45c2803b0702) (w 0x1eac3ce800f0672 0x1f6c51140038006 0x14201dc52901d6 0xc3cc832100da)) (q (w 0xec3c387ab0a6e 0x1ea40008b850f42 0x1e62001c00d0f3a 0x266c151859b052e) (w 0x1ea45c2840d0006 0xe00783390f3a 0xd601a807b1199 0x2cb425284150965)))) (q (q (q (w 0x3ac01a80fd02be 0x1e1c3ce800d040a 0xc1a1835506ae 0x2cb40b2403b801e) (w 0x1e64028c321126a 0xd5c3c382050076 0x343ce800f0006 0x18cc5cd836a8007)) (q (w 0xa3c30d400f9302 0xcc2f487e90ca2 0x1b341158229019a 0x3ec599814108be) (w 0x7941a48071170e 0xd2019c38d059e 0x2a8408c83470676 0xcc3c3874b0f1e))) (q (q (w 0x14dc001800d0f52 0xce00087a10f56 0xe34019834b0025 0xc0068147059e) (w 0x43d087ab0a6e 0xce06f83e28027 0x12140564035811e 0x7140de842109f2)) (q (w 0x37c077800b011e 0x2cb40af403b83ee 0x4a442380eb00ab 0x8ec38d405783de) (w 0x221c2c6824d0866 0x1b4434b872b044a 0xd2415c88eb0d9e 0xe0401d40678006)))))) (q (q (q (q (q (w 0x1a443580c7123e 0x1e3c09480670ef2 0x6140f28349157a 0x14dc001856f001a) (w 0x1e8400987990f56 0x16f43d7403b8002 0x14a451e8a410fb6 0x2ba455087a90672)) (q (w 0x1e1c02b80eb0f1e 0x1eac00987990076 0x2022009c003001a 0xee0f285091142) (w 0xa9431185b3074d 0x972033c62f0bda 0x13342da8751111a 0x176c23588cb074e))) (q (q (w 0x1b6452862f0bda 0xce405b811b0f1d 0x1e8429488a50126 0x29a42f2810080e3) (w 0x59a03dc6a90d0e 0x7dc019c9df0066 0x282c15c877900d2 0xc1e68787064a)) (q (w 0x1f60068799059e 0x2854090832510e9 0xf3403e80eb03de 0x1ea203ec00d0006) (w 0x13944b6878700e2 0x1e84009807d0f1e 0xc3cc82cf0002 0x4841fe846880e3)))) (q (q (q (w 0xbac37e8a15084a 0x1de43c3878f01d6 0x71c0f681e503b6 0xc1e6800d00e2) (w 0x9cc1d340718026 0x1b442683c30c62 0x2ca033c5db00ce 0x4a40fb815f006a)) (q (w 0x69422784c8806b 0x170c3b1818f0c9e 0x2374432865d0cb6 0x2c1c38086cf15d6) (w 0x1042036c349044a 0x124c5578a650a56 0x1d8c344819080fb 0x6a4045864f0cce))) (q (q (w 0x1fc392816880ff 0x1f400584a505c2 0x354456802b022e 0x106403680c7019a) (w 0x2bec08285770dea 0x124c01a878f0a72 0xf5c3bc82ab00d2 0x1a3438f85f51496)) (q (w 0x14245ae8b070d9e 0x15bc3c381e50692 0xc00680010f42 0x1c403387a9044a) (w 0xd2c479402b8026 0x4c03880670f52 0x1c940af406d8006 0x80c034849312fe))))) (q (q (q (q (w 0x23ac1eb87790556 0x1e3c0ed806d0d9e 0xac1a580eb00ae 0x4c00680670f52) (w 0xc62001c0710006 0x5bc37540138c72 0x26c0df402b8a86 0x28c3f04057832e)) (q (w 0xd5c382878f073e 0x19045c787a9056e 0x43d0821301c6 0x1e1c00680030f4a) (w 0x1e3c595877880db 0x43d081fb0422 0x1c600187a5001a 0x1ea442287c70311))) (q (q (w 0x1c421e8b4b0d76 0x1e943c3806d0f3a 0x2a72038c2cf0006 0xb2401c405780ae) (w 0x73432240398642 0x245c3a78a8e80ff 0x1e72044c2110c6a 0xf2045c7a901c6)) (q (w 0xec457c8a0710b6 0x2baa01ec1290642 0x48402b408f818e 0x78406b405781ce) (w 0x24c036879c8127 0x2d2c3d487870ef2 0x3400187a503f6 0x21dc2fa40938f56)))) (q (q (q (w 0x237c2c0879d09fa 0x23c52c4095891e 0x7841eb86cf108a 0x155c01e879d0572) (w 0x24c3cc80950e0a 0x2d2c3d483570bc2 0xc3d2800d03f6 0xf63c387790f56)) (q (w 0xae41c98b311029 0x1e94071879d0692 0x1e843d585490006 0xf43c781cb0002) (w 0x1e62047c7790f0e 0x1e74109805100da 0x1e3c04787a91042 0xc3d2800d007a))) (q (q (w 0x1de400087a10f56 0x2cb41c08646807b 0x4a436b815f07a2 0x224c02b87990ec6) (w 0x148415c834b00d6 0x237c428879d09fa 0x1ea41038185091e 0x3400187a50a46)) (q (w 0xbac38240518346 0xf43bc87ab00a2 0x14600680030f4a 0x1e3c4108a670f39) (w 0xf429187a900a2 0xc3d2800d0ef2 0xf600087a10f56 0x24644ce84470e09))))))) (q (q (q (q (q (q (w 0x146034849111be 0x1a402883250065 0xc3d2803d0422 0x4640384033801a) (w 0x1eac3cc80330f1e 0x26b2019c0010f42 0x1fc3c78129066a 0x1ea41ab80390f3a)) (q (w 0x1e843c387ab1696 0x84403480330002 0x3400187a5007a 0x16242df803480af) (w 0x1e7403f878f00ae 0x1e1c1ab80330072 0x1ea403484910f42 0x1e9401e82111696))) (q (q (w 0x1eac000800d0006 0x277c54e81668067 0x148405e8a9c806b 0xc94094833502be) (w 0x1a42488051006a 0xc3d2803d0422 0x1ea201ac033001a 0xf41088b4b0e9a)) (q (w 0x1e3c00680030f4a 0x43d087ab006a 0x31c1118a9c8073 0xab44bf872502be) (w 0x1f1c1e885fd0556 0x1dc43b486d70cba 0x1e741a589490726 0x1e3c01c8799144e)))) (q (q (q (w 0x1ea42f08033006a 0x124403482111696 0x43d087ab007a 0xce00187a5001a) (w 0x1c3c3ce82130025 0x3400087a10f32 0x4e01980030f4a 0xe0434c89f71121)) (q (w 0x89457588250d66 0xd24063815302b6 0x343c382130f3a 0x187a01ac0030f4a) (w 0xf3c5b286cf07ea 0x171c2d983810c46 0x123c31a857f135a 0xd240e58035044a))) (q (q (w 0x1e7415c80130bb6 0x1e1c42e878f0426 0xc3d2800d0066 0x20e42ea8970806b) (w 0x31c0ad88250702 0xd240e5822514b2 0xd43a783fb0e4a 0x1e7415c80130002)) (q (w 0xcc42e878f0426 0x343c380030f4a 0x1e9401986350632 0x2243bc40018006) (w 0x1e94019800d0002 0x2c4c50040018006 0x18d4000820715ea 0x3400187a50066))))) (q (q (q (q (w 0xe28685748003 0x1efc2a885930939 0x1e92006c53709b6 0x14bc440401389b6) (w 0xd628281128067 0x178c37489a702e5 0xe63df852f0932 0x1f6c26685130849)) (q (w 0xf628e8a5908fa 0xf2028c201014d 0x171c212403d83ea 0x156403c83c5090e) (w 0x203c00540578c6a 0xff433585631486 0x20dc2598515074e 0x2e6a035ca3b0942))) (q (q (w 0x1d416381a11306 0x1c6098826a80db 0x1d600083770c1d 0xddc4b785d505fd) (w 0x1d203cc00101ee 0x407b85290fb6 0x23e000826480eb 0x17431f843b0909)) (q (w 0x18c090808f0016 0x1bf40f7882d12b2 0x8cc576405d8002 0xaa031c30d0612) (w 0x2a42015c4990a06 0xeda049c8ad0472 0x26e1cf8549167e 0x42ee882d00e1)))) (q (q (q (w 0x27600081d280e3 0x2e6a04fc53f1105 0x12843c9895f008a 0x14743c940458002) (w 0xa6c38e40a38002 0x171432f40a58ef6 0xd4408083d30d9a 0x7c431f40a783ca)) (q (w 0x26bc3c740ad8002 0x2ce0f481d50ef2 0x19602f80650015 0xbf205ac00105f1) (w 0x417d40b78002 0x2f600086b08177 0xc0205fc00105fd 0x407b40c38002))) (q (q (w 0x32e00080e4818b 0x3e2066c00105e9 0x417b40d18002 0x35600082dc81a7) (w 0xb6a06bc00105b1 0x43fa40db8002 0x386000826681bf 0x20b2072c0010ff5)) (q (w 0x443e40e78002 0x3ae000829e81d3 0x24b2076c0010e41 0x42c340ef8002) (w 0x3d600088be81e3 0xd8a07bc00104f1 0x448840f98002 0x416000837c81f7)))))) (q (q (q (q (q (w 0x2012086c0011365 0x445941118002 0x45600089948227 0x241208bc0011341) (w 0x43f9411b8002 0x48e0008806823f 0x26da06cc00101b1 0x401041258002)) (q (w 0x4ae00089e08043 0x181209ac0011025 0x406e41378002 0x4e6000865481bb) (w 0x294a09ec0010df5 0x44ac413f8002 0x51600083748283 0x1da0a8c0011075))) (q (q (w 0x442540778002 0x5560008afe82a7 0x2dba0abc00112c9 0x441741598002) (w 0x11e000804682b7 0x1d4a0aec0010795 0x41f941638002 0x59e0008ac482cb)) (q (w 0x242a050c0010141 0x418e41698002 0x5be000882882d7 0x25720b9c0010881) (w 0x418f41758002 0x5e6000897682ef 0x9ea0bdc00106d1 0x41b041818002)))) (q (q (q (w 0xfe000803e830f 0x92011c0010045 0x428f40258002 0x63e000819e8313) (w 0x3ca0c8c0010635 0x420140f38002 0x64e183862a8003 0x7ec4818a21015d)) (q (w 0xa5412b86ca815f 0x184026821d0486 0x8b40b3404d949a 0x3740c182590666) (w 0x11b40264061827e 0x184005812f081e 0x4073813d08fe 0x609f8515074e))) (q (q (w 0x1b5c1ea808509bd 0x1ec41a7833f0ee2 0x76c3aa853f013e 0x28dc3c785e10c26) (w 0x1363d4879d0f1e 0x18609f84fd0a52 0x13f403080010099 0x1e943d0877d027e)) (q (w 0x2632000c7a50042 0x4f4022404d827a 0x32c4bc804c808b 0x402026c06b1476) (w 0x1343c387a90bc2 0x43cc838d008a 0x63d2879d0f42 0x1160ad81350015))))) (q (q (q (q (w 0x13606580d10015 0x1c4030c0210ef9 0x1ae3d086130002 0x4035809d0f3d) (w 0xfc03087a48003 0x8e411b40018002 0x1ae205800a80c3 0x21bc25f88a70f9d)) (q (w 0x1c611c838d061a 0x141c21681e50aed 0x88403c873f0f0e 0xfd42c7858b043e) (w 0xb0c1ff87790086 0x1b343b8864b0662 0x1f0436187390e46 0x1cac03886bf0d82))) (q (q (w 0x8e40308b450b5a 0x1e2021c38d0a6e 0x1c658e8075137e 0x1c9a021c0430001) (w 0x22242ba85c5116a 0x16bc2d6834d07be 0x8e403081491666 0x1c43c381e5071a)) (q (w 0x10e00085370086 0x181c10e82c104ed 0x4dc5948129074e 0x62425b80fb16be) (w 0x3e40a9817701ae 0x58c00e8029031e 0x5dc0b180f5045a 0x39c021879901ae)))) (q (q (q (w 0x763d4879d0efa 0x2a6400185690dd9 0x254c124400383d6 0x7ac29b82b3069a) (w 0xe441c386a08087 0x17a419e845e80c3 0x1c8c161800280eb 0x1b545d487e90cf6)) (q (w 0x1a841ea86cd0da2 0x7ac29b89a900ea 0x5f402180610086 0x1c43c340038a6e) (w 0x400987a90006 0xc32001c01d0f3a 0x1b0c0af80fd0472 0x1de43b8820300d2))) (q (q (w 0x14dc5cb881f071a 0x21d40cd8178803b 0x63c0b180f5045a 0x743cc80d702ee) (w 0x4a40c4401d81ce 0x24e43f5878f0f32 0x743c3850906a2 0xc3ce80010efa)) (q (w 0x1643788590803b 0x2cec4d3821f115a 0x1cac38180bf0d42 0xce419f85f90d02) (w 0x117c3b887690ed6 0x14dc3e687b104e2 0x10e2f081eb0e76 0x21ec2ba80390e39))))))))) (q (q (q (q (q (q (q (w 0x1f3453e8537121e 0x14dc53881eb0e76 0x23b401a40398bc2 0x1dbc39b87230aea) (w 0x1a9c34280390ed6 0x10c1c9838715be 0x1e6406b81eb0e76 0x29c43c380c515ae)) (q (w 0x25aa01ac5e10a6e 0x14dc0f58035174e 0x743ce80010026 0x3d411640038006) (w 0xd631e8150803b 0x27f451880cf0375 0x1c740ef810f1352 0x1e1c11c800d098a))) (q (q (w 0x43c29b87a9006a 0x101a01ac03f0efa 0x11410c83a7095a 0x5a40b5810d022a) (w 0x1ea4070863d02ca 0x1e6406b80bd02e6 0xfc3be8013006a 0x116201ac0010006)) (q (w 0x202c263832d06b2 0x27f44f287cd04e2 0x178429b81df0a12 0x10e03b80028073) (w 0x27fc01b811d0f95 0x1162f085370f9a 0x1de440d800d0ced 0x7cc08788d70182)))) (q (q (q (w 0x1cc116400d82f6 0x25c4c2816711b2 0x7a43bc82c90182 0x13f45cd844d008a) (w 0x14dc56a8305001a 0x1e3c0bd81f31086 0xe43c380c50cb2 0xc0218013021e)) (q (w 0xa42006c0350002 0x9c4084832d06b2 0x142401c80371016 0x1e640b9878703be) (w 0x178400680770026 0xc1e68537006a 0x2c6a000c7a50002 0x215c04940038a16))) (q (q (w 0x2006c10f0216 0x31401e40358012 0xd601a87a0806f 0x2d201cc04d0e29) (w 0x2f4585403d845a 0x4ec001845e8087 0x5841a8838311a2 0x17841c680350f0e)) (q (w 0x2ec06287868007 0x2ba022c33906a2 0x254405f405982ee 0x18606281a101e6) (w 0x1e62039c0bd0301 0x941c9845b153e 0x1204516878f0ef2 0x1e74000863b0a36))))) (q (q (q (q (w 0x1bcc2704025807e 0x1d6436185fd00c6 0x196408c87710d9a 0x42b789490e8e) (w 0x18e1c685e1006a 0x25415587b50ef1 0x1e1c27e83510ffe 0xdc4ed8705084a)) (q (w 0x178401f879d02de 0x40fd817501ce 0x943d480630f1e 0x1df401f879d006a) (w 0x1fc3c340638f32 0x16400f80450f1e 0x35c01f879d0002 0x943d4806302ee))) (q (q (w 0x1eea00fc0350efa 0x5e438282170102 0x168c01c80ff1056 0x55c0a28151091e) (w 0x64a012c63b0a36 0x1ea41c6878f0472 0x1e641e68329004a 0x401a801f028e)) (q (w 0xc15685ee808b 0x11401b838d02c2 0xf3419480250f52 0x1e6408781470002) (w 0x232001c035003e 0x1a94334897d0036 0x6b4202816d0cc2 0x19fc347864b0356)))) (q (q (q (w 0x1afc36085af0e72 0x8e4326891b1226 0x20ac21284fd089a 0x1904087891709da) (w 0x152407187a90bc2 0x7243cc839f006a 0xc3ce8a670f0e 0x116000848f003e)) (q (w 0x162c2c68017010d 0x1b04395806f0d1e 0x166c11c864d168a 0xf200bc10f0b82) (w 0xf941f380db02f2 0x143a01ec55d058a 0xf9c06d80bb018e 0x5c155855d07ca))) (q (q (w 0x5e02d81c90f52 0x16ac30e837f0ee1 0x1784320801f002e 0xd42a480e30f52) (w 0x299c3c38799073e 0x11410a8779091e 0xc3ce80010f1e 0x8543bc805b0136)) (q (w 0x1e6400f8035008a 0x1e7453387870f1e 0x1e7402880010006 0x182001c0010006) (w 0x208419c87790416 0x1c428e87a9103a 0x19404840178002 0x1410b82c10102)))))) (q (q (q (q (q (w 0x16240ab814502b2 0x18ec28d85a30072 0xd4440e4005891e 0x5c3c380050f52) (w 0x1e743c781470002 0x5e00e80b6800b 0x166c2c68221094d 0x1fa430e85ab0b82)) (q (w 0x19e433b872b0d16 0xf400b80c70036 0x2f4084854902f2 0x1de407187a90bc2) (w 0x1e1c32080f1042a 0xc06b80050086 0xd400f848f0f1e 0x298c2db401d8002))) (q (q (w 0x6a01cc0e907ca 0x31c162827d0436 0x44c08b8135045a 0x7428c89ad0072) (w 0x178405e81090a92 0x8543bc80e30f52 0x35c002864101e2 0x7c247878f0006)) (q (w 0x165200ec001006a 0x16ac2ce8597046a 0x1041fa82a90b16 0x1cac0158855095e) (w 0x19dc5b6831100de 0x3a400d82410cf2 0x2c00b83eb018e 0x35c0ac8179007a)))) (q (q (q (w 0xae07880bd0212 0x4d41f582c50459 0x14644d680390226 0x741c083990056) (w 0x38c3d480bd091e 0x190407882150ef2 0x35c00280430f0e 0x1e3c00f80010006)) (q (w 0x1c1407f4005806a 0x62c0a5401d8b46 0x11e402d82b90156 0x19b40ff86f70ef2) (w 0x1b4c2c0869f0cf6 0x12f42ce84fd0da2 0xf4c29685470a82 0x15bc22f813b0062))) (q (q (w 0xd442f080350002 0x114c22e80a88057 0x142c20e8a950c2a 0x1f1c33685ff0a06) (w 0x1b3436786d30fd2 0x178402d82b90bea 0x12201ec6a706a2 0x25c420b804d0b9a)) (q (w 0x2c40328a5907f2 0x62020c0d702b2 0x1d8c09986d7099e 0x26b4449809705c6) (w 0x1de40ff804109fa 0xe041c88387007a 0xd4439d802b0033 0x1e1c00e87a90bc2))))) (q (q (q (q (w 0x7c01a848f006e 0x14039879d0046 0x1bb2015c0030002 0x167436884350a8a) (w 0xc41e985470a82 0x178401a845f0276 0xd4439d801906a2 0x743c387a90bc2)) (q (w 0x7c01a848f006e 0x14039879d0046 0x601580030002 0x1eaa001c0770f39) (w 0x1600087a1033a 0x39425b83f90999 0x2a9a00cc0e7074e 0x157c0aa401d8132))) (q (q (w 0x4441df83a7084a 0x63200fc8a50c5e 0x1c643a28b510d9a 0x8e1c584db0a72) (w 0x19dc462885701b1 0x14e4011874516a2 0x8e26d81eb021e 0x28c52c87570999)) (q (w 0xe3a015c51d018a 0x2c25889c901aa 0xe244b0400b809a 0x14d4200803a8063) (w 0xde44788c8806b 0x225c301842907d1 0x167c44b403b8b3a 0x14241a8807b0d3a)))) (q (q (q (w 0xb401b8bac807b 0x1d1433b8275005e 0x8e26d85390046 0xb62be89731359) (w 0x542017c0010f55 0x12e400240378c5e 0x11fc0258aa6800b 0x6b404180690032)) (q (w 0xae434787070ef2 0x14e43e186c10556 0x1e3c1c588c90232 0x44400f88a503ca) (w 0x1e843be879d0f0e 0x143d280770472 0xbc3d480370f52 0x5fc3d040058f32))) (q (q (w 0xc3457282d48033 0x194201bc0010472 0x944548822700a6 0x1cf434986c3049a) (w 0x1d0c2d889551552 0x13f45ae8a690cc2 0xe2c3c781ef13b6 0x31447783830712)) (q (w 0x10600082b90472 0x1e3c0f7808f00a9 0x10e06280fd0232 0x72020c1ed0081) (w 0x8b40c3825d15c6 0x17445c815f000e 0x1043bc820300d2 0xc14212844d0086))))))) (q (q (q (q (q (q (w 0x314001899305d6 0x5a003c01902fe 0x1c3be401981aa 0x273c09e800a800f) (w 0x17dc3d084a10bb2 0x49c03e400b805e 0x29a00ec86b0242 0x41a020c3890466)) (q (w 0x17fc2f186870a6a 0x1f1c391859d068a 0xae436786d5113a 0x7945ae83510bea) (w 0x46437340438a12 0x1e3a022c1e50716 0x10c3bc8045003a 0x39c00187870082))) (q (q (w 0x2c25c87a50bee 0xbc00280070efa 0x7cc00740038f4a 0x1e62002c17b018a) (w 0x4dc23240038006 0x66c594821d00fa 0x288455780df0946 0x4b409880a1023e)) (q (w 0x58c0ae80170052 0x39c0bb80ed031e 0x1df42ed80d7007e 0x2b2001c02f0006) (w 0x2b22003c49300ca 0x5d40b7848f0e26 0xa64238400b840e 0x3bc2d484130b82)))) (q (q (q (w 0x171c2d987d30792 0xfc31a808910ba 0x5bc2128555091e 0x644073870d02ea) (w 0xc073800b0e1a 0x175400b4003805e 0x3140518a8b0652 0xe041d2400b94ce)) (q (w 0xc3be400f8b56 0x7f447e80e88007 0x13c056401d935e 0x43c40d814f0ef2) (w 0x291c18b86868053 0x27fc1c184d70062 0x19fc36a810f03d6 0x62018c6810e4e))) (q (q (w 0x5040f889ab12fe 0xc1401480310ef2 0x1ea40f580c50dfa 0x1a040064019803e) (w 0x167430187630d86 0x10c3508535007a 0x1041a88b5d13ca 0x27fc00c87870a12)) (q (w 0x1e3c00f87a90706 0xf340f583290046 0xbc010810f028e 0x1b41f6400d8006) (w 0x1de402782090592 0x314087881b029e 0x19da00cc17b0166 0x443c7801916c2))))) (q (q (q (q (w 0x292002c17b000a 0x7c27e878f0472 0x463ce87a90246 0x8842c68b610e51) (w 0x230423d40198b3e 0x2eb42b989b5089e 0x1b0439587070e46 0x14e400c82d70d76)) (q (w 0x6637c8003021e 0x142400c801d0f1d 0x15a432986df0022 0x1de4064804f0926) (w 0x2cec42b814d029e 0x77c08781471036 0xbc3ce80050f0e 0x1dec3c740118006))) (q (q (w 0x66091801f09fa 0x23d200ec53916c1 0x7401b80270b3e 0x215439380190f52) (w 0x19dc340872b0f82 0x1e7400280110cf2 0x840a3810f001a 0x4c3cc802f0006)) (q (w 0x163d280030042 0x1a72006c0670f51 0x1c740d489f108aa 0x1c243df85050d22) (w 0x7ac4ff84c31632 0x2e401085390212 0x2c7c42b80d90936 0x340f58b3b0a22)))) (q (q (q (w 0xc0108109005e 0x2a6422782b08023 0x1ee44dd89f1032a 0x1a043df86d50e4e) (w 0x14e400886770cfe 0x34001802103d6 0x5c41254011805e 0x298411380150462)) (q (w 0x22c449380fd024a 0x16c0c280d71676 0x5642380070ef2 0x95410f828d0495) (w 0x291c19c833f017e 0x1a6436a8ab311d6 0xae400a867d0cfe 0x211c003877900b6))) (q (q (w 0x61406280110f1e 0x840f580d70606 0x4017800d0006 0x42429c89e4800f) (w 0xd401d86ec8023 0x15a41a880330a12 0x7ac0108103002b 0x53406480148033)) (q (w 0x560f580210032 0x265c1eb84ab1495 0x19e433f87c70daa 0xd445ae8011002a) (w 0xc0c00387870a12 0x34001802103d6 0x840098001005e 0x50a003c0050006)))))) (q (q (q (q (w 0x1340d98017027a 0x3ac023811b0256 0x3606b879d017a 0x1400680070f49) (w 0x160178003028e 0x1982003c0090f41 0x16c40d5874302da 0x192c4aa89090976)) (q (w 0x1afc36087390d1e 0x43c15982ad0c9a 0x1b32000c0010716 0xe2c00083cf0ace) (w 0x18d418c81c70f1e 0xf3401287a906a2 0x1aa000c787028e 0x1f4c2418139023e))) (q (q (w 0x16cc0d881b5035e 0x156422489ad0b8e 0x188a008c6350632 0x171c2d980f70b9e) (w 0x4143a78449135a 0x19da009c63514b2 0x4c0638b1f0ace 0x443c780010716)) (q (w 0x2c0038799004a 0xbc00181470652 0x30a000c3cd000a 0xf6c1ee85c104fa) (w 0x171c2d98039075a 0x29643a78449135a 0x1e31a8319091e 0x1f04554800f0c99)))) (q (q (q (w 0x1c063801b0cee 0x17dc10a87790472 0x1ff4045879d021e 0x1e8431a83190f32) (w 0x15bc01780030002 0x2fa000c0050012 0x16cc2e0827d0502 0x11244a589ad058e)) (q (w 0x18d406b8a590e9e 0x1d3c2244007891e 0xa12004c3f9095a 0x34c3a7862115c6) (w 0x11241de884d019a 0x23fc0168049121a 0x1c026805f0012 0xc640158057042e))) (q (w 0x35c00181470c6a 0x1401780010bb6 0x51c000800d079a 0x2f0006) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h36 h42 h56 h58 h59 h64 h100 h106 h108 h116 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u115 := (R u120 (R u116 (R u100 Z2679 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2685 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2690 100) 116) 120)
  have u84 := (R u120 (R u116 (R u100 Z2692 100) 116) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u20 := (R (R (R Z4031 u60 60) u84 84) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u50 := (R (R (R Z4145 u60 60) u114 114) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2728052 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z813,(R u51 Z1782 51),(R Z3183 u58 58)⟩,⟨(R Z298 u69 69),(R u85 Z1111 85),(R u100 Z2044 100),Z3439⟩,⟨Z515,(R Z1340 u122 122),Z2333,Z3718⟩,⟨Z656,Z1553,(R Z2483 u108 108),Z3940⟩⟩,⟨⟨(R u65 Z67 65),(R u50 (R u20 Z896 20) 50),(R u101 Z1891 101),Z3257⟩,⟨(R Z350 u69 69),(R u85 Z1168 85),(R u121 (R u106 Z2093 106) 121),Z3521⟩,⟨Z539,Z1426,Z2370,Z3760⟩,⟨Z723,Z1573,(R (R Z2777 u53 53) u56 56),(R (R Z4130 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z125 65),Z979,(R u101 Z1936 101),(R u120 Z3310 120)⟩,⟨(R u65 Z440 65),(R u120 Z1218 120),(R Z2191 u59 59),Z3578⟩,⟨Z559,Z1506,Z2394,Z3817⟩,⟨Z773,Z1596,(R u120 Z2909 120),Z773⟩⟩,⟨⟨(R u100 Z176 100),(R u21 Z1077 21),(R u101 Z1986 101),Z3347⟩,⟨Z491,(R u121 Z1277 121),(R (R (R Z2249 u36 36) u42 42) u60 60),Z3642⟩,⟨(R Z614 u108 108),Z1532,Z2425,Z3878⟩,⟨Z791,Z1643,(R u57 Z3106 57),Z791⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z817,(R u100 Z1796 100),(R Z3205 u122 122)⟩,⟨Z309,(R u21 Z1131 21),(R u120 (R u100 Z2049 100) 120),Z3458⟩,⟨Z519,(R (R Z1364 u28 28) u59 59),Z2345,Z3724⟩,⟨Z684,Z1558,(R Z2487 u108 108),Z3965⟩⟩,⟨⟨(R u65 Z71 65),(R u50 Z901 50),(R u37 Z1906 37),Z3261⟩,⟨Z378,Z1180,(R u121 Z2106 121),Z3528⟩,⟨Z544,(R (R Z1445 u84 84) u124 124),(R u106 Z2374 106),Z3775⟩,⟨Z746,Z1580,(R (R Z2804 u114 114) u117 117),(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z129 65),(R u20 Z1001 20),(R u101 Z1941 101),Z3319⟩,⟨Z460,(R u120 Z1228 120),(R Z2196 u59 59),Z3611⟩,⟨Z574,Z1512,Z2401,Z3830⟩,⟨Z778,Z1600,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z778⟩⟩,⟨⟨(R u100 Z185 100),(R u21 Z1083 21),(R u101 Z1997 101),Z3384⟩,⟨Z497,Z1294,(R u37 Z2294 37),Z3661⟩,⟨Z618,Z1538,Z2429,Z3882⟩,⟨Z795,Z1650,(R u57 Z3118 57),Z795⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z821,(R (R Z1817 u97 97) u115 115),(R Z3210 u122 122)⟩,⟨Z332,(R u21 Z1144 21),(R u100 Z2055 100),Z3467⟩,⟨Z524,Z1388,Z2358,Z3732⟩,⟨Z695,Z1562,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3980⟩⟩,⟨⟨(R u1 Z101 1),Z936,(R u37 Z1910 37),Z3293⟩,⟨Z403,Z1190,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3566⟩,⟨Z548,(R u85 Z1475 85),Z2385,Z3783⟩,⟨Z756,Z1585,(R (R Z2830 u53 53) u56 56),Z756⟩⟩,⟨⟨Z146,(R (R (R u20 Z1014 20) u28 28) u52 52),(R u37 Z1960 37),Z3325⟩,⟨Z471,(R u57 Z1242 57),(R Z2218 u108 108),Z3616⟩,⟨(R Z591 u28 28),Z1516,Z2413,Z3854⟩,⟨Z782,(R (R Z1628 u28 28) u64 64),(R u121 Z2940 121),Z782⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1103 85),Z2009,Z3417⟩,⟨(R u106 Z501 106),(R Z1313 u58 58),(R u101 Z2310 101),Z3668⟩,⟨Z631,Z1542,Z2448,Z3886⟩,⟨Z805,Z1657,(R u121 Z3138 121),Z805⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z825,(R u37 Z1875 37),(R (R Z3234 u59 59) u64 64)⟩,⟨Z336,(R u85 Z1158 85),(R u57 Z2076 57),Z3512⟩,⟨Z531,Z1392,(R u106 Z2366 106),Z3746⟩,⟨Z705,Z1569,(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z115 65),(R u51 (R u20 Z945 20) 51),(R u101 Z1932 101),Z3300⟩,⟨(R u1 Z411 1),(R u20 Z1199 20),Z2170,Z3572⟩,⟨Z555,Z1500,Z2389,Z3789⟩,⟨Z765,Z1589,Z2852,Z765⟩⟩,⟨⟨(R u20 Z155 20),(R u85 Z1062 85),(R u37 Z1970 37),Z3333⟩,⟨(R Z484 u42 42),(R u121 Z1265 121),Z2222,Z3620⟩,⟨Z602,Z1520,Z2418,Z3873⟩,⟨Z786,Z1635,(R u121 Z3037 121),Z786⟩⟩,⟨⟨Z291,(R u85 Z1107 85),(R (R Z2032 u36 36) u56 56),Z3433⟩,⟨(R u106 Z505 106),(R Z1336 u122 122),(R u101 Z2317 101),Z3691⟩,⟨Z645,Z1546,(R Z2460 u64 64),(R (R Z3915 u60 60) u124 124)⟩,⟨Z809,(R u106 (R u100 Z1749 100) 106),Z3178,Z809⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z814,(R u51 Z1784 51),(R (R Z3184 u58 58) u64 64)⟩,⟨Z300,(R u85 Z1112 85),(R u120 Z2045 120),Z3445⟩,⟨Z516,Z1341,Z2339,Z3719⟩,⟨(R Z668 u69 69),Z1554,(R Z2484 u108 108),Z3944⟩⟩,⟨⟨(R u65 Z68 65),(R u20 Z897 20),(R u101 Z1895 101),Z3258⟩,⟨(R Z352 u69 69),(R u85 Z1169 85),(R u121 (R u106 Z2096 106) 121),Z3522⟩,⟨Z541,Z1432,Z2371,Z3762⟩,⟨Z724,Z1574,(R u120 Z2793 120),Z4132⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z984 u81 81) u84 84) u115 115),(R u101 Z1938 101),(R Z3313 u124 124)⟩,⟨(R u65 Z441 65),Z1222,(R Z2193 u59 59),Z3579⟩,⟨Z560,Z1507,Z2395,Z3820⟩,⟨Z774,Z1597,(R u57 Z2924 57),Z774⟩⟩,⟨⟨Z178,(R u21 Z1078 21),(R u101 Z1987 101),Z3375⟩,⟨(R u106 Z492 106),(R u121 Z1280 121),Z2276,Z3644⟩,⟨(R Z615 u108 108),Z1533,Z2426,Z3879⟩,⟨Z792,Z1644,(R u57 Z3111 57),Z792⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z818,(R u100 Z1798 100),(R Z3206 u122 122)⟩,⟨Z318,(R u21 Z1133 21),(R u100 Z2050 100),Z3460⟩,⟨Z520,(R (R Z1365 u28 28) u59 59),Z2349,Z3725⟩,⟨Z689,Z1559,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3971⟩⟩,⟨⟨Z88,(R u50 Z903 50),(R u37 Z1907 37),Z3262⟩,⟨Z379,Z1182,(R u121 Z2109 121),Z3545⟩,⟨Z545,(R (R Z1446 u84 84) u124 124),Z2379,Z3776⟩,⟨Z747,Z1582,Z2806,(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z130 65),(R (R u20 Z1010 20) u28 28),Z1957,Z3321⟩,⟨Z462,(R Z1229 u84 84),Z2214,Z3613⟩,⟨(R Z586 u28 28),Z1513,Z2409,Z3835⟩,⟨Z779,Z1603,(R u121 Z2935 121),Z779⟩⟩,⟨⟨Z247,(R u21 Z1085 21),(R u101 Z1998 101),Z3390⟩,⟨(R u106 Z498 106),(R (R Z1310 u28 28) u58 58),Z2299,Z3663⟩,⟨Z619,Z1539,Z2430,Z3883⟩,⟨Z796,Z1654,(R u57 Z3124 57),Z796⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z822,(R u116 (R u100 Z1847 100) 116),Z3211⟩,⟨Z333,(R u21 Z1145 21),(R u120 (R u100 Z2056 100) 120),Z3508⟩,⟨Z528,Z1389,Z2359,Z3733⟩,⟨Z697,Z1563,(R u51 Z2613 51),(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z102 1),(R u20 Z941 20),(R u37 Z1911 37),Z3294⟩,⟨Z404,(R u20 Z1193 20),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3568⟩,⟨Z550,(R u85 Z1481 85),Z2386,Z3784⟩,⟨Z757,Z1586,(R u120 Z2840 120),Z757⟩⟩,⟨⟨(R u20 Z147 20),(R (R (R u20 Z1015 20) u28 28) u52 52),(R u37 Z1961 37),Z3327⟩,⟨Z473,(R u57 Z1245 57),(R Z2219 u108 108),Z3617⟩,⟨Z592,Z1517,Z2415,Z3861⟩,⟨Z783,(R (R Z1629 u28 28) u64 64),(R u121 Z2941 121),Z783⟩⟩,⟨⟨Z284,(R u85 Z1104 85),Z2011,Z3424⟩,⟨Z502,(R (R Z1314 u28 28) u58 58),(R u101 Z2311 101),Z3670⟩,⟨(R Z639 u5 5),Z1543,Z2457,Z3896⟩,⟨Z806,Z1658,(R u121 Z3143 121),Z806⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z826,(R u37 Z1879 37),(R (R Z3236 u59 59) u64 64)⟩,⟨Z344,(R u85 Z1159 85),(R u57 Z2080 57),Z3515⟩,⟨Z532,Z1393,(R u106 Z2367 106),Z3756⟩,⟨Z713,Z1570,Z2753,Z4064⟩⟩,⟨⟨(R u65 Z116 65),(R u51 (R u20 Z946 20) 51),(R u101 Z1933 101),(R u120 Z3304 120)⟩,⟨(R u1 Z415 1),(R Z1206 u56 56),Z2175,Z3574⟩,⟨Z556,Z1501,Z2390,Z3791⟩,⟨Z770,Z1591,(R u120 (R u116 Z2890 116) 120),Z770⟩⟩,⟨⟨(R u20 Z158 20),(R u85 Z1066 85),(R u37 Z1972 37),Z3337⟩,⟨Z486,(R u121 Z1268 121),Z2230,Z3635⟩,⟨Z603,Z1527,Z2420,Z3874⟩,⟨Z787,Z1638,(R u121 Z3038 121),Z787⟩⟩,⟨⟨Z292,(R u85 Z1108 85),(R (R Z2034 u36 36) u56 56),Z3434⟩,⟨Z506,(R Z1337 u122 122),Z2325,Z3696⟩,⟨Z647,Z1548,(R Z2461 u64 64),Z3918⟩,⟨Z810,(R u100 Z1751 100),(R (R Z3179 u58 58) u64 64),Z810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z815,(R u51 Z1785 51),Z3200⟩,⟨Z305,Z1128,(R u120 Z2047 120),Z3447⟩,⟨Z517,Z1358,Z2343,Z3721⟩,⟨Z671,Z1556,Z2485,Z3952⟩⟩,⟨⟨(R u65 Z69 65),(R u50 (R u20 Z898 20) 50),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3259⟩,⟨Z371,(R u85 Z1170 85),(R u121 (R u106 Z2100 106) 121),Z3524⟩,⟨Z542,(R (R Z1442 u84 84) u124 124),(R u106 Z2372 106),Z3763⟩,⟨Z736,Z1577,(R u120 Z2794 120),(R (R Z4138 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z985 u81 81) u84 84) u115 115),(R u101 Z1939 101),Z3317⟩,⟨Z455,(R u120 Z1223 120),(R Z2194 u59 59),Z3608⟩,⟨Z564,Z1510,Z2398,Z3823⟩,⟨Z775,Z1598,(R u57 Z2925 57),Z775⟩⟩,⟨⟨(R u100 Z180 100),(R u21 Z1080 21),(R u101 Z1995 101),Z3378⟩,⟨(R u106 Z495 106),(R Z1282 u81 81),(R u37 Z2278 37),Z3649⟩,⟨(R Z616 u108 108),Z1536,Z2427,Z3880⟩,⟨Z793,Z1646,(R u57 Z3112 57),Z793⟩⟩⟩,⟨⟨⟨Z35,Z819,(R u100 Z1800 100),(R Z3207 u122 122)⟩,⟨(R Z323 u5 5),(R u21 Z1140 21),(R u120 Z2053 120),Z3462⟩,⟨Z521,(R (R Z1366 u28 28) u59 59),(R Z2354 u42 42),Z3727⟩,⟨Z690,Z1560,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3972⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z932 u81 81) u84 84) u114 114),(R u37 Z1908 37),Z3263⟩,⟨Z401,(R u20 Z1187 20),(R u106 Z2161 106),Z3563⟩,⟨Z546,(R u21 Z1449 21),Z2382,Z3778⟩,⟨Z749,Z1583,(R u51 Z2823 51),Z749⟩⟩,⟨⟨Z139,(R (R (R u20 Z1011 20) u28 28) u52 52),Z1958,Z3322⟩,⟨Z465,Z1235,Z2215,Z3614⟩,⟨(R Z588 u28 28),Z1514,Z2411,Z3840⟩,⟨Z780,Z1606,(R u121 Z2937 121),Z780⟩⟩,⟨⟨Z258,(R u21 Z1086 21),(R u101 Z1999 101),Z3395⟩,⟨Z499,(R (R Z1311 u28 28) u58 58),(R u101 Z2304 101),Z3665⟩,⟨Z621,Z1540,Z2432,Z3884⟩,⟨Z797,Z1655,(R u121 Z3132 121),Z797⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z823,(R u116 (R u100 Z1860 100) 116),(R (R Z3232 u59 59) u64 64)⟩,⟨Z334,(R u85 Z1156 85),(R u120 Z2057 120),Z3509⟩,⟨Z529,Z1390,(R u106 Z2361 106),Z3735⟩,⟨Z698,Z1565,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z4055⟩⟩,⟨⟨(R u1 Z103 1),(R u51 (R u20 Z943 20) 51),(R u37 Z1913 37),(R u120 Z3298 120)⟩,⟨Z405,(R u20 Z1194 20),(R (R u106 Z2168 106) u122 122),Z3569⟩,⟨Z551,(R u85 Z1487 85),Z2387,Z3786⟩,⟨Z758,Z1587,(R u120 Z2841 120),Z758⟩⟩,⟨⟨(R u20 Z149 20),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1962 37),Z3328⟩,⟨Z476,(R u57 Z1248 57),(R Z2220 u108 108),Z3618⟩,⟨Z596,Z1518,Z2416,Z3866⟩,⟨Z784,(R (R Z1631 u28 28) u64 64),(R u121 Z2944 121),Z784⟩⟩,⟨⟨Z287,(R u85 Z1105 85),Z2020,Z3427⟩,⟨(R u106 Z503 106),Z1326,(R u101 Z2313 101),Z3689⟩,⟨(R Z643 u5 5),Z1544,(R Z2458 u64 64),Z3897⟩,⟨Z807,Z1712,(R u121 Z3144 121),Z807⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z827,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3237 u59 59)⟩,⟨(R Z348 u69 69),(R u85 Z1166 85),(R u57 Z2083 57),Z3517⟩,⟨Z533,Z1421,(R u106 Z2368 106),Z3758⟩,⟨Z719,Z1571,(R u50 Z2770 50),(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z117 65),(R u51 Z954 51),(R u101 Z1934 101),(R u120 Z3305 120)⟩,⟨(R u65 Z434 65),Z1216,Z2177,Z3575⟩,⟨Z557,Z1503,Z2391,Z3792⟩,⟨Z771,Z1592,(R u120 (R u116 Z2896 116) 120),Z771⟩⟩,⟨⟨Z172,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1974 37),Z3339⟩,⟨Z488,(R u121 Z1271 121),(R (R (R Z2244 u36 36) u42 42) u60 60),Z3639⟩,⟨Z612,Z1529,Z2421,Z3875⟩,⟨Z789,Z1640,(R u121 Z3041 121),Z789⟩⟩,⟨⟨Z293,(R u85 Z1109 85),(R u100 Z2042 100),Z3436⟩,⟨Z512,(R Z1338 u122 122),Z2329,Z3703⟩,⟨Z648,Z1550,Z2476,(R (R Z3937 u60 60) u124 124)⟩,⟨Z811,(R u106 (R u100 Z1753 100) 106),(R (R Z3180 u58 58) u64 64),Z811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z816,(R (R Z1787 u33 33) u36 36),Z3204⟩,⟨Z308,(R u21 Z1130 21),(R u100 Z2048 100),Z3456⟩,⟨Z518,(R (R Z1363 u28 28) u59 59),Z2344,Z3722⟩,⟨Z681,Z1557,(R Z2486 u108 108),(R (R Z3958 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z70 65),(R u50 (R u20 Z899 20) 50),Z1905,Z3260⟩,⟨Z372,(R u85 Z1171 85),(R u121 Z2102 121),Z3525⟩,⟨Z543,(R (R Z1444 u84 84) u124 124),(R u106 Z2373 106),Z3764⟩,⟨Z737,Z1579,(R u120 Z2795 120),Z4140⟩⟩,⟨⟨(R u65 Z128 65),(R u20 Z990 20),(R u101 Z1940 101),Z3318⟩,⟨Z459,(R u120 Z1224 120),(R Z2195 u59 59),Z3610⟩,⟨Z565,Z1511,Z2399,Z3825⟩,⟨Z777,Z1599,(R u57 Z2928 57),Z777⟩⟩,⟨⟨(R u100 Z182 100),(R u21 Z1081 21),(R u101 Z1996 101),Z3380⟩,⟨Z496,Z1288,(R u37 Z2287 37),Z3651⟩,⟨(R Z617 u108 108),Z1537,Z2428,Z3881⟩,⟨Z794,Z1649,(R u57 Z3117 57),Z794⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z820,Z1809,(R Z3209 u122 122)⟩,⟨Z331,(R u21 Z1142 21),(R u120 (R u100 Z2054 100) 120),Z3465⟩,⟨Z522,(R Z1367 u59 59),(R u106 Z2356 106),Z3730⟩,⟨Z694,Z1561,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),(R (R Z3978 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z933 u81 81) u84 84) u114 114),(R u37 Z1909 37),(R u120 Z3292 120)⟩,⟨Z402,(R u20 Z1188 20),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3564⟩,⟨Z547,(R u21 Z1452 21),Z2383,Z3780⟩,⟨Z753,Z1584,(R u51 Z2824 51),Z753⟩⟩,⟨⟨Z141,(R (R (R u20 Z1013 20) u28 28) u52 52),(R u37 Z1959 37),Z3323⟩,⟨Z470,(R u57 Z1239 57),(R Z2217 u108 108),Z3615⟩,⟨(R Z590 u28 28),Z1515,Z2412,Z3841⟩,⟨Z781,(R Z1627 u28 28),(R u121 Z2938 121),Z781⟩⟩,⟨⟨Z261,Z1102,(R u101 Z2000 101),Z3412⟩,⟨(R u106 Z500 106),(R (R Z1312 u28 28) u58 58),(R u101 Z2307 101),Z3666⟩,⟨Z622,Z1541,Z2435,Z3885⟩,⟨Z804,Z1656,(R u121 Z3137 121),Z804⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z824,(R (R u100 Z1866 100) u108 108),(R (R Z3233 u59 59) u64 64)⟩,⟨Z335,(R u85 Z1157 85),Z2064,Z3510⟩,⟨Z530,Z1391,(R u106 Z2362 106),Z3739⟩,⟨Z704,Z1566,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z4056⟩⟩,⟨⟨Z113,(R u20 Z944 20),(R u37 Z1915 37),(R u120 Z3299 120)⟩,⟨(R u1 Z408 1),Z1196,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3570⟩,⟨Z554,Z1496,Z2388,Z3787⟩,⟨Z761,Z1588,(R u120 Z2842 120),Z761⟩⟩,⟨⟨Z152,(R u85 Z1060 85),(R u37 Z1969 37),Z3331⟩,⟨(R Z481 u42 42),(R u57 Z1251 57),(R Z2221 u108 108),Z3619⟩,⟨Z599,Z1519,Z2417,Z3868⟩,⟨Z785,(R (R Z1632 u28 28) u64 64),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z785⟩⟩,⟨⟨Z288,(R u85 Z1106 85),Z2026,Z3432⟩,⟨(R u106 Z504 106),Z1328,(R u101 Z2316 101),Z3690⟩,⟨(R Z644 u5 5),Z1545,(R Z2459 u64 64),Z3909⟩,⟨Z808,(R (R (R Z1734 u33 33) u36 36) u42 42),Z3158,Z808⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z883,(R u101 Z1889 101),Z3247⟩,⟨(R Z349 u69 69),(R u85 Z1167 85),(R (R Z2086 u33 33) u42 42),Z3519⟩,⟨Z534,Z1423,Z2369,Z3759⟩,⟨Z720,Z1572,(R u50 Z2771 50),Z4124⟩⟩,⟨⟨(R u65 Z118 65),(R u51 Z956 51),(R u101 Z1935 101),Z3306⟩,⟨(R u65 Z437 65),(R u120 Z1217 120),Z2179,Z3577⟩,⟨Z558,Z1504,Z2392,Z3810⟩,⟨Z772,Z1595,(R u120 (R u116 Z2903 116) 120),Z772⟩⟩,⟨⟨(R u100 Z174 100),Z1076,(R u101 Z1985 101),Z3341⟩,⟨(R u106 Z489 106),(R u121 Z1274 121),(R (R (R Z2247 u36 36) u42 42) u60 60),Z3641⟩,⟨(R Z613 u108 108),Z1530,Z2424,Z3876⟩,⟨Z790,Z1642,Z3105,Z790⟩⟩,⟨⟨(R Z295 u69 69),(R u85 Z1110 85),(R u120 (R u100 Z2043 100) 120),Z3437⟩,⟨Z513,(R Z1339 u122 122),Z2332,Z3716⟩,⟨Z651,Z1551,(R Z2482 u108 108),Z3939⟩,⟨Z812,Z1765,(R (R Z3181 u58 58) u64 64),Z812⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
