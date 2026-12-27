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
private def s2536816 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139647641436176) (lf 155653) (lf 155653)) (lf 35736342732817) (lf 1441187619047702576) (lf 127558852591782)) (node (node (lf 92919001325701) (lf 14362001443) (lf 92919001325701) (lf 92919001325701)) (lf 6715398561535624495238) (lf 1794253) (lf 8255135803)) (node (node (lf 702645114753925252) (lf 15033172035) (lf 702645114753925252) (lf 702645114753925252)) (lf 11879702695) (lf 1712273) (lf 3211559)) (node (lf 102815008792731) (lf 4228341787) (lf 69825498701903) (lf 3178841))) (node (node (node (lf 872488965) (lf 15771828248) (lf 872488965) (lf 872488965)) (lf 88521223381137) (lf 9445602264933595545760) (lf 1941613)) (node (node (lf 95118293082253) (lf 11274715176) (lf 95118293082253) (lf 95118293082253)) (lf 101716705222823) (lf 7315496973) (lf 140754602934462)) (node (node (lf 47832446984199) (lf 15772336214) (lf 47832446984199) (lf 47832446984199)) (lf 11879702697) (lf 12617996333166656897094) (lf 3375413)) (node (lf 51129237020685) (lf 68723839311901) (lf 140202833862815) (lf 3424613))) (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (lf 417827) (lf 13758931077) (lf 17114718383)) (node (node (lf 927837191354310790) (lf 1597492) (lf 927837191354310790) (lf 927837191354310790)) (lf 1532077) (lf 6375989319) (lf 3350935)) (node (node (lf 118208171532423) (lf 15772467302) (lf 118208171532423) (lf 118208171532423)) (lf 3557187603) (lf 1549291054346977304) (lf 3350935)) (node (lf 86441664369572614550798358) (lf 35738356146207) (lf 53332555800609) (lf 3359091))) (node (node (node (lf 7305658333200028598407) (lf 10604077086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 30239724216359) (lf 15637995717) (lf 1007715)) (node (node (lf 84672462880915) (lf 126456051843126) (lf 84672462880915) (lf 84672462880915)) (lf 15906250925) (lf 1513262256791076940) (lf 3277079)) (node (lf 10330573015638421438472) (lf 101717107859607) (lf 68725718491165) (lf 3195211)) (node (lf 8191210140627843104910) (lf 106115691372703) (lf 13134568226422340206660) (lf 3408255)))) (node (node (node (node (lf 9518817198302440767492) (lf 10939990040) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53328528744465) (lf 1441187618913386528) (lf 57731273498665)) (node (node (lf 10268844169) (lf 819235) (lf 10268844169) (lf 10268844169)) (lf 26940786663461) (lf 1925327) (lf 1711436586065559612)) (node (node (lf 47830433718291) (lf 15435874371) (lf 47830433718291) (lf 47830433718291)) (lf 12819226767) (lf 6107586579) (lf 3408169)) (node (lf 102815008776339) (lf 12685107355) (lf 69825364451359) (lf 3178845))) (node (node (node (lf 2483200005) (lf 86871887822876) (lf 2483200005) (lf 2483200005)) (lf 123705863938193) (lf 1597507) (lf 15906480301)) (node (node (lf 918828891648401540) (lf 13087604776) (lf 918828891648401540) (lf 918828891648401540)) (lf 101716168319113) (lf 14832738501) (lf 17249067201)) (node (node (lf 100615582834835) (lf 15033204832) (lf 100615582834835) (lf 100615582834835)) (lf 106114751766697) (lf 12617996332616565440534) (lf 3506485)) (node (lf 121506572230805) (lf 106115557073053) (lf 140202699579599) (lf 3408231))) (node (node (node (lf 4764917767) (lf 10603487262) (lf 4764917767) (lf 4764917767)) (lf 1351717) (lf 56630687883271) (lf 17248936145)) (node (node (lf 82209907429036952849072140) (lf 15435874356) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1532067) (lf 14966989007) (lf 3547567)) (node (node (lf 7895918115861830975622) (lf 983147) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 33538661720085) (lf 6241869907) (lf 3473729)) (node (lf 105014166282395) (lf 69823216705591) (lf 12986944728738600452128) (lf 3252619))) (node (node (node (lf 13745036271621) (lf 139648580960286) (lf 13745036271621) (lf 13745036271621)) (lf 56627600613383) (lf 127557309087940) (lf 811059)) (node (node (lf 15944596496389) (lf 12885450816) (lf 15944596496389) (lf 15944596496389)) (lf 12684992653) (lf 14027448465) (lf 3473689)) (node (lf 101715631349897) (lf 104465954168982) (lf 14832853149) (lf 3342667)) (node (lf 18144022470681) (lf 140200686117023) (lf 13134568226422339960868) (lf 83572547584016)))) (node (node (node (node (lf 1597573) (lf 105563317338136) (lf 1597573) (lf 1597573)) (lf 88521357631633) (lf 106115691323553) (lf 15638257833)) (node (node (lf 1155085) (lf 1925155) (lf 1155085) (lf 1155085)) (lf 57727649128457) (lf 1679437) (lf 1720444884832075870)) (node (node (lf 30238247673863) (lf 1597560) (lf 30238247673863) (lf 30238247673863)) (lf 35737416622121) (lf 1613973) (lf 3162411)) (node (lf 981871590655615122) (lf 35738222026805) (lf 123710025195735) (lf 3375457))) (node (node (node (lf 11074084997) (lf 10469408796) (lf 11074084997) (lf 11074084997)) (lf 123708011454617) (lf 811075) (lf 69826438291503)) (node (node (lf 43432789794823) (lf 126455112319016) (lf 43432789794823) (lf 43432789794823)) (lf 8560081976655523119240) (lf 14832738445) (lf 3162371)) (node (node (lf 118208171548823) (lf 15033401440) (lf 118208171548823) (lf 118208171548823)) (lf 12953460909) (lf 14899929238) (lf 3424567)) (node (lf 8117414157133615939732) (lf 105565801250972) (lf 9371954918371161194702) (lf 3178861))) (node (node (node (lf 11208302727) (lf 100066161770526) (lf 11208302727) (lf 11208302727)) (lf 55528894341157) (lf 15503843527) (lf 17248886961)) (node (node (lf 7674638256168252850316) (lf 1015860) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094042157) (lf 13893165199) (lf 3293453)) (node (node (lf 1253401) (lf 17046683755) (lf 1253401) (lf 1253401)) (lf 11363464594523139899412) (lf 14832853147) (lf 3178821)) (node (lf 105014166282383) (lf 69823216672799) (lf 123710025113761) (lf 3375485))) (node (node (node (lf 84122371432583) (lf 1335348) (lf 84122371432583) (lf 84122371432583)) (lf 88859811084653856798556166) (lf 127557309087880) (lf 991336)) (node (node (lf 10182728842672787832836) (lf 12885721152) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1433647) (lf 15101206733) (lf 3391773)) (node (lf 828750302635278472) (lf 106115288719513) (lf 14832738461) (lf 3227987)) (node (lf 18144022437905) (lf 105015642808479) (lf 61029808136231) (lf 10939924496)))) (node (node (node (node (lf 1335443) (lf 123155503644696) (lf 1335443) (lf 1335443)) (lf 106113677910169) (lf 141300197728441) (lf 909419)) (node (node (lf 9887797121270329483268) (lf 1015843) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10920940892388331929608) (lf 5436448781) (lf 141304358756543)) (node (node (lf 47832446984211) (lf 17047249022) (lf 47832446984211) (lf 47832446984211)) (lf 35737416605713) (lf 48934106587159) (lf 3309867)) (node (lf 1286173) (lf 35738221977645) (lf 140202833862871) (lf 3514795))) (node (node (node (lf 13221601413) (lf 13087506460) (lf 13221601413) (lf 13221601413)) (lf 8265006124671624773776) (lf 1459208065340948484) (lf 17114718439)) (node (node (lf 113810124955783) (lf 139649252048936) (lf 113810124955783) (lf 113810124955783)) (lf 385069) (lf 5436465223) (lf 3252619)) (node (node (lf 100615985488019) (lf 1925220) (lf 100615985488019) (lf 100615985488019)) (lf 12953460881) (lf 66526963769431) (lf 3522875)) (node (lf 1302559) (lf 69823350956091) (lf 1843297) (lf 3285391))) (node (node (node (lf 13355835527) (lf 117658348077086) (lf 13355835527) (lf 13355835527)) (lf 774711505958748292) (lf 15503777927) (lf 1071986469257216176)) (node (node (lf 1543675923) (lf 13087719478) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 8781650092566125265038) (lf 3195157)) (node (node (lf 84628054144109948558278664) (lf 17046683772) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1396149973036711958) (lf 68725987057755) (lf 3342661)) (node (lf 122606218043535) (lf 106115691405495) (lf 1153045214564843680) (lf 3506557))) (node (node (node (lf 11342520455) (lf 12886237248) (lf 11342520455) (lf 11342520455)) (lf 127005875314855) (lf 745551) (lf 8523849851)) (node (node (lf 86321931657349) (lf 12885917760) (lf 86321931657349) (lf 86321931657349)) (lf 4228243495) (lf 123709085556881) (lf 3408159)) (node (lf 32437673631771) (lf 101717040758936) (lf 69825498701915) (lf 3424599)) (node (lf 53328528793617) (lf 9371810785588751483038) (lf 13208364209366475784230) (lf 13087408144))))) (node (node (node (node (node (lf 286725) (lf 85772107743256) (lf 286725) (lf 286725)) (lf 53328528777233) (lf 1441187619047702560) (lf 1071984270166769830)) (node (node (lf 10268778629) (lf 14362632278) (lf 10268778629) (lf 10268778629)) (lf 8486285992611741450374) (lf 1925325) (lf 68726792364093)) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 15101206673) (lf 3227943)) (node (lf 120407194837147) (lf 8254906427) (lf 69825498701855) (lf 3211609))) (node (node (node (lf 1409359877) (lf 10201530392) (lf 1409359877) (lf 1409359877)) (lf 106113677893785) (lf 9445602264933595480224) (lf 68726792429645)) (node (node (lf 112710479126669) (lf 100066832859176) (lf 112710479126669) (lf 112710479126669)) (lf 97318121824393) (lf 14027432133) (lf 1153061708313116862)) (node (node (lf 84022336846697872777953286) (lf 14362280022) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751783057) (lf 12617996333166656897046) (lf 3391797)) (node (lf 85837127663781805736280084) (lf 68723570810925) (lf 140202699612375) (lf 3457381))) (node (node (node (lf 2617319431) (lf 10469965852) (lf 2617319431) (lf 2617319431)) (lf 811043) (lf 1630279) (lf 140203773452495)) (node (node (lf 26939175837705) (lf 14362001460) (lf 26939175837705) (lf 26939175837705)) (lf 1925293) (lf 7449731143) (lf 3416479)) (node (node (lf 118209782210711) (lf 15436021862) (lf 118209782210711) (lf 118209782210711)) (lf 3959873587) (lf 1549304248486510616) (lf 3375425)) (node (lf 86441664369572614550798350) (lf 69823350956079) (lf 12986944728738600517712) (lf 3391859))) (node (node (node (lf 1122313) (lf 15771877406) (lf 1122313) (lf 1122313)) (lf 56628003282983) (lf 13356277897) (lf 1007699)) (node (node (lf 1220629) (lf 12214796342) (lf 1220629) (lf 1220629)) (lf 12684992677) (lf 1513254010252525584) (lf 3375385)) (node (lf 88520954929301) (lf 105015642742935) (lf 12839366271999406604316) (lf 3244363)) (node (lf 8191210140627843072142) (lf 140200686117047) (lf 13134568226422340206628) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 92369177608216) (lf 1106053) (lf 1106053)) (lf 53330676293657) (lf 106115691421881) (lf 66527500754985)) (node (node (lf 11342585993) (lf 1335396) (lf 11342585993) (lf 11342585993)) (lf 57727112241189) (lf 1794243) (lf 14020088513050138345532)) (node (node (lf 17044108140551) (lf 15436636262) (lf 17044108140551) (lf 17044108140551)) (lf 16040583343) (lf 12470404365078690807826) (lf 3424553)) (node (lf 120407194820755) (lf 12819325083) (lf 69825364418639) (lf 3244381))) (node (node (node (lf 4630683653) (lf 10469269532) (lf 4630683653) (lf 4630683653)) (lf 123708011454621) (lf 565315) (lf 130307833036972)) (node (node (lf 918828892453707908) (lf 117659019165736) (lf 918828892453707908) (lf 918828892453707908)) (lf 128105521160357) (lf 15906480325) (lf 141304358772929)) (node (node (lf 118207768879251) (lf 126458870415456) (lf 118207768879251) (lf 118207768879251)) (lf 97318390276241) (lf 122609976533143) (lf 3522869)) (node (lf 103914386186381) (lf 105565801365676) (lf 122609976598687) (lf 3424615))) (node (node (node (lf 4765048839) (lf 10940039198) (lf 4765048839) (lf 4765048839)) (lf 29140078370853) (lf 12027664488512300269574) (lf 17248936113)) (node (node (lf 6493974569610265067656) (lf 876596) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1053944579064430754) (lf 16040730831) (lf 3383707)) (node (node (lf 7896026205551489900690) (lf 1925240) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1387141674136125476) (lf 6107586587) (lf 3506497)) (node (lf 88521357582479) (lf 69823216705567) (lf 12986944728738332016672) (lf 3449251))) (node (node (node (lf 22541666164741) (lf 11274616867) (lf 22541666164741) (lf 22541666164741)) (lf 56628540203047) (lf 114362498449544) (lf 679987)) (node (node (lf 29139004497941) (lf 13087801408) (lf 29139004497941) (lf 29139004497941)) (lf 15906349229) (lf 15101206735) (lf 3490073)) (node (lf 720660063086346376) (lf 101167352037526) (lf 15101305037) (lf 3178833)) (node (lf 18144022470673) (lf 105015911309471) (lf 1892455) (lf 85771570872336)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (lf 106113677910173) (lf 141300197744817) (lf 15638257833)) (node (node (lf 15944059559941) (lf 1925283) (lf 15944059559941) (lf 15944059559941)) (lf 10920688686960707141640) (lf 5436448837) (lf 1720444884832075838)) (node (node (lf 47830433718279) (lf 1015875) (lf 47830433718279) (lf 47830433718279)) (lf 26941189333009) (lf 14765555860) (lf 3195179)) (node (lf 981886983952629915) (lf 68723839311931) (lf 140202833862875) (lf 3408225))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (lf 123708011454609) (lf 1614019) (lf 69826438094895)) (node (node (lf 87420906365063) (lf 15771959336) (lf 87420906365063) (lf 87420906365063)) (lf 8560118005452542083208) (lf 15906480269) (lf 3187075)) (node (node (lf 100615582834823) (lf 139653010145376) (lf 100615582834823) (lf 100615582834823)) (lf 11879686289) (lf 14430027926) (lf 3473719)) (node (lf 8117414157133615939724) (lf 1564735) (lf 8265145767599913156766) (lf 3309933))) (node (node (node (lf 13355786375) (lf 105563719991326) (lf 13355786375) (lf 13355786375)) (lf 55528894275589) (lf 13893165191) (lf 15638077617)) (node (node (lf 7674638256168252850312) (lf 17046683700) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288702989) (lf 16040845519) (lf 3326221)) (node (node (lf 48929945346069) (lf 17047576702) (lf 48929945346069) (lf 48929945346069)) (lf 1387141674136010772) (lf 14967070875) (lf 3227973)) (node (lf 87421577519247) (lf 69823216607263) (lf 1153045214564942032) (lf 3391869))) (node (node (node (lf 9731907719) (lf 12214255651) (lf 9731907719) (lf 9731907719)) (lf 100617059377319) (lf 127557309071496) (lf 991320)) (node (node (lf 86321931657363) (lf 126456722931776) (lf 86321931657363) (lf 86321931657363)) (lf 3288719399) (lf 1712333) (lf 3490077)) (node (lf 828750302635262088) (lf 101717107875993) (lf 1008927827197264028) (lf 3277139)) (node (lf 35736342749209) (lf 140200551833775) (lf 13208364209916567371846) (lf 92368640737296)))) (node (node (node (node (lf 1597587) (lf 10201366552) (lf 1597587) (lf 1597587)) (lf 123705863954585) (lf 106115288670369) (lf 1007723)) (node (node (lf 86321394720901) (lf 1335420) (lf 86321394720901) (lf 86321394720901)) (lf 10920940892388331913224) (lf 6241755205) (lf 140203773386943)) (node (node (lf 30238650327047) (lf 123159664394326) (lf 30238650327047) (lf 30238650327047)) (lf 35737416572945) (lf 52232775720983) (lf 3326251)) (node (lf 18143888236565) (lf 35738221977629) (lf 123710025162911) (lf 3539297))) (node (node (node (lf 11074183301) (lf 117658213859356) (lf 11074183301) (lf 11074183301)) (lf 1335331) (lf 1679557) (lf 16040911055)) (node (node (lf 113811198828687) (lf 12214255668) (lf 113811198828687) (lf 113811198828687)) (lf 10994736881380318609442) (lf 6376005711) (lf 3260675)) (node (node (lf 118208171532435) (lf 983140) (lf 118208171532435) (lf 118208171532435)) (lf 7084346957107568115856) (lf 53332287348761) (lf 3211583)) (node (lf 34636696870935) (lf 35738356211759) (lf 53332690051161) (lf 3309935))) (node (node (node (lf 11208417415) (lf 123155906297886) (lf 11208417415) (lf 11208417415)) (lf 92370051022980) (lf 127008023109831) (lf 1153052362329948336)) (node (node (lf 10134659219) (lf 117659958689846) (lf 10134659219) (lf 10134659219)) (lf 7315234829) (lf 1712209) (lf 3277077)) (node (lf 10330573015638421454868) (lf 1396146124410372118) (lf 68725718605853) (lf 3162439)) (node (lf 7010483411371519295630) (lf 106115691405471) (lf 1153045214430625952) (lf 3539325))) (node (node (node (lf 84122371432581) (lf 1597475) (lf 84122371432581) (lf 84122371432581)) (lf 127004935774343) (lf 12175328519692063703106) (lf 8389615707)) (node (node (lf 10537345173) (lf 139650862661696) (lf 10537345173) (lf 10537345173)) (lf 7449468967) (lf 14027432081) (lf 3522847)) (node (lf 50029859676187) (lf 105565532782744) (lf 53332690001999) (lf 3473751)) (node (lf 53330676293663) (lf 9371806279240076607646) (lf 130857454854342) (lf 123154966773776))))) (node (node (node (node (node (lf 286727) (lf 86871619387416) (lf 286727) (lf 286727)) (lf 53330676293661) (lf 11806208975238779502624) (lf 1908841)) (node (node (lf 11342520453) (lf 15033172003) (lf 11342520453) (lf 11342520453)) (lf 8486322024707295297670) (lf 1695939) (lf 1711436586065690716)) (node (node (lf 17044108140563) (lf 819267) (lf 17044108140563) (lf 17044108140563)) (lf 11745419407) (lf 6107619411) (lf 3309863)) (node (lf 120407060603027) (lf 94905178124558541550665754) (lf 69825364451415) (lf 3342681))) (node (node (node (lf 2483101701) (lf 10201563160) (lf 2483101701) (lf 2483101701)) (lf 123705863938201) (lf 9445602264933327044768) (lf 68726792429613)) (node (node (lf 112711552868493) (lf 105564391079976) (lf 112711552868493) (lf 112711552868493)) (lf 128105521160359) (lf 14832771277) (lf 140203706269886)) (node (node (lf 84023517438318590189256710) (lf 14362312790) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953460911) (lf 12617969311018801217558) (lf 3424565)) (node (lf 85837127663781805736280076) (lf 68723570810909) (lf 122610245099679) (lf 3539301))) (node (node (node (lf 4764803079) (lf 10469998620) (lf 4764803079) (lf 4764803079)) (lf 1351843) (lf 56630687948871) (lf 140203773452463)) (node (node (lf 44532435656713) (lf 15033172020) (lf 44532435656713) (lf 44532435656713)) (lf 1532079) (lf 7449862223) (lf 3449251)) (node (node (lf 118209782145159) (lf 15436054630) (lf 118209782145159) (lf 118209782145159)) (lf 3691405331) (lf 1794139) (lf 3408193)) (node (lf 86441664369572614550765582) (lf 69823350956063) (lf 106389051217826615441096736) (lf 3506547))) (node (node (node (lf 13745036271623) (lf 10604183582) (lf 13745036271623) (lf 13745036271623)) (lf 30239321546759) (lf 14027366537) (lf 1007667)) (node (node (lf 29138736029715) (lf 12214829110) (lf 29138736029715) (lf 29138736029715)) (lf 11611185293) (lf 15101206735) (lf 3408153)) (node (lf 84122774184073) (lf 855785096552431766) (lf 15101305051) (lf 3260747)) (node (lf 8191210140077751713934) (lf 106115691307167) (lf 13134550210374361710628) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 10200973336) (lf 1204357) (lf 1204357)) (lf 53330676293649) (lf 141300197744829) (lf 66527500738601)) (node (node (lf 11342651529) (lf 15435874339) (lf 11342651529) (lf 11342651529)) (lf 57727649128487) (lf 1925339) (lf 1711436585126035516)) (node (node (lf 30238650343447) (lf 1925187) (lf 30238650343447) (lf 30238650343447)) (lf 16040452239) (lf 1810629) (lf 3457321)) (node (lf 120409073901723) (lf 104466222637210) (lf 69825364418591) (lf 3342685))) (node (node (node (lf 9463472261) (lf 10940022812) (lf 9463472261) (lf 9463472261)) (lf 106113677861009) (lf 581699) (lf 1957999)) (node (node (lf 17043571204103) (lf 123156577386536) (lf 17043571204103) (lf 17043571204103)) (lf 6789194545579406164104) (lf 13758931085) (lf 17248821441)) (node (node (lf 87421443301511) (lf 15772418144) (lf 87421443301511) (lf 87421443301511)) (lf 11879686313) (lf 14899929286) (lf 3359031)) (node (lf 6936696433977169445004) (lf 105565801365660) (lf 140202699579551) (lf 3457383))) (node (node (node (lf 9597689991) (lf 92369580261406) (lf 9597689991) (lf 9597689991)) (lf 29139809902597) (lf 12027736546106338197510) (lf 17248919785)) (node (node (lf 7674566190327676371080) (lf 1925172) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1417261) (lf 14966972615) (lf 3178761)) (node (node (lf 7896026205551489900678) (lf 1015915) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1387141674136125460) (lf 104576584825608357357961242) (lf 3522881)) (node (lf 105014166282391) (lf 34638307647519) (lf 12986944727638820388896) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 11275624488) (lf 22541666230281) (lf 22541666230281)) (lf 56628540137479) (lf 1044949476048404616) (lf 1666398938913718322)) (node (node (lf 29138736029701) (lf 117660629778496) (lf 29138736029701) (lf 29138736029701)) (lf 15906218125) (lf 123709085573265) (lf 3522841)) (node (lf 828750302635278484) (lf 104465886920854) (lf 15101304989) (lf 3211601)) (node (lf 35736342749213) (lf 140200551866551) (lf 61029942616103) (lf 86871082516496)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (lf 123705863954589) (lf 141300197744801) (lf 1908905)) (node (node (lf 24740957921293) (lf 983075) (lf 24740957921293) (lf 24740957921293)) (lf 10920940892388331929636) (lf 6241787981) (lf 1720444884831944766)) (node (node (lf 47832447000599) (lf 1597564) (lf 47832447000599) (lf 47832447000599)) (lf 35737416622097) (lf 1761367) (lf 3244331)) (node (lf 981886983818403986) (lf 68723570860085) (lf 123710025195679) (lf 3440993))) (node (node (node (lf 10000375941) (lf 105563585773596) (lf 10000375941) (lf 10000375941)) (lf 7084274890716363292816) (lf 1630403) (lf 13503516619794991923246)) (node (node (lf 96217938927759) (lf 11275272232) (lf 96217938927759) (lf 96217938927759)) (lf 8560118009301034123400) (lf 8707854109071898083468) (lf 3195139)) (node (node (lf 118207768879239) (lf 15435874404) (lf 118207768879239) (lf 118207768879239)) (lf 12953460905) (lf 122060220711062) (lf 3506487)) (node (lf 8117414155484147122316) (lf 35738356244535) (lf 9371954918371161129118) (lf 3342701))) (node (node (node (lf 10134610055) (lf 10603749406) (lf 10134610055) (lf 10134610055)) (lf 88255274378863047984037892) (lf 15503909063) (lf 1153052362330144976)) (node (node (lf 7674638256168252833928) (lf 105565330604086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315267629) (lf 14966972559) (lf 3457297)) (node (node (lf 48930482233365) (lf 1015928) (lf 48930482233365) (lf 48930482233365)) (lf 1499191) (lf 122060556427418) (lf 3260741)) (node (lf 122606218076311) (lf 96111964126363120197550110) (lf 1013431976714698912) (lf 3416479))) (node (node (node (lf 92919001325703) (lf 12215148598) (lf 92919001325703) (lf 92919001325703)) (lf 127005338443943) (lf 647245) (lf 8121024600)) (node (node (lf 10268876947) (lf 15772155968) (lf 10268876947) (lf 10268876947)) (lf 4228259887) (lf 14027432081) (lf 3522845)) (node (lf 1269787) (lf 106115288604825) (lf 1826911) (lf 3359063)) (node (lf 53328528793625) (lf 140200551833759) (lf 13208364209916567371814) (lf 9664102416)))) (node (node (node (node (lf 873787397950718084) (lf 126454038577176) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863954577) (lf 7121298999747529801888) (lf 1941739)) (node (node (lf 95117487743109) (lf 17046683683) (lf 95117487743109) (lf 95117487743109)) (lf 101716168335525) (lf 7315497029) (lf 140754603065566)) (node (node (lf 47830836371463) (lf 14362116182) (lf 47830836371463) (lf 47830836371463)) (lf 11215841098488869093392) (lf 48934106488855) (lf 3178801)) (node (lf 51129505521685) (lf 68723839311925) (lf 140202833862863) (lf 3375461))) (node (node (node (lf 13221666949) (lf 123155772080156) (lf 13221666949) (lf 13221666949)) (lf 303139) (lf 13758931077) (lf 16040911023)) (node (node (lf 927828394321764486) (lf 12885426228) (lf 927828394321764486) (lf 927828394321764486)) (lf 1433773) (lf 7449747535) (lf 3293443)) (node (node (lf 118209782145171) (lf 1015908) (lf 118209782145171) (lf 118209782145171)) (lf 3691421747) (lf 66526426882073) (lf 3277119)) (node (lf 52228882915351) (lf 35738356211743) (lf 53332690051105) (lf 3342703))) (node (node (node (lf 13355901063) (lf 10604019742) (lf 13355901063) (lf 13355901063)) (lf 94569074278532) (lf 127008023044231) (lf 1153052362061512880)) (node (node (lf 10403094675) (lf 123157516910646) (lf 10403094675) (lf 10403094675)) (lf 11879686309) (lf 53331750412305) (lf 3293461)) (node (lf 10330573011789929414664) (lf 1396149973036613654) (lf 68725987057741) (lf 3227975)) (node (lf 8191075032088930599054) (lf 140200686117051) (lf 6913040483) (lf 3359103))) (node (node (node (lf 92918464454789) (lf 1335363) (lf 92918464454789) (lf 92918464454789)) (lf 127005875364007) (lf 1695949) (lf 8389615675)) (node (node (lf 10268876933) (lf 14362001475) (lf 10268876933) (lf 10268876933)) (lf 7449600047) (lf 1843409) (lf 3227941)) (node (lf 10404369013426501148690) (lf 4228358203) (lf 69825498701911) (lf 3490135)) (node (lf 35736342732825) (lf 1581121) (lf 130857454854310) (lf 9664495632))))) (node (node (node (node (node (lf 286739) (lf 10200834072) (lf 286739) (lf 286739)) (lf 35736342700049) (lf 1441187619047604256) (lf 66527500755045)) (node (node (lf 92919001391241) (lf 15033720928) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 1794255) (lf 1711436586065690684)) (node (node (lf 30238247673875) (lf 1597540) (lf 30238247673875) (lf 30238247673875)) (lf 16040452263) (lf 5839151123) (lf 3375401)) (node (lf 120409073885339) (lf 12819341499) (lf 52232909938719) (lf 3490139))) (node (node (node (lf 4630585349) (lf 139648178307096) (lf 4630585349) (lf 4630585349)) (lf 106113677893777) (lf 9445602263833815416992) (lf 13429720636300764741676)) (node (node (lf 112711552966797) (lf 11274838056) (lf 112711552966797) (lf 112711552966797)) (lf 101716705222821) (lf 15906513101) (lf 17249067233)) (node (node (lf 87421443301523) (lf 139652339056726) (lf 87421443301523) (lf 87421443301523)) (lf 11879702673) (lf 12617996333166656798742) (lf 3473717)) (node (lf 85837127663781805736230924) (lf 106115557187741) (lf 140202699612319) (lf 3359079))) (node (node (node (lf 2617434119) (lf 139648446742556) (lf 2617434119) (lf 2617434119)) (lf 1368227) (lf 47834057990151) (lf 9372022478413690945710)) (node (node (lf 44533509398537) (lf 819252) (lf 44533509398537) (lf 44533509398537)) (lf 1925295) (lf 14027448519) (lf 3514795)) (node (node (lf 6715326495144419672198) (lf 139653412798566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 33538661834773) (lf 6376104027) (lf 3440961)) (node (lf 88521357615255) (lf 34638576148511) (lf 12986944728738600517664) (lf 3539315))) (node (node (node (lf 22541666164743) (lf 10604216350) (lf 22541666164743) (lf 22541666164743)) (lf 56628540153895) (lf 15637979273) (lf 811091)) (node (node (lf 29139004465171) (lf 139650191573046) (lf 29139004465171) (lf 29139004465171)) (lf 15906218149) (lf 1712335) (lf 3424537)) (node (lf 101715631349909) (lf 104465954168998) (lf 123709890977949) (lf 3293515)) (node (lf 1318945) (lf 140200686117039) (lf 13134568224772871192612) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 100065759117336) (lf 1335429) (lf 1335429)) (lf 88521357631641) (lf 106115691389089) (lf 1908967)) (node (node (lf 6198790635083801870468) (lf 15436374118) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 57727649128485) (lf 1053962173398220994) (lf 2089087)) (node (node (lf 47830836387863) (lf 983107) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 14832672917) (lf 3522857)) (node (lf 837756402579759250) (lf 1548349) (lf 69825364353055) (lf 3318163))) (node (node (node (lf 10000343173) (lf 92369446043676) (lf 10000343173) (lf 10000343173)) (lf 123705863905425) (lf 680003) (lf 69826438291535)) (node (node (lf 25840603766799) (lf 11275108392) (lf 25840603766799) (lf 25840603766799)) (lf 8560118009301034123428) (lf 15906611405) (lf 141304291655872)) (node (node (lf 100615985504407) (lf 15033368672) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766673) (lf 122060220711062) (lf 3408183)) (node (lf 8117288054694580748428) (lf 103916332482716) (lf 140202699514015) (lf 3539303))) (node (node (node (lf 10134560903) (lf 10603626526) (lf 10134560903) (lf 10134560903)) (lf 55528894308389) (lf 14430101703) (lf 17248886993)) (node (node (lf 7674638247921714299016) (lf 983092) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288703013) (lf 16040714439) (lf 3244301)) (node (node (lf 7896026205551422750854) (lf 1925244) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1387137825643986964) (lf 14967087323) (lf 3547567)) (node (lf 122606352326807) (lf 69823216672815) (lf 141302345490653) (lf 3219847))) (node (node (node (lf 9740061023700435124228) (lf 426019) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 88858040197222780681601030) (lf 127556637982856) (lf 8121024600)) (node (node (lf 29139004465157) (lf 123158187999296) (lf 29139004465157) (lf 29139004465157)) (lf 8707709976289488437388) (lf 14027448465) (lf 3293467)) (node (lf 828746454143238280) (lf 106115288719529) (lf 123709890863261) (lf 3342673)) (node (lf 53328528793629) (lf 140200551866527) (lf 57731273252903) (lf 9663963152)))) (node (node (node (node (lf 1597575) (lf 117657945423896) (lf 1597575) (lf 1597575)) (lf 88521357598865) (lf 106115557171377) (lf 893035)) (node (node (lf 42333143965709) (lf 1335416) (lf 42333143965709) (lf 42333143965709)) (lf 10920940888539839889416) (lf 7315529805) (lf 1720444884026638398)) (node (node (lf 30238650327059) (lf 17046683715) (lf 30238650327059) (lf 30238650327059)) (lf 35737416605737) (lf 52232775721043) (lf 3260715)) (node (lf 981886983952621714) (lf 68723570860061) (lf 123710025162959) (lf 3490145))) (node (node (node (lf 11074117765) (lf 10469531676) (lf 11074117765) (lf 11074117765)) (lf 8264866511433774596240) (lf 1613893) (lf 13503584176538449985582)) (node (node (lf 113810124972175) (lf 11275305000) (lf 113810124972175) (lf 113810124972175)) (lf 8560118009301034107016) (lf 1695823) (lf 3227907)) (node (node (lf 118209782161559) (lf 876644) (lf 118209782161559) (lf 118209782161559)) (lf 11879653521) (lf 122060220711062) (lf 3522871)) (node (lf 8117414157133615890572) (lf 35738356244511) (lf 9371950412022486253726) (lf 3211631))) (node (node (node (lf 11208351879) (lf 13087522846) (lf 11208351879) (lf 11208351879)) (lf 95119098552453) (lf 14430036103) (lf 1153052362330144944)) (node (node (lf 1204243) (lf 12214362166) (lf 1204243) (lf 1204243)) (lf 7315234853) (lf 16040714383) (lf 3178773)) (node (node (lf 10330320810210796666888) (lf 17046683768) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1396149973036711974) (lf 1810525) (lf 3293509)) (node (lf 105014031999119) (lf 96114251522628260181950494) (lf 1153045214564941984) (lf 3441021))) (node (node (node (lf 10268778631) (lf 12885426211) (lf 10268778631) (lf 10268778631)) (lf 100616656707719) (lf 745549) (lf 8121024600)) (node (node (lf 10537312403) (lf 12885884992) (lf 10537312403) (lf 10537312403)) (lf 7449485359) (lf 15101206733) (lf 3359007)) (node (lf 17044376608787) (lf 105565532897448) (lf 53332690034775) (lf 3408215)) (node (lf 35736342749201) (lf 140200551768223) (lf 13208337187768711561254) (lf 100065222246416)))) (node (node (node (node (lf 1089541) (lf 10201423896) (lf 1089541) (lf 1089541)) (lf 123708011454623) (lf 9445602264933595545776) (lf 1958123)) (node (node (lf 112709673787525) (lf 17046986878) (lf 112709673787525) (lf 112709673787525)) (lf 92919941079177) (lf 7315628109) (lf 140754603065534)) (node (node (lf 47832447049751) (lf 126458199326806) (lf 47832447049751) (lf 47832447049751)) (lf 11215908654132681342992) (lf 47834326425623) (lf 3211569)) (node (lf 51131384602653) (lf 68723839311917) (lf 123710025097375) (lf 3391845))) (node (node (node (lf 13221798021) (lf 10469802012) (lf 13221798021) (lf 13221798021)) (lf 319523) (lf 1613957) (lf 17114718415)) (node (node (lf 927837190414786694) (lf 548916) (lf 927837190414786694) (lf 927837190414786694)) (lf 1417379) (lf 5436465167) (lf 3326211)) (node (node (lf 100615985488007) (lf 17046683748) (lf 100615985488007) (lf 100615985488007)) (lf 3959857203) (lf 66526963769369) (lf 3309887)) (node (lf 86441664234464075638292494) (lf 69823350956087) (lf 53332690018337) (lf 3482023))) (node (node (node (lf 13356032135) (lf 126454441230366) (lf 13356032135) (lf 13356032135)) (lf 1368103) (lf 8486466157489704943750) (lf 1153051262549885104)) (node (node (lf 10403111059) (lf 12214632502) (lf 10403111059) (lf 10403111059)) (lf 11879686285) (lf 53331750395921) (lf 3211543)) (node (lf 10330573015638421454856) (lf 11437260579116744491030) (lf 68725987057693) (lf 3162443)) (node (lf 8191210140627843104918) (lf 106115691372719) (lf 59930430971941) (lf 3383707))) (node (node (node (lf 9731907717) (lf 1597603) (lf 9731907717) (lf 9731907717)) (lf 127005875298439) (lf 1679555) (lf 8523833403)) (node (node (lf 10537312389) (lf 14362894422) (lf 10537312389) (lf 10537312389)) (lf 7449468943) (lf 15101206673) (lf 3309861)) (node (lf 87421711769747) (lf 4094124083) (lf 53332690001951) (lf 3539287)) (node (lf 53328528777241) (lf 11806208975238779502624) (lf 1071984270166769830) (lf 9664659472))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x256e0f683bd0805 0x1e5637387cb0f29 0xf444aec6790d29 0xf741f382ca92bf) (w 0x2586331869487bb 0x1e7a4b1c6ab0bb5 0x1dd4293479f8faa 0x25960af86e30d96)) (q (w 0x149a054c4ad0151 0x14b2256c57f0a76 0x1f7c3ba49678b52 0x25ae3ef872c92d3) (w 0x56c1ac896d8dc6 0x160c4af496f867a 0x25ce3ea87d292e3 0x171c34289758f26))) (q (q (w 0xd624bbc6230aba 0x1f8c39a86950cca 0x1de43be86c50d8e 0x167c2ca848e8d8b) (w 0x25ee335852292f3 0x47c4bec33d06b1 0x2606098853092ff 0x1f444c1c7df0fb9)) (q (w 0x16343448695130b 0x4b400e49878cf2 0x113c2974989824e 0x3ac1a6498b8b2e) (w 0x263e335839b131b 0x5c2256c10f0959 0xf9416549918436 0x8640b843db87b6)))) (q (q (q (w 0x26562ee85f29327 0x1bc63c987d50de1 0x24bc432821f11ed 0x26663ea8744932f) (w 0x22d24cdc7cf0ec1 0x216a4cec8f706ea 0x5c44cfc2310432 0x13f42e949a186ea)) (q (w 0x26961f481da9347 0x1f744d3c7df0f21 0x1b2c3e0866c9353 0x26ae35585d68f83) (w 0x23ba392c7cb0e49 0x214a4d0c8ad1342 0x5c44d082310436 0x16b41f486a09343))) (q (q (w 0x1eb43df877a935b 0x26c64b58720935f 0xfd41b449b386ae 0x22941b988d4936b) (w 0xdc41ba88a2936f 0xdbc40849b7936e 0x26de4db880f1016 0x1c824d3c9a70ee9)) (q (w 0x1e643cb49b98d96 0x26ee4cc87228f2f 0x208a4dec4550a65 0x198c34849bf933a) (w 0x269610c89a49383 0x16b429ac4570a69 0x27161df86949387 0x1d0a4e3c5990a69))))) (q (q (q (q (w 0x181c49449c98fbe 0x48e36f81229397 0xd4a36fc96b0e85 0x27361ff87470e4a) (w 0xd5a4e7c43b0a25 0x13f42ed472d8e5a 0x274e19e834e93a3 0x1d9a363c6c70de5)) (q (w 0xaec23d87190f1e 0x275622b801c8de7 0x275e10c83e90849 0x1c6e15d86c10e35) (w 0x26ce19e89b313a5 0x17924ecc27706c9 0x16b44c049db8cd2 0x2776107816a9303))) (q (q (w 0x21324efc0fb1061 0xdcc45d49e1841e 0x128c23849e39142 0x1f5439149e588de) (w 0x225c488801c93cf 0x27a622b85329223 0x10ec2b880f70a25 0x27b6139836493d7)) (q (w 0x1f724f7c3ed0595 0x27ce20389f19392 0x206a4fac9bb0811 0x8c445e45e78bce) (w 0x10d44ea49f7918a 0x27e619a82b693ab 0x27ee112822311dd 0x27f6112820f10b5)))) (q (q (q (w 0x27fe12282470565 0x5aa500c5910a69 0x166c2974a03844a 0x281e3ef87a6940b) (w 0xaea504c0dd03b5 0x16842ec47198e32 0xc0c1fd4a0b8436 0x9ec15a4a0d870e)) (q (w 0x1ab432e4a0f8c26 0x12ae25586549423 0x123a509c27906d5 0x176c266854f0952) (w 0x6142aa44a98bb2 0x285e4b08522942b 0x1c8c1ac86c30e5d 0x7250cc9d3067a))) (q (q (w 0x4ac42bc84b10ae 0x216250dc131026a 0x286c44188ff1312 0x286e2af81a69313) (w 0x2876123836b10e9 0x239c09981290039 0x1b7c2014a1f9232 0x288e39287d69443)) (q (w 0x157c1d28689069a 0x1f2c3eb4a2581d6 0x28a65118688944f 0x157c3444a2b86a6) (w 0x28be2b889ce945b 0x5c2518c08902d5 0x26143434a338112 0xd5c4b587d0930b)))))) (q (q (q (q (q (w 0x28d633c83bf0d12 0x100a51bc3bf06ad 0x28841ab4a398e86 0x26643e94a3b877e) (w 0x5ca51ec4031333 0x1f2c3a34a3f81f2 0x1b243bf4a418e16 0x1f6a521c7370a52)) (q (w 0x11ca522c6890d92 0x144a523c43b09e6 0x28a41a54a498ae2 0x1eda514c3a50abe) (w 0x266e31a847b1336 0x1cc23bcc7cb0ef1 0xd5c398c7e30f96 0x1f2435b4a4b8d2a))) (q (q (w 0x1c2a526c0090e2a 0x1f4c344470b8f96 0x25d43444a4f8d86 0x294e19e834a94a3) (w 0x148252ac6610bc5 0xcf41ab4a578afa 0x296e12785e494b3 0x1afa52ec9a90d29)) (q (w 0x1e643be46bf8d82 0x1df612782948d83 0x1a2252fc3bf14b1 0xf445254a618cf2) (w 0x1732531c6790b06 0xf642104a6592ea 0x29a63e8868894cf 0x100a535ca3d0d11)))) (q (q (q (w 0x29be1a68a6d9376 0x1952528ca510b8d 0x18ac538c65d05c2 0xa841404a738caa) (w 0x26643434a758602 0x29e607181b494ef 0xf6a376c6c90dd9 0x84c21384250752)) (q (w 0x1ae435b800894f7 0x1ae6365872c8d6f 0x195c32e84a70c55 0x1cb60c081de8d97) (w 0x1c3a53ec06d02bd 0x1b2439b470f8d92 0x1b26364872a8e6f 0x1a12395ca4d0575))) (q (q (w 0x1c5415d4a4d8c42 0x1d8e3b1847a8e2b 0x29fe2d381830aa9 0x2a0639187d50dc9) (w 0x19944e24a8382c2 0x2a1e3328694950b 0x1ac635986b10011 0x1c32359c17f03bd)) (q (w 0x1ba6374870d8f7e 0x1a7a544c1ff0b8d 0x40c2934a8b87c6 0x2a3e2d386a4951b) (w 0x1b9e3a387cb0dcd 0x1dd253ac24714e9 0xcf41ad47759392 0x1024373815e9393))))) (q (q (q (q (w 0x2916522874c9523 0x2a4e33c83bf14d5 0x296254ac3f50d49 0x5fc0d84a979442) (w 0x2a6e33286889533 0x1c8c3e98a9d869a 0xe7454b46c38d86 0x149c4d385ca8e47)) (q (w 0x2a5e0bf80e08fa7 0xfbc3524a9f81ee 0x1f643948a9c9543 0x1ee03d80cc953b) (w 0x34a551c7df0e0d 0x60c0d84aa5810e 0x2aa61de8a58954f 0x2942555ca6d0695))) (q (q (w 0x1ea556c3a503de 0xe241d5407b8136 0x2abe18280be8757 0x1022558c08d02e5) (w 0xe9441a4ab38636 0x2a9619b8aa4906b 0xeb61d682c10761 0x17521d8c9b10699)) (q (w 0x10dc2894ab58b36 0xe840fe8408956f 0x16341e286949573 0x2af633485e29577) (w 0x129c32b4abf869e 0xc1406044a78cba 0x2b0605a80d2860b 0x1bca561c4ff08d5)))) (q (q (q (w 0x11aa562c17902f6 0xb041fc4ac789fa 0x2c0a44ac9857a 0x289c3d04acb801a) (w 0x14b2566c687144f 0x16442964acf8b2e 0x2b4e09e853295a3 0x1a8256ac13d1221)) (q (w 0xb2a56bc3e30b32 0x1a821d3c3a70752 0x17c1b54ad98b42 0xb940db4adb80ba) (w 0x18bc31886f295bb 0x2b7e33385f68c63 0x5c2570c3030505 0x2b6c5704ae380a2))) (q (q (w 0x4dc299836b06d2 0x2b962c6895e95c3 0x109421383df074d 0xb2c1d38a6695cf) (w 0x299e5738331064a 0x1e82574c4f10bb5 0x26e43ee47a18f96 0x23344bc884e8fbb)) (q (w 0xcc41ed48cd9182 0x1eb21edc421084e 0x13ac2ec47ad8f7e 0x26e62cd85d892f3) (w 0x2b84575c1371439 0x13ac2cb85d895c3 0x1e9e55187a695db 0x91c18081330505))))))) (q (q (q (q (q (q (w 0x28fa551c36706d2 0x2bc3954aef8106 0x7140bc8177015a 0x219a057c1eb0382) (w 0x5e649289590b1a 0x5b20e2c7bf0f45 0xd9a3d1c171005e 0x2b7c2924af184fa)) (q (w 0x177422185f695bf 0x2bd61ec82ca95e7 0x6c256bc6ab15ad 0x1afc0044af78302) (w 0x69c04a8ac48d7f 0xdaa57cc1eb0346 0x2cc0694afb84fe 0x261e1e2898695fb))) (q (q (w 0x17d21f9c3f313dd 0x166429849ef8bba 0x1f94360852895ff 0x1d363a7874c9603) (w 0x17da202c7e7080a 0x183c2384b038bba 0x4c0a54b0589fa 0x1f2c3d5414b829a)) (q (w 0x1eae1aa8aea829b 0x1f2e15e82c5075d 0x257237dc74f0df5 0x19e43494985930a) (w 0x2c1e22c8b0495d7 0x1a82584c6791575 0xf144f94b0b8766 0x47c47249f39612)))) (q (q (q (w 0xfbc350486790ce 0xb9412c4b0d8596 0xe40544b0f806e 0xc1602b83048153) (w 0x2c3a02bc057155d 0x187c3234aaf848a 0x117e21a845e8c8f 0xa12140c2470501)) (q (w 0x91c1414285848e 0x18ae30e862a8507 0x96a12cc24504b1 0x91412e425b848a) (w 0x189e30b862684bb 0x9c2137c23f04dd 0x10bc2854271847e 0x112e216844a8a17))) (q (q (w 0x18da226c42d0899 0x10ac21c46378c32 0x18d630c86348873 0x270a12ac23d04a9) (w 0x1e450749c38282 0x287e44f8a1e941f 0x12a203dc22100f5 0x157c55644a98866)) (q (w 0x18c630c8630955b 0x22570c35515c1 0x1ad400446bd8d7a 0x2635d80088d6b) (w 0xaea35dc7110575 0x1c5c15d47118e26 0xe1639c83848577 0x11ea389c75f08f5))))) (q (q (q (q (w 0x1d9423d47178ec2 0x1d7e3b3847a8e73 0x142a23dc76908f5 0x1dcc28547618ee2) (w 0x15363c3854c8a17 0x19b23b2c7c30cd9 0x1f1433647678f8e 0x1bde3ef86f68cdb)) (q (w 0x1b523b2c7d50ec9 0x1e6437546d58f7e 0x15363cc854c8dd7 0xe1237ac74f0de9) (w 0x1f343ad43858e9e 0x1aee3e686ba8e9f 0x1b62389c7cd0e25 0x1f3c35a46d98f9e))) (q (q (w 0x1c463e787108d6b 0x1bf238bc7cf0e2d 0x1f2438146fd8f92 0x1d4e3e487528e07) (w 0x1d823adc7c90eb9 0x1ee43aa475d8f92 0x263dc80088eab 0x1ce215dc7b90575)) (q (w 0x1e3c36847398f72 0x1b763c786dc8da3 0x1d5a377c78f0ddd 0x1e3c35e47578f1e) (w 0x1d7e3c7875e8d7b 0x72369c7410da5 0x10cc00e4485890a 0x1d0643d801c8867)))) (q (q (q (w 0x72214c4290039 0x11fc00e4435886a 0x122e245801c88ff 0x723b0c8a90039) (w 0x23ac00e4769920e 0x1dce48a801c8ee3 0x723c3c9190039 0x236400e478f91fe)) (q (w 0x1ee6485801c8f33 0x723dfc8150039 0x230400e47c39206 0x1f1e3fc801c8f8b) (w 0x123a00ec8390039 0x21fc247401b8036 0x46008848e8f93 0x1f2200bc017091d))) (q (q (w 0x8ec3a0448f9126 0x10a643e84288477 0x1da23a0c86d0ec1 0x21e43b847619116) (w 0x1dc644d87728ed3 0x1e3a3b9c89f0f0d 0x21d43cc47879106 0x1e6644787b88f1f)) (q (w 0x1f0a3dcc8090f7d 0x21c43e247bf910e 0x1f163f887c68f87 0x2afa00ec82d0039) (w 0x1b7c1ff47c7849e 0x17a21ffc3bd12fe 0x276c1a545e9849e 0x1dc58347c9849e)))))) (q (q (q (q (q (w 0xe6c1ce88448f9b 0xd0419f872a8f9f 0xd4c1a6824d0fab 0x279c3cf87c88fbf) (w 0x5c00d89108f93 0x10ca3f8c94b0022 0x24423fcc1330252 0xd6240ac1330252)) (q (w 0x1802416c3bd023e 0x1cdc1ac483984f2 0xf4457288458fce 0x5a43ac11f067a) (w 0x97243dc5930b3a 0x283c159887f85ba 0x25fa454c27b0c26 0xfcc1b448c187a2))) (q (q (w 0x3d407e874091b3 0x13f430a847091d7 0x184431c865691ff 0xf141de88e69207) (w 0x242e19e882c920f 0x4cc3fc843508dd 0xe8441849158252 0x13ac2e94919873a)) (q (w 0xe6c1ff49db8b3a 0xcf41d8897e87ff 0x4a43a04abf877a 0x4a43e14b0f8266) (w 0xf9c2124b118266 0x27d64fa834a9627 0x1084191832f15e9 0x18b43494323884e)))) (q (q (q (w 0x178c3308684865f 0x1caa57ac79f12e6 0x1ada131c26304d2 0x3a40b04107820e) (w 0x9a613389ee81d3 0xd621a2c34506b1 0x99c2fb4b158cd6 0x259e2278966962f)) (q (w 0x2c662d585a50fe1 0x1dca58dc26506b5 0x2c764a98011002e 0x2c7e04d807f01a9) (w 0x108a57ec07315f9 0xf2c34a4b2187d2 0x41e08881069647 0x14d2088c10d06b1))) (q (q (w 0x1bec0e045358282 0x2532592c7e70383 0x253630b861b0d0e 0x27a2593c61b0d09) (w 0x16ac2974b298282 0x2cb633e86889657 0x10fc2394397872e 0x2c7c57e8910965f)) (q (w 0x4ec0a0891095fb 0x2b560a28ad49663 0x2cce17a82f70d25 0x2c8259ac1430a65) (w 0x1aec38e4b218d52 0x1c4c3b5431f863e 0x11542964b3789c6 0x10e435f87589673))))) (q (q (q (q (w 0x2cee215802b0eb3 0x2c9a59ec1430a61 0xb443464b278c2e 0x2cb61c98b2c967f) (w 0x27ba5a0c0490bed 0x17ca5a1c2f705e6 0x2d025a2c4c1098a 0x18e432e4b41808e)) (q (w 0x11e423b84e2968f 0x186c30c869088ef 0x2d2631c86a28c37 0x183c5a5c4550bf5) (w 0x11b25a7c639169b 0x12f4348446d8a02 0x1a1a5a8c5810b96 0x10ca5a9c62505a2))) (q (q (w 0x29545a94b55807e 0xa414b4a558c4a 0x6c00b876096a7 0xb5459f4b578022) (w 0x1a9631c86a4967f 0x2d660b086e90535 0x2d425adc6390c05 0x9145aa4b5d8cc2)) (q (w 0x2d7e0a1836c96ab 0x26427186d30edd 0x4341ad44e38932 0x1dbe00d84348da7) (w 0x2d863af87b30c4d 0x17f25b1c7bd0c69 0x2d9e3078b658c72 0x2da618883170e31)))) (q (q (q (w 0x17f25b5c60d0ced 0x1e1a5b6c63d04fa 0x248400d8011002e 0x2bf61088afc96df) (w 0xa621ebc73d07ad 0x14c214cc4071482 0x514299473d95aa 0x11aa5b8c4571483)) (q (w 0x13c3f884f30876 0x259c29685330b46 0x97c14b4b7388ae 0x1d1c2014b7586da) (w 0x2cc458c852e96ef 0x260c542835896f3 0xf743504a8592d6 0xf7434f4b7b8d52))) (q (q (w 0x1a525bec6a90662 0x289c2f04b7f9306 0x124e31184930d0a 0x182413484c30bed) (w 0x129a2f0c2670bba 0x18e45be860f0c72 0x1ea42fb4a278d52 0x3540e580ce9703)) (q (w 0x2e0e22a84708397 0x13cc3f84b858c1e 0x1cc44b84b8789ce 0x28f651e8a609713) (w 0x2d525c5c67914a1 0x1cdc3d74b8d802e 0x2e461fb86a0971f 0x29ae2af83a114d5)))))))) (q (q (q (q (q (q (q (w 0xd7253bca770805 0x1d8a4b6c15f12da 0x180a2bcc5810af2 0x1c1a5c9c63b08a2) (w 0x6c58e46b98d72 0x1bac0ab4b1d92a6 0x1ba6374815e972b 0x171a5cbc4df0b99)) (q (w 0xc941654b998abe 0x1e542e54b9b8662 0x17125cec1610f2b 0xce42134b9f8f26) (w 0x113c22b876e9743 0x1d0c4b583588edf 0x2e9621e84729747 0x14b24ccc9990811))) (q (q (w 0x2a125d3c44f0b56 0x14042384a85877e 0x139c2da4ba980e6 0xcc2344bab8a9e) (w 0x13c2354bad88e2 0x171c4d48690975f 0x2ec633c86909353 0x29ca5d9c2dd0195)) (q (w 0x190434f4bb58c7e 0x2d165a285ca976f 0x2ee61dd826b06ad 0x41c5ddc26d06b5) (w 0x2ef638c87150d7a 0x2efe25e84b90be5 0xb40684b45968a 0xc64204402d81a6)))) (q (q (q (w 0x2f0e2d1852c9783 0x2f1631c860f0bf5 0x65a5e3c39d0d0d 0x167c4bc419781be) (w 0x2f2e3b287e09793 0x1d025e6c4cd08bd 0x5b25e7c127025a 0x18e45be4bd1826e)) (q (w 0x25d64ba85c896fb 0x2f4e2e389a70a45 0x2ab25eac1370a61 0x1f82556c5830cf2) (w 0xe944ae8679149e 0x2d40ed4a4f8abe 0x2f6609b853297af 0x85c5edc12d02e1))) (q (q (w 0x198c5e9407180e2 0x10fc12c4bdd94a2 0x2f8635489d697bf 0x144a532ca650d19) (w 0x29742e34bdf97be 0x149c4d785f294bb 0xd941808282935f 0x2f9627e865e97c7)) (q (w 0x15642bb850517a5 0xe7c59f840897a7 0x2f9e27e85d8967f 0x2fa611f824106ad) (w 0x17325f5c1150a49 0x3ac0ad4bed83fe 0x2fc606e842897df 0x47c584858d1601))))) (q (q (q (q (w 0x2fc2580c42f085a 0x37c2144bf181fa 0x144c47e843f0a62 0x15445f886730a72) (w 0x154c2eb4bf38aa6 0x1ab41188bf58aa2 0x2fde4878bf31202 0x19c25fcc53d0ce5)) (q (w 0x2ff64828bfb8c0e 0x2ffe07f843f0a25 0x2ce45fecbfd1211 0x243c2a98bf911fa) (w 0x28e25fbcbf71026 0x245c33c83bf0f82 0x17542e981e70d4e 0xe7419e8431085e))) (q (q (w 0x154c600c4fd1473 0x23a448988d70aa2 0x19ca5fbc8bf17ee 0x14e43394c038a7e) (w 0x204a603c8fd180b 0x2fdc4808c0317e6 0x11442fd4bf3921e 0x1792604c64317ef)) (q (w 0x18e434e4c0b8c1a 0x7060e0877e981b 0x64421f8a490021 0x2ff2524c90d0852) (w 0x292406f853308aa 0x29265f8898112ce 0xcf41ce87c114d1 0x19e445f8431085e)))) (q (q (q (w 0x23a4524891714d3 0x14ca524c9130aae 0x10ec214876f01be 0x2fc45248513087e) (w 0x21f44808c0511fa 0x29265f988d7121a 0x28e421485970035 0x243427e843f0876)) (q (w 0x2fc428988bf1226 0x89410d819097fb 0x304627285d4981f 0x7042944c138b2e) (w 0x244a0e0c42f085a 0x7042ba88bf1802 0x86c42a83bd023e 0x2ff447e817503ce))) (q (q (w 0x5b404683768383 0x10a406f8bfd82d6 0x7045f88513087e 0x235c5f988e91492) (w 0x18fc2ce86a28383 0x64c00d838b1803 0x4421441938322 0x305e2758c158036)) (q (w 0x64a60cc90d094a 0x1a9c505856b0ada 0x29a44894193921a 0x30640c989170aae) (w 0x23a45f98a490382 0x8640c8419391ae 0x93c60541c18446 0x2412524c4310856)))))) (q (q (q (q (q (w 0x702534c8a70c1a 0x7060b7817301be 0x702605c08d02dd 0x2fcc5348375011a) (w 0x64e3388bf10326 0x24020e0c4f7182d 0x18343384bf19806 0x2eb260bc8a717e7)) (q (w 0xaba60cc45509fa 0x11542374c1b8c2a 0x18fc2d786a2983b 0x37c0ea8146983f) (w 0x181c4848b39137a 0x2fe447e86710326 0x64e48281931026 0x23f256cc6a715b1))) (q (q (w 0x300c4094c2197f2 0x309627685d89847 0x14ca613c6c90f49 0x85c5184c29889e) (w 0x1f04390834c9857 0x44619e8110985b 0x14a43bf873712fd 0x30c619b80d4985f)) (q (w 0x7025d1cba30805 0x19e44e241c1921a 0xef408f8c2e938b 0x16842cc885511fa) (w 0x30be2ba842f085a 0x245c33c8bcb1389 0x10c42178575185e 0x4542944c33867a)))) (q (q (q (w 0x44261ac42f085a 0x166c42a8c3787a2 0x1b0439b8c3511fa 0x10bc19e866d0ece) (w 0x19b62ba86790862 0x14c20c9c193121d 0x14da02ec52d00ba 0x16c2994c358282)) (q (w 0x30ee10a85d69873 0x4c607812d03c5 0x30fe2be89c4987b 0xad2620c33d0699) (w 0xd32621c07506ea 0x30144874c458736 0x64c09a89e8988f 0x243c611890f180e))) (q (q (w 0x154c2cd81909847 0x312e09a8a009893 0x86c626c4fd0ba9 0x154c4898b0110aa) (w 0x1a9c2eb4b018aa2 0x20b2627c5510aa6 0x215441b895b0dbe 0x313c628c21b044a)) (q (w 0x245c45f833d073a 0x312c47e89131602 0x2fe402e88fc9603 0x243c2a98b011026) (w 0xe7451081109603 0x21541de81f3117e 0x313e2cd85349897 0x312e5fc88fd1896))))) (q (q (q (q (w 0x14bc619cc33117d 0x5a629c13508ae 0x30f402c80b913ca 0x654338838b0c0a) (w 0x1dc48680fb0322 0x312c40980131866 0xc3c30282b0832b 0xd2c20086710492)) (q (w 0x1cbc4b589e70e86 0xcf41ce897f06ee 0x215445f83bd07fa 0x5cc0b5805b025a) (w 0x1dc62988fd032a 0x244c6258813181e 0x24045808013121e 0x65646b81931846))) (q (q (w 0x63c1d983890841 0x5c4081812d06b2 0x292448244218026 0x1aac2108375114e) (w 0x1f040e28679122e 0xd34390872712d6 0x22fc41b833d074a 0x10c421780e301f6)) (q (w 0x21ea210c0770462 0x258e4b185d709e2 0x1aac5fa81910ada 0x215445f8875122e) (w 0x5ac09a812d11fa 0x8c4009890d0842 0x1aac4b1442180ee 0x29263568bf492c7)))) (q (q (q (w 0x65447480130322 0x2c060c98c231202 0x2c040ea85351841 0x65447484211026) (w 0x243c4898c231202 0x268a0eac8d70326 0x64462485510d5a 0x4c0ea821f0296)) (q (w 0x244c0ca88e90842 0x243c0c98c231202 0x280461041d591ae 0x23f462485349403) (w 0x754500819117f2 0x23a421088130026 0x308c4808913032a 0x64646b8193121e))) (q (q (w 0x22fa0eacc4f1841 0x271c29789170cda 0x204c5fc88fd08ae 0x13c42ea49c78842) (w 0x22fc00b89170cda 0x24342b68c1312c6 0x52c52489130456 0x271c11584211026)) (q (w 0x244c0ca88e90322 0x235c4878c231202 0x108440981d50326 0x2404489819511d2) (w 0x235c0c9890f1846 0x6460f984028297 0x19c20c9c0170381 0x2ce447e41958c0a))))))) (q (q (q (q (q (q (w 0x75600b8c148383 0x1294275890d0325 0x75648681d48327 0x17520e0c53d0381) (w 0xefc20044218b3e 0x242430389048cdb 0x173c0e0496388a2 0x18ec0468a731026)) (q (w 0x181c3068909114e 0x24344b18471120a 0x18142b5856503aa 0x15940c941c18ce2) (w 0x23423841938382 0x23f43028a69089e 0x23a41cd8c510ce2 0xcf41128231106e))) (q (q (w 0x113c29641c1917e 0x204c29e88fd121b 0x64c27585d50382 0x47c52188c08383) (w 0x215448b88fd1183 0x15d42cf859d0b2e 0x22fc217842d0382 0x10bc21688c08383)) (q (w 0x258e0ca84729183 0x3f407a842900ee 0x7544e784f10876 0x235c0e081930b2a) (w 0x271e339853d1026 0x754355823115d1 0x245c617859311d2 0x204c4e388551182)))) (q (q (q (w 0x70445f81930a7a 0x23062ba88d70ce6 0x10bc33c8bcb12bd 0x215448b89130862) (w 0x230447e859b0b32 0x235c45f833d0aea 0x174c35688e890ab 0x15540ea84f71472)) (q (w 0x19cc0c981c110aa 0x244c0a588d7117e 0x70622a86028327 0xcf40eac3bf06b1) (w 0x64e0c9890e89ef 0xd2a301c0f50851 0x3f43014855873a 0x230608183588c07))) (q (q (w 0x13ec46bc0a301a9 0x245e273865c9227 0x271e487819317e1 0x11c2500c33d1319) (w 0x8142014a3988a2 0x2926338890e9487 0x2c0609a812b0851 0x115c338860508dd)) (q (w 0x3d4287842900ee 0x23f44e3881301fa 0x243c0c989010a72 0x38422b84289797) (w 0x204c0a58b010a66 0x2fec487414b938e 0x24243078c1c97e3 0x14340a5808317e2))))) (q (q (q (q (w 0x14e447e8bcb120a 0x204c48781931202 0x2f2e4878673138e 0x171a5f8c07702d5) (w 0x11642fd4bf58afe 0x144c21f814a981f 0x27a4214414b9796 0x52c07e80f51602)) (q (w 0x240460389c71026 0xdb20a5c90f0326 0x182c33841938766 0x271e07e816e8853) (w 0x19c24f4c4fd08e5 0x1dc0b84a6994d2 0x15ac4e74b018266 0x243a5e5c0fd139f))) (q (q (w 0x301e0a58373182e 0x180c0b7808d15c1 0x52c09b8b71137a 0x311c47e8905180e) (w 0x242413c88a695c3 0x304e0a586070c1a 0x13f460ac08d08e5 0x2404482860d114e)) (q (w 0x2b86524890f15c2 0x292657086051491 0xce019803d02dd 0x2e0201ec05317b1) (w 0x304c45389090f92 0x10b412f827704fe 0xdac0a584310856 0x89447488370736)))) (q (q (q (w 0x1fe44828b010462 0x292443e814b087e 0x5bc0468a68906f 0x10fc3fc88370c06) (w 0x29240a5887d117e 0x20dc1b98a68906f 0x301c0b748378296 0x2dc448284630c06)) (q (w 0x14e447e81370a66 0x29240a588371202 0x20de24085b48c07 0x243a301c603121d) (w 0x1482301c6030ce6 0x614070487d92d2 0x23a61fa836c914f 0x240630980850565))) (q (q (w 0x11aa484c39d0805 0x13ac5da407f80fe 0xd6a524c6a708fa 0x16f45254a6992f6) (w 0xefc33c8a3b146a 0x133c029845e8b7b 0x9ba51ac46908e6 0x9be2f985f705f6)) (q (w 0x292e10681fb0fd9 0x4400b801b0f71 0x25ec1ac4ae19042 0x2ed64b4896b022a) (w 0x2f25f7c1e917dd 0xdc41b28055025e 0x1f541a640bd80ae 0x301e09689dc8fab)))))) (q (q (q (q (q (w 0x28b633c83a51459 0x952609c3a30d11 0x1af437e81211636 0x1a3237ec7190e2a) (w 0x279c1d1834b05ae 0x90442a4b1b92e6 0xe745368855847a 0x1d0c2004a6d90de)) (q (w 0x30760a18848982f 0x308609981290475 0x201a611c53d0cdd 0x2fe444a4c2f97f2) (w 0x30f60f684029867 0x19da623c4fd0cb1 0x155c52646778c16 0x31263398894949b))) (q (q (w 0x312e281822f01a5 0x11ca4e0c9c10a45 0x1b40b04c5189fe 0x315601e817098a7) (w 0x4400b801b0475 0x90411f8a3698af 0x316e303888898b3 0x1a4262ec2310849)) (q (w 0x1b2a62fc6790afa 0x20aa630c6a90c72 0x38c07d8351074a 0x318e437823d0482) (w 0x17942f186230871 0x3196121823d0006 0x2ac2633c60d1129 0x319c4358ab186ea)))) (q (q (q (w 0x3c436d875518ca 0x21dc4158223069e 0xc120839d074a 0x1e7c437823d000e) (w 0xd2c4f38c6302a2 0x21bc11e82411112 0x2154437400393ce 0x1d5630688888db7)) (q (w 0x30cc4034855912a 0x18fc48b4c638006 0x215642a886a922f 0x23fa633c257056d) (w 0x37407e823b00b2 0x2340ef81e302d6 0x14e4442821b0b42 0x227444a83770ce6))) (q (q (w 0x201c437887714be 0x40c5f483b31866 0x21cc1ad811f1092 0x90411f8c630e5e) (w 0x22543aa867081bb 0x3741ba8be990d6 0x2fa206ecc33100e 0x30cc40380dd06e6)) (q (w 0x1d563aa886a81bb 0x3084435c35b10e5 0x8ec07a816f0206 0x10fc303888d1152) (w 0x23427e84731112 0x1814120823f0eaa 0x221406e872f185e 0x22543388c63180a))))) (q (q (q (q (w 0x1d560718ab681bb 0x226255bc08d02d5 0x13242ed40dd81ba 0x30861e2840297d3) (w 0x8ee07e80f50475 0x295a617c21f13a1 0x2d465a884b90cc6 0x30ce44486071119)) (q (w 0x318e1ba808102e5 0x26f2448c89118ad 0x4dc4354c578256 0x2204120823f0206) (w 0x140c4dc486b81ba 0x8040f687ef1092 0x21bc1cd840303ce 0x22523f7c0dd1102))) (q (q (w 0x140c2ec4c699806 0xc3c32b4c6b845e 0x188434884090c5a 0x1a1c2dd85c10c0a) (w 0x19e453086710ce6 0x1c844c1886f073a 0x1b243ed89e70e8a 0x31b644c88950db6)) (q (w 0x21ac619c9bd1865 0x19c4339853f100e 0x31be44a80dd1102 0x14fc403886b1379) (w 0x31c644a80dd1102 0x1814316830f094d 0x7ec2fb85f90812 0x22342d188910886)))) (q (q (q (w 0x14c44b385331092 0x201c435898118e2 0x31b444e8c490a7e 0x3744408243047e) (w 0x281c4b5886f073a 0x1b6c4f387450e42 0x29b2636c899112a 0x16645f381e71616)) (q (w 0x221444c80dd1102 0x316c3384b0b98da 0x30744de4c5b912a 0x1e2c2b187ef078a) (w 0x21cc24f85490eba 0x316453086870f82 0x90c00382410cf2 0x21bc1ce80dd1102))) (q (q (w 0x279c3a2872112d6 0x226436d86c90fb6 0x316c4468c6d110a 0x1c585889c800f) (w 0x8ac2b689d0800f 0xc3978c6e8487 0x226429f88070007 0x22422a4c8951892)) (q (w 0x27443aec56b0aca 0x221406e888115da 0x188432a478b8a92 0x1a4434386050c5a) (w 0x166444e86790ce2 0x13f406e88810aea 0x1b243ed87211306 0x8ac41583a50696))))))))) (q (q (q (q (q (q (q (q (w 0x21dc2a488850f16 0x225411e8899000e 0x1d72003c24110de 0x13f400385d3121a) (w 0x3744408549110a 0x152636d8898800f 0x226435680031109 0x1d3c3a84003800e)) (q (w 0x2c0c63284c30896 0x1411f860713de 0x2212002c89501ba 0x201c00386ad18d2) (w 0x1444640038006 0x37444089bd1112 0x1cbc4f38548800b 0x1c842a4474f90d6))) (q (q (w 0x1d4600188770a93 0x28dc43983731815 0x8fc3a7875112d6 0x1d3e00188770482) (w 0x25742cd83c51091 0x14c42ba88990d5e 0x21dc34780071306 0x22623a8c0dd1102)) (q (w 0x21241e281f314da 0x28dc439875d8286 0x201c2a4896b0ea2 0x90411f80e30e9e) (w 0xc43b80dd1102 0x3743ae88808a93 0x28dc43986711866 0x8f41a7872112d6)))) (q (q (q (w 0x2254437823f0482 0x22023a8c0dd1102 0x1d3c11d80dd16e2 0x28dc4398751100e) (w 0x15241a7872112d6 0x21dc11f8241047a 0x21da001c86f0006 0x221211dc6db0d52)) (q (w 0x2254624853f0d4e 0x8f6001889d000e 0xdcc298869906d1 0x220411e8807026e) (w 0xc44e800701ba 0xd6c081800481bb 0x1c9c4b58a07038a 0x21cc120823f0e42))) (q (q (w 0x226411d889901ba 0x2154001889d000e 0x204a001c8950ce2 0x1a9c4ed40058c06) (w 0x3763038b02800f 0x292211dc1ed07fd 0x2c454423d8912 0x9061028a6a847f)) (q (w 0x29521ffc4950925 0x18241344493859e 0x8fe03c823e84d3 0x24d22a4c483144d) (w 0x1ffa301c60b0c1a 0x244234cc8b50116 0x14ca36dc8b500f2 0x177452d474f81b6))))) (q (q (q (q (w 0x1d7600d8b8c8ea3 0xdf406c8b410e55 0xa541a7834b05ea 0x1c3c3648a5906b6) (w 0xc133833d0e6e 0xa54168834a8e57 0xcf438786c90e56 0x1ae414a42d184ce)) (q (w 0x99c3048b4305fa 0x36435e46b984d2 0x17941ad802b1682 0x279c3cf896b069e) (w 0x52c19e87090e0e 0x182412785dd06aa 0xd3a395c00304ce 0xcf436482d10046))) (q (q (w 0x10e2168c3550296 0x17942f18027093a 0x1cac14b82d10f4a 0x99c30487190eae) (w 0x93c19e86b90bba 0x1ae600182690c32 0x142634085090ecd 0x1a063b187530871)) (q (w 0x14243ac472b893a 0x127416a86b90e56 0xb443d285e50bc6 0x18642f083550296) (w 0xa5c022829504d2 0x177413386090bee 0x94c1a742698006 0x25ac4b48a6885a3)))) (q (q (q (w 0x142627f85da893b 0x17861a78c270bc9 0xdfe1be837f06ad 0x148a2f2c93916ad) (w 0x1ab412145f78212 0x1d413b82b28487 0x4d409587728e57 0x1d6630688b88eaf)) (q (w 0x149a3b3c23102e5 0x49c3df478b934e 0x80c41447ef825a 0x7e43f547ed8fda) (w 0x16f23f5c7ed03de 0x175a2dec33d073a 0x1e7c3e347ed97d2 0x201e1038bc08f8f))) (q (q (w 0xd641ab80470249 0x13c029852e824b 0x20ae22a8ad09027 0xd761e8811f06b9) (w 0x148a03fc43f00fd 0x1b122c3c10f0b0e 0x7cc0af4849920e 0x12542e34855821e)) (q (w 0xc05744958b96 0x21ae0018ac4815f 0x18c2437c00315f1 0xc3ef46318006) (w 0x98e00182628fbf 0x22358c0030d61 0xc35a40098006 0x1afe00186be8d6b)))))) (q (q (q (q (q (w 0x1af235bc0030d6d 0xc38c46bd8006 0x1c6e001871a8e33 0x1aea38ac0030e29) (w 0xc38846bb8006 0xaee00182ba8e23 0x2da2379c0030de5 0xc18f48738006)) (q (w 0x21de0018b3a863f 0x2ef2083c003020d 0xc3ea48818006 0xe00186fc8fab) (w 0x6422d9c54f0b65 0x3e44884191878a 0x10fc23746fd81e6 0x2a1c0fd8a6e910b))) (q (q (w 0x2552444c3c50b06 0x22361e2858312ba 0x1c1635e870504e1 0x36408d82fb0bda) (w 0x25ac2c18a8514be 0x237c30388e09123 0x20941b988e4912b 0x23409b816e9133)) (q (w 0x226441288e5124a 0x22343388c051122 0x160c4ae8697000a 0x1d0c014828701c6) (w 0x7ec1e288890806 0x222460189549113 0x22261e2858312ba 0x2a1c44487250695)))) (q (q (q (w 0x7ec5bb83c50b06 0x153c2da4725878a 0x22dc127893c9113 0xd2c1e2858312ba) (w 0x1c94201874513ce 0xf142c18a8703f6 0x223635e87188e4b 0x100a448c08d056d)) (q (w 0x1c9444cc7e70e9a 0x1b32392c1fb078a 0x1bfa037c06f0d62 0x1efa366c2550d7a) (w 0x24b400d8011002e 0x22a635f847a913b 0x108a4d3c2051731 0x4f429849db844e))) (q (q (w 0x2926127834e944f 0x283c15a80850f71 0xc41574a0f8c26 0x8c42ed4a55856a) (w 0xbb417581b694b7 0x1c4c3c4856294bf 0xd3401486cc8e27 0x1ad409146cd8696)) (q (w 0x15ec2bb87628247 0xd6436f895a8f13 0x3f42894a69877a 0xbc2354a6b887e) (w 0xd62536c43f0a26 0x22ca562c33d022a 0x1952459c60d066a 0x2b4630e861f09fa))))) (q (q (q (q (w 0x24e257cc6711295 0x22ce4a58af91166 0x1132581c61f181d 0x30d2226c7630eb6) (w 0x4dc1b54b0b88ba 0x2d0e07a816c9677 0x2d5e0b880db02e5 0x57a5b4c26714b1)) (q (w 0xb6435c4b7783e2 0xcf45b4834b0792 0x1c1c503896b13ce 0x93c384879f0bc6) (w 0x1d9a16cc6090bba 0x1bac5f74b8d81fa 0xb6414a4b998e52 0x2ef607e8172852b))) (q (q (w 0x187c29e8b4d16dd 0x120e24684890906 0x149a244c1150939 0x110c546448d822a) (w 0x141c3b24a8d86da 0x2f0608c8522969b 0x2b8a5f4c0f50869 0xdc45e84ae380b6)) (q (w 0x86c4f9886297a3 0x253c4a98b5703ce 0x2b4421f86a7086a 0x224c29c892d13d2) (w 0x218e45988f5061e 0x23d609580f502dd 0xa8443184551241 0x17f424188210546)))) (q (q (q (w 0x187c30785fb1606 0x10fc5f4816a8547 0x218c239822f06c2 0x14e40448501125a) (w 0xcec14084551242 0x17f458185fb0546 0x224c30f82c30c1e 0x120c41088b3058e)) (q (w 0x15b42ea42a39296 0xb1e09b81708587 0xa8e4a582a30ce5 0x264219dcb1517d5) (w 0x2fec49c4361825e 0x24e2151c2a31282 0xe6438d44838c0e 0xd40d848218722))) (q (q (w 0x26ec20048638366 0xa8e151894a9127 0x1824133824f0529 0x11240908ade852b) (w 0x24e6098852e9167 0x27ba4a7c05f1871 0x2b123bec77d0f4e 0x19e434347a79442)) (q (w 0x264607d816c92a7 0x1b14422c97b1089 0xefc08a89c51443 0x2b7e127834a95a3) (w 0xd2a246c57d0919 0x18bc3484b03867e 0x15b455a45818b02 0x1ec635d87b0962b))))))) (q (q (q (q (q (q (w 0x1afa5f4c139153d 0x24225f5c1090226 0x157c5444c1d8416 0xf0c1dc87189513) (w 0x30d630785fc9867 0x311a61cc5030cb5 0x24b4151861d0c3e 0x2e5a151caf90c0a)) (q (w 0x48435b461d8aba 0x22ce13688b2925b 0xbe617c82fd0be9 0x100452c82890695) (w 0xa263a687370d92 0x2609280090dc1 0xa8a092c2231321 0x2d2c490894b180a))) (q (q (w 0x2be430284831282 0x2ec2151c61f1296 0x120e2c585210986 0x1a1a2fac6250d0d) (w 0xe6c1a9461f8cfa 0x9441a946e1849e 0xe7c2fa49218732 0x252e27e84689283)) (q (w 0x183c23449918c1e 0x187e1c9861e95f3 0x2d2e1b883e306d1 0xb2a5cbc27f0c01) (w 0xdac1ec83df048e 0x2d4a623c2a306d2 0x183c5ad4b538046 0x2c8e33f8b229893)))) (q (q (q (w 0xdf633f837d0d29 0x5b262cc22513a1 0xe545814c5b86e2 0xedc1e087149607) (w 0x6840ce80c898cb 0xd5c1c187c08193 0xe0e10d88288343 0x1a7a3e0c33f0f81)) (q (w 0xf8c3504c698c72 0xd1608c834498db 0xb2a1eec2a307b9 0xa8c25442cb8546) (w 0x29ee1518a7a8953 0xe9a365c2a30d95 0xa8c53943a78546 0x2b9e1518ae694e7))) (q (q (w 0xfca1edc2a307b5 0xa8c58643f38546 0x236615188d8961b 0xc8a008c2a30021) (w 0xa8c00b43238546 0x6e151801a802f 0x2dea43dc2a310f5 0xa8c5cd4b7b8546)) (q (w 0x2df61518b7c9737 0x1dba533c2a314cd 0xa8c3ae476f8546 0xa8e1518c608ebb) (w 0x48a0d0c3430341 0x2012091c00501b2 0x31864cf8819043e 0x1c62637c0110f85))))) (q (q (q (q (w 0x5c3cc4c718776 0x2d6a639c0110036 0x18544f44c758c22 0x5c6374c77811a) (w 0x4bc4da4c798036 0x4400d874098f7 0x31fe2ee85e298fb 0x9ba640c3f70595)) (q (w 0xe74346426f9682 0x320e332834a9683 0x1002642c63914e5 0x321e1a586cd059e) (w 0x1a22644c3a1105d 0x23447f4c839906 0x8bc2818c3091ff 0x27f41c1883c9863))) (q (q (w 0x322e04381728707 0x20ba646c61517c9 0x20c3a049e193c2 0x3246032815e991f) (w 0xb2a4ecc13313b1 0x2fba649c321065a 0xfac1654bef821e 0x185432e4c9587e2)) (q (w 0x9441a54c9789fa 0x8945184c998732 0x31f2518c82f0fe6 0xf641654c7d802e) (w 0x185451a8c969937 0x1fbc42d4c9d866a 0x326e1ef8c9a8fdf 0x35464fc2e504b9)))) (q (q (q (w 0xd2a650c2b1163e 0x13fc6504ca385ae 0x1ab45334ca18116 0x2cce5998400994b) (w 0x5b2653c225156d 0x2442654c12f0436 0x11aa655c13f0272 0x2442656c4f1087a)) (q (w 0x17f2657c127025a 0x159c3f84cb18c7a 0x164c2b787f09967 0x167c3f84cb58b3a) (w 0x32e62d387f0996f 0x1dca65dc9690a51 0x17c1424cbd80ea 0xbee17d8692997f))) (q (q (w 0x32ca586cb911619 0x16743f8456f8ade 0x16bc65c4b918b26 0xea432086ca8b5f) (w 0xf0c5994641874e 0x11cc263845e9667 0x18b42ff44c788de 0x162c22289ae9967)) (q (w 0x4b40938772935f 0x3306540815a9973 0xa1256dcadb0869 0x134423543018602) (w 0x1ec63d8862689a3 0x31da661c91708bd 0x331627e88ff0952 0x1fc2396c3ef0e59)))))) (q (q (q (q (q (w 0xfc41b64cc789d6 0x3326279865e87e3 0x6ba61dc5a11875 0xe9c2134ccb8306) (w 0x11144544ccd8446 0x110c65948a98892 0x31c61da8c709967 0x56a667cc9506d9)) (q (w 0x281c1344cd18dc6 0x178c3d2879d0e1e 0x1e7619e85dd049e 0x29f20d0c96b0341) (w 0x8246294a7d8412 0x334e10f884c98a7 0x244266ac63b0cb9 0x18344944cd780ee))) (q (q (w 0x1d6449f4cd9915a 0x27fe04689fe8eb3 0x228266dc60d1035 0x27fa66ec8c70c1a) (w 0x25c4374cdf86ea 0x2a041a9486f834e 0x33562738cd499c3 0x1fc2560c3271581)) (q (w 0x6c40db8183014e 0x335e0418cd699c7 0x31fa5fbc63b17ed 0x27c45434c7f8c12) (w 0x339e12f8cb299cb 0x25921f7c3ef1901 0x25ac4bf4c818886 0x33ae26e85ca99d3)))) (q (q (q (w 0x1bca676c06702bd 0x9f41f84cef867e 0xfc6125834a84fb 0x29ba0d9c2ed0365) (w 0xdcc4ec4ce599ca 0x33c63078b9293b3 0x1d42395c3730e55 0x85458a47518c12)) (q (w 0x30c60438c30962b 0x161a5fbc60f17ed 0x14ec24645878a0a 0x8ae1158ca4891b) (w 0x22a2226c42d0899 0x18243be442d885a 0x1e76304879c8efb 0x2122134c24f04d1))) (q (q (w 0x8a4650484986aa 0x190635486409153 0x9a2424c68f1091 0x25fa650ca070e1a) (w 0x26c6554ca58e62 0x32de2ca8cb68137 0x33ce27884e50021 0x11aa67ac1fd02b5)) (q (w 0x25e267bc1730a1e 0x339420149798b3a 0x33e62ee894299cb 0x164c43d801b18dd) (w 0x1cdc27b4c6f8b3a 0x2134306885c99f7 0x22bc30388b099fb 0x336c40548b18c06))))) (q (q (q (q (w 0x1086272842099b7 0x33fe49f8607128d 0x340646386071191 0x1802681c9cb1255) (w 0x34164b48a570886 0x341e40d86071039 0x34264458607111d 0x342e1238b65113d)) (q (w 0x9e4686c3f306cd 0xa4614884089a1f 0xd040848cc1069d 0xd4c12987d49a23) (w 0x279c3e347d59242 0x344e61984028f8f 0x144a68ac4ed0ba9 0x8cc2844d178076))) (q (q (w 0x346605b81e28a13 0xb9c12e4d1b8b3e 0xf5a52ac2af14aa 0xf1467242bb8576) (w 0x347628d815687af 0x17fa68fcc051189 0x1a441d9862d151a 0x15f4682866312c2)) (q (w 0x20e2546c98312d2 0xcfc1a64839886a 0x348660288189a0b 0x2702691c5070e09) (w 0x339e246849d19ce 0x244254cc0f71531 0xf3c6914d2581ee 0x25a45da849d0a46)))) (q (q (q (w 0x2ed608a83550296 0xe641a982cf0811 0x25a44c18ce68733 0x1e9a673c57d022a) (w 0x233a3d3c3bd03e6 0x44c6764d2397f2 0x93c125800299db 0x2ed402585268007)) (q (w 0x92e4b48115093a 0xd540a5833d0005 0x1e563ca815e8007 0x3c25dac5050a45) (w 0x1ac600286b10dae 0x148a36bc5071781 0x48e35881230a0e 0x9861e7826114b1))) (q (q (w 0x2f061b981291425 0x349e07a80fd0f7d 0x5a694c0b30199 0xd4a251c4a30996) (w 0x2d8a265c7c90eaa 0x1043ef47558e36 0x224e4498ade8fbf 0xb425b1c33d15bd)) (q (w 0xd0443b4d2b81de 0x99c24e4d2d86a6 0x292407782689a5f 0x1ccc4f3870d0f5a) (w 0x3102698c33d0e5e 0x306a699c15b1502 0x91c1228375066a 0x34d63078d0a9837)))))))) (q (q (q (q (q (q (q (w 0x279c4b4897b0699 0x34de0ad86e50dc6 0x34ba69cc50101a5 0xb041fd4d2f823e) (w 0x2d4c52443fb857a 0x31fc3d2870f0d92 0xcf4304824f0f3a 0x19ac52b479d84ce)) (q (w 0x1b8c4b4897a94af 0x7fc6608a489a77 0xbcc18f4cc181d6 0x338667081609a7b) (w 0x17a2668c49d19a1 0x309c1a945e9886e 0x34fe2c98c0c984f 0x34ca60fc3e9183d))) (q (q (w 0x342433a4d41822a 0x19de29e86768ceb 0x174a6a1c0db0201 0xec45624d4589e2) (w 0x351e323865a8763 0x25ac4b484430675 0x57c12f86e30bfe 0x78a19dc11512da)) (q (w 0x8c4662496d80b2 0x352e3af88729a93 0x31fa203c311080d 0x211450b4d4d8c42) (w 0x21161e8811f0d8a 0x335250bc1fb17e9 0xf0c2034bf58c1e 0xc9e19382ca880f)))) (q (q (q (w 0x11ca36bc6d70d61 0xdc42124cd58112 0x6741a94d4f845a 0x34b43e4419f833e) (w 0x2faa3e4c24f15be 0x1ac0744d2d80d6 0x354643b8a4881d3 0x1a4634882fd0c69)) (q (w 0x148429180490899 0x113607d85128093 0x1a5a030c27f00c1 0x1fe40b74d5387a6) (w 0x4644964d558a26 0x28e62748a38925b 0x355e07680e50d7d 0x149a6acc0b30ee5))) (q (q (w 0x17be4b4849d0bde 0x356e479860711e1 0x22926aec8b10ce1 0x2fe44054cd399a6) (w 0x11cc02984689abf 0x21162c688449ac3 0x19c261ec39b1879 0x24b45dd4d639a06)) (q (w 0xed463887150d7a 0x32f607a8cbc9777 0x359627384f30021 0x359e08984490a4d) (w 0xe32283c5070bed 0x36435845f787b2 0xe6c1028aaa81b3 0x10244dd8ade9ad3))))) (q (q (q (q (w 0x1a524ddc2050736 0xd2a33fc67f0792 0x1c0412987110722 0x48464c82710e0a) (w 0x1b2452c834506b2 0x26f21c8c33d0e6e 0x1aa46344705826e 0x184c3004c9987c6)) (q (w 0xe7453b461388aa 0x35b62cc8b389ad7 0x1a4a6b7c083138d 0xf146b54d7193e2) (w 0xe945284d6b83e6 0x35d60ff8d738abe 0x1adc3b1855b0d61 0x15942ea4d77800a))) (q (q (w 0x167c68a4d798b2a 0x26625080989a2b 0x312c1c583330595 0x2b0468d80b703ba) (w 0xa021c5c22f09d6 0x346e2fe85fb00be 0x31b24f6c36f13d9 0x165c4864c6d8b26)) (q (w 0x2dde0368b76921b 0x31cc219876f1321 0x31ce00b801b0022 0x22ac491860d1239) (w 0x30962cb8c249af7 0x17ea53fc56914fd 0x10ca321c64308b6 0x28026bec145027a)))) (q (q (q (w 0x8c0ad4a01874a 0x2cb438a4d7f82be 0x3526c1cb3f1b03 0x34a6c2c5010666) (w 0xf841b44d878466 0x8ae1b8822a9b13 0x48a1f8c3a307e1 0x4f407041238dae)) (q (w 0x2dfe5bf87428daf 0x1c926c5c39b0e49 0x95c1564d8d873a 0x52606d8148855b) (w 0xec26c7c2071565 0x20441c43b1867a 0xdcc13c82b30e56 0x91c300472b9782))) (q (q (w 0x21c241cc88308aa 0x127c3894bc1873a 0xefc6b8866c9b23 0xac41b9830f0f1e) (w 0x21b433c808d13fe 0x2f043b0860d1a16 0x91400a800f0032 0x1da43388605048e)) (q (w 0x223c00a800f0032 0x19b63078838848b 0x30d431682451135 0x19c2122c247111e) (w 0x27fe2f5889b9a12 0x91644b8809048a 0x28b2260c4c10de5 0x1cdc1ad4bc19446)))))) (q (q (q (q (q (w 0x306e60d886c986b 0x15942b584e5091d 0x2ba2272c5d70bb2 0x164c2478ae98ad6) (w 0x139635584e50b3a 0x342e2b586ad13a1 0x13924ffc9ff112d 0x2d7c42544e58462)) (q (w 0x641df83c50f1e 0xecc1238015001e 0x1eae1b887aa848f 0x279c3cf8abd05a1) (w 0x328439342d184a6 0x144a425c33d0e42 0x87c4dc4abd8ada 0x2d7e2b285d69373))) (q (q (w 0x32862b58565091d 0x2e8a502c1311409 0x2b726b8c33d073a 0x165c02e4add85c6) (w 0x36562c8805c9b27 0x27ca4d5c2311355 0x1a9c6064d9783ee 0x149633185249b33)) (q (w 0x1e1a284c6ad0a11 0x1ad26cdc1290266 0x15b461d46b581ca 0x1cc6944c3b8d4e) (w 0x1d144b9868c9a53 0x25cc54d8ade9b3b 0x8345594a9b93ce 0x279c4b98c829567)))) (q (q (q (w 0x13b427c8b1c9907 0x367e2b086f289f3 0x2722374c6e90535 0xfc68b4da184ce) (w 0x294c540815e9a2f 0x3d46ac4a81822a 0x356610b816b0196 0x2aaa6d1c5a50a61)) (q (w 0x32f40b64aab873a 0x5ca65eccb902e2 0x86c65e80fd0062 0x241c19e8aaa997b) (w 0xc64638490791ce 0x4ec0a087729b4b 0x274c0868b988283 0x18144f44b9981d6))) (q (q (w 0xc46d3c03f0ce2 0x15c42b480109b53 0x36b63ac86709b57 0x255a22dc45b159d) (w 0x16442984daf9b5a 0x36ce67f86709b63 0x14fc5cc4db5937a 0x6d45ccc933108e)) (q (w 0x9243ae8197121a 0x209c44f8d7d11ce 0xfc0a088690eae 0x154c02e8772832f) (w 0x16445cc475d81be 0x65c3ae8555036a 0x97416082e305ca 0x21a4124850d11a6))))) (q (q (q (q (w 0x239c3ab88270876 0xfc0a0889f1afa 0x36d44ab41979b6a 0x181c2ee85e08ebb) (w 0x25ac38186d304e2 0xf3439082cd0e2a 0x274c19e825d078e 0x10446982491432)) (q (w 0x239c41388690ee6 0x35f43ab814101b6 0x65c071875d0206 0x254444f8437007e) (w 0x36bc143893f12ae 0x11bc14f86128283 0x19c43028cff08aa 0x5064ab8daf0282))) (q (q (w 0x6b20cbcbf9124d 0xd4a0d6c0db01be 0x255a138c0eb074a 0x24ca0cbc141032e) (w 0x324418e429f980a 0x1c4435e871f0226 0x102420182f50e32 0x1c0e2b68bde8c27)) (q (w 0x1d5e2b682290ba9 0x302a3aec67312ad 0xfc5aa87f901ea 0x100c1d989d918ee) (w 0x25464738373113e 0x924071835311a5 0x5bc6d38a1e93a7 0x25443a289e713a6)))) (q (q (q (w 0x2344ab88e706e6 0x234a4a8c197104e 0x92443489d3920e 0x33fa4ecc35512b2) (w 0x19c407a87730f9a 0x86c6d48cb9156e 0x14e4499895113b2 0xe840cb88270eba)) (q (w 0x255c0a0892712b2 0x36b23aec9571b5a 0xdcc4834951811a 0x5fc06f88691816) (w 0x97417182e5036a 0x241e07d824911a6 0x241c4ecc56d053d 0x249a483c92712b2))) (q (q (w 0x1fe44e94a1993b2 0x21a46028933194e 0x256444f844d180e 0x241c3b98a1901f6) (w 0x227e4a889270492 0x209c44f8da9053d 0x255c0a08927032e 0x2b7244fc75d108e)) (q (w 0x24cc2b68703044a 0x1c0e33980fb0a72 0x209c3ae8847113e 0x255c0a08927032e) (w 0x209c38189268ebb 0x1c0e4ab8141032e 0x33416e80370155 0x2c7427c80b701a6))))))) (q (q (q (q (q (q (w 0x2eca16ec56b0aca 0x1dcc55782590166 0x345c65c816b01ea 0x21a4499808905ba) (w 0x8040f682051002 0x65c4138703108e 0x356212cc75d03ce 0x345c1538cb9193e)) (q (w 0x24cc04382dd197a 0x7b4102880110d2 0xb760f388470402 0x22a443481f71001) (w 0xaac14e82a71972 0x14e40b9816b1266 0xb7407d81e70ce6 0x6bc1d581b6853b))) (q (q (w 0xa7401b8257054f 0xb7407d81e707fa 0x21a201bc2dd13b2 0x8340fb8933197a) (w 0xdc15480871002 0x249c4ab875d04b2 0xde0cb88270282 0x2ac201dc03b18c5)) (q (w 0x65462142598462 0x3d43b98ae3066a 0x255c118803b04b2 0x209c01b88fb06ea) (w 0x504493829f032e 0x30144ab403792ae 0xee4998141124e 0xdc01d8da904b5)))) (q (q (q (w 0x804204403792ae 0xdc462a403b8742 0x65e22a89908283 0x29ba12cc0fb1579) (w 0xa7619e81fd01d6 0x35dc4e284c50d25 0xa407380471306 0x29bc5d185610e86)) (q (w 0x28ec54984031556 0xefc14e8679067a 0x1a9c5a3429f8742 0xb763148cc88557) (w 0x15ca1d5c12b0a65 0x2e2a27cc47d090e 0x113c00845738afa 0x129463c47038ede))) (q (q (w 0x31e2264c54f0992 0x5aa3aec4eb0aca 0xc34060476f81f2 0x241e1e28a3c913f) (w 0x1f0a4a8c31b1b2d 0x1ea4e9c1350256 0x134604184e909a2 0x402274ca850e85)) (q (w 0x89c5d049d98016 0x232421488a09433 0x195419286469193 0x88c5898ccc943f) (w 0x287e50f865e950b 0xe9c1d4863d0d95 0x2886510895c955f 0x84c1ed8325074d))))) (q (q (q (q (w 0x4545104a7b94f6 0x17c53a4ab18afa 0x257253ac5fb0bfa 0x10ec63c4405880a) (w 0x340422d81971056 0x2af6601880c88b7 0x274a56ecb85011a 0x2b742648abd14d6)) (q (w 0x340466e8b39137a 0x132422d88c48993 0x13260a1853688b7 0x144a26bc4d7113d) (w 0x12943ae446588ca 0x14de22d88c31a3e 0x19c23aec6a91819 0xefc34945378a6e))) (q (q (w 0x14de29b88ce913f 0x116e467845b0ce1 0x274e2c181f50b95 0x1f0a55ec7030a5d) (w 0x11f441b4add81ea 0x276e19c89da906f 0x175a348c6910d29 0x191a29bc5d90a6e)) (q (w 0x2b8e32c865f0d52 0xdaa22ec45d0a65 0x1ab461c4b13827a 0xce406a4b1d8672) (w 0x3ec5014b55845a 0x20c44ef89dc9407 0x2e162b58c7893bb 0xdf4379839f07a9)))) (q (q (q (w 0x19e434a8bb105fa 0x27621bec75f0e7e 0x15a4665473f8026 0x2d263548b4893b3) (w 0x2e12184c3090181 0x19e46b94b858aca 0x10fc6be89bc9717 0x2e8609a8bf09733)) (q (w 0x18603b845900c1 0x264a35ac0ed0d69 0x25a45a84bb38262 0x2d462be85cb1306) (w 0x76a27ac4f51a51 0x15e0c0836d00ae 0x2f7e40b80eb1075 0x149c290866704dd))) (q (q (w 0x1ada137ca0712d2 0x1aea082c1050216 0x2e5a1dbc3c1076e 0x7cc41443c188b2) (w 0x20a60a28afa8a43 0x2e5e3fd81f710b5 0x1c4421784310f81 0xb5431a87b70e2e)) (q (w 0x13142a382f7093e 0x10045308bc7129a 0x1d143ed86950d26 0x1c844f386c91306) (w 0x382217c39d0cf2 0x10cc63e80f50316 0x1212218c43f0876 0x31f231ac0f501fa)))))) (q (q (q (q (q (w 0x22b23dbc5650ad6 0x144c3db87c1980a 0x10c6475884d0862 0x26f445587cd0f81) (w 0x22d46788431116a 0x91440589bd1156 0xdcc5094bf187fa 0x302e18d803a980f)) (q (w 0x18458081d106c9 0x2a6c49d406184fe 0xc6c2af84090e8a 0x86c42187ff125e) (w 0xe740f3820f042e 0x1e8c07a891083a3 0x233c03081d102da 0x30143df406190ca))) (q (q (w 0x3840e483689603 0x264458041c981ea 0x184580c4350866 0x33f43384c399ade) (w 0x72607a816d0392 0x1840e48afb1871 0x183c1e04061850e 0xe744ee884e8393)) (q (w 0x3f448843c18742 0xfd456c49dd81ea 0x6a56cca610eb2 0x155c28984210876) (w 0x3d43b08cd915b2 0x2b642ab8a6b0ec2 0x33741ce8cd90436 0x2bee10d8d7895b3)))) (q (q (q (w 0x30143068cd915b2 0xa1c3a289730ce2 0x30ac04187c495b3 0x30e607d8a9f02d6) (w 0xf0454f80830f85 0x26421e0c39d1232 0x20c21a87bf0866 0x2a7c61c816b041a)) (q (w 0x20fa61cc1e701f6 0x1ff2621c20117e6 0x310e0448c4317e6 0x122c1028b051139) (w 0x18d400e843508fe 0x310c0b580f501fa 0x11ba61cc1e71872 0x310e21a84330c1e))) (q (q (w 0xfd43388a3d0eb1 0x2db405f81e50766 0x11cc6b2854f0aa2 0x30ac21f82870c1e) (w 0x29ac2ab812f01fa 0x7460e888ce83cb 0x5ac10d84f903ca 0x6e41e080fd14d6)) (q (w 0x291c00d43f5825e 0x3840c5860f17ee 0x4bc1fa8c4301ea 0xfd61fe8151048a) (w 0xa1c2a8cd7b0ce1 0x30e456c84088eb3 0xff40a882450782 0xc3c3ac81b9025e))))) (q (q (q (q (w 0x12c425284af05de 0x1dc4de843b0a26 0x5ac041828704b6 0x6241658a9f075a) (w 0x914097827d01c2 0x6a0c4c3fd02a2 0xfd40b4818917ee 0x62c3ac80611872)) (q (w 0x4c07a80e1153e 0x91409789bd0372 0x11ba030c3fd02a2 0x10fc04181e508a2) (w 0x30e4030860f1602 0x4bc0dc81c90782 0x1d641fe8151048a 0x1802030c12f137a))) (q (q (w 0xa4c289825f08c6 0x1d1c54d870b0aae 0x210c10084090e8a 0x20c18d8911153e) (w 0x5ac30787ff00c6 0xe7412789dd1856 0x233c49d81d10392 0x10c2030c12f00c2)) (q (w 0x22ac45a827f17ee 0x26f40308c0717e2 0x544122812f0372 0x125c379406187fa) (w 0x1024201868d05ea 0x30920b4cb3f165a 0x12042d841898466 0x33b435b418b88fa)))) (q (q (q (w 0x2d3c44740e981d2 0x34d433a41c993fe 0x1ee20e8c3dd0d1e 0x14e429e888709ca) (w 0x540e881c91106 0x7261ee8019001e 0xe7c20082d50d0d 0x257417e8bb083a3)) (q (w 0x15942b587f083cb 0x9f60f689f284b7 0x26213fc6a9183d 0x4dc6cd409985b6) (w 0xb6e2cd8b3c8527 0x35121e0c3df13d9 0x1ab46a443f58ad6 0x118e0a18d888863))) (q (q (w 0x1d520a0c1330281 0xcf413444e58c32 0x16c631789ae84d3 0x3442300c48f18e5) (w 0x454668467581ca 0xe2e2cf838a8e17 0x21ba3a3c53b19cd 0x279c3e4475583d6)) (q (w 0x21be5938d828f93 0x5a21bec61b06f9 0xfc4f44169964e 0x1814603872b122a) (w 0x181c42e403f811a 0x181c49e461b90be 0x13f4155472b928a 0x2a605482a69107)))))))))) (q (q (q (q (q (q (w 0x223e19a836f055d 0x61e1d381870bed 0x1ab42fbc23117cd 0x16e41c185d4935f) (w 0x27763538d3e8707 0x8c44d7854f13a1 0x27ce1cf880693db 0xaaa255c4ab14e5)) (q (w 0x13ac26c42ab96fa 0x282e3538a0a89b3 0x2a7e21a8bd90f1d 0x2b6633d85470d11) (w 0x642274c4e91841 0x12d2580cb0913e2 0x2632053c0a70c52 0x4d43df498d874a))) (q (q (w 0x28c27a4b278256 0x9c01185e089eb 0xb6452982971096 0x93c2ee833d04ce) (w 0x260c19786588047 0x29dc3a186050c42 0x9e33c84030ce2 0x1ca2197c59516bd)) (q (w 0x8bc64545e1972a 0x2cb619e8a6e9097 0x9a23b7c0830edd 0x3b41344b3d8f5a) (w 0x1c3439789e71492 0xd6c59fc7330f5a 0x12a625489e896bf 0x15525b6c56d17fd)))) (q (q (q (w 0x27022b3c1830ace 0x99c3be45f18be2 0x2e560428c668efb 0x1b8c376879b16a1) (w 0x2eee5dc8bba97e3 0x1a8214cc31b0531 0x183c22f45a78b4e 0x2d1e3548b46983f)) (q (w 0x11aa610c72b0ce1 0xcd41564c259aca 0x34b40b042ad9936 0x36742044c3982b6) (w 0x315618b839f0c4a 0x282a631cc051185 0x33743384c6789fa 0x322e467808d18e7))) (q (q (w 0x18aa653c0fb02e5 0x792259c2ed0966 0x116c4614cb98afa 0x33263378539197b) (w 0x1a9c5748c6f0a6d 0x31dc30788c88a6f 0x233c645843b08e6 0x17442c9859d18f2)) (q (w 0x366468045d1918a 0x1a9c4d148c9919e 0x28ce1168a3298df 0x2b4629d857d15a1) (w 0xd0e1c983431745 0xc9a1c9c4410a25 0x2145d243278666 0x31de0ba80e08883))))) (q (q (q (q (w 0xe7c18b89991281 0x1d2c3cb8b50873f 0x1e2c50b49998e86 0xefc521478b8afe) (w 0x240612b8900942f 0x233a617c6ad185d 0x348c65e4c8b8ce6 0x233c1438c72997b)) (q (w 0x332666488ce9997 0x9e41aa89e31675 0x32f44068ccb1142 0x32f4603880c999b) (w 0x2ba668cccb1142 0x1bec3cf89730926 0x24643f387e1080a 0x89458483c51062))) (q (q (w 0x16343fa88bd03ce 0x231c425876702e6 0x7c04080fd109e 0x33440818b11025e) (w 0x231466688c311a2 0x234c45f88cb1992 0xd5466589e31142 0x347a057ccbd101a)) (q (w 0x233c09b88c3007e 0x21c465e880d015e 0x22846038ccb1142 0xfe65e880d1996) (w 0x4f4057cbf91185 0x240458887c3101a 0x21c4509823f1a1e 0x8fe13c803f119e)))) (q (q (q (w 0x14f44628d6d1185 0x203464588cf0a7e 0xa1c1aa823f13c6 0x2fcc450403f807e) (w 0x2fb201fc03f119e 0xfc463423f8abe 0xfc6808670807f 0x318c467403f919e)) (q (w 0x10b2202c8c508b6 0x125c34247679afe 0x1d9a24bc55d0b86 0x7d4256810f0a0e) (w 0x14dc20245c38afe 0x174446486708a6f 0x10142dc88cf0a6e 0x234448c84e88a6f))) (q (q (w 0x116c461811f0b1a 0x79c10d8225109e 0x234c01f84051176 0x3132274c8bd0a6e) (w 0x1d0c4c1895d0aea 0x101454984030aae 0x234c01f88bb077e 0x5aa2e8c9190a6e)) (q (w 0x31e40ec809f15ba 0x10145c28d790baa 0x21c55280b70166 0x213c3fa85031862) (w 0x10142e881ed0402 0x19ac41645d19062 0x21243f385290e6e 0x15d44668103138a)))))) (q (q (q (q (w 0xb0c5178ab70886 0xfc45d84fd11fe 0x230c4ef853711a6 0x17440cc840508b6) (w 0xfe45e84e911a2 0xfc274cc73119d 0x203422d80ae807f 0x13a201fc8cf007e)) (q (w 0xff44fb86ad198a 0x203420285b9007e 0x854161403f997a 0x4c40b540af8b42) (w 0x116e2478702880b 0x3102274c6791451 0x2a8c2124537874a 0x164c4d545d186e2))) (q (q (w 0x197431d891e8ecf 0xaaa3e1c6050c0e 0x3272155c4fd0c1e 0x16745b747f589fa) (w 0x293432a480d8b26 0x195627587ed09a6 0x1fb66ca8d93002d 0x1ac2418c02b0d01)) (q (w 0x2e8c01481170236 0xcf45558a6f0d63 0xc3c60b4849877a 0x1d841ac8b1f12d6) (w 0x13fc5d081030256 0xcf41fe835517fa 0xa3445488ae9097 0x2aa4200825f061e)))) (q (q (q (w 0x1d1441f89290ffa 0x7b40fd81f712d6 0x29bc39089e70c0a 0xef419e8c410ce2) (w 0x5b40438376851b 0x7dc3fe884f82d6 0x2c6a438c3fd03ce 0xa2c49486cd0abe)) (q (w 0x279c49f8aa915fe 0x1d0c3a2829f12d6 0x19c455584031092 0x43448e881b10e2) (w 0x40c08b811b023e 0xcf41aa8905126e 0xa2e14680e3077a 0x212c0a780d701e1))) (q (q (w 0x5ac15886dd00b6 0x22bc12a80870dfe 0xc3c14782cf0c0a 0x100433882490052) (w 0x206c49487fd14a6 0x7dc41f89e70e86 0x25ac0f381f303f6 0xd645d18a690e5e)) (w 0xef414680e30516 0x53e19e83550372 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,421967749017621098016838501415330152333316),(2,548888),(3,140202833838287),(4,421964425521710937570674693505602948218884),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(17,314468205850280745918492221481),(19,4219176990841382905791989645017120),(22,7674638256168252850309),(25,887310291930628229),(27,17047003262),(29,11806479192864883712017),(30,968374535467376775),(31,52),(36,56826647007791321735491507969835253836),(43,4178646852091206847815849136537744),(46,14899929223),(48,8523220008207064735809),(55,19948751844240868136501252),(56,828749752879423623),(61,7674552683927042113669),(63,114362498031749),(76,1207024624592855044),(77,55314223019132888737226872),(83,8117504253867792375965),(84,544753163966507772854312009872),(87,1148541613997547677),(94,62266801009150399167463567),(100,673467491848248150193405566990),(108,1033125767164584837124),(110,13208413748962578186278),(116,65968618583419216146528560072083316754),(130,14647012049144898576388),(131,14647012062339038109700),(136,11437260579116945760281),(145,56826403584211638981391907843089678340),(146,869295893689606294),(160,7932969247039242313863),(164,7895918115861831000198),(165,1491011),(166,3449191),(167,309521583517029992964045578271),(180,517282369375186869726752533728843304239136),(188,1144031963700494431),(195,66195809909387146512580765),(196,9445746393866841890961),(197,1144037465621446861),(200,11806488200064943775769),(201,100616455241791),(202,1908857),(203,127008694264004),(207,11363613213309903577117),(208,15237452002731508555814),(214,6936696433976968110220),(217,71636972226331059244212378),(224,1071984270166909094),(226,3481957),(228,1148524020670759033),(229,62870636590030026458628232),(232,114859759342613973703311405),(234,11437553318590417354774),(242,1720444885033271343),(277,8301904128513567596697),(285,26296534901074886576562205),(286,140203303641295),(287,106390084249003342497554457),(288,4612235510912603635741),(289,15101075613),(290,12886237208),(291,968363538605678655),(293,68623971400984126718800201032629690372),(300,123708212748441),(301,123709890871416),(302,11544076420),(304,11437553313092724973609),(305,2150190453584585897409895756611588),(308,886454532439467932373360123908),(311,68627358568342417009362104317175578664),(312,11363757328497979400217),(318,38388006850631808615440413),(319,140201625657503),(320,819750800968704134),(321,1035923583082487942),(322,1035927981531652230),(324,1072075721353374567144484126761),(328,96717939678192776861974537),(329,824242854582845526),(330,38387195256937462955900969),(332,257511175503508768520681955336),(334,19647332235249081842376729),(335,314474552821352054828417941533),(337,9408884439711967740076),(339,66498004403236016451911820),(341,1148544913673560226),(342,3914978002217119378890358059499653),(349,311992928758686608703401328670),(353,1013431975908999325),(355,7932928714642595979400),(357,102266259734690),(360,126034501659974902866935813),(364,89767428043307229095829545),(365,123709488029855),(366,1153049061714428077),(380,13208337187768711503919),(381,14093884496541143916583),(384,1035927981732978822),(386,113260906135695),(388,927846537203146886),(399,32038895664264827462058000),(401,633883637721715641268445642897),(403,102266460979345),(407,1153045214363123871),(413,39549238965584192134316546891953938440),(417,37781330218942360132517910),(418,1396163717401862163),(430,11437553330685045162015),(432,8301863596116719902856),(446,519972560685161018099072178292426002579486),(447,1396149423549374502),(449,68010268698597895616839708),(450,130870721258093759498174490),(453,557135585567047417109750620296),(456,4828255632155160073100154185134072239816556584),(457,120960037585029),(459,1711436584052023325),(460,96725429056282854917668884),(463,37783433323410446352719904),(467,869298643609600157),(469,118210788794515),(470,12886450332),(472,26296424243129542303227924),(475,14352044306644888551455),(480,869295345141883030),(491,314465182133594508309072961556),(493,77378373745326614956474527),(494,1148524020670759074),(503,1148522919883980959),(504,11363757328498919055401),(505,1148522920622260386),(506,140752589668557),(509,1144019320927789214),(511,37783433336941040001228877),(514,7932820615056929751176),(515,11806488200064071442464),(528,1013430876330262687),(532,8121016361),(534,262474421489161483201370275844),(535,93394205601230858849075253),(536,123708011520153),(537,887298196832829572),(538,896305396087570564),(540,178125984538628),(544,1044949476517945477),(549,1468220762757849094),(550,120959433679001),(557,981902930092851399),(558,127008022642823),(559,1035945575865442438),(561,968380035106267295),(562,120960306020489),(566,1044943978355630216),(571,184724061036560),(573,15053020595190753755202),(575,923326993851793540),(577,945889557857643573877366472783),(578,932334193106534532),(580,124825059259460919339827225),(581,986377388634980484),(582,103367843486942513972305945),(583,119860593524899),(585,114861087508177387602190381),(586,12986944728738331992096),(587,940940819941250607205258559565),(590,124825059259460919339827222),(593,1076480171736342663),(595,1153052362061488304),(596,77379812758010747136770184),(597,1153052362061512901),(598,12618009843414641926169),(601,1941645),(608,2150170653798176453410861072367660),(611,8560325195776425787526),(612,999917328065290399),(613,8458527442281703817503829112725540),(616,7637834838364650610821),(619,131402243891334),(620,8781663611061588770958),(625,2988723844902211919876),(626,4095636594410358423596),(628,38388006895661207953637405),(634,7563885733583007129735),(635,11437553318590417379350),(636,123160135065756),(643,12617996333166656430099),(644,123709823656081),(645,1801489334743490578),(656,5829873724570430832665),(658,12618126937555850543126),(666,122060220391559),(667,11363757329598631878676),(676,1148544912331382946),(678,129661795582611912733114394),(680,117659019452502),(691,1013431976647188637),(695,1013431426018943096),(697,314474552489432276835808804896),(700,119688342092277903713206338),(704,14093884496543895789647),(707,12617982822367774367769),(723,1153061707037786271),(727,1148540514217484408),(728,314468205850267250514920595478),(729,8265145769249180598430),(734,38388006895667805359087654),(737,465552803077886753028389885441432852095001),(744,633894820470041538923574067353),(752,11400231966485950660616),(754,119860593524836),(755,107600006242343044642013208),(756,107601666449312979251273769),(759,1022570210552941657016003649558),(760,63477573697282085089167694072077672470),(762,14020088513049668321325),(763,1153045214564720793),(768,8302016736099391078502),(769,126451958226985),(777,1961803822866495195476236193484658964041576520261499502596),(781,1035914783834841118),(782,106390084249003342296252433),(783,1711436585125814331),(787,1639370194458083372),(789,15906472108),(792,314470321470415540720478142508),(794,932334193576419462),(795,1648386740299874350),(800,77077581158981454863286429),(801,1148545463832207567),(803,1144045712428351662),(810,7707949544813748452698892367011962),(822,15503482966),(826,26599578003701240913141779),(827,544992185599467545),(831,1720444882952609847),(832,32039854985043497856811012),(840,115465919361883271307444302),(844,75324599894032),(850,140203236507838),(856,88483718133492098334851968080602464452629),(857,67102393472023290916814995),(858,14499438108649850052614),(859,1787965337157812228),(860,886396201694690895436865437737),(861,1751958533056086060),(862,1823994134176776196),(863,1842008532686258180),(864,3514711),(865,15385147558008749203476),(866,12655038443398636167190),(867,3514653),(868,3547445),(869,1153052362061250732),(872,3318029),(873,11437229051169768464409),(874,3481873),(875,968374535534575763),(876,3219733),(877,657600871001948200),(879,2629943),(880,93091014645392451370721300),(883,2629913),(884,2109588490735310581555671108599816),(885,3514649),(886,3547417),(887,3318043),(888,2892061),(889,262470492037476332793191841836),(890,3547421),(891,3383583),(893,3547423),(894,707149264137011320),(897,981902929958592674),(898,127008022913177),(901,232759326963664201220714864660),(902,3481897),(903,3547433),(904,1769972931565568044),(905,262472305979671133941301526556),(906,1783483730447679532),(907,14499618272979467206722),(908,1819512527466643500),(909,1842030525603495980),(913,37781330218940160975093792),(914,4685909879624235917343),(917,126452159684713),(918,77077212197062438848536726),(920,3137847),(923,3547447),(924,14794766178158820032578),(926,999917327058239608),(927,85772108734599),(928,756685010740740136),(931,1022608598670229528097451335705),(934,3547457),(935,118210788761747),(936,13134545706772720951337),(937,3252549),(938,386578382959305066761281567924922548912145),(939,1013431975908974737),(940,117655865049129),(941,3252551),(942,140203236507841),(943,14942340130748496445506),(944,80273342496868),(945,14610298737421724516418),(946,1878068121400131634),(947,9408852908469007163545),(948,864771401797632064),(951,720662262310944901),(952,80273342496892),(953,1143994578694602878),(954,2810177),(956,3449175),(958,33249260523575288963399721),(963,963850593599782998),(964,119687567288493311217205314),(965,240188176162233718429179961366),(967,819735405523927094),(970,240188780625111979652970364936),(971,3514721),(972,1035908187637710950),(974,3984960646211910934569),(975,3416421),(976,3449189),(977,828750302635278469),(979,26296534923593984560586777),(981,968380035038994585),(982,3481959),(984,32947139744644019507281964),(987,1013431426019033128),(988,684627416702812184),(991,1008886589873487968),(992,1008898683628609576),(993,5192826759743422135995447911424086),(994,657604719426961424),(995,126034501659974902867107860),(996,1032473428561901739074327486470),(997,12685009052),(998,127008693756039),(999,85766269542453),(1001,240188780625143531241661005846),(1002,51177428023221085793878941840464576518),(1006,3137845),(1007,51178016225478991900676069276831260692),(1013,711654512695975969),(1014,123709488201863),(1015,8264830478786853863454),(1016,119860593524856),(1018,77379738971037750632390825),(1020,7268841412844082880644),(1027,11806208974138261053457),(1030,9408852910117939150934),(1033,122060220211335),(1034,824242854582845560),(1040,15089914069593136472110),(1044,1040449723772100743),(1045,127008694296791),(1046,11437373174605322534943),(1048,32039854985043497856811029),(1050,7084252354570109820981),(1051,1144037465621373086),(1052,127558852304982),(1058,572005537026596895),(1063,58035154677005093749031057),(1066,84628054391829918900232200),(1067,711649014467035166),(1073,8117414157133615939717),(1075,819742001922236439),(1077,2150128559605231334346751075393563),(1079,980563370873363775201135149088),(1081,14905446628855839596585),(1082,4686035992508094652447),(1083,342311506240749574),(1085,1148541615004549255),(1086,15237433991633413226566),(1087,11879620740),(1088,3456759802610970293228846808983953707041439748),(1089,1148545463832289456),(1090,127556637491333),(1092,9371954918371362455710),(1094,262463237744553761983627837444),(1095,8560158545545971155108),(1096,8560118009301034107033),(1097,250083535267882063511752671273),(1098,1035927977974374454),(1100,1724914395572043808),(1101,15436374137),(1102,1008926177124515936),(1103,14093884496544365289527),(1107,986374640124461203),(1112,126455112474729),(1113,886468435123296014099766763527),(1120,1396198901773951026),(1131,62871706577752443885592712),(1132,9408668240540165488790),(1140,1148518521434792086),(1141,756688860038086696),(1146,968375085223272584),(1153,9445881513402145570985),(1155,38388006873149807557607455),(1156,11806479192865823432736),(1157,11437373174605322559519),(1158,15101255887),(1160,80273342496888),(1161,7563957791726800871560),(1162,70124449775646732236947588),(1163,1153061707910340784),(1168,11363649248705133256724),(1174,14647106643980540108804),(1180,999917328065093785),(1184,14020088513049668362285),(1189,127558449938628),(1190,25502244924),(1191,14429773959),(1192,38388006850631808145678353),(1193,1711437685778645052),(1197,11806208974138932191261),(1198,1720444885033271358),(1199,14093884498192558907423),(1200,1720444882952806462),(1201,114362363740281),(1202,232759326963731751916120752136),(1203,17114521807),(1204,3383639),(1205,3383607),(1206,67102725648525156399890567),(1207,217896187293811511616619069460),(1208,14093884498192760234015),(1209,3416445),(1210,14056855885013754445856),(1211,309521885785522518650746675232),(1212,1153061707440578720),(1213,12617996333166656643094),(1214,1396149973036736534),(1215,11437373172956055117855),(1216,140202162249881),(1217,3383679),(1218,38388007008281438160666684),(1219,38388006873161902521286687),(1220,689133764974657566),(1221,123709488226454),(1222,11363757328498918924313),(1223,11363568183911840456729),(1224,127008694124740),(1225,7121271962204766388360),(1226,13208364209916567396422),(1227,725145517147291678),(1228,97020982933966261701959712),(1229,274854729019115366590001463342),(1230,833250051756654632),(1231,869283249036984350),(1232,455608181404255965171851526174),(1233,140752589668572),(1234,77076142159802075190575246),(1235,106390084249006641569603613),(1236,314473646274705433077383626784),(1238,1153061706769375391),(1239,123709957873817),(1240,2548021),(1241,2287643992259098345492),(1242,1148519072331456662),(1243,833201119059836952),(1244,9445746393866908999839),(1245,250093206785087918140614320157),(1246,15503909014),(1247,833231906056503320),(1248,945889557857576023181557948438),(1249,140202162249863),(1250,14093884498192558989367),(1251,828746454143139973),(1252,1396146124611698710),(1253,1008872844031746144),(1254,160950945671151468505186172948),(1255,15101173908),(1256,140752589652128),(1257,106390158035979637335777305),(1258,968383332164452484),(1259,77380661164109754017243289),(1260,8080394567646874599564),(1261,9445602264933595324561),(1262,140203236532443),(1264,6198831172421740118044),(1266,127557107761288),(1267,3416373),(1268,127558449922184),(1269,13758603411),(1270,1153045214363394201),(1271,13208364209916567396390),(1272,3137857),(1273,11806479192864682352657),(1274,19647258416744840498020384),(1276,8560158546095726952584),(1277,725165861937872960),(1278,725165861937872926),(1279,1335399),(1280,11363757329598631878681),(1281,1013396238090027144),(1282,1013428126947205273),(1283,3383655),(1284,57429880105953286979477646),(1285,1148541613997547673),(1286,9371806280889343991966),(1287,571983915231563073497886507032),(1288,8781695137908314874032),(1289,1040432681274646678),(1290,999920078253432979),(1291,96718751479049958212427805),(1292,9445602263833815261329),(1293,703187724824897537175839735820),(1294,101166009729078),(1295,633902075611568394063201288385),(1296,314474552378733797443608436758),(1297,3121461),(1298,37783433305389451108917273),(1299,122060220588179),(1300,37783433305389451108974621),(1301,37783433282875301464145940),(1302,14020097521897922011165),(1303,13758603412),(1304,557123798208224245995716968464),(1305,869295893421146257),(1306,8818588628804915822788),(1307,11437553318590417354790),(1308,1044962121035686024),(1309,38385793119740276106379296),(1310,38388006873149807692054560),(1311,6789122481387425824901),(1312,118210789040263),(1313,11806353092076257116189),(1314,1445724208050700348),(1315,15570935944),(1316,11363649242107862130708),(1317,711647912471830561),(1319,38388006895683748747452445),(1320,309521885637935054162676383776),(1321,1387141674270367780),(1322,8744801627218759721126),(1323,103367843486943064869093427),(1324,1396149973036736550),(1325,9445746396615688069273),(1326,314473645795076575262272897056),(1327,8744747577974843482260),(1328,1711437685778513980),(1329,38388006895662307465281567),(1330,309517654397557393561750044704),(1331,77378373727311666691178653),(1332,19647258425752038611853334),(1333,14765203589),(1334,120960239321221),(1335,19647332235247982129446932),(1336,1153052362061512877),(1337,1153052362061512908),(1338,8781695141205306163377),(1339,37783433354935644885319712),(1340,8117414155484147056661),(1341,9445602261633315627165),(1342,84628386437713650757320721),(1343,140202430685341),(1344,1785067464824099328253309839679496),(1345,11400484171913575432200),(1346,633902376256387104909458383001),(1347,1720444882952634419),(1348,106390084249006641569308697),(1349,1153061708312879287),(1350,8377209640308586640280944152084567),(1351,1148548761561579679),(1352,217897094172621145327458762760),(1353,38388006873149807557795872),(1354,1148548761762848927),(1355,716158662482231443),(1356,8117414157133750182035),(1357,126035128835757662777286697),(1358,15790975927630359339028),(1359,64985740238497216365363254),(1360,1148548761762881695),(1363,66499000599473590939918484),(1364,11437274089915827929119),(1365,37781330218939061262123040),(1366,38388006895680449608409117),(1367,633895426334917409938041225373),(1368,314474552489414261885865746457),(1369,11806353092076122742801),(1370,8302025743298779676831),(1372,11806479192864883712025),(1373,14093884496542821785631),(1374,8191336271656999207062),(1375,26296534923593984560586772),(1376,7674633752569565028488),(1377,1013418780964036744),(1378,11437373172956055117849),(1379,123708347285640),(1380,1144019871287582878),(1381,963857191877664901),(1382,1607853794636169276),(1383,123709488226502),(1384,38388006895679900658098201),(1385,118210789040275),(1386,968374535333118072),(1387,1148541614467588279),(1388,1711436584253612092),(1389,7342632904284024488068),(1391,11363649245956354228265),(1392,981897982155882520),(1393,584377824726676274136057512110),(1394,14093884498192089145375),(1395,633883637574137181230851162269),(1396,140752589529248),(1397,1720444885033402430),(1398,1153045214095073440),(1399,828750302903738501),(1400,1040435979876753583),(1401,13208765030283403370534),(1402,126035128867289459990429732),(1403,66497856896837421320347796),(1404,127007553274052),(1405,1013430326641549465),(1406,62870636590033325060661368),(1407,140202833797270),(1408,38388006850631809420746777),(1409,1387177408666705956),(1410,127008694124680),(1411,127008693616775),(1412,14093884498192089227295),(1413,1040453574142976135),(1414,9445881505701604638879),(1415,6752265019837868179496),(1417,968375087236694163),(1418,1013428127618293917),(1419,108202698242201285109932073),(1420,1004420928095117432),(1421,15385147558008279416877),(1422,1071986468787331217),(1423,7674638256169058181253),(1424,9408708775685859311775),(1425,1720444882952609823),(1426,115758115495227372037423126),(1427,8265109703064537825376),(1428,14429708423),(1429,968387732626989206),(1430,19647332235249081842401300),(1431,127557308579973),(1432,968361341193584760),(1433,115464222261428487545389103),(1434,118210789040287),(1435,32039854998555396720312336),(1436,15503966423),(1437,968375087236694169),(1438,1052338497703708889209842769924),(1439,770029838001851637697752670233),(1440,14020088505352482988085),(1441,828750302635278483),(1442,7261974179330826700152283356323872),(1443,9408884439712974512304),(1444,1148544913472233662),(1445,1148524020133732502),(1446,15385134050510213890067),(1447,17114652887),(1448,1022644862607760086704482541600),(1449,10920940888539839766533),(1450,7674714813513627435144),(1451,828750302635253896),(1452,2109588490735310581555671108583432),(1453,1148545463832068262),(1454,945892580172075521807861014560),(1455,2089338269688743300257584777469974),(1456,269902968788186869195566759980),(1457,11363649245956488470569),(1458,140203303690406),(1459,17114652838),(1460,11437445230550093045801),(1461,66527232196649),(1462,15100780677),(1463,981902380337037398),(1464,14429905031),(1465,140202162053240),(1466,732917933985560745725237952520),(1467,84628054184645643940839441),(1468,7933018794881413316728),(1469,1148539963723579554),(1470,1148544911525945506),(1471,1445725307562344510),(1472,15348159500319019548710),(1473,1044962121573073032),(1475,14631444600),(1476,11474446839726003904543),(1477,314474552489441284032781615133),(1478,8301904129062719258757),(1479,2941239),(1480,1148541615004549240),(1481,127558852665510),(1482,8560118009301302583429),(1483,8264852992934283845665),(1484,1040449724644516002),(1485,106115355779234),(1486,240188780625111979652970348552),(1487,125731864331660682236395552),(1488,968361891083747463),(1489,19647332235249081641074710),(1490,1044949476517675141),(1491,14430101663),(1492,127556637565063),(1493,9371954918371362480286),(1494,127557309087877),(1495,936857587298787463),(1496,1720444885033402462),(1497,7932969247588931018888),(1498,12617996334815991488534),(1499,140754602672303),(1500,11437445232199360462895),(1501,3456759802611396243640586916833859183545827332),(1502,828750302635163781),(1503,13208337187768711651407),(1504,11400659863431165681693),(1505,140202431144134),(1506,17114652870),(1507,14020088513050138124341),(1508,1153045213557817503),(1509,123708816695429),(1510,1035950524204638342),(1511,6198822165229935296552),(1512,7932969247039242313876),(1513,37782510941183411803652118),(1514,122060220588185),(1515,57430433512784046031290513),(1516,118210789040281),(1517,6789122482486937452679),(1518,2535541389237231524984684995149846),(1519,7895909108658213396501),(1520,9408708773486836048025),(1521,569509848836932696514374058118),(1522,1153051262550024368),(1523,140752589668512),(1524,100615985537171),(1525,15089828501747556081668),(1527,84628054391823321830498329),(1528,84931724737819969954897952),(1529,8120999977),(1530,140752992198832),(1531,1892559),(1532,8120885273),(1533,8121016421),(1534,7084369467407848358036),(1535,14765236357),(1536,1153061707440578750),(1537,8120967193),(1538,8120967255),(1540,140203303690447),(1541,11806479192864413949969),(1542,140754603008222),(1543,130857454854279),(1544,1013431976714690720),(1545,14020088513049064284205),(1546,1044949475913965721),(1548,1044962122244219013),(1549,106113812078632),(1550,96718677692073663508422681),(1551,1049456374747553926),(1552,15436054649),(1553,66527433515033),(1554,981893583572369541),(1555,1607818055877165076),(1556,14430101654),(1557,716156463458975889),(1558,36875853429412795251048468),(1559,123709823656095),(1561,14905541226988472623148),(1562,1950088878576943126),(1563,11437553313092724842521),(1564,8296198800915111078599154133573652),(1565,140202833338525),(1566,11806208975238309601309),(1567,115457101809195093984813111),(1568,1387141674270367764),(1569,8523125425466923597956),(1570,11363487112521276694548),(1571,869295895434592406),(1572,140203236311206),(1573,8301827550826086908040),(1574,123709958095008),(1575,123709487833223),(1576,1044958821762605192),(1577,84628386437713650757304337),(1578,37782658519626953905217568),(1579,127008022667411),(1580,1153045214430208153),(1581,7121267459154894831764),(1582,77379554359468630516039833),(1583,14093884498193632993367),(1584,869283245211238424),(1586,14610298723676822274079),(1587,140202833338521),(1588,140754603008190),(1589,1153045214564393105),(1590,9445881507354026451127),(1591,140202833854684),(1592,14905446628856175190060),(1594,1148544911861424294),(1595,82473305399323),(1597,1148519072331456665),(1598,981897982156013608),(1599,13134568225872583925796),(1600,492728548639361080929783300104),(1601,15385147558008749203492),(1602,9445881511203122577612),(1603,3568538476257635046128936893837132156448686086),(1604,6198808639032118452264),(1606,1153051262079860905),(1607,6198795139782940868648),(1608,84628054144109948558254087),(1609,102266461036706),(1610,860288145685758111),(1611,1153052361591488681),(1612,140203236270263),(1613,869299743725289634),(1615,11074117764),(1616,123709890871459),(1617,11363685274753373192237),(1618,14130597807717649653791),(1619,828750302903738504),(1620,8301863596116719902868),(1621,824246153117728888),(1622,1013422629388877957),(1623,716156463525953656),(1624,127558852403366),(1625,1044962118283944007),(1626,9408852910118408527992),(1627,1013432525396369528),(1628,14093884498192760496175),(1629,15237433991083321770006),(1631,1035937327917416615),(1632,2048763556934763688188181169250326),(1633,633902377695440329134866563206),(1635,1013429776953213048),(1639,6752283041383941660822),(1641,8301791526421677801502),(1642,1044949475913834641),(1643,84122438541432),(1645,756688308402987032),(1647,1044941227764768921),(1648,217895582757038166813528195080),(1649,4462640200925449885942090529144952),(1650,314465182133603519358027694100),(1652,15237402452140222750751),(1653,106389051217824415813468177),(1654,84628054391816724827807751),(1655,2150158270771006118239079124811820),(1656,15503843494),(1657,123709689569413),(1658,84628054292730935486103572),(1659,66800826271056817103773832),(1660,126451891085411),(1661,15975452360722967076886),(1663,1144040757646008425),(1665,1035951067718557792),(1666,1387141674538803220),(1667,1035911485299957784),(1668,126454776930409),(1669,123708817023136),(1670,9408668240540165521570),(1673,1000352270494106844473351045152),(1674,8302025738897511932049),(1676,67103020796430335752716433),(1677,8781695141205104771240),(1678,693275137271941077268154187784),(1680,1008889887535587352),(1682,707147064107106424),(1683,1008890439170834528),(1685,11363649242107862032389),(1687,1022569605757963434224976732191),(1688,93997782959210404992327709),(1689,217895582830901704302031716372),(1691,1906764406486521671394827677384724),(1692,792721505079378056),(1693,10367493556174091345942),(1694,32038895664264827327799312),(1696,217903743264660562530653118484),(1697,702645114888167556),(1699,633902075611559374769184178350),(1701,2150158270771006118245676664365097),(1702,13135149190224514719780),(1703,77378373754333265394868369),(1704,6247232244784786599469680049668102),(1705,14093884489946221633567),(1706,544749234625507592137553805444),(1707,15089733919008555704326),(1709,1035933475532513344),(1710,15436415097),(1711,756688308402839592),(1712,127557309071495),(1713,126458870571104),(1714,14631444613),(1715,103366958029716727928135687),(1716,29318849481636657039179805),(1717,314474553411841525468658655257),(1719,101165338640517),(1720,37781330218940160975044630),(1722,309521885637935051961304064025),(1724,1013430326641557663),(1725,117659019321430),(1726,7932987261437885997188),(1727,10330573015638421454853),(1728,980563363679048018061489979436),(1730,779210706197250184),(1731,68009752068149049088393352),(1733,4685909879623765975069),(1734,4686035998006323879967),(1735,11806208974137992618001),(1736,269902968640626434001976442908),(1743,20771337599841348607198328976205774877),(1744,11437445226701668032534),(1745,120410952949910),(1746,122105418783589787157012497),(1749,121509860581509),(1752,123709756727446),(1753,139653412798585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536816,get4 s2536816 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536816 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5410780fb17f9 0x53c42e813107fa 0x260449f4255873a 0x21742af82051526) (w 0x95441f839d029e 0x3f462784348517 0x213a146ca0501ea 0x8043fe828d0436)) (q (w 0x24a457f893f053e 0x4c412a883f0516 0xff41aa888b126e 0x53e1ce814f10ba) (w 0x279c62081550ce5 0xefc27b8ba30e5e 0x17920aac39d067a 0x2a9a12ac5950b3e))) (q (q (w 0x2f5c1d3428b8ad2 0x2d820d5c2110356 0xa364ae8693098a 0x1172147c3e5074d) (w 0x120c02442cf826a 0x1dc5ed40498afa 0xc7e036831e86b3 0x2d7a1f2c6791309)) (q (w 0x137c2e2448384ce 0x9841bf831e8b8b 0x8c14b861705aa 0x1e7414a82d9167e) (w 0x99c19e824f0c12 0xc7e20b8aae852b 0x304a1bfc1070af1 0x55a20bc3f11446)))) (q (q (q (w 0x2e2461b457983e2 0xec61e883b08d9b 0x9c236ec63109c9 0xcf424146ff9782) (w 0x159e2ca85668907 0x212661b873112bd 0x144a091c0290245 0x17a62ab86830bd2)) (q (w 0x11a2425c5a30a61 0x1e24675445388a6 0x13540ed487188f6 0xd045a6488b83be) (w 0x17c028846a9143 0x11045ca862a9153 0xdbc19a861517ca 0x2eb2220c4fd0d5a))) (q (q (w 0x357445dc60f08aa 0xb7245ec44109fa 0x307c65648bf8662 0x11f4005808313d2) (w 0x152422f443d887a 0x15ac6178a6d0b6e 0x1ab423e848107ea 0x22f4005800f09fa)) (q (w 0xbc30789e89187 0x1594536851308be 0x10fc00584fd0022 0x231e2288990918b) (w 0x1046208841b17c5 0x2b2c20881950cb9 0x133c4d785d9043e 0x2c27e86ad179a))))) (q (q (q (q (w 0x10fc46288c70882 0x10440ca8bac8823 0x153c2ed441189fa 0x230c208441b8bb2) (w 0x19dc3cc4411917a 0x2b8411885d0899f 0x10cc3fa8c7d099e 0x123c00b801b0556)) (q (w 0x1ab41f18c6d1802 0x10d40ca8468899f 0x5c00d85d18866 0xd9233bc4fd091e) (w 0x22c23fac051009e 0x19c245eca730c76 0x181445e48c399b6 0x13f43568671117b))) (q (q (w 0x23265fd881a918b 0x10c45fa88cb903a 0x19dc5fc88c5066a 0x9e444744318d5a) (w 0x18ac15e82e70c8e 0xcd430a8c97191a 0x2fe446146778d5a 0x1ab44f684870cee)) (q (w 0x1542218c431099e 0x1ab42438c6d0cee 0xcd43e1891c899f 0x1ab445e84fd0d5a) (w 0x133c5b7867109fa 0x11a2218c4110862 0x51409e8d7d086a 0x6c2198468899f)))) (q (q (q (w 0x133c6d88703002e 0x36c43814677921a 0x19da3e1c13d15a6 0x268a0cac4fd032a) (w 0x24342478ca10b22 0x10443568431032a 0x10ec0808512832b 0x643d582430ad6)) (q (w 0x2e6c3148d468863 0x11f41ec8c9b07be 0x22fc2678c4687b3 0x13f4356836f0c2a) (w 0x26f42188d5d091f 0x51409e847e899f 0x350a0a2c431099e 0x90c57489cf0462))) (q (q (w 0xce46c344318d5a 0x22fc46c8646899f 0x185450983c1192e 0x11f4356836f066a) (w 0xa0c1838a8a8783 0x641e0854906da 0x16dc1f181010e7e 0x2ba44e78c2f0462)) (q (w 0x10c412183f50ad6 0x65423e8481028a 0x316a080c6ad0822 0xd4a0a2c12901ea) (w 0x6561d1895305ae 0xc945cd83a715ed 0x155c5ff42d78426 0x1c4439d83d4860f)))))) (q (q (q (q (q (w 0x1de452b834a8783 0x317c3f387e30d92 0x171c641879287ab 0x10c63328bc68823) (w 0x2bd43e380e30bd1 0x1fda2f4c24f0f3e 0x10c41a6467783ee 0x1c4621d8c7c8863)) (q (w 0x132e12789e70995 0x1cee26585571535 0x29221efc3df15e1 0x84c40147c79506) (w 0x17342bf855f100a 0x2e2a3fbc1e70b96 0x13f425448bd8406 0x23161ce8b008953))) (q (q (w 0x13921ebc1f307ad 0x27c44ae42fd85fa 0xbac31548cd983a 0x23462bb8bb4919f) (w 0x2a72330c6610d11 0x36ac1c948d38f2e 0xe7462043938022 0xd0e1da834291ff)) (q (w 0x11bc2ff84a308e1 0xbce17983908947 0x29842e081210245 0x100c27b834b069a) (w 0x1cdc36489730ef2 0x1f9c3f087e30e9a 0x48e61f8725149e 0x266a3bcc9731681)))) (q (q (q (w 0xcf41444901898a 0xc4444986268513 0x1d7c4cd87b30572 0x1a4c2a3849f098a) (w 0x29844a68687138a 0x19e414487db0fce 0xe7419e83550296 0x151e07d8a2e8297)) (q (w 0x52a3d9c1311655 0x7ec6b8414b877e 0xfdc0f04893877a 0x33cc5d641e1816a) (w 0x241664488b687ef 0x128e027805b0945 0x2aa482c9051149 0x2ae06980cd05be))) (q (q (w 0xa72066c731113d 0x33427b429d8736 0xef46b840cd8cf2 0xe8c651868685bf) (w 0x29840ce834c913f 0x6761d0833d053e 0xe8642e859b1239 0x35c248cc13b0a61)) (q (w 0xefc5374937877e 0x10fc263494d867a 0x342c5e48c7c92a7 0xff44268cd3065e) (w 0x11ac09a8c8e92bf 0x35724c2c5330756 0x1294535499188aa 0xeac4c281350e82))))) (q (q (q (q (w 0x202c21d89910a66 0x168c63e86730a7e 0x2ce46ae43ab9172 0xeac4c8c8b5130b) (w 0xeae45c8967116a 0xeac4d5cc051155 0x151c63e43ab916a 0x89c19c88d693bf)) (q (w 0x278e601880a91af 0x26442d485a313be 0x259c6d58a6a9323 0x176c2ce87b693bf) (w 0x164c2eb49f18bb2 0x27c427587b718fa 0x22e4355823115d2 0x1eda2ebc3ab115a))) (q (q (w 0x27de2cc89a3121a 0x27dc45588b11845 0x1aac15585d71016 0x21b445c83ab115a) (w 0x19542db43ab916a 0x181411889af13da 0x1f84338880b12e6 0x6e44228ae50a7a)) (q (w 0x22ac45b867912be 0x228c35683ab0d1e 0x65a2ebc8b50202 0x268c45885910e22) (w 0x22d42eb86ad0f6e 0x22d232ac8b50ce2 0x204c04747118ce2 0x1c443028bad08e2)))) (q (q (q (w 0x6242cb844f0462 0x13f42eb865515da 0x2ce4458408f8d5a 0x23c45689ab116a) (w 0x315c4584189916a 0x2eb423880770e82 0x133430284e7116a 0x23c45689e30312)) (q (w 0x23c45689ab116a 0xf444be4189916a 0x6260c487108baf 0x1d0232ac44f0f65) (w 0x202c09a812b14d6 0x19cc6ae853f137a 0x315c09a87408e23 0x204e6ae87b3937a))) (q (q (w 0x22d404787111159 0x1c4444489848e23 0x6e40c4868f116a 0x22d44d583ab011e) (w 0x7020c4c08f115a 0x19cc45a41c18c1e 0x60c07087408e23 0x10ec0b58c7d00ee)) (q (w 0x29ac22680fb179e 0x4c44de8d5c8307 0x14e4455853f1016 0x22d40c4884d0e22) (w 0x2802047c08f115a 0x5a20c4c1111362 0x1164458471195b2 0x144c475807713ca))))))) (q (q (q (q (q (q (w 0xdda3a0c6050876 0x21b60b9816b161e 0xfa441c60f1105 0x257e45288eb873a) (w 0x31f24d5c5ad1619 0x33bc1a649b18b56 0x100c20482f50732 0x19ec2ac8a5093c7)) (q (w 0x188c26f8a6493db 0x8143328a6e93ef 0x22d2500c39b0482 0x34dc01f4a058a7a) (w 0x2134455810f140a 0x79c2ba85a10b32 0x27c635389f10ba6 0xe660fe80eb0731))) (q (q (w 0x352502c6731245 0x47c16f4a2389f6 0x75e0eb830885bf 0x13f43568cf713a1) (w 0x4e43c343098462 0x19e4512413f827e 0xee3a2803a93a3 0x28b22e1c53b0b85)) (q (w 0x34924bac55f12ea 0xef414e4a2597fe 0x279c4b98430949b 0x29dc2ef8aaa8863) (w 0xe7433c83bf067a 0x20fc58a885c94a3 0x206c14e8155021a 0x206a0a7c3bf029e)))) (q (q (q (w 0x296c42e85751092 0x23c435689b90ba6 0x1664637414f829e 0x289c0a788de82ab) (w 0xfa14ec93b007e 0x24f449d88df029e 0x26e627e8155127e 0x19c401383371161)) (q (w 0xfc5b6839d046a 0x2dc442e8761078a 0xa744dc82db17aa 0x1ab40f3893d11e2) (w 0x2ce44d185d51276 0xa760aa893f09fa 0x18144588c151a0d 0xe7433883d71373))) (q (q (w 0x53c46f810111e2 0xfc0cb80e31276 0x179421d89cf127a 0x15d42cb85910742) (w 0x13f428a893f053a 0x3dc23f414f82aa 0xbc4b1429d97fe 0x273c21d88f709e2)) (q (w 0x11545fd88f28743 0x21e41d0847f0e9e 0x273c5b888f111ee 0x97c2658b808743) (w 0xf6445a836d0c12 0x250c2ee86ad091e 0x13c41d281011276 0x640068ad7007e))))) (q (q (q (q (w 0x1d3c22a844301b6 0x4044aa448f939e 0x210a247c48f0e9f 0x123e4f5848f0202) (w 0x4044888b6d1085 0x2b5c4ab487996e2 0xf645ba49638202 0x93c26580110e12)) (q (w 0x18142c8852b00da 0x27a42e987ff116a 0x13f435685090882 0x258c347890d08aa) (w 0x29ac411893b112e 0x1d3c43c803f074a 0x244421f8513005e 0x29b21eccb710202))) (q (q (w 0x40448883d909fa 0x123c3e143d996e2 0x208a1ecc3d90032 0x11064ab886507ae) (w 0x123e16d861b0ce1 0x15d424783d71195 0x1f3c2208db3091f 0xe844f580e301ea)) (q (w 0x15d42cc8455139e 0xfc5138ad30f86 0x132e1ec82db0032 0x1dc453684551841) (w 0x14ae27884cb16e2 0x1dcc53684551b65 0x12d432685d28e9f 0xbc01a848f08e6)))) (q (q (q (w 0xfc1ce80e314d6 0x554295874f0876 0x13c44e783d90742 0x11fa247cb710996) (w 0x2dc4265848f1136 0x14ae21d8196891f 0x208c25a86211ad5 0x244433c8a6b006a)) (q (w 0x123c4ab895510ca 0xe8401f81550a56 0xb6c278843b139e 0xe8626583d916e2) (w 0x11cc11a8651019d 0x30427e85d30baa 0xbc01a818f058a 0x4428985910aaa))) (q (q (w 0xb6c5b68a6b087e 0x132c1ec890d16e2 0x2fec48842c58742 0x2dc416287610f32) (w 0x20ac30042c58996 0x24341d082c50bd6 0x79c49b88f2858b 0x268c2ea89470d5a)) (q (w 0x23842c884fd02aa 0x40c4a282c51056 0x20ac2c88531007e 0xe7412188f28743) (w 0x279c29b8c411082 0x87c55a43d98e5e 0x13dc1e888f310be 0x26e4338448f92fa)))))) (q (q (q (q (q (w 0x14c42cd885f186e 0x23841ec848f0206 0xfc4a284f1058a 0xf664e780e30876) (w 0xf661ec8155128d 0xe8648683a10c01 0x65c1d083d91285 0x14ca0cbc3a10876)) (q (w 0x10d21d0c457175e 0xf6653580f513fe 0x53e0cb8bfb029d 0x29ac07a89ff08fd) (w 0x11cc32684b4891f 0xbe6a1802f006a 0x27144328c2f11ed 0x1c844b58983186e))) (q (q (w 0x2894421833d131a 0x2554411895711c6 0x55401f82c5029e 0x13c421d83a1091e) (w 0xba01ac197139e 0x14c406d8147162a 0x123c01a857507ea 0x13c421d89cf0742)) (q (w 0x42017c197058a 0x14c46a181c70aaa 0xd6626802f121a 0x51c6d8845b0a65) (w 0xb140a3c90d0fda 0x36c400d4155805e 0xe8601780db1316 0xd21facbfb0ec1)))) (q (q (q (w 0xd61d081550b36 0x10cc2998165158d 0x29ac01787ed07b2 0x5560cb89ff01ea) (w 0x3dc0a384fd1629 0xbc1628155006a 0x10fc0a78910806b 0xbc01a87ed0a26)) (q (w 0x14c406f8554806b 0x243401a801b0b22 0x2254338402f805e 0x1ab419a8c8c806b) (w 0x643818ace828f 0xbc2b585650036 0x55644d8896829f 0x5c65080110ba1))) (q (q (w 0x53c27e890d04b6 0xbe01785650ad6 0x1a720a7c4f311ad 0xbc46d41658b46) (w 0x99408d835a832f 0xcf41cd8ba284cb 0x2f1c24f8626858b 0x107a1d0c39d0d12)) (q (w 0x2aa222dc6a9064a 0x9a2247c95b0dbe 0xcf452487510056 0x9a633889228057) (w 0x12d613486071239 0x2242134cd7b04d1 0x1844253862b05ce 0xdd435486391206))))) (q (q (q (q (w 0x12d448f44cb866a 0x23b449182690996 0x18e45fd891e84d3 0x325c48d44b5923a) (w 0xcd450288170a7e 0x9a447684b50d52 0x1b0a134c9230aa2 0x55a25ac3a50abe)) (q (w 0x139c22944cb8376 0x13cc6b04453802e 0x17c4125445388a6 0x15f408a8489091a) (w 0x2eda125c98312d2 0x3ac6a0448d8d52 0x238a278c1ff074a 0x33b46ab452b936a))) (q (q (w 0x161c2e145379872 0x15f44e045518a76 0xb0a2c8c98312d2 0x174610a85c389fa) (w 0x30022f8c21d0ba9 0x85460846018d4e 0x19e455d884d0b3e 0x23ac2014627914a)) (q (w 0x21343a683c503ee 0x3044313859f0fce 0x22dc11280071172 0x22942b6802f1156) (w 0x189e01788ab1abe 0xd744518b0f1461 0x1cdc07d807b04be 0x22c43f3880b0bfe)))) (q (q (q (w 0x133445c8b0917f2 0x1c42684d309aa 0x13b41148d150baa 0x22dc45286270fe6) (w 0x19c4302802f1156 0x1ee047856d0332 0x9f41e2830f004d 0x9f610d8d5e8453)) (q (w 0x22dc0f38229109a 0x21340f6822886bb 0x24141ae85d50b3e 0x1c45c808f114a) (w 0xbc45588b709d6 0x202a003c07b105e 0x2ec29e828100c2 0x261c26c8673109a))) (q (q (w 0x12ac02888b90b9e 0x33c44528905047a 0x23c22888c7160a 0x181401788ab116e) (w 0x13ac003855700f6 0x1e33888b10c76 0x21b417480890151 0x16dc2a981af0362)) (q (w 0x96411285d50306 0x202c27e8b6d01f6 0xbc45586730a7a 0x1a3c04780070f6e) (w 0x7b427e822880a3 0x20bc01788ab116e 0x213413e8d7880f7 0xbc455890500f6)))))))) (q (q (q (q (q (q (q (w 0x14604788a500a2 0x1ee40587410ce1 0x14463e86730a7a 0xbc45580070f6e) (w 0x27c403d405189fa 0x31f44e780e312be 0x22e427e8c6f0b26 0x1edc45b808f00a2)) (q (w 0x1463e08007800e 0x320c33885df115d 0x1c456855f073a 0x4dc4de88b080f7) (w 0x1d144ad86711146 0x202c4c0884d00f6 0x22b42af8c031682 0x22e402888ab000e))) (q (q (w 0x1ee1d588a5073a 0x14fc40589df1025 0x1c4c888ac8153 0x20bc45c80511156) (w 0x174245407b80f6 0x2ee2b485a3142a 0x22ac00380a91159 0x16944d840a980a2)) (q (w 0x8a62c18b228307 0x4c40c18bd517f9 0x22946c6884d13c2 0x202c07d8547011e) (w 0x28b441786730a7e 0x22ac00388ad00f6 0x22aa03dc03f00a2 0x1eca13ec051130a)))) (q (q (q (w 0x172426d8d5d1176 0x2294102827d0aea 0x19cc29f880b011e 0x22ac00388ad0abe) (w 0x1ec3ec879700a2 0x22941e2884c8503 0x151c047895d0306 0x9f440588b90aea)) (q (w 0x22b4339853f0152 0x260c02888ab000e 0xa04417807b0fa2 0x47c1624007916e) (w 0xf1444c4051877a 0x1c45a407b9612 0x2964023897c800f 0x12ec1ce8710811f))) (q (q (w 0x31406384088153 0x31e3678098818b 0x1420c1c375000d 0xa2c3f8405183da) (w 0xa061e3897e84fb 0x25ac4c182fb14b1 0x35e457042fb879e 0x208a1aec421139e)) (q (w 0x197a1d5c36f1186 0x341c26d827914aa 0x14e433787f70c0a 0x2b9c4ae87e50f2e) (w 0x12ae4048a4f1006 0x341c13c8b13141d 0x1ee404282ac8977 0x2072156c8091626))))) (q (q (q (q (w 0xd8c13c853315e6 0x12ec5b882ad04be 0xcd401f84ab102e 0x1f8c0a683ab1036) (w 0x40440c858312ba 0x20941d983e1100a 0x208c46183e3104e 0x223c17281ac855b)) (q (w 0x9e44018a13141e 0x181466d8d07149e 0x209429c866f007e 0x20620d6c8271046) (w 0x163441181ad0202 0x232c41141ad904e 0x70432484688957 0x2e6422a83630c1e))) (q (q (w 0x6b440b84ab137a 0xab42068413082a 0x202464d83b30756 0x6b61f0880507c6) (w 0x32432c83370fd1 0x336c270835309fa 0x177c40c87130eda 0x127c5b085bb0e2e)) (q (w 0x2f1c5308ad90c42 0x260c4b986d50d2a 0x10043a187450e92 0xae417b82ff0c66) (w 0x181433c881f000a 0x206a064c62d073a 0x66c1c241c18bbe 0x7045e38a770fb6)))) (q (q (q (w 0xe7419f8b03188a 0xe842ef819e8337 0x25cc2018bc714c2 0x1a543f387e10e9a) (w 0x139438d84c50f6a 0xe7433c881f0336 0x170c40c419b885e 0x260c34a85750b7e)) (q (w 0x2f1c53b87d103ce 0xab61ce86790382 0x320c20185c10ac5 0x1a543f387e10e9a) (w 0x11d423c84c50f1a 0xab458184e50e36 0x19e440f819b1006 0x19cc21780c9073a))) (q (q (w 0x1f5c3d085e68337 0xae620081d105aa 0x2b6424f84c50e25 0x25cc6418695178e) (w 0xae43a187451306 0x200c2b68513086e 0xe7433c881f000a 0x240434a42b99032)) (q (w 0x241c4c1855b0ac2 0x19e461e81ed0e86 0x38c15c42d5873a 0xab41a583530cd2) (w 0x20146c682d51006 0x3240cd82cd192a 0x10bc1ce881f1012 0x2044338803f0ce6)))))) (q (q (q (q (q (w 0x23241d98005035a 0x154c1c381b08193 0x134c1858ae107f2 0x140c05187570cb2) (w 0x7dc56487e9054e 0x28e0f388110372 0x28c40284fd06b9 0x67c40c80e31006)) (q (w 0x7042ab85c106a6 0x298418781e70c42 0x25cc2008403178e 0x1a4c3f387e10e9a) (w 0x19cc1ce842f0192 0x23243388605007e 0x1a3c0d688110766 0x301440b40a38cf2))) (q (q (w 0x31d444184551032 0x202466d82791926 0x28c41383ed1a0e 0xdd44fc40a38ce2) (w 0x66e1018a648193 0x67e076806b19c1 0x34620d6cb250d29 0x9a449341c1842e)) (q (w 0xab615b800684d3 0x2c5a15bc66d1885 0x4d448842b9971e 0x2cc48842d58256) (w 0xbfe27787f085ef 0x2972185c53916d5 0x8641ac435d8cf2 0x1d603a800686c7)))) (q (q (q (w 0x1a321bac58312e9 0x14ca1c2c3a50abe 0x2a7c09a83a193aa 0x2a7a1d5c8f502aa) (w 0xeaa1fcc78f0f56 0xeae47a83f9059e 0x541fcc8f50741 0xacc003440d826a)) (q (w 0x2724698801c8567 0x14cc2da8103150a 0x194c00382670a5a 0x11bc23586150c9e) (w 0x10cc24284350916 0x1d8415b81550f32 0xfc01788f5081a 0xada209cbb30a2a))) (q (q (w 0x1d7215bc51518ae 0x4dc11b44158b52 0x227223ac42506d2 0x18e40b284150a92) (w 0x20f220ac8870d52 0x6240f8870b14f2 0x3220c4c9311236 0x62440c80c9811a)) (q (w 0x149c2218c4904be 0xfc4be87350d82 0x47c1d98b6b000e 0xf8c46e891b10b6) (w 0x195c17388cf0966 0x1fec49781c90c72 0x15d43078b470a02 0x154c20a83e90b66))))) (q (q (q (q (w 0x1aa45fa889d0eba 0x626443854916fa 0x14f440c80c91a35 0x183c32b82e70312) (w 0x221c5be86a90c72 0x246c1f3892f0392 0x1a7c49483e3082a 0x1272064c6a90c72)) (q (w 0xbcc52c4189823e 0x169444e41f18e6e 0xc5c38d42f38b56 0x208420184090772) (w 0xa406c4407880e 0x743fc825881b3 0x201200ec1290266 0x200a20ac1fd03da))) (q (q (w 0x2e5a20ac4150a42 0x82c3fd44799496 0x83440c449d8fd2 0x7f441144ab840e) (w 0x19c449744bb9086 0x13360178932898b 0x8c43b3832f07f5 0x2dac3b043fb8aca)) (q (w 0x1c5f9891089b3 0xafc3b0862b028e 0x24420a3c43b0866 0xbc3c382bf97f2) (w 0x51e2198147048a 0x138630288391a11 0x19ba275cad913d9 0x184466f44e189c2)))) (q (q (q (w 0x13b60aa82451012 0x556219866d02a9 0x13b4003830b1221 0x1d840a387bf0866) (w 0x19cc488430b82aa 0x1efc0aa830b0a76 0x18540034147828e 0x15602a81d682ab)) (q (w 0x4fa0ebc5991019 0x166c179413f8286 0xc2e255849c85e7 0x13d20c3c2c9030d) (w 0x3fc1c942c98422 0xe4e28184ce81ff 0x1232219c3e708b5 0x185c3d8445b87ce))) (q (q (w 0x127630c899a891b 0x20c2255c42b0d01 0xa3c0d5442b8856 0x133e29d8ab08357) (w 0x35aa218c39d0861 0xfac02b44ed8cf2 0x8e304802280af 0xa1f5c6791665)) (q (w 0x106418f4003849a 0xc7e2f4873a849b 0x1a194c329000d 0xcb4003432b8656) (w 0x95e12b8006865b 0x1a19ac335000d 0xdbc00344ef8c22 0xcde19b800686df))))))) (q (q (q (q (q (q (w 0x1a190c321000d 0x21c00342a18542 0x22e0458006810f 0x1a046c08d000d) (w 0x1f400340818102 0x1e603c800680fb 0x1a1b9c373000d 0x9cc00342a5854a)) (q (w 0x9d613a800684e7 0x1a13dc27b000d 0x214003427984f2 0xaa61548006810b) (w 0x1a13bc277000d 0xad400342af855e 0x1e1588006856b 0xdea141c2870505))) (q (q (w 0xa1c1bc42b1850e 0xa1e143837686f3 0xad2146c6170519 0x2342374377866a) (w 0x15d4081879486f7 0x14fc21a852d0a66 0x554045846c89eb 0x18c26d84f488db)) (q (w 0x1f14104846f08d2 0x22741bd87b908da 0x10d40a381551296 0x11b6242848b08fe) (w 0x11fe46a82770ed1 0x1216046815508dd 0x10d45e283f50f31 0x122e0c18a8487eb)))) (q (q (q (w 0x66e1d2855f0335 0x9160a88c1b0489 0x51c12284350909 0x19c43068760828f) (w 0x2cd20a3c911028e 0x91c42b878f086a 0x1dc451e89071526 0x1efc29f8910848f)) (q (w 0x10d60a387b9005e 0x11b226cc91109b2 0x244421a851509c2 0xdbc1b2446d89b2) (w 0x124c69e44d984f2 0xe9a14dc29b052e 0x28741b2841d04e6 0xd541b7814307c2))) (q (q (w 0x51c15f87b88927 0x109215fc46d0f0e 0x27cc68944e186de 0x157443844f5840e) (w 0x1afc38f886f063a 0x3b407286b50d6e 0x82c1ce84eb0faa 0x13ae60e82f50a76)) (q (w 0x3b40ae8025069d 0x9e42778006804b 0x2fe4492415d866e 0xaa4589846c869f) (w 0xdbc1bb40318062 0x4bc19b82388553 0xad44f481731b56 0x10fc1b98a6b1ade))))) (q (q (q (q (w 0x234159446d8552 0x13f45c1452186e6 0xd9c12b8c9a8a73 0x2cea2b1c36f0566) (w 0x1f406a459b86e6 0xafa03ec09d0656 0xcdc511432b84ee 0xcb419082ca8b6b)) (q (w 0x11f444b8abc8643 0x115c5ec45bb890e 0x23409b816f0dfa 0x2c4a945c186e6) (w 0x2340aa84708b87 0x25541ce84408b9f 0x35402680d08883 0x179e0408b8c809b))) (q (q (w 0x2d5c0b88133057d 0x17a43fa82be8bd3 0x17a403a82be8c23 0x50407982be8c2b) (w 0xdc41118bd10f46 0x3dc15f4141826e 0x15942b58ae08c33 0x18ce03a840c8c4f)) (q (w 0x40c09b85d711b9 0x1a5433c89308baf 0x1cdc2ba83d10fce 0x4dc2eb852d11ba) (w 0x24a2296c4550a66 0x186428945d797e6 0x36c289461996e2 0x21444e87bf0a9e)))) (q (q (q (w 0x11bc27984e700f2 0x2f0c44e40db88d2 0x216c424893312ce 0x10ec6be82f311ba) (w 0x11542ba80db087e 0x183468189bd1672 0x14f448d88870c0a 0x138206dc53f1252)) (q (w 0x36c33844e187c6 0x144436b454f9262 0x1efc29987030aa6 0x10fc21d8d7d0a62) (w 0x2ffa288cb71110e 0x5544f246499b56 0x275403c8bc3113a 0x259c32488870f7e))) (q (q (w 0x175c29f853d1236 0x192405d464d93d6 0x193444e40bb92ce 0x14f448d89670176) (w 0x259c44e464d910e 0x358a327c8870176 0x19141d3465388b2 0x23bc4fd85fd0362)) (q (w 0x221c4e4882d04be 0x177c5294645867a 0x324477839d178e 0x1b0429486630ce2) (w 0x1cbc39a89e712e6 0x40c09488dd0c8a 0x61450a80e10aea 0x118432983f508be)))))) (q (q (q (q (q (w 0x246c49488870886 0xfc324864f1262 0x29fc42d8569089a 0x38607d8a2f113a) (w 0x24a45e28bfb1255 0x60c0b940e181c2 0xafa0c2c8ef13f6 0xb7c46e81330252)) (q (w 0x5cc0b781e713fa 0x79c16f89fc8267 0x181451c8d0287eb 0x6e416f84790ce2) (w 0x4b409382be88c3 0x5ac23087ee825b 0x4cc1b988dd07ea 0x131a099c08d030a))) (q (q (w 0x10fc612815508a2 0x3ec04681330016 0x4ce24389311236 0x4ca0c2c37114cd) (w 0x28bc327892917e6 0x206401f80e101f6 0xef459640e18c9a 0x22742d4852e8267)) (q (w 0xfd642588870e06 0x2c5a070c0e1125d 0x25ac503835b0a3a 0xcf45b1872104ce) (w 0x24ba230c6090bba 0x198458b44c78bae 0x1c843648a070fb6 0x13144e5892e8a3b)))) (q (q (q (w 0x73c0e686a48c8b 0x303c693816f02e6 0x116413d85fe839b 0x1fec02a8d38839f) (w 0x1c8c0f3820117fa 0x291c44e8a8f0766 0xfc0e68bf714ea 0x73c6938b6704be)) (q (w 0x234498806111ba 0xff4070883d0c72 0x24ac263860510b6 0x15649786710c8a) (w 0xdac236812915b5 0x9e41b98c4919e2 0x349c01f805111ba 0x221c2778639039e))) (q (q (w 0x358c48d808d107a 0x2c9c21f837a839b 0x358c27789bd08aa 0x271a0e6c92f039a) (w 0x13ec067427b8102 0x15426381cc89f7 0x2e3c52c405581c2 0xf8c31688dd13de)) (q (w 0xb9c20f86570766 0xab412e825f05c6 0x24ac68185c3056a 0x324354833502aa) (w 0x60c01f808d1252 0x154477892f098e 0x22fc09a83f4839b 0xf8c0e483e7050a))))) (q (q (q (q (w 0x72635480c9125e 0x11d44f284570509 0x1f2c5bd85a3113a 0x107c21282e3045a) (w 0x245c15a82ad0392 0x324443808d02aa 0x60c354833513ae 0x7264a782848193)) (q (w 0x23bc26380e10191 0x206202ac1cd00aa 0x19c4497805501b6 0x15601f8931125e) (w 0x24ba064c53d125d 0x2682070c03f0a9e 0x144a0e6c183011a 0x24ac22b851107b2))) (q (q (w 0x113c10c888908aa 0x23bc070881917aa 0x349c5e8422d80aa 0x38440c8457045a) (w 0x206409b853311de 0xf4206422d81c2 0x18ca01ec3710016 0x358a1ecc00b0306)) (q (w 0x4d449783e7937a 0x35921fac0e11032 0xafc5d681311b46 0x315c22a860f10b6) (w 0xfc02a89330a5a 0x10361fa80e11032 0x101642d899f0809 0x221222bc3350559)))) (q (q (q (w 0x11d607088190106 0x10a40c1808d0825 0x23bc497822d11ba 0x206423a840d1256) (w 0x2d4c59e441381c2 0xf445b489b30e66 0xa5c0318d27080a 0x99c494824f05b2)) (q (w 0x154499860502aa 0x206401f822d11ba 0x24ac1fa88ef01c2 0xae45b442d9881a) (w 0xd5c5c780dc8573 0x60c19a82b504be 0xcf430385dd0572 0x8b446e8929007e))) (q (q (w 0x23bc0708819125e 0x104c221840d1256 0x10a404640dd85b2 0x38440c892f01ba) (w 0x24ba06ec40d1256 0x216c09881cd0852 0x15449980dd07a2 0x2374206892b11de)) (q (w 0x3760708819045a 0x7364948bf30119 0x8b60708819125e 0x60c1b18d2702e5) (w 0x216c4cf84c50c1a 0xfc02a893310ea 0x37448d89291262 0x38440c88ef125e))))))))) (q (q (q (q (q (q (q (q (w 0x9e415440dd845a 0x24a4302860d1a06 0xca42b1825c8573 0x13bc13c82b50566) (w 0x237415c867085b3 0x23bc497822d01ba 0x1ec19b847881bb 0x18413c885b056a)) (q (w 0xdcc33886051a06 0x24cc498839d17e6 0x8b606e892900aa 0x246c33887051a05) (w 0x1f6a116c03f045a 0x5ac5e3810319f6 0x294c0f380e30bbe 0x10bc528839d11fe))) (q (q (w 0x19e43388607007e 0x23741df89291262 0x37402a8933045a 0xae65de85e8845b) (w 0x2062116c22d125d 0x33a070c22d01c2 0x16402f8007193e 0x2c2808ba9066e)) (q (w 0x25340a98ba28017 0x24c202cc33d077e 0x22c1858059073a 0x15449980e10bae) (w 0x24bc01f881901ba 0x16649780e1039a 0x2143df813d07cd 0x38402c88dd0bae)))) (q (q (q (w 0x1dc0704059925e 0xc2c14c407780b2 0x1cc133860b0ff6 0x23741df807700f2) (w 0x1174029892b1482 0x24cc4978059009e 0x38403180dd00aa 0xda41818282809f)) (q (w 0x206202cc13d1626 0x23407040738192 0x13c48d8073098e 0xab418082b2809f) (w 0x1de027867280e7 0x7c464340c9925e 0x23c20083451772 0x1d341dd833d0512))) (q (q (w 0xad2047c6c90e6e 0x341206ec27909de 0x4a45a540e1872a 0x73613b836a82a7) (w 0x26545d882f90981 0x19e42ee86310d26 0x189412885e283e3 0xe8c3128acd045b)) (q (w 0x178c1a4868a8533 0x199c331879f12e6 0x311c02d82828567 0x10cc19a83311a1a) (w 0x2d8a141c3e3083e 0xdbc14142f98d92 0xc0e12b80068603 0x356c19a808516f6))))) (q (q (q (q (w 0xaa2185c6050c06 0xcc603c815504ee 0x73e0aa8639039d 0x2d221a2c2e304b9) (w 0x4dc5a5434987d2 0xf9e139836686af 0x32c21fac7cb0865 0x109a13ac4ef04ea)) (q (w 0x3172202c1830462 0x5c15f440d8306 0x25e4008c0110036 0x2ba41c383af07f6) (w 0x9145428405081a 0x5e19a81830462 0x5141b885e70c29 0x167c008401b8462))) (q (q (w 0x28342064245865e 0x60c202801b055e 0x2ba412284ef066a 0x421c3c2310bee) (w 0x2ba45f3859d0b26 0x176c2578010875f 0x16da1fdcaed0836 0x106c539824509a6)) (q (w 0xafa122cd0b0bb2 0xab203ac0750102 0xcaa040c2e105ce 0xb1a170c36b04ae) (w 0x2dc00842c786e6 0x236417082ac8657 0xc041f383a685c3 0x88c51f430187c6)))) (q (q (q (w 0x4c4425801087cf 0x2bbc2f4440d8caa 0x104e112808d06e6 0x26ac2d382dd0021) (w 0xb76354891707d2 0x2340a9813705c1 0x12cc32f415386de 0x8dc280808b019e)) (q (w 0xcd448b82dd0182 0xc2211bc6a902aa 0x2340c182310952 0x4e41b642e182aa) (w 0x1d419080dc8273 0xdac1b3812907da 0x17f2184c27906e6 0x13bc31c832184f2))) (q (q (w 0x594321801087db 0x13bc25386390d52 0x59619a86a90c72 0x1a9c31c85a10d39) (w 0x109e3d186108837 0xa22214c3e31a9d 0x35bc1fc4289873a 0xfe61b98137011a)) (q (w 0x640078015057d 0x27544f58702801f 0x3c4b386490176 0x22540818892802b) (w 0x1cac2988d5b0c36 0x19ca00cc6711a06 0xafc0958d0701b6 0x14c402e81c90616)))))) (q (q (q (q (q (w 0x641fe8b7b057a 0xfc00786710e56 0x340c6018d068033 0x644c0867100bb) (w 0x1aa427040199672 0x15602a867281b7 0x19c400c8bd500b9 0x206a00cc02f1672)) (q (w 0x3f40a3405d97e6 0x5540468a46828f 0x1d142ef87788393 0x168c0e480108617) (w 0x232a219c0190b52 0x10ec279846908aa 0x168c008843302aa 0x20d2219c0190b52))) (q (q (w 0x115457c4475873a 0x19c430184f308f3 0x16a42d180110876 0x2d6a219c4330032) (w 0x55423944a984f2 0x119414e8d42895f 0x11a42518085094a 0x10ec22a89bd08de)) (q (w 0x300c219429d801e 0x6600c859900aa 0x844489832b01a5 0x1bca195c33700ab) (w 0x1232219c6311aa6 0x278a1f8c3f115be 0x1b9437589e70e96 0x1f9c5ae8b4488cb)))) (q (q (q (w 0x1ffa237c79b0f5e 0xcae5c386990656 0x4cc1de86b11555 0x289451787f0891b) (w 0x3c5b989670176 0x210c2ab89570947 0x129a252c9550abe 0x9cc15282a10c8e)) (q (w 0xdfa150c36d06d2 0x253449b88cd01da 0xa96105839d077e 0x3ec10785c117f9) (w 0x2dc45f4891086ff 0xdfc41182a511c6 0x36344328bff1662 0x25241fe8557094a))) (q (q (w 0x157c421855d121e 0x4cc47142a592aa 0x14cc5178ad501c6 0x259c00a80bb0fe2) (w 0x3c39281fb12ae 0x3c64a8368802b 0x238c5f483a086ff 0x26f44ab89430046)) (q (w 0x544328b310946 0xe744218bff1276 0x309c3a84015801e 0x3ec40e43a1849e) (w 0x157c00a44a59082 0x564aa82a50aae 0x100a152c2f90f49 0xbc49742f996fe))))) (q (q (q (q (w 0xe8c3794015802a 0x2a6414781de8807 0x3c109813b02fe 0x2ffc29a8910851f) (w 0x15d42c18865051e 0x210c00a88f70aae 0x275429744a78abe 0xa3e0078bff051e)) (q (w 0x2c644f586db148d 0x2ffc0aa8b31051e 0x2a640d581ae851f 0x3c10980f702fe) (w 0x1b34147886482ff 0x124e10984928357 0x14e13b80530551 0x238c5ff8331057d))) (q (q (w 0x17e2260c92f0356 0x1d9419f844b0c62 0x1ce43b1850b0eb6 0x1e5c0e189d3097e) (w 0x1f9408586fb029a 0x6b43f387e10fc6 0xecc4a185dd12ba 0x97c13c8175059a)) (q (w 0x2c4c36b8c4706d2 0x130406b80f7027a 0x124c43281f51276 0x14540d588e306de) (w 0x24bc33c890f1292 0x1fc2085c33512aa 0x289421d8c29114e 0x2dc430c8ad5086a)))) (q (q (q (w 0xa3c43286cd11c6 0x155c253810b17fe 0x15642ae801511ee 0x24bc4aa855f1086) (w 0xf844b684c88217 0x2c2c4a1829511c6 0x84c5ff8b31057e 0x23dc2af88431276)) (q (w 0x3fa09ec557002a 0xafa07fc5a50b56 0x42c09e80ff1652 0x208c4aa855f1086) (w 0x4ec54b40ff925e 0x210c07f80f70217 0x3fe49789550abe 0x25542af83071085))) (q (q (w 0x219436688e30e7a 0x2554497882301fe 0x275445387028277 0x2b542998b71144a) (w 0x238c09d883717fe 0x155c07f88650d9a 0x2554347855f1086 0x3fe007892f1046)) (q (w 0x25bc1ca83cd0de5 0x43423d8d571a66 0x355c1d18d328277 0x4ee086847b0276) (w 0x25542af84a31085 0x3fc4ab8557125e 0x21fc15a40ff805e 0x14c42a987f0827b))))))) (q (q (q (q (q (q (w 0x4ac03a414d9852 0x544ce817302da 0x1a0c15241ab81fe 0x26f20d6c79d0ea2) (w 0x6b44a18a6b05aa 0x238c21b893b0356 0x3ec11181410a26 0x24bc4aa855f1086)) (q (w 0x5447b80ff0aae 0xca41bf4015805e 0x3fe1b784930286 0x13bc58c85a50539) (w 0x2eb45bc41ab9672 0x25403741ad970e 0x5dc0ab80211102 0x434135826d078e))) (q (q (w 0x1b4c08881a3034e 0x25ac37586c710ca 0x255c390872905ba 0x25541d289d1131a) (w 0x252400a833d02aa 0x3ac0ff8335121e 0x8da010c00f1086 0xdbc231409587ea)) (q (w 0x12643aa8b368223 0x68c0d3858102f6 0x293c37a898307a6 0x160c3ed87d112ea) (w 0x5de1d28a2d0cf2 0x5dc4ab809501b5 0x2554198811110ca 0x250c01088e306de)))) (q (q (q (w 0xcd44878949002a 0x210c075892f03fe 0xc2010c00f1046 0x374018c2af1052) (w 0x3104471836f04f2 0xe9451687db0d92 0x594277895712aa 0x208c42180eb0042)) (q (w 0x42010c335125e 0x6b204ac5710ad2 0xa3c2b885690e06 0xc0a06dc00f02aa) (w 0x36c0104111810a 0xe541d1871481b7 0x2ec2b8801082ef 0x2ee00784a312ce))) (q (q (w 0x36c43286cd12ae 0x2554010892f1046 0x1aa40b2830081b7 0x1cf20b2c00f06de) (w 0x5ee23e88370c92 0x10fc243844f1849 0x1b5a0d6c649010a 0x2b54488814d01ee)) (q (w 0x594198817b035a 0x8406d88e301fe 0x36e1ce8a928043 0x1e6c2e380a90b99) (w 0x1bac37689730e96 0x15d45c540a98dca 0x21940a1853112aa 0xecc15040ff9b16))))) (q (q (q (q (w 0x25543578b191402 0x50c0d585311852 0x362c4a6886511c6 0xe6c497820b12ae) (w 0x208c075802111ee 0x41c08282ba8287 0xc74061809302ae 0xb4c38a86bb0e3a)) (q (w 0x68c0d382f50702 0x1d1437286c71572 0x255450084b5153a 0xe6c07581430d1e) (w 0x82c4878949002a 0x208c497802111ee 0x2dc45f482468187 0x2a4c48388e310ca))) (q (q (w 0x2ec4ab8955073a 0x540618843035a 0x24bc01088f70416 0x13742e440219046) (w 0x55c08281bd0ec6 0x24e0ff806d0126 0x197c03186050535 0x1ffc2808339019e)) (q (w 0x26b443280c10126 0x252447b86a908b6 0x5f2049c091121e 0x264000806b0996) (w 0x2ae443986d10dde 0x19ec0498a011816 0xe1434484a10c42 0x1f6c0d181a7072e)))) (q (q (q (w 0x1b1c4b38b73038a 0x1e4c4ab87270d92 0x2a743a286e50e12 0xe9425a86ff04e2) (w 0x3ac49d824f12aa 0x252400a884303fe 0x6010892f1046 0x2dc45d38649057d)) (q (w 0x1924598409397d2 0xa544a189bd174e 0x26649d809311c6 0x10e4614801f15a9) (w 0x15143a987510fe2 0x2ec4379817709ca 0x172431183d309ba 0x1e6c5248685150e))) (q (q (w 0x279c3cf89731306 0x252437286e30dda 0xe8c1ca8583121e 0x5412786791456) (w 0x289436b89108187 0x30a40a688890c92 0x33e5b8817b0a62 0x18c3ff80c302ad)) (q (w 0x113c273846b00fe 0x40c56a8649087e 0x1b34471817b019e 0x26443281f512aa) (w 0x208c05d893b12ae 0x30e0008021125e 0x24c47180db12a9 0x36344aa40db802a)))))) (q (q (q (q (q (w 0x255c06d810590ca 0x30c06dc20b0176 0x30e000892f1046 0x1f8414b822904c5) (w 0x1bdc0df41078e12 0xa5c056854b0e0e 0x98c21588770eca 0x2c0c3a883470c46)) (q (w 0x279c3cf8a9b063e 0x1ffc2ee8299020e 0x1fc30280631286 0x139c2348c2508f2) (w 0x10fc24384b7089e 0x33c0818ad50c92 0x7d42c186cd11c6 0x93c04c867910ca))) (q (q (w 0x2ec49d895712aa 0x24bc4878949002a 0x30c06d80e501da 0x8449788230002) (w 0x3ac2f08c408003 0x3c1ee4021874a 0x2b600782ca8133 0xf6a061c00f074d)) (q (w 0x3c1f940db801e 0x50e0078914820f 0x1fe20a6c00f0645 0x3c2a44165801e) (w 0x5ee0078b9a82ef 0x299a0d5c00f16f9 0x3c64d41ad801e 0x70e0078cce837b)))) (q (q (q (w 0x355211bc00f0c81 0x3c1154247801e 0xa3e007838a8457 0xfba14ac00f1509) (w 0x3c54f429b801e 0xa9600786348543 0x29ea165c00f064d 0x3c16b42d3801e)) (q (w 0xaae00782aa85af 0x2752126c00f0499 0x3c00e42dd801e 0x54e0078152803b) (w 0xa0a180c00f0611 0x3c2454283801e 0x61600781848607 0x236216cc00f05b1))) (q (q (w 0x3c1fc4307801e 0xc260368578801f 0x2c72010c10d0041 0xbac02680d109ae) (w 0x10941f081bd05d2 0x1ab42818233029a 0x60178000809b 0xdd2068c0f500e9)) (q (w 0x24e4432410d83de 0x16ea0a6c5750b06 0x3bc00441ef8b52 0x2232004c33d01ce) (w 0x1d14077867d1636 0x90408d811704d6 0x29a4247895b0266 0x255c4c08865077a))))) (q (q (q (q (w 0x243c4a48015053e 0x81419e839b0002 0x13ea174c84312aa 0xc1c11c832d014a) (w 0x29609b8373058e 0xf4411cca4f12a9 0x160c163c84311c6 0x2345d9886512ae)) (q (w 0xc7e000800f0002 0x54c1fa8b730509 0xcd404682b5063e 0x40a889bf02aa) (w 0x8c49d415391ee 0x210c4718955074a 0x255c49781531286 0x35bc02c8910863f))) (q (q (w 0xc7c1b88137007a 0x24bc0a988f70002 0xf1c3d486b8807b 0x18945b482650f92) (w 0x34c430483a50c46 0x24ec43289550f3a 0xcf442180011302 0x54c01e835711c6)) (q (w 0x250c497800111ee 0x18a41968658807b 0x166c139837f0c8e 0x1954098815506e6) (w 0x1e143a2840680b3 0x24ec2a189551536 0x252400a851501fe 0xe6c102800102a2)))) (q (q (q (w 0x2e1c3f880591086 0x195417488e31b46 0x255c39288650262 0x210c1cd89430002) (w 0x13cc5d2891080b3 0x16b44e1840d1232 0x1fc207fc08d02aa 0x7bc4258305014a)) (q (w 0xba447181370b36 0x250c000808d01fe 0x24bc01e805907fa 0x30f41db8780814b) (w 0x315420887450a86 0x15d44aa824f1906 0x5428a8bd51276 0xe6c00081511292))) (q (q (w 0x26044328843040a 0x16405282e911c6 0x24bc0008943007a 0x16609889bc807b) (w 0x53402c82c710c9 0xf4497845512ae 0x401e87050002 0xbc01e8455178a)) (q (w 0x5b40798074807b 0x1d41f340a582e2 0x88c052812b05aa 0xc0a07fc001007a) (w 0x26fc07f414d8d52 0x3fe47b800102a2 0x54e00080fb0079 0x54c5d0810b1221)))))))) (q (q (q (q (q (q (w 0x298c43281310ede 0x88c497895712aa 0x5044718267067a 0x407f803d11ee) (w 0x3fe01e80bb1286 0x3cc16e89e516f1 0x83c0988bfd0ede 0x173a079c001007a)) (q (w 0x1ada085c4e7089e 0x360208bc11b022e 0x1d1408b89731636 0x2424537802904d6) (w 0xe7455587231ae2 0x21940fd83bd12aa 0x1704471833d01e6 0x243c00a8155011a))) (q (q (w 0x24bc01e80011292 0xac49d401587fa 0x279c3cf870d0f5a 0x99c51b872f0e66) (w 0x24c01e4029867a 0x544ab802911c6 0x4dc067894301fe 0xf44ab802911c6)) (q (w 0x3fc4a180150002 0x56017803d0176 0x1f9c39b88c10a65 0xa61e8845512e2) (w 0x1c14471833d12aa 0x5402c886512ae 0x2442015c92f0002 0xac41587cd07ee)))) (q (q (q (w 0x315c22a860f169e 0x42000c001002a 0x1f6c53040158ad6 0xae1df839d0512) (w 0x314201ec39b142d 0xb6c42f40598116 0x442049c92b11c2 0x52c4a240bb865a)) (q (w 0x14ec54640cf91c2 0x24bc2e8886481e7 0x17c207fc57d0b1a 0x45e1648111996e) (w 0x161c4ae81e50781 0x46e2c289691306 0x50610980c30839 0x15a0a9c1870159))) (q (q (w 0xce40bd81811116 0x255202bc21307c2 0x248c29d88e309e2 0x227c44041878002) (w 0x1c8439b88a1004a 0x1f9c3f087d10dc6 0x133c1e48c5f0b22 0x1b2c4ab862d0cf2)) (q (w 0x30c1d4823705e2 0xcf44a4890f0846 0x208c29d88e3022a 0x24ec2ee80011246) (w 0x25dc20141ef92aa 0xcac1048d4117a6 0x25244878487096e 0x208c29d88e3022a))))) (q (q (q (q (w 0x1bca132c0011246 0x2f4c4bb83a317e2 0x14ec08a8d4102b6 0xf241e7857d0cf2) (w 0x5fc57e4289899e 0xa2410487ff0a02 0x25244878265012a 0x15f433c893b066a)) (q (w 0x255c26783c9079e 0x449189550d52 0x359a0bfc8e31046 0x220435e87350d82) (w 0x1f44390889f0e32 0xcf407680e50496 0xf3c2be86790a76 0x2b8a125c4cf0792))) (q (q (w 0x14040e58ac10966 0x5fc10487ff0d32 0xf2412582650512 0x19e4267857d079e) (w 0x252448786a912ae 0x208c47180011246 0x24ec19a81551286 0x255a0bfc9550426)) (q (w 0x7bc1d983e9099e 0x210c109895502fe 0x238c0008923030e 0xcd40aa89431046) (w 0x120c49d417f91ee 0x208c471811502fe 0x5fe4a180011246 0x1ab427e83af0489)))) (q (q (q (w 0x7be0008155030f 0xb4c4f3898d1085 0x7bc6d083790e5e 0x24bc4cb86ad12aa) (w 0x6e447b894302fe 0x208c4718115067a 0x133a0bfc0011246 0x2c8421189570766)) (q (w 0x84c4aa82d3049a 0x9162808afc83df 0x82404a87ff1532 0x31041448265071e) (w 0x13c44218949121e 0x15f433c893b0a76 0x248c26783c9079e 0x92e47188230002))) (q (q (w 0x30a132c2091921 0x1a64280828b1582 0x1af413287ff0656 0x1c6412580e301ca) (w 0x1b8c3908025113e 0xf3c1e487470fa2 0x1aa44ab8679099e 0x2524487833503de)) (q (w 0x84c3078115067a 0x255447184f11086 0x449188230a76 0xe3c19c841c804b) (w 0x1c8453e8adf0ffe 0x133c3a383b30dc6 0xde416986a912ae 0x210c109893b004a)))))) (q (q (q (q (w 0x45419e853b09e2 0x2554307882311c6 0x61a012c0011246 0x183c012892f132e) (w 0x6e447b800102fe 0x9cc04282a8804b 0x1fc421d846882ff 0x9fc2d3845f170e)) (q (w 0x25542af857312ae 0x4491841f071e 0xdbc19a815507c2 0x7be42188f70662) (w 0x255c4aa857d1715 0x210c0ff81ef0d52 0x208c29d802511ee 0xafa0f7c0011246))) (q (q (w 0x7bc5f4814102fe 0xdbc19a815507c2 0x50601288f70662 0x31fc07480c71435) (w 0x71437586c700da 0x1c9c3948ce1033e 0x19d40758271074a 0x255429d824f03fe)) (q (w 0x208c0008923121e 0x196a063c1411286 0x18b431087ff0a02 0x1bac62f8c7f18a6) (w 0x1c9c3948983038a 0x208c29d83530e42 0x3a612780011246 0xf545f5862f08f5)))) (q (q (q (w 0x25dc4f6842d12ca 0x93c29d820900da 0x1ffa0bfc57d0cf2 0x3940bf819f848a) (w 0x108c1c780e901da 0x84c4118949121e 0x1ba2074c0011246 0x82403680570206)) (q (w 0x7be18783390ffe 0x3a40618bb712ad 0x14ec1f081ef0846 0x182400089231046) (w 0x2fa4109893b049e 0x46c37940e992aa 0x1b8c5f883950626 0x14ec6298ce116b2))) (q (q (w 0xdf20f7c06d0412 0x1c3c4c1811b08de 0xe5413182970e0e 0x25dc0f780ed02fe) (w 0x14ec104806d0cea 0x19e414c857d049e 0x2bf20bfc5dd0c12 0x5fc3ff85010672)) (q (w 0x255407486a912ae 0x24ec063884317d2 0x23dc4118949121e 0x250c01283550372) (w 0x31e0a080011246 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14429388853),(1,51509734987502575441508606129801043986),(2,548888),(3,8560081975006121230376),(4,421964425521710937570785373972794387374086),(5,1044914837270880296),(7,118209782161448),(8,14631420108),(10,123709890969806),(11,77380661308229890298028072),(12,17114521721),(13,1013416031312617512),(14,8301859076023881072668),(16,309501634506863773921598185480),(17,38387195256940211869229097),(18,6715330998741965996085),(19,4219176990841382905791989645017120),(20,571993282598685971327188615199),(21,38388006873149807222235177),(22,7674638256168252850309),(23,1843415),(24,4706091021331889414403708922437672),(25,887310291930628229),(26,126456051998774),(27,17047003262),(29,15348254055017117622289),(30,96718751479049957876867101),(31,52),(36,4259907860301326860611455543664248167953219660),(38,8301904129064732852369),(39,15033172057),(40,3210026233041367851037),(41,8560185572642232786984),(42,65894131807252909323853960),(43,7121267468501146378390),(44,1044958821762605096),(46,83571004219416),(48,8523220008207064735809),(55,19948751844240868136501252),(56,828749752879423623),(57,574473698252265853157117050920),(58,84122438541352),(59,15033376864),(60,9195020328),(61,38388006850631809420754975),(62,7674624745369370665000),(63,114362498031749),(64,8744801627218558124072),(66,9195003944),(67,84122371432488),(69,9731907624),(70,10268778536),(71,8782545827966073633790317451190319),(73,8486470603907814309918),(74,14832746653),(76,140200686117036),(77,55314223019132888737226872),(81,7047480478460130828312),(82,6789122481387425939496),(83,8117504253867792375965),(84,5699666612955786457115277891379232),(85,515044717463179285298995593348),(86,12483674284),(87,1148541613997547677),(93,1044930232446918696),(94,62266801009150399167463567),(97,106115557081245),(98,11806281034482084618249),(99,69519101377069737751085109),(100,1835104),(102,38388006954214600514904086),(103,69519949814697239953973289),(104,84122639867944),(108,1365185175439756402694),(109,9445602263833815285919),(110,8523224525002375233576),(112,1387177408666705940),(121,8377209640308586640280944152076313),(127,8191061503695580291159),(128,123708011634809),(130,5829743150422102122549),(131,140200551833772),(133,118211392774184),(134,38388006895676051561898013),(136,68010194857576206630527096),(139,557139516273061621634534793336),(141,4605276767710307110355549536781848679312359449),(145,1416267477408951249535312181486815401545711640),(146,869295893689606294),(150,87421443301508),(153,19647258425753687946420244),(156,855784545655709843),(157,11419163603659476353200405990188287074855647649798),(158,70124486687155874228633640),(159,824246153117728854),(161,8560113493055814828164),(162,869295344135118995),(163,84122639941766),(164,7895918115861831000198),(165,38388006918185803495940137),(166,9408708769087514419240),(167,923344037020311688),(169,8080543199629858406557),(170,1908776),(174,8523220010955307024424),(178,887309742174822532),(180,517282369375186869726752533728843304239136),(187,140203236368577),(188,1144031963700494431),(189,12953534641),(193,106115288473640),(194,9445602261083425579161),(195,1044958822970957984),(196,124825059259460919339827231),(197,1144037465621446861),(200,11806488200064943775769),(201,100616455241791),(202,114859316629765052390809620),(203,123707272642614),(205,309517654397539374763381858321),(206,7708078258839841491549495354630173),(207,6493970072607975735312),(208,15237452002731508555814),(213,140203236270257),(214,9445602261634724921501),(217,71636972226331059244212378),(222,106115691372716),(224,67103020796429785594249361),(225,824253300950163606),(226,3481957),(228,13758570536),(229,62870636590030026458628232),(230,828762946817548328),(231,140203235794984),(232,114859759342613973703311405),(234,11437553318590417354774),(235,1148541615004549206),(240,77077212143019243320066193),(242,1720444885033271343),(248,34897343597550057887119129673395410492580658888748),(276,1720444883153936415),(277,1013416031312650393),(278,107599010100150317097590829),(283,9408884418820978376861),(284,38387822428243011651936285),(285,26296534901074886576562205),(286,140203303641295),(287,106390084249003342497554457),(288,4612235510912603635741),(289,15101075613),(291,66497709304866584105386116),(294,8560329687830711705757),(298,1013432525396369508),(299,95118829854760),(300,123708212748441),(301,123709890871416),(302,11544076420),(304,11437553313092724973609),(306,84628386437704854462930951),(308,117656200593472),(311,68627358568342417009362104317175578664),(312,11363757328497979400217),(314,15503581224),(315,100616522227752),(316,127005875298344),(317,828746454143115304),(318,510092958339073454423231594616),(319,140201625657503),(320,11437373171306787676191),(321,77380661330747888837787831),(322,1035927981531652230),(323,105565532897321),(325,8080520668986331078804),(326,519972560685230348484481522552444830597164),(327,68009715021525870290542728),(328,96717939678192776861974537),(329,824242854582845526),(330,77380661164109754017226905),(332,37783433336941040000999469),(333,140200551743647),(334,70126220915313475971121192),(335,314474552821352054828417941533),(336,7932789082711437377590),(337,9408884439711967740076),(338,113809722351750),(339,66498004403236016451911820),(340,8560158545545769582632),(341,140203236532417),(342,8560118009300698333224),(343,8560118009300832780328),(344,105565532651561),(345,8458074322377402419131193340895253),(346,8560118009300832550952),(347,8523364120095464931460),(348,828762947488784520),(349,311992928758686608703401328670),(351,9798992004),(353,1013431975908999325),(354,19647332212729982784610326),(356,923325345322639495),(357,12483698833),(359,127008022667399),(360,126034501659974902866935813),(361,1153027619828261021),(363,8117436684477735870612),(364,8523265057949247143976),(367,37782141889190203077427231),(368,1153045212618235944),(377,1004420928095117408),(379,5866722220709424169080),(380,38387896201692564689485856),(381,15237582629110666403887),(382,4095636594410694066220),(383,981899631423266936),(384,1148544910854660136),(387,1148519072331563158),(388,84626320145663420233056273),(389,794795288027348263270214967333),(400,1071984270166646824),(405,8043496574797832585232),(406,11879686184),(407,1153045214363123871),(408,106115154108456),(410,12953460776),(411,11879456808),(413,39549238965584192134316546891953938440),(417,4611978784842451255318),(418,12684927108),(420,1148544913472233631),(423,117656066662425),(428,828750303037956231),(430,314474552489441286234153926688),(432,8301863596116719902856),(433,869295893823824007),(439,106115288719400),(441,101717107744808),(443,8560158546095525396520),(444,101717040627753),(445,1044943978355695656),(447,828762948294140054),(449,68010268698597895616839708),(450,14020088505352818434077),(451,633902075427069407784795840552),(456,4828255632155160073100154185134072239816556584),(457,1013416028762390664),(460,96725429056282854917644313),(463,37783433323410446352719904),(464,31133566403657354145243156),(469,64986884076245223230963766),(470,12886450332),(471,140754602959008),(472,314463066328920223972717699092),(475,14352044306644888551455),(491,314465182133594508309005803540),(492,968380033025499176),(495,1040437629144195247),(498,4686036004055584063548),(499,7121271961105254645893),(501,115464222261430136812830767),(502,140203236188200),(504,51177813408813617934255669873480155177),(506,1148524020201021596),(509,9445800442560465469600),(511,37783433336941040001228877),(514,77379554359467530467352616),(520,2535541389237231524969841118445600),(521,1013410532009648168),(522,711654513232584737),(523,37783433282871452972195881),(525,140203236532383),(528,1013430876330262687),(531,57430765657760713921446034),(532,77380661164109204261380241),(534,262474421489161483201370275844),(535,93394205601230858849075253),(536,15385147566805177770004),(537,4259615213976105121872004117032728697103548447),(542,1013427577661104261),(544,628921298135198639545553166356),(550,120959433679001),(553,127557980160135),(555,8560158546095391178792),(558,127008022642823),(559,1035945575865442438),(560,255046176753645897292802596905),(562,382494994515688989014953727337641728540692),(566,4706029114657854370562893027516456),(570,864776898751209525),(571,184724061036560),(573,15053020595190753755202),(575,58034601211620937035071528),(577,31133566345106709893292054),(578,108864805740584),(580,124825059259460919339827225),(582,20770505939332977272544945416108736536),(586,12986944728738331992096),(587,940940819941250607205258559565),(590,33551455035463848864268334),(594,1035909834756816920),(596,9408884439712303341608),(597,3911115110478942609412),(598,12618009843414641926169),(599,114362363740200),(601,1941645),(605,702645112807104545),(614,139652406165600),(616,7637834838364650610821),(620,8523265061247782141992),(625,2988723844902211919876),(626,4095636594410358423596),(628,38388006895661207953637405),(629,156340611225826199587454925324633355531647176175028343143189913606),(630,38388006945207401125765145),(631,15638257704),(632,309514329519489523862856769561),(634,8194885799888424430850827299790865),(635,11437553318590417379350),(636,123160135065756),(643,12617996333166656430099),(644,123709823656081),(654,6267574083974059259697620790468649),(656,8560113500203512963112),(658,12618126937555850543126),(661,9408668227344549216310),(667,8296198800915111078605751807377433),(668,1044962122244219016),(675,13758603417),(678,129661795582611912733114394),(680,6937277362911205783907758458003481),(691,123709756268701),(695,1013431426018943096),(697,314474552489432276835808804896),(707,12617982822367774367769),(712,124826276843654475745517590),(727,1148540514217484408),(728,314468205850267250514920595478),(729,8265145769249180598430),(730,7563885725885284810792),(734,38388006895667805359087654),(737,1044961571749560453),(738,871539107576435633693263134737),(743,114362498097192),(754,119860593524836),(755,8301904129062719234088),(759,1022570210552941657016003649558),(762,14020088513049668321325),(763,1153045214564720793),(768,140202833731774),(769,126451958226985),(777,1961803822866495195476236193484658964041576520261499502596),(781,1035914783834841118),(782,106390084249003342296252433),(783,1711436585125814331),(787,1013431426018902040),(789,15906472108),(792,314470321470415540720478142508),(795,1648386740299874350),(803,1144045712428351662),(826,26599578003701240913141779),(827,6715263396914370191391),(831,1720444882952609847),(840,115465919361883271307444302),(850,140203236507838),(857,67102393472023290916814995),(858,14499438108649850052614),(859,1787965337157812228),(860,886396201694690895436865437737),(861,1751958533056086060),(862,1823994134176776196),(863,1842008532686258180),(864,3514711),(865,15385147558008749203476),(866,12655038443398636167190),(867,3514653),(868,3547445),(870,38388006895662307666550809),(876,3219733),(877,657600871001948200),(878,2576140869556192473976843096408108),(880,93091014645392451370721300),(883,2629913),(885,3514649),(886,3547417),(887,3318043),(888,2892061),(889,262470492037476332793191841836),(890,3547421),(894,707149264137011320),(898,127008022913177),(906,1783483730447679532),(908,1819512527466643500),(909,1842030525603495980),(913,37781330218940160975093792),(917,126452159684713),(918,77077212197062438848536726),(920,3137847),(923,3547447),(925,126035128849273409461723177),(927,85772108734599),(934,3547457),(936,13134545706772720951337),(940,117655865049129),(942,140203236507841),(943,14942340130748496445506),(945,14610298737421724516418),(954,2810177),(958,33249260523575288963399721),(964,119687567288493311217205314),(965,240188176162233718429179961366),(971,3514721),(974,3984960646211910934569),(975,3416421),(979,26296534923593984560586777),(982,3481959),(995,2048741263435844908713440731889672),(996,1032473428561901739074327486470),(998,127008693756039),(1001,240188780625143531241661005846),(1002,51177428023221085793878941840464576518),(1006,3137845),(1007,51178016225478991900676069276831260692),(1013,711654512695975969),(1016,119860593524856),(1027,11806208974138261053457),(1034,824242854582845560),(1058,572005537026596895),(1063,58035154677005093749031057),(1066,84628054391829918900232200),(1073,8117414157133615939717),(1075,819742001922236439),(1077,2150128559605231334346751075393563),(1082,4686035992508094652447),(1085,1148541615004549255),(1086,15237433991633413226566),(1088,3456759802610970293228846808983953707041439748),(1089,140203236532400),(1092,9371954918371362455710),(1098,1035927977974374454),(1107,986374640124461203),(1108,114362363994247),(1113,886468435123296014099766763527),(1118,314474552489441284032781590545),(1122,38388006850631808950984729),(1124,83571004727320),(1125,126454038732824),(1126,314474552489441271389002047513),(1127,15906472125),(1128,12618009845614873600022),(1129,13023964316573926596628),(1140,1148518521434792086),(1151,11363757335096324431892),(1155,38388006873149807557607455),(1156,11806479192865823432736),(1157,11437373174605322559519),(1160,80273342496888),(1163,1153061707910340784),(1168,11363649248705133256724),(1174,14647106643980540108804),(1184,14020088513049668362285),(1190,38385793119740276307656724),(1192,38388006850631808145678353),(1198,1720444885033271358),(1200,1720444882952806462),(1202,232759326963731751916120752136),(1204,3383639),(1205,3383607),(1207,217896187293811511616619069460),(1208,14093884498192760234015),(1209,3416445),(1211,309521885785522518650746675232),(1213,12617996333166656643094),(1215,11437373172956055117855),(1217,3383679),(1220,689133764974657566),(1223,11363568183911840456729),(1225,7121271962204766388360),(1227,725145517147291678),(1228,97020982933966261701959712),(1230,833250051756654632),(1233,140752589668572),(1234,77076142159802075190575246),(1235,106390084249006641569603613),(1236,314473646274705433077383626784),(1239,123709957873817),(1242,1148519072331456662),(1243,833201119059836952),(1245,250093206785087918140614320157),(1246,15503909014),(1254,160950945671151468505186172948),(1255,15101173908),(1260,8080394567646874599564),(1261,9445602264933595324561),(1262,140203236532443),(1267,3416373),(1268,127558449922184),(1269,13758603411),(1270,37782510954695860020543520),(1274,19647258416744840498020384),(1275,2535551293664240172732358511034385),(1281,1013396238090027144),(1283,3383655),(1284,57429880105953286979477646),(1285,1148541613997547673),(1288,8781695137908314874032),(1292,9445602263833815261329),(1293,703187724824897537175839735820),(1295,633902075611568394063201288385),(1296,314474552378733797443608436758),(1298,990878239684608120),(1300,37783433305389451108974621),(1301,37783433282875301464145940),(1302,14020097521897922011165),(1305,869295893421146257),(1306,8818588628804915822788),(1308,1044962121035686024),(1309,38385793119740276106379296),(1313,11806353092076257116189),(1314,1445724208050700348),(1315,15570935944),(1318,2398324456700885835801),(1319,38388006895683748747452445),(1320,314474552784620701765276704800),(1321,1387141674270367780),(1327,8744747577974843482260),(1328,1711437685778513980),(1329,38388006895662307465281567),(1330,309517654397557393561750044704),(1332,19647258425752038611853334),(1333,14765203589),(1336,1153052362061512877),(1337,1153052362061512908),(1340,8117414155484147056661),(1342,84628386437713650757320721),(1343,140202430685341),(1344,1785067464824099328253309839679496),(1348,106390084249006641569308697),(1351,1148548761561579679),(1352,217897094172621145327458762760),(1354,1148548761762848927),(1355,716158662482231443),(1357,126035128835757662777286697),(1358,15790975927630359339028),(1360,1148548761762881695),(1365,37781330218939061262123040),(1366,38388006895680449608409117),(1369,11806353092076122742801),(1372,11806479192864883712025),(1375,26296534923593984560586772),(1377,1013418780964036744),(1378,11437373172956055117849),(1380,1144019871287582878),(1384,38388006895679900658098201),(1391,11363649245956354228265),(1396,140752589529248),(1397,1720444885033402430),(1399,828750302903738501),(1405,1013430326641549465),(1406,62870636590033325060661368),(1408,38388006850631809420746777),(1409,1387177408666705956),(1410,127008694124680),(1411,127008693616775),(1412,14093884498192089227295),(1421,15385147558008279416877),(1423,7674638256169058181253),(1424,9408708775685859311775),(1431,127557308579973),(1435,32039854998555396720312336),(1436,15503966423),(1441,828750302635278483),(1443,9408884439712974512304),(1444,1148544913472233662),(1445,1148524020133732502),(1448,1022644862607760086704482541600),(1450,7674714813513627435144),(1453,1148545463832068262),(1457,11363649245956488470569),(1458,140203303690406),(1459,17114652838),(1462,15100780677),(1467,84628054184645643940839441),(1475,14631444600),(1479,2941239),(1480,1148541615004549240),(1481,127558852665510),(1486,240188780625111979652970348552),(1487,125731864331660682236395552),(1493,9371954918371362480286),(1496,1720444885033402462),(1497,7932969247588931018888),(1500,11437445232199360462895),(1501,3456759802611396243640586916833859183545827332),(1503,13208337187768711651407),(1506,17114652870),(1507,14020088513050138124341),(1508,1153045213557817503),(1509,123708816695429),(1510,1035950524204638342),(1513,37782510941183411803652118),(1518,2535541389237231524984684995149846),(1519,7895909108658213396501),(1520,9408708773486836048025),(1522,1153051262550024368),(1523,140752589668512),(1524,100615985537171),(1525,15089828501747556081668),(1527,84628054391823321830498329),(1528,84931724737819969954897952),(1530,140752992198832),(1531,1892559),(1532,8120885273),(1533,8121016421),(1534,7084369467407848358036),(1537,8120967193),(1538,8120967255),(1540,140203303690447),(1541,11806479192864413949969),(1542,140754603008222),(1548,1044962122244219013),(1550,96718677692073663508422681),(1551,1049456374747553926),(1552,15436054649),(1557,716156463458975889),(1558,36875853429412795251048468),(1559,123709823656095),(1561,14905541226988472623148),(1562,1950088878576943126),(1563,11437553313092724842521),(1565,140202833338525),(1566,11806208975238309601309),(1568,1387141674270367764),(1571,869295895434592406),(1573,8301827550826086908040),(1577,84628386437713650757304337),(1578,37782658519626953905217568),(1579,127008022667411),(1580,1153045214430208153),(1581,7121267459154894831764),(1583,14093884498193632993367),(1584,869283245211238424),(1586,14610298723676822274079),(1587,140202833338521),(1588,140754603008190),(1589,1153045214564393105),(1591,140202833854684),(1592,14905446628856175190060),(1595,82473305399323),(1597,1148519072331456665),(1599,13134568225872583925796),(1600,492728548639361080929783300104),(1601,15385147558008749203492),(1602,9445881511203122577612),(1612,140203236270263),(1618,14130597807717649653791),(1619,828750302903738504),(1620,8301863596116719902868),(1621,824246153117728888),(1623,716156463525953656),(1625,1044962118283944007),(1626,9408852910118408527992),(1627,1013432525396369528),(1628,14093884498192760496175),(1629,15237433991083321770006),(1631,1035937327917416615),(1632,2048763556934763688188181169250326),(1633,633902377695440329134866563206),(1635,1013429776953213048),(1642,1044949475913834641),(1643,84122438541432),(1648,217895582757038166813528195080),(1649,4462640200925449885942090529144952),(1650,314465182133603519358027694100),(1652,15237402452140222750751),(1654,84628054391816724827807751),(1656,15503843494),(1658,84628054292730935486103572),(1660,126451891085411),(1663,1144040757646008425),(1665,1035951067718557792),(1669,123708817023136),(1678,693275137271941077268154187784),(1680,1008889887535587352),(1685,11363649242107862032389),(1687,1022569605757963434224976732191),(1691,1906764406486521671394827677384724),(1693,10367493556174091345942),(1696,217903743264660562530653118484),(1701,2150158270771006118245676664365097),(1702,13135149190224514719780),(1704,6247232244784786599469680049668102),(1707,15089733919008555704326),(1709,1035933475532513344),(1712,127557309071495),(1715,103366958029716727928135687),(1716,29318849481636657039179805),(1719,101165338640517),(1720,37781330218940160975044630),(1722,309521885637935051961304064025),(1724,1013430326641557663),(1727,10330573015638421454853),(1730,779210706197250184),(1733,4685909879623765975069),(1734,4686035998006323879967),(1735,11806208974137992618001),(1736,269902968640626434001976442908),(1743,20771337599841348607198328976205774877),(1744,11437445226701668032534),(1746,122105418783589787157012497),(1749,121509860581509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536816 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136406e80851955 0x3a61f0833506de 0x32ac5fb8dab10c5 0x108c0bd80570302) (w 0x183c1f082d3049a 0x46c02441418426 0xe8c33589691306 0x33843e386e3072a)) (q (w 0x25dc036824f18a6 0x15f433c853b0412 0x18f467180ac8093 0x60425986590c76) (w 0xa2c0d881b7170e 0xf7c061411b8c1e 0xe8c17e417f8832 0xd744d484b7072a))) (q (q (w 0x46c2ab80950ae6 0x2524104804901c6 0x3a410985eb06aa 0x210c0a0817f1276) (w 0x255c33c857d1aea 0x208c29d89551932 0x9406380011246 0x210c5f4819f11ee)) (q (w 0x255c33c857d1aea 0x255447b80251932 0x248c411853b018e 0x1b464040498002) (w 0x1ffc2fd81030412 0x12419c864b00ae 0x15f46ba88430282 0x183c64c89570cf2)))) (q (q (q (w 0x248c411853b12aa 0x9406380e90002 0x2f2412d402591ee 0x24bc4cb86ad185e) (w 0x9647b81b9004a 0x220431180ed05a1 0x9ac11684450276 0x12b445985870a0e)) (q (w 0x281c0c485ef0502 0x1b8c3cf896b12d2 0x7d429d810f0dca 0x1262ee833d0afe) (w 0x1bc15984df173d 0x22cc291855d0c46 0x25a450385ef0aa2 0x3946bf815f0afe))) (q (q (w 0x43c29d804902b6 0x1714037405783ea 0x15fc2a88d670aba 0x14ec0878d7f02be) (w 0x94452940c783ea 0x2b141e688810746 0x31c3bf87370502 0x39402b87210f22)) (q (w 0x2554024815b1afe 0x2524487833d1276 0x208c0fa853b021e 0x248c4a1802510ca) (w 0xf8c4ab40498002 0xd4462f838f083e 0x10b432e82530c5a 0x25242e5849509b6))))) (q (q (q (q (w 0x10ca02bc0011246 0x255c1a882290746 0x111448780570d52 0x15fc24a842d04a6) (w 0x3b400089231292 0x161c2838495085a 0x260c3cd84ad12f6 0x1b8c37689e712d2)) (q (w 0x14ec08789490dca 0x21942bf882303ea 0x248c4a1833502aa 0x238c4aa88f706de) (w 0x24ec00080250092 0x14ec6ba884280af 0x248c432857f1046 0x31e000802512aa))) (q (q (w 0x97411382e51b09 0x18c03482ad0ffe 0x10b400f80ed02b2 0x148c33180c712ee) (w 0x252425685870a0e 0x208c0fa853b021e 0xcd40aa88650afe 0x23dc1b789231286)) (q (w 0x9402488e312aa 0x7e02b893b0002 0x208c29d8a891085 0x255449188650afe) (w 0x17d202bc001004a 0x317c11486310746 0x8dc14140c78cf2 0x125406389570d52)))) (q (q (q (w 0x1e443f2805717a6 0x1ddc4b486c112e6 0x43c487893b003e 0x15fc41181f50a76) (w 0x250c19a815510ca 0x255447b836f1246 0x4012804911c6 0x154c53c896e803f)) (q (w 0xbb4634875d0766 0x8dc3f88657012a 0x5dc31c89170546 0x13c44ab88430d52) (w 0x14ec08788e30d9a 0x94432882303ea 0x255447b833502aa 0x1260008923003e))) (q (q (w 0x6f406f82e50369 0xdac07b80950186 0x2ab442183df06ce 0xabc4ab80850db6) (w 0x9e464c80dd19e2 0x7c4aa804906de 0x14ec47b8155066a 0x219441180011246)) (q (w 0x34ec5f7401f804a 0x15fc29d810f1982 0x25ec3118d508093 0x25a43a88c7f1ace) (w 0x1b9437189e70f3e 0xc340614057849e 0x30e19c89db0cb6 0x19e42d8897708f5)))))) (q (q (q (q (q (w 0x30c3548bd312ae 0x34c05084b3037a 0x140419c822701aa 0x2ddc29b80630ffe) (w 0x210c4aa805702be 0x93c47186750092 0x24ec24185dd0c12 0x23dc4a4890f1286)) (q (w 0x208c0fa853b021e 0x248c01288650afe 0xcea024c01f0002 0x107c3ff83b300da) (w 0x6ac31c82371432 0x13c44ab88430d52 0x23dc47183790d9a 0x219441181f50a76))) (q (q (w 0x2554307801f004a 0x15e00089230092 0x260c2c88cb90939 0x54a061c6e317e2) (w 0x28425986590c7a 0x53c25b80d50fe2 0x11ec2808339044e 0x2ddc29b80630ffe)) (q (w 0x24ec4bb80c302be 0x19e45568bd31086 0x255402b8c9912ae 0x7c02485eb0c1e) (w 0x243c29d81f50afe 0x219408788f71292 0x208c0008923004a 0x1c65f8470803f)))) (q (q (q (w 0x7a4471802100c6 0x134c28689a2800f 0xdbc20f83e30c8e 0x233c15e82e7000e) (w 0x219451a843b0c56 0x90c4218955004a 0x13f419a865d17ca 0x23dc00f892f0d5a)) (q (w 0x1e411800102aa 0x238c1b78279055d 0x120431582e70762 0x255c12d89a30b6e) (w 0x2f9400382ab17ea 0x944328155066a 0x210c1d280eb0d5a 0x208c00089230486))) (q (q (w 0x23dc00f892f12aa 0x2f9c26a825a800f 0x1ffc1c982330a12 0x1bac0ab830900c6) (w 0x1c12782710e52 0x24ec42180eb03d2 0x24bc35689550486 0x94432810f003e)) (q (w 0x208c000892311ee 0x1d7c2ae80a8800f 0x4546b88c7102be 0x248c4a4890f11c6) (w 0x1c411820b0002 0x2b41668321003f 0x15dc2bd82751542 0x248c4aa84ef0aea))))) (q (q (q (q (w 0x582010c6390002 0x82c075855f0152 0x45418b8a90804b 0x208c10588e3003e) (w 0x15ec2bb8007073a 0x367a00fc0011246 0x162c53083eb0732 0x260c4b9839d0b0a)) (q (w 0x384375874b0dc6 0x12637289e701d6 0x158454e86c7034d 0xe742c2858b0ec6) (w 0x29846c8868680af 0x34740b040c78cf2 0x11ec04b805681ab 0x1a45f580578d6e))) (q (q (w 0x12406a858b0b0a 0x376084811301d6 0x44405580b704b5 0x374074c7ff043a) (w 0x33d44f48a47087e 0x18c27e858d10ca 0x24bc4aa804901aa 0x3ac48789490afa)) (q (w 0x208c00384bb1086 0x70a06ec0011246 0x1afc02b413b84f2 0x33e202bc58b0b0a) (w 0xd044888c2d160e 0x3ac003839b01ae 0x1a402b41419046 0x3ac02480d500ca)))) (q (q (q (w 0x10fc49d814101d2 0x37428b89e90876 0x19e427e858d10ca 0x255402480d500c6) (w 0x243c4a4857d125e 0x1c25d884301d6 0x15e00089231046 0xe84515849b0955)) (q (w 0x24ec4a1806b049e 0x35402b860f02aa 0x162c4aa86790092 0x248c4a4890f0b0a) (w 0x1c1cd84bb0002 0x126411884301d6 0x8fc0628499166d 0x1b1c3cb87451436))) (q (q (w 0x157c0128a9d0d86 0xe6c29d85770af6 0x353432d402581d6 0x250c393830f038a) (w 0x55412786e1139a 0x24ec02bc3b30c1e 0x96c31f8601047a 0x24bc27e86a70ba6)) (q (w 0x1244ab8955004a 0x210c25d839b01d6 0x44918949121e 0x962ba8823000e) (w 0x248a024c39d08c9 0x4012857501fe 0x2a42ae804880d7 0x1574469861c8093))))))) (q (q (q (q (q (q (w 0x14ec03486b70f12 0x2bf439682ca81bb 0x42406e87ff0422 0x3540ad81030226) (w 0x35044718be90092 0xe742ba8949121e 0x15ec2bb820b0a76 0x25540038a7f170e)) (q (w 0x9403589571046 0x4491857f10ca 0x2c0c2ef85f281ab 0x149415d8637178e) (w 0xc5463887bb17d6 0x201c3af847b085a 0x1d2c2ae8c1d0812 0x279c4b98969140e))) (q (q (w 0x1b9437186eb0152 0x1774105853b073a 0x11ec2ae89f681bb 0x3740af8beb01d3) (w 0x243c19580211286 0x82c29d839d1292 0x255c53f857b0aee 0x248c2bf886500d6)) (q (w 0x944aa80071276 0x35407280ed0002 0x352c20440219046 0x279c3a5855d1606) (w 0xe7437286eb0152 0x57c08189b48153 0xac4127801f0152 0xff44a4890f0042)))) (q (q (q (w 0x15ec2bb820b0a76 0x15fc432806b12ae 0x2554003893b1246 0x3a200fc8230002) (w 0x320a010c0651aae 0x102423d87450aba 0x19c127830f1aae 0x843ff832b00aa)) (q (w 0x2e1c06a801f00c6 0x15fc4328a7f1276 0x14ec10585770af6 0x208c4918949121e) (w 0x40128955073a 0x7e0358957000e 0x24bc033c56d18dd 0x940358957003e))) (q (q (w 0x234c4d3401f8aea 0x248c29d89550abe 0x1c1cd801f0002 0x96411884301d6) (w 0x44c37984470a51 0xe643ea86230ab6 0x1b0c4b4874b131e 0x1b8c37589e70862)) (q (w 0x1ae075839b0dca 0x1964318860f1285 0xc3c2b0855b0c42 0x29844a08bc70c5a) (w 0x1d143ed8bb11572 0x1c844f386c91306 0x9449784fd121e 0x33941dc86791276))))) (q (q (q (q (w 0xe6c25d895512ae 0x208c42180eb000e 0x1dd455c40a9803e 0x194022831d0a52) (w 0x1aec089871d02ae 0x263c49086e10faa 0xf0c1dc806b0152 0x2524487895719ca)) (q (w 0x1c1cd84bb003e 0x24ec4aa884301d6 0x11641180011246 0x8f202cc15500b1) (w 0x12ec31f860100ae 0x210c07580070736 0x1a9c411893b09fa 0x15e012892f008a))) (q (q (w 0x11cc561860f1799 0x1ca4375815700c6 0x43c02c873f0dc2 0x219411a843b139e) (w 0x96c4d185a11722 0x11435383af00ae 0x9449784fd1276 0x248c42184bb01d6)) (q (w 0x208c00383fd0002 0x140419b8afc804b 0x2d444a086dc808b 0x260c3cb87db1762) (w 0x1f5439087290d92 0x19e41e183b912ee 0x25244878957119a 0x14ec69b811313da)))) (q (q (q (w 0x248c1ce801f0416 0x2554003893b0002 0x137402440579046 0x82c4f68b9d02c2) (w 0x13ac2044049873a 0x25cc3a5879b1242 0x1b9437586ed13ce 0x21f202cc20b073a)) (q (w 0x184c4bb8743085a 0xd3407086650cd6 0x44c02c810913da 0xe74105853b1a6e) (w 0x1d1406285ca80b3 0x19639489e70f2e 0x248403480591285 0x243c4a4804900ca))) (q (q (w 0x219402b8a7f0656 0x82c0128d37021e 0xe7400089230a76 0x208c4aa893b003e) (w 0x9e44744049800e 0x40c6a088e30092 0x34dc087886500ae 0xe7400f820b0a76)) (q (w 0x4491800712aa 0xac44da40499046 0x43c43280570092 0x350469b88e30206) (w 0x4491853b0416 0xe7400f882307fa 0xd92024c00712aa 0x114c45481550562)))))) (q (q (q (q (q (w 0x32ac4888cb70876 0x2db45f482c31af2 0x253467288e30766 0x255c27e839d07fa) (w 0x1c00f8441042a 0x124497802512aa 0xb2451289ce80af 0x81c3ff856d0222)) (q (w 0x1c411844100ae 0x24bc27e8025003e 0xac41b340578092 0x41c6b088a902aa) (w 0x2afc0538a2511c6 0x2e44432843b139e 0x15c2b68067015e 0xe74024892f09fa))) (q (q (w 0xff4000892312aa 0x11ea024c025000e 0x1e6c6ab88d1092a 0x1bb45f8844912d2) (w 0x14ec0af89650dc6 0x1af43a184f480af 0x30c13c826501e6 0x14ec4a4890f1286)) (q (w 0x16656888e30416 0x1963e984dd0041 0x243c02c842d00ae 0x27b407280ed1292) (w 0x255c33c8977073a 0x82c00089230a76 0x12449d801f000e 0x15e0aa89551046)))) (q (q (q (w 0x1af423d899909e9 0x1ffc02b811317d6 0x3b44a4890f008a 0x19e44bb89ed01ca) (w 0x24ec00f820b0a76 0xe74580886517d2 0x255456888e3004a 0x4491800712ae)) (q (w 0x33b2022c8230092 0x30cc37986bd17e2 0xf0c1dc8045073e 0x19e446689ed12ee) (w 0x14ec1058955073a 0x7c0038949121e 0x12449d80e501da 0x449189571046))) (q (q (w 0x85465b82c2808b 0x2194462895480af 0x24bc27e89cf00ae 0x44918957008a) (w 0x1240718025000e 0x2f144a140459046 0x13743e98443088a 0x122413c88e280af)) (q (w 0x110c025894316b6 0x25946ab86e301ba 0x15c010847b02be 0x25244878bdd0aba) (w 0x27b434780e501da 0x248c29d820b003e 0x25541ce893b0002 0xcac0aa81b9000e))))) (q (q (q (q (w 0x114411804914fe 0x2ec4884021804a 0x5540e7813b04f2 0x1fc431f8a948097) (w 0x177c58140578b5e 0x201c17a87150c3e 0x25cc1378c1d0812 0x1e4c3c8874d0d92)) (q (w 0x10b426e85cb0f36 0x250c02b849108f6 0x1adc5f487010096 0x44c5f588e30d6a) (w 0xcac0108103022a 0x3940768949121e 0x14ec105801f13da 0xe7449d80011246))) (q (q (w 0x12453f800712aa 0x8602280251046 0x12e6c786e714f9 0x27d4031830f00a9) (w 0xa9a02ac33d1502 0x2bf4199837f0136 0x84402a88e317d2 0x9453f8b8701c6)) (q (w 0x155c1fe82b1008a 0x24ec010824f0822 0x248c29d801f0092 0x82c4aa839d0002) (w 0x14aa02ac823000e 0x1b40258a810206 0xac412780550ffe 0x11449d83fd0042)))) (q (q (q (w 0x4491853b073a 0x1c4aa88230416 0x27b403289648043 0x15745ee404b8a76) (w 0x110c2548943085a 0x17e202ac9ed1292 0x1eb41f689430bba 0x157459b84bd0086)) (q (w 0x1f4c025806f0ef6 0x1544b285270f16 0x3b44a4890f02aa 0x7c4f6804501ca) (w 0x12449d853b0416 0x21943d388e3021e 0x25541ce88230042 0x10e0008923000e))) (q (q (w 0x279c4b4897b15bd 0x1f22025c6e50dc6 0x1e4c02ac74d0522 0x1543bb40578f36) (w 0x12e425640558efe 0x11ec02b85cb00aa 0x12c42a8ced0a6e 0x10c12784110aba)) (q (w 0x27b40108865021e 0x2524487853b0416 0x24ec00f80011246 0x1c4aa839d1046) (w 0x273c5c88066800f 0x38c0228007125e 0x32ba003c0250092 0x8644c9817301fa)))))))) (q (q (q (q (q (q (q (w 0x97c6598528803f 0x260c1af89610d2e 0x532010c96b12d2 0xa941234025866a) (w 0x14c22f843f09f2 0x173c23988e305b2 0x43452784db07a2 0x1c04685b91086)) (q (w 0x248c4ab857f02aa 0x88c65340438002 0x7c4328043008b 0x195a021c007011a) (w 0xcd431c82a30102 0x143c2aa40498d52 0x17c0c7816f090a 0x1a6c142801300b6))) (q (q (w 0xb8c32b841f07c6 0x170c12e82c10102 0x40e487f10092 0x245c04682ad056a) (w 0xfd43548155066a 0x7c0218007004a 0x23dc003899d011a 0x494421404392aa)) (q (w 0x255c2be88bd0093 0x12e00380011246 0x15d42be834912ad 0x1a1c24b83f080a7) (w 0x1563e887210f22 0x1274272855d082d 0x164446885270986 0xf3c1e4805512d2)))) (q (q (q (w 0x15619e86791442 0x1ffc2af820317b9 0x2f8416983391086 0xce421440578d52) (w 0x16e5b1893a80b3 0x368402fc72f13ce 0x250c003837111c6 0xc3c3be893a80c7)) (q (w 0x18c63d8be111c6 0x18b40298943000e 0x15fc43283e90d46 0x15f44ab86a90aea) (w 0x2d22029c0011246 0x1961f481770b5e 0x238c2f5805512ae 0x248c487837100c6))) (q (q (w 0x15602980070002 0x20c3ff8caf0095 0x15c003801f0112 0x1c000892300aa) (w 0x6cc421404b80a6 0x102c20785b30aa6 0x31a4606819b0132 0x136c28086210ffe)) (q (w 0x2d1c48b86570fe2 0x1aa431c81ab02ee 0x238c307884512ae 0x4491837100c6) (w 0x12c43285b9000e 0x2bbc40a812480ab 0x238c02bc8430446 0x248c4ab8845155a))))) (q (q (q (q (w 0x16a031c0070002 0x44918d2f0e42 0x210c0cd87fe80b7 0xa5426d85010c42) (w 0x18e40d58b470cae 0x19e35480070c1e 0x157c42182230359 0x1643ff81f917ba)) (q (w 0x19c4a1805b11c6 0x219402a80630d52 0x1c00089230096 0x20545a5404b80a6) (w 0x1a8431f85b314d6 0x1c1f180010d3e 0x151c07d827c80a7 0x255c2748843049a))) (q (q (w 0x238c19e821900ca 0x156307800706e2 0x21944b88b6512ad 0xd6c12f8cf100aa) (w 0x250c4b589830c1e 0xcf45b184610e42 0x93c003837111c6 0x4491804b1276)) (q (w 0x32bc5a1891080ab 0x86400f83630106 0x21ac282854c80b3 0x281c4c18bbf03e2) (w 0x1f443ec83d30796 0x4345168a4f07fe 0x177414c857f0abe 0x118447180570cf2)))) (q (q (q (w 0x24ec4a4890f0c12 0x255c003805910ca 0x1c8202dc0011246 0xcf45b183d10042) (w 0x20540418b2e8043 0x12f427282cd188e 0xf4c1e589831762 0x28b452784db0fa2)) (q (w 0x164432857f021a 0x15c0008923000e 0x250c307802111c6 0x15fc49d895700b6) (w 0x12c02a805910ca 0x860008923000e 0x250c230805311c5 0x16449d80011246))) (q (q (w 0x33a2029c6a9000e 0x2d8c20f87210766 0xa8c32b88e305d6 0x183c31c81ab1932) (w 0x219401086a900a6 0x12c49d805500b2 0x449189550086 0x8647b85b9000e)) (q (w 0x47c488833111c5 0x35bc0b7886501ea 0x40c0008923003e 0x1c4ce8007011a) (w 0x46a00fc02111ee 0x8c2338943049a 0x3ec16b893b02d6 0x155c2af8843089a)))))) (q (q (q (q (q (w 0x1c10c837111c6 0x294c33f80028047 0x1cdc364898305f6 0x8c34487db0fa2) (w 0x248c4a4857d0cf2 0x1c1b888e30002 0x151c53f87f08007 0x1472011c55f1086)) (q (w 0x1ae2025cb630c12 0x1ea4312851f0342 0x1e742ee804b0e42 0x24ec1338b631536) (w 0x9fc01180651286 0x40c08c800312ae 0xdc4471811f10ca 0x255400380011246))) (q (q (w 0xe00f802111ee 0x1272011c55f0091 0x16c26e84df0a9a 0x15cc2e481bb0a32) (w 0x1643ff87eb10ca 0x1e5c4878a33024a 0x7945d8895d0fb2 0x8c34487d11306)) (q (w 0x15f433c80070206 0x2554000892312ae 0xc00f802111ee 0x26941ac80be803f) (w 0xce40bd83250712 0x8645f0827f01b6 0x2d2c47140238d52 0x7c0118865023e)))) (q (q (q (w 0x248c01081030006 0xe47b80070002 0x7e65c873104c1 0x78c07a80fd05ed) (w 0x2e3c6d040219856 0x97c61a40238d72 0x250c3488cf10fce 0x12625b833d0046)) (q (w 0x40c0b58a9719ad 0x24ec14587f10092 0x1c11180fb0a8e 0x210c1c788f712ae) (w 0x1ef433c857d074a 0x255c021801f0e36 0x25241d180011246 0x7e0018955072a))) (q (q (w 0x21941e88ca512e1 0x25540008923003e 0x335c15c401f92ae 0x238c021c371028a) (w 0xe944218223003e 0x1c47b800312aa 0x9fc04a82d6803f 0x25452f40499642)) (q (w 0x6ac1518657122e 0x8c4a1860f0c72 0x24ec0248865023e 0x238c012892301f6) (w 0x1c11186a9030a 0xe8c421801f0002 0xe3c4aa83a5072a 0x48a001c8f70006))))) (q (q (q (q (w 0xcf41df8955073a 0x15f4001800702a2 0x7e000892312ae 0x8e1b9827906d5) (w 0x2cc012c0f5028d 0x154c17f80aa8093 0x2cc0f181db0316 0x85c07a80fd1222)) (q (w 0x3ec66b816a8097 0x14e107812f17d2 0x9dc1b283b30471 0x9ec0b780f51222) (w 0x248c2be8373011a 0x362c432812f0002 0x238c00389570006 0x28b44aa4055803e))) (q (q (w 0xe6c559874512e6 0x15602a800312ae 0x38c67283b30095 0x1543ff80891856) (w 0xe6c6c58865025e 0x16e40038199040a 0x238c4ab857d0006 0x12e0008923003e)) (q (w 0x12c42180530209 0x1c4ab801f11c6 0x27c2da401f8006 0xbbc3108a648097) (w 0x1f404e825709b6 0x2d40c680ac80ab 0x7040f181df0fe2 0x1bc40d24057842e)))) (q (q (q (w 0x32c26d80910b9a 0xb60ba81d3005a 0xb40f0838d0159 0x12c02a829b00ae) (w 0x25542af8087042e 0x3694204402d866e 0x902025c39d1212 0x1d7c3798c710cfa)) (q (w 0x31c449682c480ab 0x1d144f38b1b1a56 0x27dc3c4875f0096 0x15dc2af839b067a) (w 0x94427404b8af6 0xb410b800b195e 0x2524487804b0ffe 0x4471892307fa))) (q (q (w 0x234001839b1276 0x1c0e485af12aa 0x5f2005c01f02aa 0x1bd41a681a501ce) (w 0x1bbc1c287db0d92 0x1546388623012e 0xeec2af839b067a 0x2c6c18c803a805b)) (q (w 0x157c19e802d0077 0x335401c8cae805b 0xcdc28080210396 0xb4010c7ff042e) (w 0x146c16283430766 0x243c2bb857b0016 0x238c00089231292 0x2340dc893b0006))))))) (q (q (q (q (q (q (w 0x1c0e485af12aa 0x250a005c01f02aa 0x25ac5b387191772 0x944129867d0d7a) (w 0x464090874304be 0x290c3918aab0482 0x248c4a4890f058a 0x24ec471833d0002)) (q (w 0x255400188430736 0x24b465d404b803e 0x173c12987d10886 0x14145c38a290d12) (w 0x248c48785450cf6 0x1c471833d0002 0x157c001839b1276 0x34ac0738bba80ab))) (q (q (w 0x1cdc36486c31286 0x17243cd87930d4a 0x1c5402a802d09ba 0x248c00f8949121e) (w 0xe6c49d833d0002 0xeec1d989550abe 0xec00188e3076a 0x157c00188e3067a)) (q (w 0x12c1d9802112aa 0x5542d783ad0016 0xc1fe808d0392 0x210c0dc8007003e) (w 0x1c401281728017 0x1ffc04482170043 0x2c14389bb0636 0xcf400183fd1086)))) (q (q (q (w 0x2e49d800711c6 0x2bbc21f8287095d 0x2ff45c38caf0106 0x2c07d820f14fe) (w 0x1c00f800307fa 0x219416f89548017 0x238c00089230016 0x10fc268400b8006)) (q (w 0x29fc5fe87f1195e 0x210c43280fb0a8e 0x83410281fb0ffe 0xff4003800b03ce) (w 0x92005c01f0006 0x170c40a816f039a 0x234180837302aa 0x1c00f800b0002))) (q (q (w 0x5ac02480d2805b 0x14a201dc12f042e 0x68c0b481bb0972 0x1b2436386630fb6) (w 0x1d143708a9d1456 0xe6c1278c830eee 0x13e460f8cd48097 0x1404535843f00fe)) (q (w 0x1f6c37a81a480ab 0x6fc058816909c6 0x15c40a8c7680af 0x10408e8055057e) (w 0x38c07380ef0d6e 0x17243b584770096 0x21942bf8c65076e 0xc3c04485010076))))) (q (q (q (q (w 0x302c52184090ffe 0x320c3a286f90f26 0x8141cd855f18aa 0x16e44a4890f1086) (w 0xc00380011246 0x255449d802d049e 0x229c15f40418016 0x2f1422884590fe2)) (q (w 0x18245358943102a 0x24ec54d873b0aae 0x2c4aa839d005a 0x151c07d8003003e) (w 0x5aa00fc0070082 0x2242808b1f102a 0x10243ff830f0442 0x7ec00f87451566))) (q (q (w 0xe7407d805310ca 0x1c01689550082 0xeba001c00b0006 0x1ab4170400b8d56) (w 0xc4978007003f 0x124427402d91ee 0x86c19b80871896 0x2ba41978cc68083)) (q (w 0x12610d86a71416 0x76405b825b0ba9 0xcdc0438c4b0082 0xa7c10087ff0a06) (w 0x86c4aa804912ae 0xb41fe88e31292 0x1060038003125e 0x32dc4ec8cc70ba9)))) (q (q (q (w 0x15b41128bcb0072 0x1d201cc0fb04b2 0xe46578a03152e 0x1c07d8003125e) (w 0x255a01cc0411086 0xb0c4aa8b911612 0x7240288843044a 0xc497800709fa)) (q (w 0x219448587370fce 0x248c471802d0072 0x34415c402d8002 0xe61b9821b1952) (w 0x972020c12900e9 0x9dc29083651592 0x5bc00f8361004a 0x27a401683730066))) (q (q (w 0xc4978007011a 0xcb4661403382aa 0xcc3538307039a 0xb41b980010046) (w 0x1c27e85cf02aa 0x2052019c003125e 0x5544f48033087e 0x24bc003802d011a)) (q (w 0x2e40ee402d8006 0x17c4bf40338352 0xe9465b886507a2 0x1ab468589550bee) (w 0xb400089230462 0x210c0038003125e 0x279c4b9819c8093 0x23dc0ea872f12aa)))))) (q (q (q (q (q (w 0xcf44a488430092 0xce01986fc8097 0x1361b883390099 0x31aa028c1ed00f5) (w 0x8bc3538ae91722 0x2f4504842680a7 0x4bc1b883e118b6 0x24ec07186e080ab)) (q (w 0x3e4657803280af 0x166100829e8067 0x252402c804911ed 0x255c4aa88430ffe) (w 0x155c5228c0a80b7 0x13f44d785d511ee 0x279c02b89ce80bf 0xc6c10084090e8a))) (q (q (w 0x32dc2cf805511ee 0x19e402d88e300be 0xb410d8955074a 0x255c001892f000e) (w 0x238a02ac8430ffe 0x23dc11880430092 0x154432895512a2 0xc4978007005a)) (q (w 0x1ffc000892312ae 0x335c1d986b28087 0x4bc3a6816b0802 0x298401988e30fb6) (w 0x15bc18d839d0056 0x26bc1c188f70aae 0x8940cc84fd005a 0x1c001892f12aa)))) (q (q (q (w 0x151c65b402b8372 0x10c3ff89570056 0xae0038003125e 0x21944a8824311ed) (w 0x1ffc02189550056 0x255c001892f005a 0x32da015c0011246 0x26bc2848b550962)) (q (w 0x82019c08909fe 0x2240168033050e 0xc497802b045e 0x47c0254021800e) (w 0x255c471802110ca 0x96a010c0011246 0x144432812f051e 0x25541d2804d11ee))) (q (q (w 0x4491884312ae 0x24bc01580890042 0xea021c0070006 0x176c0888a470ca2) (w 0x23dc02888650086 0x210c1d28021009a 0x255404484ff1246 0xc497802b045e)) (q (w 0x864ab8001000e 0xee03886fd02e5 0x5ac2b781170df9 0xec143812f051e) (w 0x22427f802d0066 0xc497802b045e 0x2552019c021000e 0x255c019886510ea))))) (q (q (q (q (w 0x1bf201dc0011246 0x20540b580e30fbe 0x7441878311163e 0x1d3436489730802) (w 0x2c241e287e70fc2 0x238c11588f7073a 0x8401988650076 0x22411789550cf2)) (q (w 0x243c4ab802b09fe 0xb400089231292 0x86001892f000e 0x8ec47b82310015) (w 0x1c000892311c6 0x2e0108003125e 0x174c12d863f0d39 0x24bc01084fd0d4e))) (q (q (w 0xecc1b4402b8006 0x273c0718167139a 0x20541cd81eb049e 0x40158b91087a) (w 0x8c447b831b0016 0x846338865005a 0x1c4218003125e 0x8435383af1276)) (q (w 0x1ffa000c003125e 0x84003800100a6 0x2f9a000c003125e 0x41128c59196a) (w 0xc49780210d4e 0x207c14f4001800e 0xafa001c827101e 0x42003c08500f2)))) (q (q (q (w 0x29c4083400b9af2 0x2092010c6010c7e 0x117a015c8051b1a 0x2016c4691ac2) (w 0x6447340338ce6 0xc4154403b91b6 0x9e4277833506de 0x251c00c891e8063)) (q (w 0x216400c88688087 0x246c00c89328093 0x24fc00c891c8097 0x169414e8010809b) (w 0x2029cb390b56 0x1d64000405597f2 0x16e601800080af 0x23f202fc6710001))) (q (q (w 0x642664063805e 0x4017834e80cb 0x20ea033c05b1262 0x42034c8470032) (w 0x247a035cc0914fe 0x159c008406d8126 0x1be2b689cf0842 0x21640aa821f030d)) (q (w 0xcc027802f11da 0x1c60008bf900b6 0x23b203cc3351421 0x1e603c807d805e) (w 0x1f603e8101032d 0x1e203fc0770001 0x1cdc3f38aeb0c5a 0x13f40aa83d1186e))))))))) (q (q (q (q (q (q (q (w 0x19c000807f00fa 0x9a2038c07100b6 0x16c000807100ca 0x1ba038c00117f2) (w 0x163c063406f842a 0x185c17c89730b12 0x64427683c50e8a 0x19e4075839d03e6)) (q (w 0x273c0eb8c6e80f3 0x1a4032856d124e 0x2f7c037885880cb 0x18c03c80e3005e) (w 0x19c02d807100aa 0x15402d800100ca 0x403b80eb01c6 0x18c063406580b6))) (q (q (w 0x185c2c4858f12e6 0x64427683d70e8a 0x291c0054079873a 0x1084003815509fa) (w 0x15b4037821501ee 0x1e4017883b10b2 0x6542ef828c8017 0x260c4f3897306a6)) (q (w 0x1d0c3a2849f0b12 0xf141eb8671120e 0x41ce819109da 0x155203cc1fd0cf2) (w 0xecc013407d838e 0x1f409d836d065a 0x7f42ea82790022 0x154032800b073a)))) (q (q (q (w 0x4033805b00e2 0x4fc0c9802680fb 0x291c2fe80850c96 0x33c427785d300fa) (w 0x2164036827909fa 0x25340cb8079005e 0x2c031839d03fa 0x19c02d807100ca)) (q (w 0xdb2013c0550002 0xecc5238085027e 0x15d42ca82f90022 0x562b2801480fb) (w 0x9e4678807d004e 0x65c33c806d09de 0x21641ce81fd129a 0x16c0058079005e))) (q (q (w 0x1c4032805500c6 0x2fec000400b80ce 0xbc0058027923a 0x16c000807700aa) (w 0x31bc11e80148017 0x1242d0801582aa 0x16c025802f124e 0x18e02a800b0002)) (q (w 0xfb4016843b03ad 0x55427e823d002a 0x2934016c03b005e 0x12c017892700c6) (w 0x402d80550016 0x4cc016403b80e2 0x249c61d885903e6 0x1a4000839d005e))))) (q (q (q (q (w 0x194005804b0076 0x402d807100aa 0xbc02b400b80ce 0x14fc027400b8016) (w 0x15400580010ce6 0xb602988ca8017 0x6441381550056 0x2c01788190002)) (q (w 0x55401680008057 0xcf4014402d8016 0x644138031101e 0x2c40288190002) (w 0xbc00580011196 0xb4005802b1022 0x2c412800b102e 0x2c1c21f82be8053))) (q (q (w 0x1e0aa800713d2 0xae13c80a30271 0x22c51c8a470021 0x1640f387e91af2) (w 0x1a3c0aa881f0006 0x1c015880f09fa 0xe0058001104a 0x1ba015cc61030d)) (q (w 0x2044001880301ee 0x1c0aa81b90056 0x2c40c80290a2a 0x22c12e815c8007) (w 0x10540d787e90142 0x52406f81e703ee 0xf141ce82f90c4e 0x28c4088cf106da)))) (q (q (q (w 0x21d4407810104f2 0x4c00188050b1a 0x145440c8007001a 0xa441286790002) (w 0xa40008c050016 0xcdc4f582348007 0x1c11e8011075e 0x1a9c20d82ab1106)) (q (w 0x209c690815513ba 0x2c01480010006 0x400588c88007 0x1740058003103a) (w 0x11b2001c00b0002 0xdac14981631726 0x9e41b9808d0572 0x4e30280030017))) (q (q (w 0xa6495802f123d 0x29a407840138026 0x94c08189890db2 0xd2c1a6816b0f06) (w 0x19cc21781e70a82 0x277449383bf14a2 0x114406b839d0022 0xcf401288ed087e)) (q (w 0x7c4f48b05000e 0x32448e88db0f9a 0x4c30281510002 0x4e00181c9011a) (w 0xadc179888914d5 0xb3c59c85390216 0xc04680010032 0xb40098924805b)))))) (q (q (q (q (q (w 0x4e00186050392 0xa2016c3371895 0xf9c15f40138026 0x294095813500ea) (w 0x10141a283868053 0xc619a86ad0bce 0x4c02f403b8306 0xc0c180288027)) (q (w 0xc0b280228053 0x1ec01686768097 0x12c57d88510182 0x1144006801104ea) (w 0x2c140e4800713d2 0xc04687cd09fa 0x4c064839d09de 0x8c0948006801b))) (q (q (w 0x32400688e50047 0x8c064400d8006 0xc446a404b8006 0x26dc34780c90096) (w 0x36006800302a2 0x2f1c3ed808f0721 0x1442e88610bbe 0xc61ce800302a2)) (q (w 0x86c003812717f9 0x38c01880078006 0x10bc3388c4114a6 0x32433c839d10ea) (w 0xff400083550026 0x1f9c4b04031877e 0x13dc36285290e6e 0x110c003886702f2)))) (q (q (q (w 0x2343e68b05004a 0xc1aa868f0a2a 0x32401883bf07fa 0x1c42940318026) (w 0xc3e6801f004a 0xee01d80028097 0xec47c88750095 0xd5434780c90062)) (q (w 0xa006c013001a 0x72453940238046 0x239c353863909fa 0x8e27780030046) (w 0xc3e68025000d 0x2004060802c800f 0x21a416f81f704ea 0x114400889dd12b2))) (q (q (w 0x2343e68b050392 0xd541fe80070006 0x4c064800d0046 0x5e3558016800f) (w 0x23ec22889dd0021 0x23400f8b050392 0x32400680070006 0x5b40688170800f)) (q (w 0x38c5fe400d8006 0x21ec22f402391fe 0x1a9c00a84710042 0x23427e81550392) (w 0x217c4208051128e 0xe7406480390826 0x4c28a8007128a 0x4b401140218006))))) (q (q (q (q (w 0xefc42f842f0436 0xff4001894510ea 0x21ec5e6402391c2 0x170c0118947002a) (w 0x13f40aa81c908e2 0x4c0648515000e 0x860108003011a 0x217c43a8017128d)) (q (w 0x6c00688e1025a 0x23cc11881830bce 0x32400389450042 0x236a003c0030026) (w 0x2e00184ef0016 0xb3c1bd843f056d 0x4e277808d08aa 0x1c60280030016))) (q (q (w 0x1a005c0010bd6 0xd3200bc001180a 0xc0a8834b01b2 0x177c2df83e48037) (w 0x2a3c008402194a2 0x97c39183b31812 0x724277800b16ce 0x1c10280030c72)) (q (w 0xc2c6b440118bd6 0x1241de8c3d0ce2 0x17ac003855f0022 0x24744928927067a) (w 0x400580030026 0x1240fd848c8023 0x724008806900d6 0x5444938925073a)))) (q (q (q (w 0x2c19e85eb000e 0x13bc00180130002 0x42f58007180a 0x11c4b580088023) (w 0xb1451d894d0e86 0x8141cd8d8b007a 0xcf40018151000a 0x843384005877e)) (q (w 0x24941ce842f0696 0x17ac0038033123a 0xc0098001067a 0x30140058011077e) (w 0x262f580070002 0x24001801304d1 0x4660280008017 0x2e2f580170015))) (q (q (w 0x23b2010c5eb002d 0x8400480030026 0xa611180288047 0x20ec514824908ad) (w 0x4c04684ef008a 0xc33c80230306 0x8400585eb000e 0x4c492400b867a)) (q (w 0x2e01080030016 0x8e476870511a9 0x4c04682d911b5 0x8400589b70046) (w 0x2600181510012 0x72411e85930bc9 0x181467f8607002a 0x2400880c900be))))))) (q (q (q (q (q (w 0x2e00080170006 0x132009c01f0191 0x24005804317f6 0x104006400b8002) (w 0x5ba00ac0030572 0x143c5fe4017804a 0x95410d812d0baa 0x170c4f481c909fa)) (q (w 0x17c302861b0c0e 0x324003808d10ea 0x4004800b0022 0x400480350006) (w 0x1c0088012800f 0x40048c210006 0x11fc09e8520800f 0x170c0a1816f01ea))) (q (q (w 0x2341b9835502aa 0x4e00380030012 0x4c03d861b00bd 0x324209803908ea) (w 0x2400a81e70022 0x1c1b9800b0002 0x50c00b400b8006 0x2340aa83310b86)) (q (w 0x1c1b980090016 0x2461040078006 0x247a003c001000e 0x1e0048007004e) (w 0x17c004872b0001 0x40048d028017 0x6a009c007005e 0x17b40668aeb0fba)))) (q (q (q (w 0xefc19e839d04da 0x83c5fe8002802b 0x217c42084a50262 0x16f46c68005002a) (w 0x1c28a800302a2 0x4c005805f0012 0x4004889500be 0x240008d5b00be)) (q (w 0x2402f8cff00be 0x4e00080070032 0x5600380290005 0x60c531825f06ed) (w 0x19c4302833d0006 0x2345d9861b0002 0x1c33880030306 0x4c00580010012))) (q (q (w 0xdc0aa80728017 0x4c0c1808d07b2 0x1c00c800b0006 0x340a005c0010012) (w 0x40018009003e 0x26009800b00be 0x136c0aa8b2f0755 0x2ecc4198851021a)) (q (w 0x4c0c1808d002a 0x1c00c88e70006 0x2e00488e50002 0x179c006812b0541) (w 0x4c118818307b2 0x1c004800b11ba 0x3c00140098006 0x11aa003c0070012))))) (q (q (q (q (w 0x2ce421f8a6b1756 0x117449a400988aa 0x1c000860b0c1a 0x251a005c003026a) (w 0x1c000860b019e 0x17c00c80030012 0x3064301400d8002 0x3400380010c0a)) (q (w 0xc0b7812b057e 0x17c00382870016 0xafc62b8934801b 0x182c30680030106) (w 0x2c00680070002 0x14420400d80be 0x1454495894711c2 0xafa002c0010032))) (q (q (w 0x14007c08318ae 0x5bc0b6821b041e 0x182c001800d0262 0x1c00082870016) (w 0x17c005802500be 0x306415b40058006 0x180c000400b801e 0x4dc006c9bd000e)) (q (w 0x23c4002805f0006 0x1c000805f0c1a 0x3c00482be800b 0x17a004cc57059e) (w 0x2400080070c06 0x2600080030032 0xfec50f87cd0015 0x26bc35684fd0b2e)))) (q (q (q (w 0x17c30280090462 0x1400080190006 0x14098800c800b 0x1a002c05f0006) (w 0x2600280010eb2 0x2db4044801d1405 0x44004400b8006 0x3e3538c84801b)) (q (w 0x52c43a802b11e1 0x944e7800f127e 0x181430187cd09fa 0x17c306893d0c16) (w 0x240a880070002 0xc002800d0192 0x1ff4005883e800b 0x3c49f895100a2))) (q (q (w 0x184012885d139e 0xe7430187cd09fa 0x1446f810111e2 0x24f4004800d0192) (w 0x17c30686050006 0x1f80070002 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h58 h59 h64 h100 h106 h108 h120 h122 h188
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2536816 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3917,(R u1 Z5 1),(R u1 Z5 1)⟩,Z791,(R (R Z1628 u28 28) u64 64),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z181,Z3997,Z181,Z181⟩,Z983,(R u101 Z1891 101),(R u57 Z3124 57)⟩,⟨⟨(R Z506 u90 90),Z4085,(R Z506 u90 90),(R Z506 u90 90)⟩,(R u85 Z1156 85),(R u120 (R u100 Z2056 100) 120),Z3500⟩,⟨Z647,(R u21 Z1461 21),Z2390,Z3725⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3935,(R u1 Z36 1),(R u1 Z36 1)⟩,Z814,Z1655,Z2753⟩,⟨⟨Z287,(R Z4017 u90 90),Z287,Z287⟩,Z1020,(R u37 Z1915 37),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z532,Z4128,Z532,Z532⟩,(R u120 Z1215 120),(R Z2191 u59 59),Z3563⟩,⟨Z689,Z1516,Z2418,Z3778⟩⟩,⟨⟨⟨Z88,Z3954,Z88,Z88⟩,(R u21 (R u1 Z847 1) 21),(R u106 Z1756 106),(R u120 Z2841 120)⟩,⟨⟨(R Z352 u69 69),(R Z4037 u90 90),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1062 85),(R u37 Z1969 37),Z3328⟩,⟨⟨Z556,Z4149,Z556,Z556⟩,(R u57 Z1245 57),(R (R Z2245 u36 36) u42 42),Z3613⟩,⟨Z747,Z1561,Z2448,Z3833⟩⟩,⟨⟨⟨Z139,Z3975,Z139,Z139⟩,Z941,(R u100 Z1847 100),(R u57 Z2923 57)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4058,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1106 85),(R (R Z2032 u36 36) u56 56),Z3427⟩,⟨(R Z591 u28 28),Z1375,Z2349,Z3663⟩,⟨Z774,Z1585,(R Z2562 u58 58),Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3921,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z795,(R (R Z1632 u28 28) u64 64),Z2651⟩,⟨⟨(R u100 Z185 100),(R Z4001 u114 114),(R u100 Z185 100),(R u100 Z185 100)⟩,Z990,(R u101 Z1896 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z516,Z4089,Z516,Z516⟩,(R u85 Z1169 85),(R u57 Z2083 57),Z3509⟩,⟨Z656,(R u85 Z1481 85),Z2398,Z3742⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3940,(R u1 Z43 1),(R u1 Z43 1)⟩,Z818,Z1659,(R u120 Z2795 120)⟩,⟨⟨(R Z296 u69 69),Z4021,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1029,(R u101 Z1936 101),(R u120 Z3299 120)⟩,⟨⟨Z541,(R Z4133 u114 114),Z541,Z541⟩,Z1219,(R Z2196 u59 59),Z3569⟩,⟨Z704,Z1540,Z2425,Z3786⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3961,(R u1 Z103 1),(R u1 Z103 1)⟩,Z883,Z1785,(R u120 Z2893 120)⟩,⟨⟨Z377,(R Z4043 u90 90),Z377,Z377⟩,(R u85 Z1069 85),(R u101 Z1986 101),Z3339⟩,⟨⟨Z560,(R Z4156 u124 124),Z560,Z560⟩,Z1305,(R u37 Z2281 37),Z3617⟩,⟨Z753,Z1566,(R Z2459 u64 64),Z3854⟩⟩,⟨⟨⟨Z152,Z3980,Z152,Z152⟩,Z946,(R (R u100 Z1865 100) u108 108),(R u57 Z2927 57)⟩,⟨⟨Z470,Z4065,Z470,Z470⟩,(R u85 Z1110 85),(R u100 Z2044 100),Z3436⟩,⟨Z608,(R (R Z1390 u89 89) u123 123),(R u106 Z2362 106),Z3670⟩,⟨Z778,Z1589,(R Z2567 u58 58),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3925,(R u65 Z23 65),(R u65 Z23 65)⟩,Z805,Z1640,(R u120 Z2680 120)⟩,⟨⟨Z247,Z4006,Z247,Z247⟩,Z1008,Z1905,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z520,(R Z4098 u124 124),Z520,Z520⟩,Z1187,(R u122 (R u106 Z2163 106) 122),Z3517⟩,⟨(R Z666 u69 69),Z1501,Z2409,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3944 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,Z822,(R u37 (R u1 Z1678 1) 37),Z2824⟩,⟨⟨Z318,Z4027,Z318,Z318⟩,Z1038,(R u101 Z1940 101),Z3317⟩,⟨⟨Z545,(R Z4139 u126 126),Z545,Z545⟩,(R u120 Z1223 120),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3575⟩,⟨Z720,(R (R Z1552 u90 90) u126 126),Z2429,Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3965,(R u65 Z117 65),(R u65 Z117 65)⟩,Z901,(R u100 Z1797 100),(R u120 Z2903 120)⟩,⟨⟨Z403,(R (R Z4048 u90 90) u126 126),Z403,Z403⟩,(R u21 Z1078 21),(R u101 Z1997 101),Z3378⟩,⟨⟨Z565,Z4160,Z565,Z565⟩,(R Z1313 u58 58),(R u101 Z2311 101),Z3632⟩,⟨Z758,Z1572,Z2470,Z3873⟩⟩,⟨⟨⟨Z172,(R Z3984 u90 90),Z172,Z172⟩,Z959,(R (R u100 Z1869 100) u108 108),(R (R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R Z481 u42 42),(R Z4071 u114 114),(R Z481 u42 42),(R Z481 u42 42)⟩,Z1129,(R u100 Z2048 100),Z3452⟩,⟨(R Z616 u108 108),Z1426,(R u106 Z2373 106),Z3701⟩,⟨Z782,Z1596,Z2613,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3931,(R u65 Z31 65),(R u65 Z31 65)⟩,Z809,Z1645,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z270 u5 5),(R Z4013 u126 126),(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1014 u28 28),(R u37 Z1909 37),Z3247⟩,⟨⟨Z528,Z4102,Z528,Z528⟩,Z1196,Z2174,Z3524⟩,⟨Z671,Z1511,Z2414,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3948,(R u65 Z68 65),(R u65 Z68 65)⟩,Z827,(R (R Z1734 u36 36) u42 42),(R u120 Z2837 120)⟩,⟨⟨Z344,Z4033,Z344,Z344⟩,(R u21 Z1044 21),(R u37 Z1959 37),Z3322⟩,⟨⟨Z550,(R Z4143 u114 114),Z550,Z550⟩,(R u120 Z1228 120),Z2229,Z3596⟩,⟨Z724,Z1557,Z2435,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3971,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z932 u114 114),(R u100 Z1801 100),(R u120 Z2908 120)⟩,⟨⟨(R u1 Z408 1),Z4052,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1085 21),Z2009,Z3413⟩,⟨⟨Z587,(R Z4167 u126 126),Z587,Z587⟩,(R (R Z1364 u28 28) u59 59),Z2332,Z3641⟩,⟨Z768,Z1580,(R Z2486 u108 108),Z3878⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3988,(R u100 Z177 100),(R u100 Z177 100)⟩,Z971,(R u37 Z1879 37),(R u57 Z3106 57)⟩,⟨⟨Z496,(R Z4077 u126 126),Z496,Z496⟩,(R u21 Z1140 21),Z2052,Z3462⟩,⟨Z621,(R (R Z1444 u90 90) u124 124),Z2385,Z3719⟩,⟨Z786,Z1603,(R Z2620 u59 59),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3918,(R u1 Z6 1),(R u1 Z6 1)⟩,Z792,(R (R Z1629 u28 28) u64 64),(R Z2645 u123 123)⟩,⟨⟨(R u100 Z182 100),Z3998,(R u100 Z182 100),(R u100 Z182 100)⟩,Z985,(R u101 Z1892 101),Z3178⟩,⟨⟨Z512,Z4086,Z512,Z512⟩,(R u85 Z1166 85),(R u120 Z2057 120),Z3501⟩,⟨Z648,(R u21 Z1462 21),Z2392,Z3726⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3937 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,Z815,Z1656,Z2770⟩,⟨⟨Z288,Z4018,Z288,Z288⟩,Z1021,(R u101 Z1932 101),(R Z3261 u125 125)⟩,⟨⟨Z533,(R Z4130 u124 124),Z533,Z533⟩,Z1216,(R Z2193 u59 59),Z3564⟩,⟨Z694,Z1518,Z2420,Z3780⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3958 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 (R u1 Z849 1) 21),Z1765,Z2849⟩,⟨⟨Z365,(R Z4040 u90 90),Z365,Z365⟩,(R u85 Z1064 85),(R u37 Z1970 37),Z3331⟩,⟨⟨Z557,(R Z4151 u124 124),Z557,Z557⟩,(R u57 Z1248 57),(R (R Z2247 u36 36) u42 42),Z3614⟩,⟨Z748,Z1562,(R Z2456 u64 64),Z3835⟩⟩,⟨⟨⟨Z141,Z3976,Z141,Z141⟩,Z943,(R u100 Z1848 100),(R u57 Z2924 57)⟩,⟨⟨Z459,(R Z4062 u124 124),Z459,Z459⟩,(R u85 Z1107 85),(R (R Z2034 u36 36) u56 56),Z3432⟩,⟨Z592,Z1384,(R Z2351 u42 42),Z3665⟩,⟨Z775,Z1586,(R Z2563 u58 58),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3922,(R u65 Z19 65),(R u65 Z19 65)⟩,Z796,Z1633,Z2656⟩,⟨⟨(R u100 Z186 100),(R Z4002 u114 114),(R u100 Z186 100),(R u100 Z186 100)⟩,Z993,(R u101 Z1898 101),(R Z3183 u58 58)⟩,⟨⟨Z517,Z4090,Z517,Z517⟩,(R u85 Z1170 85),(R Z2086 u42 42),Z3510⟩,⟨Z657,(R u85 Z1487 85),Z2399,Z3745⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3941,(R u1 Z44 1),(R u1 Z44 1)⟩,Z819,(R u37 (R u1 Z1666 1) 37),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R Z298 u69 69),Z4024,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1030,(R u101 Z1937 101),Z3300⟩,⟨⟨Z542,Z4134,Z542,Z542⟩,Z1220,Z2214,Z3570⟩,⟨Z705,(R (R Z1548 u90 90) u126 126),Z2426,Z3787⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3962,(R u1 Z104 1),(R u1 Z104 1)⟩,Z894,(R Z1787 u36 36),(R u120 Z2894 120)⟩,⟨⟨Z400,(R Z4044 u90 90),Z400,Z400⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),Z3341⟩,⟨⟨Z561,(R Z4157 u124 124),Z561,Z561⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2294 37),Z3618⟩,⟨Z755,Z1569,(R Z2460 u64 64),Z3861⟩⟩,⟨⟨⟨Z155,Z3981,Z155,Z155⟩,Z954,(R (R u100 Z1866 100) u108 108),(R u57 Z2928 57)⟩,⟨⟨Z471,Z4066,Z471,Z471⟩,(R u85 Z1111 85),(R u120 Z2045 120),Z3437⟩,⟨(R Z613 u108 108),(R (R Z1391 u89 89) u123 123),(R u106 Z2366 106),Z3689⟩,⟨Z779,Z1591,Z2594,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3926,(R u65 Z25 65),(R u65 Z25 65)⟩,Z806,Z1641,(R u100 Z2683 100)⟩,⟨⟨Z258,Z4008,Z258,Z258⟩,(R Z1010 u28 28),(R u37 Z1906 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z521,(R Z4099 u126 126),Z521,Z521⟩,Z1188,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3519⟩,⟨(R Z668 u69 69),Z1504,Z2411,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3945,(R u65 Z65 65),(R u65 Z65 65)⟩,Z823,(R u101 (R u65 Z1692 65) 101),Z2826⟩,⟨⟨Z331,Z4029,Z331,Z331⟩,Z1039,(R u101 Z1941 101),Z3318⟩,⟨⟨Z546,Z4140,Z546,Z546⟩,(R u120 Z1224 120),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3577⟩,⟨Z721,Z1553,Z2430,Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3966,(R u65 Z118 65),(R u65 Z118 65)⟩,Z903,(R u100 Z1798 100),(R u120 Z2904 120)⟩,⟨⟨Z404,(R Z4049 u90 90),Z404,Z404⟩,(R u21 Z1079 21),(R u101 Z1998 101),Z3380⟩,⟨⟨Z569,Z4161,Z569,Z569⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2317 101),Z3635⟩,⟨Z761,Z1573,(R Z2482 u108 108),Z3874⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3985,(R u100 Z174 100),(R u100 Z174 100)⟩,Z967,(R (R u100 Z1870 100) u108 108),(R (R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z486,Z4072,Z486,Z486⟩,(R u21 Z1130 21),(R u120 (R u100 Z2049 100) 120),Z3456⟩,⟨(R Z617 u108 108),Z1428,(R Z2379 u126 126),Z3703⟩,⟨Z783,Z1597,(R Z2615 u59 59),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3932 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,Z810,Z1649,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z284,(R Z4014 u126 126),Z284,Z284⟩,(R Z1015 u28 28),(R u37 Z1910 37),Z3257⟩,⟨⟨Z529,Z4124,Z529,Z529⟩,Z1199,Z2177,Z3525⟩,⟨Z672,Z1512,Z2415,Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3951,(R u65 Z69 65),(R u65 Z69 65)⟩,Z830,(R u106 (R u100 Z1749 100) 106),(R u120 Z2838 120)⟩,⟨⟨Z346,(R Z4034 u90 90),Z346,Z346⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),Z3323⟩,⟨⟨Z551,(R (R Z4145 u114 114) u124 124),Z551,Z551⟩,Z1229,Z2230,Z3608⟩,⟨Z736,Z1558,Z2436,Z3824⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3972,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z933 u90 90) u114 114),Z1808,(R u120 Z2909 120)⟩,⟨⟨(R u65 Z434 65),Z4055,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1086 21),Z2011,Z3417⟩,⟨(R Z588 u28 28),(R (R Z1365 u28 28) u59 59),Z2339,Z3642⟩,⟨Z771,Z1582,(R Z2487 u108 108),Z3879⟩⟩,⟨⟨⟨Z178,Z3990,Z178,Z178⟩,Z972,(R u37 (R Z1888 u5 5) 37),(R u57 Z3111 57)⟩,⟨⟨(R u106 Z498 106),Z4078,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u21 Z1142 21),(R u120 Z2053 120),Z3467⟩,⟨Z622,(R (R Z1446 u90 90) u124 124),Z2387,Z3721⟩,⟨Z787,Z1605,(R (R Z2641 u113 113) u123 123),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3919,(R u1 Z10 1),(R u1 Z10 1)⟩,Z793,(R Z1630 u64 64),Z2647⟩,⟨⟨(R u100 Z183 100),Z3999,(R u100 Z183 100),(R u100 Z183 100)⟩,Z988,(R u101 Z1894 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z513,(R Z4087 u114 114),Z513,Z513⟩,(R u85 Z1167 85),(R u57 Z2076 57),Z3505⟩,⟨Z651,Z1470,Z2394,Z3732⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3938 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,Z816,Z1657,Z2771⟩,⟨⟨Z289,Z4019,Z289,Z289⟩,Z1024,(R u101 Z1933 101),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z534,(R Z4131 u126 126),Z534,Z534⟩,(R u120 Z1217 120),(R Z2194 u59 59),Z3566⟩,⟨Z695,Z1519,Z2421,Z3783⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3959 u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 (R u65 Z862 65) 85),Z1782,Z2850⟩,⟨⟨Z371,(R Z4041 u90 90),Z371,Z371⟩,(R u85 Z1066 85),(R u37 Z1972 37),Z3333⟩,⟨⟨Z558,(R Z4152 u126 126),Z558,Z558⟩,(R u57 Z1251 57),Z2276,Z3615⟩,⟨Z749,Z1563,Z2457,Z3840⟩⟩,⟨⟨⟨Z146,(R Z3978 u124 124),Z146,Z146⟩,Z944,(R u100 Z1857 100),(R u57 Z2925 57)⟩,⟨⟨Z462,(R Z4063 u126 126),Z462,Z462⟩,(R u85 Z1108 85),(R u100 Z2042 100),Z3433⟩,⟨Z593,(R Z1388 u89 89),(R u106 Z2356 106),Z3666⟩,⟨Z776,Z1587,(R Z2565 u58 58),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3923 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,Z797,Z1636,Z2662⟩,⟨⟨(R u100 Z187 100),Z4003,(R u100 Z187 100),(R u100 Z187 100)⟩,Z996,(R u101 Z1901 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z518,Z4092,Z518,Z518⟩,(R u85 Z1171 85),(R u122 (R u106 Z2160 106) 122),Z3512⟩,⟨Z660,(R (R Z1496 u89 89) u125 125),Z2401,Z3749⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3942,(R u65 Z62 65),(R u65 Z62 65)⟩,Z820,(R u37 (R u1 Z1672 1) 37),Z2806⟩,⟨⟨Z305,Z4025,Z305,Z305⟩,Z1036,(R u101 Z1938 101),(R u120 Z3310 120)⟩,⟨⟨Z543,Z4136,Z543,Z543⟩,(R u120 Z1221 120),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3572⟩,⟨Z718,(R (R Z1549 u90 90) u126 126),Z2427,Z3789⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3963,(R u65 Z115 65),(R u65 Z115 65)⟩,Z897,(R Z1788 u36 36),(R u120 Z2896 120)⟩,⟨⟨Z401,(R Z4045 u90 90),Z401,Z401⟩,Z1076,(R u101 Z1995 101),Z3351⟩,⟨⟨Z563,(R Z4158 u126 126),Z563,Z563⟩,(R (R Z1311 u28 28) u58 58),Z2299,Z3619⟩,⟨Z756,Z1570,(R Z2461 u64 64),Z3866⟩⟩,⟨⟨⟨Z158,Z3982,Z158,Z158⟩,Z956,(R u100 Z1867 100),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z473,Z4069,Z473,Z473⟩,(R u85 Z1112 85),Z2046,Z3439⟩,⟨(R Z614 u108 108),(R (R Z1393 u89 89) u123 123),(R u106 Z2368 106),Z3690⟩,⟨Z780,Z1592,Z2601,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3927,(R u65 Z26 65),(R u65 Z26 65)⟩,Z807,Z1642,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z261,(R Z4011 u124 124),Z261,Z261⟩,(R Z1011 u28 28),(R u37 Z1907 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z522,(R Z4100 u126 126),Z522,Z522⟩,Z1190,Z2170,Z3521⟩,⟨(R Z669 u69 69),Z1507,Z2412,Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3946,(R u65 Z66 65),(R u65 Z66 65)⟩,Z824,(R u101 (R u65 Z1698 65) 101),(R Z2829 u56 56)⟩,⟨⟨Z334,(R Z4031 u124 124),Z334,Z334⟩,Z1040,Z1957,Z3319⟩,⟨⟨Z547,(R Z4141 u114 114),Z547,Z547⟩,(R u120 Z1226 120),(R (R Z2221 u108 108) u123 123),Z3578⟩,⟨Z722,Z1554,Z2432,Z3817⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3967,(R u65 Z125 65),(R u65 Z125 65)⟩,Z906,(R u100 Z1799 100),(R u120 Z2906 120)⟩,⟨⟨Z405,Z4050,Z405,Z405⟩,(R u21 Z1080 21),(R u101 Z1999 101),Z3395⟩,⟨⟨Z578,(R (R Z4165 u124 124) u126 126),Z578,Z578⟩,Z1341,(R (R Z2325 u105 105) u125 125),Z3637⟩,⟨Z763,Z1574,(R Z2483 u108 108),Z3875⟩⟩,⟨⟨⟨Z175,Z3986,Z175,Z175⟩,Z969,(R u37 Z1873 37),(R (R (R (R Z3076 u28 28) u58 58) u59 59) u188 188)⟩,⟨⟨(R u106 Z489 106),Z4074,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u21 Z1131 21),(R u100 Z2050 100),Z3458⟩,⟨Z618,Z1437,Z2382,Z3716⟩,⟨Z784,Z1598,(R Z2616 u59 59),(R Z3901 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3933,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z812,Z1653,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z285,Z4015,Z285,Z285⟩,Z1017,(R u37 Z1911 37),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z530,(R Z4125 u114 114),Z530,Z530⟩,(R Z1205 u56 56),Z2179,Z3545⟩,⟨Z684,Z1513,Z2416,Z3775⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3952,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 (R u1 Z836 1) 21),(R u100 Z1751 100),(R u120 Z2839 120)⟩,⟨⟨(R Z348 u69 69),(R Z4035 u90 90),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1060 85),(R u37 Z1961 37),Z3325⟩,⟨⟨Z554,(R (R Z4146 u114 114) u126 126),Z554,Z554⟩,(R u57 Z1239 57),Z2233,Z3610⟩,⟨Z737,Z1559,Z2439,Z3825⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3973 u114 114),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z934 u90 90) u114 114),Z1811,(R u120 Z2910 120)⟩,⟨⟨(R u65 Z437 65),Z4056,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1103 85),Z2020,Z3418⟩,⟨(R Z589 u28 28),(R (R Z1366 u28 28) u59 59),Z2343,Z3645⟩,⟨Z772,Z1583,(R u57 Z2490 57),Z3880⟩⟩,⟨⟨⟨Z179,Z3991,Z179,Z179⟩,Z980,(R u101 Z1889 101),(R u57 Z3112 57)⟩,⟨⟨(R u106 Z500 106),Z4083,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u21 Z1144 21),(R u120 (R u100 Z2054 100) 120),Z3491⟩,⟨(R Z644 u5 5),(R u21 Z1449 21),Z2388,Z3722⟩,⟨Z789,Z1606,(R (R Z2642 u113 113) u123 123),(R Z3910 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3920,(R u1 Z15 1),(R u1 Z15 1)⟩,Z794,(R (R Z1631 u28 28) u64 64),Z2649⟩,⟨⟨Z184,Z4000,Z184,Z184⟩,Z989,(R u101 Z1895 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z515,(R Z4088 u114 114),Z515,Z515⟩,(R u85 Z1168 85),(R u57 Z2080 57),Z3508⟩,⟨Z654,(R u85 Z1475 85),Z2395,Z3739⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3939,(R u1 Z39 1),(R u1 Z39 1)⟩,Z817,Z1658,(R Z2776 u56 56)⟩,⟨⟨Z293,Z4020,Z293,Z293⟩,Z1026,(R u101 Z1934 101),(R u120 Z3298 120)⟩,⟨⟨Z539,Z4132,Z539,Z539⟩,(R u120 Z1218 120),(R Z2195 u59 59),Z3568⟩,⟨Z697,Z1529,Z2424,Z3784⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3960,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R u65 Z868 65) 85),Z1783,Z2858⟩,⟨⟨Z372,(R (R Z4042 u90 90) u114 114),Z372,Z372⟩,(R u85 Z1068 85),(R u101 Z1985 101),Z3337⟩,⟨⟨Z559,Z4153,Z559,Z559⟩,Z1294,(R u37 Z2278 37),Z3616⟩,⟨Z751,Z1565,(R Z2458 u64 64),Z3841⟩⟩,⟨⟨⟨Z149,(R Z3979 u126 126),Z149,Z149⟩,Z945,(R u100 Z1860 100),(R u57 Z2926 57)⟩,⟨⟨Z465,Z4064,Z465,Z465⟩,(R u85 Z1109 85),(R u120 (R u100 Z2043 100) 120),Z3434⟩,⟨Z603,(R (R Z1389 u89 89) u123 123),Z2359,Z3668⟩,⟨Z777,Z1588,(R Z2566 u58 58),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3924,(R u65 Z22 65),(R u65 Z22 65)⟩,Z804,Z1638,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z188,Z4004,Z188,Z188⟩,Z1002,(R u101 (R Z1904 u69 69) 101),Z3211⟩,⟨⟨Z519,(R Z4097 u124 124),Z519,Z519⟩,Z1182,(R u106 Z2161 106),Z3515⟩,⟨(R Z665 u69 69),Z1500,Z2402,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3943,(R u65 Z63 65),(R u65 Z63 65)⟩,Z821,(R u37 (R u1 Z1677 1) 37),Z2823⟩,⟨⟨Z308,(R Z4026 u114 114),Z308,Z308⟩,Z1037,(R u101 Z1939 101),(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z544,(R Z4138 u124 124),Z544,Z544⟩,Z1222,(R (R Z2218 u105 105) u108 108),Z3574⟩,⟨Z719,(R (R Z1551 u90 90) u126 126),Z2428,Z3792⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3964 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,Z898,(R u100 Z1796 100),(R u120 Z2902 120)⟩,⟨⟨Z402,(R (R Z4047 u90 90) u124 124),Z402,Z402⟩,(R u21 Z1077 21),(R u101 Z1996 101),Z3375⟩,⟨⟨Z564,(R Z4159 u126 126),Z564,Z564⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2304 101),Z3620⟩,⟨Z757,Z1571,Z2464,Z3868⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3983 u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,Z957,(R (R u100 Z1868 100) u108 108),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z476,Z4070,Z476,Z476⟩,Z1128,(R u120 Z2047 120),Z3447⟩,⟨(R Z615 u108 108),Z1425,Z2370,Z3696⟩,⟨Z781,Z1595,Z2604,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3930,(R u65 Z27 65),(R u65 Z27 65)⟩,Z808,Z1643,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z262,(R Z4012 u124 124),Z262,Z262⟩,(R Z1013 u28 28),(R u37 Z1908 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z524,Z4101,Z524,Z524⟩,Z1193,Z2171,Z3522⟩,⟨(R Z670 u69 69),Z1510,Z2413,Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3947,(R u65 Z67 65),(R u65 Z67 65)⟩,Z825,Z1712,(R Z2830 u56 56)⟩,⟨⟨Z335,(R Z4032 u126 126),Z335,Z335⟩,Z1041,Z1958,Z3321⟩,⟨⟨Z548,(R Z4142 u114 114),Z548,Z548⟩,(R u120 Z1227 120),(R (R Z2222 u105 105) u123 123),Z3579⟩,⟨Z723,Z1556,Z2434,Z3820⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3968,(R u65 Z126 65),(R u65 Z126 65)⟩,Z921,(R u100 Z1800 100),(R u120 Z2907 120)⟩,⟨⟨Z406,Z4051,Z406,Z406⟩,(R u21 Z1083 21),(R u101 Z2000 101),Z3412⟩,⟨⟨(R Z586 u28 28),(R Z4166 u124 124),(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R Z1363 u28 28) u59 59),Z2329,Z3639⟩,⟨Z767,Z1579,(R Z2484 u108 108),Z3876⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3987,(R u100 Z176 100),(R u100 Z176 100)⟩,Z970,(R u37 Z1875 37),(R (R (R (R Z3077 u28 28) u59 59) u64 64) u188 188)⟩,⟨⟨(R u106 Z492 106),(R Z4076 u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,(R u21 Z1133 21),(R u120 Z2051 120),Z3460⟩,⟨Z619,(R (R Z1442 u90 90) u124 124),Z2383,Z3718⟩,⟨Z785,Z1599,(R Z2618 u59 59),Z3902⟩⟩⟩,⟨⟨⟨⟨Z35,Z3934,Z35,Z35⟩,Z813,Z1654,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z286,Z4016,Z286,Z286⟩,Z1018,(R u37 Z1913 37),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z531,Z4126,Z531,Z531⟩,(R Z1206 u56 56),Z2185,Z3546⟩,⟨Z687,Z1515,Z2417,Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3953 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R u1 Z842 1) 21),(R u106 (R u100 Z1753 100) 106),(R u120 Z2840 120)⟩,⟨⟨(R Z349 u69 69),(R Z4036 u90 90),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1061 85),(R u37 Z1962 37),Z3327⟩,⟨⟨Z555,(R Z4147 u114 114),Z555,Z555⟩,(R u57 Z1242 57),Z2242,Z3611⟩,⟨Z746,Z1560,Z2442,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3974,(R u65 Z130 65),(R u65 Z130 65)⟩,Z936,Z1817,(R u120 Z2911 120)⟩,⟨⟨(R u65 Z443 65),(R Z4057 u114 114),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1105 85),Z2026,Z3424⟩,⟨(R Z590 u28 28),(R Z1367 u59 59),Z2345,Z3661⟩,⟨Z773,Z1584,Z2554,Z3881⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3992,(R u100 Z180 100),(R u100 Z180 100)⟩,Z982,(R u101 Z1890 101),(R u57 Z3118 57)⟩,⟨⟨(R u106 Z503 106),Z4084,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u21 Z1145 21),(R u100 Z2055 100),Z3495⟩,⟨Z645,(R u21 Z1452 21),Z2389,Z3724⟩,⟨Z790,(R Z1627 u28 28),(R Z2643 u113 113),(R Z3915 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
