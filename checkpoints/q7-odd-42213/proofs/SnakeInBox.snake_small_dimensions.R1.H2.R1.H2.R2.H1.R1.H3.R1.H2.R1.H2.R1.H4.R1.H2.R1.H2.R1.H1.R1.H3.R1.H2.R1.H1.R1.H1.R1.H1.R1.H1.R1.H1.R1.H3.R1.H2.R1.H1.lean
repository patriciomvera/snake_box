import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13422690376) (lf 57349) (lf 57349)) (lf 4094042157) (lf 186923151294484) (lf 3309863)) (node (lf 1543675923) (lf 1387141674136125476) (lf 13134568226422339960868) (lf 3424599)) (node (lf 119307280490633) (lf 1564735) (lf 2056427) (lf 9664593936)) (node (lf 29140078370853) (lf 127007486189767) (lf 1139548160517701820) (lf 98967321215016))) (node (node (node (lf 2483200005) (lf 917611) (lf 2483200005) (lf 2483200005)) (lf 3288719375) (lf 12765696389844770185242) (lf 3277107)) (node (lf 1946329093) (lf 1396149973036613654) (lf 13208364209916567142438) (lf 3391845)) (node (lf 85837127663781805736280076) (lf 140200686117039) (lf 110621361578709332567638062) (lf 10201423896)) (node (lf 1026919682631049348) (lf 647245) (lf 1040449) (lf 13087703092))) (node (node (lf 13355901063) (lf 16040452239) (lf 778271) (lf 3309885)) (node (lf 1677910035) (lf 94905178124558541550665754) (lf 66527500754985) (lf 3482023)) (node (lf 8191210140627843072142) (lf 869299194305052832) (lf 2023651) (lf 10469859356)) (node (lf 127005875364007) (lf 5167947789) (lf 3514795) (lf 15772074038))) (node (node (lf 110512261177481) (lf 797232803100295312) (lf 778273) (lf 3457353)) (node (lf 100615985488007) (lf 139101174472891) (lf 136904835915945) (lf 3342715)) (node (lf 4362346521) (lf 4899512325) (lf 16712122584) (lf 136350046027806)) (node (lf 792726454291169416) (lf 16040845519) (lf 3162395) (lf 13422362691)))) (node (node (node (node (lf 1106053) (lf 126459138850916) (lf 1106053) (lf 1106053)) (lf 7315365933) (lf 22952001606) (lf 3457321)) (node (lf 10109040946669330530323) (lf 1387141674136010772) (lf 1044961022799544484) (lf 3359067)) (node (lf 972865490711134344) (lf 69823350956087) (lf 13429734148749316948012) (lf 85772107743256)) (node (lf 55528088969221) (lf 57729259986953) (lf 69827243532351) (lf 13087604776))) (node (node (node (lf 11074117765) (lf 2064491) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 761947) (lf 3473717)) (node (lf 99516071190675) (lf 1107989974220161190) (lf 9076870068535266394278) (lf 3359079)) (node (lf 8117414157133615890572) (lf 140200551866527) (lf 1144045712696983726) (lf 16912678936)) (node (lf 30239321546759) (lf 12175328519692063703106) (lf 925761) (lf 12080472116))) (node (node (lf 40134925950983) (lf 62125695688745) (lf 8523604047) (lf 3326271)) (node (lf 3691192343) (lf 16845889723) (lf 62129454227497) (lf 3539315)) (node (lf 2214846493) (lf 106115624206496) (lf 1859763) (lf 139648446742556)) (node (lf 1384489) (lf 15906611405) (lf 3326217) (lf 139650191573046))) (node (node (lf 9961593105864873598982) (lf 3557187603) (lf 6913040483) (lf 3244363)) (node (lf 18143619768341) (lf 106115557138605) (lf 128108474212521) (lf 3408255)) (node (lf 88521357598865) (lf 97926681079912863791333380) (lf 8523833435) (lf 12080021539)) (node (lf 1044931881915941000) (lf 5436465225) (lf 3522845) (lf 1925187)))) (node (node (node (node (lf 1597575) (lf 136354743648356) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 136903761928345) (lf 3195179)) (node (lf 12013756563) (lf 846776247694688404) (lf 57731273482279) (lf 3490145)) (node (lf 10404369013426501156891) (lf 96114251527134608856825886) (lf 1067481769849749676) (lf 98966247473176)) (node (lf 99517413531813) (lf 12101532530700077023240) (lf 1148555360443678942) (lf 11275165736))) (node (node (node (lf 4764803079) (lf 16643981424) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 6241755165) (lf 3408183)) (node (lf 99516071190661) (lf 9076653868811560468630) (lf 62129454243941) (lf 3539303)) (node (lf 86441664369572614550765582) (lf 140200551768223) (lf 62129856946225) (lf 92369446043676)) (node (lf 56628540137479) (lf 1794255) (lf 3227907) (lf 139650057355316))) (node (node (lf 40134926082057) (lf 62126769446953) (lf 140202699514015) (lf 3227973)) (node (lf 3691175943) (lf 35738222026805) (lf 66528037642313) (lf 3449251)) (node (lf 2214846481) (lf 811075) (lf 16712130743) (lf 100066161770526)) (node (lf 26940786663433) (lf 6376005711) (lf 3178773) (lf 125357211287616))) (node (node (lf 26939175854089) (lf 12282405043) (lf 1876069) (lf 3342673)) (node (lf 1261021641035644936) (lf 139101174472877) (lf 1117020816129196200) (lf 9663963152)) (node (lf 106113677893777) (lf 1026932878448541828) (lf 17114833147) (lf 13422362659)) (node (lf 876603) (lf 62127843385361) (lf 3244321) (lf 16644595832)))) (node (node (node (node (lf 1409359877) (lf 15435956326) (lf 1409359877) (lf 1409359877)) (lf 15906218125) (lf 1794139) (lf 3326251)) (node (lf 3556941843) (lf 34638307581975) (lf 56631493189671) (lf 3228003)) (node (lf 102815008792731) (lf 106115691372719) (lf 62129856897103) (lf 13087473688)) (node (lf 125905424130181) (lf 128107132035209) (lf 1148553160883421374) (lf 139649252048936))) (node (node (node (lf 10134560903) (lf 139654620758136) (lf 10134560903) (lf 10134560903)) (lf 12819226791) (lf 1826911) (lf 3359035)) (node (lf 810733705035423876) (lf 4228341787) (lf 66528037642343) (lf 3244399)) (node (lf 122606218076311) (lf 1581121) (lf 1007667) (lf 10469531676)) (node (lf 96218610196615) (lf 5436448837) (lf 3326211) (lf 109963377180726))) (node (node (lf 110511187370119) (lf 106114751783057) (lf 778333) (lf 3227975)) (node (lf 87421443301511) (lf 11658630518499585654812) (lf 136904835916005) (lf 3187075)) (node (lf 2214830105) (lf 1859779) (lf 2039929) (lf 125354929586206)) (node (lf 10920940888539839889416) (lf 7449862223) (lf 3408153) (lf 12885819456))) (node (node (lf 82209907356971112272592904) (lf 12282388627) (lf 13134568226422340206660) (lf 3490133)) (node (lf 119307280507029) (lf 139100905971869) (lf 1007723) (lf 13087408144)) (node (lf 319523) (lf 4899528711) (lf 17114816699) (lf 917539)) (node (lf 1532079) (lf 114912791199944) (lf 3309861) (lf 17047249022))))) (node (node (node (node (node (lf 155653) (lf 136352864600136) (lf 155653) (lf 155653)) (lf 7315267629) (lf 22817767444) (lf 3326247)) (node (lf 3422724115) (lf 1387141674136125460) (lf 130307766132901) (lf 3473751)) (node (lf 720660063086346376) (lf 35738356244535) (lf 1941613) (lf 136349106503696)) (node (lf 55528357437477) (lf 1646665) (lf 139104060407996) (lf 100066832859176))) (node (node (node (lf 4630683653) (lf 1925232) (lf 4630683653) (lf 4630683653)) (lf 7449485359) (lf 14967087323) (lf 3309875)) (node (lf 3557007381) (lf 11437260579116744491030) (lf 131407277777063) (lf 3457381)) (node (lf 121506840682645) (lf 140200686117023) (lf 110621361574202983892762670) (lf 15771828248)) (node (lf 1368103) (lf 745549) (lf 991345) (lf 109963242962996))) (node (node (lf 13356032135) (lf 8781505959783715618958) (lf 8523603999) (lf 3326269)) (node (lf 2080579607) (lf 12819341499) (lf 57731273269289) (lf 3359091)) (node (lf 1318945) (lf 106115624304816) (lf 2023603) (lf 10469900316)) (node (lf 127005875298439) (lf 7315628109) (lf 3547567) (lf 12214730806))) (node (node (lf 110512261243017) (lf 1466419) (lf 6241787937) (lf 3490121)) (node (lf 711652314142883974) (lf 103916399665309) (lf 128108608430249) (lf 3416479)) (node (lf 87045020344130017658339344) (lf 6778626117) (lf 136905708339416) (lf 16912728094)) (node (lf 1044931881915957412) (lf 16040714383) (lf 3244315) (lf 15301640259)))) (node (node (node (node (lf 1204357) (lf 15301697636) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 188022797156374) (lf 3506473)) (node (lf 10134659219) (lf 103366241173668) (lf 1062975421309026468) (lf 3318163)) (node (lf 972865490711117960) (lf 69823216705591) (lf 13429720636300764741676) (lf 86871619387416)) (node (lf 55528894275589) (lf 57729259970569) (lf 69826438225983) (lf 109962437656616))) (node (node (node (lf 11074183301) (lf 2064619) (lf 11074183301) (lf 11074183301)) (lf 4228243471) (lf 6241869853) (lf 3506485)) (node (lf 99516339626131) (lf 1107989974220161174) (lf 9076843046387410583718) (lf 3408231)) (node (lf 52231030448159) (lf 105015642808479) (lf 1076488969238724782) (lf 139648178307096)) (node (lf 56628540153895) (lf 1695949) (lf 3162371) (lf 12080513076))) (node (node (lf 22541666164741) (lf 26941055115281) (lf 6375989279) (lf 3350935)) (node (lf 2080563219) (lf 12550824091) (lf 66527500738633) (lf 3252619)) (node (lf 18144022437905) (lf 106115489988768) (lf 1126035161941164210) (lf 10603487262)) (node (lf 26940786663461) (lf 15906480269) (lf 3211535) (lf 12885450816))) (node (node (lf 96217938927759) (lf 3959873587) (lf 106993846205060452603936802) (lf 3293515)) (node (lf 13745439023113) (lf 106115557138589) (lf 136904835670185) (lf 3506559)) (node (lf 106113677910169) (lf 125907840344261) (lf 8523833403) (lf 12214255651)) (node (lf 385069) (lf 5436448841) (lf 3440927) (lf 917571)))) (node (node (node (node (lf 1597587) (lf 16913301604) (lf 1597587) (lf 1597587)) (lf 11611185293) (lf 16644776136) (lf 3244331)) (node (lf 1220629) (lf 103366241058964) (lf 61029942616103) (lf 3514795)) (node (lf 10404369013426366930962) (lf 106115691405495) (lf 1135037413930401964) (lf 100065759117336)) (node (lf 125905692598437) (lf 12101532530700077006856) (lf 1148555360443678910) (lf 11275206696))) (node (node (node (lf 2617434119) (lf 2064496) (lf 2617434119) (lf 2617434119)) (lf 12819243183) (lf 139103053766813) (lf 3473719)) (node (lf 99516339626117) (lf 4228358203) (lf 66527500755045) (lf 3178861)) (node (lf 88521357615255) (lf 7084410014100092207262) (lf 7584210993) (lf 98966515908636)) (node (lf 88858040197222780681601030) (lf 1925339) (lf 3252619) (lf 105565330604086))) (node (node (lf 79791760533807327459983364) (lf 62125695639569) (lf 122610177917086) (lf 3293509)) (node (lf 84022336846697872777953286) (lf 35738221977645) (lf 66528037642281) (lf 3473785)) (node (lf 4362346527) (lf 1614019) (lf 17114783975) (lf 105563719991326)) (node (lf 57727112241161) (lf 6375989319) (lf 3162391) (lf 126456722931776))) (node (node (lf 26940249612297) (lf 12550840499) (lf 59930162520133) (lf 3375445)) (node (lf 1261025489527685128) (lf 139101174472861) (lf 893035) (lf 98965710602256)) (node (lf 106113677861009) (lf 1630279) (lf 16980599003) (lf 15301640227)) (node (lf 10994736881380318609442) (lf 7583965201) (lf 3178789) (lf 2064451)))) (node (node (node (node (lf 2483101701) (lf 136354877866086) (lf 2483101701) (lf 2483101701)) (lf 1433647) (lf 6376104027) (lf 3178801)) (node (lf 1946361877) (lf 1396149973036711974) (lf 13208364209916567371846) (lf 3309923)) (node (lf 981886983818403986) (lf 106115691372703) (lf 62129856897071) (lf 109961363914776)) (node (lf 125906229502117) (lf 7969930299079227113608) (lf 1040505) (lf 100067638165556))) (node (node (node (lf 11208302727) (lf 17047715966) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 778331) (lf 3178813)) (node (lf 1237015) (lf 8254906427) (lf 62129454243913) (lf 3285391)) (node (lf 122608365592731) (lf 35738356260897) (lf 811059) (lf 109961632350236)) (node (lf 127005338443943) (lf 6241787981) (lf 3350935) (lf 125356540198966))) (node (node (lf 110512261111943) (lf 106114751766697) (lf 6376103969) (lf 3342663)) (node (lf 100615985504407) (lf 11658630518499183001628) (lf 128108608659657) (lf 3219847)) (node (lf 2214830097) (lf 1613893) (lf 25233924200) (lf 126454441230366)) (node (lf 10920940892388331929608) (lf 100949364644900102929432590) (lf 3473689) (lf 136352327729216))) (node (node (lf 82209907429036952849072140) (lf 837769598330101906) (lf 13134568226422340206628) (lf 3539285)) (node (lf 119307817394327) (lf 139100905906333) (lf 1941739) (lf 109960827043856)) (node (lf 417827) (lf 6912860231) (lf 139105000063196) (lf 16643981347)) (node (lf 128655344124076) (lf 119860928987282) (lf 3162407) (lf 125357748158536))))) (node (node (node (node (node (lf 155655) (lf 16913072200) (lf 155655) (lf 155655)) (lf 4094009381) (lf 22817570836) (lf 3375401)) (node (lf 1812127763) (lf 1387137825643986964) (lf 1062977070778040516) (lf 3490135)) (node (lf 972865490711134356) (lf 35738356211759) (lf 62129722662989) (lf 16912613392)) (node (lf 29139809902597) (lf 44535120453701) (lf 2089087) (lf 105564391079976))) (node (node (node (lf 4630814725) (lf 16643981419) (lf 4630814725) (lf 4630814725)) (lf 4228243495) (lf 14832853203) (lf 3375413)) (node (lf 3556941829) (lf 105015642742935) (lf 128108608413863) (lf 3506533)) (node (lf 8117288054694580748428) (lf 105015911309471) (lf 140203773452495) (lf 10201464856)) (node (lf 30239724216359) (lf 876621) (lf 8121098305) (lf 125356405981236))) (node (node (lf 1122313) (lf 1450033) (lf 8523604059) (lf 3211583)) (node (lf 30238247673863) (lf 12685107379) (lf 66528037642341) (lf 3391859)) (node (lf 18144022470681) (lf 106115624304800) (lf 2056419) (lf 136349911810076)) (node (lf 819750800968704134) (lf 14832738501) (lf 3383707) (lf 136351656640566))) (node (node (lf 24740957921293) (lf 3691421747) (lf 761889) (lf 3162443)) (node (lf 819742003734659206) (lf 139100906021045) (lf 136904835899593) (lf 3359103)) (node (lf 88521357631641) (lf 5167947781) (lf 16712007896) (lf 139648580960286)) (node (lf 1044928033423917192) (lf 8781650092566125265038) (lf 3277083) (lf 15302418532)))) (node (node (node (node (lf 1597573) (lf 15772450916) (lf 1597573) (lf 1597573)) (lf 12685025453) (lf 22952001558) (lf 3522857)) (node (lf 14161191059) (lf 103366241173652) (lf 1062977070777794724) (lf 3375457)) (node (lf 50029859676187) (lf 69823216672815) (lf 139104127590605) (lf 10200834072)) (node (lf 88255274378863047984037892) (lf 12101532530700077023300) (lf 14093884496544365527102) (lf 125355600674856))) (node (node (node (lf 13221666949) (lf 17046683755) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 761933) (lf 3522869)) (node (lf 86321931657349) (lf 1107986125593821334) (lf 9076870067985174806694) (lf 3457383)) (node (lf 86441664369572614550798358) (lf 140200551833775) (lf 1144045712696787118) (lf 86871887822876)) (node (lf 56627600613383) (lf 1794253) (lf 3187075) (lf 136351522422836))) (node (node (lf 22541666230281) (lf 62125695672361) (lf 8523603999) (lf 3547567)) (node (lf 3691175955) (lf 9224227824150620029082) (lf 66527500738601) (lf 3375481)) (node (lf 35736342749209) (lf 565315) (lf 17114800375) (lf 92369580261406)) (node (lf 22542605918217) (lf 1695823) (lf 3522833) (lf 13087801408))) (node (node (lf 783713206245908614) (lf 3691405331) (lf 15504023779) (lf 3342667)) (node (lf 10330320810210796666888) (lf 139101174472885) (lf 1117020816129425576) (lf 83572547584016)) (node (lf 106113677910161) (lf 125907571875973) (lf 8255135803) (lf 12885426211)) (node (lf 483373) (lf 7583965257) (lf 3490079) (lf 1597552)))) (node (node (node (node (lf 106662426886276) (lf 139653278580836) (lf 106662426886276) (lf 106662426886276)) (lf 15906218149) (lf 14564262040) (lf 3260715)) (node (lf 1677893651) (lf 1499191) (lf 57731273252903) (lf 3162467)) (node (lf 10404369013426501148690) (lf 106115691405471) (lf 1957999) (lf 105563317338136)) (node (lf 99517145063557) (lf 128106595147913) (lf 1148555360443547838) (lf 136350717116456))) (node (node (node (lf 4764917767) (lf 17046683760) (lf 4764917767) (lf 4764917767)) (lf 11879702671) (lf 139103053652125) (lf 3506487)) (node (lf 702645114753925252) (lf 4094124083) (lf 57731273498697) (lf 3244397)) (node (lf 122606352326807) (lf 9371810785588751483038) (lf 111225344864161882050265136) (lf 100066027552796)) (node (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 3260675) (lf 12214362166))) (node (node (lf 79791760605864921497911300) (lf 91882494649641645491191824) (lf 139652943790238) (lf 3342661)) (node (lf 87421443301523) (lf 35738221977629) (lf 62129453998121) (lf 3506553)) (node (lf 18143888220177) (lf 1630403) (lf 17114783927) (lf 10603749406)) (node (lf 10920688686960707141640) (lf 7449731143) (lf 3211543) (lf 12885778496))) (node (node (lf 44533509398537) (lf 12148170899) (lf 55531981545509) (lf 3391829)) (node (lf 1261025489527668744) (lf 103915996946589) (lf 909419) (lf 100065222246416)) (node (lf 864779649745649808) (lf 5302198343) (lf 16980598971) (lf 15435874339)) (node (lf 1433773) (lf 101553901283135817486237712) (lf 3195173) (lf 2064579)))) (node (node (node (node (lf 4630585349) (lf 16913317990) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 8255152219) (lf 3211569)) (node (lf 1677893637) (lf 1396149973036711958) (lf 13208364209916567371814) (lf 3342691)) (node (lf 1286173) (lf 140200686117047) (lf 69826438291535) (lf 125354526933016)) (node (lf 810742502202318980) (lf 8560226109437932765320) (lf 1040497) (lf 105565196386356))) (node (node (lf 11208351879) (lf 12819226767) (lf 778319) (lf 3244349)) (node (lf 17044108140563) (lf 3959840795) (lf 62129454243881) (lf 3342703)) (node (lf 7010483411371519295630) (lf 4362477601) (lf 203417839222834) (lf 125354795368476)) (node (lf 100616656707719) (lf 6241755205) (lf 3416479) (lf 126456051843126))) (node (node (lf 110511187370117) (lf 106114751766673) (lf 778321) (lf 3375433)) (node (lf 100615582834823) (lf 106115557187765) (lf 128108608659625) (lf 3244411)) (node (lf 4362346525) (lf 5167980613) (lf 136905708339416) (lf 10604077086)) (node (lf 10920940892388331913224) (lf 16040730831) (lf 3490073) (lf 16913006656))) (node (node (lf 7674638247921714299016) (lf 1482805) (lf 13134550210374361710628) (lf 3359063)) (node (lf 88520954912905) (lf 7084401006900703232156) (lf 1958123) (lf 125353990062096)) (node (lf 811043) (lf 6912794631) (lf 139105000063164) (lf 2064419)) (node (lf 1417261) (lf 6241689621) (lf 3211559) (lf 126457259802696))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139651399532616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020201997) (lf 6375923735) (lf 3408169)) (node (lf 3422740499) (lf 11363464594523139899412) (lf 1062977070778040484) (lf 3539287)) (node (lf 972861642219094152) (lf 35738356211743) (lf 62129722662957) (lf 139647641436176)) (node (lf 55528894308389) (lf 40136939708425) (lf 8523735103) (lf 11274838056))) (node (node (node (lf 11074084997) (lf 16644923512) (lf 11074084997) (lf 11074084997)) (lf 3154436111) (lf 1810525) (lf 3391797)) (node (lf 83417800140907063963435012) (lf 855784546461073558) (lf 9076870068535266394310) (lf 3539301)) (node (lf 8117414157133615939732) (lf 140200551866551) (lf 140203773452463) (lf 136349643374616)) (node (lf 56628003282983) (lf 745551) (lf 991297) (lf 126455917625396))) (node (node (lf 22541666164743) (lf 26941189333009) (lf 6376087583) (lf 3277119)) (node (lf 1677910023) (lf 12819325107) (lf 62129454227529) (lf 3506547)) (node (lf 18144022470673) (lf 869299194305052832) (lf 2056371) (lf 16912711708)) (node (lf 1035923583082487942) (lf 15906480325) (lf 3178761) (lf 16912924726))) (node (node (lf 9961448981879765196806) (lf 3959857203) (lf 1585318752055590944) (lf 3195211)) (node (lf 1253401) (lf 139100906021021) (lf 136904835899561) (lf 3383707)) (node (lf 106113677910173) (lf 6778560517) (lf 2056315) (lf 11274616867)) (node (lf 1044931881915957384) (lf 1712209) (lf 3326235) (lf 15435874371)))) (node (node (node (node (lf 1204359) (lf 15301738596) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 22951804950) (lf 3162411)) (node (lf 10403111059) (lf 99517749035156) (lf 1892455) (lf 3408225)) (node (lf 10404368998033204142098) (lf 69823216672799) (lf 139104127590573) (lf 92369177608216)) (node (lf 88255274414894044026257412) (lf 12101532526851584983048) (lf 140203773386943) (lf 126455112319016))) (node (node (node (lf 1543577607) (lf 17047576702) (lf 1543577607) (lf 1543577607)) (lf 7449468943) (lf 761885) (lf 3359031)) (node (lf 99516339658901) (lf 1107989974220062870) (lf 1908841) (lf 3506535)) (node (lf 86441664369572614550798350) (lf 140200551833759) (lf 62129856946257) (lf 10469269532)) (node (lf 56628540203047) (lf 1925325) (lf 3195139) (lf 16912908340))) (node (node (lf 40134926016521) (lf 62126769446957) (lf 140202699612319) (lf 3178821)) (node (lf 3691241495) (lf 1548349) (lf 57731139051561) (lf 3408249)) (node (lf 2214846489) (lf 581699) (lf 16712130791) (lf 98966650126366)) (node (lf 57727112241189) (lf 5436465223) (lf 3490067) (lf 109964048269376))) (node (node (lf 1187857) (lf 92484965266054652776169490) (lf 1053968771944571074) (lf 3457359)) (node (lf 1261025489527685140) (lf 106115557073053) (lf 1049465172316979368) (lf 85771570872336)) (node (lf 106113677893785) (lf 918844288368394372) (lf 13946306040904549089338) (lf 1597475)) (node (lf 483375) (lf 5436416017) (lf 3522847) (lf 16643981379)))) (node (node (node (node (lf 1089541) (lf 15435915366) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 16644776088) (lf 3309867)) (node (lf 1946329107) (lf 30239992635415) (lf 61029808365607) (lf 3195235)) (node (lf 87421711769747) (lf 140200686117051) (lf 69826572574823) (lf 10201096216)) (node (lf 125906229469349) (lf 119310502109321) (lf 1148555359906676926) (lf 16912810024))) (node (node (node (lf 4765048839) (lf 16913465464) (lf 4765048839) (lf 4765048839)) (lf 16040468655) (lf 121510666272924) (lf 3522871)) (node (lf 810733705035423890) (lf 8254890043) (lf 57731273498665) (lf 3342701)) (node (lf 122608365609119) (lf 9371806279240076607646) (lf 1007715) (lf 105563585773596)) (node (lf 100617059377319) (lf 1679437) (lf 3293443) (lf 13087719478))) (node (node (lf 92919001325703) (lf 106114751783081) (lf 139652943691934) (lf 3211591)) (node (lf 100615582834835) (lf 33538661785629) (lf 66527500509225) (lf 3539321)) (node (lf 35736342732825) (lf 1728707) (lf 16577781943) (lf 109961766567966)) (node (lf 10920940892388331929636) (lf 5302181903) (lf 3375385) (lf 15772155968))) (node (node (lf 82208726765350394861289480) (lf 12550856883) (lf 57731139018789) (lf 3473749)) (node (lf 88520954929301) (lf 139100905971885) (lf 876643) (lf 105562780467216)) (node (lf 303139) (lf 6912811079) (lf 17114816731) (lf 1925155)) (node (lf 1532077) (lf 114912858284177) (lf 3227941) (lf 17046683715)))) (node (node (node (node (lf 4630618117) (lf 139653412798566) (lf 4630618117) (lf 4630618117)) (lf 4228259887) (lf 8255135771) (lf 3244337)) (node (lf 3556974613) (lf 1396146124410372118) (lf 13208337187768711561254) (lf 3375461)) (node (lf 51129237069845) (lf 106115691307167) (lf 110620845065368920025317422) (lf 126454038577176)) (node (lf 1026915284316102788) (lf 8560262138234951729288) (lf 8523751489) (lf 12080144436))) (node (node (lf 11208417415) (lf 16040583343) (lf 1040479) (lf 3277117)) (node (lf 30238247673875) (lf 8254873627) (lf 66527500755017) (lf 3457393)) (node (lf 8191210140627843104910) (lf 106115691421873) (lf 2056439) (lf 126454307012636)) (node (lf 127005875314855) (lf 7315497029) (lf 3482023) (lf 12214689846))) (node (node (lf 110511187435657) (lf 106114751733905) (lf 6376005665) (lf 3408201)) (node (lf 100615985488019) (lf 106115557187741) (lf 136904835915977) (lf 3309947)) (node (lf 2214797329) (lf 6778593349) (lf 16712122600) (lf 10604118046)) (node (lf 128104447402149) (lf 16040714439) (lf 3522841) (lf 139650862661696))) (node (node (lf 7674638256168252833928) (lf 29140480991253) (lf 13134568224772871192612) (lf 3408215)) (node (lf 119307817394325) (lf 9298023808194401632412) (lf 1925347) (lf 126453501706256)) (node (lf 1351717) (lf 98531217785703672605851654) (lf 139104999932092) (lf 17046683683)) (node (lf 3288703013) (lf 22817767492) (lf 3227943) (lf 13422649416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10222b7c4f90add 0x10f4204483d86ee 0x12e43e1483f86f6 0x150c15748418f7a) (w 0x9c415542a7854e 0x2cc0ca8292855f 0xc5c19081fa9087 0x1a8637186a0862f)) (q (w 0x2116132809f0505 0x19f2423c2eb0519 0x212e32e88498dce 0x18d424f853b053d) (w 0x1a142df85c10d5a 0x130c0d5840b0d06 0x1b9c31745bf86ee 0xa74427c5d7109b))) (q (q (w 0x214604f826501de 0x7cc18681a50535 0x16cc2f98613031a 0x1c2d585b10b5a) (w 0x214e06480ee831b 0x103442ac8490bad 0x33c132829c90af 0x216e2b8857a90b3)) (q (w 0x103a372c6e70dc9 0xbb43ef485d819e 0xc5418f81fa90bf 0x218e0b5810890c3) (w 0x126a432c5670b19 0x15c42bf486788d2 0x21ae275856490d3 0x21b633e86e70ce5)))) (q (q (q (w 0x14fc2a6857d1075 0xbb4434486f8ac2 0x21ce373868c90e3 0x102443ac86d0809) (w 0x1714361853c90ef 0x21e626f855c8d87 0x21ee35686c10d05 0xa9a43ec84d0c49)) (q (w 0xcbc155487f865e 0x1b8c33a48818aaa 0x1c9a442c68f1107 0x221e38d871d09ca) (w 0x21ce23388730cf9 0x452348c6930d21 0x1eca08ac41f057e 0x119a20fc7df1102))) (q (q (w 0x15c42be4885910a 0x1cb60b7872c9113 0x4f22eac5d501a5 0x150c146488b82ca) (w 0x223e12d81fa911b 0x22463d184110f59 0xa6a449c54d0abd 0x99414248958c5e)) (q (w 0x22662a3857c912f 0x19aa44dc1970515 0x7cc1d486170d16 0x227e2a88560913b) (w 0x158a450c2750519 0xbb42bf48a389d6 0x5ac1918348914b 0x7cc2dd8618914f))))) (q (q (q (q (w 0x5bc057879c8c33 0x1d1c43887489153 0x22a439b87331157 0x22b62aa82aa9153) (w 0xd0a457c1bd054d 0x22c61768191062e 0x15fa459c53b08f9 0x15d40fd48b585f2)) (q (w 0x22e610581fa916f 0x5245dc6e30c4d 0x1a4c31547f18fe2 0x22fe14288bd8cf2) (w 0x1b0433b48c1880a 0x11f420288c38d46 0x231e2b888b4918b 0xa9a464c2f90519))) (q (q (w 0xc9c0fd48cb836e 0x23363498678864f 0x7ea467c5030b05 0xc5618f8315041e) (w 0xab218fc6e70d51 0x185c0f948d18aaa 0x234e2a685608c2f 0x235612d819103d1)) (q (w 0x235e2e2867d0819 0xd2a464c2711191 0xa6a46cc16f05e6 0x1b8c30343098612) (w 0x2b408546278c4e 0x17043428408815b 0x236e2b885908b83 0x184c46ec6cb0b61)))) (q (q (q (w 0x85428948df800e 0x7ea289c4850912 0x19f420448e185ee 0xb9447048e38b8a) (w 0x19a2472c28d11c3 0x23761d4800711ba 0xa3a473c6cb0cd1 0x10fc20448e984e2)) (q (w 0x19d4371865e91d7 0xa6a477c38d11db 0xbec0fd48f184ca 0x61c23e42e785ce) (w 0x16e62dd85b891e7 0x16ee2de867507fd 0xa34192821103f5 0xc9613882af051e))) (q (q (w 0x18d447ac6930d09 0x228605588a091ef 0x132447cc18703ad 0x23f613b81fa91f7) (w 0x100a47fc0b31191 0x157a480c42f0146 0x129625289038a9e 0x24160c384cf08f9)) (q (w 0x241e3e8835f0f9d 0xa7a2bcc57903f5 0x1a4c331490991ee 0x177e2e185de8cc7) (w 0xd2c1a482ef10c1 0xd7c1ff490b82ce 0x243e04d8732921b 0x1a488c1670689)))))) (q (q (q (q (q (w 0x22522d8c5b30b62 0x21b447545b38b8a 0x8c41a145c58806 0x19d420148958472) (w 0x8e411883468ceb 0x245602680f29227 0x245e3d1835f0f49 0x24660e088fd0555)) (q (w 0x183248dc2710515 0x170c31b460d8b86 0x6ee0dd81fa8c6f 0x24761f684d50721) (w 0x18b248fc09f112d 0x237c0f945c38b86 0x237e0cd891a8c5b 0x7ca490c3ed0719))) (q (q (w 0x133c40746138c26 0x19a633483a89247 0x7ea492c2dd03f5 0x1afa171c2f505c6) (w 0x131c1c646bf8d82 0x1a8432f492786be 0x23ee12888fa9253 0xa32495c6a10c0d)) (q (w 0x844146492d8056 0x24be04f82848423 0x243a330c6c10cc1 0x24413d490f813e) (w 0x9ee13182908123 0x121a03fc3f900fd 0x220c2ec43f98a1e 0xffa499c4051263)))) (q (q (q (w 0x16ac0034935885a 0x16f433a45ab8b5a 0x100a2dec5d90b5b 0x24de3a38675885e) (w 0x176c304c6c10c11 0x214c42a840e8bb7 0x242420748558192 0x15e628085789273)) (q (w 0x24ee201893101dd 0x314079493d8136 0x24fe2b88592818b 0x1f0a4a0c3010541) (w 0x59c48949438b52 0x16743d5491385e6 0x251e2ce87d8928b 0x23960e2827111c9))) (q (q (w 0x1e622f0c6d90bc1 0x16a43d54949887e 0x28c21785c49297 0x1a4c3528480929b) (w 0x25462088562929f 0x18bc4a9c6e70c09 0x255606787528c5f 0x103a4abc0930805)) (q (w 0x249247bc2a311ee 0x18340eb492585d2 0x256e373869e92b3 0x2576142853b08f5) (w 0x257e18780cf11ed 0x258624d85370b19 0xd241a282591249 0x259604d873492c7))))) (q (q (q (q (w 0x259e2be84830515 0x15942b0853f0a86 0xd14287831692d3 0x25ae2b882ed0afa) (w 0xd141a5825d062d 0x151c105828a92db 0x12aa4b7c20f0afa 0x25c62a784d908da)) (q (w 0x9824b9c52703f5 0xd241a28237041a 0x25de476839292eb 0x24b6138892d1235) (w 0x100a4bcc35f0809 0x24924bdc40d10da 0x7ea4bec2ed1056 0x3b24bfc2df05de))) (q (q (w 0x241c20245bd8b7a 0x260e20f87529303 0x260a4c2c87b081d 0xa2a4c1c0bb0186) (w 0x261e0fb8273033e 0x10602080430559 0x246c045802b0fe1 0x14b2021c271051a)) (q (w 0x212c1c743df87be 0x100c436840e8a5b 0x1abc24f498986ee 0x1a16342853b0d26) (w 0xd241a5831912fd 0x103c34288f69317 0x23de46184788d0b 0x10224c6c5030af9)))) (q (q (q (w 0x1b04356498f8d06 0x1aa64a986a88d5b 0xaa2056c05d0159 0x254e18e85930946) (w 0x1a8a33cc94f0cf1 0x13642b146a38d82 0x2bc149494f8a9e 0x264e11883489323)) (q (w 0x2656174892510c2 0xd141a5825d10c1 0x9640358242932f 0xba4492899510c2) (w 0x151c146406b932e 0x109c049857f0487 0x12024cac3ff080a 0xa340bf8547131a))) (q (q (w 0x704154498d8526 0x103442486cc9333 0x267618981fa9337 0xaa24cfc1190599) (w 0x20024d0c555063a 0x256c33e49a386ee 0xddc1af840f08fa 0x8cc45c495b88d2)) (q (w 0xa3414982731173 0x10e40a049a58696 0x26a62a4828a934f 0x1a4d5c5530955) (w 0x13c1c945b98b72 0xc644c982a8935b 0x134c266880e9327 0x20d41298706935f))))))) (q (q (q (q (q (q (w 0x201c1bb86849363 0x33c3af49b38f92 0xb0c19a49b58f86 0xc9e1968326936f) (w 0x10141ff811f0259 0x1b9c36886730bd6 0xd7c206867d0d02 0x164c11d82a8823f)) (q (w 0x4b62aa8571065a 0x9c415782390559 0x12722f5c1fb0473 0x155c157467d88d2) (w 0xabc11c89b68d03 0x846108828e8da3 0x396005800901c9 0x127a4dbc231054d))) (q (q (w 0x26ee1bb89b988d2 0xa3411c83250da1 0x1554157432584e2 0x4b447046d1863a) (w 0x94c41949bd84e2 0x2342a549bf8e0a 0x270601f82a8811b 0x270e17882e103f5)) (q (w 0x27164e18237127d 0xd224e3c5470b25 0xe424dbc319136e 0xc6c15349c99096) (w 0x17be32685ee9397 0x194233cc67907fd 0x19461b483a911ce 0x239e13880db1101)))) (q (q (q (w 0x27363b180cf0f8d 0x15e40fd83290b29 0x151c27d857c8653 0xbb41a2828d134a) (w 0x165c29f8598934b 0x1d6c06787bc8b2f 0x20141af88128b33 0xa4109819e939f)) (q (w 0x84e27e852a8053 0x11ba294c4fd0a51 0xd5c1fd435986b2 0xdc61a9837086af) (w 0x14421b7c35306dd 0x154415743fb89f6 0x246165809088df 0xf7a165c5510abd))) (q (q (w 0x2bc42343df89fa 0x142e279850a8a23 0x6ca284c4f30a11 0x5e40da41b382f2) (w 0x9be0bd826e836b 0xdfa1b4c34d06d1 0x13d4290437f869e 0x148e27a85228a43)) (q (w 0x11aa28fc4f50a3d 0x5dc0c7446b89ee 0x14ae25a89ba831f 0x246217bc2f712dd) (w 0x3244c148478aae 0x25be0b689969233 0x1aa4a9c55512a5 0x5dc0c6406b82da))))) (q (q (q (q (w 0x16de2db8006831b 0x1a2d7c5af000d 0x173c04440078b6a 0x16d630781f28113) (w 0x7ca2e7c61103e5 0x188413741f38c2a 0x9be311826e8c1f 0xea2160c6390581)) (q (w 0x199c1d446118cca 0x188633583a88c2b 0xf6a1d4c66d0751 0x1a2421043db8cde) (w 0x188e34c846a8843 0x11aa31cc69d08d5 0x1a6c23546658d2e 0x11ae34a846a8ccf))) (q (q (w 0x14f2335c6c50a79 0x1b1c29e466d8d92 0x19be370856e8a7b 0x15ba344c6df0add) (w 0x1b9c160456f8dba 0x108637384208583 0xf6a335c6e30cd5 0x1a4c2ee43db8d82)) (q (w 0x17b634985ec8bbb 0x17a2044c6930111 0x19342e645e98c9a 0x174e36c85d28b9b) (w 0x16d22fdc6d90bf5 0x1b6430845b58db2 0x11ae36c846a8c23 0x16ba2fac6db0be9)))) (q (q (q (w 0x1b6c2e745af8db6 0x185636d86148b9f 0x17da326c6db0cc9 0x1b2c2ff45f78d96) (w 0x196636586588bff 0x1a311c6cb0c45 0x1aec0f940078d76 0x194e345865283e7)) (q (w 0x18822dbc68b0b6d 0x192c32446218d16 0x179e32585e68c93 0x1722301c64b0c05) (w 0x192c32145c98c96 0xd4e1a980148c87 0x52325c76f0029 0x1e2400a435586aa))) (q (q (w 0x1a2e3f280148ccb 0x52349c7cd0029 0x1fe400a46958fea 0x1a663f680148d2f) (w 0x5234dc7b70029 0x1e8400a469d8e32 0x5637c80148d77 0xed2009c0130769)) (q (w 0x441da400d801a 0xed60be86388023 0x11aa31cc17d0ccd 0x5f4326446b82fa) (w 0x188e0be86228c9b 0x2712333c847054d 0x12d44ad433f867e 0x1b160c3895c8d83)))))) (q (q (q (q (q (w 0xa02363c1870901 0x18b2364c1871166 0xa0c0c2826904ce 0x9c0cf46cb8512) (w 0x1b2236cc28f0422 0x1fc2364c8bb0d42 0x209c00680110026 0x37406b87f08db7)) (q (w 0xc1c067829c8dbb 0x6fc2ab84aa860f 0x1b8631b829c8dbf 0x1b8e1fd82170afd) (w 0x1e9a373c3271159 0xcca37cc7a306ee 0x15c446d8595047e 0x1eac28b87a68e33))) (q (q (w 0x20541af88068edf 0x9c40ca828e8f13 0x1eac26287a4832b 0x205426288348f43) (w 0x1eec26287c28f6f 0x131426887fa8f9b 0x12cc26288188fcb 0x1b8e371857a8fdb)) (q (w 0xcfc3fac3210691 0x9744ce433f9386 0x1fe61a5834504b2 0xd12423c3190691) (w 0xac145433f867e 0x7ec459c98704e6 0xd2c1a282f70466 0xa4094495b934a)))) (q (q (q (w 0x24c4200495d8526 0x8541fd498381ea 0x15fc14589878792 0x265e29f85430afa) (w 0x22da4cec8830809 0x22de2c1857f041e 0x26ee0d381ad0c59 0x256a4e2c5710b29)) (q (w 0x8540cf495b85da 0x151c145828d0056 0xa324e8c5830afe 0x7ea459c2731166) (w 0x12724e9c25d04b2 0x275623485170356 0x19f2087c085021d 0x9cc4cf49d78356))) (q (q (w 0x267e1a389d30aea 0x276628a84390b21 0x276e0bc817703ad 0x1c0a4eec4290751) (w 0x274a413c82713a6 0x100a37ac6f50f82 0x9b414e47c188b6 0xaaa05fc0bf13bf)) (q (w 0x132440849e18636 0x109c46749e389a6 0x1f241918750919f 0xc6c18e876493cb) (w 0x2f407749e593ca 0xf241fd40bd812a 0x6ac24f49e78afa 0x27ae1e4857e93d3))))) (q (q (q (q (w 0x3400880130d25 0x1441af839293db 0x27c60d4829e93df 0x20bc00680110d2d) (w 0x11a428b849a93e7 0x27de18d834093eb 0x5dc0be847b0ee5 0xc440f9864693f3)) (q (w 0xd341ff46478566 0x1844359850893f7 0x16d430d49fd89e6 0x8c240461b84aa) (w 0x2806185829a93ff 0x2802501c2030a11 0x9c41464a0184d6 0x281e19789c4940b))) (q (q (w 0x11ea504c17f04f5 0x14ec24f4a0b89ee 0x87c10e82a0941b 0x5e40bb81d8941f) (w 0x284e01a849e9423 0x88e111821d0cf9 0x3d250ac2ed0521 0x1b4a50bc04b013a)) (q (w 0x11a42ad847b0d46 0xf4c1ec849a9433 0xbb4175874687b3 0x28761768a049437) (w 0x1b5a509c0331425 0xaec1884a1f8bbe 0x27fe0c489fe9443 0x246a511c8e10521)))) (q (q (q (w 0x2542d84a2585da 0x151c2bf4a278cd2 0x186435b4a298522 0x20b2515c4f31406) (w 0x28b641487d510e2 0x11e2517ca1b0525 0xcbc3b14a318786 0x28d6281857a9467)) (q (w 0x282a51bc0510721 0x11c0624a0b89e6 0x28e601081d8818b 0x3400980110d15) (w 0x3d42ed81dc8d17 0x27b63eb89ec9477 0x16ea51ec17f0901 0x169c3ee4a3f8772))) (q (q (w 0x13cc27b84789483 0x2916131828c9487 0x762523c8b303f5 0x23845234a498346) (w 0x275c1ea849e948f 0x292e0d58469096e 0x67a526c20308f5 0x1ac2527c91b125a)) (q (w 0x213c1504a518c6e 0x16cc302484f81e6 0x2844495847c8b67 0x27ca495c17702fa) (w 0x248a417c82f0026 0x109c2dd492389aa 0x24922ddc5710afe 0x25bc0358963047e)))))))) (q (q (q (q (q (q (q (w 0x48c05a406b82da 0x151c4c3857c924b 0x294e347846693e7 0x2956411806b0e01) (w 0x208c00980110d31 0x129c11d81c494af 0x13fc1ac41c58956 0x13fe2d4883286b3)) (q (w 0x8fc1094a598fba 0x27ae4f5888894b7 0x266252ec9bd149d 0x85448d432b8656) (w 0x15c44de8a5d0afa 0x1a9446683fe9333 0xc140d7829a94bb 0xd341c687e094bf))) (q (q (w 0x6dc1544a61869e 0x2996234873e94c7 0x10061b3809d0801 0x129625384a50951) (w 0xa9a533c0cf0819 0x84c2c94a698176 0x29b62aa893e94d7 0x9821abc3570a95)) (q (w 0x155419f4a6f841e 0x29bc2c1433f863a 0x29c6175873094df 0x29ce3c684c50f25) (w 0x2ec53ac42f12f5 0x29e6424883c94ef 0xbcc1a283150af9 0x8dc13043159216)))) (q (q (q (w 0x41401c810a94f7 0x20f44ec849a94fb 0x193c1b449d986ee 0x28743cb464f8b56) (w 0xbbe177834094ff 0x25ea540c0cf12f5 0xd12541c42f0146 0xd7c33c4a858646)) (q (w 0x136423684848cf3 0x2ae0558664950f 0x11ba4b8c1c312e1 0x270613885511382) (w 0x4b425183e10425 0x155418e893f138a 0x10542b04a899342 0x8ec25182129517))) (q (q (w 0x149c4e389a0951b 0xfc0e349c78382 0xb7c4e9890a807f 0x136423684a485bf) (w 0x32420644a58a9e 0x2a4626c855e951f 0x31c2dc4a938a9e 0x2a561d4840d0182)) (q (w 0x159254bc20f0685 0x21ec24d4a99882a 0x5c44e9834a9537 0x2a7e43d849e953b) (w 0x25fa16fc2df12dd 0xc8c1a28597046e 0x2712550c90b02ce 0xd7c4624aa38a9a))))) (q (q (q (q (w 0x2a9e4388796954b 0x165a554c849081d 0x8542f54aab846e 0x15fc2c1853f0aea) (w 0xc4c45c45eb9236 0x19741c84aad9236 0x23de47b8404955f 0x11ea17ac2f511bd)) (q (w 0x2aa46fc4690962 0x4e409240ab8166 0x106c20140b3826a 0x5e40bd829a8273) (w 0x2ace064840e9563 0x101255ac16101dd 0xfb43f54ab7813e 0xd341a784af071a))) (q (q (w 0xd3c5594ab98cc2 0x2af645e82829577 0x2b060518abf9202 0x2b0e42486cd0ab5) (w 0x154c2928381094d 0x2b160cb8292894f 0x160a563c0a30505 0xbcc2bf4ac985e6)) (q (w 0xd3c4f44acb8ae2 0x270c43449e986a2 0x2b3e2288596959b 0x143c2b882f10af9) (w 0x1b86370868695a3 0x2b4e1a8834d11e5 0xa0a56ac9590d4d 0x77256bc6c30c4a)))) (q (q (q (w 0x130c4f44ad98c0e 0x2b760b7810495b7 0x24861a6834f1241 0x137c3f08ab9131d) (w 0xd3455b498f869e 0x24844948904956f 0x13643f587870fc6 0xd441a684af09c2)) (q (w 0x2b7e2b3866a9573 0x15342c88a5b0b29 0x2b86257855e94b7 0xc7c4ec85710fe5) (w 0x2b9606480f295c7 0x79a451c4111145 0x994560405780ae 0x2b9e21388689583))) (q (q (w 0x3ba574c2650cd5 0x156a499c34d1266 0x11b42444aeb899a 0x2af655e840495db) (w 0x2112577c59f0f95 0x82c1fc4af1859e 0x1984257892095e7 0x1e1c4f487e695eb)) (q (w 0x2bd43f084eb09be 0x2bd625787b50d5a 0x265c3fb82ed15dd 0x1c5c20885610a9a) (w 0x1a84569879f1576 0x1f8c4f487f30d56 0x137c27287870fce 0x1a0c25787b509d6)))))) (q (q (q (q (q (w 0x23842dd49e995ea 0x1fdc3f988db0a4e 0x197c4c788eb0872 0xd3c277854f14c2) (w 0x1a0c257834d0fd2 0x27a43f083ed15ea 0x198c49047e98392 0x1f9c4c7cadb0d5e)) (q (w 0x12bc3da87e909b2 0x263a3f4c9e90fc2 0x1ed44f487e1095e 0x1ed455c87e68f6b) (w 0x27a43f087e90f3e 0x19742a68ae28f6b 0x1f9c4758a610fee 0xfb43da878709c2))) (q (q (w 0x2bd434189e90fc2 0x1ed61a8834f095e 0x157c2a6859d0fed 0x10442b247b58f6a) (w 0x263e03186d88fd3 0x3c23dac7b50fd5 0x168c3f549e99262 0x1ed63da8a618fde)) (q (w 0x103a55cc1a303b5 0x2a42569c34f1586 0x216c3fb4a918aae 0x11e447584270a06) (w 0x220c3508849121a 0x248432f865d0fe6 0xd441a6834f098e 0x21fc3aa485b8fc6)))) (q (q (q (w 0x1fdc22080bb0346 0x11e42138a348eab 0x1fcc2b889fb15b7 0x1a7c3398351069a) (w 0x2bbe13f866a95c7 0x23a42bd879f0ace 0x24c3f9850302fe 0x101423c847d084e)) (q (w 0x1ed41a8834d13f6 0x2b8c3fb88eb0cfe 0x2b8e1a786730d3e 0x10242078755093d) (w 0x2b8c424831f11d6 0x1d563da8351069e 0x12d43f084110ac1 0x1d563da85510eaa))) (q (q (w 0xab2571c6cf0ab5 0x24843f54af5837e 0x2bde3f086631243 0x216e3f0885b0fd5) (w 0x157c26c89d90fcd 0x1fdc42d87f30ae2 0x15441a8834f11d6 0x2bdc35787e10f6a)) (q (w 0x1a0c330892090b7 0x1d563aa87e29243 0x1f863f0892110b5 0x10442a884e50ac5) (w 0x1d5443c87e690b7 0x15443f0841110b6 0x1ed42a88ae10f6a 0x18c084475594c2))))) (q (q (q (q (w 0x1f9e4c781068fc3 0x21e62aa832f0561 0x1ce2474c19711d1 0x27c429473985d6) (w 0xc0c040862c9243 0x263e14d8a5f053e 0x27660cb82730515 0x223a52fc37b11d5)) (q (w 0x155c154488f84ae 0x25462a7895094c3 0xe3a1b8c02d06e1 0x2bde2958377039a) (w 0x27c39b88b50f39 0xbe439b4af98136 0x127c11481b295f7 0x11b436f42298936))) (q (q (w 0x15f4241891a95fb 0x2bfe1658571137a 0x2c0604c80a50b71 0x3400880130d39) (w 0x134440c469d8e46 0xc9c5364b03897e 0x2a3e4248a8e94db 0x15ec10b82c303f5)) (q (w 0x48c1a54b058afe 0x3452b4b078526 0x17c2094a579046 0x2bf2584c103020a) (w 0xbcc2be4afd89ba 0xf8c1094b0b8a8a 0x151c4c942418482 0xa7c01b840e87c7)))) (q (q (q (w 0x1b5c36686371092 0xf3c1bf4b0d81a2 0x2c46064829e961f 0x9444ed8605109a) (w 0x5ec0bc84af0ef2 0x276a589c4110e1a 0xddc128849f0d52 0x12bc26c87750ef2)) (q (w 0x1dfa354c17d02f2 0x2c5e2a68b158b42 0x1d2c04981690205 0xa7c18384050176) (w 0x1a943788637119a 0x11f4022804f0d4e 0x1aa43b9835f1256 0x5dc0bd8179095e))) (q (q (w 0x1aa658b855f02fa 0x18d4495c8f50819 0x216458cc0cf162f 0x95c0ea87669637) (w 0x40c122897f008a 0x1ddc0bc890b068a 0x1de20eac16502ee 0x75458ec76d0b52)) (q (w 0x1cbc04f870d0126 0x5e414f80bb0146 0x756558830102f6 0x5ec21f892b0a79) (w 0x1ddc192492b82fa 0x287c2ad43258aa2 0x21ec2054a1f81de 0x25ea205c3770a56))))))) (q (q (q (q (q (q (w 0x229458fc093084e 0x1df42d0876d143a 0x24ae21f892b0ace 0xc6c590c5a10ed9) (w 0x2ec061846f0e96 0x2ec192492b9256 0xc9607a80f30126 0x24b4146808b0c95)) (q (w 0x270415481b711c2 0x1544138877708de 0x1dc420587749647 0x13842268773164b) (w 0xe40f384e709d6 0x2c92593c0bb02f2 0x2c960bc84eb09c2 0xc641968b150ed9))) (q (q (w 0x2c9c09189d0962b 0x1db4556834b016a 0x1d2c06e82a50b42 0xa34045864b01c2) (w 0x2c54470892d04e2 0x6444cc42a58eee 0x2c54470828b064e 0x232556c2710eee)) (q (w 0x7ec32583590592 0x1ddc0c881bd037e 0x1c32046c55104e2 0x192c05482c99256) (w 0x24b41468aad0efe 0x9c43bb8b1511c2 0x17ac07f89249257 0x15443bb85610696)))) (q (q (q (w 0x2c84138828d125a 0x291c105892b001e 0x1dfc15282ad011a 0xa34496828b0aa2) (w 0x9c43bb8b1511c2 0x167c3b6408d955a 0xc9c189877f054b 0x2340cd877903f6)) (q (w 0x1ddc58a88e10516 0xbb4152408d84e2 0x2704045864b125a 0x167e046846f0ef2) (w 0x1de42cf8a1d0549 0xa9457f877e854b 0xf9c03e42a58eee 0x1dfc20882c887cf))) (q (q (w 0x2c8c3bb82a51332 0xb262a88561011a 0x14450885db0649 0x1ddc15289990ece) (w 0xb2c257808d1646 0x102a192c2c90ee2 0x5e406d874b0886 0x55c19244438176)) (q (w 0x1dc4221870d02af 0x70439787750592 0x287447288c90eda 0x9c415489c108de) (w 0xa944cc877f0ee6 0x15440468b230eee 0x1cbc0ab876c8383 0x1c3449688ff05da))))) (q (q (q (q (w 0x70404580f90c96 0x23423789c10ac2 0x261424f408d8aa2 0x70618c8a6282af) (w 0x5f40bc8377093d 0x236046877c854b 0x11f2164c5170939 0xc960be817706be)) (q (w 0x110e3bd85a30ef1 0xc943b8408d811a 0x2c40ca459f8ee6 0x6f404780e2832b) (w 0x192e4418ae28bd7 0x13407a477b8806 0x24ae356849c91cb 0x5e424e85170ef1))) (q (q (w 0x2c4228bc4af02fa 0x102a4c2c17b02f2 0x153c3bf8775087e 0xa8a205c1790a9a) (w 0x1ac455186370602 0x10e421f852b0efe 0x157c2708b250eea 0xa8e0bd81790816)) (q (w 0xa8c3b984e71531 0x39c046876b0192 0x242420642a38706 0x3243bf843f0817) (w 0x1dc4275855f0a9a 0x1dac0bd81790546 0x32420542a3811a 0x1abc33189269213)))) (q (q (q (w 0x1de4295837707da 0x13843b887730eea 0x28460bc84eb09ce 0x1ab415284bb0ef1) (w 0x10fc1bb84090d06 0x10443bf87750ee2 0x157c2b2854d0a9e 0xa8e151870d1422)) (q (w 0xa9435788f511d5 0x1c32357c4c306ee 0x1abc3b884111212 0x153c3bf8775087e) (w 0x5e42b2855f0a9a 0x66c1fc46af82f6 0x234357876a9213 0x1272357c2a30ece))) (q (q (w 0x137c3ba87790a66 0x7644ed80510ee2 0xa7c31986090d5a 0x5dc0bd81790192) (w 0x12bc151876702fa 0x14ce046876b0d5e 0x33c22080710261 0x5ac0b9874b0de2)) (q (w 0xd0c1a583010286 0x914046876b05da 0x1db4128877880e3 0x17b40ec89db00e2) (w 0x5e431986350c12 0x12bc151876702ee 0x1c6299870d0d5e 0x158458986a90ee1)))))) (q (q (q (q (q (w 0x5e4184877f0a9a 0x5ac1a2413182f6 0x4c43b682ed0613 0x2ac406783010e96) (w 0x5ec0bc8071053e 0x1dac35782a30ece 0x1c6299870d011a 0x110a046c553127d)) (q (w 0xf1c1b7407180e2 0x5f40bc82c88263 0xb262a985948547 0x1df21b7c2dd13b1) (w 0xa8c3ba407180e2 0xf1e2a6854f0efe 0x5dc48f887d1309 0xfea299c0710ed2))) (q (q (w 0xd0a2f6c3cb0432 0x233448046a9859e 0x28c14386af8c56 0x5ec16782f30e5e) (w 0x1bc6038876902ee 0x1dd426f84d90b3d 0x1dfc355869f0546 0x159c2b8866b0d86)) (q (w 0xa8e257817d02f6 0xa122cfc8c31219 0x18342e1874b03aa 0x24e435880cf0c6e) (w 0x13643ba8377054a 0x1da40bb817b02f2 0x756257844300e2 0x28c2bf82f30e5d)))) (q (q (q (w 0x23344868405084e 0x1da4192835f0d4a 0x7543b942a580e2 0x1de415184af054a) (w 0x1aa20eac77d0886 0x276c1408301048a 0x18dc30685c31562 0x1c43b4817702f6)) (q (w 0x24fc19089c282ef 0x140c3bf85150afa 0x27e428b849d078e 0x1dd40bb86a70d62) (w 0x13ac27284df0ece 0x1de415181d50ee2 0x5f43bb8179095e 0xc520bbc77d0886))) (q (q (w 0x25343a5872f02d6 0x10443b8837712be 0x15342a7877f0eea 0x5dc2af85650a7e) (w 0x1da43bb817b02f2 0x1c343be844300e2 0x28442af40718a66 0x1c458e41778aa2)) (q (w 0x8dc54e826080e3 0x9dc2118437041e 0x27ac49f83431546 0xc74544857f0afa) (w 0xa8c3b6877f0de2 0x157c3bc85a90b3a 0x1dac0bb85510eee 0x1c6221877d00e2))))) (q (q (q (q (w 0x100a0bbc5690cd5 0xb3c1404179917a 0x5f63aa871682f7 0x188a0eac3510c71) (w 0xd441da42a386a2 0xc561a8846a854b 0xdc2192c3510c99 0x2aec0be4371878a)) (q (w 0xf1e55b817c876b 0xcaa221c4b31371 0x15342ca432b8aae 0x145e26f895088d7) (w 0x27d2299c4bd13a9 0x12cc50c46238962 0x19362b889ea8c73 0x271a354c4cf13dd))) (q (q (w 0x24cc0be46b18aae 0x1c361758b068de3 0x2e238bc167133d 0x115a005c0b70016) (w 0x275a05bc4550762 0xeec51f40b9896e 0x115619686b08777 0x1fc222bc2f30e2d)) (q (w 0x2892358c79500b6 0x3c49247178322 0x27741ff40098012 0xfac1f480491602) (w 0x3e038838d071e 0x1cbe214842d0751 0x10123a5c46911e5 0x17b4094475595de)))) (q (q (q (w 0x284c31645ed8b06 0xa0410f82b30102 0x23c414f81d7050a 0x99431b860d0b86) (w 0xa02316c0710356 0x170c31681d70402 0x18b60d582650c1a 0x88c11685b303ad)) (q (w 0x16ce05c81ab096e 0x8c50980810b6d 0x2134142847d053e 0x181c30288bb0d42) (w 0x11a414a87b504ca 0x1c40d584b7030e 0x18b400c82848ecf 0xa543da82650b86))) (q (q (w 0xefc2988a028c5b 0x18b4353847d08f6 0x1acc3b381d903ae 0x6ac25b86170b6a) (w 0x61c13285b308d2 0x16ce03880b909ea 0x27f22dac56d0cd9 0x80c2d985b5077e)) (q (w 0x1a9c23e847b0a62 0x292c14a87b50c5a 0x7640eb80b909ea 0x14c623481ab096e) (w 0x13d430985070a41 0x1b0a2dac0710d72 0x62c142462d854a 0x1ae64bb83fe8cdb))))))))) (q (q (q (q (q (q (q (q (w 0x1c4327476786be 0x100c45e82888c9f 0x15ec2be8427059e 0x1dae064897a8ed3) (w 0x1db62b984331169 0x19843518af708f9 0x24343398677063e 0x1dce213877188d2)) (q (w 0x24342028b010e5d 0x1554503477580e2 0x1de642b80ee8eef 0xa6a3bec0c91311) (w 0x126a15ac2b3056a 0x1dfe234849b86ee 0xb2242bc0c901e1 0x2034345487d8ae2))) (q (q (w 0x20ec47387628d17 0x20363d787290f8e 0x2372479c5a31069 0x103420480c106f6) (w 0xddc20748dd80e2 0x334136829e924b 0x16ac2e880a69267 0xf441c840a780e2)) (q (w 0x63a2e8c3750812 0x266c575495183fe 0x2b0c20649778192 0x110421f8764930b) (w 0x203c26588009337 0x168c41947e58fca 0x12b427e8972933f 0xfbc40044ad8aa6)))) (q (q (q (w 0x34405344fd87e6 0x1b124b9c0c9019a 0x1b5c36785c30d42 0xa824dcc09f0ab6) (w 0x10324e3c30f019e 0xdfa4eac0c3088e 0x2742dc89d78cb6 0x2f407980ef0062)) (q (w 0xd9420240bd80e2 0x195c30a85af013a 0xa8405f803706fe 0x212455980bd0256) (w 0x111c31b85df1106 0x261436b86cf0d9a 0x2f603880c30ab6 0x1c422284491139))) (q (q (w 0x111603886ca86cb 0x16aa223c0711375 0x1c400345ab80e2 0x16be03885ae800f) (w 0x16c22dcc0710b71 0x1c42db45b180e2 0x185e03886168b6f 0x184a30cc0710c31)) (q (w 0x1c42e7461380e2 0x7ce03881f28b9f 0x186a365c0711139 0x1c4513461b80e2) (w 0x26ee0388a2a913b 0x2a52323c0710c8d 0x1c44c749db80e2 0x1c60388b00931f))))) (q (q (q (q (w 0x6ca4eec42308a5 0x20450985b70c02 0x13ac4d188188367 0x137425449eb89c2) (w 0x1c124f7c46d037e 0x14224fac80507de 0x11a43a5847b077e 0x16ac2e3474b830e)) (q (w 0x157c2a687c88b8f 0x153446d49f98596 0x28462348aa4940f 0x28662a6854f103d) (w 0x26c513c0c90ef1 0x28fe2d488349457 0x16e41d44a478b42 0x10d4219869c9497))) (q (q (w 0xfa41ba838c9513 0x108c1f0869c952b 0x21c41e4893f138a 0x1c9254cc2ed1112) (w 0x15343938aa58b46 0x24c1494a999532 0x109c067844112f6 0x85418e871310e2)) (q (w 0xc8c38582ed1112 0x1c8e3918a99062e 0x15f42c18573086d 0x2a660c382848ae7) (w 0x9e0f3802703c5 0x4a610c82170251 0x2ab610b820f068d 0xddc1bc80710549)))) (q (q (q (w 0x17562d785d49563 0x5360a680c30ef1 0xbf60fa81f905f9 0x19a255bc081014d) (w 0x23f255dc43d0876 0x1b9e15386e7036e 0x292a47ec2d5158d 0x155c57a4ac386ba)) (q (w 0x994064829c958f 0x13ec280857c95c7 0x19a432c837e95df 0x2bac4ac86d695eb) (w 0x424045810a92b3 0x2bde0d588f08213 0x3c257fc09f0ef5 0x10dc2bd4b018bbe))) (q (q (w 0x14044158aef05e6 0xebe27d83b3075e 0x16ca1d9c1ab03b5 0x2bdc140830b0412) (w 0xc7c42688bb04ca 0x181c350847b0c0a 0x13ee25b8469030e 0x1406154803f0555)) (q (w 0x20f22d9cad508f5 0xfc154482b90f6 0x75a01fc271055e 0xddc1c6487b89f6) (w 0x774313828095ab 0x275a577c18704ca 0x3244c249d78b72 0x2c46066840c960f)))))) (q (q (q (q (q (w 0x29c21584310cd1 0x101c1504b138b62 0x82423d4b158886 0x26743554b1d840a) (w 0x6ac0c3887a933b 0x6140ee487b896e 0x14e2e380529643 0x171e1be80d1081d)) (q (w 0xebc3eb85a91045 0x1f5e506829a875f 0x25da411c637063e 0x1b5c31b81ab162a) (w 0x1dfa4bbc6cd063e 0xa2a297c9270a5e 0x130c3b84a0d8a86 0x212e4258926962b))) (q (q (w 0xe32591c17f03c5 0x14ca494c4791252 0x61c1404533863e 0x1340af8ae4964b) (w 0x2c9e223849e95cb 0x2ca60c4836708f9 0x2cae0d6837d0885 0x2cb630981a90b61)) (q (w 0x2cbe06080c70b71 0x442598c0311565 0x110453341118572 0x2cd606885b09667) (w 0x2cde112822d0939 0x2ce647881cb0501 0x3c259dc1a90b6d 0x76a59ec047018e)))) (q (q (q (w 0x2cfe1bf8031006e 0x26142048035156d 0x5f42ad86cd1092 0x640c481dc956f) (w 0x16e41be840e8313 0xaf42104b41965e 0xd8c51883fe857b 0x7c430786c29463)) (q (w 0xf5429041f189f2 0x18e40e5867d0886 0x88c35b86bd1406 0x19a41ec88dc8447) (w 0x212400385b103e2 0x13dc0f843d9863e 0x290c20d889c83e3 0xd7c48683790776))) (q (q (w 0x1b3c35088830d52 0xf4c04e86d50cc6 0x106e1b183fe8777 0x183e39784438752) (w 0x2e449984f51495 0x282c30a489d8356 0xdfc4998657039a 0xd9c598889d13ae)) (q (w 0x215c09c83bd06be 0x177c31b8403080a 0x1b3c35088830dae 0x2acc1e983b5063e) (w 0x1b3442480c9081a 0xeec4eb4b438ab6 0xeee04a809d07a6 0xc6c15382451571))))) (q (q (q (q (w 0x1f743b18a1b13ee 0x10a42014ab98f8e 0x2d162ad86cf1106 0x1b0a57dc2ed15f5) (w 0xff420e847d1412 0x24c36786a10d9a 0x14e415e826e968f 0x1cd43688736857b)) (q (w 0x292443c45398e92 0xa4c3ef827102fe 0x1f0a524c7b30ea6 0x292450e8b498b46) (w 0x2d1c15e86c30ad2 0x1b5c306827d15f6 0x156c36689850176 0x59c55c4a498126))) (q (q (w 0x2ae63ee87630e8e 0x2d1404d80eb1492 0x2ca451885b707b2 0x1b342d3827d08d2) (w 0x1a8444186d70c1a 0x30405d855b0d9e 0x29264c280c3018e 0x1f225a2c8c70fbd)) (q (w 0x2794434881f0d02 0x166c57d8539168a 0xaba5a3c4270176 0x2d1a5a5c5570636) (w 0x30c2d38b47885e 0x261436788830806 0x1d8a5a6c55b1492 0x20743e387dd1696)))) (q (q (q (w 0x2ec2d38b4d1697 0x2d3652489850186 0x7640ee821d0369 0x2d4657d8292969f) (w 0x5fc04d80930b4e 0x2742d785fd169e 0x29245a680eb0182 0x1b5c3068985018e)) (q (w 0x30c5248b4b0ab6 0x29262d389850176 0x2874512802b0169 0x2d3622d8a1e8057) (w 0x100c09c83d90182 0xc7c5958a4904fa 0x11a45188b290d9a 0x156c36788830d42))) (q (q (w 0x25421d83d896a7 0x2cac5948a3116a6 0x1a84441827d08d2 0x156c366831f0d9e) (w 0x2cbc39743d99492 0x116c21e8a1f16a7 0x156c36788830806 0x16e402380f096ab)) (q (w 0x141bf4b57965e 0x2cbc5ab8657081e 0x2d5230ac3a90c2a 0x5fc5124b578faa) (w 0x2d5c5aa8a0b0f7e 0x220c20283670d42 0x2d2a5abc55b0d9e 0xf4c225840f0176))))))) (q (q (q (q (q (q (w 0x20a430a86cd1092 0xef41af836716ae 0x177c20184050272 0x212436788830dae) (w 0x762225c55b0d9a 0x11c2078615806e 0x3ac5a74b4b818e 0xeec2d7840f0bfa)) (q (w 0x212436b860d1696 0x2d5e04a809d0d9a 0x26c0498b510fb9 0x169c2258b5702fe) (w 0x28bc2ad8a4907b2 0x24c04d8b5702fe 0x169c52483d90896 0x1ce414943d98ab6))) (q (q (w 0x11f4049809b02fe 0xd341a887cb080a 0xc421a8c6a11106 0xea4135864513aa) (w 0xa7c2d7822d0b16 0x25dc05c8b411462 0x18dc23481ab1656 0x1b3c35088830dae)) (q (w 0x103455983d3063e 0x156c36688490192 0x112e5a18095013a 0x173c1b286450621) (w 0x60c05e821f1462 0xa8429d826b03b6 0x2c340238b4b06f2 0x18dc22583bb0352)))) (q (q (q (w 0x1a8444186d70c1a 0x2acc1e98b430d9e 0x1b3442480c9081a 0xbac13d40bd8ab6) (w 0x1f543a086c302fe 0x2f427c84f71416 0xf645a180930136 0x1b3c36686a106a2)) (q (w 0x2d4a05ec5a70ab6 0x9ee201840506ce 0x28121a8c7910f0e 0xd44049809b14e2) (w 0xabc2ab878f06f6 0x2ec061874d0636 0x169c3c289850812 0x1b3442486cf1106))) (q (q (w 0xabe05e87830ab6 0x1e1c202836716a9 0x156c36788830f22 0x29fa157c2af017a) (w 0x1e143c182af0126 0x222157c0bd0b4e 0x9b40aa814b0222 0x17242dc8055017e)) (q (w 0xd9c59883a90bce 0x215c09c83bd06be 0xf4c201840510a6 0x156064840d1566) (w 0x2d04518843b0751 0xf4c3c8878708d2 0x2124064840d1566 0x446191887c8113))))) (q (q (q (q (w 0x10e422089490e9a 0x254044878f0f2e 0x3242068055013a 0x220c3508849055e) (w 0x1b3436a86370bbe 0x1e142ad86d70d9e 0x169c05e87870f22 0x21e42cd87de8113)) (q (w 0x7401281d90346 0x1b5c30683770c9e 0xd3c06380c10176 0xef436688490812) (w 0x1b3c4418403080a 0x1d4c06487b30ab6 0x9ba05ec9850186 0x2d3c361818f03da))) (q (q (w 0x276c2fe85f9083a 0x16dc152805106ea 0x324597864f0b5e 0x10241a780c70182) (w 0x12aa0a5c3bd1092 0x76426d826f8346 0xd8400e80250f9e 0x1f4c2ab846d0296)) (q (w 0x1f44424840906e6 0xabe06487b30faa 0x3243d982710179 0x220c2018405055e) (w 0x1b5c30689850d9e 0x2f613e855b0d9a 0x9450b833d03b9 0xd3c1bb864f003a)))) (q (q (q (w 0x1c0f8814a855f 0xd3c06380c10192 0x285a0a5c8490812 0x2f4157814b02c2) (w 0x9f42018405077a 0x220c36b860d0bbe 0x1b3442484090d9e 0x261406380c10ab6)) (q (w 0x10241a7872e817b 0x119a157c6cd1092 0xffc327833d8772 0xddc1bd82af06a3) (w 0x18345a8817f169e 0x1a4436788830dae 0x7c42d785fd0daa 0x2124204834f000e))) (q (q (w 0xabe13e855b0d9a 0x63c0ed81eb0369 0x1f721b2cb4f12a2 0x3ac59785a7055e) (w 0x24c04d809d01d2 0x3040648089017a 0x10241a78985018e 0x2f62ad86cd1092)) (q (w 0x166c3b289f70f91 0xabe176842710e2 0x285c0ee8143048a 0xddc327801d004a) (w 0x32436b860d0bbe 0x261406180c70182 0x1b344248409069e 0x220c2018405077a)))))) (q (q (q (q (q (w 0x3245a3855b0d9e 0x100c19c89850186 0xeee2ad86cf1106 0x3040a583770c9d) (w 0x2124204834f018e 0x272c3b1414b877a 0x940ec81a30f8e 0x10141dd814b003a)) (q (w 0x1b5c306827d0806 0x32405d86cf1106 0x156c36689850186 0x1dc37a83468297) (w 0x7ac139806910c2 0x63c103829103fa 0x173413e817f12a2 0x1d440b382ed0dae))) (q (q (w 0xd4203bc3af143a 0x1dc0ee8245055e 0x28743a8873502ce 0x1b5434886cf1106) (w 0xd941bd83770b96 0x16bc2fe85b70bf2 0x9f436b860d069e 0x156c36688490812)) (q (w 0x27407480eb1572 0xce40a580930136 0x30406380c3017a 0x2244c280bb0192) (w 0x1de2ad86d70c1a 0x7c451b83d10751 0xd3459780070c9e 0x2f620380c10192)))) (q (q (q (w 0x9f405e845b142d 0x1b5433186cd0112 0x177c59e80770272 0x100c20283bd0dae) (w 0x2d342ad86cf1106 0x156c36788830806 0x1ddc3ef40bd80ee 0x169c52087b30ea6)) (q (w 0x32403b8439087e 0x28743e140e98186 0x3a419c85a31572 0x24c2ad86d70c1a) (w 0x30c06480bb0136 0x1b0a074c0bd01d6 0x17e41b240eb8d12 0x52e2d785b70bfa))) (q (q (w 0x1f620f5c46101e5 0x25440ec42078b46 0x275c2fc81ab0766 0x169c10342af8b6e) (w 0x2c345048b4a86a3 0x1b3442486d70c1a 0x1f1c43887c88767 0x7644a881da8777)) (q (w 0x286c5028b4887b3 0x127411683108897 0xa8414f853b04d6 0x16bc4eb86450356) (w 0x18dc50d844b0766 0x2124207831f0dae 0x2b4c04983390d9a 0xecc02881ea8767))))) (q (q (q (q (w 0xf4c1a8843f0882 0x27404a80e9081e 0x212403b80bd0136 0x156c36b86cd0bbe) (w 0x741c3864e80ef 0x2f40b080f4817b 0x261420480c1018e 0x1b5c2ef87870112)) (q (w 0x10141de86cd1092 0x156c36788830806 0xe1c32840e980ee 0x103c07883d3003a) (w 0x116c00e80f483d7 0x100c36b85df16aa 0x156c3678883080a 0x1e443c380e906a3))) (q (q (w 0x46409e40e980ee 0x2ac118803d03f6 0xc6c4fb82a705ea 0x30c3c1874d140a) (w 0xebc17580bb0192 0x103409c81ea807b 0x2ae2018405077a 0x30c3a681670079)) (q (w 0xf42178730807b 0x100c07487850156 0x2243c687910f0e 0x1b3c44186d70bbe) (w 0x1dc2ad86cd1092 0x4f62d3878481d3 0x1cc4044878d007a 0xf603b80e90136)))) (q (q (q (w 0xd1a09ec0770279 0x2b4422b859714f6 0xebc0b3832305d6 0x25243a6879703d7) (w 0x103421c813d0882 0x3a404d8731007a 0x1e342ad86cd1092 0x23ea01ec08900ee)) (q (w 0x7cc31f4077888e 0x168c3d5408985b2 0x2c742d382d881d3 0x24bc144864104ce) (w 0x26e40c385b708e6 0x1a8436b85c306ce 0xd3c4c280c70182 0x240436688490812))) (q (q (w 0x1b3c441809f080a 0x119407a413d8ab6 0x1014216813d017a 0xd3c074809f0806) (w 0x261420480c1018e 0x1b3c44186d70bbe 0x4f62ad86cd1092 0x59c0f9c2f30689)) (q (w 0x169c3ce87af0646 0x1d3c3d88351121e 0x10fc220879f0f52 0x220217ac03d027a) (w 0x1b0c3df80bb04c6 0x1d744168921143e 0xd4422d84f909ee 0xbd41e3809f0806)))))))) (q (q (q (q (q (q (q (w 0x1b3409e8441087e 0x1b3c44186d70bbe 0x1e4a01ec03d0ab6 0xbd601e813d8b46) (w 0x25721d9c0590d29 0xd92225c0af05d6 0x184433485f30bfe 0x12ae05788c888e7)) (q (w 0x1726361829707b1 0xa942f9860306c9 0x10742394315862a 0x52c04383150d86) (w 0x17e420e85c8862b 0x940ec4365854a 0x2f41bb81ab0c9e 0xd841ba8a4a88e7))) (q (q (w 0x16e42db83648b93 0x11cc05e83610b92 0xd961de8035019a 0x179e26d846d1355) (w 0x1f7439b84ab0f65 0xdec0d386ca8c07 0x1f745a28736834f 0x18fe15b86c28c23)) (q (w 0x10bc21385a70c21 0x169c3ce46118b36 0xd9418a46118c22 0x20f41b08375070e) (w 0xc5601a83bd1092 0x203c40085e71031 0x1ca4391872a86cb 0x5bc22545e78e22)))) (q (q (q (w 0xaaa320c7470897 0x112c4554669863a 0x1a2656587328897 0x112c365c7af0f62) (w 0xbd4238859b0bce 0x112e308842f084e 0x14e41dd82710a21 0x5cc37743bb8672)) (q (w 0x11941a5807902de 0xf3c1eb81dd048a 0x193c57a8025003e 0xeec0668473017a) (w 0x2ec17a817d1436 0x109c36b85cd0c1a 0x21242048035077a 0x10a44c2855b0d9a))) (q (q (w 0x166c2f386cb085e 0x5f4308844b062a 0x1b5c306898505ea 0x156c36688490812) (w 0x76200fc42f084e 0xa5c0bf8a0b017a 0x98c04387bf0522 0x1b0c25580af05f2)) (q (w 0x1c843d488290e82 0x10bc00f84f909ee 0x101420483bd006a 0x220c35088490806) (w 0x1b5c36786cd0c1a 0xbd40be855b130a 0x1e63018714803f 0x21e41d86d10f8d))))) (q (q (q (q (w 0x160c51485031479 0x10ac2188a4a862b 0x6451c40a18142 0x10ae13888d08777) (w 0x10c627c84f70d85 0x1f4408c846d0959 0x5944ff81270252 0x16043a987d30a06)) (q (w 0x15c457d8a670356 0x1f7c3ee80790e6e 0x10241b980930e2a 0x91c30941278346) (w 0x60416982888253 0x6041008288848f 0x2ac42b486c28403 0x2641af835d0b92))) (q (q (w 0x8c1af814a8897 0xa2410485088297 0x14a255c1870d8a 0x6040c644ad80f6) (w 0x1e720c6c18704ca 0x17fc5a7407980f2 0x69e0ec8613034e 0x144641f883d0ca1)) (q (w 0x7522c0c5550cd1 0x180e1ba83770c42 0xdd4301862101d5 0xac62aa82b081d7) (w 0x184639a82f30f65 0xc9a365c3af14d9 0x9243094327875e 0xf0c2854249849a)))) (q (q (q (w 0xf0e19382b0849b 0xa9a094c24b0251 0x14c5a7424b8476 0xddc1c3814a8a17) (w 0x1e7421587b28297 0x894113812e870f 0x88410f812e844f 0x17bc306822703ae)) (q (w 0x5f425681da8443 0x8bc0a3812e844f 0x76c33e8053045a 0xe9c08689d7088e) (w 0x51e0be85b10c26 0x100c20283bd0c9d 0x107415b866e845f 0xebc5668728874f))) (q (q (w 0x2940c28896883b 0x8ae11580688857 0x1af44eb85210171 0xaec36144ad8b72) (w 0x1ea233ec29b0c27 0xae409046f5945a 0x4a413582b50536 0xabc0d5805300e6)) (q (w 0x193c1d083c113ae 0x1ce0be85b107fa 0x20a215ac1050e49 0x20b43a087d51596) (w 0x3ac31f82828573 0x1c8e30185c904d2 0x9942a986690f7d 0x10c43ea881704c6)))))) (q (q (q (q (q (w 0x1c8c2024739905a 0x10a4216872f00e2 0x2ec15a479f86ea 0x119c2d181430126) (w 0x1e7c20183ff070a 0x2ec0be85a70e72 0x1b5434886d70b86 0x102401a86cf1106)) (q (w 0x1b34424883d130a 0x15641c184130ab6 0x193c05e8b20856b 0x1b0c28881d48e73) (w 0x190c16c82b70862 0xa1432a86530302 0xc13483690506 0xc7415845119092))) (q (q (w 0x69c41687d50f7e 0x98c13381a3043a 0x10ac100828503b2 0x193c05e8739030a) (w 0x5f41fe85a70a22 0x1b5c2e1860d0176 0xd436788831202 0x156c36688490812)) (q (w 0x10b421482b5130a 0x75c11081b4817b 0x1834133827f0226 0xafc15d812e8227) (w 0x17bc08986c30cde 0x16c42f185d508ca 0x5f404085af0bfa 0x14d41b288f28227)))) (q (q (q (w 0x7b4478824d0346 0x994361866f0576 0xf541eb81d50226 0xdcc31b883f079e) (w 0xd404086b70b6e 0x44e0be88490812 0x99c13f81290a15 0x5f42d785fd0b62)) (q (w 0xaec232812e834f 0x69c361866f057e 0x2042db81d50baa 0xaec59c412f82fa) (w 0x994361866f074e 0xf5c08981d5025e 0x169c15c872f107e 0x20405280710b6e))) (q (q (w 0x109c21480bd080a 0x17bc306863702fa 0x1b4c35f86d70b86 0xd436788831202) (w 0x156c36688490812 0x1f0a05ec2b5130a 0x44e1d787d9067e 0x15643948b090e09)) (q (w 0x44c41a412f8176 0x5f42ea8151025e 0x2940408093006a 0x44e0a185a30b4e) (w 0x10cc11b8acf14ad 0xbcc1a3857f04c2 0x15c456889b50e86 0x20cc40787d9106a))))) (q (q (q (q (w 0x2bdc0b1830100de 0x18dc0898295019e 0x16c42f889010dae 0x169c1d089d7076e) (w 0xee423381430b46 0x102401a80a50c9e 0x20415a86cd1092 0xffc0be89850806)) (q (w 0x1b5434886cf1106 0xbd42cd80bd0ab6 0x26540b7874680df 0x49c50d85e70696) (w 0x1b3c35088830f56 0x9140ec86cd1092 0x1b5c306802103ba 0x168c55b80190ab6))) (q (q (w 0x1bc00f83fd05ea 0x166c21784270b4e 0x193c0a4833c817b 0x2040be814b0baa) (w 0x179a089c0350046 0x2ec04987d9020a 0xe1420984670286 0x169c2cd85590706)) (q (w 0xffc36688490812 0x1b5434886cf1106 0x7c05e89850ab6 0x14a093c2f500de) (w 0xee4157846702b6 0x4be0be864f0742 0x44c09785a3024d 0x10240118035156e)))) (q (q (q (w 0x220c424869107fe 0x1b3436a80810c1a 0x156c4c286d70d9e 0x2f4037801f05ea) (w 0x2f629c873280df 0x44e3d88a1d0f91 0x18f425585a505b1 0x99c2dc85b10d6e)) (q (w 0x10b41b3820904d2 0x101436282850512 0x61c480817d0806 0x8242d18508824f) (w 0x10b41fe86c70d92 0x49c0be80710d6e 0x21242048985006a 0x1b5c2e188830d9a))) (q (q (w 0x4be2ad86cf0d42 0x52e0ee8223169d 0x15c41e186110af9 0x98c41a83c30f8e) (w 0x7f410481a30502 0x18e43a588f90a06 0x5442338b0f00ea 0x2ec2ea814b00a6)) (q (w 0x196c0c385c30c1a 0xd42d785fd0d6e 0x10d452b407582fa 0x1d0c2f6814b8866) (w 0xf3423381431066 0xa044eb8b0f059e 0x166c03a82650a62 0x1b54348831f08e2))))))) (q (q (q (q (q (q (w 0x1c432d80931202 0x29404c85a702fa 0x10244c28035024e 0x18342e186cd1092) (w 0x24340c386a10dae 0xbd409783ff06c6 0x1bc2ad86cf1106 0x169c16d40758b46)) (q (w 0x33c14c810f0582 0x17842fd8643036a 0x280c4dd86b30d6e 0x168c101821d006a) (w 0x76429d853708d2 0x840c48b2913fe 0x10b42178ab70032 0x7c03782f50852))) (q (q (w 0x1b5c306898500ea 0x212420486cf0d42 0x482087c55b0d9a 0x15b40a38065163a) (w 0x88c15e810d0d86 0x2c3c1d483f508d2 0x7c40a48467079e 0x1c2db831f0baa)) (q (w 0xd42dc86710cb6 0x288c3ee406582fa 0xa4a093c3af0f3a 0x20cc3d5812f85da) (w 0xd220a3c17f0fb2 0x20ea0a4c3af062e 0x7f40a487b1134a 0x91410e82550fb2)))) (q (q (q (w 0x14c0a381dd03b2 0x2c3c233814302b6 0x187c2dc865b0126 0x169c0be80350b62) (w 0x24341ff8367156e 0x2124204810f1106 0x183436786d50d22 0x1b3400f80810dae)) (q (w 0x166c03780750ab6 0xa4a0a3c98505ea 0x98c09387ab12fa 0x256410d829b02fe) (w 0x2e40d584ad045a 0x1940a3883f0446 0x183431b80930b36 0x1a8436b85e90bde))) (q (q (w 0x243436a8691063e 0x16e455b83630b4e 0x220c08783ff06ce 0x102401a806f0d9e) (w 0x5f42ad86cd1092 0x7c4c2808105ea 0x20ea00fc5a300ea 0xde439140658226)) (q (w 0xd741bc85c880df 0x206018861480eb 0x1f0c087c7770ebd 0xcc01781d88227) (w 0x44a040c081081e 0x20d422088330872 0x16c435a4113887e 0x44e089801e824f))))) (q (q (q (q (w 0x51e2aa831d1389 0x1d4a0a4c7bb0fa2 0x44a0b1c7b30eee 0xb5c14441138b46) (w 0x33420741898302 0x19442d8806f034f 0xef421e843f1576 0x220c20184050272)) (q (w 0x170c21588490d9e 0x2c3436684310dae 0x275a037c55b04ca 0x6d614f81398356) (w 0x6ac57b858b0941 0x6ac2c4862c83ab 0x6d20f8c29f053a 0x44440c41b5880e))) (q (q (w 0x20cc3ec89b5106a 0xa0447881cb0a6a 0x7bc15b82bb0a46 0xa5415286c30cde) (w 0x14820e5c6bd04ca 0x2bdc250822d0b46 0x6d420781cb0356 0xd741dc83bf0b4e)) (q (w 0x10ec55d872f07fe 0x16c435e843d087e 0x5f4037809900e2 0x18dc00f843905ea) (w 0xc7c42486cf1106 0x170c21586d30d7e 0x2c3436684310dae 0x1be089855b04ca)))) (q (q (q (w 0x10f455d872f0835 0x225c04c80710b62 0x10c4586806f030e 0x5f408982650856) (w 0x170c366801f05ea 0x156c36788830dae 0x155418e859480df 0xde4024838e836b)) (q (w 0x7be0d584a08397 0xf641b486530bf1 0x103c01780330722 0xbe00083d307a2) (w 0x1241ec8033081d 0x188432885f906f2 0x100a000c001005e 0x1b3c441802f88b2))) (q (q (w 0x1e72019c01f0ab6 0x8063d8879b028e 0x1d4a101c5450909 0x87638a87df11ce) (w 0x762110c0cd13bd 0x24cc2dc8025003a 0x8c03a89d68447 0xabe01883d8849b)) (q (w 0xabc20742b18352 0x17d42d780d10352 0x676287819c855f 0x7ea15ac3af062d) (w 0xebc43041fb875e 0xaee1d788b08573 0x242a15ec3af0ccd 0xebc17342bf875e)))))) (q (q (q (q (w 0xb6e1d782e28583 0x25fa171c3af0a25 0xebc4b542e7875e 0xcf61d7898a862f) (w 0x25ba1b2c3af1171 0xebc4e14385875e 0xefe1d788e08743 0x26f2194c3af0651)) (q (w 0xebc4b143c3875e 0x361d7800c879f 0x1fe21ebc3af12b5 0xebc4b643f5875e) (w 0x10ae1d784568837 0x274a22bc3af116d 0xebc00844ad875e 0x4e1d780128023))) (q (q (w 0x2662035c3af00d5 0xebc19f450b875e 0xb7e1d782de867f 0x2a72288c3af1541) (w 0xebc5824513875e 0x14e61d7888e8a47 0x1b9a0ddc3af0375 0x7fc30d43af875e)) (q (w 0x9ac2fb8a0f0252 0x2c3404082b1167e 0xabc32b824d00ea 0x212436b860d0c6e) (w 0x9220ffc0230d9a 0xac459f826b0bee 0x93403a8657161a 0x212436b860d055e)))) (q (q (w 0x4a2158c0230d9a 0x16c402981d11402 0x28543ec456d82fa 0x98c14b81d702fe) (w 0x162e135867c8b13 0x19bc09485890d85 0x16e41ec80530b16 0x5f42d585f30b62)) (w 0x253 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,255944746787410294487060328742900095032595692780855303),(3,1805979735667294212),(4,995384038536683655),(5,98966516727957),(6,119860593524869),(7,462838519510496423441706004650627793494037),(8,119860593524871),(9,119860593524883),(10,657604719426961424),(15,756671264831815721),(19,1044931881915957381),(20,125355601207437),(21,76471679358095995268432018),(23,22817792020),(25,756671264831381524),(30,756671264831381529),(31,74357424264358147300638888),(32,1107994922022486151),(33,74960337616136971368841336),(41,178283313818643190094904737796),(42,4783975407861244568791948342761576232388861972),(43,8560081976655523029127),(50,9371815265544851341364),(53,106115020087441),(55,756671264831479849),(56,1842008535035191302),(57,8559163104883130859761717308662521675545194107467092699043811595812651012),(58,32039854962522750940889106),(59,27039040427022260400586103174857123343236390338564),(60,7083837984370923372568),(63,510092958781867370335249203336),(64,12618906069084391374855),(67,9298028307393566195766),(68,32038895677780574146494492),(70,1148557009174192318),(72,100067639189659),(80,262471398731795987425350795270),(83,163423802254450952530827460612),(85,6937425968304303876740808297332756),(86,7969898751339095335045),(89,67405731727066671241920652),(91,17047478430),(92,13208364209366676987945),(94,47153641555681391724101660),(95,1396149973036507155),(98,10330424401798990340103),(114,100066162565253),(116,12080586804),(117,562167407644506987265062402662039135141938),(132,972865490711109768),(135,9408979010355668582430),(136,9408979015306088816799),(137,756671264831488041),(138,1270082716897075218),(143,250092300385911634847986851862),(147,1643850149081956356),(148,420686476156783715866831264529245864144371647515519414093836834854209448774516589336463458308),(150,1148557005482770607),(151,1139516820744863892),(152,130305551278212),(156,12961433468201827564956800591341862916),(158,11275280424),(163,1148557008100139191),(164,77078356079876674463203382),(165,1139532215585316976),(166,423374101181308948),(171,3837386691973973590038),(177,77078356052838581608562718),(187,1878070870179274802),(188,20737392660),(189,1387212592636117028),(190,548888),(196,11363433064927097757716),(198,3456788386828252150479121295447848218536230916),(199,10773348927599370608644),(202,824258248953766021),(206,76473302878739515617616004),(211,188021186420755),(217,3991974965117418938032051443494425045818843140),(218,1148555358832697527),(221,1040433780048076967),(224,9076667379610442653865),(226,609136625549358428175966994566),(229,12101532526851450544135),(234,59489240672820323180530519413730222121),(245,5172640915810248757126140488048797),(247,108202919607636518030991401),(248,68629671273075783261677231825687486486),(249,1139516821348810909),(253,12483674284),(255,1270533566140698760180365819452844178716181781889546805495965138722834),(256,76472749255711228795732020),(257,1130533264413204676),(259,12885893184),(264,99517749108884),(265,131407076245678),(270,58035191665053984163610648),(272,170428463505427),(273,67963069564372893894241612690201296902),(275,1814678264449886429628391664237996152915349817181549412356),(276,7261830578286269596025549368918022),(277,9961593115210722435078),(279,841829452516177347846678298628),(284,1107986125795221654),(288,16040902799),(289,138001327235220),(291,11363487112520941248532),(292,14610330271413866733609),(293,1076464776828543126),(294,17614339972782491530958064045432913926),(311,9076843046387410583591),(317,841831266974871994550360137748),(337,218259904036963),(338,224307217989731),(339,104465886920854),(343,534980711300385834152638033530160599416836),(344,18932431601238818324832265946196612984743833912213435616239634),(346,140200686117036),(348,106115691282591),(349,77078355922228152618000549),(350,1040435979809554582),(351,106114684543133),(352,139100905914525),(356,1148555359436914878),(357,16712007863),(365,103915996954781),(367,106113543676049),(369,9298203974172413624516),(371,106115557081245),(375,7121298993149721706653),(378,92367097757721),(379,139100369068205),(382,864795044384989340),(387,1396151622304153631),(388,869299194304913561),(394,7221164283057729943153543209590852),(395,9408979014204630933664),(399,3383655),(402,216060880781411),(403,140200551833772),(404,9408947485157673500831),(405,1040432131183337631),(414,869295345208918173),(415,1148557006153900192),(424,36573917221512751438045204),(425,108311694327940),(426,109411205955716),(427,9224480046622554079378),(428,15436906723),(434,105015844151461),(436,11953940561512800755716),(439,1031430430090764457),(440,125359158239381),(447,12027736546106405347334),(450,106115489849489),(451,77076105297836920166334516),(464,139101174472878),(467,1837537925454864445),(468,15053020595190753755202),(471,9408695262137929769110),(473,9298064320797154025604),(474,22951780407),(477,10920940888539839766533),(479,139100905971886),(481,1148557005885464757),(483,22817562677),(487,869299193835159697),(491,9335079428127093751968),(492,6004316231099598000573751083728900),(493,128452427041132916653998094),(495,139654017376430),(497,9261373516625682489504),(499,6493907013966452818001),(506,869298094457749649),(508,9335097462319832473764),(509,130307430383788),(512,1531279404817391621),(517,423368604898344982),(525,1148524020469334161),(526,9408830375624443101208),(527,58035007098547253566505014),(528,15237560095721850101786),(533,76471679389621192861393041),(536,27716837426),(545,1010261834662702205569900068930),(546,51177427936563469212387987541813526534),(547,2150190453584585897409895756611588),(549,562167573797939605874769175981462533611526),(554,1148544911525994671),(555,1139531664621707438),(565,1148555360644874430),(567,1121500773102297238),(569,3300651863963010210227591049491471183862972422),(589,13208364209916567371849),(594,136905171460325),(595,9408884439714182586569),(597,60487095108637490171915278097915912212),(598,106115355779217),(637,89767428043307229095829545),(638,13422436369),(639,2064449),(640,74357424264358147099312296),(644,1639371844329504812),(645,9408979013654204031144),(648,1148539963723473053),(649,869298094659051665),(651,136904701452441),(655,13503521126143398363182),(656,13503584177088541343790),(657,1139548159443722414),(660,139654017630382),(661,1612345298226061350),(662,12654934849062871531528),(663,7261914760929245483985785527541830),(664,7261835529744121302002566739337252),(665,124826276857168574034665513),(668,106115355779241),(670,235303676428338),(694,3456788386828373837507289138230258900228161540),(695,1783494729926393914),(697,1139540461788561564),(700,140204578291884),(704,1148524020133937302),(709,15238406774648604123174),(715,140203706269886),(716,1035927980457377815),(719,196269604307017),(725,1751936540138848260),(726,27985149972),(727,1769950938648330244),(728,1787965337157812228),(729,267426484283635801780595769380),(730,980486596373007170792585642030),(731,1823994134176776196),(732,1842008532686258180),(733,1878141249326121028),(734,3394345038496005259272),(735,3800452657685006196758),(736,28790472774),(737,3547445),(738,69825162952724),(739,188023401013255),(742,3547409),(743,1769972931565568044),(744,12619050184275017670664),(745,3186967),(749,2433305),(750,3514649),(751,3547417),(755,869278299422359576),(756,3547421),(757,55314591999054208163840151),(758,76472970796818189708927124),(767,3252519),(769,262473515126851676355277938754),(772,3481897),(774,3547433),(775,123322977864099390194040898),(776,9334903781686459678748),(777,1860040526402117682),(779,1819512527466643500),(780,1842030525603495980),(784,14942340130748496445506),(785,13208440776058035019846),(787,2531625),(791,2548009),(795,3547447),(799,1860040526267899954),(800,623990696688986379089479933980),(803,311992928795602618697247981598),(804,3350847),(805,22885113960),(806,140204712763580),(807,247610980104290664207699984388),(808,2150183033198643116711202311913476),(812,3252551),(816,3481929),(817,3514697),(818,756685010740740136),(820,9408947469215358926998),(821,229256362475570),(822,11363649242107861958661),(823,1837537925454839866),(826,22817251348),(828,3984965149814021496868),(832,1040435979809628310),(834,31435871654545605177688086),(836,77078356043831939894247452),(837,1026940575633997924),(840,3514721),(841,864771401797632064),(842,138548264091780),(843,1143994578694602878),(844,80273342496880),(845,819735405523927094),(846,981897982155882520),(848,3416421),(849,3481957),(852,12101519019901194674201),(854,3481959),(855,20737073181),(856,74960817064825511073480744),(860,3837337142482669436936),(861,810728206269186100),(863,3481969),(864,463926291855605782),(865,227057339220018),(866,881506399244266231986032812052),(867,107598382910851808959569961),(868,126034354072493372836585513),(869,1148557009173799084),(872,1148524020133961878),(876,8412530547011919970441),(877,1117012568181407864),(878,9150409303414520447096),(879,8560329705973257527465),(880,1544768760739938326),(881,1139548159980830924),(882,3383679),(888,36835787194388),(890,990861194435231796),(892,1035937877538168884),(902,8154330174825319137437),(907,9334921796642577686697),(908,631425893670432554441829171358),(918,7121168378863580069916),(919,1837526928325197890),(938,126043061030288249131016229),(947,3837377681476855341064),(948,9335178530949804883988),(949,423388946198896660),(950,139102919237789),(951,1035926878865449012),(952,31435871794173687508795433),(953,66796988920401885345120297),(954,6896281739058151410905390025973766),(955,1148557008100057247),(956,423355958836772884),(957,66527433555988),(958,3800443650485751324692),(959,13208364209916567396425),(964,1144039663100477509),(976,1026919679208005684),(986,1491011),(987,1144039658134380649),(992,186923352334356),(998,1026920778719633462),(1003,886458763716739087169086742566),(1008,7969898756287098986646),(1010,125357748330601),(1011,564565947324798962360032346260),(1012,136904768561305),(1014,126451958227045),(1016,1116972980930379896),(1018,1148524019664150688),(1030,9297726496392966553624),(1041,1072180899449401205105204060198),(1043,9150454357554480742416),(1045,197369250168905),(1047,1144034165945630846),(1054,188023401332809),(1055,22952075343),(1056,1035927977974374454),(1057,846776247090651269),(1058,1387141674270367769),(1059,869295345209041056),(1060,3383639),(1061,12654975396853351784518),(1062,3383607),(1063,18740379517029239962648584),(1064,2287643992258695602198),(1065,1261038134381191188),(1066,315282212633387028),(1068,1396149973036736543),(1069,1121522214787014809),(1070,188021186420767),(1071,9372085504066173517888),(1073,7969862721992052097160),(1074,14094442945646938538046),(1075,13208364209916567396422),(1076,140204712886460),(1077,136903694819497),(1078,2810197),(1079,1121526064084385918),(1080,1148557007965921461),(1081,1544786355409256480),(1082,23018897428),(1083,51681744683028),(1085,38387195256937462955900969),(1087,1148518521434792086),(1088,1148518522240098454),(1089,3416405),(1090,1535779156154515488),(1091,8596867351469420511256),(1092,140204713017532),(1093,57429843203460139597349006),(1094,135802303979668),(1096,8006697660043565269044),(1097,17114800360),(1098,106115489980583),(1100,139104060145843),(1101,1031427680909017257),(1102,3992255357787822697983132766719908444970729476),(1103,16711876791),(1104,103366241001619),(1105,1121531560635736217),(1106,1139548159443738805),(1107,1148524019664019609),(1108,544742282195181601953025523740),(1110,1148522370866495638),(1111,855784545856962695),(1113,1026924081684324520),(1114,1139548159443640477),(1117,3416373),(1118,2793781),(1119,1535756613347213332),(1120,306273915075067924),(1121,2924885),(1122,3837377684774584614932),(1123,1148557007965823133),(1125,855784546259771542),(1126,3514709),(1127,139100838273117),(1128,1148518522240155798),(1129,17114800344),(1130,8560158544446727987336),(1131,27716730902),(1132,1139516820409262233),(1133,1148557009711120606),(1134,56826647010267201814008213775407169540),(1135,13134590746619634556964),(1137,27716730950),(1138,10330361346455935025169),(1140,1031424932129874068),(1141,22952271942),(1142,2793801),(1143,12581147876616525365316),(1144,1396149973036736550),(1145,17046683769),(1146,3514711),(1147,3984965149814424109076),(1148,89464348029142593159110694),(1149,89464680070542517336350758),(1150,1387144422915194909),(1151,1139511323186667653),(1152,22817447965),(1153,16712007911),(1154,107598124629397786098835497),(1155,1026930679088717888),(1156,9335097462319832539309),(1158,186923755470921),(1159,98966515687445),(1160,869299194304913565),(1161,9334921792243591536797),(1162,10330361346455935041553),(1163,1026930678283411508),(1164,7084351434311667490839),(1165,103366375415972),(1166,12101573059248231096328),(1167,1387138925356941337),(1168,1261038135790534681),(1169,125351372595241),(1170,188023401160726),(1171,12101573074642065236038),(1172,267426484283635819374929559620),(1173,15680227915793647288358),(1174,103366375415941),(1175,1387137825643986969),(1176,2793753),(1177,170427993604115),(1178,22817644612),(1179,186933889433620),(1180,315282213841453078),(1181,414348759582031892),(1182,414348759850491926),(1183,1148557009711120574),(1184,1396220891536605206),(1185,12214345782),(1186,12080635956),(1187,12885942336),(1188,139649251794984),(1189,12080128052),(1190,69823686418461),(1191,136904701681880),(1193,77078245421935184387170482),(1194,864777994169147415),(1195,22818234460),(1199,4685788276936067563551),(1200,7748766872050519959116362566647870),(1202,819740897712480277),(1203,76473782512126769952628914),(1204,9335174023512826806453),(1208,9187519006128649724039),(1209,19949305399692064763060228),(1210,8818412966426128416912),(1212,186923755315220),(1213,51683220701204),(1214,106115557138606),(1216,12544812900801583775764),(1217,3394507171931082620936),(1218,66527433572374),(1219,130307430523045),(1220,463921344053166100),(1222,881489779466072385641662685252),(1223,3456759802610970310560007358970267057571020804),(1224,846776246755106969),(1225,9076667379610442653856),(1226,1531362974144831556),(1227,1139546510713127093),(1229,17046945887),(1230,24092639252),(1231,2064505),(1232,1148524020133937318),(1233,109958679814215),(1234,1139516820744831124),(1235,7010483411371250794591),(1236,124807187701924),(1238,99135754491495030840434705),(1239,125352446599209),(1240,1143993478645424169),(1241,5152227270354012280195753988898838),(1242,100066162245655),(1243,869295345141809302),(1247,138548129177641),(1248,1121500773102297223),(1250,1148557009710989502),(1251,1396185707164516383),(1252,12654934852911363571720),(1253,869295344537821334),(1254,138550680207383),(1255,138553767559237),(1256,9335079442970970595496),(1259,252563344724350999821138575364),(1260,1031427681311695017),(1262,122610379243678),(1264,9076667379610442522774),(1265,1117018059497611305),(1266,869299739899117598),(1267,9335178526563033907372),(1268,1535741218305245192),(1269,1121524411662204999),(1270,981897982156210240),(1271,9076870067985376010409),(1272,11437229051169969717255),(1273,9335079443520726392997),(1274,138551888052305),(1276,136904767946806),(1277,22817767491),(1278,33853944744784538091667500),(1281,1639371844329504817),(1282,103366375415956),(1283,1148557009912447198),(1286,135802303979684),(1288,3837386693623442341908),(1289,13208337187768711176199),(1291,1261030437799796741),(1292,136905774579814),(1293,106115557138460),(1294,1139516820879220884),(1296,96114251792847536963043358),(1298,1139516820879220900),(1299,423368603690278932),(1301,423368603690311705),(1304,13135613061535890161741),(1305,1148556456263868446),(1306,139104999932013),(1309,257506036793989633953746812936),(1311,17046683713),(1312,16913006713),(1313,1603340298196131908),(1314,103366240927795),(1315,2080833),(1317,262470492037476332790507159556),(1318,107598235323386769858469924),(1319,8412562074958963245224),(1320,2941239),(1321,1873549128207302688),(1322,869294244556046352),(1323,119860593524848),(1324,2064576),(1325,9408965514403348463822),(1326,23958618180),(1327,188025012019279),(1328,1040435979809603750),(1329,9076653868811560542377),(1330,1035913682980986908),(1331,188022797033503),(1332,104465886920727),(1333,77078245480481430659645614),(1335,76472675504791775905906832),(1337,1026913082138239016),(1338,51678992842772),(1339,83019436367892),(1340,227056064118857),(1342,972865490711117959),(1344,423388946198945812),(1345,51680603512854),(1346,1148524020469334175),(1347,1121526065091354820),(1348,9335047910074916995096),(1349,136905708077208),(1350,131407277572263),(1351,227055459819545),(1352,136904701681847),(1353,16711999717),(1354,1477237857684365380),(1355,1067459227311112365),(1356,11363649242107862130708),(1357,12654961887705280823366),(1359,12654934865557425012774),(1361,1148557009912316094),(1362,10201538584),(1363,9408830375624912994344),(1364,27716534294),(1365,1148539963522293935),(1366,1067459227310989472),(1367,15200585535083281694728),(1369,188021186420761),(1370,1261043631469543444),(1373,1783483732930953282),(1374,306277763567206420),(1375,270245118056046612),(1376,32989040255005),(1377,2150158270770895451292580360273924),(1378,1031427680908943508),(1379,1040432131183288470),(1380,1139540462862344349),(1381,1148557007965921437),(1384,1148557008569901229),(1386,12101532543344930529348),(1387,4501446939737518915604),(1388,15348159470078624301064),(1389,881489781753121847771413585988),(1390,7969862720892540469396),(1391,229265019519026),(1392,16712122473),(1393,1396149973036736537),(1394,1261038134985170961),(1395,140204712624221),(1396,1878068121399910453),(1397,206716307021865),(1398,1044962122512498852),(1399,257522055762161382530610438152),(1400,1387212592770359321),(1401,9335097462319832506541),(1402,2150187984958800258232302042628102),(1403,11437445230550093045801),(1404,76473782453559625508921365),(1405,1139514621720789020),(1406,1040457421293019305),(1407,544992735690924057),(1408,1950072384023330824),(1409,126451958227017),(1411,544992735825158169),(1413,1139540463332106397),(1414,207261633232903),(1416,188022797033491),(1417,17614157401381870244437316511660556292),(1418,3800484193328966434857),(1419,20871626774),(1420,170980366802975),(1421,423372453524709407),(1423,121506034860054),(1425,1044931881915957285),(1426,11363649245956354228265),(1427,3991977687542609296293890848450006720660520964),(1428,13134550210374361489413),(1429,13208413748962577948679),(1430,17613609726801645310645872814238875652),(1431,1842008533156159492),(1433,22951682079),(1434,14647012062338903851012),(1435,13208337187768711503919),(1437,122406174453919455710953476),(1438,1261030437329993735),(1439,6612798422729536300421297610293289),(1440,123625283092449297627758596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56c029825503b9 0x7b415b818f0242 0xa5c361866f022a 0x17942dc8129034a) (w 0x5f42d585f3000e 0x103c1ae83c10b46 0x16e412682a50752 0x11042f48637014e)) (q (w 0x7c21d843f087a 0xabc30e83fd0126 0x183436688490046 0x1bc089855b0dae) (w 0x1e0e4803d02fa 0x34420782b103fd 0xf40be806f000e 0x44c2ad86cd1092))) (q (q (w 0x72400f843b087a 0x1f540b58316800f 0x1c84405875d105a 0x10fc220803d000e) (w 0x1e9a003c1c9003e 0x1d3c3ce87b10222 0x45651086c28223 0x195c32d83250c92)) (q (w 0x180c30980ea8243 0x694090837f06ba 0x24cc110840f0862 0x1c00280cd0106) (w 0xf40be806f0222 0x212436b86370872 0x1104089855b0d9a 0x7c21d843f087a)))) (q (q (q (w 0x8b414d40078392 0x7bc24f85210a76 0x8ac11340eb8356 0x3ac20380730542) (w 0xf04029815b0b46 0x17a41d483b906ba 0x10fc21e84410b9a 0x1af4053801f0876)) (q (w 0xf6415785cb0446 0xc7c2e385ab0be6 0x18dc49986cd1092 0x6ac037803d02fa) (w 0x156c36b860d0046 0x7ba039c1c90226 0x1cc1d284f508e6 0x1c0d589330b8e))) (q (q (w 0x183431b803d02fa 0x1b3418f88490dae 0x1e0e481130ab6 0x1c039c45907fd) (w 0x7c2ad86cf1106 0x1b3c441802f0392 0x1e0e4801f0ab6 0x18fa017c5a51041)) (q (w 0x169c00340eb84d6 0x201426d82e2800f 0x11b41ad83b706ba 0x20c08a82208243) (w 0x8c11185b9034a 0x2aec15180010c92 0x10fc21e84410752 0x2072000c8490876))))) (q (q (q (q (w 0x400388130242 0xf40be806f003e 0x183431b86cd0392 0x20a436a86630dae) (w 0x72408980070ab6 0x1d4c138841e8003 0x1b3c44180728107 0x72400f80010ab6)) (q (w 0x1ce1bf840e8003 0xd040bf824503ad 0x94c03d41158526 0x1a4029883302b6) (w 0xf641dc835d0782 0x17cc1ff83a90436 0x2842dc897d0b96 0x45415780a70b56))) (q (q (w 0xc8c49985c70776 0x1d8c41d81ab02d6 0x20a43d787290fba 0x173444188490226) (w 0x1b3c36686370c1a 0x10fc21d855b0dae 0x1bc00f8441087a 0x1c0e4803d02fa)) (q (w 0x1eca000c0010126 0x3435d4069843a 0x40e4803280f7 0xce18286168003) (w 0x1c00083391481 0x80457d89968003 0x1e44f2880d138a 0x10e4220843f00ca)))) (q (q (q (w 0x100c049809700f2 0x1bc2ad86cf1106 0x11c40e4801f007a 0x5fc09740078002) (w 0x16c4100808100d2 0x110421f8abb101a 0xd8c003843902fa 0xf4037801f06ce)) (q (w 0x1b5c30680010392 0x100c04986cd1092 0xffc2ad86cf1106 0x1e2ad86cf1106) (w 0x14066889d00e5 0x2cfc10f8616800b 0x103c13582a10306 0x2c340d480811656))) (q (q (w 0x196400285b101a2 0x10f421d8abb0c42 0x212436b860d0c6e 0x1657586cd063e) (w 0x12034c1110f5d 0x24341ff836706c6 0x1c57586cf1106 0x72401e817d003e)) (q (w 0x8043d740058002 0x1ce0548692800f 0x72400f84590009 0x4c34d40058b4e) (w 0x11043ae4097801a 0x1f52050c3d702d6 0x11c400f80a1005e 0x1ea401e87210002)))))) (q (q (q (q (q (w 0x1441481c900de 0x417a870e8003 0xd8c5a083a8800b 0x100c1ff89fb012a) (w 0x59c3a1401f8802 0xb7429c402f8fb2 0x1be04f87ae807b 0x2863ce8aff0e29)) (q (w 0x44e3d88aff0e55 0xc8c453803d0611 0x994586403d8ebe 0xf4c1e8838c822b) (w 0x4a617482b48243 0xd12097c3490696 0x96c4be815b856a 0x2492097c12f04ae))) (q (q (w 0x6f41c3418f90da 0x7b63d980dd0f66 0x26c56282eb0e91 0x7fe049872b102a) (w 0x1ea037c06f0e51 0xad203dc0130022 0x8761a2834b04b6 0x216210fc8590e99)) (q (w 0x151c2ca42238c6e 0x155406d832f1102 0x1d443088910844f 0x2912115c73513ca) (w 0x9340888b0d05da 0x21241ff840f003e 0x156c36786cd1106 0x6d43da822b0192)))) (q (q (q (w 0x25404d80930ae2 0x220c221401f8bce 0x156c08a86cf00e2 0x1ed400f809f0e26) (w 0x10ec3bd8571036a 0x10e44cf8441087a 0x44629c8340803f 0x64413981670572)) (q (w 0x26c149828d0e92 0x1fdc4cd83510126 0x7c395811305da 0x1cf200fc005133e) (w 0xbb456287590a22 0x2a9404d809f01d2 0x110400284390126 0x3a64cf801f0ef6))) (q (q (w 0x45615a8a0d1389 0x3a408981ff0ef5 0x14e200fc005003e 0xa4c14682bb04e6) (w 0xb8429c40e985da 0x44e0b588a7043a 0x4c33241ff8e9e 0x14e41a4422d801a)) (q (w 0xbc417082b5049b 0x128c0f04255843a 0x96c0c888d50426 0x265c1fd859103ea) (w 0xf2407e84370762 0x3a444480af043a 0x3f62b882ed10e2 0xf209ec0010279))))) (q (q (q (q (w 0x5ac39641918b46 0x240214bc25503c3 0x7fc14b82a38c96 0x7c220813d0322) (w 0xad41a1401f933e 0x3f41b78ad10a72 0xc4c29c40fd85da 0x211a0c8c34b068a)) (q (w 0x64417083a10a72 0x7e00f88f283ff 0x81a157c46908f5 0xf0c502401f803e) (w 0xaa409985ea8563 0xebc0fd8277059a 0x284c11441338aaa 0xaee018840e8453))) (q (q (w 0x2bb200fc5a7003d 0xb4c30b42cd89ba 0xb6c42142dd85a2 0x38406f81b70d2a) (w 0x155419788810552 0x143434e40df84e2 0xba61bc840e85c7 0x792175c3311389)) (q (w 0x27c3d541b98372 0x28c38842f58e4a 0x1c72192c90f0e12 0xba21a0c7a5013e) (w 0x231c39b42e981a2 0x116400f435190e2 0x1d8c06f8746803f 0xdfe21388b481bf)))) (q (q (q (w 0x1e121c3c05d0cc9 0x6f446843a5954e 0xf0606e88ae8777 0x15602a80c90155) (w 0x1f1a1e8c25b0af1 0x1e12200c7b304aa 0x101e3cb8783028e 0x101220fc1971235)) (q (w 0x37c3e3444391de 0x3a450287b281bf 0x15fc09180bc8947 0x128c049897b0176) (w 0x2f606f857115f6 0x1c5206fc0bb12f5 0x1b443e145898bce 0x169404187b28b4b))) (q (q (w 0x26c4bd85a30176 0x20e2c48005017a 0x7d405ec1bf0425 0x4d449f83af1396) (w 0x1ebc2288555063a 0x1c3cd80a10e9e 0x128a041c0050106 0x1eac2d2c99f15f6)) (q (w 0x168c049809b0b93 0x162404180c312f6 0x25ea041c5a7000a 0x128c04982551232) (w 0x1004138899f15f6 0x173636889188947 0x128c04d897b0176 0x1eba251c40104e2))))))) (q (q (q (q (q (q (w 0x128c05085d584aa 0x169c04180050b12 0x38c04585a48107 0x1b440b389a1037a) (w 0x1f1c3ee874704e2 0x10bc213800506a2 0x1e7434487ae81c7 0x20c217842701c6)) (q (w 0x109c1a8899e81c7 0x17543ce41bd885e 0x20c00280e3037a 0x4ca041c01f0b4e) (w 0xc741a1825704b6 0xc9406f83ae81c7 0x15c407182f305e2 0x9543898729063a))) (q (q (w 0x140508aff0e52 0xbcc07140a184fa 0x1ca43848571067e 0x1d7a06fc7130e2a) (w 0xbe06185a3005e 0xebc29c82ef0e8d 0x2794456827704aa 0x1f4c01288dc8267)) (q (w 0x21fc13181bf125e 0x100409987531232 0x31c1e38405005e 0x220c42480bb0186) (w 0x1b3c36689850b86 0x37c04f855b0dae 0x10b42178429000a 0x169c00f80830142)))) (q (q (q (w 0x145838aa4800b 0x2ec3684005803e 0x1e043c18785130a 0x168c2e4402f8002) (w 0x267c07487aa8107 0xac43ce40a18b46 0x175206fc7dd0f66 0x28406f4133825e)) (q (w 0x1eba050c02f0126 0x1cc06f4087810e 0x1dea039c1ed0f3a 0x22a409940a18142) (w 0x10bc07380790106 0xbe01780a1084e 0x1d0c0b78255133d 0xe1c20940798b46))) (q (q (w 0x5bc08181050076 0x100c48080930e62 0x1b3c15382791106 0x156c2aa831d0cd2) (w 0x42ac87830f0a 0xf8411d80bc8077 0xc740a3893f054e 0x168c4cf87c30aaa)) (q (w 0x24fc1f084528107 0xc9c1d740a1938a 0x37e21989ec817b 0xec2d180830fb1) (w 0xcfa01dc9850176 0x1e143cb873102de 0x81c00080790f06 0x6017803b085e))))) (q (q (q (q (w 0xf414b82a30f55 0x168c4c280cf133e 0x1ebc0b7812e805f 0xbc000403b8e8e) (w 0x609e801f000a 0x16227845113d9 0x29aa000c001040d 0x89c2a381bf08a2)) (q (w 0x1554197888110fe 0x62d38000803f 0x1732017c9650e25 0xd0a01ec0bb04e2) (w 0x4bc4be80e307a2 0x9c418e89a1036e 0xb9c08c811080f3 0x446008822c8107))) (q (q (w 0x7ea04bc011012d 0x447941198626 0x6444db83a08003 0x2b1c2a486de8267) (w 0x166c000413d89c6 0xbb412188a48003 0x7b612d82b8837b 0x462116c3090696)) (q (w 0x1c5c1e081198632 0x96e44189948487 0x16e214bc3611585 0x5da151c095013a) (w 0x11a45184177854a 0x27ba177c6a11106 0xc262ab8afd07be 0x14ec4fe82d7050d)))) (q (q (q (w 0x19ec2e188c50902 0xb5e20286770d46 0xd461bb852d0811 0xe1e01381a103c5) (w 0xd7c14b85b902ed 0x95c173417786c2 0xebe0b78191067a 0x600085a31041)) (q (w 0xf063a2809b0e4d 0xb2a1e3c4410ec1 0x7044be43d189d6 0x1b741dd87f08383) (w 0x10521ddc0b10152 0x12342b181e9072e 0x464531439789ce 0x9c4146821112fa))) (q (q (w 0x9c40e042118aa2 0xf7e20887e08383 0x240a1ddc2710775 0x3e420a440189c2) (w 0xb2c2b082b109d6 0x3e62a88813102a 0x3e4209c4e70595 0xb2c0ef891a81f3)) (q (w 0xe5a0efc813077e 0x83410b81e90202 0xb0c1df82db05fe 0x23a40cb841f0ac6) (w 0x8e415681df09ce 0x154413880f908de 0x64e0c983f881f3 0xa340bf80931189)))))) (q (q (q (q (q (w 0x27a420241df8516 0x10144988852842f 0xb0e12f87028473 0x24ea16dca9f1565) (w 0x113c36d42ff8126 0x63e0c7890c872f 0x220c2ee88f50155 0x264220fc6310c6a)) (q (w 0xfe40fd446f85f2 0x8c41df89d91352 0x13a40f4c1e503d2 0xa5a118c19700c6) (w 0x150c17544a3819a 0xbae149828f077e 0xd4c0fd86b10371 0x12241fc8275005a))) (q (q (w 0x276414989a90516 0x6e627481970392 0x16e206ac0d50d35 0xfe641f83a90b8e) (w 0x11e421c88e30d3d 0x15ec1d5850314b6 0x109c21787490dc6 0xbb4175871888f3)) (q (w 0xa3c2a1829305ca 0x9cc29c834a85d7 0xbb42b0828b01fe 0xe3421d84a28517) (w 0xddc41e883f124a 0x230c4ca44a385d2 0x6458944e9931a 0x10241c7890d0242)))) (q (q (q (w 0x1a944248663119a 0x11f406680d10d3e 0x11a41bb8a110d82 0xfec444412186be) (w 0x297423e438f8c9a 0x7a60cb81e88a5b 0xc7c55986230e49 0xddc20286731092)) (q (w 0x68c0f2455b86be 0xde01b89d68ac7 0x13a22d2cb010d0d 0xb409845c785f2) (w 0xa3c016c489090e 0x1a12098c5410a86 0x157a243c37d0362 0x522e4c8a50a7e))) (q (q (w 0x57c57d86ef1142 0x5fc2b1401582b2 0x1d3c191846a8ac7 0x243454a872e8b9b) (w 0x1a0c2dc88830cc2 0x20f41a8801b0cfe 0x2b6c1ff401b8242 0x243443682e886a3)) (q (w 0x1ab4375896085d3 0x1474204868311ea 0xac228ec37b0892 0x3fc0c842b18776) (w 0x11a41af81de8323 0x203c40081c103bf 0xeee13887d91032 0x206440083c303bd))))) (q (q (q (q (w 0x77e13888351066 0xddc311809b1339 0x1f3c48387d30e6e 0x15442758a8a8bab) (w 0x178e07385e18596 0x139c0cb81310abd 0x90c05487f08263 0x20e42d087db143a)) (q (w 0x90e41b81950562 0x4158c5a91061 0x17a62ce88308bcb 0x1f6c03c85eb9072) (w 0x43e282430bca 0x16840ef80f880f3 0xb2c27583390b52 0x65403940f98802))) (q (q (w 0x7040c840738fbe 0xeec2ce80730422 0x13ac2b0841501f2 0x1004165855109ce) (w 0x16743e1407380f2 0x3a407f841481f3 0x1f2427588d3025e 0x250c3d980f913f2)) (q (w 0x1ce03c80730f8e 0xe5a03cc0af0b8d 0x1174251419188a2 0xf242118436832b) (w 0x222407e816f0383 0x17a441c8871025e 0x26a401641df85da 0xc8c1e34211958a)))) (q (q (q (w 0xbb44cb89c512f6 0x452121c871084e 0x108c121819715a2 0x24c09183c9086e) (w 0x21c409780e91112 0x1c9c06485e91072 0x17943ed82ed03be 0x4560398001106e)) (q (w 0x157c0efc54d1075 0xeee2758414872f 0x21aa1e3c41511a5 0x17543ec445d8822) (w 0x13a417682f90e2a 0x156e1af855b0126 0x20ca2e3c1971419 0x27340c745d58b3a))) (q (q (w 0x4bc01d816b085e 0xa5440e883b1026 0x117409887dd100a 0x158201dc4ff0802) (w 0xe5a097c41503be 0x175401d812f09d6 0x19fa01dc11500e6 0x20f41af82ed04b6)) (q (w 0x2064400880f0fb2 0x4be200845d0262 0x4c4400855b101d 0x265a0efc4011032) (w 0x13ac2af825b8b8e 0x4bc3ec82ed03be 0x4be2d0859d087e 0x6c42486610329)))))))) (q (q (q (q (q (q (q (w 0xba406686730cee 0x1e423c818f121a 0x203c2b8835f08d2 0x291c40c88011346) (w 0x39c14a87b50b52 0x249c476890c8037 0x1e41f6846908f2 0x1f643e883770ae2)) (q (w 0x1f3c3ef89070fa6 0x13a40bf828a831f 0x207c40387890242 0x265c07382950f6a) (w 0x100400d818f05da 0x11740988073025e 0x872090c03b022a 0x65617680e901fe))) (q (q (w 0x15840ca81211029 0x6c0c782ed132e 0x4bc200845d0262 0x6e03981150076) (w 0x234c4cb8a4710bd 0x48609884150ac2 0x96a0c7c42f1279 0x224c52387df05da)) (q (w 0x6c09084eb0abe 0x1cc08a803b025e 0x10e422085cc8037 0x1ce00d87ae8077) (w 0x45644985a10f61 0x1ccc487842f1275 0xfb4425883c8243 0xec27587a30df2)))) (q (q (q (w 0x16743d885711126 0x252c3ce84010f4e 0x1eac00087ad0f4a 0xd1428782b8825f) (w 0x16743d841df8afa 0x1eac09784e71126 0x400d87ad00e6 0x19fc44187548037)) (q (w 0x11a41af89250d82 0x101413f847c80e7 0x4be44186a10cd6 0x103c224803115e9) (w 0x176433f80f1081a 0x9fe000883684b7 0x21242ee88cd0155 0x2114055c6250c56))) (q (q (w 0xba64d384088517 0x1222145c0c90515 0x6660cc836d0a82 0xda06ac0d901a9) (w 0x103c206829f07a6 0xdb6436883c806f 0x99448088bd11f9 0xd7c43a883c881f)) (q (w 0xfb41bb84428893 0x11040a6444386be 0x11e639783fe829b 0x11f642486610945) (w 0x19da251c6250c52 0x2aba23ec67308fa 0x247a2a0c3771552 0x2ac26e829f0ac6))))) (q (q (q (q (w 0x27c3f78811083e 0x7d400f44dd84ca 0xfbc442401f817a 0x5cc3a287031202) (w 0x1f1205ec14302de 0x4fa2adc439036a 0x4ac11140838106 0x100c4bd893b0cf6)) (q (w 0x24ea111c0c3013e 0x27c14545638192 0x171e220875e8517 0x8722e6c4e70abd) (w 0x138440c421d85ce 0x5bc173834a8bdf 0x8760b7821c8be3 0xd222f9c5ff1575))) (q (q (w 0x87610e832104ae 0x1fea190c3af0e79 0x1eea2fac71d08ba 0x100440e43218642) (w 0x207422188128bef 0x159427084e71066 0x8722fdc383082a 0x110c2fb421d82de)) (q (w 0x28c22e88051066 0x191a2fbc21d0e8e 0x89614f8225040a 0x17ec40284eb0abd) (w 0x204c2fb8729013e 0x175441d854d0b9a 0x9fe13f801b14b2 0x17561be837b1495)))) (q (q (q (w 0xa1411780250809 0xc1a2fbc8bb1106 0xc1e0678441162e 0x100c001842d0ca1) (w 0xe44185f7080a 0x10322fdc42900e9 0xaec07845fd8dc2 0xaee06385d90cfe)) (q (w 0xa1e462853b050d 0x24e22ffc405117a 0x1f6a301c1b106fa 0x20e42f287270226) (w 0x9fc220843f0ec2 0xc41c641138002 0x1c439740318726 0x185653a87448c27))) (q (q (w 0x17ac10e8a830e89 0x1c9c00d85e50fb6 0x20fa30dc1130002 0x1cbc2ea85191536) (w 0xca28cc42d0852 0xcc449f40338606 0x20c22eac5530a4e 0x1a3c30ec46707e6)) (q (w 0x1c0c310c8830c3f 0x50c0b98901085e 0x1f141d781330e8a 0xae412641338002) (w 0x5ac11682f105c2 0x4cc0678761045b 0x186c05d85e50fb6 0x1c9c13f801b0226)))))) (q (q (q (q (q (w 0x95c22b41138002 0x2222099c8d905e6 0xc9c050424d8a1e 0x22242bf850f0866) (w 0x220c220861e8c37 0x240421787610e06 0x1d140a1816b02e6 0x2a0230fc3af03fe)) (q (w 0x80c2bd46238882 0x20e2101c50d06d6 0xdae21c843f0eee 0xcec34385c31089) (w 0x27c513840d0bfa 0x211219dc0c904ca 0xc1445d861905a6 0x24ec2ec872f0606))) (q (q (w 0x58455a843d10a2 0x226102808885a7 0xdae220836b0ec1 0x1d14480842f0c41) (w 0x50c0b681670e06 0x38a310c36b03fe 0x17ac071c1ff0ae2 0x30c30a80e705e6)) (q (w 0x27c1b586210ec2 0x90412b808286d7 0x165c0b382f3068e 0x20e19189c50aa6) (w 0x165e21781591275 0x10fc3b080831071 0xd1a30ac4390882 0x50c0af83010586)))) (q (q (q (w 0xbcc30a8a270bfa 0x99406485970e8a 0x17943ed836b0f8a 0x6c0008113013e) (w 0x15a414b411384fe 0x42406c86968587 0x104403180ad07be 0x16b431840d982ca)) (q (w 0x17bc16587bc8213 0x1984018877487bf 0xd7c33f86831106 0x16b62dc82a48063) (w 0x2af456b836106be 0x1886209880e8bcb 0x1004310844907bd 0x1ee422e87128c5b))) (q (q (w 0x1c9445188008c73 0x1ff231ec6390aa2 0xd4231fc71f08ba 0x19fc2b388830d42) (w 0x11a41af892500e6 0x4bc2b3835080e7 0x6ca097c8830d42 0x1aac29588670a36)) (q (w 0xd7c2348073025e 0x14ba0d9c0a506ee 0x23dc097865f0d56 0x8a228dc35f08d2) (w 0x31c2db86ab0c02 0x1cc0c5812f0182 0x27c508835f08d2 0x16a42f7418b86ee))))) (q (q (q (q (w 0x1ef2297c2cb0a57 0x20f2297c52f0802 0x20d433f801f0b8e 0x1cc0d9812f0176) (w 0x7e0e4835f08d2 0x1d7a2e3c5a90c41 0x10e42208835044e 0x171c00f84490886)) (q (w 0xe0c2a88561082a 0x6cc28d401f8a5e 0x15342e687c30f76 0x7240be801f0f92) (w 0x157200fc52f06ee 0x62c2a687bb09ce 0x105444f87b50f92 0xe0c297801f01ce))) (q (q (w 0x9fc089801b0392 0x16a431e401f8b42 0x27e20c5c01f0226 0x62c2f187b909d6) (w 0x7e2d08113003e 0x1dfc21c851511b5 0x4bc33f86ab0812 0xddc2a6846906be)) (q (w 0x6ce200881e8317 0x16840d9852b1125 0x16a440742278226 0x62c2a685cd0887) (w 0x6c13f8227148e 0x16a440042278226 0xca2224c45d04ff 0x16a4392451b88a2)))) (q (q (q (w 0x24408b83568a57 0x2a24287851a8123 0x15c4160857f0afa 0x1a745448202822f) (w 0xcc4551844f08a2 0x14aa08bc54d022e 0x80e08982270892 0xb4a113c35b0471)) (q (w 0xcec04f82950f6a 0x7c10182398192 0x105444f401f8036 0xc843e842038e26) (w 0x11a41af812e85a7 0xb4c20980f8825f 0x20f44a6867f025e 0xf7a190c43f06ee))) (q (q (w 0xc8620083210b3a 0x20f411483eb0be5 0x197c33f86ab071a 0x11a4039835f025e) (w 0x8a61bb801b0392 0x524480843906d9 0x6c114881505a6 0xf8446582128453)) (q (w 0x51c2b8859301f6 0x286418e889f067e 0x8a43de881f0fa6 0x80c19089f909ce) (w 0x6c200817d0706 0x220c27e8a528407 0x10bc48086fb0882 0x1cec0a181730eae))))))) (q (q (q (q (q (q (w 0x1f3c1d781ff045a 0xb2c44f84eb082a 0x80e00d82030c72 0xffa114c59d101d) (w 0x125c397866b0586 0x6c44b0851d00e2 0x10fc132895f061e 0x1a0c356867f1106)) (q (w 0xddc47588f50dd6 0x10d406f42d38132 0xc8611687d881bf 0x25ec21381330fb1) (w 0xc843af80cf05a6 0x6c2ce843f02fa 0x25342ce87430406 0x119a169c3770036))) (q (q (w 0x109c1f6870702a2 0x2364099883504be 0x220c34689010e92 0x266c42e867f1092) (w 0x15343ef822d0eca 0x8743e841518b9a 0x8b43b2425f902a 0x1cc0c580cf0fbe)) (q (w 0xc86220897a80e7 0x1d6421780a30c45 0x1f4412f822d0e7a 0xddc169815100e6) (w 0x2062039c2030036 0x87440f81518b3a 0x19fc44189010e7e 0x16643ad8441081a)))) (q (q (q (w 0x6c03987d3045a 0x1ce10182950802 0x1cac12fc59d0e49 0x1cc20a88d305a7) (w 0x167440340738706 0x240439d8801043a 0x1104206867f1106 0x1f3c1168757019e)) (q (w 0x224c169433b88ba 0x1cc19d871b09d6 0x2602039c2030036 0x7941a284e709d6) (w 0x68c02282cf02fe 0xa7c0788845123e 0x18dc2ef85c31106 0x50c343867f0602))) (q (q (w 0x27c3bc840d0bfa 0x224a0f2c0c904ca 0x1cec3a4820389d6 0xafc0f6834486af) (w 0xdb64cd81ed82ce 0xdb446983bb1125 0x80c3e7436d85e6 0x80e1ab836d0fbe)) (q (w 0xddc3be845b10a9 0x165c0f2843f0406 0x80e04f80e70192 0x16744f582cb0f85) (w 0xf4439d438d929a 0xf443ab43af8e6a 0x7b606181ed0ea2 0x14fc2b083bb0abd))))) (q (q (q (q (w 0x7b44bd84270afe 0x39c1c683af05e6 0x1f3a0f6c43f013e 0x80c0f687b307a2) (w 0x167431687c283db 0x80c04f843f03da 0x234c44f87c8871b 0xe344fc84eb082a)) (q (w 0x1cfa1c6c0e70406 0x3240f2859706da 0x10043e9809f01ce 0x1784200838d0f7a) (w 0x11944bd41e581ce 0x2bc21c6ca2706db 0x109c343857f0b86 0xebe04f897b081a))) (q (q (w 0x2144571845b0211 0xebc21c85950602 0x42604f85710a9a 0x1ce00d81e500e5) (w 0x14c21ddc59d0f25 0xa1431283d1863e 0xf7e132818709f6 0x11cc466842d0805)) (q (w 0x9941418abd0c56 0x6360c2818c8827 0xb3c1a1824503ae 0x23ac180830b0826) (w 0x18c4303867f15ee 0x99406680d10bee 0x15b2224c3df0356 0x13ec0ec853114a2)))) (q (q (q (w 0x6ac132818710f6 0x10440f0810488cb 0x41604983250e76 0xc040ed862f15ed) (w 0x40c1228345008a 0xbcc12f88d902de 0x112404980a3020a 0x6ac20580bb019e)) (q (w 0x9f40be843f0776 0x344301410584ca 0x41603981048893 0x1e4c0f7858715ed) (w 0x1a1c34186370d5a 0x11ce1bb859d11d6 0x212418f81d50811 0x11cc08241d5909a))) (q (q (w 0xd7c460410580e6 0x1d44754473830e 0x179431285691092 0x101224bc283157a) (w 0x233447584030bf6 0x13ee312862b1092 0x19cc31b80eb0319 0x170429e40eb8cf6)) (q (w 0xb64214856b00ea 0x3ac4808403080a 0x16e42d582a50c76 0x13ec1428205030a) (w 0x10fc06680d1092e 0xa1203ac26508e6 0x1a1c2e182830112 0x1034217830b061a)))))) (q (q (q (q (q (w 0x99403a897b0bfa 0x112c23c4075887e 0x198446688eb0ba2 0x1894314862b1092) (w 0xe4a044c07104ca 0x15a422583a907d6 0x1b0c33088eb0ba2 0x99433986771092)) (q (w 0x2a4c39e42d980e2 0x69428f43938e7e 0x15a414d858d0b3a 0x5dc14b86310dd2) (w 0x5de35e872f07fe 0xdd41f489c90811 0xb641a2830102ee 0x9940f08103008a))) (q (q (w 0x2640518093087e 0x34403880cf0176 0x1c7c4a7871c82ef 0xe4c1798177082a) (w 0x1c40518383054a 0x1dd20bbc17d01a2 0x220c42486630ba2 0x77430386050c16)) (q (w 0xa04167834b048a 0x78408180450112 0x61c051809304ca 0x153c2b0408986be) (w 0x5da14dc4150e3e 0x2ec06780d10112 0x2261c1829b02fa 0x170c1a2818d02f5)))) (q (q (q (w 0x1a1c0d481e10c6e 0x102c180830b061e 0xa6c04485fd081a 0xeec03a80a30132) (w 0x5f40398383087e 0x100a03ac10504ca 0x145c3874089917e 0xe4a0bbc78f0f16)) (q (w 0xb3c17982830d5e 0x6142d680ea82f7 0x19ec2e18283050a 0x9140ee40eb84ca) (w 0x78400e80250696 0x3ac480822f080a 0x9942fb860702f6 0x1cec28b873e804b))) (q (q (w 0x15fc180886481d7 0xf5407582f3068a 0x109c214842d15ea 0x23ac480840303c2) (w 0x18ac42486e5119a 0x940c382850c4a 0x33c066843f04ca 0x137c481402581a2)) (q (w 0x3aa0bdc71b0e3e 0xc0418781e103e6 0x944bd85fd085e 0x2002012c43f04ca) (w 0x786208818d8b3a 0xc042fe80bb15ba 0x3ac179816f068a 0x5ec01280930146))))) (q (q (q (q (w 0x41403a843f02ee 0x96132817d00e6 0x251a03ac5030d8d 0x137c20a4025804a) (w 0x5de0c38a10820b 0x157c48185510f79 0x1ef428b87b883e7 0x15440f085608537)) (q (w 0x1d9a14dc29b03c3 0x109c38083ef009e 0xbcc0b785ed07ea 0x11c407c859d0e86) (w 0xb66051829b0126 0xdd63de84d90f75 0x2c2c245835b0d71 0x1bfc2878427009e))) (q (q (w 0xfd408c845707da 0xd9411484d91032 0xd1411983750626 0xe4c17988d902de) (w 0x28c14d81f305b2 0x1cc1dd802504be 0xdd61f789ac85b3 0x16743a185130e01)) (q (w 0x34a1eac3750aea 0x1acc042810d0ba6 0x167416b85090842 0xf5408e8573076e) (w 0xb3c2be8583084e 0xa1c28182090a6e 0x5f40c386c7120a 0x1984339867b0b86)))) (q (q (q (w 0xd7c20286770d46 0x103454a83790776 0x19dc424866111d6 0x10fc1af84050ce6) (w 0x136440c40858536 0x7cc042859d101e 0x1cc012825f05b2 0x10442a887b8810b)) (q (w 0x4a069c5650abe 0x10d429480b707ca 0x17c34d806d0866 0x8cc06a83950732) (w 0x2b40858a7d0bda 0x5bc208834515ba 0x1cd430887b911b2 0x1044277406d81a6))) (q (q (w 0x2de2a88561015b 0x19fa036c0d300da 0x11c4036883d025e 0x3560518093091e) (w 0x34c03684e50319 0x122a036c48f0b0a 0x4641b2850f1616 0x23640b783450626)) (q (w 0x1f0c407874305e6 0x220c330800f06b6 0x20f43c9867f0d06 0x35403683770b3a) (w 0x97c2c2817d087e 0x24c0428073004a 0x2dc07c406d8146 0x34c247807308e2))))))))) (q (q (q (q (q (q (q (q (w 0x1ee427287ba816f 0x34c05b81e101ab 0x115c18c8344816f 0x1d0c17988d902de) (w 0x25342e284270f86 0x97c05b83770b3a 0x251c0368085004a 0x1a7c30683d0804b)) (q (w 0x11a40c3847b0d4e 0xad4050406d84ca 0x221c38e811715a2 0x21a4219854d0ab2) (w 0x119a042c71b05e6 0x1c2c0a183f30882 0xafc1a586910dda 0x7dc10786a50a26))) (q (q (w 0x11a4392838f08f6 0x214238818702f6 0x21a421388890a06 0x21613e832505e6) (w 0xf1a05bcad10569 0x1c3c04280d38706 0x109c5658708810b 0x1da2085c4031202)) (q (w 0x19dc35188df0a06 0x221c08581870e4a 0x15c42ac889302f6 0x1c3c395808501a6) (w 0x2222042c02500e6 0xd1440382b5041e 0xbcc46c816f0822 0x34e50c80eb0ac2)))) (q (q (q (w 0x123c2b080ad0abd 0x5bc0ad40ad81a6 0x1cec56882f301a7 0x15840568411100e) (w 0x139421a83fa815b 0x21bc2b2857f041e 0x1d2420882f311b2 0x2b429f854d100e)) (q (w 0x2ec55d840c815b 0x120408185b10a0a 0xc435180450092 0x61c1f686770ece) (w 0x20543c48835121a 0x1702018c38309b2 0x16c431a835d1576 0x11f422488f107fe))) (q (q (w 0x1261bb82650356 0x3ae02786611239 0xfd420487070d06 0x1244f287c90882) (w 0x207c1bb883507da 0x10d441783cd0062 0x8cc22b84270866 0x23640b783450602)) (q (w 0x24c3cc874905e6 0x28c0568099014a 0x167c36340318abe 0x21a428184270217) (w 0x164a086c35f1112 0x45e1d082b50a4e 0x15c417882f30e7e 0x2364107838e82b7))))) (q (q (q (q (w 0x786444873102f7 0x784086817b0725 0x34c1c9417b9112 0x22240bd850f08e2) (w 0x108c4e2415b82b6 0x2b440698437056a 0x157c326886909de 0x5ee027891c81a7)) (q (w 0x1a0c37786610e62 0x10e41a4840902e6 0x164c4e28743046e 0xbc417983a1056a) (w 0x56c247837701a6 0x2b41c180310ae2 0x1d92018c0730146 0xd1449c82b9019e))) (q (q (w 0x9940d5857d041e 0xddc17988d902de 0x28643cc87490f92 0xc429f854d0aa2) (w 0xc603980a3015a 0x78644485030d89 0x1fec0f082f1022d 0x10442af87fd09b2)) (q (w 0x296a0f0c5710ac2 0x7ce21b83b10846 0xa1e2b8864d10d2 0x32c20982a701a9) (w 0x11c43ab80fb06fa 0x229c1a4840912f6 0x8ec11b843909de 0xe8415a8593138a)))) (q (q (q (w 0x123c14382cf05e2 0x170c42486a303c2 0x19ec33986770c1a 0x201c480842f0ae2) (w 0x15842af84110f16 0x1b2065c0ad023a 0x20540c387690a06 0x1f24208856509ca)) (q (w 0x154450c8799100e 0x32e065853f0a9a 0x356462853b08e5 0x136440a8789030e) (w 0x110441e41e18706 0x19cc23e884913ca 0x8cc22b84270806 0xa6e46c816f068a))) (q (q (w 0x5ec4cd83850e0d 0x19dc4248661107a 0xa6c3a489010ce6 0x266a0bdc3ed06ee) (w 0x2ec41e89b702d6 0x11f44c488490f92 0x1d24480842f0ce6 0xfb40bd82f30742)) (q (w 0x1e640f0881f106a 0x1d620bdc55f0196 0x786086814910b2 0x18dc0f0821f080d) (w 0x165433d83010646 0x109c26c84230806 0x19344348287086e 0x61c2ff41e18ae2)))))) (q (q (q (q (q (w 0x45c404421f86be 0x119a14dc2f10ae2 0x8dc21c83490286 0xad41f68593138a) (w 0x1a3c26c88190742 0x240421788830536 0xa6e17885710abe 0xa6c10f81170f1d)) (q (w 0x4740f082cf05e2 0x45e2b8855f02b6 0x5cc34180eb0ddd 0x8dc21c8349107a) (w 0xad42c989c50e86 0xbc41bb85710742 0x220c48040eb85e6 0x271421c84090cfe))) (q (q (w 0x3ac178815b856a 0xe0c24780d306ee 0x3ac0ad873081d7 0xddc06982f105e6) (w 0xe0c0bd8117091e 0x3ae03980310196 0xd24424823505d1 0xe8414182b90c4a)) (q (w 0x5ac0ef82cf05e2 0x24e405d80cf0eca 0x5dc13281ab102a 0x28643cc87c906ee) (w 0x3ac29f854d0aa2 0x1cc04280310196 0x162a018c02502fa 0x10444694085909a)))) (q (q (q (w 0x1f44483810a8197 0xf844e240eb8f9e 0x1eca085c5710b26 0x42c18083270092) (w 0x143c3ec87d307da 0x37c44980eb09b2 0x22242bf8503084e 0x32c3e7854d0ae2)) (q (w 0x29404c80a30e6e 0x1eca024c0730f0a 0x1d4c18084391636 0x17542c988db0d96) (w 0x14d2075c5710a4e 0x1afc48e84a103a2 0x1a0c28186610d5a 0x1f6441e857b07da))) (q (q (w 0x42c28a843901be 0xddc2b88593138a 0x1d4c2208b1a82b7 0xc0419383310f66) (w 0xb0407587d302b6 0x32c3e7804905f6 0x1cc3c280a30e6e 0xb1c2a540498a9a)) (q (w 0x7ec21184250b2a 0x19342bf850f13da 0x3ae2a685711112 0xb3c35180751111) (w 0x241c4c0821f0cee 0x224a03ac7cf0fa2 0x7bc3d9417789b2 0x16442ca8515064e))))) (q (q (q (q (w 0x212418f84090872 0x143c21384030ce6 0x5ee2b888890afe 0x74613284a30505) (w 0x56e160832d02b5 0x102421c844102c5 0x1cdc48086731092 0xfb40e887b302b6)) (q (w 0xddc0bd82cf0fb2 0x1f3c03a81770fa6 0x1f7c2a680490196 0x9401887150f0a) (w 0x261a012c17d00e6 0x151c2af857d09ca 0x6f4149828d111a 0xc6388871b05da))) (q (q (w 0x151c2be8483130d 0xbb40de8293051a 0x15642b0855f1122 0xd0c0b583368093) (w 0x7d40fb820f0696 0xf242b284e507f6 0x15fc2be87a31122 0x1ec203ac559051a)) (q (w 0x5ee176815b928a 0x14fc2a1855100ea 0x9404980310092 0x12612f85e68063) (w 0x1584208818d100d 0x19cc29987aa80eb 0x1e043cd87a70806 0x15442a789970f4a)))) (q (q (q (w 0x74629f857f084e 0x15920f0c41112d1 0x63412fc41109ca 0x7844cb418d83a2) (w 0x1d40c687b1100e 0x1aac4418674831b 0x1e94234876f093a 0x1e8c3d881ab04be)) (q (w 0x1ccc3c0879b0f4e 0x15440c682f305da 0xc402480750a9e 0xa32018c02500e6) (w 0x25140de829313e6 0x1d61af84e88093 0xa4c14684831131 0x157c0248945031b))) (q (q (w 0x1d40c688148093 0x5ec2af80490f62 0x124446815a8093 0xe0c545404982f6) (w 0x265c20a8968837b 0xe0c38882ed037a 0x7461eb815a837b 0x7ec2ba827312cd)) (q (w 0x8cc0e8815b05ee 0x5ec2af83450696 0x1e9a0e8c56101fe 0x1e9448b87810ee2) (w 0x1a120f0c383132e 0x1e4c3e189b50356 0x9ce0a883770b3a 0x1d940d580cf1365))))))) (q (q (q (q (q (q (w 0x9cc3cc8a190f92 0x3fc0ef83450602 0x109c0f0815b12d2 0x153c29f83830afe) (w 0x6f40bd81d10aa2 0x9403980310092 0x85407f82ea8063 0x142c1c783d70846)) (q (w 0x222432684d9086e 0x47443882ed050e 0x16142ac80ad1122 0x126449854d0ac2) (w 0x1ccc22080cf023d 0xa4c00380690f4a 0x50c07f83010846 0x23641a58343086e))) (q (q (w 0x13641c7820f042a 0x193443480d3091e 0x158420885851112 0x1e02488930a9a) (w 0xfb441e814310e5 0x8dc3d587a70692 0xec21785930a4e 0xbb439983a1056a)) (q (w 0x12400382f105e6 0x16142b8854d0b12 0xc601280730062 0x234c024c59d0fbd) (w 0x1fa056c7d90822 0x3fc10782190762 0x15fc03a838f086e 0x1fe2b888890c9a)))) (q (q (q (w 0x236c3a9843914cd 0x1fc1df85270baa 0x11402788490dee 0x10bc1ff86b90ce6) (w 0x142c03c87b30e6e 0x1e143e8890709de 0x1f3c1f6855f0ac2 0x1e64a387df0fb2)) (q (w 0x15fc0c680af03e5 0x34e26c85710c9a 0x145421c882b03dd 0xddc2b88593138a) (w 0xcc44aa8684823f 0x1ecc0d5811f0602 0xddc06983bf0786 0x1f7c03c84d90fa6))) (q (q (w 0x1f3c3c2855f128e 0x1e42a6804880f3 0x1c543ce87d9015a 0x9603980250062) (w 0xc605188bf1201 0x27c21f80c90719 0x1e60af89148093 0x2b6061814f0ef1)) (q (w 0x5ee3d580490f85 0x9742ba89e708ad 0x6f61a384ad04b2 0x1bca0e8c5970e65) (w 0x1a1c0b885df00f2 0x324515840d0e66 0x157a0f0c1430f36 0x16740bd41ef89be))))) (q (q (q (q (w 0x73423a878c82f7 0x220c078891f080a 0x23d429e85df0b86 0x102c2b386870cfe) (w 0x32413283af081a 0x7bc54541f3813e 0x1de20f7c02501ce 0x97604f843f06da)) (q (w 0x9ce45d86a10955 0x19dc2e186a30955 0x19fc52f827b0cf6 0xd9c59786b704e6) (w 0x11a40c388c506c6 0x97612e859d013e 0x203a139c15f11c9 0x1fac40c879304ba))) (q (q (w 0x157c20a84e50b3a 0x9407380730ac2 0x271c3af425d83de 0x1a1c03c863714aa) (w 0x32446b840d0bae 0x5ec40c87c30356 0x1a0a13dc43f0b3a 0x102c206853b1256)) (q (w 0x1e6c3b781ab0192 0x9ec1dd429b8f4e 0x71c04582ac84f7 0x48c00481f5016a) (w 0xf5c527892d13a2 0x2d61768271143a 0x157c20a84e5128a 0x7bc12e827b0ac2)))) (q (q (q (w 0x48e01280e700e6 0x10120f7c53b1189 0x22ec466825b06c6 0x247a12dc91f0c56) (w 0x18c420f88bb030e 0x27c0648ae304f7 0x61c239825a857f 0x96e13280c9013e)) (q (w 0x247c2ef81cd01e1 0x1034055840b0d0e 0xb1e04f80c904ca 0x175a16bc5a50819) (w 0x73430c80f103e2 0xc3414f891f0302 0xafc20f80ab0616 0x7c604f80c904ca))) (q (q (w 0x3560c3835f01a9 0x96a0f8c1f1058d 0x249212dc09f07be 0x113416b42c78b4a) (w 0x9f40bd42d98186 0x5ee0918551004a 0x3e214dc43f0535 0xa3421380930ed6)) (q (w 0x14fc14d82ed114a 0x10fc2a8854f0a86 0x3e60bd8123004a 0x77e0a181df0e99) (w 0x265c0498779015a 0x1e0c176828d0192 0x10fc0bd80f90f02 0x150c29f802500e6)))))) (q (q (q (q (q (w 0x1de207cc1230aa2 0x48e061844d028a 0x17f20a2c2ed132d 0x24820bdc44d061e) (w 0x18ac2ee88cd0f82 0x42440a8187123e 0x7ce04f80c903e6 0x19dc2e186a30d89)) (q (w 0x1844434429b8cf6 0xa6c4808403084e 0x15c40c387690a06 0x1402174c7c90f76) (w 0x2b2175c2a9112a 0x165c3a440ad8882 0x140405d891305ef 0x27943b282a90556))) (q (q (w 0x27c2a38571015a 0xd0c18e88148553 0xfec201820f0536 0x15f421383c90a06) (w 0x299423d42ab8afe 0x18a414d86a31202 0x61c3b482890a06 0xcfc09a824a8617)) (q (w 0x20544f283a10eb2 0x20540a486cb015a 0xb3c17882f30616 0x105426f82a90556) (w 0x7cc17485610abe 0x9404f80f901ce 0x604323413580e6 0xa74145891f034a)))) (q (q (q (w 0x2b420f80ab053e 0xa5406482650f6a 0x108c04b4149813e 0x170c0c48444812f) (w 0x1052063c0c70cf6 0x15842af818989ca 0x9407381350497 0x4260648108826b)) (q (w 0x84c11d8a690ef1 0x164c085841509be 0x10e42b0855f0286 0x1e0c203833f063a) (w 0x4d43cc85710212 0x940738073013e 0xbb4146413581f2 0xaa62a385710f62))) (q (q (w 0xd2c3d8803b03c1 0xfec10a820f0526 0x942bf857d0792 0x4d404982a9052a) (w 0xbb448741e181f2 0x940f082e985e6 0xf5c0b382f683c3 0x25ea17bc7b10eca)) (q (w 0x1c34143430b8076 0x105410a820f09be 0x157c2b0838f061b 0x222443484270616) (w 0x10bc185430f8ae2 0xc3c17982ed0e66 0x78405682f70ae2 0x4d407c80e700e6))))) (q (q (q (q (w 0x1ea0f0c0250192 0x243c15a84330216 0x120c14942f78f62 0xf2428782f70abe) (w 0x24c154857f0afa 0x6244b442e985d2 0x108c03d430b8abe 0x2b4415a89c50216)) (q (w 0xc2c3d8864d10d2 0x56401d8a2680f7 0x2c39987b10552 0xba403d82f305da) (w 0x3e401280e703c2 0xc7454b400b826a 0x2224326879b05ee 0xee049806510d2))) (q (q (w 0xa4c03dc215071d 0x24c03288890076 0x2840b384368077 0x21a419f831d0846) (w 0x1ec43cd82010c9a 0x2b408e822a80cb 0x137c05a87c9050e 0x1942af8561082a)) (q (w 0x48201dc0e70076 0xc9c365823b14d2 0x1ec43cd81590742 0xbc417982ed0e66) (w 0x1cc005824b0076 0x4d407c802501ce 0xc2c18683fa8017 0x157c32688890ac2)))) (q (q (q (w 0x1e641d2803b85da 0x1cc09a800b0f02 0x2e07c802501ce 0x1960f984710291) (w 0x26c413985db03ad 0x2b43b2806b0e0e 0x2834146817f0126 0x6ac03287b105da)) (q (w 0x154450c87990f92 0x1cc00585430a9a 0xa7a005c0f9004a 0x2d6064826504f6) (w 0x7c44bd842904b5 0x194064809f087e 0x9400587cb0f0a 0x237c3ec406580e6))) (q (q (w 0x18a429386a30fa6 0xb0417d82890d96 0x1cdc213857f059e 0x140c14d89010806) (w 0x3e62b881870ed2 0x109c002850d0af5 0x2b44bd875302c6 0xb0407541218ae2)) (q (w 0x11b425285250a4e 0x48421c816281d7 0x2a1c1094121815a 0x15ec06f83c505fa) (w 0x142c9864d0a1a 0x1d4c0b1832f08a2 0x3e43e881210186 0x1ecc12e87df0ae2)))))))) (q (q (q (q (q (w 0x9f4005878500ca 0x160398025013e 0x251a032c5c30511 0xbbc1fc40f98016) (w 0x18d421d87d311ea 0xa742fe85250c62 0xa44228826311b6 0x7d40fb82150666)) (q (w 0x1f44285838f0f66 0x143ce87cb00e6 0xe72090c3010016 0xd6c02286f707ee) (w 0xffc1ec807909ca 0x220c30485dd0f9e 0x18cc31a837306ee 0xa8434285f90c62))) (q (q (w 0x1ecc24381ab0b6e 0x3ac28787d3064e 0x1cc3c2812108e2 0x25404e80930f96) (w 0x1e7457d8889084e 0x37c0858301000a 0x15c457c809b0e6e 0x2c07c87df004a)) (q (w 0xa8409c8ab281d7 0x14402587b30442 0x1d4c59e80f1065e 0xc0431b85df1092) (w 0x42c33d8673029e 0x37c201893b079a 0x165c39b88b5084e 0xca206fc5710f96)))) (q (q (q (w 0x271419883bf049a 0x9407580de8243 0x143ce80730f0a 0x1ce00580f90fbe) (w 0x1cc064803d0f65 0x1e7401280f90fbe 0x1f7a002c00b000a 0x2c002854d128e)) (q (w 0x2e04f80b4800b 0xad2012c59d1041 0x23644448345041e 0x45a01ec2f302de) (w 0x28c4c488170802 0x1d042b084110ffe 0x1ce00287d5007a 0x1ea41768195000d))) (q (q (w 0x1d042178073000f 0x1584012882d007a 0xaaa039c0050faa 0x15842af841509ca) (w 0x1e443df874105e6 0x27c0f281090b2e 0x9441685710e42 0x2d600287d500e6)) (q (w 0x2d43d4803b0de9 0x1f540398025105a 0xd7c47b403b800a 0x96012800480e7) (w 0x202c2e6849b022d 0x2404339831f00e6 0xf43ff87410146 0x13d427985610822))))) (q (q (q (q (w 0xf600287d509ee 0x157a039c23b0425 0x21fc2c9810b151a 0x30c3df875d13ca) (w 0x20b42b880bb0192 0x158401e8006816b 0x9441680b50e42 0x1e00287d50076)) (q (w 0x103424e82990b19 0x9633f86ab0dd2 0x229421389571119 0x220c57487a905da) (w 0x13d427c843f004a 0x1534416853f09ee 0x15443df854f102e 0x1600287d5000e))) (q (q (w 0x11dc202400795c2 0x19fc2e18883123e 0x27c064840d0d0e 0x173c2e58066804b) (w 0x247c001820507b6 0x125433f86830852 0x57c23182b3035e 0x17f4206897b0156)) (q (w 0x289c14584490816 0x2b421f82650192 0x73c48f4003813e 0x27c064800b0156) (w 0x1ff426388188077 0x12bc38f85650822 0x10443c5403d8a9e 0xcec39240678e1e)))) (q (q (q (w 0x159403386390962 0xf425a84b7095e 0x2d60038551000a 0x2d439281451121) (w 0xf425a84b10aca 0x1c00284af0ab2 0x54450c403d88e2 0x104440040b58a9e)) (q (w 0x159425e84c30e4a 0x12ec3c940df895e 0x1534169406780ce 0x1534114881481d7) (w 0x18e419d889081f3 0x1425785650ab2 0x2ba404c82c28213 0x12442e283ff079a))) (q (q (w 0x257c2138a570362 0x220c09984350866 0x8b433f87430ebe 0x1f0c4758265129a) (w 0x12ec1bb87ab106a 0x104407c81310212 0x159406f806701d6 0x153400284af016a)) (w 0xf400385510f6a 0x7b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991336),(1,172881721430974198561503250905458463383577),(2,139104931872832),(3,139104933036096),(4,995384038536683655),(5,32038969437732522105815065),(6,119860593524869),(7,462838519510496423441706004650627793494037),(8,119860593524871),(9,119860593524883),(10,626452369085005829219593494553),(13,92915846938676),(15,92915846938689),(18,3874271170722108186649),(19,1044931881915957381),(20,125355601207437),(21,76471679358095995268432018),(22,8560320698774136848533),(23,819740904289386517),(24,29140413874205),(25,14905446628856175190060),(27,56830784619343816698657758077882875908),(29,262475026320911584851894018073),(30,9335174003714234515480),(31,74357424264358147300638888),(32,1107994922022486151),(33,74960337616136971368841336),(36,69822679785497),(41,178283313818643190094904737796),(42,583981373029937081151360724052727445004308),(43,8560081976655523029127),(50,1950091627557322772),(52,67102024383988087071866910),(53,106115020087441),(54,32644834516288609951588393),(55,138550545940501),(56,1842008535035191302),(57,131407076245671),(58,76471494881629913486237769),(59,27039040427022260400586103174857123343236390338564),(60,1261030437330010129),(61,9408979018605026312357),(63,190836766307143330864559036057044639776982765142843465),(64,12618906069084391374855),(65,77078356052839138411667613),(66,1860040526133649446),(67,9298028290349524762676),(68,414360306131959828),(70,1148557009174192318),(72,5071211535724598421478847825551515),(75,8228243265655498260534),(80,9408979023552157565086),(83,163423802254450952530827460612),(85,93393430725369978469662740),(86,2080579604),(89,67405731727066671241920652),(90,16712130662),(91,1148557008569901247),(92,13208364209366676987945),(94,5030515475225687905584047291179061),(95,1396149973036507155),(98,10330424401798990340103),(99,464162762089891816965047828606134197084180),(101,140204444295321),(105,631425893781162578821086879897),(106,3837377671029682675732),(108,628948803005596503704857682046),(113,77078355922232001378459800),(114,100066162565253),(116,9408978994412616229012),(126,77078356052839139217055897),(130,1121524415823814808),(133,1148557009710866622),(134,631425891530078767100128043049),(135,9408979010355668582430),(136,981897982156013608),(137,136350784110696),(138,1121523862644203572),(140,106115691372716),(143,5172640920947002498004342903595049),(144,77078356160945324234809503),(145,571974197052645396),(147,1643850149081956356),(148,1148524020670898357),(150,1148557005482770607),(151,126039851215757381370191925),(152,1121522214719889577),(158,8523301094442847772822),(162,1139546510713168053),(163,1148557008100139191),(165,1139532215585316976),(166,35736208482324),(171,3837386691973973590038),(173,17047126068),(187,140204444541157),(188,20737392660),(189,571987392601514006),(190,548888),(196,1121524415689597080),(197,631425893780581545194084180021),(198,9335101965916909772948),(199,17594132406294),(200,9408956492908697215096),(201,9335097462319832473769),(204,9113736533433640099973),(206,76473302878739515617616004),(211,188021186420755),(217,1144051205892194406),(218,1148555358832697527),(220,626472621728732638758105849976),(221,1040433780048076967),(222,76472970675222101160624273),(224,130307094978716),(226,609136625549358428175966994566),(229,12101532526851450544135),(232,6641530456666288603156),(234,1022576859681883548122777821225),(239,5132068668961639770315167883337758),(244,9335097462316812542088),(245,5172640915810248757126140488048797),(246,5132066174945238552258707529834521),(247,3837377668280769347604),(249,5132066192778407128161976882372633),(253,12483674284),(255,1139516820879122592),(257,626472921746136832628593434649),(259,12885893184),(264,70126147047257542822797476),(265,131407076245678),(267,306258520033099784),(270,1148524019194241177),(271,31435797881079009575772180),(272,170428463505427),(273,414361405844873241),(274,421971072472991200474520751223059568115734),(275,887239365309440020),(278,1139516819939516569),(279,841829452516177347846678298628),(280,9335083936124767641753),(284,477417298320597017),(288,16040902799),(289,42374274429361093769916421882914193428),(291,11363487112520941248532),(292,14610330271413866733609),(294,1148557008569860269),(298,1148557006153785504),(303,136904567234713),(311,9076843046387410583591),(313,1261030437329993745),(319,13422362689),(325,32040223865872979486744601),(331,262470492037462823644113813510),(333,103064911087296948547690516),(337,1842008533156143110),(338,224307217989731),(339,104465886920854),(343,13134568226422474448932),(344,16643981377),(346,140200686117036),(348,106115691282591),(349,228700096462855),(350,1040435979809554582),(351,32038969469258819814367257),(352,139100905914525),(355,3800358055702337585160),(356,1148555359436914878),(357,16712007863),(358,1040457421158686884),(363,423352110344732680),(364,571974196784168968),(365,31435871780650792790573081),(366,14905446628856040955950),(367,106113543676049),(369,76473302878760408888573976),(371,106115557081245),(373,609136019684333936175377432744),(375,1878058226131181645),(378,98966247964693),(383,671086924160770070),(387,35737819299871),(388,9371986446864738533545),(394,7221164283057729943153543209590852),(395,9408979014204630933664),(399,3383655),(400,50579615432724),(402,98966516727829),(403,140200551833772),(404,9408947485157673500831),(405,1040432131183337631),(414,869295345208918173),(415,1148557006153900192),(416,1026919681288339477),(424,881516076001036457593285656644),(425,108311694327940),(426,109411205955716),(427,9187239742814745591836),(428,15436906723),(436,11953940561512800755716),(437,626472620400485990208270409753),(439,1031430430090764457),(440,125359158239381),(442,12101532526851450544145),(447,1139548156826198109),(451,70126110063690805182537894),(455,1148557008502751404),(459,138555177107582),(464,139101174472878),(467,1837537925454864445),(468,15053020595190753755202),(471,76473781886030755175538710),(473,9298064320797154025604),(474,22951780407),(479,139100905971886),(480,1116978479696379925),(481,1148557005885464757),(487,869299193835159697),(491,9335079428127093751968),(497,9261373516625682489504),(499,6493907013966452818001),(506,869298094457749649),(508,6936846558870360396928066777137156),(509,130307430383788),(512,16711999657),(515,9408839369072419717160),(517,423368604898344982),(519,35737819324445),(525,1148524020469334161),(526,9408830375624443101208),(527,93997893635177293057015828),(533,76471679389621192861393041),(536,27716837426),(545,15301640257),(546,51177427936563469212387987541813526534),(547,2150190453584585897409895756611588),(548,56628540227591),(554,1148544911525994671),(558,136902687924377),(562,11601851327384144534526031304542786851197755113476),(565,1148555360644874430),(567,1139510222534189209),(594,136905171460325),(595,9408884439714182586569),(598,106115355779217),(622,337598492872013224181001381655742219755542),(628,76471494881629913486237764),(639,2064449),(640,74357424264358147099312296),(645,9408979013654204031144),(648,1148539963723473053),(651,136904701452441),(652,67792919959790646357133347830219554820),(656,13503584177088541343790),(657,1139548159443722414),(661,10201079832),(662,3837377684776195489828),(664,7261835529744121302002566739337252),(668,106115355779241),(672,3837386682078570135560),(685,77078245489468283177132086),(689,414361404435537940),(695,1783494729926393914),(700,140204578291884),(704,1148524020133937302),(708,684616416888258584),(715,15944596504596),(727,1769950938648330244),(728,1787965337157812228),(729,267426484283635801780595769380),(730,980486596373007170792585642030),(731,1823994134176776196),(732,1842008532686258180),(733,1878141249326121028),(734,3394345038496005259272),(735,3800452657685006196758),(737,3547445),(740,9335174025162362724533),(742,136905708314793),(746,1148557008703971487),(750,3514649),(751,3547417),(752,136901479964824),(756,16644038776),(757,17047683192),(760,869291496783978649),(762,9187505462337841201176),(766,423372453524684822),(772,3481897),(774,3547433),(775,123322977864099390194040898),(777,32039965665502441481871366),(778,76473708544973502589894751),(779,1819512527466643500),(781,5172640922157994915951917596393629),(782,106394622251631565816987665),(783,626472620400485990210485551157),(787,2531625),(791,2548009),(795,3547447),(798,9187239718621865754648),(799,9187514469537230159896),(800,623990696688986379089479933980),(806,140204712763580),(807,247610980104290664207699984388),(816,3481929),(822,11363649242107861958661),(828,3984965149814021496868),(832,1040435979809628310),(834,31435871654545605177688086),(837,1026940575633997924),(842,138548264091780),(843,1143994578694602878),(844,80273342496880),(846,981897982155882520),(848,3416421),(849,3481957),(852,12101519019901194674201),(854,3481959),(856,74960817064825511073480744),(860,3837337142482669436936),(861,810728206269186100),(863,3481969),(865,227057339220018),(866,881506399244266231986032812052),(868,126034354072493372836585513),(869,1148557009173799084),(872,1148524020133961878),(876,8412530547011919970441),(877,1117012568181407864),(878,9150409303414520447096),(881,1139548159980830924),(888,36835787194388),(907,9334921796642577686697),(908,631425893670432554441829171358),(919,1837526928325197890),(947,3837377681476855341064),(948,9335178530949804883988),(949,423388946198896660),(950,139102919237789),(953,66796988920401885345120297),(954,6896281739058151410905390025973766),(955,1148557008100057247),(956,423355958836772884),(976,1026919679208005684),(986,1491011),(987,1144039658134380649),(998,1026920778719633462),(1003,886458763716739087169086742566),(1010,125357748330601),(1011,564565947324798962360032346260),(1012,136904768561305),(1014,126451958227045),(1016,1116972980930379896),(1018,1148524019664150688),(1041,1072180899449401205105204060198),(1043,9150454357554480742416),(1047,1144034165945630846),(1054,188023401332809),(1056,1035927977974374454),(1058,1387141674270367769),(1060,3383639),(1062,3383607),(1063,18740379517029239962648584),(1065,1261038134381191188),(1066,315282212633387028),(1068,1396149973036736543),(1069,1121522214787014809),(1073,7969862721992052097160),(1076,140204712886460),(1080,1148557007965921461),(1083,51681744683028),(1087,1148518521434792086),(1089,3416405),(1091,8596867351469420511256),(1092,140204713017532),(1093,57429843203460139597349006),(1097,17114800360),(1098,106115489980583),(1101,1031427680909017257),(1103,16711876791),(1104,103366241001619),(1106,1139548159443738805),(1107,1148524019664019609),(1113,1026924081684324520),(1114,1139548159443640477),(1117,3416373),(1120,306273915075067924),(1122,3837377684774584614932),(1125,855784546259771542),(1126,3514709),(1127,139100838273117),(1129,17114800344),(1130,8560158544446727987336),(1131,27716730902),(1132,1139516820409262233),(1133,1148557009711120606),(1142,2793801),(1144,1396149973036736550),(1145,17046683769),(1146,3514711),(1148,89464348029142593159110694),(1149,89464680070542517336350758),(1151,1139511323186667653),(1152,22817447965),(1153,16712007911),(1156,9335097462319832539309),(1158,186923755470921),(1159,98966515687445),(1167,1387138925356941337),(1168,1261038135790534681),(1169,125351372595241),(1172,267426484283635819374929559620),(1177,170427993604115),(1178,22817644612),(1179,186933889433620),(1180,315282213841453078),(1181,414348759582031892),(1183,1148557009711120574),(1184,1396220891536605206),(1185,12214345782),(1188,139649251794984),(1189,12080128052),(1191,136904701681880),(1193,77078245421935184387170482),(1208,9187519006128649724039),(1209,19949305399692064763060228),(1210,8818412966426128416912),(1212,186923755315220),(1213,51683220701204),(1217,3394507171931082620936),(1223,3456759802610970310560007358970267057571020804),(1225,9076667379610442653856),(1227,1139546510713127093),(1231,2064505),(1232,1148524020133937318),(1234,1139516820744831124),(1239,125352446599209),(1242,100066162245655),(1243,869295345141809302),(1247,138548129177641),(1248,1121500773102297223),(1250,1148557009710989502),(1251,1396185707164516383),(1254,138550680207383),(1255,138553767559237),(1256,9335079442970970595496),(1259,252563344724350999821138575364),(1262,122610379243678),(1264,9076667379610442522774),(1265,1117018059497611305),(1272,11437229051169969717255),(1274,138551888052305),(1276,136904767946806),(1281,1639371844329504817),(1283,1148557009912447198),(1291,1261030437799796741),(1292,136905774579814),(1293,106115557138460),(1294,1139516820879220884),(1298,1139516820879220900),(1299,423368603690278932),(1304,13135613061535890161741),(1305,1148556456263868446),(1306,139104999932013),(1309,257506036793989633953746812936),(1311,17046683713),(1313,1603340298196131908),(1315,2080833),(1318,107598235323386769858469924),(1319,8412562074958963245224),(1321,1873549128207302688),(1323,119860593524848),(1324,2064576),(1325,9408965514403348463822),(1328,1040435979809603750),(1332,104465886920727),(1335,76472675504791775905906832),(1337,1026913082138239016),(1339,83019436367892),(1340,227056064118857),(1346,1148524020469334175),(1351,227055459819545),(1352,136904701681847),(1353,16711999717),(1354,1477237857684365380),(1356,11363649242107862130708),(1361,1148557009912316094),(1365,1148539963522293935),(1366,1067459227310989472),(1369,188021186420761),(1370,1261043631469543444),(1373,1783483732930953282),(1375,270245118056046612),(1376,32989040255005),(1378,1031427680908943508),(1380,1139540462862344349),(1384,1148557008569901229),(1386,12101532543344930529348),(1388,15348159470078624301064),(1390,7969862720892540469396),(1391,229265019519026),(1393,1396149973036736537),(1394,1261038134985170961),(1395,140204712624221),(1396,1878068121399910453),(1399,257522055762161382530610438152),(1401,9335097462319832506541),(1402,2150187984958800258232302042628102),(1403,11437445230550093045801),(1409,126451958227017),(1416,188022797033491),(1418,3800484193328966434857),(1420,170980366802975),(1421,423372453524709407),(1423,121506034860054),(1425,1044931881915957285),(1426,11363649245956354228265),(1427,3991977687542609296293890848450006720660520964),(1428,13134550210374361489413),(1430,17613609726801645310645872814238875652),(1433,22951682079),(1434,14647012062338903851012),(1435,13208337187768711503919),(1437,122406174453919455710953476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x286402481450f4d 0x1c2a8854f0f7a 0x1e02033c471007a 0x1e643c181450092) (w 0x1f22024c5510a9a 0x15442a681ed0406 0x51425887aa81bf 0x12dc238804901be)) (q (w 0x1c01e8067096a 0xec3e14049800a 0x10fc3b5403b8f6a 0xa342138093106a) (w 0x150c3d582ed0b92 0x12f401d87c30a9a 0xee05a8551095e 0x12541a2814310a9))) (q (q (w 0x2b8c14f82cf0602 0x99420f80ab0506 0x37a033c09f0192 0x19c3c187c30976) (w 0xec05a85510f6a 0x14003803d0092 0x2b40ef8a26816b 0xbb414680931292)) (q (w 0x150c29f878d0f02 0x5143d240df8a9a 0x3e62a6815a81d7 0x3e4084c2ed1135) (w 0x37e2a180df01d6 0x1e0c3cd81090f75 0x12401d80b501be 0x15442a18005007a)))) (q (q (q (w 0x12c43ec403b800e 0x1f3c25d87d8807b 0xf43e8825f0093 0x153c3e980050e2a) (w 0x1f6205ac0070076 0x153c3e98005097a 0x12075c0070076 0x1c2a787d3007a)) (q (w 0x124c205403d8076 0x10fc06482650006 0x24c00a80ec8007 0xa3c022806100b6) (w 0xc3ce819703d2 0x10fc20686870bbe 0x1f4402483830332 0x3240758785007a))) (q (q (w 0x1f7c3e987b3016a 0x153c2a887b50076 0x12bc00385430a9a 0x12ec4104003800a) (w 0x159440b84110ffe 0x2082003c4af1206 0x125455940158962 0x2ba4318867f053e)) (q (w 0x208201dc0c904ca 0x5401d80df097a 0x205c2af85510f7e 0x1f5400387211206) (w 0x12bc00184f909ee 0x10e42fe4003800a 0x149408588db0602 0x1e2f480059072))))) (q (q (q (q (w 0x5605281790cd9 0x1b6c40d859d0009 0xc43a28433086a 0x4001818704ca) (w 0xee1b389d6800b 0x21a41e484230db5 0x42c29383a11112 0x2b4415a89c5011a)) (q (w 0x126067817a807b 0x16e06881a90815 0x12030c0030bd1 0x83c3b08ac9019e) (w 0x154c15a83231062 0x23641a280611072 0xc43a282f302de 0x440d872704ca))) (q (q (w 0x29ba002c1870006 0xe8405083430846 0xc7422a816b02e6 0x17a441c833f028e) (w 0x1c9c00287c50aae 0x408987951036 0x1a3430e40058006 0x1104067840d1092)) (q (w 0xab40e187f0816b 0x9c405880a901ee 0x1c0c05a87c5143a 0x5ac0b984270ec2) (w 0xf5c4e889970286 0x44c00287ad05da 0xc000881b0e4e 0x10bc3a2400588e2)))) (q (q (q (w 0xf205ac0bd02de 0x2bcc08c403d8aa6 0x204401e85ea817b 0xc000881b000a) (w 0x5bc05789a4800b 0x3ae0b5876081bf 0xd2a076c2650091 0x5205ec345017a)) (q (w 0x56052836703de 0x3de242819d0911 0x110444183f314a5 0x2404217870301f3) (w 0x1d140a181730ec2 0x1c9c10e8255045a 0xf441889e30f2a 0x1403088390006))) (q (q (w 0x2352084c0031036 0xf243ca83fb00c6 0xf4444883113c6 0x12bc2f4883910e2) (w 0x14401872705da 0xc08487ad1036 0x4ce26a8830822f 0x11b456281970059)) (q (w 0x135426387951022 0x20c4016c383095e 0x4243d682ed022e 0x42600280031036) (w 0x45e08c827914c1 0x222209ac59b0211 0x10741d0842305c6 0x2714046810b0a4e)))))) (q (q (q (q (q (w 0x131438e8ad1056a 0x4d439585530e4a 0x4e608480050e3e 0x79a0a2c9af14e5) (w 0x42c0a541498a72 0x52e41a855310d2 0x42c21984350221 0x134c3cc855310d2)) (q (w 0x134c41a41118296 0xd4c07b414b8f32 0x108c0088013001a 0xf2405b89c50216) (w 0x52c2a988691112 0x4e257814508da 0xe84046c5270119 0x4c0a2814b016e))) (q (q (w 0x10241b9813c8027 0x25ec42480bb136a 0x10bc48084410ce6 0x168c3a1875f0146) (w 0x8b43db821d0fca 0x271421180a081ef 0x4f62a980b710d2 0x4f20a7c22d11e6)) (q (w 0x53c07b413d845a 0x154c29384a881ef 0x684031846d100e 0x6ec01381e303ce) (w 0xbc417083a10a72 0x9f4257801301ee 0x53e269881881ef 0x4d407b85a31031)))) (q (q (q (w 0x3de08480050272 0x64c29c81bb03c5 0x4e6236836f032e 0x2714085816b13b9) (w 0x2dc2a98871062e 0x54600981450296 0x5440adc14f0f1d 0x1ec409e87a082a3)) (q (w 0x3f40e0888882c7 0x37c09c87b710e2 0x202207ec4af02c6 0x1ff43d382310fda) (w 0x1e8c03181e682c7 0xb8417685390376 0x5440b180fd05e2 0x12bc07b81350b12))) (q (q (w 0x20d207bc109000a 0x166c3f28725027a 0x135c26887931606 0x35c15e40fd8706) (w 0x99401840d78232 0x1a640bf80d70f86 0x14e401381e300ae 0x6ec39287430f56)) (q (w 0xbb417982e105e2 0x13443c980fd1606 0x1425780f709ae 0x6ec0a440058212) (w 0x15e26988208063 0x202c09e859b1059 0x15c3c88821098a 0x209400088170e42))))) (q (q (q (q (w 0xc206bc0050006 0x15c3c8403180c6 0x35c17882e10062 0x12bc40b87210ffe) (w 0xc00288250002 0xc426888208063 0xc00288250002 0x18243568530800b)) (q (w 0xc613281870c66 0xc0406780eb0689 0x6ac0188af7053e 0x1104205405784ca) (w 0x2dc1a280eb019e 0x994408859d1072 0x1e5439381ab00ae 0x15e41888250226))) (q (q (w 0x42c49f82370425 0x20e418e85550686 0x123c02b87c50bd2 0x3fc1b8839e80af) (w 0x265c1eb89d10082 0x1641388a1d09da 0x5cc44a826081af 0x4641a18345054e)) (q (w 0x1b743f880d70336 0x287451280b10152 0x33c049824281af 0x10dc3b082930846) (w 0xf5c1fd816b042a 0x21a444483c901be 0x9842118aaa81d7 0x3de0b98343086e)))) (q (q (q (w 0x3ac18b8ad1016e 0x20e444488690792 0x37c06b87c50bd2 0x123c08980570f5a) (w 0x15e4018727104a 0x1eb206bc4bd1061 0x1c9c116876101da 0x109c051832081d7)) (q (w 0x20e410e88690e8a 0x8b43b080cf01d6 0x1f12075c7ad0e4e 0x8c43d680eb0c3e) (w 0x1e5441884b11022 0x1c9c002805701ae 0x26d202bc0031006 0x10dc4bd8423036a))) (q (q (w 0x1eac21783c90146 0x11043a1888910d2 0x1d7c2b8821d0462 0x166c4008835101e) (w 0x12cc3928793045a 0x15c00084c10972 0x29dc1534057800a 0x51c36584390476)) (q (w 0x20e415a8ac10f8a 0xe8417882cf0bd2 0x1eb417987450146 0x3ae001805705da) (w 0x25ea076c2f30e85 0x10bc0db8441136a 0x18c11681490ebe 0xb841d088010f26))))))) (q (q (q (q (q (q (w 0x425c84c1095e 0x15c39280ed0146 0x1407580010972 0x12e402b82ed0f56) (w 0x15e00280eb0002 0x2c6a031c43f0169 0x4643b087c5089a 0x2042075c3010572)) (q (w 0x1ae43b3835b091a 0x160c02783f1084e 0x7dc105820f104e 0xd2c41884f101d6) (w 0xe0c2478063068a 0x432031c4c30392 0x110405a40ed8986 0x204205ac16b0ec2))) (q (q (w 0x20e40768345016e 0x20c2031c0b500c6 0x1e5408980ed8976 0x15c002806301fb) (w 0x18e0018727104a 0x11c41af877313a1 0x3da07fc4c30392 0xc5c56880b70792)) (q (w 0x17a441c888910d2 0x37c0e480ff1022 0x1e54076801a81bf 0x1403187ad01be) (w 0xc393882500ae 0x26dc0ea87c480c7 0x15041c880bb0cba 0x209c418804f07e2)))) (q (q (q (w 0x130c1bb80eb0692 0x76c313828281bf 0x209c0d58265009e 0xcfc1a487c5048a) (w 0x204406f8839016e 0x2d405184c3043e 0xe843a280fd0f5a 0xbc417082f305da)) (q (w 0x15c0028063059e 0x18e0018727104a 0x15c03184bf0001 0x2b43b04005800a) (w 0x1b12031c16700af 0x220c3508403119e 0x177c13940b59176 0x5b448087030cf6))) (q (q (w 0x18c3a281230ec2 0x13416c40df813e 0xfd418d87030ec2 0xd1418082bf0f8a) (w 0x27c3f7882501be 0x68c53487c481d7 0x50c47c892101de 0x27c1a18345048a)) (q (w 0xc7457187c481ef 0x176430380f70602 0x278c04f80b50c62 0x20e401e88111062) (w 0xc40d800501d6 0xb5c02284dc81ef 0x27c064843f004a 0x1f1207ec8250226))))) (q (q (q (q (w 0xc07e80ff86d6 0x165c3a24109800a 0x94064810d8c2a 0xf407188110f8a) (w 0x1e5408981091072 0x14073809f01ee 0x96001881b104a 0x3de0a1843f144d)) (q (w 0x426381842b0e89 0x59c13180490ec1 0x28744d2828d0f8a 0x1d82024c0930782) (w 0x2ec06186810636 0x3dc213893b0f8a 0xc1eb89d10286 0x22c15e4135800a))) (q (q (w 0x3dc3e28a1d0056 0x39c001834500c6 0xae402b402b800a 0x136c23689090056) (w 0x1240018005026a 0x206c401800501ce 0x72400180250f5a 0x98c00386da8057)) (q (w 0x24c1e082910eda 0x85451287c50aa6 0xf443883c907f6 0x2fc4eb40079112) (w 0x2acc180804b07a6 0x212415d8aad01e2 0x220c0a186370bbe 0x24ec4bd867b0ce6)))) (q (q (q (w 0x32400380c90806 0xfec10a8a250f8a 0x21c444484270792 0x39c0158839007a) (w 0x1eb440d87ef000a 0x2982003c003004a 0x9c40df87170232 0xfec02288d48057)) (q (w 0xf240a180930b7a 0x222412a80e9084e 0x324030883910e2 0x138c0dc802b0f8a) (w 0x943d680070f2a 0xc40d8803000a 0x1f14131832a800f 0x176445d88450506))) (q (q (w 0x209c026815501ea 0x48c3b082b90692 0xbc4167881b01be 0x1d1448783a105c2) (w 0x1c17687ad05e6 0x232012c0050006 0xae1d082f1056a 0x9c3e281170d61)) (q (w 0x6ec29c80fd0292 0x20e4012879509c6 0xb8417687ad0056 0x200c002800705e2) (w 0x1eb2003c0031036 0x96001800501d6 0x6f2024cae712f5 0x1764139870302da)))))) (q (q (q (q (q (w 0xc7404f8811016a 0x15c286888880af 0x12406187610322 0x12604f81470872) (w 0x1f14005c1ab0015 0x1eb401288390092 0x35c3f78825000a 0x1141cd40258006)) (q (w 0x5fc1b983f703b2 0xa4424f870306b6 0x14ec356807907fe 0x175c302867304c6) (w 0x103446b840b0d06 0x1b6c20b80c90356 0xf0450e876d0f8a 0x109c06b80e70126))) (q (q (w 0x15e43888890792 0x155418e812d007d 0x15c3b5403f84e2 0xfc3e28871084e) (w 0xfea02bc48f0392 0xc8c0b381eb155a 0xf241e084410ec2 0x18e21c88711112)) (q (w 0x24ec2cb815f0211 0x109c22087610646 0x15c03180c910e2 0x72401f87c501ce) (w 0x940308839091e 0x15fa012c0050006 0x109c33f849115be 0x9944bd840d0816)))) (q (q (q (w 0x44c07f809f0192 0x10fc0028003104a 0x20442588830807f 0xfc02bc7ad0372) (w 0x209401287950226 0x3241d7403f8006 0x32404f810d0117 0x38c3e28057011b)) (q (w 0x44c01f88390ae2 0x1407380250f2a 0x1462012c003104a 0x61c46283670b72) (w 0x1a01fc4bd08d2 0x1e0018803004a 0x962cb80c71201 0x243c16787ef104a))) (q (q (w 0x1eb41798745000a 0x1c1d0821b05da 0x3dc3e240578006 0x1d8415c834906d6) (w 0x1448782f10246 0xbb43d682f30e8a 0x2d617080030a72 0x232c0a180bb0ef1)) (q (w 0x22c3e280bf83fe 0x31c046855a818f 0x2d441c8571056a 0xbcc48783a105e2) (w 0xc17687ad000a 0xc00380570f2a 0xd3c1a68876800f 0x53c2cd801280af))))) (q (q (q (q (w 0x426081c904fa 0x31e26987aa816b 0x203c3a180b70221 0x26c2cd815b0296) (w 0x130426984cd0392 0x2f440740d78002 0x8bc2a289330f86 0x74c31b8883114a)) (q (w 0x109c0a1804b008e 0x1de416b86870cfe 0x1334257840d12f6 0x405a80c709a6) (w 0x166c0a5404780ae 0x2ec06487c30da2 0x2d406380d7008e 0x11e00084d30392))) (q (q (w 0x2dc4e24057887e 0x20d440780b58aa6 0x11c21c805702b6 0x130426984cd0392) (w 0x4c0ad40478002 0x11c176859b0027 0x11e00081c90982 0x12bc42081390f99)) (q (w 0x21c458f80e880af 0x1f0c064808b0f56 0x1e4c41a857101c6 0x25a045c5a301ce) (w 0x22242ca810b0792 0x15c42a980b710d2 0x25e3e488410f9a 0x12bc3db8139103d)))) (q (q (q (w 0x11c2cd808a817b 0x19a063c43f0117 0x4c3c084070966 0x43c887870f32) (w 0x31c0458439008e 0x24ea033c005000e 0x1a404f845908c2 0x35e06484390882)) (q (w 0x12cc00280c70116 0x1f3206fc0070002 0x37c075c83501c6 0x40738471098a) (w 0x19c0028007018e 0x20c2cb874281bf 0x12e441a82f50ebe 0x4073844101ae))) (q (q (w 0x19c063808b0872 0x20e00280c9000e 0xa2c48f822515c5 0x1ed406480ab083e) (w 0x20b206bc265052a 0x2d640b880b016a 0xb32034c0d700d1 0x2b8c0bf812b044e)) (q (w 0x1ec43db881f123e 0x2b9c11140d78002 0x1e9c05b82c881eb 0x35c2b880f50f42) (w 0x2d4055841f00d2 0x1406484390002 0xc22034c2950f6a 0x1edc40f834304ae)))))))) (q (q (q (q (q (q (q (w 0x20d205ac09701c6 0x3d63e180d781c6 0xc6440f83091029 0x12e404b80b501c6) (w 0x39c06f808301ea 0x1400380c70002 0x11c40a2406780ce 0x109c0a182fe8107)) (q (w 0x20d4438825501d2 0x131404180eb0192 0x20e00080e708e2 0x12e405b82c902b5) (w 0x1e643c9878d0ae2 0x20d425c80bc816b 0x50c0498562816f 0x9540748057084e))) (q (q (w 0x2d405b80e310e2 0x10e400080e70106 0x11c04580c700ce 0xe1a02bc005000e) (w 0x46405f4067836e 0x22e23887a08107 0x10c42ee88cd00a9 0x1894315884d1092)) (q (w 0x1f3402ac265108a 0x14e403387b50116 0x12bc23884b30026 0x1540e840678002) (w 0x243c14a80c90f6a 0x22e16782ed05e6 0x4e00984b90f25 0x2d63e4802b1081)))) (q (q (q (w 0xa24378882d0155 0x50c0418439028e 0x46446580bb03fe 0x1ec413c812c8107) (w 0x5fc01c80830d76 0x78c0f388cb004e 0x14e405a8119036e 0xe84033808b0026)) (q (w 0xb3c0238001095e 0xbcc48782e105e2 0x1c02b859b05da 0x133c06a4007800a) (w 0xe2c1c488768027 0x9e064800105ae 0x1a8448684270629 0x103201cc35f1106))) (q (q (w 0x19fc07986a908be 0x24c01c85d90cbe 0x324028835f042e 0x11e0cb82108073) (w 0xb601684bb1035 0x9202bc59b00c1 0xbcc1d087450436 0x130c3e28049059e)) (q (w 0x204401e881b0016 0x27c3f788250026 0x2343e2400b8f5a 0xac076881a804b) (w 0x1e54089802501c6 0x209407387ad0016 0x18c2df400b8ae2 0x204401e881b058e))))) (q (q (q (q (w 0x72407380c90072 0x2c176813300a2 0xcfc0048042804b 0x21c41768a1d0da2) (w 0x44c01688308013 0x243e280250f2a 0x209441c800b05da 0x1c00280e70006)) (q (w 0x1a4013400980ae 0x1e4c25f87ab013e 0x426884cb09ae 0x1400380570012) (w 0x2c06b80968017 0x15c3c9800501ce 0x400384d109ae 0x1ed402a400b8012))) (q (q (w 0x2c8a012c09f052a 0x943e18083036e 0xbc417083a10a72 0x1eac04f800b059e) (w 0x132c3c984af000a 0x1c26884d700ae 0x203a002c0090002 0x1e4c00282ed008e)) (q (w 0x135c26884cb095e 0x1c1c180090002 0x410387da8003 0xe2d080018006) (w 0xaba002c03115ed 0x140c3518007896e 0x61c14487690c52 0x113458c89c68013)))) (q (q (q (w 0x9a41338b268017 0x19e2012c2830a76 0x1efa013c4cf030e 0x72c140877504ca) (w 0x197c2e188cd152a 0x120436486a70d4a 0x1ed4267818706be 0x14b429d82808057)) (q (w 0x16e433d872f0b86 0x197c54a81cb0eea 0xd7c01586c909e6 0x2943da84cf030e) (w 0xae26780d50132 0x15fc2818427004d 0xa6a013c5711112 0x20d440a802d8992))) (q (q (w 0x295c016868a8073 0x153c01c88db0a4a 0x137c1c0826e805b 0x201c417854511f6) (w 0x22242be8835102a 0x18342a7802d0a06 0x10e42d0802d8cf6 0x19cc42480010812)) (q (w 0x11fc1e6803a8073 0x132429d826914ae 0x1a8c0c3829b0112 0x110c1a784030cee) (w 0xd452388890a06 0x4016843912f6 0x16842018039091e 0x16a417a402d8002)))))) (q (q (q (q (q (w 0xd428b827e806b 0x145c39240398002 0x61c221403b9002 0x19ec16785c30512) (w 0x401c8403005a 0x1fdc4168076805b 0x206201ec835103e 0x140c23d80070992)) (q (w 0xb4429d803d1112 0x18340c382890112 0x170c12386770d46 0x1dda01ec4030cf6) (w 0x20543dd875908a2 0x285c060803d0d16 0x7cc0b080ad01de 0x100c33d85df0002))) (q (q (w 0x132425b88188087 0x224134803d002a 0x32c38e4015830e 0x10c00a87fb102a) (w 0xf600085a10002 0x127c10d837d0889 0x202422382c1097a 0x99c40587e3101e)) (q (w 0x6140c3853b04d2 0xf416782890506 0x19cc2e1831f048e 0xf600084030cf6) (w 0x4021c5a91031 0x126283898e808f 0x1c943e18411113d 0xc0400240559002)))) (q (q (q (w 0x153452b80550216 0x40238a3f0b52 0x10d4016803d013e 0x422184270866) (w 0xb02002c0010b42 0x291a016c6cb0a4e 0x1d7a01ec57f0ae2 0xec16080ad0baa)) (q (w 0x401e8a470b52 0xb3c032403b800a 0x61c20180150cf6 0x1b0c134803e802b) (w 0x1c2d9869f035a 0x20b412884bd08d2 0x15c441a881f0fee 0x160c2bf85030ace))) (q (q (w 0x10a003c1870002 0xb3c52385710012 0x110c0008015000e 0x401d85a10002) (w 0x4dc0924007800a 0x24fc46d84530276 0x12dc51a806c8013 0x20d440c80550ae2)) (q (w 0xee2d48000802b 0x1c01c809f002a 0x2444454015800a 0x1d642c782410166) (w 0x9941838a5b0012 0x1eec1d583ad0796 0x153444f857b0dc6 0xd0440a84110ae2))))) (q (q (q (q (w 0xd6404980150ff6 0x400280070072 0x1f0a002c0010b42 0x1e17d8835005a) (w 0x132444485030535 0xb3c16a87430e92 0x19ec2e181870512 0x24043a140098886)) (q (w 0x168400080090b52 0x122004c0050002 0xc40d5806d0892 0x227c39f873504ca) (w 0x1d0420884c90a2e 0x5f43a1873b0e7a 0x27c05180a5064a 0x1600080050012))) (q (q (w 0x1e4a004c213127d 0x1600280158076 0x69447d862f11e1 0x19fc040402d860a) (w 0x110408740398c0e 0x1394449403d8872 0x24fa01fc801106a 0x21fc26c845100e6)) (q (w 0x36c1658777065e 0xec01f40498a9a 0x15c430d4005800a 0x143421a857a807f) (w 0x15e2d4879280ab 0x289a002c0030009 0x144a5406182c2 0xb3c01240058002)))) (q (q (q (w 0x101421383610afe 0x220c35682470806 0x1a1c33f86830b86 0x20642618377107a) (w 0x1fac41a857102ee 0x4c000880f1042 0xaa009c0010b52 0x9c1678007052a)) (q (w 0x1e41a8177101e 0x130c08f830115ed 0x12840d68296804b 0xfa405085150832) (w 0xbec233832d0d96 0x1d7c01f81530582 0xff401287c30092 0x1ab4346880f001e))) (q (q (w 0x18dc441812f0cc2 0x1a1c33f86831092 0x20642618377107a 0xbd43a1854d000e) (w 0x28c0008821106a 0x16a404f817d0132 0x203a003c0010026 0xbec01388890a1e)) (q (w 0xcc420783290e86 0x1d7c2a68aa30f86 0x10e40008835007a 0x400385a90882) (w 0x22003c00100ae 0x168400340098216 0xec3d540078002 0x2002c005000e))))))) (q (q (q (q (q (q (w 0x3e00280078562 0x193a009c17d014d 0x5f40294025869a 0xae1a789d6804f) (w 0x14c201ec34f15e9 0xed401b403f830e 0x12617c88a0806f 0x224a029c35f1629)) (q (w 0x18e41a880109be 0x270415680e10669 0x293c34b81f50386 0x9c42a788b30a16) (w 0x19617c804911fe 0x224c34b804112e1 0x23fc024806509b2 0x28fa020c2710a9e))) (q (q (w 0x140008a910a16 0x196213893a8093 0x19e3a180c90b2d 0x2222034c5d5077d) (w 0x1b617c846f00f6 0x712031c03b00c5 0x194291407386aa 0x1de523800080cb)) (q (w 0xd7c02881611305 0x22d4213880f0e4a 0x1f0c033872480f7 0x19e2b8800100f6) (w 0xefc274810100fd 0xdd43af87010baa 0x19dc42486611666 0x1f0c1af84050ce6)))) (q (q (q (w 0x234c491806d101e 0x5dc01d838300ce 0x12400a806300ee 0x934193403b800a) (w 0x4b4280850b0786 0x1dc024c2710aa2 0x2031c03b000a 0x8fc03240679286)) (q (w 0x58421c8a07138a 0x15c42a6800100c2 0x21344a040658192 0x2ad421c85d7138a) (w 0x1ee064800100c2 0x193203fc1210e31 0x113c198869d077e 0x236c49f808188a2))) (q (q (w 0x2ccc05c870b0a2a 0x15343398849063e 0x10bc45a87088107 0x20c2014089884e) (w 0x221c041c5710112 0x224c03380650e3e 0x8841b383f88113 0xc043c683511462)) (q (w 0x220c350884d1092 0x17642eb89c50242 0x21543a68499092a 0x1ec55a84390876) (w 0x40308161029a 0x1c3c06487910ae2 0x1ed4044878f0f06 0xec03180770a9a))))) (q (q (q (q (w 0x104413f4061800a 0x1dc000806111a6 0x196032806680c3 0x1c2c38e80810241) (w 0x1d7a040c54d0106 0x34c1df83310b52 0x33c040889309de 0x153408f83010d0a)) (q (w 0x130c1bb80010706 0x19c03280470356 0x18c030805700ee 0x1600280010076) (w 0x154416581050ac1 0x1600180048077 0x27e42f084eb0f71 0x15e3ff801e808f))) (q (q (w 0x17d422e863f0962 0x18607380010c7a 0x224c403885b0f91 0x1004023806109ce) (w 0x8e2030c005008f 0x1ec2031c2650862 0x6a032c82d0472 0x1e9c2a6807b092a)) (q (w 0x175c03187b10f52 0x40b08ab510aa 0x224c03240638192 0x18e000806309c2) (w 0x201c39580d90ec9 0x12bc275805680cb 0xc1c032835680af 0x1ec41328063081e)))) (q (q (q (w 0x1402b80611126 0x11a030c0030002 0xd5a023c0050006 0x14fc2cb893b06fe) (w 0x11c06481610abe 0x14000805700c2 0x11c3f4872a808f 0x402b8893100e)) (q (w 0x7a023c003000a 0x7a030c4af1486 0x12d400f40639016 0x224c032c82d0366) (w 0x18400280470002 0xd7c4bc86770d46 0x18602380050002 0x224c41a84bb0365))) (q (q (w 0x140238001003e 0x11c449882c808f 0x12bc2738062808f 0x140008061008e) (w 0x19400040058006 0x182401f4047902a 0xa143128629063e 0x160028006807f)) (q (w 0x18633d88230ce5 0x32416d853b1271 0x23ec59d82dc80c7 0x11ec0124065805a) (w 0xa841dc817f03a6 0x3cc1ff84670522 0x98c29d8637018a 0x175c339868d0d3e)))))) (q (q (q (q (q (w 0x103454785fd0d0e 0x206285894280f7 0x94426485bb15b1 0x1c9401180210032) (w 0x406489730e3a 0x1ca00cc2950f6a 0x137c253800d0022 0x2e437e400d8a9a)) (q (w 0x2acc022802b00fa 0x25406280f300f2 0x1c72008c09d02c2 0xf74008871f0172) (w 0x177447a85150482 0x18d446d8a5b0d5a 0xa7421c843d0c66 0x3400483010bfa))) (q (q (w 0xa542a685710706 0x208430b40098002 0xc0c18285a90b6e 0xa543da85fd00b6) (w 0x14942d48a56801b 0x254006843911b6 0x14ac2a68001013a 0x2420a855d09de)) (q (w 0x98c2a482750032 0x85410782190522 0x19341c781f503fa 0x47417c876d1112) (w 0x2042a6827d0126 0x16a43a140098002 0x14ac000400d8136 0x260008009001a)))) (q (q (q (w 0x250c2c280410091 0xec02440118672 0x14008802e8033 0x1d7a008c00f0002) (w 0x1ec21c84410242 0x153452b810b0602 0x22d421380550eda 0xbe444485030ae2)) (q (w 0x86064800102c2 0x213c4a781ab1031 0xe0c0288301082a 0x16a452b80210216) (w 0x2740b080950192 0x1db4000854d0126 0x4295857100aa 0x84006852a8043))) (q (q (w 0x1400480190022 0x2603b800f0002 0x1d2006c2e51165 0x4640789b500d2) (w 0x7ec44482150525 0x16a40084019877e 0x157c257809304fe 0x119a008c0010a9a)) (q (w 0x574217817507ce 0x5c07280130206 0xa84014819f0352 0x18dc346828f0db2) (w 0x1a1c424826304da 0x8cc11e840d0bfa 0x164c21c80110602 0x7d42ea85270e32))))) (q (q (q (q (w 0x1b427789430032 0xce42b8850b001a 0x157c073827d0002 0x234c20880930a9a) (w 0x462a6807e801b 0x42a6811f0085 0x5e13f80008027 0x10a00cc5a91369)) (q (w 0x4c19880190b7e 0x4421c8067002e 0x136417283bf0786 0x12bc208800d031a) (w 0x24c004855f11a6 0x3c0008339000a 0xac400a80770a9a 0xddc03140098002))) (q (q (w 0x1ab43eb400d8356 0x3e34386830c6e 0x117400080350009 0x224c40340058012) (w 0x20d2008c00100ae 0x20b40d9801f0976 0x202a009c0110002 0x12bc00f88170316)) (q (w 0x4c2a688930b9a 0x2400880010802 0x452001c003000a 0xc3d4801b095e) (w 0x291a001c0010012 0x2400080571126 0x4c42d08046800b 0x400480031126)))) (q (q (q (w 0x24a2001c0050706 0x202c1f6837706be 0x13cc27b8821102e 0x12bc27084e7003e) (w 0x400480050006 0x169c0004003800e 0x3444f840018006 0x4fc047811a8007)) (q (w 0x130c00640058282 0x9640b98348800f 0x360668b348013 0x2302008c1a51659) (w 0x2b52009c18506c2 0xdf403140158976 0x7e413040178362 0xb144a9401983ee))) (q (q (w 0xd1410681fb0af2 0x8618e84550692 0x8e1ff88ed0029 0xa60d584690b65) (w 0x24e2015c25905cd 0x1eba017c1ab06ee 0x25d42c940358002 0x5bc3fa85f08077)) (q (w 0xcf401583f48083 0x10e1ae89348057 0x101420183bd0049 0x98411a8004804b) (w 0xc6400440058032 0x662a889e08013 0x4a014c4b70051 0x107c14f4013814a))))))))) (q (q (q (q (q (q (q (w 0x274078404784ca 0x643b140498096 0xddc007883c8033 0x2682007c1ab0986) (w 0x3740108993038e 0x12e4df81dc8043 0x6605d80c30031 0x10e42208a330b29)) (q (w 0x2ec064808680a3 0x15e4cf883680ab 0x1a625780679126 0x11e06481ab008d) (w 0x204a036c59d1075 0x1ac38240739526 0x1d62eb876315ca 0x1a6034806d1065))) (q (q (w 0x170c07881cd123d 0x103420586870bbe 0x1de13280c9013e 0x15c03cc4d900cd) (w 0x1e5c0c3881300f7 0xfb4104853480fb 0xe8c0eb83690022 0xe9c2b7824907fe)) (q (w 0x12945748515056e 0x1fcc4148813054a 0x4632a8883103a 0xc0419188590ec5) (w 0x1943ee816f068a 0x2643a385b10022 0x24041678071014a 0x220c35f8281050a)))) (q (q (q (w 0x1a0c31b860d0b86 0x1fcc41486870cfe 0x99402d806900ae 0x1f43cb80770e52) (w 0x1f72008c81d1076 0xb3c032807f950a 0x19641d87f31052 0x40c122804515dd)) (q (w 0x20ec0328a590082 0xb72020c1650176 0xa04167807f005a 0x59402086071176) (w 0x28c05287470b6e 0x9943f988290126 0x17c025402d9076 0x10441cf8609008a))) (q (q (w 0xd6c4e7862909be 0x11c401688c1050a 0x1e4409404184ca 0x2c441b989cd0082) (w 0x1f40088409081a 0x1e5c02d80770e52 0x2074132829500d2 0xda008c83b00ae)) (q (w 0x1c4016872f121a 0x220c42688490006 0x59403286070c0a 0x28c05280990e8e) (w 0x247c5928a990e52 0x99403487f31052 0x61c2208763087a 0x20ec008807b1026))))) (q (q (q (q (w 0x25e2001c797103a 0x69a01bc90d0c26 0xd9c1b185b9007a 0x183c13280711182) (w 0x21244668039006e 0xc312862b1176 0x10ec03d8813030e 0x167441d8011087a)) (q (w 0x1e5c3f98829103a 0xb2001c7af00d2 0xa7c41480a508ca 0x1ca413281ab0062) (w 0xa7c06489cd007e 0xa5403480311266 0x99422487970356 0x76400e80248023))) (q (q (w 0x213430488cd1266 0xa1431286290c56 0x99422481ab1182 0x2ec56e8a58803b) (w 0x9a012c0570822 0x9e0ec81d704a6 0x18144268025053d 0x29404c8747004e)) (q (w 0x24c037809f0146 0x1a44028011003a 0xc22487970356 0x2aea008c7af04ca) (w 0x220c53c801d8086 0x1f72012c6070c0a 0xb61228251114e 0x27342d8802503ae)))) (q (q (q (w 0x4c394883b019a 0x44003859d005e 0xa5403487f31052 0xc22487970356) (w 0x20ea008c7af04ca 0xb3c55f4013805a 0xb7c1a280930e8e 0xb60b483230206)) (q (w 0xcc030801d001d 0x13c382802d0fba 0x9400981db008a 0x3344e6800d0b6e) (w 0xddc394883b0176 0x20a4003859d005e 0x6ac14a80690fe6 0x3613284490f2e))) (q (q (w 0x15c0c3825f1025 0x6140c0800d100a 0x1bc023400d8f2e 0x440c3800d0e52) (w 0x1e5c3f988290006 0x1902001c8330f5e 0x106a006c427085e 0x5cc41d83cf0252)) (q (w 0x1d9c02787050b3a 0x204c40283ed001a 0x158454984df082a 0x1e5c27f87dd0abe) (w 0x20742a7800300d2 0xe5a008c83300ae 0x1f72009c8330b3a 0x168400588d700ea)))))) (q (q (q (q (q (w 0x1394033883b087e 0x3240d5800300ae 0x443cb8007100a 0xea449985b8800f) (w 0x1a84177884d1652 0x11a40d585d90bae 0x93c0c180288017 0x185c2da85210622)) (q (w 0x16c459b86bd0c8a 0x12742dc85af0b6e 0xc7c04289330542 0x7623481ab109a) (w 0xa8c201845b10a5 0x19cc34f8a310752 0x10ec0058049003a 0x5c0648441087e))) (q (q (w 0x11a40d5806306f6 0x75c2838a028017 0x1adc30b818308f6 0xa842dc85b7166e) (w 0x18dc17786ad0092 0x9ac2eb86050d3e 0x1a1c33f868304da 0x2c206840b11ae)) (q (w 0x5c003881308d2 0x1a43f988290192 0x1e3cb80110356 0x11ec0eb80271405) (w 0xa8459b86170306 0x9ac31b86ad0b6e 0x102c343868304da 0x1fcc41485bf081a)))) (q (q (q (w 0x28c430280070356 0x1e5c34f8b290ce6 0x2e008846900d2 0xd2200bc1831499) (w 0x5c01987dd02d6 0x5e1808829048a 0x218c02984111009 0x60c01987dd001a)) (q (w 0x5c0ed81d7008a 0x1e5c0d580691052 0xc02b80070e52 0x1814008881308d2) (w 0x2bc49b400d8d3e 0x1741d940178126 0x763f3810704ea 0x3400788050822))) (q (q (w 0x2ec06689cd0b6e 0x2ca402b82950fe6 0x11a403487970d3e 0x204c33980170022) (w 0x3600180070e52 0x102c005826d024d 0x2ca40d587f3001a 0x11a403487970d3e)) (q (w 0x55a005c0111026 0x2962006c37d01a2 0x2a434a805910c6 0x104400e84110162) (w 0x29e405d89cd100a 0x1ca414a800b11ae 0x340018057000e 0x1e5c0d5881308d2))))) (q (q (q (q (w 0x1ca2005c0690022 0x2c02b800704be 0xe4403589f4801b 0x1f740b58103008a) (w 0x1974339801709fe 0x34402837714f2 0xa5403480bb139a 0xc00387290022)) (q (w 0x1e5c2df8804801b 0x1ca412f8011001a 0x2e0058057000e 0xd142bb820d0009) (w 0x11ac03588a70a22 0x13fc3ee816b0646 0x110421f87631076 0x1c394800b0872))) (q (q (w 0x82001c0570006 0x227c13886d101f6 0x2402002c5510596 0x1d8c382842f01f2) (w 0x5bc0b581730e8e 0xf8c13040078286 0xd241a2820d0076 0x144206400b863a)) (q (w 0x160433980bb1092 0x15e43a382771202 0x2c004802b095a 0x1c1a48345041a) (w 0x15c2a880050f5e 0xc3e3831d1066 0x56400c893a800b 0x1d1c1928277085e)))) (q (q (q (w 0x2c01584ad079e 0xc7402b85510692 0x1439480030f8e 0x1d1c061818e800f) (w 0x1ca40b681710ec6 0x26c2de40098286 0x137c1758a1b085e 0x1541658271082a)) (q (w 0x15c2a880350ac2 0x2e39480030f8e 0x234c2af81891025 0x2c04f8a3b030e) (w 0x2438289bf009a 0x1439480070286 0x1a43cb8585063a 0x1f1c02b87dd0aa2))) (q (q (w 0x13fc419806d0006 0xc20080568007 0x273c2178022800b 0x153410e85cd0e8e) (w 0x7c3ee859d1076 0x20a422e880507da 0x1e00180570e52 0x1600380051039)) (q (w 0x12ec26380731039 0x14394845d100a 0x1641980570006 0x20744e783ed0029) (w 0x15c27084e71066 0x25e2003c8050006 0x204c402865f1106 0x15c27384eb000e))))))) (q (w 0x4c02b40078006 0x16002809f000e 0xc00280690035 0x11052) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h42 h43 h48 h58 h59 h62 h64 h81 h92 h112 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u44 := (R u48 (R u43 (R u42 Z2224 42) 43) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4110 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1078 21),(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3505⟩,⟨(R u1 Z408 1),(R (R Z1310 u28 28) u58 58),(R Z2567 u58 58),Z3719⟩,⟨Z606,Z1553,(R u101 (R u85 Z2746 85) 101),(R Z3914 u120 120)⟩,⟨Z894,Z1797,(R Z3209 u122 122),Z4017⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4154 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1132 21),(R Z2299 u41 41),Z3559⟩,⟨(R u42 Z477 42),(R (R Z1366 u28 28) u59 59),(R Z2619 u59 59),Z3776⟩,⟨Z695,Z1588,Z2830,Z3934⟩,⟨(R Z934 u81 81),(R u37 Z1873 37),(R u64 (R u48 Z3274 48) 64),Z4037⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1171 85),(R u48 (R u43 Z2389 43) 48),Z3603⟩,⟨(R u43 Z516 43),Z1470,Z2656,Z3830⟩,⟨Z775,(R Z1653 u92 92),(R u121 Z2936 121),Z3955⟩,⟨Z980,(R u37 Z1912 37),Z3337,Z4060⟩⟩,⟨⟨Z186,(R Z1231 u120 120),(R u64 (R u48 Z2445 48) 64),Z3656⟩,⟨Z555,Z1530,Z2682,Z3872⟩,⟨(R u48 Z796 48),(R u42 Z1727 42),(R (R (R Z3101 u92 92) u122 122) u128 128),Z3978⟩,⟨(R Z1036 u92 92),(R u101 Z1998 101),Z3441,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4141,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1085 21),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3512⟩,⟨(R Z429 u41 41),(R (R Z1314 u28 28) u58 58),(R Z2591 u122 122),Z3733⟩,⟨(R Z616 u92 92),Z1560,(R Z2777 u62 62),Z3918⟩,⟨Z899,Z1828,Z3227,Z4021⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4158 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1142 21),(R u48 (R u42 Z2330 42) 48),Z3568⟩,⟨Z488,(R Z1389 u92 92),Z2642,Z3784⟩,⟨Z723,Z1595,(R Z2854 u120 120),(R Z3938 u62 62)⟩,⟨Z944,(R u37 (R Z1888 u5 5) 37),(R u64 (R u48 Z3284 48) 64),Z4044⟩⟩,⟨⟨Z151,Z1189,(R u43 Z2399 43),Z3612⟩,⟨(R u43 Z522 43),(R u85 Z1488 85),Z2660,Z3841⟩,⟨(R u48 Z781 48),(R (R Z1657 u92 92) u128 128),(R u121 Z2943 121),Z3960⟩,⟨Z989,(R u101 Z1939 101),Z3359,Z4064⟩⟩,⟨⟨(R Z326 u5 5),(R u57 Z1245 57),(R u57 Z2490 57),Z3665⟩,⟨Z566,Z1537,Z2689,Z3882⟩,⟨Z808,Z1735,(R u57 Z3117 57),Z3983⟩,⟨(R Z1041 u92 92),(R u48 Z2016 48),Z3458,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4145,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1107 85),Z2269,Z3519⟩,⟨(R u65 Z449 65),(R Z1339 u122 122),Z2598,Z3762⟩,⟨(R Z642 u5 5),Z1577,(R Z2802 u120 120),Z3923⟩,⟨Z920,(R Z1843 u44 44),(R Z3258 u128 128),Z4028⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4162 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),(R u42 Z2347 42),Z3574⟩,⟨Z499,Z1393,Z2648,Z3792⟩,⟨Z749,Z1599,Z2863,Z3943⟩,⟨Z956,(R u101 Z1895 101),Z3321,Z4049⟩⟩,⟨⟨Z161,Z1200,Z2428,Z3635⟩,⟨(R u43 Z532 43),Z1501,Z2664,Z3861⟩,⟨(R u48 Z786 48),(R u37 (R u1 Z1678 1) 37),(R u121 Z3029 121),Z3965⟩,⟨Z995,(R u37 Z1960 37),Z3412,Z4071⟩⟩,⟨⟨Z359,(R u121 Z1265 121),Z2541,Z3696⟩,⟨(R (R Z589 u28 28) u44 44),Z1541,(R Z2698 u120 120),Z3898⟩,⟨Z817,(R Z1763 u106 106),(R u121 Z3132 121),Z3993⟩,⟨(R u21 Z1057 21),Z2030,Z3471,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4150 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1112 85),Z2276,Z3525⟩,⟨(R u42 Z469 42),Z1358,Z2610,Z3769⟩,⟨Z647,Z1584,Z2812,Z3927⟩,⟨Z925,Z1863,(R Z3262 u128 128),Z4033⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4166,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1166 85),Z2382,Z3589⟩,⟨(R Z511 u106 106),(R u21 Z1461 21),Z2652,Z3821⟩,⟨Z763,Z1606,(R u57 Z2925 57),Z3947⟩,⟨Z968,(R u37 Z1906 37),Z3327,Z4053⟩⟩,⟨⟨Z176,Z1216,(R u64 (R u48 Z2438 48) 64),Z3645⟩,⟨Z543,(R Z1524 u62 62),Z2675,Z3866⟩,⟨(R u48 Z790 48),(R u101 (R u65 Z1704 65) 101),Z3052,Z3973⟩,⟨(R Z1013 u28 28),(R u37 Z1972 37),Z3433,(R Z4075 u120 120)⟩⟩,⟨⟨Z375,(R u121 Z1277 121),(R Z2562 u58 58),Z3713⟩,⟨Z595,Z1545,(R u37 (R u21 Z2720 21) 37),Z3905⟩,⟨(R u21 (R u1 Z842 1) 21),(R u43 Z1774 43),(R u121 Z3144 121),(R Z4009 u120 120)⟩,⟨(R u85 Z1066 85),(R (R Z2058 u112 112) u120 120),Z3495,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4111,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1080 21),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3506⟩,⟨(R u1 Z414 1),(R (R Z1311 u28 28) u58 58),Z2580,Z3721⟩,⟨(R Z612 u92 92),Z1554,Z2753,Z3915⟩,⟨Z896,Z1818,(R (R Z3210 u122 122) u128 128),Z4018⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4155 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1133 21),(R u101 Z2304 101),Z3560⟩,⟨(R u42 Z478 42),(R Z1367 u59 59),Z2627,Z3780⟩,⟨Z710,Z1589,Z2832,Z3935⟩,⟨Z936,(R u37 Z1875 37),(R u64 (R u48 Z3281 48) 64),Z4038⟩⟩,⟨⟨(R u65 Z130 65),Z1180,(R u48 Z2392 48),Z3604⟩,⟨(R u43 Z519 43),(R u85 Z1475 85),Z2657,Z3833⟩,⟨Z777,(R (R Z1654 u92 92) u128 128),(R u121 Z2938 121),(R Z3957 u120 120)⟩,⟨Z982,(R u37 Z1913 37),Z3339,(R Z4061 u120 120)⟩⟩,⟨⟨Z187,Z1235,(R u48 Z2450 48),Z3658⟩,⟨(R Z560 u107 107),Z1532,Z2683,Z3875⟩,⟨Z798,(R u42 Z1729 42),(R (R Z3102 u92 92) u122 122),(R Z3979 u62 62)⟩,⟨(R Z1037 u92 92),(R u101 Z2000 101),Z3445,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4142,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),(R (R u43 (R Z2192 u41 41) 43) u44 44),Z3514⟩,⟨(R u65 Z434 65),(R (R Z1336 u92 92) u122 122),(R Z2592 u122 122),Z3756⟩,⟨(R Z617 u92 92),Z1566,(R Z2778 u62 62),Z3919⟩,⟨Z903,Z1834,Z3231,Z4022⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4159 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1143 21),(R u42 Z2336 42),Z3569⟩,⟨Z491,(R Z1390 u92 92),Z2644,Z3786⟩,⟨Z734,Z1596,(R Z2855 u120 120),Z3939⟩,⟨Z945,(R u101 Z1889 101),Z3317,(R Z4046 u120 120)⟩⟩,⟨⟨Z155,Z1194,(R u43 Z2400 43),Z3613⟩,⟨(R u43 Z525 43),(R u85 Z1490 85),Z2661,Z3854⟩,⟨Z782,(R (R Z1658 u92 92) u128 128),(R (R u121 Z2945 121) u122 122),Z3961⟩,⟨Z990,(R u101 Z1941 101),Z3384,Z4065⟩⟩,⟨⟨Z334,(R u57 Z1248 57),Z2511,Z3668⟩,⟨Z567,Z1538,Z2693,Z3885⟩,⟨Z809,Z1750,(R u57 Z3118 57),Z3985⟩,⟨(R u21 Z1044 21),(R u48 Z2022 48),Z3463,(R Z4095 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4146 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1108 85),(R (R (R Z2270 u106 106) u107 107) u112 112),Z3521⟩,⟨Z459,(R (R Z1340 u92 92) u122 122),Z2601,Z3763⟩,⟨(R Z643 u5 5),Z1580,(R Z2803 u120 120),Z3924⟩,⟨Z922,(R Z1844 u44 44),(R Z3259 u128 128),(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4163 u62 62) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1157 85),Z2365,Z3577⟩,⟨Z502,(R u21 Z1449 21),Z2649,Z3810⟩,⟨Z751,Z1600,(R u64 Z2868 64),Z3944⟩,⟨Z957,(R u101 Z1901 101),Z3322,Z4050⟩⟩,⟨⟨Z163,Z1201,(R (R Z2430 u107 107) u112 112),Z3639⟩,⟨Z533,Z1511,Z2665,Z3862⟩,⟨(R u48 Z787 48),(R u101 (R u65 Z1692 65) 101),(R u121 Z3036 121),Z3966⟩,⟨Z999,(R u37 Z1969 37),Z3422,Z4072⟩⟩,⟨⟨Z370,(R u121 Z1268 121),Z2547,Z3707⟩,⟨(R (R Z590 u28 28) u44 44),Z1542,(R u37 (R u21 Z2710 21) 37),Z3901⟩,⟨Z820,Z1765,(R u121 Z3137 121),Z4001⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u48 Z2031 48),Z3488,(R Z4099 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4151,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1129,(R u37 Z2278 37),Z3545⟩,⟨(R u42 Z472 42),(R (R Z1363 u28 28) u59 59),(R Z2615 u59 59),Z3773⟩,⟨(R Z669 u69 69),Z1585,Z2813,Z3928⟩,⟨Z927,Z1866,(R u64 (R u48 Z3270 48) 64),Z4034⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4167 u62 62),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),(R u48 (R u43 Z2383 43) 48),Z3598⟩,⟨Z512,(R u21 Z1462 21),Z2653,Z3823⟩,⟨Z766,Z1609,(R u57 Z2927 57),Z3949⟩,⟨Z969,(R u37 Z1907 37),Z3328,Z4057⟩⟩,⟨⟨Z177,Z1219,(R u48 Z2439 48),Z3651⟩,⟨Z544,(R Z1526 u62 62),Z2676,Z3868⟩,⟨(R u48 Z792 48),Z1712,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3974⟩,⟨(R Z1014 u28 28),Z1983,Z3436,Z4076⟩⟩,⟨⟨Z377,(R Z1282 u81 81),(R Z2563 u58 58),Z3715⟩,⟨Z598,Z1546,(R u101 (R u85 Z2736 85) 101),Z3906⟩,⟨(R u21 (R u1 Z847 1) 21),(R u43 Z1782 43),(R (R Z3205 u122 122) u128 128),Z4011⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2112 u106 106) u107 107),Z3498,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4112 u62 62),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1081 21),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3508⟩,⟨(R u1 Z417 1),(R (R Z1312 u28 28) u58 58),(R Z2588 u122 122),Z3722⟩,⟨(R Z614 u92 92),Z1558,Z2765,(R Z3916 u62 62)⟩,⟨Z897,Z1819,Z3211,Z4019⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4156,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1140 21),(R u101 Z2307 101),Z3563⟩,⟨(R u42 Z479 42),Z1384,Z2630,Z3782⟩,⟨Z719,Z1591,Z2849,(R Z3936 u120 120)⟩,⟨Z941,(R u37 Z1876 37),(R u64 Z3282 64),Z4042⟩⟩,⟨⟨Z141,Z1182,(R u43 Z2394 43),Z3608⟩,⟨Z520,(R u85 Z1478 85),Z2658,Z3835⟩,⟨Z778,(R (R Z1655 u92 92) u128 128),(R u121 Z2939 121),Z3958⟩,⟨(R Z983 u81 81),(R u101 Z1936 101),Z3341,Z4062⟩⟩,⟨⟨Z261,(R u57 Z1239 57),(R u64 (R u48 Z2451 48) 64),Z3661⟩,⟨(R Z564 u107 107),Z1533,Z2687,Z3880⟩,⟨Z804,(R u42 Z1730 42),(R (R (R Z3104 u92 92) u122 122) u128 128),Z3980⟩,⟨(R Z1039 u92 92),Z2009,Z3446,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4143,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1104 85),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3515⟩,⟨(R u65 Z441 65),(R (R Z1337 u92 92) u122 122),(R Z2593 u122 122),Z3758⟩,⟨Z622,Z1571,Z2796,Z3920⟩,⟨Z906,(R Z1839 u44 44),(R Z3237 u59 59),Z4026⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4160,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1144 21),(R u48 (R u42 Z2340 42) 48),Z3570⟩,⟨Z496,(R Z1391 u92 92),Z2646,Z3789⟩,⟨Z747,Z1597,(R Z2856 u120 120),Z3940⟩,⟨Z946,(R u101 Z1891 101),Z3318,Z4047⟩⟩,⟨⟨Z158,Z1195,(R u43 Z2401 43),Z3620⟩,⟨(R u43 Z528 43),Z1496,Z2662,Z3858⟩,⟨Z783,(R u37 (R u1 Z1666 1) 37),(R u121 Z3026 121),Z3963⟩,⟨Z992,Z1958,Z3399,Z4066⟩⟩,⟨⟨(R Z347 u69 69),(R u57 Z1251 57),(R u121 Z2516 121),Z3670⟩,⟨(R Z587 u44 44),Z1539,(R Z2695 u120 120),Z3895⟩,⟨Z811,Z1754,(R u57 Z3124 57),Z3987⟩,⟨(R u21 Z1046 21),(R u48 Z2028 48),Z3465,(R Z4096 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4147,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1109 85),(R (R (R Z2271 u106 106) u107 107) u112 112),Z3522⟩,⟨(R u42 Z463 42),Z1341,Z2604,Z3765⟩,⟨(R Z644 u5 5),Z1582,Z2806,Z3925⟩,⟨Z923,Z1854,(R Z3260 u128 128),Z4031⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4164 u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1158 85),Z2375,Z3578⟩,⟨(R Z507 u106 106),(R u21 Z1452 21),Z2650,Z3813⟩,⟨Z757,Z1603,Z2882,Z3945⟩,⟨Z962,(R u101 (R Z1904 u69 69) 101),Z3323,Z4051⟩⟩,⟨⟨Z164,Z1206,(R (R Z2431 u107 107) u112 112),Z3641⟩,⟨Z539,Z1512,Z2666,Z3863⟩,⟨Z788,(R u101 (R u65 Z1698 65) 101),(R u121 Z3038 121),Z3967⟩,⟨(R Z1010 u28 28),(R u37 Z1970 37),Z3424,Z4073⟩⟩,⟨⟨Z372,(R u121 Z1271 121),Z2551,Z3708⟩,⟨(R (R Z591 u28 28) u44 44),Z1543,(R u37 (R u21 Z2716 21) 37),Z3902⟩,⟨(R Z827 u112 112),(R u43 Z1770 43),(R u121 Z3138 121),Z4003⟩,⟨(R u85 Z1060 85),Z2034,Z3489,(R Z4100 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4152 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),(R u37 Z2284 37),Z3546⟩,⟨(R u42 Z474 42),(R (R Z1364 u28 28) u59 59),(R Z2616 u59 59),Z3774⟩,⟨Z671,Z1586,Z2823,Z3932⟩,⟨(R Z930 u81 81),Z1867,(R u64 (R u48 Z3272 48) 64),Z4035⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1169 85),(R u48 (R u43 Z2387 43) 48),Z3601⟩,⟨Z513,(R u21 Z1464 21),Z2654,Z3825⟩,⟨Z771,(R u64 Z1626 64),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3953⟩,⟨Z970,(R u37 Z1910 37),Z3331,Z4058⟩⟩,⟨⟨Z182,Z1222,(R u64 (R u48 Z2443 48) 64),Z3652⟩,⟨Z546,Z1527,Z2677,Z3869⟩,⟨(R u48 Z793 48),(R u42 Z1723 42),(R (R Z3099 u122 122) u128 128),Z3975⟩,⟨(R Z1015 u28 28),(R u101 Z1987 101),Z3437,(R Z4077 u62 62)⟩⟩,⟨⟨Z402,Z1288,(R Z2565 u58 58),Z3716⟩,⟨Z602,Z1547,(R u101 (R u85 Z2742 85) 101),Z3910⟩,⟨(R u21 (R u1 Z849 1) 21),(R u43 Z1785 43),(R (R Z3206 u122 122) u128 128),(R Z4013 u62 62)⟩,⟨Z1076,(R u42 Z2135 42),Z3500,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4113,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1082 21),(R u43 Z2188 43),Z3509⟩,⟨(R u1 Z420 1),(R Z1313 u58 58),(R Z2589 u122 122),Z3724⟩,⟨(R Z615 u92 92),Z1559,Z2766,Z3917⟩,⟨Z898,Z1822,(R u64 Z3220 64),Z4020⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4157,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1141 21),Z2329,Z3564⟩,⟨Z480,(R Z1388 u92 92),Z2641,Z3783⟩,⟨Z720,Z1592,Z2850,Z3937⟩,⟨Z943,(R u37 Z1879 37),(R u64 (R u48 Z3283 48) 64),Z4043⟩⟩,⟨⟨Z149,Z1188,(R u43 Z2395 43),Z3610⟩,⟨(R u43 Z521 43),(R u85 Z1484 85),Z2659,Z3840⟩,⟨Z779,(R Z1656 u128 128),(R u121 Z2941 121),(R Z3959 u62 62)⟩,⟨(R Z985 u81 81),(R u101 Z1937 101),Z3351,(R Z4063 u62 62)⟩⟩,⟨⟨(R Z321 u5 5),(R u57 Z1242 57),(R u48 (R Z2457 u44 44) 48),Z3663⟩,⟨Z565,Z1536,Z2688,Z3881⟩,⟨Z806,(R u42 Z1732 42),Z3105,Z3981⟩,⟨(R Z1040 u92 92),Z2011,Z3449,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4144 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3517⟩,⟨(R u65 Z443 65),(R (R Z1338 u92 92) u122 122),Z2594,Z3759⟩,⟨(R Z640 u5 5),Z1572,Z2797,Z3922⟩,⟨Z908,(R Z1842 u44 44),Z3257,Z4027⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4161,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1145 21),(R u48 (R u42 Z2342 42) 48),Z3572⟩,⟨Z497,(R Z1392 u92 92),Z2647,Z3791⟩,⟨Z748,Z1598,Z2862,Z3941⟩,⟨Z954,(R u101 Z1892 101),Z3319,(R Z4048 u62 62)⟩⟩,⟨⟨Z160,Z1197,Z2424,Z3632⟩,⟨(R u43 Z531 43),Z1500,Z2663,Z3859⟩,⟨(R u48 Z784 48),(R u37 (R u1 Z1672 1) 37),(R u121 Z3027 121),Z3964⟩,⟨Z993,(R u37 Z1959 37),Z3408,Z4067⟩⟩,⟨⟨Z353,Z1256,(R Z2537 u81 81),Z3684⟩,⟨(R (R Z588 u28 28) u44 44),Z1540,(R Z2696 u120 120),Z3896⟩,⟨Z815,(R Z1760 u106 106),(R Z3129 u62 62),Z3990⟩,⟨(R u21 Z1050 21),(R u48 Z2029 48),Z3467,Z4097⟩⟩⟩,⟨⟨⟨⟨Z35,Z4148,Z35,Z35⟩,(R u85 Z1111 85),(R (R (R Z2272 u106 106) u107 107) u112 112),Z3524⟩,⟨(R u42 Z466 42),Z1355,Z2607,Z3767⟩,⟨Z645,Z1583,Z2811,Z3926⟩,⟨Z924,Z1859,(R Z3261 u128 128),(R Z4032 u62 62)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4165 u62 62),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1159 85),(R (R Z2377 u106 106) u112 112),Z3579⟩,⟨(R Z508 u106 106),(R u21 Z1456 21),Z2651,Z3817⟩,⟨Z760,Z1605,(R u57 Z2923 57),Z3946⟩,⟨Z967,Z1905,Z3325,Z4052⟩⟩,⟨⟨Z175,Z1213,(R (R Z2433 u107 107) u112 112),Z3644⟩,⟨Z541,Z1517,Z2667,Z3864⟩,⟨Z789,(R u101 (R u65 Z1703 65) 101),(R u121 Z3040 121),Z3969⟩,⟨(R Z1011 u28 28),(R u37 Z1971 37),Z3432,Z4074⟩⟩,⟨⟨Z374,(R u121 Z1274 121),Z2557,Z3712⟩,⟨Z592,Z1544,(R u37 (R u21 Z2719 21) 37),Z3903⟩,⟨(R u21 (R u1 Z836 1) 21),(R u43 Z1773 43),(R u121 Z3143 121),Z4006⟩,⟨(R u85 Z1062 85),Z2044,Z3491,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4153,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1131 21),(R u37 Z2296 37),Z3547⟩,⟨(R u42 Z475 42),(R (R Z1365 u28 28) u59 59),(R Z2618 u59 59),Z3775⟩,⟨Z678,Z1587,Z2829,Z3933⟩,⟨(R Z932 u81 81),Z1868,(R u64 Z3273 64),Z4036⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1170 85),(R u48 (R u43 Z2388 43) 48),Z3602⟩,⟨Z515,(R u21 Z1467 21),Z2655,Z3829⟩,⟨Z774,Z1634,(R u121 Z2935 121),Z3954⟩,⟨Z971,(R u37 Z1911 37),Z3335,Z4059⟩⟩,⟨⟨Z185,Z1225,(R u48 Z2444 48),Z3653⟩,⟨Z550,Z1529,Z2681,Z3871⟩,⟨(R u48 Z795 48),(R u42 Z1726 42),(R (R (R Z3100 u92 92) u122 122) u128 128),(R Z3977 u120 120)⟩,⟨Z1019,(R u101 Z1996 101),Z3439,Z4078⟩⟩,⟨⟨Z405,Z1296,(R Z2566 u58 58),Z3718⟩,⟨Z604,Z1550,(R u101 (R u85 Z2745 85) 101),Z3911⟩,⟨Z883,Z1788,(R (R Z3207 u122 122) u128 128),Z4015⟩,⟨(R u21 Z1077 21),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3501,Z4108⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
