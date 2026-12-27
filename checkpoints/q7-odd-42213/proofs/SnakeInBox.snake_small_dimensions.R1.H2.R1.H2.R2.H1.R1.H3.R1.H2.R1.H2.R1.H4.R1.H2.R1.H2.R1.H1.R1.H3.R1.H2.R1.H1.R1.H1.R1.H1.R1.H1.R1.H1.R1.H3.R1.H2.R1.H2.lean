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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10201096216) (lf 155653) (lf 155653)) (lf 56628540137479) (lf 127007083520135) (lf 130857723297968)) (node (node (lf 92919001391241) (lf 100067638165556) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 7449731143) (lf 3162371)) (node (node (lf 3691192343) (lf 16644923512) (lf 3691192343) (lf 3691192343)) (lf 103915996881045) (lf 778271) (lf 3277107)) (node (lf 8191075032088930599054) (lf 69823216672815) (lf 66527500738601) (lf 3342691))) (node (node (node (lf 2483200005) (lf 10469531676) (lf 2483200005) (lf 2483200005)) (lf 22542605918217) (lf 12101532530700077023240) (lf 1126035161941164210)) (node (node (lf 1187857) (lf 125356540198966) (lf 1187857) (lf 1187857)) (lf 11745419407) (lf 12396576851988690042896) (lf 3178761)) (node (lf 1253401) (lf 855784546461073558) (lf 761889) (lf 3326269)) (node (lf 4362346525) (lf 140200551833775) (lf 136904835899593) (lf 3211631))) (node (node (node (lf 2617434119) (lf 125354929586206) (lf 2617434119) (lf 2617434119)) (lf 1044931881915957384) (lf 745551) (lf 8523833435)) (node (node (lf 10134659219) (lf 139650862661696) (lf 10134659219) (lf 10134659219)) (lf 12953460911) (lf 188022797156374) (lf 3244315)) (node (lf 972861642219094152) (lf 9224227824150620029082) (lf 130307497435301) (lf 3408201)) (node (lf 303139) (lf 106115624304800) (lf 1941613) (lf 3187075))) (node (node (node (lf 22541129293829) (lf 16643981347) (lf 22541129293829) (lf 22541129293829)) (lf 4094042157) (lf 7315497029) (lf 2089087)) (node (node (lf 86321931657363) (lf 15772221512) (lf 86321931657363) (lf 86321931657363)) (lf 3959873587) (lf 14967070931) (lf 3227943)) (node (lf 85837127663781805736280084) (lf 139101174472885) (lf 128108608413863) (lf 3539285)) (node (lf 125905692598437) (lf 5167947781) (lf 16040911055) (lf 100065222246416)))) (node (node (node (node (lf 1204357) (lf 126454038577176) (lf 1204357) (lf 1204357)) (lf 96218610196615) (lf 44535120453701) (lf 1007715)) (node (node (lf 15944059559941) (lf 109963242962996) (lf 15944059559941) (lf 15944059559941)) (lf 7449485359) (lf 14966989007) (lf 3252619)) (node (node (lf 3691175943) (lf 17047576702) (lf 3691175943) (lf 3691175943)) (lf 846776247694688404) (lf 8523604047) (lf 3473717)) (node (lf 18144022470681) (lf 106115691405471) (lf 136904835916005) (lf 3506533))) (node (node (node (lf 10000343173) (lf 10469859356) (lf 10000343173) (lf 10000343173)) (lf 10920940888539839889416) (lf 119311039013061) (lf 17114783975)) (node (node (lf 44533509398537) (lf 136351656640566) (lf 44533509398537) (lf 44533509398537)) (lf 16040452239) (lf 14027432081) (lf 3522833)) (node (lf 1261025489527685140) (lf 1107989974220062870) (lf 106993846205060452603936802) (lf 3350935)) (node (lf 87045020344130017658339344) (lf 9371810785588751483038) (lf 16712016041) (lf 3482023))) (node (node (node (lf 10134560903) (lf 136350046027806) (lf 10134560903) (lf 10134560903)) (lf 483375) (lf 1695949) (lf 17114833147)) (node (node (lf 1220629) (lf 15302418532) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 16644776136) (lf 3522845)) (node (lf 17044376608787) (lf 35738221977629) (lf 1062975421309026468) (lf 3195211)) (node (lf 1351717) (lf 565315) (lf 15906676909) (lf 3342715))) (node (node (node (lf 40134926016521) (lf 100066832859176) (lf 40134926016521) (lf 40134926016521)) (lf 7315234853) (lf 14832771277) (lf 69826438225983)) (node (node (lf 99516339658901) (lf 126459138850916) (lf 99516339658901) (lf 99516339658901)) (lf 12550840499) (lf 761947) (lf 3457321)) (node (lf 121506840682645) (lf 103915996946589) (lf 8781695141208057757862) (lf 3473751)) (node (lf 125906229502117) (lf 112713432342661) (lf 16040714415) (lf 125353990062096)))) (node (node (node (node (lf 1597587) (lf 16912678936) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 44535120453641) (lf 2056439)) (node (node (lf 918828891648401540) (lf 15772057652) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243471) (lf 16040845519) (lf 3350935)) (node (lf 87421443301511) (lf 34638307581975) (lf 140202699514015) (lf 3408183)) (node (lf 35736342749209) (lf 140200686117047) (lf 15638257865) (lf 3424615))) (node (node (node (lf 13221601413) (lf 10603487262) (lf 13221601413) (lf 13221601413)) (lf 97318121824393) (lf 8560262142083443769540) (lf 25233924200)) (node (node (lf 82209907429036952849072140) (lf 13087801408) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 26941189333009) (lf 6241689621) (lf 3162391)) (node (lf 88520954929301) (lf 8254890043) (lf 59930162520133) (lf 3178821)) (node (lf 106113677910169) (lf 4362592317) (lf 893035) (lf 3539315))) (node (node (node (lf 11208417415) (lf 12080021539) (lf 11208417415) (lf 11208417415)) (lf 1532077) (lf 1925339) (lf 17114816699)) (node (node (lf 29139004497941) (lf 16644595832) (lf 29139004497941) (lf 29139004497941)) (lf 12953460905) (lf 6376104027) (lf 3244321)) (node (lf 10404369013426501156891) (lf 106115557187765) (lf 61029942616103) (lf 3342667)) (node (lf 55528894308389) (lf 1630403) (lf 139104127590605) (lf 3408255))) (node (node (node (lf 79791760605869319544422404) (lf 109962437656616) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 11879686285) (lf 13758931085) (lf 1148555360443547838)) (node (node (lf 810733704834072708) (lf 16913301604) (lf 810733704834072708) (lf 810733704834072708)) (lf 12550824083) (lf 6241755165) (lf 3195179)) (node (lf 8117414157133615939732) (lf 7084401006900703232156) (lf 1908841) (lf 3318163)) (node (lf 1026919682631049348) (lf 1630279) (lf 9372022478413690945710) (lf 139647641436176)))) (node (node (node (node (lf 1409359877) (lf 92369446043676) (lf 1409359877) (lf 1409359877)) (lf 1035923583082487942) (lf 57729796874249) (lf 2056419)) (node (node (lf 9961593105864873598982) (lf 105565330604086) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12819243183) (lf 5436465225) (lf 3522821)) (node (lf 100615985488007) (lf 1396149973036613654) (lf 6376103969) (lf 3359035)) (node (lf 18143888220177) (lf 105015911309471) (lf 128108608430249) (lf 3178861))) (node (node (node (lf 1105927) (lf 105563719991326) (lf 1105927) (lf 1105927)) (lf 792726454291169416) (lf 8560262142083443769480) (lf 16712122584)) (node (node (lf 3422724115) (lf 12885778496) (lf 3422724115) (lf 3422724115)) (lf 11215908654132681342992) (lf 22817570836) (lf 3473689)) (node (lf 119307817394325) (lf 8254873627) (lf 13134568226422340206628) (lf 3211591)) (node (lf 106113677893777) (lf 11806208975238779502624) (lf 1941739) (lf 3449251))) (node (node (node (lf 1122313) (lf 13422362659) (lf 1122313) (lf 1122313)) (lf 1925307) (lf 6241787981) (lf 139105000063164)) (node (node (lf 1946329093) (lf 17047249022) (lf 1946329093) (lf 1946329093)) (lf 1466419) (lf 8255135771) (lf 3309861)) (node (lf 102815008792731) (lf 139100906021045) (lf 13208364209916567371846) (lf 3391829)) (node (lf 88255274378863047984037892) (lf 5167980613) (lf 69826438291535) (lf 85771570872336))) (node (node (node (lf 92918464454789) (lf 15771959336) (lf 92918464454789) (lf 92918464454789)) (lf 15906218149) (lf 5436465223) (lf 1040505)) (node (node (lf 1677910035) (lf 136354877866086) (lf 1677910035) (lf 1677910035)) (lf 1387141674136125460) (lf 1826911) (lf 3326251)) (node (lf 86441664369572614550798350) (lf 35738356211759) (lf 66527500755017) (lf 3514795)) (node (lf 30239321546759) (lf 6912860231) (lf 16040927409) (lf 92369177608216))))) (node (node (node (node (node (lf 155655) (lf 13087473688) (lf 155655) (lf 155655)) (lf 88858040197222780681601030) (lf 927851487757353094) (lf 130857723101360)) (node (node (lf 110511187435657) (lf 105565196386356) (lf 110511187435657) (lf 110511187435657)) (lf 3288719399) (lf 5302181903) (lf 3187075)) (node (node (lf 2080563219) (lf 2064491) (lf 2080563219) (lf 2080563219)) (lf 103366241173668) (lf 8523603999) (lf 3309875)) (node (lf 8191210140627843104918) (lf 69823216672799) (lf 57731139051561) (lf 3375461))) (node (node (node (lf 4630683653) (lf 109961632350236) (lf 4630683653) (lf 4630683653)) (lf 57727112241189) (lf 12101532530700077006856) (lf 17114800375)) (node (node (lf 44531361898505) (lf 126456051843126) (lf 44531361898505) (lf 44531361898505)) (lf 16040452263) (lf 14027448521) (lf 3326217)) (node (lf 18143619768341) (lf 1107989974220161190) (lf 1585318752055590944) (lf 3211583)) (node (lf 35736342700049) (lf 140200551833759) (lf 136904835899561) (lf 3244399))) (node (node (node (lf 4764917767) (lf 126454441230366) (lf 4764917767) (lf 4764917767)) (lf 1044931881915941000) (lf 876623) (lf 8523833403)) (node (node (lf 14161191059) (lf 13422362691) (lf 14161191059) (lf 14161191059)) (lf 11879702673) (lf 22952001558) (lf 3277083)) (node (lf 972865490711134344) (lf 1548349) (lf 1062977070778040516) (lf 3457353)) (node (lf 319523) (lf 869299194305052832) (lf 1639370194860736556) (lf 3219847))) (node (node (node (lf 22541666164741) (lf 2064419) (lf 22541666164741) (lf 22541666164741)) (lf 7315267629) (lf 5167947789) (lf 8523833455)) (node (node (lf 99516071190675) (lf 136352864600136) (lf 99516071190675) (lf 99516071190675)) (lf 3691405331) (lf 14967070875) (lf 3326247)) (node (lf 85837127663781805736280076) (lf 106115557073053) (lf 131407143297191) (lf 3359063)) (node (lf 99517145063557) (lf 6778560517) (lf 16040911023) (lf 105562780467216)))) (node (node (node (node (lf 1597573) (lf 10201423896) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 57729259987013) (lf 1007667)) (node (node (lf 24740957921293) (lf 125356405981236) (lf 24740957921293) (lf 24740957921293)) (lf 4228243495) (lf 16040730831) (lf 3260675)) (node (node (lf 84022336846697872777953286) (lf 16913465464) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103366241058964) (lf 6375989279) (lf 3506485)) (node (lf 18144022470673) (lf 140200686117051) (lf 128108608659657) (lf 3539301))) (node (node (node (lf 11074084997) (lf 136349911810076) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929608) (lf 114912455598217) (lf 17114783927)) (node (node (lf 82208726765350394861289480) (lf 16912924726) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 8781505959783715618958) (lf 14027399313) (lf 3490067)) (node (lf 1261021641035644936) (lf 9076653868811560468630) (lf 15504023779) (lf 3375425)) (node (lf 88521357631641) (lf 9371806279240076607646) (lf 15638012073) (lf 3359091))) (node (node (node (lf 11208302727) (lf 16912728094) (lf 11208302727) (lf 11208302727)) (lf 876603) (lf 1925325) (lf 16980599003)) (node (node (lf 1677893651) (lf 15435874371) (lf 1677893651) (lf 1677893651)) (lf 12953460909) (lf 14564262040) (lf 3440927)) (node (lf 32437673631771) (lf 33538661785629) (lf 1062977070777794724) (lf 3244363)) (node (lf 29140078370853) (lf 581699) (lf 16980484301) (lf 3416479))) (node (node (node (lf 40134926082057) (lf 105564391079976) (lf 40134926082057) (lf 40134926082057)) (lf 7315365933) (lf 15906513101) (lf 14093884496544365527102)) (node (node (lf 99516071190661) (lf 15301697636) (lf 99516071190661) (lf 99516071190661)) (lf 12148170899) (lf 6241869853) (lf 3506473)) (node (lf 121508719730837) (lf 139100905971885) (lf 9076843046387410583718) (lf 3490135)) (node (lf 125906229436549) (lf 125907571875973) (lf 140203773452495) (lf 15771762704)))) (node (node (node (node (lf 106662426886276) (lf 139648178307096) (lf 106662426886276) (lf 106662426886276)) (lf 127005875364007) (lf 57729259986953) (lf 2023651)) (node (node (lf 1171471) (lf 136351522422836) (lf 1171471) (lf 1171471)) (lf 7449600047) (lf 14966972559) (lf 3416479)) (node (lf 100615985504407) (lf 1396149973036711974) (lf 122610177917086) (lf 3473719)) (node (lf 2214846489) (lf 106115691307167) (lf 15638257833) (lf 3457383))) (node (node (node (lf 11074183301) (lf 92369580261406) (lf 11074183301) (lf 11074183301)) (lf 128104984289447) (lf 7969930299079227113608) (lf 136905775456473)) (node (node (lf 7674638256168252850312) (lf 109964048269376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605737) (lf 22817767492) (lf 3211543)) (node (lf 119307280507029) (lf 4228341787) (lf 55531981545509) (lf 3227973)) (node (lf 106113677910161) (lf 4362592305) (lf 909419) (lf 3252619))) (node (node (node (lf 13355901063) (lf 12214255651) (lf 13355901063) (lf 13355901063)) (lf 1925293) (lf 1053962173398220994) (lf 139105067049149)) (node (node (lf 1946361877) (lf 2064451) (lf 1946361877) (lf 1946361877)) (lf 11879653521) (lf 8255152219) (lf 3178789)) (node (lf 10404369013426366930962) (lf 106115557187741) (lf 57731273252903) (lf 3178833)) (node (lf 55528088969221) (lf 1728707) (lf 139104127590573) (lf 3441023))) (node (node (node (lf 92919001325703) (lf 125355600674856) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 15906611405) (lf 1148555359906676926)) (node (node (lf 1237015) (lf 139653278580836) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 139103053766813) (lf 3244331)) (node (lf 8117414157133615890572) (lf 9298010295745849426076) (lf 66527500755045) (lf 3375457)) (node (lf 1368103) (lf 5302198343) (lf 16040960233) (lf 85772107743256)))) (node (node (node (node (lf 2483101701) (lf 98966515908636) (lf 2483101701) (lf 2483101701)) (lf 1035927981531652230) (lf 12101532530700077023300) (lf 2056371)) (node (node (lf 96217938927759) (lf 12214362166) (lf 96217938927759) (lf 96217938927759)) (lf 11879702671) (lf 5436448841) (lf 3547567)) (node (lf 711652314142883974) (lf 11437260579116744491030) (lf 778321) (lf 3178813)) (node (lf 35736342732825) (lf 140200551866551) (lf 16712016101) (lf 3244397))) (node (node (node (lf 1543577607) (lf 10603749406) (lf 1543577607) (lf 1543577607)) (lf 1044931881915957412) (lf 8560262142083443753096) (lf 136905708339416)) (node (node (lf 1812127763) (lf 15772155968) (lf 1812127763) (lf 1812127763)) (lf 106114751783081) (lf 186923151294484) (lf 3490073)) (node (lf 720660063086346376) (lf 94905178124558541550665754) (lf 13134550210374361710628) (lf 3227975)) (node (lf 106113677861009) (lf 106115691421873) (lf 1958123) (lf 3473785))) (node (node (node (lf 22541129293831) (lf 15301640227) (lf 22541129293831) (lf 22541129293831)) (lf 128655344124076) (lf 7315529805) (lf 139104999932092)) (node (node (lf 3557007381) (lf 125357748158536) (lf 3557007381) (lf 3557007381)) (lf 3691421747) (lf 12765696389844770185242) (lf 3326245)) (node (lf 120407194837147) (lf 139100906021021) (lf 13208364209916567371814) (lf 3424597)) (node (lf 88255274414894044026257412) (lf 6778593349) (lf 13503516619794991923246) (lf 86871082516496))) (node (node (node (lf 92919001325701) (lf 136350717116456) (lf 92919001325701) (lf 92919001325701)) (lf 12684992653) (lf 6376005711) (lf 8523817025)) (node (node (lf 30238650343447) (lf 16913317990) (lf 30238650343447) (lf 30238650343447)) (lf 1387137825643986964) (lf 778331) (lf 3178801)) (node (lf 86441664369572614550765582) (lf 35738356211743) (lf 66527500754985) (lf 3162467)) (node (lf 56628540153895) (lf 6912794631) (lf 16040730801) (lf 98966247473176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109961363914776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811120685952352403462) (lf 1035941177349128326) (lf 130857454665904)) (node (node (lf 110512261177481) (lf 12080144436) (lf 110512261177481) (lf 110512261177481)) (lf 4228259887) (lf 7449862223) (lf 3195139)) (node (node (lf 3691175955) (lf 2064619) (lf 3691175955) (lf 3691175955)) (lf 103366241173652) (lf 8523604059) (lf 3375413)) (node (lf 8191210140627843072142) (lf 96114251527134608856825886) (lf 66527500509225) (lf 3391845))) (node (node (node (lf 4630814725) (lf 125354795368476) (lf 4630814725) (lf 4630814725)) (lf 26940786663433) (lf 114912455614661) (lf 16712130791)) (node (node (lf 44531361882121) (lf 12214689846) (lf 44531361882121) (lf 44531361882121)) (lf 12819226767) (lf 114912858284177) (lf 3326221)) (node (lf 13745439023113) (lf 1107989974220161174) (lf 1859683) (lf 3277119)) (node (lf 2214797329) (lf 140200551768223) (lf 128108474212521) (lf 3285391))) (node (node (node (lf 4765048839) (lf 10604077086) (lf 4765048839) (lf 4765048839)) (lf 385069) (lf 876635) (lf 8255135803)) (node (node (lf 10403111059) (lf 13423370312) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 22951804950) (lf 3326235)) (node (lf 972865490711117960) (lf 35738222026805) (lf 1062977070778040484) (lf 3490121)) (node (lf 417827) (lf 106115624206496) (lf 16980484325) (lf 3277179))) (node (node (node (lf 40134925950981) (lf 17046683683) (lf 40134925950981) (lf 40134925950981)) (lf 4094009381) (lf 7315628109) (lf 8523735103)) (node (node (lf 99516339626131) (lf 16913072200) (lf 99516339626131) (lf 99516339626131)) (lf 92484965266054652776169490) (lf 9224371956933029675162) (lf 3375401)) (node (lf 85837127663781805736230924) (lf 139101174472877) (lf 9076870068535266394310) (lf 3408215)) (node (lf 125906229469349) (lf 97926681079912863791333380) (lf 17114718415) (lf 9664225296)))) (node (node (node (node (lf 1204359) (lf 15771828248) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 40136939708425) (lf 811059)) (node (node (lf 42333143965709) (lf 126455917625396) (lf 42333143965709) (lf 42333143965709)) (lf 3154436111) (lf 14966972615) (lf 3293443)) (node (node (lf 87421443301523) (lf 139654620758136) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 8523603999) (lf 3522869)) (node (lf 2214846493) (lf 106115691372719) (lf 128108608659625) (lf 3359079))) (node (node (node (lf 13221568645) (lf 16912711708) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331913224) (lf 119310502109321) (lf 16577781943)) (node (node (lf 82209907356971112272592904) (lf 139650191573046) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1450033) (lf 941365585509941392) (lf 3522835)) (node (lf 1261025489527685128) (lf 4228358203) (lf 1053968771944571074) (lf 3522881)) (node (lf 106113677910173) (lf 1581121) (lf 136904835670185) (lf 3391859))) (node (node (node (lf 13355786375) (lf 139648580960286) (lf 13355786375) (lf 13355786375)) (lf 10994736881380318609442) (lf 1794255) (lf 16980598971)) (node (node (lf 1946329107) (lf 1925187) (lf 1946329107) (lf 1946329107)) (lf 11879686289) (lf 16644776088) (lf 3522847)) (node (lf 50029859676187) (lf 11658630518499585654812) (lf 1892455) (lf 3260747)) (node (lf 55528357437477) (lf 811075) (lf 16980484269) (lf 3359103))) (node (node (node (lf 79791760533807327459983364) (lf 11274838056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686309) (lf 14832738501) (lf 1148555360443678942)) (node (node (lf 99516339626117) (lf 15772450916) (lf 99516339626117) (lf 99516339626117)) (lf 12550856883) (lf 761933) (lf 3522857)) (node (lf 6936696433977169445004) (lf 139100905971869) (lf 9076870068535266164902) (lf 3539287)) (node (lf 810742502202318980) (lf 918844288368394372) (lf 140203773452463) (lf 136349106503696)))) (node (node (node (node (lf 1089541) (lf 86871887822876) (lf 1089541) (lf 1089541)) (lf 127005875298439) (lf 57729796874309) (lf 2023635)) (node (node (lf 17043571204103) (lf 16912908340) (lf 17043571204103) (lf 17043571204103)) (lf 7449468943) (lf 16040714383) (lf 3482023)) (node (lf 100615582834823) (lf 1396149973036711958) (lf 6376104017) (lf 3506487)) (node (lf 2214846481) (lf 140200686117039) (lf 136904835915977) (lf 3506535))) (node (node (node (lf 13221666949) (lf 98966650126366) (lf 13221666949) (lf 13221666949)) (lf 128104984289445) (lf 8560226109437932765320) (lf 136905708339416)) (node (node (lf 1204243) (lf 125357211287616) (lf 1204243) (lf 1204243)) (lf 26941055115281) (lf 186923151294484) (lf 3375385)) (node (lf 88520954929289) (lf 8254906427) (lf 57731139018789) (lf 3293509)) (node (lf 88521223381137) (lf 4362575921) (lf 876643) (lf 3375481))) (node (node (node (lf 13356032135) (lf 12885426211) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 1679437) (lf 139104127525053)) (node (node (lf 1677893637) (lf 2064579) (lf 1677893637) (lf 1677893637)) (lf 12953460881) (lf 6241869851) (lf 3195173)) (node (lf 10404369013426501148690) (lf 139101174472891) (lf 61029808365607) (lf 3342673)) (node (lf 55528894341157) (lf 1859779) (lf 9298226494919463764140) (lf 3506559))) (node (node (node (lf 110511187370119) (lf 126455112319016) (lf 110511187370119) (lf 110511187370119)) (lf 12684992677) (lf 8707854109071898083468) (lf 1148553160883421374)) (node (node (lf 17044108140563) (lf 15435915366) (lf 17044108140563) (lf 17044108140563)) (lf 29140480991253) (lf 139103053652125) (lf 3260715)) (node (lf 52231030448159) (lf 1564735) (lf 57731273498697) (lf 3408225)) (node (lf 30239724216359) (lf 6912811079) (lf 16040960209) (lf 86871619387416)))) (node (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 12101424440460528091144) (lf 1859795)) (node (node (lf 96217938911367) (lf 13087719478) (lf 96217938911367) (lf 96217938911367)) (lf 16040468655) (lf 5436448785) (lf 3383707)) (node (lf 819742003801809042) (lf 105015642742935) (lf 6376005665) (lf 3277117)) (node (lf 2214830105) (lf 140200551866527) (lf 15638241481) (lf 3309933))) (node (node (node (lf 2617319431) (lf 13087522846) (lf 2617319431) (lf 2617319431)) (lf 8560081976655523119240) (lf 647245) (lf 16712007896)) (node (node (lf 3422740499) (lf 136352327729216) (lf 3422740499) (lf 3422740499)) (lf 11879702697) (lf 6375923735) (lf 3522841)) (node (lf 7969714099905612644488) (lf 12819341499) (lf 13134568226422339960868) (lf 3342663)) (node (lf 725166411895472272) (lf 869299194305052832) (lf 1925347) (lf 3506553))) (node (node (node (lf 22541666164743) (lf 15435874339) (lf 22541666164743) (lf 22541666164743)) (lf 1417261) (lf 5436448781) (lf 1139548160517701820)) (node (node (lf 3556941829) (lf 126457259802696) (lf 3556941829) (lf 3556941829)) (lf 3959857203) (lf 14967087323) (lf 3162407)) (node (lf 1286173) (lf 106115557138605) (lf 13208337187768711561254) (lf 3473749)) (node (lf 99517413531813) (lf 4899512325) (lf 13503584176538449985582) (lf 9663963152))) (node (node (node (lf 110511187370117) (lf 16912810024) (lf 110511187370117) (lf 110511187370117)) (lf 15906349229) (lf 5436465167) (lf 1040449)) (node (node (lf 2080579607) (lf 139653412798566) (lf 2080579607) (lf 2080579607)) (lf 11363464594523139899412) (lf 778319) (lf 3211569)) (node (lf 88521357615255) (lf 69823350956087) (lf 57731273269289) (lf 3195235)) (node (lf 56627600613383) (lf 98531217785703672605851654) (lf 15906709681) (lf 100065759117336))))) (node (node (node (node (node (lf 1106053) (lf 125354526933016) (lf 1106053) (lf 1106053)) (lf 100617059377319) (lf 1646665) (lf 129757943038128)) (node (node (lf 110512261243017) (lf 13087703092) (lf 110512261243017) (lf 110512261243017)) (lf 3288719375) (lf 14027448519) (lf 3227907)) (node (node (lf 3691241495) (lf 17046683755) (lf 3691241495) (lf 3691241495)) (lf 99517749035156) (lf 6376087583) (lf 3391797)) (node (lf 1318945) (lf 106115691405495) (lf 15638257893) (lf 3457381))) (node (node (node (lf 78582687194285503361908741) (lf 126454307012636) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10920940892388331929636) (lf 119311039013063) (lf 16712130743)) (node (node (lf 26940249612297) (lf 15772074038) (lf 26940249612297) (lf 26940249612297)) (lf 16040583343) (lf 14027432137) (lf 3211535)) (node (lf 10330320810210796666888) (lf 1107986125593821334) (lf 6913040483) (lf 3326271)) (node (lf 4362346521) (lf 7084410014100092207262) (lf 16712016073) (lf 3342703))) (node (node (node (lf 79187223900077411688054791) (lf 15771877406) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 483373) (lf 12175328519692063703106) (lf 13946306040904549089338)) (node (node (lf 7748434236364146507923) (lf 15301640259) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879686313) (lf 136903761928345) (lf 3440925)) (node (lf 1269787) (lf 35738221977645) (lf 1044961022799544484) (lf 3162443)) (node (lf 811043) (lf 106115489988768) (lf 15906676941) (lf 3309947))) (node (node (node (lf 22541666230281) (lf 98967321215016) (lf 22541666230281) (lf 22541666230281)) (lf 3020201997) (lf 14027432133) (lf 69827243532351)) (node (node (lf 86321931657349) (lf 139651399532616) (lf 86321931657349) (lf 86321931657349)) (lf 12282405043) (lf 1810525) (lf 3408169)) (node (lf 121506840682651) (lf 139101174472861) (lf 9076870068535266394278) (lf 3424599)) (node (lf 125905424130181) (lf 125907840344261) (lf 17114718383) (lf 109960827043856)))) (node (node (node (node (lf 1597575) (lf 136349643374616) (lf 1597575) (lf 1597575)) (lf 127005875314855) (lf 57729796874311) (lf 203417839222834)) (node (node (lf 9887797121270329483268) (lf 12080472116) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468967) (lf 16040714439) (lf 3326211)) (node (node (lf 100615582834835) (lf 17047715966) (lf 100615582834835) (lf 100615582834835)) (lf 30239992635415) (lf 140202699612319) (lf 3359031)) (node (lf 18144022437905) (lf 106115691372703) (lf 16712016103) (lf 3408231))) (node (node (node (lf 11074117765) (lf 139648446742556) (lf 11074117765) (lf 11074117765)) (lf 97318121824421) (lf 119311039013001) (lf 2039929)) (node (node (lf 82209907429028706310520840) (lf 12885450816) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 35737416622121) (lf 119860928987282) (lf 3178773)) (node (lf 1261025489527668744) (lf 4094124083) (lf 1876069) (lf 3547567)) (node (lf 88521357598865) (lf 35738356260897) (lf 1925227) (lf 3506547))) (node (node (node (lf 11208351879) (lf 11274616867) (lf 11208351879) (lf 11208351879)) (lf 1433773) (lf 1925327) (lf 17114816731)) (node (node (lf 3556941843) (lf 16643981379) (lf 3556941843) (lf 3556941843)) (lf 106114751733905) (lf 1794139) (lf 3211553)) (node (lf 10404368998033204142098) (lf 11658630518499183001628) (lf 57731273482279) (lf 3293515)) (node (lf 29139809902597) (lf 1614019) (lf 15906480301) (lf 3383707))) (node (node (node (lf 79791760605864921497911300) (lf 13087604776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685025453) (lf 15906480325) (lf 1148555360443678910)) (node (node (lf 702645114753925252) (lf 136354743648356) (lf 702645114753925252) (lf 702645114753925252)) (lf 12282388627) (lf 761885) (lf 3162411)) (node (lf 8117288054694580748428) (lf 139100905906333) (lf 9076870067985174806694) (lf 3359067)) (node (lf 1026915284316102788) (lf 1026932878448541828) (lf 140203773255855) (lf 16912613392)))) (node (node (node (node (lf 872488965) (lf 10469269532) (lf 872488965) (lf 872488965)) (lf 819750800968704134) (lf 57729259970569) (lf 2023603)) (node (node (lf 43432789811215) (lf 139650057355316) (lf 43432789811215) (lf 43432789811215)) (lf 11879702695) (lf 1712209) (lf 3514795)) (node (lf 100615985488019) (lf 1396146124410372118) (lf 778333) (lf 3522871)) (node (lf 4362346527) (lf 140200686117023) (lf 136904835915945) (lf 3539303))) (node (node (node (lf 13221798021) (lf 100066161770526) (lf 13221798021) (lf 13221798021)) (lf 128104984289417) (lf 8560262138234951729288) (lf 16712122600)) (node (node (lf 1543675923) (lf 126456722931776) (lf 1543675923) (lf 1543675923)) (lf 35737416572945) (lf 22817767444) (lf 3408153)) (node (lf 88520954912905) (lf 3959840795) (lf 13134568226422340206660) (lf 3342661)) (node (lf 106113677893785) (lf 4362477601) (lf 1007723) (lf 3408249))) (node (node (node (lf 7305658333200028598407) (lf 1597475) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925295) (lf 5436448837) (lf 139105000063196)) (node (node (lf 3556974613) (lf 17046683715) (lf 3556974613) (lf 3556974613)) (lf 7084346957107568115856) (lf 6376087579) (lf 3227941)) (node (lf 87421711769747) (lf 103916399665309) (lf 56631493189671) (lf 3375445)) (node (lf 55528894275589) (lf 1613893) (lf 1957999) (lf 3539327))) (node (node (node (lf 110512261111943) (lf 11275165736) (lf 110512261111943) (lf 110512261111943)) (lf 11611185293) (lf 1695823) (lf 9408965512754617893054)) (node (node (lf 30238247673875) (lf 15772467302) (lf 30238247673875) (lf 30238247673875)) (lf 1387141674136125476) (lf 121510666272924) (lf 3309867)) (node (lf 86441664369572614550798358) (lf 35738356244535) (lf 57731273498665) (lf 3490145)) (node (lf 56628003282983) (lf 4899528711) (lf 16040960177) (lf 10200834072)))) (node (node (node (node (lf 4630618117) (lf 105563585773596) (lf 4630618117) (lf 4630618117)) (lf 26940786663461) (lf 12101532526851584983048) (lf 1859763)) (node (node (lf 927837190414786694) (lf 109963377180726) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226791) (lf 5436416017) (lf 3457287)) (node (lf 819742003801809030) (lf 135801968320663) (lf 778273) (lf 3309885)) (node (lf 2214830097) (lf 105015642808479) (lf 15638241449) (lf 3342701))) (node (node (node (lf 4764803079) (lf 109961766567966) (lf 4764803079) (lf 4764803079)) (lf 1044928033423917192) (lf 876621) (lf 2056315)) (node (node (lf 10109040946669330530323) (lf 16913006656) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 106114751783057) (lf 22952001606) (lf 3162395)) (node (lf 972865490711134356) (lf 16845889723) (lf 130307766132901) (lf 3375433)) (node (lf 864779649745617040) (lf 106115624304816) (lf 2056427) (lf 3539321))) (node (node (node (lf 40134925950983) (lf 1925155) (lf 40134925950983) (lf 40134925950983)) (lf 3288703013) (lf 6241755205) (lf 139104060407996)) (node (node (lf 83417800140907063963435012) (lf 13422649416) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187603) (lf 14832853147) (lf 3211559)) (node (lf 51129237069845) (lf 106115557138589) (lf 13208364209916567142438) (lf 3490133)) (node (lf 95119098552453) (lf 6778626117) (lf 17114718439) (lf 98965710602256))) (node (node (node (lf 110512261111941) (lf 139649252048936) (lf 110512261111941) (lf 110512261111941)) (lf 15906218125) (lf 6375989319) (lf 991297)) (node (node (lf 1677910023) (lf 16643981419) (lf 1677910023) (lf 1677910023)) (lf 1387141674136010772) (lf 1040479) (lf 3244337)) (node (lf 7010483411371519295630) (lf 69823216705591) (lf 66527500738633) (lf 3309923)) (node (lf 56628540203047) (lf 127007486189767) (lf 130857723298000) (lf 105563317338136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12fa323c5b70c8d 0x13f425f491187ea 0x185c194491387f2 0xb9c19243218642) (w 0x3b40f1830a8653 0xe2c1ca825a922b 0x24662cc8434922f 0xbe23c2c7cb0f09)) (q (w 0xc1248dc2db01ae 0x1f3c3b1491d86be 0xc5a490c73f123f 0x1e4c38a855d0c1a) (w 0x1da43b586950d2e 0xfd42be81fb0982 0x248e3e7870e8d2b 0x4a418a89258d6a))) (q (q (w 0xc4a493c0d705b6 0x764126838103ea 0x1a0c34486d30de6 0x24a600286810d0e) (w 0x27a118c2310779 0x187c2b3492b8552 0x404094492d8c2e 0x24c648f86b4925f)) (q (w 0xb6c18a49338986 0x192432b4935820e 0x1f363e787cc926f 0x225a49cc1070989) (w 0x222a49dc895126e 0x195a49ec8950b8a 0xe4c12d493f8c22 0x6c40a149418712)))) (q (q (q (w 0x251631f866a9287 0x196a4a3c5270ab1 0x16b431e49498c92 0x1d8c3e787569297) (w 0x253e25f84b5129b 0x18443118659121d 0x169c47349518c72 0x254e31c863d0c46)) (q (w 0x25224aac39702fd 0x1f3c3b9495786c2 0x256e4a684b892b3 0x1eac307495d897e) (w 0xe9412d47ab8d3a 0x25863d4876892bf 0x248c38249638f26 0x19ba4b3c31312cb))) (q (q (w 0x25a632483910bbe 0x212c426896b8c5a 0xc824b6c8371086 0xe8c192496f8746) (w 0x1f2c3ac49718c56 0x12d44bac77512e7 0x168440749778a46 0x22d24bcc805100e)) (q (w 0x25ee43588b30b4a 0x256629189590ec5 0x5523bbc7790eed 0x22620aac4d90672) (w 0x1d6a26cc8c112e2 0x59425d86c70f72 0x1b1e0d889548977 0x19623adc9750a45))))) (q (q (q (q (w 0x6dc40a49558c92 0x1ace359810a92eb 0x148a4bec1ab02fd 0xc1226ac4d709aa) (w 0xb1412d44d78c2e 0x2224263889292ff 0x260e31186369303 0x6024c2c2d1078d)) (q (w 0x1c3c18941818356 0x262616d82fa930f 0x16b44c5c6270c75 0x263e2e2865e931b) (w 0xc0a4c8c61b0cb1 0x1dc43a7499383ca 0x265612684470dee 0x18e24cbc5e704b5))) (q (q (w 0xbac18249998c4e 0x26762d6863a9337 0xc2a4cfc2d1077d 0x179c30049a183ba) (w 0x196a4d2c5c51347 0xe5c1e249a786c2 0xd0c32d49a98362 0x93434886f89357)) (q (w 0x6dc07488828df3 0x259e4b38988935b 0x26be4168957105d 0x26b64d6881f1036) (w 0xc924b3c2db12cd 0x83419049b18c56 0xefa4dac38f1367 0x26de1b081dd122e)))) (q (q (q (w 0x196a4dcc60d0a75 0x193412d49bb86da 0x10dc2338438937b 0x2706136825a937f) (w 0x4a4e1c7cb0e0d 0x172c32f48d191a2 0x1de438549c589ea 0x272617d89c78ebe)) (q (w 0x273616d89cb8972 0x273e3c387a90eb9 0x26ea4e8c53b0972 0xdb418249d38c92) (w 0x275e103832093ab 0x18d24ecc39b04b5 0x18f440749db8c46 0x277e3bc875e93bb))) (q (q (w 0x96a4f0c5c10cbd 0xe261c9838904e6 0x1e0c1c9c7cf0f19 0x27962e285fe93c7) (w 0x18024f3c4e70cb5 0x18ac19349e98b8a 0x1bde37b824c93d7 0x9024f6c6230c71)) (q (w 0x17c24f7c5990422 0xb1c12149f1891e 0xb140ee824293e7 0x27de16883c493eb) (w 0x27e62e682c70c0d 0x27ee34e87630985 0x180241ec83d0025 0x27f62d5824304f2)))))) (q (q (q (q (q (w 0x9024eac2e713a9 0xf1a4ffc5ab05a2 0x1b9a500c1b706ce 0x89c383c7070f96) (w 0x281607381449407 0x12fa503c1970fe9 0x19b234bc6970ed6 0x1ecc3434a098c92)) (q (w 0x283600286f31417 0x283e1ac836b04b5 0x282c3a54a11860a 0xbda505c447000a) (w 0x1ecc3a54a1385b6 0x285e1738306942b 0x1d0250cc4ff097d 0x90a50dc7590f96))) (q (q (w 0xb6c189407980f2 0xd6c1b7825a943b 0x28860e8853a943f 0x12ca347c6910d1d) (w 0x96a348c6930eb2 0xc1c182839904ea 0x1daa511c2e70652 0x289e38a8a258ef2)) (q (w 0x89a4cdc0e51335 0xbb412d4a2983a2 0x28b607689d49457 0x28be27780db096d) (w 0x1584518c6250c6d 0x28ce0e482fa8ac3 0x28d60e885830a75 0x22ca51bc3870781)))) (q (q (q (w 0x114a51cc8b507b6 0x181430084870b9e 0x9cc2ff4a3b87a2 0x194412d4a3d8c0a) (w 0x29065138316947f 0x1af23a2c7790e89 0xd8c4a046bd8d36 0x290e0d683c7078a)) (q (w 0x206a522c3db0965 0x6b41e04a4781a6 0x1a2434380049493 0x1a2634e89868d0f) (w 0x12dc34ec94d1431 0xa7c14b83be930f 0x29363ac84b69497 0x1752527c4970bfd))) (q (q (w 0x1756300860508d6 0x4b2528c1590305 0xf6c4454a5380ce 0xf6c44f4a559112) (w 0x28ac1924a579142 0xb9c1814a598426 0x297619f862094b7 0x1c5a376c69b0dd9)) (q (w 0x82c12d47178d36 0x298606b898894bf 0x93234dc69b0e19 0x7a452d470d941a) (w 0x1bce379824c941b 0x111a531c60d0625 0xd4412d474b8e96 0xda41ab825a94cb))))) (q (q (q (q (w 0x299e45d881f06af 0x193c287815b09c9 0x29a63c2874089cb 0x1b9a535c7450835) (w 0xcc1824a6d8f0a 0x29c613a830494df 0x1d0a539c0d705f5 0x35c52347438f52)) (q (w 0x286e50d84b8948f 0x151253ac2d90611 0x3ec18c4a778ba6 0x69c0ce881e94f3) (w 0x29f64b986b694f7 0x13b42594a7f8972 0x1a0c34080049503 0x1a0e1c18a788d03))) (q (q (w 0x12da349c6931499 0x2a0e4168a4d89de 0x1ae4374c7a90dd1 0x24bc49884c4950b) (w 0x290426249318202 0x2a261c8866e950f 0x4a251fc5bf147d 0x34c545c4b714fa)) (q (w 0x7040e28a72951b 0x2a461eb84b2951f 0xc62549c3f1130d 0x19243374a9586f6) (w 0x2a661ba8318952f 0x284254dc4ef1039 0x1afa508c21705ce 0x13fc43f46bf8f82)))) (q (q (q (w 0x55e0ab80c6953b 0x261a54fc39d0ced 0x14f2550c0db09de 0x18ea551c7790f12) (w 0x1f3c3724aa5898e 0x2ca387c70f154f 0x56c0b84aa98102 0x2ab602c84209557)) (q (w 0x12da557c0c9096d 0x2a7a558c539139e 0x21c0a24a9f8ca2 0x289c2624ab3898e) (w 0xd745324a278636 0x2aa61698aa894cb 0x24c255ac6250c69 0x89a55bc0d30336))) (q (q (w 0x1f3c3c14ab98dda 0xbec30685389577 0xe0c0838a26957b 0x18142358600957f) (w 0x2b061ff84ca88d7 0x2b0e2ac86090cd5 0xf141e082bf14c9 0x196429f8302958b)) (q (w 0x18f431c86110c2e 0xf042e98916958f 0x2b2632483610cb2 0x196430d826d0605) (w 0x5344ca4acb84e6 0x17b412d414b8296 0xb9c5378a5a959b 0x2b3e1ed84b894df))))))) (q (q (q (q (q (q (w 0x2b46261894d096d 0x2b4e1b0890514c9 0x96a56ac0c90609 0x12e256bc35306c6) (w 0x136441c4ad99472 0x2b764b184c495b7 0x2b6e07980fd15b5 0x94417481ef0605)) (q (w 0x2b7e3e5878e84a3 0x296c060803311a1 0x107a570c2e7060a 0x25342624ae39242) (w 0xc6a572c3f5096e 0x1f4c389866b0c16 0x1e443c987b90f52 0x1f4e16083c48f23))) (q (q (w 0x18343bc87950ab9 0xe3456b476b8ed6 0x28da573c3c5078e 0xb2c160825b15ae) (w 0x1dac5134ae995ce 0x1e442ad476b898a 0x2bae2d388e08f23 0x1962576c9cf0a6d)) (q (w 0xb2c4a04aef8b82 0x1e4a578c3c1078e 0x2b7c3ac4af38f52 0x12dc293855d0eb3) (w 0x101c52a84b895bf 0x1e36553878c95eb 0x1d7a553c07d1409 0x1ea43c3475f9546)))) (q (q (q (w 0x18942c4863a8f0f 0x2a8e074830a8c77 0x250457bc2970789 0x250257cc35d14ca) (w 0x2bee1e083c70592 0x250415f809b0555 0x2bec1ae8a6515f2 0x196c30d83048137)) (q (w 0x12cc25c84e70192 0x186c577853c8557 0x2bbe18583050392 0xe1c1c682cb04b5) (w 0xc8a57cc3c1078e 0x247c3da4afd8426 0xe1c12d4aff8986 0x2c0e0ac83409603))) (q (q (w 0x2c1631583910645 0x2c1e2c2857b11b9 0x1d8a584c5c50cb1 0xf6c262853b1576) (w 0x270255dc52707ea 0xc2c17489c18532 0x612585c3c7060a 0x18643374b0d89f2)) (q (w 0x2c4630f8302961f 0x12589c61f060d 0x22c0a5468f8d1e 0x5860c5816102ca) (w 0xea258ac0690845 0xe844ec43a9867a 0x2c5e0f5830693b3 0x12e4259815f02ed))))) (q (q (q (q (w 0x1f3c3dc87570d96 0xf6c26187630ece 0x19bc151832282bf 0x1b2e31586490742) (w 0xb9c194829f064d 0x19343b3c25b0ec7 0x149c2ad47b98c22 0x2c6e31683289633)) (q (w 0xea619487630751 0x107a538ca71060d 0x1cbc3964a1b9436 0x2c7614b83208e5b) (w 0x157258fc9d90651 0x2c8e1fa8b218a4e 0xc143b18a230751 0x18ac58f43a985ce))) (q (q (w 0xe4431583289447 0xb9c3658a0e963f 0x2c9e51f866e964b 0x1e4e3c989610985) (w 0x4724b0c0c30c41 0xc8a08ec11f001a 0xd5412d411f80a2 0x9541b94b2986ca)) (q (w 0xa7454b4255849e 0x2c741e243739652 0x24842104b1d871a 0x2cb61c783209657) (w 0x12ca366c72f0d99 0x179c51f475f8ebe 0x1cca597c6750ce2 0x1cce1f28447142a)))) (q (q (q (w 0x2856173811312e1 0x177c54f895f165d 0x41c455495f8c52 0xb2c1e34a9f9096) (w 0x18642a44b3186ba 0xe743384b338cae 0x196259aca3f04b6 0xc14585861b0b72)) (q (w 0x19d2585c3610782 0x228a339c6730c22 0x23c233ac843020e 0x7ba59bc8e507b6) (w 0x24aa13bc02f04ee 0x16ec2f84495892a 0x10161e884048be3 0x100a296c3d50a59))) (q (q (w 0xf4c257440387a2 0xfbe1e783ee87a7 0x27c21f6c3cf07d9 0x189c19444af8b76) (w 0x27c631386369257 0x170a48ec0e91239 0x70c10145c38b62 0x8160e182048407)) (q (w 0xf92172c1c505c9 0xf2c1fe43e58792 0x17762d985dc87fb 0x14a22edc5b30bb5) (w 0x7040ec45298b6a 0x76e0e081da83b3 0x27ba4dac1191369 0x15d459149ef80ee)))))) (q (q (q (q (q (w 0x2a560838a949647 0x27f2565c36b1595 0x18b452c49fd858e 0x28ee1298a3a94b3) (w 0x2bea56dc10115b5 0x6cc04d4afb8366 0x24a60e089288137 0x12346c68d0009)) (q (w 0x1a2c00246858d0a 0x9e34c8026800b 0x2fa023c69f008d 0x1ab405f468b8d56) (w 0x1a66377824c817f 0x93234fc6f10499 0x1c04172424d8dea 0xb9638182e48d57))) (q (q (w 0x111a19dc7190675 0x1d2422346ad8e8e 0x1bc63a684468ddf 0x111a37ac74f088d) (w 0x1dbc26d44478ea2 0x1c063c0852889b7 0x14a2381c77d0a51 0x1dec29447198efe)) (q (w 0x1d1e3d6860e8a53 0x183a3a4c7b10c1d 0x1f14323460f8f5e 0x1d3e3e486468e9b) (w 0xcea323c7c70c8d 0x1f3c26d433b8f9e 0x1d1e3e5874689b7 0x1aea023c7a9008d)))) (q (q (q (w 0x1de434546bb8ef2 0x1b2639786c88d17 0x9a354c72f0d51 0x1cbc05f40278e5e) (w 0x1ac63e086b0817f 0x1a6236ec7c10db9 0x1f0435646998f82 0x14a63e085288d5b)) (q (w 0x1a1236ac7c30da9 0x1f0c34f46858f86 0x1bbe3e186ee8d3f 0x1b5a381c7c30e05) (w 0x1ecc37046d78f66 0x1cbe3d9873a8dc3 0x932002c7a50009 0x1e94378424d8f4a))) (q (q (w 0x1cd63b887348de3 0x1bd2346c7710d19 0x1ca439346f58ee2 0x1b6e39486da8e4f) (w 0x1b8a362c7290d89 0x1ca435146e38e52 0x1c8639487208d47 0x4a352c7290d49)) (q (w 0x215c00943cf879e 0xf461e880128e53 0x4a1eac3d50025 0x2324009473b90de) (w 0x1dbe46280128ea3 0x4a3b8c8b10025 0x2364009477991aa 0x1df644e80128ef7))))) (q (q (q (q (w 0x4a3bfc8030025 0x442294013910e 0x2e00584528023 0x1c02007c00f08a5) (w 0x71c38c4453838e 0x14a60e385288e03 0xc82381c1c70e05 0xeec1b9471994b2)) (q (w 0xeee2ba8aba86e7 0x1dc23c0c1d11579 0x14f23d2c115021e 0x26e417b47a983a2) (w 0x160446d47ad83a2 0xb7438647af8b0a 0xbfc17c81cf05be 0x29c401581ee8f63))) (q (q (w 0x1e143d647b3860e 0x4446847ad9386 0x1f06480800b001e 0x1f0e08a810f11a1) (w 0x1f161bd81070629 0x1f1e107862d0ad5 0xdc23e4c7170629 0x195c303864d058e)) (q (w 0x1f2e2cf85c50cbe 0x1f3e0f282eb060d 0x2232401c9d91361 0x180242bc88907ea) (w 0xe9a437c5930bbe 0x19245048671054e 0x23cc1ed88e6874f 0x22760f18306910f)))) (q (q (q (w 0x15fc47948b185ce 0x15fc44548c591ce 0x15fc47248c99112 0xe6c4e048d591e2) (w 0x24b4120823f0646 0x83c31585df0b26 0x17241058a3e8737 0x177c437866f0ace)) (q (w 0x23662cf852b0c52 0xdcc4dcc3950789 0xb2458043739652 0x29661e383c1057e) (w 0xf0255dc38d0789 0xcc181437386e6 0x94612882e9157b 0xf04565829904b6))) (q (q (w 0x5ca59ccb0b078e 0x12d213bc30b04ee 0x25cc25c4b3b94fa 0x196c13989bc967b) (w 0x7f438649bd8cbe 0x19243384b3f83ee 0x2ce61b08b389683 0xc14019827903dd)) (q (w 0x197c32d861b0606 0xba412883049687 0xb2415f825a84a3 0x53e05d814e857f) (w 0x2c0a164c1fb1631 0xafc3268b0385d2 0x7041134b458786 0x13a42234b478386)))))))) (q (q (q (q (q (q (q (w 0x240415f87ec9693 0x1f8445382be9697 0x21040d987e8969b 0x2d3e28c84b68fd3) (w 0x3dc5a8c2e30629 0x2d4e27484b281ef 0x1d1a4f0c4e713c1 0xe5c41b4b558a66)) (q (w 0xe444264b57915a 0x4a25abcb57071e 0x157207ac0cb01ea 0x443b84b5983f6) (w 0x108a5adc00b001e 0xc5a5aec06b07b6 0x3c3bd4b5f83f2 0xf0a5b0c9090016))) (q (q (w 0xe3c1de4b63872e 0xe14126872496cb 0xdd41e14725865a 0x2da61e484b296cf) (w 0x16c435687990b85 0x2db64a083c296d7 0x1bee15c86990df5 0x1d4a5b7c0230a79)) (q (w 0xc4a3a9c4a10d5a 0x98c2e14b7186fe 0x2dc61708b7096e7 0x28225bac2e70609) (w 0xe8c5a04b778bbe 0x2dee0e48a7496f3 0x283a5bec5b50a71 0x15725bfc5bb0546)))) (q (q (q (w 0xa0c18c4b818c1a 0x7041144b83850a 0x6cc5b14b858386 0x2e262ef8602970f) (w 0x15725c5c1ad16c5 0xa0c58c4b8d8086 0xd841844b8f8512 0x18c06a812e9723)) (q (w 0x14e43c387ba9727 0x15623ddc5270c62 0x20b2242c47f090a 0x2dd25cac36106be) (w 0x1045c64b9786c2 0x2e6635e87be971b 0x14da5cdc3350709 0x74c5b74b9d8a4e))) (q (q (w 0x2e7e507830896df 0x232a5d0c36114b5 0x234c45788d712d2 0x117c232853c92d3) (w 0x1d2c06586869747 0xc2430d865a974b 0x2dcc37c879e974f 0x2e541854ba98b62)) (q (w 0x119623285369757 0x10d25d6c95711ad 0x170432b4baf8956 0x2ece03584209763) (w 0xf3a5bec5b116f9 0x17340f74bb5806e 0x2ee601b83ee976f 0x8b25ddc6e90455))))) (q (q (q (q (w 0x2d6a5dec12f150a 0x72429e4b5b9176 0x2f0622b8690977f 0x1d525e1c67f117d) (w 0x117404784a10d4a 0x1a9630b8308811f 0x2f162d885b50a6d 0xdac5e3c5cd12a9)) (q (w 0x2f2e16c83049793 0xcaa5e6c25104b5 0xb2c1e14bcf83e6 0x2f461cb81ad165e) (w 0x1bda3a8c00b0ea1 0x159a157c2af0566 0xefa5e9c5e30426 0xe3c1df4bd5871a))) (q (q (w 0x2f244ec867097af 0x7cc1144bd98c92 0x2f365078bcc97b7 0x2f7627a84f30f81) (w 0x8aa5efc917165d 0x245c593478d8f1a 0xf0a593c2cb0582 0x15725f0c2d50366)) (q (w 0x149c2bb82c90902 0x177c2354be383f6 0x98c29c4be58b22 0x177c5938be497cf) (w 0x2fa624b852297cb 0x2fae25184a70f81 0x7ba5f6c64d0cb1 0x19625f7ca5b14de)))) (q (q (q (w 0x2fc612d8a0f0b9a 0x1e5a5dac00f1769 0x249418c4bf38e2e 0x1a243724925825a) (w 0x2e14536853a8d13 0x2d82536c1c1038e 0x1d425b0c9090022 0x27123a8c8ed001e)) (q (w 0x1e342ae4bf586da 0x1e362bb852703f6 0x192432d84e70d21 0x2b141538a6497ef) (w 0x26e0d98afb0136 0x2b1616582c104b5 0x16ec2df866d1211 0x2fee5e4891697f3))) (q (q (w 0xefa5fec16901dd 0xfbc21b4bff958a 0x16f429649bf937e 0x10e401684308a5b) (w 0x10e655e8304805b 0x207255ec5d71631 0x300627384ef1376 0x300e2f383a50cdd)) (q (w 0x2bf2602cb2517dd 0x9e452d4afd873e 0x19245928c050cb2 0x2ffe1288bfe980b) (w 0xc0a603c5a70995 0x185c32c8439176e 0x277c2594bb78c22 0xdec0bd4c098f12)))))) (q (q (q (q (q (w 0x7fc18940fb81f6 0x1e842ee4c0b86f2 0x81c1d083228f43 0xf2420d88c2981b) (w 0x149c4134c0f8796 0xf8c06a84b49823 0x15942b085669827 0x130a60ac6230ac3)) (q (w 0x3a41824c17820e 0x306e3158a969833 0xdca60ec5c50cad 0x2aea1b9c3910c56) (w 0x2be41aa8b29158a 0x18a42ef8b26983f 0x308e1af88189843 0xfd4612c3db083d))) (q (q (w 0xefc2fb8954984f 0x30a654b85e71652 0x15415185630431 0x30ae2778ad08ac7) (w 0x27ec3ab4c2d81e6 0x30c648f8910985f 0xd9c1e083890cb1 0x32434943899486)) (q (w 0x2cc448b83c09867 0x21c42bc8874986b 0x2c4e5898546986f 0x1cc6340873107c9) (w 0x21f224ac4950ced 0x186c24a4c39972e 0x30ee1b183bc892b 0x2b4261ec10715a1)))) (q (q (q (w 0x18da61fc4ef01b6 0x310e3128c418b1e 0x29123afc3db0ebd 0x14ea622c911129a) (w 0x18da623c75d0f0e 0x14ac2a14c498b36 0x39439d4c4b8b12 0x189c08f892a81cb)) (q (w 0x132c31c411f85ce 0x2c8a627c5a7189b 0x2fec6144c518726 0x3156028821898a7) (w 0xafe1a982bf1485 0x18da1a9c1010985 0x2daa62bc6250b12 0x3fc3474c5984d2))) (q (q (w 0x316e22384c301f2 0x312262ec4cb0c79 0x157249fc5c5127e 0xafc57d4c5f92c6) (w 0x19cc14e8ad6857f 0x290c0d683970782 0x318e3118b4098c3 0x15d4632c3db13a1)) (q (w 0x9e43b34c678a4e 0x196c32f86110c9a 0xe1c4e0476794b6 0x2bb425c4c6994b6) (w 0xda61b48a0c98d7 0x12da072c0ed01c9 0x7141894a0d89a2 0x4042624c6d8386))))) (q (q (q (q (w 0xefc5ea8b0098df 0x13bc59d81289603 0x281259dc0d3033a 0x3440944a0580f6) (w 0x31c60d3812881a3 0x12d2639c0d70971 0x21b263ac0d309de 0x163c2d488cb16b2)) (q (w 0x2bcc1e683cb0ae2 0x31e61e58c6e98ef 0x28bc63dc9c705f1 0x179c3394c7d81b6) (w 0x19cc154818498ff 0xd9c63e88208553 0x1ed43184c818686 0xffc2b24c83923e))) (q (q (w 0xc2a2f5c6290bd6 0x177c3364c8583ca 0x36c17c4c878c52 0x322e13c81ec9913) (w 0x323632483670cb5 0x26a2647c2d11401 0x13bc5b44c9185a2 0x2d62649c1b71042)) (q (w 0x234a5acc3cd0796 0x19ca5d6c679175a 0x23a64ac5e50a22 0xd9432c408f814a) (w 0x32662e98649192f 0x20823e4c7c90ed9 0x1a742594ab7956e 0x300a34ec3c90796)))) (q (q (q (w 0x1c1417c4c9b8c92 0x20409d4c9d8f56 0xdb455b4c9f835e 0x1db434d891b110a) (w 0x2ade1a183cb18f2 0x4fa5acc57d16b1 0x163c31a4ca1836e 0x27141f64ca38c4a)) (q (w 0x329e2e28544994b 0x1d1a639c3c918e5 0x15c431b4ca98c7e 0x1f9416986049957) (w 0x156424b849f0bae 0xf341e483cb0836 0x32b6080812c8fcb 0x9024cec4c71339))) (q (q (w 0x15cc4654caf80e6 0x31f616d8c7c9963 0xd841b388851042 0x19e44a488d69967) (w 0x32de2738948996b 0xbe265cc2db0e8d 0x29fc0944cbb85b6 0x192460e4a7f8792)) (q (w 0x32fe2c08630997b 0x330611d829f0789 0x12e25f6c5c517d9 0x2d644654c7b98f6) (w 0x330e2d3858f1186 0x18f2662c3431235 0x21c3d94cc7898e 0x33262d3863c8f67))))))) (q (q (q (q (q (q (w 0x35c44284d70c6d 0x69c4988ab70192 0x234c66484c71002 0x2ade2d3889b0796) (w 0x12d2665c5a70c6d 0xd7c18284e70192 0x31d44428821134e 0x332c308861718e6)) (q (w 0x31e43b2897311a6 0x2adc457889b0792 0x2adc6638800956f 0x13fc4884ab78b4e) (w 0x1e5451289ed11ae 0x163c43688cb1986 0x230c44d863d0b52 0x14546074c75956e))) (q (q (w 0x1e544888a450e8a 0x232c463875d0ed2 0x163c2cd8c771986 0x2adc46186370ae2) (w 0x16a431b45159136 0x145628a886d181f 0x231c49f84e70d39 0x234c43687e50aea)) (q (w 0x1da43a18af316b2 0x18cc46b88cb1432 0x31d428a86230c4a 0x2adc461889b0796) (w 0x18ce53e812a8a2b 0x1a76324836d1611 0x18123f2c0c91795 0x122c3004ab78946)))) (q (q (q (w 0x17a43004b598c0e 0x21bc658863098eb 0xb441df89170b9a 0x2c244638cbf10da) (w 0x12cc4b987b7119a 0x19fc45783c909ce 0x234c33c88d70c92 0x32ca63bc515119e)) (q (w 0x22bc4698c770686 0x1454467889b0cfe 0x233c4698cb518ef 0x221416d8c810a2a) (w 0x233c33f88af175a 0x234c63b889b0a2a 0x226e0f9822a8a2b 0x235c46983911851))) (q (q (w 0x233433f8679115e 0x322c2a14bad8a2a 0x235a30ec61d0a8e 0x145433c8bad0c56) (w 0x233460f88d2975b 0x320c2624c778a2a 0x189c6244c818796 0x14545d688cf1917)) (q (w 0x19fc33c8968975b 0x25a628a88cb0c5a 0x3cc0f9896f1075 0x2c8441dc8d70a02) (w 0xe4c50c84bf098a 0x15cc28a83cb123e 0x22bc6498c769963 0x25a465887570cfe))))) (q (q (q (q (w 0x14dc2738bb092d3 0x234c3248b691763 0x1e0c3ab83cd0792 0x324e17a874698ef) (w 0x285c32b88850c7e 0x32446985c10392 0x12e429b853b09ce 0x14541e683c916d2)) (q (w 0x31dc46b8a190eca 0x31de1e587570f06 0x12fc262883b0ab9 0x31dc48f83931432) (w 0x20ee28a83cd0796 0x15d446184c70c71 0x20ee28a86271076 0x189c41d8c411195))) (q (q (w 0x231c28a8969119e 0x1edc318483b975a 0x232e10783269187 0x25a60f280e3060d) (w 0x90a5d6c0870285 0x1ecc0a04c7784de 0x18ac1d1832a8f67 0x32ce0f28a169963)) (q (w 0xfba410c35f1041 0xb6218802d08de 0x2c0a65ac0d7125d 0x2dc3864b03873a) (w 0xc4c605831706ee 0x79417483029987 0x333e1fc8a18999b 0x18024bfc2bb12fd)))) (q (q (q (w 0x197c50f85e3057a 0x82c15e824099a3 0x3356316832299a7 0x101266bc6251549) (w 0x10c421d848f009a 0x336e01a83ee99b3 0x107a66ec6290ac9 0x337e59183f50442)) (q (w 0x33862ef86290ad9 0x9d40f6c03703d9 0x1864671c5450a86 0x33962e2898f0cae) (w 0x80a673c36d103d 0x80e2ac855d051e 0x1a3a503c1a7140d 0x1dfa674c0cf01ba))) (q (q (w 0x2034005800f0022 0x306e4ec8c1a99d7 0x96a1a9c91f06a5 0x195c13e8ced867a) (w 0x6240684cef8cb6 0x4fc04184c881a3 0x2d7c0ec40838276 0x1bcc34686d70212)) (q (w 0x11426241d98dee 0x1ed438b891f062e 0xff25afc1090f7e 0x40418b4cf188f2) (w 0x33d633e886499e7 0x6bc09d4cf78c46 0x12e407988310192 0x1c5c4ef83170f8a)))))) (q (q (q (q (q (w 0x1a43c587890fba 0xf6c536853b00b2 0x70c2b8859b10b6 0x18dc0e381c1038a) (w 0x289426141af99ee 0x41c536c7150fbb 0x191a67cc93519ef 0x1f743074cfb8dea)) (q (w 0x1f760e381c509fe 0x33f6313885f0751 0x2e660948b990c61 0xfd459189630981) (w 0x33fe2738ad08983 0x21545cb89a70192 0x1f7431f88630cfa 0x19f442a47dd89fe))) (q (q (w 0x24ac418838f1a03 0x1f763ee80f301fa 0x4b406480f319f9 0xdac4314cfd825e) (w 0xc14060872886d7 0xc8c1038a0f14de 0xb9c42f892b023e 0x130442e4d038c4e)) (q (w 0x143442d8d0590b2 0x9042d185ad0b2e 0x341e07981c30092 0x70c2d685971a09) (w 0xe8467a88549a0b 0x5a45a14cf5871a 0x31a41e380ef1a0e 0x45418e867d10aa)))) (q (q (q (w 0x30439481191062 0x283c53782e7060a 0x3012683c85f19ea 0x283c18189d903ba) (w 0x3426173885f19ea 0x1ca4296833f12c1 0x774106820f04b6 0xcfe31382e710be)) (q (w 0x38c3eec7dd0fed 0xc1468488650e52 0x217c67a8a0f14de 0x4e45fe496185ce) (w 0x217c31c83c70ece 0xb9c1828a6f0c4e 0x9b44b0800d1a02 0x341c193833f179a))) (q (q (w 0x29bc181862710ca 0x217c67a8a0f060a 0x189c6248d0905ce 0x219426387dc867f) (w 0x340c42f8c8b180a 0x1d9e3138639067e 0x1ac5c28a8519f9 0x217c6458c05109e)) (q (w 0x27c42b8833f1a06 0x13023eec76710b2 0x70c08988310a06 0x66c3ee450381e6) (w 0x216428187f70fbb 0x84c40b885d0ece 0x2e5c50889d510aa 0xb9c191811f1256))))) (q (q (q (q (w 0x322c602886510b6 0x189c19f8d0310be 0x205c3ee88548a07 0x1fdc5378a2d06c2) (w 0x140c06081330e52 0xcfc495811f0c72 0x2b742ae411f8c4e 0x70c1fa855c867f)) (q (w 0x47c4314503838e 0x1d9e1ed853a823f 0x21923eec1c70382 0x8d4580492b8cf2) (w 0x217c1b08ba103ba 0x19fc42a423590c6 0x47c430823512c3 0x2164281885c846b))) (q (q (w 0x2f245848bcc9423 0xb9c42f8b250d96 0x8d44318a2d8c92 0x8d608f88611256) (w 0x1ca2458c0eb1161 0x2152495c115021e 0xc046348a858cf6 0x1cc1908241047e)) (q (w 0x38c0758729041a 0x8d408f886110be 0x218a56ec62b10ca 0x19ec5c2c855172e) (w 0x219408f886115ba 0x3ac44e4add8c56 0x22761738add1256 0xea2495c8b11255)))) (q (q (q (w 0x774511825b070e 0xca43b1885f142e 0x1ca2511c89d1256 0x83451180e301d6) (w 0xb9c44e892b064e 0x96c2968a5c913b 0x24ae42f81dd03ca 0x288e173833d0605)) (q (w 0x288c12d836b0605 0x1d8c42f80c31256 0xb9c193820f0652 0x96c13784388187) (w 0x78c01482431446 0xca410680c30e52 0xb9c42f83270ec6 0xa411f40c3846a))) (q (q (w 0x19ec432402983c6 0x77463489d910aa 0x12411f82410602 0x217c18e80290e52) (w 0x30411a811f10c2 0x152c2e28862863b 0x66c5cc857310b6 0x21545d0886286d7)) (q (w 0xd4076881706d6 0x83c394885d03c6 0x30418e832300a2 0x218417380c301e6) (w 0x22743fb8235023e 0xb4442a40c38192 0x1ca402482410cf6 0x8d4060831f0052))))))))) (q (q (q (q (q (q (q (q (w 0x2184061862b10ca 0xb445804029823e 0x12642f830103ba 0xc0c532838d13ad) (w 0xa4173885f0092 0x217c50788628053 0x21940148a848093 0x47c43080c30c56)) (q (w 0x834062811a8053 0xb9c02483048187 0x21943158c0d0052 0x47c43082e70cf6) (w 0x14e2014c029170a 0x25cc46140498b82 0x2192076c4b7018b 0x47c4308679145a))) (q (q (w 0x19c09740298052 0xa60148862823f 0x8d60e281c319e5 0x219442e84ff0981) (w 0xc760e186230c4a 0x318c38b83750635 0x13fc59188650f2e 0x165c682885d09f2)) (q (w 0x7140e1831d0c6e 0x216c2d18c5c863b 0xa44298101063a 0x130a18ec4070242) (w 0x219427f831f9482 0x16b431b86230202 0x7140e1831d10b2 0xc7a18ec02910a6)))) (q (q (q (w 0x794653436b8202 0x1da45798b2310b6 0x216427f83f5097e 0x1894263886510ba) (w 0x18dc31e86130c46 0x70c18e87f70b52 0x1e545128a18863b 0x13062be83f50a06)) (q (w 0x2164263836b0fed 0x219442e84ff0982 0x18f431b86230c4a 0x29da1b5c1c50386) (w 0xdac42944c183d2 0xdae18e884f0052 0x8a403585a710b1 0x40418b87130dd2))) (q (q (w 0x213c0e081c50386 0x214c1b58571063a 0x169c50845038052 0x15c43898af30b1e) (w 0x6bc42c472986d6 0x6c41e041af8b4e 0x215444ec3610ec7 0x41c1ba8831035e)) (q (w 0x70c394831718da 0xdac18e884f038a 0x140c3fb802910a6 0x6be3148a968053) (w 0xb445ff431d8bbe 0x217c1b083bf1612 0x2584324885f17f6 0x19e4014886110ca))))) (q (q (q (q (w 0xfb2014c02910c2 0x18a4338436b88de 0x1ca62ef85d48a07 0x3332461c1b116d9) (w 0x245c3e9435186a2 0x24ae61a8b3114ca 0x27da014c02910c5 0x1cc09d4a118722)) (q (w 0x179455b4a23822a 0x29062ef8c14945b 0x217459189e30fb9 0x166c2c7885910b6) (w 0x1f762b881c30b4e 0x70453089650469 0x21924b2c02910a2 0x19fc33c885512d6))) (q (q (w 0x218c60e885a93c7 0x278c42e4a5d8c7e 0x248c11a88530ae6 0x270c3db863110c6) (w 0x29740148851151e 0x1eac06b84b709ce 0xa442881c7038a 0x150c2738a90846b)) (q (w 0x21742e2852b0cae 0x15c42c0857b10b6 0x2154500881693c7 0xbec15683b501b6) (w 0x1bb434d8b4705ee 0x7044f186310f7e 0x7143d5863f10c6 0x1fdc0148851038e)))) (q (q (q (w 0x6dc1e043b5846a 0xd0c1ba83b110aa 0x6dc51b897e94bb 0x214c4b0885f1402) (w 0x205a51bca5d18da 0xa44288a2f191e 0x213c4b0886314bb 0x8d611a87f7076a)) (q (w 0x4fc09d80870991 0xfbc2e2865c876b 0x139c0b9803108e2 0x2182018c3d70966) (w 0x19244f14235846a 0x19e452e8865109e 0x18c43fb867f10aa 0x8d438287b5151e))) (q (q (w 0x2184014885110c6 0x1604584885a846b 0x11c451b884e88e3 0x1fdc06d8343102e) (w 0x2a3c17d82f70c62 0xa442881c1038a 0x1a6c3d587b70c7e 0x1d843ab89730e2e)) (q (w 0x71c0e28861046a 0x277c51741c190c6 0x273c52241c78e16 0x11c63ee81c0846b) (w 0x20c440b81b10711 0x21641fa8abf1542 0x1894432885d098e 0x18dc31e86110c46)))))) (q (q (q (q (q (w 0x217c0e281c308e2 0x218c0e0802910a2 0x303a014c9650fee 0x1f7431b41c38c4e) (w 0x19f44328623038b 0xa60e0802910aa 0xa442986270389 0x1a6c3cb40298382)) (q (w 0x7162f38b288383 0x12da1c4c6410e8d 0x163c5204471938e 0x1f761a189e08f2f) (w 0xfb23fbc5cb12a9 0xd0c17b4817806e 0x213e1b38b089063 0x2002428c3671389))) (q (q (w 0xf3438048019076 0x114e1e684528e03 0x1c0a294c3cd0a51 0x11b466d4703879a) (w 0x214e63c88009077 0x310242acc731001 0x15cc59048598c52 0x217616a8b8690b7)) (q (w 0x2bf22b0c6250ac1 0x164c669485f8c5a 0x218e2ca8cd690c3 0x3ea3ddc5730f75) (w 0x160c5ae40fb8322 0x25863158bd890cb 0x33024b2c62917c9 0x29fc40049e38576)))) (q (q (q (w 0x29062c98cd0946f 0x15b252ec1ad1689 0x31222b4c5690c26 0xbac4b4456d8c46) (w 0xb262bb82c892d3 0x2f024b2c44b12c9 0x166c6724a6588b2 0x29761b38a5c94ff)) (q (w 0x2a1621b8035137d 0x2a3e2bd858111d1 0x2a4643d807711a1 0x2ff255bc1dd1741) (w 0x12ca006c007001a 0x126402f8ce91692 0xa420d841f0936 0x13a4276844695bb))) (q (q (w 0x28862938a2095fb 0x30da580c0111769 0x324c25c4b07960e 0x29143ee87a89643) (w 0x1edc4b987850f5a 0x1c32598c57f0c62 0xa1419680b7171a 0xc5c11382fb05ee)) (q (w 0x1c5c376869b143a 0x1c3601481fb05b6 0x1c34113826105ed 0x7ec16d86ed0d36) (w 0xa4c34482268e1b 0xb240fd8577171e 0x2e3405b868c8d13 0xbec29d83170046))))) (q (q (q (q (w 0x1b944e187851246 0xc3428a82db0dce 0x7ec2bb81d10a4e 0x6417d4b458052) (w 0x145416d869b0e1a 0x11845b9470d861a 0x1c343c5853b0a72 0x1e645a28229044e)) (q (w 0x7ec2bb86f70d32 0x74416d86890a4e 0x1a2601482c90b66 0x2daa34cc6450e91) (w 0x98c344869908c2 0x1c343c5853b0a72 0x16cc5f1830d0a2a 0x15dc11482270592))) (q (q (w 0x177234cc52703f6 0x114c3d5470d8f46 0x2d160eb82fa8f47 0xbfa398c0290e61) (w 0x139c1a184b7138e 0x2cd25a3c6570cb2 0x20e43118bc91936 0x13e427f85011182)) (q (w 0x4045684b499176 0x2db644c87ff16bb 0x2e165ad85e10ac1 0x2e1e32584f31375) (w 0x263c3088c0f1685 0x2c8a5dac36d1376 0x22d4435889903f6 0x72462384b49783)))) (q (q (q (w 0x2f044ea8a5b0192 0x28e429386910f1e 0x169c45b88b51166 0x15c42d4858f0b36) (w 0x2d245b64bc186da 0x18dc26b80c901d2 0x139c1b68bc113e2 0x1d645914b6d976a)) (q (w 0x2f0666f853a976b 0x1d741c987430f0e 0x2f362938a450eae 0x13bc5e64bd989ce) (w 0x15c45b6881f1472 0x163c45b85a910d6 0x169c459859b116a 0x2ff6237865e97cb))) (q (q (w 0x1db435e8a7b0251 0x29ee080881f01a6 0x2db453d8b490985 0x2f944f888990202) (w 0x11b440b4a7b8ffe 0x24fc2a18b498a8a 0x291445a8bff8b8a 0x13bc50c876512e6)) (q (w 0x22dc46088b307ea 0x184c3128623098e 0x2f9453d86370c7a 0x2bf253dcb6d103e) (w 0xa452284b919d2 0x2de63158b7896db 0x2b92499c9330251 0xcbc1894be58202))))))) (q (q (q (q (q (q (w 0x298c2ad432d865a 0x1562144c289050a 0x298e293832f87ea 0x140a606c1010255) (w 0x285442545038c92 0x225440888ab121e 0x1cc106823e982b 0x30de2c0887e986b)) (q (w 0x12fc07c83f91415 0x1312505c0290986 0xb8c18b4c4187ea 0x1abc06f4c47820a) (w 0x108206fc0290d02 0x1abe1f984bf08f6 0x32fa62ec25f03b5 0x130a57fc10115fe))) (q (q (w 0x13fc4264c699906 0x67c40a4c6d8a02 0x6543ec47db8fb6 0x2b323edc7db031a) (w 0x2b36314856f0b76 0x404082810901bd 0x31e61078b0498e7 0x1edc34d87850f01)) (q (w 0x320e06b86310f7e 0x5c4152827b19d9 0x6060c1818102de 0x9ee1c181070631) (w 0xa9607e85070985 0x1a3c645c73d07f9 0x4b4094803f01aa 0x12e207ac02901ea)))) (q (q (q (w 0x1bbc34280d507c2 0x3dc02283fd0e72 0x31bc07a81750632 0x1c5c35e8973123e) (w 0x1efc3db87b50a0e 0xa407e863118d2 0x1414284899481eb 0x64409643e18052)) (q (w 0xa40a5450781fa 0x58601481608297 0x2cfa3d8c0290f61 0xa43404b3f8052) (w 0x1601480048d03 0x1a3a342c0290d09 0xa4343468f8052 0x1a36014868c8d0f))) (q (q (w 0x1be237bc0290ded 0xa437946f98052 0x1a7e014869e8de7 0x2652126c0290499) (w 0xa415749958052 0x1bee01486fa855f 0x2ea25d2c0291749 0xa43924ba98052)) (q (w 0x316e0148c5a8e4b 0x33a2649c0291985 0xa40ec4ca78052 0x76624b86068053) (w 0x3306039820d0481 0x90a661c68d0ded 0x1fba668c5ad010e 0x111a669c8e5093e))))) (q (q (q (q (w 0x170a66bc4b9194e 0x149c510853908c2 0x1a04350446183a2 0x18dc31188ac99b7) (w 0x2822672c9f119bf 0x134c67d4ce98c46 0x33b64b98747096e 0x1f0c46880730285)) (q (w 0x149c6324cf3940a 0x188c31288fc98cb 0x33ee080893299eb 0x129c2ff4cfd81a6) (w 0x1a3c2234d018b96 0x13d42798cea9a07 0x12641f9841a9a0b 0x34264cf87f89a0f))) (q (q (w 0x2a5c26e849119d5 0x25544ab847317be 0x2f244068bfb06c2 0x1edc619830897bf) (w 0x203c3dd86310392 0x15dc5ef86170c46 0x2fec18e8d091012 0x17044ab84e7101a)) (q (w 0x2c24403836112aa 0x156a5efc3610c92 0x1c5c1c983170c1a 0x1ff449a87f49867) (w 0x34261ba8391072e 0x2ff2685c5c50c0d 0x192c27b4bfd88da 0x2a5a686c6590cbe)))) (q (q (q (w 0x1fc3bf41c5838a 0x904015823a80ff 0x9fc13e81728eff 0x9fe52f856882e7) (w 0x343e13e82730785 0xfd41fb8ca708a5 0x1ace34286b29a23 0x644689c0fd1265)) (q (w 0x345605b80de8323 0x345e27e84fb0e95 0xc8440182071455 0x2c5e0758b169457) (w 0x340a644c3491911 0x18b44654d1987b2 0xb6c08083149197 0x16e42df86589a37))) (q (q (w 0x150c40b85449a3b 0x13602684029a3f 0x159a690c4290a85 0x1cbc1fe4d238b0e) (w 0x2ae43df4d258e96 0x41c3b54ab9997e 0x50c06081449a4f 0x34a62738ae48287)) (q (w 0x29e2695c1fb1439 0x35c0764a7983f6 0x12d61eb84b49a5b 0x195a697c6bd0255) (w 0x241468e836709ee 0x16e4228844b0b7e 0x34c60fd822a8897 0xbdc1bf826b0d11)))))) (q (q (q (q (q (w 0x248c4e182db1a56 0x1e1429c86e50726 0x15dc29381d10dce 0xc8c62a83248d13) (w 0x34d64b189109a67 0x131c4708d379646 0xf6c5e64d398c72 0x24145698d1c9a77)) (q (w 0x3154191425784ae 0x89a62ac2e70652 0x18a43374d1d8d12 0x322e3478c8a9a7b) (w 0x242269fc10118d1 0x7b42a14d418cf2 0x39c09d4d438a8a 0x351608284c281cf))) (q (q (w 0x351e2de85bb0ac1 0x351c6a4c67f1201 0x23b26a3c44b1176 0x11ec6814c25984a) (w 0x106c05b845909a2 0x12e425984bf098a 0x116646685af07b6 0xe46128d4b80ca)) (q (w 0x21e422783f10806 0xc1a01cc8ed11c2 0xb9c1ed84b90192 0x89c0e481d11122) (w 0x1d1401c856f03e6 0x1ef43768973123e 0x18c43df87b70f6a 0xab42de85bb0c5a)))) (q (q (q (w 0x1644470857110f2 0x163c480858711da 0x13c43a540399a8e 0x309634380df09d6) (w 0x24222d7c8cd0b5e 0x7cc18a8acd06fa 0x94c623810505c6 0x2412466c5bd04b2)) (q (w 0xfcc46685af1662 0x1c5c22c84b90966 0x247c3db89730f7e 0x32fc3de87450f6a) (w 0x1ac032805f07b6 0x22ec2c888e10ae2 0x163c4808039114e 0x112c6a3858711da))) (q (q (w 0x19ec484403990f2 0xe411581f3159a 0x15c415685bd04b2 0x32fc3df86ed1176) (w 0x23b443c858f1202 0x112c1298d470b0e 0x107c02f8d4a8073 0x15c41ed803907e2)) (q (w 0x1edc4b9859111c2 0x1ef43a287b5123e 0x23b42c78901197e 0xe643c8d470b0e) (w 0x22ec6a385971a91 0xc8201cc0390896 0x14c20240658226 0x94e1bc899480a7))))) (q (q (q (q (w 0x96642d84bd0631 0x1166132826b0a71 0x16be225867f1175 0x16f62d789831201) (w 0x2424225867d1175 0x34722dec5bd0cf7 0x23362bb81fb03a2 0x8b2598c3db1441)) (q (w 0x13e44884d1d839e 0x1b666d806c9a8f 0x336e1fd81090989 0x247c01c8d4711ed) (w 0x35361d185129a97 0x19b43378451089e 0x353e2dd85bf0c46 0x353c45381fb1a71))) (q (q (w 0x166c476803911ee 0x188c33684f90b7a 0x1caa01cc5bb0b7e 0x25544824d399a96) (w 0x69c69c83b90686 0x112c45d82ad0b72 0xe4406490586ea 0x188c337866d120a)) (q (w 0x19ca01cc5bb0b7e 0x3522482c5bb1a8e 0xe622588bb0072 0x22ec01c8aeb1a91) (w 0x240201cc5bd0896 0xe443c85af0b52 0x2e0418940398b7a 0x7ec12c8afe8b5f)))) (q (q (q (w 0x1ed41c987bf0e2e 0x2bfe33e890884b3 0xe622588bb0072 0x2f325c0c6170605) (w 0x35343374d398afa 0x72411d4bf997f2 0x352e0e482fe9a8f 0x106a6a6c5a90b79)) (q (w 0x21e229bc53714d2 0x7ec69b4a699a9a 0x13e428983a3114e 0x16fc311866f0cda) (w 0x29a4228844f0b76 0x23dc2cd88ed15d6 0x22ec57f85bd0b1e 0x1d14432444b8896))) (q (q (w 0x23b44708cbf0f7a 0x21bc2c3859110f2 0x125c300844b1202 0xe42dc85bb0c06) (w 0x25cc06b8ace94d3 0x95c44886310f6e 0x2bae225890111c2 0x16ec2df862b1511)) (q (w 0x167c57588ec9513 0x16ec30085710b56 0x32b2476c0390b72 0x1fac575c067034a) (w 0x29e442347eb8956 0x23844828375072e 0x1c5c35e891f0fd6 0x180c31887bf0f6a)))))))) (q (q (q (q (q (q (q (w 0x16ec01c86010ae2 0x21e422589010b72 0x23dc54488a711da 0x112c4808d4114d2) (w 0x15722dcc80d1176 0xf8c29d47eb967e 0xfec42d480d83a6 0x19fc2dc41fd83fa)) (q (w 0x1a3a2dcc44b1202 0x2fe243cc0f901fe 0x114422785bb0b7e 0x31ba2dfc9090c56) (w 0xccc0a848e1807e 0x15be316856e91db 0xdd41cb8935108d 0x23de2258d48908f))) (q (q (w 0x16fa482c0e90769 0x22ea2dfc67b0cc2 0x1ec073490991ee 0x29a62808c1681cf) (w 0x95e44882571211 0x19ca448c1090d0d 0x113c2dd89a90a26 0x211c2dc803908a2)) (q (w 0x1c5c33d88f71176 0x16fc45386310f7e 0xe6225890104ae 0x95e68b83df0d21) (w 0x112e14582930ab5 0xbdc11382d9179d 0xbda227c69b0dda 0x16f2228ca1d043e)))) (q (q (q (w 0x4aa01cc0390ae2 0x8aa2dcc05d01fe 0xff401f85bb808a 0x12fc0218d148b7b) (w 0x18c43da891f18d2 0x74c11645bf9002 0xfec26241d38032 0x136a33dc8790d1e)) (q (w 0x11942594337866e 0x1aac3d5446587be 0x1772125c5b70496 0x87c58c885b0902) (w 0x1e7c3d38b730f76 0x12145054691971e 0x14343824b0e96 0x2822242c393123e))) (q (q (w 0x2dda355c5df0c52 0x1ac61348478c5a 0x131402e85ba90b7 0x92a2ddc8790d1e) (w 0x13445d2424b8b6a 0x29141fb8a65178a 0x1e144b9886507b6 0x3543de87450f6e)) (q (w 0xf7c25944d188fe 0x340a45dc447114f 0x7ec1648c470b66 0x8845be86ee91ef) (w 0x322c1fe8c470e72 0xf6c1f188e111ee 0x12e46068a0d08be 0x1efc35e8717096e))))) (q (q (q (q (w 0xe4c3db878512e6 0x130c637847f10a6 0x18c43da891f0202 0x11fc2688c8a90a7) (w 0x345a268c0cb01aa 0xab444d49018d0e 0x2e545b2838f0642 0x226e45588bf1096)) (q (w 0x1edc4b984e9096d 0xd8467349098c62 0x14ec5bd87aa94cb 0x1e143da84b109a6) (w 0xb9253cc0c90f6e 0x207a19bc60b066e 0x2a26417881d163e 0xb9c0e48bdb1961))) (q (q (w 0x226441c830b1182 0xf0c2fe802c95ff 0x148c0d68955092e 0x2d5c41b889f115a) (w 0x2a242668aff172e 0x29e419b87ab0c82 0x14bc179862f14ca 0x1ef43bb87bf0dda)) (q (w 0x12fc1f88c6901e6 0x32431887b5123e 0x20b40d6889a94f3 0x29e444dc8bf1096) (w 0x24240698123024a 0x2034232868d090a 0xbcc090852710b6 0x1efc37687b50cfe)))) (q (q (q (w 0x1d143db878512e6 0x3e407986310f7a 0x216e63480fd01fe 0x22b2484c9d31181) (w 0x2d5c4a488fd1636 0x19e45328a891212 0xca253cc4e701e6 0x29e257fc62d071e)) (q (w 0x3f433f8a7989de 0x31a43db8973096e 0x212a5bbc63110b6 0x23ec45588bf15fe) (w 0x3cc33f8b7715ff 0x2dde42d8c6901fa 0x8a411682830409 0x2f3e532830a971f))) (q (q (w 0x72406980c90cfe 0x35434286df171e 0x216c5bb812501f2 0x1efc3768c6901fe) (w 0x3f442d8aff0c62 0x216e33f8c6901e6 0x2e5c5d0803301dd 0x2f6e28c8b9896ef)) (q (w 0x12dc506848501f2 0xe4c0fe885b05e6 0x149c232880d0f6a 0x18c43db89730f0a) (w 0x32c27d848497f3 0x7f4406846517f2 0x1e144b982f30a4e 0x18c43da83930f6e)))))) (q (q (q (q (q (w 0x21e457e448590b6 0x146427e8b9917f3 0x18c43db8973096e 0x1a3c02e812a984f) (w 0xc1fe4cad90f2 0x21e46568739098a 0x309a656c4470dde 0x7245d04ce79172)) (q (w 0x339c6138b7d114a 0x25cc25c83e30f0a 0x2bfa673c6310f6e 0x11fc28584c501e6) (w 0x240c65687b5123e 0x117c1ed83e319ce 0x1af425b84b9141a 0x247c3db89730f7e))) (q (q (w 0x8a2285c6310f6a 0x1742628aff808a 0x4945c74cad81fe 0x134434284c50dbe) (w 0x247c3df86ed195a 0x339e06580d50f6a 0x34c0648bcf117d 0x19fc2858ce70392)) (q (w 0x2eac318885b090a 0x3240698ce70392 0x19fc42d84850a16 0x208418544858c62) (w 0x14ec06480d30392 0xf241e688af0972 0xe121e6c78512e6 0x111c1708723054a)))) (q (q (q (w 0xc5c34282930cd2 0x964164867b08ca 0x1c5c29381fb03fa 0x1edc3c289730f7e) (w 0x130c637847f0726 0x18c43da891f0202 0x96642980cb01aa 0x1a7c1f087230709)) (q (w 0x73407a828508ca 0xc6430682e10456 0x2d7c02e8cad07ee 0x1c5c12c84d103f2) (w 0x1e144b987bf0dda 0x31bc23f88530f6e 0x1ed448f81010986 0xd7c53a405d8c62))) (q (q (w 0x22e441487ab0392 0x1742db85b516fa 0x121442980c901a6 0x1edc3da8785079a) (w 0x2fe202ec67f0c62 0x3d625b84b907c6 0x2dd212cc87710da 0x96406480d31846)) (q (w 0xca4316887507f2 0x3cc07e8833071e 0x19fc4358c69097e 0x1ed448f87b712e6) (w 0x96602e88690c62 0x21b425c83e3184d 0x18c43db897310ee 0x30e212cc25900ba))))) (q (q (q (q (w 0x21ac43482590192 0x1a2a12cc05d0cfe 0xb8c0cc818f11da 0x1a8c347806f01ee) (w 0xf8c47084470d8a 0x3034506845f07b6 0x11fc25b84b9125e 0x3de08084c318de)) (q (w 0x19ec23284fb088d 0x11fc43b886d0a4e 0x247c08084c318de 0xa961cb8502831f) (w 0x13e42808a9d1066 0x32c0c7887510fa 0x40426180f701aa 0x25cc3c2891f04b2))) (q (q (w 0x1ed43de87170d7a 0x21ac31887bf0f6e 0x19fc02e886d10ee 0x32c433c88c080bb) (w 0x74012822903e6 0x1efc37683f50e62 0xf2c07f80f901e6 0x117c3da891f097e)) (q (w 0x1edc4b984b70972 0x20e408088990c62 0xb920c7cc6901fa 0x2e3c3d581db048e) (w 0x316c36f86d909a6 0x1a34229806b07e6 0x40443c87310d0a 0x12fc1e580ff01f2)))) (q (q (q (w 0x15aa12cc45f123e 0x22cc114858b03e6 0x9641ee801d004a 0xfc445b862d0a56) (w 0x22e445a891f097e 0x63a172c1011132 0xb94080889905ce 0x1edc4b984b70972)) (q (w 0x1ed43df86ed18d2 0x22b20c7c2f30c62 0xb96450881d0d3a 0x945c983b70459) (w 0xf2c1fa8731003a 0x1412582588653 0xf2c07f80f90202 0x2e4a12cc91f097e))) (q (q (w 0x63c1948259034e 0xbcc25b84b908be 0x25cc3df86ed0d7a 0x1ed448f84bf0f6e) (w 0x31a407f80f90c62 0x12fc1e58afc831f 0x148a194c7b5123e 0x12cc39883b788ae)) (q (w 0xfd41fc8329079b 0x1bb45e781c9171e 0x1ddc3db89730f7e 0x92c34286df0f7a) (w 0x247c25f83cb000a 0xca617986310f6a 0x76c11582450409 0x22fa1f0cb8f18ba))))))) (q (q (q (q (q (q (w 0x49443c867f0652 0x32406980d50246 0x3e4080805d031e 0x12fc1e58c6901fe) (w 0x63e31887b5123e 0x19e44268b651159 0xca61b084e712ae 0x2e4c1168187055a)) (q (w 0xfd4398801d004a 0x4043df86ed0d7a 0x31a407e80ff01f2 0x1ed448f84bf0796) (w 0x25cc25b84b908be 0x40453c86310f6e 0x12dc1d68c6901fa 0x121631887b712e6))) (q (q (w 0x3e412c83f50e61 0x247c25f83cb01fe 0x2cb4425425988be 0x9411481f31156) (w 0x12e42428259003a 0x1efc37682f3096e 0x40407987b712e6 0x18c43da8c6901fa)) (q (w 0x2ac5a683c284b3 0x91417480991282 0x76c133830904ba 0x1aa417981c918ba) (w 0x20dc0d683610f7e 0xf32055c039172e 0x2ac11682ad0652 0x2e5c41b881d035a)))) (q (q (q (w 0x1ef43bb87b712e6 0xf841fc83f50d4e 0x1a1436f868d0db2 0xbcc3df86ed0796) (w 0x18c43da891f097e 0x35409181251136 0xeb412c80c901a6 0x3e407f80fd031e)) (q (w 0x17463480f30202 0x2ae31887bf0dda 0x92c5d9847b088d 0xf2443c80050e62) (w 0x63e25e80f90202 0xbcc0c785191725 0x1ef43a287b500ba 0x1af42dc80ab141a))) (q (q (w 0x12dc25c845f0f7e 0x2f6c31887b712e6 0x18c43db8973096e 0x2de4460418f8156) (w 0x19fc5e188991072 0x40405584f909fe 0x2e5c172424581fa 0x9141d684ff1136)) (q (w 0x18c43df86ed00ba 0x3cc06980c90156 0x63c09280fd0202 0x1a3c62e8cac848b) (w 0x2aa12cc6db0b76 0x192441742678a2e 0xca64c78c1d06da 0xf82242c6470f55))))) (q (q (q (q (w 0x1a1434686df0db2 0x140e28f812c89a3 0x142e02c859d086d 0x7ec6988c5d0451) (w 0x15ae3468c8b0db2 0xf64459850b0a05 0x1af445a88b9088e 0x964262847f07e2)) (q (w 0x35406582451902 0x1bb43da891f031e 0xf5c179805d0f7e 0x1edc4b982670966) (w 0x133405584fb0c62 0x96633f81210c5e 0x1bb45af8b7b1959 0x99e3da891f0f7e))) (q (q (w 0x142e45589571159 0x16e61148c5d0455 0x16ee4508b9711e1 0x2e545ba82e51155) (w 0x156c149838485cb 0xc6418b860d05c2 0x1a14645872303f6 0x1c5c5ca82e504ce)) (q (w 0x247c26283930f7e 0x320406483ad0f6a 0x99c035850284cf 0x11fc12c84ff0a02) (w 0x3540658245098a 0x247c055818f01a6 0x18c43df87b50d7a 0x103439840ab80ba)))) (q (q (q (w 0x69c097418f803a 0x12fc07c80ff031e 0x1af4436805d18d2 0x117c3da891f0f7e) (w 0x1edc4b984b70972 0x1cca122c0ab0c62 0x4ac23f801d081a 0x740974259898a)) (q (w 0x1efc35e8c270a32 0x1edc4b984b9096e 0x21b412282678c62 0x5fa122c0ab10ee) (w 0xa5c027825b02b2 0x2d94190836901ca 0x21a44198b75071e 0xd7c079810101fa))) (q (q (w 0x283412c40e58072 0x12dc25c845f0986 0x20cc0d680e482ff 0x13bc40c40e581fa) (w 0x914435817f01ca 0x21cc43b886d096e 0x25cc3df86bd00ba 0x18c43da891f0f6e)) (q (w 0x19fc43542458156 0x206402e887301ca 0x396055824501a6 0x130c54e869d10f9) (w 0x914069881901ca 0x21cc31887b5123e 0x1c7202ec05d0156 0x2cba055c34d049a)))))) (q (q (q (q (q (w 0x225a072cbd106c6 0xe3c33c8245863a 0x282c33f888d1106 0x247c25f83cb01fe) (w 0x404440888f0f6a 0x13a463480fd106a 0x25cc25b889509da 0x2e4a126c6310f6e)) (q (w 0x1af425b824d0a42 0x18c43db89730f7e 0x2a5c2fc8b62849b 0x225444b83670c56) (w 0x295424b86790862 0x13a45a9852307ae 0x225212cc38f035a 0x282c4468679048a))) (q (q (w 0x223c33f8883071e 0xf2c07f824d01aa 0x18c43da891f097e 0x3f441a81011102) (w 0xf7c540424598d2 0x25cc2978259048a 0x48431784cd0f6e 0x20d4080888107e2)) (q (w 0x19fc4418a4701fa 0x12fc634824d0246 0x1ed448f87bd0eee 0x2bf41e642458c62) (w 0x9141f083f507f2 0x1a1434686df0db2 0x354091812510f2 0x1efc376888f049a)))) (q (q (q (w 0x1ef43bb87b712e6 0x31a407f80f90202 0x1ed448f84bf0796 0x19fc1a641238c62) (w 0xbfc38f82dd08b2 0x744346853114e6 0x1efc34d83e31906 0x31a407f80f90f0a)) (q (w 0x1ed448f84bf0796 0x25cc06b84b9145e 0x4ba092c6310f6e 0x494122c18f0a42) (w 0x35c25b84b909da 0x3e407f83cb0246 0x1efc35e8c69097e 0x1ed448f87b712e6))) (q (q (w 0xd9c1e041238c62 0x22541cb81ad024b 0x99c523867f1106 0x22144478835112e) (w 0x17409184ff0a02 0x3cc16c8970849b 0x32d45cc87ab114a 0x16dc2da8845120e)) (q (w 0x35c25b82670a32 0x140427f824d10aa 0x1efc35e87b50246 0x17431887b712e6) (w 0xd1c0ea82fe8247 0x19e418e887e849b 0x21d433f886b071e 0x12e422f83e31416))))) (q (q (q (q (w 0x21f43da891f09d2 0x18c43db8973096e 0x20cc080886901fe 0x35c1338c6901fa) (w 0x174436887710ce 0x3e407f82450246 0x117c1338c69097e 0x21dc06b84b70972)) (q (w 0x247c091886710da 0x1edc3da86bd12e6 0x17602e86310f7e 0x9da122c0750ef1) (w 0xf8212cc0e906be 0x1ab43a586d30dc2 0xb9607489d484ef 0xd8e3d5830f0b71))) (q (q (w 0x114c36986e307c1 0x134c13b43698a52 0x134405e83690f56 0x1b64269836284ef) (w 0x162c670436388a6 0x1cc4012822886d3 0xe160c783f503f6 0xf361ee83f31a05)) (q (w 0xf34347868d06c5 0x4141c2818f07ba 0x22621b1c45f0086 0xf8645f881f05ca) (w 0x7de1fc81f71329 0x207a218c61f0655 0x1eaa294c8bf1212 0x19fc29445318662)))) (w 0x14a633c84ef09ce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(5,1053962173398220933),(6,995384038536683655),(7,1053962173398220935),(8,1053962173398220947),(9,810728206269186100),(19,130868728892618215167950853),(20,3456759802112509794809503356645026060241616900),(22,71637415128356456089854150),(24,841875700496408561572904149140),(28,235),(35,128450951049373550557331463),(36,13135149190774271000612),(38,113263121064073),(41,126457663250583),(46,92367097757721),(50,855784545655709849),(54,178283313818643190094904737796),(60,8560081976655388745861),(63,60754758119759446761586712),(65,9150305720623023947921),(71,24483625863555102776827908),(77,1053948427824783505),(85,32038895677780574146494492),(95,15975105562108967944211),(97,55314591999054208163840151),(98,22885113960),(104,10330415389101976133654),(111,163423802254450952530827460612),(114,77078097798422107887231133),(115,6235720159176139391109),(118,66527433555988),(122,841831266974871994550360137748),(123,4783975407861244568791948342761576232388861972),(125,86441664383096057816621070),(142,100066162573463),(143,10330361346455935025169),(145,756671264831381529),(146,1139516821348810909),(161,972865490711109768),(165,2150128559605231334346751075393563),(167,10404368998033204142103),(170,1270082716897075218),(171,63475173286816934754680979),(175,250092300385911634847986851862),(176,3166850113202627131669033295454382120826470417),(185,8744747577974843482260),(191,6937425968304303876740808297332756),(192,38884422116382780138394144179387285652),(199,247610980067397176060280905734),(200,423374101181308948),(215,1148557009174192318),(224,2941237),(225,16711606441),(226,77078356160948071067795645),(227,20737073181),(233,89464348029139843910115333),(236,129757942775889),(237,10773348927599370608644),(246,887308094182588581),(251,17614360255191490719705165482711916583),(254,13208413748962577948679),(257,7261830578286269596025549368918022),(258,10847144912193109417990),(280,58337681405923517195878537),(282,196269604307017),(290,9298064320797154025604),(293,15238812103562534223890),(294,11363649248705133256724),(296,1026924081684324520),(297,17614096554156082120668585983862038572),(298,1135011022027219100),(299,126045126993568561642569794),(300,564567155955470666312765907097),(307,36573917221512751438045204),(315,169913210370179860197058904953362888595377596742871648130819997700),(317,1396185707164516383),(319,589330189420618157237992784041),(324,886458763716739078921877053478),(338,9408979015306088816799),(340,77077212210581484134981782),(341,1531362974144831556),(343,14905446628855839596585),(351,1053948426348372113),(356,13208364209366676987945),(370,1139511323186667673),(398,140204712976574),(399,423368604898344982),(400,104465886920854),(404,9335083946570127753244),(406,1396149423549374502),(407,13208364209916567371849),(411,8377635450273033844062937831333906),(413,124826092160020613624643610),(415,3837386691973973590038),(424,1031430430090764457),(425,227055459819545),(427,1053946228801650845),(433,309070329185815098779663677223748157285928420333920279),(436,9408879935013365792934),(437,130305551278212),(441,9408979016953410019488),(450,3300651863963010210227591049491471183862972422),(452,1878070870179274802),(457,3383655),(461,9408893446910551335048),(467,631425893670432554441829171358),(468,628947897528820497584986701972),(474,9150346256868162322580),(475,12986931216839199989792),(477,463926291855605782),(486,2150158270166432550494117516427270),(487,108311694327940),(488,109411205955716),(489,14631461010),(490,124804368744580),(496,7084364959953956814876),(498,11953940561512800755716),(502,112163609419908),(503,125358017388676),(510,12027736546106405347334),(513,113263121064070),(514,126457663250566),(536,9076820505846399418518),(540,103366241173637),(547,15053020595190753755202),(549,13208337187768711503919),(551,589409937122046760968407870430560546791460),(552,6288309566936781686715703032684585),(553,224307217989731),(556,13134550210374361653293),(560,901327946835089235745211514921),(562,13135613061535890161741),(565,130857454641328),(568,20737392660),(578,124836496411929454764834866),(586,631423777164660390964994629766),(599,1144045712428294318),(602,186930197921812),(605,27807802878564067291856908),(608,9335097462319832539309),(616,3300651863796856685990537217635618789364121604),(618,1585317101982449691),(619,135802303979668),(620,58035007098547253566505014),(621,15237560095721850101786),(626,9408830389920510238877),(641,1261060124143960072),(643,1261043631872221192),(645,8117436687227991081014),(650,1491011),(660,105565263962205),(662,15436906723),(664,1860040526267899954),(667,267426484283635819374929559620),(688,1121527164670107874),(689,131404995559591),(692,1071984270166769830),(693,221502997016559089918075834167429225614762821153767428),(694,17114800357),(695,8781690634857772146854),(727,886458763716739087169086742566),(732,6004316231099598000573751083728900),(733,8412584591855373287478),(734,6612798422729536300421297610293289),(735,299612925046594095316922966020),(737,200118431744044),(746,76171108339870595208839340),(749,1648378493358686254),(750,1648386740299874350),(757,9408884439714182586569),(760,1144045712428351662),(775,235303676428338),(782,70126147096801536703266948),(793,1535741218305245192),(797,136904701681880),(803,1819523526945357882),(825,140203706269886),(826,1035927980457377815),(829,123625283092449297627758596),(832,1751936540138848260),(833,11437553313091718209561),(834,1769950938648330244),(835,1787965337157812228),(836,89767428043307229095829545),(838,1823994134176776196),(839,1842008532686258180),(840,67797889199666280559451798621015908393),(841,27985149972),(842,3800452657685006196758),(843,28790472774),(844,7261835529744121302002566739337252),(845,3547445),(846,1148557008569802909),(850,1112492474201571476),(852,3547409),(853,140204712976606),(855,12619050184275017670664),(856,3186967),(857,163424406791147737239764647940),(861,3514649),(862,3547417),(863,3186971),(867,77076142159802075190575246),(868,3547421),(869,1148557005482770607),(870,3547423),(874,3219749),(875,3252517),(878,3186983),(880,3252519),(881,3350823),(884,3481897),(886,3547433),(887,14499618272979467206722),(888,14794766178158820032578),(889,1783483730447679532),(890,14942340130748496445506),(891,1819512527466643500),(892,1842030525603495980),(893,32038895664264827462058000),(896,222108194734179),(897,216060880781411),(899,2531625),(902,1783494729120989230),(903,2548009),(907,3547447),(908,8634116662475879710870),(912,3350845),(914,311992928795602618697247981598),(915,3350847),(916,631425590996300850455075225772),(918,3547457),(919,3252551),(920,247610980104290664207699984388),(921,2150183033198643116711202311913476),(922,3318085),(925,756685010740740136),(929,3481929),(930,3514697),(931,229256362475570),(932,237502699683890),(933,14610298737421724516418),(934,1801509128435875898),(935,1837537925454839866),(936,8412697195593711370340),(937,262470492148165809933201719312),(940,2941269),(941,1535779156154515488),(943,3984965149814021496868),(945,869299194304913561),(947,13134550210374361751588),(949,31435871654545605177688086),(951,900800198816596040),(952,864771401797632064),(955,3514721),(956,138548264091780),(957,1143994578694602878),(958,819735405523927094),(959,1044931881915957381),(960,881506399244266231986032812052),(962,3416421),(963,3481957),(966,31133566412661804285370376),(968,21103725755664602793293956060455157782),(969,24092852246),(971,140204444541154),(976,1765480330611507246),(977,15238848140609112014898),(978,7084373967159050666048),(980,107598382910851808959569961),(981,227057339220018),(982,126034354072493372836585513),(983,1026930674324283433),(984,51177427936563469212387987541813526534),(985,564565947324798962360032346260),(988,76473819410093227761827990),(989,544994935452770340),(992,1117012568181407864),(993,9150409303414520447096),(994,1396151622304153631),(995,8560329705973257527465),(996,1544768760739938326),(997,626466878999079603339101806748),(998,3383679),(999,1031423831812767891),(1001,106115624198304),(1005,86871888756769),(1006,139095536541757),(1010,103366240133141),(1012,8412584580857035210768),(1013,3991977687542609296293890848450006720660520964),(1019,140204712763580),(1024,548888),(1025,9408893420521936748694),(1030,13134550210374361489413),(1035,112163609419941),(1048,1387212592636117028),(1053,125359158239381),(1054,711649014467035166),(1059,1148557008704356535),(1063,1139548160047718557),(1064,139101979811997),(1066,22817562677),(1067,1035937877538168884),(1068,17114800359),(1070,1148524020469325969),(1071,1040432131183337631),(1072,127005338443912),(1073,136904701452441),(1074,12101519019901194674201),(1079,1148547662855143593),(1084,1842008533156159492),(1091,1144039663100477509),(1096,14647012062338903851012),(1102,9334921800490868269209),(1107,186923755470925),(1112,824258248953766021),(1117,1010261834662702205569900068930),(1121,70729281737441757120159897),(1122,9371972920119112179817),(1124,8412616116501197168692),(1125,1040432131183288470),(1126,38387195256937462955900969),(1128,1116972980930379896),(1130,1135032463845695593),(1132,9408879935012627415209),(1147,3992255357787822697983132766719908444970729476),(1152,32040039443471534716403716),(1154,74960079298658000182648982),(1160,188023401332809),(1161,22952075343),(1162,846776247090651269),(1163,1148546560793501868),(1164,69823140833611887920095368),(1165,1387141674270367769),(1166,869294245831483545),(1167,3383639),(1168,2810185),(1169,3383607),(1170,18740379517029239962648584),(1171,2287643992258695602198),(1172,28318010464902690997973752619012672195767316824068),(1173,1148546560793419936),(1174,1071984270166614182),(1175,1261038134381191188),(1176,315282212633387028),(1177,423355958836772884),(1178,1396149973036736543),(1179,140204713017564),(1180,188021186420767),(1181,1062970470419120180),(1182,130304208306228),(1183,139104932896988),(1184,1053948428495978655),(1185,7969862721992052097160),(1186,14094442945646938538046),(1187,13208364209916567396422),(1188,140204712886460),(1189,136903694819497),(1190,2810197),(1191,423388947205881876),(1192,1121526064084385918),(1193,136903694205000),(1194,140204713017532),(1195,1148557007965921461),(1196,1544786355409256480),(1197,23018897428),(1198,51681744683028),(1199,9408893446913168605343),(1200,9408979016955356176565),(1201,2941271),(1202,1148544912331448513),(1203,2287643992259098345492),(1204,1031423831812808851),(1205,1148557008704118967),(1206,7121154850469089558558),(1207,1148518521434792086),(1208,1148518522240098454),(1209,3416405),(1210,7121168378863580069916),(1211,3468402261008142565396),(1212,8596867351469420511256),(1213,8597047484457519939624),(1214,57429843203460139597349006),(1215,1053948428160475305),(1216,8006697660043565269044),(1217,17114800360),(1218,106115489931424),(1219,69825162952724),(1220,1387138925356941332),(1221,136904768684215),(1222,1121515067961434281),(1223,139103590645948),(1224,139104060145843),(1225,1031427680909017257),(1227,1148549312323993772),(1228,16711876791),(1229,103366241001619),(1230,1121531560635736217),(1231,106115624304809),(1232,846776247359185044),(1233,1148547662922252463),(1234,9408979015856314253487),(1235,1139548159443738805),(1236,1148524019664019609),(1237,139104999931965),(1238,544742282195181601953025523740),(1239,8117436686676557545500),(1240,1148522370866495638),(1241,855784545856962695),(1242,869295344739147911),(1243,631425893227580086235621040293),(1244,1148524019664150688),(1245,1139548159443640477),(1246,9335106464568734785710),(1247,70126110225834137407783044),(1248,1053947328648847525),(1249,3416373),(1250,139101979771037),(1251,2793781),(1252,1535756613347213332),(1253,306273915075067924),(1254,306275014788022292),(1255,2924885),(1256,3837377684774584614932),(1257,1148557007965823133),(1258,1139511323186667668),(1259,855784546259771542),(1260,1148546560659218604),(1261,140204444549336),(1262,1044953871007285272),(1263,3514709),(1264,139100838273117),(1265,8560158541147924627616),(1266,1139541563179573456),(1267,139104999669853),(1268,1139541563179573424),(1269,1148518522240155798),(1270,17114800344),(1271,1040442026653720711),(1272,16712007863),(1273,1044930232648499336),(1274,8560158544446727987336),(1275,106115624149152),(1276,1139538263033618601),(1277,27716730902),(1278,1071967223843987592),(1279,905329639316308104),(1280,1139516820409262233),(1281,11400556238304780271652),(1282,7969754636151019479173),(1283,86871619674145),(1284,1148557009711120606),(1285,56826647010267201814008213775407169540),(1286,186923352809492),(1287,1139539361270243502),(1288,1148524020133863584),(1289,1387141674270367780),(1290,1148518522441425049),(1291,100617461989524),(1292,22952271942),(1293,3837251568591855321096),(1294,1396149973036736550),(1295,1139539361270186141),(1296,107598235332395619655786537),(1297,6752269527285920596103),(1298,3514711),(1299,2582823423736159715350),(1300,89464348029142593159110694),(1301,77077654932443652016119958),(1302,1148545462221480112),(1303,22817447965),(1304,16712007911),(1305,1387199398496583700),(1306,107598124629397786098835497),(1307,36835787194388),(1308,1026930679088717888),(1309,8781695134059420057773),(1310,130857454665901),(1311,140204578291884),(1312,76473266007797407371567261),(1313,1053948427489239197),(1314,186923755470921),(1315,98966515687445),(1316,869299194304913565),(1317,106115489980583),(1318,22817251348),(1319,130857723297873),(1320,67102393593621030745907350),(1321,10330361346455935041553),(1322,1026930678283411508),(1323,1026930678417629238),(1324,8633945524590527905937),(1325,103366375415972),(1326,626468389160148870803238396049),(1327,8634116660276118233255),(1328,1387138925356941337),(1329,13208364209916567396425),(1330,1139514621720789020),(1331,7084401004151520624668),(1332,22951682079),(1333,15827774833589406449732),(1334,20871626774),(1335,103366375415941),(1336,99517749108884),(1337,1387137825643986969),(1339,9335097462319832473764),(1341,1139547607808778304),(1342,2793753),(1343,9335174023513095176360),(1344,22817644612),(1345,186933889433620),(1346,70126110225834137407889544),(1347,315282213841453078),(1348,54709649397322185169092636),(1349,414348759582031892),(1350,414348759850491926),(1351,1035953266741813289),(1352,74960817064825511073480744),(1353,109409930543124),(1354,1396151622304055327),(1355,1148557009711120574),(1356,1396220891536605206),(1357,100066027872310),(1358,139649251794984),(1359,138550680207383),(1360,69823686418461),(1361,846776246755106969),(1362,1121531562716373145),(1363,7969898751339095335045),(1364,7674606730971398152334),(1365,66499000599473590939918484),(1366,12101681162682389569606),(1367,22818234460),(1368,32644834507279763912294420),(1369,9187383865151929393300),(1370,136904768807128),(1371,9334921796642577686697),(1372,36573843420999817516859428),(1373,869295345209041056),(1374,13208945174268498190374),(1375,4685788276936067563551),(1376,1040450824827363480),(1377,7748766872050519959116362566647870),(1378,128655813984433),(1379,9335174023512826806453),(1380,77078356106902126760206496),(1381,139100369068205),(1382,77077544414117043620905126),(1383,186923755315220),(1384,51683220701204),(1385,106115557138606),(1386,103366241173525),(1387,1053948428361777309),(1388,12544812900801583775764),(1389,7084351434311667490839),(1390,462838519510496423441706004650627793494037),(1391,31435871794173687307223060),(1392,74960337616136971368841336),(1393,12654934849062871531528),(1394,463921344053166100),(1395,8633945521841279074461),(1396,1053948427959009437),(1397,1261038134985170961),(1398,12581165904211053658180),(1399,881489779466072385641662685252),(1400,1053948428294553759),(1401,3481959),(1402,12544812889798481444884),(1403,869299193432563872),(1404,1053948428294742176),(1405,1053948428294545553),(1406,1837526928325197890),(1407,89464347894028006462652423),(1408,8634058124478226407589),(1409,77078245219249011094184093),(1410,1148524020133937318),(1411,1035937876733272169),(1412,139105000005820),(1413,1139516820744831124),(1414,7010483411371250794591),(1415,1148553160883462334),(1416,124807187701924),(1417,8560320682280187363476),(1418,99135754491495030840434705),(1419,1031423832416788613),(1420,13208364209916567396390),(1421,1040435979809628310),(1422,869295345141809302),(1423,1148524020133961878),(1424,126043061030288249131016229),(1425,1612345298226061350),(1426,9408979016953141584053),(1427,9408947493957793226929),(1428,1139539361538744494),(1429,12654934852911363571720),(1430,869295344537821334),(1431,1148553159809417388),(1432,107598235332395619991330857),(1433,9335115476717939490980),(1434,77078097852481245260644511),(1435,138553767559237),(1436,76473192193778621430956192),(1437,37385341706262),(1438,27984953364),(1439,2150190453584585897409895756611588),(1440,1148557009710989502),(1441,9335079442970970595496),(1442,11363649242107861958661),(1443,9335178530949804883988),(1444,71335183677961896854094021),(1445,9150454357554480742416),(1447,186923352334356),(1448,1396149973036482579),(1450,15385134052158273372197),(1451,869299739899117598),(1452,129757943029936),(1453,981897982156210240),(1454,423388946198896660),(1455,207261633232903),(1456,1144034165945630846),(1457,9408708775685859311775),(1459,869298093987987519),(1460,22817767491),(1461,4021795574921199894572),(1462,6896281739058151410905390025973766),(1463,107598382910851807147368453),(1464,1396185707433091110),(1465,200118431744049),(1466,103366375415956),(1467,76471679358095995268432018),(1468,1148557008100057247),(1470,1603340298196131876),(1471,1139542110049312935),(1472,135802303979684),(1473,1396146124343336982),(1474,616564265785070720821954609216),(1475,139102919237789),(1476,1148547662855405744),(1477,9408708775685859303581),(1478,13208337187768711176199),(1479,6004321182859828938078344638955526),(1480,9334921795542864658580),(1482,106115557138460),(1483,1139516820879220884),(1485,96114251792847536963043358),(1486,13134568226422474448964),(1487,76473191982101192137539732),(1488,1139516820879220900),(1489,13134550210374026240036),(1490,2150158270771006118223683948429316),(1491,9335043396581295685780),(1492,4021732513529488326700),(1494,7969898756287098986646),(1495,8560194582591139094664),(1496,881489781753121847771413585988),(1498,1535784104560762918),(1499,9335165015761937146024),(1500,125358017388709),(1501,15680200863405396246536),(1502,257506036793989633953746812936),(1503,13134824933800324931652),(1504,59490174161313986950119928488872411177),(1505,16913006713),(1506,1603340298196131908),(1507,140204712624301),(1508,140204712566957),(1509,103366240927795),(1510,31435871794173687508795433),(1513,9076843046387410460847),(1514,869298094457880751),(1515,869298094457880735),(1516,66796988920401885345120297),(1518,9335169515514481582200),(1519,9408978994412616089624),(1520,869299194304913553),(1521,13208332683068297371689),(1522,3800443650485751324692),(1523,107598235323386769858469924),(1524,1585381974108504096),(1525,1117012568382709880),(1526,139103590383803),(1527,8412562074958963245224),(1528,9335178529859219923118),(1529,2941239),(1530,139101979713693),(1531,1878141249326121028),(1533,9408979016953410085045),(1534,139101979844796),(1535,9335174025162966974664),(1536,9335178501271581335606),(1537,1148555360443162783),(1538,77078356106901576333303976),(1539,136904835801240),(1540,23958618180),(1541,11437445232199360462895),(1543,16712122537),(1544,1035913682980986908),(1545,1531279404817391621),(1546,9297726496392966553624),(1547,188022797033503),(1548,846776247694631065),(1549,9408979019155184738476),(1550,139105000005852),(1551,1139539361538695328),(1552,1148546563343655089),(1554,17614157401381870244437316511660556292),(1556,9408979023553231331518),(1557,51678992842772),(1558,83019436367892),(1559,22884892694),(1560,227056064118857),(1561,1072180899670766655730818007062),(1562,8560113501852780404871),(1563,9371702663459204046949),(1565,7121298993149721706653),(1566,423388946198945812),(1567,51680603512854),(1568,188023401160726),(1569,2040039),(1570,463926293265350729),(1571,170427993604115),(1572,16712122597),(1573,1121526065091354820),(1574,136905708077208),(1575,136905708347544),(1576,1860043277731438630),(1577,9408979023553231331509),(1578,74357424264358147300638888),(1579,16711999717),(1580,4021795574921199894565),(1583,12654934865557425012774),(1584,9408893441963420016797),(1585,1148557009912316094),(1586,3837386693623442341908),(1587,463926291855605780),(1588,66527433572374),(1589,3984965149814424109076),(1590,17046945887),(1591,188021186420761),(1592,1261043631469543444),(1593,19949305399692064763060228),(1594,1062977069301235887),(1595,8560140525649903517832),(1596,9408879915220948369577),(1597,306277763567206420),(1598,32989040255005),(1599,140202632265903),(1602,1031427680908943508),(1603,140204511650014),(1604,1387144422915194909),(1605,252563344724350999821138575364),(1606,1148557007965921437),(1607,1139516819939500185),(1608,1148524019194257561),(1609,3456759802610970310560007358970267057571020804),(1610,140201625632927),(1611,1139548160517480621),(1612,1148557008569901229),(1613,1148557009710604447),(1614,4501446939737518915604),(1615,6235715653377287422097),(1616,7969862720892540469396),(1617,16711999704),(1618,9334953329537020305540),(1619,1842008535035191302),(1620,229265019519026),(1621,16712122473),(1623,8560081976655523029127),(1625,1031424932129874068),(1626,1261038135790534681),(1627,140204712624221),(1628,1878068121399910453),(1629,1387141674270367764),(1630,140204712960220),(1631,206716307021865),(1632,8560113505701406646407),(1633,262463237744553761983627837444),(1634,1387212592770359321),(1635,136904768561305),(1636,16711876809),(1637,16712122569),(1638,1031427681311695017),(1639,188025012019279),(1640,9187383869000824160409),(1641,138551888052305),(1642,1040435979809603750),(1643,6896281735733605420475958677643270),(1644,72241878047170969931948228),(1645,188023401013255),(1646,9408911461862038323398),(1647,1121523862778921014),(1648,1148545463832068262),(1649,71335183677961894706446504),(1650,136904767946806),(1652,1148557009912447198),(1653,981897982155882520),(1654,69288565126371709874699922422316285972),(1655,9335178529861501706414),(1656,12027736547755672788998),(1657,5030572427117177516946135622762616),(1658,136905774579814),(1659,170980366802975),(1660,423372453524709407),(1661,423368603690278932),(1662,423368603690311705),(1663,121502343282708),(1664,1139541563179376841),(1665,262470492037476332790507159556),(1666,9335047910074916995096),(1667,1477237857684365380),(1668,93701159728911094554992664),(1669,1139538264443191472),(1670,1139540461788561564),(1671,1067459227310989472),(1672,30226798274494133749325845),(1673,423355959239450644),(1675,1783483732930953282),(1676,2150158270770895451292580360273924),(1677,1396149973036736537),(1678,89464347812967061796225029),(1679,8707908163813707972808),(1680,71335183677961896585732297),(1681,9076870067985376362662),(1682,2150187984958800258232302042628102),(1683,31435871654545605177688095),(1684,995352147396837396),(1685,11437445230550093045801),(1686,544992735690924057),(1687,1950072384023330824),(1688,89464348038150891925479432),(1689,74357424264358147099312296),(1690,197369250168905),(1692,3800484193328966434857),(1693,3837386693624717713449),(1694,1148555359906750654),(1695,544992735825158169),(1697,71335183677961894102401192),(1698,188022797033491),(1699,1044931881915957285),(1701,1387199398966370324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a6294867f1105 0xfcc206836304ed 0x117c48f891107ba 0xda447d42778086) (w 0x2f7c409436391ca 0x9621b4c7fb1022 0x19a64168259836e 0x26ba345c3910649)) (q (w 0x323440d425984b2 0x1a8e44a88970d3f 0x14bc33c836904b2 0x14a427784e700ba) (w 0x142c173891c84b3 0x1f62285c3ad1512 0xf1c05681b70376 0x120c11682ad0a42))) (q (q (w 0x3494012801f08f2 0x4141c2818f0e62 0x1744008b950a16 0x1efc35486ed01e6) (w 0x12fc021845f09ce 0x31a431887b5123e 0xda435184ef09d2 0x14a412c82770cf2)) (q (w 0x1bb4634805d1002 0x1ed448f84bf0f7e 0x7e27784e70c62 0x7245be818f0451) (w 0x2f44528309061e 0xb94074836d05b2 0x223c48188290f56 0x7c2db85b51016)))) (q (q (q (w 0x12fc22f804309de 0x1e1448f84b70972 0x1edc3da86ed12e6 0x20043188c690f7e) (w 0xf843ff401f80ba 0x243c58f88aa815b 0x96601c87b8817b 0xc941c3838d04b5)) (q (w 0x17045df42778072 0x340a172c65f174e 0xf8606c84eb09e2 0x13ae2db85b50f55) (w 0x2b32278c59119c1 0x5cc45a81590a56 0x17040d58b6f02e2 0x7ec32e8839116e))) (q (q (w 0x207c3248a65182e 0x1ffc46088bf015a 0x7cc25f83f10192 0xac615886f282e7) (w 0x142e0e5826105fd 0x14f43d6826b0699 0x19043d545298f0a 0xf6c1ec83cd1a22)) (q (w 0xf6c268465d819e 0x167442b44d18046 0x1a8e2a4854b0a56 0xbfc356c26b0b85) (w 0xf02362c1d10f02 0x1f743d646db871e 0x228238ec4b30f52 0x1b238fc039183e))))) (q (q (q (q (w 0x72c49440b18162 0x220a391c1d105b6 0x1b845c740ad815a 0x7de11486f303ee) (w 0x1ee648989110e65 0xc441a68261044d 0x14ac66e437d86fa 0x1a2a3ecc5870bbe)) (q (w 0x1bd438047dd8c56 0x1212410c3f307ea 0x12161f988210dea 0x214e47d858719c1) (w 0x226242dc62b0655 0x306a44dc81d06ce 0xe44ec48e18072 0xac2484c85b11db))) (q (q (w 0x287c41342b1856a 0x171458485490a56 0x16742a5491d8072 0x1b45c749958b8a) (w 0xfd420684d0935f 0xa2c146817889a3 0xa1c1428178851b 0x1b34376828d044e)) (q (w 0x2004058822a850f 0xa540c581788163 0x8ac58c806d0526 0x11040a68c8b167e) (w 0x62e40086870de6 0xfd422386e30409 0x117c398428d87e6 0x1d3a14ac4b70972)))) (q (q (q (w 0x1522371c4d30662 0x73c4c449d98caa 0xa4404c4a7581ba 0x283c64d88428523) (w 0x1a8c4ec86130a56 0x214c01c8b090b8a 0x13ac1f046a387e2 0x89c206830f0966)) (q (w 0x177416443e1845a 0x214e34787a71916 0xc4c53cc3350f55 0xb8410f8533159b) (w 0xc4c1998162967f 0x29c15882e1065a 0x322c2b581fb00da 0x12c4398843d08c6))) (q (q (w 0x1bca199c8010d0e 0x9242424b4d839a 0xf641e6828d05be 0xb64314868a851b) (w 0x13ac45c88f5114a 0xa36400828d120e 0xb6c08284eb0799 0x10c0798801051a)) (q (w 0x32f445a428d87b2 0x24744034b53917e 0x2d96140813f1022 0x1eac31f86450de6) (w 0x344417a81870d0e 0x12dc29180c9016e 0x72c146844509d2 0x1024115822d0392)))))) (q (q (q (q (q (w 0x20041eb83dd081a 0x1ddc3df86ed01e6 0x1edc4b98a2f0f7a 0x244463484bf0086) (w 0x132431887b5123e 0xa3633f862f080e 0x20a445c8c8d1205 0x329c57e8445920e)) (q (w 0xa3425984b909ce 0x25cc51788010cfe 0xfcc63480430f6e 0x18c43da891f097e) (w 0x121429882f8851b 0x2dee41083cd05be 0xb6c314868b1149 0x13ac45c88f505b2))) (q (q (w 0x2dec25c4b93920e 0x13a42768afd194e 0x18fc5b24b9987e6 0xbd40ca87ab0572) (w 0x2e3c35981c90396 0x1bf436f80c901e6 0x61c40080b70d0a 0x6a432282b096cb)) (q (w 0x2d9416d81070f56 0x1a1434385230d9e 0x103420483d9079a 0x2dc06e8d1107ae) (w 0x2e4c5cc84b70966 0x3cc400828d0cfe 0x1ddc3df869b0dda 0x1edc4b98a2f0f7a)))) (q (q (q (w 0x244463484bf0086 0x132431887b5123e 0x3472146c62f080e 0x1c02367c731031e) (w 0xcc427587ab0f72 0x1cd40e58721069a 0xf9417c82fb0e6e 0x648f800105be)) (q (w 0x22e4452839110b5 0x7cc14181f7120e 0xbec11482d905ba 0x1b3c0e78a750a16) (w 0x19fc0008731031e 0x1bb407988010962 0x25cc51787bf0d36 0x247c25f80430f6e))) (q (q (w 0xa3463486310f6a 0x812000c4ed09d2 0xbd40a98227050e 0x5e20c7c6ed05ba) (w 0x1eac3a78339066a 0x1acc29086cd031e 0x1a1436f86870d82 0x23a20c7c801016e)) (q (w 0xd8a0fbc8db09e2 0x23ca0fbc1f7183a 0x7cc0fb890f183a 0x18fc3a78335143a) (w 0x1c040c782db0f56 0xfc438b89130906 0x10c05b868d09ce 0x63e400891f097e))))) (q (q (q (q (w 0xb7417a82b1135d 0x200434286df0d0e 0xcd4290817883ef 0x7dc3d5874f0672) (w 0x2dc34687010d66 0xcd422841799002 0xb6c3d5874f0dc6 0x120c0c7870102f2)) (q (w 0x19fc2228afd1226 0x2dc06e8ca70d1a 0x139c27480010972 0x1b3437687171002) (w 0x25cc51787bf0d36 0x247c25f80430f6e 0xa3463486310f6a 0x5e638f88b48003))) (q (q (w 0x208a0c7c9951165 0x7de4ca8b0906ce 0x1fba143c179031e 0x3cc31788110106) (w 0x1eac31f82870107 0x8b42ab81c905ea 0x1acc0ca806d0456 0x1efc37687b51002)) (q (w 0x18c43db8973145e 0x37405b80c90086 0x1d4219cc1870cfe 0x60c17884f30a22) (w 0x2b140ac834102e2 0x22d432483670786 0xe447988251082 0xbc632481f682e3)))) (q (q (q (w 0x63c178899511cd 0x1de2178c0f302e2 0x143c0058011001e 0x10d42fa84a30ce6) (w 0x2394478859d0a96 0x724178890f153e 0x34ac02c822706ea 0xc340838d3103f6)) (q (w 0x1efc37687170672 0xf5c06483f1145e 0x19fc21e8c8b08aa 0x1cc422b8523030e) (w 0x247c25f804301ba 0x12dc05b828d0f6a 0x25cc259880118d2 0x18c43de87770f6e))) (q (q (w 0xe402e86790002 0x242444d8b088673 0x97413082f705b2 0x8a40f982830572) (w 0x5e432482870392 0x20bc57388ac84c3 0x1b404182611182 0x1bb407986b3032a)) (q (w 0x25cc51787bf0d36 0x1a1c37f86310f6e 0xab40c3867f1002 0x16742a342618072) (w 0x72417888e511e2 0x29c2ad82290a4a 0xa240d483750bba 0x98408381fb1a56))))))) (q (q (q (q (q (q (w 0x148c33f81870672 0x10f422a84571916 0x1a1c39887a70da2 0x2dc06e8ca707ae) (w 0x425b84b30192 0x1efc37687171002 0x28bc3de87770726 0x12fc02187b712e6)) (q (w 0x31a431887b5123e 0x602e8679051a 0x225c4458cbd1129 0xaac0db882c814f) (w 0x5cc5ca8369078e 0x1edc3c28973014e 0xab411487b5123e 0x1efc3768021045a))) (q (q (w 0x1742df80190c62 0x19fc000801f0962 0x5ce33c84ef09ce 0x1acc398818d076d) (w 0x8c05b880109a2 0x2d4c46042618086 0x22d2053c0a7134e 0x4fc1b442878d46)) (q (w 0x22da143c2870513 0xf8415682891712 0x32440082870392 0x41c02180b701e6) (w 0x2c2c460428787e6 0x11cc2348287112e 0x57406480a709ee 0x29c09f8810814f)))) (q (q (q (w 0x1eac1e6863f099e 0x7cc187818709d6 0x132422985b90a46 0x2444206840907b2) (w 0x32433c862f080e 0x1a3c1eb80f30cfe 0x200405b868d0db2 0x8c2df82610086)) (q (w 0x12cc3da891f097e 0x1ef43bb87b712e6 0x31a431887bf0dda 0x174000801f02e6) (w 0x148c0cf806c814f 0x1cc421e84570ad6 0x16fc13080a71002 0x12cc25f80230086))) (q (q (w 0x1bb44b9891f0eee 0x1edc3da87bd016e 0x1743188c690f7e 0x60b98001003e) (w 0x206a053ca891035 0xd845844173909e 0x225c5cb88ac84c3 0x1a3c3cf86c4850f)) (q (w 0xbec27683e305be 0x2004144c4b70972 0x1ab43d6428d83a2 0x1e7c27684b10f52) (w 0x10c1468801194e 0x1ed448f84bf18d2 0x1e143df869b12e6 0x2e3a178c6310f6e))))) (q (q (q (q (w 0x113a19cc22d0d22 0x230444c862b11da 0x242444d865886c7 0x6dc57443b78c92) (w 0xe4409882f115a 0x24241db88aa87c3 0xbdc1b182d907c2 0x170412e826b03e6)) (q (w 0x2a43dd84611452 0x1b40ca852319e2 0x1bb407986b30672 0x1e7c39e81d10d36) (w 0x200402186850dbe 0x1d460182168153 0x4ec314859119c2 0x28e441c88b70c92))) (q (q (w 0xce646087ff117e 0x5b404f80070121 0xb0412d815912fa 0xe5c5c588510596) (w 0xe42788843104e 0x5b61cb831c8123 0xac21b1c8dd107e 0x2022196cab9065a)) (q (w 0x2461b1809109e2 0x21445b084f31555 0x246048882f109a 0x243c59b84f111f5) (w 0xce419681f30122 0x148c0c381a90142 0x322c678834308ee 0xb6c083869905ee)))) (q (q (q (w 0x14bc33c80a9061a 0x1ddc1c9871701e6 0x3241f88a2f0f7a 0x1a1c3688ca70e7a) (w 0x374067867f1002 0x12fc6348043051a 0x1bb434d87b5123e 0x7443c28b7d0f7e)) (q (w 0xbc425983df148a 0x18c43db897300ba 0x19fc1a740918002 0x41c188814f0676) (w 0x1afc36e8721040a 0x2dcc5d487990f3e 0x149c13182830086 0x2dbc114860d0c12))) (q (q (w 0x6401081d3101a 0x13a427684ef0b7e 0x24400f800100ba 0x1e143df86ed18d2) (w 0x1ed448f84bf0f6e 0x11640b140a98c62 0x1eac322818b0116 0x149c3488337029a)) (q (w 0x11e467884470942 0x1acc125818d0a46 0x1cf4002868d0726 0x2004021868f0eaa) (w 0x220c5cf88be8117 0x5b441a414f8072 0x20c5c8816d911a 0x1fc404d884c8107)))))) (q (q (q (q (q (w 0x53c041818b912e 0xb6417086f30502 0x22da041c039020e 0x6a64608a3909e2) (w 0x5b40e9c3610615 0x23ec27888e482db 0x7cc0d4818b02da 0x1eac3a78b3f0456)) (q (w 0x7240e685330106 0x1bb438b87b50a5e 0xe408386310f7e 0xe448b83c48107) (w 0x225c585890e82db 0xae40d4825d02da 0x8a4156828303e6 0x67c0368083045a))) (q (q (w 0x11042218523030e 0x32429783fd19e2 0x1bfc347873d07e2 0x19fc40080430d0e) (w 0xf8c1ef85bf0116 0x2a44b98a450966 0x1ef43bb891f097e 0x1b3436487b70f0a)) (q (w 0x7c05b87bf0dda 0x404886310f6a 0x20e634805d0cf2 0x27c0078b290fed) (w 0xe5c36386730926 0x5b601c8895106a 0x225a0c5cad30615 0xda40a3818b02da)))) (q (q (q (w 0xb64305814f09b6 0x1b418981c90142 0x175c1498ab90502 0x7ec4298d31099e) (w 0x244c34888f70592 0x19e404581070106 0x1bb438b80f30192 0x1e143df86c90d9a)) (q (w 0x29143de87770726 0x1a3c2df83df0cfe 0x25cc05484b307c6 0x12fc02180010f6e) (w 0x200431887b5123e 0x7c63480b700ba 0xa1c48740018122 0x20e1fb8b7a803f))) (q (q (w 0x22e4508b791081 0x13c10c4091997a 0x186c2f385df10b6 0x13e31586710ce6) (w 0x263c1a18d4b1665 0xfdc1e640a98b8a 0xcf44cb40b787b2 0x9d43098b2f1412)) (q (w 0x17142ce89950a86 0x53e01c86491612 0x175c2f385591239 0x125c2a486030a4a) (w 0x8a421082ad0392 0x1acc020803b0456 0x17143248801097a 0x20fc5bc889e82db))))) (q (q (q (q (w 0x2dc3ec88f48317 0x5b42628c4107e2 0x13e4400814f0316 0x13c0c2416d87ae) (w 0x2bfa027c1130746 0x25cc38e418b807e 0x211c42141a98f0a 0x1aac4514205906e)) (q (w 0x1a1c0fe820516f2 0x13e40d483df1a2e 0x7445be87b50726 0x140431887b70f0a) (w 0x6a606780dd1002 0x1314020803b0451 0x2e8c453403b8316 0x2444794041888e))) (q (q (w 0x6c402740a98152 0x22fc40888ab1096 0xf5c28080a9121e 0x13e425b84b909ce) (w 0x62e1f088c08153 0x22c273816d0965 0x13a045c4f90122 0x22ac416884b036e)) (q (w 0x13ec04588bf1022 0x374067818b0a02 0x247c27c80a901b6 0x1e6a045c4ff0726) (w 0x74414440918d0e 0x5b6280884a8153 0x22ac41681b7009e 0x62c0d488bf1022)))) (q (q (q (w 0xec05480db09f2 0x19fc045891f03a2 0x1ed437687bd0e8a 0x1edc4b987850002) (w 0x200431887bf0d36 0x1424020404f80ba 0x2a4653804f0a0a 0x22c0e88b7d0076)) (q (w 0x402e88010cfe 0x25cc3df869b0dda 0x1ed448f87b70f0a 0x10631887bd0e8a) (w 0x13e31583911681 0x22e44c8b791071 0x2a60e5834b05fd 0x1a1c04181050989))) (q (q (w 0x13f427f8d170e66 0x12dc25c8a0d08be 0x29d448f87b712e6 0x1ed427587bf0d36) (w 0x20e31882db16be 0x62e18b81fb1915 0xc540fd86670f45 0x12f40c541a9862e)) (q (w 0x63e0c788b48317 0x23cc3f4839702e1 0x3cc0c781f71082 0xe5c2ef8d3c83ef) (w 0x243c45f8a9f11f6 0x88410f80af03ee 0x26417b8a1d0392 0x1d3c1248331066a)))))))) (q (q (q (q (q (q (q (w 0xc3422987ab0c7e 0xa4c2ee409985b6 0x2640fd8d2b0abe 0x118c33f818b098a) (w 0x12cc1eb83d908ae 0x13ec68b8afd08aa 0x1a9c28084fd09fe 0x329c34286870f4e)) (q (w 0x20c06480db019e 0x1c5c000805d1002 0x247c3db89730d52 0x1efc34d8a750726) (w 0xb6c5af87b509d6 0x229a041c0410c62 0x1a1c27e8d1715fa 0x7444c480cf194e))) (q (q (w 0x29d42758b5f0106 0x174400804105b6 0x1efc34d87b50002 0x10631887b712e6) (w 0x18a429585df1a45 0x18ac1c886708107 0xfdc02f841e8133 0x62e0fd855e80bf)) (q (w 0x12da0fbc961120d 0x1edc4b982058a2e 0x1de210fc0010c62 0x7dc452424b822a) (w 0x13c44141f78072 0x150a12ec8971102 0x2de441a42638c32 0x140427c88971102)))) (q (q (q (w 0x285441c428389fe 0x2e5c143c7ff1182 0x22645ab889c8513 0x19fc14487fd106e) (w 0x13fc28080c90506 0x87c28084ff182a 0x87e020800100ba 0x8a2141c10516a1)) (q (w 0x311c3478025003a 0x8c05b8c8a8513 0xbc601f85b8851b 0xbc4262432d83f2) (w 0x1b54342810903f2 0xcd601c891685e3 0x250212dc03904b5 0xe44db43378072))) (q (q (w 0xcee01c87188673 0x17521a7c0391485 0xe450f43638072 0xd5e01c8356876f) (w 0x2b221f0c03915ad 0xe457343e58072 0x103601c8af08813 0x270221ec03912bd)) (q (w 0xe457c44418072 0x111601c8afa8887 0x283a227c0391651 0xe459a44518072) (w 0xea601c83a888b3 0x200a230c0391649 0xe41cd44838072 0x2e01c800a8737))))) (q (q (q (q (w 0x2962268c0391671 0xe452e44f18072 0x142e01c89bc8a0b 0x42007c039001d) (w 0xe44b040118072 0x156601c8b268a93 0x314a2afc03917e1 0xe4614456b8072)) (q (w 0x26e01c809a8b7f 0x30122eac0391589 0xe449546458072 0x1a4601c8bfa8ccf) (w 0x307a351c0391841 0xe41b946ad8072 0x1afe01c8ae886e7 0x318215fc039057d))) (q (q (w 0xe467746cf8072 0x1b5601c897e8da3 0x60236cc0391481 0xe446141818072) (w 0x1b7e01c8b008dbb 0x9fa37fc0390e51 0xe452f427f8072 0x71601c81c48e03)) (q (w 0x1bea01cc0391455 0x1b5c5c182b104be 0xec19685bd05c2 0x1ce414680b716be) (w 0x1efc376871705e2 0x97e01187b5123e 0x1b41128b710561 0x63a112c8010d0e)))) (q (q (q (w 0xc3c11381c91722 0xb84566418f85b2 0xac40c787aa865b 0x16e4036832d0e9e) (w 0x1a0436986870d1e 0xae4116418f9002 0x76c0b1819f00da 0x1d3c0aa82470662)) (q (w 0x63c0fa830f0f56 0x1b4c00286c30d1e 0xf6423188010d02 0xa342298447098a) (w 0x1b2438b80df0d1e 0x13ec27f84fd0a02 0x12c41eb80c90002 0x247c01182f10dfa))) (q (q (w 0x18c43df86ed0f6a 0x48c4008041043e 0x97c2624005843a 0x200402080050212) (w 0x18c43da891f0246 0x427d84fd043e 0x6c41f24005843a 0x23ac42289071172)) (q (w 0x140409180051016 0x1610e800109fe 0x220c44b82a51119 0x2e6c3d54155906a) (w 0x1ce439e87030e4e 0x208453c848482c7 0x7d40b183fd07b2 0x311c14184c509d6)))))) (q (q (q (q (q (w 0x1400181050172 0x48c400804102aa 0x247c3df871709f2 0x140410f86310f6a) (w 0x427d84ff09fa 0xa4c1894005843a 0x62c2ae85dd0c1a 0xa4405840b983f6)) (q (w 0x2e425e83330632 0xf64231806d033e 0x1aa4364844708ae 0x13ec27f84fd0a02) (w 0xa243d380df0002 0x1b4c2dc82f10d4e 0x247c1c98cdb0d02 0x200438b8c470f6a))) (q (q (w 0x8c0fd80410246 0x87c31887bf0dda 0xe140c540b1843a 0x336c058843f0b66) (w 0x200400281fb188e 0x1efc37687170246 0x18c43da8393123e 0x12ca002c21d043e)) (q (w 0x1edc4b980050a2e 0x81410e80010c62 0x431887b712e6 0x1aac47a4005843a) (w 0xb8429840b1920e 0x1633f800481bf 0x212c48781b10ccd 0x10444a8811117e)))) (q (q (q (w 0x13fc28080050246 0x4ea0b1c21d0002 0x204c4568c6d0226 0x20e417384d8831f) (w 0x8161fe84c483b7 0x89a10fc10d0ef1 0x2262123c1c9055a 0x2c009425f850e)) (q (w 0xa1e1bc86f68027 0x140b183ad1785 0x9745328bb6800b 0x2b45ab8c151682) (w 0x13e428084ff003e 0x12dc06480cd015a 0x10431887b712e6 0x14bc10e80010246))) (q (q (w 0x7240e9401f800a 0x1a1c12e803b04be 0x140427f8d17182a 0xf7c00f84f91002) (w 0x48c020800107c6 0x1efc3768005043a 0x12dc06487b5123e 0x12cc31887b712e6)) (q (w 0x7e31887b712e6 0xc08288f70409 0x16f414286f68007 0x13141708319039a) (w 0x2d7c0fc803b03fa 0x1cbc00186870212 0x13f427d8d170dea 0x247c3df86ed0e2e))))) (q (q (q (q (w 0xe65f87b50726 0xa0b1c1551129 0x291425983e307be 0x7c65f87b712e6) (w 0x87409188010002 0x8740008517000a 0x443be40038cfe 0x443bc401f8016)) (q (w 0x2c416481f68247 0x13e431887b50726 0x223c2d980050002 0xc481821d0082) (w 0x610e800109fe 0xe000805d0ff1 0x32c1ef867b088d 0x304c25b84b316d2))) (q (q (w 0x23ec1738c78800b 0x247c00288bf1156 0x18c43db87b512e6 0xc40884fb09fa) (w 0x179c5694041921e 0x349401f850280bb 0x12cc0028c6f07be 0x1af44b9891f148a)) (q (w 0x18c43df87b70f6a 0xc3428a88110202 0x10627e84fb0082 0xc2a058c5d70c09) (w 0x74e06480d314ce 0x12dc0fbc0d71129 0x204431887b712e6 0x34b43ff40418082)))) (q (q (q (w 0x34b440941fd9106 0x443e4205912e 0xa1616d8b5e84bb 0x443e8c911095) (w 0x11ec20d40418082 0x10445f429388fe 0xa961428ca68083 0xefa020c041121d)) (q (w 0x27d419a836300ba 0x17616880870b56 0xf141e3835d0669 0xae619a83c08563) (w 0xac415d82c515a6 0xbc64a68c408563 0x2c4a020c5010081 0x2e52187c1e50b3e))) (q (q (w 0x23c44088c8501a6 0xd7c41743318192 0x204c47980d3190a 0x10419843338192) (w 0xf82020c0ed0006 0xb443398b8b0bce 0x7dc4084331872e 0x44007801283ef)) (q (w 0xf1c16283348027 0x1040fb435f8782 0x7842e485448083 0x10407643e58b3e) (w 0x17dc2fc85428083 0x184c2f383e116c6 0x3961cb80e50ce6 0x13e407285011065))))))) (q (q (q (q (q (q (w 0x36c40c81b707ae 0xb444d4816c81cb 0x21bc039821a82db 0x7842e482430476) (w 0xb44445859f066a 0x9721fec3950722 0x24d2020c04102da 0x104487416d8e2e)) (q (w 0x44c1d180388083 0x25c430d867084bb 0x10fe31581130746 0x25c464f84950309) (w 0x18ac51181130746 0x10602088be830b 0x2d5c41b889b1491 0xd845e5447b903a))) (q (q (w 0x14146815516be 0x25cc48f84b3098a 0x40431887b70f6a 0x192404c851508f6) (w 0xda406580d30192 0x329c4b988ba800b 0x55631882850f6e 0x145400280d70ffa)) (q (w 0x13ec07686490132 0x13e4020850109fa 0xcdc36a83bc800b 0x20bc0ee82e9035a) (w 0x324069830b060a 0x235c6368267051b 0x14409820506c2 0x1fca002c0030082)))) (q (q (q (w 0xda43fa80db0662 0x121628084f90006 0x321442086cf1049 0x5cc445449586c2) (w 0x121406980d7092a 0x192400184f90192 0x10400280ed0a02 0x81419980ec890b)) (q (w 0x160018005090a 0x111c6538b0b10cd 0x21d44a383df07f6 0xe4c31485d70966) (w 0x1ed45a0867312e6 0x18c40d883970f6e 0x200427c80011066 0x13ec27e85010242))) (q (q (w 0xba436a43338192 0xd8418583050672 0xd7c1aa86d48673 0x20d4242c1b11352) (w 0x36c0aa847a892b 0x3241998339092a 0x26400281211002 0x140427c80410c92)) (q (w 0x267a0aac4fb09fa 0x3b2199c3610d22 0x4439d415582aa 0x1b541e2447b8016) (w 0xd941aa833509b3 0x394433450386be 0x12dc25980c91616 0x18c40d887b712e6))))) (q (q (q (q (w 0x140400088731066 0x14c60d8897481cb 0x31451745b98a06 0x31619984950b72) (w 0x104002850101ca 0xd844c240e582aa 0x5560d8800110fe 0x345c0c782850d0d)) (q (w 0x12cc47383df010e 0x20043db8973148a 0x33c06e80c90242 0x63c11880648b73) (w 0x6c409088ad16ae 0x784121406598da 0xa44057418f8dba 0xab416783150fe2))) (q (q (w 0x4ec0c7845701e6 0x1c447380870b4a 0x1a8435383d908c6 0x329c3408685088e) (w 0x12cc03282db050a 0x1c5c354897311e6 0x18c43df87b70b72 0x374067882f06ce)) (q (w 0x48440080c901b6 0x13f4280800110fe 0x55444b81b109f6 0x1b52032c0ed18da) (w 0x1c61e383c1070e 0xd5422786d51575 0x39403240af80e2 0x95a002c041000a)))) (q (q (q (w 0x18c45af87b70d0e 0x226416c81e5116a 0x29944ea83050616 0x34c06a80cb103e) (w 0x443588af0192 0x99a032c1fd0ffe 0x143ff8065115e 0x300c22c40658082)) (q (w 0x63e1d28c7e81cb 0x185c182825788a2 0x99e3248bc901ca 0x79c11f42919182) (w 0x44418b877103e6 0x21c09d80f3021a 0xf6445a897b1166 0x329c259844707be))) (q (q (w 0x1edc142871712e6 0x226431882db0f7e 0x36c40f81ab030a 0x22bc06482911106) (w 0x616460800110d6 0x3b2231c5270a71 0x96a0c2c839030a 0x13ec0c245b9874a)) (q (w 0x10427c850109fa 0x2dd2002c065000a 0xba41d3404188c2 0x326c22c40658c2e) (w 0xc2c30b806503ba 0x1ff2032c041060a 0x30a2dec88101ae 0xbb41a0832302fa)))))) (q (q (q (q (q (w 0x30e315803904b6 0x5f63fa80d71069 0x12101cb8d0405 0x169458940058cfe) (w 0x3c09145f783ca 0xd5c48a41238016 0x46408b82070ef2 0x18ac1d189710646)) (q (w 0x179c228432385ce 0x167c2e2854a8d0b 0x1aa616c87468d4f 0xaa2355c3f70989) (w 0xe9433942a9874a 0x1b4e24b8aac8d9f 0x291c3f980db0ff5 0x222c06b88068daf))) (q (q (w 0x19dc1d283b68dbb 0x1aaa33bc6490c26 0xedc32f46ab8212 0x255c4e9881e8df7) (w 0x1c0e12b89488dfb 0x20b2002c5170009 0x26ea191c84b0646 0x1f439d471989ce)) (q (w 0xb4c2d582408e3b 0x23b41ab89a08e3f 0x8344f543a18742 0x1c9e08a89b28e43) (w 0x1ca615e82c704b5 0x5fa397c5ab047a 0x34207bc0f70202 0x6ac41c40d181fa)))) (q (q (q (w 0x140c45547338a62 0x13c43547359132 0x296a39bc87d10d2 0xe6412d473983ca) (w 0xc8c455439f873e 0xce45ba88988647 0x196c0b480a68e77 0x1cec0648ad101e6)) (q (w 0x29e191864914ca 0x34c191c0f315a1 0x1cf640888bf017a 0x22621b4c3690ffd) (w 0x2b44079833303b6 0xc053873d01a6 0xe442df40a786d2 0x7f444a81db8c56))) (q (q (w 0x267a053c0a71102 0x20b445f83a1172a 0x299439d43a19156 0xd9c4cf43a18742) (w 0x7f444a8a470722 0x32406983a11102 0xda405380fd15a2 0x2b42053c67f0006)) (q (w 0x1cec064850315b6 0x199c45f473b94ca 0x1cd4173873b0ccf 0x3cc58f8ada8e77) (w 0xb9c39d80d315a2 0x140c44a473b8e6a 0xda439d81fd0e7b 0x29e33f80a70006))))) (q (q (q (q (w 0x83408d80c10741 0xb9c58f81ad160a 0x1bf445588bf105a 0x46e27784e70006) (w 0x46c441869f1129 0x46e05384ef09ce 0x13bc27386fd0ccd 0x83439e8882841b)) (q (w 0x19fc05380030236 0xb1406140a7800a 0x30e1c883bf0576 0xd9436b83230071) (w 0xe4432480c306ce 0x204428187fd1022 0xbcc00181fd1a5a 0xdcc1b380c28237))) (q (q (w 0x1ffc40887f30c92 0xe6c41341fd8ffa 0x8364b681ad103a 0x83444c839b116d) (w 0x4bc02c801d1416 0x83607f80fd030e 0xe436a8c3b1059 0x2d5c4d882ed0a06)) (q (w 0x22dc0128a0a8647 0x25bc16c820f14e6 0x1cd4191883915b6 0x3fc42a84b9041a) (w 0x25cc48f80f301fa 0x1ed463486bd0d36 0x35c31887bf0f6e 0x13bc274800303fa)))) (q (q (q (w 0x14053811b09da 0x46e1ed8b98814f 0xf0a053c67f014d 0xc408836705a2) (w 0x28bc3f987f5035a 0x25cc0838d090ffe 0x1efc3db8c690e2e 0x34fc3ff83690c62)) (q (w 0xe00280a70cfe 0x21ac63480f3163d 0x29e000886710d2 0xe8444a8c8f1035) (w 0x97a0fec121015a 0x220a106c1210666 0x48460a820d092a 0x334c659805c841b))) (q (q (w 0xefa02ec8951156 0x18ac1c882d1038a 0x17419c888104bf 0x104441405d8376) (w 0x1cf2191c8bf1132 0x148c02e83a18562 0x63431887bd0eee 0x29c06481fd0646)) (q (w 0x2f605e889480bb 0x29c106805d01d9 0x7f44d683a080bb 0x139c2778121015a) (w 0x20b202ec0a700ba 0x1cd2053c81d04be 0x29e05381b70d7e 0x1014246848f0cd9))))))))) (q (q (q (q (q (q (q (q (w 0x12c38e84c8815b 0x20640db813b027e 0x25cc25b8a2f0192 0x1a2c3db832105de) (w 0x21ac318862b0722 0x3b6000862f10d2 0xefc12182750071 0xb442d58391010e)) (q (w 0xfba0fec8ab19a6 0x181c23780370a82 0x21c2d584350486 0x1f84168849f113e) (w 0x148c0fe81db092e 0x1cd20fec1870376 0x12fc1f881fd1422 0x1d5c4b9891f0eea))) (q (q (w 0x144a0fec0a7145e 0x8365a08a970922 0x22ca01cc8ed0071 0x167c2d588b5188a) (w 0xc8e2798b5a84bf 0x207c4598937094e 0x25cc48f8a2f1222 0xc8a1d0c7750ee6)) (q (w 0x17341b78937138a 0x143c2548b5a88df 0x67c41c808b0fc6 0x148c237881f031a) (w 0x180424b848b0742 0x21bc45b825f13f2 0x226401c82c70b9a 0x3cc07681fd117e)))) (q (q (q (w 0x6dc1b940ed98d2 0x21a4435887d1032 0x29e00080a703fb 0x97e01c85cd126d) (w 0xe862fa85e70df5 0x226412f80f318d1 0x13bc0fe80a7117e 0x402e80ed09ce)) (q (w 0x124c007809e80bb 0x1d2c3638183099e 0xb042ea83df02b2 0x21741e18b0902e2) (w 0x244c40c836710a2 0xc744338875145e 0x1a1c43e86491616 0x12dc25980c90046))) (q (q (w 0xe5c48f81211002 0x8e43588330362 0x13bc43e8c8d1031 0x4244b9802309ce) (w 0x1ed40798107020a 0x21ac3188c690f6e 0x14001805d0002 0x3146488a9e8047)) (q (w 0x27e1868c69020e 0x1a3c29986e30f55 0xfcc08d8b6c814f 0x27c02e40c59732) (w 0x27e01180050006 0x3b640f87331209 0x1964303829d08a1 0x46e2e584a71a02))))) (q (q (q (q (w 0x566287851116b5 0x1d5c0c2891f1225 0x13dc45b84b7099e 0xa44381843d0192) (w 0x2f0c5e4883902b2 0x3cc08380ed02ba 0x27c002805d18d2 0x3b631780030046)) (q (w 0x114439485e70c05 0x195c32c846906b2 0xd020b8c6490b96 0x5c40764185873a) (w 0x3b604f80231786 0x32440f87330769 0x1edc4b984b7145e 0x18bc07688830c62))) (q (q (w 0x27c634810701e6 0x14001805d0046 0x13cc0ad818081db 0x128c2538b5b02b2) (w 0x56e04385ab086a 0xbec17c8b45014d 0x179c13f40a78972 0x27e41ad83b7116e)) (q (w 0x2bf421480311226 0x324152813d02b6 0x21c5a985ab014e 0x1ccc1f880c51166) (w 0x41c08284bf1072 0x1a6c4b9891f01e6 0x1efc3db87b518d2 0x220c318828505b6)))) (q (q (q (w 0x22fc40f86490dfa 0x27c07684e709de 0x2004002805d0046 0x15a001c0030242) (w 0x197a011c209013a 0xb1c2e6824304ea 0x19fc00140318b56 0x15e12588aa8007)) (q (w 0xbec05380250529 0xbda04ec4b9096e 0x1bda04fc34703aa 0xbbc46540c5868a) (w 0x177c163860081db 0x3c23d415b8b26 0x7e007801e8303 0x2f540fec38704b5))) (q (q (w 0xd84168824b877e 0x22b4487825f956e 0x443f8d3f0523 0x8c41198436854b) (w 0x2cb40d688e7077a 0x2d5c05b83d707e2 0x3e425c84bf109a 0x25cc48f80f301fa)) (q (w 0x1edc3da8c6906ce 0x35c318890f105e 0x81444b84e909de 0x235c31784cd054a) (w 0x144098d3f115a 0x2304000800310fe 0x127468142058006 0x2540a6814901b2)))))) (q (q (q (q (q (w 0x5dc5688523012e 0x21341ba84ef02f6 0x6c41df882f0fe2 0xb440c381b70376) (w 0x1b343b98361130a 0x130c3b6891f121e 0x21fc10288d7000a 0x25e00188c10002)) (q (w 0x225c000829110fd 0x8c6277882e8293 0x52408381551099 0x23041028097121e) (w 0x2ee204bc003112e 0x90c21a85c50b96 0x239c04385ab0c0e 0xb441f88497093e))) (q (q (w 0x247c3ba84bf0a46 0x13bc517875712e6 0x6dc0dd882f0fe2 0x21fc460890f030e) (w 0x1ab448741498002 0x230400280970292 0x2e620aac2050006 0x12dc04e84bf014e)) (q (w 0x1ed434d8973123e 0xa1408287bf0f6e 0x55445682db0c62 0x3cc0a483b50192) (w 0x235c002862f18d2 0xc000887f040a 0x2c742274003812e 0x19fc001400580e2)))) (q (q (q (w 0x25e17388ca8007 0x276465861f0f8d 0x2ac2001c6790005 0xc6a053c4e70b82) (w 0x1b54121414983e6 0x5560f283510b4a 0xf1c102c2c5066d 0xe340fe42338ec6)) (q (w 0xa1655b872703fb 0x1a3a148c3dd1a31 0xe22152c0cb01aa 0x149c23242c588a6) (w 0xbf21a0c78512e6 0x14f43068b6b0696 0x1e1c3b0869b13a2 0x12fa1a5c4b90eba))) (q (q (w 0x2721a8c3f515c6 0x7c411d409d8b26 0x1ab21c4c77f070f 0xef6413838d836e) (w 0x22cc4728c8f1045 0x33041cc844088df 0x22aa1ccc727186a 0xb12220c899191e)) (q (w 0xf741ed82910d1e 0x19fc19988b8858b 0x223c00088771206 0x11ee0018679120e) (w 0x1024249c2bb07c1 0x1ed2038c1b700e2 0x102616d863109d6 0x13fc483804f1205))))) (q (q (q (q (w 0x229427c867f1172 0x1256001847b0812 0x192428181c50185 0x18ac1c8805d1206) (w 0x19fc45c8679120e 0x22940008877092a 0x6001847b0812 0xe62089631645)) (q (w 0x17641580d3101d 0x2122204c3d70869 0x16b44f8447b8a02 0x12a60ee8302892b) (w 0x38c3e1872111a1 0xaf43bf454181d6 0x13412045f58b52 0x222c5da8af4809b))) (q (q (w 0x199e2638bac8c63 0x28c22a0c2e70a81 0x168c4f8468b8b2e 0x1b1e042871e8d3f) (w 0x436086811111a1 0x107a319c6330971 0x28fc58146fb80b2 0x29f449746fd84b6)) (q (w 0xb3c3f6471d8972 0x1c8662f8c6e8e3f 0xaf4104c2090481 0x1740cd8a8a8e6b) (w 0x1f020cdc80f1056 0x26ec415473b8a1e 0x291239ec4e709de 0x28940bf42f185e2)))) (q (q (q (w 0x1c4438a89730d76 0x17142cf85448e97 0x1d461b68aa28e9f 0x66e41584ef0335) (w 0xfb23b1ca7704b5 0x2c443b1477788da 0x90c14b8451199a 0x21c2d28763847e)) (q (w 0x414148477d83ca 0x111c66d868e8f37 0x1cc3bc47a39226 0x8463947b580f6) (w 0x96c1748c188f6f 0xfbc21d47b986ae 0x2a1402a821a8f77 0x334411f8307052e))) (q (q (w 0x185c26380870b5a 0x1eea3dec99d0c4a 0x11264df8449090e 0x310420d84fb0f35) (w 0x1aac1fa89111226 0x2bbc4e782aa8f37 0xa4c00c8c248f77 0x277c25f841f148a)) (q (w 0x1e0c3c4891f0e8a 0xeec29d81050212 0xf6c29383f518ca 0xa4e604853a8033) (w 0x8fa3b1c1e50ec5 0x258c53147bf83e6 0x106c2eb8a4e8fc3 0x322a3f1c3f514c6))))))) (q (q (q (q (q (q (w 0x1c4418a4045808a 0x1fc6697876c8fd3 0x18f2401c36d0f75 0x1e742e148218b52) (w 0xd41b5479d8d1a 0xc1c1b5c5470a8a 0x1daa422c6130c2e 0x96a423c3fb0402)) (q (w 0xc1418582e903ba 0x82242ac35710a7 0xbac15d877900ee 0x20b4182891510aa) (w 0x82606480d3172a 0xd8c0f98abd11f5 0x16b416889ff0d16 0x247c3d1485591e2))) (q (q (w 0xfec1008c5e90b7 0x32c57e8ba50cf6 0x19ee27484ed01aa 0x29e0e480c9014d) (w 0x22764d386110c6d 0x223442b8ae31881 0x7243df48a79112 0x22ee1dd80030f7f)) (q (w 0x2bf2461caed0965 0x25cc3a18a451a0e 0x6c3b287690d1e 0xd4600c891106a2) (w 0x1d3c2a181e70eed 0x24f449f8c490c26 0x12ca3bbc5a30a5e 0xd9c44149059762)))) (q (q (q (w 0x13bc32d8c711036 0x220a484c4e70962 0x253435549178cfa 0x13943e0491d948a) (w 0x24ae00e84b889cb 0x24d635583f715c5 0x289457987d51585 0x14242ec84bf0ed2)) (q (w 0x1504020494187f2 0x1e1c29380488a83 0x9643ae88f90cb2 0x3bc06084b7012e) (w 0x10e447781c903ba 0xb9c39c8b7514b6 0x16b4626404980ba 0x18da04bc9f10c4e))) (q (q (w 0x9662d181e5108a 0x2e5c14280e311a1 0x1504486867d117a 0x832142c90b1162) (w 0x12426e88ed0dfa 0x15245e4873d0cb6 0x18ac365864908c2 0xa14173867d121a)) (q (w 0x22f2024c0011216 0x22a4485804904be 0x97e0e180498002 0x19f4142c5a919c9) (w 0x20dc07e8ad08a83 0x4e40ee87fd066e 0x135c5c084e70192 0x303c4c2889d077e))))) (q (q (q (q (w 0x13fc2d482d11042 0x22ac2a0889906c2 0xce409c84ca83bb 0x22b42d689ed0562) (w 0x150444c81dd19ca 0x126024825f1156 0x149c3f185c11185 0x1d0c3ab839307b6)) (q (w 0xf520eeca450eba 0x1d8c3a7807b00e6 0x1ce0f289690b3e 0x13e412fcc8711f1) (w 0x171c1f3854a8563 0x150607488028673 0x130a2a4c4f9190d 0x1d5c48f82f10562))) (q (q (w 0x144439d42b1948a 0xd4428d879a85e3 0x2124178843d11f2 0x1d0c1588107020a) (w 0x24743ab875d123e 0xc3428a83db148a 0xaf4302451b8002 0x2e1c3dc8beb0bce)) (q (w 0x19ca39cc5ab1792 0x1ca42f38241053e 0x196032835908a2 0x1d4c22380950d1d) (w 0x148c0a6847d07be 0x1dcc0bb817b0966 0x247c1bd86cd12e6 0x130c424876d0eca)))) (q (q (q (w 0x36403284f905e2 0xc3428a80c9019a 0x192439e8171075a 0x68447185ab010e) (w 0x157c1ce8182812b 0x137c54280230272 0x43446884f707e2 0x3ac0718703098a)) (q (w 0x1d5c0328849123e 0x2b4425b84f90a02 0x1cf40b883ad012a 0x16ac04388ef0c92) (w 0x1ca2011c82b11c6 0x19cc1208095873a 0x251c2ae85d703e6 0x2fa421a41838a4e))) (q (q (w 0x1dd40c183f1097a 0x12dc3ab89730726 0x1c0c06488f91076 0x21241788267087a) (w 0x20ac0d08023020e 0x238c04385ab0e72 0x48403988ef0a36 0x192439e8bc902e2)) (q (w 0x124485867d121a 0xf5c59d41838002 0x79434e86a71056 0x123426b8a08887b) (w 0x2fac3e0802d0bca 0x2e1c06485ab12aa 0x66c54588e306da 0x69c21e88ef0562)))))) (q (q (q (q (q (w 0x60c40784cd0202 0x24340b886490e7a 0x4024890b0cfa 0xb640a489fe8307) (w 0x238c1828717010e 0x130c0af80c90eda 0x2124277810715a2 0x6c4477882b06ea)) (q (w 0x1cc50083bf030e 0xd8427f82d1130a 0x10f6199890c8293 0xf6c15541498292) (w 0x3214588836a891b 0x23bc0f2859f06d7 0x146e1b088e3091a 0x266c5f58a910875))) (q (q (w 0x16ac10e8b87122a 0x20ac02e8c2a8e77 0x146c15583d70e76 0x13fc261876512e6) (w 0x10f4155c4cd06c2 0x22f40a4880f0202 0x124000890b0306 0x2cdc37d88ba8307)) (q (w 0x1da43a183f511e2 0x196221ec8e51882 0x26ec26b8b81014e 0x1d3a053c61106da) (w 0x16b4265475383ca 0x200e26589ec8f73 0xd42422c4c71295 0x2cdc1a8c1050212)))) (q (q (q (w 0x964472843d11e2 0xc3428a8121108a 0x1a2c47d84ff0092 0x215221ec1830b52) (w 0x1484093805913ea 0x22fc2d4820915a2 0x2bcc3b686bd0cfa 0x82627f84c30ed2)) (q (w 0x7942a3842d02a9 0x204426581010412 0x18dc31e8613087a 0x12433e88bf0b52) (w 0x188c60742098306 0x82421ec90f085b 0x4e426b42098306 0x303c53d8361130a))) (q (q (w 0x2145d748559042 0xcdc22681bd080a 0x1734006883b09ee 0x135c584816908e6) (w 0xd841e383bf0cb2 0xb4444e84cb0c22 0x16a44108c0f14f6 0x19f442a80858d16)) (q (w 0x150411881dc837b 0x33d447388f3110e 0x9642d48c0f1306 0x60c10481bd108a) (w 0x22762658820889b 0x29c41784ef1519 0x1d4c47940a78a4e 0x184c04281a7014e))))) (q (q (q (q (w 0x260c409810119ea 0x113444e85ad0c6e 0x1240c18209037a 0x229c02c88ba8093) (w 0x29544458889111a 0x60e3698604814f 0x225a0dec0491129 0x16a44c182098cfa)) (q (w 0x1b4e0008893089b 0x3240b7802f03e1 0x24cc271823d037e 0x10bc2558655053e) (w 0x180454b84f90a26 0x326c5168a090c0a 0xd6c1db87290bce 0x276c265862306de))) (q (q (w 0x39441a402f8b52 0x1b4a0b7c4f90a02 0x4841a841bf8092 0x222426580a714aa) (w 0x13fc445888d110a 0x70c440868b1042 0x224c2d48983112e 0x86a053c0490002)) (q (w 0x8ec121804b1496 0x19642e085390392 0x242456886d706ce 0x1af44b98785120a) (w 0x404261876d0eca 0x13fc05384c70ff6 0x70c440888b0a4e 0x1844345888d05a2)))) (q (q (q (w 0x260c44b88210c6e 0x16a40de81bf1106 0x29e02480011126 0x171411ecd210c0d) (w 0x208430980a70eee 0x6fc44182d10c6e 0x12444981bd0b52 0x174c19b40498002)) (q (w 0x2c82053c6590782 0x31041dd876512e6 0x14ea0dec52707b6 0x1e143a384b905ea) (w 0x1ca402641bf92e6 0x274176892d091e 0x2732026c20f1196 0xfc692409d83ae))) (q (q (w 0x4ac26184c50a12 0x242a1a8c6b70eca 0x324635442f8002 0x87e088821e891f) (w 0x10dc21d84870809 0x79c1f5854a886f 0x277c0bf44e38b4a 0x1c14385891f0d76)) (q (w 0x12fa284c91b02ff 0x4042844513961a 0x14ee50287788a13 0x1122d2c6130a8d) (w 0x1314261831708fe 0x1f84488404585b6 0x13165498a8488ff 0xfdc49a803d150d)))))))) (q (q (q (q (q (q (w 0x341c49084c28da7 0x329c3438afd1a2e 0x1dde27680cf01ba 0xc54683837704a5) (w 0x1d740ea87170e86 0x1ddc25c89cd0ec2 0xf6c36984ed09d2 0x271c644425385b6)) (q (w 0x2442369c2db145e 0x1de23f0c3db12b6 0x64208bc1170232 0xdec67c41198a02) (w 0x12ca453c5011043 0x1d0c3cd48b195fa 0x1e6e3ab875d123e 0x298211cc1e70471))) (q (q (w 0x5fc2c683170f7e 0x35c46788ef0e96 0xe74528458d85b6 0x28bc24f875a8f7f) (w 0x6dc0dd882b0fda 0x264454475b830e 0x129c303409989f2 0x1d840ba816c9177)) (q (w 0x35c25b8ad11516 0x14943cb416d81fa 0x142606b850882eb 0x18da3f1c5a90fc5) (w 0x19f421e48cb8b46 0x24762178909917e 0xd7a249c493069d 0xf841e3435f87c2)))) (q (q (q (w 0x6dc1af4921836e 0x1b863708d1686bf 0xd7c1ca82bb0789 0x32d40c383c68577) (w 0x1eac64e86b50686 0xbf21afc2db01ae 0x1c4412492d8392 0x201c42288da926b)) (q (w 0x24d649a88a09297 0xa7c15381830481 0x1d0c0db8921078a 0x24445508769105a) (w 0xb4434588fb07ea 0x211447284ff0b52 0x10bc48e80491022 0x2536203889c8307))) (q (q (w 0x20b43f782bf1095 0x24cc27781a50326 0xafe06b810115a2 0x239415f84951155) (w 0x60c09084ff129a 0x60e217891d0092 0x23ea15dc1b70575 0x23942d4885903ba)) (q (w 0xaec41684ef108a 0xa2c132872483bb 0x16b431b428b862e 0x23c40ee894d11ca) (w 0x60c48786231196 0x340a0c1c42f123a 0x23420eec3fb07f2 0xed407380e10732))))) (q (q (q (q (w 0x1022070c1130356 0x139c27984b317d6 0xa5401284b881cf 0xafe4e1897305f6) (w 0xd144238ca705f1 0x111c378874d06ee 0xb6c4e183410e8e 0x1f121ccc5270092)) (q (w 0x1fa2204c50114da 0xe6602482db0732 0x4141bc81ff144d 0x33b434786f907f2) (w 0x2d1425b83450dc6 0x1d1c1a0809f05f2 0x12416d89c312e6 0x41c20441ff8a4e))) (q (q (w 0x10be27480b68813 0x1a3c04ec3e30139 0x1f24261474d994e 0x1fa60eb8cc28f93) (w 0x247606b81a71265 0x256e4e8860d05f9 0x2a1a4afc4b9138e 0x97c4b0c20107f6)) (q (w 0x233c57e8ca712c7 0x2de445482db0c92 0xddc1bc8cc292d3 0xc5404f804519b6) (w 0x1d5c38b869b123e 0x233c4b484b30ec2 0x60c5bc88a905b6 0x12406e80cf0002)))) (q (q (q (w 0x12412982b0808b 0x2de44548649119e 0x21240c184ff121a 0x94e27c80010a02) (w 0xf7c68b89630d0d 0x33c06e8253008a 0xb6c32484fd119e 0x13fc4868b791152)) (q (w 0x13e428088490306 0xc52022c0010092 0x31ec3b087170762 0x2de445482db0972) (w 0x60c27c85011092 0x402484ff121a 0x54405f874884a7 0x25841bb86870c8e))) (q (q (w 0x12416d85270732 0x1bd437886c304be 0x94c1ef83e31a2e 0x13f446786d3008a) (w 0x2de4454864909f6 0x21240c184ff121a 0x12400084f90a02 0x203c24288bc808b)) (q (w 0x251c60585dc817f 0xe4c4868c8711f2 0x12cc3b087570e2e 0x1e9c57e844707be) (w 0x4143a682db119e 0x2fc02284bd0212 0x24343248b791152 0x13fc27e84fb1092)))))) (q (q (q (w 0x60c02484f90a02 0x12e2022c001119e 0x22a205fc3db185e 0x24320a8c849020e) (w 0x97e00082538cfa 0x23e42eb81dd128d 0x233c018839b11c2 0x23b4267820c8733)) (q (w 0xd0407380310732 0x1d943b4897315e6 0x33c31581830986 0x12406d882b01ba) (w 0x41cd88f90b56 0xe661cd80ad01cf 0x1f0c679807b0992 0xed4511810f0226))) (w 0x97c31581830c92 0x12406d882b0192 0x4858002 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991336),(1,463926291855622166),(2,9334921796641772273814),(5,119860593524869),(6,995384038536683655),(7,119860593524871),(8,119860593524883),(9,981897982156111924),(12,17614380569795091252955042655789940760),(15,981897982156128310),(17,190836766530165752116707871095239754807087457938890774),(19,130868728892618215167950853),(20,3456759802112509794809503356645026060241616900),(22,71637415128356456089854150),(23,23295503728188003728523850645544302592473394520086),(24,9335043403727584436360),(28,1148518521837527190),(29,12618906069084391374855),(32,1148557005482795156),(34,74959636293042664544919576),(35,128450951049373550557331463),(36,92915846938676),(38,8560329691678599618710),(39,1148557008100139191),(41,126457663250583),(43,9297848146915528572982),(46,1116978479696379925),(47,12101532526851450544135),(50,5172640916716943117333512808726664),(54,178283313818643190094904737796),(56,869295344739131545),(57,1139536611954204825),(60,8560081976655388745861),(63,60754758119759446761586712),(65,140203236565158),(66,9335173997121393328192),(69,77078356052838581608562718),(71,24483625863555102776827908),(72,1643850149081956356),(74,1148522920219582623),(75,136901479964824),(76,77078245489468283177132086),(77,106115020087441),(78,454893802491117573),(79,11363649248705133297709),(83,76473782494092580233674911),(84,11363433064927097757716),(85,32038895677780574146494492),(86,9408965512754080833670),(87,1139516820879122592),(88,127557308907631),(91,32039854962522750940889106),(92,60819442677358917841001258359103873065),(94,9298028290349524762676),(95,454915244310052884),(97,631424985020559844320461725848),(98,122105418783588687511142444),(104,1261037034802487321),(111,1860040526267899959),(112,614088383935355791578531831928),(114,9408965512753543741599),(115,190836309286795740492352779894875220724800880300441621),(118,1040432130579153043),(122,841831266974871994550360137748),(123,583981373029937081151360724052727445004308),(125,86441664383096057816621070),(134,9150301217023463555192),(139,1135007722082852996),(140,35736208482324),(141,9335178528760983527605),(142,100066162573463),(143,10330361346455935025169),(145,138553096519884),(146,1139516821348810909),(161,972865490711109768),(164,626472620400476983011230810167),(165,2150128559605231334346751075393563),(167,9408979014206577254596),(168,1116992773750194199),(170,8449514115399096279176),(171,63475173286816934754680979),(172,9408843892471847182400),(173,1148547662855119017),(175,250092300385911634847986851862),(176,3166850113202627131669033295454382120826470417),(177,67102024383988087071866910),(182,414361405844873241),(183,77078245480453940586471476),(184,1148557006959190185),(185,76473782494092579695919132),(186,140204444541027),(188,9335079409979715223606),(190,810734804546076693),(191,93393430725369978469662740),(192,981897982156013608),(193,138549807366248),(194,77078245219249010892857498),(197,108202919607636518030991401),(199,140202632143007),(200,423374101181308948),(205,9150287705672744706070),(212,68629671273075783261677231825687486486),(215,1148557009174192318),(222,4501469480276986339350),(223,126035018168808969754673205),(224,2941237),(225,16711606441),(226,9408979023550479843517),(227,20737073181),(233,58035117846573382654697493),(236,129757942775889),(237,140204712665271),(238,262474421489111940856354586628),(246,887308094182588581),(251,138550545940501),(254,106115691372716),(255,4649935425711164605964572314135456940181061638),(257,7261830578286269596025549368918039),(258,869299743322611871),(260,139650056855604),(262,9408979023552157565086),(271,1134994527540666500),(274,3456788386828373837507289138230258900228161540),(280,139648446742621),(281,7121289982101303845017),(282,196269604307017),(284,8449401512213265580165),(286,71335183677961896585666736),(290,9298064320797154025604),(291,10921269719486788083750),(293,869298094457880748),(294,11363649248705133256724),(296,1026924081684324520),(297,139654620708929),(298,1135011022027219100),(299,9408979010356071800991),(300,1121522214719889577),(301,12483674284),(302,9408663730893022814361),(303,139654620577857),(304,1139548160047718581),(305,1130533264413204676),(307,9408979010355534749844),(315,9076667379610442629270),(317,1396185707164516383),(319,71939646596761015184359593),(321,170428463505427),(322,136900540088374),(323,122105418783589787358388268),(324,67963069564372893894241612690201296902),(325,421971072472991200474520751223059568115734),(326,5152209941008880448906723613417493),(328,262470492037462823644113813510),(329,3837377684776195489828),(330,841829452516177347846678298628),(338,1842008533156143110),(340,9408839372927153725590),(341,5132063706320707444827453511368726),(343,14905446628855839596585),(344,631424987049395402568706367510),(348,1148524020469432480),(349,1148524019194241177),(351,8458012414493703604840307800293382),(354,567612091668746423928229493552451414016006),(356,13208364209366676987945),(370,7221164283057729943153543209590852),(376,9408956492908697215096),(391,1031432078955454612),(398,140204712976574),(399,423368604898344982),(400,104465886920854),(401,76472712479359561232523328),(404,9335083946570127753244),(406,15238406774648604123174),(407,13208364209916567371849),(408,9408839382823362355357),(409,1148557006153883817),(410,140200686117036),(411,106115691282591),(412,1044961021390299300),(413,1040435979809554582),(415,3837386691973973590038),(416,1878058226131181645),(421,141574247968167191310537731872582193618964),(423,106114684543133),(424,566250962201062673701264147941851327021076),(425,227055459819545),(427,103915996954781),(431,58337164599812837742125081),(433,9298230997419579277484),(436,684616416888258584),(437,70126147047257542822797476),(441,1148557006153900192),(446,3523920656793876807186586587462738732013289495),(450,3300651863963010210227591049491471183862972422),(451,574473093641755076055350427780),(452,70126110063690805182537894),(454,1139516820879024281),(457,3383655),(460,12806820221327799377960067572629377884831456793494283587076117),(461,1148544910854791304),(463,105015642783903),(464,9408979019704001241245),(467,631425893670432554441829171358),(468,76775866208404963610247316),(474,9150346256868162322580),(475,139100905914525),(477,463926291855605782),(478,76473044462194545358848028),(486,2150158270166432550494117516427270),(487,108311694327940),(488,109411205955716),(489,14631461010),(490,124804368744580),(496,106115557081245),(498,125909249401001),(502,112163609419908),(503,125358017388676),(510,631407757753807323065209356340),(513,113263121064070),(514,126457663250566),(516,35737819299871),(518,106115489857695),(534,17114800297),(535,32039965642987193198198802),(536,9076820505846399418518),(539,70126184012810432111771782),(540,103366241173637),(542,138555176591486),(543,1148539963052384409),(544,6715376037489233362998),(545,106115490046112),(546,106115489849489),(547,15053020595190753755202),(548,70126110225837436143992964),(549,13208337187768711503919),(550,1121495274603683892),(551,139101174472878),(552,139100905971886),(553,224307217989731),(556,9408947485157673500831),(560,1148557005885464757),(561,13134568226422474448932),(562,13135613061535890161741),(565,130857454641328),(567,7379458821938318147612),(568,20737392660),(573,136350046027871),(575,4058752127208975482953),(577,1148518522240204950),(578,2765541519393570371840308731305626957322043413),(582,12544925484194460377161),(583,5497616179906585837636),(585,869298643274031261),(586,136902688039081),(596,846776247694762153),(599,1144045712428294318),(602,186930197921812),(605,27807802878564067291856908),(608,9335097462319832539309),(610,4706083593994512193179842765357076),(616,9335079428127093751968),(618,1585317101982449691),(619,135802303979668),(620,869299194170777760),(621,15237560095721850101786),(625,1062975419631083653),(626,5172628533689330145892145760018552),(629,27716837426),(632,869298094457749649),(641,1148557006153785504),(642,76471679389621192861393041),(643,1261043631872221192),(644,32040223865872979486744601),(645,1139531664621707438),(649,103370168060462165688172614),(650,1491011),(653,841875700422635098827136508024),(660,567643494639579544455698294409163197153308),(662,15436906723),(664,869283249036443676),(667,267426484283635819374929559620),(669,623987068029811007700732100742),(672,76471236519129239274692676),(676,140204511649887),(684,1148553160883183793),(687,1139548157161939118),(688,1121527164670107874),(689,131404995559591),(692,1071984270166769830),(693,1148557009710751925),(694,17114800357),(695,8781690634857772146854),(710,337598492872013224181001381655742219755542),(722,1112516666678870180),(727,886458763716739087169086742566),(732,1148522920823586975),(733,8412584591855373287478),(734,819754098428919829),(735,1148557009710751934),(737,200118431744044),(746,12953534641),(749,1648378493358686254),(750,1648386740299874350),(757,9408884439714182586569),(760,1144045712428351662),(762,1121492525825441925),(763,8449514117048363720852),(775,235303676428338),(782,70126147096801536703266948),(792,68915413009811295680380948),(793,306258520033099784),(797,136904701681880),(802,9408979013654204031144),(814,562167573797939605874769175981462533611526),(819,9187383865151929393302),(820,623990696688986379089479933980),(825,140203706269886),(826,1035927980457377815),(827,631425893375307183753488752797),(829,17614380569794185296514143875334610965),(832,1751936540138848260),(833,11437553313091718209561),(834,1148557009240957109),(835,1787965337157812228),(836,89767428043307229095829545),(837,16711999657),(838,1823994134176776196),(839,1842008532686258180),(840,1148557006153965749),(841,27985149972),(842,3800452657685006196758),(843,28790472774),(844,7261835529744121302002566739337252),(845,3547445),(846,1148557008569802909),(847,136904567087273),(849,140203236270257),(850,1112492474201571476),(851,1139536612960837796),(852,229260187877474),(853,188021387747335),(854,139101174423712),(855,12619050184275017670664),(856,3186967),(857,163424406791147737239764647940),(861,3514649),(862,3547417),(863,106115154313373),(866,7383678602128304713071653047050260),(867,110512261349521),(868,3547421),(869,1148557005482770607),(870,3547423),(871,1148548761762783391),(872,1139548159443722414),(873,35737819324445),(874,106115355779241),(875,98966516727829),(876,9335115477817450897565),(877,869298094457749663),(878,1026919681288339477),(879,981897982156251301),(880,1328620170566533186),(881,1837537925454864445),(884,3481897),(886,3547433),(887,14499618272979467206722),(889,1783483730447679532),(891,1819512527466643500),(892,1842030525603495980),(893,12101681162681919782980),(894,77075957791451526288629917),(895,77078319204407881946759340),(896,1040433780048076967),(897,9408979010358152175775),(899,2531625),(902,1783494729120989230),(903,2548009),(907,3547447),(908,1139548156826198109),(910,306275013378646036),(911,9150454352606141546512),(912,31435871780650792790573081),(913,3456788386828252150479121295447848218536230916),(914,311992928795602618697247981598),(915,855784545856987271),(916,12483698857),(918,3547457),(919,7416428880081804624008),(920,247610980104290664207699984388),(921,5940558740992907526172),(922,1044931332159897735),(923,9408839369072419717160),(924,5172640921551871582994739930275960),(925,42041865939130522820538404213370364024),(926,9335178537555465273437),(929,3481929),(930,3514697),(931,229256362475570),(933,93997893635177293057015828),(935,1139536614974103716),(936,1139510222534189209),(937,1139536614974202025),(940,2941269),(941,5030515475225687905584047291179061),(943,3984965149814021496868),(945,9335097462316812542088),(947,13134550210374361751588),(949,31435871654545605177688086),(951,900800198816596040),(952,864771401797632064),(955,17614380545027827802042692914963980294),(956,138548264091780),(957,1143994578694602878),(958,9335083936124767641753),(959,1044931881915957381),(960,881506399244266231986032812052),(962,3416421),(963,3481957),(966,31133566412661804285370376),(968,21103725755664602793293956060455157782),(969,24092852246),(971,140204444541154),(973,844307147164235817232902930487),(974,32946032786859614732861444),(976,1765480330611507246),(977,6936846558870360396928066777137156),(978,7084373967159050666048),(980,107598382910851808959569961),(981,227057339220018),(982,126034354072493372836585513),(983,1026930674324283433),(984,51177427936563469212387987541813526534),(985,564565947324798962360032346260),(986,1135000025098764425),(987,19949305399697012900945941),(988,1121524414883897496),(989,76471494881629913486237764),(990,616563055752248283043288350873),(991,77077212197062438848536726),(992,1117012568181407864),(993,9150409303414520447096),(994,1396151622304153631),(995,8560329705973257527465),(996,423372453524684822),(997,626466878999079603339101806748),(998,3383679),(999,1031423831812767891),(1001,106115624198304),(1004,140203236565190),(1005,86871888756769),(1006,1148524020133937302),(1008,463926293265195028),(1009,59489606058290455483288988573741162564),(1010,103366240133141),(1012,17614319630945720700304932218622590982),(1013,3991977687542609296293890848450006720660520964),(1016,1544748417559986184),(1019,140204712763580),(1024,548888),(1025,140204444287128),(1030,13134550210374361489413),(1035,112163609419941),(1040,423374102792151071),(1048,1387212592636117028),(1053,125359158239381),(1054,711649014467035166),(1058,136902687924377),(1059,3837386672181757526023),(1063,1139548160047718557),(1064,139101979811997),(1065,846776247426293908),(1066,9335173997121393336384),(1067,1035937877538168884),(1068,17114800359),(1069,8376897640729628997028321618444292),(1070,1148524020469325969),(1071,1040432131183337631),(1072,127005338443912),(1073,136904701452441),(1074,12101519019901194674201),(1079,1148547662855143593),(1084,1842008533156159492),(1091,1144039663100477509),(1096,14647012062338903851012),(1101,9334903781686459678748),(1102,136902620815512),(1107,35737819324447),(1112,15054074446299651407938),(1117,1062977069167222960),(1121,3984965149814424305732),(1122,9371972920119112179817),(1124,8412616116501197168692),(1125,136905708314793),(1126,38387195256937462955900969),(1128,1116972980930379896),(1130,1135032463845695593),(1132,9408879935012627415209),(1136,1148557009173799084),(1142,140200551833772),(1147,3992255357787822697983132766719908444970729476),(1152,32040039443471534716403716),(1154,881516076001036457593285656644),(1156,138555176779945),(1160,188023401332809),(1161,22952075343),(1162,846776247090651269),(1163,105565196902452),(1164,69823140833611887920095368),(1165,1387141674270367769),(1166,423374102657703958),(1167,3383639),(1168,869291496783978649),(1169,3383607),(1170,18740379517029239962648584),(1171,2287643992258695602198),(1172,28318010464902690997973752619012672195767316824068),(1173,186918318972933),(1174,11363937476332505939988),(1175,1261038134381191188),(1176,315282212633387028),(1177,423355958836772884),(1178,68915892922438771221643292),(1179,140204713017564),(1180,188021186420767),(1181,1062970470419120180),(1182,130304208306228),(1183,139104932896988),(1184,572014334193557566),(1185,7969862721992052097160),(1186,14094442945646938538046),(1188,140204712886460),(1189,9187505462337841201176),(1190,136900540301385),(1191,423388947205881876),(1192,1121526064084385918),(1193,136903694205000),(1194,140204713017532),(1195,1148557007965921461),(1196,1544786355409256480),(1197,762602499997652810349299400724),(1198,51681744683028),(1199,31435797858561011438878740),(1200,463901001544548359),(1202,1148544912331448513),(1203,2287643992259098345492),(1205,1148557008704118967),(1208,1148518522240098454),(1209,3416405),(1211,3468402261008142565396),(1212,8596867351469420511256),(1216,8006697660043565269044),(1217,17114800360),(1218,106115489931424),(1219,69825162952724),(1220,1387138925356941332),(1221,136904768684215),(1222,1121515067961434281),(1223,139103590645948),(1224,139104060145843),(1225,1031427680909017257),(1228,16711876791),(1231,106115624304809),(1233,1148547662922252463),(1234,9408979015856314253487),(1235,1139548159443738805),(1236,1148524019664019609),(1237,139104999931965),(1242,869295344739147911),(1244,1148524019664150688),(1245,1139548159443640477),(1247,70126110225834137407783044),(1249,3416373),(1250,139101979771037),(1252,1535756613347213332),(1253,306273915075067924),(1254,306275014788022292),(1256,3837377684774584614932),(1259,855784546259771542),(1260,76473007717346079250292900),(1261,140204444549336),(1262,1044953871007285272),(1263,3514709),(1264,139100838273117),(1265,8560158541147924627616),(1266,1139541563179573456),(1267,139104999669853),(1268,1139541563179573424),(1270,17114800344),(1271,1040442026653720711),(1272,16712007863),(1273,1044930232648499336),(1274,8560158544446727987336),(1275,106115624149152),(1276,1139538263033618601),(1277,27716730902),(1278,1071967223843987592),(1279,905329639316308104),(1280,1139516820409262233),(1281,11400556238304780271652),(1283,86871619674145),(1284,1148557009711120606),(1288,1148524020133863584),(1289,1387141674270367780),(1291,100617461989524),(1292,22952271942),(1293,3837251568591855321096),(1296,107598235332395619655786537),(1298,3514711),(1300,89464348029142593159110694),(1302,1148545462221480112),(1303,22817447965),(1304,16712007911),(1305,1387199398496583700),(1306,107598124629397786098835497),(1307,36835787194388),(1308,1026930679088717888),(1309,8781695134059420057773),(1310,130857454665901),(1314,186923755470921),(1315,98966515687445),(1317,106115489980583),(1318,22817251348),(1321,10330361346455935041553),(1322,1026930678283411508),(1323,1026930678417629238),(1328,1387138925356941337),(1329,13208364209916567396425),(1330,1139514621720789020),(1332,22951682079),(1333,15827774833589406449732),(1335,103366375415941),(1336,99517749108884),(1341,1139547607808778304),(1343,9335174023513095176360),(1344,22817644612),(1345,186933889433620),(1346,70126110225834137407889544),(1347,315282213841453078),(1349,414348759582031892),(1351,1035953266741813289),(1352,74960817064825511073480744),(1354,1396151622304055327),(1355,1148557009711120574),(1356,1396220891536605206),(1357,100066027872310),(1358,139649251794984),(1359,138550680207383),(1360,69823686418461),(1362,1121531562716373145),(1363,7969898751339095335045),(1364,7674606730971398152334),(1367,22818234460),(1369,9187383865151929393300),(1370,136904768807128),(1371,9334921796642577686697),(1375,4685788276936067563551),(1376,1040450824827363480),(1377,7748766872050519959116362566647870),(1379,9335174023512826806453),(1381,139100369068205),(1383,186923755315220),(1384,51683220701204),(1386,103366241173525),(1388,12544812900801583775764),(1390,462838519510496423441706004650627793494037),(1391,31435871794173687307223060),(1392,74960337616136971368841336),(1394,463921344053166100),(1397,1261038134985170961),(1401,3481959),(1403,869299193432563872),(1406,1837526928325197890),(1411,1035937876733272169),(1412,139105000005820),(1413,1139516820744831124),(1415,1148553160883462334),(1418,99135754491495030840434705),(1419,1031423832416788613),(1420,13208364209916567396390),(1421,1040435979809628310),(1423,1148524020133961878),(1425,1612345298226061350),(1429,12654934852911363571720),(1431,1148553159809417388),(1432,107598235332395619991330857),(1438,27984953364),(1440,1148557009710989502),(1441,9335079442970970595496),(1443,9335178530949804883988),(1444,71335183677961896854094021),(1445,9150454357554480742416),(1446,119687567306487366009823269),(1447,186923352334356),(1449,1148538864144252992),(1450,15385134052158273372197),(1451,869299739899117598),(1452,129757943029936),(1453,981897982156210240),(1454,423388946198896660),(1456,1144034165945630846),(1459,869298093987987519),(1461,4021795574921199894572),(1462,6896281739058151410905390025973766),(1465,200118431744049),(1466,103366375415956),(1467,76471679358095995268432018),(1468,1148557008100057247),(1471,1139542110049312935),(1474,616564265785070720821954609216),(1475,139102919237789),(1477,9408708775685859303581),(1482,106115557138460),(1483,1139516820879220884),(1486,13134568226422474448964),(1488,1139516820879220900),(1498,1535784104560762918),(1499,9335165015761937146024),(1501,15680200863405396246536),(1502,257506036793989633953746812936),(1504,59490174161313986950119928488872411177),(1505,16913006713),(1506,1603340298196131908),(1507,140204712624301),(1508,140204712566957),(1510,31435871794173687508795433),(1513,9076843046387410460847),(1514,869298094457880751),(1515,869298094457880735),(1516,66796988920401885345120297),(1518,9335169515514481582200),(1520,869299194304913553),(1521,13208332683068297371689),(1522,3800443650485751324692),(1523,107598235323386769858469924),(1524,1585381974108504096),(1525,1117012568382709880),(1526,139103590383803),(1527,8412562074958963245224),(1529,2941239),(1530,139101979713693),(1531,1878141249326121028),(1534,139101979844796),(1535,9335174025162966974664),(1536,9335178501271581335606),(1537,1148555360443162783),(1539,136904835801240),(1541,11437445232199360462895),(1543,16712122537),(1544,1035913682980986908),(1547,188022797033503),(1550,139105000005852),(1557,51678992842772),(1558,83019436367892),(1560,227056064118857),(1561,1072180899670766655730818007062),(1562,8560113501852780404871),(1563,9371702663459204046949),(1566,423388946198945812),(1567,51680603512854),(1568,188023401160726),(1569,2040039),(1571,170427993604115),(1572,16712122597),(1573,1121526065091354820),(1574,136905708077208),(1575,136905708347544),(1576,1860043277731438630),(1578,74357424264358147300638888),(1579,16711999717),(1580,4021795574921199894565),(1585,1148557009912316094),(1586,3837386693623442341908),(1587,463926291855605780),(1589,3984965149814424109076),(1590,17046945887),(1591,188021186420761),(1592,1261043631469543444),(1593,19949305399692064763060228),(1594,1062977069301235887),(1595,8560140525649903517832),(1597,306277763567206420),(1598,32989040255005),(1603,140204511650014),(1605,252563344724350999821138575364),(1607,1139516819939500185),(1609,3456759802610970310560007358970267057571020804),(1610,140201625632927),(1611,1139548160517480621),(1612,1148557008569901229),(1613,1148557009710604447),(1614,4501446939737518915604),(1616,7969862720892540469396),(1617,16711999704),(1618,9334953329537020305540),(1619,1842008535035191302),(1620,229265019519026),(1621,16712122473),(1623,8560081976655523029127),(1626,1261038135790534681),(1627,140204712624221),(1628,1878068121399910453),(1629,1387141674270367764),(1630,140204712960220),(1632,8560113505701406646407),(1634,1387212592770359321),(1635,136904768561305),(1636,16711876809),(1637,16712122569),(1639,188025012019279),(1641,138551888052305),(1642,1040435979809603750),(1643,6896281735733605420475958677643270),(1644,72241878047170969931948228),(1647,1121523862778921014),(1648,1148545463832068262),(1649,71335183677961894706446504),(1650,136904767946806),(1652,1148557009912447198),(1653,981897982155882520),(1658,136905774579814),(1659,170980366802975),(1660,423372453524709407),(1661,423368603690278932),(1662,423368603690311705),(1663,121502343282708),(1664,1139541563179376841),(1666,9335047910074916995096),(1667,1477237857684365380),(1669,1139538264443191472),(1670,1139540461788561564),(1671,1067459227310989472),(1673,423355959239450644),(1675,1783483732930953282),(1677,1396149973036736537),(1679,8707908163813707972808),(1682,2150187984958800258232302042628102),(1683,31435871654545605177688095),(1684,995352147396837396),(1685,11437445230550093045801),(1689,74357424264358147099312296),(1690,197369250168905),(1692,3800484193328966434857),(1693,3837386693624717713449),(1694,1148555359906750654),(1697,71335183677961894102401192),(1698,188022797033491),(1699,1044931881915957285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ddc211803f0835 0xfe1ed8a45093e 0x1d0c01f839911c5 0x130c3b2876912e6) (w 0x18ac0c18649119e 0x6d43f681ab04be 0x402480db1056 0xe6608a8485026a)) (q (w 0x16ac073842713f1 0x238c04381410306 0x1da44b98743007e 0x32446784c30eca) (w 0x12140d581b50fda 0xe402480db1056 0xfe000825f0732 0x2b447083a10869))) (q (q (w 0x4542d5839b0062 0x2b6043862b0c92 0x39e3e1807b0735 0x21c05680310071) (w 0x2fc25c88e307ae 0x2b443b284e712e6 0x60c12f80010986 0x30ac41540ad807e)) (q (w 0x401f80ad017f 0x258418e88f8807f 0x233c06780dd0d1a 0x1b8c5aa40ad85b6) (w 0x2b4417c82fb0972 0x27c37b86f9015a 0xddc1bc869b12e6 0x1f243b6876506ea)))) (q (q (q (w 0xfc45482db0986 0x124000825f0cc2 0x323c415403f8306 0x130c3b28973145e) (w 0x12401f88bd015b 0x114000880f0306 0x45668082f0807f 0x6d63248c870bbe)) (q (w 0x2a5a143c377050d 0xe6631485ed074a 0xe8606480f30769 0x22a401c836f178d) (w 0xe840d58849020e 0x60c02480db1056 0xe8612f80f30002 0x321c213c9c505e1))) (q (q (w 0x1f8463d88f90686 0x2c62242c64907b6 0x175c0f984b70eb2 0xc44fe824109ce) (w 0x1f8447180870b56 0x1734163815b11f2 0xc600088a90072 0x1a6c17c824d0189)) (q (w 0x244c57e84b70ec2 0x7fc38887651816 0x238c2d581b511f2 0x20ac346868f090a) (w 0x424082809d1092 0xc416d81070da6 0x446781830092 0xe8412f866101e6))))) (q (q (q (q (w 0x175c58c88f88063 0x16ac30281f3041e 0x21c24b82d113fe 0xe4c3ba88e30a46) (w 0x13bc3ab89730eb6 0x144158187145e 0x1600088a900e2 0xd941aa833709b1)) (q (w 0x2124062c1b10466 0xc445e8005020e 0x124022803f01e6 0x16000880f0306) (w 0x19cc30a85ef09c9 0x17441db83a50ce2 0xc632486570cb6 0x179458486770e9d))) (q (q (w 0xfe08681e70c92 0x96c022c5d312a9 0xfc15487bf076e 0xc427a84f30f82) (w 0x22a4369882b0356 0x13fc424890d16f2 0x60c02484f90a02 0x400288ef101e)) (q (w 0x78430f874e807f 0x436089825d12e2 0x1f0c14e807b0471 0xedc01c88e1040e) (w 0x23b410641ff86de 0x196c2e9823989e6 0x18ac32481ff12aa 0x3cc01c41ff821a)))) (q (q (q (w 0x167c24b89f90986 0x25cc48f87750a46 0x20ac51784ef0eae 0x434424819703fe) (w 0x124454867d121a 0x14477880f0306 0x31d201fc03f0002 0x4361ad83b70e52)) (q (w 0x4345f6872916b1 0xbc20ffc59f0b8a 0x192401886570ba2 0x13cc0ff87c08063) (w 0x2434018825f89ea 0x102441588490cfa 0x12401f82db0da6 0x400288ef0306))) (q (q (w 0x167c1688d0a807f 0x14043ba8523092e 0x28bc277884912e6 0x2bc41581870362) (w 0x41c056407180e2 0x13fc26cc8490743 0xaec1b3890d0466 0x140461e44e5836e)) (q (w 0x13bc06288490bdf 0x22a4272882b01b6 0x23bc01f88bd00e2 0x60c024880f000a) (w 0x172c49b40058002 0x24345bc82f109ea 0x445481830cfa 0x11e4208808e807f)))))) (q (q (q (q (q (w 0x13e400b84bf0a46 0x2de4097824d02ca 0x1a6c364891f0eea 0x1d5c4b9890d0d7a) (w 0x28bc277867d0ec2 0x60c01f882b0692 0x22a40d3804901ae 0x212200bc0050002)) (q (w 0x1406b80170232 0x195a00bc0010092 0xfe2e883e704c6 0x13e427f8b791219) (w 0x23bc0188252811f 0x2472126c8ef04be 0x152a131c0fd0a02 0x171465e81c908da))) (q (q (w 0x2de417f82f10b3e 0x19f43b0890d0d36 0x9344158349145e 0x5c47782631092) (w 0x35c0c180011152 0x246a00bc049000a 0x1f241d7876d0d36 0xb6c06b8cfb0986)) (q (w 0xd1c48d424d8202 0xddc1bc89c30df2 0x249c54586b715fa 0xde60d38c7109fa) (w 0x233c00b8101049a 0x12400280d70002 0x2ae13280aa802f 0x23e280808f1091)))) (q (q (q (w 0xb42f485e30809 0xefc30285c5089e 0x238c16885ab0c0e 0x1dd42918497093e) (w 0x20ac51784ef12e6 0xe3c0d981ad0fda 0x23c0578187136a 0xb442e6824a805b)) (q (w 0x2bc32480c28497 0x139c125865e8187 0x2fc047836715a2 0x23c016884901fa) (w 0xb609084cd01ae 0x2fe277819d1515 0x13fc42483311219 0xf0a1d7c4f90a02))) (q (q (w 0x61c0d283750e3e 0xd9c1d78cfb0f92 0xb6c08080bf1056 0x5c45e802d1152) (w 0x124000800501ae 0x190414840058306 0x50c088877a880b 0x131c0438aa70cce)) (q (w 0x1a4c38841118356 0xd1460586f68823 0x27c445144e5868e 0x1a3c229459f8b52) (w 0x32741ee83db0b57 0x139c60e464798f6 0xfd43f089871142 0x1a2c31b859f0c22))))) (q (q (q (q (w 0x1ff233bc5a909fe 0x70c349c89f108a 0x202442288dc8d87 0x25cc3c289048dc7) (w 0x31040de87650c7e 0x24120dec52707b6 0x25cc3c281bf0c7e 0x19f41428004837f)) (q (w 0x143c288801e8de3 0x13e42eb8a088deb 0x1d943c784bf14c6 0x188c29383db037e) (w 0x1a2c47e471f87ea 0x1433e842d0e93 0x1d0437d813a8e9b 0xf6c0de81bf01e6))) (q (q (w 0x2d8237dc3f50a4e 0x30740ff84f309ea 0x1bec3bbc8f30eb3 0x1b4c41781ab0192) (w 0x184416d8409109a 0x204c42288e7181e 0x1433e86f10e9a 0x1f8a3bdc0490306)) (q (w 0x31ac3a0878f0b82 0x1ddc29383db037e 0x239c60786110ef6 0x1b4c409882f108a) (w 0x1bc40c180050cfa 0x14216874d0092 0x1d3628884588307 0x196c32c8d050b9a)))) (q (q (q (w 0x1dde3248c03076e 0x196468285d30e99 0x174e32483b70cb6 0x14446758d05007d) (w 0x174c1d28c630a1e 0x14541bc403f8c46 0x40412680d7061a 0x1243788183049b)) (q (w 0x1ff426589988307 0x174e49a88b486f3 0x6fe29383db037d 0x174c34f84411039) (w 0x24445508765037e 0x1a2c2cf84ff07ea 0x80c24d86e08883 0x1d943c7841b1222))) (q (q (w 0xa12101c1bf0e82 0x12420383790882 0x323c41242858d86 0x10142594379916a) (w 0x329c2aa8afd0e8e 0xe0c1008ac31282 0x25cc27f82db157e 0x1f543b48af30eca)) (q (w 0x33c1fa8a19144a 0x11064278838880b 0x7fc191c4f50645 0x24fa0ffc0c5127e) (w 0x41c2028ad109ce 0x13fc40081ff0882 0x6fc1bc88cb0c22 0x1245508a190eca))))))) (q (q (q (q (q (q (w 0xbf20ffc28507ea 0x20541a181c9080a 0x207c0628b090e9e 0x232c308861303fe) (w 0x1d9434d81bf06f2 0x20045508a190eda 0xfd4024828505b6 0x28bc3ac882e83ff)) (q (w 0x213449c876512e6 0x184431188c1018a 0xaec45a44059196 0x314426444191e6) (w 0x6f438f81071182 0x13bc06d85ee8aab 0x110406288251082 0x7fc2028555116a))) (q (q (w 0x7fe142804907ea 0x25cc5178c8f104d 0x210c28084c30eca 0x7fc45b80c50cea) (w 0xa14186868b0092 0x11ba0ffc407113a 0x130c3b28973145e 0x31441f81070a02)) (q (w 0x24b2202c8451166 0x1844584874f0686 0x28bc3b0869b0c26 0xbcc42787f30dae) (w 0x8ea220c61105b6 0x198c2ad81f31466 0xe4c3d582db05a2 0x28bc3b087570d36)))) (q (q (q (w 0xb6c17987f30dae 0x1fa2aac5270092 0x12bc063843500ee 0x474153816702d2) (w 0xd3c1df83c70c0a 0x1fe1eb82d10946 0x139c68285c11186 0x15541b3865b0cb2)) (q (w 0x185c220894b0a4e 0x18dc40986110c2a 0x1ffc40285ad1306 0x1240ff86e3080a) (w 0x31e142830d0d16 0xf042d185ad15b1 0x1641a181c9047e 0x4ac48d8a6103e6))) (q (q (w 0x1af434d8973062e 0x1db43b283750e2e 0x24cc26187c9030e 0x47608082db01ae) (w 0x20bc0b3c5ad1305 0x8141e041ff9046 0x31b4102c1ad069e 0x27b43dc8982850b)) (q (w 0x22ca220c367050a 0x7fc22088c102ce 0x2f9428c893082cf 0x47427f816707ea) (w 0x35c0908101017e 0xa8c2fa838682cf 0x181c1df85c5089e 0x27e416883370c0a))))) (q (q (q (q (w 0x148c4f88497106e 0x25cc07e87750b52 0x13bc517819d15a2 0xe1e27f80d705e6) (w 0x155640e84951045 0x81441b8495107d 0x1ee431b420581fa 0x139c32d86110c72)) (q (w 0x15541b3820515a2 0x13fc06b8121070e 0x226424a88b2840b 0x19da102c167040a) (w 0x59c06b82050386 0x27b44cc88ac870f 0xe1c67285ad0996 0x209a1c3c12102ce))) (q (q (w 0x40408e80bf0882 0x1a2c45b80d70242 0x25c34583871146 0x1484568411d8242) (w 0x3312220ccfb070f 0x139c3b6865b0d36 0x125606b8ad10986 0x249c68d85190821)) (q (w 0x125427c867106ea 0x104606b86490c46 0x31e024811d018d 0x1fe408ec4c71991) (w 0xe4c34c452190e2 0x1a2417d87050aab 0x12da2cfc2db03a2 0x1c2c1c289df09da)))) (q (q (q (w 0xe1616d82f918f6 0x89c2e9c1cf0e45 0xe141a183bf055a 0x34ac50c837506fe) (w 0xafc38886e70eca 0x7ec16d81050212 0x2fcc11243858b3e 0x233434482290d32)) (q (w 0x17d60fd82db03a2 0x208c2638531027d 0x213a33bc0c90dae 0x25e431b86898c22) (w 0x34aa370c62f100e 0x1641ba822b0e1e 0x6dc09d82ad0782 0x19dc1b386e11402))) (q (q (w 0x32406d80dd0bea 0x4140838109070a 0x14840fd831f01e6 0xb6c179880109fe) (w 0x19de08489608a43 0x3122290c0c70a41 0x1a2640c88730d12 0x1a240c586651a55)) (q (w 0x1da438b81bf15e6 0x2a8450c876d0eca 0x1486063852107ea 0x19960e883db1395) (w 0x2862344cc4310e9 0x1c14320891f016e 0x1b8617c8c7b0c8e 0x286425b842f0971)))))) (q (q (q (q (q (w 0x1c14385891f13be 0x1c5c06f85d2885f 0x183a06fc7610eae 0x13a432180b70d2e) (w 0x28bc25b84b9069a 0x1a04229871b01be 0xbec13281cf0d1e 0x41408486e1085e)) (q (w 0x2de16d866509fe 0x1a6c17c80ab05f5 0x13bc1bf83810eda 0x2dc56887c90986) (w 0x22c2055c4ff05b6 0x277c50c86af0cba 0x1c24385891f0e86 0x2de65382db0e0a))) (q (q (w 0x1974223849b0845 0x1d0c50c86af0c82 0x1d5c3ae891f0f56 0x2092132cca705b6) (w 0x176a211c82718ae 0x1904189866b03ea 0xb1414887110fa2 0x19763d38afd0966)) (q (w 0xfcc24c8b2b097d 0x9941e083750cba 0xb6c298813b00b2 0x33c06d80c909fe) (w 0x424653810701e6 0x202431d880684cb 0x108c1b382650996 0x329c06d840708a6)))) (q (q (q (w 0x2db2132c8010212 0x25cc48f87450d5e 0x8b437386e50dd6 0xbdc1a183c7055a) (w 0x14c409d8059016e 0x74406d80c905b6 0x328c40440b787b6 0x99231dc4cb08a7)) (q (w 0x3cc0838109016e 0x2de203863b1002 0x1a6c1e085d31061 0x1db40fc85310e2e) (w 0xc7c1ba837f0706 0x18ec05b87c90986 0x1a2405580db019e 0x2004063840709fe))) (q (q (w 0x12da05bc52105b6 0x218c3fc42659392 0x108a31dc87510e2 0xd0c1b382f9038e) (w 0x73c2d580de8847 0x1d8434d82f905f6 0xab411640df85b6 0x14c400e8025078e)) (q (w 0x37c51782950972 0xb6c15f86e70846 0x208c4318826804b 0x196c1ba894481bf) (w 0x120406f83670782 0x139c27484ed1a4a 0x286451784b70a62 0x1c2c48f87cd13be))))) (q (q (q (q (w 0x940e882fb0e0a 0x41c08284ff05b6 0x165451840258212 0x37a14ac8051012) (w 0xdd41c18531024a 0x9456887c909de 0x20fa012c4ff05b6 0x41c65084c7081a)) (q (w 0xf041ba87c901e6 0x36c06f8367036e 0x18ec14a80250192 0x31c29080b709fe) (w 0x1ea2012c2db1002 0x12c432f80b78b82 0xfdc54340df89ce 0xdf417b412583f2))) (q (q (w 0x1a6c695837f0ba6 0x7e616d87170dda 0x1c2c11289df1255 0x174c17d82270452) (w 0x1c443738d2b06fe 0x7ec16d8801057e 0x1c6c29442258b3e 0x130c340837f0eca)) (q (w 0x36c16d81250f92 0xf6c0e880cf01ba 0xdfc2ed866a824b 0x1ea4135834d0492) (w 0x1a6c3e6878705ee 0x1d5c3ae860908ee 0x29141498b5b0ec2 0xb6c27384f509e6)))) (q (q (q (w 0x9261ed81d1103e 0x192c4e2858f1709 0x2db214ac65b0c32 0x1d043858d0713be) (w 0xa541a187ad05ee 0x1a043d3871b0492 0xf6c0928109194e 0x31c43582db03a2)) (q (w 0x37445b88631166 0x13fc06d881f019e 0x218c05588b2824b 0x49445a40ab916e) (w 0x22dc0558a310b12 0x55a055c0c710d6 0x18d43b8861d0c2e 0x4f42d0807500fa))) (q (q (w 0x12cc26388b507ae 0x244457e88b30bea 0x1ccc3b0876d199e 0x3cc08381f91072) (w 0x1ffc17984ff063e 0x207c65380c903f6 0x374340871b01b6 0xb6c43586771002)) (q (w 0x20043ff80ab019e 0x263a092c0c7004a 0xbe44c3834309ce 0x414112842f07ea) (w 0x19dc40084ff063e 0x167c45a81fb05b6 0x1ffc43580ab024a 0x9640080c7004a)))))))) (q (q (q (q (q (q (q (w 0x18da055c5950995 0x4f63138125989e 0x1ff20abc1d118c9 0x189c451413d827a) (w 0x227a0fcc6371462 0x228a112c8a310c6 0xef2124c1f90b1e 0x9260fc82490b1e)) (q (w 0xa56012813d01b6 0x23721a6c58f10e9 0x189c31c84c70b1e 0x2c52112c1f9044a) (w 0x1ac4085437d893e 0x136c3cc80bb029a 0x343422a834b0b86 0x197c273824902ba))) (q (q (w 0x170413586090686 0x7443d48a3512b6 0x1d5c3b0869b1002 0xf6c25c875d0f0e) (w 0x130c68383f7069a 0x1d7448f87431432 0x7e41ed84b90eae 0x23a205dc22509fe)) (q (w 0x2ec085c58f0b36 0x9409e829503f2 0x189c44f40bb818e 0x7e631e8637098e) (w 0x7e4112c5a7113d 0x131c1c688228493 0x92612486270c72 0x92448881bf0ec9)))) (q (q (q (w 0x2c24450426b81b6 0xa5630886271136 0x5e21a5c59b1141 0x18dc2cd8825036e) (w 0x13fc1358179852a 0x36c05d8025027a 0x19040a684da84d7 0x20fc0a6c10303ba)) (q (w 0x203435683df0362 0x18e426388711442 0x1d743c382250c4e 0x28bc5508ad10eae) (w 0x31c293824909de 0x2282112c1f909fe 0x236a124c89f0b42 0x189c31c84c70b36))) (q (q (w 0x7e60fc82250492 0xfd43f08aa102f1 0x4f440084ff03f2 0x2ee13580bb004a) (w 0x1d940df859b1169 0x22da09ec4ff1222 0x131c459813d0b1e 0x226431386370c72)) (q (w 0x9601280bb0ffe 0x1e2c3c186ed0aa9 0xb6c29381d10a72 0x4f62d389828177) (w 0x326419a4179900a 0x5e4203880283f3 0x15620bcc0251026 0x239c4118a010bf2))))) (q (q (q (q (w 0x89631c8637098e 0x18f2124c1b70571 0xd9c50089510bfa 0x188c473882f098e) (w 0x31244794225844a 0x163c47e86fb04d7 0x894064882f036e 0x1ea215cc63701b6)) (q (w 0x17042738235846a 0xd361ed89551292 0x113c19a85ed0cdd 0xd941b38827077b) (w 0x216443a44238c92 0x10bc1a6810a885f 0x2802211c6370846 0x1156412842f8bfa))) (q (q (w 0x13dc19a84dd1681 0x252422a8c990492 0x92631b89550fee 0x11561b38c491049) (w 0xae4211871f0492 0x92606380db044a 0x2a1c19b81071099 0x7ec32c82730782)) (q (w 0xd9c50081b705b6 0x21fc41788ad07ea 0x1844311862719ea 0x31c06d82250492) (w 0x13742f9866c8493 0x25543fb894909ee 0xcd42df42b98c92 0x239c15c848186ca)))) (q (q (q (w 0x57431c8637098e 0x170405d4225844a 0x23cc0e88b470a43 0x22b4263863d0b42) (w 0x189c67a887f11ce 0x89611286110c46 0x14a64e8860d0cc9 0x1624479888703a2)) (q (w 0x55c1354531880e 0x89443f853111fa 0x7444af426b8c6e 0x61c291453187b6) (w 0x42c31b4555878a 0x14c41de88748ab3 0xae41a183650ab2 0x192431b842302ba))) (q (q (w 0x255421782b8877b 0x25cc51742b98c6e 0x2d0427c84bf0eca 0x11541b28423866a) (w 0xae41a183f50a62 0x10bc2118818885f 0xfd415c836506ce 0x924112826b077a)) (q (w 0xa6c289426b818e 0xcdc38283c5123e 0xd0c1b2844f05f2 0x41c42681b1014e) (w 0x7ec4798a8701e6 0x22b41fa815705b6 0x188c3138cf510fe 0x924112826b0c22)))))) (q (q (q (q (q (w 0x55e01280c702f2 0x27b20bcc9230659 0x28e411a4225898e 0x2d0211ac8b3116a) (w 0x926324866f0922 0x17042738c490469 0x188c32489550cb6 0x8d6063886b044a)) (q (w 0x9ae32485e70cdd 0x226441c850119f1 0x9ac1ba88ed074a 0x207c11a836f076e) (w 0x255211ac62301b6 0x1d741a18787016e 0x22d451c8ad90a62 0x8d41128c491166))) (q (q (w 0x1ffc43588c10c46 0x96063802502ae 0x1c5c46e81fb0635 0x41c261876d0b1e) (w 0x227c16c883f0706 0x2e5c27f83050362 0x21c447383611616 0x18e431b84c71302)) (q (w 0x260466440b78c5e 0x8961b081579112 0x2eda11acccb1009 0x8d4308826b9612) (w 0x134211ac7fb06c2 0x2dc4c081391892 0x55a05bc62f0c72 0x18f20abc62f176e)))) (q (q (q (w 0x55a14dc4c70b42 0x89405b86111612 0x94063862f046a 0xd8426b8c4c816f) (w 0xf6c3dd41578ff6 0x163c085888d044b 0x1d0c5798bc0846b 0x149c3b287690f0a)) (q (w 0x219c4458a551432 0x21ca18dc3f5080e 0x16ec4208abf03f6 0x134416c81b1044a) (w 0x8d41fa831b060a 0x14fc4c842358c6e 0x8d2196c30b060a 0xcb447942359892))) (q (q (w 0x18dc11a8897044a 0xc6c2c7888c846b 0xd8444b8c49065b 0x2f3211ac637046a) (w 0x108e203888b14aa 0x139c211852f1279 0x196432d8867111a 0x8d4312861109ae)) (q (w 0x14bc49e8d42885f 0x223418d84558b36 0x10bc1b28361112e 0x55c11a86130c4a) (w 0x101c6264157880e 0x2edc2658ac6846b 0x101c3fd8361046a 0x13441968896846b))))) (q (q (q (q (w 0x18e409c86371892 0x219c5e6888c865b 0x101c5db888b14aa 0x184432d84e71612) (w 0x18c2217c32d0c4a 0x223444081fb08aa 0x10bc1b2836110ce 0xcb430986250c4e)) (q (w 0x2dc0ab80c9046a 0xae205bc025018e 0xda424081578c46 0x9405b86610c46) (w 0x13e469a818a816f 0x19243378b410bae 0x29ec441423587ea 0x9601280b70573))) (q (q (w 0x2de06d89c9145d 0x35c27f81010881 0x10be0d28a52865b 0x110607e81931265) (w 0x21ca22ac0bf1035 0x298425c82210a66 0x1af434d89730256 0x1db43b28a250c1e)) (q (w 0x1254261831f0c7e 0x120606b810105b6 0x35c27f83871265 0x270c3c286c4870f) (w 0x1a6c3c386c48923 0x333c07a87610eba 0x21e43cf84910eca 0x7444e883df07c6)))) (q (q (q (w 0x3d61c380d70a4e 0x49208fc1a5023d 0x2c21c3c0250242 0x1f7c2ad82d50956) (w 0x1834444842f0b4e 0x27ec18f86950d6a 0xc9a058c10103f6 0x93c07782190182)) (q (w 0x29bc5a18169001a 0xb9c5cb84d117de 0x18344e840ef86c2 0xd441ef84b882d3) (w 0x298438589c313be 0x270c0e88a60849f 0x346c1a8c7110e96 0x93a248c0d70202))) (q (q (w 0x40406b81d10cca 0x884095424f85b6 0xc7c3b68a610d7a 0x40416d84c302fe) (w 0x1fc4261451381ae 0x4ac0d486b48a67 0x29840e582210df2 0x5fc1bf8381062e)) (q (w 0x40416d84910e96 0xf6c29441a981ae 0x6a4289452983a2 0x35c2cf824e8353) (w 0x227c2cf88dc849f 0x1fc462045138a52 0x3f428685328a7f 0xa461e482908ab3))))))) (q (q (q (q (q (q (w 0x22240fd81010005 0x7b22c4c88d1102 0x2c242a1854506ca 0x3d42d5c8a10b8a) (w 0xbcc28a86130c22 0x189419688691146 0x31c1c38627004a 0x2a8414a40f58b4e)) (q (w 0x3d444f851307ea 0x35c19688a310d2 0x189c3128025018e 0x1e4c05840f5870e) (w 0x13fc44688810202 0x9ae1b0826a8163 0x189c31286110162 0x3d41c38025018e))) (q (q (w 0x61c05388328163 0x3244998441014f 0xd841828101176e 0x3d4058886710d2) (w 0x184401280c709fe 0x2c61c386270c2e 0x3f428681891265 0x6261b08bb681eb)) (q (w 0xa5628683830f91 0x1aec4ef8b4f1969 0x23cc0e88a610e16 0x35c08084810822) (w 0x1a6c3c387808823 0x1102240c7610eba 0x2fc41744418a02 0x28bc60885388a27)))) (q (q (q (w 0x170438484810f0e 0x12060e88b4705fe 0x29840fa81cb0e49 0x5fc18b83150a12) (w 0xb6c28a84410e96 0x16ee06b830d0202 0x1a6c054c0a90f61 0x16ea2e9c0ff0ec2)) (q (w 0x225a2ddc4110a5e 0x21fc45685bb04d6 0xe1c30886230c4e 0x2c60588025018e) (w 0x40416d8351062d 0x2b44274824e86a3 0x40406b84ff0352 0x2c4457886b0b76))) (q (q (w 0x2382012c0c7004a 0xedc1b780c78bce 0x11440228458849f 0xae22ddcb41074a) (w 0xe1c3138899004a 0x35c1a840258162 0xcbc2c788f48163 0x13fc261876915e6)) (q (w 0xcd21a8c5b50b66 0x28044aa83c104e6 0xef2139c367036e 0x36c57288f50d16) (w 0x20a431c84c711be 0xe1e01288b904e6 0x55e447836102ad 0x9cc41484ef070e))))) (q (q (q (q (w 0x131c46f8351120e 0x9445c86390c6e 0xbd41164351824a 0x1f5c3e886ed0e8e) (w 0x16411b866b10ee 0xf0409d82ad06ea 0x20a41b381b71402 0x16cc2db80c901b6)) (q (w 0xf6c63542378b6a 0x8dc62488eb05eb 0x18e431b84c711be 0x49427f85b50b62) (w 0xd4407980251172 0x8941ed848e824b 0x16d42d88c4911d6 0x3bc08088a4846f))) (q (q (w 0x131c2ca85a11016 0x18e411b88df0b5a 0x49444783610c6e 0x3be1a880251172) (w 0x23ac465832f0779 0x28bc3ab839305ea 0x9cc46f882901b6 0x16cc2d88639098e)) (q (w 0x49601288b90b6a 0x40407e8b570b7d 0x4940ab4237920e 0x3bc48382371016) (w 0x3be01288b906a2 0x130c2ad83110cd5 0x4963b2878f0fa2 0x269c2738aaf09ad)))) (q (q (q (w 0x25cc65c888f06c2 0x16cc2db84ff024a 0x188c48386110b6a 0x189c452862511ea) (w 0x9601288b901de 0xbfa077c5e10ad1 0x173419a4125838e 0x71e655802482af)) (q (w 0x298411bc5350971 0x1db43b2869b12e6 0x9ce06b81010986 0x2c40bf822314c1) (w 0x57a111c0d70202 0x28041c18827031a 0x31416888430cea 0x131c46e858310ea))) (q (q (w 0x228c40484ff0c7a 0x189c312857119ea 0x1fe426388708623 0x1dfc1b281f0865f) (w 0xdd40f983bf0476 0x12ca1a8c7c9063e 0x196c2738d0500fe 0x1fe51787f306ce)) (q (w 0x19641df85cd066d 0xa040ea87e88707 0xe0c1a1844f05fa 0x4143fa834f0dae) (w 0x130c32183fb020e 0x1a6c48f87ab1432 0xb4403f87610eae 0xb6c40984cb09fe)))))) (q (q (q (q (q (w 0x185430882f3080a 0x145431286230c2e 0x18f419786930a4e 0xc442ba85770ae2) (w 0x1fe0e38627004a 0x26020eac0850ff5 0xcbc03f81d510aa 0xc442ba85770c7a)) (q (w 0x71c01285710c5e 0x23a414d8bfe80ff 0x189430985711012 0xd941b081ec83ab) (w 0x171458485430a8a 0xc463098611100e 0xc442638bff11b5 0x18f4309821d0afa))) (q (q (w 0x131c5ff43118ae2 0xe0e2b887f910e6 0x8f62e282d10479 0x18f430984cb100e) (w 0x2154550888a870f 0x236c479837907ea 0x15c431e84c70c46 0xe0c1c384c717fe)) (q (w 0x15c40ea863d0622 0x1fc0e38613004a 0x2234042818880ff 0x228c67a8121065a) (w 0x1fc0e386270c4a 0xcb443341d58a5e 0x188c43f88690312 0x59c45641898c4e)))) (q (q (q (w 0x8163138623040a 0xdd434185510cd5 0xd9c1a783bf106a 0xc4436b84548623) (w 0x4842b883510c16 0x28943ea876d0e2e 0xb4408084ff0986 0x21444b88810a5e)) (q (w 0x189c3118189040a 0x15d42bb852f0242 0x940e3807f03aa 0xcb4130888c8313) (w 0x189c4518cf50c22 0x75631288e90c4a 0x15c417982230b55 0x33f2102c21d0a2a))) (q (q (w 0x225c0b984ff033a 0x9ac31186111116 0x22820b9c21d0c22 0x8140b9888104c2) (w 0x5ce31386130c22 0x154c1e081871261 0x346c18b834306ea 0xb6c3a5817f05f2)) (q (w 0x2ffa102c0d70202 0x2284111c63d047a 0x1454309820510d2 0x5cc2b881d50c4e) (w 0x940e3807f0312 0x11040538cfa83ab 0xd8418280c9153a 0x185c308887310ce))))) (q (q (q (q (w 0x21444540a78c46 0x9ae1b08992847b 0x15c405382230479 0x29e0908613004a) (w 0x21a4440826b1141 0x6240b981d5014e 0x189c30b802500fe 0x2114435407f838e)) (q (w 0x1ffc2ba85771166 0xa6c2b88bfe814f 0x943ff80a7116a 0x1fc31288b70c26) (w 0x2c415c40a7838e 0x189445b851503f6 0x71c313807f1132 0x59c4414173814e))) (q (q (w 0x226431288b714f6 0x21ac05381c70c4e 0x23aa03fc07f02e6 0x131c46f857517fe) (w 0x28c431e861311ea 0x223a053c5710c6e 0x21dc04282d106be 0x202c2da85b70aee)) (q (w 0x18dc31388a5014e 0x31ba042c8b90ae2 0x1c443b283170aa6 0x59e08082db1972) (w 0x23ac0b38261111d 0x184431388a5010a 0x202c51888f50c6e 0x16dc2da88b9014e)))) (q (q (q (w 0x96012857100fe 0x175403fc5e10c09 0x192c32687c117d6 0x15141f381ed192e) (w 0x162c29585c50a86 0x29e26e87c0810b 0x113c4aa894908e6 0x2d040d782490bda)) (q (w 0x347a0b3cc99066a 0x14ac2e2858710a2 0x626083829482e7 0x7b41f6836517f9) (w 0x161c2a18545006e 0x21220e3c52b0b8a 0x203c0db8189081a 0xb6c05b882b06ce))) (q (q (w 0x24320eac02503a2 0x20ac50081d50d46 0x23e440782db016e 0x7b60e880250002) (w 0x9a111c1b10db5 0x322c1f1808900c2 0x148c0dd84790fda 0x10c3ba81030d5a)) (q (w 0x2a843b0897315a2 0x63406d8a2f09de 0x88c1c688491056 0x30b2013c08f03a2) (w 0x7f4415833b01b6 0x23e4013836506ce 0x25ac4864027811e 0x20040f688a9004e))))))))) (q (q (q (q (q (q (q (q (w 0x1443d88f9101e 0x1812021c0250002 0x17542af83bf054e 0x148c30d84970b22) (w 0x247c0648773060a 0xd8408384c315a2 0x85446840618a02 0x3ac0718131064e)) (q (w 0x1844548b9705ce 0x61c0d884e71092 0x13441288b43176e 0x238c021889306c2) (w 0x447c880f000a 0xc52021c52f004a 0x164079822d0e1e 0x51409f82ad06ea))) (q (q (w 0xd9c0db8a010782 0x199405b80c91056 0x101c264800105b6 0x1d6c356408983a2) (w 0x23c1c6882b09de 0x6dc277882a816f 0x2dc45441038eb6 0x4002887b0112)) (q (w 0x1fb43a1837c8113 0x134424681bb0eba 0xf6c044889306c2 0x1443d880f0086) (w 0x10e29780250002 0x212044c62902cd 0x23bc471800505e6 0x9400088f90086)))) (q (q (q (w 0x6dc0748b0a816f 0x2b2c5f6825a8263 0xd841e083c70532 0x150c1f38d0c828b) (w 0x7b60d8884882cf 0x59a10ac7c304ed 0xd8409881678b8a 0x238c2c580b71126)) (q (w 0x10c477852b101e 0x2de000802511f2 0x8b620382f3038d 0x41c24f89590985) (w 0x6c40dd88490fda 0x13bc27f8145030e 0x85211ec1311056 0x2e843168b1703d2))) (q (q (w 0x224c11e88a905ce 0x203c00280b7045a 0x10c4778089121a 0x10e012800111f2) (w 0x15a205bc2db0311 0x31426c4215852e 0x9440781d510f6 0x83c12041d589fe)) (q (w 0x9c43d82d1010e 0x15c440081d51152 0x238c47c880f0086 0x1c40a84027804a) (w 0x23bc04280c5015a 0xbcc47c880f004e 0x9e27f802511c6 0x2122038c0af1151))))) (q (q (q (q (w 0x55c3004085816e 0x54635185df063a 0x10c013890d0ae2 0x23ba013c02511f2) (w 0x55e43d822d0b06 0x2b4424810700e1 0x13fc0818157018a 0x2432038c025101e)) (q (w 0x15c4013807102a2 0x9e01288f90086 0x1312038c14509a1 0x2e5c0648139026e) (w 0x94403081459152 0x4c441584ef06c2 0x1860d88849030e 0x1c20abc52b02cd))) (q (q (w 0xd84098815700c2 0x7f40a488a880c3 0xb444fa83bf00e3 0x203c1b08061010e) (w 0x15aa030c57111c6 0x10c030890d0c52 0x94013889311f2 0x5265fe83ec80c3)) (q (w 0x15142a1815783d6 0x160c477852b0b8a 0x148a0b3c4070ae2 0x6ec3ba87ed093e) (w 0x63428d898512e6 0x3144248c6d09de 0x4c4415816710f6 0x1840a8840706c2)))) (q (q (q (w 0x203c47c80271126 0x9e0218571004a 0x3352030c49713f1 0x9a098c1fd05de) (w 0x54440941d58cf2 0x10c2b8880903aa 0x1b7c251860683d7 0x150c32585d507ce)) (q (w 0x71c3d7422d8a8a 0x4d4026424990e2 0x9861078241010e 0x8b2135c6d50481) (w 0x17145848bed0c32 0x54461b88f2845b 0x9262b88249045a 0x160430085c511e5))) (q (q (w 0x544227887f0bc6 0x9de1aa85710baa 0x9220d7c5ed035d 0xb6c1a8424984ee) (w 0x22b411681070a02 0x31413088e7109a 0xbcc16883c702a2 0x17b42b342778ae2)) (q (w 0x14ac4738629052b 0x8ec12081f1010e 0x113c36a87010efe 0x92413b836506aa) (w 0x268a0f8c2f30ae2 0x2c241aa844f0baa 0x19242b88a8f0b8a 0x148c030803884ef)))))) (q (q (q (q (q (w 0x1dd4079867500c3 0x28bc280897315a2 0x61c42180db09de 0xaec28180c5104e) (w 0x7c447e827710ea 0x10c2b881eb03aa 0x160447941eb804e 0x544473887f045a)) (q (w 0x9dc43a41f18ae2 0xd840f8427791fa 0x2b5215cc2770492 0x41c12d8ad105d2) (w 0x27d4430850109de 0x21341308087115a 0xf1c4738897105e 0x31416881511402))) (q (q (w 0xccc44642618ae2 0x21c12042e991fa 0xd8436a87011112 0xba4130836506aa) (w 0x7ac0ea83690572 0x75601380430ae2 0x15142a1836102ad 0x21cc29585c5038e)) (q (w 0x150a0abc571160e 0x1d3c2e281e70292 0x54446281498a56 0x7ae33c81c78ae2) (w 0x6ec234848b0959 0x263c1e386070c02 0x202447482d10b8a 0x15fc0ab857103d6)))) (q (q (q (w 0x100a0f5c4070b0a 0x17142438807195e 0x178c302860104fe 0xd9438082d1089e) (w 0xc84451426186aa 0x9ac1e280b7026a 0x179c15182a711fa 0x113c2e288430c02)) (q (w 0x23a444682d1018a 0xd541b082611012 0x16142bf815703d6 0x10c2b881d5080e) (w 0x19e44834027804e 0x42b888f502a2 0x9e013802511fe 0xe3415688cd1151))) (q (q (w 0x53442440439402 0x22a41f183df0446 0x167c4e8875715a2 0x36c5178aa109de) (w 0x74427f80431056 0x1443d880f1002 0x2fa2021c52711fe 0xa9c48f86050ee6)) (q (w 0xc3408383ab0986 0xefc42484ff028a 0x17540c381b109ce 0x224c12884d11686) (w 0x1440786610086 0x238c11688ef11fe 0x1ba45798698816f 0x4d616d81d10e26))))) (q (q (q (q (w 0xdd408381ed0781 0x7ec09a8d2b062e 0x2edc2b5414585b6 0x76c45481451126) (w 0x8b447780b7121a 0x1443d88e3101e 0x76c45440b791fe 0x203c0218145121a)) (q (w 0x23bc47f800510f6 0x10e47180b70b3a 0x3243b286a90609 0x1e4456884c30cc6) (w 0x10ca0a2c1fb020e 0x261c32583f117d6 0x4e409b883b0abe 0x22a45cb8bd50192))) (q (q (w 0x31b44868375028a 0x15ac27383bf1092 0x2edc5a185d50362 0x10c449825109a2) (w 0x2dc2ce88ef0a4e 0x1443d88e3101e 0x8b4477404391fe 0x76205bc5710aee)) (q (w 0x1dd445485230496 0x28bc0568973020e 0x61c06288490a02 0x280441584ef078e) (w 0x27d403840ad85a2 0xb441df80ad1126 0x21ec40788e3010e 0x9c0218571016e)))) (q (q (q (w 0x201a021c02511c6 0x21ca038c805045a 0x2102056c871045a 0x181a09bc83f045a) (w 0x17144c78d0d08d2 0x7cc0e489668273 0x2284135824301b6 0xe441c5808707fa)) (q (w 0x23cc46d88250d22 0x28041df83750272 0x1c4056867905a2 0x15ec2b980010ae2) (w 0x10e01380430002 0x1fb4424849d02c1 0x61c0dd81b10a46 0x1b243ba88a90d5a))) (q (q (w 0x1d844b983f9070a 0x13bc5178aa115a2 0x36c407880109fe 0xa0447f800510f6) (w 0xa8c616832080e3 0x22a402788e109f2 0x1c4486833518fa 0x113c1b28343004e)) (q (w 0x224c1b3882b01b6 0x1c6012804306c2 0xa9c24b87750aa9 0x28bc300860712e6) (w 0x17542e284ff09de 0x5162b8857711de 0x143410383a11151 0x314043884904d6))))))) (q (q (q (q (q (q (w 0x238c407814510f6 0x17544d241458ae2 0x5362b8857711de 0x81c45484ef0bdd) (w 0x314043884904d6 0x514486814d10f6 0xd5401380710ae2 0x36c22788e3101e)) (q (w 0xd8444983671056 0x1802038c0250086 0x17140a2c26b0546 0x209436a8087089e) (w 0xd9c1aa881908de 0x6ee33c8070829b 0x201c22786d51349 0x7561aa87f91026))) (q (q (w 0x76643989a510fd 0x18044c485c51141 0x90c15182070392 0x2340b041db84d6) (w 0x1f9c46f883f02ca 0x76c04080870fb6 0x1a6c364891f1226 0x13bc51787610eae)) (q (w 0x36c00085730ae2 0x17540ec80c50502 0x42b9857b0ae2 0xd9c1aa8343089e) (w 0x20040dd81d5029a 0x15cc2bd85710086 0x23601380710002 0x21c22786d50289)))) (q (q (q (w 0x22243fd8867127a 0x10c1b08355011a 0x42b9857b0ae2 0x22a2021c02700e2) (w 0x1c6221840d010a 0x33e2042c4ff0205 0x7f442488a90a1a 0x1c2046c375066e)) (q (w 0x15f41a64071810a 0x21242808102810b 0x7e447740c58362 0x1c448680850782) (w 0x261443d4071818a 0x10c01380c500e2 0x2d0a038c025101e 0x87429783db17b2))) (q (q (w 0x7f445440858afa 0xefc18181e9047a 0x2fb458485d50c36 0x2c22081c08511de) (w 0x23bc081890d0c92 0x1cc4774085810a 0x21443d80490aea 0x10c01380711126)) (q (w 0x1c6012880f11fe 0xbe2042c08d0fa5 0xb6c034822b0e0e 0x22a41568b4b03f6) (w 0x24340fc8373078a 0x15f429888ef010a 0x1a644980c501b6 0xf1447782a713d1))))) (q (q (q (q (w 0x1436a85710aea 0x224c062806910f6 0xd9c1b0844f1056 0x1c41a1836506aa) (w 0x203c47f8043004e 0x15e40004069804a 0x9e013804300d2 0x6b4021c4411091)) (q (w 0x12dc4f0878080d3 0x1c64e189730f0a 0x1fb43b086bd023d 0x3d442481b3145e) (w 0x21606b80691056 0x1fb442480670ab1 0x124445484f1071e 0x23fc04283c106ea))) (q (q (w 0x542046c0d7119e 0x40e48680c58b22 0x23e44718027011a 0x1642c64145804a) (w 0x40427f82730a66 0x53647f800501ae 0x5340b0c02d1151 0x20aa0ddc027004a)) (q (w 0x4040eac3af017e 0x30c47788a904e6 0x140dd890d0112 0x48406b814510f6) (w 0x9447c88ff004e 0x61c27f8cfa828b 0x1fb4282882a8377 0xb640c4884883b3)))) (q (q (q (w 0x2c2c18288a9035a 0x626064805d172e 0x3f458d838f1091 0x139c54588a901e6) (w 0x13445a181870376 0xcea0edc027004a 0x22a45cb8b770182 0x941e080690376)) (q (w 0x10a034c0270242 0x14ac2608069066e 0x9401381db0b16 0x2f5c07e88488087) (w 0x7bc2738acb15a2 0x10a034cba11686 0x238c01381210312 0x940a2889311f2))) (q (q (w 0x23e44718103043a 0x4041554043804a 0x9401381210183 0x2adc0fe8cd483b7) (w 0x22a20f5c2e7041e 0x940edc1eb03b6 0x224c021887b0206 0x9447c88e3028a)) (q (w 0x22a416c885e8087 0x1adc4e1891b05f2 0x2d2c0338199025e 0x3d44248337078a) (w 0xd941a188f9010a 0x20ac523844f06aa 0x10c1b0889306ce 0x6ba042c027004a)))))) (q (q (q (q (q (w 0x40e2278365066a 0x1dfc45481311521 0x1c0436a814d04d6 0x2434042887b0b32) (w 0xd541b088930206 0x238c013804306ca 0x224a021c02511f2 0x2160128027011a)) (q (w 0x1fb2081ccb715a1 0x1c435b811f10ba 0x2552098c0d711de 0x212417881310ba2) (w 0x13c27c810301fa 0x7ec058410381ae 0x243408188a90163 0x23fc0138893010a))) (q (q (w 0x4c601280b7119e 0x1bdc3f682b5044d 0xc2434685050392 0x48406480d500ba) (w 0x142a0a2c8cf11fe 0x2d741e184e70582 0xdd41c081450376 0x9ec18c83fb1092)) (q (w 0xb8c38b8af30aba 0x1b9416c860d05c2 0x27ec18f876d0ed2 0x9c08080250986) (w 0x1674116414583f6 0x2dc27f81448333 0x1a20a2c131004a 0x4840c4821d0332)))) (q (q (q (w 0xb9c21c8025004e 0x940a288a9011e 0x16421941458262 0x7241f884a50452) (w 0xc242ae87ed07ae 0x1834579842f0966 0x1ad4372875705b2 0x130c4fd831f0ed2)) (q (w 0x1f04266810103f6 0x1745cb8b871152 0x139c05b81210192 0x2de4ab895508e6) (w 0x18ac1c886cb18a9 0x2dc5ae41af85ce 0x6bc454895709ce 0x1bf205bc54d043a))) (q (q (w 0x6b41e18d0f0582 0x1742808849072e 0x6940ec41ad92aa 0x21241cb8a8b017e) (w 0x4044ab84e70a02 0x1d84619875683b3 0x6b40ec41eb896e 0x6bc4548121016e)) (q (w 0x514486854d043a 0x2de01380250262 0x1d942a78ca90cb5 0x2b44261831f09ce) (w 0x58406b810105b6 0x9c01288ff000a 0x2adc0fe413189fe 0x51406088a8828b))))) (q (q (q (q (w 0x4c444982d1077e 0x2dc43d80270242 0x40424a40c1804a 0x40406b81d5035f) (w 0x754199889283ab 0x243432480c31152 0x48405b887b0182 0x238c0218025004e)) (q (w 0x174c5174043804a 0x233c47f80b7817e 0x20ac0138a470686 0xa041b0889306ce) (w 0x3060128043089e 0xf1401681bb1151 0xd9407a8849066e 0xd9c4158027148e))) (q (q (w 0x9436a83611126 0x3cc499402d86aa 0x3d605789d7030e 0x2620d7c1af1152) (w 0x192419a81af03aa 0x113c1b2802d121a 0x224c0138367148e 0x21ec016c02506c2)) (q (w 0x10e01280430182 0x26644f81991141 0x87433c81f104ed 0x2d02060c0010af6) (w 0x9da0d7c62903f2 0xd8433c81bb8492 0x410e857b0182 0x2c007876e8183)))) (q (q (q (w 0x15cc13b41d98022 0x7b62b880ad03e2 0x5464468151112d 0x22b444f80c51145) (w 0x61c6898b56818b 0x9cc06280af077e 0x15c42b9815101ae 0x239a0f8c2d10002)) (q (w 0x2d9a0ccc8f30332 0xb6c67d87c9030e 0x26444586dd0202 0x66432480c31612) (w 0x7c6168812103e2 0x40467d87e50f91 0x61c1ba8145115a 0x7c44c28333077e))) (q (q (w 0x19e400081ed05a2 0x7e627f81f18182 0x219c39b85730409 0x21dc436887f0376) (w 0x7c427c80c10002 0x816013804303f2 0x35c28b851f1515 0x40427c850102c6)) (q (w 0x15cc01381f903e2 0x31b2111c0430002 0x3144cf80c3071e 0x409085730446) (w 0x9c02181f903e2 0x2fc4124223840a 0x4dc1988139148e 0x15c4280819905a2)))))))) (q (q (q (q (w 0x7e40f884f90002 0x4040218223040a 0xa2c68d4137804e 0x5fc3a5850914c2) (w 0xb6c18685150202 0x23ac0d78906845b 0x8b40b141af91ea 0x5b665b816c82c7)) (q (w 0x4dc04c80c30331 0x10c0fc81210446 0x144a04cc205004e 0xccc6368285051a) (w 0x51406241378202 0x15cc0f68137133e 0x15c405641378002 0x2b41998198815b))) (q (q (w 0x7e404c8001026e 0x9c02180c103e2 0x2b610383888133 0x7f407a41379142) (w 0x15cc2b8815081eb 0x1aec4ef80f6828b 0x1c2c491891f09d6 0x3de16d891b0e0a)) (q (w 0x2b428a8145018a 0x14bc2b981bb0daa 0x1152056c0010ae2 0xc34080851501ee) (w 0xd0c1b08367148e 0x21fc0638868818b 0x275c07980be818f 0x179c153882f115a)))) (q (q (q (w 0x51652385c50c02 0xbfc51b890702fd 0x61c07a84f9009e 0x7f44eb80f3015e) (w 0x1b540a28136809f 0x113c05680c5018e 0xd0c06080010ae2 0xd9c523835506ca)) (q (w 0x10c04c867906c2 0x160c2944043804e 0x1a6c14080a88133 0xf6426983cc815b) (w 0x31ec32384bf096e 0x1c2c16c891f13be 0x84c054832b0e0a 0xd9c227882b0502))) (q (w 0x18b446788ff0686 0x3fc07c808d11f2 0x22a41c7853301e6 0x233c47f80990352) (w 0x35c03585591092 0x10c01280271126 0x11b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991336),(1,463926291855622166),(2,136350784110696),(5,119860593524869),(6,995384038536683655),(7,119860593524871),(8,119860593524883),(9,981897982156111924),(11,1116985623434821697),(12,17614380569795091252955042655789940760),(15,981897982156128310),(17,190836766530165752116707871095239754807087457938890774),(18,16980582464),(19,139101173448728),(20,3456759802112509794809503356645026060241616900),(22,9334921799940306829376),(23,23295503728188003728523850645544302592473394520086),(24,631425893744251071325409615992),(28,1148518521837527190),(29,12618906069084391374855),(31,42374274431838183032597230798696022040),(32,1148557005482795156),(33,139101173514304),(34,1148557008569860269),(35,128450951049373550557331463),(36,92915846938676),(38,8560329691678599618710),(39,23112146911322333536756588550268227607213879009300),(41,126457663250583),(43,9297848146915528572982),(46,1116978479696379925),(47,12101532526851450544135),(48,58491204455453013911935206576905486368),(50,5172640916716943117333512808726664),(52,23112760243069110262205652871408006962798752112660),(54,178283313818643190094904737796),(56,1032518464258541976166102016020),(57,1139536611954204825),(60,8560081976655388745861),(63,1044962121103302832),(65,140203236565158),(66,626455997485985314431396479017),(68,77078356169953623471038584),(69,77078356052838581608562718),(70,5131927528985384670185837411434537),(71,1139547057448484959),(72,1643850149081956356),(74,1148522920219582623),(75,136901479964824),(76,454903698095939604),(77,106115020087441),(78,454893802491117573),(79,11363649248705133297709),(83,9150589484786702188664),(85,1121524415823814808),(86,71948014956002448481615009733977210886),(88,32040334546334672830668825),(91,2150098844208105591414070947553300),(92,60819442677358917841001258359103873065),(93,32644834516288609951588393),(94,9298028290349524762676),(95,15944596504596),(97,77078355922232001378459800),(104,1261037034802487321),(111,7221164273383223972913916424822805),(112,614088383935355791578531831928),(114,9408965512753543741599),(115,631424381959580060912008224888),(118,1040432130579153043),(119,1044962121036120230),(123,19949489880657345776918548),(125,86441664383096057816621070),(129,347130056125239414084166675111396675756057),(133,136904834859108),(134,76473265998777011896918173),(136,628948803005596503704857682046),(138,5172640921553236871769465199779960),(139,1135007722082852996),(140,35736208482324),(141,9335178528760983527605),(142,16711753881),(143,1261030437329993745),(145,138553096519884),(146,270245117116522516),(152,5131927531404785867452380963405877),(154,11474338740137988890665),(156,9335097462317282361500),(158,17114800329),(161,972865490711109768),(164,76473118420332917959393449),(165,2150128559605231334346751075393563),(166,614088081187202881225698484249),(167,9408979014206577254596),(170,8449514115399096279176),(171,626458113290583034274478063656),(172,9408843892471847182400),(173,1148547662855119017),(175,250092300385911634847986851862),(176,626472620400422912871023157273),(177,302200652011544600342353998342299356176404),(179,5132063717805761039609064470421545),(180,3837377668280769347604),(182,77078355899640876993077273),(183,77078245480453940586471476),(184,1148557006959190185),(185,9335092958718460436637),(186,140204444541027),(188,1860040526133649446),(190,810734804546076693),(192,981897982156013608),(193,92915846938689),(194,77078245219249010892857498),(196,5132063706320965753287680973537301),(197,108202919607636518030991401),(199,140202632143007),(200,423374101181308948),(205,9150287705672744706070),(214,42374274429350514414562137726939553813),(215,76472749314258026837622884),(218,631425893744264588174424268920),(222,76468395477318918742646806),(223,126039851215757381370191925),(224,2941237),(225,16711606441),(226,9408979023550479843517),(227,5132021618475434733659215727894633),(233,58035117846573382654697493),(234,5132068674704037327889876270882841),(236,981897982156275784),(237,5132063717805945507076741077598272),(238,262474421489111940856354586628),(245,272378244514537281425355489300),(251,138550545940501),(254,106115691372716),(255,9187239742814745591836),(257,189326759701422121086520751595682648800481188025532439),(260,139650056855604),(262,9408979023552157565086),(266,8781695141206178537647),(271,1134994527540666500),(274,76471494881629913486237769),(280,139648446742621),(281,7121289982101303845017),(282,5172640920947002498004342903595049),(283,1531281604444725268),(284,631425893670428045893459755165),(290,9298064320797154025604),(291,10921269719486788083750),(294,477417298320597017),(295,1148557005885464733),(296,1026924081684324520),(297,139654620708929),(298,1135011022027219100),(299,9408979010356071800991),(300,1121522214719889577),(301,12483674284),(302,9408663730893022814361),(303,76473708707131677283164280),(305,35737684926489),(306,414360306131959828),(307,9408979010355534749844),(309,8560158547195238596744),(313,3874271170722108186649),(317,1396185707164516383),(321,170428463505427),(323,14905446628856175190060),(324,67963069564372893894241612690201296902),(328,32039854985041848588976134),(329,3837377684776195489828),(330,77078097843478997297914022),(333,136904567234713),(338,1842008533156143110),(340,9408839372927153725590),(343,14905446628855839596585),(344,631424987049395402568706367510),(349,1148524019194241177),(351,8458012414493703604840307800293382),(354,567612091668746423928229493552451414016006),(356,13208364209366676987945),(370,7221164283057729943153543209590852),(376,9408956492908697215096),(378,3984965149814424150036),(391,1031432078955454612),(397,564555065774694086767465275444),(398,140204712976574),(399,423368604898344982),(401,9335047910077265846336),(404,9335083946570127753244),(407,9187455922190305001496),(409,1148557006153883817),(410,140200686117036),(411,106115691282591),(412,1044961021390299300),(415,3837386691973973590038),(416,1878058226131181645),(421,1121524412534521910),(423,106114684543133),(425,227055459819545),(427,103915996954781),(433,9298230997419579277484),(437,70126147047257542822797476),(441,1148557006153900192),(457,3383655),(460,1148557008703971487),(461,1148544910854791304),(463,105015642783903),(467,631425893670432554441829171358),(468,76775866208404963610247316),(474,9150346256868162322580),(475,139100905914525),(477,463926291855605782),(487,108311694327940),(488,109411205955716),(489,14631461010),(490,124804368744580),(496,106115557081245),(498,125909249401001),(502,112163609419908),(503,125358017388676),(516,35737819299871),(518,106115489857695),(520,5132066192778407128161976882372633),(529,564555063413402752342502572073),(531,631425893744224032135459348600),(534,17114800297),(535,1261030437330010129),(536,9076820505846399418518),(539,70126184012810432111771782),(540,103366241173637),(542,138555176591486),(543,1148539963052384409),(544,2080579604),(546,106115489849489),(547,15053020595190753755202),(548,70126110225837436143992964),(549,13208337187768711503919),(550,1121495274603683892),(551,139101174472878),(552,139100905971886),(553,1121515064672436248),(556,9408947485157673500831),(560,1148557005885464757),(561,13134568226422474448932),(562,13135613061535890161741),(565,130857454641328),(568,20737392660),(573,136350046027871),(575,4058752127208975482953),(576,42041906538598447413806445968455180308),(577,1148518522240204950),(578,2843689419777271601479645527344340106687692820),(585,869298643274031261),(596,846776247694762153),(599,1144045712428294318),(602,186930197921812),(605,27807802878564067291856908),(608,9335097462319832539309),(618,1585317101982449691),(619,135802303979668),(621,15237560095721850101786),(625,1062975419631083653),(626,8194861034739966328879498849067058),(629,27716837426),(643,1261043631872221192),(644,32040223865872979486744601),(645,1139531664621707438),(650,1491011),(656,71632692198860400835862569),(662,15436906723),(665,423352110344732680),(667,267426484283635819374929559620),(669,623987068029811007700732100742),(671,3800358055702337585160),(672,76471236519129239274692676),(676,140204511649887),(687,1139548157161939118),(688,1121527164670107874),(689,131404995559591),(692,1071984270166769830),(694,17114800357),(695,8781690634857772146854),(708,569512871077681204204363128857),(722,1112516666678870180),(727,886458763716739087169086742566),(732,1148522920823586975),(733,77078356160945324234809503),(734,819754098428919829),(737,200118431744044),(750,1648386740299874350),(757,9408884439714182586569),(760,1144045712428351662),(763,8449514117048363720852),(792,68915413009811295680380948),(793,306258520033099784),(802,9408979013654204031144),(819,9187383865151929393302),(820,623990696688986379089479933980),(825,140203706269886),(826,1035927980457377815),(827,56628540227591),(829,17614380569794185296514143875334610965),(832,1751936540138848260),(834,1148557009240957109),(835,1787965337157812228),(837,16711999657),(838,1823994134176776196),(839,1842008532686258180),(842,3800452657685006196758),(844,7261835529744121302002566739337252),(845,3547445),(846,1148557008569802909),(847,136904567087273),(849,140203236270257),(850,1112492474201571476),(851,1139536612960837796),(853,188021387747335),(857,163424406791147737239764647940),(862,3547417),(863,106115154313373),(865,1121489220780081176),(867,110512261349521),(868,3547421),(869,1148557005482770607),(870,3547423),(871,1148548761762783391),(872,1139548159443722414),(873,35737819324445),(874,106115355779241),(875,98966516727829),(876,9335115477817450897565),(878,1026919681288339477),(884,3481897),(886,3547433),(887,14499618272979467206722),(889,1783483730447679532),(890,9408843892471176093750),(891,1819512527466643500),(894,77075957791451526288629917),(895,77078319204407881946759340),(896,1040433780048076967),(897,9408979010358152175775),(902,1783494729120989230),(907,3547447),(908,1139548156826198109),(910,306275013378646036),(911,631425893780581545194084180021),(912,31435871780650792790573081),(915,855784545856987271),(916,12483698857),(918,3547457),(919,7416428880081804624008),(920,247610980104290664207699984388),(922,1044931332159897735),(924,5172640921551871582994739930275960),(925,42041865939130522820538404213370364024),(926,9335178537555465273437),(929,3481929),(930,3514697),(932,1144051205892194406),(933,93997893635177293057015828),(935,1139536614974103716),(936,1139510222534189209),(937,1139536614974202025),(943,3984965149814021496868),(945,9335097462316812542088),(947,13134550210374361751588),(949,31435871654545605177688086),(952,864771401797632064),(955,77078356160906836965523480),(956,138548264091780),(958,9335083936124767641753),(959,1044931881915957381),(962,3416421),(963,3481957),(966,31133566412661804285370376),(971,140204444541154),(973,844307147164235817232902930487),(974,32946032786859614732861444),(976,1765480330611507246),(977,6936846558870360396928066777137156),(978,7084373967159050666048),(982,126034354072493372836585513),(985,564565947324798962360032346260),(986,1135000025098764425),(987,19949305399697012900945941),(990,616563055752248283043288350873),(991,77077212197062438848536726),(992,1117012568181407864),(994,1396151622304153631),(995,8560329705973257527465),(996,423372453524684822),(997,626466878999079603339101806748),(999,1031423831812767891),(1004,140203236565190),(1006,1148524020133937302),(1008,463926293265195028),(1013,3991977687542609296293890848450006720660520964),(1019,140204712763580),(1024,548888),(1030,13134550210374361489413),(1035,112163609419941),(1040,423374102792151071),(1053,125359158239381),(1054,711649014467035166),(1058,136902687924377),(1059,3837386672181757526023),(1065,846776247426293908),(1067,1035937877538168884),(1068,17114800359),(1069,8376897640729628997028321618444292),(1072,127005338443912),(1073,136904701452441),(1074,12101519019901194674201),(1079,1148547662855143593),(1084,1842008533156159492),(1091,1144039663100477509),(1096,14647012062338903851012),(1107,35737819324447),(1117,1062977069167222960),(1121,3984965149814424305732),(1124,8412616116501197168692),(1125,136905708314793),(1128,1116972980930379896),(1130,1135032463845695593),(1132,9408879935012627415209),(1136,1148557009173799084),(1142,140200551833772),(1147,3992255357787822697983132766719908444970729476),(1152,32040039443471534716403716),(1154,881516076001036457593285656644),(1156,138555176779945),(1160,188023401332809),(1161,22952075343),(1162,846776247090651269),(1163,105565196902452),(1164,69823140833611887920095368),(1167,3383639),(1168,869291496783978649),(1169,3383607),(1170,18740379517029239962648584),(1172,28318010464902690997973752619012672195767316824068),(1175,1261038134381191188),(1176,315282212633387028),(1177,423355958836772884),(1181,1062970470419120180),(1182,130304208306228),(1184,572014334193557566),(1185,7969862721992052097160),(1188,140204712886460),(1190,136900540301385),(1191,423388947205881876),(1193,136903694205000),(1194,140204713017532),(1195,1148557007965921461),(1196,1544786355409256480),(1198,51681744683028),(1202,1148544912331448513),(1208,1148518522240098454),(1209,3416405),(1211,3468402261008142565396),(1212,8596867351469420511256),(1217,17114800360),(1220,1387138925356941332),(1221,136904768684215),(1222,1121515067961434281),(1224,139104060145843),(1228,16711876791),(1231,106115624304809),(1236,1148524019664019609),(1237,139104999931965),(1244,1148524019664150688),(1245,1139548159443640477),(1247,70126110225834137407783044),(1249,3416373),(1250,139101979771037),(1253,306273915075067924),(1254,306275014788022292),(1256,3837377684774584614932),(1259,855784546259771542),(1260,76473007717346079250292900),(1261,140204444549336),(1262,1044953871007285272),(1263,3514709),(1265,8560158541147924627616),(1266,1139541563179573456),(1267,139104999669853),(1270,17114800344),(1271,1040442026653720711),(1272,16712007863),(1273,1044930232648499336),(1274,8560158544446727987336),(1275,106115624149152),(1277,27716730902),(1278,1071967223843987592),(1279,905329639316308104),(1281,11400556238304780271652),(1283,86871619674145),(1284,1148557009711120606),(1288,1148524020133863584),(1289,1387141674270367780),(1291,100617461989524),(1292,22952271942),(1293,3837251568591855321096),(1298,3514711),(1300,89464348029142593159110694),(1302,1148545462221480112),(1303,22817447965),(1304,16712007911),(1306,107598124629397786098835497),(1309,8781695134059420057773),(1310,130857454665901),(1314,186923755470921),(1317,106115489980583),(1318,22817251348),(1322,1026930678283411508),(1323,1026930678417629238),(1328,1387138925356941337),(1329,13208364209916567396425),(1330,1139514621720789020),(1332,22951682079),(1333,15827774833589406449732),(1336,99517749108884),(1343,9335174023513095176360),(1344,22817644612),(1345,186933889433620),(1346,70126110225834137407889544),(1347,315282213841453078),(1349,414348759582031892),(1354,1396151622304055327),(1355,1148557009711120574),(1356,1396220891536605206),(1357,100066027872310),(1359,138550680207383),(1362,1121531562716373145),(1363,7969898751339095335045),(1364,7674606730971398152334),(1369,9187383865151929393300),(1370,136904768807128),(1376,1040450824827363480),(1383,186923755315220),(1384,51683220701204),(1390,462838519510496423441706004650627793494037),(1391,31435871794173687307223060),(1392,74960337616136971368841336),(1394,463921344053166100),(1397,1261038134985170961),(1401,3481959),(1403,869299193432563872),(1406,1837526928325197890),(1412,139105000005820),(1415,1148553160883462334),(1423,1148524020133961878),(1425,1612345298226061350),(1431,1148553159809417388),(1432,107598235332395619991330857),(1438,27984953364),(1440,1148557009710989502),(1443,9335178530949804883988),(1444,71335183677961896854094021),(1446,119687567306487366009823269),(1449,1148538864144252992),(1451,869299739899117598),(1453,981897982156210240),(1456,1144034165945630846),(1461,4021795574921199894572),(1462,6896281739058151410905390025973766),(1465,200118431744049),(1466,103366375415956),(1468,1148557008100057247),(1471,1139542110049312935),(1475,139102919237789),(1477,9408708775685859303581),(1482,106115557138460),(1483,1139516820879220884),(1486,13134568226422474448964),(1488,1139516820879220900),(1498,1535784104560762918),(1501,15680200863405396246536),(1502,257506036793989633953746812936),(1505,16913006713),(1506,1603340298196131908),(1507,140204712624301),(1508,140204712566957),(1513,9076843046387410460847),(1518,9335169515514481582200),(1520,869299194304913553),(1521,13208332683068297371689),(1523,107598235323386769858469924),(1525,1117012568382709880),(1526,139103590383803),(1530,139101979713693),(1531,1878141249326121028),(1534,139101979844796),(1535,9335174025162966974664),(1536,9335178501271581335606),(1537,1148555360443162783),(1539,136904835801240),(1541,11437445232199360462895),(1543,16712122537),(1547,188022797033503),(1550,139105000005852),(1560,227056064118857),(1562,8560113501852780404871),(1567,51680603512854),(1569,2040039),(1571,170427993604115),(1572,16712122597),(1573,1121526065091354820),(1576,1860043277731438630),(1579,16711999717),(1580,4021795574921199894565),(1587,463926291855605780),(1589,3984965149814424109076),(1592,1261043631469543444),(1593,19949305399692064763060228),(1595,8560140525649903517832),(1597,306277763567206420),(1603,140204511650014),(1609,3456759802610970310560007358970267057571020804),(1610,140201625632927),(1613,1148557009710604447),(1617,16711999704),(1618,9334953329537020305540),(1619,1842008535035191302),(1621,16712122473),(1623,8560081976655523029127),(1627,140204712624221),(1629,1387141674270367764),(1630,140204712960220),(1632,8560113505701406646407),(1635,136904768561305),(1637,16712122569),(1641,138551888052305),(1642,1040435979809603750),(1643,6896281735733605420475958677643270),(1644,72241878047170969931948228),(1647,1121523862778921014),(1648,1148545463832068262),(1649,71335183677961894706446504),(1650,136904767946806),(1652,1148557009912447198),(1653,981897982155882520),(1659,170980366802975),(1660,423372453524709407),(1661,423368603690278932),(1663,121502343282708),(1664,1139541563179376841),(1667,1477237857684365380),(1675,1783483732930953282),(1683,31435871654545605177688095),(1684,995352147396837396),(1685,11437445230550093045801),(1689,74357424264358147099312296),(1692,3800484193328966434857),(1693,3837386693624717713449),(1694,1148555359906750654),(1697,71335183677961894102401192),(1698,188022797033491),(1699,1044931881915957285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113c3b680ad1055 0x21425f834306ce 0x14cc04680ff07ea 0x23fc021806b09fe) (w 0x9444980d7119e 0x53447c4085804e 0x9c012802d0262 0x224c042887b02c2)) (q (w 0x2572016c027004a 0x429984170826 0x178c22740858202 0xb44046c1490c02) (w 0x15c4464888d127a 0x228c2e2808c8153 0xb2046c2d11142 0x139c172402d8cf2))) (q (q (w 0xf6c4b98785148a 0x219428e84c2815b 0x1adc3a08765025a 0xf6c31980c9015a) (w 0x23e2056c10100d6 0x14cc34a805d02e6 0x4040358121080e 0xd8405688ef09fe)) (q (w 0x9c0218025005a 0x15f40b388f8815f 0xab40c38bbc8183 0x7a40fe83bf0782) (w 0x2e840e4806b06c2 0x31427f8068818b 0x22a417381890872 0x48410e80c1015e)))) (q (q (q (w 0xb41b08043004e 0x7941b54069804a 0x15d40ed88f8815f 0x142b880af11de) (w 0x10c203806910f6 0x9447f802d06c2 0xa0405b402d8cf2 0xd0c1b3844f1056)) (q (w 0x2c42be88a90206 0x264477808911f2 0x224c06b88cf11fe 0x2c60ea88a880d3) (w 0x30c1c8862b0389 0x224c034887b0162 0x1a52034c6490242 0x22447c853f035a))) (q (q (w 0x48408080ad11de 0x1a41b080c100d6 0xdcc0068ae080d7 0x255c1b08b97163e) (w 0x1ac199887a801b 0x2434034800d1152 0x10c0138121004a 0x5b447e400d805a)) (q (w 0x13e40d78163038e 0x15e405480d7010a 0x42bf858502ae 0x10c203802d001a) (w 0x30c47e4069804e 0x1a42b881c7011a 0x55c2bc80270242 0x101c2c2802d0afe))))) (q (q (q (q (w 0x1a600680010086 0x35c186851501ed 0x13c1038d4680d7 0x113c36a806b011a) (w 0x1a41a1836506aa 0x15c401380a901ae 0xb42bf81570af2 0x402184070b0a)) (q (w 0xccc4794027801a 0x55c0138361015e 0x42c2857f0ae2 0x10c203802d001a) (w 0x192c2f08b5a801b 0x9b45fe8b090c02 0x15146a1854304ea 0x22d445b85c50a56))) (q (q (w 0x15c410e85810af6 0x3433c88bc804f 0xffc077402d804a 0x2cf429a82fe8087) (w 0x13e3b687650d36 0x119c23686d90f95 0x1d3c2a181e707da 0x22d445b85c50a56)) (q (w 0x15c4203857f0af2 0x2262034c02710d6 0x56441c8cf90736 0xc7427c8d0106ea) (w 0x220c2b88c870bbe 0x21c01688c10c92 0x22cc013886b0ffe 0x9445e800100d2)))) (q (q (q (w 0x4341914085801a 0xe413a8c768113 0x1a6c65d88990f4a 0x207c06d84b70ec2) (w 0x139c27183430112 0x22d45a985c51612 0x21c04288b70ae6 0x21ac44185710ffe)) (q (w 0x230432488b3004e 0x22f40008069005a 0x56a042c00d004a 0x9cc44c88e10b9a) (w 0x22dc64385df09f2 0x9c43588830ae6 0x401688c10c92 0x2140068025117a))) (q (q (w 0x20e40ac808a811b 0x1d8419c86bd01a2 0x12dc0e4806b103e 0x139c5a383430112) (w 0x22d45a985c51612 0x15c404280d7011a 0x22cc013886b1106 0x1a401688c10c92)) (q (w 0x3401288bd0002 0x96c3808294804f 0x20ec48c40698c52 0x27bc2b485fb0a16) (w 0x38c3b884010422 0x21c430885301d6 0x74a035c86b0ffe 0x10c302820b045e)))))) (q (q (q (q (q (w 0x27145ad84a30bc2 0x216069881f170e 0x181a03fc4a300fd 0x1fc5ad84a70b96) (w 0x226325864d0e52 0x1ac32d808519fd 0x42b8886b0112 0x13bc0c6852280d7)) (q (w 0x299415e8605092e 0x247c3b9806b08a2 0x20e444c8107182e 0x177c27c815911c2) (w 0xb44608bc9190e 0x22cc45b80890236 0x16042bf857310d6 0x22f400085710a5e))) (q (q (w 0xb60138025001a 0x2d6c2f184a30bfd 0x2c245f6864b04b6 0x109410a406b8b8a) (w 0x11442f185ff0c02 0x13042a183e700d6 0x15ec45988b70a56 0x1ae2e285710b0a)) (q (w 0x181c5bf842b0e5d 0x15e415e88b30c02 0x2c2445b845106b2 0x1a9c2a286190a56) (w 0x1714035886b03ca 0x42b8802d116a 0x9c012800d117a 0x22a2012c67d001b)))) (q (q (q (w 0x173442488e1114e 0x24342ef8955036a 0x340128a311126 0x15842f1825a804f) (w 0xb62e686190c9a 0x1ae2ef85e116c1 0x96a042c5cd04b5 0xc741cc85cd073a)) (q (w 0x28c4471408992aa 0x238a013c0270117 0x9c046c58f0b22 0x2a633e8812804f) (w 0x1802056c08d1461 0x22a2057c5cd04de 0x212405788e119f2 0xc740da84f906ea))) (q (q (w 0x2c63248c870bbe 0x34056889304a6 0x2340458027011a 0x128427d8522804f) (w 0x21e43aa8afd088e 0xf7c08f81291226 0x1adc3b2877507c6 0x15dc293807113a2)) (q (w 0x23f406b81a703a2 0x241c46b881311e6 0x148432c4071801a 0x15dc26386350c22) (w 0x23cc47e8071115a 0x1c64f8898311ce 0x17cc47080bb113d 0x239c4aa85c10b9a))))) (q (q (q (q (w 0x15c42d388db11ba 0x225a038c02700e2 0x1c60388889027a 0xcac15182970c09) (w 0x1c2045c25b073e 0xdbc11c4071804a 0x35c36b88130eee 0x23632b8655168e)) (q (w 0x93c41180db0901 0x169c46d88e70c92 0x2b61a189f10ae2 0x1e1c05bc57708c5) (w 0xbfc5a387090b82 0x9c05640bb83a2 0x17a42ff40ad80e2 0x2b601280ac8183))) (q (q (w 0x337a061c98311f9 0x260c40940c58822 0xacc3748226818f 0x19dc17b8c930e12) (w 0xb6c0fd813501ba 0x184448388ad0176 0x1454006863513b6 0xeda05dc57703a2)) (q (w 0x1f14411883f1936 0x188c16d81350da6 0x131c068c8e7113e 0x2ee00683430176) (w 0x236c47984c713b5 0x30c06280c70176 0x236c06888dc8177 0x9400680bb0b4e)))) (q (q (q (w 0x1c60388027015a 0x9ea056c13d1111 0x225a05dc50d19ee 0x1c603880ad004a) (w 0x23b42f280a70ce1 0x196c2e685cb11c2 0x29e315864912aa 0x2382056c2f116f1)) (q (w 0x1c405340c38be6 0x20ac06d8124818b 0x7440628343049e 0x2434038889311de) (w 0x216a062c02500e2 0x9941ef870509d2 0xb6c04e89cd05f6 0xacc501809e818f))) (q (q (w 0x311c06380dd1926 0xb6c0fd81350cee 0x7442bb80c51152 0x233c44988ef11f2) (w 0x34013807111fe 0x1c61368606804f 0x312c6a185450852 0x2ad45a4859b0a56)) (q (w 0x3162cd852b1896 0x18443098ce31611 0xa2063c59b0b8a 0x34ac6058c4706ee) (w 0x1d840e581cf0e2e 0x7ec16d84b704ca 0x255460183b68053 0x3122068c5c50c92))))))) (q (q (q (q (q (q (w 0x3d601380ef818e 0x133c16f845d03b9 0x31ec25d894f12ee 0x152c19c83d709ee) (w 0x7240e788f90342 0x139c1a180b11056 0x32f44aa824f168e 0x233c47f85c50c92)) (q (w 0x3de047859d001a 0x2fac6a180710a89 0x197c32c84f30c32 0x94a038c59d0b8a) (w 0x3de449800d01ee 0x40e6a1826d0a89 0x1c4086c24f04a5 0x3407b80db1056))) (q (q (w 0x9c07a88e31126 0x2fac06087c081ef 0x186460e84f509e6 0x1c41b783b71a86) (w 0x20aa038c59d0b8a 0x3dc45480710da6 0x224c4718027001a 0x1bc097402781ea)) (q (w 0x1d8405086a10d7a 0x75c51782d70d02 0x181c5a3881904de 0x1fdc25385cb076e) (w 0x24cc0c080ff01f2 0x326c27c850f0a22 0x1924220883316f2 0x69c06b886d075a)))) (q (q (q (w 0x169c3138635065e 0x21fa038c00d10e2 0x3403880a18cfa 0xcbc4ed80a080e3) (w 0x340388869049a 0x21c42d3887710ce 0x9c43d80ef10e6 0x1c62e680c2804f)) (q (w 0x183416f82dd0fd5 0x1d5c34d839305f2 0x72c0e784b70ec2 0x25545a384e70686) (w 0xfd432480710cae 0x23ac463810b11e6 0x2b72060c5710132 0xfd43c4874113be))) (q (q (w 0x241c4438b31037e 0x200420388f311fa 0x1c44aa40c381ae 0x34ec41240f593e2) (w 0x195c273824f104e 0x30c32480f500e2 0x163c2b880c101b6 0x7443af40c193e2)) (q (w 0x3433e80c081eb 0x139c038893a8183 0x223418d8423112e 0x27c42b8858f0182) (w 0xa44744071804e 0xedc32d808909ce 0x229c41288411806 0x228432486230da6))))) (q (q (q (q (w 0x145404c88eb11e6 0x160c07a4029801a 0x22445388408183 0x30207ac8f31142) (w 0xb62e0802d13ce 0x192c4e2806b0ac1 0x255432c882f0c32 0x36c00680f5005a)) (q (w 0x32dc061402d8052 0x16e2035c5830182 0x8d442080c1873a 0x23a431188a70afa) (w 0x173403588f31142 0x1ae014800d0b82 0x255447985830185 0xb6014802d00d6))) (q (q (w 0xbdc5b682db1149 0x1a6c4ef8d0700be 0x1eb43c587890e82 0x160c0e883db0a7a) (w 0x326c42040f58a2a 0x228441288a7076e 0x183417b40f791e6 0x1d8457e869b0526)) (q (w 0x341c02f8b6d0d1e 0x3d43d685b10e82 0x14542c181d107b6 0x3da07ac0cf01ba) (w 0xd0c07a88f30c46 0x3d601480db001a 0x163c061806b12a9 0xa407a802d0ae2)))) (q (q (q (w 0x5d44464029804a 0x139c0b789111186 0x196c2e085cd0eca 0x1924311895517ee) (w 0x2954445800d0412 0xfc429b402d880e 0x180467084970b82 0x96c14c829f0c0a)) (q (w 0xc7429280af067a 0x1ae2c787970bbe 0x13bc31887b70005 0x162421181fb0032) (w 0x223c28a8407111a 0x30e44585831102 0xb4061806b0411 0xa44458a550b06))) (q (q (w 0x9c203800d00e2 0x15145fe88168053 0x171458486190a86 0x19f447e402d8b36) (w 0x229c413884301a2 0x1ae00688a30da6 0xb6c280805f0d65 0xbe448883d705be)) (q (w 0x1a6c48f87430a96 0x1d5c3ae81c9039e 0x12dc5a38ae50ec2 0x12242ff40718afa) (w 0x13cc1d385e7003e 0x3441db835b09ea 0x7e2e288ad103a 0x7242ae81c105ed)))))) (q (q (q (q (q (w 0x30e2a1854b0a4a 0x247c1c989130171 0x12cc3b087570e2e 0x329c3d380c307ae) (w 0x7c16d81fb0cee 0x139c2e2800d075a 0x36c28a83430b36 0x15f41fa80710cfa)) (q (w 0x132c28a812100d6 0x139c2e2800d13e2 0x194c1a1859b0c6a 0x29fc0628407005a) (w 0x1e5200fc0c70b8a 0x62c24b83d714d6 0x9d42eb86070a96 0x3441b880af04de))) (q (q (w 0xcf43b58107106a 0x19f444b823506ea 0x15f44f8888103f6 0xb400f888d10ae) (w 0x166c53f80c7018a 0x341d680290b8a 0x80a00fc027080e 0x21d41fa81bd0a4e)) (q (w 0x21dc4f885710b1e 0xa618683db10da 0x229c41980890141 0x1ae0148869001a) (w 0x1ac1db8c9b0141 0x20cc36988190c4a 0xa4434800d114e 0x1d9450c887e8053)))) (q (q (q (w 0x15d41fa81bf0e3e 0x1ac014887480d7 0x3bc439402990ce 0x7e013801f0052) (w 0x277c683805f16d9 0xa61ed85830e8a 0x106c45483f10add 0x28a424d81f303ea)) (q (w 0x1e7c37982af0b86 0xec65386870d1a 0x1f0448f87430bc2 0x291427987570eba) (w 0x3744e280df0cbe 0x26406d882b019e 0x2cc447c85250dd6 0x27c2c1853d0b82))) (q (q (w 0x183417b83450686 0x1c2c1ed8789146a 0x74447f88cf0052 0x329409c4029801a) (w 0x15140818275006e 0x161c2958d430a86 0x2554129403b8b8a 0xa447785c5001a)) (q (w 0x28bc086882a80bf 0x23c488876512e6 0xec02f88f9001a 0x21ec203802911de) (w 0x1ae013801f1126 0x6ac018816b027d 0x2124486882b01e6 0x19f43698a87101e))))) (q (q (q (q (w 0xb6c28488a703f6 0x17c1a1806b1152 0x23fc01d88f907ea 0xa4477800d119e) (w 0x7c264889310f6 0x2ef200fc027080e 0x204a013c0670346 0x14440ec40298536)) (q (w 0x69c67d40318a1e 0x229c1cc88488077 0x1644021405f876e 0x19e3168bd28087) (w 0x2cc2035c3c90e61 0x200403640718b06 0x2261ab86fc80db 0x77204cc1b10465))) (q (q (w 0x424423409f8796 0x2be2cd8bfe8143 0x1a62026c5930099 0x168401f40b983a2) (w 0x30e5f188f6807f 0x298a062c3c90589 0xf6c69c40c78aea 0x1b442738a8a81bf)) (q (w 0x189c66588e681df 0x118402288ec81eb 0x189c3658d330c8a 0x884628404585ce) (w 0x2b3c6338a1b0eae 0xfd420388f3110e 0x3d462480f78afa 0x189c02288fd10fe)))) (q (q (q (w 0x30a07acc43003e 0x248c1c983fb07c6 0x1ad4498871d0682 0x31c40d384fb0d6e) (w 0x3408085770076 0x204c26389528187 0x30e47388f30186 0x2a2c05f84e70651)) (q (w 0x30c0068101034e 0xa647380c30052 0x2be6248613015d 0x22b4014840701ee) (w 0xa628a88fd10fe 0x2f2408d86f501c9 0x20dc32486230b4e 0x3ba061c00d0232))) (q (q (w 0x13e46748b41054e 0x188c006803b034e 0x2a62077c1010c92 0x13e435a8b411246) (w 0x404006803b18e2 0x33ac22887f681ef 0x2a5c288850f074a 0xb243fa85d71412)) (q (w 0x1d5c48f839314d2 0x26ec3f940f98c46 0x12da07fc4e709de 0x3e632480ff01f2) (w 0x30e44f80c30ff9 0x3bc40480f912f1 0x1e8a061c9830186 0x2414232828307c6)))))))) (q (q (q (q (q (q (q (w 0x248c48f837510e6 0x2d042dd89730f0a 0x155c2a986b70d6a 0x13e427d89311066) (w 0x69c08c80f718e2 0x21dc324800d0076 0x21d443487f90202 0xa431185150186)) (q (w 0x30e00f8c4301ea 0x2a5c077c39d0abd 0xb2441f85d71806 0x1d5c38b8393152a) (w 0x3e60fd86490ec2 0x139c27789bb1045 0x236c07c84b68207 0x40c2b688dd001a))) (q (q (w 0x27b4263832f113e 0x192431180c30242 0x7c62180f50052 0x300406f834a8187) (w 0x3e632488a31306 0x300c22882510abd 0x1d5c48f8a691086 0x15b432488e9159e)) (q (w 0xe9407741038c46 0x2b3a085c6491082 0x15b4085410d976a 0x8d41ba876b020e) (w 0x4342be83f50c46 0x349a081c10303f6 0x40c07c411986f6 0x126c5b540f98052)))) (q (q (q (w 0xbd413484fd09f6 0x149c63387e10f36 0x15b44394103959e 0x21a44c185710206) (w 0x30c07c887710ea 0x310c07a85150052 0x2ac31c4029803e 0xa2055c62713e2)) (q (w 0xa7412d4029804a 0x128c26086070bfe 0x16b444f40c38c32 0x60a04bcce5012e) (w 0x48436140f591be 0x3e60148097812e 0x40e16d84eb0499 0x47e483824d112d))) (q (q (w 0x188c07b85530091 0x40c44b888f111a 0x69c63889310d6a 0x47a07bc101001a) (w 0x3407b85971306 0x204c088884c81ef 0x16b407a410391ce 0x47c00640f58ae2)) (q (w 0x102408181fe8223 0x225c16d80f70da6 0xa407a80f91306 0x193404240f7801a) (w 0x2161db865b0cbe 0xbea07bc02501ed 0x1a6c4b982bf046e 0x25a07cc76d0eca))))) (q (q (q (q (w 0x7fa04bc029004a 0x184405f8a8b0e32 0x25c08081a70c6e 0xa400680f501ee) (w 0x25c6638812812f 0x3407a898311ce 0x60a04bc0250052 0x60a05fc571178a)) (q (w 0x15d40c140f791d6 0x260c081c9070e92 0x2fc0148097001a 0xf6c567875d0f0e) (w 0x2fe04b8029001a 0x101c4c180af11e5 0x3da04bc0bf012e 0x2fc04b85710b46))) (q (q (w 0xa60128029001a 0x25e47981030019 0x195a05fc72b0771 0x129c2e58cd908da) (w 0x21241d180ad152e 0x29c04780b10322 0x934454862b0c92 0x94c014800d11fe)) (q (w 0xa447f80170ae2 0xa440784cd001a 0x23e0148893003e 0x1a9a058c3a30639) (w 0x23405681c908da 0x23bc2e28cbd014e 0x18ac05888f90aea 0x5c449890d0c92)))) (q (q (q (w 0x7c33e88ff001a 0xa404788e3001a 0xa447f824c811b 0x98c424408f801a) (w 0x23c454800d011a 0x2360148893101e 0x23440e4807b13e5 0x1c9c16c82ef05fa)) (q (w 0xe8c12e89710d36 0x28bc1a4890d0ec2 0x224c070882b0cfa 0x23fc00680170ae2) (w 0x234089801f0052 0x19f40da890c811b 0x23fc00f80170ae2 0x1212047c00d0052))) (q (q (w 0x19f448686490a92 0x20ac16d808f11c6 0x3404688a90da6 0x31ea047c0291126) (w 0x1d8429a871709ca 0x244c57e84b704ca 0x274347868d01f2 0x27616d86770aea)) (q (w 0x130c27389ab009d 0xedc5e3404f95a2 0x2b63df82a904b6 0x179451680950ce5) (w 0x2f740c78084812b 0x15c402784f9012a 0xa447f800d002e 0x243404e81050c92)))))) (q (q (q (q (q (w 0x23e42ba88e30cfa 0x7c00b88cf011e 0x22a4369882b11fe 0xa4449800d011a) (w 0x23e12f8cbc809f 0x23bc00f8025121a 0x22a4369882b009e 0xa40068893011a)) (q (w 0x236012890c809f 0x93c053409d8052 0x3cc3ba80608163 0x13bc5178ad112e6) (w 0x15c444980b11056 0x65c28088ff002e 0x22a40278849001a 0x208404e801f0052))) (q (q (w 0x224c02788490a02 0x2382027c029001a 0x1865e480a70d0a 0x2c242a2830104cd) (w 0x184c2bb88ef0b8a 0xbc40da80e511f2 0x19242b8811b1792 0x192439e8ad0814f)) (q (w 0x184454810701c3 0x3de014804f013a 0x238c05380f99092 0x40e014804f013a) (w 0x53c4b984e70969 0x2a544778711197a 0x321c47c81fb0aee 0x29c424810309f2)))) (q (q (q (w 0x1844548649001a 0xa4471804f013a 0x271417880ac814f 0x61c0d0882b06da) (w 0x40e2c881b4815b 0x44e22881850abd 0x177426d8281028e 0x115c14487a7088e)) (q (w 0x1e7208fc6490cc2 0x31ac40681cd08b6 0x16744f2412593a2 0x175c08f812511de) (w 0xb64305860d0ab6 0x7ec05388cf11fe 0x1844548109020a 0xe4c3b086ed0e2e))) (q (q (w 0x247c489875d0f0e 0x238c08188f90eae 0x25cc3ba8523092e 0x3cc05686490e7a) (w 0x13c04e80f71092 0x20aa08fc029001a 0x7340b288ef0d3a 0x1a1c03686f3014a)) (q (w 0xecc113822b0036 0xc4c60583b106ee 0x1b243ba8523023e 0x1d844b987170dda) (w 0x29c46788ff096e 0x7ec01d86490e7a 0x414471810311f2 0x2b403088a90212))))) (q (q (q (q (w 0x27407b884901e6 0x6e014800d009e 0x46c22882f1031d 0xee324859d1612) (w 0x192439e801b15a1 0x6e014804f013a 0x1cf401d8adf11dd 0x22a408384bd1092)) (q (w 0x23e4471804f00c2 0x27432484f9190e 0x304339406d8052 0x14040f588490bae) (w 0x1844548bc90e7a 0x13e464388f9009e 0x1b4014809d0c92 0x13e464388f903f6))) (q (q (w 0x22a432480a70036 0xa4027809d00c2 0xe64077831c8037 0x139c65e406d8c92) (w 0x2c8c4b988ef096e 0x24443b2876915e6 0x22a403688f903f6 0xa4027809d00c2)) (q (w 0x2c22052c02901f2 0x464477884904ae 0xfd42be81fb021a 0x29427c8c8711f2) (w 0x22a4324800d0036 0xa4027809d00c2 0x137c39a81128037 0x3ac3e0861711a2)))) (q (q (q (w 0x25438180e501c6 0x203c178808700ca 0x192408381011092 0x5c403088a91792) (w 0x238c070806590f6 0x23fc43d80170ae2 0xeb4027809d0036 0x66a052c029001a)) (q (w 0x2543818bdd0046 0x19403088a90076 0x21ec00b857111c6 0x13c04e801b11fe) (w 0x13e4014800d075a 0xa4052847b014a 0x23e42ba88ee8077 0x2124407806d00e6))) (q (q (w 0x18445481070202 0x15d43a988ee814b 0xbc407288f90c26 0x5c45e4864900da) (w 0x3400b803b01f2 0x27400d887b11fe 0x32f2053c029009e 0x23e42ba88ef1a52)) (q (w 0x29405384f9190e 0x6c43d80170076 0x13c006802911fe 0x85a00bc09d0c92) (w 0x1644021807f052e 0xa63138cca8037 0xee003801b0015 0x10d2027c67d16c1))))))) (q (q (q (q (q (q (w 0x10c00d804b8096 0x128c01d83ef1582 0x10e33e88ac8037 0x3406a851518e6) (w 0x10c006407f81a6 0xc242e089908087 0xf5c1f780371186 0x1ae41578bba813b)) (q (w 0x164492812d06ee 0xfec346809d086a 0x149c33d872107e2 0x23f447981fb0aee) (w 0x10c33e887f120e 0x11dc251801b00fe 0xdb45fa8b87009e 0x169c28a82f30192))) (q (q (w 0x32c00681a701aa 0x34c33e882e8037 0x17145f680c2813b 0x2e1c00d804f1612) (w 0x3404e836d17ea 0x6e00680a90b4e 0x135c1b6809d0151 0x183454340a79996)) (q (w 0x6a056c1010e42 0x6e00b801f0052 0x7bc01580370875 0x2c2432c83090b9a) (w 0x13c30886170946 0x169c5fa8b870c6a 0x3404e836d0192 0x6c00f800d0152)))) (q (q (q (w 0x7ec001401b802e 0x239c47988fd0007 0x1fc021867d10fe 0x2741b6802d1946) (w 0x34054800d05e6 0x6c00f84cb1332 0xa608e801b802e 0x15f406f85410461)) (q (w 0x2bc47e888711e6 0xae43f88e71886 0x15f406f85411535 0x227c45188a114ae) (w 0x3433e802a805b 0x23400d8029003e 0x300406f88a28037 0x2664651834b113e))) (q (q (w 0x332c32484cb13b6 0x116441e40298c46 0x179c0058011001e 0x2e3118a090bca) (w 0x2f243118c9b0111 0x13e4280800a801f 0x2600483d28017 0xb64184862103de)) (q (w 0x8341ba800b0f92 0xdb45c38bf5001e 0x2e5e486230c92 0x41c08580df1009) (w 0x83427386750202 0x2e1c4dd800f0016 0x14b418686230c92 0x2022007c4cb1946))))) (q (q (q (q (w 0x3fc403880501be 0x209400188268023 0x4406981011046 0x4f42658ca3001e) (w 0xe32480c90052 0xa007c0ab0089 0x6c00f80170ada 0x7bc00a8c728007)) (q (w 0x3240ae87510016 0x2f24090880105e6 0x62008cc430a5a 0x208c4138c730042) (w 0x564008829104a 0x39422887f70061 0x188c324883f1936 0xd6412840199792))) (q (q (w 0x210427780de8043 0x41c00a86750032 0x1384004401585e6 0xb64183862103de) (w 0x13e41ba80150f92 0x326c2f383a70cde 0xb429680110abe 0xeb43248bc91886)) (q (w 0x18dc2b88121001a 0x19144f684c70c46 0xc2a004c0210192 0x114412d895504f2) (w 0xc2b680088023 0xe00d801f002e 0xdb4005861f0609 0x40440c856d10d2)))) (q (q (q (w 0x3c3fc886901a6 0x6c00f80170192 0x326c41940098006 0x29143ab891f14d2) (w 0x441b6881909de 0x21cc0108869044a 0xcbc2b685710c8a 0x24090863713da)) (q (w 0x5c06486230006 0x7a001c01b003e 0xbc436740098c8a 0x2dc47c400b8112) (w 0x7240f787850076 0xac4184876511c6 0x140408382d90986 0x179400588490812))) (q (q (w 0x2e1c4aa8bdd0b82 0x2f244e289490e7a 0x23bc32480170192 0xdb4006887b1152) (w 0xc00d8009003e 0x3940e486a48017 0x4643c188490a72 0x230c1ef809f10b6)) (q (w 0x23e40fd85770a4e 0x13dc26784dd190e 0x25244aa85c108e6 0x23fc00686490192) (w 0x5c06680d9119e 0x3e5e4882b09de 0xe4c489870d0591 0x7ec11386e5123e)))))) (q (q (q (q (q (w 0xddc05f40118aee 0x2d34008401582f2 0xfec02d878c8023 0x1fb400a80110d0e) (w 0x172c30182ad0586 0x37c17888e3094e 0x23e433981fb0a4e 0x34330806d074a)) (q (w 0x179c14088cf11fe 0xf7c23e814a8023 0x5ec25985230566 0x25cc3b983b902ee) (w 0x1d9448f872d0d9a 0xdec08384c30eda 0xa0400888490a02 0x23fc007834308a2))) (q (q (w 0x5c06680d9119e 0x20ac277800d0342 0x23bc00488a90016 0xc43d801b003e) (w 0xc7414f80828013 0x3e26e86728017 0x17fc471829917d6 0x179c2b8857d0c02)) (q (w 0x13dc14c800e8023 0x17142ce811b0c02 0x11442f3869d183a 0x180a007c6491612) (w 0x11a437289d9048e 0x13e41788c3108da 0x326c1d286130ce6 0x238c1fa81191092)))) (q (q (q (w 0x23e40fd8011001e 0x22a422885e70016 0x1842e28b09183a 0x21ec004800d0c92) (w 0xe001801b003e 0x260fd83f50159 0x1da438b8af30b5d 0x444409400b8eda)) (q (w 0x3942888012801f 0x25543fb84f30b9a 0x69c080802f010a 0xc601877701ae) (w 0x5c00683ad0dae 0x16f400786230c92 0x3407a801713e2 0x35c48b400f8006))) (q (q (w 0x3433e800e8023 0x15d4651888c801f 0x4e001888f0092 0x202c0c1857508a5) (w 0x101c265801301ae 0xc00b86dd001e 0x188c068400f801a 0x1a7c2de80110222)) (q (w 0xc00683ad0dae 0xfc0544013802e 0x3400b86d70026 0x35c00888968027) (w 0x132c4ed89dd0023 0xc00785a30026 0x3e00b800d075a 0x54c03780a309a9))))) (q (q (q (q (w 0x1a1c34086c10d42 0x2a5407d8177007a 0x1dcc38b86cd0a0e 0xd4c170876d0d6a) (w 0x16f41bd84090986 0x1b5c0ae821d13e2 0x354280800d140e 0x3c0be80fd0196)) (q (w 0xc0248571110a 0x4e00b80d7111e 0x20842b889f10b79 0xc40587fb0306) (w 0x3c0be8501001a 0x101c009400f802e 0x276c0084013801e 0x1242b880130996))) (q (q (w 0x5c00780d7111e 0x211400683ad0006 0x260c473400f8006 0x25a008c00d01ea) (w 0x23aa009c011015e 0x15c40c188f50e3e 0x4c31189831196 0xc008800d0d16)) (q (w 0xc2268025001e 0x324053400f801a 0x3407a8983002e 0xf3a009c003001e) (w 0x1f3c3b183eb00ee 0x19f400840158bee 0x3400180130023 0x26fa009c003129a)))) (q (q (q (w 0x1ef40f1844900a6 0x21c3be898d0282 0x3d400884c710c6 0x3c00b80c90006) (w 0x25a008c013001a 0x3c4c182590cfa 0x44203800d0006 0x252007c0030b52)) (q (w 0x2144e28bdd05e2 0x4543394011876e 0x212400885e7074a 0x2c445482db0812) (w 0xc0028571001a 0x5c06d882b11fe 0x238c0068253001e 0xfba008c00f1126))) (q (q (w 0x13341b6873b122a 0x8a009c17100ba 0x10445480130e72 0x341d6821d00ca) (w 0x23fc0028571002a 0xc008800f11c6 0x3412980170192 0x39c0264011801e)) (q (w 0x23e406b880f080e 0x94c04788ef0aea 0x5c06d882b001a 0x4447f8003000a) (w 0x109c4244013801e 0x4c45488a700be 0x23bc2ba88f9190e 0x20ac1298649011e))))))))) (q (q (q (q (q (q (q (w 0x14006801701b6 0x4400788ff0006 0x1cc047805c8027 0x29439e82b111de) (w 0x224c012890d0c92 0xc00280170026 0xe008800f11fe 0xe001867f0019)) (q (w 0x16309861f0649 0x1a2006c08713e5 0x23b466a861f05da 0xa6412d400f841e) (w 0xf541e887c68023 0x5608780ec8027 0x325200bc08713fd 0xb4c1204019872e))) (q (q (w 0x262be80088037 0x23d200fc1051121 0x1e82010c5b3018e 0x31c59186ef051e) (w 0x28ec12d40218042 0x193c32880670aca 0x177c3518d3d0c32 0x15410b40238722)) (q (w 0x305a012c5670aca 0xa7c57b40298a1a 0xb61ed8b9c8057 0xbe10083fb0159) (w 0xc63ec80550105 0x4a01bc1b70d7d 0x83c11f8c3500f6 0xc4874013802a)))) (q (q (q (w 0x7ec1fa8a868077 0xf1413a8336807b 0xfe0d98445059e 0x2252020c5cf1175) (w 0xa9c12d40438006 0xcf4303860504fa 0x1361678078808b 0x13e3118b0f0ac1)) (q (w 0x14e0db89b91241 0x1561ca864f0cdd 0x1d9c016834118b1 0xf64540402d8f0a) (w 0x1760d883b480b7 0x4619e826f0021 0x6a010c54d0041 0x117c035401b8102))) (q (q (w 0xea202fc4b9096e 0x1861738a710906 0x12a201dc67d0075 0x16a400d406586ba) (w 0x8e31580228037 0x2e2008c0110089 0xadc013404585b6 0x23942bc88fa804f)) (q (w 0x23ec2b988f080cf 0xb6c3a5831680d3 0x18ac4768b2e80d7 0x23c42c0887c80db) (w 0x1ce238898880df 0x1de472858510f9 0x18e03180d50255 0x144eb83e504b5))))) (q (q (q (q (w 0x243a002c32505da 0xa840124079887e 0x18a42ef852b0106 0x15c42bd806f11f6) (w 0x2c4884025843a 0x2e0fd857d07ea 0x1ee3a18291083d 0x27c203fc1691395)) (q (w 0x19e448540858ae2 0x2e2c1658088811b 0x13e4280884b031e 0x3cc08080bc8113) (w 0x267c4fa8334811f 0x2cc2558076812b 0x2dd40dc82d5004a 0x25443e842f0fde))) (q (q (w 0x1db435e812d00b2 0x2e54044808f0986 0x35c06981f7105a 0x243c09085710192) (w 0x145c54540258002 0x1443e40899266 0x8c47d80690af6 0x3f44558b570c56)) (q (w 0x9404480f30202 0x15c4046890f1786 0x48a002c90b0002 0x179c0c7846b0a1e) (w 0x2f8416a801907c2 0x6943f78571072e 0x67441681a7117e 0x400281931096)))) (q (q (q (w 0x19e448740059216 0x1648580050033 0x2f0a00cc0191215 0x26454f402580a6) (w 0xb6c65d83170686 0x79403440899156 0x1ed43bc82430422 0x22444a80eb01c6)) (q (w 0x226064857103e6 0x72407180731129 0x32bc3bf823b0ef2 0x1a6c33f88bf0112) (w 0x13bc52687610e2e 0x42b88025105a 0x6400288111216 0x2f0a012c8ab0192))) (q (q (w 0x96012890b05a2 0x30d4660826d0071 0x15e186877900ae 0x10dc16381330071) (w 0xd4009824300ce 0x1ed402b80070066 0x1f745e140078ae2 0x94003810f05de)) (q (w 0x14408890b0002 0x3403340078032 0x1a2006c5710026 0x77c0f08057002a) (w 0x242a006c571001a 0x79c12140139786 0x1a43da805705a2 0x3401c800f021e)))))) (q (q (q (q (q (w 0x954525400d8ae2 0xb44028821b00a6 0x1a4043801702aa 0xcd2007c00d00ce) (w 0xb4443788d90b92 0x204400c8013001e 0x564858001000a 0x177c04389fd0dfd)) (q (w 0x3c00a88d505a2 0x204448580010ae2 0x3e0098019000a 0xc3c30285df00d1) (w 0x12cc29183d7092e 0x25cc3b982d1112a 0x2b443b2891f01b6 0x20b428084ef182e))) (q (q (w 0x61c0db884b153e 0x22ac00783b500ba 0x15c40038013001a 0x14408890b0002) (w 0x15409140058032 0x18a40118965042e 0x20c2f58bc30bbe 0x15ec47d852b0062)) (q (w 0x1443e806f00ee 0x242c00085710032 0x15c4002c9830003 0x4040fd806a800f) (w 0x3e33e88be801b 0x22aa009c4c71315 0x15c4000801593e2 0x23ec3128caa802f)))) (q (q (q (w 0x66000887d0aee 0x2394621857d11f5 0x8e00081f7023a 0x400c8c5711e1) (w 0xc608e8810804b 0x15f401ac00d11ca 0x234c481802511f6 0x225400c887d0002)) (q (w 0x8e43e8023002e 0x212c575809b0fdd 0xd4c05d80258d6a 0x7ec472811d1022) (w 0x22fc62b88fb0afa 0x6447880230cfa 0x243c27f887d0002 0x4ea003c017000e))) (q (q (w 0x7402f40178356 0x1ba44ef8c470452 0x1c14384870b1246 0x19dc0fd89cb05f6) (w 0x276c487401985b6 0xc7c47284ff098e 0x760fd8001007a 0x74448188d30069)) (q (w 0xdfc49440238002 0x240c695856d121e 0x74447881cb05b6 0x244201ac8d3039e) (w 0x25cc512805b1a2e 0x8c01a87110e2a 0x204400e8105003e 0x19dc4698903001a))))) (q (q (q (q (w 0x23c42cd81cf05b6 0x2392006c00103a2 0x14942ae83f5154a 0x12cc1eb85470b4a) (w 0x2bcc512891315fa 0x1c44389871512e6 0x7dc0678ca7006a 0x744478859b001a)) (q (w 0x446989030392 0x19dc43e81fb000e 0x2a7a006c89505b6 0x16400e80f3002e) (w 0x166c40880c9105a 0x298417d8a2f0452 0x270c4b986e911e2 0x43888713026a))) (q (q (w 0x21f40fd830d000e 0x5e006889505b6 0x103445f8347050d 0x4ea00ec9030686) (w 0x1c24374822900b2 0x1a340d5801d1426 0x32406d80dd105a 0x2404618401d91a6)) (q (w 0x6200fc3dd07b2 0xe4c374801f008a 0x272c17d87050e12 0x40454f8811003a) (w 0x5c695831701e6 0xc3400388d31206 0xb6c33b887d03f6 0x6200bc00d112a)))) (q (q (q (w 0x311c067803d026a 0x7ec0068017020a 0x225416d800710fa 0x23ec6218000801b) (w 0x23ea006c00d002f 0x13bc33440199886 0x9445f401d89ce 0x13fc33e80bb13f6)) (q (w 0x42d08005121e 0x239408081fb001a 0x1600b887d0012 0x20342238c470d1d) (w 0x1ad43c283411246 0x2629381fb0d6e 0x1a3c22587a70bb9 0xe4c62383190ab6))) (q (q (w 0x7e29381fb1246 0xa9425b8519125d 0x1d5c3c18465088e 0x13ec0048063003e) (w 0xfe4017810109fe 0x2629381fb015a 0x73429c8b73044d 0x112c3cf801f8dee)) (q (w 0x18c18c868f0d1a 0x1e0c38b834115e6 0xb8c17086b50dca 0x27ec3b687650ed2) (w 0x149c00484c3063e 0x404017800511e2 0x7ec00388d31206 0x7a002c87d002e))))))) (q (q (q (q (q (q (w 0x2bcc34683190896 0x1da417182e10e2e 0x240c261831f0eda 0x119437281fb11a6) (w 0x21f43c1880d0eae 0x2600b8527000e 0xf1200fc1cd17cd 0x7c14388bf0362)) (q (w 0x7e1ba8903055a 0x250c06f84c711c9 0x73414388bf003a 0x7c115822700b2) (w 0x21f40fd80071206 0x3400080051022 0x1b9400b88f10a4e 0x3a4541401d8f06))) (q (q (w 0x1f4122401f8192 0x8e3d9814105d6 0x7400588e5098e 0x3cc0828a9f0d1a) (w 0x2034000830d11a6 0x149c003887d0f06 0x23c43ab801f002e 0x2e00680051022)) (q (w 0xc7c00482e30121 0x20340fd88d30016 0x149c003887d0f06 0xcfa004c01711e2) (w 0x2a12005c3fb0212 0x38c3bc80750b4e 0x131c01184c701d6 0x12fc07988e507e2)))) (q (q (q (w 0x2448f89fb1862 0x3400080051022 0x7ec47885270016 0x26003801710fa) (w 0x4002829b1021 0x15b4487400b8012 0x334a00ec0010cfa 0x4ec02c84210136)) (q (w 0x7c00e88bf0362 0xfd4618873f0eae 0x3cc54f800b11ca 0x204400b830d000e) (w 0x2e004800d000a 0x2c43e869511c9 0x14408829b002e 0xc2004c0090002))) (q (q (w 0x1e3a002c001000a 0x23c42938b23005a 0x234c00288e50ada 0x21f400b81fb000e) (w 0x243c27d84fd0002 0x62002c00909fe 0x239441684ef01be 0x23c443e811d006e)) (q (w 0x1445586271892 0x27c2004c8bf0002 0x189c0048639180e 0x2600080051156) (w 0x285c07981c90775 0x13bc41680e900c2 0x23ec47284cb01be 0x266462188f10b4e))))) (q (q (q (q (w 0x189c43e8c4913e2 0x22ac0218009075a 0xb2005c001000a 0x37c3b285d909d2) (w 0x23c4293891108fe 0x234c2c7859b11f6 0x13fc003887d0002 0x5e2ef804e801b)) (q (w 0x48c2538a3d0115 0x19bc287861b0ca2 0x761d18c950ce6 0x7e327850f0ce1) (w 0x8e2b1804b0431 0xbb412d82cd0081 0xf5c3f780230656 0x21f40e8807f004e))) (q (q (w 0x8c2184025894e 0x23c42e383e70a86 0x7c09184a7004a 0x325400b801d0bce) (w 0x5e2d386270746 0x3cc07e884b0076 0x20440fb81a71266 0xbcc00288ab000e)) (q (w 0x4c00080090016 0x42d380051156 0xfa427384748027 0x3cc08b82711516) (w 0x5c25380410b9e 0x7dc64a8123034e 0xe8c036801f1022 0x13fc425890f00f2)))) (q (q (q (w 0x169c00984f90a02 0x144558627000e 0x2400582f30002 0x40028014800f) (w 0xe4c4898020800b 0x1e0c27484ed123e 0x23ec478807101be 0x142c7859b001a)) (q (w 0x234c005800711ca 0x14ea002c87d0002 0x70c00240078286 0x28403d40098002) (w 0x1da405a83f51282 0xa402c87b511f6 0xac425826b1886 0x13bc4168921069e))) (q (q (w 0x47447285a909d2 0xb441e3833d06ea 0x60c45f89f70002 0x2e40880051206) (w 0x24446a283f30189 0x247c2598a190d56 0x148c3ba877312e6 0xf1c00884970016)) (q (w 0x60c45f82d113ee 0x47447285a91206 0x13fc4088001000a 0x286420785228017) (w 0x1d5c4b9891f0eea 0x256450c400d89fe 0x34259840b082a 0x12c420e400d89fe)))))) (q (q (q (q (q (w 0x72413582fd00b2 0xd0c19e89e30056 0xb444fb83c71242 0x13bc416867d117e) (w 0x1da43a1876d0d36 0x7cc08480468023 0x12e400d8093194e 0x10546698aa9088e)) (q (w 0x4424b84990832 0x13a42d488d31206 0xb6c005800d09da 0x47447280091156) (w 0x1da44088001000a 0x335a008c76512e6 0x441fb83f30816 0x234c481876512e6))) (q (q (w 0x2c00684ed09d2 0x239400488ab05b6 0x2e4088001023a 0x13fc00589110031) (w 0x2044000811d11ca 0x2a7c280815e8017 0x26a41ba882d1096 0xb4450889f70576)) (q (w 0x23ec2ba8183117e 0x243c2b6885911e2 0x240c08e88e50016 0x2e00080051022) (w 0x46000842d0009 0x6c44168a9f187d 0x60c45f8009036e 0x2c00288111206)))) (q (q (q (w 0x4e008890f09fe 0x13bc41681b7001d 0x4c08e88e5001a 0x40058011121e) (w 0xb3c3f7400b9022 0x9040cb8195117e 0x1c10f80511096 0x1e0438187154e)) (q (w 0xcc45f804d0fdd 0x20b407881a1033e 0x2acc3338143000e 0x61c04385ad098e) (w 0x142d48000800f 0x3401f8242801b 0x212c3f78081059e 0x6840c6819f117e))) (q (q (w 0x3e00288110016 0x23ea008c4930131 0x15b442c88f10aea 0x240c0c1867d121e) (w 0x14408800711ca 0x1e179800b0002 0xac0ca801b0fdd 0xb4400889211096)) (q (w 0x144088007117e 0x20b400581870002 0x13fc21e4007801e 0x1fba005c001000a) (w 0xc7c0d281f30d8e 0xb6c080800b19f6 0x18f426580091156 0x1c09080d7001a))))) (q (q (q (w 0xf1a003c0050002 0x260c3819d172a 0x12bc1eb84a30869 0xd8c15184b90be2) (w 0x49c02c89ff02aa 0x2e54182400b85a2 0x2400580c901a6 0x1db43b286bd12e6)) (q (w 0x48408084cb0986 0x243c27f80851156 0x18f431282d11306 0x19448180490ae2) (w 0x10c0028c0f0c2e 0x23c2004c001000e 0x331c47282590aea 0x189447d80091022))) (q (w 0x15c40008043181e 0x240c00280070092 0xc00080051212 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3926,(R u1 Z5 1),(R u1 Z5 1)⟩,Z956,Z1801,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z184,Z4034,Z184,Z184⟩,Z1129,(R u37 Z1970 37),Z3317⟩,⟨⟨(R u43 Z522 43),Z4157,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1331,(R u48 (R u43 Z2389 43) 48),Z3559⟩,⟨Z772,Z1571,Z2662,Z3774⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3947,(R u1 Z43 1),(R u1 Z43 1)⟩,Z992,(R Z1843 u44 44),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z353,Z4057,Z353,Z353⟩,(R u85 Z1167 85),(R Z2034 u56 56),Z3351⟩,⟨Z565,(R Z1388 u92 92),(R u64 (R u48 Z2451 48) 64),Z3604⟩,⟨(R u48 Z793 48),Z1597,Z2687,Z3820⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3973,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1040 u92 92),(R u37 Z1879 37),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z434 65),Z4078,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1217 120),(R (R u43 (R Z2192 u41 41) 43) u44 44),Z3445⟩,⟨(R Z615 u92 92),Z1496,Z2586,Z3653⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1655 u92 92) u128 128),Z2753,Z3866⟩⟩,⟨⟨⟨Z153,Z4011,Z153,Z153⟩,(R u21 Z1078 21),(R u37 Z1911 37),Z3211⟩,⟨⟨Z486,Z4109,Z486,Z486⟩,(R u57 Z1248 57),(R u101 Z2313 101),Z3501⟩,⟨Z694,Z1539,Z2630,Z3715⟩,⟨Z922,(R u42 Z1730 42),(R u120 Z2838 120),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3933,(R u65 Z21 65),(R u65 Z21 65)⟩,Z968,Z1819,(R u57 Z2923 57)⟩,⟨⟨Z258,Z4038,Z258,Z258⟩,(R u21 Z1133 21),(R u101 Z1986 101),Z3322⟩,⟨⟨(R u43 Z532 43),Z4161,(R u43 Z532 43),(R u43 Z532 43)⟩,(R Z1339 u122 122),(R u43 Z2399 43),Z3568⟩,⟨Z778,Z1582,Z2675,Z3782⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3955,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1013 u28 28),Z1855,(R u121 Z3036 121)⟩,⟨⟨Z372,Z4062,Z372,Z372⟩,(R u85 Z1171 85),(R u120 Z2053 120),Z3399⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1392 u92 92),Z2511,Z3613⟩,⟨Z798,Z1603,(R u120 Z2691 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3978,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1050 21),(R u101 Z1889 101),(R u121 Z3132 121)⟩,⟨⟨Z459,Z4088,Z459,Z459⟩,Z1222,(R (R (R Z2270 u106 106) u107 107) u112 112),Z3458⟩,⟨Z619,Z1512,(R Z2592 u122 122),Z3663⟩,⟨Z883,(R u37 (R u1 Z1666 1) 37),(R u120 Z2792 120),Z3872⟩⟩,⟨⟨⟨Z160,Z4018,Z160,Z160⟩,(R u21 Z1083 21),(R u101 Z1933 101),Z3231⟩,⟨⟨Z497,Z4141,Z497,Z497⟩,(R u121 Z1268 121),(R u48 (R u42 Z2330 42) 48),Z3512⟩,⟨Z710,Z1543,Z2643,Z3721⟩,⟨Z927,Z1751,(R u120 Z2842 120),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3938 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,Z1825,(R u121 Z2935 121)⟩,⟨⟨(R Z296 u69 69),Z4045,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1143 21),(R u101 Z1998 101),Z3328⟩,⟨Z543,Z1358,Z2428,Z3574⟩,⟨Z783,Z1586,(R u120 Z2679 120),Z3787⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3961,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1021,Z1865,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z377,Z4066,Z377,Z377⟩,Z1188,(R u42 Z2135 42),Z3422⟩,⟨Z592,(R u21 Z1456 21),Z2547,Z3632⟩,⟨Z809,(R u64 Z1610 64),(R u37 (R u21 Z2710 21) 37),Z3841⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3983,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1062 85),(R u101 Z1901 101),(R u121 Z3144 121)⟩,⟨⟨Z471,Z4098,Z471,Z471⟩,(R u120 Z1226 120),(R u37 Z2278 37),Z3471⟩,⟨(R Z642 u5 5),Z1527,Z2601,Z3670⟩,⟨Z898,(R u101 (R u65 Z1698 65) 101),Z2796,Z3882⟩⟩,⟨⟨⟨Z165,Z4022,Z165,Z165⟩,(R u85 Z1105 85),(R u101 Z1938 101),(R Z3260 u128 128)⟩,⟨⟨(R Z510 u106 106),(R Z4146 u62 62),(R Z510 u106 106),(R Z510 u106 106)⟩,(R u121 Z1280 121),(R u42 Z2347 42),Z3519⟩,⟨Z720,Z1547,Z2647,Z3756⟩,⟨(R Z934 u81 81),Z1765,Z2858,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3943,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z985 u81 81),Z1837,(R u121 Z2939 121)⟩,⟨⟨(R Z326 u5 5),Z4050,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1157 85),(R u48 Z2016 48),Z3338⟩,⟨Z555,(R (R Z1366 u28 28) u59 59),(R u48 Z2439 48),Z3589⟩,⟨Z788,Z1591,Z2683,Z3810⟩⟩,⟨⟨⟨Z88,Z3966,Z88,Z88⟩,(R Z1036 u92 92),Z1869,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4073,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1206 u56 56),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3436⟩,⟨Z604,(R u21 Z1467 21),(R Z2563 u58 58),Z3644⟩,⟨Z817,(R Z1627 u28 28),(R u101 (R u85 Z2736 85) 101),Z3861⟩⟩,⟨⟨⟨Z141,Z3993,Z141,Z141⟩,(R u85 Z1073 85),(R u37 Z1907 37),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u42 Z477 42),Z4102,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1235,(R u37 Z2296 37),Z3495⟩,⟨Z647,Z1533,(R Z2615 u59 59),Z3708⟩,⟨Z906,(R u42 Z1723 42),Z2823,Z3896⟩⟩,⟨⟨⟨Z179,Z4029,Z179,Z179⟩,(R u85 Z1109 85),(R u37 Z1959 37),(R u64 (R u48 Z3270 48) 64)⟩,⟨⟨(R u43 Z516 43),Z4151,(R u43 Z516 43),(R u43 Z516 43)⟩,(R (R Z1311 u28 28) u58 58),Z2382,Z3525⟩,⟨Z748,Z1558,Z2655,Z3763⟩,⟨Z944,(R u43 Z1782 43),(R u120 Z2892 120),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3927,(R u1 Z9 1),(R u1 Z9 1)⟩,Z957,(R Z1813 u107 107),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z185,Z4035,Z185,Z185⟩,(R u21 Z1130 21),(R u37 Z1971 37),Z3318⟩,⟨⟨(R u43 Z525 43),(R Z4158 u62 62),(R u43 Z525 43),(R u43 Z525 43)⟩,(R (R Z1336 u92 92) u122 122),(R u48 Z2392 48),Z3560⟩,⟨Z773,Z1572,Z2663,Z3775⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3949,(R u1 Z44 1),(R u1 Z44 1)⟩,Z993,(R Z1844 u44 44),(R u121 Z3026 121)⟩,⟨⟨Z360,Z4058,Z360,Z360⟩,(R u85 Z1168 85),(R u120 Z2043 120),Z3359⟩,⟨Z566,(R Z1389 u92 92),(R u48 (R Z2457 u44 44) 48),Z3608⟩,⟨Z794,Z1598,Z2688,Z3821⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3974,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1041 u92 92),(R u37 Z1880 37),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z441 65),Z4079,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1218 120),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3446⟩,⟨(R Z616 u92 92),Z1500,(R Z2588 u122 122),Z3656⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1656 u128 128),(R (R Z2777 u56 56) u62 62),Z3868⟩⟩,⟨⟨⟨Z155,(R Z4013 u62 62),Z155,Z155⟩,(R u21 Z1080 21),(R u37 Z1912 37),(R u64 Z3213 64)⟩,⟨⟨Z488,Z4111,Z488,Z488⟩,(R u57 Z1251 57),(R u101 Z2317 101),Z3506⟩,⟨Z695,Z1540,Z2639,Z3716⟩,⟨Z923,(R u42 Z1732 42),(R u120 Z2839 120),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3934,(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,Z1821,(R u57 Z2925 57)⟩,⟨⟨Z261,Z4042,Z261,Z261⟩,(R u21 Z1140 21),(R u101 Z1987 101),Z3323⟩,⟨⟨Z533,(R Z4165 u62 62),Z533,Z533⟩,(R (R Z1340 u92 92) u122 122),(R u43 Z2400 43),Z3569⟩,⟨Z779,Z1583,Z2676,Z3783⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3958,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1014 u28 28),Z1857,(R u121 Z3038 121)⟩,⟨⟨Z374,(R Z4063 u62 62),Z374,Z374⟩,Z1180,(R u120 Z2056 120),Z3408⟩,⟨(R (R Z589 u28 28) u44 44),Z1393,(R u121 Z2516 121),Z3614⟩,⟨Z804,Z1605,(R u120 Z2692 120),Z3833⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3979 u62 62),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1057 21),(R u101 Z1892 101),(R u121 Z3137 121)⟩,⟨⟨(R u42 Z463 42),Z4089,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u120 Z1223 120),(R (R (R Z2271 u106 106) u107 107) u112 112),Z3463⟩,⟨Z621,Z1517,(R Z2593 u122 122),Z3665⟩,⟨Z894,(R u37 (R u1 Z1672 1) 37),(R u120 Z2793 120),Z3875⟩⟩,⟨⟨⟨Z161,Z4019,Z161,Z161⟩,(R u21 Z1085 21),(R u101 Z1934 101),(R Z3237 u59 59)⟩,⟨⟨Z499,Z4142,Z499,Z499⟩,(R u121 Z1271 121),(R u42 Z2336 42),Z3514⟩,⟨Z716,Z1544,Z2644,Z3722⟩,⟨Z929,Z1754,Z2849,Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3939,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z980,Z1828,(R u121 Z2936 121)⟩,⟨⟨Z300,Z4047,Z300,Z300⟩,(R u21 Z1144 21),(R u101 Z1999 101),Z3331⟩,⟨Z544,(R (R Z1363 u28 28) u59 59),(R (R Z2430 u107 107) u112 112),Z3577⟩,⟨(R u48 Z784 48),Z1587,(R u120 Z2680 120),Z3789⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3963,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1022,Z1866,Z3086⟩,⟨⟨Z404,Z4067,Z404,Z404⟩,Z1193,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3424⟩,⟨Z595,(R u21 Z1461 21),Z2551,Z3635⟩,⟨Z811,(R u64 Z1615 64),(R u37 (R u21 Z2716 21) 37),Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3985,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1064 85),(R u101 (R Z1904 u69 69) 101),Z3194⟩,⟨⟨(R u42 Z472 42),(R Z4099 u62 62),(R u42 Z472 42),(R u42 Z472 42)⟩,(R u120 Z1227 120),(R u37 Z2284 37),Z3488⟩,⟨(R Z643 u5 5),Z1529,Z2604,Z3689⟩,⟨Z899,(R u101 (R u65 Z1703 65) 101),Z2797,Z3883⟩⟩,⟨⟨⟨Z175,Z4026,Z175,Z175⟩,(R u85 Z1106 85),(R u101 Z1939 101),(R Z3261 u128 128)⟩,⟨⟨Z512,Z4147,Z512,Z512⟩,Z1288,Z2365,Z3521⟩,⟨Z723,Z1551,Z2649,Z3758⟩,⟨Z936,(R u43 Z1770 43),(R u120 Z2886 120),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3944,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z988 u81 81),(R Z1839 u44 44),(R u121 Z2941 121)⟩,⟨⟨Z334,Z4051,Z334,Z334⟩,(R u85 Z1158 85),(R u48 Z2022 48),Z3339⟩,⟨(R Z560 u107 107),(R Z1367 u59 59),(R u64 (R u48 Z2443 48) 64),Z3598⟩,⟨Z789,Z1592,(R u120 Z2684 120),Z3813⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3967,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1037 u92 92),Z1870,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R u1 Z417 1),Z4074,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1213,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3437⟩,⟨(R Z612 u92 92),Z1470,(R Z2565 u58 58),Z3645⟩,⟨Z820,Z1634,(R u101 (R u85 Z2742 85) 101),Z3862⟩⟩,⟨⟨⟨Z147,Z4001,Z147,Z147⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1908 37),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u42 Z478 42),Z4106,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u57 Z1239 57),(R Z2299 u41 41),Z3496⟩,⟨Z648,Z1536,(R Z2616 u59 59),Z3710⟩,⟨Z908,(R u42 Z1726 42),(R Z2829 u56 56),Z3897⟩⟩,⟨⟨⟨Z181,Z4031,Z181,Z181⟩,(R u85 Z1110 85),(R u37 Z1960 37),(R u64 Z3271 64)⟩,⟨⟨Z518,(R Z4152 u62 62),Z518,Z518⟩,(R (R Z1312 u28 28) u58 58),(R u48 (R u43 Z2383 43) 48),Z3545⟩,⟨Z749,Z1559,Z2656,Z3765⟩,⟨Z945,(R u43 Z1785 43),(R u120 Z2895 120),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3928,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z962,(R Z1817 u107 107),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z186,Z4036,Z186,Z186⟩,(R u21 Z1131 21),(R u37 Z1972 37),Z3319⟩,⟨⟨(R u43 Z528 43),(R Z4159 u62 62),(R u43 Z528 43),(R u43 Z528 43)⟩,(R (R Z1337 u92 92) u122 122),(R u43 Z2394 43),Z3563⟩,⟨Z775,Z1577,Z2667,Z3776⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3953,(R u1 Z45 1),(R u1 Z45 1)⟩,Z995,Z1845,(R u121 Z3027 121)⟩,⟨⟨Z366,Z4059,Z366,Z366⟩,(R u85 Z1169 85),Z2044,Z3380⟩,⟨Z567,(R Z1390 u92 92),Z2488,Z3610⟩,⟨(R u48 Z795 48),Z1599,Z2689,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3975,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1044 21),(R u37 Z1885 37),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z443 65),Z4080,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1219,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3449⟩,⟨(R Z617 u92 92),Z1501,(R Z2589 u122 122),Z3658⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1657 u92 92) u128 128),(R u120 Z2790 120),Z3870⟩⟩,⟨⟨⟨Z157,Z4015,Z157,Z157⟩,(R u21 Z1081 21),(R u37 Z1913 37),(R u64 Z3220 64)⟩,⟨⟨Z491,(R Z4112 u62 62),Z491,Z491⟩,Z1256,Z2325,Z3508⟩,⟨Z697,Z1541,Z2641,Z3718⟩,⟨Z924,Z1735,(R u120 Z2840 120),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3935,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,Z1822,(R u57 Z2927 57)⟩,⟨⟨Z262,Z4043,Z262,Z262⟩,(R u21 Z1141 21),(R u101 Z1995 101),Z3325⟩,⟨⟨Z539,Z4166,Z539,Z539⟩,Z1341,(R u43 Z2401 43),Z3570⟩,⟨(R u48 Z781 48),Z1584,Z2677,Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3959 u62 62),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1015 u28 28),Z1859,(R u121 Z3040 121)⟩,⟨⟨Z375,Z4064,Z375,Z375⟩,Z1182,(R Z2059 u112 112),Z3410⟩,⟨(R (R Z590 u28 28) u44 44),(R u21 Z1449 21),(R Z2537 u81 81),Z3619⟩,⟨Z806,Z1606,Z2693,Z3835⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3980,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1895 101),(R u121 Z3138 121)⟩,⟨⟨(R u42 Z466 42),Z4092,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u120 Z1224 120),(R (R (R Z2272 u106 106) u107 107) u112 112),Z3467⟩,⟨Z622,(R Z1524 u62 62),Z2594,Z3666⟩,⟨Z896,(R u37 (R u1 Z1678 1) 37),(R u120 Z2794 120),Z3880⟩⟩,⟨⟨⟨Z163,Z4020,Z163,Z163⟩,(R u85 Z1103 85),(R u101 Z1936 101),(R Z3258 u128 128)⟩,⟨⟨Z502,Z4143,Z502,Z502⟩,(R u121 Z1274 121),(R u48 (R u42 Z2340 42) 48),Z3515⟩,⟨Z718,Z1545,Z2645,Z3724⟩,⟨(R Z930 u81 81),(R Z1760 u106 106),Z2850,Z3915⟩⟩⟩,⟨⟨⟨⟨Z35,Z3940,Z35,Z35⟩,Z982,Z1830,(R u121 Z2937 121)⟩,⟨⟨Z305,(R Z4048 u62 62),Z305,Z305⟩,(R u21 Z1145 21),(R u101 Z2000 101),Z3335⟩,⟨Z546,(R (R Z1364 u28 28) u59 59),(R u48 Z2437 48),Z3578⟩,⟨(R u48 Z786 48),Z1588,Z2681,Z3791⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3964,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1028,Z1867,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z406,Z4071,Z406,Z406⟩,Z1194,(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3432⟩,⟨Z596,(R u21 Z1462 21),Z2557,Z3639⟩,⟨Z814,(R u64 Z1621 64),(R u37 (R u21 Z2719 21) 37),Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3987,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),Z1905,Z3204⟩,⟨⟨(R u42 Z474 42),(R Z4100 u62 62),(R u42 Z474 42),(R u42 Z474 42)⟩,(R u120 Z1228 120),(R u37 Z2285 37),Z3489⟩,⟨(R Z644 u5 5),Z1530,Z2607,Z3696⟩,⟨Z901,(R u101 (R u65 Z1704 65) 101),Z2804,Z3885⟩⟩,⟨⟨⟨Z176,Z4027,Z176,Z176⟩,(R u85 Z1107 85),Z1957,(R Z3262 u128 128)⟩,⟨⟨Z513,Z4148,Z513,Z513⟩,Z1296,Z2375,Z3522⟩,⟨Z734,Z1553,Z2650,Z3759⟩,⟨Z941,(R u43 Z1773 43),(R u120 Z2888 120),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3945,(R u1 Z39 1),(R u1 Z39 1)⟩,Z989,(R Z1840 u44 44),(R u121 Z2942 121)⟩,⟨⟨Z343,Z4052,Z343,Z343⟩,(R u85 Z1159 85),(R u48 Z2026 48),Z3341⟩,⟨(R Z561 u107 107),Z1384,(R u48 Z2444 48),Z3602⟩,⟨(R u48 Z790 48),Z1595,(R u120 Z2685 120),Z3816⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3968,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1038,(R u37 Z1873 37),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4076,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u120 Z1215 120),(R u43 Z2188 43),Z3439⟩,⟨Z613,(R u85 Z1475 85),(R Z2567 u58 58),Z3651⟩,⟨(R Z825 u112 112),(R Z1653 u92 92),(R u101 (R u85 Z2745 85) 101),Z3863⟩⟩,⟨⟨⟨Z149,Z4003,Z149,Z149⟩,Z1076,(R u37 Z1909 37),(R Z3209 u122 122)⟩,⟨⟨(R u42 Z479 42),Z4107,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u57 Z1242 57),(R u101 Z2304 101),Z3498⟩,⟨Z671,Z1537,(R Z2618 u59 59),Z3712⟩,⟨Z920,(R u42 Z1727 42),(R Z2830 u56 56),Z3898⟩⟩,⟨⟨⟨Z182,(R Z4032 u62 62),Z182,Z182⟩,(R u85 Z1111 85),(R u37 Z1962 37),(R u64 (R u48 Z3274 48) 64)⟩,⟨⟨(R u43 Z519 43),Z4153,(R u43 Z519 43),(R u43 Z519 43)⟩,(R Z1313 u58 58),(R u48 (R u43 Z2387 43) 48),Z3546⟩,⟨Z751,Z1560,Z2657,Z3767⟩,⟨Z946,Z1788,(R u120 Z2898 120),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3932,(R u65 Z19 65),(R u65 Z19 65)⟩,Z967,Z1818,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z187,Z4037,Z187,Z187⟩,(R u21 Z1132 21),(R u101 Z1985 101),Z3321⟩,⟨⟨(R u43 Z531 43),Z4160,(R u43 Z531 43),(R u43 Z531 43)⟩,(R (R Z1338 u92 92) u122 122),(R u43 Z2395 43),Z3564⟩,⟨Z777,Z1580,(R u120 Z2674 120),Z3780⟩⟩,⟨⟨⟨Z61,Z3954,Z61,Z61⟩,(R Z1011 u28 28),Z1849,(R u121 Z3029 121)⟩,⟨⟨Z370,Z4060,Z370,Z370⟩,(R u85 Z1170 85),(R u120 Z2049 120),Z3384⟩,⟨(R Z587 u44 44),(R Z1391 u92 92),(R u57 Z2490 57),Z3612⟩,⟨(R u48 Z796 48),Z1600,(R u120 Z2690 120),Z3825⟩⟩,⟨⟨⟨Z113,Z3976,Z113,Z113⟩,(R u21 Z1046 21),(R u37 (R Z1888 u5 5) 37),(R Z3129 u62 62)⟩,⟨⟨Z455,Z4087,Z455,Z455⟩,(R u120 Z1221 120),Z2269,Z3454⟩,⟨Z618,Z1511,(R Z2591 u122 122),Z3661⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1658 u92 92) u128 128),(R u120 Z2791 120),Z3871⟩⟩,⟨⟨⟨Z158,Z4017,Z158,Z158⟩,(R u21 Z1082 21),(R u101 Z1932 101),Z3227⟩,⟨⟨Z496,Z4113,Z496,Z496⟩,(R u121 Z1265 121),Z2329,Z3509⟩,⟨Z701,Z1542,Z2642,Z3719⟩,⟨Z925,Z1750,(R u120 Z2841 120),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3937,(R u65 Z27 65),(R u65 Z27 65)⟩,Z971,Z1824,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R Z270 u5 5),Z4044,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1142 21),(R u101 Z1996 101),Z3327⟩,⟨⟨Z541,(R Z4167 u62 62),Z541,Z541⟩,Z1355,Z2424,Z3572⟩,⟨Z782,Z1585,(R u120 Z2678 120),Z3786⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3960,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1016,Z1862,Z3052⟩,⟨⟨Z376,Z4065,Z376,Z376⟩,Z1187,(R (R Z2112 u106 106) u107 107),Z3412⟩,⟨(R (R Z591 u28 28) u44 44),(R u21 Z1452 21),Z2541,Z3620⟩,⟨Z808,Z1609,Z2700,Z3840⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3981,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1060 85),(R u101 Z1896 101),(R u121 Z3143 121)⟩,⟨⟨(R u42 Z469 42),Z4097,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1225,Z2276,Z3470⟩,⟨(R Z640 u5 5),(R Z1526 u62 62),Z2598,Z3668⟩,⟨Z897,(R u101 (R u65 Z1692 65) 101),(R u120 Z2795 120),Z3881⟩⟩,⟨⟨⟨Z164,Z4021,Z164,Z164⟩,(R u85 Z1104 85),(R u101 Z1937 101),(R Z3259 u128 128)⟩,⟨⟨(R Z507 u106 106),Z4145,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u121 Z1277 121),(R u48 (R u42 Z2342 42) 48),Z3517⟩,⟨Z719,Z1546,Z2646,Z3733⟩,⟨(R Z932 u81 81),(R Z1763 u106 106),Z2852,(R Z3916 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3941,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z983 u81 81),Z1834,(R u121 Z2938 121)⟩,⟨⟨Z309,Z4049,Z309,Z309⟩,(R u85 Z1156 85),Z2011,Z3337⟩,⟨Z550,(R (R Z1365 u28 28) u59 59),(R u64 (R u48 Z2438 48) 64),Z3579⟩,⟨(R u48 Z787 48),Z1589,Z2682,Z3792⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3965,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1034,Z1868,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4072,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1199,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3433⟩,⟨Z602,(R u21 Z1464 21),(R Z2562 u58 58),Z3641⟩,⟨Z815,(R u64 Z1626 64),(R u37 (R u21 Z2720 21) 37),Z3859⟩⟩,⟨⟨⟨Z139,Z3990,Z139,Z139⟩,(R u85 Z1068 85),(R u37 Z1906 37),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u42 Z475 42),Z4101,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1229,(R u37 Z2291 37),Z3491⟩,⟨Z645,Z1532,Z2610,Z3707⟩,⟨Z903,Z1712,Z2806,Z3886⟩⟩,⟨⟨⟨Z177,Z4028,Z177,Z177⟩,(R u85 Z1108 85),Z1958,Z3263⟩,⟨⟨Z515,Z4149,Z515,Z515⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2377 u106 106) u112 112),Z3524⟩,⟨Z747,Z1554,Z2651,Z3762⟩,⟨Z943,(R u43 Z1774 43),(R u120 Z2889 120),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3946,(R u1 Z42 1),(R u1 Z42 1)⟩,Z990,(R Z1842 u44 44),(R u121 Z2943 121)⟩,⟨⟨(R Z349 u69 69),Z4053,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1166 85),(R u48 Z2029 48),Z3345⟩,⟨(R Z563 u107 107),Z1387,(R u64 (R u48 Z2445 48) 64),Z3603⟩,⟨(R u48 Z792 48),Z1596,(R u120 Z2686 120),Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3969,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1039 u92 92),(R u37 Z1876 37),Z3105⟩,⟨⟨(R Z429 u41 41),(R Z4077 u62 62),(R Z429 u41 41),(R Z429 u41 41)⟩,Z1216,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3441⟩,⟨(R Z614 u92 92),(R u85 Z1488 85),Z2580,Z3652⟩,⟨(R Z828 u112 112),(R (R Z1654 u92 92) u128 128),(R u101 (R u85 Z2746 85) 101),Z3864⟩⟩,⟨⟨⟨Z151,Z4006,Z151,Z151⟩,(R u21 Z1077 21),(R u37 Z1910 37),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z480,Z4108,Z480,Z480⟩,(R u57 Z1245 57),(R u101 Z2311 101),Z3500⟩,⟨Z678,Z1538,(R Z2619 u59 59),Z3713⟩,⟨Z921,(R u42 Z1729 42),(R u120 Z2837 120),Z3901⟩⟩,⟨⟨⟨Z183,Z4033,Z183,Z183⟩,(R u85 Z1112 85),(R u37 Z1969 37),(R u64 (R u48 Z3283 48) 64)⟩,⟨⟨(R u43 Z521 43),Z4156,(R u43 Z521 43),(R u43 Z521 43)⟩,(R (R Z1314 u28 28) u58 58),(R u48 (R u43 Z2388 43) 48),Z3547⟩,⟨Z771,Z1566,Z2661,Z3773⟩,⟨Z954,Z1797,(R (R u120 Z2906 120) u128 128),Z3925⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
