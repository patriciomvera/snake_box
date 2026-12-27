import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139650057355316) (lf 57349) (lf 57349)) (lf 125905692565637) (lf 5167980613) (lf 16175194349)) (node (lf 110510650499205) (lf 90673421238059478307602444) (lf 15906480325) (lf 3293443)) (node (lf 3556941829) (lf 33538661834773) (lf 16980353243) (lf 3473729)) (node (lf 85837127663781805736230924) (lf 1548349) (lf 57731273269289) (lf 3441009))) (node (node (node (lf 2483200005) (lf 17047249022) (lf 2483200005) (lf 2483200005)) (lf 96218610196615) (lf 6912860231) (lf 1728691)) (node (lf 112711552966797) (lf 7449468967) (lf 16040714439) (lf 3375385)) (node (lf 100615985488019) (lf 1396149973036711974) (lf 1144036915530023070) (lf 3539273)) (node (lf 122608365592731) (lf 139100905971869) (lf 128108474212521) (lf 3441023))) (node (node (node (lf 2617319431) (lf 2064632) (lf 2617319431) (lf 2617319431)) (lf 10920940888539839889416) (lf 12101532530700077006856) (lf 16846119099)) (node (lf 1187857) (lf 26941189333009) (lf 14027432081) (lf 3211559)) (node (lf 119307280507017) (lf 106115288719541) (lf 8634112179769926238370) (lf 3408215)) (node (lf 88521357631641) (lf 69823216705567) (lf 62129722662989) (lf 109961363914776))) (node (node (lf 40134925950983) (lf 8560118009301034123400) (lf 1679555) (lf 9408965512754617893054)) (node (lf 14161207443) (lf 8855301943827497320592) (lf 16711885001) (lf 3375413)) (node (lf 102815008792731) (lf 136901614182553) (lf 13208364209916567371846) (lf 3391845)) (node (lf 1859747) (lf 1581121) (lf 69826438291535) (lf 16912728094)))) (node (node (node (node (lf 1204357) (lf 139650191573046) (lf 1204357) (lf 1204357)) (lf 8412526037914533249156) (lf 6778626117) (lf 1007715)) (node (lf 92919001391241) (lf 15906250925) (lf 15906480269) (lf 3449251)) (node (lf 86321931657349) (lf 1387141674136125460) (lf 14832738461) (lf 3178821)) (node (lf 121506572181645) (lf 35738221977629) (lf 62129453998121) (lf 3539313))) (node (node (node (lf 10000343173) (lf 16644866148) (lf 10000343173) (lf 10000343173)) (lf 127004935774343) (lf 127007083520135) (lf 17114783927)) (node (lf 1171471) (lf 11879702695) (lf 8781650092566125265038) (lf 3490073)) (node (lf 1253401) (lf 1396149973036711974) (lf 1827025) (lf 3260747)) (node (lf 8191210140627843104910) (lf 9298023808194401632412) (lf 8855486620552901755048) (lf 10939924496))) (node (node (lf 11208302727) (lf 101716168335525) (lf 119310502125705) (lf 1139548160517701820)) (node (lf 114908697059465) (lf 26941055115281) (lf 119860928987282) (lf 3408169)) (node (lf 119309428007049) (lf 101717107875993) (lf 13134568226422340206660) (lf 3539287)) (node (lf 10805829785) (lf 106115691405495) (lf 139104396091621) (lf 16912678936))) (node (node (lf 22541666230281) (lf 1433773) (lf 1794243) (lf 16980582641)) (node (lf 15944596496403) (lf 3691421747) (lf 136354006106264) (lf 3522869)) (node (lf 120407194820755) (lf 9150449853405299277976) (lf 9076870068535266394310) (lf 3408231)) (node (lf 29139809902597) (lf 11806208975238779502624) (lf 131407143362735) (lf 2031651)))) (node (node (node (node (lf 1335431) (lf 126456722931776) (lf 1335431) (lf 1335431)) (lf 30239321546759) (lf 125907571875973) (lf 2056439)) (node (lf 7379454313395251101828) (lf 12684992653) (lf 7449731143) (lf 3178761)) (node (lf 702645114753925252) (lf 101716973625493) (lf 8523604059) (lf 3227975)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 128108608659625) (lf 3252619))) (node (node (node (lf 11074117765) (lf 16913317990) (lf 11074117765) (lf 11074117765)) (lf 127005875298439) (lf 1646665) (lf 2056315)) (node (lf 87420906365063) (lf 12819226791) (lf 62127843385361) (lf 3359007)) (node (lf 153933305774088) (lf 101717107859607) (lf 1777873) (lf 3293521)) (node (lf 18144022470673) (lf 69823350956091) (lf 909419) (lf 16912613392))) (node (node (lf 13355835527) (lf 128104447402121) (lf 8560226109437932765320) (lf 69826438225983)) (node (lf 7674638256168252850316) (lf 62125695639569) (lf 22817767444) (lf 3162411)) (node (lf 7969822186296669536392) (lf 106115288703129) (lf 13134568226422339960868) (lf 3293533)) (node (lf 10805780625) (lf 140200551866551) (lf 139104127590573) (lf 105563585773596))) (node (node (lf 79791760533807327459983364) (lf 1532079) (lf 6241787981) (lf 2072769)) (node (lf 3556941843) (lf 3691405331) (lf 14967070931) (lf 3473719)) (node (lf 1286173) (lf 12819341499) (lf 9076870068535266164902) (lf 3539303)) (node (lf 55528894275589) (lf 1441187619047604256) (lf 1974385) (lf 17046986878)))) (node (node (node (node (lf 873787397950718084) (lf 16913006656) (lf 873787397950718084) (lf 873787397950718084)) (lf 88858040197222780681601030) (lf 1630279) (lf 2056419)) (node (lf 95118293082253) (lf 1433647) (lf 100949364644900102929432590) (lf 3244303)) (node (lf 100615582834835) (lf 828761849185206420) (lf 69825364353055) (lf 3408201)) (node (lf 10551960982613844549646) (lf 106115557138589) (lf 128108608430249) (lf 3416479))) (node (node (node (lf 13221798021) (lf 2064491) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 44535120437257) (lf 17114833147)) (node (lf 96217938911367) (lf 16040583343) (lf 14027448465) (lf 3293473)) (node (lf 84122774184073) (lf 9076653869361651925142) (lf 1859683) (lf 3473749)) (node (lf 35736342732825) (lf 35738356146207) (lf 1958123) (lf 98966247473176))) (node (node (lf 7305658333200028598407) (lf 6789194545579406164104) (lf 647245) (lf 1720444884026638398)) (node (lf 10134659219) (lf 97318390276241) (lf 22952001606) (lf 3326251)) (node (lf 32437673631771) (lf 136901614280857) (lf 1044961022799544484) (lf 3514795)) (node (lf 811043) (lf 9371810785588751548590) (lf 69826572574823) (lf 139648446742556))) (node (node (lf 92919001325703) (lf 3288703013) (lf 7315628109) (lf 3187075)) (node (lf 1677893637) (lf 12550856883) (lf 1810525) (lf 3350935)) (node (lf 51129505521685) (lf 16845889723) (lf 57731273498697) (lf 3342701)) (node (lf 99517145063557) (lf 1630403) (lf 13577312605488510992432) (lf 16912810024))))) (node (node (node (node (node (lf 155653) (lf 126456051843126) (lf 155653) (lf 155653)) (lf 125906229436549) (lf 6778593349) (lf 16175177937)) (node (lf 92919001325701) (lf 11879686309) (lf 13758931085) (lf 3326211)) (node (lf 86321931657363) (lf 29140480991253) (lf 14832853149) (lf 3506497)) (node (lf 86322065875085) (lf 35738222026805) (lf 62129454227529) (lf 3457393))) (node (node (node (lf 4630683653) (lf 16644636744) (lf 4630683653) (lf 4630683653)) (lf 127005338443943) (lf 6912794631) (lf 1126035161941164210)) (node (lf 918828891648401540) (lf 7449600047) (lf 13893165199) (lf 3408153)) (node (lf 100615985488007) (lf 170428463505458) (lf 1827037) (lf 3162443)) (node (lf 7010483411371519295630) (lf 139100905906333) (lf 132506789159081) (lf 3473791))) (node (node (node (lf 4764803079) (lf 17047683198) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331929608) (lf 114912455614661) (lf 16980599021)) (node (lf 18143082831881) (lf 35737416622097) (lf 16174948553) (lf 3227943)) (node (lf 101715094446217) (lf 101717107974313) (lf 1876069) (lf 3424599)) (node (lf 88521357631633) (lf 69823216672815) (lf 62129722662957) (lf 125354526933016))) (node (node (lf 22541666164741) (lf 8560118009301034107016) (lf 1794253) (lf 17114833145)) (node (lf 14161240211) (lf 8855301943827497287824) (lf 14564270233) (lf 3391797)) (node (lf 120407194837147) (lf 7084382990303170461848) (lf 13208364209916567371814) (lf 3457381)) (node (lf 1351717) (lf 35738356260897) (lf 140203907735783) (lf 12080930868)))) (node (node (node (node (lf 1335429) (lf 13087801408) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 6778560517) (lf 1007667)) (node (lf 110511187435657) (lf 12684992677) (lf 8707854109071898083468) (lf 3514795)) (node (lf 99516339658901) (lf 1387137825643986964) (lf 16980353181) (lf 3227973)) (node (lf 8117288054694580748428) (lf 35738221912093) (lf 13282128667113555558440) (lf 3359091))) (node (node (node (lf 11074084997) (lf 16913301604) (lf 11074084997) (lf 11074084997)) (lf 100617059360903) (lf 127007486173319) (lf 16577781943)) (node (lf 17043571204103) (lf 12819243183) (lf 1712209) (lf 3522841)) (node (lf 18143619751945) (lf 105015777091763) (lf 1810649) (lf 3293515)) (node (lf 8191210140627843072142) (lf 1564735) (lf 9150666052579047833768) (lf 13087408144))) (node (node (lf 13355786375) (lf 101716705222823) (lf 128107668906181) (lf 2089087)) (node (lf 114908697043081) (lf 62126769446957) (lf 6241689621) (lf 3424553)) (node (lf 6789122479188201341064) (lf 136901614297257) (lf 13134568226422340206628) (lf 3178845)) (node (lf 10805829777) (lf 106115691372719) (lf 132507057823949) (lf 139648178307096))) (node (node (lf 40133852274697) (lf 1417379) (lf 1053962173398220994) (lf 2072825)) (node (lf 29138736029715) (lf 3959857203) (lf 1794139) (lf 3359031)) (node (lf 981871590655615122) (lf 4228358203) (lf 9076870068535266394278) (lf 3424615)) (node (lf 55528894308389) (lf 1441187619047702576) (lf 9372026984762366017742) (lf 2031779)))) (node (node (node (node (lf 1597575) (lf 15772155968) (lf 1597575) (lf 1597575)) (lf 56628540153895) (lf 125907840311429) (lf 2023651)) (node (lf 24740957921293) (lf 15906349229) (lf 5302181903) (lf 3211529)) (node (lf 810731505810817156) (lf 103915996881045) (lf 69825364451359) (lf 3293511)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 132506789404873) (lf 3449251))) (node (node (node (lf 13221601413) (lf 139653412798566) (lf 13221601413) (lf 13221601413)) (lf 6715398561535624495238) (lf 44535120453701) (lf 8523833435)) (node (lf 113809185431687) (lf 11745419407) (lf 12396576851988690042896) (lf 3440927)) (node (lf 153933775577096) (lf 105015642742935) (lf 1777825) (lf 3375445)) (node (lf 35736342749213) (lf 35738356211759) (lf 876643) (lf 86871619387416))) (node (node (lf 11208417415) (lf 128104984289445) (lf 8560262138234951729288) (lf 1720444884832075870)) (node (lf 7674638256168252850312) (lf 62126769446929) (lf 22817570836) (lf 3244331)) (node (lf 7969822190145161576584) (lf 136902151184565) (lf 130307766132901) (lf 3211615)) (node (lf 12953329817) (lf 105015642808479) (lf 8855504637150434525356) (lf 13087506460))) (node (node (lf 79791760605864921497911300) (lf 1532067) (lf 7315529805) (lf 2040049)) (node (lf 15944596496389) (lf 12282405043) (lf 14698569883) (lf 3506487)) (node (lf 51129237069845) (lf 12685107355) (lf 9076870067985174806694) (lf 3178857)) (node (lf 88255274378863047984037892) (lf 1441187618913386528) (lf 62129856946225) (lf 98967321215016)))) (node (node (node (node (lf 1089541) (lf 139650862661696) (lf 1089541) (lf 1089541)) (lf 88859811084653856798556166) (lf 5302198343) (lf 2056403)) (node (lf 112710479126669) (lf 3288719399) (lf 14027448519) (lf 3522833)) (node (lf 87421443301511) (lf 846776247694688404) (lf 12913288357382577569822) (lf 3424585)) (node (lf 87421577519247) (lf 139101174472885) (lf 132506789388457) (lf 3359103))) (node (node (node (lf 7231862348606289805445) (lf 2064619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 22542605918217) (lf 12101532530700077023300) (lf 16980599003)) (node (lf 113810124955783) (lf 16040452239) (lf 14027432137) (lf 3195173)) (node (lf 101715094462613) (lf 9076626847213796245654) (lf 6913040483) (lf 3490133)) (node (lf 35736342732817) (lf 69823350956079) (lf 1925347) (lf 100065759117336))) (node (node (lf 1122313) (lf 8560118009301034123428) (lf 745551) (lf 14093884496544365527102)) (node (lf 10403094675) (lf 132503030833321) (lf 2801758) (lf 3457325)) (node (lf 50029859676187) (lf 106115288604825) (lf 1062975421309026468) (lf 3309923)) (node (lf 1351843) (lf 9371810785588751548574) (lf 62129856897071) (lf 98966650126366))) (node (node (lf 110511187370119) (lf 7315267629) (lf 14027432133) (lf 3195139)) (node (lf 3556974613) (lf 12282388627) (lf 6241869853) (lf 3375425)) (node (lf 51131384602653) (lf 12550824091) (lf 57731273498665) (lf 3285391)) (node (lf 125906229469349) (lf 1728707) (lf 13577312605488510795824) (lf 105565196386356))))) (node (node (node (node (node (lf 1161947396767268868) (lf 16644489270) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 6641602578041397330052) (lf 4899512325) (lf 16175177905)) (node (lf 110511187370117) (lf 12685025453) (lf 15906611405) (lf 3350935)) (node (lf 99516071190675) (lf 33538661720085) (lf 139103053766813) (lf 3522881)) (node (lf 121506572230805) (lf 35738222026781) (lf 62129454227497) (lf 3482023))) (node (node (node (lf 4630814725) (lf 16913072200) (lf 4630814725) (lf 4630814725)) (lf 100616656707719) (lf 12027736546106405347334) (lf 16712130791)) (node (lf 918828892453732493) (lf 7449468943) (lf 16040845519) (lf 3424537)) (node (lf 711652314142883974) (lf 170427993702438) (lf 14967054545) (lf 3195211)) (node (lf 8191075032088930599054) (lf 7084401006900703232156) (lf 136904835670185) (lf 3506559))) (node (node (node (lf 4765048839) (lf 17047715966) (lf 4765048839) (lf 4765048839)) (lf 10920940892388331913224) (lf 119310502125765) (lf 16980484317)) (node (lf 82209907429036952849072140) (lf 62126769446959) (lf 14027399313) (lf 3309863)) (node (lf 119307280490633) (lf 101717107974297) (lf 57731139018789) (lf 3473751)) (node (lf 10805829789) (lf 69823216672799) (lf 13429734148749316948012) (lf 131951596797976))) (node (node (lf 40133852209157) (lf 385069) (lf 1695939) (lf 2089213)) (node (lf 7748434236364146507923) (lf 8855301943827363070096) (lf 16711884953) (lf 3473717)) (node (lf 120407060603027) (lf 9150449853405433594024) (lf 13208337187768711561254) (lf 3539301)) (node (lf 29140078370853) (lf 35738356162593) (lf 132507192058063) (lf 12886237248)))) (node (node (node (node (lf 1597573) (lf 109964048269376) (lf 1597573) (lf 1597573)) (lf 30239724216359) (lf 11953940561512800755716) (lf 811059)) (node (lf 110512261177481) (lf 11611185293) (lf 6376005711) (lf 3547567)) (node (lf 99516071190661) (lf 1387141674136010772) (lf 139103053652125) (lf 3260741)) (node (lf 8117414157133615939732) (lf 11658617006051033448476) (lf 136904835916005) (lf 3391859))) (node (node (node (lf 13221568645) (lf 139653278580836) (lf 13221568645) (lf 13221568645)) (lf 127005875364007) (lf 927851487757353094) (lf 16712016089)) (node (lf 25840603766799) (lf 11879702671) (lf 62127843434569) (lf 3195163)) (node (lf 1261025489527668744) (lf 101717107957927) (lf 1810641) (lf 3342667)) (node (lf 8191210140077751713934) (lf 35738356244535) (lf 9150666052578913616040) (lf 125353990062096))) (node (node (lf 10134610055) (lf 128104984289447) (lf 8560262142083443769540) (lf 69827243663455)) (node (lf 6493974569610265067656) (lf 35737416572945) (lf 22817767492) (lf 3457321)) (node (lf 7969714099905612644488) (lf 136901614297241) (lf 13134550210374361710628) (lf 3195229)) (node (lf 10805813401) (lf 140200686117047) (lf 132507057823917) (lf 86871887822876))) (node (node (lf 40134926016521) (lf 1532077) (lf 1679437) (lf 16980582593)) (node (lf 1677893651) (lf 3557187603) (lf 6376104027) (lf 3408183)) (node (lf 981886983818403986) (lf 4094124083) (lf 8781695141208057757862) (lf 3457383)) (node (lf 55528088969221) (lf 1441187619047702560) (lf 9372026984762366017710) (lf 2064419)))) (node (node (node (node (lf 1335443) (lf 131954281152576) (lf 1335443) (lf 1335443)) (lf 56627600613383) (lf 918844288368394372) (lf 2023635)) (node (lf 42333143965709) (lf 15906218125) (lf 7449862223) (lf 3293449)) (node (lf 810733704834072708) (lf 846777897163571364) (lf 8523604047) (lf 3342663)) (node (lf 1302559) (lf 139100906021021) (lf 136904835915977) (lf 3187075))) (node (node (node (lf 11074183301) (lf 2031723) (lf 11074183301) (lf 11074183301)) (lf 8486285992611741450374) (lf 40136939708425) (lf 8523833403)) (node (lf 96217938927759) (lf 16040452263) (lf 14027448521) (lf 3522847)) (node (lf 1261025489527668744) (lf 7010591510958326464662) (lf 1712289) (lf 3391829)) (node (lf 35736342749209) (lf 35738356211743) (lf 1007723) (lf 10939990040))) (node (node (lf 13355901063) (lf 128104447385737) (lf 8560262142083443769480) (lf 1720444884832075838)) (node (lf 7674638256168252833928) (lf 97318524493969) (lf 186923151294484) (lf 3260715)) (node (lf 7969822190145161560200) (lf 101716973658265) (lf 1062977070778040516) (lf 3277151)) (node (lf 303139) (lf 140200551833775) (lf 9298240007368015970476) (lf 16644276252))) (node (node (lf 84122371432583) (lf 1053944579064430754) (lf 6241755205) (lf 2040001)) (node (lf 29139004497941) (lf 12550840499) (lf 16846119067) (lf 3522871)) (node (lf 51131384569883) (lf 16845873339) (lf 1908841) (lf 3178861)) (node (lf 99517413531813) (lf 12953575613) (lf 62129856913457) (lf 105564391079976)))) (node (node (node (node (lf 2483101701) (lf 2031811) (lf 2483101701) (lf 2483101701)) (lf 88859811120685952352403462) (lf 6912811079) (lf 2056371)) (node (lf 95118293049477) (lf 4228259887) (lf 16040730831) (lf 3391763)) (node (lf 100615985504407) (lf 846777897163456660) (lf 14967070879) (lf 3457353)) (node (lf 122606218076311) (lf 103915996946589) (lf 136904835899593) (lf 3383707))) (node (node (node (lf 1105927) (lf 16644964464) (lf 1105927) (lf 1105927)) (lf 10920688686960707141640) (lf 12101532526851584983048) (lf 16980598971)) (node (lf 113811198828687) (lf 8781505959783715618958) (lf 114912724066449) (lf 3309861)) (node (lf 119307280507029) (lf 9076653869361651826838) (lf 13060772241828668530722) (lf 3539285)) (node (lf 35736342700049) (lf 69823350956063) (lf 2056427) (lf 105563317338136))) (node (node (lf 22541666164743) (lf 8560081976655523119240) (lf 1486246157188972620) (lf 17114718399)) (node (lf 14161191059) (lf 132504104607913) (lf 2801734) (lf 3359023)) (node (lf 10404369013426501156891) (lf 136902151184553) (lf 1062977070777794724) (lf 3342691)) (node (lf 1368227) (lf 9371810785588751483038) (lf 69826572574799) (lf 105563719991326))) (node (node (lf 110512261111943) (lf 4094009381) (lf 14027432077) (lf 3227907)) (node (lf 1946329093) (lf 1482805) (lf 6241755165) (lf 3408193)) (node (lf 51131384569877) (lf 16845856923) (lf 62129454243913) (lf 3375473)) (node (lf 125905424130181) (lf 1859779) (lf 13577312605488242360368) (lf 16644472884))))) (node (node (node (node (node (lf 1106053) (lf 16912924726) (lf 1106053) (lf 1106053)) (lf 8412490009117514285188) (lf 55530236715013) (lf 16174948529)) (node (lf 110512261111941) (lf 11879686285) (lf 14832738445) (lf 3416479)) (node (lf 99516339626131) (lf 1387141674136125476) (lf 16980353229) (lf 3547567)) (node (lf 103914386137229) (lf 35738221977645) (lf 57731139051561) (lf 3506545))) (node (node (node (lf 9463472261) (lf 139651399532616) (lf 9463472261) (lf 9463472261)) (lf 127005875314855) (lf 127007486189767) (lf 16712130743)) (node (lf 918828892453707908) (lf 91277957943850287122137102) (lf 16040714383) (lf 3473689)) (node (lf 819742003734659206) (lf 170428463505446) (lf 1827033) (lf 3244363)) (node (lf 8191210140627843104918) (lf 9298023808194401697964) (lf 9150666052579048063176) (lf 3539327))) (node (node (lf 10134560903) (lf 97318121824421) (lf 110514274869385) (lf 16980484285)) (node (lf 79724190736521) (lf 35737416605737) (lf 14698569875) (lf 3375401)) (node (lf 119309428007061) (lf 136901614297269) (lf 59930162274341) (lf 3490135)) (node (lf 88521357598865) (lf 69823216607263) (lf 13429720636300764741676) (lf 16644243480))) (node (node (lf 40134925950981) (lf 10994736881380318609442) (lf 1794255) (lf 2089209)) (node (lf 1220629) (lf 1466419) (lf 136903761928345) (lf 3506485)) (node (lf 120409073885339) (lf 9150449853405433495704) (lf 13208364209916567142438) (lf 3359079)) (node (lf 55528357437477) (lf 35738221944865) (lf 140203773452495) (lf 15436374118)))) (node (node (node (node (lf 1204359) (lf 125357211287616) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 125907840344261) (lf 203417839222834)) (node (lf 110512261243017) (lf 15906218149) (lf 6375989319) (lf 3383707)) (node (lf 99516339626117) (lf 103916265447589) (lf 1826911) (lf 3162439)) (node (lf 8117414157133615939724) (lf 106115557187765) (lf 128108608659657) (lf 3539315))) (node (node (node (lf 10000375941) (lf 16644882534) (lf 10000375941) (lf 10000375941)) (lf 127005338427527) (lf 1035941177349128326) (lf 1121531562716496056)) (node (lf 9961593097067841052678) (lf 16040468655) (lf 62127843418185) (lf 3440925)) (node (lf 153933775577108) (lf 105015777091751) (lf 1810593) (lf 3359055)) (node (lf 1318945) (lf 35738356244511) (lf 893035) (lf 16644177936))) (node (node (lf 11208351879) (lf 101716168335497) (lf 7969930299079227113608) (lf 69827243532351)) (node (lf 7674566190327676371080) (lf 62126769446953) (lf 186923151294484) (lf 3522857)) (node (lf 7969822190145161576596) (lf 106115288703145) (lf 13134568224772871192612) (lf 3277149)) (node (lf 10805813393) (lf 105015911309471) (lf 139104127590605) (lf 10940022812))) (node (node (lf 40134926082057) (lf 1433763) (lf 5436448837) (lf 2072817)) (node (lf 1946329107) (lf 3959873587) (lf 6241869851) (lf 3424567)) (node (lf 981886983952621714) (lf 8254906427) (lf 9076843046387410583718) (lf 3506535)) (node (lf 55528894341157) (lf 11806208975238779502624) (lf 9372026984762365821102) (lf 2064547)))) (node (node (node (node (lf 1597587) (lf 16644571200) (lf 1597587) (lf 1597587)) (lf 56628540203047) (lf 1026932878448541828) (lf 2023603)) (node (lf 86321394720901) (lf 8707709976289488437388) (lf 7449731087) (lf 3326217)) (node (lf 87421443301523) (lf 846777897163571348) (lf 8523603999) (lf 3375433)) (node (lf 10551960982613844549658) (lf 106115557138605) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 13221666949) (lf 2031851) (lf 13221666949) (lf 13221666949)) (lf 8486322024707295297670) (lf 44535120453641) (lf 8255135803)) (node (lf 113810124972175) (lf 12819226767) (lf 114912858284177) (lf 3178785)) (node (lf 88520954929301) (lf 9076653869361651925158) (lf 999920078052524192) (lf 3424597)) (node (lf 35736342749201) (lf 69823350956087) (lf 1941739) (lf 92369177608216))) (node (node (lf 13356032135) (lf 128105521160329) (lf 8560262142083443753096) (lf 1720444884831944766)) (node (lf 1234013787435204627) (lf 132503030849705) (lf 22952001606) (lf 3309867)) (node (lf 17044376608787) (lf 136901614280873) (lf 1062977070778040484) (lf 3318163)) (node (lf 319523) (lf 140200551833759) (lf 1957999) (lf 16912711708))) (node (node (lf 110510650499207) (lf 1417261) (lf 7315497029) (lf 3162371)) (node (lf 1946361877) (lf 12148170899) (lf 9224371956933029675162) (lf 3277117)) (node (lf 33537319477269) (lf 12819325083) (lf 62129454243941) (lf 3309933)) (node (lf 125905692598437) (lf 1614019) (lf 13577312605488510992464) (lf 16644374568)))) (node (node (node (node (lf 4630585349) (lf 2064579) (lf 4630585349) (lf 4630585349)) (lf 100617059377319) (lf 4899528711) (lf 1859763)) (node (lf 112710479093893) (lf 7449485359) (lf 14027448463) (lf 3522835)) (node (lf 100615582834823) (lf 1499191) (lf 14966972575) (lf 3490121)) (node (lf 122606218076303) (lf 139100905971885) (lf 136904835899561) (lf 3408255))) (node (node (node (lf 1006706695) (lf 16913399920) (lf 1006706695) (lf 1006706695)) (lf 10920940892388331929636) (lf 12101532530700077023240) (lf 17114816699)) (node (lf 927837190414786694) (lf 1450033) (lf 16174948557) (lf 3326245)) (node (lf 101715094462601) (lf 9076653868811560468630) (lf 15504023779) (lf 3359063)) (node (lf 10625473221738958618640) (lf 69823216705591) (lf 1941613) (lf 13087473688))) (node (node (lf 40133852209159) (lf 8560118005452542083208) (lf 1695949) (lf 140204578824383)) (node (lf 10403111059) (lf 8855301943827497320616) (lf 22952001606) (lf 3457327)) (node (lf 87421711769747) (lf 136902151184537) (lf 1892455) (lf 3375461)) (node (lf 1466531) (lf 9371810785588483047582) (lf 69826572574767) (lf 16644292638))) (node (node (lf 84122371432581) (lf 7315365933) (lf 14832738501) (lf 3252619)) (node (lf 3557007381) (lf 33538661834789) (lf 1567303803656044572) (lf 3440961)) (node (lf 51131384569869) (lf 9224227824150620029082) (lf 62129454243881) (lf 3408241)) (node (lf 125906229502117) (lf 1613893) (lf 13577312604388730732592) (lf 16912908340))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211e0d983b507d9 0xcd619a86170679 0xc7219ec2f30671 0x12a2424c10f03f2) (w 0x5bc28f81ab00aa 0x212e13882ab055e 0x1d82426c59908a1 0x213e3bf87618f32)) (q (w 0xc22428c4830145 0x2156174885381f6 0x1c5c42bc79d0e7d 0x216e3ce86ea90b3) (w 0x4bc191885d8d42 0x15aa42fc0fb05d2 0x1952430c6170c3e 0x215c35048638bb2))) (q (q (w 0xc8a433c4db10cb 0x1e8437986570c16 0x1d0c3a386890d16 0x147c28e846a8d13) (w 0x21a617483228d17 0x136a435c79d0f35 0x21b628b86898d12 0x1fd640b83610fe9)) (q (w 0x21be33586751031 0x1582438c1c902a5 0x138c41148738a76 0x13843e0487589ca) (w 0x1ffa3e0c8750f8e 0x1cca43bc7fd0cd6 0x1bf243cc73f0f3a 0xd7c3fa487b8f32)))) (q (q (q (w 0x21f41ad87f690fb 0x21e4269435b8fea 0x1e2c30747f589ae 0xd643fb478b8d1e) (w 0x1e143a2487d86aa 0x216c370487f8eda 0x220e3cc87349103 0x1f1a43dc87b0dc5)) (q (w 0xd6c3db87bd06ba 0x1abc3c9873686b7 0x1ff20c0c18109aa 0x135643e87f306c2) (w 0x1bea357c3b70cad 0x1e5c35647378f3a 0x1ede42d86fa8d5b 0xc5a3f9c1f504e9))) (q (q (w 0x7040d248858c2e 0x22262448648910f 0xc2a445c6eb0641 0x19a440c488d85d2) (w 0x205632c85d9102a 0x1d9c447c79d0ef9 0x224e3cc877e9123 0x117436b87570e55)) (q (w 0xbdc18b489584ce 0x124e24984d6912f 0x1b6244cc5a50c5d 0xce236cc2670d0a) (w 0x89419a489b8c52 0x227e306854c913b 0x532450c3ab07e1 0x11ec22a48a38382))))) (q (q (q (q (w 0xa0c13a447b88a6 0x229e3cc86e2914b 0x20763f5881d0031 0x22a61a483611009) (w 0x22ae39d87590dcd 0x22be26988ad8616 0x1e1439c48b185d2 0x153426988b38ec6)) (q (w 0x22de1d08316916b 0x9d245cc21f0669 0x1cdc3cd43d187a2 0x22f643d83f29177) (w 0x97a39dc7590e75 0x1d9a45fc1db03ba 0x188419d48c18f3a 0x18a419d46158c2a))) (q (q (w 0x1b5e36b82668c43 0x982447c88f0f35 0x13da461c5990452 0x22da0b2c4c702ca) (w 0x46400c44f785e6 0xb7413048b7823e 0x22dc40442dd8b46 0x22f418648099042)) (q (w 0x53245bc1eb059e 0xedc19048bd8116 0x231e3cc86c8918b 0xc1c11f88c98dc6) (w 0x232e0f582cf0b0a 0x1bfa466c10902a9 0x1752365c6cb0f26 0x1e4c3a148cf8902)))) (q (q (q (w 0x135c469c7a111a3 0x235e1de83f091ab 0x1bba46cc7930e35 0x19f2377c7a10f26) (w 0x236e00286d30f22 0x15542ac828f0ba9 0xa24147826291bb 0xe7c13a48df8baa)) (q (w 0x1fcc18c48e18726 0x238e3c887268fe7 0x1c62472c2f30631 0x155238cc7350f32) (w 0x173c2ab48e78b9e 0x23ae174832091d3 0xe561ca83a304e9 0x6ac0d2837707b1))) (q (q (w 0x1a0e342868291db 0x233a072c2f701c9 0x98c2ac82890c0a 0x18161ab81fb0aae) (w 0x1a1634387350999 0xc5c1e7828b04e9 0x1a1e179833d0632 0x1d1a467c2f90c45)) (q (w 0x23c637988ef8eb2 0x63244bc107112d 0x7ac11f48f381c6 0x9d247bc58511eb) (w 0x43c27b48f985f2 0x23f61db88ea91f7 0x203640784031019 0x203e184887b07d9)))))) (q (q (q (q (q (w 0xc9247fc63f04e9 0x1d6438f490191e2 0x1aae34686aa8e3f 0x12481c4030999) (w 0x222a33ec67f0cfa 0x231c39a467f8d1e 0x222e0b081a68d1f 0x77411688f90671)) (q (w 0x24161798314918f 0x1b3a483c3790c45 0x1a3437a46cf8d1a 0x9d2484c3210deb) (w 0x3ec446490b8446 0x1ba634686e8911b 0x239246dc8db04cd 0x1b4c133490d868e))) (q (q (w 0x243e30683208da7 0x9d2393c72708b9 0xe4413a438f871e 0x204c3e88391873a) (w 0x18741ba87f29223 0x1e143c147f38b7a 0x100c2c1843a8f07 0x245630e831a9227)) (q (w 0x1b8e37187990d45 0x1e2247bc2cf11ed 0x1a3638285ff0d1a 0xc5a48bc035062d) (w 0x3ec18549198516 0x1c763c2871c9237 0x1aba48ec71909a5 0x25c0c9491f8c16)))) (q (q (q (w 0x248e1a389049243 0xcf2492c6ff07e1 0x17442ab4927868e 0x15641ff84d29253) (w 0x24b630586569257 0x12497c8830d45 0x1b8233bc6790cee 0x1e14366467990ae)) (q (w 0x1372498c6a70d9b 0x1372499c12f10ca 0x1ba448d49359202 0x16f62de88fe926f) (w 0x134447fc92f025d 0x24ee0b1846a9273 0x1bfc352c7930d49 0x194a49fc12f127b))) (q (q (w 0x1cdc39f49418c16 0x250e49e81328e6f 0x244a4a2c15f0319 0x1e7436349138e2e) (w 0x21b2375c6eb128f 0x58c0c64949878a 0x253606d81a49297 0xdee1be837b0c45)) (q (w 0x5521b9c373074d 0x139c1b0837d811e 0x253e16983ee874f 0xca4478c8f109b9) (w 0x254e1ac862e92a3 0xea21c7c397071d 0x223c2fc49558516 0x2206440830892af))))) (q (q (q (q (w 0x6ac0d384a31275 0x254a345c3f90d16 0x16fc2fc493b89ca 0x24fe49f83f292b3) (w 0x195a4adc79d0ebd 0xce24aec517077a 0x152a4afc34d023a 0x90a4b0c30b0c1a)) (q (w 0x196a4b1c58900de 0x49232dc5610c12 0x10fa4b2c0150022 0x2d406949678962) (w 0x25ae2ec865292d3 0x56e0ac815b1129 0x17f23cdc95b0f35 0x1e4c3d0488f911e))) (q (q (w 0x163429f856e92db 0x1c092496f8c4a 0x1c6422049718012 0xbcc48b89228e33) (w 0x25ce20184d2922f 0x25d626d887909a1 0xe3e1cd883b071d 0x134a4bbc6ab0259)) (q (w 0x1674317480d901a 0x238440c497989c2 0x25f643f84dc92f7 0x15c19d497f8ace) (w 0x12842f7498180aa 0x17e444885609307 0x261642c843c9123 0x18ba4c3c53f0ad5)))) (q (q (q (w 0x1e024c4c4e10b2a 0x1dac2fc87818f26 0x26363be85fc9317 0x54a4c5c98b0ac5) (w 0x21e426e498f8092 0xc624c8c41d09a2 0x264e08681550056 0x15924cac84f0bf1)) (q (w 0x1d1c30687590ede 0x265e30485608e8f 0x1d1e26e874712a1 0x25460d1851d02d9) (w 0x15224ccc4370bf9 0x25b43b548b39166 0x1db63c2876c92db 0x23323b3c9470ecd))) (q (q (w 0x2b446d4947810a 0x6640ac81570156 0x1f82055c1b1032e 0x1d8a056c8450a2e) (w 0xa40a741598f0a 0x163431741b182a6 0xdc44aa47638c4a 0x1c6a4aac319062e)) (q (w 0x11042ff871b8f02 0xaf23c0c06d0962 0x8b419b499b816a 0x267e0b0837e933b) (w 0xcda4d0c8d309b5 0x6324d1c629079a 0x1d9c2b349a582c2 0x26a614680d4934f))))))) (q (q (q (q (q (q (w 0x13742a6895b0e7d 0x256e29d841d0806 0x15ba452c2ab1149 0x1d0426b49ab8096) (w 0x187c18a49ad8a1e 0x26c630f8318935f 0x1102341c6830009 0x8c419d49b380da)) (q (w 0x26de3bf85f6936b 0x6aa4dcc41d0e8d 0x2c406949bb816a 0x26fe1b883dc937b) (w 0xc621e8c3d507a1 0x5cc0cb49c18406 0x1ccc35984d3099a 0x1cfc3a1879d0f26))) (q (q (w 0xcda0b9c40309b6 0xac419d46b3856a 0x1962158c2f3067a 0x17641f7873f9176) (w 0x18f415882748e87 0x1c6c21f49c38c22 0x271625885d90bfa 0x26724e3c53b0ac5)) (q (w 0x18ac19e49c98c56 0xcf415889be9397 0x1cd64498734937f 0x10f2449c9190631) (w 0xef43a14919923a 0xeac19a491d8a2e 0x19bc42049cd8416 0x27461ba8622939f)))) (q (q (q (w 0x6aa382c7070e09 0x274e1e983350566 0xf4419e49d58392 0x107429d856493af) (w 0x276e318864893b3 0x26fa4eec9a112b9 0xbcc18b82b10d0e 0x26fe31489d68d0f)) (q (w 0xf361e686290679 0x25fa4ebc0b70951 0x20fa4bfc5d9083a 0x3324efc7b105a2) (w 0x188a4f0c049009e 0x204c4bd49e381ba 0x25ee02983369027 0x1daa4f2c96d0cb1))) (q (q (w 0x103c2aa476b8f26 0x175c2b945cb8b96 0x279e20e84d68f27 0x1ad24b3c06d12cd) (w 0x106422746b58e0e 0x238c38549e989ba 0x20aa471c40d08ba 0x49a4f5c8250806)) (q (w 0x81a4f6c2f305ee 0x21424f7c031051a 0x76c4f748518066 0x17ae2dc85ea93df) (w 0x17b2217c3f9085d 0xff42a045ed8b72 0x10b61fc842c8a83 0x105a264c3fb0991))))) (q (q (q (q (w 0xfdc20a441787ee 0x8ce0ee8232882b 0x8d211bc1dd046d 0x16e42f7423583ba) (w 0x174e2db85d28bdf 0x81a2eac5b70ba9 0x76c102420783b6 0x8260ed8208840b)) (q (w 0xf32493c627124d 0x76c45243cd8682 0x16e62dc8982914b 0x17122e3c5af0b8d) (w 0x75c10c45c58b5e 0x8760eb821c8433 0x14f20ebc1d70435 0x7540f9421b8b66))) (q (q (w 0x7ce03e88c283ab 0x244229ec7f11011 0xd1c48b48098fca 0x2446313895e9187) (w 0x276248bc6251311 0x18ac463495f8af2 0x16de2db88de918f 0x124a345c1c50d15)) (q (w 0xb443c044938a2a 0x1e062be897e85a3 0x2712156c2ad1095 0x1a04002484b8afa) (w 0x1633d80048d03 0x35a33dc69d01ad 0x1b4413340d78d3e 0x99e36a82668d3b)))) (q (q (q (w 0xa9a140c6db0501 0x1b7c153469f8dba 0x1b46391845c854f 0x117236ac72508b9) (w 0x1cac22e46db8e52 0x1176396845c8dbb 0x86a24cc72f0931 0x1d6c10d46df8eba)) (q (w 0x1c8e3c6860e8437 0x1ac2307c78f0c1d 0x1e7434f46b18f3a 0x12663ce84988d3f) (w 0x1c8a33dc7990cf5 0x1e1414047238f32 0xa9e3c282a68503 0x1a6a354c7590d51))) (q (q (w 0x1c1c06b469b8e0e 0x1c1e3ca870e81af 0x1b4234ec7950d39 0x1e5c35d46d18f2a) (w 0x1c3e3cb874c8d77 0x1b52002c7970009 0x1e4436146d58f2e 0x1c2e3c8870a8d87)) (q (w 0x1c32388c7910e21 0x1dec133470d8ef6 0x1b6e3bd86da84cf 0x1ae234ac7570d29) (w 0x1d5c38946b98eae 0x1c963ab87308e27 0x1a02394c7570ea1 0x1d5c36e46818eae)))))) (q (q (q (q (q (w 0x1afe37c86be8dbb 0x6234bc6f90d2d 0xfec00c446588ca 0xfde1fb801887f7) (w 0x621fcc3f90031 0x118400c43fd87fa 0x11a6234801888c3 0x6237cc80b0031)) (q (w 0x208400c472b903e 0x1cbe3df80188e5b 0x62398c7ab0031 0x5c23540198fa6) (w 0x36006846a802f 0x1502009c01308d5 0x7841fe446b83c2 0x15060ec86de87fb))) (q (q (w 0x1be20ecc1d90435 0x1fbc395421b8fca 0x1be63f8872c8dbf 0x1cc2395c7b50e5d) (w 0x1f3c00c472d8f52 0x1cbe46383348033 0xab2168c58905a1 0x167c30242ad801e)) (q (w 0x1cc62bc895a8c0b 0x86a3a6c1eb12c1 0x15423a8c11f0232 0x227c183475783d6) (w 0xe243eb475983d6 0xbb417588da8eb7 0xc3418481e90ebb 0x224c01582068ef7)))) (q (q (q (w 0x1d843ac47858632 0x5c40e4759914e 0x1e3641b800d0026 0x1e3e08f81191039) (w 0x89c3c8c62b0add 0x1e5e37a83228f2b 0xc5a3ccc955066d 0x187431f88930752)) (q (w 0x1e761e8889a8c7f 0x1ea626185a308a9 0x16bc13d84771129 0x209a3d5c54b0a9a) (w 0xc623dfc82d0806 0xfea3e9c2f303f2 0x21a230ac615044a 0xed4174880b9102))) (q (q (w 0x15cc2eb8654903f 0x332410c6190c62 0xc52440c2ab056e 0x27bc0c9489b806a) (w 0x231e44184d2913f 0x236e107821511b5 0x158a46fc20b047d 0x256e29d85d90426)) (q (w 0x17e24b0c213138d 0x171a4bfc5af0b62 0xc8a3bbc6dd0eee 0x1614414498385e2) (w 0xe3413386f69313 0x3a6074868084cf 0xc821c6c5470bfd 0x100c22046f78c16))))) (q (q (q (q (w 0x20406a49c580de 0x1dc4de49d9812e 0x14ec2ec8560937b 0x3425b80d493e3) (w 0x195a4f9c0970102 0x78c48243c18782 0x27644de881c93eb 0xa7414f8654937b)) (q (w 0xc6c1798366853b 0x1dd42e249f7863a 0x17124fcc5af0da2 0xd0418b49fb84f6) (w 0xf4c4cd49fd85e6 0xa7c14d89c69337 0xe6c1cc87d6853f 0x27f61cd89fc93ff))) (q (q (w 0x28061a0839b1209 0x280e23a84790aa1 0x281639380ed0cf9 0xfda503c4790a91) (w 0x1bc09a4a098072 0x2836116833e9417 0x283e0f680630489 0x284609a89310489)) (q (w 0x195a44fc89f13ed 0x76c5044a138756 0x11be23786849413 0xc5a50ac6350ca9) (w 0x26f250bc32305ce 0x1b2c12149bd8386 0xfb250cc3f10d97 0x4d250dc6a50dfe)))) (q (q (q (w 0x1cfc1f8493d927a 0x1434282878c8e7f 0x287e31e8648943b 0x216c435891f0645) (w 0x25842488564923f 0x2886109853b0af6 0xd1c48288c3040d 0x289649e83f09447)) (q (w 0xc9a513c6f50ee1 0x1b1a42ec13310ba 0x175c32c467f8cfe 0x24c40994a2990d6) (w 0x77c0ed83149263 0x1f3e3e783991457 0x1bec516c85b0645 0x11ec20b8452945f))) (q (q (w 0x247e1db891e88f7 0x15bc2b482b50465 0x249635289249463 0x1132235c5bb08d5) (w 0x11322ddc455005a 0x84c50c4a33882e 0x226e44d83169433 0x267251ac417089d)) (q (w 0x106422a499d87a6 0x28e624e85ee946f 0xcda51dc1e30631 0x3842644a3d843e) (w 0x29060858316947f 0x69c0d282b7017d 0x2916233851d1487 0xf7a523c7230f3d)))))))) (q (q (q (q (q (q (q (w 0x29a1edc3db04e2 0xa1c01784870312 0x5520c4c0cf01a6 0x5521efc085021a) (w 0x18ac4da4a498f0a 0x212e20e884a9497 0x5524d5c0491355 0x46c0a94a4d80fe)) (q (w 0x1962527c075038e 0x14fc4d54a518bb2 0x53c023815494a7 0x19dc384840c94ab) (w 0xc6444982068e13 0x29662e8864894af 0x1a1252dc85709b5 0x14fc2aa46858806))) (q (q (w 0xae43594a5d8b1a 0x297e118896e8d67 0xbcc313897b124d 0x106c249849892f7) (w 0x1582249c8570bba 0x298626c849990fe 0x22d2531c87f0ac9 0x14ec2bc8a658806)) (q (w 0x29a6035884a94cf 0x8d2535c85709b9 0x1c5c21f4a6d8552 0xcd402781aa887f) (w 0x5d60ba8196809f 0x134a537c96d0ca9 0x43c4e048b39166 0x29ce16985fc94e3)))) (q (q (q (w 0x29d629d85770a95 0x188a53bc4ed09a1 0x20c4664a798a7e 0x29ee07b8932919b) (w 0x6aa53ec8ab0611 0x80c18d4a7f8576 0x2a0e21385689503 0xc72542c0bd0355)) (q (w 0x14da543c35503f6 0x7240b54a898956 0x12d429b416b839a 0x2a3613480a69517) (w 0xc22547c49f0355 0xa3c1024a9181fe 0x28ce2dd8a329527 0x226254ac7970e91))) (q (q (w 0x9c0a6489986c2 0x22f254bc1090326 0x1b8418448bd838e 0xd4c18b4a998f16) (w 0x71c044814a86a7 0x2a6e0e4814e838f 0xfc2540c10f1501 0x13e429b4a9d859a)) (q (w 0x216426e4a9f8956 0x46c0d54859887a 0x22620b5c00f02d6 0x14fc2ac489989ce) (w 0x2a8e28f85369543 0xc8a53eca7d09a5 0x1752552c2e9076e 0x165c3174aa78526))))) (q (q (q (q (w 0x2aae16785fc9553 0x4c2556c08f0f09 0x1ec0a6492f925e 0x2ac61a6862e955f) (w 0xcea559c2f30675 0x2a4c2aa4ab585f6 0x130c22b4a938ab2 0x2ade113825e8987)) (q (w 0x2ae608f807b02a5 0x1b12450c8a1067d 0xc0c39146958d2a 0x2aee113833a8607) (w 0x139c313859d1561 0x15ac250842c957b 0x41418c4abf8ade 0x23c0a94ac183f6))) (q (q (w 0x2ab40a84ac389c6 0x2b16361821c955b 0xc5a563c28d0409 0x7ec4724ac98686) (w 0xabc2f748e58686 0x7ec17a83149597 0x2b3e3158336959b 0x812467c62b119d)) (q (w 0x14fc3ca4ad18072 0x275e25b89d695a7 0x287e13a8395143d 0x2b5607881010d05) (w 0x9d24a6c0d91299 0xf4c1e788e114b2 0x5b61bb816c94b3 0xdde25a84bb0025)))) (q (q (q (w 0x96256bc37104e9 0x962013c031004e 0xc2256cc0350052 0x46c451475d8eba) (w 0x5b60b681a49147 0x278a569c59115a5 0x286c09749e386f2 0x2b6e14282589437)) (q (w 0x28f256ec28515b1 0xb345124adf8796 0x100c2a64a2580d2 0xd0c08687d295c3) (w 0x7e4014825e95c7 0x2b9602d81308053 0x261a573c51709b5 0x1a409a4987845a))) (q (q (w 0x240648084da95d3 0x158a575c1ff1251 0x120420a49e593ca 0x71a577c02d15db) (w 0x1e40a54af186aa 0xd2c3174af3823e 0xa542e94af58c4e 0x138c1be4af78912)) (q (w 0x1fb433587e886fb 0x1fb63138ab08fd3 0x5324b4c2d512d1 0x18ac4c34ab1811e) (w 0x2be617c899e930f 0x55257dc8ab09a1 0x13144ec4afd8106 0x25ee1a3897a95ff)))))) (q (q (q (q (q (w 0x2672580c3430fa5 0x189453c499d8c56 0x2b061aa8ac094f3 0x256a579c34915e5) (w 0x15dc4f8495b8afe 0x18fe31c863e93e3 0x2712156c4670559 0x16bc3bb49c58b0e)) (q (w 0x28960de8a248eef 0x124a410c6111041 0x9a417244938a2a 0x184c2b842e385c6) (w 0xbdc56042e58ada 0x15c62bd89608adb 0x124a237c47108dd 0xdc23d4493895a))) (q (q (w 0x2343d7496188a6 0x1f440e4ac18fee 0x3cc0744b038fee 0xc0c26940e98fd2) (w 0xc0e57b819281e7 0x84c17486f50649 0xa8c33f823e95ef 0x15c4109857b053e)) (q (w 0xa8e42d8324853f 0x19fe10982e90d8e 0x152c23b85f313f5 0x8fc57b87650a9a) (w 0x15ec34e87750cfe 0xba414f853b0426 0x1fa42b885b103d6 0x16c631b860e853f)))) (q (q (q (w 0xa7c2d8847713f1 0x15342a585f304f6 0x15c45108af70eca 0x14ec109857b047e) (w 0x17ce2a0878a8b63 0x133231bc1f10615 0x1c66201867f8e32 0x4ba384c7e90e11)) (q (w 0x177c36b486790ce 0xbb417586530d02 0x170c2a3830b0c16 0x4343a845478fd2) (w 0x243e487856293f3 0x14ec2b0c41d0ac1 0x18e4314862293f7 0x2bde20f84dc9443))) (q (q (w 0x2902582c0410431 0x1c08a4a4186aa 0x1d4c28d4b07801e 0x107426e46d58daa) (w 0x2c262e085488ea7 0x2932178c2f10649 0x142c3244a4d821a 0xa6c15085fc9617)) (q (w 0x2c363b0874c8543 0x17dc2fe827b0eed 0x2b261798ac884f7 0xedc1748a2f07d5) (w 0xadc1488ad6945f 0x69c443818b031a 0x223e4478658856f 0x152c23b85c31129))))) (q (q (q (q (w 0x28d223bc7e90a9a 0x194a56bc00700ee 0x692329c6330a22 0x1c542124b0f8396) (w 0x144428a88948e2b 0xbac4294b118fd2 0x2c4e0da813290a7 0x56a055c7e90155)) (q (w 0x1fa43bd415b8fd2 0x236e3f488da8ef7 0x19da3d5c7e90f55 0x1fa400246778fd2) (w 0x1a0e3f48682800b 0x1a0233ec7e90cf9 0x1fa436b46818fd2 0x1b663f486d88daf))) (q (q (w 0x1a72369c7e90da5 0x1fa444a469d8fd2 0x99e3f48266912b 0x1d72502c7e91409) (w 0x1fa456a475d8fd2 0x1e411282608fd3 0x200e312880295ab 0x2c5608181091039)) (q (w 0x2c5e34086c503ad 0x203a58cc8610675 0x16442b54b1b81f6 0x98a58ec53f044e) (w 0x27c258fc5a5011e 0x5bc0c84b21883a 0x2c8e00480350062 0x1cc348c6770d21)))) (q (q (q (w 0x75434086bc964b 0x1b4c36182188d7b 0x2c9e28a86588433 0x1e3c40e807902a5) (w 0x14ec5324b29919a 0x2cb607b88669657 0x158a597c68308b9 0x1bd446083250c1a)) (q (w 0x984015825a9663 0x185c2cc856a9667 0xa4c0c94b358c3e 0x7744854b37852a) (w 0xc2401086bc9217 0x1fa42a04021860e 0x219a35ec41d083e 0x9c41d24b39836a))) (q (q (w 0xd0c4824b3b84d2 0x1e7410f88f8967b 0xd144e048f9866a 0xf4433049c1821a) (w 0xc8c3db88468cc3 0xe2454847b7876a 0x2a462008b2e908f 0x2c7255dc62b1575)) (q (w 0x12c2164b3f8c56 0x1c9c38884249683 0x54c06c81548e23 0x2d1610988ea9687) (w 0x4c25a3c0fb0261 0x18342b04b498d56 0xefc13f829e9697 0x229c1748b45060e))))))) (q (q (q (q (q (q (w 0x152c36388c110b6 0x14ec0f586c90ec2 0x2504184429f8af6 0x2d36022867c9283) (w 0xb92464c8c90489 0x1a0c38a4b4f8832 0x136620c84d88e2b 0x155241dc66b1075)) (q (w 0x52a568c55715a2 0x45c0a74b518212 0x14c4c74b53820a 0x2d561738314931f) (w 0x21c25abc4e10859 0x2d6604784e3023a 0x2d6e1a4811d0669 0x152a10cc5c30431))) (q (q (w 0xfaa5aec27d04fe 0x4741ee487b90f6 0x2d86045845496bf 0x2d8e17582ed11b5) (w 0x1c25b2c1e90489 0x108c26e46918d22 0x2da630b831496cf 0x8fa5b5c06f0489)) (q (w 0xef41f54b6d91b6 0x934123855c96df 0x93620a855a848f 0x1d9e47a8767138d) (w 0xc3247ac1e304c5 0x170444a4b7183c6 0xfca5bac5c316e7 0x23544b5493d927a)))) (q (q (q (w 0x2de60f5830696ef 0xfaa50cc3b71431 0x3ec4b94b7b9176 0x2dfe0f1855a96fb) (w 0x3ec5c0c403118d 0x79c16382449707 0x7b4205854c858f 0x2e1e1d88a14970b)) (q (w 0x11be2e0846f0bfd 0x14da5c4c06f0881 0x84433e4b8b898a 0x10c26e4b8d8da6) (w 0x2e4623885fe971f 0x2e4e1dd83b10dad 0x265e2ec899710c5 0x20da4a2c1031289))) (q (q (w 0x82c19348379076 0x2e563c2814a9077 0x25ac5cbc6090ac5 0x20c5a84b998bb2) (w 0x2e6e016841496a3 0x13fa5cec2110d01 0x1b5a5cfc6d10e96 0x1141214ba183ce)) (q (w 0x17f25d1c4250086 0xfaa24ac495091a 0x116c27f417782ee 0x2e9e5c98b26974b) (w 0xe8458585530635 0x102450384cc8aa7 0x2ea60de8072940f 0x2eae22e869700e5))))) (q (q (q (q (w 0x227e1d0850b113d 0x27f450080350221 0x2eb602282409403 0x19525d7c2110e29) (w 0x60c0674bb1876e 0x238a5d9c0b1034a 0x4c4247801f086a 0x11d426d8a7709ba)) (q (w 0x4c221ac4d109a6 0xc3253bc0f900c6 0x2ea25dac38703de 0xd1427b4ba98086) (w 0xd143104bb78216 0x101420d8b2e8c43 0x2eee27188bc9773 0x2ef6210820f1129))) (q (q (w 0x27365cc89cd14a1 0x15ba4e1c8371385 0x284c19c4bbf8462 0x9d2509c6110c62) (w 0xcec1e483cb03ba 0x2cba5e0c8370672 0x2f0e07e84fb09fa 0x1b4a5e2c40108b9)) (q (w 0x107441242c18582 0x7941c3830c978f 0xf0631a83c09793 0x195c248863308b9) (w 0x1eea248c6d90cb2 0x195a3dcc7b913fa 0x10325e5c63506d6 0x1d3c368870d0836)))) (q (q (q (w 0x1b4623a84ff0e96 0xb02386c4790b8d 0xe0c5b642c18592 0x1a4412042c9870e) (w 0x19f436982c10536 0xebc1dc86d28537 0xebe22c8ba48583 0xa6e46d829b047d)) (q (w 0x134426984750e11 0x1a465e284cc88b3 0xc86190836f0f15 0xdbe200841f1771) (w 0x10c5d6470989ba 0x11e45c8474b89ba 0xc4563474f973e 0x1254276874e96db))) (q (q (w 0xbfe17f878a892b 0x1d3e0ef81dd066d 0x137214dc2eb0535 0x193c2f9478b8da2) (w 0x17ce19283230426 0x2f0a5c8c11f0dbd 0xdbc38a4ba581de 0x174410240238046)) (q (w 0x9d641b8274975b 0x1812397c8370e5d 0x20dc1ca4605906e 0xe4641b8390872b) (w 0x1a2a46ec83711b9 0x20dc452468b906e 0xf4641b83d0914b 0x1a1a470c83711c1)))))) (q (q (q (q (q (w 0x20dc4df4687906e 0x1e7641b879c937f 0x4a006c8370019 0x20dc00b4013906e) (w 0x27ce41b89f2802f 0xdda52cc83714b1 0x20dc50f4377906e 0xade41b82b6943f)) (q (w 0x242a330c8370cc1 0x20dc47c490b906e 0xc861778320906f 0xc741a083510f75) (w 0x45c36f4341871e 0xcd23ddc14f06a3 0xb3c2ff48f98246 0x2f0e1d986d69773))) (q (q (w 0x174a330c6b30cc1 0x71444f4bc5966e 0x2f3600b86de913f 0x12ec25a8377001a) (w 0x2e863408ba0979f 0x1ffa1a0c1f90681 0x123421d4bd181f6 0x21e43a9448d891e)) (q (w 0x23c2d184c290f3 0x2f4e10f838e8987 0xc625e8cbd10f91 0x17e25eac1df03b6) (w 0x5b40d54bd78f06 0x2a8205dc11b0176 0x4c5e6416d8b22 0x138c5584013801a)))) (q (q (q (w 0x8413c83ea9563 0xe1c36b4021860e 0x7341be42798706 0x138c04787a8979b) (w 0x166c2e4855c8f53 0x130e27184c297b3 0x19825edc22104bd 0x174a31cc6390c52)) (q (w 0x192404c85d38136 0x18e447046618326 0xbcc5648bd51126 0x2f760fd816c8c73) (w 0x20245efc3d11479 0x1f9431482f3073a 0xe745ef83909013 0x8943104bdf9592))) (q (q (w 0x23c27181508c43 0xe5416a80cc97c3 0x25c0c581930336 0x227608f889c8337) (w 0x2f8e16b82db04e9 0x2e2a5f2c2cb03a9 0x7ec59e4b8b89c6 0x22140fa8bc097cf)) (q (w 0xf3c13a4be9863a 0x7ec33043cf87a6 0xe8418b831d0c3a 0x192424480a297d7) (w 0x18740fa866f0cc2 0x29045438193063a 0xd541d0810b1092 0x19861e888368913))))) (q (q (q (q (w 0x2cf241bc163056d 0x2cdc3244a8783ea 0x2fb60af82b6966f 0x1cb25f7c5910ad1) (w 0x22404187ad0ada 0x138c438472d80f2 0x2e465c888068f5b 0x7be1c381ef060d)) (q (w 0x962539c4b114e5 0x17440524bf1808e 0x6fa01dc03b0b9e 0xf2413a40a594e6) (w 0x2fce2058b2e8793 0x131404680b5019d 0x2aea046c1870722 0x269413a4bf585e6))) (q (q (w 0x187c3ca49a5872a 0x1f225fbc5991576 0x22223dcc7bd0f72 0x2fac0fa80a30c3a) (w 0x212418e8193062e 0x2fae0fa8b689113 0x9d247cc22511f1 0xf3c45c4bf986fe)) (q (w 0x2ff61cf8bfb91c2 0x1a425ffcbe304c1 0x52a348cba50d06 0x2fb2600c0790236) (w 0x3bc3484bed822e 0x18f413a40ef81fa 0xf261e583c881fb 0x2aba1e5c4e31571)))) (q (q (q (w 0x142c5f6469189c6 0x10145484aaf8392 0x3b407c86829523 0x22e4090872a9807) (w 0x224c47083cf11f2 0x1ed43e48b011592 0x1ed63d9872b85e6 0xf3c19d839117d5)) (q (w 0xf3c5ad4beb93a6 0x2cf40fa83ce980b 0x218a603c8e1113a 0x962604c5610c12) (w 0x97a605c8e10556 0x301a606c2290b22 0x1eb2008c3550022 0x11c422047ad811e))) (q (q (w 0x220c29d8a06980f 0x7ec5504c0f8ec2 0x25ac3198b9e9543 0x16e458e4c118842) (w 0x9ea58ec62b15a6 0xbe45ff427b8956 0x89c5fb8abb0892 0x222c13a44498b46)) (q (w 0xa741f5488b879e 0xf3c1ca8b36853b 0x186430f833f07a6 0x16e41e98a7e966f) (w 0x2e7a53fc7950ad6 0x261426b4bff88ea 0x77c55d87e69827 0x1f9e20e8c1283bf))))))))) (q (q (q (q (q (q (q (q (w 0x2ac2609c5410e45 0x1a0c6094ab1839a 0x2f360858bcc9827 0x1e6254dc11d1535) (w 0x24343f5479985e6 0x28f20edc1db0fc6 0xc5c4498391079e 0x20723f1c2f30c4e)) (q (w 0xcf260ac1230242 0xc740fa8885079e 0x1f8c60a89d30722 0x21fc4af433d8fa6) (w 0x165c55f47d38ea6 0x1694270862e90ff 0x1f5407b87c6957f 0x71419e8876982f))) (q (q (w 0x13dc3f0433d83b6 0xcf619e87db8fb6 0x305c60a89d511c1 0xbcc07383171082) (w 0x48407b801893ab 0x275448889270e56 0xc641e781f911f2 0x1cae07382f31126)) (q (w 0x1f7c488c66b0fc1 0x39c0ed88770e56 0x143c0738517067a 0x210c3148bde867b) (w 0x13940a7472b85e6 0x199c42249d5839a 0x306627b872b17bf 0x1ff440086630ffd)))) (q (q (q (w 0xf42400c1db1832 0x18a419b8259050a 0x210c31c88409837 0x38437c4c1d81ce) (w 0xdd423586670c46 0xea4493897b044e 0x189c47289550f32 0x7e41798893062e)) (q (w 0x39c60e866b121a 0x3dc3e54c1d87c2 0xc7c343853d0fb2 0x143c60e453d81ce) (w 0x39c19e880110ee 0x1f2e27b8840867b 0x2b8c3c747d981ce 0x52c29981509003))) (q (q (w 0x208c20187e700b6 0x20045fa882f17c2 0x1f6460b88e51052 0x27aa299c0e7067a) (w 0x18242a687d9957e 0xcdc1d586571056 0x76c27b8391043e 0xbcc18b862711ca)) (q (w 0x1f9e073890d03c6 0x47c08c866b0dbd 0x20ac4f5854c983b 0x3086304866b183f) (w 0x25ec00c81210f99 0x195c3da83ab01ee 0x2afc60e8c2112ba 0x24340fc81e311ca))))) (q (q (q (q (w 0x1d8447787a50fce 0x192c34384db0e82 0xf84073862703b6 0x6643b833d0a66) (w 0x2cd419a82b90b71 0xcf61138bf71576 0x210c60b878f137d 0x39c17988931602)) (q (w 0x188c07083fa8a67 0xcdc11387b588d6 0x18fc4df83d112f6 0x243444981f90a7a) (w 0x239460c85330c4e 0x21dc1f080e705e6 0x6607381db0032 0x48419b8bd30435))) (q (q (w 0x14ce1798123079e 0x205c29ec9fd1081 0xe6440c47cd81ce 0x1f9e179831709ee) (w 0x47c08c89fd0dbd 0x2f0434349fd8ea2 0x27f259ac2f31126 0x1f424fec90d03f2)) (q (w 0x27f43dc80f713fe 0x189c18b87e7166a 0x76c18f82f30f9a 0x1fea3dcc64b01ce) (w 0x1ee43e6c7fd0cea 0x1e3c10f83408f73 0x305c1e689a301ee 0x210c39588170faa)))) (q (q (q (w 0xd0617980e7063e 0x5c41cc88091035 0x3dc3a887bc879b 0x1d4640d87d1137e) (w 0x1d443decadf071d 0xc5c44981f9079a 0xbcc1a08627121a 0x643dc87cd01ce)) (q (w 0x23e200cc0e703b6 0x1f7c0e28c1517d6 0x1fac179850f0a2e 0x13bc5ff4341844a) (w 0x65c2698659092e 0x1ad444187a50332 0x23bc1de81b5079b 0x136c3ef87490e82))) (q (q (w 0x2a1a3a8cc1512ea 0x1ee61e983cf0722 0x1db43d289cd1079 0x21043a288ef0cde) (w 0x1d445fa882f09b6 0x1f1c40e81710682 0x1f2c0858107021e 0x28ec59543418032)) (q (w 0x20a41798be11046 0x20045fa882f11ca 0xc5c4498bfa8f97 0x1fac1798c151082) (w 0x18243d547cd9602 0xf0432c87ab892e 0x1e941f7819912ba 0xa6438286b50ec2)))))) (q (q (q (q (q (w 0x1d04477838103c6 0xc6447084fb0e92 0x21044ba84db062e 0x1f343ef8517077a) (w 0x20a43e587c70372 0x1f543f582f311ca 0x7d456d8b688f97 0x1f461898c0a8f9b)) (q (w 0x20f42a5879b14a1 0x14ec32485bf0cde 0x2cac4118ac30a5e 0x2f9c59e882903c6) (w 0x1f7c28b88410fa2 0xcec30887cd079e 0x1e444e82250756 0x4145fa881d105e))) (q (q (w 0x1fac1798801021a 0x158c582812c8a5f 0x1bec37f88c10d4a 0x1e2458289768a97) (w 0x2e4c2e185f91316 0x176429d854b07de 0x152e39386dd0d86 0x13f420480950301)) (q (w 0x144428a854a812b 0x13ec210854a8303 0x2540c0897514c2 0x208c2d088290a76) (w 0x20f43d785d914d2 0x20bc15f8be305aa 0x87c4ce802915b2 0xe0447083930532)))) (q (q (q (w 0xc7c11c8c151136 0x1f1c0dc87eb05e6 0x2fe20c0c8410a5e 0x36c1e789c31172) (w 0x226c59e811103ea 0x1fac179818117fa 0x6063ea88410a5e 0x55c24b803f165d)) (q (w 0x6642698659003e 0x220c3d2812d032e 0x1d0447786ab0d6a 0x136c27e84fb0e92) (w 0x1f7c28b83bd12ea 0x14bc3e381b90302 0x641a087d50f96 0xe440fa8314807f))) (q (q (w 0x89419b83d507a2 0x1cac083810f103a 0x210c31487eb05e6 0x224c330412d807e) (w 0x1fac179880102af 0x1e3c310881c8303 0xbcc0c0810d020a 0x18e42788a3e8303)) (q (w 0xbcc23588410c46 0x21021a0c8e50c52 0x2b3c1ea852f91c2 0x1fac1798341044e) (w 0x2b243f582f302ae 0x14ba0abc3e10c7e 0x87c44d83418fd6 0x4444b883d7066e))))) (q (q (q (q (w 0xf5631482f301b2 0xac40fa83410629 0x6040ab83d50cc2 0xfc4218629025a) (w 0x2e4201fc2f30fd6 0xe440fc82b10232 0x2edc52081db121a 0x189c179831f0216)) (q (w 0x196427787aa825b 0x65c0cc895d0782 0x1ad43b087a507de 0x1d243a088ef0e0a) (w 0x1f6c4ba84db036a 0xeac3e4882b015a 0xe4414c821f066e 0xc5c3f181e30702))) (q (q (w 0x76c47284f7121a 0x192c096862705e6 0xaac5f8812482af 0xe4410f83370f72) (w 0x1fbc0c0c62705e6 0xd0608383a10626 0xcdc311821f01f9 0xf3c1fe86df07f6)) (q (w 0x177423b40fd8246 0x196430486330bbe 0x1d843d2895d0782 0x1f1426d874111de) (w 0x1f0c3d986690a2e 0x23bc1e643d58f92 0x25d426d87490e82 0xf544888517036a)))) (q (q (q (w 0x3f4092897b0756 0x2f9c51581e303ea 0x41c08783411246 0x189c179801902ae) (w 0x55e01f812d02e2 0xf7430a83fd120d 0x2cd43dc8107021e 0xac419d81dd044a)) (q (w 0xbcc3258157124e 0x55e01f862707c2 0x6021a0c1db1831 0x16f20c0c1070626) (w 0xfec19b8623043e 0x48c1e786f907fa 0x2cac55f8826879b 0x22d455f87be87ab))) (q (q (w 0x20cc2cb856f0a72 0x26041e8882d07aa 0xf34092897b044a 0x248c5f381e303ea) (w 0x41c31382f30302 0xf5c3a743cd821e 0x189c1e687f112ca 0x248c0fa89be879b)) (q (w 0x77411283910df2 0x43c1e682b10676 0x4b40ab8341020e 0xfc31382f30032) (w 0xf843358954825b 0x55e01f812d05e6 0x87c11387f30f69 0x55c4bd83370683))))))) (q (q (q (q (q (q (w 0x2394486831703f2 0x55e01f862705e6 0x1184232866b0025 0x47c08683d588d2) (w 0x2b741e743d781b2 0x19cc41f43338666 0x2afc412878107bb 0x89c47084619062)) (q (w 0xccc19b820b043e 0xf5c08888c312e2 0x189c179815701b2 0x4420abc12d007e) (w 0x9cc5ea874f16be 0x55c00a800b04de 0x4b401f862707c2 0x4141ea400b8c96))) (q (q (w 0x189c2304157821a 0x3744e1862284df 0x2f9c08881f508d6 0x9bc47088c31246) (w 0x7741128b3502ae 0x2fd4158833b0416 0x189c179864b0016 0x1e62005c12d007e)) (q (w 0x189c1a086270cd6 0x7e4179831711ca 0x2cac4134157921a 0x9842cb85a51066) (w 0xdc41e888a5105a 0x55c4bd8225008e 0x243418b889303c6 0x55e17981db11ca)))) (q (q (q (w 0x43409c8c1b0df1 0x76e18980d905e6 0x76c08883330249 0x7d41e841db81b2) (w 0x76c46189230df2 0x36431382f3066e 0x9be55f882483b7 0x87c189c8e117bd)) (q (w 0x641f0815703b6 0x76e01f812d0016 0xff41fd8a210dbd 0xbcc0ed88c30df2) (w 0x4b4005815701b2 0x76e00c83e1007e 0x364003811f0221 0x28ac33183a88683))) (q (q (w 0x76c13582730fe2 0xf8400c81570682 0x76e005812d007e 0x9ae18b88e112a9) (w 0xac419d81dd0625 0x1be2139c2f30c4e 0x11ac330827513c6 0x230c4918be703ea)) (q (w 0x774112826b04e6 0x2fd449382b10676 0x189c096800b03b6 0x2e17983e1007e) (w 0x2e6453a83c70431 0xf24567882f14a2 0x20f418a81e303ea 0xf04201882305ba))))) (q (q (q (q (w 0x1d843b687a509a6 0x1d043a288ef1106 0x268c421851709b6 0x207401e8225008e) (w 0x30543ef853d020e 0x1fac179831f0472 0xe645f388291092 0x4b61798be8807f)) (q (w 0x2da40edc1f50791 0x2074112833b066a 0x212401f812d020e 0xbcc3f588170732) (w 0xb9440a8810807f 0x203432c85a50bae 0x1d0447788830f4a 0xeac3ee851709b6))) (q (q (w 0x25ec112812300aa 0x3f4092412d8436 0xbcc09683c912f6 0x2f9c1e681f50c4e) (w 0x41c08581811246 0x1f3c3f240fd821e 0x248c0ed821a825b 0xac419d8391044a)) (q (w 0x43c09680fd124e 0xfc31387e7020e 0x2c179801902e2 0x4345008840807f) (w 0x14f406c8341103a 0xf2445c40fd902e 0x2072096c397071e 0x9d4112837f01b6)))) (q (q (q (w 0xf2430888b9066a 0x226c59e81f51782 0x205c29e80fd025a 0x203207ec2f30fd6) (w 0x136c3a08883157e 0x7e429987dd0a2e 0x24340ab83171126 0x4b631382f311ca)) (q (w 0xccc19b821f1025 0xd0409281111186 0xbcc09689f901b2 0x28f2096c0fd0c4e) (w 0xd4c449838f0792 0x1ef20abc62705e6 0x19b436f418185e6 0x3641a081811186))) (q (q (w 0x3f4313812d02ae 0x1d3c1fa8a2a825b 0x3f4313812d0fca 0x3744838274825b) (w 0x2f9c10d81f508d6 0x9ac40988c31246 0x774158892717ea 0x3f4313833b044a)) (q (w 0x7d4491415785e6 0x7740ab81811782 0x3f4313812d0676 0x64179800b007e) (w 0x1db43d28b988017 0x98200cc74511de 0x9d416d84491682 0x18bc15c85b90942)))))) (q (q (q (q (q (w 0xcd42cb88610f2a 0x189c19d82f90c3e 0x2e0058876807f 0xaac58180d90669) (w 0x1684014825b04be 0x87c0fd88e50472 0x20a44118be711c2 0x24a2014c7eb1082)) (q (w 0xd0c3fe40fd83ee 0x2072005c00b0696 0x22d2096c1170236 0xc5418b81e301ce) (w 0xb4c560826082af 0x134a0c0c239057e 0x16c21e41db925e 0x86e47f84d28433))) (q (q (w 0x26f212dc7830e89 0x98a130c4c505b2 0x1372135c5a305ae 0xf7c096427394c6) (w 0x208c3e387c10392 0xb9c306815685af 0x134c39e86f50646 0x100c337888901ce)) (q (w 0x287a0abc3a11046 0x2c416a80cf0ba6 0x41c40e8261137a 0x2b0426289cf1112) (w 0x6f41db87af02ae 0x212433287c71086 0x1fac11c83a10912 0x55e0d788410a86)))) (q (q (q (w 0x33401384c1014d 0x2d416a822301a6 0x242a013c8e1073e 0x18f4410831503ea) (w 0x177c0eb40a78c3a 0x183430483290caa 0x29c32485bf0a92 0x1c9c1db86c3004e)) (q (w 0x123420c882f0daa 0x2bdc26e84db0ea6 0x215c435871d02b2 0x1cf439987390dea) (w 0x1fac11c840309a6 0xb5c3d640a7832a 0x29c16ec82304c3 0x1f1c044866f107a))) (q (q (w 0x13ec0dd81b90f5e 0x55c3ea817909fa 0x5e627c8841035e 0x2e7a189c51f0f19) (w 0x144428a83338812 0x222407388670436 0x19943e38843139e 0x5c41d081c50912)) (q (w 0x134a1a0c4f91082 0x124c4418af701de 0xd4e37d86fd10ae 0x20bc2d388f50e61) (w 0x208c2a187eb004e 0xb4c3d78089071f 0xe5e41e81c9057e 0xd4e1db835307dd))))) (q (q (q (q (w 0x20f43ea8381072e 0x29ca1cbc8230806 0x1e0c0628895054a 0x1ccc39c869b0926) (w 0xe140bf84d30e7a 0xb4c1a9817d0716 0x31627d84fd0962 0x71c18e81f90259)) (q (w 0x22407380a682fb 0xe5c06287af02fa 0x13ec27e88230806 0x1994421883d0faa) (w 0x29e27c81c90cde 0x4a4053843104c1 0x260c5a68326814f 0x1b54393885b076e))) (q (q (w 0x4bc247840b0d42 0x1f1c53d8b2d0436 0x13f427d80a7182e 0x21040bc83410faa) (w 0x149c47640a7832a 0x2a34476417985aa 0x34c06685250982 0x43440e80b102f2)) (q (w 0x2bc44388665020a 0x3360e484890112 0x20120b4c1691489 0xb541c740a7814e) (w 0x434218817d11c2 0x224066812d05ae 0x72424481290fd6 0x14442ef8b72819b)))) (q (q (q (w 0x29cc2ff838b070a 0x124c3c183ef09b6 0x1ccc39c870510ae 0x6ec48184b10e7a) (w 0x4a416e417985a6 0x5e61db817882ff 0x3343ea88430f5e 0xf8440284890cca)) (q (w 0x19bc41e817f0392 0x19941db8842819b 0xa96332884284c3 0x6240be417982f2) (w 0x22401384b9016e 0x1f543c681790f5e 0x33428585010a0e 0x19bc41e8753105e))) (q (q (w 0x215c0e487eb100a 0x3360bf89030e66 0x41408680bb1039 0x29c06688408177) (w 0x305c0dc8938819b 0x24e20bcc7c70faa 0x55c4e7888901ce 0x5e428583a1038a)) (q (w 0x201405380cd0f8e 0x305c50d40a79082 0x3363e383810742 0x55e1da886d0549) (w 0x1964165849702b5 0x1e941f78199032e 0x1d2447787050d6a 0x56e0d9851709b6)))))))) (q (q (q (q (q (q (q (w 0x240a0bec2d30f5d 0x55c3ef419790f2 0x29e0538841100a 0x29c0abc671102d) (w 0x962053c00b1082 0x7ec3d7872d05aa 0x6dc4a741999052 0xed4194820b0332)) (q (w 0xb5e3a487050dea 0x220c35488ef0869 0x3ba16ec6ed0de6 0x20c40e40ef8a22) (w 0x10fa194cc010296 0xc8a1a0c4930836 0x19c440b83b705ba 0x42c17388430f8e))) (q (q (w 0xc7418a866501ce 0x1e0441743538742 0x1ebc0cc80270416 0x5fc0e487eb11c2) (w 0xffc01d855a804f 0x9c06081bb018a 0x5fc194812d0106 0x15b41a987d50392)) (q (w 0x19bc41e89b1063a 0x1f7a01dc82903f6 0x19bc41e803b02b6 0xc741c088e10532) (w 0x1f5427e83b70fd6 0xee41481fb06a6 0x20f43b687a5132d 0x10744e7874511de)))) (q (q (q (w 0x20f2060c17f0ea6 0x134c52883ff17b2 0x1d0447788830f4a 0x3043ef851709b6) (w 0x207403c8c0d105e 0x7ec01d80e7021a 0xedc414856d1082 0x17242cd85568077)) (q (w 0x2bdc07784d08183 0x215c249888309b6 0xb4c1f786fb0dfa 0x4b404180270376) (w 0x1f540e4817f0652 0xe041db856d06a6 0x26c4060883d063a 0x136a013c82903f6))) (q (q (w 0x9c3ef851705ae 0x238417380c1107a 0xc7418c89b10702 0x9e41481fb0fd6) (w 0x30340bf8753105d 0x1ccc03c87df10ae 0x25d4268881d0a2e 0xec01380e7021a)) (q (w 0x20a42b6884103f6 0x55c4208805054a 0x2d5419140279082 0xed428d403b819a) (w 0x1b6c3aa803b076e 0x2cb424784fd09f6 0x6e453d817905ba 0x55c60b87c70faa))))) (q (q (q (q (w 0x7ec4028353004e 0x9d2013c8411052 0x29c013403b9252 0x247415240278016) (w 0xb4c12f8599105e 0x9ac3d78053107a 0xe0447081d113da 0xc745f0837d0632)) (q (w 0x1f540d9808f0fd6 0x1482053c7df179a 0x136423d40c188c6 0x20bc37d859910ae) (w 0x28d2062c74307de 0xaf42f5849d08be 0x13423d82530b32 0x27b413a805300aa))) (q (q (w 0x3141c0831705ea 0xdf40e887af05a6 0x6cc04787eb17c2 0x7e40fa8bcd0faa) (w 0x20f43ef85170c96 0x2b344d7803a809b 0x97c13182a911c2 0x7ec04785a10077)) (q (w 0x6e41db8a1a818b 0xe8440b87d5182e 0x3363e383810736 0xfdc13a8b0317b5) (w 0x156449482f7006e 0x2b3418e89af062a 0x16840fd87eb0472 0x295417b86de82b7)))) (q (q (q (w 0x73408588cd0632 0x46c438419989ca 0x1f82135c07904a7 0x1e442b8ae704a6) (w 0x43426986df0e66 0x2e92129c0e7020a 0x240c2698af7164e 0x1db444188ef0f46)) (q (w 0x17644f887690ede 0x21bc41883b7083a 0xc6430b89530b2e 0x21143eb883f04a6) (w 0x150c0cc882513d6 0x66627286730cce 0x189441287311061 0x42c0aa82550c5e))) (q (q (w 0x9560f184e5039a 0xaf60e48c010f75 0xf140b981b310dd 0x94c15e87e1015a) (w 0x20944f588450fae 0x201c0cc81f904aa 0x9c00584e50cce 0x1e436f41738a86)) (q (w 0x215c3a941998106 0x94e20e843b0e2e 0x156412acaed0aad 0x24ec309860485af) (w 0x20ac2b681990b3e 0x115a0b9c02702e6 0x15c11b4353882e 0x97c18c82a912c2)))))) (q (q (q (q (q (w 0x139c04785a5163e 0x15e44c86250c2e 0x11ec22f849b06a5 0x14d41ff8456846f) (w 0x20ac418853b116a 0x154556815301ce 0x7e423d8237085e 0x1894302805703c6)) (q (w 0x23c27386130c2e 0x2c0b985a51132 0x15e013866b004e 0xea0b9c66b004d) (w 0x27c201dc1fb117e 0x20c45e3883f12fa 0x8de41580270ce6 0x14440958c071409))) (q (q (w 0x136c1f680f90836 0x240c2698af709ba 0x220c38e88ef0df6 0x1bb437886f310b6) (w 0x1f2443783b70646 0xe0417388250806 0x97a095c31d0632 0xc9c02d82a98416)) (q (w 0x1f2443783b70262 0x134c39e86f50d56 0x9c2cb80570806 0x201c09580e7104a) (w 0x9c11b80570016 0x8de15782e48257 0x9c5ef812b1055 0xc9c15081d68257)))) (q (q (q (w 0x1d943b086f50efe 0x11742e084af0aa2 0x1a0420d85110d8a 0x2bdc26e84db1806) (w 0x3e407687310806 0xc8c3068c1e83af 0x1d243a086f50ec2 0x1cf4306879686a7)) (q (w 0x75c26988b5071f 0x21bc42283b706a6 0x201c3e4883f0cce 0x9c00582390806) (w 0x4ae09581e300ae 0xc9c26e80450e29 0x1d943af86f510ae 0xd4e376832283af))) (q (q (w 0x4bc0988ba909b9 0x20921cbc6a911de 0x234c431412b8256 0x177c58b43998ea6) (w 0x4c457b865500ca 0x1ccc355885710d6 0x2d243a440658e7a 0x35e0ae80d68737)) (q (w 0x9c339812b1055 0x3dc0dc821a8257 0xc9c305806482bb 0x1bd41db89830646) (w 0x189455440658e7a 0x4ae0b9812a873f 0x2a843028aef0aad 0x5ce0fd859f0a7e))))) (q (q (q (q (w 0xa4c24086730ba9 0x26c418e85590aae 0x2bb218ec1fb0b3e 0xea62ac8557006e) (w 0x82c1e3cae504bd 0x1d14355876d0aca 0x20c420e84dd0e92 0x209407381fb0f92)) (q (w 0x167c18e83a90a72 0x4ac335817303f6 0x4ba095c057004e 0x19ac4034173924a) (w 0x285218ec00b004e 0xf2631a82ef148e 0x21ac191860b0ca9 0x1d7c1eac6f5079b))) (q (q (w 0x145428884770eca 0xf261db83c90d12 0x1f5c1c8829910de 0xc5c0f1883f0bb2) (w 0x39c07b8bd50632 0xddc29b43d78a76 0x1f8404687b087eb 0x6e40de87ef0fae)) (q (w 0xc641c08a1b035e 0xedc436861716d2 0xc9c51389c6811b 0x2340f183c9042e) (w 0x20642ec853b076e 0x185c33983d7107e 0x21143358675157e 0xc74415866b0cce)))) (q (q (q (w 0x245c33587c91062 0x15e013812b00ae 0x28e422f84171099 0x10a417282af1596) (w 0x1f603e822903e6 0x1a0c1cb86f31305 0x102423c88b2811b 0x155c2078aa683e7)) (q (w 0x19cc3098b690ab2 0x8a60fd85a5157e 0x85e2ed82170ac5 0x15c01382290255) (w 0xaa2013c0270cd6 0x15e39887d303c6 0x4ae2818509002d 0x1ff433580270ffd))) (q (q (w 0x2a7c1294027804e 0x208c2748403032e 0x9c1ab89ce832f 0x18745e28b0a84a7) (w 0x19426942a98636 0x1e3425c80a2863b 0xaa40b1803103ea 0xc74073818d0326)) (q (w 0x71423681970a6e 0x100c0ae87d5173e 0x144428a882309d2 0x13e442080cd107a) (w 0x1f7c344850f04a6 0x20a440b83b710da 0x8e426a87c7069e 0x9c1ab800b100a))))))) (q (q (q (q (q (q (w 0x75c0f18a0283eb 0x39c07680f90552 0x7ca0ebc46d09f2 0x7140eb84d3071e) (w 0x20a40ae87d5173e 0x1bcc19341d79082 0x29ec1cb808d008a 0x11745cf86970372)) (q (w 0x7ce204840b0996 0x303c23c8471136d 0x5740eb8b9f0bb2 0x3340fa843103e6) (w 0x145443687df1082 0x205c1db86890a22 0x1f1c0058805069e 0x94c41e823909aa))) (q (q (w 0x75e01383571052 0xc9c57b82a1162d 0x3e437a88570f06 0x1ccc39c84ab01da) (w 0x240c29b831d0e7a 0x208c27481970806 0x5e40e286890a1e 0x1f1c1db886d0fbe)) (q (w 0x1145848710832f 0xc9c19184dd0c1a 0x1ce437a885702b2 0x7ce266873d0e66) (w 0x20740fc809f0551 0x64c0c6803d02be 0x142c0e280e71806 0xa865c7813083eb)))) (q (q (q (w 0x1cf439986ab10ae 0x1a5c0fa84d1011a 0x8e4204840b08ba 0x17641ea408d9052) (w 0x13340f9873d0e66 0x142c0cb8431011a 0x75c0bc8841019a 0x14542888253107a)) (q (w 0xedc43686890fbe 0x13543e3834f102e 0x20a400588050472 0x1e32046c02706ae) (w 0x104592419782c6 0x1bd409883271306 0x219c3a486a1037a 0x21020ebc4db14b6))) (q (q (w 0xd5c04688430cca 0x114193408d804e 0x15745cd825c808b 0x14dc3018607097e) (w 0x24ca0f9c4e90b36 0x6bc129c21b06de 0x9720f9c43103e6 0xfac0de82bf1582)) (q (w 0x134a1b7c23907da 0x39c0eb8131003e 0xb9c1b783810636 0x8e419383230416) (w 0x1d2435586f50e0a 0x208c26d87411106 0x75e4928132803f 0x2fba1c7c06b05a6))))) (q (q (q (q (w 0x17dc20c882f0bae 0x12ac21d83978ea6 0x14dc38e878311de 0x1bc437985bf038a) (w 0xc8c58587df0a1e 0x187430f886d0d12 0xc6c421861705ce 0x19bc1d0883d0cca)) (q (w 0x7ec0738c170996 0xf2627c843109d2 0xe645cf84750639 0x6e433288430a2a) (w 0x20f412984ed1082 0xc8c105860b03e6 0x8e416e8983064e 0x143c27c85430f8e))) (q (q (w 0xa920f9c1fb09da 0x21041e481f30d12 0x12ac1cb84dc84a7 0x71429b878311de) (w 0x143c37886f30b7e 0x1a241918b0b0fbe 0xb9c30e861f10da 0x199418d88430c2e)) (q (w 0x19bc1d0850b107a 0x13a40fd80e7182e 0xea418d431d8862 0x20bc17385910a7e) (w 0x5e44c883230742 0x7ec2a187c705ba 0x2104129831d0862 0x2142129c84104c2)))) (q (q (q (w 0x88412e819305aa 0x1f7c40e8b03038a 0x156443682750822 0xbd417b88431252) (w 0x142c18d86650c3e 0x8e40738c170742 0x8862d081fb0fd6 0xdbc16ac3e70929)) (q (w 0x1ce410587050f06 0x134c10d83270e7a 0x14545cf847505ba 0x19bc332883d1086) (w 0x21040fd854302e2 0xfc210dc4ed0b42 0x1c0c36c883d058a 0x1aa41c2838b0cde))) (q (q (w 0x4bc50d848f08ba 0x1f540dc8a7b09fa 0x8843e384ed0436 0x86e42082531046) (w 0x13742eb8b4f105d 0x215c435865510c6 0xc8c399820b0c16 0x210c16e84d1064e)) (q (w 0x150c3378665107a 0x88400f821b05ef 0x168442081fb0f8e 0x210413082531046) (w 0xd5c40b8805011a 0x9c26a800b069e 0x107c4c2400b8472 0x2c43b401f95ee)))))) (q (q (q (q (q (w 0x9e0de838e8017 0x23bc3b687a50cb5 0x14542f084d70e8a 0x41440e408d8842) (w 0x27ac10c80568437 0x1d1438e841d1056 0xc8a02bc8250ea6 0x1d1437a876d1696)) (q (w 0x3ca10cc7530e92 0x1d4c39887411106 0x2072079c53b0806 0xb6c17d8ad51666) (w 0x1fac08e8c051576 0x7c44584253844e 0x1454021871084c3 0x1d0409884db09ba))) (q (q (w 0xeec14e40438d46 0xc345da81f10eba 0x1bf43cf873d0dd2 0x4c214ec4d3118e) (w 0x2e0c14e86a300be 0x30744ea405f8806 0x3fc3eb81cd119a 0x20c216dc4e501ce)) (q (w 0x277218ec0f3073e 0x20945ac87e1015a 0x201c2728845063a 0x72457e82bc863b) (w 0xaf4073880a857b 0xedc43687e1057b 0x211418e82e9069f 0x1364229431d89ca)))) (q (q (q (w 0x16945ac808f015a 0x1cec26983ff13d6 0xc2437086e710ae 0x201a16dc4e505b6) (w 0xc7430582db069e 0xb6e27288450016 0x54c4ea81030331 0xd420ccc1cd09ca)) (q (w 0xedc43687e10236 0x23340cc8c1d100e 0x139416d875b039a 0x17ba16dc8450016) (w 0x1e544ce856b084e 0x126c217431d844e 0x2ce21a7c45308ae 0x9ba1a8c7e1015a))) (q (q (w 0x2c07d884500be 0x134a137c6270cce 0xc24373873b0fb2 0x2c07d826f0c16) (w 0x189c33382db0f92 0x175c172426f9082 0x20c432a822706df 0x4bc02b841907c6)) (q (w 0x89c01f405789ba 0x215c4358056871f 0x1cf439985970d56 0x27ac07984d31062) (w 0x1cca02bc0fb104a 0x3ce26988b505fe 0x211402b8627157d 0x210433382db0f92))))) (q (q (q (q (w 0x266202bc00b04de 0x4c426e82c50bbe 0x215c2498783112a 0x1ccc39c85c10d56) (w 0x27ac26988b30e7a 0x2c07d8abf104a 0x189c41f82db0f92 0x15c42286330c12)) (q (w 0x19cc13783870706 0x15e00588410cce 0x1e0c42a82d509a1 0x1bc40dc88a71106) (w 0x21a442f86890dda 0x15c40383b704df 0x2c16d87c901f6 0x199c4228673107e))) (q (q (w 0x3ec13740579082 0xd8440387c9076e 0x211441f80570696 0x210433986670016) (w 0xedc16e886880af 0x15e02b882a84df 0xe9a15ec2e90579 0x1edc07387d7039a)) (q (w 0xba415e87e1103e 0xd843e442bd900e 0x94455a881c85ab 0x9460a58af30106) (w 0x16840fe84110ab9 0xbfe0af881c85b7 0xe5e25a84bb0f19 0xca4295852717d9)))) (q (q (w 0xca60e287eb029e 0xf2607380fb0f8e 0x215c354873b0869 0x21fa1eac6e10dce) (w 0x189c29f83d7844e 0x9400e81da87fb 0xf1a21ecb2f082f 0x1e04535820b0d42)) (q (w 0xff40fe8831083a 0xd4409081230dbe 0x139441287c901f6 0x189c1a58af512f2) (w 0x1b7a1a8c8450b3e 0x139408d8117119a 0x1e3c1c506c2 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,216055242866692),(5,92915846938676),(6,119860593524869),(8,626452974913154862321123926151),(9,138553096519884),(11,119860593524883),(12,103670075013913113367658534),(15,468414497984413703),(16,435612606965040863805064487948814198652934),(17,2150187984958800235712651282497542),(19,4169292959169445568529),(20,74960190042184382900109384),(29,76473118411300978417803400),(31,5152348603289343715875113227534486),(33,8437796863929371143896343528022036),(34,1396154921308839943),(38,12455241209355993537802018104714153465078210209695328230711358),(39,549702808208366602769535254663),(43,9298185926780501426241),(47,21103969149531001385102948038162456596),(50,56660919466156982025082131393148035092),(62,42207857218949957472717436195311771780),(70,572014334193557566),(74,30528218014090309706874897),(82,500943498607654338645558328127489973649432),(83,344406965469079004395566971630473067003969),(85,5801031618344750597251546052960260),(86,139654889455711),(93,41210571104068828448885010119166992533),(96,1144036914724708510),(98,626466878297995236099029745817),(102,76473708526965700814692407),(107,8782981583766301236882385573937171),(114,7748447747163028619411),(116,1823973793681547270),(119,6896333734051585883214472814960646),(121,302088805383626460474229825556),(126,9335097462319832473769),(149,121509860581523),(150,1116980129031184516),(171,16980574272),(172,3481957),(173,626472621728732638758307274921),(174,37387757658137),(178,9224371956933029240979),(180,66194592298159348361855110),(181,549711270910356744918034137223),(182,1040457421158686884),(185,2398355979149565435924),(186,708130115659372115452030607389),(187,96716463925149483609071637),(188,1116978479696150593),(190,1116971880008917041),(191,74960190033170585904947272),(192,5030612046639154280240316731105329),(196,66800826099900788803485832),(203,9150512914244033552539),(204,76171513943025596069257366),(205,2821343744180241810753128682455294829202047109),(216,7969822190145161576581),(227,55616823417926319323906193),(234,10773348923201055662084),(235,2398355979149565435912),(236,222108194734179),(237,37385073229832),(239,6789226070776596316262),(247,11363649248705133297709),(249,22655829060346743663865956400944957848732769378324),(250,4560846800065772634363831888916920453208154133),(258,810742502202318980),(259,1026915284316102788),(260,1026919682362613892),(267,108203030288100962167349295),(268,4058752127207096172599),(269,9150400296215131504772),(270,10847144912193109417990),(272,42041865971316963288470384806440919061),(276,76171514145705173299142825),(281,819750800968704134),(282,1035923583082487942),(283,8560329690578685386918),(291,8707894634869595381927),(294,71335072983974559677186180),(296,41211057919030566017901318223456026772),(297,5030634338930770580604913735426201),(298,70126147164357731277897860),(301,3023191),(304,3726548577904117317637),(307,32038784983802034472189980),(309,7969822195093366579335),(311,314468810202347956455323410452),(313,468430992672604198),(314,102266259734690),(316,14905446628856040955950),(317,7464444227236449161206329462341708),(320,128452353101016640017170444),(333,221503179748899274914328829243059228672316329710108676),(334,21103969149531001200635507301066899462),(335,89767428043307229095829545),(336,1540385005866483719),(337,227052842532902),(338,16980574334),(339,128452426897000134244352014),(340,344405636788797417413142232273192695865492),(342,62871780369240584889786503),(344,9076626847213997645974),(347,36890539414285154468593473806165786772),(350,2810232852145544876683119395121689801402056757),(352,14610298723676822274079),(355,89464348029149190027550728),(356,3300654586388159897199520426408292892664807428),(360,4169450589554852831249),(362,1135044007711547416),(363,8560320698774136848516),(365,1062975419631083653),(366,1400677764939587604),(369,1080969475564830864),(370,1071984270166769830),(376,170427993604115),(379,42041865978753063237561531153825079316),(383,9150301219222755262596),(385,594282856124500891624589729940),(393,1117015317765783711),(398,2832529517943985306995217430966416473591193759),(400,15238406774648604123174),(404,614073876308966544868514119828),(409,32040260880974811062902812),(410,855785096552431766),(414,628946084029451144145503854742),(416,38387564205343481669427208),(423,70126184012810432111771782),(424,42208100649954556505204545626674044981),(425,228702579777586),(429,101709120864280),(439,1044962120431878255),(441,9298023808193998979227),(443,119860794826887),(445,1108009767241474203),(446,7416419872882147139732),(454,911158024905821670478988050469),(455,628948804112468715316786249878),(456,851279847053607069),(458,1139514621251829917),(459,136354073288905),(460,4686022496006085091390),(461,188567922049032),(463,1121523315305283753),(467,9187383865151929393300),(468,8560320698774136848533),(471,191321265004572),(480,1720444882952609823),(483,76171513875466104100561047),(484,614073876308966544868311998485),(485,7416419880578728534151),(486,15238406790594945335351),(487,860288145685758111),(488,1148522920622260386),(490,1391670565684846612),(491,616568497025439362127051956358),(493,1144019871287656606),(494,16913473648),(495,65289410679069454651039877),(506,67103500537907830911664263),(507,887298196832829572),(508,896305396087570564),(509,950348591616016516),(522,112163609419908),(523,20342642999301),(534,113263121064070),(535,126457663250566),(538,103375702624087093423579156),(542,2150158270771005987619294687674374),(556,102762384340328391255310340),(558,1837526928123871308),(562,932334193106534532),(567,126044094007427280969244720),(571,484580867991049773952791543767837090103332),(573,70126110225834137407783044),(584,63473212927221097582787079359668011052),(585,1860056472676327497),(586,911158024979622165820656189468),(588,12654961887705280823366),(609,1085478024269602969),(612,14631461010),(620,22952861790),(635,9334881264245931221140),(672,224307217989731),(675,34896786078918100840399093873020132553307772207108),(681,626473226339342495603443867796),(688,13208364209916567371849),(696,13208364209366676987945),(728,7261835529744121302002566739337252),(731,623994324093810174514053849224),(732,1144046262788087982),(733,8560262142083443769477),(734,1148555905367113890),(738,1639371844329504812),(739,1639370194458083372),(741,8892375604550803497161),(746,1135039063399170220),(758,1144046262788341934),(759,1144046262788145326),(761,8377645419076633698935208963096617),(775,237502699683890),(795,11363649242107861958661),(809,210015244632155),(827,213856219611140),(828,2810165),(829,1878028534149185555),(830,218254266122244),(831,3837337142482669436936),(832,222652312633348),(833,224851335888900),(834,229254953140297),(835,5152341163862081262357426180636820),(836,69825297104951),(837,7527167902863620022422),(838,11843318661460032880688),(839,2793769),(840,7416311777694326096007),(842,2416905),(846,1751958533056086060),(847,124825649438156246720233486),(850,3449113),(852,3514649),(853,3547417),(854,3219739),(855,14093884496543291547703),(856,3383583),(857,9076874545743393079471),(858,3547423),(860,3318049),(861,3219749),(862,3689794711241959579669),(863,3350821),(869,11843278096073809510408),(870,3481897),(871,3547433),(872,262473514905490744721715462148),(873,1783483730447679532),(875,1819512527466643500),(876,1842030525603495980),(878,1824016129241759820),(879,138548264091780),(881,2531609),(884,3547445),(885,2548009),(887,3137847),(890,3547447),(891,1396183508611162150),(898,3547457),(899,3187015),(900,12618050377460757340178),(901,3252549),(902,1639370194458222636),(903,3219805),(904,262474119257666047147497807878),(905,3318087),(906,30830486416546749686530052),(908,3837377681476855341064),(909,3023177),(910,3481929),(911,3514697),(913,229256362475570),(914,3318097),(915,1783483732595425356),(916,3318109),(919,8523251547150365327510),(920,56631627423780),(922,3023189),(923,2810177),(925,3514709),(927,38387453479834795660148768),(931,3837386676580274069542),(933,12618906069084391374855),(934,881506399244266231986032812052),(936,337590517138945240415339765449629993476116),(937,22952075337),(939,107598382910851808959569961),(940,126034354072493372836585513),(941,1134992872366907445),(942,6247244619348885847475056300572676),(944,3416421),(945,1121523316177961144),(947,272378244514577812723161440294),(949,3449191),(950,3481959),(955,4021840617514677665836),(957,6247244619348885847475057709973510),(960,572019281995833382),(961,3481969),(962,68915560935102388437680265),(965,846783027095187594694040453124),(966,136354073264332),(967,1116993323170717828),(968,8560329705973257527462),(969,9076838540037124833391),(970,8560329705973257527465),(974,77075810226508334890238102),(980,1085478024403820697),(982,7416419872882080030870),(988,57732960210173972947656861),(992,14563213336),(1012,224853684822022),(1014,1121523865061089433),(1018,51681744683028),(1025,1121532109115932726),(1031,19647332235247982129446932),(1038,136349240836228),(1040,115461677079162465094197310),(1051,36890539555410923446939129455194587284),(1053,170435509993527),(1059,1387144422915194909),(1061,38387564200836031670525960),(1063,3023205),(1064,108313439240333),(1065,1387141674538803225),(1066,1387141674270367769),(1067,3383639),(1068,468414498119122952),(1069,3383607),(1070,2287643984012358393864),(1072,1071984270166614182),(1073,14093884496544566927422),(1074,2810137),(1075,51679194193940),(1076,170428463505461),(1077,3383679),(1078,69823149563935),(1079,2039872),(1080,7969822189595405762696),(1081,13208364209916567396422),(1082,14563876936),(1083,1474612),(1085,1391648023146627120),(1086,101716973527080),(1088,7047444454062500708488),(1089,3416405),(1090,1112492474403037332),(1091,67101249760377172994998414),(1092,42041703689753284469790917725640695956),(1093,4503148070659668846165739286274198),(1094,1387138925356941337),(1095,314470926191642825358326612016),(1096,279807698323500495343442247728),(1097,828761849185280148),(1098,32039854985043497118449708),(1099,846777897163399315),(1101,846777897163571333),(1102,7010591510957722378375),(1103,42041865968838363126800991596039045268),(1104,6490980194982786978697902001881120),(1105,65287861030954679141466247),(1107,3416373),(1108,101716168220726),(1109,2793781),(1110,1535756613347213332),(1111,306273915075067924),(1112,306275014788022292),(1113,3984965149814424109076),(1114,3837377684774584614932),(1115,279804976653788186213557207060),(1117,3137857),(1118,65289410566464070132859025),(1120,3383655),(1121,1121499673590669445),(1122,11437553318590417354790),(1123,27984953364),(1124,11400556238304780255240),(1125,279804976653788186214161260582),(1126,65288783422205409042309253),(1127,9224412492627606724791),(1128,3449175),(1130,25703465030),(1131,11806488200064138477599),(1132,3449161),(1133,262474420308376188456381071364),(1134,76171182117838041390874820),(1135,10921224649951651635236),(1136,1139514621721690274),(1137,262473514794756239832910438404),(1139,9335097462319832735940),(1140,9335097462319832735908),(1141,1396149973036736550),(1142,5152281742740121736583994464714894),(1143,3514711),(1144,2547782),(1145,66498705451568411452801171),(1147,89464680070542517336350758),(1149,9334881264245931221125),(1150,11437553318590417379366),(1152,51680737902630),(1153,186923755470921),(1154,846777897297813668),(1156,1950092727203282982),(1158,1121496924677243028),(1159,886458763938104537795170590758),(1161,15200626079025269907526),(1162,1130506872711053460),(1163,136904701452472),(1164,3837251568591855321096),(1165,1387137825643986969),(1167,1860056471401144375),(1168,66497856775238581375606917),(1169,1121499673590669476),(1172,9335097462319832473764),(1173,12544830931145294381076),(1174,1720444882952634419),(1175,187468410421256),(1176,163279624413192),(1178,38486598369318),(1179,1950087779065298969),(1180,50579682566164),(1182,19647258394216945212882952),(1183,2398346971950310694932),(1184,945879281988109298831693619220),(1185,176473763946504),(1186,66497856775239681491280019),(1187,65289410679057909577621637),(1188,8523276319),(1189,66499000599473590939918484),(1190,8191075032088595030158),(1192,4523447815050205235386655110742158),(1195,14130714927699797540912),(1196,13577871053491706593328),(1197,108203546837467422882455593),(1198,1720444884831707167),(1199,1612345298226061350),(1200,70126110225834137407889544),(1201,89464679944432381115809817),(1203,99136086640974748803473425),(1204,62870599741582824055120008),(1205,14093884496544566927454),(1206,3137895),(1207,1121523316177813670),(1209,186923755315220),(1210,6308986900),(1212,1121531562515046584),(1213,1121500773102297223),(1215,1657386792460812336),(1216,9076694401758298259591),(1217,170428463505427),(1219,8781695141208258961583),(1220,1117018059497611305),(1221,279807698323500495343442067494),(1222,15200626083974682902576),(1223,7969822193993922060423),(1225,65288783476258500376731781),(1226,13171484235866900856880),(1229,71937838568131166416920721),(1230,8523224525002509770911),(1231,75564874335441879278280861),(1232,3137630),(1234,5131994375935777747448446611333268),(1235,10957861432924001845286),(1236,62870636653088118829883528),(1237,9076843046387410083975),(1238,27919114310),(1239,1022420481855627428),(1241,99135754491495030840434705),(1242,74357461130824696753995911),(1244,3837386678229541511206),(1245,67102393539577835217404049),(1246,614081131044552415654418989201),(1248,8449433044008532385925),(1250,12101519019901194674201),(1251,13208364209916567396390),(1252,8523251547150365376687),(1253,8523251547150365401238),(1254,63477898356985088577031112086896042078),(1255,2031857),(1256,9076816013242291151026),(1257,67102172214685994126139542),(1258,9187307297360724541588),(1259,71939277553794800009076881),(1260,62871559003799854209179781),(1261,1139540462862303355),(1262,572024229194113055),(1263,1135039057156775977),(1264,6494006103054195196039),(1266,314470019275912684102266372134),(1267,188023401332809),(1268,12618545838299545108616),(1269,138553767559237),(1270,815249949449183366),(1271,125355601207437),(1272,13208440776058035019846),(1273,539803519761609985081052635269),(1274,846777897297813541),(1275,614076294861681134167680811156),(1277,13208364209916567396425),(1279,106115557138460),(1281,13134550210374026240036),(1283,13135613061535890161741),(1284,108312969494662),(1285,10330505466592283009044),(1286,74357461157846294518423702),(1287,89464348029139843910148101),(1288,257506036793989633953746812936),(1289,945862056898437423727169757278),(1290,1720444884026376251),(1291,93698687824667323002241079),(1292,2576123542324171682469133957726216),(1293,2398355985746635202580),(1294,1139547059999326365),(1295,76473265944715673285705885),(1297,75264044833085625088704680),(1298,2398355975300804935697),(1300,1860118046267129918),(1302,227053312335922),(1303,4685765761687045447728),(1304,609136625549358428175966994566),(1305,70126110225837986101665990),(1307,8560262142083443261511),(1308,1144046262788169902),(1313,549707643026093256057979797638),(1316,4624924235346818366299457996398740),(1317,8523224525002509566087),(1318,65288783476248604302254213),(1319,7969822189595405721735),(1320,14093884491596093440062),(1321,9076843046387611410567),(1322,7969822190145161560199),(1323,68915560935102388437680260),(1324,5132068668962635908014202881851551),(1325,3383390),(1326,1121526065091354820),(1327,9187519006128649724039),(1330,3837377684774920159252),(1331,463926291855605780),(1333,3383366),(1334,1035925232349929606),(1335,1616862093402554430),(1336,8449437547608159789189),(1337,111225344864159680946511889),(1338,13134590746619634556964),(1339,153934379556869),(1340,9224493560170953719986),(1341,38485054693401),(1342,306277763567206420),(1343,23204081810997127634904827541300480183322350444694),(1344,8449455562006669271173),(1345,74357719601440902302261449),(1346,67103020796438582157107350),(1348,999920078052130897),(1349,8191345279406211408032),(1351,67103094659984316997820566),(1352,32039854985041848588976134),(1353,70126147164355531113824388),(1354,188570405363762),(1355,544758906216522944908151144581),(1356,4501446939737518915604),(1357,7969822202789947973780),(1358,11806208975237504303121),(1361,8117540284314816872607),(1362,1396185707835744309),(1365,111225344864159681416273961),(1367,626464761238852269562731331731),(1368,7416352312290197029012),(1369,9076626847213997572246),(1371,70126220762173494038659208),(1372,65289410679070554162667655),(1373,8523224525002509721750),(1374,1121522214787014809),(1376,1117003217700716560),(1377,7416419872882147139734),(1378,14647174191377277050886),(1379,810740302977540228),(1381,1144046262788145329),(1383,8523251547150365376678),(1384,71335183677961894102401192),(1385,1040457421293019305),(1387,564565947583156974830799167623),(1388,6789194545579406041221),(1392,13134550210374361751588),(1393,824258248953766021),(1395,22952271903),(1396,10330361346455935025169),(1397,9335097462319832539309),(1401,6752269527285920596103),(1402,1121523865061089449),(1403,22951829511),(1404,75564874335441879613825181),(1405,20737392660),(1407,7416383839137124458629),(1411,98966516703367),(1413,1139548160517439645),(1414,1032535084037082625523725967380),(1415,8191070525740255682702),(1416,38387305910391852656607276),(1417,1261043631872221192),(1418,1116979029519540358),(1419,30829305680793252013326340),(1420,609138438975003848568770707606),(1421,19647332235247982129446937),(1422,76775645023141753464930473),(1424,13208440776058035019849),(1425,544759510679549850211432243333),(1428,5030572427419925521217902966153362),(1432,130881457479341632779640870),(1435,2821379143184480994498338360671455288979800212),(1436,423374101181308948),(1437,864795044384989340),(1439,1071983720276615337),(1440,113263121064073),(1441,7969822190145161552008),(1442,11437445230550093045801),(1443,153935184863240),(1448,55616823422432118175875205),(1449,65288783476248604704972947),(1451,1121515618052923526),(1452,7416419880579332563097),(1453,7010586999661312336025),(1454,13134550210374361653293),(1456,70125667467947571359719569),(1457,262474420123940274566078980100),(1458,89464347812967061796225029),(1459,22952075271),(1461,89464347903039054343864345),(1462,98967322140813),(1463,11806488200064943915039),(1464,1387199398966370324),(1466,279807396018245097444260397102),(1467,4686022496006085263430),(1468,11363649245956354228265),(1469,1724914395572043824),(1470,1531279403542552601),(1471,1062975421309026341),(1472,229254952984596),(1474,13134550210374361489413),(1475,1720444884026400827),(1476,99135754491495030840434713),(1477,8191345271156719689873),(1478,2150079035656061487387155575750660),(1480,9297848146915528572982),(1481,14905541226988472623148),(1482,4624845006277499011746055524106388),(1483,13208422760010325221414),(1484,945894393560867997995703713830),(1485,112163609419913),(1486,14942110420226847948804),(1487,3911128627875028762652),(1488,2150185499406134381288769466712068),(1489,6612798422729536300421297610293289),(1490,3911128621274670211078),(1491,1000371008844328908165332082732),(1493,17614096554156082341916899035880407044),(1494,76473302878739515617616004),(1495,2068998919981883341007817906733060),(1496,14093884496544365289527),(1497,36890296020417848186133457440714326151),(1498,11363649248705133256724),(1499,1139511323186667673),(1500,111225344855152482161532969),(1501,7416307274094698725521),(1502,2150190460838805019490860472279079),(1503,74357498236005667501957255),(1505,122105418783589787358388268),(1508,11363487112520941248532),(1509,1720444882952626235),(1511,138553096544457),(1512,138550545940501),(1514,101167217795220),(1515,15680241429891399876656),(1518,1040457421158785193),(1519,16913473662),(1520,7416419872881677353108),(1522,722991138786707769473682939908),(1523,1031427681043259561),(1529,262473817026211143490002370566),(1530,8523224525002711048342),(1535,3911128627875028705308),(1538,55314702688530248192221337),(1540,7748766872050630666602952947998782),(1544,63473212944555885906469026911163572252),(1545,1032478868765091573944182423556),(1546,1116993323573371012),(1547,136349912072213),(1550,1121496922798088324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f241fec0fb05b9 0x229c42387d7078e 0x21b419187e10dda 0xd4440382e9076e) (w 0xd4642285430016 0xaf42ec82191049 0x201c3ad8831076e 0x13943f681990ec6)) (q (w 0x6662cf800b06c2 0x15841d586090731 0x1d14105876d066a 0x20942ec87530f02) (w 0xd2c1c789791062 0x21141a887ef0c4e 0xaf41378806857b 0xd440cc87c901f6))) (q (q (w 0x199c3398845107e 0x15c2a1800b1082 0x104455b834e80af 0xd243c7811f03fa) (w 0x1f520ccc08f0b42 0xaf607380ff1562 0x6140b183f51039 0x61606d81c90212)) (q (w 0x82c113895f105d 0xcd432e886086a3 0x4ba1c7c2271576 0x165c1c743998dc6) (w 0xf1e1ea8308871f 0x48609081230dbd 0x2ada1fac3ff118d 0x177444a443f8b22)))) (q (q (q (w 0x15c43788408893 0x114e17d881c80af 0x2732230c6090931 0x1d14477876d0f4a) (w 0x1ebc3c18a7288d3 0x176443182d90f46 0x2c740fb882f04b2 0x8941d583cf07a6)) (q (w 0x52c081881d113a 0xd245a8864b0fd6 0x212c417414b907a 0x1ebc17d82d31576) (w 0x16c03c8089103a 0x1ac169893c844b 0xf4c19f406b837a 0x12260f18ab688d7))) (q (q (w 0x211a1ebc62707ad 0x182c02f448d914e 0x27ea02fc0fb14fa 0x281c5cf44978bb2) (w 0x196430486330bba 0x1d843d2890312ba 0x136c3a088ef1106 0x4743ef8517077a)) (q (w 0x3fc3ea81cd04a2 0x96224cc00b01ce 0x2ca4144828f028a 0x1922265c3a31616) (w 0x2b642958289050a 0xbec26581150362 0x301455d82510c3a 0x18ac3f5811d0392))))) (q (q (q (q (w 0x187c2b94251844e 0x94457387de850b 0x1264269873310ae 0x2c17e85a70c56) (w 0x210c41184030a86 0x20f433888170cca 0x1f52128c0570cde 0x1e521e4c0ff0792)) (q (w 0x9a430f88610b72 0xd444178c051576 0x134c39988c1092e 0x100c3f5811d0792) (w 0x29421a8c83d1086 0x257224cc49712da 0x1d843d2854d0c12 0x2adc3a088ef03c6))) (q (q (w 0x145c201814109b6 0x2d442298aba8997 0x4642658b2888a7 0x1f540e68af308a6) (w 0xdba08cc0e701fe 0x21ac26b86590832 0x464269873310ae 0xef424c882f044e)) (q (w 0x9441a887df0a2e 0x19bc4218817107a 0x15c00586650ce2 0x4663e388230806) (w 0x5f624a819b02f9 0x1e0c42389030faa 0x1bb437888a71106 0x4f40a086890646)))) (q (q (q (w 0xba43f58057025a 0x25243ef81c9076e 0x2941f842518016 0x19dc16285df0d6e) (w 0x23f44c18af7162e 0x1c1437a88570f06 0x1cf439987390712 0x22c42698a7d03e2)) (q (w 0x25241db82e90806 0x142c12888cc814b 0x3fc1e487d5025a 0x1f7c0e4866f107a) (w 0x2c33888171292 0x94602b86651086 0x29439988c1092d 0x205c41e825109a6))) (q (q (w 0x1994338866f1086 0x1f1c02b800b0472 0x208c08c88050806 0x1924318814a814b) (w 0xca41ca85d1028a 0x210c33787eb1116 0x14ac33888170cca 0x72408e852713a6)) (q (w 0x218c1d58b5a8233 0x15842b386090416 0x176420e88c110d6 0x7dc16c8258828b) (w 0x276a0a5c089180a 0xf3c32a85d10522 0x45406d81a70756 0x2564123402f805e)))))) (q (q (q (q (q (w 0x1e8c01780d5057e 0x52c10585670eda 0xffc3d78089038e 0x1ccc3be84d314e6) (w 0x10742ec8119028a 0x149c4e98b1d105e 0x210c3f585310a56 0x20f433888170cca)) (q (w 0xbe0e4811d0cde 0xbc43881b10449 0xbf408e81c90792 0x19c440b86651086) (w 0x135a017c66f107a 0xcd206ac41d08d2 0x89c59f8b1d0572 0x20f442180d5105e))) (q (q (w 0x1e94528882e81ab 0x20c0fe88ef087e 0xef406a878f09b6 0x20f401787df0a2e) (w 0x19c43378843102e 0xbe41187c70cca 0x98c494822305c1 0x66c29f859104be)) (q (w 0x211c3a987d5105e 0x1bb437988a711de 0x4f40a0832303fa 0x205c17487eb025a) (w 0x36e2ec821881ab 0x216c4c14115876e 0xc2c01e8a910dc2 0x40c0f1881d1162)))) (q (q (q (w 0x208c1948b510752 0x4661e481c905d2 0x11744c18af70d05 0x1014200885b10ae) (w 0xe244238a7d0dc2 0x145428881190faa 0x1f7c1e483b705d2 0x164434488231292)) (q (w 0x20a408a882f0a7e 0x205c1db866f107a 0x208c00580570ce2 0x142c06a88cc822b) (w 0x1bb445388470faa 0x72408a812d0646 0x205c1db89490fbe 0x208c02b86710cde))) (q (q (w 0x1f1c00582e91052 0x294414802f100a 0x15c152800b00ae 0x16642448476805f) (w 0x182431985dd0bbe 0x25741e08659105e 0x23bc3b087a514a2 0x136c1de85170e82)) (q (w 0x23c5ac87df0a2e 0x123437640a5907a 0x4b408483230faa 0x1f7c0e487ad06fa) (w 0x201417483b710da 0x19c43378817014a 0x1f52052c0570016 0x4b4423837d0212))))) (q (q (q (q (w 0x1bb43ef88a70392 0xba41db832310da 0x3562718199100a 0x45620c83ff0fe9) (w 0x1f7c22a84570a2e 0xaf456187ad0a6a 0x138c338881701aa 0x134a06ac5a1011e)) (q (w 0x220c1858459004a 0x3544144119914e 0x29602b800b014a 0xafc16989d90f5d) (w 0x66c28289f2827b 0xb4c09e87af097a 0xa9209ec7eb057e 0x1f1c0178057014a))) (q (q (w 0x1f5427c817c805f 0x220c3c188471206 0x1a2437686f1114e 0x4ec09f812d0646) (w 0x2c17487eb00ae 0x25243ef81c9076e 0x1a341f540a59152 0x1ebc05b80d28277)) (q (w 0x1e3409d82bf05a6 0xadc182853102c6 0x11e42388a03029a 0x134c5cf80e708da) (w 0x1fac44187611206 0xd4c0b884030392 0xba428785150a22 0x25243ef83b70016)))) (q (q (q (w 0x19bc41e80a51152 0x8e41ad86651086 0x15c28587c7005e 0x210c45483b70d12) (w 0xbc11c835b0cca 0x20ba052c0570f8e 0x212c4478b4106de 0xb4c258850f0a3e)) (q (w 0x93c40e87af155e 0x20c0a180790112 0x1fac052805b04ae 0xd6c1db866f107a) (w 0x210c4a487df0472 0x1f1c45480570cca 0x29f203cc823005e 0x1e43ea80ff0712))) (q (q (w 0xba411c835b0806 0x2c3e3802f1152 0x19342fb40799046 0xe1c391870d08e2) (w 0x1af43bc845d099a 0x13743f480230042 0x1e0c47786fb15ee 0xc8c37886f310b6)) (q (w 0x14541db82e90472 0x3c444188a70a22 0x8e1db80db0016 0x134c2688401173d) (w 0x145444180230107 0x2c17483530a22 0x5c43448023876e 0xd6c1db866f107a))))))) (q (q (q (q (q (q (w 0x22a433288430472 0x1e43e38823005e 0x13ec268407980ae 0x1cec4c18af71522) (w 0x1b9c42d88570926 0xe244238a7d0dc2 0xedc03c87d501fe 0x19943378843107a)) (q (w 0xba411c835b00ae 0x2c3e3802f1152 0x252c00640799046 0x28bc25a84bb0702) (w 0x4b4285813d0a6e 0x39c07f82bd0faa 0x1342044c1c9011e 0x220c42384d30666))) (q (q (w 0x10245f940a5914e 0xba4052835281b7 0x4f62888515076e 0x134426e80250da1) (w 0x23bc423830b09a6 0x1bb437988a71106 0x4f4012c2e90646 0x15c28785110112)) (q (w 0xedc43687df0016 0x210c41e83b70d12 0x15c3e086650cde 0xbc454823906b6) (w 0xbe3e380790862 0x1e3203cc40b04c1 0x2a5426d413f906e 0x17f42ef8b748283)))) (q (q (q (w 0x12ac09783e70bfe 0x1e0c28581c50a6e 0x1cf439c87d50d56 0x17c26983890706) (w 0x4a441184e90806 0xbc0ab850f01f6 0x1454337883d0016 0x210c28b87df0a22)) (q (w 0x1202fc0570cca 0x1cc34986ad01ae 0x1cf41c186e90c6e 0x2eaa002c4d314fa) (w 0x6f400284090816 0x1a8c09781310372 0xa72002c0fb014a 0x36c306860b01e6))) (q (q (w 0x8e400280a585da 0xa8206bc00b01f6 0x286a06dc6a30e82 0x1b741c481b91726) (w 0x134c2688409173e 0x36c4538883176a 0x3ec02f843101ae 0x1454005802f02ae)) (q (w 0x199442185110a2e 0x2b4c417405f80ae 0x35e26e87530832 0x35c3a088830105) (w 0x55c07d8023100a 0x19bc41e800b005e 0x199442185110a2a 0x8e02f882900ae))))) (q (q (q (q (w 0xc3417684fd0879 0x5c41c4884702f2 0x1a4a041c0fb0252 0x7403981d50d76) (w 0x1ce0978131037a 0x134c26880030f15 0x1a84441811910ae 0x246c1c380730d46)) (q (w 0xe07d83d50612 0x275c60a8197034d 0x17b420784110756 0x20bc4b4845110c6) (w 0x10643d78ad3098a 0x4c426e81bd00b6 0x1aac42b886b025e 0x20f4421873d0e66))) (q (q (w 0x1342039c5a1038a 0x1cc079c4d317fe 0xc30582e9100a 0x20c3ea80231046) (w 0x143c07d823907aa 0x19bc005802f02ae 0x145c3ef85110a2a 0x20a402b86651086)) (q (w 0x2f9449f402380be 0xe240dc86bf061a 0x134423a8bff08ba 0x36c1ea888309a6) (w 0x144402f80230002 0x19bc421883d0a2a 0x55c07d82390cca 0x6005802f00ae)))) (q (q (q (w 0x13fc2ee8729174d 0x12cc1c6402397fe 0xf8c1f28725061a 0x116c31986571726) (w 0x134c20184090046 0x220c3c187a5176a 0x23bc0dc81bd0dd2 0x219c3a487410e8a)) (q (w 0x2c07d84db12ea 0x17741c3894080bf 0x134c23a8bff0046 0x23bc0dc88830f4a) (w 0x25d443383d50e82 0x2c041c0fb09b6 0x205c337883d00be 0x15c33288430ce2))) (q (q (w 0x201208cc02f0002 0x1abc2eb882f167e 0x516319865312d6 0x1aac44188d10869) (w 0x5143d3879f0f42 0x20f402f88290232 0x19c43378843102e 0xbc07d80570cca)) (q (w 0x15ca000c0010016 0xeb45e1402f885a 0x14441db802480bf 0x4661de8a50804b) (w 0x211a0a2c3810325 0x142c3ea80ff15f6 0x5ec0ba414b89f2 0x5f628b8b3882eb)))))) (q (q (q (q (q (w 0x2e4c36c82c307d1 0x229c3818bb510a6 0xe2407d86a30d52 0x117436e812f0372) (w 0x6e41c480fb012a 0x103204ac5110a2a 0x215c20b870b01ae 0x1a841868727118e)) (q (w 0x4bc1ea84fd0d46 0x20a407d812902f2 0x35e3ea81b90712 0xf8c3a486e910a9) (w 0x3ec43384db0282 0x2ffc463417985d2 0x66609789390d46 0xeec16584fd1621))) (q (q (w 0x9609e80248337 0x15e02b866b0001 0x2bdc3a486f51549 0x13342578b9e827b) (w 0x71e39987170876 0x10745bb846109ad 0x1a0c2a041d58bb2 0x29f454c84050806)) (q (w 0x24e4429819a83ef 0xe241ea8a1b127e 0x1e94329419b8372 0x86626d808311de) (w 0x88e0f58403115d 0x24d2112c8ad09a1 0x23b2123c211083e 0x93e2f484a5094e)))) (q (q (q (w 0x88e45a860d0445 0xcea128c85b0641 0x22d211ac23501b2 0x7ac44642578c1a) (w 0x21a437682dd114e 0x8ec098425981f6 0x24043a4888d0d56 0x3ec17484db07aa)) (q (w 0x9861cd84da84bf 0x1b6409885f30d41 0xc9444681e50476 0xb741ea83bf0786) (w 0x96607d82e904b2 0x88e0f584030445 0x50212cc25904bd 0x1d320a0c517078a))) (q (q (w 0x1cf439c86e902b2 0x134c2a3874c84bf 0x1ba444187610f4a 0x1d04477806300ba) (w 0x3ec26d82610e92 0xa464f7891484c7 0x9d214ec4031165 0x19140c942a1933e)) (q (w 0xade2ac85550062 0x50215ec2111201 0x42415b42c385d2 0x2eb42ac42b78822) (w 0xc861ff82e18aaa 0xc9620882030ab1 0x2072029c0530add 0xca6086810500fa))))) (q (q (q (q (w 0x5b620881fd02d9 0x1bc4366876d0b61 0x2e62199c2e903d6 0x261a1a8c8c110d6) (w 0x8b41504353855e 0x26f2150c62b067e 0x57c04d878d096e 0xd6e0c6819302c6)) (q (w 0x134439e8b310e65 0xe363748b7086df 0x88a1cdc6e30619 0x151418642238b0e) (w 0x1d243a086e9118e 0xefe20788e6875b 0xa820abc66b02ad 0x18ac58c42a1879e))) (q (q (w 0x58c050878c8783 0xf2650e818d0326 0x9d21f2c5e51505 0xccc5a243e795f2) (w 0x22ec4964333876e 0x18ec2828648881b 0x64c54b8ac6882f 0x10fe5e4877a887b)) (q (w 0xe24228c1b9127d 0x116e4ca8a7488a7 0x1cba230c20b1315 0x4740a94469879e) (w 0x6f45084477869a 0x1a3c269448980d2 0x292246c40b141e 0x1344112888301b6)))) (q (q (q (w 0x280a24bc5110a2a 0x12545cf877f0ec2 0x55c28a8511092e 0x12665c9888e892f) (w 0xfac106868104f1 0x1bf447e89830e96 0x229c42d88570d9a 0xedc18586e10dca)) (q (w 0x1e60f582e900f2 0x1b8418582ed0535 0x1bac475429b8d8e 0xece1d9820d11ee) (w 0x9e41838a5b0dc1 0xba40f582bd0d02 0x1d043a542bd8766 0x23443a544a58d92))) (q (q (w 0x129e3d387a10d9e 0xfaa224c5df0891 0x10243ac84b38dfa 0x1fa4340845d04f2) (w 0x23da25bc0f10202 0x12dc1088aa50dd6 0x161416783b70766 0x17441e783e6896f)) (q (w 0x9b41ec43e78c92 0x1b745c943d98146 0x133602e82608997 0x136c277867b0e81) (w 0x20e17689750106 0x1dea1e3c2ed078d 0x13561f58bc90776 0x854211801909ad)))))))) (q (q (q (q (q (q (q (w 0x20c0ab40198afe 0x108e230833e8107 0x2aac2fc84730eed 0x2bc06183f088c3) (w 0x1b3415386fb047a 0x83447e86f110b6 0x19f413c86990bbe 0x2be1db82cf0d02)) (q (w 0x8fa061c4191461 0x2d9c10b8b851742 0x8f63748bc8842f 0x1182153c1cf01a5) (w 0x1ce437487831792 0x11aa230c2cf0e7a 0x6e449e446b845a 0x21ec42344e780de))) (q (q (w 0x10b2277c2e9076e 0x17bc2b585690462 0x144423080f28a0b 0x19441f5451b8a2a) (w 0xb3c39e84610e0a 0x149649780f28a43 0x1cca295c28b0ab5 0x124c489452f94b6)) (q (w 0x12da299c41b095a 0x2e4c09d44b78a22 0x3ca09dc6dd0eee 0x21ac249853d8ca6) (w 0x15063bf877d1106 0x17f409d823d0f11 0x2654501413b859e 0x10dc555423d8b82)))) (q (q (q (w 0x23443c1824509ae 0x1e9c3d087a30d9e 0x162411e8b9f0ca6 0x213c5dc423d859e) (w 0x16242e084af1406 0x124c2ee898c886f 0x9dc5684493895a 0x17e425785bf0eee)) (q (w 0x151e16785891556 0xb02162c2c504f1 0x122a160c3b9158a 0x143425e83b98136) (w 0xa9225ec5cf081e 0x104160450d8cd6 0xfc447b8245070e 0xb3c38286cf07e6))) (q (q (w 0x1bea020c58503d6 0xa8e10982e90546 0x98a160c3050591 0x55c1678171092e) (w 0x22da164c58503d6 0xb243ea83890372 0x14343fb88350f8e 0x55c3fe866f107a)) (q (w 0xa540c742c98cd6 0x2e4294888b030a 0x8c41ff8059089e 0x2c54269807b0852) (w 0x1fac2df830304be 0x72441e85850a86 0x33c1714185823a 0x63c14b807b033e))))) (q (q (q (q (w 0x1e341e480a1162a 0x724294851f0a3a 0x283450f419f8a16 0x14da12fc62b079e) (w 0x18ec12f819f072e 0x8240c28b0b0c3a 0x1fdc3fe87eb152e 0x142c08e81c90a86)) (q (w 0x1c4c1d78ba2830b 0x135c36086c50e1e 0x8944658495043a 0x215c3668783094a) (w 0x1b8437288a705ce 0xe54186825f0532 0x6141c086470746 0x1fac1f081710a16))) (q (q (w 0x21d40f5855f1046 0x161403c8805023a 0xb2441e8835059e 0x1ff43fb81570a1a) (w 0x8720c2c66f0cd6 0x102c1dd80710d2a 0x23dc12284d307d6 0x1b3439d86fd094a)) (q (w 0x6ec37286e7114e 0x1f541c488b7061a 0x157c1648129030a 0xb3c2c2807903d6) (w 0x20f428687f7106a 0x55c33587fd0cde 0x135c237849080e3 0x1e243d386fd0bbe)))) (q (q (q (w 0x1041f8873f0e92 0xef428b8585059e 0x302020c383070e 0x8c402c8ad70166) (w 0x22c0a68b150852 0x1e3c08489208167 0x1ebc2628b8b0166 0x20d41c08041036e)) (q (w 0x20142a1855f0c96 0xc32020c1cd0fbe 0x142c02040b390f6 0x1f0405983890faa) (w 0x1f7c0be83bd0f8e 0x7ac2c2807900e2 0x20f441182cf106a 0x1ff43fb81570a1a))) (q (q (w 0x44a038c66b0cde 0x64c0c7807982be 0x3064948201051a 0x1acc0f182e71235) (w 0x10441f38559130e 0x2b4460a864307aa 0x201431580c108d2 0xf843e3836904b2)) (q (w 0x163c29f87eb106a 0xe0441180711052 0xe243ea81c50a16 0x1ff43fb81570a1a) (w 0x2a8c2f741138cd6 0x15a42b7822d1472 0x2c540a641858c56 0x20120cfc429088e)))))) (q (q (q (q (q (w 0x1bd40cf8185154a 0xb841ff84d30e7a 0x44c43a82b7025a 0xe243ea850b038a) (w 0x55c286864b0702 0x163c29f866f0ffa 0x19ac41180711052 0x3061d180c08227)) (q (w 0x30544ec835305bd 0x142c26280c108d2 0x6e40de87d50f5e 0x96449f8805035e) (w 0x20d41f087c706d2 0x143441e82cf0fd6 0x19bc3fe87f702ae 0x1c4414858f0a7e))) (q (q (w 0x306089866b1046 0x15542ac86470879 0x614214819f162a 0x7242c7853f023a) (w 0xc8453e42018a16 0x20141b282e9128e 0x163c29f87fd0402 0xe3439e42018392)) (q (w 0x13e432284d10aae 0x53401a85588413 0x14da10ec0850822 0x103c22180170a3a) (w 0x109c10e82e1103a 0x14fc08e81850852 0x20120c2c1c90b1e 0x1f54104818509de)))) (q (q (q (w 0x44c06088750402 0x20f432582cf07c2 0x1ff43fb81570a1a 0x20a42c7853f0cde) (w 0x306335882300e2 0x134c2b48a290e65 0xb843c783ff033e 0x44e315858f0a7e)) (q (w 0x78c01881450165 0x44c20881090ab2 0x14fc3fe850b039a 0x103440740318b1e) (w 0x1f541c481b307d6 0x20143e387c10062 0x145c161817d077a 0x1c441480c10fbe))) (q (q (w 0x143441e8823059e 0x19bc3fe87f702ae 0x15fc13140318cd6 0x6e41d88b1a80e3) (w 0x125c58880a50712 0x1f1c03885150a22 0x1d9c1078215106a 0x7ac22d85c10b86)) (q (w 0x1ff40ab82cf0bb2 0x19ac41e87f70afe 0x2e1c5de40718cde 0x230443589f10ca6) (w 0x102c03881290536 0x22d410a85c30b82 0x7ac29d876708b6 0x1ff40ab82cf106a))))) (q (q (q (q (w 0x20bc2ec87f70afe 0x19bc335883d0062 0x146c0ab40718a1a 0x11640318b64814b) (w 0x133452d86c70e66 0x1f1c22980a50106 0x1ff40ab82cf106a 0x20bc2ec87f70afe)) (q (w 0x19bc335883d0062 0x1182031c0710a1a 0x21ac26b86530842 0x17642bf873310ae) (w 0xf4c2df84228107 0x187c29c83e71616 0x30628586130c32 0x13fc2e389570ca5))) (q (q (w 0x2e4c34e87290eea 0x83c12141138776 0x113c3ba805b0d3a 0x135c2fc84190b8e) (w 0x12ac36788d10f06 0x223c3d387a10f46 0xffc23a811314a2 0x29404184d309a2)) (q (w 0xb3c1c483870706 0x44e2ec857f02ae 0x215c4358c1109ad 0x1bec37084d4828b) (w 0x134c2688475028a 0xb3c05280190106 0x5162ec857f02ae 0x23405981e911c5)))) (q (q (q (w 0x113c04587ae811b 0xfcc20c84ab0376 0x1e0c37e84d71556 0x1b8437288a710ae) (w 0x13ec04683bb087e 0x134c26883ff08ea 0xb3c41a80190106 0x17642bf81571046)) (q (w 0x13e4544813a8107 0x72426984d108ea 0x145428887df08c2 0x514041850f0a2e) (w 0x1c403188750226 0xc4417857f0bb2 0x208c3fe87f7106a 0x19bc335883d0a1a))) (q (q (w 0x2a5c40e403182ae 0x10408e815f0d22 0x7341c0818d100a 0xaf428a84b68083) (w 0x40407388350082 0x1f5407d87c701e2 0x24a4428404181fe 0x64c0a6843d0116)) (q (w 0x49c1b28a5480c7 0x18c096878f01be 0x14fc2c782b705c2 0xe040c680411052) (w 0x19bc41e87f707c2 0x39c286882302ae 0x1f1c0e6850b0f82 0xc407f87d501f6))))))) (q (q (q (q (q (q (w 0x1b1a020c66b0ffa 0x53402d824514b6 0xc1a031c0e7023a 0x1bf443588a7125a) (w 0x1f7c1de83eb0df6 0x18e07d87c700c6 0x12ec25a811d027d 0x143c28b85370fbe)) (q (w 0x39c3f5806300e3 0x1f5407d87c7039a 0x28bc402408381fe 0x20a089c7fd011b) (w 0x49e16781eb0b0a 0xfac09fca5b0df5 0x1f7c0a2c517077a 0x44c0938829030a))) (q (q (w 0x208c3fb82cf0082 0x19bc41e850d0c96 0x1f1c28587c102ae 0xc407f87d501f6) (w 0x2aaa020c66b0ffa 0xd443c4850f1512 0xb0446d86c70d9e 0x15fc16783870706)) (q (w 0x2dec52841278bb2 0xb3c00c86811726 0x44c04181e500e2 0x104417857f024e) (w 0x1f543e0850b039a 0x3fc08080f10f8e 0x143401880e701f6 0x1ff43f588351046)))) (q (q (q (w 0x55c337883d059e 0x98200cc66b0fee 0x643e3803180de 0x17e2020c66b0fee) (w 0x1a2c2b985d70a82 0x16fc2e783d3045a 0x14fc2858b0b07ce 0x68419f40718c56)) (q (w 0x28458a818f0462 0x1e342e7825f0792 0x18ac28587eb0a3e 0x11aa041c11d038a) (w 0x51c4da41138c56 0x932093c62b162a 0x286050828d013a 0x15cc32b841911a9))) (q (q (w 0x14dc19f8a390756 0x64c58a81270462 0x44c13a86430142 0x18c431d863d0106) (w 0x10408e80710c3a 0x192c21887eb038a 0x1624286850b0702 0x20d4337883d059e)) (q (w 0x20a429f83890faa 0x55c3fe87f70446 0x20e315866b0032 0x13c4264810311e5) (w 0x38c0b384c8828f 0x3cc39a8bb882cf 0x132429b84eb0956 0x59c0c68103024e))))) (q (q (q (q (w 0x20d40ab82f9119e 0x2c2c2df81cd0a16 0x13cc26441278faa 0x1e0c5dc40e381c6) (w 0x3cc44a8739095e 0x234426c41678b12 0x25742f487a10ae6 0x59c27586330f1a)) (q (w 0x124c41a8299045a 0x18ac0ab82cf0b12 0x63408f8b1482cf 0x233c0a380e3024e) (w 0x17442e7816704ea 0x124c3f58b0b0b7e 0x142c0ab82cf0b12 0x49e3ea81cd0a7e))) (q (q (w 0x1f1c093863113b9 0x20a404187df02fa 0xe0c1c383890702 0x55c00c82230a1a) (w 0x1ff4337883d0fee 0x2e240df40838cd6 0x100425783f11366 0x2c44382871d0d72)) (q (w 0x194439e873904f2 0x144405280f30bbe 0xe1c1c484930a2e 0xb3c2c482230706) (w 0xedc34440a582ae 0x2940418805024f 0x20f40ab80190a1a 0x20d43fe87f70cde)))) (q (q (q (w 0x75441740838cd6 0x1ff441a80a50106 0x14343fb80190b12 0x20e337866b107a) (w 0x3cc20c87930ca5 0x215c435873b09ae 0xb9c18486e10dce 0x1c41ca822d0226)) (q (w 0x18ac29f8493023a 0x229c496830880e3 0xfac37d86fd10d6 0x28458a8192814b) (w 0xe5413a82310c86 0x187431e8113067e 0xef43ef811d00e2 0x1040e680a50756))) (q (q (w 0x10c416787eb106a 0x20a429f883d0b12 0x1f54285862b0446 0x55c00c850d0106) (w 0x19ac33787fd0fee 0x144429080f28083 0x124c11188350082 0x20c41e82cf0b12)) (q (w 0x1fdc0ab80190a1a 0x106337866b0ffa 0x188c28f80e3034d 0x140428382e70f1a) (w 0xdfa038c1570296 0x51e17c88cf01c6 0x1e0c26b84331771 0x29f437086e510ae)))))) (q (q (q (q (q (w 0x9d408982e7108e 0x19242df85d1028e 0x52e29f858902ae 0x90c24583f50d91) (w 0x149c0a6805b018e 0x13242e784c101ba 0x147c28e80bf0f1a 0x82c11881a70346)) (q (w 0x14fc311833f01c6 0x31e0e4811d0c56 0xe941ff85d10a55 0x31c17382f914fa) (w 0xf84038814b1676 0x20a429f85890fd6 0xeac0b8862b0446 0xef43ef81c9023a))) (q (q (w 0x10427387c7014a 0x1434041883d059e 0x1ff43fb81570032 0x1b72038c66b0cde) (w 0x2e4c4ba84fb09fa 0x18f4089827504ee 0x1f7c08e80710c3a 0x1fac41a80a5077a)) (q (w 0x139c3e385890926 0x143404182cf0082 0x1ff43fb866f107a 0x1c633581570032) (w 0xf3c05985d116fd 0x193c25940c78756 0x52e4238a99114e 0x2c4436385df0d3d)))) (q (q (q (w 0x18413b82431726 0xcfc54882750416 0xb9c17682eb0226 0x2a4071814b06f6) (w 0x76406381ab034e 0x134c1ff84010dba 0x1f7c290811d0392 0x1c428785170a22)) (q (w 0x18ac02084e70f8e 0x162424987eb106a 0x14fc2af883d059e 0x143404182231052) (w 0x1ff43fb81570032 0xc22020c66b0cde 0x1c617483b710f6 0x794380877717ad))) (q (q (w 0x2a616780b307d6 0x2e4c0f288c91791 0x1b7409d84390152 0x144429084d30802) (w 0x10441785d903aa 0x124c0418071100a 0x1ff441a82230a1a 0x642c48157059e)) (q (w 0x19bc335883d0fee 0x8c4215856e8083 0x97c282809d103a 0x2c2c30c861d0226) (w 0x57c315850b0fd6 0x129c3404083823a 0x177c319827912ba 0x240c21b823d173e))))) (q (q (q (q (w 0x20c3ef85170a5e 0x20d42d688290606 0xc1407881010862 0xb3c2c484930c96) (w 0x1f1c0e6818d0326 0x20f4285838101f6 0x1f5407381570fee 0x2a143c6409d81fe)) (q (w 0xf9c2e7852707a6 0x2a628587eb0c92 0x44c13a86430141 0x2072059c53f0c3a) (w 0x2a5c0a680a300ea 0x192405485d10b9e 0x4740af81630166 0x7340c681930fd6))) (q (q (w 0x215c0e340a98a16 0x1a04200841f15ee 0xa642758279112a 0x174417d827502de) (w 0xe1c1c086490c46 0x38c1bd81570706 0x1e7c2538c128167 0x1f7c059863112ba)) (q (w 0x150c29f837b0152 0x1fac41a862b013a 0xc0407881010862 0xb3c2c48493060a) (w 0x1f1c0e6818d01c6 0x20f4285838101f6 0x1f5407381570fee 0x2ba04ec55f01fe)))) (q (q (q (w 0x162424982c3048e 0x236c4d340af859e 0x20bc20e85d90582 0x14340578805013a) (w 0xc0418283870706 0x16240ab82cf106a 0x19bc41e87f70032 0x1ff402080f10202)) (q (w 0x1bf45b7409d8cd6 0x100c04187590fbe 0xb3c2d688290606 0x192c3fb85890862) (w 0x142c0c68193107a 0xb3c0a24083839a 0x20c0b080a8815f 0x7342858431031a))) (q (q (w 0x1d644d681aa8107 0x15ac20184190576 0x10c42d688290ade 0x2a641e87f70b12) (w 0x1ebc34084b10931 0x104c1fb80d1007a 0x175c15d82af0906 0x78c0f285730ab6)) (q (w 0x149c0a680631682 0x147c3c685cf0a52 0x162421882cf0a3a 0x734315822d166e) (w 0x1fac07f87d50a16 0x47408982fb01ce 0x2bc3ef80fb0f8e 0x55c41a810101e2))))))))) (q (q (q (q (q (q (q (w 0x2e415d802e80c7 0x143c031402f817a 0x2cdc054802f0356 0xe8c1ca83cf045a) (w 0x1fac315811d0106 0x73428580e70862 0x3ec3e380ff0faa 0x1fdc41e80af0fbe)) (q (w 0xb3c04e808d02ae 0x1fdc00c866f107a 0x1ff402081570a1a 0xbcc4e040638cd6) (w 0x2361a4889c8107 0x2e2a054c34317e9 0xd245ac40b383a2 0x4ee2c983e4818f))) (q (q (w 0xe3a0a2c00f02d1 0xd54062414b8696 0x59e3358228818b 0x5fa014c3430051) (w 0x179c127416986aa 0x5fe2d78b7482df 0x1a1a017c2b3005d 0x15ec3b3418597aa)) (q (w 0x68630e8a12833f 0x7520d1c3a11111 0x12b41a041bf8afa 0x2ee23380ba838f) (w 0x12520eac1c306b5 0x184c59b41d992fe 0x806315831c83cb 0x59a104c3a1112d)))) (q (q (q (w 0x42c05d416786ae 0x8561ca83e68177 0x8020f0c1e103c9 0x42c44241e58b32) (w 0xbc410b42018742 0x215c460825102b2 0x1ccc39c86f50d9e 0x85e29d82130e7a)) (q (w 0x444134800f0469 0xd1c46183171446 0x1c42088c2f30c4e 0x1a84288885b008a) (w 0x4bc433848f0812 0xedc0dc8a7b02ba 0x260c38a84dc808b 0x88e37a885701b6))) (q (q (w 0xc9a112c4ed173d 0x1c42114c21305ba 0x242211ac21108ea 0x29444f287a70c1a) (w 0x216c1e6423d8bb2 0x76e20181da849b 0x13642b4424f80de 0x96636788de84a3)) (q (w 0x2e1445a820d1741 0x182c3048635118a 0x183411d88c484bf 0x1174239829d0aa2) (w 0x246421d80670d06 0x1cf437a85870806 0x25cc39c81590e3a 0x18f407e82748477))))) (q (q (q (q (w 0x183a130c2150c32 0x9437a85b50b66 0xedc174817910d2 0x1ee403e812482f3) (w 0x1f619e88fb0412 0x1bbc08cc5170231 0x29fa104c3b710d2 0x1e2131c2270c56)) (q (w 0xa5412e818f010e 0x2c2c1508289051e 0x98c30c861f03c2 0x1e60e2850b044e) (w 0x195c20486330045 0x23bc44187a509a6 0x136c4ba83e30e82 0x19bc41e883510ce))) (q (q (w 0x55c1c483871086 0x8e33587fd0f8e 0x14134c2ed0e29 0x6c42b80db09ba) (w 0x3cc60a87331106 0x143c288851500f2 0xe041c487d50046 0x42ba82390fd6)) (q (w 0x19bc0208431106a 0x1f7c0bc88050abe 0x1ff40ab884302fa 0x44a002c66b0f8e) (w 0x1e413183950c3e 0x26a412e4023838a 0x187c19f83cf05b2 0x1ebc26281cb04c6)))) (q (q (q (w 0x8c3ea80951582 0x15d411c87fd0fd6 0x20d43e381570002 0x143c113862b1086) (w 0x36c13483088047 0x1e639e88830dd2 0x151402188a70619 0x134426980f309fa)) (q (w 0x305426e801b00f2 0x136c28885150046 0x20d40008005075a 0x19bc2af80410862) (w 0x5f43ef8179100a 0x1f1c3fe81571086 0xbec1fc40058cd6 0x2c742148c150226))) (q (q (w 0x144148ad302da 0x5e40be88050fbe 0x55c02087eb1086 0x19bc33587fd0f8e) (w 0x187419f40058cca 0x147418940238c22 0x69c05e819680f3 0x2c2c2e780790356)) (q (w 0x98410f83d30046 0xe243ea850b038a 0x86204ac7eb0702 0x176441a80010aee) (w 0xa0cbc66b02ae 0x220c03980db0c16 0x8e41c487d501e6 0x20144148431106a)))))) (q (q (q (q (q (w 0x210c0be87df02f2 0x1ca001c66b02ae 0x66c18480f30c16 0x145400183d501ae) (w 0x1f7c0cb850f0a22 0x210c0bc817d100a 0x55c00085771052 0x1994335883d106a)) (q (w 0x1f1c0208005105e 0xe335866f0ffa 0x160c002c66f1079 0x1ce33588350002) (w 0xc2431986790e11 0xf1c17381f714fa 0xf40918095067e 0x128407e842d079e))) (q (q (w 0x89c5698b3f0a7e 0x15d43f5855f0c56 0x208c41a81570002 0x19ac41486651086) (w 0x20bc2be8004812b 0x1ff4039809501af 0x20d43e380410002 0xe33580031046)) (q (w 0x55c33581790549 0x1f7c0be82a480e7 0x1cc40281570006 0xe33587fd0f8e) (w 0x160c41782531079 0x1ce1a485750af2 0x35c29f80fd08d1 0x31c41180731052)))) (q (q (q (w 0xc3f58349023a 0x20d402080010aea 0x9434440738cd6 0x55c41a8843076e) (w 0x19ac3fe8073100a 0x45426140258cca 0x14bc4b940738f52 0xfbc0ba87d4812b)) (q (w 0x6bc0e687050d6a 0x25d426d837d0e92 0x2adc0c0878f006a 0x15dc4178227067a) (w 0x208c0478073107a 0xc40288a9012a 0x20d402080010aea 0x1f7c42183bd0a2e))) (q (q (w 0x1ce0ab866b004a 0x210c16188a901a9 0x10b415c808c812b 0x2cfc5698b1d0bd2) (w 0x25441181bf105e 0x1cc414866f107a 0x210c28b82c3100a 0x1f7c00180410ffa)) (q (w 0xe332866b004a 0x1fda012c05b146d 0x1d440d640419416 0x26c0c183cf00f2) (w 0x1dc05880cf0132 0x41c262810f103a 0x6f43ea87af113e 0x20d443381af0372))))) (q (q (q (q (w 0x201400183e10fd6 0x55c0be87df0a86 0x1ce33587c71086 0x1c0c36e8b9307e1) (w 0x24fc35484fd0716 0xb3c0cc812f1272 0x305403b8bb2811b 0x41c262810f103a)) (q (w 0x6f43ea87af113e 0x144404681af0372 0x1f7c039850f0a2a 0xf8441a87f702fa) (w 0x2014421800302ae 0x19ac3e3866f107a 0xe2c22440738a86 0x1e941f78659070a))) (q (q (w 0x23bc27e84fb0e0a 0x23626d89750e92 0x305447081f9135d 0x145c3ef899d03ca) (w 0x1f43ea81b9011a 0x89c0c08acf0756 0x15d42bb882f0152 0x20d403980010686)) (q (w 0xbcc42181570fd6 0x19bc41e8003100a 0x1ce2a1866b0f8e 0x160c005824f0fed) (w 0xbf441a80731046 0x1f1c337883d0006 0x18f40a340738cd6 0x2bac47083cf04ea)))) (q (q (q (w 0x163c179853f0226 0x19ac43387c680fb 0xf3c4dd888a812b 0x2bac225855a8153) (w 0x30405481ff0ba2 0x1f441785d90afe 0x1e429b83a10fd6 0x30628584c5097a)) (q (w 0xe840608a811829 0x6e40de87d50f5e 0x31e16782f3035e 0xfc4239827f0995) (w 0x1e0c3818aab0bf2 0x4bc49f86a70d52 0x145416785d90afe 0xc9460a40d58a22))) (q (q (w 0x20bc29f858f00fa 0x1f7c063809501aa 0x10c401487f702fa 0xc0ab87eb106a) (w 0x19bc41e88051086 0x19ac03988290f8e 0x25610588a080fb 0x9f455584af1621)) (q (w 0xfcc1d883bb0ca2 0x28443c1870307e2 0x1bc2c486a70d52 0x20d43fb8041059e) (w 0x23844ce882e8083 0x41a18be70afa 0x219c28b87df0082 0x210c0ab87eb106a))))))) (q (q (q (q (q (q (w 0x20f4001880505e6 0x1cc41487c70cde 0x106335807d1046 0xe845f380310fed) (w 0x55c02081b90faa 0xc0398829100a 0x19ac3e3807d1046 0x85405a81a88063)) (q (w 0x1e3431d816314b2 0x143c29b84b90982 0x1f543d7850b0062 0x6d40dc81bd0fbe) (w 0x1f42748041035e 0x1fac3e380731052 0x19ac402800302ae 0x6c455c821a8063))) (q (q (w 0xd1408e81c91536 0xb3c046404189c6 0x210c1de88350fee 0xca441740738366) (w 0x15d42bb878f02a2 0x1cc0008ae3011e 0x20f40ab88350a86 0x2edc3ea83450cde)) (q (w 0xc402087df09c6 0x1ce3358003100a 0x14fc2c7862b04a1 0x176437d882f10ae) (w 0xb3c39f83f10bae 0x1cc41480290fee 0xef4218866f107a 0x1043ef81b31086)))) (q (q (q (w 0x20140188bb70faa 0x145c0ab866b0006 0x210c00180410fbe 0xa6018866b100a) (w 0x188c082823107f5 0x1e3c0d081850676 0x25cc41480830a7e 0x20bc44187a50c56)) (q (w 0x136c0df874111de 0x20f417983e10fd6 0xd1442181570cde 0x208c00188050062) (w 0xf02039c66b0052 0x299c2d6882f0462 0x13a03ec8230a86 0x1f441481ff079e))) (q (q (w 0x2ec40e85ef0022 0xc5c44d81e3020a 0x7244e988e1062a 0x143c28b87df023a) (w 0xc41a2802900e6 0x1fac40282f30cde 0x4633588430006 0x440ab81271085)) (q (w 0x19ac00240298cd6 0x220c10b8222800b 0x6e4079873d0e66 0xb3c2c2848d02e6) (w 0x1c5400e854e8063 0x13742e084090c1a 0x10c4c183230262 0x1aac42b815901b6))))) (q (q (q (q (w 0x1ccc39c88830dea 0x15dc02280f30e7a 0x1401887f70002 0x1f1c21883b7106a) (w 0x144428a801102ae 0x7633588430052 0xb7c214822f046d 0x163c1928aeb103a)) (q (w 0x8a441740318a7e 0x1f5444b89bd0062 0x5cc3d781b9098a 0x1fdc1b382cf144a) (w 0xedc18f83e1106a 0x74414817d0fbe 0x55c337883d019a 0x19ac3e380031086))) (q (q (w 0x17d412640318022 0xedc09781730d42 0x137412d85fa8087 0xf417284250bae) (w 0x26f440e82bf0496 0x9d417a831b020e 0x1dcc57584450e0e 0x162c29f816d17ba)) (q (w 0x8e421887eb105e 0x20a40ad81fb0b42 0x220c42b8434807b 0x1e243bf877d0d56) (w 0x75408389bc808b 0x176402285fb057e 0x2e7c2388479007a 0xbdc26289690a6e)))) (q (q (q (w 0x1f543d78ac10a16 0x10c0d781b9037a 0xc411c80010b42 0x20a4337883d019a) (w 0x143c28a8511003a 0x1f1c0be87df0052 0x441db8003106a 0x76335884302ae)) (q (w 0x21ac0ac825f0d5d 0xbfc0c640318dea 0x142c1d08a970d22 0xf60e484e30216) (w 0x2cc13882ab12a1 0x624067828705be 0x43440e80b101a6 0x22c45e84c5020a))) (q (q (w 0x1c42021c1c909c6 0x13744ad846f0422 0x215c4608783064e 0x1bec37e870110b6) (w 0x1a2428885150b0a 0x12ec25a800c808b 0xc0c29b812d082e 0x138c085850b007a)) (q (w 0x2ebc26e404f8392 0x6c193898300e7 0x85c09686f510ae 0x1344021873d0e66) (w 0x1f540dd817b0f5e 0xfc41f58381009e 0x1a242878515008a 0xb3c2c289490fbe)))))) (q (q (q (q (q (w 0xc1f088350fee 0x742188011076e 0x55c00285f10a86 0x29a027c66b1086) (w 0x21d40b483db009a 0x15d42bb882f0652 0x17c4027800106aa 0xf8441a8543000a)) (q (w 0x441db831f0006 0x10c4335884302ae 0x2a2c006404d803a 0x4b40ce8163013e) (w 0xe8401e8193031a 0x724271810b0a16 0x134c11a84d0807b 0x215c441832709ba))) (q (q (w 0xfc437d86fd10b6 0x4b402187af0376 0x20bc29f858f064a 0xb3c1f08431106a) (w 0x10e3ea87f7107a 0x13f43c1827b0a6d 0xc9c1b786f109f2 0x10c10985d90afe)) (q (w 0x49c28785150a22 0x7242718829076e 0x1fdc41e89490fbe 0x25243ef803d0faa) (w 0x13441480c50cde 0x4400187eb003a 0x76335884302ae 0x1cf439980310e71)))) (q (q (q (w 0xc620189730b0e 0x2f7401d88e91735 0xb92021c53f03f6 0x8ec2eb84191076) (w 0x97c41785110caa 0x260c57b895b0062 0x215c460886b02b2 0x1ce43fb85ad0dea)) (q (w 0x25cc005873d0e66 0x150c2c184030a66 0x208c1db82fd106a 0x6e429240318be2) (w 0xa403781730a22 0x441db88350f8e 0x16240ab82cf0926 0x210c00e8823000a))) (q (q (w 0x42c2a9404d8cd6 0x19f4033867e809f 0x5ec1f54067895e 0x1bec26880f307e2) (w 0x1f6376885b1106 0xe2c36980671621 0x208402787d502f6 0x195420c85d705ca)) (q (w 0x21ac1f883eb09ba 0x1cf4399870510ae 0x8441068a9109a6 0xb9c30582ef0416) (w 0x1f44c18323064e 0x20d441780290a22 0x440188829076e 0x55c16784930006))))) (q (q (q (q (w 0x7441180050b12 0x136026866b1086 0x13420e82130e8d 0x16240ab8011076e) (w 0x210c00e8823000a 0x194267404d8cd6 0x21f43e3802903e6 0xffc20a802d0076)) (q (w 0x20bc29f8bdd11d2 0x40fd85750afa 0xc4414804d0fee 0xedc0018835000a) (w 0x208c42181570022 0xe332866b003a 0x20ba002c1b9025d 0x160c2be88290086))) (q (q (w 0x69a008c4310aea 0x1cdc26f401d82c6 0x113c166841907d2 0xe040e880390f5e) (w 0x43444d89930632 0xd1417987f7010a 0x9cc30689348053 0x1a40de81d68063)) (q (w 0x23dc5ce82788077 0x5dc1f840438766 0x13e39b83f0809b 0x1bf200fc061003d) (w 0x1860268ba50d0a 0xc6109841d0061 0x19610985811371 0x2c82033c0ef0d11)))) (q (q (q (w 0x20f441787590ed2 0x19bc03185870806 0x1fdc00c809d0a1a 0x19ac414866b0ffa) (w 0x64c1488b0a80fb 0x19bc1d0850b0606 0xb3c1de803a8117 0x1f7c3e387af02ae)) (q (w 0x22c0e281cd039e 0x1994421866f107a 0x19ac3fb800301ce 0x4745ca408b80fa) (w 0x81a046c34505e6 0xbcc18c88930052 0x7c0304029868a 0x23200fc403076e))) (q (q (w 0x13c26d40618392 0x145c0d9804f877a 0x7c40280610fbe 0x20a441a80e70a66) (w 0x22c60b87d500fa 0xb3c42189890006 0x7e0ab866b0fee 0x205c0d983bd0051)) (q (w 0xa628b88050ce2 0x22c60b801f10e9 0x19bc41e86650006 0x11402640618cd6) (w 0x20d40208805076e 0x22c823059e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136350784110696),(1,2072596),(2,1261043631738003476),(5,92915846938676),(6,119860593524869),(8,626472620068435589681774403657),(9,138553096519884),(11,119860593524883),(12,139100301885512),(14,67103463518288104782012566),(15,9372085525505777737801),(16,435612606965040863805064487948814198652934),(17,1130507972356915350),(18,8560262142083442728969),(19,4169292959169445568529),(20,189339731911253460569180507496369210719649830462021661),(23,74357461319985226751139983),(24,468430990994759721),(29,2398355979150169415697),(30,76473708581008896813146265),(31,5152348603289343715875113227534486),(32,9150490384702501019801),(33,402913099930017104199648332469714251038724),(34,2765538795472957968363464088019507577387982869),(38,11806208975237974040597),(39,4685896368824548327455),(41,74357498236005667501695111),(43,11342266472),(47,14905446628856175190060),(48,139103523512488),(49,139103724535976),(50,463910897954775081),(51,56494765949345453436042633087356674054),(53,34154847921514998585786385),(56,38385793119740276307787796),(57,6936836647793595563918444554502148),(60,136354408792223),(62,139103523209384),(65,1031424932129742981),(68,189339731844351223809865050178747653888668396543189013),(69,139103523111069),(74,6490980194982786906593577578848288),(78,139100301885501),(80,71335072983972358841933965),(82,314465182133603519358027825172),(83,344406965469079004395566971630473067003969),(84,4503148070054836992469201363058833),(85,5801031618344750597251546052960260),(86,139654889455711),(87,4685981937218273746975),(96,1551071083908164911695358982088233333960845924349082206249),(97,609136625549358419378934169671),(98,76473007604734096521314457),(113,1728667),(114,7748447747163028619411),(116,1823973793681547270),(121,12544263401166254342164),(126,9335097462319832473769),(136,5050889512643045728553145803702424),(137,8523220018653901873302),(140,14093884491596093202463),(144,1135007722082852996),(149,121509860581523),(150,1116980129031184516),(157,9076883578784056991945),(158,4685801793232843481095),(159,2629726),(160,69822679760927),(162,8080394567646404829328),(163,75566387139594359240351927),(165,9408961000904961892502),(171,2072640),(172,3481957),(174,37387757658137),(178,9224371956933029240979),(179,1121522214786998441),(180,9150400305011895771208),(181,549711270910356744918034137223),(183,591805161882311353947127013526),(191,34156176249234388490338350),(194,628947895979257966596365402260),(207,33249260523574189116170278),(209,5132043907440438895658787904135316),(216,7969822190145161576581),(223,572019281996005449),(227,4685981958660025819144),(234,5030582336078359036587660882903185),(236,111225344837133136722001948),(237,454903696216719368),(239,6789226070776596316262),(240,42041440018426925176623520381427433620),(247,11363649248705133297709),(250,4560846800065772634363831888916920453208154133),(256,9335164991572211376281),(258,810742502202318980),(260,38387564200831634094071839),(266,5132068668962635871980456785469597),(270,4706086072897458949499553295024261),(272,42041865971316963288470384806440919061),(274,3911137636723550945308),(281,819750800968704134),(286,314470925970277392872976605222),(291,328793012723589127),(295,454903697290502164),(298,70126147164357731277897860),(299,3837377668280769347604),(300,15975632526148068778020),(307,32038784983802034472189980),(309,7969822195093366579335),(311,314468810202347956455323410452),(314,102266259734690),(316,14905446628856040955950),(320,128452353101016640017170444),(322,9076870067983295602854),(335,89767428043307229095829545),(337,1445712108926181417),(338,16980574334),(339,7674638254518985408648),(340,344405636788797417413142232273192695865492),(342,62871780369240584889786503),(344,9076626847213997645974),(353,69822679785503),(354,122105677222655503727239217),(355,89464348029149190027550728),(360,4169450589554852831249),(362,1135044007711547416),(363,8560320698774136848516),(365,1062975419631083653),(366,1400677764939587604),(370,1071984270166769830),(385,594282856124500891624589729940),(402,8560320698774204096645),(409,38387195256942960648298537),(410,855785096552431766),(423,70126184012810432111771782),(425,8560329707621518287023),(441,9298023808193998979227),(443,119860794826887),(445,1108009767241474203),(446,7416419872882147139732),(456,851279847053607069),(460,169876694179860),(461,1265544484197007380),(463,1121523315305283753),(467,9187383865151929393300),(468,8560320698774136848533),(473,34155880939180379420876841),(476,71334740861516989099909265),(479,9335097462319832735945),(485,7416419880578728534151),(487,860288145685758111),(488,1148522920622260386),(491,75264155684696199169122438),(492,5152237176899039540323917461823620),(494,16913473648),(495,65289410679069454651039877),(507,887298196832829572),(508,896305396087570564),(510,1400677764939816985),(522,112163609419908),(534,113263121064070),(535,126457663250566),(552,2398346971950109368340),(558,1837526928123871308),(562,932334193106534532),(564,69822255308817260636004502),(571,75263602088697212062343304),(573,70126110225834137407783044),(580,257511174986999933356833144849),(585,4685981958660025819184),(606,9335083938325132976273),(612,14631461010),(627,180758892994059742028555821076),(635,9334881264245931221140),(646,2072702),(670,945888953394666222463368790036),(675,275391486826823672731069942729674849655040926194081833),(696,13208364209366676987945),(731,623994324093810174514053849224),(732,1144046262788087982),(733,8560262142083443769477),(734,1148555905367113890),(738,1639371844329504812),(741,8892375604550803497161),(746,1135039063399170220),(759,1144046262788145326),(832,222652312633348),(833,224851335888900),(834,229254953140297),(836,69825297104951),(837,7527167902863620022422),(840,7416311777694326096007),(850,3449113),(852,3514649),(853,3547417),(856,3383583),(857,9076874545743393079471),(869,11843278096073809510408),(870,3481897),(871,3547433),(875,1819512527466643500),(879,138548264091780),(890,3547447),(891,1396183508611162150),(898,3547457),(908,3837377681476855341064),(909,3023177),(910,3481929),(911,3514697),(920,56631627423780),(927,38387453479834795660148768),(937,22952075337),(939,107598382910851808959569961),(940,126034354072493372836585513),(941,1134992872366907445),(942,6247244619348885847475056300572676),(944,3416421),(945,1121523316177961144),(949,3449191),(950,3481959),(961,3481969),(962,68915560935102388437680265),(966,136354073264332),(967,1116993323170717828),(968,8560329705973257527462),(970,8560329705973257527465),(974,77075810226508334890238102),(982,7416419872882080030870),(992,14563213336),(1012,224853684822022),(1025,1121532109115932726),(1031,19647332235247982129446932),(1038,136349240836228),(1059,1387144422915194909),(1061,38387564200836031670525960),(1067,3383639),(1068,468414498119122952),(1069,3383607),(1070,2287643984012358393864),(1073,14093884496544566927422),(1074,2810137),(1076,170428463505461),(1077,3383679),(1079,2039872),(1080,7969822189595405762696),(1081,13208364209916567396422),(1083,1474612),(1085,1391648023146627120),(1086,101716973527080),(1088,7047444454062500708488),(1089,3416405),(1091,67101249760377172994998414),(1094,1387138925356941337),(1095,314470926191642825358326612016),(1096,279807698323500495343442247728),(1097,828761849185280148),(1099,846777897163399315),(1101,846777897163571333),(1105,65287861030954679141466247),(1107,3416373),(1108,101716168220726),(1109,2793781),(1111,306273915075067924),(1120,3383655),(1121,1121499673590669445),(1122,11437553318590417354790),(1131,11806488200064138477599),(1132,3449161),(1134,76171182117838041390874820),(1136,1139514621721690274),(1141,1396149973036736550),(1142,5152281742740121736583994464714894),(1143,3514711),(1144,2547782),(1147,89464680070542517336350758),(1150,11437553318590417379366),(1153,186923755470921),(1154,846777897297813668),(1158,1121496924677243028),(1159,886458763938104537795170590758),(1163,136904701452472),(1165,1387137825643986969),(1167,1860056471401144375),(1169,1121499673590669476),(1173,12544830931145294381076),(1176,163279624413192),(1179,1950087779065298969),(1183,2398346971950310694932),(1185,176473763946504),(1186,66497856775239681491280019),(1187,65289410679057909577621637),(1188,8523276319),(1190,8191075032088595030158),(1198,1720444884831707167),(1200,70126110225834137407889544),(1201,89464679944432381115809817),(1203,99136086640974748803473425),(1207,1121523316177813670),(1209,186923755315220),(1212,1121531562515046584),(1213,1121500773102297223),(1216,9076694401758298259591),(1217,170428463505427),(1219,8781695141208258961583),(1221,279807698323500495343442067494),(1223,7969822193993922060423),(1225,65288783476258500376731781),(1229,71937838568131166416920721),(1230,8523224525002509770911),(1232,3137630),(1234,5131994375935777747448446611333268),(1237,9076843046387410083975),(1250,12101519019901194674201),(1251,13208364209916567396390),(1252,8523251547150365376687),(1253,8523251547150365401238),(1255,2031857),(1256,9076816013242291151026),(1257,67102172214685994126139542),(1258,9187307297360724541588),(1263,1135039057156775977),(1264,6494006103054195196039),(1267,188023401332809),(1268,12618545838299545108616),(1269,138553767559237),(1270,815249949449183366),(1274,846777897297813541),(1275,614076294861681134167680811156),(1279,106115557138460),(1281,13134550210374026240036),(1284,108312969494662),(1288,257506036793989633953746812936),(1290,1720444884026376251),(1291,93698687824667323002241079),(1292,2576123542324171682469133957726216),(1297,75264044833085625088704680),(1302,227053312335922),(1303,4685765761687045447728),(1304,609136625549358428175966994566),(1305,70126110225837986101665990),(1308,1144046262788169902),(1313,549707643026093256057979797638),(1316,4624924235346818366299457996398740),(1317,8523224525002509566087),(1318,65288783476248604302254213),(1319,7969822189595405721735),(1321,9076843046387611410567),(1322,7969822190145161560199),(1323,68915560935102388437680260),(1325,3383390),(1326,1121526065091354820),(1327,9187519006128649724039),(1330,3837377684774920159252),(1333,3383366),(1334,1035925232349929606),(1335,1616862093402554430),(1336,8449437547608159789189),(1339,153934379556869),(1340,9224493560170953719986),(1351,67103094659984316997820566),(1353,70126147164355531113824388),(1358,11806208975237504303121),(1361,8117540284314816872607),(1362,1396185707835744309),(1369,9076626847213997572246),(1374,1121522214787014809),(1381,1144046262788145329),(1385,1040457421293019305),(1392,13134550210374361751588),(1396,10330361346455935025169),(1397,9335097462319832539309),(1401,6752269527285920596103),(1402,1121523865061089449),(1403,22951829511),(1407,7416383839137124458629),(1411,98966516703367),(1413,1139548160517439645),(1414,1032535084037082625523725967380),(1415,8191070525740255682702),(1417,1261043631872221192),(1419,30829305680793252013326340),(1422,76775645023141753464930473),(1425,544759510679549850211432243333),(1439,1071983720276615337),(1440,113263121064073),(1441,7969822190145161552008),(1442,11437445230550093045801),(1443,153935184863240),(1449,65288783476248604704972947),(1451,1121515618052923526),(1454,13134550210374361653293),(1456,70125667467947571359719569),(1457,262474420123940274566078980100),(1461,89464347903039054343864345),(1462,98967322140813),(1468,11363649245956354228265),(1470,1531279403542552601),(1472,229254952984596),(1478,2150079035656061487387155575750660),(1480,9297848146915528572982),(1481,14905541226988472623148),(1483,13208422760010325221414),(1496,14093884496544365289527),(1498,11363649248705133256724),(1499,1139511323186667673),(1500,111225344855152482161532969),(1501,7416307274094698725521),(1503,74357498236005667501957255),(1509,1720444882952626235),(1511,138553096544457),(1512,138550545940501),(1514,101167217795220),(1515,15680241429891399876656),(1518,1040457421158785193),(1519,16913473662),(1520,7416419872881677353108),(1540,7748766872050630666602952947998782),(1546,1116993323573371012),(1547,136349912072213),(1550,1121496922798088324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xd1417985351491 0x1f7c4a488050052 0x39c00f8823008a 0x1f5460b807d1052) (w 0x199442180030116 0x19bc41e8671102e 0x7e030866b0fee 0x6fa014c4b90f19)) (q (w 0x20bc4e980458a1e 0x224c18b846911c2 0x1fac1a282f3023a 0x220c57b806680c3) (w 0x13437d86fd10ae 0x1860308805076e 0x143433780af1079 0x19ac3fb8157013a))) (q (q (w 0x6ac159821480cf 0x151c1d5861903c2 0x29ac37d877d07d6 0x150c3f58805023a) (w 0x1f7c3fb87c7059e 0xa8c1f5407d883a 0x143c288807d076e 0x20bc2d585d9037e)) (q (w 0x19c21885890926 0x39c00c809d00c6 0xb3c3328843003e 0x20f43fb8671102e) (w 0x1f540e6850b0cde 0x1ff407d87c701fe 0x2c2a00cc66b0006 0x30401180a30b9e)))) (q (q (q (w 0x1fac60a83cf0456 0x1e32011c1c50742 0x1ebc25e81d5055a 0x8c40283b70076) (w 0x58440e827506ee 0x6340c9816302be 0x142c16787eb038a 0x145c02740238742)) (q (w 0x114417404f836a 0x30541e781130356 0x285a022c7eb05e6 0x1144028367076e) (w 0x91405c86c710b6 0x1bc2c4881d04ea 0x634411815f02c2 0x13c3ef81c50046))) (q (q (w 0x27dc0f181ff0406 0x1f1c60b850b0742 0x7c3f5800301ce 0x205c16786651086) (w 0x19bc41e87f70ce2 0x282011c0190cd6 0x1e0c37840458ba2 0x12c42df83231772)) (q (w 0xc6c3d7855b05ce 0x39c10180970066 0x524100404f8b12 0x259a02cc0590ae6) (w 0x34c3a287af0e3a 0x16420c804b09ba 0x20f42c481cd0a62 0x11f405140598cde))))) (q (q (q (q (w 0x1640a685370196 0x8bc0b582b90556 0x13c096881d0172 0x1fac29f804504ea) (w 0x57c0b18193003e 0xe840e6818d02c2 0x1a24287850b01ce 0x25243ef803d1046)) (q (w 0x8c5db8805076e 0x20f433888170032 0x210c00187f70cde 0x20ba022c66b0cca) (w 0xf4411804500ca 0x20144a483b70fbe 0x205c3328843176e 0x6433587f70ce2))) (q (q (w 0x2f4119403d8046 0x5bc21384a905ca 0x20740a28017096a 0x4b403c8bbb0d22) (w 0x14fc2c78325077e 0x218a022c0410392 0x17642bf8213172e 0x23044358045105e)) (q (w 0x20141db804d0df6 0x205c16780e70082 0x124c03040418fee 0x72402088230b12) (w 0x210c00f883501ce 0x19c440b82cf0cca 0x64337883d0fee 0x19ac01e87d50046)))) (q (q (q (w 0x18ac0c240418006 0xd14041878f105e 0x6cc39f88050bb2 0x1f7c28b83bd1292) (w 0x8c01e87d50082 0x210c00f800301ce 0x19c440b82cf0cca 0x19ac337883d0fee)) (q (w 0x143c04440198032 0x25241db87df0d12 0x19bc332883d1086 0x22a40ab88230f82) (w 0xc07d87c70032 0x1bec010401f8cd6 0x23f4376885b114e 0xedc1748b1704f2))) (q (q (w 0x269414c813d0d02 0x20bc29f80fd0043 0x20f42c1857d1052 0x39c16187df0cde) (w 0x15d40ab87eb0472 0x40407888350002 0x3fc3ea850b039a 0x3ec3e380191152)) (q (w 0xa9400f866b0006 0x17a4216401f8cd6 0x2bcc5698b3f163a 0x160c41488050cca) (w 0x208c41e857d105e 0xb0c01087de8047 0x40407887eb0472 0x20bc29f80fd0a16)))))) (q (q (q (q (q (w 0x20f42c188290afa 0x19bc01185751046 0x1f540e6801f06fa 0x407d87c701fe) (w 0xc0738019106a 0xa9433587fd02ae 0x9242b7401f8cd6 0x18643c682a9084e)) (q (w 0x2c2c417846d0c22 0x7d4181857708ba 0x42ba82211052 0x1f1c34485110a2a) (w 0x58c4e7883d076e 0x39c28581c5031a 0x20d40ab89490fbe 0x19944218343100a))) (q (q (w 0x7c43e8c170742 0x19ac00180190472 0x1ebc23e80288043 0x208c27480270a6e) (w 0x6340c981630042 0x143c4e781c5107a 0xedc4a486890fbe 0xe8428586651086)) (q (w 0xd0c3e38c17100a 0x8e400180e710fa 0x7c0ab866b0032 0x1f7c0e281a28043) (w 0x210c17381410cde 0x13dc3328317100a 0xc07383a10a16 0x8400f866b0032)))) (q (q (q (w 0x1c141c083ee8047 0x13744f68749062e 0x201420c8055076a 0x1ebc3c7847b05a6) (w 0x29c0d781d103f2 0x2f8404780c50fbe 0x208c0b487c106fa 0x3dc337883d0022)) (q (w 0x8401187d5182e 0x55c0008575003e 0x20d400c800301ce 0x2a8a000c66b0fd6) (w 0xe641854003896a 0x7c43ae401185da 0x2c3200ccbb5061a 0xb141f8401f914e))) (q (q (w 0x6aa010cb9307da 0xfa011c51f016e 0x157c1a5814b03be 0x1543ca4027844e) (w 0x15ca014c59707ae 0x2e4a01eca390936 0x9e400c403f8596 0xe141c586d68033)) (q (w 0xfb401f83f28083 0xfc1328278807f 0x59400b40218042 0xcc01680ce807f) (w 0xf0c10688ea8067 0x13605880ce808b 0x2de2027c361073d 0x189c401405990f6))))) (q (q (q (q (w 0x3d41cd813480c3 0x101c2a640638712 0x2c4a033c58703da 0x18a03cca5b0d42) (w 0x1e203ec1b903d6 0x160401840798a2e 0xfb4165805e8063 0x247a020c04107e6)) (q (w 0x3a4020405f8a2e 0x3022002c1b9000a 0x1062ec88c110d6 0x258a044cb5d04cd) (w 0x1aa43668703012a 0x2992045c2cf0d4e 0x2242046c1eb0b0e 0x15a204ac2cf0afe))) (q (q (w 0xd643ff40978b2a 0x27e1068b8c813b 0x216c3338aa51089 0x1d6c16783eb0df6) (w 0xd843fc83dd013a 0x2741db8bde813b 0x147c5478536813b 0xd3404e88068143)) (q (w 0x28e07f880e813b 0x158c0f185390aad 0x29e366876d047e 0x2be0f48405115d) (w 0x189429f858d0ad1 0x177c2ee817e8167 0xef431986350cb2 0x156205dc95d0a2e)))) (q (q (q (w 0xb42db40bd8b1a 0x30600087ee805b 0x7ac5be88ab1119 0x15ac33385b8818b) (w 0x31e312858d12de 0x17ba065c1bd15d1 0x3362b78569056a 0x28c2067c06f168d)) (q (w 0x436f40d38b2a 0x35e2ce88dc81ab 0x12069c62501a5 0x352002c7050d56) (w 0x1dc026400d801a 0x16542138a3281b7 0x3ac0f5801081d3 0x3ae49882448023))) (q (q (w 0x28c2031c1b900c5 0xdcc0c9405380a6 0x14fc05e40ef8316 0x115c25d85b6817b) (w 0x20c207ec41105b6 0x3fc0524113922e 0x2a72052c7d70eb6 0x4240a640ff836e)) (q (w 0x48e5378570822b 0x48a093c10313a9 0x1dc437a82130dee 0x83c0bf41238ae2) (w 0x1e0c4e38a150bf2 0x144c28c88c110d6 0xfc439f86fb0e02 0x4b616781b5077a))))))) (q (q (q (q (q (q (w 0x15fc1db82130479 0x1bd43b5890e825f 0x50638d8bb8827b 0xb20a4c1b511ad) (w 0x7f42ab85590902 0x1e9c09e87a0805b 0x121c29b413d8caa 0x18244c5414b88fa)) (q (w 0x5461db85d9027a 0x1fe20abc2b90bdd 0x1474009415b85aa 0x10a45df40038006) (w 0x248c42041618c56 0x14fc0ff85570526 0x55c2b541658b1e 0x51c18b832f07a2))) (q (q (w 0x3920b4c2f30c56 0x39617983170662 0x14fc0ff816505ad 0x261c15c833e82cb) (w 0x5a20b5c62b045a 0xdc400b842d0b96 0x18ac3c8833f0942 0x5400782f30a7e)) (q (w 0x38406e861b04da 0xcbc18b4169898e 0x5a0b6c2f306e2 0x105409dc5d50276) (w 0xc3c2ac85570902 0x18ac0a389cb0726 0x186c13680090a7e 0x15aa0a3c4c701c2)))) (q (q (q (w 0x3740a3816d02d2 0x10b20a3c53f0c56 0x12842dc80170b96 0x190400787910ad6) (w 0xbcc0a386230b7a 0x9c400a862b0a7e 0x120409d416984da 0xc441d485590aae)) (q (w 0x5a407280d91396 0x18f41ba864106f2 0x9b40a3862306f6 0x396179853f0c56) (w 0x8b413a8aeb02c9 0x39400a80090a7e 0x155c2e681568277 0x188c13a83110cbe))) (q (q (w 0x3740b5833f0676 0x39400a82f301b2 0x4ec2b587910942 0xc6a06ec62b0a7e) (w 0x51e0ff85570526 0x21041df863b002d 0xd1c070842d0c46 0x51c13a86b302d6)) (q (w 0x1e442b584a101ba 0x3c00a80e50276 0x56179853f0c56 0xc6c13a84c913a1) (w 0x10b41d485cd08ce 0x1c10183250aae 0x17541c98274802f 0xea420981470636))))) (q (q (q (q (w 0xc9400b85590aae 0x77411883f90406 0x18ac2b58569130e 0x5e00a82f30a7e) (w 0x80c50481610829 0x118c2ea88dd0aae 0x18ac2de86230992 0x400a82f30a7e)) (q (w 0xfda06ec0170bc6 0x156401b83a902c2 0xbcc29f81ff028e 0x18042aa40e1802a) (w 0x188c2648463082a 0x1542dc833f06f2 0x18ac0b082310f22 0x5c00a82f30a7e))) (q (q (w 0x9d400080150dbe 0x175206ec0e101ba 0x15642ab84130c02 0x5c29f80dd0406) (w 0x10b206ec0e10002 0x1e4402a83f9064a 0x37411685e902d6 0x5c00a82f30a7e)) (q (w 0x130415340158182 0x58c28e8b0e802f 0x22e04581348183 0x61206ec5170e7d) (w 0x38617988930f3a 0x396083810f01a9 0x41e0a481b51285 0x5600a858d1081)))) (q (q (q (w 0x52045c06f0115 0x23c419340158002 0x8e0e58022821f 0x2a204bc625012d) (w 0x15f402040a98386 0x31e29f80c68083 0x382074c45f01d1 0xb3424440e197aa)) (q (w 0xee166803a8277 0x3f2057c101015d 0xa2c0c94087810e 0x14da077cb6d01de) (w 0x25243f040038006 0x58c0af800c81fb 0x2f740fd8254801b 0xdac19141018a7e))) (q (q (w 0x6ec54e414786da 0x3761de80dc82af 0x20c200ec1c10039 0x84c47b41618ae6) (w 0x20ac3fc8831053e 0x5962ce85a50b2a 0x20643eb875b0145 0xba40d781d3039a)) (q (w 0x1b7c01b834e8147 0x4e406c896100aa 0x3662bb83dc806f 0x4e641c857d00ad) (w 0x4620b4c673107e 0x20643f080ad1342 0x5a441286750f5a 0x13c41f88451062)))))) (q (q (q (q (q (w 0x1fe427286730cce 0x1ffc5e8826e8233 0x15dc415816702db 0x21141ee8057100e) (w 0x199c57a88191062 0x13842d28675122e 0x5ce3e487f91072 0x5b209cc1391049)) (q (w 0x20ac29f802d0202 0x21bc02b88450b06 0x165c0138667100e 0x20e42f881391062) (w 0x5cc41287c90ff2 0x201a013c3dd0232 0xb4014810102da 0x15d42c1882b0a7e))) (q (q (w 0x4a409c80571062 0x21bc01387f91072 0x199c422867307ba 0x5a44184029904a) (w 0xa43e484e5009e 0x1b7a014c7f9104a 0x28c3f08b4304d6 0x59c04387ff0412)) (q (w 0x23c1db85a509c2 0xe9c051800a805b 0xb4415803701b2 0x20c42d284e11072) (w 0x2bd44038173076e 0xa427085a5122e 0x21bc1ee8673108a 0x2e3fc80270cce)))) (q (q (q (w 0x134c02b854505b9 0x229c4418bd1111a 0xd8441c8aa50dda 0xd5c3ff835d1032) (w 0x2c1a5880702b6 0x1a22005cbdf0ff2 0x199c42283b70a1e 0x20fc1678058804f)) (q (w 0xba41db800b0ce6 0x2bdc53b86828053 0x215c352845d1306 0x1bec37f851110b6) (w 0xb3c0e383eb0d12 0x11b441c83dd0b12 0xb6005806f076e 0xde260803b0f61))) (q (q (w 0x297407b824f1055 0x142423f84850fae 0x13e00580311062 0x892016c02d17bd) (w 0x20ac4f5890302ba 0x1f2202bc4311072 0x25bc415402d805a 0x1374341841900ce)) (q (w 0x144428a860d08ba 0x215c52d89830646 0x82c108876110b6 0x4cc42e86a30d42) (w 0xc4418806f1072 0x134529882a80cf 0x64c07380e5049e 0x1ec43eb862d0136))))) (q (q (q (q (w 0x6bc0de81b90a6e 0x1e401b87e100ce 0x1bc2368027076e 0x2c01888310c4a) (w 0xb41c087c9009e 0x27ac220402d97be 0x20c437f876311b2 0x20fc2c48a1907e2)) (q (w 0xedc21884ab097e 0xde00582cd00da 0x13629b81c901f9 0x20ac42587631061) (w 0x1bf4441890307ba 0xb3403683b707e2 0x9c272804d09f2 0xde27280370016))) (q (q (w 0x1f845278b5301a9 0x1360e88a4d1292 0xd642728667108a 0x1bec1738a2c809f) (w 0xe0404883eb1326 0x14240c9815514aa 0x6ec0a587d70216 0x1ec41668037035e)) (q (w 0x199c42283b7009e 0x8e401684e506b2 0xb601384310016 0x7645e581ed013d) (w 0x55c4c182450486 0x1b3c435878707d6 0x1c7c2e187050dea 0x110416887210e2e)))) (q (q (q (w 0x1d8c41589eb0e32 0x1624258884b1062 0x1b41db84311072 0x139400583dd059a) (w 0xdc02687b0806f 0x13941ac8667108a 0x17040a089c4809b 0x107c341845d095e)) (q (w 0x144442c80f901da 0x20e434489eb049e 0x124c1db806f0862 0x13e41582cf0b12) (w 0x105442c80070185 0x14fc2c688dd07fe 0x19cc41f8589009e 0xc7c11c8877005a))) (q (q (w 0x20c4312806f0862 0x21a2016c00b0062 0x20e401680c507fa 0x228a016c3b70016) (w 0x3cc51880e71356 0x1064312853f0b1a 0x137441885110a2a 0x8e441c806509b6)) (q (w 0x23bc42387d7063e 0x1bb437988a71106 0xedc005882b154a 0x1ffc16187e105d2) (w 0x13e01687c9009a 0x1d5c0218a030b89 0x1d6434286cd03de 0x1bb437888a70ec2)))))))) (q (q (q (q (q (q (q (w 0x7ac2c382e91072 0x9e401440438806 0x1a043bc8043008a 0x100c45780f10fd2) (w 0x91c057804f03d6 0x1f2402687ff05d2 0xa60058839005a 0x25bc058822f11d9)) (q (w 0x10643d88a3100a6 0x4cc26e81af037a 0xf8418f86a911de 0xb62c6853f0c4a) (w 0x82c2b585d71761 0x1e9419183270c16 0x14fc2c6802d0de6 0x1f8431283b70c96))) (q (q (w 0x1d84570402d80f2 0x27c16381e70d92 0xc8c193860d05de 0x11c402b40438b0e) (w 0x23bc48189c509b6 0x1bc437988830e3a 0x3b420d80430dda 0x161c127885901f2)) (q (w 0x20c4016882b13d6 0x13943e4803100de 0x8e441c83b70052 0x9e01384310016) (w 0x2f7a014c1cd0eb5 0x1834457402d804e 0x9c40c4031811a 0x10e1a6835f100e)))) (q (q (q (w 0x1a22022c0c9017d 0x1363f08807078a 0x175c02482851495 0x189c4188b410dbe) (w 0x54c09381b1111e 0x10c2c4804d037e 0x199c42284e5104a 0x2c43783dd059e)) (q (w 0x1b7a027c5350956 0xf2c01f80578362 0x25744038631069a 0x3fc37d886b00be) (w 0x13c25d84c50f62 0x14b443784e50016 0x145c0ca85350a52 0x20aa01fc667108a))) (q (q (w 0x220c07380b312e6 0x6fc37e814f1062 0x1ec441280ff0086 0x12e424d849d096a) (w 0x29429a84e5007e 0xb3c33388450a2e 0xfe005886f07ba 0x13e3d8813f01fd)) (q (w 0x2ec41540658972 0x1e9421680b31772 0x47c41885d70f06 0x6fc447874511de) (w 0x20942c484db009a 0x13628b8195059e 0x201c1a689471839 0x1ec407f86fb00be))))) (q (q (q (q (w 0xfc032804d098a 0xb3c2728517014a 0x12ac005886f07ba 0xfe33388450a6a) (w 0x12ec084800d0319 0x20941c0875b096a 0x201c36f8027145e 0x211408e811b022e)) (q (w 0x21bc1ee82cf0cce 0x3629a852d0016 0x13941a683cb00ad 0x63c05c83d8809b) (w 0x58c00e8381110e 0x1a440738b0700e2 0x51417e88450dbe 0x58c04e401d900e))) (q (q (w 0x7400381b11486 0x12ec2628145009a 0x19d433384e5179e 0x2c43783dd059e) (w 0x7629a85290a5a 0x1b7c04880c91299 0x212c30f816080af 0x1d402487b10676)) (q (w 0x189c4e98a3900ae 0x6c4403805b1682 0x10c0138153029e 0x139411c801d104a) (w 0xb3c33388450ce6 0x14a4005886f07ba 0xf200ec00d0a6a 0x274c0248a4b0c3e)))) (q (q (q (w 0x6c4403894d08ca 0x20c40308153029e 0x1b44258043004e 0x12e425a87b1104a) (w 0x1f84006801d093e 0x19cc27287ef007e 0xf741678667108a 0x14d4294800b10de)) (q (w 0x2844c78044801b 0x11dc4e983350356 0x201c3f0811d069a 0x13941d583b7077a) (w 0x14b4333884510de 0x2aca00ec5350a52 0xdc425880700c2 0x1d402488250f62))) (q (q (w 0x16c08286df00f6 0x13940a9814f0362 0xf741678667108a 0x21dc1ac800b10de) (w 0x4bc0898824806f 0x46c5c880ad004e 0x21bc005800f000e 0x3e333884507ba)) (q (w 0x20c408b80ad025d 0x2c1ef89170dbe 0x21141ee886f09ca 0x3e1ac800f0cce) (w 0x21bc00780271049 0x264a007c667108a 0x201c01ecc1d05e6 0x21dc1ac8037001e)))))) (q (q (q (q (q (w 0x139429a801d001a 0xd64272803c801b 0x3c403401d90ee 0x1bea007c877003a) (w 0xef407f801d80be 0x2c4378667108a 0x170c0498280807b 0x78c055882b0702)) (q (w 0x2b400d80831136 0x201c60e82f3121a 0x1bec38086b1007a 0x1f843d883bd01fe) (w 0x7240e881370fae 0x21dc1ac800f039a 0xb3c33388451072 0x3e005886f07ba))) (q (q (w 0xef400dc0ad0149 0x21140e681c90fc2 0x21bc1ee82cf0cce 0x13a01ec00f0016) (w 0x294084815500fe 0x30743f080ad077a 0x2114272811d069a 0x21bc1ee82cf0cce)) (q (w 0xf601e800f0016 0x137c3d8841916c1 0xfe3f080ad01fe 0xecc2c2817f0ead) (w 0x104428885151056 0x106422b84df07fe 0x45c36f85bb010a 0x20940b2803f0236)))) (q (q (q (w 0xedc00684e5004e 0xf741678a2f0706 0x23bc37687610016 0x2a9442d86fb0de6) (w 0x2114007803d100e 0x29a007c86f0cce 0x84c16781510b7e 0x45201ec57f0bb2)) (q (w 0x10a436f403f810a 0xfc0a684550206 0x17c4a287e08087 0x91436f86c70256) (w 0xfc021805b00f6 0x161402c83810eb6 0x139441580e903d6 0x3c006800b059e))) (q (q (w 0x5941db80a305d2 0x199c4228027104a 0x3ba01fc3dd10de 0x111c21380bd0256) (w 0x1ec0a186df01a6 0x14fc04e821d0086 0x8e4312803f12f2 0x3433a84e50016)) (q (w 0x28c18f82fd001e 0x9c4128165076e 0xf744378667108a 0x1bc401e882a801b) (w 0x344188b450666 0xedc013882502ca 0x21141ee886f0016 0xa4026400d8cce))))) (q (q (q (q (w 0xeac17382fb00b2 0xf7416783350676 0xd34313800b10de 0x132013cabd1056) (w 0xfc43ad81af024e 0x1c041a682cf07d6 0x9c10588f70d9a 0x21bc55e882b0016)) (q (w 0x724026402787ba 0xef419c87e105f6 0x211443780270756 0x9e1a686270cce) (w 0x7240d8898f0dbd 0xce419a87e105f6 0x22ba014c3ab077a 0x297c41589eb03d6))) (q (q (w 0xcec173884b1062 0x1d4024804b0f62 0x54c02d88250c4e 0xfe1a6814f01ce) (w 0x1d6c10586cb07d5 0x1b7c17d81030676 0x53c0d8805b007e 0xd3431382cf02a6)) (q (w 0x6a01fc8250b12 0xa401f81cd0392 0x201c313834d004e 0x199c42284e5001a) (w 0x2c43783dd059e 0x176406e400d801e 0x21c40d788310fc2 0x1b7c024898f0462)))) (q (q (q (w 0x38419d8105021a 0x19d4272862705e6 0xf741678667108a 0xd64007800b10de) (w 0x1f8200dc00d10ee 0x6bc0e483f1003a 0xedc00583dd059e 0x2114437801b100e)) (q (w 0x3c00680370cce 0x3e2ec8122801b 0x1674462803d0de1 0x3c09e882b0c16) (w 0xedc10985d90afe 0x260c53b8072801f 0x1bc43538745064e 0x6ac06f81a88037))) (q (q (w 0x10a405a82b90dbe 0x18942b780c70ad6 0x7629f81cb0b2a 0x33404b805302dd) (w 0x74105810f0832 0x2c11c853f064a 0x165431283e1063e 0x94121401d8396)) (q (w 0x11fc5194025821e 0x18340444027889a 0x141f58323028e 0x13743a487050dea) (w 0x84410680270832 0x744158585004a 0x14dc00d86cd02b2 0x143c28a81cb098a))))))) (q (q (q (q (q (q (w 0xec34487e10f62 0x16541b182fd1292 0xedc0078831122e 0x1f2411c88390c96) (w 0x10c41f0831f001a 0x2c16785f109c2 0x2092002c3dd17be 0x164378005005a)) (q (w 0x494398899d1061 0x1c4ff839101c2 0xc5c3eb81e30012 0x39c07b890d14ae) (w 0xd1c31387c90fde 0x3e415887705e6 0x1bc11c882b03b6 0x343e4800b104a))) (q (q (w 0x1f8200dc005100e 0x82c58987b11336 0x206435982bf059a 0x27fc1c882450482) (w 0x243418b87d703c6 0x1b1c09880e701ee 0x16043a988570d42 0xbcc00d80151062)) (q (w 0x189c3f78877068e 0x20940378005100e 0x5600687c90016 0x6e3a98865019d) (w 0x343e4800b1062 0x78c441892a803b 0x9609a8a110d46 0x30456580170025)))) (q (q (q (w 0x8c402880550ad6 0x189c0668b571682 0x14fc2c68005100e 0x209400a801d0cce) (w 0xcc20a40278ce6 0x12e405b867311ba 0x1f5c3f0802708be 0x6f40dc81b50f62)) (q (w 0x14fc2c6800d0f92 0x6bc4128015003a 0x29e427a8b22804f 0x3bc071837b038a) (w 0x1f5c1c080350322 0x18c186820505ce 0x78c5b6828f0616 0xffc27c80bd14ba))) (q (q (w 0x229c44184d309a2 0xf8401381350d46 0x8e400e853f10de 0x1bc00288070c4e) (w 0x3ec17e800b104a 0x7600a800d0f92 0x20ac4f581eb0061 0x2c00a80fb003a)) (q (w 0x56412800d0f92 0x23439e860d126d 0x7607d81eb16fa 0x161c5b58b810d91) (w 0x27240238880804f 0x61c1c880e50562 0x139c3d887d7039e 0x2414486838100d6))))) (q (q (q (q (w 0x189c3f7802703c6 0x7443b82f3068e 0x14403800d0f92 0x16a4007800b059e) (w 0x21bc1ee86730c5e 0x8e400e8877068e 0x209400288070c4e 0x5400687c90016)) (q (w 0x1b1c4b1400f9056 0xcec1d5820b0082 0x139a00ec2cf0672 0x9e3eb875b01ea) (w 0x16340b58231018d 0xe041a389f48053 0x3dc27388771422 0x1bc3eb80270372))) (q (q (w 0x2f441a380e0804f 0x20c2016c62701ce 0x940ec858d13ce 0x189c045861f09a2) (w 0x1a8c44182cf0b12 0x1a9c3c186a110ae 0x2c012c06f026a 0xf8401687c9104a)) (q (w 0x14403800f10de 0x5c3454031801a 0x8c1a9802f1682 0xcb419580c712de) (w 0x6c418858d0ec6 0x2c30f82f30ffe 0x1ec42f888250c4e 0x21bc0b88031037a)))) (q (q (q (w 0x144038015001e 0x33200bc00d0f92 0x31c1978023085a 0x14fc3b1816b0052) (w 0x21da011c6270b1a 0x20c400e801b068e 0x189c00588450046 0x6f43d885f1104a)) (q (w 0x3c43781710062 0x1f240028807002a 0x563338017001a 0x5e1678589004d) (w 0x543f081b50049 0x2c016801702e2 0x201c007886f07c2 0x343e48825000a))) (q (q (w 0x1bc0838bde802b 0x2094005886f059e 0x9a00dc00d0f92 0x761a382f314e2) (w 0x1e0c26881d909b5 0x1a9c0b8888310ae 0x33c00b86a30d42 0x48400e87ff17a2)) (q (w 0xb3c00a801b0fc2 0x343e4800b0b12 0x201c007886f104a 0x22ba007c3dd000a) (w 0x76426b401584ae 0x220c42b878909a2 0x91436486c70d9e 0x113402d841900fa)))))) (q (q (q (q (q (w 0x7ac00a83ff08ae 0xa00bc2cf0b0a 0x13442df84f90772 0xffc2708883003e) (w 0xf742c281eb002a 0x6e00784c50016 0x1d04122805b13d1 0x1f5c3f0801b0d92)) (q (w 0xffc0d781b9036a 0x1ec426282cf002a 0xf740f585850276 0x2c00687c909c2) (w 0x845ef401b801e 0x761ee88390dfa 0x645b185db033d 0x1a0400e88a7176a))) (q (q (w 0x54205883905da 0x131400b85951062 0x3c270813b0f62 0xb3c00d8a1100ba) (w 0x1f240f583dd0b0a 0x7200bc00b001a 0x44340891b114e 0x6c508805d002e)) (q (w 0x1f2400a840b059e 0xf742c281eb001a 0x10ba008c86f0016 0x115c226802b017a) (w 0x1674270845f0976 0x2f5c3534015800e 0x1ec42ae80cb0b7e 0x15fc2ec80810056)))) (q (q (q (w 0x35c29f8831069e 0xb3c2f88007002a 0x211400583dd10de 0x3c270859d0cce) (w 0x343e480111056 0x220c435853c800f 0x2543bf877d0842 0x15fc16788390bf2)) (q (w 0x1dc21740158bb2 0x34422b844d0946 0x4ec3d884c5039e 0x78c5b682050506) (w 0x15fc00a85bf0aba 0x8e429c853f1062 0x21bc17e83dd0016 0x13842ce8667108a))) (q (q (w 0x20ac00687c9001e 0x2a4c00381710022 0xbf40058239000e 0x3c008882b0b3a) (w 0x36c0af86de800f 0x2a405b8099034a 0xc28185230026 0x1ec40e58121098a)) (q (w 0x1aac0a480cb0fc2 0x103c269873d0e0a 0x1fbc00383ff0822 0x14403886f059e) (w 0x199c422800b07ba 0x343e4800f09c2 0x1142001c0111056 0xb3c00187d70eb6))))) (q (q (q (q (w 0x343e4800b10de 0xe0449f400387ba 0x245c16782390222 0x189c1a3897907ba) (w 0x1f5c0dc800b10ee 0xc437800d0f92 0x1e0028807001e 0x4843d88a6d15fd)) (q (w 0xac40de897b066e 0xe741c8893f079e 0xbcc11c87ef0702 0x4b43f081c5059e) (w 0x21bc48b88310bb2 0x20ac317857507ba 0x1f24313834712f2 0x13843338845001a))) (q (q (w 0x2c0028807001e 0x460018877000e 0xcec4f0813b0f61 0x1b7c0f1828d0506) (w 0x241451188970242 0x1c0e280111186 0x20ac2ec812d0fc2 0x245c4bc85751062)) (q (w 0xbcc43788450c5e 0xc43b8667068e 0x343e4800b0472 0x138400288070c4e) (w 0x113a001c3dd001e 0xbcc48687850072 0x1e2dd859d068e 0x46001800d17a1)))) (q (q (q (w 0x201c0058239000e 0x39c00784e1000a 0x78c07540078006 0x6f400687c90016) (w 0x1a4008890d10de 0x1c26287b113be 0x14403800d0f92 0xc07385f1001e)) (q (w 0x1e1ee800b0afe 0xd1c179897914ad 0x1c5e880138c4e 0x14403800d0472) (w 0x2c00180e7001e 0x2f441a38916800f 0x3c0028807001a 0x96419b40158006))) (q (q (w 0x49443983cf0ee2 0x2416785d91056 0x6144bc898103c6 0x224c009886f108a) (w 0x19d41a382f3121a 0x1c20c80110cce 0x39c00a88310afe 0x189c00783dd0006)) (w 0x8e40068005100e 0x442087ef0016 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h28 h33 h42 h43 h44 h58 h59 h62 h112 h122 h128 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4049,(R u1 Z3 1),(R u1 Z3 1)⟩,Z928,(R u42 Z1723 42),(R u128 Z2887 128)⟩,⟨Z180,Z1102,(R u101 Z1937 101),Z3325⟩,⟨(R u42 Z479 42),Z1294,(R u112 Z2358 112),Z3617⟩,⟨Z697,Z1500,Z2657,Z3828⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4102,(R u1 Z43 1),(R u1 Z43 1)⟩,Z968,(R u43 Z1782 43),(R u121 Z2944 121)⟩,⟨Z293,(R u21 Z1142 21),(R u101 Z1996 101),Z3432⟩,⟨Z550,(R (R Z1363 u28 28) u59 59),(R Z2434 u107 107),Z3660⟩,⟨Z766,Z1545,Z2689,Z3883⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4165 u60 60) u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1013 u28 28),(R Z1844 u44 44),(R u121 Z3150 121)⟩,⟨Z353,Z1188,(R u112 Z2052 112),Z3500⟩,⟨Z600,Z1421,Z2537,Z3718⟩,⟨Z804,Z1569,Z2765,Z3928⟩⟩,⟨⟨Z151,Z1040,(R u101 Z1890 101),Z3263⟩,⟨(R u65 Z447 65),Z1232,(R u112 Z2266 112),Z3563⟩,⟨Z647,Z1440,(R Z2615 u59 59),Z3776⟩,⟨(R u85 (R u65 Z875 65) 85),Z1606,Z2823,(R Z3979 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4064,(R u65 Z21 65),(R u65 Z21 65)⟩,Z933,(R u42 Z1729 42),(R u57 Z2923 57)⟩,⟨Z184,(R u85 Z1106 85),(R u101 Z1941 101),Z3333⟩,⟨Z496,(R (R Z1311 u28 28) u58 58),(R u112 Z2370 112),Z3632⟩,⟨Z715,Z1512,Z2666,Z3832⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4145 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,Z972,Z1801,(R u121 Z3038 121)⟩,⟨Z300,(R u85 Z1156 85),Z2009,Z3437⟩,⟨Z565,(R (R Z1367 u11 11) u59 59),(R u128 (R u112 Z2469 112) 128),Z3666⟩,⟨Z774,Z1550,Z2696,Z3899⟩⟩,⟨⟨(R u65 Z117 65),Z1017,Z1853,(R Z3209 u122 122)⟩,⟨Z386,Z1194,(R (R Z2112 u106 106) u107 107),Z3509⟩,⟨Z611,Z1428,(R Z2562 u58 58),Z3724⟩,⟨(R u112 Z810 112),Z1580,Z2790,(R Z3938 u62 62)⟩⟩,⟨⟨Z158,(R u85 Z1060 85),(R u101 Z1898 101),(R u128 Z3301 128)⟩,⟨Z460,(R u57 Z1239 57),(R (R Z2273 u106 106) u107 107),Z3570⟩,⟨Z657,Z1446,Z2641,Z3786⟩,⟨Z897,(R Z1627 u28 28),Z2851,(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4072,(R u65 Z26 65),(R u65 Z26 65)⟩,Z944,Z1754,(R u121 Z2935 121)⟩,⟨Z190,(R u85 Z1110 85),(R u37 Z1970 37),Z3351⟩,⟨(R Z507 u106 106),Z1328,(R u43 Z2394 43),Z3645⟩,⟨Z722,Z1532,Z2677,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4152 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,Z982,Z1818,Z3105⟩,⟨Z331,(R u85 Z1166 85),Z2030,Z3460⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z1375,(R u128 (R u112 Z2478 112) 128),Z3694⟩,⟨Z779,Z1557,(R u37 (R u21 Z2716 21) 37),(R Z3916 u62 62)⟩⟩,⟨⟨(R u65 Z127 65),Z1025,Z1867,Z3231⟩,⟨Z403,Z1201,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3517⟩,⟨Z615,Z1432,(R Z2567 u58 58),Z3747⟩,⟨(R u112 Z821 112),Z1592,Z2797,Z3946⟩⟩,⟨⟨Z163,(R u85 Z1066 85),(R u37 Z1907 37),(R u128 (R u112 Z3306 112) 128)⟩,⟨(R u42 Z469 42),(R u57 Z1251 57),(R u101 Z2313 101),Z3577⟩,⟨Z671,(R u85 Z1475 85),Z2645,Z3792⟩,⟨Z903,(R (R Z1631 u28 28) u64 64),Z2859,Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4077 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z957,Z1765,(R u121 Z2939 121)⟩,⟨Z287,Z1129,Z1983,Z3385⟩,⟨Z541,(R Z1338 u122 122),Z2402,Z3653⟩,⟨(R Z749 u11 11),Z1538,Z2683,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4158 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,Z989,Z1831,(R u121 Z3132 121)⟩,⟨Z343,(R u85 Z1170 85),(R u112 Z2046 112),Z3473⟩,⟨Z593,Z1390,Z2488,Z3712⟩,⟨Z789,Z1561,(R u101 (R u85 Z2742 85) 101),Z3923⟩⟩,⟨⟨Z139,Z1036,(R u37 Z1873 37),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u65 Z434 65),Z1220,(R (R u43 (R (R Z2192 u11 11) u41 41) 43) u44 44),Z3525⟩,⟨Z621,Z1436,(R Z2591 u122 122),Z3763⟩,⟨(R u21 (R u1 Z849 1) 21),Z1601,Z2811,Z3960⟩⟩,⟨⟨Z175,(R u21 Z1077 21),(R u37 Z1913 37),Z3318⟩,⟨(R u42 Z474 42),(R u121 Z1274 121),Z2329,Z3613⟩,⟨Z684,(R u85 Z1488 85),Z2650,Z3817⟩,⟨Z923,(R u101 (R u65 Z1698 65) 101),(R Z2881 u64 64),(R Z4032 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4058,(R u1 Z5 1),(R u1 Z5 1)⟩,Z929,(R u42 Z1726 42),(R u128 Z2899 128)⟩,⟨Z181,(R u85 Z1103 85),(R u101 Z1938 101),Z3327⟩,⟨Z486,Z1296,(R u112 Z2359 112),Z3618⟩,⟨Z702,Z1501,Z2659,Z3829⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4111 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,Z969,(R u43 Z1785 43),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z296 u69 69),(R u21 Z1144 21),(R u101 Z1997 101),Z3433⟩,⟨Z555,(R (R (R Z1364 u11 11) u28 28) u59 59),(R u128 (R u112 Z2464 112) 128),Z3661⟩,⟨Z771,Z1546,Z2692,Z3884⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4166 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1014 u28 28),Z1845,(R u128 Z3186 128)⟩,⟨Z358,Z1190,(R u112 Z2054 112),Z3501⟩,⟨Z605,Z1422,Z2541,Z3719⟩,⟨Z805,Z1571,Z2766,Z3932⟩⟩,⟨⟨Z155,Z1041,(R u101 Z1891 101),(R u128 Z3291 128)⟩,⟨(R u65 Z450 65),Z1233,(R u112 Z2267 112),Z3564⟩,⟨Z648,Z1441,(R Z2616 u59 59),Z3780⟩,⟨Z883,Z1609,Z2837,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4066,(R u65 Z22 65),(R u65 Z22 65)⟩,Z936,(R u42 Z1732 42),(R u57 Z2925 57)⟩,⟨Z185,(R u85 Z1107 85),Z1957,Z3337⟩,⟨Z497,(R (R Z1312 u28 28) u58 58),(R u112 Z2371 112),Z3635⟩,⟨Z719,Z1514,(R Z2671 u60 60),Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4146 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,Z979,Z1810,(R u121 Z3040 121)⟩,⟨Z305,(R u85 Z1157 85),Z2011,Z3439⟩,⟨Z576,Z1368,(R u128 (R u112 Z2473 112) 128),Z3668⟩,⟨Z775,Z1553,Z2698,Z3905⟩⟩,⟨⟨(R u65 Z118 65),Z1020,Z1858,Z3211⟩,⟨Z392,Z1197,(R u42 Z2135 42),Z3510⟩,⟨Z612,Z1429,(R Z2563 u58 58),Z3742⟩,⟨(R u112 Z812 112),Z1584,Z2791,Z3939⟩⟩,⟨⟨Z159,(R u85 Z1061 85),(R u101 (R Z1904 u69 69) 101),(R u128 (R u112 Z3302 112) 128)⟩,⟨Z462,(R u57 Z1242 57),Z2276,Z3572⟩,⟨(R Z666 u69 69),(R u21 Z1449 21),Z2642,Z3787⟩,⟨Z898,(R (R Z1628 u28 28) u64 64),Z2853,(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4074,(R u65 Z27 65),(R u65 Z27 65)⟩,Z945,Z1757,(R u121 Z2936 121)⟩,⟨Z261,(R u85 Z1111 85),(R u37 Z1971 37),Z3352⟩,⟨(R Z509 u106 106),Z1331,Z2398,Z3649⟩,⟨Z723,Z1533,Z2679,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4153,(R u65 Z68 65),(R u65 Z68 65)⟩,Z983,Z1819,(R u57 Z3117 57)⟩,⟨Z333,(R u85 Z1167 85),(R Z2033 u48 48),Z3463⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z1384,(R u128 (R u112 Z2480 112) 128),Z3707⟩,⟨Z780,Z1558,(R u37 (R u21 Z2719 21) 37),Z3919⟩⟩,⟨⟨(R u65 Z128 65),Z1028,Z1868,(R (R Z3232 u59 59) u64 64)⟩,⟨Z404,Z1202,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3521⟩,⟨Z616,Z1433,Z2580,Z3752⟩,⟨(R u112 Z822 112),Z1596,Z2802,Z3948⟩⟩,⟨⟨Z164,(R u85 Z1069 85),(R u37 Z1908 37),(R u128 (R u112 Z3307 112) 128)⟩,⟨Z470,(R u121 Z1265 121),(R u101 Z2320 101),Z3578⟩,⟨Z678,(R u85 Z1481 85),Z2646,Z3793⟩,⟨Z906,(R (R Z1632 u28 28) u64 64),Z2863,Z4017⟩⟩⟩,⟨⟨⟨⟨Z35,Z4078,Z35,Z35⟩,Z959,(R u43 Z1770 43),(R u121 Z2940 121)⟩,⟨Z288,(R u21 Z1130 21),(R u101 Z1985 101),Z3399⟩,⟨Z543,(R Z1339 u122 122),(R Z2406 u48 48),Z3654⟩,⟨Z761,Z1539,Z2686,Z3880⟩⟩,⟨⟨⟨Z87,(R Z4159 u62 62),Z87,Z87⟩,Z992,(R Z1839 u44 44),(R u121 Z3137 121)⟩,⟨Z344,(R u85 Z1171 85),(R u112 Z2048 112),Z3489⟩,⟨Z594,Z1391,(R u57 Z2490 57),Z3713⟩,⟨Z791,Z1562,(R u101 (R u85 Z2745 85) 101),Z3924⟩⟩,⟨⟨Z141,Z1037,(R u37 Z1879 37),(R Z3237 u59 59)⟩,⟨(R u65 Z437 65),Z1221,(R (R (R u43 (R (R Z2193 u11 11) u41 41) 43) u44 44) u59 59),Z3531⟩,⟨Z622,Z1437,(R Z2592 u122 122),Z3773⟩,⟨(R u85 (R u65 Z862 65) 85),Z1602,Z2813,Z3964⟩⟩,⟨⟨Z176,(R u21 Z1080 21),(R u101 Z1932 101),Z3319⟩,⟨(R u42 Z475 42),(R u121 Z1277 121),(R u42 Z2336 42),Z3614⟩,⟨Z687,(R u85 Z1490 85),Z2651,Z3823⟩,⟨Z924,(R u101 (R u65 Z1703 65) 101),(R Z2883 u64 64),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z4062 u60 60),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z930,(R u42 Z1727 42),(R u128 Z2900 128)⟩,⟨Z182,(R u85 Z1104 85),(R u101 Z1939 101),Z3328⟩,⟨Z488,Z1305,Z2365,Z3619⟩,⟨Z704,Z1503,Z2660,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4112 u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,(R Z1788 u33 33),(R u121 Z3027 121)⟩,⟨(R Z297 u69 69),(R u21 Z1145 21),(R u101 Z1998 101),Z3434⟩,⟨(R Z560 u107 107),(R (R (R Z1365 u11 11) u28 28) u59 59),(R u112 Z2466 112),Z3663⟩,⟨Z772,Z1547,Z2693,Z3885⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4167 u62 62),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1015 u28 28),Z1846,(R u128 Z3198 128)⟩,⟨Z377,Z1191,(R u112 Z2055 112),Z3505⟩,⟨Z606,Z1423,Z2557,Z3721⟩,⟨(R u112 Z807 112),Z1572,(R Z2777 u62 62),Z3936⟩⟩,⟨⟨Z156,(R u21 Z1044 21),(R u101 Z1894 101),(R u128 (R u112 Z3293 112) 128)⟩,⟨Z455,Z1234,(R u112 Z2268 112),Z3568⟩,⟨Z651,Z1442,(R Z2618 u59 59),Z3783⟩,⟨Z894,Z1614,Z2838,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4067,(R u65 Z23 65),(R u65 Z23 65)⟩,Z941,(R Z1735 u33 33),(R u57 Z2927 57)⟩,⟨Z186,(R u85 Z1108 85),(R u37 Z1960 37),Z3339⟩,⟨Z499,(R (R Z1314 u28 28) u58 58),Z2375,Z3637⟩,⟨Z720,(R Z1525 u62 62),Z2675,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4147,(R u65 Z65 65),(R u65 Z65 65)⟩,Z980,(R Z1813 u107 107),(R u128 Z3095 128)⟩,⟨Z308,(R u85 Z1158 85),Z2017,Z3443⟩,⟨(R (R Z587 u11 11) u44 44),Z1369,(R u128 (R u112 Z2475 112) 128),Z3670⟩,⟨Z776,Z1554,Z2699,Z3910⟩⟩,⟨⟨(R u65 Z125 65),Z1022,Z1865,Z3225⟩,⟨Z400,Z1199,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3512⟩,⟨Z613,Z1430,(R Z2565 u58 58),Z3743⟩,⟨(R u112 Z816 112),Z1586,Z2792,Z3940⟩⟩,⟨⟨Z160,(R u85 Z1062 85),Z1905,(R u128 Z3303 128)⟩,⟨(R u42 Z463 42),(R u57 Z1245 57),(R u37 Z2278 37),Z3574⟩,⟨(R Z669 u69 69),(R u21 Z1452 21),Z2643,Z3789⟩,⟨Z899,(R (R Z1629 u28 28) u64 64),Z2854,(R Z4013 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4075,(R u65 Z31 65),(R u65 Z31 65)⟩,Z946,(R Z1760 u106 106),(R u121 Z2937 121)⟩,⟨Z262,(R u85 Z1112 85),(R u37 Z1972 37),Z3357⟩,⟨(R Z510 u106 106),(R Z1336 u122 122),(R u43 Z2399 43),Z3651⟩,⟨Z724,Z1536,Z2681,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4156 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,Z985,Z1822,(R u57 Z3118 57)⟩,⟨Z334,(R u85 Z1168 85),(R u112 Z2042 112),Z3467⟩,⟨(R (R Z591 u28 28) u44 44),Z1388,(R u128 (R u112 Z2481 112) 128),Z3708⟩,⟨Z783,Z1559,(R u37 (R u21 Z2720 21) 37),Z3921⟩⟩,⟨⟨(R u65 Z129 65),Z1031,Z1869,(R (R Z3233 u59 59) u64 64)⟩,⟨Z405,Z1214,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3522⟩,⟨Z617,Z1434,(R Z2588 u122 122),Z3754⟩,⟨(R u21 (R u1 Z836 1) 21),Z1597,Z2803,(R Z3958 u60 60)⟩⟩,⟨⟨Z172,(R u85 (R Z1075 u69 69) 85),(R u37 Z1910 37),(R u128 (R u112 Z3309 112) 128)⟩,⟨Z471,(R u121 Z1268 121),(R u101 Z2322 101),Z3579⟩,⟨Z681,(R u85 Z1482 85),Z2647,Z3810⟩,⟨Z920,(R u128 Z1636 128),Z2866,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4098 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,Z962,(R u43 Z1773 43),(R u121 Z2941 121)⟩,⟨Z290,(R u21 Z1131 21),(R u101 Z1987 101),Z3403⟩,⟨Z544,(R Z1340 u122 122),(R u112 Z2412 112),Z3656⟩,⟨Z763,Z1543,Z2687,Z3881⟩⟩,⟨⟨⟨Z88,(R Z4162 u60 60),Z88,Z88⟩,(R Z1010 u28 28),(R Z1842 u44 44),(R u121 Z3138 121)⟩,⟨Z346,Z1180,Z2050,Z3495⟩,⟨Z595,Z1392,(R Z2511 u33 33),Z3715⟩,⟨Z794,Z1563,(R u101 (R u85 Z2746 85) 101),Z3925⟩⟩,⟨⟨Z149,Z1038,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u128 Z3246 128)⟩,⟨(R u65 Z441 65),Z1226,(R (R (R u43 (R (R Z2194 u11 11) u41 41) 43) u44 44) u59 59),Z3536⟩,⟨(R Z642 u5 5),Z1438,(R Z2593 u122 122),Z3774⟩,⟨(R u85 (R u65 Z868 65) 85),Z1603,Z2814,Z3966⟩⟩,⟨⟨Z177,(R u21 Z1081 21),(R u101 Z1935 101),Z3321⟩,⟨(R u42 Z477 42),Z1288,(R u42 Z2347 42),Z3615⟩,⟨Z690,(R u85 Z1493 85),Z2653,Z3826⟩,⟨Z925,(R u101 (R u65 Z1704 65) 101),(R Z2884 u64 64),(R Z4047 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4063 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,Z932,Z1728,(R u128 Z2905 128)⟩,⟨Z183,(R u85 Z1105 85),(R u101 Z1940 101),Z3331⟩,⟨Z491,(R (R Z1310 u28 28) u58 58),(R u112 Z2369 112),Z3620⟩,⟨Z714,Z1511,Z2663,Z3831⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4113,(R u65 Z62 65),(R u65 Z62 65)⟩,Z971,Z1797,(R u121 Z3029 121)⟩,⟨(R Z298 u69 69),Z1154,(R u101 Z2000 101),Z3436⟩,⟨(R Z564 u107 107),(R (R (R Z1366 u11 11) u28 28) u59 59),(R u128 (R u112 Z2467 112) 128),Z3665⟩,⟨Z773,Z1548,Z2694,Z3886⟩⟩,⟨⟨(R u65 Z116 65),Z1016,Z1848,(R u128 Z3199 128)⟩,⟨Z380,Z1193,(R u121 Z2109 121),Z3508⟩,⟨Z607,Z1424,Z2560,Z3722⟩,⟨Z808,Z1573,(R Z2778 u62 62),(R Z3937 u60 60)⟩⟩,⟨⟨Z157,(R u21 (R Z1059 u5 5) 21),(R u101 Z1895 101),(R u128 (R u112 Z3296 112) 128)⟩,⟨Z459,Z1235,Z2269,Z3569⟩,⟨Z654,Z1445,(R Z2619 u59 59),Z3784⟩,⟨Z896,Z1620,Z2849,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4071,(R u65 Z25 65),(R u65 Z25 65)⟩,Z943,Z1750,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨Z187,(R u85 Z1109 85),(R u37 Z1969 37),Z3341⟩,⟨Z502,Z1325,Z2382,Z3642⟩,⟨Z721,Z1527,Z2676,Z3841⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4151 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,Z981,(R Z1817 u107 107),(R Z3102 u122 122)⟩,⟨(R Z322 u5 5),(R u85 Z1159 85),Z2023,Z3454⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z1372,(R u128 (R u112 Z2477 112) 128),Z3680⟩,⟨Z777,Z1556,(R u37 (R u21 Z2710 21) 37),(R Z3915 u60 60)⟩⟩,⟨⟨(R u65 Z126 65),Z1023,Z1866,Z3227⟩,⟨Z401,Z1200,(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3515⟩,⟨Z614,Z1431,(R Z2566 u58 58),Z3746⟩,⟨(R u112 Z818 112),Z1591,Z2796,Z3942⟩⟩,⟨⟨Z161,(R u85 Z1065 85),(R u37 Z1906 37),(R u128 (R u112 Z3304 112) 128)⟩,⟨(R u42 Z466 42),(R u57 Z1248 57),(R u37 Z2285 37),Z3575⟩,⟨(R Z670 u69 69),(R u21 Z1462 21),Z2644,Z3791⟩,⟨Z901,(R Z1630 u64 64),Z2856,(R Z4014 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4076 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z954,(R Z1763 u106 106),(R u121 Z2938 121)⟩,⟨Z284,Z1128,(R u37 Z1974 37),Z3359⟩,⟨Z539,(R Z1337 u122 122),(R u43 Z2401 43),Z3652⟩,⟨(R Z747 u11 11),Z1537,Z2682,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4157 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,Z988,Z1825,(R u57 Z3124 57)⟩,⟨Z335,(R u85 Z1169 85),Z2044,Z3469⟩,⟨Z592,Z1389,(R u112 Z2483 112),Z3710⟩,⟨Z785,Z1560,(R u101 (R u85 Z2736 85) 101),Z3922⟩⟩,⟨⟨(R u65 Z130 65),Z1035,Z1870,(R (R Z3234 u59 59) u64 64)⟩,⟨(R (R Z429 u11 11) u41 41),Z1215,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3524⟩,⟨Z619,Z1435,(R Z2589 u122 122),Z3756⟩,⟨(R u21 (R u1 Z842 1) 21),Z1598,Z2806,(R Z3959 u62 62)⟩⟩,⟨⟨Z174,Z1076,(R u37 Z1911 37),Z3317⟩,⟨(R u42 Z472 42),(R u121 Z1271 121),Z2325,Z3602⟩,⟨Z683,(R u85 Z1487 85),Z2648,Z3816⟩,⟨Z922,(R u101 (R u65 Z1692 65) 101),(R Z2880 u64 64),(R Z4031 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4100 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,Z967,(R u43 Z1774 43),(R u121 Z2943 121)⟩,⟨Z291,(R u21 Z1133 21),(R u101 Z1988 101),Z3410⟩,⟨Z546,Z1341,(R u112 Z2417 112),Z3658⟩,⟨Z765,Z1544,Z2688,Z3882⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4163 u62 62),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1011 u28 28),(R Z1843 u44 44),(R u121 Z3144 121)⟩,⟨(R Z349 u69 69),Z1182,(R u112 Z2051 112),Z3496⟩,⟨Z599,Z1393,(R u121 Z2516 121),Z3716⟩,⟨(R Z799 u48 48),Z1566,Z2753,Z3927⟩⟩,⟨⟨Z150,Z1039,(R u101 Z1889 101),Z3252⟩,⟨(R u65 Z443 65),Z1230,(R (R u43 (R (R Z2196 u11 11) u41 41) 43) u59 59),Z3540⟩,⟨Z645,Z1439,Z2594,Z3775⟩,⟨(R u85 (R u65 Z873 65) 85),Z1604,Z2815,(R Z3978 u60 60)⟩⟩,⟨⟨Z178,(R u21 Z1085 21),(R u101 Z1936 101),Z3322⟩,⟨(R u42 Z478 42),Z1293,(R (R Z2353 u48 48) u62 62),Z3616⟩,⟨Z691,Z1496,Z2654,Z3827⟩,⟨Z927,Z1712,(R Z2885 u64 64),(R Z4048 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
