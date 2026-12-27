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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2064419) (lf 57349) (lf 57349)) (lf 125905424130181) (lf 34638576148511) (lf 1974385)) (node (node (lf 84122371432581) (lf 16913072200) (lf 84122371432581) (lf 84122371432581)) (lf 1925293) (lf 876635) (lf 3187075)) (node (lf 83417800140907063963435012) (lf 132503030849681) (lf 14698569883) (lf 3195211)) (node (lf 8117288054694580748428) (lf 136902151184565) (lf 66527500738633) (lf 125354526933016))) (node (node (node (lf 1089541) (lf 139649252048936) (lf 1089541) (lf 1089541)) (lf 88859811120685952352403462) (lf 140200551833759) (lf 2056419)) (node (node (lf 95118293049477) (lf 16108052592) (lf 95118293049477) (lf 95118293049477)) (lf 3984766962290204639244) (lf 5167947789) (lf 3178773)) (node (lf 100615985488019) (lf 12282405043) (lf 1810641) (lf 3318163)) (node (lf 35736342749209) (lf 4228341811) (lf 128108608430249) (lf 109961632350236))) (node (node (node (lf 13221798021) (lf 125356540198966) (lf 13221798021) (lf 13221798021)) (lf 57727112241189) (lf 1859779) (lf 8255135803)) (node (lf 927837191354318991) (lf 7449468967) (lf 130855844044942) (lf 3260711)) (node (lf 119309428007049) (lf 846777897163571348) (lf 486445941139210276) (lf 3285391)) (node (lf 10805829777) (lf 33539064504349) (lf 1941739) (lf 109961766567966))) (node (node (node (lf 22541129293831) (lf 16913006656) (lf 22541129293831) (lf 22541129293831)) (lf 6789194545579406164104) (lf 843783) (lf 1148555360443678910)) (node (lf 10134659219) (lf 62125695688745) (lf 14698569875) (lf 3326269)) (node (lf 120407194820755) (lf 9076653869361651925158) (lf 1108013067185963174) (lf 9664552976)) (node (lf 1466531) (lf 139100905971885) (lf 9298240007368015970476) (lf 12886237248)))) (node (node (node (node (lf 286727) (lf 98967321215016) (lf 286727) (lf 286727)) (lf 6641602578041397330052) (lf 96111964126363120197550110) (lf 508966138500743216)) (node (node (lf 110512261111941) (lf 15772450916) (lf 110512261111941) (lf 110512261111941)) (lf 1532067) (lf 1925325) (lf 3260675)) (node (lf 86321931657349) (lf 106114751766673) (lf 6241755165) (lf 3342667)) (node (lf 1302559) (lf 106115288604825) (lf 66528037642281) (lf 131951596797976))) (node (node (node (lf 2483200005) (lf 109963242962996) (lf 2483200005) (lf 2483200005)) (lf 100616656707719) (lf 35738356162593) (lf 1728691)) (node (node (lf 918828892453732493) (lf 2064619) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906250925) (lf 15906513101) (lf 3178785)) (node (lf 1253401) (lf 12282388627) (lf 6913040483) (lf 3228003)) (node (lf 35736342732817) (lf 4501284810151336230938) (lf 136904835899561) (lf 15771861020))) (node (node (node (lf 73735) (lf 131953610063926) (lf 73735) (lf 73735)) (lf 468396903785332744) (lf 4899512325) (lf 16980598971)) (node (lf 2951695233922430500872) (lf 11879702671) (lf 1513271052884082760) (lf 3195179)) (node (lf 7969822186296669536392) (lf 1499191) (lf 1044961022799544484) (lf 3187075)) (node (lf 10805813401) (lf 33538661785629) (lf 1941613) (lf 15771877406))) (node (node (node (lf 22541666230281) (lf 1597547) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034123400) (lf 4899512329) (lf 17114833089)) (node (lf 14161240211) (lf 62125695672361) (lf 6174572564) (lf 3350935)) (node (lf 51129237069845) (lf 9076653868811560468630) (lf 62129454243941) (lf 16912613392)) (node (lf 55528357437477) (lf 9298023808194401697964) (lf 69826438291503) (lf 15301640227)))) (node (node (node (node (lf 1335429) (lf 109962437656616) (lf 1335429) (lf 1335429)) (lf 30239724216359) (lf 106115691372719) (lf 1007715)) (node (node (lf 110512261243017) (lf 139653278580836) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 1925339) (lf 3178761)) (node (lf 702645114753925252) (lf 8855301943827497320592) (lf 14832738461) (lf 3342673)) (node (lf 720663361889681550) (lf 9150449853405433594024) (lf 132506789404901) (lf 86871887822876))) (node (node (node (lf 10000343173) (lf 15772057652) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 35738289143840) (lf 17114783975)) (node (node (lf 87420906365063) (lf 16913399920) (lf 87420906365063) (lf 87420906365063)) (lf 12684992653) (lf 13758931085) (lf 3195173)) (node (lf 1677885448) (lf 32988906012708) (lf 1876069) (lf 3211625)) (node (lf 10625612834976808796176) (lf 12819325083) (lf 9150666052579048063144) (lf 139648446742556))) (node (node (node (lf 10134560903) (lf 13087801408) (lf 10134560903) (lf 10134560903)) (lf 101716168335525) (lf 11953940561512800755716) (lf 16980484317)) (node (lf 6493974569610265067656) (lf 16040452263) (lf 14027448465) (lf 3326251)) (node (lf 17044376608787) (lf 4161200166) (lf 7047274535) (lf 83572547584016)) (node (lf 12953329817) (lf 106115557187765) (lf 13429734148749316948012) (lf 139648580960286))) (node (node (node (lf 79790579942186610048679940) (lf 2064579) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 876589) (lf 1044953874766045380) (lf 2072825)) (node (lf 1946329107) (lf 62126769446953) (lf 14564270233) (lf 3342661)) (node (lf 51131384602653) (lf 136901614297269) (lf 66528037642343) (lf 10200834072)) (node (lf 55528894341157) (lf 35738356244511) (lf 140203907735783) (lf 876579)))) (node (node (node (node (lf 1597575) (lf 15771959336) (lf 1597575) (lf 1597575)) (lf 56627600613383) (lf 105015911309471) (lf 2056439)) (node (node (lf 9887797121271134789636) (lf 136354877866086) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315234853) (lf 6241787981) (lf 3178765)) (node (lf 100615582834835) (lf 3557187603) (lf 745503) (lf 3162463)) (node (lf 1318945) (lf 4228358203) (lf 132506789404873) (lf 98966515908636))) (node (node (node (lf 11074117765) (lf 139650057355316) (lf 11074117765) (lf 11074117765)) (lf 8486285992611741450374) (lf 12953575613) (lf 16712016089)) (node (node (lf 96217938911367) (lf 17047715966) (lf 96217938911367) (lf 96217938911367)) (lf 3288719399) (lf 8707854109071898083468) (lf 3326245)) (node (lf 84122774184073) (lf 103916265447589) (lf 59930162274341) (lf 3162479)) (node (lf 10805829789) (lf 9224227824150620029082) (lf 893035) (lf 98966650126366))) (node (node (node (lf 11208417415) (lf 12885778496) (lf 11208417415) (lf 11208417415)) (lf 101716705222821) (lf 918844288368394372) (lf 8523833455)) (node (lf 7674638256168252833928) (lf 8781505959783715618958) (lf 16174948553) (lf 3326259)) (node (lf 10404369013426501156891) (lf 105015642742935) (lf 495453140528414758) (lf 92368640737296)) (node (lf 417827) (lf 106115557138605) (lf 132507057823917) (lf 12080930868))) (node (node (node (lf 110510650499207) (lf 13422649416) (lf 110510650499207) (lf 110510650499207)) (lf 10994736881380318609442) (lf 1044953874766045320) (lf 2040049)) (node (lf 3556974613) (lf 106114751783081) (lf 1794139) (lf 3260743)) (node (lf 86322065875085) (lf 136901614297257) (lf 66527500754985) (lf 100065759117336)) (node (lf 99517413531813) (lf 69823350956087) (lf 140203773452463) (lf 16107044899))))) (node (node (node (node (node (lf 155653) (lf 2064547) (lf 155653) (lf 155653)) (lf 125906229502117) (lf 69823216705591) (lf 508967238281003088)) (node (node (lf 110510650499205) (lf 139651399532616) (lf 110510650499205) (lf 110510650499205)) (lf 1433763) (lf 181426532859980) (lf 3195139)) (node (lf 86321931657363) (lf 106114751766697) (lf 16846119067) (lf 3244363)) (node (lf 8117414157133615939732) (lf 101716973658265) (lf 66527500738601) (lf 126454038577176))) (node (node (node (lf 1409359877) (lf 100067638165556) (lf 1409359877) (lf 1409359877)) (lf 100617059377319) (lf 9371810785588751548590) (lf 2056403)) (node (node (lf 112710479093893) (lf 16643981419) (lf 112710479093893) (lf 112710479093893)) (lf 11879686309) (lf 7315628109) (lf 3195157)) (node (lf 100615985488007) (lf 12550840499) (lf 1712289) (lf 3342687)) (node (lf 35736342749201) (lf 4228341787) (lf 132506789388489) (lf 125354795368476))) (node (node (node (lf 7231862348606289805445) (lf 126456051843126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786663433) (lf 1613893) (lf 13946306040904549089338)) (node (lf 1187857) (lf 7449600047) (lf 1712209) (lf 3309863)) (node (lf 6789122479188201341064) (lf 828761849185206420) (lf 130307497435301) (lf 3309935)) (node (lf 12953329823) (lf 35738221977645) (lf 1958123) (lf 125354929586206))) (node (node (node (lf 22541666164743) (lf 139650862661696) (lf 22541666164743) (lf 22541666164743)) (lf 8560118009301034123428) (lf 179227241021446) (lf 17114833145)) (node (lf 10403094675) (lf 62126769446959) (lf 119860928987282) (lf 3162431)) (node (lf 981871590655615122) (lf 9076653869361651925142) (lf 1108016365787996326) (lf 15771762704)) (node (lf 1859747) (lf 139100905971869) (lf 1957999) (lf 1597475)))) (node (node (node (node (lf 1161947396767268868) (lf 100066832859176) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 8412490009117514285188) (lf 96114251527134608856825886) (lf 16175194349)) (node (node (lf 92919001391241) (lf 131956697071716) (lf 92919001391241) (lf 92919001391241)) (lf 1925307) (lf 1695939) (lf 3293443)) (node (lf 99516339658901) (lf 106114751733905) (lf 1567303803656044572) (lf 3178833)) (node (lf 4228128799) (lf 136902151184553) (lf 62129453998121) (lf 136349643374616))) (node (node (node (lf 4630683653) (lf 125356405981236) (lf 4630683653) (lf 4630683653)) (lf 127005875314855) (lf 35738221944865) (lf 1126035161941164210)) (node (node (lf 918828892453707908) (lf 17046683755) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992677) (lf 14027432077) (lf 3211553)) (node (lf 18143619751945) (lf 1482805) (lf 13060772241828668530722) (lf 3309923)) (node (lf 35736342700049) (lf 12819341499) (lf 128108474212521) (lf 131951865233436))) (node (node (node (lf 122887) (lf 136351656640566) (lf 122887) (lf 122887)) (lf 468400752277372936) (lf 6778626117) (lf 17114816699)) (node (lf 2951695242168969052172) (lf 16040468655) (lf 1513254010118275088) (lf 3244331)) (node (lf 7969822190145161576584) (lf 34088551858214) (lf 1062975421309026468) (lf 3219847)) (node (lf 10805813393) (lf 11658630518499585720348) (lf 62129722662989) (lf 131951999451166))) (node (node (node (lf 40133852274697) (lf 1925315) (lf 40133852274697) (lf 40133852274697)) (lf 8560118009301034107016) (lf 44535120437257) (lf 2089209)) (node (lf 7748434236364146507923) (lf 35737416605713) (lf 753684) (lf 3178821)) (node (lf 51131384569883) (lf 106115288719541) (lf 66527500755045) (lf 139647641436176)) (node (lf 29139809902597) (lf 9298023808194401632412) (lf 13503521126143666995246) (lf 15302156388)))) (node (node (node (node (lf 1597573) (lf 125355600674856) (lf 1597573) (lf 1597573)) (lf 56628003282983) (lf 106115691372703) (lf 1007667)) (node (node (lf 7379454313395251101828) (lf 15435915366) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315267629) (lf 1053962173398220994) (lf 3211529)) (node (lf 810731505810817156) (lf 1466419) (lf 16980353181) (lf 3178845)) (node (lf 855771900802187414) (lf 9150449853405433495704) (lf 136904835916005) (lf 10469269532))) (node (node (node (lf 11074084997) (lf 131953475846196) (lf 11074084997) (lf 11074084997)) (lf 127005338427527) (lf 292768064666468384) (lf 17114783927)) (node (node (lf 96216999387271) (lf 139654083887216) (lf 96216999387271) (lf 96216999387271)) (lf 15906349229) (lf 15906611405) (lf 3227941)) (node (lf 2147688456) (lf 32988906012692) (lf 59930162520133) (lf 3178861)) (node (lf 10625612834976808763408) (lf 16845889723) (lf 9150666052579047833768) (lf 10603487262))) (node (node (node (lf 11208302727) (lf 109964048269376) (lf 11208302727) (lf 11208302727)) (lf 128104447402149) (lf 125907840344261) (lf 16980484285)) (node (lf 7674566190327676371080) (lf 12819226767) (lf 14027432137) (lf 3178801)) (node (lf 32437673631771) (lf 101717107957927) (lf 7449927779) (lf 85771570872336)) (node (lf 1335331) (lf 103916399665309) (lf 13429720636300764741676) (lf 11274616867))) (node (node (node (lf 79791760533807327459983364) (lf 17047249022) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 385059) (lf 972891882211803272) (lf 16980582593)) (node (lf 3556941843) (lf 62125695639569) (lf 16711884953) (lf 3162439)) (node (lf 51131384569877) (lf 106115288719529) (lf 62129454243913) (lf 10939990040)) (node (lf 88253503491431971867082756) (lf 69823350956091) (lf 132507192058063) (lf 1925155)))) (node (node (node (node (lf 1335443) (lf 131952670539816) (lf 1335443) (lf 1335443)) (lf 56628540203047) (lf 140200551866551) (lf 2023651)) (node (node (lf 86321394720901) (lf 16913317990) (lf 86321394720901) (lf 86321394720901)) (lf 4094009357) (lf 7315529805) (lf 3211535)) (node (lf 87421443301511) (lf 3959873587) (lf 1040415) (lf 3211615)) (node (lf 18144022470681) (lf 4094124083) (lf 132506789404841) (lf 100066027552796))) (node (node (node (lf 13221601413) (lf 105565330604086) (lf 13221601413) (lf 13221601413)) (lf 1384489) (lf 7121298999747529801888) (lf 1121531562716496056)) (node (lf 113810124955783) (lf 4228259887) (lf 16040730831) (lf 3162407)) (node (lf 88520954929289) (lf 101716973625493) (lf 486445941139456068) (lf 3211631)) (node (lf 88521357598865) (lf 1548349) (lf 909419) (lf 100066161770526))) (node (node (node (lf 747680011046158471) (lf 15772155968) (lf 747680011046158471) (lf 747680011046158471)) (lf 128104984289445) (lf 1026932878448541828) (lf 8523833407)) (node (lf 1204243) (lf 1450033) (lf 14027399313) (lf 3178813)) (node (lf 87421711769747) (lf 135802505322647) (lf 1108016365787996386) (lf 98965710602256)) (node (lf 811043) (lf 106115557138589) (lf 139104127590605) (lf 12214255651))) (node (node (node (lf 92919001325703) (lf 15772221512) (lf 92919001325703) (lf 92919001325703)) (lf 1433773) (lf 8560262142083443753096) (lf 2040001)) (node (lf 1946329093) (lf 97318524493969) (lf 761947) (lf 3293511)) (node (lf 103914386137229) (lf 136901614297241) (lf 66528037642341) (lf 105563317338136)) (node (lf 125905692598437) (lf 35738356146207) (lf 131407143362735) (lf 16107462768))))) (node (node (node (node (node (lf 286725) (lf 17046683683) (lf 286725) (lf 286725)) (lf 125905692565637) (lf 34638307647519) (lf 508967238281003056)) (node (node (lf 92919001325701) (lf 126459138850916) (lf 92919001325701) (lf 92919001325701)) (lf 1532079) (lf 1695949) (lf 3227907)) (node (lf 99516071190675) (lf 97318390276241) (lf 1810525) (lf 3260747)) (node (lf 8117414157133615939724) (lf 136901614280873) (lf 57731139051561) (lf 10201423896))) (node (node (node (lf 4630585349) (lf 105565196386356) (lf 4630585349) (lf 4630585349)) (lf 96218610196615) (lf 9371810785588751483038) (lf 2056371)) (node (node (lf 112711552966797) (lf 16644923512) (lf 112711552966797) (lf 112711552966797)) (lf 12685025453) (lf 6241755149) (lf 3227925)) (node (lf 711652314142883974) (lf 12148170899) (lf 120960776274080) (lf 3162467)) (node (lf 18143888220177) (lf 8254906427) (lf 132506789388457) (lf 126454307012636))) (node (node (node (lf 1105927) (lf 12214689846) (lf 1105927) (lf 1105927)) (lf 26940786647049) (lf 5167980613) (lf 17114833147)) (node (lf 44531361882121) (lf 11879702695) (lf 62127843418185) (lf 3326247)) (node (lf 7969714099905612644488) (lf 846776247694688404) (lf 1062977070778040516) (lf 3342703)) (node (lf 88521223381137) (lf 35738221977629) (lf 1925347) (lf 126454441230366))) (node (node (node (lf 40134925950983) (lf 13423370312) (lf 40134925950983) (lf 40134925950983)) (lf 8560081976655523119240) (lf 1646665) (lf 17114833137)) (node (lf 14161191059) (lf 35737416605737) (lf 6241689621) (lf 3211583)) (node (lf 981886983818403986) (lf 9076626847213796245654) (lf 1108016365720846502) (lf 131951059927056)) (node (lf 1351717) (lf 139100905906333) (lf 69826572574823) (lf 13422362659)))) (node (node (node (node (lf 1106053) (lf 105564391079976) (lf 1106053) (lf 1106053)) (lf 8412526040113556504708) (lf 106115691405495) (lf 16175177905)) (node (node (lf 110511187435657) (lf 136354743648356) (lf 110511187435657) (lf 110511187435657)) (lf 1053944579064430754) (lf 1794255) (lf 3326211)) (node (lf 99516071190661) (lf 132503030800529) (lf 14832853149) (lf 3211601)) (node (lf 279240771163602958) (lf 136902151184537) (lf 66527500509225) (lf 16912678936))) (node (node (node (lf 4630814725) (lf 126455917625396) (lf 4630814725) (lf 4630814725)) (lf 127004935774343) (lf 292768064666468384) (lf 16712130791)) (node (node (lf 1215997189231337478) (lf 17047576702) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 11611185293) (lf 14832738501) (lf 3326241)) (node (lf 17593863929864) (lf 29140480991253) (lf 15504023779) (lf 3342691)) (node (lf 10625473221738958618640) (lf 12685107355) (lf 132506789159081) (lf 136349911810076))) (node (node (node (lf 319495) (lf 16912924726) (lf 319495) (lf 319495)) (lf 468400752277356552) (lf 5167947781) (lf 16846119099)) (node (lf 114908697059465) (lf 12819226791) (lf 14027448521) (lf 3260715)) (node (lf 7969822190145161560200) (lf 4161200178) (lf 1062977070777794724) (lf 3309947)) (node (lf 12953329821) (lf 11658630518499585654812) (lf 62129722662957) (lf 136350046027806))) (node (node (node (lf 40134926016521) (lf 16107724912) (lf 40134926016521) (lf 40134926016521)) (lf 385069) (lf 468418346611146760) (lf 2089201)) (node (lf 1220629) (lf 62126769446957) (lf 557076) (lf 3227973)) (node (lf 33537319477269) (lf 101717107974313) (lf 57731273498697) (lf 85772107743256)) (node (lf 55528894308389) (lf 1564735) (lf 13503584177088541573166) (lf 15435874339)))) (node (node (node (node (lf 1204359) (lf 126455112319016) (lf 1204359) (lf 1204359)) (lf 30239321546759) (lf 140200686117047) (lf 811059)) (node (node (lf 42333143965709) (lf 15772467302) (lf 42333143965709) (lf 42333143965709)) (lf 4094009381) (lf 1679437) (lf 3227913)) (node (lf 810733704834072708) (lf 3691421747) (lf 139103053652125) (lf 3277149)) (node (lf 855771900802187406) (lf 9150449853405299277976) (lf 128108608659657) (lf 10940022812))) (node (node (node (lf 13221568645) (lf 136351522422836) (lf 13221568645) (lf 13221568645)) (lf 127005875298439) (lf 35738289045536) (lf 16577781943)) (node (node (lf 96217938927759) (lf 16913465464) (lf 96217938927759) (lf 96217938927759)) (lf 15906218125) (lf 14832738445) (lf 3260709)) (node (lf 17593863929864) (lf 29140413874196) (lf 55531981545509) (lf 3309933)) (node (lf 88521357631641) (lf 12550824091) (lf 9150666052578913616040) (lf 10940039198))) (node (node (node (lf 10134610055) (lf 125357211287616) (lf 10134610055) (lf 10134610055)) (lf 101716705222823) (lf 125907571875973) (lf 1139548160517701820)) (node (lf 7674638247921714299016) (lf 16040583343) (lf 114912724066449) (lf 3277107)) (node (lf 50029859676187) (lf 105015777091751) (lf 6913024039) (lf 86871082516496)) (node (lf 303139) (lf 139100906021045) (lf 139104396091621) (lf 11275624488))) (node (node (node (lf 79791760605864921497911300) (lf 125357748158536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 876591) (lf 1044949476249731208) (lf 2072817)) (node (lf 1946361877) (lf 62126769446929) (lf 136903761928345) (lf 3211591)) (node (lf 2213753419977885646860) (lf 106115288719513) (lf 62129454243881) (lf 92369177608216)) (node (lf 88255274378863047984037892) (lf 35738356211759) (lf 132507192058031) (lf 1335403)))) (node (node (node (node (lf 1597587) (lf 136350717116456) (lf 1597587) (lf 1597587)) (lf 88858040197222780681601030) (lf 105015642808479) (lf 2023635)) (node (node (lf 95118293082253) (lf 139653412798566) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 6241755205) (lf 3244303)) (node (lf 100615985504407) (lf 3691405331) (lf 192422991314974) (lf 3277151)) (node (lf 35736342749213) (lf 4094124059) (lf 136904835915977) (lf 105563585773596))) (node (node (node (lf 11074183301) (lf 13087719478) (lf 11074183301) (lf 11074183301)) (lf 26940786663461) (lf 1614019) (lf 2056315)) (node (lf 113811198828687) (lf 7449485359) (lf 14027448463) (lf 3211559)) (node (lf 101715094462601) (lf 103915996881045) (lf 486445941139456036) (lf 3244399)) (node (lf 106113677910169) (lf 35738222026805) (lf 876643) (lf 105563719991326))) (node (node (node (lf 1122313) (lf 131954281152576) (lf 1122313) (lf 1122313)) (lf 101716168319113) (lf 843849) (lf 8523735103)) (node (lf 3422724115) (lf 35737416622121) (lf 132505178546321) (lf 3244349)) (node (lf 102815008792731) (lf 135801968320663) (lf 9076870068535266394278) (lf 100065222246416)) (node (lf 1351843) (lf 139101174472885) (lf 139104127590573) (lf 12215148598))) (node (node (node (lf 110511187370119) (lf 131954818023496) (lf 110511187370119) (lf 110511187370119)) (lf 1417379) (lf 745549) (lf 1974465)) (node (lf 3557007381) (lf 132503030849705) (lf 8255152219) (lf 3342663)) (node (lf 121506572181645) (lf 106115288703145) (lf 62129454227529) (lf 13087473688)) (node (lf 99517145063557) (lf 69823350956079) (lf 8855513644349823500462) (lf 16643981347))))) (node (node (node (node (node (lf 155655) (lf 17046986878) (lf 155655) (lf 155655)) (lf 125906229436549) (lf 69823216672815) (lf 508967238012370992)) (node (node (lf 110511187370117) (lf 15301697636) (lf 110511187370117) (lf 110511187370117)) (lf 1925295) (lf 1679555) (lf 3252619)) (node (lf 99516339626131) (lf 132503030833321) (lf 6241869853) (lf 3293515)) (node (lf 8117414157133615890572) (lf 136901614280857) (lf 66528037642313) (lf 15771828248))) (node (node (node (lf 4630618117) (lf 13087703092) (lf 4630618117) (lf 4630618117)) (lf 127005338443943) (lf 1581121) (lf 1859763)) (node (node (lf 918828891648401540) (lf 2064491) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686285) (lf 14027432133) (lf 3326235)) (node (lf 819738705199775878) (lf 12550856883) (lf 1859683) (lf 3195235)) (node (lf 35736342732825) (lf 3959840795) (lf 136904835899593) (lf 10469859356))) (node (node (node (lf 2617319431) (lf 15772074038) (lf 2617319431) (lf 2617319431)) (lf 468400752277372964) (lf 6778593349) (lf 16980599003)) (node (lf 2951623176328392572936) (lf 12819243183) (lf 62127843385361) (lf 3162411)) (node (lf 7969822190145161576596) (lf 846777897163456660) (lf 1062977070778040484) (lf 3252619)) (node (lf 106113677893785) (lf 35738221912093) (lf 2056427) (lf 10604077086))) (node (node (node (lf 22541666164741) (lf 15436636262) (lf 22541666164741) (lf 22541666164741)) (lf 8560118005452542083208) (lf 5436416069) (lf 2089213)) (node (lf 14161207443) (lf 26941055115281) (lf 753732) (lf 3326271)) (node (lf 1286173) (lf 9076653869361651826838) (lf 1908841) (lf 136349106503696)) (node (lf 29140078370853) (lf 7084401006900703232156) (lf 69826572574767) (lf 13423108168)))) (node (node (node (node (lf 1204357) (lf 13087604776) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 106115691405471) (lf 8892402629997261095088)) (node (node (lf 110512261177481) (lf 16913301604) (lf 110512261177481) (lf 110512261177481)) (lf 3288703013) (lf 1794243) (lf 3350935)) (node (lf 99516339626117) (lf 8855301943827497320616) (lf 139103053766813) (lf 3244369)) (node (lf 87421577519247) (lf 136901614182553) (lf 108807456308923179341512744) (lf 139648178307096))) (node (node (node (lf 9463472261) (lf 12080472116) (lf 9463472261) (lf 9463472261)) (lf 100617059360903) (lf 35738289143856) (lf 16712130743)) (node (node (lf 1215997190170861574) (lf 136355548954736) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 15906218149) (lf 15906480325) (lf 3178789)) (node (lf 2147688468) (lf 33538661720085) (lf 8634112179769926238370) (lf 3178857)) (node (lf 10625612834976808796184) (lf 16845873339) (lf 136904835670185) (lf 16912711708))) (node (node (node (lf 9597689991) (lf 139650191573046) (lf 9597689991) (lf 9597689991)) (lf 97318121824421) (lf 6778560517) (lf 16980599021)) (node (lf 114908697043081) (lf 11745419407) (lf 114912858284177) (lf 3309867)) (node (lf 1269787) (lf 3691397158) (lf 1892455) (lf 3342715)) (node (lf 10805780625) (lf 11658617006051033448476) (lf 62129722466349) (lf 16912728094))) (node (node (node (lf 40134926082057) (lf 16644595832) (lf 40134926082057) (lf 40134926082057)) (lf 483373) (lf 128107668906181) (lf 2089153)) (node (lf 1677893651) (lf 35737416572945) (lf 16711885001) (lf 3293509)) (node (lf 51129505521685) (lf 101717107974297) (lf 57731273498665) (lf 86871619387416)) (node (lf 55528088969221) (lf 35738356244535) (lf 13503584176538450182190) (lf 15436374118)))) (node (node (node (node (lf 1335431) (lf 11275165736) (lf 1335431) (lf 1335431)) (lf 56628540153895) (lf 106115691307167) (lf 8188084274)) (node (node (lf 9887797121270329483268) (lf 131956831289446) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3020201997) (lf 5436448837) (lf 3326217)) (node (lf 87421443301523) (lf 3959857203) (lf 1040475) (lf 3342685)) (node (lf 855771900802154638) (lf 1531963) (lf 128108608659625) (lf 92369446043676))) (node (node (node (lf 10000375941) (lf 16912908340) (lf 10000375941) (lf 10000375941)) (lf 6715398561535624495238) (lf 35738154827808) (lf 2039929)) (node (node (lf 113810124972175) (lf 139654620758136) (lf 113810124972175) (lf 113810124972175)) (lf 1433647) (lf 15906480269) (lf 3309861)) (node (lf 88520954929301) (lf 32988905898004) (lf 57731139018789) (lf 3342701)) (node (lf 88521357631633) (lf 16845856923) (lf 1925227) (lf 92369580261406))) (node (node (node (lf 11208351879) (lf 126456722931776) (lf 11208351879) (lf 11208351879)) (lf 128104984289447) (lf 125907840311429) (lf 2089087)) (node (lf 7674638256168252850312) (lf 16040452239) (lf 14027432081) (lf 3309875)) (node (lf 10404368998033204142098) (lf 101717107859607) (lf 7449927719) (lf 9663963152)) (node (lf 319523) (lf 139100906021021) (lf 132507057823949) (lf 12080021539))) (node (node (node (lf 84122371432583) (lf 126457259802696) (lf 84122371432583) (lf 84122371432583)) (lf 876603) (lf 1044953874296242312) (lf 2072769)) (node (lf 1677893637) (lf 91882494649641645491191824) (lf 136354006106264) (lf 3227975)) (node (lf 3394471143134332092428) (lf 101717107875993) (lf 66527500755017) (lf 98966247473176)) (node (lf 88255274414894044026257412) (lf 35738356211743) (lf 140203773452495) (lf 1925283)))) (node (node (node (node (lf 873787397950718084) (lf 16912810024) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811084653856798556166) (lf 140200551833775) (lf 2023603)) (node (node (lf 112710479126669) (lf 16107044971) (lf 112710479126669) (lf 112710479126669)) (lf 7315234829) (lf 7315497029) (lf 3326223)) (node (lf 100615582834823) (lf 92484965266054652776169490) (lf 1810649) (lf 3293535)) (node (lf 18144022437905) (lf 8254890043) (lf 136904835915945) (lf 13087506460))) (node (node (node (lf 13221666949) (lf 109963377180726) (lf 13221666949) (lf 13221666949)) (lf 22542605918217) (lf 1728707) (lf 8523833403)) (node (lf 927837190414786694) (lf 4228243495) (lf 16040714383) (lf 3227943)) (node (lf 119309428007063) (lf 846777897163571364) (lf 468429893160960036) (lf 3260783)) (node (lf 10805829785) (lf 35738222026781) (lf 1007723) (lf 13087522846))) (node (node (node (lf 13745036271623) (lf 136352327729216) (lf 13745036271623) (lf 13745036271623)) (lf 128105521225897) (lf 598023) (lf 69827176546366)) (node (lf 27489535688723) (lf 26941189333009) (lf 16174948497) (lf 3277117)) (node (lf 120407194837147) (lf 7010591510958326464662) (lf 1071984270166999206) (lf 105562780467216)) (node (lf 1368227) (lf 103915996946589) (lf 8855504637150434525356) (lf 12885426211))) (node (node (node (lf 110512261111943) (lf 136352864600136) (lf 110512261111943) (lf 110512261111943)) (lf 1532077) (lf 876621) (lf 3162371)) (node (lf 3556941829) (lf 106114751783057) (lf 1007707) (lf 3162443)) (node (lf 6936696433977169445004) (lf 106115288703129) (lf 62129454227497) (lf 109961363914776)) (node (lf 125906229469349) (lf 69823350956063) (lf 9372026984762365821102) (lf 16644333688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c2321c5bf0c85 0x212245dc19d07ee 0xd9a45ec8430ae2 0xd8a1afc35f0c3e) (w 0x7f41a343678642 0xb2c26048bf821e 0x230e2d084749183 0xcca258c4b1014d)) (q (w 0x2fa462c31501f2 0x189c2ae48c785ae 0xc541a648c98c3e 0xd1412e83409197) (w 0x56c083817e84bb 0x1b063a086c0919b 0x233e42f838f1019 0x2346338867b10c1))) (q (q (w 0x234e43081c30f9d 0x203246ac1bf0295 0xa3246bc38306fe 0x21fa207c40f082e) (w 0x1dfa20bc4f309e2 0x236620b878b09de 0x236e41a8671106d 0x207246ec38d119d)) (q (w 0x233e46788dd0712 0x23761c183871039 0x1ef246fc5710c0d 0x23860a581d1037e) (w 0x238e319842106c5 0x203442985ab10a9 0x20341bb883a91cb 0xdd41c4880a91cf)))) (q (q (q (w 0xdcc3bd48e791ce 0x23a647387790eea 0x1dd43bd838b0f15 0xdf43bd48cf919e) (w 0x214a475c8d70eea 0x13c444148ed89e2 0x23c627887c091df 0x2374404838f1069)) (q (w 0x7fc444828c91e7 0xa3247ac1dd03f2 0x187c1a048f783f2 0xc0e181828c91f3) (w 0x195247dc1b50321 0x13c43d048fd896e 0x240618a833491ff 0x2022481c2af0519))) (q (q (w 0x235e46b88250712 0x120c36787210e0d 0xc941a0490584f2 0x24262d7863a920f) (w 0x1b4613c868f0da1 0xd7a485c63306c5 0x243e209890d8452 0x208a488c6150a7d)) (q (w 0x202a489c80906ee 0x244e489838306de 0x129e23b84a708f1 0x7a48ac2a30519) (w 0x2112437c7ff10de 0x212a48bc81706ee 0x1e0248cc377071e 0xd0248dc7890af6))))) (q (q (q (q (w 0x88c1af491d87c6 0x106e20d828c923f 0x99a490c1d11049 0xd92491c1dd03be) (w 0xd9230ec61d0c52 0x1b3c13c46298c66 0x168411682688d9f 0x1ed43df801e924b)) (q (w 0x2476190891c8f7f 0x213c08f8119003d 0xfe41a8492790e6 0x24ae0f683369253) (w 0xd2a496c08d0289 0x4240a6492f87f2 0x24ce25785e09263 0x1a1249ac3ff0869))) (q (q (w 0x24de00586cb0e8e 0x15142a482af0bc1 0xaa4157826a9273 0xf8414642af8bc2) (w 0x23dc1a1493b87aa 0x24f63a3870291ef 0x151249fc3210685 0x176c2a349418bb6)) (q (w 0x251618a834a9287 0xf5e1eb83e50519 0x108a4a3c1ed0a7d 0x25260cb81910762) (w 0x3aa346c68f0d19 0x183449940eb864a 0x151c13585490552 0xa32306c38503fe)))) (q (q (q (w 0xd0c1a084190556 0x18aa347c32106ce 0x110c2a24933864e 0x241a4a6c4e71297) (w 0x41c48e4907820e 0x25460f68246929f 0xc9c14649538afe 0x255e087891c92ab)) (q (w 0x214a4acc3f91289 0xa324adc855088e 0x111c273495d8c96 0x258607a879892bf) (w 0x1a1634386850015 0x20aa343c15d0325 0x20fa4b1c829088e 0xd8a4b2c841088e))) (q (q (w 0x259e0ef823112aa 0x18aa4b4c321067d 0x89c146496b8766 0x25be07c890092db) (w 0x24fa49bc93704f1 0x110c2a4497186e2 0x1b2c13c497383ca 0x1c0e38184828d97)) (q (w 0xa324bac3d10519 0x1e741e9c3df07a6 0xebc47b497790b6 0xd1247bc5c70c4a) (w 0xbc44a949798c4a 0x25f607a87aa92f7 0xd024bfc03d0681 0x3e419a49818556)))))) (q (q (q (q (q (w 0x258607c89609307 0x25a24c2c3130689 0xdc41b3498786e2 0x262e2ee85469313) (w 0x19fe340867f0015 0x260a340c5c712b9 0xd424aec1d503b2 0x57c0c1498d87ee)) (q (w 0x26460718190931f 0xed61db83b50c55 0xfa21dbc05d0285 0x2440a643ad875a) (w 0x264e153828c87d3 0x25d24cac3870c75 0xaac1f5497587b2 0x26662798994932f))) (q (q (w 0x266e1bd811d06c5 0x267619a86150a79 0x267e00d80170249 0x1eea4d0c0f50f35) (w 0x55448249a38a36 0x13642d8415382a6 0x164c296856082ab 0x3409249a58c5a)) (q (w 0x25fc4c349a7801e 0x111c276497f8642 0xf7445489749353 0x26ae4ad84ec92eb) (w 0x26b627785a70c75 0x24124d7c93b10c1 0x14b42ae45e98bd2 0x13bc2ce863a9363)))) (q (q (q (w 0x26d6029814a9367 0x4340a680330685 0x26e60438930936f 0x22e44ddc51b0f9d) (w 0x52c0188146937b 0x18b42c9863a937f 0xd041d589969383 0x2d416c49978686)) (q (w 0x271611883609387 0xd824e3c15d0771 0x60a4e4c633082a 0xb1c48a49cb82ba) (w 0x2736313833e922b 0xd0a4e7c6310ac1 0x12dc05549d18c4e 0x1a36346800a93a7))) (q (q (w 0x1f224eac06d08d9 0x276608e89d78a36 0x276e2c485831115 0x26f24eec23506c9) (w 0x136c06b49df823a 0x278e05a819693c3 0x10924f2c0b101ad 0x107c20d49e78756)) (q (w 0x27a610383428837 0xd924f5c2d106c1 0xb361908367059a 0x27b630c8649051a) (w 0xd9a4f7c5290ab1 0xb344f349f18c6a 0x26041a149e786ce 0x27ce33a88b49303))))) (q (q (q (q (w 0x27d617882ef0ec9 0x10741af82cf032d 0xd9a4fcc1bf13ef 0x1a3c4f349fb8836) (w 0x279e1908341059a 0xd9a4fdc63313f5 0x22c24fec4150c66 0x11e24ffc76905e6)) (q (w 0x342500c4d90b32 0x18aa501c05300ae 0x216c4d74a0581ca 0x281e02c8360935f) (w 0xd7a504c4f11051 0x24f43764a0b8826 0x21f249ec4510906 0x238a506c58d0b12))) (q (q (w 0x223a507c321023a 0x82a508c881088e 0x231a509c039055a 0xec25848c7897e) (w 0x284e0ee8a128963 0x14ba2fec5c30bf9 0x10fc271452f8882 0x116e21e845a89c7)) (q (w 0x8da22cc43d08b1 0x77c11c423783be 0x17fe2e185fe8473 0x17822efc5c10bbd) (w 0x77410545e18b82 0x8260ee82088417 0x2622106c1dd0419 0xdac4fe49898c5e)))) (q (q (q (w 0x283e1b78a0e93fb 0x174a48ac1dd1229 0x16e42e845d38b72 0x8760eb821c8ba3) (w 0x87a110c1d70441 0x76418f421f83ae 0x7ce0ea81f2863f 0x17ba2f6c5bb0bd9)) (q (w 0x16ec2f545ef8b76 0x14ae2de852a8bd7 0x7da0fac1d503e9 0x48c48741f783aa) (w 0x249603f8924921f 0x25da493c807124d 0xdc44bf49778fc2 0x266e317899a92ff))) (q (q (w 0x259a4d9c62d1365 0x170415749678c6a 0x17a62dd85e8855f 0x1a3a460c2c91181) (w 0x1a2c005468f859a 0x1a0e341800a8d17 0x9e2005c6890015 0x1b2413c46898d8e)) (q (w 0x9e636682788d8f 0xc7a364c6d5063d 0x1b6418f46cd8dae 0x1b5637f8482863f) (w 0x120a36bc7010905 0x1c1c24146d98e0a 0x120e38484828dff 0x14aa380c7290a55))))))) (q (q (q (q (q (q (w 0x1c9c29547058e5a 0x1c26395852a8e0f 0x190a295c7250a55 0x1d3432147258e9e) (w 0x1b8e3a486e28c87 0x1bca35dc7490d75 0x1d2438c46f38e92 0x1c9e3a487388e33)) (q (w 0x1b52344c7490d11 0x1d2429546d58e92 0x1a8e3a586a28a57 0x1a0a358c74b0d61) (w 0x1d2c36346838e96 0x1b5e3a586d68d8f 0x1a52383c74b0e0d 0x1d1c35246958e8e))) (q (q (w 0x1ace3a386b28d4b 0x1bb235fc7470d7d 0x1d1c37b46ed8e8e 0x1c063a387008def) (w 0x1cfa35ac7410d69 0x1d0437c47298e82 0x2e3a0800a8df3 0x1b6213cc74104f1)) (q (w 0x1c8437746d98e82 0x1bee39086fa8ddf 0x1a2a38fc7210e3d 0x1c8437f468b8e42) (w 0x1b9e37486e68dff 0x1ae234fc6e90d3d 0x1ba435346b98dd2 0x1b1637486c48d4f)))) (q (q (q (w 0x1b8234bc6e90d2d 0x1ba435646e18dd2 0xc7e374831e8d5b 0x7a374c86b003d) (w 0x10fc00f448b8916 0x10f621e801e887f 0x7a390c7e3003d 0x110400f472b90d2)) (q (w 0x121e243801e8883 0x7a247c48f003d 0x219400f472d901e 0x1cfe428801e8e73) (w 0x7a3a0c871003d 0x21b400f474790e6 0x1d2e41e801e8e93 0x7a3a6c867003d))) (q (q (w 0x209c00f474f8efa 0x7e3cf801e8efb 0x124a00ec01d0925 0x6424940138026) (w 0x124e3fb86e88033 0x1c82297c1e30a5d 0x1fd439546e983a6 0x11060f184408e43)) (q (w 0x1c12395c373121d 0x76c384470583b6 0x14ae0ed852a8e13 0x1c02383c1db0e0d) (w 0x1f54396470183b6 0x1ce63f387388e5b 0x1d0239fc7e10e7d 0x201c3a347419006))))) (q (q (q (q (w 0x1d263fd87488e8f 0x1d323a5c7dd0e95 0x1dcc3a7474d8fde 0x1df63ec877c8e9f) (w 0xd7a00fc795003d 0x16a4306479f92ce 0x1f8e0f6899c8c1b 0x1fd608f81190e7d)) (q (w 0x1fde0f689110661 0x1eba407c07d1401 0xcc1054827878a 0x21ba41ec3431302) (w 0x22940098019003a 0x136422a847a90a3 0x46421e48658b46 0x4644374867823e))) (q (q (w 0xfdc1a64869823e 0x21b631a856090d7 0x265c1b048718456 0x26041f5834090e7) (w 0x242a325c6250c96 0xffc218490b8836 0x24461e28436921f 0x259e26c85ad08f1)) (q (w 0x24124cec3c5121d 0x14fc2dc8293093e 0x11744164a018a7a 0x146437f4a159052) (w 0x20cc2f2882c942f 0x224422388829433 0xffc1fb884e9437 0x287e18a886a943b)))) (q (q (q (w 0x10d2510c8331092 0x219c23b4a2385ea 0x289e0fe8342944b 0x15ec4154a298642) (w 0x15ec4594a2b9066 0x15ec4244a2d9122 0x161c43a4a2f9082 0x15ec4584a318af6)) (q (w 0x225a51ac88f1467 0x10fa51bc56b0af6 0x220230ec61d0452 0x182251cc88f0b02) (w 0x157251dc587098e 0xf419f4a3d8456 0x29065098186947f 0x86449b4a43868e))) (q (q (w 0x83c12342198426 0xbfc1464a4583ca 0x85c2ac42ff8612 0x291e10b89ee8613) (w 0x181249bc31b126d 0x91a524c5b90b76 0x174a525c1d703aa 0xd322e9c6ff0e6a)) (q (w 0x3b42764735863a 0x293e077812e949b 0xd12528c5e30c0d 0x1741264a5383ca) (w 0x1b7a52bc1e514ab 0x1cfa1e7c3cf04f2 0x29660098019003a 0x296e037844708d9)))))) (q (q (q (q (q (w 0x1d1a52ec215069d 0x297e45680130032 0x298604d808301b1 0x10ea4f2c07913c9) (w 0x133c06c4a6386d6 0x20e04d80830026 0x298a532c36b06c5 0x18c0994a638826)) (q (w 0x76c29e87e894cf 0x17943014a6983aa 0x7dc34586b694d7 0x29844f2886e94db) (w 0xaec15e865e93cb 0x16fc2dd865e94df 0xd14190839294e3 0x1ccc2e84a73868e))) (q (q (w 0xa4c399c5b90daa 0xbdc34486d294eb 0x29de36a870a8d13 0x174253cc4030695) (w 0xc6c53c45d18526 0xc841b5834094f3 0x270e20e89c294f7 0x14f253ec1e51309)) (q (w 0xae41a84a7f8b7a 0x7945394a818576 0xaf415c89ee9507 0x19c07b8134950b) (w 0x2a26294853c950f 0x2a2e1ee83db0f5d 0x102a546c3dd14f5 0x1bc1244a8f874a)))) (q (q (q (w 0xdac1ee89689523 0x127425185409527 0x1c0c0778684952b 0x1026204865e952f) (w 0x229c42c86691155 0xdac54583469533 0x2a76251853a9537 0x5d254fc4dd0c1d)) (q (w 0x16e453f43bf877e 0x29961908a6494ff 0xda2550c06f0269 0xa41244aa38462) (w 0xf744018974954b 0x29065208a72954f 0x139a52cc85b14b1 0x16f429d4aa9892e))) (q (q (w 0x18fc32f4aab8b72 0x2abe37b8702955b 0x2ac616e82e50d9d 0x2792559c3e314e5) (w 0x192432a49e5836e 0x25a44bf820a956b 0x17d42b14ab786e2 0x293c54386849573)) (q (w 0x7452f4a8794ce 0x77419f4a5f915a 0x1e541ed8abb83c2 0x7400c87488f2b) (w 0x116c23b4abd9142 0xb4411b44a7894e 0x14ba11bc5610ab6 0xd4238452f8b8a))))) (q (q (q (q (w 0x116c2384abf88f2 0x28fe51f834088b7 0x17fa4e2c41d1389 0x26c39f44bb8976) (w 0x2b0606b80d90162 0xd82561c1e50685 0x10da562c223083e 0x88c1b042eb85d6)) (q (w 0x113c07b84e8958f 0x2b2e08583409593 0x64c0c882d3017d 0x2aa566c48d017f) (w 0xa9c01b84b502fa 0x5320bec0d301ae 0x207a567c087021a 0xbd451d4ad18cee))) (q (q (w 0x277631a89dc9477 0x522569c0530ac1 0x206a56ac36500a6 0x53256bc8130af6) (w 0xf8c40f4ad98102 0x46c0a54adb8682 0x2b7e03b81bb15bb 0x2b8656781170e59)) (q (w 0x532571c52d15a5 0x1522572c14700a2 0x1bac2284ae793a2 0x231c3304ae98cfe) (w 0xd0c4c0820a918f 0xb3c31a82388417 0x2bb62ee865495d7 0x151a463c625118d)))) (q (q (q (w 0x206a2ecc5d90406 0x3b41db4aef8b0e 0x151a578c4ed08da 0x14b42a24af38a5a) (w 0xb544f54af58b26 0x484091872c93d7 0x269611a89a495ef 0xc843178a071311)) (q (w 0x15602a8124940f 0x15b457cc4470a7d 0xb1411c4afb8a52 0xd7c02b819695fb) (w 0x2c0617a860695ff 0xd3439a821b126d 0x13ec275493786a2 0x24c604289309607))) (q (q (w 0x65a582c2070689 0x7fc1a34b07817a 0x130c2924b098706 0x7240df81629617) (w 0x2c36266852482c7 0xd1a587c0fd0665 0x8da588c1ff06fa 0x2afc22d4b138b2a)) (q (w 0x24261c7890888b7 0x4240c3802f0289 0x24b60dd892c962b 0x50a1c0c3810681) (w 0x51a0ddc1bb0116 0x43c5824b17837e 0x2c661778434960b 0x151a58dc5050a49)))))))) (q (q (q (q (q (q (q (w 0x46c0cb4b1d8baa 0x24220b1c01502c6 0x184c1a6490989ea 0x19242818164963f) (w 0x2c86207843a8a07 0xbd4591c1a90869 0x2c9e18a8616964b 0x10c2594c3150665)) (q (w 0x2192595c3f70342 0xad42f04865810e 0x2cbe2968548965b 0xd32598c3f9085d) (w 0x2cd618a8b3387f2 0x18ea59bc2b30bc1 0xbc43034b398b3e 0x2cf6048883c9677))) (q (q (w 0x60a59fc07d0289 0x99a5a0c1c70216 0xdec31d4b43845a 0x2d1e107824a968b) (w 0x11ea5a4c4d90a49 0x1f40a5447b89b2 0x47c56a4b4b823e 0x105620a835e95ab)) (q (w 0x26725a6c22b06c9 0x169c5a2499d833a 0x19525a2c4f50c5e 0x4141a14b4f8a0a) (w 0x2440a54b5183fe 0x5225aac4f116a7 0xab41044b3d967a 0x2d661b6834096af)))) (q (q (q (w 0x2d6e1b681ff127d 0x2d760ff8323067d 0xd82181c2f90605 0x18c42ad4b5f8c6a) (w 0x2d8e27d848296c3 0x18d44994b658946 0x17c431885629267 0x2da6020820896cf)) (q (w 0x21c25b5c3e30f39 0xf5c55a4b6d8a5a 0x3fc3464ab5851a 0x3844c84b6f81e6) (w 0x24ec576828c9323 0x592576c41d0832 0x134c00c43b18762 0x161c44b4b71899a))) (q (q (w 0xeac1464b738aee 0x22840098abc96eb 0xe40178260957b 0xf40188260805f) (w 0xec61d8819096ef 0x7d25b6c59716d9 0x1b2c34586b314ba 0x1341a74a5d8d9e)) (q (w 0x1f4c5ad87e896f3 0x20025bdc5790ad6 0x4344f44b7d87c2 0xc8408f81190dd2) (w 0x2e061d98a0496ff 0x1e4c091810f0dd1 0x3840d081a70f66 0x2e1615282609707))))) (q (q (q (q (w 0x2b1a5c3c2a516ed 0x19c44004b898822 0x1fb42f285589717 0x16545c7c7f9171b) (w 0x159c0ed81d70b46 0x76c0ea8af89723 0x7540eb8a909727 0x165c2d28b8e9523)) (q (w 0x2e443f28a910fa6 0x2e3e2b381db03ae 0x2604129841b06c1 0xc843f981d30686) (w 0x1a42129c36d0c66 0xbbc03985ed0e4e 0x4dc09787708e4f 0xd925c8c19901da))) (q (q (w 0x4343748229023e 0xc843198253020a 0x19dc400425386da 0x2e5e33a8800972b) (w 0x1fe45ccc2f11495 0x2e543ef8567172e 0x1fa45c987e49737 0x2e762b385a50b5a)) (q (w 0x20045c786671009 0x1fa42b38b92971f 0x199c4004b8f971e 0x15642f28804973f) (w 0x1f942d087ed173e 0x75c5ce87f9171e 0x2e6c3e9856703b6 0x76c0eb8b8c971f)))) (q (q (q (w 0x94c40287f90ace 0x2e6c3e98b8f0ee2 0xdb40868a28971b 0xd9431a8b8c973f) (w 0x1ba4114811f173a 0x2e7c1b68321020a 0x2e6c3e98b8f0ee2 0x1ecc0ce890e9743)) (q (w 0x2e745c68635138a 0xd043c983bb1276 0x94c4028ba1123a 0x1f4c1b68b8f0ee2) (w 0xc843f981d31736 0x94e5ca87df1002 0x2e3608f81190dd1 0x141432a85c914d1))) (q (q (w 0x1fa42b584eb1002 0x1ec133833d03fe 0x41408686e90452 0x94c5c587fd01da) (w 0x18d43f6861906da 0x1f942788b3c971f 0x1fb41b6832108ba 0x2e3e5c78b5b0c6a)) (q (w 0x1f7c5cdca8d1001 0x2e340868a26973b 0x2e3e1b68321171e 0x24fa5d0cb9f1719) (w 0x10344f34ba386da 0x2e8c0fc89fb051a 0xd9c16687f303a6 0x2e8e1b68b8f1742)))))) (q (q (q (q (q (w 0x2e96082810d0dd1 0x2e841b282291746 0x2e3e1b68321171e 0x7fc146852f12d5) (w 0x2e863f981d303f2 0xdb419083ab067d 0xa345be833e9747 0x74c0728ba11746)) (q (w 0x8ac1b382cd0fe6 0x2df61b6832106ca 0x2e8c14682a5147d 0x1ba40fe803104d6) (w 0xb341b3822916fa 0xc843f981d306ca 0x99a5bec36d04a6 0x20125d0c1fd0062))) (q (q (w 0x7e420d8ba38a36 0x14409182670f66 0x74c1ac8ba10dd2 0x3841b682530fe6) (w 0x2ea62ea8800974f 0x20025d5c1a7025d 0x1e4c5d587df1526 0x16437481fd021e)) (q (w 0x2df40708ba706c2 0x2e3c3b8836d0642 0x146c3d94b7d81da 0x2e843748123174f) (w 0xdb412980e106ba 0x2eb65be8633100a 0x20025d7c4d90c1d 0x2ec63f981d31276)))) (q (q (q (w 0x2ece1b68321067e 0x88c1af82c704c5 0x2eb41b682531766 0x9a402e81309767) (w 0x1ba25dac22305fa 0xd7c1dc822901c6 0xa3428d87b30832 0x27bc2f287f9176a)) (q (w 0x7e40ff87e90ad6 0x2eb45d9803d067a 0x18cc31a88050fda 0x75c0768b7d0c32) (w 0x1ff419087f303a6 0x1dc41b682531716 0x48c3744b7d971e 0x88c20e835f0242))) (q (q (w 0xd041a181fd1762 0x2e3e5be836d0642 0xdb41908bb10681 0x20143198ac516fa) (w 0xc845c787b30a36 0x270c3ab4ac586da 0x156416d82ef0bc6 0x1f7c28d87b31496)) (q (w 0x1f4c0ed81d71736 0x2dec3198805158a 0x2e2c3fe86350fda 0x11d42a18a1296fb) (w 0x1d5c26e80d50c1e 0xbbc02e87e50ff2 0x292c1248a9105e2 0x150e3e981d503ae))))) (q (q (q (q (w 0x2dec5628253173a 0x274a5c7cb8b0ffa 0x71406a860f0072 0x1fe43ab814309ba) (w 0xbc4177805d0fca 0x1f7c525824908ba 0xd745c787711736 0x75c16882cf058a)) (q (w 0x2b143e9825303aa 0x2dec190834304f6 0x2e2c3fe86350fda 0x107c5d140d596fa) (w 0x15641788726838b 0x1f7c525824908ba 0x140eb851b1736 0x9cc0ed81d50012))) (q (q (w 0x7141b082310fda 0x1ecc5bf87e90b06 0x1f4c1668771023a 0xc845c587fd158a) (w 0x8c44d8400581aa 0x27ac2a187de8013 0x35452582db04a6 0xd0c56287d3000a)) (q (w 0x9ce1678b9b0642 0xd844e181c50f65 0x1a43ab827313d6 0x75c525824905b6) (w 0x2b143e9832103aa 0x1fa2002c0d5000a 0x15e42c187ed0012 0xc8406a89eb000a)))) (q (q (q (w 0x1f4c1298b8b0ffa 0x27ac2b14005958a 0x94c19086350462 0x1d5c54f87e481ab) (w 0xbbc23485c90ff2 0x924534853f05e2 0x104416387df1496 0x15e40ed81d503ae)) (q (w 0x3443ab41c58a62 0x1e4c09781a51722 0x43c018877104e7 0x8bc374810d006e) (w 0x7141b082cf058a 0x3543f680ed04a6 0x2b143e98b8b0ffa 0xb34070832113d6))) (q (q (w 0xc413941c5800a 0x8bc3748037021e 0x38407682cf058a 0x1fa45bf8771000a) (w 0x4ba01bc2cd038a 0xd8420887df1706 0x1fa45bf8771006e 0x3b419082cd038a)) (q (w 0x270c02a4037800a 0xb6c2f1875705b2 0x4c4525855900d2 0x76c0eb835b01c2) (w 0x1fb42bc800501da 0x4a456287d301aa 0x1565c587fd006e 0x1541af841d174d))))))) (q (q (q (q (q (q (w 0x15601b8633100a 0xb4c124805d00b5 0x4345c686e906be 0x75c02a8771020a) (w 0x1fb42bc800503aa 0x1f4c5c587fd01aa 0x13743fc4055958a 0x17940e2c75708ea)) (q (w 0x17403487e50886 0x92454884ed0ab2 0x15e40ed81d503ae 0x1541178ba50ee2) (w 0x1fb401b8633100a 0x1ff400280ed01aa 0x2b143e982531716 0x1f9422181c4800b))) (q (q (w 0x13b417882ef00ba 0x15e452582491522 0x1f4c12981d503ae 0x3b41b587df158a) (w 0x1ff4002836f0ee2 0x172429e40379716 0x1374004860f0fd2 0x1f943fc87570bea)) (q (w 0x2a4416d82f105de 0x18d40ed81d51496 0x1fa42fa800880ab 0x1542c485830ff2) (w 0xdc02ac7ed0c6a 0x1f4c1298b8b0ffa 0x1dc41b587df158a 0x1fa201bc00506de)))) (q (q (q (w 0x183c2e48a891752 0x178c3fc875709ba 0x156416d82f105de 0x76c0ea81d71496) (w 0x94c5bd8a910fca 0x1dc401b8ac50fa6 0x141b587df06de 0x1dc402a8b8b0ffa)) (q (w 0x141b5836f0fbe 0x1f4c1298b8b0ffa 0x2d3c2734005958a 0x80c221828d0c92) (w 0x24ec2ea85470a8a 0x143f981d31002 0x160c3f4852d04a6 0x16243fc85790fda))) (q (q (w 0x2e2c3fe8ac50fa6 0xde2788478800b 0x1f7c1788b970ff1 0x1f4c0028a4b172a) (w 0x16245cc4005958a 0x1f7c497880480ab 0x7640eb86770cce 0x262a002c0050fb6)) (q (w 0xeec32a40d58406 0x74e16588c8838b 0xd4117c4af08b1 0x9ce1c181ba84a7) (w 0x2c8216cc2271571 0xf445ae41bd837a 0x14400435b86fa 0x47c03d8142800b))))) (q (q (q (q (w 0x18bc1bc863a86bb 0x144ae87d689bb 0x183e2c08b928a87 0x1f7c3c983c50661) (w 0x7540ec81d10392 0xcd2374c0050fae 0x1f5c0ec81d501fa 0x1b5438941d5800a)) (q (w 0x1d5e24e87278a16 0x1fc427584ed09fa 0x7540ed81d90c2e 0x12dc15a85de83ab) (w 0x76e27883e883b3 0x183c3f68b6d0fd1 0xddc0ed87e508ba 0x25643ed80550fa6))) (q (q (w 0x19dc33387df100a 0x19d43fc81d501da 0x1f5c40081d70dd2 0x1ff42a18771000a) (w 0x512002c8010ce2 0x10740cb40558122 0x22059c0b303ab 0xc9c4e340098c6a)) (q (w 0xfa602e846c83af 0x2cb22a1c4db14c1 0xdc4503460f896e 0x1dc61b68a288dd3) (w 0x27ba3c9c4f1101d 0x18d44e247b38ad6 0x1f5e27888648fa7 0x2d923edc3db1681)))) (q (q (q (w 0xe0c5a847df8b72 0xb662cd82d88fcb 0x192a1aec37706b9 0x15ac544464b8c8a) (w 0x1fb62c28a5a8fd3 0x2b022e9c5b90ba5 0x186c2b147f1836e 0xc943f245638abe)) (q (w 0x1fce2b78a468fcb 0x129a3fcc4991551 0x1d9a3fec477007e 0x21ba400c81d011e) (w 0x251a402c81d00fe 0x7640c3480f8a52 0x85c18a834e83b3 0x1b2c2e685ec90cb))) (q (q (w 0x251e002873d0b76 0x2ba24aec7050c2d 0x144c3ce49b1800a 0x271e08687f4938b) (w 0xd2e1cc839b0695 0x274e32286330c55 0x1f3a023c0470439 0x1e3442688b9141e)) (q (w 0xe0c5654a07906e 0x1ec1148266941f 0x540068114948f 0x1b5c38d851c822b) (w 0x181252dc8ab1497 0xc741a74a698bca 0x2a4616085ee9513 0x1433f86a10201)))))) (q (q (q (q (q (w 0x2aa614781f6953f 0x3dc07c80ef14d9 0x92c1248131051e 0x2b62536c00500de) (w 0x160443e4ab9821a 0x1952518ca311116 0x3e43f14ac18a26 0x181c14985d2958b)) (q (w 0xc845ac42938c06 0xbae0d582ea9597 0x60c16982b116e9 0x2b660c988fb0302) (w 0x14f424f85cd1209 0x642574c0050a7e 0x2c7c32f4b218382 0x2cb637e8462963f))) (q (q (w 0x4bc02480f70d1a 0x293e0028a4f0266 0x1a0c07b844d09d9 0x13423186f50dae) (w 0x293c0c583510e6a 0x13aa527c0050a32 0x2d462928b418a0a 0x2d6600285171209)) (q (w 0x54a5b2c1a10265 0x142f44153800a 0x86600282188bd3 0x19fa500c0051401) (w 0x14005467f800a 0x1a0e00286828017 0x1a12346c0050d19 0x143454685800a)))) (q (q (q (w 0x1b3e00286ce8d17 0x1b2a368c0050da1 0x1436346cb800a 0x9e600282788d8f) (w 0x2ac2482c0051209 0x143444ab1800a 0xf3e00283ce8d13 0x2a5a543c005150d)) (q (w 0x1449b4a97800a 0x2dbe0028b6e926f 0x9a2002c00514b9 0x210a52ec07b0452) (w 0x1b0c10f4b758c5a 0xddc4264b7b8d16 0x24441f4b7d8f1a 0x23241b24b7f86ee))) (q (q (w 0x8ac2cb855c9707 0x19fc3484b8b8a5a 0x2be62948af8971b 0x15625c7c68d0905) (w 0x3b42754b918c2a 0x9a401982629727 0xad41598186972b 0x25b60ef896c856b)) (q (w 0xdbc1664b978ac6 0x2e6e1bf8ace9733 0x1604276832f0a81 0x2dbc3824b9d888e) (w 0xcc25d1c45d08be 0xdb44b44ba583e2 0xaf615e85ea974f 0xd7c485822312a9))))) (q (q (q (q (w 0x4341b789e892ab 0x2eb620d86609753 0x12a625984a90a49 0x2e3a587c3c5161d) (w 0x18d45a64bb1888a 0x2ece1158564969b 0x28f25dac6351715 0x16442ae4a3d8c6a)) (q (w 0x17142e1855a976f 0x2eee11a85649773 0x124a5dec5c50b86 0x28fc1a0862b01ca) (w 0x118a5dfc5c50b8e 0x28fa5e0c7030dee 0x85c4a24bc38c3e 0x2f1e10b8350978b))) (q (q (w 0x132a5e4c0f909d5 0x181c28b849b14ee 0x29a62db85e514d2 0x92a53bc6771151) (w 0x1a345964bcb842e 0x2f3633888a8965b 0x2da62a38b690a89 0x2f3e2e285c10502)) (q (w 0x2f46082810d0925 0x2f4e0828117028d 0x13ac28286551151 0x26d25eac34101da) (w 0x19d445449b580b2 0xa1c140830f17af 0xd0a5edca7717b3 0x151a5eec32106de)))) (q (q (q (w 0xa2c143888911ea 0x28f247ac5c50b82 0x22a251ec5c50b86 0xc4c19f4bdf8cce) (w 0x2cc449783bb17c3 0x9541278bdf115a 0x216c5ed82db041e 0x93e2e1856314ee)) (q (w 0x22a412acac10f51 0x10bc1dd8be3878a 0x216c16d85c10b8e 0x18c43304be594ee) (w 0x171c1f683f9115a 0x2f944184be78b86 0x29dc42d8be7049e 0x17142e18564849f))) (q (q (w 0x95e5ed824f04ae 0x187c19f8be31061 0x10bc1dd825704b6 0x17042e3824f04be) (w 0x216c5f38bdb05b6 0x2f34452424f94ee 0x96e31a8bb284af 0x17142e1824f108e)) (q (w 0x170c12d424f97b6 0x47446a425b8b8a 0x29a212fc09109e2 0xc34450857108ba) (w 0x93c44a82db0ec6 0xddc08e835e849f 0x171c1c18bd4861b 0x22b2534c3bb0b82))))))))) (q (q (q (q (q (q (q (q (w 0x30c1274bb397be 0x199c33a88ad0622 0x29dc14382811152 0xc460488142849f) (w 0x14f25eac3130699 0x95a14ec295053a 0x474212424f849e 0xc5c18c821884af)) (q (w 0x2f6e34686fc8a7b 0x93e53b824f17b1 0x2222407c447101d 0x2e340394bd983da) (w 0x2f7e35986ca971b 0x13aa5f1c61f067d 0x85c4944be582e2 0x13c422e887a97cf))) (q (q (w 0x2fae22c854a97d3 0x10ba5f6c68b0d85 0x7b41984bef8776 0x2fce1fc843497e3) (w 0x152a5fac0f91351 0x23d440c4bf783ca 0x7a4172824c91eb 0x2fee077813097f3)) (q (w 0x7be0f7844f0a7d 0x92a5fec6751141 0x1fe43044bff809a 0xf8c5604c018b96) (w 0xd82601c5c10b8e 0x1bc2364c05841e 0x302626d8524980f 0x302e3d48c031061)))) (q (q (q (w 0x303636582150d09 0x216a607c6671159 0x110c2764c118cee 0x3e407a8c0a9827) (w 0x1e1c0d38c109817 0x1b6438a850b025e 0x1e1c45485b70a2e 0x22a46058c0f093a)) (q (w 0x302c27684eb0f0e 0x152a3c3c8a90f0e 0x1a32605c5c50b82 0xe8c0ac4c0f809a) (w 0xe8e24c860882b3 0x30461fe83f30d9d 0x21ec5a58bd1028d 0x1e1c1b7845d17d2))) (q (q (w 0x305e31a8c15912a 0x1f2408e81bf06ce 0x1e1c1b783ed07fe 0x2efc1788bee9833) (w 0xdbc1158bbd1032 0xd9460a83210f0e 0x6fc08e832106de 0x6fc08e8c170f0e)) (q (w 0x29a44874bbd8f0e 0x1e1c21a82f11032 0x1ea45de87c9033a 0x2ff460c83211806) (w 0x5b45f2490f90b6 0x652534c435085e 0x4145e881650162 0x6fc248828b04e6))))) (q (q (q (q (w 0xc4c51341658f0e 0x46c1a68bd10926 0x1d8c1c18165022e 0x29a417882f51032) (w 0x22a460187a90f0e 0x108c4eb8a7710b6 0xfe432b82870516 0x216c454890f108e)) (q (w 0x5964548bfd14ee 0x203c107855f1129 0x170c44485b512a6 0x180440c8bcd0b8a) (w 0x3c22c427390f6 0x18ac0f284e31816 0x15941078353048e 0x9cc5e785b30c6a))) (q (q (w 0x12242e185c709e2 0x20c45e685c50922 0x18043c383771032 0x174502814484e7) (w 0x171c1b4820f0496 0xca417887870b8a 0x13ac1f38b4e850f 0x171c14080ed0206)) (q (w 0xa2e3c385c10516 0x92c0f581e70431 0x5121a9c5b7049a 0x22541a9805d0516) (w 0x1e1c06d82870c6a 0xa1e42d82f11062 0x302c1e2892b1111 0x42401e803f0f52)))) (q (q (q (w 0x2f621a9c78701da 0xcc01a824d1816 0x124c1a9814500ba 0x20c41788273050e) (w 0x1e1c1bb881910b6 0x225431a855c8067 0x16d44a9880f041e 0x21ec22c8c0b1112)) (q (w 0x171424485c309e2 0x228440c8787179a 0x170c31a8bba84e7 0x130c5a842878b8a) (w 0x131c43d43e781da 0x51403b807d0ec6 0x22542f2860707ce 0x341048273050e))) (q (q (w 0xa041f683f30066 0x22a433a88a105e2 0x206442d81651062 0x952019c78706ee) (w 0xcc21783bb078a 0x206433a88a105e2 0x1e1c2e085c706ee 0x22a40b2883110b6)) (q (w 0xbc410482728067 0x180441882810476 0x9ce5f4878684ab 0x9541258353076d) (w 0x96c107881905e2 0x9cc44a86350aca 0x20c43c385c50b86 0xa2c249425b82ca)))))) (q (q (q (q (q (w 0x1e1c12d89bf028e 0xca12dc16510b6 0x982019c78713b2 0x2ee42cb807b041a) (w 0x225440c8635046a 0x93c140827304aa 0x95600681650f0e 0x117444a86350ac9)) (q (w 0x9545a589b510f6 0x1e1c2e285c304b6 0x1e1c01989d910b6 0xce5eb88a11152) (w 0x1f243b182f51269 0x1e1c0cc81bf039e 0xcc59a884684ab 0x216c5eb88a104aa))) (q (q (w 0xce53b81651062 0x2eca0b2c20f06a1 0x160447a40338066 0x159c5e688a50b1a) (w 0x17042e18bae84ab 0x96e0198567049e 0x22842bd858911e9 0x229412a887b04b6)) (q (w 0x9560198567179a 0x96e4508baf10f5 0x17042e185890b1a 0x159c5e688a5049e) (w 0x15dc12d42738066 0x93c2e085c30ae2 0xcc2b38bcd114a 0x9544658830849f)))) (q (q (q (w 0x225451e884707f2 0x159c1398819049e 0x95653b885b0066 0x171412a8b611159) (w 0x159c2e1824f112a 0x20f40a140338066 0x95601a8458849f 0x1c9a12dc7130a15)) (q (w 0x41c39082739606 0x13ac24e8167021e 0x4c2140c0ed09da 0x1245ff428780c6) (w 0x199c3c6428b88c6 0xede333881e86a7 0x13ac276849d04e5 0xf9e0d58a2284e7))) (q (q (w 0x122621b83c71821 0x2d62248c6fd0515 0x181c30287f90b9a 0x29241f983fd0cba) (w 0xff61a9878e87e7 0x56c32684190771 0x1cb41e9828d003a 0xc8405880b5016e)) (q (w 0x4ba249c0330faa 0x5b4217455f8342 0x3d4097416d886a 0x199c4264581834e) (w 0x16de333878e8b67 0x4ac0fb8295086d 0x139a2e0c24b048e 0x181424d87df1362))))) (q (q (q (q (w 0x1adc2e0855711be 0x3dc230868b0d1a 0x1a3224dc2f101de 0x13ec27345c388c2) (w 0x1716378848308a2 0x171e02b82cf0471 0x1b341d0839b085d 0x139c3ef853a8c0f)) (q (w 0x16fc27f87030896 0x1a2c34286070c2e 0x118407780f70b86 0x2a7427347638a52) (w 0x1b2430b47878896 0x27ba364c5bf04ee 0x17443f4823d0bda 0x1ea654287370e8a))) (q (q (w 0x16ec3e4c5170905 0x17443f4823d13de 0x17462e187370f52 0x17a239bc4fd0c2d) (w 0x17a64f7824703d2 0x1fa23d4c1ab00e9 0x2fec1228b0314ea 0x113c275849d0ba2)) (q (w 0x1b24381480f89da 0x142a40cc00b0d0a 0x136423a48318e2e 0x29fc11f85e8908f) (w 0x1b54231851d04ee 0x157c12d86f30e32 0x13b422384eb093a 0x2aba12dc0631606)))) (q (q (q (w 0x203c122846314fe 0x13ac24e860104b6 0x18c58184ed088e 0x203c44f8bc08bd3) (w 0x69c2f4825b05e2 0x4c40978b0300c6 0x13b422384eb093a 0x120c34b807484b7)) (q (w 0x1c6628b87268bd3 0x1c64407c3b71041 0x205c275849d1756 0x174212dc25b09da) (w 0x14a43c3876305e2 0x96c07780f70656 0x1a340318bfe8ba3 0x3bc07b84910e33))) (q (q (w 0x1fe45558b628923 0x12443f6844712be 0x1d8e07780f70e32 0x19d442dc66d1171) (w 0x222615e8aac90f7 0x228636588959822 0x21ea364c5bd0d91 0x2c3a286c91142)) (q (w 0xcac34686850d16 0xb9430080ef01ee 0x222436548a585ba 0x184432f473d8e7a) (w 0x1d1424182bd0f0e 0x18543c386d6857b 0x18fc2f583a90e76 0x1a9c3688157155a))))))) (q (q (q (q (q (q (w 0x21ec28b8a71057a 0x2d9409984290856 0x3bc07a88a500c6 0x1d8c16e82e50c02) (w 0x2aac27d8a9682af 0x111c4af845f0ff2 0x2a0a15ec0f70fda 0x1eac458824907c6)) (q (w 0x2cb41788063009a 0x4a431b82bd0922 0x3bc07b80ed084e 0x96c2e8815701ea) (w 0xf8c2898a4082af 0x208428d87b68753 0x18dc1d486670372 0x14c440f84270252))) (q (q (w 0x10ae07a879701da 0x139a0abc15704b6 0x16ec5c7425b8896 0x174610b87f31512) (w 0x1bd411f8a7f0dad 0x174459684631512 0x1274223844f0092 0x13ac27681311606)) (q (w 0x1b2c0f487e88c23 0xfd41fc85bb128e 0x2f1c3f9868507de 0xaf4596476388c2) (w 0x92a444c0ef01ee 0x85403183510852 0x3bc3b1888914ce 0x17a23b1c61101ee)))) (q (q (q (w 0x111c22781ab0092 0x4bc0988b03093a 0x24da2f4c4eb09da 0x10ac2f448a587ea) (w 0x55e0ab8763102e 0x2daa215c5b108e9 0x19dc43145b187ba 0x199c43145e98cce)) (q (w 0xe861d086cc8ec7 0x2992454c67510b9 0x21843e786350826 0x882456c89b109a) (w 0x23d6124824d0572 0x1d7c33a84db0855 0xf4088490f9356 0x243a01eca8d1526))) (q (q (w 0x19f4215490f8cee 0x2184440876909b6 0x2fec02e8069121e 0x13b458184431032) (w 0x55c298832b0c6e 0x7bc22e84610a9e 0x22e2215c5290f0e 0x17a4487c8610cde)) (q (w 0x20644a3c517126f 0x7bc3c3842b01de 0x55c195852908c2 0x2066143868c8857) (w 0x206437a800708c5 0x21644a9c4830dae 0x13ac276849d1606 0x21140f28a9293af))))) (q (q (q (q (w 0x2c0c4eb895314fe 0x113c22384eb093a 0x229c4a949d789da 0x1274223844f13ae) (w 0x254e27584ed1606 0x18c4ebc04d0491 0x29ca502c88913b3 0x18dc4308a3d8b62)) (q (w 0x79407a80ed0252 0x10ac0ab8953140a 0x19dc54d884c9483 0x3d450281e51482) (w 0x55c215895301da 0x1b9428c840a8857 0xb0c32e84830636 0x170c3c3834f0d06))) (q (q (w 0x85c2308bc70fe6 0x184407780f70a52 0x2d64372840a8587 0x293c15d87870d8e) (w 0x185418d824b03d2 0x18c4ec845f06a2 0xb0c444821516f2 0xf6c4c242c38c22)) (q (w 0x21643d3861703ca 0xb0c2df85bd14fe 0x10ac30880ed01ea 0x2b4440642c382ae) (w 0x55e0ab82c30817 0x6940cf815901bd 0x1a3403a8735063a 0x12424186a70d2e)))) (q (q (q (w 0x2c0c24e8447089e 0x13ac276812f0262 0x1cfc03c87f082b3 0x7dc13786cc833f) (w 0xb0e33a88b284df 0x9b4110442b8cce 0x23d455481f70496 0x1f3c1b58a0a8443)) (q (w 0x216436a426d909a 0x168c301889e8c23 0x136c38784750996 0x221c43c87610dda) (w 0x24f422885b90b76 0x174037806700d2 0x2c0c221849d0262 0x1a9e0ab84eb09da))) (q (q (w 0x1cfc14680b3014d 0xe4156815b02ba 0xf8c0c38a3d0306 0x1ef43ce88610372) (w 0x2ce01987e11076 0x1e74059851310c1 0x1a3455489d88167 0x1cfa372c6b90e32)) (q (w 0x4840918a3d040e 0x120c24a80b310c2 0x216441d87bd0167 0x7dc4ec46ed90aa) (w 0x9c436486b50016 0x18fc2ab865e8017 0x10a43b0c2490e1f 0x1fc635b8aa91562)))))) (q (q (q (q (q (w 0x185c14a865b085d 0x934303855503ee 0x2cb435b87f10496 0x1acc39e41f78d16) (w 0xb74554842905e2 0x11844ec828b051e 0x1b9437e813303ee 0xe6c30b41f78016)) (q (w 0x18fc55684310aa6 0x10a61728ab11822 0x181c32d85550c2d 0x1adc21484350b82) (w 0x18c095868b165a 0x1474376842983ee 0x3d407681290c6e 0x120c24c8c070e46))) (q (q (w 0x3dc07786e50016 0x139427d832b02ae 0x23040cf45538d4e 0x29c1468a5909b6) (w 0x80c191832502be 0xd040c18187040e 0x214c1f181b9147a 0x1f843de879d10c2)) (q (w 0x2cb20cfc03310aa 0xfe45f38351042a 0x125424c8c07033e 0x139428280f501da) (w 0x18dc2a983490726 0x1c8c27d851d0252 0x1a9c07b80ef0dca 0x3d4285832b02ae)))) (q (q (q (w 0x3dc07786e50e2e 0x13ec19581570d4e 0x1bb63b188608aa7 0xfc4218839d0319) (w 0x2b616e8ab1015a 0x15541cec6430c2d 0x10d42e086070732 0x2cb435b80ad086e)) (q (w 0x18c034869d0d16 0x1bb40d08b65150e 0x2c2418499180e 0xcac07b80ef0dca) (w 0x2f1c596464389ca 0x2d941fb8a6700de 0x146c32186ed0342 0x3dc07784fb0aa6))) (q (q (w 0x2ca2a9c1570d4e 0x1ef442c86370a2e 0x1adc11040b39076 0x117c341868b0d7a) (w 0x11f42e2806f08ba 0x4a405986438a3a 0x1b9439180f501da 0xcac35380f701de)) (q (w 0x2ce42c815710aa 0x11144308513033d 0x18dc28b8483092a 0xf4a0cfc79d10b2) (w 0xc4c2b283410bf2 0x14b43188617041e 0x117c42b870514da 0x11f427f85c508ba))))) (q (q (q (q (w 0xe4c0cf851d10c6 0x1f843ce80b30692 0x4a431b885510b2 0x1b9439180f501da) (w 0x55c35380f701de 0xcc2a984e70656 0x120c22284288167 0x3bc00586e50a2e)) (q (w 0x1c8c005864301ee 0x67e07b80ef0dca 0x85424184451659 0x2f9c58f83510b76) (w 0x932214c51707f2 0xc4c18d8ab11586 0x117c382868b0c2e 0x13fc2e2806f08ba))) (q (q (w 0x10a428e848108fa 0x2cc0cf83490726 0x1c8c07681290c6e 0x1a9c07b80ef0dca) (w 0x154c273832b02ae 0x190e554828a8167 0x19fc35a846113b2 0x1b9437e86db0dbe)) (q (w 0x1b7e16188b88db7 0x185a39ec5a3108d 0x181c1cc85550e4a 0x2b421b84350b82) (w 0x2a1c34e80690a32 0x139c228847f0342 0x1a2c35b86e50de2 0x3bc07b8063165a)))) (q (q (q (w 0x2b65b2806f0656 0x2cb405682171319 0x1bb45b2806f00c6 0x55c2a980b30a36) (w 0x2b635380ef01ee 0x29ec059c6771099 0x29f44ec45539516 0x19745c845c196f2)) (q (w 0x2cb410b8351069e 0x14742a98a8b0b82 0x1b9439184fb0aa7 0x126441846078656) (w 0x139427d8607180e 0x3bc37280f501da 0x154a303c32b01ee 0x1c8c378845108fa))) (q (q (w 0x154e273832b0dca 0x120c34ec677114d 0xa5c06447f18a2e 0xc6c36782e7049a) (w 0x147424084ff0c2e 0x88410880af0fe2 0x1aac35e86b70362 0x1a0c3458a6d0d36)) (q (w 0x119c22f81330e0a 0x154c037845d088a 0x3d4076860709ce 0x3dc07786e50e46) (w 0x2cb2064c4270656 0x2c1ed85c10612 0xcac2dd85bd0f4e 0x2134334884e8017)))))))) (q (q (q (q (q (q (q (w 0x17b417482468363 0x1b3c1a2855903ca 0x101420083130c2a 0x1a2c10b8bc7069e) (w 0x29ec0d885c1149e 0x1b943a2800b1516 0x66429242978656 0x301c27b81330986)) (q (w 0x139414b846500de 0x3b409486370a0a 0xa5e07780f701ea 0xc265458a7b0361) (w 0x154e1248aa90495 0x2a2c1e58a530541 0x1b3c2ac85ed05d2 0x101420083130c2a))) (q (q (w 0x85c5e3868b069e 0x12841848a4f08c2 0x114436d800b093e 0xcac37287450de2) (w 0x22aa005c4e7084e 0x2c22284830cde 0x146c28c829709ce 0x1b9407a80ed0192)) (q (w 0x2b419580f701de 0x34a005c1570d4e 0x2b6058819102f2 0x27c146849303a9) (w 0x60c0c3820302ba 0x11a44d840c9868a 0x1f540644179804a 0x24f2064c0330642)))) (q (q (q (w 0x646098802508d2 0x205c0ab81d59606 0x2c27584ed093a 0x13b424e81d4852f) (w 0x32405341d589d6 0xd140c382070406 0x125440f851307c6 0x3263db81b90642)) (q (w 0x15241cb82311205 0x165418f85610a8a 0x205430b86350a5a 0x1bac23084ff0a56) (w 0x11444d885c5127a 0x204c3ea88171022 0xc26019880b0886 0x1a342418517101d))) (q (q (w 0xc2640b830908be 0x208429686311625 0x1142308517102a 0x205c40889b1127a) (w 0xc4c56d431f9026 0x1c2424184ff0c2e 0x117422f868b0d1a 0xc241a48393063e)) (q (w 0xc2640b832b0c6e 0x2bdc1038ab3103d 0x4a43db86370192 0x2c7c2ab83508193) (w 0x2cb438d851d07f2 0x18c4410431f8d06 0x14b42ca823707f2 0x1184026881506a2))))) (q (q (q (q (w 0x324405831f008a 0xc2423e84451022 0x32640688130252 0x1d440d82f50c11) (w 0x1a4c24b849f0e7a 0x11a434181791022 0x3245b2805d0092 0x3b40ab88130886)) (q (w 0x3d43cb80ef01ee 0x326005880d052e 0xc2627d88170e4d 0x2e400c84d10981) (w 0x180c396828d0bc6 0x57c0ad815d014e 0x19d40c181871036 0x208428d87b70372))) (q (q (w 0x29cc33382070406 0x1264251881f07c6 0x139c2828309092a 0x1f5409486370192) (w 0x1e5c07681571026 0xcc005829701ea 0x10d2005c00b15a2 0x199c41c40c98912)) (q (w 0x20da14bc83702af 0x120428543098cee 0x12262ab88f4872f 0x20bc4128bab04e5) (w 0x9cc0b8812e8927 0x2b140f683370b72 0x642249c49309d6 0xc6430b4191905e)))) (q (q (q (w 0x7540bc85bf0b7a 0x124c0c8c1910262 0x13b424e8b03050e 0x642249c00b09d6) (w 0x13b424e8b03050e 0x2064241419189d6 0x7b42dc89830632 0x12745818309158a)) (q (w 0x124c0c884eb09da 0x145c14b41918016 0x2ac444a8296850f 0x1c6439d82e505e2) (w 0x120c36b86ff0b86 0x20ca143c287105e 0x124417884938cea 0xaf414387870a52))) (q (q (w 0xaf607c80ef106e 0x2092248c68b0d99 0x3e415e84a18612 0x118c24d8492857b) (w 0x126460381f700c6 0x1bf40cf829709ce 0xa1c41b82bd0dca 0x55a031c0f901de)) (q (w 0x3e441b80630a36 0x854603846280c7 0x2f9c27383510932 0x145c21483f90906) (w 0x20dc03181570dfa 0x3e415e86e5105e 0x2c07c882501de 0x64407c83090322)))))) (q (q (q (q (q (w 0x19c09840638016 0x1222031c06301ee 0x92424182930d8a 0xf0c0f8833680cf) (w 0x4bc02487a88323 0x120c0cfc6970262 0x1d40d2827283ef 0x1a5c098812f0092)) (q (w 0x2c0c275849d0906 0x3e42768447089e 0x2c4048817050f 0x3e440b81d500c6) (w 0x2e00580631012 0x212215ec6750f11 0x199c44144898cea 0x166426c84708937))) (q (q (w 0x170633b878c8a57 0x52c082807d0e81 0x28442788b9b028e 0x17b61bf81d10cee) (w 0x290a303c66f0f1d 0x1a5e1bf810b07b6 0x2472353c5c10ef5 0x18a2355c10b06de)) (q (w 0x19b445846db86de 0x26c401682488dcb 0x1bc60bc845d042e 0x22c238cc449171d) (w 0xbcc265473d8cfa 0x19e12680670f53 0x6c44fe86771171 0x208c1ba84148fe3)))) (q (q (q (w 0x273a20ac7f11072 0x29223f8c5950a5a 0x1a7442c47f385e2 0x1e74355883a8d3b) (w 0x84c482480f90c2 0x1ec4355884e9033 0x211e35587909063 0x222c43e87f1112d)) (q (w 0x71e0e386968fe3 0x71c3d786690f61 0x203e407877a8d2f 0x1a5e40786970c0d) (w 0x1582444c03313d9 0x77c1464903846a 0xd8c1b2840d0822 0x14245c749538066))) (q (q (w 0x2a924e7c0fb0a0e 0xa412649d98046 0xdbc42649ed8046 0xc8436d4a058f1a) (w 0x1ca505c84d1172 0x16f430b40738196 0x1b9445c4a3d8b7e 0x73c3aa4a418856)) (q (w 0x20c43c74755837e 0x292622284829487 0x220216fc2df0d95 0xf0c19b4a5388ba) (w 0xa4419b4a6783ce 0x168c2384a6983ce 0x2e32536c4f109b2 0xa6c065c24d0196))))) (q (q (q (q (w 0x203c412429b8522 0x1ddc5468778901f 0x17c42968b6094eb 0x199c4484a778b22) (w 0x29f6384861694f7 0xda21cbc47f072d 0xdd40a3447f8c66 0x2a1627881469507)) (q (w 0x2a1e17482e10d95 0x1e8216fc2e705bd 0x168c2a642e78a26 0x2e34124454d8baa) (w 0x1a1436582df0572 0xfc41fd86ca8573 0x215453688528b47 0xbda54bc77b10ba))) (q (q (w 0x180a063c4c9018e 0x91a063c0c70f52 0x1cda10cc2190572 0x7b424e87190e12) (w 0x28f448084eb09da 0x11b217bc45d062a 0x1b2a39bc945047e 0x26c23d4c2470422)) (q (w 0x2a6e27584ed093a 0x1c9254ec217069d 0x1ec2552c4fd073e 0x7ac4804aab8a26) (w 0x2ac43d441eb81fe 0xc5419883c3077a 0x12641d287368f53 0x139427e850b0e4a)))) (q (q (q (w 0x92a1d2c0fd0e2e 0x1410889450576 0x11a422284830c82 0xc540f383a509ce) (w 0xa44234824c800b 0xe7c55283cd09ce 0x3f418a80050662 0xaee52484e6800b)) (q (w 0x28f45d180050c2d 0x31a002c6dd062a 0xd2c15c40c78132 0x153442e42918522) (w 0x19943f842b990a6 0x20e4546884e8697 0xc5c558439f9172 0x111422f8718874b))) (q (q (w 0x146427ec0f3079b 0x299c54a87328a9b 0x7b427587e31606 0x1b760df87908c83) (w 0x10ba399c04913ad 0x142c1e28b0f074a 0x1bfc36c8c110e2a 0x227c33a88a6874b)) (q (w 0x13b4533849d074a 0xf3449e473789d6 0x251607980ff0fe3 0x10bc21882ef0359) (w 0x6b60f3832f1822 0x2c3236ec1c90db9 0x2af44ebc87d09e2 0x227c4a28495088a))))))) (q (q (q (q (q (q (w 0x292607e87ab0392 0x65c153841d061d 0x134405b80d701a6 0x11b44ea805d0eca) (w 0x125424c8abd13ae 0x57c52484e70e4e 0x47428981c915b2 0x1fec42487ab0f96)) (q (w 0x109c33a889f0f12 0x1cdc07e80ed0a36 0xcc0058a410a2e 0x11145368880854f) (w 0x223c4538443128a 0xb9445049459162 0x6b4107824705ba 0x14b431a85910ac2))) (q (q (w 0x1a2c44d86a90e8a 0x117433f868d0d0a 0x229c28d846d00ca 0x13c45a440659162) (w 0x1c9c24c80651102 0x6fc4a284e70a0a 0x1e34447884d1162 0x3cc15389bd114e)) (q (w 0x2c39b80fd01fe 0x19652085170cae 0x1a342418a9504b5 0x29fc39980ff01e6) (w 0x145c03281ed0c82 0x19dc42e40659482 0x1cf4430425b8cea 0x10ba032c06504b6)))) (q (q (q (w 0xf14488851d0316 0x1b5c38d8727074a 0x13b45818a67093a 0x62e17887f309d6) (w 0xa9e24b849f0c11 0x3fc2a682dd927a 0x128c1d143a58a32 0xe9427383a38e4e)) (q (w 0x2d5a1d2c0fd0a32 0x61c310854b0072 0xcb430b46418caa 0x1dac036824d1746) (w 0xf5c20e8197016a 0xcac30485c90c82 0x3f43d8880701da 0x47422184670066))) (q (q (w 0xcb63c787d1109e 0x1140a280870e8d 0xcb44d8849b11de 0x4740df8ad902b6) (w 0x201c42787d10f62 0x3f407686670f1e 0xcc53d80f301fe 0xcb43338aaa865b)) (q (w 0x3f4178847d09fe 0x1c6c15386d6865b 0xcb6178832d0a3a 0x2d1a1d1c4fb0745) (w 0x1894440847f08d6 0x178c292866109e2 0x18cc30486050986 0x152c522847e8c83))))) (q (q (q (q (w 0x220239bc6210c4a 0x1494278873d88ce 0x19842f18b3b0986 0xbc432085c90e6e) (w 0x47431984210886 0x19063c687cf109a 0x83c04088c708fd 0x174027824b0e82)) (q (w 0x56c320851f028a 0x4740e481970326 0x1ebc3e784210c66 0x22e43c6888f109a) (w 0xe941d184e7065a 0x13e07e80ed05e2 0x127c2e983c3085d 0xbc459d86090cba))) (q (q (w 0x2dbc0d68732865b 0x125c24186ff0d5a 0x13c2738517065a 0x62c07e83a50746) (w 0x19400582f10fe6 0x62e3378860809f 0xcb60f081df06c1 0x24da1d2c1e70ba5)) (q (w 0x1b8c204447f809e 0x16fc13b82750b76 0x102628587270e26 0x18f42ee81c50665) (w 0x107432f828d0c26 0x71601983ed0832 0xe9630283a50499 0x25c5ac83c102e9)))) (q (q (q (w 0x53c1d28a6905c2 0x131c0d981c50326 0x2d44476844908d6 0x141428b82930986) (w 0x1f8427584ed093a 0x4740df885510b2 0x25e3bd851b0f7a 0x6ce0f383c9066d)) (q (w 0x2d6438083170c2d 0x25c2f386590bca 0x184438186990d52 0x10240d9883b10b2) (w 0x145c27584ed093a 0x13c00586770a36 0x1fc204bc06508fe 0x6ce07980ff0a2e))) (q (q (w 0x296442988ed1619 0x21640d98495088a 0x6ce28d87bd037e 0x178c26880b70981) (w 0xbcc52c86030ebe 0xe8c24a84a30932 0x57c0d984e70812 0x27140df811d15b2)) (q (w 0x1f8442c87bd0f3a 0x145c28d883b0ef6 0x19dc01980fd01da 0x11fc027800b012e) (w 0xaa421d409780ca 0xccc22183bb0a96 0x27fc12541b389da 0x3b40a1805d0102)))))) (q (q (q (q (w 0xca43a082050366 0x18d43cf83630626 0x15c16782390a5a 0x104c1af8197041e) (w 0x26f44ef88d306ea 0x21843c6888f109a 0x11fc32b851b012e 0x194300800b009e)) (q (w 0xc64346404f8066 0x1f8c19a844f0fbe 0x2060f684eb09da 0x185c2e683170431) (w 0x120c29487e909fe 0x29fc223844b165a 0x2045b780f301fe 0x142a04bc1ed0e66))) (q (q (w 0x139c0d9ca9509f6 0x3f45b78717012e 0x13c0f687330102 0x2a6a027c00b00ca) (w 0x5ac06f868b05ee 0xc541998b7903d6 0x13b4581875709d6 0x19618a8a3d09d6)) (q (w 0x6b427f87230a39 0x1ea454e87050c2e 0x2dbc07e8a3d10d6 0x19fc35486850d16) (w 0xc545bc806501e6 0x85c596408183d6 0x15340d6c34f012f 0x25a0e2c0f3062a)))) (q (q (w 0x2dbc18a834f000a 0x2572002c0f30d0a 0xd3c1a682170cb6 0x2dbc0408005012f) (w 0xc545bc81eb00ca 0x2152002c00b009e 0x90c06340658572 0x132414d80990196)) (q (w 0x20633f86d30d32 0x180c26582f30c09 0x84454880af0102 0x1a0c34d81ed10ca) (w 0x1aa40d784470896 0x818cfe 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,6198651001502637137961),(4,8781695141208258961583),(5,92367097757721),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(23,6789194545579405975685),(25,235),(27,1044949476249378952),(30,76471679358095995268432018),(35,10846928735012546469897),(39,6198651001499550130217),(42,65289410611503914898604180),(49,756671264831381529),(50,626456904327851912151236673600),(51,30692794520349683829371803214428488973750785605638),(57,359351473208921209955036354238706356371460),(64,10105289021300223320786951493387642062182281813819160293190656361872015364),(65,4746623650774252489188737853563013),(75,15053115176278942957609),(86,4219137386432713052811517934764167),(89,12953501750),(95,62265583384414002768642182),(100,122106193731489566722097181),(106,9335097462319832539309),(117,7748447747163028619411),(138,98966516703367),(169,32039338332076651177025563),(170,74961998034798630131015848),(171,139100301541428),(172,3911164637428043685908),(177,65893467647902862822981767),(178,11207688247),(182,292768063861006357),(188,3689691126247949672454),(190,66800826099900788803485832),(197,17114824768),(200,454899300049461268),(207,123615321679498414978662404),(214,21762694120113955760291844),(216,106115086925878),(217,12839402305194673078300),(221,55616823417926319323906193),(222,4746561748935957752424567479197849),(226,2150106270337184006653937641897988),(227,68916889154720540321357977),(233,8560329680133324923046),(234,58280827363348),(235,75564874335441879613825181),(236,594282856124500891624589729940),(237,7416419872882147139732),(245,30240126869509),(247,468429893160738821),(249,10773132750418941878276),(250,10773348923201055662084),(251,2150158270166395629968426663051268),(260,810742502202318980),(261,68915560935102388437680260),(262,1026919682631049348),(270,10846928735012546469894),(271,10847144907794660253702),(272,400220582430492951235215441899464352120836),(279,130305551278212),(283,74357498236005666428092550),(284,1035923583082487942),(295,4624845006277499011746055524106388),(297,130305551278217),(298,112163609419913),(299,628931575443808688153872769175),(301,16979460160),(302,6936791021115222950025),(303,7416419880579332563097),(310,76169447894176891979350046),(311,8194816467083355486296141260275716),(313,7113768980),(316,1806001728584532012),(320,99516339626118),(323,477437089395572761),(325,12027745566499799433257),(328,9683608084079013577854768052661937515574581051396),(329,34156213156238833155178572),(331,12080627764),(334,468429893160902701),(339,508963937665458224),(343,623994324093810174514053849224),(346,8744747577974843482260),(349,1837526928258187337),(350,139098422378520),(353,139654956302448),(358,9076626847213997645974),(364,1108018014987870377),(366,2292174759936728322682971975188484),(367,14610298719827592028177),(371,1139532215181967388),(373,292766964148019217),(383,8633945523490613641361),(385,8633945523490613698722),(388,12953485364),(390,7010586999661312336025),(392,60755311598650549368701076),(399,222850970134445956862616584196),(406,1107989974287311011),(421,77078355800593024561217608),(425,17114005528),(429,1031430430090764457),(430,6752269527285920596103),(431,855785096552431766),(435,9076653869361651949718),(448,9187347846801680384148),(459,191322204643356),(462,14905536718992476422194),(463,9371815265544851341364),(464,14905252968024146075666),(465,4169441599399706099740),(468,42041865968838363126800992145794859156),(470,9298023808193998979227),(472,539799589239986660098893299854),(474,1108009767241474203),(475,17114136616),(479,19647221428669554555518988),(486,477431043424034834),(487,32038784983802034472189980),(489,8633927506343123763357),(491,9335106447525364908189),(499,508942496181723153),(500,617050328923709508),(505,38387564205355025601912880),(510,10201579544),(517,11274813480),(519,8633945526239057166495),(522,58336795804571544066637876),(523,119307280253000),(525,9408893424920318804130),(532,1010197457997586515181000867844),(533,16979574896),(542,887298196832829572),(543,950348591616016516),(544,124804368744580),(556,112163609419908),(557,8560316189677488537801),(573,8892375597402300121224),(577,224307486343244),(579,923326993851793540),(580,139100435644470),(581,932334193106534532),(583,986377388634980484),(584,17531416866987303042596868),(585,139100301426740),(589,139101643718728),(592,12080119860),(595,8560316189677018218628),(596,130306625085600),(600,108313439240333),(605,1144046262788169902),(622,1121523865061089449),(625,14631461010),(638,3911115107729693646869),(641,1139548704904274066),(661,1085494518286459076),(663,15436906723),(670,262474420123940274566078980100),(673,7416383839137124458629),(678,3911038544335931170837),(681,722988418703555085364703068164),(687,35736208482324),(689,130857454854310),(704,4362313753),(721,14610298723676822274079),(728,1139514621720789020),(729,17114251318),(731,139098422493208),(736,12953255960),(737,224857040240644),(738,15053020600688177643524),(739,126455112851599),(744,255046176790489843094601646084),(745,490947341005193260),(748,8892375604550803300525),(751,1080994217999302828),(752,1135039063399170220),(756,16979574848),(757,1648379043718676526),(758,8412584591855709241413),(759,1648386740300070958),(766,1080995317645164718),(767,1144046262788145326),(771,106113073659928),(774,623997044066210344282984095880),(775,138554573168781),(782,522466313918402277334697787524),(788,9408668240540568174742),(801,54171963549361947578026303031907491844),(805,77078282130749907755303060),(831,213856219611140),(832,1148555905367113890),(833,216055242866692),(834,218254266122244),(835,7010605009111549714582),(836,277330607695589446404865884176),(837,222652312633348),(838,224851335888900),(839,4990052174054036508104200006320276),(842,3252489),(843,4624934137959958435040406517547032),(846,876608),(847,3350799),(849,3219733),(850,3252501),(851,10201071640),(853,1139511323186667673),(854,3350817),(856,3219749),(857,3252517),(858,3285285),(860,3350821),(861,3186983),(863,3252519),(864,3285287),(866,3350823),(867,1769972931565568044),(868,1801498678444589074),(869,1783483730447679532),(870,14905230450026009223186),(871,1819512527466643500),(872,1842030525603495980),(874,213862125879372),(875,216061149134924),(876,220459195646028),(877,77075773324012987813666966),(878,88520953937948),(879,17046683760),(880,3350845),(882,17114824816),(883,3350847),(884,1121500773102297223),(886,12885934144),(887,3318085),(888,2109625644653816218670690182774790),(889,3187015),(891,3252551),(892,3285319),(893,3318087),(895,222658218901580),(896,218259904036963),(897,217710416576588),(898,224307217989731),(899,216060880781411),(900,222108194734179),(903,572013781686116391),(908,32039854976034649334235142),(911,3318111),(912,80273342496875),(914,1837537925454839866),(915,477432693832384540),(916,3285359),(917,869295344739147911),(918,756685010740740136),(921,57177356402695),(922,4161200147),(924,900800198816596040),(926,138551887536197),(927,864771401797632064),(928,138548264091780),(931,1143994578694602878),(932,1080944183911415920),(933,819735405523927094),(934,1035908187637710950),(935,684627416702812184),(938,88520953937936),(939,477432693832327196),(944,314468205850105104982329294856),(945,139101106847808),(952,824258248953725061),(958,810728206269186100),(963,57181383442509),(969,1085494517279432839),(970,869295895300300828),(975,70730683699002957085638806),(980,8195073960426760307771630248337444),(985,544996034964398118),(991,711649014467035166),(996,224308895760460),(1001,8523224525002509770911),(1003,1085493417767805061),(1005,8117436686676624883865),(1007,27381309533),(1010,1031423831812808851),(1012,544994935452770340),(1014,454907547728814105),(1016,32040223973968167575896068),(1017,508965588744806441),(1018,7084373967159050666048),(1019,3837377668281373466665),(1020,663629),(1022,8560316189677018325128),(1024,9150490359409638965264),(1026,74960817064825511073480744),(1031,7083837984370923372568),(1036,262474421489111933708052799527),(1043,1134992872366907445),(1048,76776124413265903276703772),(1054,68915560935102388437680265),(1059,76471310414194677236613148),(1064,1117012568181407864),(1069,16913408126),(1075,7268841412844082880644),(1076,9150409303414520447096),(1077,35737819299871),(1078,1044962122311065766),(1079,1116972980930379896),(1080,1044962122311065769),(1081,41875671815411940733006092303873573012),(1085,1974398),(1092,626473526762809314453939830934),(1098,67133437463523811905622367205901869100),(1106,262474420566680148383086198788),(1108,139101106733120),(1110,76169005032672344358174750),(1117,292766964819157021),(1118,8855473083358559150134),(1119,6936804533563372576901),(1120,114363102273711),(1121,8523332621290379223176),(1122,32989040255001),(1123,77078097654299220142841990),(1124,1071984270166614182),(1125,4161200181),(1126,56826191963905616159858828),(1127,833231906056503320),(1128,2039872),(1129,138549270151198),(1130,7969822189595405762696),(1131,833250047998459944),(1132,119305065267224),(1133,12080578612),(1134,833265447134494760),(1135,4464621033075656753200),(1136,65288783350142316036227102),(1137,9408668240540568117398),(1138,8597047484457519939624),(1139,833250047998476328),(1140,833201119059836952),(1141,833265441161150488),(1142,977386682523910208),(1143,1144033612632408136),(1144,977367990826237982),(1145,833250051756556328),(1146,727940178934492589958258294790),(1147,621503028255454755554388623508),(1148,1112492474403037332),(1149,5866771765253798805646),(1150,9335178522163913654413),(1151,977366891314610204),(1152,30240126828564),(1153,9076843046387410460807),(1154,3911115109378222833708),(1155,846777897163399315),(1156,1121531560635736217),(1157,631420148985217471730276384918),(1158,7010591510957722353799),(1159,16912465984),(1160,292763116058705949),(1161,833250047327371304),(1162,1053947328648847525),(1163,833250050884157480),(1164,833258850064728118),(1165,8855464059666629992472),(1166,9334881264245931221140),(1167,7010591510958125162646),(1168,810736453880905780),(1169,1044936279962443912),(1170,8523301086745796616327),(1171,9371635123209427206198),(1172,69823350890534),(1173,454896551270359060),(1174,65289410566464070132859025),(1175,571992890495352870),(1176,65288783422205409042309253),(1177,9224412492627606724791),(1178,571992890025443359),(1179,1032256),(1180,623994323983129723818510745796),(1181,9335106447525834768546),(1182,32040223973968167777640452),(1183,828762948898160788),(1184,9335097462319832735940),(1185,9335097462319832735908),(1187,745536),(1188,628931575111713238986182017166),(1189,1062977070778040389),(1190,1062977070778040412),(1191,9334881264245931221139),(1192,3837377660034230853670),(1193,74356059178275094828253334),(1194,5172593862300327173842513933123734),(1195,9334881264245931221125),(1196,571992890495377446),(1197,1026930679088717888),(1199,6778749001),(1200,98966515687445),(1201,1026930678283411508),(1202,1026930678417629238),(1203,1085486270942355592),(1204,846777897297813668),(1205,9076816013242425368754),(1206,8634116660276118233255),(1207,30240126828569),(1208,1121496924677243028),(1209,1044961022798503973),(1210,869298644079460514),(1211,7084401004151520624668),(1212,1130506872711053460),(1213,4169419059958408093734),(1214,1080949679992283157),(1215,1121499673590669445),(1216,828761849185280148),(1217,29140413874201),(1218,846776246755033139),(1219,1121499673590669476),(1220,1121500773102297238),(1221,9335097462319832473764),(1222,35737819201567),(1223,66499000599473590939918484),(1224,720663361554112654),(1225,8633913993345218396301),(1226,9187586561773535666329),(1227,623979815286658158755778363540),(1228,1121531562716209305),(1229,9187334333253817720985),(1230,571992890360979485),(1231,89620802109591),(1232,819740897712480277),(1233,100066162368566),(1234,1121523316177690759),(1235,86871620378757),(1236,6778593300),(1237,1026930679088676884),(1238,1121531562515046584),(1239,7084401004151521427520),(1241,136904701452472),(1242,7969822193993922060423),(1243,65288783476258500376731781),(1244,65289410679057909577621637),(1245,16912728191),(1246,17047715998),(1247,7969822190145161576581),(1248,1121523316177961144),(1249,71937838568131166416920721),(1250,1139532214645030940),(1251,58035191665068833410031680),(1252,9408708773487305965734),(1253,66497856896837421320347796),(1254,1022420481855627428),(1255,3911128594336098435078),(1256,1022418282630906004),(1257,9408979012556504359090),(1260,468396903785209861),(1261,1080989263015518249),(1262,8523224525002509566087),(1263,1144052856099381399),(1264,7416383839136319127688),(1265,7010550965916021211281),(1266,5030552625516973389041000359534712),(1267,42207978918347550889745713414492307604),(1268,8449437547608159715461),(1269,9076874545743393079471),(1270,468400752277233669),(1271,495453140528439334),(1272,8523251547150365401238),(1273,16644972664),(1274,1080943079768596521),(1275,6789226074074929946774),(1276,6789226074074862788758),(1277,631420148985217473379543826582),(1278,1148524020133961878),(1279,1135039057156775977),(1280,257522057164271560868340547620),(1281,6494006103054195196039),(1282,1135008823070081048),(1283,9297726496392966553624),(1284,977380085454143540),(1285,76169005104757981714563126),(1286,1080973869852729385),(1287,6936791021115223023769),(1288,138553767559237),(1289,125355601207437),(1290,126457260441652),(1291,222658218786847),(1292,8855473082259450224692),(1293,1144039663100477509),(1294,1144014365272825887),(1295,35737819324447),(1296,8855256909476329431071),(1297,508942496181780497),(1298,4706053878899433496267874852995204),(1299,6789217068525546537093),(1300,6789226077374068719749),(1301,8855464075059792781364),(1302,9372026978707803414633),(1303,8855464076159304409142),(1304,1080989268317249641),(1305,1135039055613730917),(1306,1135039062794510441),(1307,1080990362527146085),(1308,1135032463845695593),(1309,4464621031974131736593),(1310,876594),(1311,846777897163571333),(1313,76776124413251055037677592),(1315,70124486763719268796407943),(1317,567511833205375006),(1318,1220676),(1319,3911169150374526574617),(1320,1076422440328495152),(1321,16913072231),(1322,617050326775963684),(1323,743169262042349609),(1325,1143983580625076254),(1326,70124486763723117422649479),(1327,1144034165945630846),(1328,62871559003799854209179781),(1329,58337607596435821894566047),(1330,9076667383459068944534),(1331,292763115857453076),(1333,4685981960860727042128),(1334,1085493417768157337),(1335,69827176046639),(1336,8523702334),(1337,614076294861681134167680811156),(1338,76471679218466258032164888),(1339,140203907670245),(1340,69822948237350),(1342,1819521326512898098),(1343,58830852235300),(1344,3691388975),(1345,65289115526649130328965268),(1346,7416419867933875028116),(1347,14610330271413866733609),(1348,3691298835),(1349,106115557138460),(1350,1139516820879220884),(1351,96114251792847536963043358),(1352,1648386740300070951),(1353,1139516820879220900),(1354,468429892825489444),(1355,59244449215299272707670040),(1356,8456593472),(1357,3689673084911405285380),(1359,15717068780756244143063044),(1360,328785314934104084),(1361,74357461157846294518423702),(1363,106115557138606),(1364,10773348927599706152964),(1366,69826370846779),(1368,14905446628855839596585),(1370,626468995135826796303411855517),(1371,75264044833085625088704680),(1372,65288783476248604302254213),(1373,103366442524835),(1375,1044953874766045317),(1376,1139548160517439645),(1377,828761849185075237),(1379,74355948497810652570968233),(1380,55531511422981),(1381,846777347407683732),(1382,66194592298161547586437254),(1383,65289410679069454651039877),(1385,9076843046387410083975),(1386,609131788111892360949530787975),(1387,8855464068462723014696),(1388,38884381407962528277949184396586303636),(1390,65288783381672462371586183),(1391,7969822189595405721735),(1392,294037365605496480590579132713720918097960),(1393,9076843046387611410567),(1394,7969822190145161560199),(1395,70126147029240945290018964),(1396,2292174759936765252209811279691812),(1397,9113515823514512384134),(1398,42041906548524034904347471845721915551),(1399,8855193826645483528232),(1400,455610297135183810009068281924),(1401,1062977070912282788),(1402,1121526065091354820),(1404,468430992873955364),(1405,56631627423780),(1406,1035925232349929606),(1407,57430765657760714324099207),(1408,4169459613797343305745),(1409,745492),(1410,8449455562006669271173),(1411,7637807826662960914582),(1412,8449455562006065258644),(1413,120960775880785),(1414,990910679170490528),(1415,35737685082141),(1416,8449478083853298245780),(1418,544758906216522944908151144581),(1419,7969822189595405762708),(1420,292768063391268881),(1421,118761215754333),(1422,9335137996365948010660),(1423,69826370846775),(1424,716157013214765198),(1425,292768063861006353),(1426,508942496181755921),(1427,67076786413621),(1428,32989040254996),(1429,292766964819157017),(1430,459406745618399236),(1431,1044962122512498852),(1432,571992890830938160),(1433,69823350890546),(1434,69823350890549),(1435,1135039063399170237),(1436,9187586561223779877033),(1437,4169459613797343305769),(1438,4624924240484863793642370216673428),(1439,65289410570967669760229511),(1440,1810452),(1441,70126220762165797121491079),(1442,1121522214787014809),(1445,65289410679070554162667655),(1446,8523224525002509721750),(1448,118761215754260),(1449,65289410679062857581273238),(1450,7416419872882147139734),(1451,810740302977540228),(1452,4685950418068061929516),(1453,1031424932129874068),(1454,8449455565305607004329),(1455,8523251547150365376678),(1458,35736208482312),(1459,1148550411701772454),(1460,71335183677961894102401192),(1462,127008962437289),(1463,224853684822022),(1464,1053962173599522951),(1465,1080990362527146057),(1466,1121532109115932726),(1467,6789194545579406041221),(1468,3691397127),(1469,30829305680793252013326340),(1470,1135008822264774680),(1471,6826056499731393740854),(1472,74357276694911356073320595),(1473,609138438975003848568770707606),(1474,57128534157826009028919432),(1475,57128534157826009028796549),(1476,74356059178275094828277929),(1477,9076870067985376010409),(1478,21761550277852453192908804),(1479,3911115109375538151428),(1481,1220700),(1482,8560118009301034123397),(1483,71939720388259051591794857),(1484,9076622342514455814294),(1485,65289410719601851297374341),(1486,4464598510127704154165),(1487,824258248953766021),(1488,70124486754712069675851909),(1490,454896551270432813),(1491,846777347407683748),(1492,8449433044008532385925),(1493,35736074264596),(1494,631424986976139924153528844450),(1496,32039854962521648006217732),(1498,1071983720276615337),(1499,74357830308926942525276326),(1504,3911169160271540846598),(1505,1112492474403037317),(1506,463904850171043881),(1507,56629010030633),(1508,6174449689),(1509,3837386668332997222408),(1513,65288783476248604704972947),(1514,12012994615),(1517,179771359150084),(1518,824258248618221716),(1519,1319612968828518444),(1520,846777897163456563),(1521,1112492474403037348),(1522,33537319477268),(1523,572013781887410217),(1525,71335072983974559677186180),(1526,162179173105668),(1527,103908211408944),(1528,454896551270432809),(1529,571992890495336480),(1530,55530236583961),(1531,1062975421309026341),(1532,3837377666631099293704),(1536,508963939276136496),(1538,9076653869361651925031),(1540,990910678767501457),(1542,2150079035656061487387155575750660),(1543,224852745273348),(1544,14905541226988472623148),(1545,1613844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2660f6829112a1 0x13fc30b85330101 0x112c3a287110906 0xc5451e84470132) (w 0x3f418a8a3d038a 0x112c3e480f316de 0xc5451e81b309ce 0x2dbc38b80fd03da)) (q (w 0x3cc34586850f52 0x140f689010662 0xc540f58a3d16f2 0x2eda002c00b009e) (w 0x13e318852d0be2 0x882040cb6f0905 0x114404cc45d08d2 0x674387851c818f))) (q (q (w 0xdbc3fa86288197 0x209441d877b10c6 0x6c41ba89c8838b 0x7143038415124e) (w 0x1b0c3b088f4838b 0x5d406581c50dfe 0x1c5436b871b0a16 0x1bfc36188f50db2)) (q (w 0xe9c1cd8249041e 0x9401386cd0742 0x31c0108003005a 0x1b5435b86c30dd6) (w 0x127458183130dfe 0x9ba063c4eb09da 0x439986ff0d6e 0x2c0c24e80c7000e)))) (q (q (q (w 0x1400584eb09da 0x32e33b8858818f 0x229c33a889f0fe6 0x37a063c0c703cf) (w 0x54c1df415182a2 0x93410982e51562 0x9401388f50492 0x6740a8868d005a)) (q (w 0x1c9c361871b0a3a 0x127437f86d70906 0x2c842818aec804f 0x54e01980b1032e) (w 0x1d94064c1a90191 0x2ea43a4815313ea 0x1f2c19081bf023a 0x1e243fd88491116))) (q (q (w 0x3220a9c1670cea 0x304455640c985de 0x9241728ab10aae 0xb401288f5049a) (w 0x54c24941eb8d86 0x36c3938505000a 0x146c37f81eb0d1a 0x54e24e800b0906)) (q (w 0x86632c85e514f9 0x11ac2e982990499 0xbc410c8b3b0c0a 0x264a110ca3d0dfe) (w 0x65c06b8419083a 0x5c03b80b101a6 0x277c26f8ba90e82 0x22c43e787550642))))) (q (q (q (q (w 0x1e34447884d0ed2 0x36c1108153106e 0x3240f5893d0d1a 0x146c37f84830e4e) (w 0x1400580270cae 0x127458180c7147a 0x9e01984eb09da 0x54e000845f1279)) (q (w 0x17a441b83211099 0x94124820f038a 0x5443468021005a 0x119c14941c58a3a) (w 0x24f412d81eb8432 0x1b5c38d81c50dfe 0x12740a984830e4e 0x13b458184eb147a))) (q (q (w 0x19c33b8a968443 0x8840168449004a 0x54c36b870d0886 0x2c0c2758a3d093a) (w 0x15c575406789da 0x4740cb826d14ca 0x1f3c43088d30826 0x19c41b878d109a)) (q (w 0x1c9c38d81c50a36 0x54c01386d70906 0x13b458184eb093a 0x2c00280c7147a) (w 0x2aa4230828a804f 0x3ec4e7873308be 0x1c9c35b86f501e2 0x227a02bc6ff0dae)))) (q (q (q (w 0x14241d140678cea 0x1fcc1788057018f 0x10da0e2c4fb0856 0x1d02110c17302de) (w 0x27ec08c826f823e 0x24fc4f4898103ba 0x213445c8a050642 0xcc41b878d111e)) (q (w 0xa6628c87f08523 0xa6e076842b0521 0x26635b86c30131 0xac50b8153127a) (w 0x19943d542a98a32 0xbc415382a88573 0x714273829b0fe6 0x50a0e2c0ed0522))) (q (q (w 0x6fc08e893f14ae 0x1e3c42787d106de 0xa5c14d82f10cce 0x17a40768291038a) (w 0x2620e2c0ed0522 0xac22281530dfe 0xa6e4f682dd0133 0xa6c27382210745)) (q (w 0x20bc249822185e2 0x1cca14dc1c50a2e 0x124449f82a783ca 0x1e1451e836f01ba) (w 0x2a12154c0ed04ee 0xdbc08e82cf837e 0x19d43c487cb10fa 0x3b4154809905bb)))))) (q (q (q (q (q (w 0x145c28d84890056 0xb8607889ce8553 0x1e2422f86ab0f56 0x19c076867505ba) (w 0x146c15484e70912 0x882033c29b038a 0x71428b80670fe6 0x4745048a8280cf)) (q (w 0x1ee441289210132 0x3b43bb882f1046 0x6fc47681468443 0x1ef41b78099023a) (w 0x19dc41d877b10b2 0x209204cc0ed0442 0x2b0c39942218cee 0xb84190836f0537))) (q (q (w 0x203c41d877b10b2 0x26427382210cee 0x145c28d80ed00ce 0x117444d4067838a) (w 0x1a3c44086350133 0x24fc0a381dd09e2 0x1f3c502811d037e 0x19c41b878d109a)) (q (w 0xcc07681c50a36 0x9e01380050016 0x19e41c86691049 0x85c18e87191781) (w 0x10d20e2c98d10d6 0xc740a8417182e2 0x196c30b41518532 0xaa6027889e8533)))) (q (q (q (w 0x224c44388ab0fe6 0x83c10a8217038a 0x13b424e8b03131a 0x118a16ec51b09d6) (w 0x1bd400184490de2 0x54c39386d702a2 0x2c0c28d82dd1532 0x54627584ed093a)) (q (w 0xb762ea85910a89 0x292c3f98665113d 0x225455842f794b6 0x9412682e505e2) (w 0x120c3a1868d005a 0x1cd453881530dfe 0xbde17b83f917ce 0xa6618e82990e69))) (q (q (w 0xa64346844908c5 0x9412443318e12 0x926544868d005a 0x1bd412482170661) (w 0xcc637f86d70906 0xbdc2f480cb02a6 0x13ac276849d1606 0x229c52542f782a2)) (q (w 0x229c0a9833106eb 0x2c0c24e815105ee 0x2a7a0a8c4eb09da 0xbde17889ed02da) (w 0x221c45582a91125 0xac1e68b2c8553 0xe6e011846c8663 0x126436f8a9f0696))))) (q (q (q (q (w 0xcc4273805705c2 0x85410b82f70552 0xfdc4c68735041e 0x146428d81510bd2) (w 0x226c02788b080af 0x83c10a821705ee 0x62c1fb898d0e6a 0x62402b888f137a)) (q (w 0x1242a9405782a2 0x1ac434182a9842a 0x8262ee82088697 0x924379821708c5) (w 0x114435c86eb0552 0xe8623e84810b8a 0x182412685c917ed 0xb7445943a585e2))) (q (q (w 0x2274448852d074a 0x119c22e84690cce 0x1401584430742 0xe9e222846285bb) (w 0x2a2451e82171496 0xd2c37c800701ba 0xb7428e871b0e3a 0x15c0a8802b000a)) (q (w 0xb760058005004e 0x1fcc17880c71495 0x139c21580c789f6 0x1401382dd00ae) (w 0x85434642dd8016 0xfe439a842906a2 0x1b1a204c02b077f 0x2a7c39d89ed05ca)))) (q (q (q (w 0x16ec17b82e10bd6 0x2c7c18d82150422 0xb961fc834d06a2 0xbde0b9816f0861) (w 0x2f9c20482e509cd 0x10260a883f90e6a 0x22c42a9820f009d 0x11a433f83a50d5e)) (q (w 0x14741d0845f08ce 0x110c45c834b0e36 0x2cea1d2c88f0a5a 0x22c42ca85e30e7a) (w 0x83c02785610aca 0x18c429683a51512 0xc7a1d2c8b9111e 0x118422e8a890742))) (q (q (w 0x15c1d2889b042e 0x544015840905ba 0xe860058005004e 0xe8427380c70dc9) (w 0x15c20482dd1172 0x31e0058005004e 0x103a146c0330519 0xcc3cf42dd8066)) (q (w 0xe96019868e8743 0xf5a204c0330c19 0xcc1e943d78066 0x103e019893887a7) (w 0x106a20ac0331229 0xcc49d441b8066 0x10ae01989e68853 0x242a235c03313f5))))))) (q (q (q (q (q (q (w 0xcc009447f8066 0xbfe01982fe8027 0x7200cc0330031 0xcc041401d8066) (w 0x12060198aec8107 0x2dc2181c0330605 0xcc55a44df8066 0x142e0198ad88a07)) (q (w 0x2eb20dec0330379 0xcc5cb45338066 0x1716019896c8b23 0x1a22019c03312a9) (w 0x1acc54082df051e 0x1ccc154828b0636 0x1bd419883cd16f2 0x1bfa2e4c02b0696))) (q (q (w 0xa6438486fb074e 0x145c06585c9000e 0xc6c3598a86874f 0x1bd45bc82a90516) (w 0xd2c19883cd0553 0x173c30245c98056 0x1c043658a870dfe 0x84432e84030e12)) (q (w 0x172454487350532 0x17a428b83a70196 0x31c2f443a782a2 0x12641cd45c98476) (w 0x18fc18d86168737 0x1bd437d86cf0e0e 0x27b42318a8105d2 0xaa459642e98002)))) (q (q (q (w 0x2a7a154c2e90696 0x117c17087270736 0xba4154825a85d3 0x32c27385c90a2e) (w 0x140138151018e 0xa8212dc23b00c6 0x118c2368243047e 0x1b8436886fb0796)) (q (w 0x1c2425284a30932 0x1c9c04b82110806 0x37454487350532 0x32c12d800701e2) (w 0x145c0028151018e 0x8ec01384e70b92 0x86418d8a86812f 0xb7a10cc6030c12))) (q (q (w 0x1a145c6824314f2 0x9c1d380968487 0x25e11d80c7000a 0xf741a283130359) (w 0x86412381e500ca 0x125c222849f0486 0x3b406380cb0906 0x92422185c90a2e)) (q (w 0x1abc2a9868b0d0a 0x85c54484610cfe 0x140a8802b012e 0x88411d802700c6) (w 0x19611d80c7000a 0x276454f80cb05c1 0x2a24230806509ce 0x5440638097042e))))) (q (q (q (q (w 0x8ec0138063000a 0x1cd4547861680cb 0x924346821101ba 0x1cca04bc6e70056) (w 0x13c3f740cb8c86 0x77c3f588070ff6 0xdac1bf8778809f 0xe920d6c975068e)) (q (w 0x9a10cc11d0c6a 0x1c0414c42218476 0x54c24187030d1a 0x218433788b90a2e) (w 0xac1108065114e 0x1be4065809682a7 0x1c7439186b10e0e 0x25e015851d0e36))) (q (q (w 0x90e0a381170e81 0xdfc2788b9b15ca 0x1e3443088d31102 0x25c32b89bd106e) (w 0x140a9847d088a 0x3b4032823b00c6 0x18c00280570442 0x32a04bc2210476)) (q (w 0x3c407d82e105d2 0x1c0c39386b90dee 0x13ec03180050906 0x6f2065c23b09ce) (w 0xe415680a705fe 0x1f6c0c3834702ba 0x20dc1bf8a8b0f2a 0x32c24a85090f5e)))) (q (q (q (w 0x1e3443087cf11a6 0x19411d800500c6 0x25c273850501da 0x884031800500ae) (w 0x25e03288a70476 0x32e015845d1279 0x54e0e881c30edd 0x6f60a6845d11d9)) (q (w 0x1740a684f114a5 0x118433f86af0aa6 0x85c1bf8a8913b2 0x1e34430805711a6) (w 0x3b404b8027106e 0x19411d8063000a 0x8ec0a8802680af 0x48c1af402780ae))) (q (q (w 0x196178860880af 0x9a04bc3f50d9d 0x23d2013c23b018e 0x8c01481ef0a52) (w 0x14ca014c1010002 0x1afc01440c793d6 0x19dc48740298d4a 0x1cc1264151901e)) (q (w 0x2ba4500829f0992 0x206405781e90fd2 0x196431f89ef0426 0x1c2c29481af0c2e) (w 0x2f0434a869f0d5a 0x145c38184830daa 0x3c406e81510a36 0x18c002800709d6)))))) (q (q (q (q (q (w 0x112c223844f0476 0x17a45034073804e 0x546337839e815f 0x20943bd8bdd1075) (w 0x1a1439981e502a2 0x2be05785190e06 0x21344de811d1159 0x2a0a0a8c6770f1a)) (q (w 0x258c3dc84f1023a 0x54c0a887771046 0x215c1b7821882a3 0x1dec3f0883b0f7a) (w 0x1a142308151104a 0x195c28d85170e06 0x113c2258073015e 0x14c411d8063000a))) (q (q (w 0x139c27580ed004e 0x1c2e8846280e7 0x19e033883682a3 0x2a2410b89471781) (w 0x101c5ac41af800e 0x1ccc18d835103d2 0x1a14109cb79042a 0x6bc49b85170e06)) (q (w 0x257c273844f0896 0x2e6a039c02700e6 0x28440d7c74109e2 0x17b433b811f0232) (w 0x6c630381b103a2 0x3b407880fb015d 0x1a5c0d8850909da 0x1cc28280670dda)))) (q (q (q (w 0x18c00280270a62 0x4742f640678476 0x19dc3c6884d0f9e 0x41439f40af8612) (w 0x6fc5a58acf028e 0x1ef4476836f023a 0x20943bd883b12b6 0x2be2988447015e)) (q (w 0x9b40cb854f0b8d 0x1f3c08e8413115a 0x54c33b878d109a 0x3b412741b18612) (w 0xdbc08e81bf09da 0x1dec41d87bd0642 0x146c05781b1104a 0x8ec002806300ce))) (q (q (w 0x13b2033c0270a62 0x7bc2e840af85c2 0x9c29484610f0e 0x45c08d81ae8363) (w 0xb820d7c5ed1422 0x6bc27682138426 0x26f40e387af0a12 0x1cc28285310f1a)) (q (w 0x54c32b802700ce 0x8ec03189370a36 0x8ec00283090cee 0x18410a824a82a7) (w 0x5443af868d05e6 0x2d4437b885d09b6 0x23b438184830cea 0x111c22584e512b6))))) (q (q (q (q (w 0x1cc27d8531089e 0x6fc430802700ce 0x1dec49b851b0f7a 0x1860a9823b00c6) (w 0x1cc27d82130e4d 0x19c03084ed126e 0x8f41d14061804e 0x185433a834f10ba)) (q (w 0x1842848a950f0e 0x1cc033815310c2 0xad42ef4061804e 0x199432a84b700cf) (w 0x1ce32283e3030e 0x36c0e489b90e81 0x20dc50280290f5e 0x22c20a8c78d09e2))) (q (q (w 0x226c145852b05e2 0x3c4346815388c2 0x120c56a86f702a2 0xc8431984f10e06) (w 0x22e450288810a32 0x20dc3c68a07109a 0x3b44af8063000a 0x112c227844309d6)) (q (w 0x9c11d806109ce 0x6be08e8b3c82a3 0x213c3e8832106de 0x4c00e874a838f) (w 0x13c433381c68427 0x10a20e3c49b0b6e 0x1a1210cc53313d6 0xdbc0788343054e)))) (q (q (q (w 0x199c4278a430642 0x71c28c870307fa 0x3b44af853100c6 0x139c225844f09d6) (w 0xa5c0a880270476 0xb3a0a8c23b000a 0x28144de888113be 0x71e41b878d109a)) (q (w 0x270a110c1b90751 0x1e2411883010bea 0x1e0c53980650852 0x1ccc23081e50a72) (w 0x32434284cb0ea2 0x1dbc110876d01e2 0x18dc3b987770ef2 0x146c22784270a62))) (q (q (w 0x1b5438586ff0e06 0x71c28b84e70896 0x13ac07681510cae 0x14013806112be) (w 0x2cea11ec23b00c6 0x118c42484c30bca 0x1c28986750a4a 0x1403180290f36)) (q (w 0x1eec0df86f7004e 0x20fc278823b0a36 0x14e40328488848f 0x32434284cb0e66) (w 0x1c0c227824701e2 0x112c36a870b0dfe 0x195c0e3851709ce 0x257c27580ed02a2)))))))) (q (q (q (q (q (q (q (w 0x18c002802700c2 0x6ba123c23d0476 0x3c43c887a111fe 0xd0c0f287330d0a) (w 0x91c19086ab06de 0x1c0c28d844f0a62 0x71c28b84e70896 0x13ac07681510cae)) (q (w 0x18c002802712be 0xa20d7c23d0476 0x21c064877d01b6 0x24b40a2875b00fa) (w 0x20a408e81bf09e2 0x8f40d788230f72 0x146c28b87030dfe 0x139c076844b02a2))) (q (q (w 0x18c00284eb12be 0xa611d8061004e 0x26e40a381190e81 0x2ac20a8c4f10392) (w 0x12c145818d07e2 0x285c38184610dee 0x1424170816902de 0x13c456a81510f5e)) (q (w 0x3b427d80611102 0x19b460088b08097 0x2a543fc846d048a 0x12c22f82e10e4e) (w 0x18cc27d802709ca 0x11dc2a781548097 0x21c0a8cbc108e6 0x1c0c34280db0e82)))) (q (q (q (w 0x8d40aa416989e2 0x1f42538a0b08e6 0x54c0b4800d023e 0x284438184f10dee) (w 0x110c22784470896 0x2814190804b09da 0x18dc503884d1172 0x13ec03080270a62)) (q (w 0x18c002802907fa 0x199c427404b8476 0x3b414d82e082a7 0x794399815082ab) (w 0x5a611d8343107a 0x1d1c022807d02a1 0x220c0b48105021a 0x110c223823b11de))) (q (q (w 0x20c4284815509da 0x54c190836f0cce 0x9c29886370096 0x18c01483fd09f6) (w 0x8ec00282970476 0x71c1f481428097 0x1ebc22587f90216 0x20dc50284fb0e4e)) (q (w 0x26f40df884d13be 0x23446a41518f1a 0x117c057416989e2 0x5a44408a11031b) (w 0x142437f80c90ed2 0x28144de89df02a2 0x1441b878d109a 0x13ec013853100c6))))) (q (q (q (q (w 0x12c11d86570052 0x2934110415180c2 0x14c4393876d0896 0xfcc0b8842e82d3) (w 0x19d43c4817185e2 0x18c31b876f02d2 0xa427d8427004e 0x184025823b0a36)) (q (w 0x2f74244416982a2 0x794276806501da 0x2a5422587f90946 0x5c401341af8e4e) (w 0x53408e88f082e3 0xdbc190883d0286 0x21f42788ade847b 0x19d43e587490eca))) (q (q (w 0x111c11e8105021a 0xc841b7815509da 0x3243aa81710912 0x5a40d785090dfe) (w 0xa427d80270a62 0x184025823b0a36 0x19424940c982a2 0x19639387f90946)) (q (w 0x32403281710925 0xa427d804b02a2 0xa611d8061000a 0x292c5e082151319) (w 0x112c4af80290362 0x12e013806109ce 0x4c032c01d0e81 0x32626984cd09be)))) (q (q (q (w 0xa2c10a80db17b5 0x27fc5e5824b0e82 0x17403e8087011a 0x13e406484730cda) (w 0x110c45c80290096 0x220427884e7089e 0x18c3c6802712be 0x9e438e41518476)) (q (w 0xd3428e83f507de 0x1e1c0f4861510d6 0x1840138727152a 0x1a120aac4fb0052) (w 0x1cd410a861503de 0x1c0c1fb898d10d6 0x13ec0aa850906ea 0xa4030802702a2))) (q (q (w 0x54403185b682a3 0x133452f41698476 0x144c292817189a6 0x23bc44187b1037e) (w 0x13e428c86670fa2 0x9c4af81510096 0x112c52541af82d2 0x92a0d8c02709ce)) (q (w 0x11cc02e8bf9181a 0x5b41fa83ef02e2 0x23bc44182c305e2 0xa40d884f90cce) (w 0x113c221895f02a2 0x3c40b4802709ce 0x54603084eb035e 0x12e0a885190095)))))) (q (q (q (q (q (w 0x54608581b500e5 0x14244e781c509d9 0x26340aa8735042a 0x13ec014806107ee) (w 0x55402541698096 0x6be2848a4a82ab 0x12c27d816902aa 0x9c22783be8097)) (q (w 0x9e01480610096 0x9c27382e509d9 0x12c1fc8be70e6a 0x18c00280610052) (w 0x1dd2002c1e70476 0x6b2013c0050016 0x170c241402983fa 0x139c077844b0097))) (q (q (w 0x293c030cac909d6 0x166c5b3406392be 0x3e441b41558456 0x20e45e4878e82d3) (w 0x6c618a8b78835b 0x16b423d41c596de 0x169457341e78122 0x70c3c841e983fe)) (q (w 0x88c4ba41c3839a 0x5a60b4878c83df 0x8f60f081dd0685 0x165c122c45d10ad) (w 0x91e42a880d11ca 0x238c0dd88c7032d 0x18cc1ae811d0842 0x92e23e851c8493)))) (q (q (q (w 0x10ea031c51900c5 0x65a12dc2dd0606 0x9e608d80bb0762 0xa2e41180f90ef1) (w 0xa5e3bb80611059 0x2b9a14cc0490d19 0x223c44081ff0b56 0xdbc1b680268537)) (q (w 0x3bc14c8b64853f 0x292c241878d0533 0x139c01589370543 0xa7436742a789d6) (w 0xf9c17a83f5086e 0x185c2d6831b1162 0x324294807508ea 0x5e44408b2d0d22))) (q (q (w 0x124234867f0d16 0x1d6221813300ba 0x1822154c8a50d95 0xc6c15482ed0b9a) (w 0x1c4430b86850996 0x22c42e1852908c2 0x11d446185ad1136 0x257c50880c9011e)) (q (w 0x6ac3b484430a62 0x13ac01580ef00ea 0x12a2167c00509ce 0xf7c2d585e109ee) (w 0xd1c4e885490a96 0xb3c44781ff03d2 0x213407a87af0372 0x146427f87cf0f1a))))) (q (q (q (q (w 0x18dc01382a709f2 0x110c27580ed126e 0x1cd460742a789ce 0x292c24183f7131a) (w 0x15242cb809885bf 0x284444081ff13a2 0x1f3c0df81db05cb 0x207c42682df0a32)) (q (w 0x3b449b8005054e 0x13ac273802b0886 0x110c076829a854f 0x207c27384450896) (w 0xa6e2758005054e 0xa9e1a286270a91 0x324174c08f08e9 0x165c59742f38b56))) (q (q (w 0x220422e889b05ff 0x223c3b481ff05e6 0x13fc03a82cf0356 0x110c49b82a109f2) (w 0x13ac07784e70056 0x1440f83830f1a 0xc7a03ac84d0536 0x226c1dd84611656)) (q (w 0x1524313852d068a 0x223c44081ff0b56 0x1d423e844b088a 0x21341c1878d01de) (w 0x110c015829b103e 0x1427580ed09ce 0x640324075926e 0x13c402a40658026)))) (q (q (q (w 0x21ac12582de80ab 0x87a14dc723062a 0xd3c1fa82a18aaa 0xf0c36742cf869a) (w 0xb3c30b42f3877a 0x1b0c14d830189fe 0x7140d883150d16 0x14426883701e6)) (q (w 0x1d427584e70056 0xa642414075926e 0x7240ed429b9496 0x1d041e988be8613) (w 0xd8409181210446 0x18cc21088e3065a 0x146414d434b8642 0x112c3d7834b0f9e))) (q (q (w 0x13ac2738ac901ea 0x22e4002881f126e 0x17f214dc075053e 0x19b44f584850456) (w 0x106c29980a906c2 0x7f402183470562 0x46432587410022 0x2b540a481cf0392)) (q (w 0x13c4190863303b6 0x110c5088b930122 0xa7c002881f084e 0x11740aa889a8563) (w 0xdae048896682ab 0xac4273437589e2 0x24dc298829b0f1a 0x2d6a14dc0751172))))))) (q (q (q (q (q (q (w 0x1d414d888f1726 0x220214dc005103e 0x9240ed87cf0a9a 0x1e345be87af0392) (w 0x139c07680f901fa 0x22e414d883709d6 0x1403a8349103e 0xbac265860880eb)) (q (w 0xaa414e85cd05da 0x1c4430b86850636 0x9262e1852908c2 0x1d1a14dc66700e9) (w 0x227402288c30112 0x56c4598249165a 0x5c40dc81830cea 0x18c27c84ff0fa2))) (q (q (w 0x1ec41f1851305be 0x1d414d884f1106 0x3b4564895f004e 0x110c27580ef01ea) (w 0x24dc1fe84e70896 0x5c62d582a680c7 0x1b0c10f845d1105 0x152434583f50b56)) (q (w 0x189c5bc834d069e 0x7fc1f183450626 0x199c42788910f62 0xac07a80ef0886) (w 0xff427584e701da 0x1d449b800500c6 0x260410c4063804e 0x18cc27580ed1596)))) (q (q (q (w 0x9c3c787730c8a 0x1ec210cc29f0642 0x3b407a891d0cce 0x18c14f821909d6) (w 0xfbc1ce406380ea 0x1c06e8735059e 0xf8c58440078202 0x92644587ab0433)) (q (w 0x208214ec51905bd 0x1d4153c0050cce 0xac60df81da8553 0x1f42167c7910f42) (w 0x14643338a1b0562 0x24dc076815305be 0x113c154838300ea 0x54e03185310896))) (q (q (w 0x13aa0f3c4f103cd 0x152a0a9c4e702a6 0x7fc58489d10ca6 0x2242158c3830553) (w 0xa9c1c186670552 0x13ac273844301da 0x54e031807502a6 0x31e3228633018d)) (q (w 0x257c50d88ef1679 0xa7c5ad889109ce 0x199c4938b930642 0x54c1a482a7173e) (w 0x20ca031c07500c6 0x1dda0a9c78901f2 0xa9e4b0876d01fa 0xaa641580f90f01))))) (q (q (q (q (w 0x274175c09f0bbd 0x11da04ec1870caa 0x443a5413f827e 0x2843a5439b8036) (w 0x60c0ae815b051a 0x76a1cdc39b030e 0x2442d58055027e 0x180c17185ee873b)) (q (w 0x141808a4a85c7 0x21ac0e287230496 0x6c434586c3062a 0xa6c427883901e6) (w 0x24dc27584e70056 0xddc0ed424b80c6 0xe7e40d887d0603 0x29421d2c4610101))) (q (q (w 0x2e542b184c305b6 0xe9e11585a11186 0x142c042815b0e8d 0x15343e8811d0286) (w 0x144c1ae81db1106 0x3b407e87b10392 0x20e41bb84eb09ce 0xa6c4108807035a)) (q (w 0x1403a80630496 0x1e74584815080c7 0x19a42d8880d0f7a 0x1d6334879d0216) (w 0x5463e7834b0f5d 0x8f44c080c70851 0xd82063c3211596 0x177c20d84870452)))) (q (q (q (w 0x195455d81f903fe 0x253c4ab8665174e 0x1914319832107c6 0x1d2c0518212835b) (w 0x22c417183a28427 0x1c8c33687290b86 0x19bc28e88610e3a 0x13ec39384990946)) (q (w 0x1d142ab8a908497 0x21844c682990c06 0x92c33688b10cde 0x127427680f701de) (w 0x1e3439384a30932 0x92e03184fb109a 0x3d4097819b1495 0x13ec12585090f1a))) (q (q (w 0x281a125c66700c6 0xa6e12581290cce 0x76a03ac0750315 0xb8e40f88810706) (w 0xb8a039c21900e5 0x1c011846d0cce 0x1b0403a84ed01da 0x1c6c38e871f0d46)) (q (w 0x292c28e8499093a 0x18c27d8505000a 0x92c36e829b0252 0x137c043872c800f) (w 0x1d62788525028a 0x62a043c6670f5d 0x6bc00342198cce 0xbfa003c06309f6)))))) (q (q (q (q (q (w 0x110c4ad81af83fe 0xea600283b68537 0x1d4c1fb8a230571 0x218215cc79d0f5e) (w 0x22ea1d8c1d10cce 0x2f0410d8905078e 0xc6c07d84ed079a 0x21ac39a829d009a)) (q (w 0xec41dec3f7131a 0x7240e782b90a12 0x18c27d819903a2 0x19bc03988608573) (w 0x19a43ce40738216 0x21d2039c0730f5e 0x11b422c88810562 0x8c3c3802103b6))) (q (q (w 0x13430a8a9f01da 0x2634435873509da 0x126424e807307ee 0x4a42828727092a) (w 0xef410c40238706 0xea415c80230a12 0x13ec12580070b66 0x106c563400780c6)) (q (w 0xc841ef89770047 0xf4a039c7e10c66 0x8e56583df0046 0xd92125c6330642) (w 0xd1a158c1df133e 0x106c0fc82b9970a 0xc8436d83610276 0x8a436d413b8c66)))) (q (q (q (w 0x7e404282b88763 0xef608f83b08573 0x21842af80ed0495 0xd2c0a882b10cde) (w 0x18cc1908167035a 0x19bc5d5886082a3 0x54404380f50cce 0x5461d4829f07fa)) (q (w 0xd6433085e30f65 0x5220d6c20f0c66 0x294c0a4c09109e2 0x4ec115889b035a) (w 0x7440e4829f0c96 0x200c09483490522 0x4dc1d887408277 0xc8409d8105021a))) (q (q (w 0x14140a886670752 0x1d0209bc00700c6 0xd8408c841b0572 0x200c31983210db6) (w 0x4ec11580988277 0xa7c002835d05c6 0x4341de87408277 0x199c09b813b020a)) (q (w 0x1c19083a902a2 0xe8a003c0630a0a 0x6ac17a812f01ea 0x1c3338836826f) (w 0xf5c17d80d0800f 0x26c0c08187031e 0xb8422484ec8277 0x142422f84fb05be))))) (q (q (q (q (w 0x157c07b829882a3 0x18c27d84831496 0x6b65b68a14831f 0xa32125c11f1219) (w 0x994148c2fd060e 0xbb40fa42998b5a 0xae62f18b008563 0xe6a0acc15903a9)) (q (w 0x1d0216fc7dd07ae 0x207c3e788610e56 0xe6e17a83a28697 0xc5c14783fb1209) (w 0x2c3c19b84370862 0x6760ce83c501fa 0x12743918b6f09d9 0xea627d8a4b0a3a))) (q (q (w 0x7343de43bd8362 0x3e413941cd8372 0x1d8a139c3fd000e 0x292a0c5c18b0cd2) (w 0x18c139850909f6 0xd4c0cd812e877f 0x1c13980fd077e 0x23b45a988528337)) (q (w 0x21e0e4808684e7 0xd4e23680490751 0x20441d4c4f11811 0x199c44043bf8eb2) (w 0x5541cd88b0878f 0x1a0c34980710cce 0x76c1e3845f08da 0x3fc07983b706ee)))) (q (q (q (w 0x126424e84ed01da 0x13ec00285b30e4e 0x66c0c580870252 0x292a043c063000e) (w 0x21c2848219033a 0x21e003806309f6 0x1af40aac2a10c2d 0x3cc0e286830e4a)) (q (w 0x100424e84ed01fe 0x232c393834f080a 0x18c27d8005077a 0x1c04383150362) (w 0x185c29a81f48317 0x1a3433f87250d5e 0xf040b583c901be 0x240419984ed005a))) (q (q (w 0x6c418a818b01fa 0x13ec0028007010e 0x7fc5d3400780c6 0x23e40fc8952810f) (w 0x106414640df868e 0x249c0a5416b883a 0x23bc44189310122 0x11745b6889c8317)) (q (w 0x22e20cdc4651436 0x13b20e2c0070bd2 0x3b410cc727093a 0x18c27d8167123a) (w 0xa8614f80071172 0x213c15085810f61 0xa86003878f038a 0x3e4276849d031d))))))))) (q (q (q (q (q (q (q (q (w 0x1e3c0e282a11072 0x220a0c7c00700c6 0x3b4170814908be 0x133416980c0838b) (w 0x92c060c47300b6 0x52408287470452 0x66c47788830122 0xddc49384ed0886)) (q (w 0xa8642780051042 0xddc5cf8927038a 0x73c42780051042 0x63c45c8831037e) (w 0x220a169c00700c6 0xa841d484ed0336 0x62442780051042 0x13ec2828a4b038a))) (q (q (w 0x249c03188310a12 0x63c1bb88b9173e 0x1c42780051042 0x14240ce419b85a6) (w 0x7243e887b1033b 0x66c41c84fb037e 0x1c45c818f0bd2 0xb6c21641c580c6)) (q (w 0xcbc2d181a304c2 0x2a540f8807103ca 0x1a1433f88910d22 0x2274079822b16da) (w 0x117422f84ed08da 0x1c9c0c58499093a 0xddc09484fb0f62 0x249c0428021038a)))) (q (q (q (w 0x20e4427811d0fa2 0x22e40c785e90336 0x18c00380051042 0x13ec08e87d1033a) (w 0x17a40cd8839109e 0x18c00388b9031e 0x1ec41a9818a83e3 0x296c2848499093a)) (q (w 0xa86427837709f6 0x62c24c849d15e1 0x213c1bb87b10e4e 0x13ec0f882a1033a) (w 0x63c2f4819b1072 0x1c00288211172 0x2720c5c1c500c6 0xd041a3862503fe))) (q (q (w 0x114341418f87c6 0x14740ad871b0e8e 0xc6c1e7419b8fa2 0x26c0cd886b1656) (w 0x2a040e581870306 0x4dc304876b05da 0x1264161867710c6 0x1c9c41c83e30946)) (q (w 0x3bc07a80f90f62 0x1e3c0ac80ed01ee 0x18c27d8505000a 0x26e0c580071172) (w 0x544477836b1105 0x1dac50e8a231166 0x73c43187d10f62 0x6640e881bf0392))))) (q (q (q (q (w 0xd24002882100c6 0x4de003809b0316 0x27432a84b7014d 0xd1c31281f90cea) (w 0x22fc5078b09030e 0x2761c183e30216 0x130c459844f0525 0x149433a84ed0aae)) (q (w 0x13447789cf08c6 0x26340a88735053a 0x1c0c52586f7143a 0x1ec4284834909f6) (w 0x17a40318505013a 0x208445c81370136 0x26e0c58007000a 0xef418a886b0bd1))) (q (q (w 0x22e40c5809b1072 0x20ea003c063000e 0x2092031c29f06fa 0x18e031882306e6) (w 0x142a019c41b0065 0x7e45d3409b82be 0x54615a8654826f 0x142a0c5c9a10ef1)) (q (w 0x136c174419b82b6 0x1ec0ad877c833b 0x1f640a1850b010a 0x7c627888d4838b) (w 0x110c42481e912c9 0x1f044af87c2853b 0xb0e22182e48543 0x2ba137c26f1099)))) (q (q (q (w 0x982057c507079a 0xca45a642d380a2 0x176c2ee80a885cb 0x2d5444040438086) (w 0xa32054c12916fa 0x2d406942e9881a 0x5ec1e984db011e 0xcbe1908b4c82f7)) (q (w 0xcce1eb89cb0519 0x189c4384353856e 0x24421b5c5a1169a 0xafc10f43b785ea) (w 0xf065448735077b 0x1e321e3c0050815 0x23f21e4c77b14ea 0x63c0fc80a70c4a))) (q (q (w 0x22fc1a381870682 0xf2e2d08870831f 0x8ac5af43cf8e9a 0x96e0ae825a87cf) (w 0x60a1f4c1f917c5 0xc2c05343f184b6 0xfc40bf843b096a 0x26f20bfc25b05ba)) (q (w 0x1eba12dc17f0cee 0x7e40fe825b0cee 0x2a2c0e1834703ba 0x70c07a85c08387) (w 0x19d40c741c381da 0x27143ce81cd04b7 0x1dec43080f50b62 0xd2a0e1c0ed0386)))))) (q (q (q (q (q (w 0x213419089530242 0x7e40fe86770f9e 0xd2a16ec34711f2 0xc841368121144e) (w 0x2a9c3e7884d0446 0x17040ac82dd07ba 0x19dc46942dd800a 0x1ecc5e18c0487e3)) (q (w 0x2f0406d85e50222 0x694096805f0d1a 0x111c227848302ce 0x1da42768c010746) (w 0x298c27582db0616 0x1f3c44788b10826 0x145c28d86770cfa 0x21c19085c1000e))) (q (q (w 0x774549880280bf 0x2ddc070834a8617 0x2a9c181822304da 0xc2c33b805f07a2) (w 0xb741f880050166 0x1c28d86570386 0x142e08159078e 0x195c1e3851b0386)) (q (w 0x48439f405f800e 0x88c20e835f0246 0x1f843b88acb0852 0xb76002815884db) (w 0x14fc225844f0095 0x38419788570a52 0x21540f2811101b6 0x145c0438ba7147e)))) (q (q (q (w 0xb7441d8321000e 0x11c3d9404b8ef6 0x1bfc09682470d86 0x21742f284eb0a12) (w 0x4445bb8ba105fa 0x1f4c1af885701c2 0x10a415b8223083a 0x6640dc879d0096)) (q (w 0xc843f08517000a 0x1dec16e883b04da 0x12e003851b0f7a 0x64a02bc22900ad) (w 0x15c39f80e101c6 0x2e9c51f81f902d6 0x237a123c3210fc2 0x53c0968175018a))) (q (q (w 0x1d7c0ca85e5034a 0xbf417d82c910ba 0x3840888b7705b6 0x88c3e9835f10ae) (w 0xf8c1f0842902d6 0x12c12383bb0b62 0xb7441d832104da 0x1f843bd88610f7a)) (q (w 0xf1c32b81c300be 0x12e25080070a36 0x96405384d101ad 0x101c0aa405f83f2) (w 0x3161a6834f0cb6 0xc4c1a2825d00bd 0x125400c80bb018a 0x1a3434184830d7a))))) (q (q (q (q (w 0x17e1be873f008a 0x2f41a683ed032d 0xd14009828d0626 0x7f405180a1024e) (w 0x57c0ad805f001a 0x7340c3818302ba 0x3dc3ce85b1138a 0x1ef407680f501de)) (q (w 0xdf416e87e110c2 0x145c28d800511d6 0x18c2508349000e 0xa32025c3c70096) (w 0x5ac48f405f8772 0x2ee1f080638852 0x5fc3d7818d09cd 0x19dc44089bd1422))) (q (q (w 0x7740fc81fd03b6 0x74432b83471622 0x1a3415d412d800e 0x3c422f814f85c2) (w 0xf7454582e301f6 0x145c00280ed025a 0x13b20aac00703a2 0x4b41ee81db0586)) (q (w 0xd2a096c15503a2 0x9aa059c0b30cee 0x7fc1ad85ab0606 0x1a3418e81ea82eb) (w 0x120c2768449088e 0x13c428488810dfe 0x46c45888e109d6 0x1d0433e804500f6)))) (q (q (q (w 0x195c33b89bd0f5e 0x554003851b0a2e 0x4b408681050216 0x4b4082810d0166) (w 0x1402588d7078e 0x50a059c0070a36 0x66a096c07b0236 0xc9439f4155822e)) (q (w 0x5fe1a3834103fa 0x3ee07d80f1029d 0x215c39f80850379 0x13b44d5829b0fca) (w 0x76c429845f01f6 0x145c096817f0b62 0x1c28d87bd037e 0xa6c122414f90c2))) (q (q (w 0xa320bfc46509da 0x5fc139418d8c92 0x414086873f0236 0x1ef40df814f01da) (w 0x1446b83c70166 0x1284003851b0096 0x2ce20882e88097 0x13c40a38ae515c1)) (q (w 0x84346414f837e 0x45c405872d0782 0x5fe362811b023a 0x2e620cdc2c1043d) (w 0x24a440541a58c6a 0x205410f817f034a 0xadc362845d08be 0xc84599880a82ff))))))) (q (q (q (q (q (q (w 0x142427541a58626 0x5fc3cb848301f6 0x6941a0842907c6 0x204428b87d508be) (w 0x1c28d87b7029e 0x53e002881f004e 0x27c20bfc4f11695 0x204c40a820302d6)) (q (w 0x5fc408844708ba 0x69608d81bf0faa 0x2c7c1a885570335 0x10a44b4419b87f2) (w 0x66c40589f7034a 0x46c02281bf0faa 0x207c361851b0f6e 0x1e5c39685090dfe))) (q (q (w 0x41408684eb09da 0x145c0a780ed0216 0x53e0028007004e 0x139c05782ed0745) (w 0x1d1422684630bd6 0x1b5c34186c70df6 0x87c35e86c30d8a 0x155c160831b009a)) (q (w 0x145c58f834d06a2 0x1400383f90e6a 0x66e2788b3e815f 0x6960df851302a9) (w 0x244a0dec4491761 0x14025814f015e 0x113c0cf414f804e 0x1a320e1c00509ca)))) (q (q (q (w 0x27820e6c0ef01ee 0x7ae04780b505f6 0x87e22083cf0e71 0x9163d083cb0f49) (w 0x13b4123c44703a9 0x13342fd84c084b3 0x210c16f8213017a 0x3bc0e685c3008a)) (q (w 0x97628981b901ee 0x112c42081ff02e1 0x144c12d41718886 0x29ac244425b87c6) (w 0x65a136c04508c6 0x2f426684c105aa 0x9b416f8213024e 0x5c427387df0932))) (q (q (w 0x56c12e86fd0906 0xf8c0c1818702be 0x145c0c581b90a26 0x1c28d87bb0ef2) (w 0x70c24140bd907e 0x13ac27681d5093a 0x1c28b80bd024f 0x6410940bd8ef2)) (q (w 0x11b4035875d09a2 0x125424c815f02b6 0x139c2928183030e 0x6e428983e30906) (w 0x62c07781cd0662 0x146c3dd87790a2e 0x119427b845f000e 0x2f422e82590c6e))))) (q (q (q (q (w 0x1d3a00cc779109a 0x5ac02b891f0242 0x1dc456589810852 0x2f619087730f1a) (w 0xcbc44d891d0f49 0x170c022821f0242 0x3d451480ef039a 0x223c48e87a282e3)) (q (w 0x226c090836a8387 0x247402287411102 0x149c294824508c6 0x5c437e84830f0e) (w 0x3d451481c301ee 0xa7c0038517017a 0x24743c8417196b6 0x5c43b787cf01ea))) (q (q (w 0x5c614f80070a36 0x49e0038517024d 0x10da109c0bd0edd 0x7cc0958295051e) (w 0x1abc24c8a9508da 0x73433f84e70906 0x3d422f83cd0386 0x140b880ef01ee)) (q (w 0xa7c1098b5b0a2e 0x12c0a780070a36 0x13b412381268257 0x6414f82130256) (w 0x1c28d814f0096 0xfa200cc04b015e 0x27dc0b5836507a6 0x1ecc2f287888257)))) (q (q (q (w 0xadc111821d0532 0xc451f83d50852 0x1a3406d811103fa 0x1de4190877308c6) (w 0x2e8408840318efe 0xdac11585a101c2 0x120c018893c82e3 0x1b5c37a86ff0d86)) (q (w 0x38405d80868063 0x8422781110f02 0x11843c142138ee6 0x145c3bf803102e2) (w 0x2db43c040318ef2 0xc422e84470f06 0x146c3b787790426 0x143bc878d053e))) (q (q (w 0x1c9c0b38bab000e 0x13b428b84eb093a 0x64057800701da 0x20fa00cc14f0096) (w 0x76c43a403183b6 0x1ce400d815482e3 0x277c08e88468427 0x1e6c12d884c848b)) (q (w 0x11b402e8143048a 0x1aac16742458706 0x91417182478062 0x1436e87270932) (w 0x9161c180070cae 0xcbc48f841d0f89 0xe0c230821f0232 0x1dc45658429008a)))))) (q (q (q (q (q (w 0xc210fc383047a 0x87c12cc7bb037e 0x914170845f038e 0x145c28d865709ca) (w 0x4a40a78383000e 0x7a40e142458032 0x19641498249053a 0x37430b82c308ce)) (q (w 0x32c38486a10202 0x111422386ff0daa 0x53c1c1851708ca 0xac22180190252) (w 0x32e003824509ce 0x1b740658247038d 0x4a4003851b0cae 0x32e0a780190706))) (q (q (w 0x6fc4fb84291595 0x8f45ad8a110f86 0x145c1e640dd8706 0x1c12284e70203) (w 0x1f0a0f4c0cb01e2 0x120c2258171037e 0xe0c5ad821f0d1a 0x3c40f481c704b2)) (q (w 0x914273802b0196 0x1c28b851b0cae 0x53c00c83830252 0x37408e87c28197) (w 0x376223846516b6 0x165c078c45d1085 0x25940ff89d10a92 0x110c1c1846501ba)))) (q (q (q (w 0x5c60b5830c81bb 0x52408c811f0f7d 0x10a411181710f82 0xc843b88acb1302) (w 0x71c12c8383047a 0x195c06584ed01ba 0xe0c09480070a36 0x21a065c14f0032)) (q (w 0x22143f7889b0852 0x2e9c0fc816a81bb 0x3720a4c4290496 0xe0c08e832f08ba) (w 0x37420e891e81bb 0x98206ec383023a 0x92c1148429058e 0x1efc0ff808700f6))) (q (q (w 0x3743e787b50f86 0x37608681050706 0x71e116859704cd 0x1d2c0ff807b01e2) (w 0x119422380dd12ca 0x13b408681050706 0x6fc05440dd81da 0xe0c00b814881e3)) (q (w 0x52604881f0802f 0x107400b41e98e72 0x47407881e90496 0x73c06041e98706) (w 0x2d2c1258229023e 0x1f0447887bf0122 0x2b72060c38303d2 0x1d2c0df809109e2))))) (q (q (q (q (w 0x37406087bb107e 0x41408684ed0886 0x1c28d80cb01da 0x2bc00c814f0706) (w 0x7fc59740198096 0x244c08e81c48183 0x6ca065c8231012 0x2db4176882b03e6)) (q (w 0x20dc2498a150746 0x73433f87170d5e 0x32c3bb80ef01ee 0x117c07d87990372) (w 0x208c002880908ca 0x6428d87b90a2e 0x139c28284ed01da 0xc42065c0070096))) (q (q (w 0x376489811d037e 0x298406c82ad0419 0x23c26d8b8b04ca 0x1d6c31a822b0b42) (w 0xb6c17a85e31432 0x124c30083a30c06 0x20dc39384a30932 0x1ddc15380f50372)) (q (w 0x3b4065882901ba 0x202402584ed09ce 0x1ee428b8823000a 0x23e00c80070a36) (w 0x2d54065c1ad12c5 0x2024489811d037e 0x146c3dc8823000a 0x3660478019000e)))) (q (q (q (w 0x1d6a065c4650195 0x12409981ab033a 0x18414b8bc10b42 0x20a43bb84430896) (w 0x127c50c860280c3 0x20ac49e8b6d092e 0x202428b80cb00c2 0x1c0258019000a)) (q (w 0xac27284930c02 0x20dc06c808f1046 0x1ddc06581270032 0x2024025808f01b2) (w 0x2bc00c8823000a 0xe8c3e540198096 0x99c130859b05b6 0x2db43e18a9503ca))) (q (q (w 0x50c08e87c50456 0x126422e846d00ba 0x3b407e80810dba 0x146c00c845f09da) (w 0xae1bb80070a2e 0x12e42b86771135 0x19d43bd839b0f11 0x1e3423680710cee)) (q (w 0x20434184990d26 0x3e407980fd01fe 0x64002845f09da 0x20ea030c0070a2e) (w 0xe8c17a808f8cee 0x11b434980710912 0x3fc24c8683109a 0x13b404080f301fa)))))))) (q (q (q (q (w 0x145c00c800508be 0x1c030802b0252 0x214109402b89ce 0xb3c3e0811d0286) (w 0x1b741ae837703b6 0x9ca030c0ed01fa 0x18427640af8cee 0xac282851b0032)) (q (w 0xaf2065c4e7000e 0x149c3c340d981f2 0x16845da855d0552 0x17943c186350456) (w 0x126406c86030bc6 0x1dfc3c687270946 0xcac27680f901fa 0xac00385170032))) (q (q (w 0x239a065c4e70196 0x3b407e80310736 0x1d7426c884909da 0x13c428283a90a4a) (w 0x3760df84e7107e 0x1eec06e828b09d9 0xcac002802b0196 0xae003851b0032)) (q (w 0x239c33a8a3b1035 0x11b402e80710286 0x1f7c24c8693103e 0x117c5b780810d06) (w 0x142c0af80751022 0x3fc282879702aa 0x139c07680f301fa 0x1edc08e81bf09da)))) (q (q (q (w 0x2c3ea80271016 0x146c00c80050056 0xa32005c0070a2e 0xf32015c16b0d0e) (w 0x145c00c8b0f0632 0x19d44304071800e 0x2db402540cb8cfa 0x19dc508404b88ba)) (q (w 0x1c9c038804b12b6 0x2c0038517093a 0xddc0df811d16aa 0x1a1423088768097) (w 0xc4c18c802d169a 0x641e28b0f066e 0x2bc24e870309ca 0x2d5402580f10e4e))) (q (w 0x12741bb81bf023a 0x12e00385170016 0x2be22e8b6d0f89 0x1c9c03886770f79) (w 0x146c3e78517093a 0xdd800e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8121024553),(3,69277353590888),(4,8781695141208258961583),(5,544993836007981110),(9,119860593524869),(11,626452974913154862321123926151),(12,66527567872052),(14,119860593524883),(15,702641815212294172),(17,42374132294023941251523539854007967892),(19,92369178271848),(20,3914953240393502581879128329732120),(21,453138648998012049449500778646),(23,6789194545579405975685),(24,455616946817532563767106797622),(25,77075810226505036154028182),(27,1044949476249378952),(30,76471679358095995268432018),(33,42041642864809811335573355605408153733),(35,10846928735012546469897),(37,3712099429261980724477163714879542),(39,734156016010969188),(42,7416352313939464470676),(43,7010591510957722427527),(47,619027450555899340452879679642),(48,544748931877503277483149213717),(49,42040669197730304138056401497850372246),(50,138553096519884),(51,594282856124500900420682752148),(56,36573917221500657011793949),(57,42373037056285046759429840202107453468),(58,36558191947081459149801036396625018920),(64,3911115109377887084550),(65,539803519761609985081052635269),(67,1031427681043259561),(71,139100435251254),(75,122105418783589787358388268),(76,16913317961),(77,4462672379507973858483532415025300),(78,76472675473262179528188057),(84,76168562355878614920658998),(86,4219137386432713052811517934764167),(87,8449433037410119786526),(89,869299743725289634),(93,5131917626676062516850938336239766),(94,455617249491749860888879988760),(95,62265583384414002768642182),(96,8560329707622390735017),(98,10847257502733817937926),(99,77078355881696855818838164),(100,138553096544457),(101,1974336),(106,9335097462319832539309),(108,1139494276125073429),(110,47757034464282431460024389),(111,3914970574576883720658501732843668),(117,7748447747163028619411),(120,76168562351375015293288502),(128,572015431691837458),(138,98966516703367),(149,2129971644691490281201718910293108791146946710),(150,55616823422433217687486599),(155,846777347407716521),(157,2821343744180241810753128682455294829202047109),(159,70125114011573365431787656),(164,7416419872882080030870),(168,626473225859542497703018864788),(169,1080962876816883733),(170,544742584684935975686930333843),(171,139100301541428),(172,477411799755595796),(177,65893467647902862822981767),(178,11207688247),(180,138550545940501),(181,860288145685758111),(182,292768063861006357),(184,55314702688530248192221337),(186,567037293636411775320296013960),(188,3689691126247949672454),(189,33400687217696478787070399260136743057),(190,66800826099900788803485832),(191,7416419880578728534151),(197,819740904289386517),(198,1139548706112372898),(199,42041703689753284469790917725640695956),(200,454899300049461268),(205,7416311777694326096007),(207,123615321679498414978662404),(210,76470535551863839878447251),(215,1040457421158785193),(216,3691421703),(221,55616823417926319323906193),(222,3911115107729693360134),(225,68915560944111235617292316),(227,69823915520285844989608071),(230,224851805773830),(233,8560329680133324923046),(234,58280827363348),(235,75564874335441879613825181),(236,594282856124500891624589729940),(237,7416419872882147139732),(243,1085478024269602969),(245,7416379340485500854417),(247,58337644489923968843964578),(249,10773132750418941878276),(250,10773348923201055662084),(251,2150158270166395629968426663051268),(260,76473302878739515617616004),(261,68915560935102388437680260),(262,1026919682631049348),(268,477432693831991316),(270,10846928735012546469894),(272,42041865968838363126800991596039045268),(279,130305551278212),(283,74357498236005666428092550),(284,1035923583082487942),(286,101167217795220),(289,5111702065833683607646456163385476),(293,7010591510957722378375),(295,4624845006277499011746055524106388),(297,130305551278217),(298,112163609419913),(299,628931575443808688153872769175),(303,7416419880579332563097),(311,9297848146915528572982),(316,539804424943265118615793451143),(320,99516339626118),(323,477437089395572761),(325,819754098428919829),(326,102266259734690),(328,1085469776657326242),(335,833266548525178984),(336,1026930676807204894),(339,98966516727829),(340,1026919681288339477),(343,623994324093810174514053849224),(344,722991138786707769473682939908),(346,8744747577974843482260),(348,8818052631171032424465),(358,9076626847213997645974),(361,55617081717386495296462983),(364,1108018014987870377),(370,8523224525001905586323),(371,1139532215181967388),(373,72544293960483972387577997),(377,14905446628856040955950),(379,418870503634346005),(383,1040457421158686884),(384,7416415369282519769236),(385,869296994543542434),(388,7416419872881945813140),(399,222850970134445956862616584196),(406,1107989974287311011),(407,8523224525002711048342),(409,5131994375935777747448446611333268),(425,5131994375330945893751908688101423),(429,1031430430090764457),(431,855785096552431766),(435,9076653869361651949718),(437,8523301086746266378390),(442,132504641413273),(448,9187347846801680384148),(459,191322204643356),(462,69218419646853597927514260),(463,594266533116877136937743876136),(464,8523251547150365327510),(465,4169441599399706099740),(466,3911173663871168061461),(467,38385535627947892555693497056035217512),(468,990902429678772369),(470,9298023808193998979227),(472,631404735070314397818827227271),(474,1108009767241474203),(475,4169256923773343604753),(478,10847144917140509089798),(479,66497118905473428869152784),(484,5608476766340550918168),(485,1040455772226904233),(486,477431043424034834),(489,851279847053607069),(491,1139514621251829917),(499,8523251547150365376681),(510,10201579544),(516,76171514145718916993065096),(519,76171182117838041390874820),(522,105015844151461),(523,119307280253000),(525,1148522920622260386),(532,1139514621721690274),(533,5152341163862081262357426180636820),(542,887298196832829572),(543,950348591616016516),(544,124804368744580),(556,112163609419908),(557,8560316189677488537801),(565,77075810226509984157679766),(575,77075810226508334890238102),(576,5132068668962635908014202881851551),(577,224307486343244),(579,923326993851793540),(581,932334193106534532),(583,986377388634980484),(584,17531416866987303042596868),(595,8560316189677018218628),(600,108313439240333),(605,1144046262788169902),(622,1121523865061089449),(623,119860794826887),(625,14631461010),(638,3911115107729693646869),(641,76473265944715673285705885),(645,4462531253738995512827883386224788),(663,15436906723),(670,262474420123940274566078980100),(673,7416383839137124458629),(689,130857454854310),(704,4362313753),(712,8781695141205373190313),(738,1040433780048076967),(748,8892375604550803300525),(752,1135039063399170220),(767,1144046262788145326),(775,138554573168781),(782,522466313918402277334697787524),(832,1148555905367113890),(837,222652312633348),(838,224851335888900),(846,876608),(851,10201071640),(853,1139511323186667673),(856,3219749),(858,3285285),(860,3350821),(861,3186983),(864,3285287),(866,3350823),(867,1769972931565568044),(868,1801498678444589074),(874,213862125879372),(876,220459195646028),(878,88520953937948),(879,17046683760),(884,1121500773102297223),(887,3318085),(893,3318087),(895,222658218901580),(898,224307217989731),(912,80273342496875),(915,477432693832384540),(922,4161200147),(927,864771401797632064),(928,138548264091780),(931,1143994578694602878),(933,819735405523927094),(935,684627416702812184),(939,477432693832327196),(952,824258248953725061),(958,810728206269186100),(969,1085494517279432839),(970,869295895300300828),(1001,8523224525002509770911),(1003,1085493417767805061),(1007,27381309533),(1010,1031423831812808851),(1014,454907547728814105),(1018,7084373967159050666048),(1019,3837377668281373466665),(1022,8560316189677018325128),(1024,9150490359409638965264),(1026,74960817064825511073480744),(1043,1134992872366907445),(1054,68915560935102388437680265),(1064,1117012568181407864),(1069,16913408126),(1075,7268841412844082880644),(1076,9150409303414520447096),(1077,35737819299871),(1078,1044962122311065766),(1079,1116972980930379896),(1080,1044962122311065769),(1081,41875671815411940733006092303873573012),(1085,1974398),(1092,626473526762809314453939830934),(1108,139101106733120),(1118,8855473083358559150134),(1119,6936804533563372576901),(1120,114363102273711),(1121,8523332621290379223176),(1122,32989040255001),(1124,1071984270166614182),(1125,4161200181),(1126,56826191963905616159858828),(1127,833231906056503320),(1128,2039872),(1132,119305065267224),(1133,12080578612),(1134,833265447134494760),(1140,833201119059836952),(1141,833265441161150488),(1145,833250051756556328),(1147,621503028255454755554388623508),(1148,1112492474403037332),(1149,5866771765253798805646),(1152,30240126828564),(1153,9076843046387410460807),(1155,846777897163399315),(1156,1121531560635736217),(1163,833250050884157480),(1164,833258850064728118),(1165,8855464059666629992472),(1166,9334881264245931221140),(1167,7010591510958125162646),(1169,1044936279962443912),(1170,8523301086745796616327),(1173,454896551270359060),(1174,65289410566464070132859025),(1175,571992890495352870),(1177,9224412492627606724791),(1178,571992890025443359),(1182,32040223973968167777640452),(1184,9335097462319832735940),(1185,9335097462319832735908),(1188,628931575111713238986182017166),(1189,1062977070778040389),(1190,1062977070778040412),(1192,3837377660034230853670),(1193,74356059178275094828253334),(1196,571992890495377446),(1199,6778749001),(1204,846777897297813668),(1205,9076816013242425368754),(1207,30240126828569),(1208,1121496924677243028),(1209,1044961022798503973),(1210,869298644079460514),(1212,1130506872711053460),(1213,4169419059958408093734),(1214,1080949679992283157),(1215,1121499673590669445),(1216,828761849185280148),(1217,29140413874201),(1218,846776246755033139),(1219,1121499673590669476),(1220,1121500773102297238),(1221,9335097462319832473764),(1223,66499000599473590939918484),(1224,720663361554112654),(1226,9187586561773535666329),(1227,623979815286658158755778363540),(1228,1121531562716209305),(1229,9187334333253817720985),(1230,571992890360979485),(1231,89620802109591),(1233,100066162368566),(1234,1121523316177690759),(1235,86871620378757),(1236,6778593300),(1238,1121531562515046584),(1239,7084401004151521427520),(1241,136904701452472),(1242,7969822193993922060423),(1243,65288783476258500376731781),(1244,65289410679057909577621637),(1245,16912728191),(1246,17047715998),(1247,7969822190145161576581),(1248,1121523316177961144),(1251,58035191665068833410031680),(1252,9408708773487305965734),(1254,1022420481855627428),(1256,1022418282630906004),(1257,9408979012556504359090),(1261,1080989263015518249),(1262,8523224525002509566087),(1263,1144052856099381399),(1265,7010550965916021211281),(1266,5030552625516973389041000359534712),(1268,8449437547608159715461),(1269,9076874545743393079471),(1272,8523251547150365401238),(1273,16644972664),(1274,1080943079768596521),(1275,6789226074074929946774),(1276,6789226074074862788758),(1278,1148524020133961878),(1279,1135039057156775977),(1281,6494006103054195196039),(1286,1080973869852729385),(1287,6936791021115223023769),(1288,138553767559237),(1289,125355601207437),(1293,1144039663100477509),(1295,35737819324447),(1296,8855256909476329431071),(1298,4706053878899433496267874852995204),(1300,6789226077374068719749),(1301,8855464075059792781364),(1302,9372026978707803414633),(1303,8855464076159304409142),(1304,1080989268317249641),(1305,1135039055613730917),(1306,1135039062794510441),(1307,1080990362527146085),(1308,1135032463845695593),(1310,876594),(1311,846777897163571333),(1315,70124486763719268796407943),(1318,1220676),(1321,16913072231),(1322,617050326775963684),(1326,70124486763723117422649479),(1328,62871559003799854209179781),(1331,292763115857453076),(1334,1085493417768157337),(1335,69827176046639),(1337,614076294861681134167680811156),(1339,140203907670245),(1343,58830852235300),(1349,106115557138460),(1350,1139516820879220884),(1354,468429892825489444),(1357,3689673084911405285380),(1360,328785314934104084),(1361,74357461157846294518423702),(1366,69826370846779),(1371,75264044833085625088704680),(1372,65288783476248604302254213),(1373,103366442524835),(1375,1044953874766045317),(1376,1139548160517439645),(1379,74355948497810652570968233),(1382,66194592298161547586437254),(1383,65289410679069454651039877),(1385,9076843046387410083975),(1387,8855464068462723014696),(1391,7969822189595405721735),(1393,9076843046387611410567),(1396,2292174759936765252209811279691812),(1399,8855193826645483528232),(1401,1062977070912282788),(1402,1121526065091354820),(1404,468430992873955364),(1405,56631627423780),(1406,1035925232349929606),(1407,57430765657760714324099207),(1410,8449455562006669271173),(1411,7637807826662960914582),(1413,120960775880785),(1414,990910679170490528),(1415,35737685082141),(1418,544758906216522944908151144581),(1419,7969822189595405762708),(1420,292768063391268881),(1421,118761215754333),(1422,9335137996365948010660),(1423,69826370846775),(1425,292768063861006353),(1426,508942496181755921),(1427,67076786413621),(1428,32989040254996),(1430,459406745618399236),(1432,571992890830938160),(1433,69823350890546),(1434,69823350890549),(1435,1135039063399170237),(1436,9187586561223779877033),(1437,4169459613797343305769),(1440,1810452),(1441,70126220762165797121491079),(1442,1121522214787014809),(1445,65289410679070554162667655),(1446,8523224525002509721750),(1450,7416419872882147139734),(1451,810740302977540228),(1452,4685950418068061929516),(1453,1031424932129874068),(1454,8449455565305607004329),(1455,8523251547150365376678),(1460,71335183677961894102401192),(1462,127008962437289),(1465,1080990362527146057),(1466,1121532109115932726),(1467,6789194545579406041221),(1469,30829305680793252013326340),(1471,6826056499731393740854),(1472,74357276694911356073320595),(1473,609138438975003848568770707606),(1474,57128534157826009028919432),(1475,57128534157826009028796549),(1476,74356059178275094828277929),(1479,3911115109375538151428),(1481,1220700),(1482,8560118009301034123397),(1486,4464598510127704154165),(1487,824258248953766021),(1488,70124486754712069675851909),(1490,454896551270432813),(1491,846777347407683748),(1492,8449433044008532385925),(1493,35736074264596),(1498,1071983720276615337),(1506,463904850171043881),(1507,56629010030633),(1508,6174449689),(1513,65288783476248604704972947),(1514,12012994615),(1519,1319612968828518444),(1520,846777897163456563),(1521,1112492474403037348),(1522,33537319477268),(1525,71335072983974559677186180),(1526,162179173105668),(1527,103908211408944),(1528,454896551270432809),(1529,571992890495336480),(1530,55530236583961),(1544,14905541226988472623148),(1545,1613844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30445ac8a6f085d 0xb449e80fb8322 0x2c3c19b8613062e 0x37433b87bd078a) (w 0x1bfc02587270f9e 0x146c00c84e5093a 0x12e00580070a2e 0x12c00c84fd09d5)) (q (w 0x37600385170016 0x13ac07e82e700c1 0x4745aa80dd01e2 0x1c28d8019037e) (w 0x1f02030c04b06ee 0x1b740ed82a1015e 0x18427580ed01fa 0x1c28d80190096))) (q (q (w 0x6a41db404b86ee 0x79c1d488490eba 0x110c00c8071107e 0x12c28d87bb037e) (w 0x145c24e87270a0a 0xc2030c0070016 0x2a018c1bf079a 0x13ac00c80f30202)) (q (w 0x1c426808f00c2 0xe9442140af8096 0x4fc42085a10896 0x20fc5bf839d00aa) (w 0x3b40798031015e 0x2134047806109d6 0x6402587bb037e 0x110c00385170a36)))) (q (q (q (w 0x3ec22840318016 0xcdc3098317005a 0x6403883c5161e 0x1b5437586ff09ca) (w 0x12e0038517093a 0x64002828703a9 0x12c353806189ca 0x1c28b849d0e4e)) (q (w 0xe9a038c0310016 0xdac090874f0112 0xf343bf84610f06 0x110c28b8081008a) (w 0x1e3406c80f30016 0x1c45e4876f09d6 0x64003851b0062 0x17945da8782811f))) (q (q (w 0x127c15486030bc6 0x23c057c44b092e 0x2c19584eb01b2 0x1c45e4878d000e) (w 0xae2047c0310032 0x11d42b187510986 0x4843a780890276 0x3762d0822b0ee6)) (q (w 0x10740b583d702a1 0x3c6310862706d2 0x8ac2d080dd10e2 0x1dfc23087830c6a) (w 0x145c0408045079a 0x3b43b9800b0886 0x3643b781b901e6 0x1e3419582a70a26))))) (q (q (q (q (w 0x1404788e909d6 0x146c01880711792 0x3640578019000e 0x1c45e4878d09d6) (w 0x2c00380190656 0x1845e440718062 0x6401880710ef2 0x19dc40640318016)) (q (w 0x1274025872680c3 0x2042025c0070a2e 0x142c0af8075079a 0x3f43cb8513034a) (w 0x12c27580ed01e6 0x6fc08e881f00c2 0x1f54013880b0f6e 0x146c28b800b0062))) (q (q (w 0x2e00c8007000a 0x2e92013c1c900a9 0x1f7c30b8705173a 0xafc32d84030d8e) (w 0xd3c1a686bd0d8a 0x1418a845d018a 0x1c00c800b0362 0x185c2aa84628063)) (q (w 0xd34361865b0df6 0xc4025c0c5069e 0x1400383150362 0x12a018c00b0032) (w 0xc540028517037a 0x3cc0d884e7000e 0x64005803109d6 0x224c1f683e6800f)))) (q (q (q (w 0x16ec2df845d0cbe 0x205c190829f0017 0x1a7200cc005000e 0x16ec2df865f07f2) (w 0xcbc4494031800e 0x87439085590242 0x1b2424886c10042 0x16f42dd827504ee)) (q (w 0x86422882f102e 0x69c3d3810f1451 0x36c0778721025e 0x221c5b688928097) (w 0x40f98a7f08c2 0x9c436480210d6a 0x2162010c845102e 0x8445386770096))) (q (q (w 0x1f1c02b825f0f0a 0x185c32f851b07da 0x205c2de85bb0b7e 0x6443c829f000a) (w 0x1c4178031108a 0x8ac2ac88928033 0x862de85bb041e 0x2db444384470a75)) (q (w 0x16f42dc845d1126 0xc60028007102e 0x644558667114d 0x42c1844019800e) (w 0x22ac00588788097 0x1e9c0e4866703b6 0x3b407c80fd0f0a 0x21140028817114e)))))) (q (q (q (q (q (w 0x16fc30b8313062a 0x2e00380190b7a 0x185c18a80311089 0x1c00c85bd0b7e) (w 0x146c33388aa8063 0x2fb2030c25f0f8e 0x11840988047004a 0xfb45af88930ab2)) (q (w 0x1e1433388ab0cbe 0x16ec13a85bf00c2 0x205c42280210b7a 0x229c18c800b09da) (w 0x185c1898315000a 0x21e400c85bd0b7e 0xe5a005c0070062 0x940d3819f0e2e))) (q (q (w 0x2f240188131025e 0x245c3c280f909da 0x2114005837310b2 0x205c2de8617062a) (w 0x1c2df8019000a 0x1e08e8b16800b 0x1ffa005c32110e5 0x660ee87d912e2)) (q (w 0x26041e9816b158d 0x86190862f0682 0x96091812110dd 0x7e447c816b06cd) (w 0x944fb83d3068e 0x1582018ca290042 0x13bc31d40478b3e 0x3d43c540618b5e)))) (q (q (q (w 0xc446d40718f5a 0xc600280190372 0xc43dc891d0f9d 0x944fc84288063) (w 0x3b41a088b500e2 0x3d400f40758642 0x266c4c480bd0242 0x5ac0fe805700ea)) (q (w 0x3b419089810686 0x1d633887ce803f 0x6446d801f0f9a 0x1428d803101da) (w 0x18cc011401f81da 0x22e2011c321116e 0x247401180318cd6 0x20e433188368103))) (q (q (w 0x1400c8081106a 0x23e22184748103 0xd8413082a50835 0x31c45a40af8c66) (w 0x3b400288b7017b 0x18ac0738746818b 0x8ac1d7852f0cd6 0x2c1f589890dd2)) (q (w 0xd043178b5b132e 0x25c40fe83211302 0x109c07680c50ce2 0x31e00288da818b) (w 0x3b400f8081018a 0x20648e88b4803f 0x1d02062cb9f10d1 0x36608f81190ce2))))) (q (q (q (q (w 0x88c1b0841f1171 0x8c317834107a6 0x36e1908005123a 0x14bc31580e7087d) (w 0xd840f7873e81bb 0xc84091816b0242 0x40654688b481f7 0x2182093c0ed10be)) (q (w 0xc841a0891d07b6 0x4645468740829f 0x10aa0a8c7f5023e 0x676190898112a6) (w 0x5464b881fd02a1 0xf2407a8a8b0f39 0xd040a7819d02a2 0xd2419081270c5e))) (q (q (w 0x49e32b80ed0032 0x54641a867b1049 0x88c0144127824e 0x27f44e480f510d2) (w 0x8c42f87ad00e2 0xc840768349116e 0xf6c03988628053 0x1fd43bd407382ce)) (q (w 0x218c3ce846b01ea 0x6965c48974833f 0x26040fe8073033e 0xa431789710682) (w 0x49c0a880ed0642 0x140768019003e 0xa60028080803f 0x6e4012812b00ad)))) (q (q (q (w 0x1ffc190851b0f9a 0xf4c09b40578452 0x15a039c41d02d6 0x41c087886f000a) (w 0x18a014c0050052 0x9445a83411302 0x15e3b887ff0642 0x15c031c51b0f99)) (q (w 0x2e145f14057800a 0x5ac031408183f2 0x92c11483650102 0x434082886f00f6) (w 0x143ff8321018a 0x30442e686048103 0x49e37f85e50866 0x256284809502ed))) (q (q (w 0x223404a8517024d 0x1d9c22e887f0b56 0xb6c14882fb115e 0x1f4c5d08b771132) (w 0xeec21483d50446 0x1ffc1908025147e 0x22d4040878b034e 0x247c02f4095800a)) (q (w 0x7e4071816b1112 0x2ec51f8ba70222 0x2043ff8321012a 0x18c00287ad116a) (w 0x1400f802900ae 0xa60fc833e803f 0xd8420f841b07a6 0x41c087886f0452))))))) (q (q (q (q (q (q (w 0x18cc3ff83210046 0x8e002801f116e 0xca02bc0050189 0x1ffc19080571302) (w 0xec44374057800a 0x15c086810510d2 0x2f202bc321000a 0x10a445a4081800a)) (q (w 0x28fc04ac0050ffe 0x269c21083610446 0x18cc19080e10222 0x7e404a833e8177) (w 0x20405d8033059a 0x22dc319802300ae 0xc8400287ff003e 0xb3408c826e803f))) (q (q (w 0x644b883d303fa 0xd2408586ab141e 0x26f2011c62f0642 0x1400c891d0042) (w 0xb4c09240218cae 0x88c1b08073058e 0x15e317832107a6 0x41c1f1833d1006)) (q (w 0x18ac111818c8103 0x11043a0843f06c2 0x1dba04ac12302d6 0x146c03a40bb8a36) (w 0x261c55d81f9012a 0x84083810f0102 0x7c011862f0642 0x11044b54021800a)))) (q (q (q (w 0x41c08784250c3a 0x77c114819d00e6 0x844c482cd06ca 0x18bc21383210cae) (w 0x6406d4021803e 0xcf402b4073800a 0x88c3404057820e 0x110421f83610c56)) (q (w 0x1d6091816b0e8e 0x20657c80611105 0x149c29f80611435 0x20444e859f0ac2) (w 0x1ba4114841b1122 0x7940fc8075024a 0xc8402b8987010e 0x1d608781070c5e))) (q (q (w 0x201c4cf84210659 0x11aa03ac62f00ea 0xf4c3a3898703f2 0xb341b281df0452) (w 0x1cc083810f00ea 0xc8400280230042 0x265a010c01f0c5e 0x8419084270ce2)) (q (w 0x23dc06e4023803e 0xd84039c2230456 0xd040fe80230dd2 0x18bc1908b5b12e2) (w 0x19c40324023803e 0x20624784870916 0x2f6070811f021a 0x3161ac8b8702d5))))) (q (q (q (q (w 0x294a06dc6791161 0x10a406ec89b00c2 0x3141b082230456 0x2f4088897f134e) (w 0x18bc190802301c2 0x442011c021003e 0xa2411e832d04ae 0x8c00d80110506)) (q (w 0x8400f862f084e 0x41404040118cae 0x18bc06e4023821a 0x394444862a8103) (w 0x21c08881f90a5e 0x204214897f130e 0x77c114819d0046 0x4419782cd06ca))) (q (q (w 0x7c31783210cae 0x19c400540118042 0x2d6c31780730c5e 0x25c40fe83210682) (w 0x227457c88828017 0x2244134859f0b5e 0x1441d5841b082a 0x79400586e90452)) (q (w 0x2d6c4b883411302 0x2e19080050032 0x43409c80af0e8d 0x6619e80e10642) (w 0x6408880c50249 0x7e420d401981c2 0x644bf89870e8e 0x384317832106c2)))) (q (q (q (w 0x8e03088808033 0x88c028c4290061 0x44213800b0032 0x1d0200cc01f0042) (w 0x1d1c220843f13a6 0x384190801912fe 0x7c01080110016 0x47c0884019884e)) (q (w 0xfaa039c0e1001a 0xa244038abb0cc6 0x2c039801904fa 0x44010801f084e) (w 0xd0421489968033 0xd940ef80508103 0x146190862f059a 0xcc1468b810e8d))) (q (q (w 0x261c04381f90a5e 0x8a4040805112fe 0x2624166836503be 0x840088019065e) (w 0xc84213801f0c5e 0x6628d88b68023 0x41c43782291392 0xc8401287cd0202)) (q (w 0x7e00283db117e 0x2ca010c32101bd 0xd7c5f1803383f2 0x41c437822906ca) (w 0xf6c45f801f0042 0xc8400287ff10be 0x8628d87bc803f 0x492028c73f0246)))))) (q (q (q (q (q (w 0x14405986e9012a 0x1d40fc862f0642 0x41c0858057130e 0x1e543f04051821e) (w 0x261c019873e80af 0xb341b283d30452 0x43c02b80511312 0x7c317814f020e)) (q (w 0x7e008832102ce 0x21bc086803d1169 0x217c08080e100e6 0x2cc48f4033800a) (w 0x21ba01ec3d912ea 0xa3411483b901c6 0x2cc30c891f06be 0x28fc5d381f912a6))) (q (q (w 0x217c0808033007a 0xce19080050ffe 0x26040fe80fb0041 0xc844b8800b0682) (w 0x88c4d7400b8c5e 0x4444bf80c506c2 0x271c0708073024a 0xcc31783210016)) (q (w 0x25d40598ac68017 0x18bc19083811302 0xf619081a48043 0xf44bf86730e81) (w 0x2c01080e100e6 0x2aea005c0330c5e 0x2c3f0832d0872 0xa32005c0330c5e)))) (q (q (q (w 0x7e429780e512d6 0x25fc4c380870e7e 0x26241978081135e 0xd9411481df059a) (w 0x8619080330c5e 0xf44a981f9130d 0x2c1b281df0042 0x4400f80330c5e)) (q (w 0x167c438400b8642 0x2e00580c68023 0xb1c40280e106bd 0x16ac5d0826304ce) (w 0x88c0ff8b5b0476 0x223443f80870852 0x262a00fc7ff116a 0xdb441a402183f6))) (q (q (w 0x2e002800b06f2 0xce08b811b10dd 0xf626d830513c9 0x23640df8acf0065) (w 0x63a028c87f0f16 0x21fc2238675149a 0x140a02bc3e3000a 0x2c417d80d305d6)) (q (w 0x41c437803d13ca 0x200426d89f3031e 0x1e2c0d5876700ae 0x8ec1f1809d117e) (w 0x1445a85310ffe 0x135c055403d8332 0x89c06b80d1005e 0x10a41f080b505f6))))) (q (q (q (q (w 0x1460288148805f 0x1e2c4d4805790fe 0xf43d6816f034e 0x1c9a01ec505000a) (w 0x3b427685170896 0x199c45b89f3031e 0x22d40b383e30372 0x117444c40738a0a)) (q (w 0x1ffc017c02f00eb 0xbd43b3808b10fe 0x10ca040c8af037e 0xeec040808b87f2) (w 0x22c0b984ec8103 0x7f4019408b85ea 0x26a204ac1bb068e 0x22c3b3809501da))) (q (q (w 0x1eb443f84470102 0x19d433388b7115e 0x11940284081800a 0x14600281290102) (w 0x144038812f0f15 0x1445a803d00e6 0x1460b08acc807b 0xf6002803d1095)) (q (w 0x22da02bc12900ad 0x22da039c66707f2 0x257c02b40818cce 0x9e44374095800a) (w 0x25204ec105021a 0x1c42754095807a 0x27cc5c9818e8157 0x2ac28983e30372)))) (q (q (q (w 0x1445a803d012a 0xf8c038812e807b 0x146c04040958f16 0x143e68005015f) (w 0xf6002803d116a 0xf4059c67710bd 0xf60058005116a 0x4b40a1808510dd)) (q (w 0x19dc599885e817b 0x199c18988b7018b 0x1d9a068c3e3067e 0x15c0df87ff005e) (w 0x110c021854a805f 0xbc06181a90116 0x6fc05e8033010a 0xd1c3f280d10f5a))) (q (q (w 0x7fc33a88af13a2 0x140318005111a 0x18c22e80568087 0x21bc03d81c71132) (w 0x22d40ff8043021a 0x10e002888d0fca 0x22e2ea85a50a8d 0xbc0d482f50865)) (q (w 0x6fc05e8033010a 0xfe43f280d10f5a 0x22c45783470776 0x18c44681ff13a2) (w 0x1445a80431726 0x1445a884b0102 0xbe00288b50166 0x10e04a8be10699)))))))) (q (q (q (q (q (q (q (w 0x10c1fc83f70a39 0x142428386d90e3a 0x1e2c3d681a70156 0x212c068802f0166) (w 0x1445a888d03fe 0x10e4c5828c805f 0xbe005803d005d 0x2d0a01ec0af0f99)) (q (w 0x2734021408b8b42 0x9ac162842916ba 0x2442d5804384ce 0x1c45d5409583fe) (w 0xf741f1885f0f5a 0x45c3a540af8f16 0x26542cf80988187 0x284452683430c3e))) (q (q (w 0x34627985311102 0x90a06bc0991101 0x29344de81bf025a 0x19ac06881fd1422) (w 0x346298802f09e6 0x376042807b0e81 0x152406fc22f0a8d 0x266430d840881c7)) (q (w 0x223c3f280dd0b52 0xd0a068c02f01a2 0x13d404885af0ffa 0x129a06ec9090c3e) (w 0x186c20480dd03fa 0x16bc484809109ea 0xbc338802f01a2 0x376338802e81a3)))) (q (q (q (w 0x10e0ff89230085 0xd0c1898b3311a1 0x3b44d4888081f7 0xbc005884d01f6) (w 0x3ee0178031111e 0x145c24185cb0a81 0x13b4223845f039a 0x1e34458866b1172)) (q (w 0x794068802f088e 0x13459640fb81f6 0x2202080c351009b 0xbc33c888f01f6) (w 0x47e07a84ec81f7 0x3ea093c62d1671 0x94c2a340dd81ba 0x16a429680c10812))) (q (q (w 0xfc11740fb83fe 0x35a095c5490a8e 0xbc06e867101f6 0xbc338884c81af) (w 0x145c57440dd8016 0x234407dc3f9155a 0x17943d783d3056e 0xd0c1a081e51162)) (q (w 0x14a407680f5047a 0x1f3c0bd8768825b 0x69c0d588030f5e 0x2f8c1a1812f0332) (w 0xd4209bc51b0c3e 0x4dc0f280fb0436 0x21842f2852907f2 0x187c33c812d1162))))) (q (q (q (q (w 0x22e4338867b00c2 0x37444786710cd6 0x26cc338878d1136 0x34601780d701a2) (w 0xa32045c07f0115 0xd041a3832303f2 0x2cda07dc3d301bb 0x2f8c2a4854708a6)) (q (w 0x16bc03086790c36 0xbc06b806183fe 0xbe017867101a2 0x72068c1170ef9) (w 0x20da06bc50d0a22 0xbc41a8671005e 0x144f9402f800a 0x2b02096c02f070a))) (q (q (w 0x19e1a2862500ce 0x7e442884d1014d 0x61c033815f0072 0x149427680ed0306) (w 0x1eb439381b9092a 0x21fc27b8447023e 0x141445a80af0a2e 0x223428d87cd025a)) (q (w 0xe1411d88f30f16 0x2a5209bc005005e 0x1414076806703ca 0x1c9c0dc84ed092a) (w 0x22d4446811f0f5a 0x13940fb411f800a 0x119408f844b089e 0x1f3445a80af026e)))) (q (q (q (w 0xdf442f85170a36 0x4b411d88f30f16 0xbc1c28005111a 0x7f40518066823f) (w 0x60c022815b10de 0x6e407681cd030e 0x120c27580458a26 0x2bc273888d0896)) (q (w 0x4b408f80ab116a 0x1e2c28d87cd0a2e 0xbc1c2823b11e6 0x199c45a40af800a) (w 0xe1400280af116e 0xf3427640af805e 0x1ae0358132823f 0xf8c096cbd50689))) (q (q (w 0x7fc00280ed00e2 0x13ec39a811e826f 0x1445a8137023f 0x14b40958344826f) (w 0xf8c44c83130b2e 0x7fc055845d069a 0x1445a813708ca 0x1ce00288b500e6)) (q (w 0x9940c382fb0961 0x21bc40281b9044a 0x146c14684550f9a 0xc9445b898b0a92) (w 0xd1433386270646 0x3b403883e30a26 0x16ac0ff87ff0476 0x13ec0b38218826f)))))) (q (q (q (q (q (w 0x4e45d587ac8273 0x1cc43f81370f16 0x4dc2758005116a 0x14039887f116a) (w 0xe1442f884b015e 0xbc479800b06fa 0x2e063823b000a 0x21ba017c1ab00d5)) (q (w 0x2e54437406b820a 0x2d34183832914ba 0x8ac3ff811d02e2 0x2be00288b480e7) (w 0x31e22e81271135 0x31c440825f1379 0x22e459a884d09e6 0x49e59a884c818f))) (q (q (w 0x8a063c0c70015 0x1e34317800b17ea 0x8e057866b018e 0x49a063ca1109d9) (w 0x19ac45c800b0046 0xde40934023815e 0x19ac00588b90046 0x1eaa011c88f015e)) (q (w 0x3b40a9839f0392 0x50e0ad886e8273 0x51c05e851f02a9 0x3e43c581b90ffe) (w 0x8ac02340bd81da 0x13b2023c62f0a5a 0x53e5c78149805a 0x26b444080470131)))) (q (q (q (w 0x2c093862f06f2 0x8c057866b1172 0x3f401387ac8047 0x46c061404781da) (w 0x136026834e815f 0x30e09081230e81 0x8c00288d11169 0x48620e83688047)) (q (w 0x13b407e80bd0f59 0x18c0028447023a 0x8c0058667116e 0x143c5800510fe) (w 0x48e59a800a817b 0x199c45b867710be 0x2f442580050046 0x2db403a40bd800a))) (q (q (w 0x546002887f000a 0xc5400280c50045 0x22340a8884b0016 0x8c0408005017a) (w 0x97c03140bd800a 0x2cd442540c5800a 0x1433b885f018a 0x2a6a062c0230016)) (q (w 0x1d9a0a4c3350292 0x54616d82f514c2 0x135409d850f0105 0xb6c17a81510ece) (w 0x31404040838ffe 0x1e2c05e80050046 0x48c48c40bd800a 0x233c33388b7000a))))) (q (q (q (q (w 0x8c3c580bd0476 0x263c00940bd800a 0x2cc426684d30776 0xcc28980830a4a) (w 0x3b407e80470f5a 0x2142023c1bf0122 0x2eac39340838136 0x3e427684eb0896)) (q (w 0x145c00580bd0166 0x140118667116e 0xc64284814e8137 0xf1458780ab066e) (w 0x2ae07c812902ce 0x316276875709d5 0x2f405980f90156 0x199c45b85170016))) (q (q (w 0x10da055c0050046 0x69c35c83370562 0x12743ab8483078a 0x2ac00084ed09d6) (w 0x22dc45785170136 0x3e411d86670cea 0x2f400280230166 0xfbc04b400b8016)) (q (w 0x79422182fe812f 0x8c338800a8137 0x17ec25f89488047 0x8e407083648157) (w 0x25bc11f81308167 0x2f607c8315069e 0x61a091ca1312f1 0x15242a280390ca2)))) (q (q (q (w 0x152201cc4550212 0x152209dc5450412 0x15820a7c455040e 0x2c743f5405980b2) (w 0x7740f187d50b06 0x276c56b41518ace 0x586506881082ab 0x5be3cb85890f55)) (q (w 0x5c6491830304d1 0x5ce41085891165 0x13e3ea8589009d 0x5de3f380911245) (w 0x1e220bdc5f90ab9 0x20220c6c7750b12 0x225a0cec8330b12 0xbfa0cfc8150b12))) (q (q (w 0x4ea0d2c4550402 0x141422186550c42 0x3b408484eb09da 0x6ce1658008835b) (w 0x6ee28286511299 0x27c42884cf13c9 0x60c0c3815f02b6 0x8ec0a887fa838b)) (q (w 0x2c9c41741518b12 0x222c2b88884839b 0x13b404d890083bb 0xa342e2817a8137) (w 0x114c4a0417b8c62 0x1dec475809483bf 0x22a20f3c80d0fc2 0x19c442f80050af6))))))) (q (q (q (q (q (q (w 0x3cc02641e98cee 0x7be18a809b01fe 0x215c0f78b6d1075 0x161c2c4880d0ae2) (w 0x19d442f800510ba 0x19dc41281e910aa 0x162445441e98ce2 0x19c433b885f000a)) (q (w 0x7c6189804c83df 0x3bc07b81f3868a 0x21c41d84ed01da 0x3042a384430ca6) (w 0x215c0ff81e70a5a 0x161c2b8885510a6 0x203433a885d0af6 0x142b381e903de))) (q (q (w 0x306338867710be 0x156a0f3c6351705 0x75c14641e98be6 0x191c287865483af) (w 0x61c58a8b5683df 0xf140d3843683ef 0x826107855883f3 0x4d2109c16b0741)) (q (w 0x13aa10cc0690356 0x5ac0eb421b8746 0x108a0ebc6550bba 0xda210ec0a704fe) (w 0x8444ac42098412 0x482108c68b05e6 0xc5458741218462 0x88e28b80c4843f)))) (q (q (q (w 0x2da2112c5f90011 0x12e2114c65307ca 0x114c28a84d5013e 0x19c4040422f8bb6) (w 0xbc40b3821a8473 0x24aa0b3c57f0182 0x228c0b387ad078a 0x20d433a88af103a)) (q (w 0x140a0b3c6710182 0x86e31a816b1546 0x61c0c2815b0225 0x44e4c58205055a) (w 0x27ac0f283131305 0x11540eb85490012 0x84c5b480250c9e 0x2f442586350226))) (q (q (w 0x1ffc213878b072a 0x59c44685950a5a 0x6e428983bb10fe 0x207406083c50f5a) (w 0x1492004c671106a 0x156c2b082310976 0x304c09d42058c6a 0x6e40048039047f)) (q (w 0x3041dd83c50f5a 0x22342ca852d106a 0x26338887f02ce 0xc3a089c3e50225) (w 0x84c0128a610366 0x1d9c28984db0226 0x6640d381ab0f5a 0xe5405e84371096))))) (q (q (q (q (w 0xbc43ff84270f16 0x20d440e80c1115e 0x22342ca852d0cea 0x24338887f02ce) (w 0x165429682048013 0x6ce28980bd837e 0x6cc1c889b9047d 0x6ce0df85950a5a)) (q (w 0x2d0405e821f1095 0x2420b81b30f5a 0x30411c8657084e 0x59c4468675106a) (w 0x8e4031867110fe 0x7e411140098ce2 0x30417888a30f16 0x19c4457881d106a))) (q (q (w 0x82205ec2390cea 0x189c29381d7083a 0x59e289861b0c42 0x6ce06083c50445) (w 0x13ac2828b0b1675 0x105c28d87cd037e 0x22642ba85e5017a 0x22bc11c881d0012)) (q (w 0x2606086750ce2 0x56c0cd8b1510dd 0x60c4258063023a 0x3b459a81c90776) (w 0x3f43d680f90f16 0x2344c584b0817b 0x7de0c3814503ee 0x8e443f80bd0181)))) (q (q (q (w 0x1eb407c851311b2 0x19c441a800901fa 0x133408e8082817b 0x146c29287cd09a6) (w 0x1e2c0e480ed0ffe 0x20e07e87ad01f2 0x20c0fccb311095 0x21fc40e82f1017a)) (q (w 0x30433a88af0472 0x1eb407c851311b2 0x19c441a800901fa 0x20e31a81208013) (w 0x29415680a117d5 0x3a428084e2814b 0x20d445181b2817b 0xee2074c6710472))) (q (q (w 0x4861938933017a 0x30420d9c2f1085d 0x111437f81b314ce 0x8e4074851709da) (w 0x2406088351146 0x19d433888af103a 0x284481886e81d3 0x2b0431086250436)) (q (w 0x56c31a85130ffe 0x16d40ec8063023a 0x7240c1818708ca 0x144c1dd80f90f16) (w 0x28607e87ad01da 0x176c20e8b0710a1 0x144c3ff865503ae 0xa3432780a4840b)))))) (q (q (q (q (q (w 0x81429686250106 0x61c3ff811d02be 0x81628981c90306 0x28429683b500c6) (w 0x60c05e84650c6a 0xeec07c878b0392 0x3f43d680ed0a26 0x82622f82108143)) (q (w 0x82442580a100e9 0x2406088a30472 0x3cc07f8675103a 0x286338883501d2) (w 0x2234104c4470fed 0x846457881d0b16 0x60c108815d0409 0x8160e4851308ca))) (q (q (w 0x3c40cb82d70ac9 0xf941eb816b0462 0x1ffc31a811d040a 0x1eb40e4851301da) (w 0x1f3407c878b01fa 0xbc405081f90a36 0x20740048675115e 0x20d407480c10472)) (q (w 0xc845d440f18ce2 0x7e61b6832e832f 0x291a057c11d015d 0xe0c025420586ee) (w 0x8460e783a88097 0x7a210dc37704bd 0xdf40ba41e98b32 0x14600a805082eb)))) (q (q (q (w 0x18204ac3830129 0x8f407d40618ce2 0x37655d80dc81f7 0x15a00fc36d003d) (w 0x17dc05540578706 0x87e11e842a8157 0x63a111c56f12a1 0x123404e418f87c6)) (q (w 0x6de0db81c4813b 0x5e209ec13d027d 0xe14030413f8092 0x276085809c80c3) (w 0x23e20bcc3d703ad 0x2ca0e2c3e30216 0x2adc088827b002a 0x18bc1b8897f0682))) (q (q (w 0x2eac06240158642 0x30445b85170167 0x1e2c33386711146 0x19d445741118ce2) (w 0x8e644c857303af 0x15f444c8073115d 0x1ce1bb85670ada 0x8e429680210425)) (q (w 0x86c43f8073111a 0x4443ff8377023a 0x228c074800b0ace 0x2cd445b40738ce2) (w 0x20d4039884b0182 0x1f32039c6670ce2 0x199c33880730032 0x1ce550881c8033))))) (q (q (q (q (w 0x21bc01280790159 0x88408384db021e 0x69c0d587ad0ece 0x146c3e6812f0332) (w 0x22dc00c80c1084e 0x14c4338878b1096 0x10a40fe89cc80f3 0x1f343e983cb004a)) (q (w 0x15a444c81f90a36 0x228c03c800b06da 0x212c19088b70ffe 0x19c433a88af0032) (w 0x2b64d4887e80f3 0x48203cc67100f2 0x10a40b5828d0c92 0xc84296808301aa))) (q (q (w 0x278c01540838b2a 0x11bc2a5402b82d6 0xac10185dd01aa 0x22642f2857502ce) (w 0x14941f187ff0106 0x92015c51309b6 0x1d9c1f1802b160a 0x6640d381ab0f5a)) (q (w 0x146c3e6812f0642 0x304232801f103a 0x22bc42588b70032 0x1e4446878b0cea) (w 0x1f4c44c401f8ce2 0xdb404385730852 0x146c3e680730016 0xc8445b87ff1146)))) (q (q (q (w 0x19d445780191096 0x21fc03c888d0f16 0x652012c671003e 0x57c2408179016a) (w 0x134426b88510c8e 0x1eb43b385130a4a 0x6840d381ab0f9a 0x7c27b80250332)) (q (w 0x1ffc3c58079111a 0x19c442580190182 0x26fc5a5806a803f 0xdbc08e81bf000e) (w 0x22dc00c806309e2 0x1e00f86711096 0x16d444c823503cd 0x9643f853115f6))) (q (q (w 0x2234101816b15fd 0x21bc2ff8017004a 0x28fc0f28105013a 0x27dc214833f0682) (w 0x146c3e6811d037e 0x19d400f836f000e 0x643ff884b0642 0x75a003c671116e)) (q (w 0x228c05940178ce2 0x22dc28b80c10f16 0x50c0c1401f8ce2 0x144c1f18b150336) (w 0x960df84f10216 0x21bc058817d0421 0x24b426d8105021a 0xae0df84f1011a))))))))) (q (q (q (q (q (q (q (q (w 0x7bc26984cd0025 0x940ec85250066 0x6fc278810b0a26 0x1ac5f287ac80d7) (w 0x1f3421a842f0776 0x6440e82f10a36 0x14c400f800707f2 0x22dc06080170c02)) (q (w 0x15c01e406b8ce2 0x19c400c806b007b 0x4a02bc01f08ca 0xcc0af80a3161a) (w 0xf8c01281870306 0x6fc278810b0a26 0xac5918766804b 0x14b42ca814f0066))) (q (q (w 0x207445782f11132 0x22341fc8bc70f5a 0x9440e851b0f9a 0x25433a851b0f9a) (w 0x1ffc00f8057111a 0x22dc06080070032 0x250c12a401f8ce2 0x14b40ff81af0086)) (q (w 0x8540de84ec8057 0x228c28b873506a2 0x21fc060800707f2 0x15e33888b7003e) (w 0x6bc221811f09d1 0x207400585731132 0x5c056888d00ae 0x1c1fc80191146)))) (q (q (q (w 0x7c43f88b70182 0x2262003c6670ce2 0x15f42b9888d0056 0x64a00bc4650ace) (w 0x6ac099401982be 0x17423a401f80d2 0x8c42fc85648057 0x18cc2968121051a)) (q (w 0x3f441440578836 0x3f43d2406b8f42 0x16141044073905a 0x20d440e80090142) (w 0x1e6338888d0ce2 0x7640c381231581 0x21e33a83e30a26 0x1e2c3b3801f0181))) (q (q (w 0x3b404381c90396 0x1e4338881d000e 0xc8408e824e810f 0xfe40b6408d86de) (w 0x18c0df808c813b 0x1e4076809d1096 0x1c04380710f5a 0x19c440e82f1116e)) (q (w 0x19d445786670182 0x27442540798ce2 0x2362688850810f 0x4741a089f70851) (w 0x21c3ff836f0642 0x240788074810f 0x230442840098ce2 0x7c3b3822f036e))))) (q (q (q (q (w 0x574437828d09be 0x6e40c1815f02b6 0x2761f185130ffe 0x21fc037858b0499) (w 0x81c28d87cd013a 0xf8c53981e50406 0x1c076878b00e2 0xbc433388b700f2)) (q (w 0x22bc40e867710be 0x27600486710cea 0x4b2050c5dd0149 0x712051c0ed040e) (w 0x16e02d85650282 0x149406784ab014d 0x58c16a805b028a 0xcc43780b90466))) (q (q (w 0x14b4050828d0146 0x57c0c380790ffe 0x7240c1815d02b6 0x9428980ed07c6) (w 0x212c1fc851b0f9a 0x217c004809d0d56 0x199c45b80070cee 0x9443f80750ce2)) (q (w 0x199c45b851b0f9a 0x9604e80090ce2 0x22dc07681bf010d 0x19dc42f82f10cce) (w 0x2433a88af103a 0x19c401287ad013a 0x199c45b8063000e 0x3dc08040098ce2)))) (q (q (q (w 0x24744be40258e6a 0xce07688490f12 0x16e3c180f50f49 0x1f32031c42901b9) (w 0x22bc45b851b008e 0x21fc46c86750cce 0x1e2c00489190182 0x11e338800701f2)) (q (w 0x117c03acb7b12b1 0x8403cc333056e 0x15cc44688990a5a 0x1f3433a88af0afa) (w 0x1ffc11d80ed0a36 0x228c00585670182 0x144c0e480ff01e6 0x2448c80fd0f5a))) (q (q (w 0x19c400380f90f16 0x11e3388081008e 0x15f44468b6d1095 0x21fc45785731132) (w 0x146c03c87cc810f 0x3fc07987ff0476 0x226429680210a26 0x22bc2be888d0ae6)) (q (w 0x19d4043856710fe 0x1eb40e4804703b6 0x2c07c878b01fa 0x1c07680091146) (w 0x20433888350182 0x9442b040478ce2 0x125430c862100ce 0x15a42418ac11132)))))) (q (q (q (q (q (w 0x4dc446804503b2 0x1e2c28b800b0ace 0x144c0dc89f3115e 0x228c28d87cd01da) (w 0x1c41f18667116e 0x2411d804711ba 0x232022c671000e 0xbc29287670956)) (q (w 0x57c022887f09ee 0x1f340dc8183030e 0x144c33388b70a36 0x23743c5807107c6) (w 0x2411d800701da 0xbe02380c10ce2 0x19d43e681b9031d 0x144c33388b70a36))) (q (q (w 0x19c4004800701da 0xf2022c02f008e 0x1c433a88af002e 0x2c023802f008a) (w 0x19c44518009000e 0x15c42bc881a800f 0x89421480568013 0x14c40b98645009e)) (q (w 0x240cf852d01aa 0x1582005c56702aa 0x14b431a808306ae 0x1f2c2c487b6802f) (w 0x28345778160805f 0x1160a887d4807b 0x146c0cf8017005d 0x554004800b007a)))) (q (q (q (w 0x18dc1ca83930cea 0x11406084270ace 0xcda005c007000a 0x3f41e284ed12e6) (w 0x7da00bc0050ace 0x110c43384ed01da 0x144c2b380390276 0x14b400b816f0392)) (q (w 0xdbc01e819d09e2 0x240cf80c10016 0x14022867502aa 0x5c0b78229000e) (w 0x3042b3836f033a 0x240cf852d0016 0x1c002867502aa 0x205c2c4889e8073))) (q (q (w 0x202c2c48848808f 0x19d43338172809f 0x29a02bc007000a 0xf8c28981870422) (w 0x2c8a033c1bf0216 0x1624108876513ea 0x206c59283be80e3 0x19c0b781bb00e2)) (q (w 0x146c0178067837e 0x354027805707f2 0x77c01c8391029e 0xf40cf84650a5a) (w 0x2c33a81550012 0x109c00285670c6e 0x1582005c0070182 0x142b386350462))))) (q (q (q (q (w 0x193c0bc80398a5a 0x5c0b78513008a 0x5cc28d802f033a 0x67c0aa852d0cce) (w 0x1433a80c10012 0x6b40c34071800e 0x2da415582ad0226 0xbc0dc80710a8e)) (q (w 0x5cc28985670a36 0x14b4333801702de 0x5540ce8009033e 0x1c33a80050182) (w 0x1c459a804e80e3 0x3040ce866702e6 0x1c600380050cea 0xbc32484190241))) (q (q (w 0xe428d8429051a 0x14b403880d5008a 0x19d40aa8009033e 0x1c02b80050ace) (w 0x11601281d48073 0xbc02280670319 0xe402783f90a36 0x1c406a814f00ae)) (q (w 0x67c232852d03be 0x2401e80470a62 0x159c060867502aa 0xd4a004c007000a) (w 0xadc03a402f8372 0x5642dd8b1e8073 0x15ec0e1403d87f2 0x772019c36d0066)))) (q (q (q (w 0x199c5164047946e 0x15e44381d4809f 0xc6409880491659 0x15c29b844f1306) (w 0x11c2a78a3108ca 0x19d4002891b09da 0x1744614049800e 0x158c09882d50976)) (q (w 0xdb41908b5f0cce 0x13b422180491456 0x28c400485670456 0x1433a80471236) (w 0xf45164049800e 0x8ec0248a2f0cce 0x19d4060891b0012 0xca01ec007000a))) (q (q (w 0x28ac07a80ed0692 0x13a019c91b01f2 0xcc517802507f2 0x24060891b007a) (w 0x11c2a78a3108ca 0xce00380050cea 0xf6276844308ed 0x13c4024c0050ace)) (q (w 0x24518804f8122 0x1c00286750066 0x104278847680af 0x99c13482a3041a) (w 0x11c2b3822b06ee 0x1760028a310122 0x19e3fd857b0fd5 0xc54038c4650099))))))) (q (q (q (q (q (q (w 0x3cc07f805d145e 0x153c51880091456 0x1c0028675008e 0x164202ec0570066) (w 0xa1411382690596 0x1741c1806304f6 0x24402b80ed00ce 0x159c51880470066)) (q (w 0x19d40048007000a 0x20cc2b8882c8067 0x245b6803280af 0xcc29881d480bb) (w 0x19e33a889f00c7 0x21f4033804f0f11 0x19d402e8b730012 0x18a033c007000a))) (q (q (w 0x1c00285711126 0x18c027878280c7 0x24033857110ee 0x1433a805d16e6) (w 0x7241804063800e 0x15c443b80730f06 0x3b407c80fd0272 0x1745b9805700c6)) (q (w 0x2411d8007000a 0x145c3ab405d8cea 0x13ac4228667109e 0x5c00484ed0136) (w 0x304019852d00ba 0x1d44594067800e 0xccc14282b702f6 0x1f2c0d885130392)))) (q (q (q (w 0x288442487ab02a6 0x153c33a823b0ff6 0x142b380090042 0xcc296805d002e) (w 0x3cc07680070182 0x2ea039c06701fe 0x6c42898075005e 0xa2c15387730f1e)) (q (w 0x153c060805d0476 0xcc004852d0042 0x3b400380050ace 0x19c07f80f301f2) (w 0x9c05789a2805f 0x1e6c41f884f034a 0x1b7401c8332804f 0xb9c3e087e71106))) (q (q (w 0x6c4038886b00d6 0x8ec0178027062a 0x159c00480210a9e 0xcc296805d002e) (w 0x3fc07980ed0182 0x14039858700ce 0x1dda00bc667000e 0x20bc11d8159009e)) (q (w 0x15408d80d0804f 0x943dc8777037e 0x3b441483f90a36 0x20a40d2802702ae) (w 0x5c41988230b0e 0x19d400480050a9e 0x1c060805d0066 0x11443778096802f))))) (q (q (q (q (w 0xb41e1849d0e6a 0x240459484eb0292 0xc5451e81b109da 0x9e59a88b2804b) (w 0x9a017c07110ed 0x3fc01785710cce 0x22f418a802501e6 0x1400b8b7300ae)) (q (w 0x17401985310cea 0x6ba00bc0070182 0x2401980171826 0x56404a8788804b) (w 0x2411d889f10fa 0x9e00b80330cea 0x187c19185c50ac1 0x7fc0c583e3068a))) (q (q (w 0x2d6c2b3852d0042 0xc4c599402f81da 0xf8c33383450dbe 0x7fc3c480f50f56) (w 0x5c01780ed0182 0x1400486750066 0x194c1a24039800e 0x3bc07b804d0626)) (q (w 0x159c29685470a9e 0xe42c3802f03fe 0x24019801701da 0x1360038005004a) (w 0xf8c0c381eb014d 0x1dbc3b681b90666 0x841fc851b05ee 0x7fc2b3852d1286)))) (q (q (q (w 0x3b406084e70a0a 0x9401781af0886 0x1dcc0038005002e 0x2401981a5009a) (w 0x161c02683fd0efe 0x9400380050072 0x21403d843c8043 0x1f941c18043047a)) (q (w 0x6bc01280ed0042 0x2400380050ace 0x1e0a010c0170066 0x224c43b8159012a) (w 0x15240f180270ae2 0x18c45e84ed0886 0x5c0ff823b0ace 0x845b980090066))) (q (q (w 0x960038675000a 0x15441f18985069d 0x225c3c480f50f56 0x3b45ad88bd03fe) (w 0x240198017004a 0x1c33a8021000a 0x3dc1f181f2804f 0x15c43c1805b01de)) (q (w 0x22f45b981ff004e 0x5c01280ed16b6 0x8400280090066 0x21da012c0070cea) (w 0x5dc04a887d0ae2 0x845b980250706 0x2400380050ace 0x1e00b80330cea)))))) (q (q (q (q (q (w 0x21c2004c4bb0ac9 0x178c2b140178882 0x34a010c165163e 0xb92012c03b006a) (w 0x34a013c3770232 0xdf4014402f8162 0xce3178b748053 0xe642e857110ad)) (q (w 0xee42e857b10a9 0x992010c3f90041 0xa3456988c90596 0xc94191843d0b8a) (w 0x16742ad40438c3e 0x13e1c38836809b 0x36c02788270365 0xc2027c38f103e))) (q (q (w 0xdec426804f07f2 0xd601a82ae809f 0x99c1028085002d 0x5e01383770456) (w 0x12013c0071005 0xb442ff405b8ace 0x8da02ec5610ab6 0x1c3a040638b3a)) (q (w 0x18e316806280cf 0x372009c01300cd 0x8da035c34103a6 0xeb40c3405980b2) (w 0x6244de40718302 0x13aa03ac65700e7 0x1d0406b87af01fa 0x1f5c31a879303d2)))) (q (q (q (w 0x15e4447889b0a5a 0x149428280050b06 0x207c03a87cf037e 0x2c6203ac4d909e2) (w 0x1c41b40798346 0xbc40d0893480f7 0x152425780348103 0x149201ac2010a8e)) (q (w 0x240a041c4ab096a 0x29341a240858c6a 0x15242a384430566 0x1654190852d0406) (w 0xd041ab80ea810f 0x21c071408d8642 0x21b2043c52d0406 0xd541a040958a5a))) (q (q (w 0x7204bc3210756 0x116400ec5e103d2 0xce42a48547095e 0x18d409089f107aa) (w 0x188c13f800f0a5a 0x25204dc4e101ce 0x25e072809b012e 0x15242a384af0039)) (q (w 0x3844f8833b0256 0x19341d98095011a 0x18ac1da8649075e 0x14b431a827f012e) (w 0x21c146401d8642 0x7400d800f0462 0x151c15983448037 0x6c436401d8406))))) (q (q (q (q (w 0x4ac4f4401b8a5a 0x122a043c207029e 0x21c2b0805d046a 0x6c190852d0c6a) (w 0x2562968084811b 0x1512005c36d0015 0x23404a85d5087a 0x14b4013800b010e)) (q (w 0x156a005c01b0642 0x17a043c52d0c6a 0x17e420d80bd0852 0x35400589d30c8a) (w 0x2e04383210a5a 0x152401f80850879 0xc842968203003a 0x2543a0403f8036))) (q (q (w 0x178200dc00b0036 0x15242a384570c16 0x21c296801b040e 0x2e013803f0016) (w 0x11fc10f401b80b6 0x22d201fc3211302 0x1c00585930036 0x6e2a883508017)) (q (w 0x16e1a683bd069d 0x132014c3d90051 0x8f401f404d8c5a 0x10e0f08042807f) (w 0x226a01bc091006d 0x1e3202fc8810aee 0x6940334085800e 0x226c2b5888e810f)))) (q (q (q (w 0x7fc1028066811b 0x21a04ac1970fca 0x3b402440878116 0x13c40488389029a) (w 0x1624458404983a2 0x1c024808b903e 0x1c0454049800a 0x23c2764097800a)) (q (w 0x159c076866f0976 0x1ac033807f000a 0x5c42b182f907a2 0x5d4023822d124a) (w 0x142b3806700fe 0x28d2023c37d004e 0x226a035c005000e 0x89c03fc8b10ae2))) (q (q (w 0xa4181828d04c6 0xc9403581ff06b6 0x142b38007008e 0x1aa014c37d004e) (w 0x9c014808902ea 0x127409f8130804f 0x2112014c4ed09d6 0x11e2df85bd039a)) (q (w 0x2f7a035c1591099 0xd3c0fa82bf0732 0x25bc14a834d005a 0x20dc42688c5062a) (w 0x28cc003804709da 0xb60038005010a 0x11e003806b0f19 0xe01480031279)))))))) (q (q (q (q (q (w 0x9c11d80490059 0x9c024800702d2 0x1c03f8004804f 0x28d40138b6d0053) (w 0x1c0458005000e 0xad40384027800a 0x12c4038402d8c1e 0x287c0d8831e8093)) (q (w 0x22f4035c0f301fe 0xe6002803900ae 0x28ba02bc1fb15e5 0x15c01d8a2b00d6) (w 0x136c01680490072 0x139c01b850509f6 0xddc09e844309da 0x142b381db00aa))) (q (q (w 0x12c003802708ca 0x3b401e402d812e 0x13c40028567005a 0x19a016c0970122) (w 0x7fc3f2814f038e 0x159c00388370706 0x14b404b8091000a 0x79400b40378052)) (q (w 0x3f45948337109a 0x5e43087af104e 0x9c0028567006e 0xa40168097000e) (w 0xa60038005146a 0xe0c0ff87e5010d 0x28d403f8017106e 0x142b380290392)))) (q (q (q (w 0x5e04b8007004e 0x3dc07781f10039 0x213402385e101da 0x6bc005854708a6) (w 0x8ec232856703fe 0x22c42b888a70f1a 0x1c51a807f0a5a 0x2db4023401d800a)) (q (w 0x28d403f801d02d2 0x8ec0038005114e 0x22e200bc097002e 0x29dc430884d0042) (w 0xdf40028567000e 0x10c00580ed0686 0x14b40a780170bb2 0x7fc0d780050ace))) (q (q (w 0x760d7844309da 0x1c3c68375002d 0x1ec4b7884c804f 0x21ec00b4029800e) (w 0x7d4000805a805b 0x21344628315052a 0x1ac4003807b0052 0x163c39786bb0e62)) (q (w 0x14c400b86010476 0x742a78465000a 0x5a000cb6d004e 0x252c276401d8cfa) (w 0x142b3807502d2 0x20dc00080170a5a 0xa014c0070016 0x5a427684eb093a))))) (q (q (q (w 0x5c23280750f1a 0x14c40038837114e 0x19427c800b0002 0x18d40f480070bae) (w 0xe29680170052 0x13c436e8b1b09cd 0x1364276816901fa 0x110c0038837002e)) (q (w 0x29b40b440298a36 0x25bc120834e806f 0x149201cc315000a 0xe43c684f1037e) (w 0xa401b84eb0a0a 0x213441b851b0f9e 0x5c26c8007103e 0x29a014c0030002))) (q (w 0x56c4668183096a 0x6a421787af0776 0x21841fc82ef086a 0x51c496837f0ed2) (w 0x41427881bf022e 0x1c3c987411376 0x37802e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040457421494231161),(1,8523427196881681244281),(2,991336),(3,253),(4,628947897750357090496348012710),(5,127008962437301),(8,1121523315976364201),(9,981897982155833478),(10,5050889512643045728553145803702424),(11,16107774073),(12,8080529676185585819798),(13,57731273179191),(14,13490462841),(15,35736879570961),(16,1044962115666321463),(17,11342266472),(18,7674732831760427630725),(19,110512260980760),(20,8523427196881479917689),(21,1044949476249731081),(22,13489913977),(23,62870046294216368882516103),(24,16913473662),(25,136905774383158),(26,623994323909329235072704127109),(27,38385535590806063492701962364143460393),(31,74356022284786947610296468),(34,32040297805978259195093017),(38,1121527164602958025),(39,9298280511172125073473),(40,8080394567646404829328),(44,74357498236005666428092567),(46,76775866424604687114977486),(47,1135033563357323369),(48,1121522214786998441),(49,75264155684696748857819270),(51,9798992004),(57,17047715871),(60,292768063391260689),(61,1474612),(64,4685981937216998596633),(65,118761014427789),(70,1135033565236371561),(74,8560320675133361823897),(76,16913317961),(84,76168562355878614920658998),(85,591805161882311353947127013526),(95,62265583384414002768642182),(97,1135007722082852996),(98,58280156299284),(99,138553767559188),(100,138553096544457),(101,1974336),(108,1121496922798088324),(109,16913473648),(111,70126147164357731277897860),(125,6789217066326523355284),(138,98966516703367),(147,1135007170178850869),(167,8560320698774204096645),(180,138550545940501),(181,860288145685758111),(191,7416419880578728534151),(200,454899300049461268),(205,7416311777694326096007),(215,1040457421158785193),(217,508942496182009897),(261,68915560935102388437680260),(268,292756517445337105),(269,905324141758111897),(270,5152237176899039540323917461823620),(273,3800484171886811750438),(283,74357498236005666428092550),(320,99516339626118),(358,9076626847213997645974),(364,1108018014987870377),(431,855785096552431766),(489,851279847053607069),(519,76171182117838041390874820),(556,112163609419908),(557,8560316189677488537801),(577,224307486343244),(581,932334193106534532),(605,1144046262788169902),(622,1121523865061089449),(670,262474420123940274566078980100),(673,7416383839137124458629),(704,4362313753),(748,8892375604550803300525),(838,224851335888900),(884,1121500773102297223),(928,138548264091780),(1001,8523224525002509770911),(1003,1085493417767805061),(1014,454907547728814105),(1043,1134992872366907445),(1054,68915560935102388437680265),(1069,16913408126),(1080,1044962122311065769),(1125,4161200181),(1128,2039872),(1149,5866771765253798805646),(1155,846777897163399315),(1175,571992890495352870),(1204,846777897297813668),(1208,1121496924677243028),(1213,4169419059958408093734),(1215,1121499673590669445),(1217,29140413874201),(1224,720663361554112654),(1230,571992890360979485),(1234,1121523316177690759),(1236,6778593300),(1238,1121531562515046584),(1241,136904701452472),(1242,7969822193993922060423),(1243,65288783476258500376731781),(1246,17047715998),(1247,7969822190145161576581),(1248,1121523316177961144),(1262,8523224525002509566087),(1263,1144052856099381399),(1275,6789226074074929946774),(1279,1135039057156775977),(1281,6494006103054195196039),(1288,138553767559237),(1298,4706053878899433496267874852995204),(1308,1135032463845695593),(1322,617050326775963684),(1349,106115557138460),(1371,75264044833085625088704680),(1372,65288783476248604302254213),(1375,1044953874766045317),(1383,65289410679069454651039877),(1391,7969822189595405721735),(1393,9076843046387611410567),(1402,1121526065091354820),(1406,1035925232349929606),(1428,32989040254996),(1432,571992890830938160),(1434,69823350890549),(1442,1121522214787014809),(1453,1031424932129874068),(1506,463904850171043881),(1513,65288783476248604704972947),(1527,103908211408944),(1528,454896551270432809),(1529,571992890495336480),(1545,1613844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1e3406583f90089 0x207c453884d006e 0x153c2988465000e 0x53c2ec80030002) (w 0xa400285670a5a 0x1eba000c02d002e 0x28944ce80a90392 0x24441b87cf10c2)) (q (w 0x1f5c04a821b0cfa 0xd24401846509e2 0x3b45ad81688007 0x32c2c08517018a) (w 0x19b445c80030f1a 0x207c45380170ace 0x14000889b0af2 0xfe400d4003800e))) (q (q (w 0x1c002867d10c2 0x2134000889b002e 0x1c42d80070006 0x110c0154001802e) (w 0x142b384ed0262 0x1c04680048007 0x160c40f401b8002 0x1c0138029911e)) (q (w 0xa2013c001000a 0x60008005000e 0x18d416c836d01f5 0xa014c0ed02d2) (w 0xa4001402b81ea 0x84426802b0f5e 0x142b3800710c2 0x4a400d801709b2)))) (q (q (q (w 0xb4000801d004e 0x22042c388b08003 0x57c0ad80128007 0x1c33680028027) (w 0x37a00bc001000a 0x6e29681af03fe 0xe00280070005 0x76440858d103d)) (q (w 0x40038a390009 0xc01080ca804f 0x21c442680171172 0x9c2968001003a) (w 0x17c00380050ace 0x600280070002 0x226a001c1b50031 0x85c4bd40058aca))) (q (q (w 0x1674447881f1136 0x8a00bc5a70b5e 0x20da00cc8a70ae6 0x223c030801d966a) (w 0x36c011884d0ad2 0x1374430889b1172 0x16bc33d89b30cd6 0x8640f88a709de)) (q (w 0x213200cc0191101 0xd4008801b003a 0x159c2be888f0a5a 0x229c00c80231136) (w 0x19e406d88d1103e 0x84440866b1172 0xe2c59a88608023 0xde44268385106e))))) (q (q (q (q (w 0x46018881f0022 0x441fc81b301b5 0x135c00f87688033 0x3d44d4888e8037) (w 0x12b425987af15ea 0x8622e889b0a22 0x4ca00cc0190061 0x2b8c447402380de)) (q (w 0x3b414089a9005e 0x1ebc31c809f030e 0x6ac0d385250ed2 0x6c3e780230332) (w 0x117444d862d0a36 0xeec3c680210022 0x2fca00cc0310032 0x19a00dc01105de))) (q (q (w 0x146c3e78adf17a6 0x22e4010c1cf1572 0x8e1c384f30cd6 0x42c2888bef030d) (w 0x6640d480830f5e 0x8c3b482ef0036 0x13cc33588b907f2 0x11b200cc0110032)) (q (w 0x117444d89c11422 0x1b4232858b098e 0x6e279801101b6 0x22e400d80210ed1) (w 0x8627983870cd6 0x1a3424184c50fd9 0x145c07b80ef08be 0x8e44788a71352)))) (q (q (q (w 0x103c22c800d046d 0x22c4011852d0b26 0x8ec03d80190cf2 0x226c31684650692) (w 0xfe4465801108ba 0x1e34010801c8033 0x72441340198032 0x8600c8030803b)) (q (w 0xe34426801910c1 0x26fc3a0402386f6 0xa63358072804f 0x134c08480130305) (w 0x22041dd8827099a 0x21343a080191662 0x22e408e811b022e 0x234406d82f10cd6))) (q (q (w 0x4e29185210022 0x13cc1bd817f004d 0x61405c821c804f 0x57c00183bb11f6) (w 0x66c07681151652 0x2134028832b0e82 0x2fc0af804e8007 0x9c001800d137e)) (q (w 0x32426984db00a2 0x234433d866b09e6 0x2642001c5230a42 0xae3a08093019a) (w 0xd9422e86270009 0x27dc25d802b00a6 0x51c4df884d0c5e 0x220401180190296)))))) (q (q (q (q (q (w 0x19e4279823b0006 0x44468866b1172 0x22001c0130a46 0x27dc02989dd0c4e) (w 0x26fc42689910916 0x226c019814b028e 0x220422e80230032 0x4c00184bd099a)) (q (w 0x13cc40180290f9e 0x234433588b90cf2 0x6c3b440038a46 0x1d0403e80771102) (w 0x52c0a389bf020a 0x1603d838709e6 0x26335811b1379 0x2b3c3a081171379))) (q (q (w 0xe1c004866b09e6 0x2400c88808013 0x2633588b911a2 0x4e06c8321136d) (w 0xe1c0028009109a 0x13cc291800300f6 0xe1c27980128007 0x24426401380f6)) (q (w 0x1e2004c07b0026 0x73c3e7876907fe 0x19ac45c8009037e 0x26f2004c01111a2) (w 0x6e3358013837e 0x24093866b13bd 0x26468866b1172 0x7b42bf8a5508f1)))) (q (q (q (w 0x4417884f3111e 0x6444080170006 0x36c468866b1172 0x11e403e80628047) (w 0x4411d80230a5a 0x5c1a4800309e6 0x19ac45c80191102 0x226a001c0db11a2)) (q (w 0x441fc8003178a 0xe33588b911a2 0xca45f8801d004d 0x4446883650626) (w 0x2d14447837b0c5e 0x5c107897a802f 0x23445a2888f0022 0x26d43a0401781b6))) (q (q (w 0x1f3c19481bf137e 0xfb41ff836306be 0x226c4d280c68033 0x51c076888108ba) (w 0x209c217401d86f6 0x26fc00e87410206 0x4c1bd82f1028e 0x18bc1bd80170032)) (q (w 0x22e42798003109a 0x4446880db0cd6 0x6c00240038012 0x24ba001c0090006) (w 0x85c2f2865f0c26 0x164055400587f2 0x8ec296805d009a 0x18b421383490022))))) (q (q (q (q (w 0x116a004c1c10b3a 0x14940048471095a 0x1f3c3b481c109b6 0x226c2ce851b003e) (w 0xc3c68657000a 0xc4008860109de 0x84440400581b6 0x226a002c8d1000a)) (q (w 0xfc092845d0fa6 0x3c0068a8b07a6 0x3d410583410f5e 0x18bc3c6880301da) (w 0x26a403d832106e2 0x44440823b111e 0x26002884d0006 0x1ec004800b0131))) (q (q (w 0x264408005109a 0x14426862f00b9 0x264335852d0b26 0x1162005c6791102) (w 0x2dc33c840f004a 0x1f3c005848509a2 0x1e340d581a10ed2 0x26429685930006)) (q (w 0x234409a81991102 0x3e4008888100de 0x31c00480030f1a 0xc3c6800901f2) (w 0x13b422184708013 0x64429e82228017 0x226c276844f114e 0x1da426d800b0b3a)))) (q (q (q (w 0xbc400484ef0432 0x44001878d01b6 0x7b4001878d1306 0x1da2005c8d10022) (w 0x136c238400d8432 0x234400882190ed2 0x1e3400484ef0b4e 0x304c005888f0006)) (q (w 0x541dd84368017 0x36c4d982f10476 0x1ec3178371135a 0x1e343d781a70022) (w 0x2400588d10006 0x150a007c005109a 0xd84061876915fa 0x5ac16681ab0dd2))) (q (q (w 0xeec1ef83d3086e 0xbc4190823b1006 0x26cc04087cf0372 0x18bc1b880db11a2) (w 0x19ac45c80030f1a 0x44002884d0012 0x4e005807b001e 0xa8c1b28a030019)) (q (w 0x241c0618741055a 0x4c4bf8969156e 0x2043e7800f0372 0xc8446888b9135a) (w 0x2c03d866b06e2 0xc3c680110476 0x24002884d0c5e 0x104239400b81b6))))))) (q (q (q (w 0xdc41908971107a 0x5a2006cabf0b4e 0x34007c00b0006 0x1442680110476) (w 0x2c076800909de 0x440f2824c801b 0x27fc034800f12e2 0x1e3400684db0ed2)) (q (w 0x24002884d0006 0x15d400580ed0c02 0x82a006c0db0022 0x18bc1b88321135a) (w 0xc11d800d02d2 0x3b40048005109a 0x26ca006c0110016 0x2134001816906e2))) (q (w 0xe0058009000a 0xe001800d1135 0x1c00180011169 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u47 := (R (R (R (R u43 (R (R Z2193 u11 11) u41 41) 43) u44 44) u59 59) u171 171)
  have u35 := (R (R (R (R u43 (R (R Z2194 u11 11) u41 41) 43) u44 44) u59 59) u171 171)
  have u111 := (R u47 Z2382 47)
  have u99 := (R u35 Z1765 35)
  have u39 := (R u47 (R u37 (R u35 Z1969 35) 37) 47)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4013 u62 62),(R u1 Z3 1),(R u1 Z3 1)⟩,Z925,Z1565,Z2859⟩,⟨⟨Z178,(R Z4112 u62 62),Z178,Z178⟩,(R u85 Z1064 85),(R u37 Z1885 37),Z3318⟩,⟨Z480,Z1218,(R u101 Z2320 101),Z3663⟩,⟨Z719,Z1433,Z2661,Z3932⟩⟩,⟨⟨⟨Z35,Z4033,Z35,Z35⟩,Z962,Z1598,(R u121 Z2939 121)⟩,⟨⟨Z290,Z4155,Z290,Z290⟩,(R Z1102 u150 150),(R u37 Z1912 37),Z3412⟩,⟨Z550,(R u121 Z1265 121),(R u128 (R u112 Z2475 112) 128),Z3756⟩,⟨Z783,(R u21 Z1458 21),Z2683,Z3949⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4057,(R u65 Z71 65),(R u65 Z71 65)⟩,Z993,(R u101 (R u65 Z1704 65) 101),(R u57 Z3124 57)⟩,⟨(R Z350 u69 69),(R u21 Z1142 21),(R (R Z2009 u99 99) u111 111),Z3503⟩,⟨Z611,(R Z1337 u122 122),(R (R Z2567 u58 58) u178 178),Z3823⟩,⟨(R u112 Z812 112),Z1506,(R u101 (R u85 Z2736 85) 101),Z3969⟩⟩,⟨⟨⟨Z147,(R Z4077 u62 62),Z147,Z147⟩,Z1036,(R u43 (R u35 Z1785 35) 43),(R Z3263 u111 111)⟩,⟨(R u65 Z434 65),Z1189,(R u121 Z2109 121),Z3604⟩,⟨Z657,Z1389,(R Z2644 u99 99),Z3912⟩,⟨(R u85 (R u65 Z873 65) 85),Z1544,Z2803,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4017,(R u1 Z10 1),(R u1 Z10 1)⟩,Z930,Z1574,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z183,Z4143,Z183,Z183⟩,(R u85 Z1069 85),(R u101 Z1892 101),Z3323⟩,⟨Z496,Z1222,(R u42 Z2347 42),Z3670⟩,⟨Z724,Z1437,Z2665,Z3936⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4038,(R u1 Z43 1),(R u1 Z43 1)⟩,Z970,Z1614,(R u121 Z2944 121)⟩,⟨⟨(R Z297 u69 69),(R Z4159 u62 62),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1106 85),(R u101 Z1934 101),Z3469⟩,⟨Z565,(R u121 Z1277 121),(R u57 Z2490 57),Z3769⟩,⟨Z791,(R Z1470 u157 157),Z2688,Z3956⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z4061,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,(R (R Z1013 u28 28) u148 148),(R u42 Z1727 42),(R u121 Z3138 121)⟩,⟨(R Z376 u136 136),(R u85 Z1158 85),(R (R Z2032 u39 39) u48 48),Z3519⟩,⟨Z615,Z1341,(R Z2591 u122 122),Z3866⟩,⟨(R u112 Z816 112),Z1517,Z2753,Z3976⟩⟩,⟨⟨⟨Z158,Z4093,Z158,Z158⟩,Z1040,(R u35 Z1822 35),(R u128 Z3294 128)⟩,⟨(R u65 Z450 65),Z1195,(R (R (R u42 (R Z2139 u41 41) 42) u44 44) u170 170),Z3613⟩,⟨Z678,Z1393,Z2648,(R Z3916 u62 62)⟩,⟨Z896,Z1548,Z2824,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4022,(R u65 Z22 65),(R u65 Z22 65)⟩,Z941,Z1584,(R u57 Z2923 57)⟩,⟨⟨Z187,Z4147,Z187,Z187⟩,(R u21 Z1078 21),(R u101 Z1901 101),Z3351⟩,⟨(R Z507 u106 106),Z1232,(R u112 Z2370 112),Z3696⟩,⟨(R Z772 u111 111),Z1442,Z2674,Z3940⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4045,(R u65 Z63 65),(R u65 Z63 65)⟩,Z980,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z3036 121)⟩,⟨⟨Z331,(R Z4163 u62 62),Z331,Z331⟩,(R u85 Z1110 85),(R u101 Z1938 101),Z3489⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2541,Z3794⟩,⟨(R Z801 u48 48),(R u85 Z1487 85),Z2695,Z3960⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4066,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1017,(R Z1735 u33 33),(R u128 Z3198 128)⟩,⟨Z400,(R u85 Z1168 85),(R u112 Z2046 112),Z3525⟩,⟨Z619,(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),(R u35 Z2604 35),Z3895⟩,⟨(R u112 Z822 112),Z1527,(R Z2777 u62 62),Z3980⟩⟩,⟨⟨⟨Z162,(R Z4100 u62 62),Z162,Z162⟩,(R u21 Z1048 21),(R Z1865 u99 99),(R u128 (R u112 Z3302 112) 128)⟩,⟨(R u42 Z466 42),Z1200,(R u112 Z2267 112),Z3641⟩,⟨Z687,Z1424,Z2652,Z3920⟩,⟨Z901,Z1556,Z2837,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4029,(R u65 Z27 65),(R u65 Z27 65)⟩,Z946,Z1591,(R u121 Z2935 121)⟩,⟨⟨(R Z272 u5 5),Z4151,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1083 21),(R u37 Z1907 37),Z3372⟩,⟨Z541,(R u57 Z1245 57),(R u47 (R u43 Z2395 43) 47),Z3750⟩,⟨Z777,(R u21 Z1449 21),Z2679,Z3944⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4049,(R u65 Z67 65),(R u65 Z67 65)⟩,Z985,(R u128 Z1636 128),(R u128 Z3095 128)⟩,⟨⟨Z343,(R Z4167 u62 62),Z343,Z343⟩,(R u21 Z1130 21),Z1957,Z3496⟩,⟨Z593,Z1325,Z2560,Z3818⟩,⟨(R u112 Z807 112),Z1496,(R u37 (R u21 Z2710 21) 37),Z3964⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4073,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1026,(R Z1760 u106 106),(R u47 Z3225 47)⟩,⟨Z405,Z1180,(R u112 Z2054 112),Z3561⟩,⟨(R Z642 u5 5),Z1384,(R (R Z2616 u59 59) u179 179),Z3900⟩,⟨(R u21 (R u1 Z847 1) 21),Z1537,Z2792,Z3984⟩⟩,⟨⟨⟨Z174,Z4108,Z174,Z174⟩,(R u21 (R Z1059 u5 5) 21),(R Z1869 u99 99),(R u128 (R u112 Z3307 112) 128)⟩,⟨(R u42 Z475 42),Z1213,Z2276,Z3647⟩,⟨Z702,Z1429,Z2656,Z3924⟩,⟨Z920,Z1560,Z2850,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4014 u62 62),(R u1 Z5 1),(R u1 Z5 1)⟩,Z927,Z1566,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z180,Z4113,Z180,Z180⟩,(R u85 Z1065 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3319⟩,⟨Z486,Z1219,(R u101 Z2322 101),Z3665⟩,⟨Z720,Z1434,Z2662,Z3933⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4034,(R u1 Z37 1),(R u1 Z37 1)⟩,Z967,Z1601,(R u121 Z2940 121)⟩,⟨⟨Z291,Z4156,Z291,Z291⟩,(R u85 Z1103 85),(R u37 Z1913 37),Z3413⟩,⟨Z555,(R u121 Z1268 121),(R u128 (R u112 Z2481 112) 128),Z3757⟩,⟨Z785,(R u21 Z1461 21),Z2685,Z3953⟩⟩,⟨⟨⟨Z87,Z4058,Z87,Z87⟩,Z995,Z1712,(R Z3129 u62 62)⟩,⟨Z353,(R u21 Z1144 21),Z2011,Z3505⟩,⟨Z612,(R Z1338 u122 122),Z2586,Z3824⟩,⟨(R u112 Z813 112),Z1511,(R u101 (R u85 Z2742 85) 101),Z3973⟩⟩,⟨⟨⟨Z149,Z4078,Z149,Z149⟩,Z1037,(R (R u35 (R Z1788 u33 33) 35) u39 39),(R u128 Z3291 128)⟩,⟨(R u65 Z437 65),Z1191,(R (R Z2112 u106 106) u107 107),Z3606⟩,⟨(R Z666 u69 69),Z1390,(R Z2645 u99 99),Z3913⟩,⟨(R u85 (R u65 Z875 65) 85),Z1545,Z2806,Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4018,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z932,Z1577,(R u128 Z2887 128)⟩,⟨⟨Z184,Z4144,Z184,Z184⟩,(R u85 Z1073 85),(R u101 Z1894 101),Z3325⟩,⟨Z497,Z1225,(R (R Z2353 u48 48) u62 62),Z3689⟩,⟨(R u47 Z734 47),Z1438,Z2666,Z3937⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4042,(R u1 Z44 1),(R u1 Z44 1)⟩,Z971,Z1620,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z298 u69 69),Z4160,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1107 85),(R u101 Z1935 101),Z3470⟩,⟨Z576,Z1288,(R Z2511 u33 33),Z3773⟩,⟨Z794,(R u85 Z1475 85),Z2689,Z3957⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z4062,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,(R (R Z1014 u28 28) u148 148),(R u42 Z1729 42),(R u121 Z3144 121)⟩,⟨(R Z377 u136 136),(R u85 Z1159 85),(R (R Z2033 u39 39) u48 48),Z3521⟩,⟨Z616,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2592 u122 122),Z3868⟩,⟨(R u112 Z818 112),(R Z1523 u62 62),Z2765,Z3977⟩⟩,⟨⟨⟨Z159,Z4094,Z159,Z159⟩,Z1041,Z1831,(R u128 (R u112 Z3296 112) 128)⟩,⟨Z455,Z1196,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),Z3632⟩,⟨Z681,Z1421,Z2649,Z3917⟩,⟨Z897,Z1550,(R Z2829 u39 39),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4026,(R u65 Z23 65),(R u65 Z23 65)⟩,Z943,Z1585,(R u57 Z2925 57)⟩,⟨⟨Z190,Z4148,Z190,Z190⟩,(R u21 Z1080 21),(R u101 (R Z1904 u69 69) 101),Z3352⟩,⟨(R Z509 u106 106),Z1235,(R u112 Z2371 112),Z3742⟩,⟨(R Z773 u111 111),Z1445,Z2675,Z3941⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4046,(R u65 Z64 65),(R u65 Z64 65)⟩,Z981,(R (R Z1630 u64 64) u160 160),(R u121 Z3038 121)⟩,⟨⟨Z332,Z4164,Z332,Z332⟩,(R u85 Z1111 85),(R u101 Z1939 101),Z3491⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2547,Z3810⟩,⟨(R Z802 u48 48),(R u85 Z1488 85),Z2698,Z3961⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4067,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1019,Z1750,(R u128 Z3199 128)⟩,⟨Z401,(R u85 Z1169 85),(R u112 Z2048 112),Z3545⟩,⟨Z621,Z1369,(R u35 Z2606 35),Z3896⟩,⟨Z830,Z1532,(R Z2778 u62 62),Z3981⟩⟩,⟨⟨⟨Z163,Z4102,Z163,Z163⟩,(R u21 Z1049 21),(R Z1866 u99 99),(R u128 Z3303 128)⟩,⟨(R u42 Z469 42),Z1201,(R u112 Z2268 112),Z3642⟩,⟨Z690,Z1425,Z2653,Z3921⟩,⟨Z904,Z1557,Z2838,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,Z954,Z1592,(R u121 Z2936 121)⟩,⟨⟨Z284,(R Z4152 u62 62),Z284,Z284⟩,(R u21 Z1084 21),(R u37 Z1908 37),Z3384⟩,⟨Z543,(R u57 Z1248 57),(R u47 (R u43 Z2401 43) 47),Z3752⟩,⟨Z778,(R u21 Z1452 21),Z2680,Z3945⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4050,(R u65 Z68 65),(R u65 Z68 65)⟩,Z989,Z1653,(R Z3102 u122 122)⟩,⟨Z344,(R u21 Z1131 21),(R u101 Z1987 101),Z3498⟩,⟨Z596,Z1328,(R (R Z2562 u58 58) u178 178),Z3820⟩,⟨Z808,Z1500,(R u37 (R u21 Z2716 21) 37),Z3965⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4074,(R Z139 u99 99),(R Z139 u99 99)⟩,Z1028,(R Z1763 u106 106),(R u47 Z3227 47)⟩,⟨Z406,Z1182,(R u112 Z2055 112),Z3598⟩,⟨Z645,Z1386,(R Z2641 u99 99),Z3901⟩,⟨(R u21 (R u1 Z849 1) 21),Z1538,Z2796,Z3985⟩⟩,⟨⟨⟨Z175,Z4109,Z175,Z175⟩,(R u85 Z1060 85),Z1870,(R u128 (R u112 Z3309 112) 128)⟩,⟨(R u42 Z477 42),Z1214,(R u47 (R u37 Z2278 37) 47),Z3649⟩,⟨Z714,Z1430,Z2658,Z3925⟩,⟨Z922,Z1561,Z2851,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4015,(R u1 Z6 1),(R u1 Z6 1)⟩,Z928,Z1570,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z181,Z4141,Z181,Z181⟩,(R u85 Z1066 85),(R u101 Z1889 101),Z3321⟩,⟨Z488,Z1220,Z2329,Z3666⟩,⟨Z721,Z1435,Z2663,Z3934⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4035,(R u1 Z39 1),(R u1 Z39 1)⟩,Z968,Z1603,(R u121 Z2941 121)⟩,⟨⟨Z293,Z4157,Z293,Z293⟩,(R u85 Z1104 85),(R u37 Z1914 37),Z3415⟩,⟨(R Z560 u107 107),(R u121 Z1271 121),(R u112 (R Z2483 u111 111) 112),Z3765⟩,⟨Z788,(R u21 Z1462 21),Z2686,Z3954⟩⟩,⟨⟨⟨Z88,Z4059,Z88,Z88⟩,Z1001,(R u42 Z1723 42),(R u121 Z3132 121)⟩,⟨Z366,(R u85 Z1156 85),Z2023,Z3506⟩,⟨Z613,(R Z1339 u122 122),(R Z2588 u122 122),Z3825⟩,⟨Z814,Z1512,(R u101 (R u85 Z2745 85) 101),Z3974⟩⟩,⟨⟨⟨Z151,Z4080,Z151,Z151⟩,Z1038,Z1818,(R u128 Z3292 128)⟩,⟨(R u65 Z441 65),Z1193,(R u42 Z2135 42),Z3608⟩,⟨(R Z669 u69 69),Z1391,(R Z2646 u99 99),Z3914⟩,⟨Z883,Z1546,Z2811,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4019,(R u65 Z19 65),(R u65 Z19 65)⟩,Z934,Z1580,(R u128 Z2900 128)⟩,⟨⟨Z185,Z4145,Z185,Z185⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1895 101),Z3327⟩,⟨Z499,Z1227,(R u112 Z2359 112),Z3690⟩,⟨(R (R Z745 u11 11) u143 143),Z1439,Z2667,(R Z3938 u62 62)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4043,(R u1 Z45 1),(R u1 Z45 1)⟩,Z972,(R (R Z1627 u28 28) u160 160),(R u121 Z3027 121)⟩,⟨⟨(R (R Z323 u5 5) u39 39),Z4161,(R (R Z323 u5 5) u39 39),(R (R Z323 u5 5) u39 39)⟩,(R u85 Z1108 85),(R u101 Z1936 101),Z3475⟩,⟨(R (R (R Z587 u11 11) u44 44) u140 140),Z1296,(R u121 Z2516 121),Z3774⟩,⟨(R Z799 u48 48),(R u85 Z1481 85),Z2692,Z3958⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),(R Z4063 u62 62),(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,(R (R Z1015 u28 28) u148 148),(R u42 Z1730 42),(R u121 Z3150 121)⟩,⟨Z386,(R u85 Z1166 85),(R u112 Z2042 112),Z3522⟩,⟨Z617,(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R Z2593 u122 122),Z3871⟩,⟨(R u112 Z819 112),(R Z1524 u62 62),Z2766,Z3978⟩⟩,⟨⟨⟨Z160,Z4096,Z160,Z160⟩,(R u21 Z1044 21),(R (R Z1844 u44 44) u164 164),(R u128 (R u112 Z3298 112) 128)⟩,⟨Z459,Z1197,(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),Z3635⟩,⟨Z683,Z1422,Z2650,Z3918⟩,⟨Z898,Z1553,(R Z2830 u39 39),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,Z944,Z1586,(R u57 Z2927 57)⟩,⟨⟨Z262,Z4149,Z262,Z262⟩,(R u21 Z1081 21),Z1905,Z3353⟩,⟨(R Z510 u106 106),(R u57 Z1239 57),Z2375,Z3746⟩,⟨(R Z774 u111 111),Z1446,Z2676,Z3942⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4047,(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z3040 121)⟩,⟨⟨Z334,(R Z4165 u62 62),Z334,Z334⟩,(R u85 Z1112 85),(R u101 Z1940 101),Z3493⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2551,Z3816⟩,⟨Z804,(R u85 Z1490 85),Z2699,Z3962⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4071,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1020,Z1754,(R Z3209 u122 122)⟩,⟨Z402,(R u85 Z1170 85),Z2050,Z3559⟩,⟨Z622,Z1372,(R u35 Z2610 35),Z3897⟩,⟨(R u21 (R u1 Z836 1) 21),Z1533,Z2790,Z3982⟩⟩,⟨⟨⟨Z164,Z4106,Z164,Z164⟩,(R u21 Z1052 21),(R Z1867 u99 99),(R u128 (R u112 Z3304 112) 128)⟩,⟨(R u42 Z472 42),Z1202,Z2269,Z3644⟩,⟨(R Z692 u142 142),Z1426,Z2654,Z3922⟩,⟨Z906,Z1558,Z2839,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4031,(R u65 Z32 65),(R u65 Z32 65)⟩,Z957,Z1596,(R u121 Z2937 121)⟩,⟨⟨Z287,Z4153,Z287,Z287⟩,(R u21 Z1085 21),(R u37 Z1910 37),Z3385⟩,⟨Z544,(R u57 Z1251 57),(R (R u47 (R Z2406 u39 39) 47) u48 48),Z3754⟩,⟨Z780,(R u21 Z1455 21),Z2681,Z3946⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4052,(R u65 Z69 65),(R u65 Z69 65)⟩,Z990,(R u101 (R u65 Z1692 65) 101),Z3105⟩,⟨Z346,(R u21 Z1133 21),(R u101 Z1988 101),Z3500⟩,⟨Z599,Z1331,(R (R Z2563 u58 58) u178 178),Z3821⟩,⟨Z809,Z1501,(R u37 (R u21 Z2719 21) 37),Z3966⟩⟩,⟨⟨⟨Z141,Z4075,Z141,Z141⟩,Z1029,(R u43 (R u35 Z1773 35) 43),(R u47 Z3231 47)⟩,⟨(R u1 Z414 1),Z1187,Z2056,Z3601⟩,⟨Z647,Z1387,Z2642,Z3902⟩,⟨(R u85 (R u65 Z862 65) 85),Z1539,Z2797,Z3986⟩⟩,⟨⟨⟨Z176,Z4110,Z176,Z176⟩,(R u85 Z1061 85),(R u37 Z1875 37),(R u128 (R u112 Z3310 112) 128)⟩,⟨(R u42 Z478 42),Z1215,(R u37 Z2284 37),Z3651⟩,⟨Z715,Z1431,Z2659,Z3927⟩,⟨Z923,Z1562,Z2855,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4016,(R u1 Z9 1),(R u1 Z9 1)⟩,Z929,Z1571,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z182,Z4142,Z182,Z182⟩,(R u85 Z1068 85),(R u101 Z1890 101),Z3322⟩,⟨Z491,Z1221,(R u42 Z2336 42),Z3668⟩,⟨Z723,Z1436,Z2664,Z3935⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4037,(R u1 Z42 1),(R u1 Z42 1)⟩,Z969,Z1606,(R u121 Z2943 121)⟩,⟨⟨(R Z296 u69 69),(R Z4158 u62 62),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1105 85),(R u101 Z1932 101),Z3449⟩,⟨(R Z562 u107 107),(R u121 Z1274 121),Z2488,Z3767⟩,⟨Z789,(R u21 Z1464 21),Z2687,Z3955⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4060,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1011 u28 28) u148 148),(R u42 Z1726 42),(R u121 Z3137 121)⟩,⟨(R Z375 u136 136),(R u85 Z1157 85),Z2030,Z3517⟩,⟨Z614,(R Z1340 u122 122),(R Z2589 u122 122),Z3854⟩,⟨Z815,Z1514,(R u101 (R u85 Z2746 85) 101),Z3975⟩⟩,⟨⟨⟨Z155,Z4090,Z155,Z155⟩,Z1039,(R u35 Z1819 35),(R u128 (R u112 Z3293 112) 128)⟩,⟨(R u65 Z447 65),Z1194,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),Z3612⟩,⟨Z671,Z1392,Z2647,Z3915⟩,⟨Z894,Z1547,Z2815,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4021,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,Z1582,Z2908⟩,⟨⟨Z186,(R Z4146 u62 62),Z186,Z186⟩,(R u21 Z1077 21),(R u101 Z1898 101),Z3328⟩,⟨Z502,Z1230,Z2365,Z3691⟩,⟨Z761,Z1440,Z2670,Z3939⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4044,(R u65 Z62 65),(R u65 Z62 65)⟩,Z979,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z3029 121)⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z4162,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,(R u85 Z1109 85),(R u101 Z1937 101),Z3488⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),Z1305,Z2537,Z3793⟩,⟨(R Z800 u48 48),(R u85 Z1482 85),Z2693,(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4064,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1016,(R u42 Z1732 42),(R u128 Z3186 128)⟩,⟨Z392,(R u85 Z1167 85),Z2044,Z3524⟩,⟨Z618,(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),Z2594,Z3872⟩,⟨(R u112 Z821 112),(R Z1525 u62 62),Z2769,(R Z3979 u62 62)⟩⟩,⟨⟨⟨Z161,Z4098,Z161,Z161⟩,(R u21 Z1046 21),Z1858,(R u128 (R u112 Z3300 112) 128)⟩,⟨(R u42 Z463 42),Z1199,(R u112 Z2266 112),Z3639⟩,⟨Z684,Z1423,Z2651,Z3919⟩,⟨Z899,Z1554,(R Z2832 u39 39),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,Z945,Z1587,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z270 u5 5),Z4150,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1082 21),(R u37 Z1906 37),Z3359⟩,⟨Z539,(R u57 Z1242 57),(R u47 (R u43 Z2394 43) 47),Z3749⟩,⟨(R Z775 u111 111),Z1447,Z2677,Z3943⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4048 u62 62),(R u65 Z66 65),(R u65 Z66 65)⟩,Z983,(R (R (R Z1632 u28 28) u64 64) u160 160),Z3052⟩,⟨⟨Z335,Z4166,Z335,Z335⟩,Z1129,(R u101 Z1941 101),Z3495⟩,⟨Z592,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2557,Z3817⟩,⟨Z805,(R u85 Z1493 85),Z2700,Z3963⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4072,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1022,Z1757,Z3211⟩,⟨Z404,(R u85 Z1171 85),(R u112 Z2052 112),Z3560⟩,⟨(R Z640 u5 5),Z1375,(R u35 Z2613 35),Z3898⟩,⟨(R u21 (R u1 Z842 1) 21),Z1536,Z2791,Z3983⟩⟩,⟨⟨⟨Z172,Z4107,Z172,Z172⟩,(R u21 Z1057 21),(R Z1868 u99 99),(R u128 (R u112 Z3306 112) 128)⟩,⟨(R u42 Z474 42),Z1206,(R (R Z2273 u106 106) u107 107),Z3645⟩,⟨(R Z697 u142 142),Z1428,Z2655,Z3923⟩,⟨Z908,Z1559,Z2849,Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4032 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z959,Z1597,(R u121 Z2938 121)⟩,⟨⟨Z288,Z4154,Z288,Z288⟩,(R u21 Z1086 21),(R u37 Z1911 37),Z3390⟩,⟨Z546,Z1256,(R u128 (R u112 Z2473 112) 128),Z3755⟩,⟨Z782,(R u21 Z1456 21),Z2682,Z3948⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4053,(R u65 Z70 65),(R u65 Z70 65)⟩,Z992,(R u101 (R u65 Z1703 65) 101),(R u57 Z3118 57)⟩,⟨(R Z349 u69 69),(R u21 Z1140 21),(R u101 Z2000 101),Z3501⟩,⟨Z601,(R Z1336 u122 122),(R (R Z2565 u58 58) u178 178),Z3822⟩,⟨(R u112 Z810 112),Z1503,(R u37 (R u21 Z2720 21) 37),Z3968⟩⟩,⟨⟨⟨Z146,Z4076,Z146,Z146⟩,Z1033,(R u43 (R u35 Z1774 35) 43),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z429 u11 11) u41 41) u137 137),Z1188,(R u112 Z2057 112),Z3602⟩,⟨Z648,Z1388,(R Z2643 u99 99),Z3903⟩,⟨(R u85 (R u65 Z868 65) 85),Z1543,Z2802,Z3987⟩⟩,⟨⟨⟨Z177,Z4111,Z177,Z177⟩,(R u85 Z1062 85),(R u37 Z1876 37),Z3317⟩,⟨(R u42 Z479 42),Z1216,(R u47 (R u37 Z2290 37) 47),Z3661⟩,⟨Z718,Z1432,Z2660,Z3928⟩,⟨Z924,Z1563,Z2856,Z4012⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
