import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1460181 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139647641436176) (lf 57349) (lf 57349)) (lf 11745419399) (lf 132505178595473) (lf 974947)) (node (lf 95118293049477) (lf 62125695688745) (lf 1008925627905638552) (lf 14093884496544902529118)) (node (lf 117110136348821) (lf 68723570860085) (lf 123710025195735) (lf 3359007)) (node (lf 88521223397525) (lf 5436383241) (lf 7047258153) (lf 3473751))) (node (node (node (lf 13221601413) (lf 125354795368476) (lf 13221601413) (lf 13221601413)) (lf 792726454291169416) (lf 14698602707) (lf 137454121795762)) (node (lf 97316510998665) (lf 1080961229026328744) (lf 68725987057755) (lf 141304359002353)) (node (lf 87421443301511) (lf 1135011022429913260) (lf 8265145767599913156766) (lf 3309867)) (node (lf 122606352326811) (lf 7315529805) (lf 139104396091597) (lf 3342691))) (node (node (node (lf 13355835527) (lf 138549740404776) (lf 13355835527) (lf 13355835527)) (lf 4094009381) (lf 119311307415701) (lf 8389615707)) (node (lf 14161207443) (lf 11363716799950764670996) (lf 139103322218715) (lf 3293443)) (node (lf 153933305774088) (lf 175926021685296) (lf 141302345441441) (lf 3440961)) (node (lf 88521223381137) (lf 6376005711) (lf 16175194319) (lf 3441009))) (node (node (node (lf 92918464454791) (lf 125358553464916) (lf 92918464454791) (lf 92918464454791)) (lf 3154436111) (lf 122609976631495) (lf 114852565098911132447113276)) (node (lf 46732801187861) (lf 12416524441) (lf 9298167940976811278492) (lf 3211543)) (node (lf 7969822190145161560200) (lf 125358017388676) (lf 107598678076773038304034852) (lf 3260747)) (node (lf 125906229469349) (lf 1712209) (lf 13577312605488242360368) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 98966247473176) (lf 1204359) (lf 1204359)) (lf 10920940892388331929636) (lf 132506252353681) (lf 1007699)) (node (lf 96217938927759) (lf 7583703085) (lf 104576584825608357357961242) (lf 14093884494345342271550)) (node (lf 1237015) (lf 4094009373) (lf 123710025162911) (lf 3227943)) (node (lf 6936696433977169445004) (lf 1477237857080344584) (lf 68727060930661) (lf 3178845))) (node (node (node (lf 7231862348606289805445) (lf 92369580261406) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385069) (lf 1744981) (lf 7852564565)) (node (lf 7674638256168252850316) (lf 12550840499) (lf 53332555767885) (lf 141304358904033)) (node (lf 118208171532423) (lf 8523341883) (lf 53332690051153) (lf 3375413)) (node (lf 7010483411371519295630) (lf 14027432133) (lf 139104127590573) (lf 3457381))) (node (node (node (lf 7305658333200028598407) (lf 117659824472116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686285) (lf 990909030104334484) (lf 17114833147)) (node (lf 1220629) (lf 103915996995749) (lf 139103053766813) (lf 3449251)) (node (lf 119307280507017) (lf 5704884293) (lf 9445746397715736690848) (lf 3547567)) (node (lf 1008894837687255184) (lf 5302181903) (lf 17114718415) (lf 3539313))) (node (node (node (lf 92919001325701) (lf 139652339056726) (lf 92919001325701) (lf 92919001325701)) (lf 91277957943850287122137102) (lf 972895731106496662) (lf 141304224768189)) (node (lf 99516071190675) (lf 12685107355) (lf 53332690034719) (lf 3424537)) (node (lf 10404369013426501148690) (lf 5839052807) (lf 125909249589412) (lf 3178833)) (node (lf 125905692565637) (lf 62128917192783) (lf 141303419347153) (lf 3441023)))) (node (node (node (node (lf 2483200005) (lf 125354526933016) (lf 2483200005) (lf 2483200005)) (lf 97318121824421) (lf 5839167571) (lf 679987)) (node (lf 927837191354310790) (lf 7583703057) (lf 14967070931) (lf 141304358887615)) (node (lf 47830836387863) (lf 103916399665309) (lf 140202699612375) (lf 3408169)) (node (lf 8117414155484147122316) (lf 181425459019852) (lf 68727060930605) (lf 3318163))) (node (node (node (lf 1543626759) (lf 123155906297886) (lf 1543626759) (lf 1543626759)) (lf 1433773) (lf 12544308438262509879316) (lf 17248755897)) (node (lf 1543675923) (lf 1482805) (lf 53332555702301) (lf 17248952545)) (node (lf 963857191877664902) (lf 11732696719070832476190) (lf 193520556802128) (lf 3506485)) (node (lf 8191210140627843072142) (lf 14832738501) (lf 1135039063399170220) (lf 3244397))) (node (node (node (lf 2751537159) (lf 139650057355316) (lf 2751537159) (lf 2751537159)) (lf 15906218149) (lf 12618104422856248672326) (lf 17114816699)) (node (lf 29139004465171) (lf 846777897163571364) (lf 123709890863261) (lf 3547567)) (node (lf 119307280490633) (lf 6778560517) (lf 1876195) (lf 3408201)) (node (lf 55528894308389) (lf 16040730831) (lf 1974385) (lf 3187075))) (node (node (node (lf 1155085) (lf 131956697071716) (lf 1155085) (lf 1155085)) (lf 16040468655) (lf 14564384981) (lf 1153060609606910172)) (node (lf 117110136283283) (lf 16845889723) (lf 69825498701903) (lf 3162395)) (node (lf 120407060603027) (lf 13893165191) (lf 16040648871) (lf 3391829)) (node (lf 1026915284316102788) (lf 62128917192781) (lf 1085498367919390896) (lf 85771570872336)))) (node (node (node (node (lf 10000343173) (lf 92369446043676) (lf 10000343173) (lf 10000343173)) (lf 101716168335497) (lf 5839151123) (lf 2056371)) (node (lf 10035389090457605734408) (lf 97318390276241) (lf 16846119067) (lf 1153061709118423230)) (node (lf 10256524826167014998022) (lf 139100905971885) (lf 122609976598687) (lf 3522857)) (node (lf 10551960982613777399830) (lf 14631420108) (lf 13429788191944442740780) (lf 3473761))) (node (node (node (lf 9597689991) (lf 1376296) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 119311307530437) (lf 1769656)) (node (lf 10403094675) (lf 11363716799950764785700) (lf 68725718556701) (lf 3219847)) (node (lf 1261021641035644936) (lf 139650796044462) (lf 123709890961617) (lf 3326271)) (node (lf 123705863954589) (lf 15906480269) (lf 69826572574767) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 1867876) (lf 22541666230281) (lf 22541666230281)) (lf 1433647) (lf 12618104422856248573974) (lf 14020088513050675347548)) (node (lf 29138736029701) (lf 846777897163456660) (lf 139103053717661) (lf 3244301)) (node (lf 6789122479188201341064) (lf 117111747289221) (lf 107598678076773038304280644) (lf 3539273)) (node (lf 10773348923201055662084) (lf 13893165199) (lf 62129722695761) (lf 3416479))) (node (node (node (lf 86321394720901) (lf 139654083887216) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 14564384921) (lf 1153060608667254972)) (node (lf 99516071190661) (lf 1548349) (lf 69825364418639) (lf 3391773)) (node (lf 51129237069845) (lf 4765294601) (lf 15973531814) (lf 3539285)) (node (lf 161630893957126) (lf 62128917192721) (lf 1007733) (lf 117657408552976))))) (node (node (node (node (node (lf 141838207991812) (lf 85772107743256) (lf 141838207991812) (lf 141838207991812)) (lf 95668787273862) (lf 132506252353741) (lf 974931)) (node (lf 112711552966797) (lf 7583703087) (lf 1794139) (lf 14093884496544902529086)) (node (lf 117110136283269) (lf 4094074925) (lf 123710025195679) (lf 3522847)) (node (lf 103914654638235) (lf 7047094281) (lf 7584161833) (lf 3490135))) (node (node (node (lf 11074183301) (lf 131951865233436) (lf 11074183301) (lf 11074183301)) (lf 828755251310133384) (lf 14430134419) (lf 8389566565)) (node (lf 6493974569610265067656) (lf 1466419) (lf 53332555816989) (lf 141304359002337)) (node (lf 118208171548823) (lf 1135011022429847708) (lf 9371954918371161129118) (lf 3326251)) (node (lf 87421577519247) (lf 6241755205) (lf 139104396091565) (lf 3375461))) (node (node (node (lf 11208417415) (lf 139649252048936) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 990910679573217476) (lf 8389615675)) (node (lf 12013756563) (lf 103916265447603) (lf 123709890977949) (lf 3326211)) (node (lf 101715094462613) (lf 21475344432) (lf 8302034753247350751392) (lf 3473729)) (node (lf 123705863938201) (lf 7449747535) (lf 16175194287) (lf 3457393))) (node (node (node (lf 92919001325703) (lf 131955623329876) (lf 92919001325703) (lf 92919001325703)) (lf 7449468967) (lf 122609976533143) (lf 14020088509751603462204)) (node (lf 46732801122309) (lf 101716906541208) (lf 1826911) (lf 3277079)) (node (lf 50029725442067) (lf 125358554259588) (lf 130307497435301) (lf 3293515)) (node (lf 125905424130181) (lf 6510223439) (lf 13577312604388730732592) (lf 3359103)))) (node (node (node (node (lf 9798992004) (lf 1245208) (lf 9798992004) (lf 9798992004)) (lf 10920940888539839889416) (lf 1080987069898670284) (lf 1007667)) (node (lf 113810124972175) (lf 3288670225) (lf 14967087323) (lf 141304358985967)) (node (lf 17044108140563) (lf 8389107757) (lf 140202833862863) (lf 3309863)) (node (lf 8117288054694580748428) (lf 1477237857751449608) (lf 62129722662989) (lf 3277149))) (node (node (node (lf 1105927) (lf 1294366) (lf 1105927) (lf 1105927)) (lf 483373) (lf 51132995510293) (lf 7852564533)) (node (lf 7674638256168252850312) (lf 12148170899) (lf 68725987057749) (lf 17249050865)) (node (lf 711652314142883974) (lf 4228243487) (lf 1585320401457348688) (lf 3391797)) (node (lf 8191075032088930599054) (lf 14832771277) (lf 130307497500845) (lf 3506533))) (node (node (node (lf 1122313) (lf 125356405981236) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 990910679573102740) (lf 16980599003)) (node (lf 15944596496403) (lf 103916265447589) (lf 123709890928845) (lf 3482023)) (node (lf 119309428007063) (lf 6778626117) (lf 9445746396616225063072) (lf 3211591)) (node (lf 1351717) (lf 7449731087) (lf 17114718383) (lf 3359091))) (node (node (node (lf 92919001391241) (lf 125359358771296) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 999917878962077846) (lf 139105067180221)) (node (lf 117108257235091) (lf 16845873339) (lf 53332690001999) (lf 3473689)) (node (lf 87421711769747) (lf 47834057990151) (lf 1062975421309026468) (lf 3211601)) (node (lf 125906229436549) (lf 6510223437) (lf 141303419347121) (lf 3473791)))) (node (node (node (node (lf 4630683653) (lf 131951596797976) (lf 4630683653) (lf 4630683653)) (lf 101716168335525) (lf 6107603027) (lf 111830139851395718072385586)) (node (lf 1187857) (lf 91882494582086001678942224) (lf 16846151899) (lf 140204578693311)) (node (lf 47830433718279) (lf 139100906021045) (lf 122610245099679) (lf 3424553)) (node (lf 8117414157133615890572) (lf 1695949) (lf 68726792429645) (lf 3375457))) (node (node (node (lf 2617434119) (lf 125354929586206) (lf 2617434119) (lf 2617434119)) (lf 1532077) (lf 12544308434414017740820) (lf 2097368)) (node (lf 1812127763) (lf 33538661834789) (lf 68725987057693) (lf 1157564759124345056)) (node (lf 963857191810515078) (lf 140200551866527) (lf 123710025179345) (lf 3522869)) (node (lf 8191210140077751713934) (lf 15906480325) (lf 1135037413527748780) (lf 3309933))) (node (node (node (lf 22541666164741) (lf 1736788) (lf 22541666164741) (lf 22541666164741)) (lf 15906349229) (lf 12617996332616565440534) (lf 16846119099)) (node (lf 46732801122323) (lf 846777897163571348) (lf 139103322218653) (lf 3383707)) (node (lf 119309428007061) (lf 55531042086981) (lf 1876069) (lf 3424585)) (node (lf 55528088969221) (lf 14027448463) (lf 62129856946257) (lf 3219847))) (node (node (node (lf 9887797121270329483268) (lf 138553766936676) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226791) (lf 119311441764505) (lf 1153060609606910140)) (node (lf 86321931657349) (lf 12550824091) (lf 53332689936415) (lf 3277083)) (node (lf 981886983818403986) (lf 14430036103) (lf 15973761222) (lf 3424597)) (node (lf 1026919682631049348) (lf 7584096337) (lf 1153054011731607728) (lf 86871082516496)))) (node (node (node (node (lf 11074084997) (lf 98966515908636) (lf 11074084997) (lf 11074084997)) (lf 101716705222821) (lf 14430150867) (lf 1859795)) (node (lf 88520417992841) (lf 132503030833321) (lf 9224371956933029675162) (lf 1153061708313116862)) (node (lf 10256777031044682629126) (lf 139100905971869) (lf 140202699579551) (lf 3162411)) (node (lf 10551960982613777399822) (lf 1679437) (lf 139104396091621) (lf 3490145))) (node (node (node (lf 10134560903) (lf 117659019165736) (lf 10134560903) (lf 10134560903)) (lf 3288703013) (lf 119311307530389) (lf 17181638840)) (node (lf 12013707411) (lf 11363716799950764785684) (lf 105181121531399715726917660) (lf 3227907)) (node (lf 153933305790484) (lf 4228358193) (lf 141302345474265) (lf 3350935)) (node (lf 88521357598865) (lf 8707854109071898083468) (lf 62129856700463) (lf 3342703))) (node (node (node (lf 1677860873) (lf 1966192) (lf 1677860873) (lf 1677860873)) (lf 3288719399) (lf 119311441748167) (lf 14020088513050675347516)) (node (lf 46730922074117) (lf 101716973658265) (lf 139103053652125) (lf 3522833)) (node (lf 7969714099905612644488) (lf 125907840311429) (lf 107598678076773038304280612) (lf 3162443)) (node (lf 99517413531813) (lf 16040845519) (lf 13577312605488510992464) (lf 3441021))) (node (node (node (lf 95118293082253) (lf 139654889193596) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 15101272277) (lf 2089087)) (node (lf 117108257235077) (lf 4094124085) (lf 52232641437727) (lf 3440925)) (node (lf 10478020865789331144716) (lf 7047094343) (lf 130857051930790) (lf 3359063)) (node (lf 161631296610310) (lf 101553901350691461298487312) (lf 958547) (lf 123154966773776))))) (node (node (node (node (node (lf 1106053) (lf 86871619387416) (lf 1106053) (lf 1106053)) (lf 1384489) (lf 123709085556881) (lf 974899)) (node (lf 918828892453707908) (lf 3288703017) (lf 6241869851) (lf 14093884496544902398014)) (node (lf 6641530511650192507012) (lf 4094074909) (lf 123710025162959) (lf 3309861)) (node (lf 88521223348365) (lf 1477237857751449668) (lf 1621357445551783976) (lf 3539287))) (node (node (node (lf 13221666949) (lf 138548935098396) (lf 13221666949) (lf 13221666949)) (lf 828759099802173576) (lf 14698569875) (lf 8389566549)) (node (lf 7674566190327676371080) (lf 3959857203) (lf 68725718605909) (lf 17249067249)) (node (lf 118207768879239) (lf 1564735) (lf 9371950412022486253726) (lf 3522863)) (node (lf 105014032031887) (lf 7315497029) (lf 132507057627309) (lf 3391845))) (node (node (node (lf 13355901063) (lf 1474612) (lf 13355901063) (lf 13355901063)) (lf 11879686309) (lf 990910679573217428) (lf 8523833435)) (node (lf 14161240211) (lf 101716973740197) (lf 139103053766869) (lf 3350935)) (node (lf 101715631349911) (lf 21475328048) (lf 9445746397716005191840) (lf 3506497)) (node (lf 123705863938193) (lf 5436465167) (lf 140203907735759) (lf 3482023))) (node (node (node (lf 84122371432581) (lf 125358687682646) (lf 84122371432581) (lf 84122371432581)) (lf 7449600047) (lf 999917878962176198) (lf 141304224768237)) (node (lf 83418980840616371454885892) (lf 12819341499) (lf 53332690034775) (lf 3375385)) (node (lf 10404224882845128286226) (lf 1630279) (lf 129757741859012) (lf 3342667)) (node (lf 99517413499013) (lf 7583965263) (lf 141303419363565) (lf 3383707)))) (node (node (node (node (lf 2483101701) (lf 116558433779736) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331929608) (lf 1080978823360118928) (lf 811091)) (node (lf 113810124955783) (lf 7583703081) (lf 14832853203) (lf 141304358985951)) (node (lf 47830433718291) (lf 8389107741) (lf 123710025097375) (lf 3326247)) (node (lf 8117414157133615939732) (lf 1477237857751433224) (lf 62129722662957) (lf 3342685))) (node (node (node (lf 1543577607) (lf 116558836432926) (lf 1543577607) (lf 1543577607)) (lf 483375) (lf 12544308438262509879364) (lf 7852433461)) (node (lf 7674638256168252833928) (lf 12550824083) (lf 53332555767837) (lf 17249050849)) (node (lf 963857191877664914) (lf 8523341871) (lf 193520556818524) (lf 3424565)) (node (lf 8191210140627843104918) (lf 15906513101) (lf 139104127393965) (lf 3539301))) (node (node (node (lf 22541666164743) (lf 131953475846196) (lf 22541666164743) (lf 22541666164743)) (lf 12684992677) (lf 1761367) (lf 16980598971)) (node (lf 29138736029715) (lf 103916265447573) (lf 123709890928797) (lf 3514795)) (node (lf 101715631349909) (lf 6778691653) (lf 1859683) (lf 3227975)) (node (lf 29140078370853) (lf 100949364644900102929432590) (lf 16040714415) (lf 3252619))) (node (node (node (lf 684626317392527492) (lf 131956428636256) (lf 684626317392527492) (lf 684626317392527492)) (lf 12819243183) (lf 999917328870719638) (lf 141304224653533)) (node (lf 99516339626131) (lf 12819325107) (lf 69825498701911) (lf 3490073)) (node (lf 102815008792731) (lf 1468220762757849094) (lf 129757741613220) (lf 3342673)) (node (lf 810742502202318980) (lf 7583965261) (lf 1153054011731837136) (lf 3506559)))) (node (node (node (node (lf 4630814725) (lf 139648178307096) (lf 4630814725) (lf 4630814725)) (lf 101716705222823) (lf 5704933395) (lf 2056419)) (node (lf 44533509398537) (lf 97318524493969) (lf 14967070875) (lf 1153061709118554334)) (node (lf 47830836371475) (lf 139100906021021) (lf 140202699612319) (lf 3457321)) (node (lf 1302559) (lf 1794253) (lf 68726792429613) (lf 3408225))) (node (node (node (lf 4764917767) (lf 131951999451166) (lf 4764917767) (lf 4764917767)) (lf 1532079) (lf 102762974726246480931749908) (lf 2097336)) (node (lf 82814444134824463330082835) (lf 29140480991253) (lf 68725718556749) (lf 3187075)) (node (lf 1253401) (lf 140200551768223) (lf 141302345490649) (lf 3211583)) (node (lf 88521357631641) (lf 13758931085) (lf 1957999) (lf 3211631))) (node (node (node (lf 1677795333) (lf 1753174) (lf 1677795333) (lf 1677795333)) (lf 15906218125) (lf 12618104422856248672278) (lf 1144052860663316666)) (node (lf 29139004497941) (lf 828761849185206420) (lf 139103053717709) (lf 3178765)) (node (lf 119309428072601) (lf 55531042021381) (lf 59930430971941) (lf 3457353)) (node (lf 55528894341157) (lf 14966972615) (lf 62129856946225) (lf 3375485))) (node (node (node (lf 9887797121271134814221) (lf 139653278580836) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 11745419407) (lf 15101272279) (lf 1153060609606779068)) (node (lf 99516339658901) (lf 16845856923) (lf 69825498701855) (lf 3293467)) (node (lf 981886983952621714) (lf 117661570228358) (lf 15973761190) (lf 3473749)) (node (lf 1368103) (lf 6510223377) (lf 1153054011597390000) (lf 92368640737296)))) (node (node (node (node (lf 13221568645) (lf 1277980) (lf 13221568645) (lf 13221568645)) (lf 101716168319113) (lf 14698586323) (lf 1859763)) (node (lf 97317584773263) (lf 132503030833297) (lf 1810525) (lf 1148555359906676926)) (node (lf 87421443301523) (lf 139100905906333) (lf 140202699514015) (lf 3195179)) (node (lf 10551960982613777367054) (lf 5436448837) (lf 132507057823949) (lf 3514795))) (node (node (node (lf 11208302727) (lf 125355600674856) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 121510599237829) (lf 2056315)) (node (lf 10403111059) (lf 11363716796102272647188) (lf 105181121517887267174711324) (lf 3252619)) (node (lf 1261021641035644936) (lf 175926021685296) (lf 123709890961569) (lf 3375425)) (node (lf 123705863954585) (lf 1695823) (lf 1648379043718479918) (lf 3375473))) (node (node (node (lf 2751602697) (lf 2064508) (lf 2751602697) (lf 2751602697)) (lf 4228259887) (lf 122610110881991) (lf 14020088513050675216444)) (node (lf 46732801155093) (lf 12416622761) (lf 9298167940976811344076) (lf 3391763)) (node (lf 7969822190145161576596) (lf 125908377182341) (lf 107598678058756990325784612) (lf 3195211)) (node (lf 125905692598437) (lf 16040714383) (lf 13577312605488510992432) (lf 3473789))) (node (node (lf 112710479126669) (lf 1450033) (lf 14564368537) (lf 69827243663423)) (node (lf 99516339626117) (lf 4094124061) (lf 69825364418591) (lf 3490077)) (node (lf 10478164998020038606868) (lf 5436399625) (lf 7584161893) (lf 3408215)) (node (lf 11745435815) (lf 132506252353743) (lf 958515) (lf 125353990062096))))) (node (node (node (node (node (lf 1204357) (lf 92369177608216) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 132505178579089) (lf 1007715)) (node (lf 87420906365063) (lf 62125695672361) (lf 6376087579) (lf 14093884496544365527102)) (node (lf 7822230218758660702340) (lf 8389107765) (lf 140202833862871) (lf 3211559)) (node (lf 121506840682637) (lf 1477224662940811272) (lf 1941613) (lf 3359067))) (node (node (node (lf 13221798021) (lf 139648446742556) (lf 13221798021) (lf 13221798021)) (lf 828759099802157192) (lf 981902380739747986) (lf 8389566517)) (node (lf 7674638247921714299016) (lf 3557187603) (lf 51133398294557) (lf 17249067233)) (node (lf 118208171532435) (lf 4228341791) (lf 1843297) (lf 3244337)) (node (lf 122608365592727) (lf 7315628109) (lf 139104127590605) (lf 3424613))) (node (node (node (lf 13356032135) (lf 116560312827956) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 972894631594852500) (lf 8523833403)) (node (lf 7748434236364146507923) (lf 101716973740181) (lf 121510733455517) (lf 3416479)) (node (lf 119307817394327) (lf 1613893) (lf 9445746397716005126304) (lf 3522881)) (node (lf 123705863905425) (lf 7449731143) (lf 140203907735727) (lf 3506545))) (node (node (node (lf 92918464454789) (lf 131955757547606) (lf 92918464454789) (lf 92918464454789)) (lf 7449468943) (lf 999917878962176150) (lf 141304224768221)) (node (lf 86321931657363) (lf 12685107379) (lf 69825498701915) (lf 3408153)) (node (lf 10404369013426366930962) (lf 5839118407) (lf 129757741858980) (lf 3359055)) (node (lf 125906229502117) (lf 5436465169) (lf 141303419363505) (lf 3408255)))) (node (node (node (node (lf 4630585349) (lf 123155503644696) (lf 4630585349) (lf 4630585349)) (lf 10920940892388331913224) (lf 1728595) (lf 811059)) (node (lf 927837190414786694) (lf 62125695639569) (lf 16846135515) (lf 141304358887647)) (node (lf 17044108140551) (lf 68723570810909) (lf 140202833862815) (lf 3375401)) (node (lf 8117414157133615939724) (lf 647245) (lf 68727060930637) (lf 3211615))) (node (node (node (lf 4764803079) (lf 117658348077086) (lf 4764803079) (lf 4764803079)) (lf 163831125229612) (lf 12544200348022960848916) (lf 8523800663)) (node (lf 1204243) (lf 102266662445202) (lf 68725987057741) (lf 141304224686305)) (node (lf 963853893275631750) (lf 8523341855) (lf 193520556818512) (lf 3473717)) (node (lf 8191210140627843104910) (lf 14027432077) (lf 1080994217999302828) (lf 3211625))) (node (node (node (lf 1677795335) (lf 138550545711156) (lf 1677795335) (lf 1677795335)) (lf 11611185293) (lf 52232641372183) (lf 17114816731)) (node (lf 46730922074131) (lf 101716973625493) (lf 139103322218701) (lf 3522821)) (node (lf 101715094446217) (lf 5704818693) (lf 23757357155) (lf 3375433)) (node (lf 55528357437477) (lf 14027448519) (lf 1144046262788145326) (lf 3449251))) (node (node (node (lf 756688309476966532) (lf 139653010145376) (lf 756688309476966532) (lf 756688309476966532)) (lf 11879702671) (lf 123709622509781) (lf 141304224653501)) (node (lf 117108525670547) (lf 12819325083) (lf 53332690001951) (lf 3522841)) (node (lf 120407194837147) (lf 14430101703) (lf 15235342503) (lf 3375445)) (node (lf 1026919682631073957) (lf 5436448785) (lf 1153054011731837104) (lf 3539327)))) (node (node (node (node (lf 78582687194285503361908741) (lf 86871887822876) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 97318121824393) (lf 6107619411) (lf 2056403)) (node (lf 10035244958226898321416) (lf 132503030849705) (lf 14698569883) (lf 1153061709118554302)) (node (lf 47830836371463) (lf 103915996946589) (lf 140202699579599) (lf 3506473)) (node (lf 52231030431767) (lf 1794255) (lf 13429734148748914294828) (lf 3440993))) (node (node (node (lf 4765048839) (lf 139648580960286) (lf 4765048839) (lf 4765048839)) (lf 12483674284) (lf 12544308438262509764628) (lf 17181638840)) (node (lf 10134659219) (lf 11363464594523139899412) (lf 51132995575837) (lf 3195139)) (node (lf 13745439023113) (lf 105015844126878) (lf 141302345490641) (lf 3244351)) (node (lf 88521357631633) (lf 15906611405) (lf 69826572574799) (lf 3244399))) (node (node (node (lf 2751537157) (lf 1835104) (lf 2751537157) (lf 2751537157)) (lf 8707709976289488437388) (lf 12618104419007622332438) (lf 2072701)) (node (lf 46731190542357) (lf 846776247694688404) (lf 121510330736797) (lf 3195149)) (node (lf 119309428007049) (lf 125908377247941) (lf 59930162274341) (lf 3490121)) (node (lf 55528894275589) (lf 16040714439) (lf 62129856716849) (lf 3391869))) (node (node (node (lf 9887797121271134789636) (lf 138554572243056) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040452263) (lf 123709622509721) (lf 1139548160517701820)) (node (lf 117108525703317) (lf 9224227824150620029082) (lf 69825364451415) (lf 3326235)) (node (lf 1286173) (lf 7047012421) (lf 15168225446) (lf 3490133)) (node (lf 25841275035655) (lf 7583965201) (lf 974965) (lf 1179664)))) (node (node (node (node (lf 11074117765) (lf 123155772080156) (lf 11074117765) (lf 11074117765)) (lf 828759099802173604) (lf 14295916691) (lf 1728691)) (node (lf 114910844559503) (lf 132503030800529) (lf 53332555817045) (lf 17249067261)) (node (lf 118207768879251) (lf 851282596235411612) (lf 9371954918371161194702) (lf 3244331)) (node (lf 88521357615255) (lf 6241787981) (lf 132507057823917) (lf 3539297))) (node (node (node (lf 13355786375) (lf 131952670539816) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 121510599237781) (lf 8523849851)) (node (lf 12013723795) (lf 93091568025196665124454420) (lf 123709890978005) (lf 3260675)) (node (lf 153933305790472) (lf 21475344444) (lf 141302345474257) (lf 3408193)) (node (lf 123705863954577) (lf 5436465223) (lf 17114734831) (lf 3408241))) (node (node (node (lf 2751668233) (lf 2080894) (lf 2751668233) (lf 2751668233)) (lf 7449485359) (lf 119311441649815) (lf 14020088513050138345532)) (node (lf 29139004465157) (lf 12416622745) (lf 8265136760400524181660) (lf 3277077)) (node (lf 7969822190145161576584) (lf 116561924366468) (lf 107598678076771388835266596) (lf 3244363)) (node (lf 99517145063557) (lf 8781650092566125265038) (lf 13577312605488510795824) (lf 3506557))) (node (node (lf 112711552868493) (lf 3288719401) (lf 15101272217) (lf 69826438225983)) (node (lf 117108525670533) (lf 8389107771) (lf 105785658223678075989245982) (lf 3522845)) (node (lf 10478164998020038557708) (lf 7047094341) (lf 62129454227497) (lf 3424599)) (node (lf 11342766215) (lf 123709085573265) (lf 1007735) (lf 131951059927056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba443ec7cf0f2d 0x3f40ef82d890ff 0x220631f868481fb 0x622441c41108a9) (w 0x10b2442c24d049e 0x1dd4443c6590c12 0x1ea436486cb0fb6 0xd342be85610f4e)) (q (w 0x182434248898b12 0x1f643d2488b8c06 0x178c2b087bf111b 0x11643018452911f) (w 0x1b94369877b08a7 0x22462778459827e 0x1dea449c4ef08a5 0x225e3a788958fca))) (q (q (w 0x1e5444cc7d90fad 0x14b444ec6591137 0x22862c984af113f 0x228e1da83b10321) (w 0x62c0c982e902e9 0x229e44a86e4914b 0x140c1cc48a988aa 0x184422a48ab8a1a)) (q (w 0x3bc00548ad8c0a 0x22be2218445004a 0x22c633886170889 0x2a459c4110861) (w 0x1f8a45ac0e901f2 0x22e63ea88b78fca 0x22ee08e81210015 0xaea45ec8990f7d)))) (q (q (q (w 0x17ec18288bf81aa 0x44444948c18c22 0x213c2cd884a9127 0x1f6439f48c3909a) (w 0x231e3e9875c918b 0x1e4a464c6490ce9 0x23363f188cb8fca 0x1f2c30948cf8a5e)) (q (w 0xcd411b46138da6 0x234634f86328f97 0x1572469c7cf0e59 0x1f643b848d58c1a) (w 0x1dea46cc79511af 0x236e22888cb9196 0x1d1446ec79d0f35 0xd04470c52f11bf))) (q (q (w 0x2396462872a91c7 0x1bec473c7cf0ee5 0x1a0237dc17f086a 0x23ae22888e98c12) (w 0x19ca476c7d90f29 0x7fc02448ef8c92 0x23c63f2873c8093 0x6a208cc6e10231)) (q (w 0x76c11b48f3836a 0xb042fe82b691eb 0xb063f287bc856f 0x19e22fec6070ab9) (w 0x1e4c29748f78b36 0x1e443b148f98da6 0x23ee11783910e42 0x3c447ec2ab05a5))))) (q (q (q (q (w 0x2406078800a91ff 0xf2e1e483cb11d5 0x10be21785fb086d 0x23ae24e82f90ce9) (w 0x1c8e11786c50e45 0x1572481c41b0889 0xc6c33a49058c1e 0x24261928342920f)) (q (w 0xe62485c4d90889 0x1caa486c4c709ae 0x168433c490f8fb2 0x1cc2489c4db1223) (w 0xaf448ac7770f3a 0x1f143ba49178866 0x157421989198f52 0x247646c85309237))) (q (q (w 0x1f8c3b8888b0865 0x1e4c3ca86d30d8e 0x23c647887e2923f 0x23941a249218686) (w 0xafc30884349247 0x249e48e8436924b 0x1dda494c619120d 0x18b448b492b8f3a)) (q (w 0x24be34f8634925b 0x20c2498c2dd0c69 0x19e2499c1c3036a 0x191434249358b0e) (w 0x24e6325849a926f 0xe6249dc49d0ce9 0x1844219493d8992 0x1c86390822e927f)))) (q (q (q (w 0x1a0c160c2c10fc5 0x250e0ff82249283 0xe624a2c4d3120d 0x252624589478762) (w 0x5c621281710935 0x1096092811f0015 0x17ba0bfc4b302fd 0x247c297494b84a2)) (q (w 0x8d4157491f89ea 0x253e46987da929b 0x12cc187865d0576 0x22ba4a8c62701aa) (w 0x1f3c3ed490d921a 0x25564a7865c92a7 0xada4abc1031201 0x248e0e8828d1246))) (q (q (w 0x1aca4acc4b30cb9 0x2a4adc5b30be2 0x257e07d895d81d6 0x258643386a510d1) (w 0x25824b1c56710c9 0x1974331863f0b12 0xd6424784e092c3 0x25962238445121a)) (q (w 0x47c21282af0c42 0x252422249678286 0x257e4af8949888e 0x8d4249868d0ca9) (w 0x21862b388608d1b 0x1a741ae835912b5 0x2c0818965088e 0xd6620d8463024e)))))) (q (q (q (q (q (w 0x25a620d895f08cd 0x106c0a189650849 0x259616f8844884b 0x8d44b3496b9016) (w 0x25b620d820312d2 0x111415786670c41 0x106c4b48143023e 0x3cc073800a8ccf)) (q (w 0x231646287d692df 0x1f643884971867e 0x25d6079816092e7 0x25de38987cf0e81) (w 0x147a4bcc3b30b61 0x6c40d483d5092a 0x147e14683448353 0xae24bdc6530c41))) (q (q (w 0x189c18784b312aa 0xe4446387b492ab 0x25fe196897d8b7a 0x11c1ba841b1219) (w 0x260e3e7877e9303 0x261e22889858fd2 0xd0a4c4c2b112d5 0x1f3c3a9498b865e)) (q (w 0xe2c4c7c797131b 0x1a524c9c52f1323 0x1f3435d49958c92 0x2666001871f132f) (w 0x15942b482510b61 0x92c12882269337 0x1954310499d8b62 0x268618c8236933f)))) (q (q (q (w 0x1f044d1c7cf0e25 0xc4e18989a0934b 0x1d4c36487970a5d 0xc4cb875e934f) (w 0x227429549978722 0x1b1c3eb865c913b 0x14c444d865c9353 0x26b647a82d49357)) (q (w 0x11424d7c35d1335 0x14c24d8c62f09da 0x1f643a849b38f2a 0x23e43bd49b58ee2) (w 0x26e646c842c936f 0x26ee0b784c90935 0x159a4dec2a9046d 0x193431049bf8b4e))) (q (q (w 0x8dc4e1c2ad1383 0x159c1ad81dd0016 0x6c21adc5a70aca 0xc7411b49c5836e) (w 0x136c49e431d862a 0x16b401283ba927b 0x2e41cc82370016 0x64c0c7816f02da)) (q (w 0x5c24e3c93d063a 0x1e41cc800b0c96 0x271e49e89c700fa 0x8dc005802304ad) (w 0x64c0c7864d0172 0xeb41d7809f0cee 0x24418e89c70816 0x27e49e8275011e))))) (q (q (q (q (w 0x14bc1d7c8cd0d09 0xce24e3c32f09ea 0xbbe0d881ab05de 0x25e2361c6c50d85) (w 0x89c2b4824b0bd6 0x1b1616e81e10ace 0x1acc157864f0c41 0xd7c00385b10466)) (q (w 0x1b141cc899b0842 0x188417582d092f3 0x89c14d82370552 0x272e30685589393) (w 0x1b1c3b887a5085a 0x273e46e852a939b 0x10b44e8c3470ac9 0x27563ca852c93a7))) (q (q (w 0x1e0a4ebc8950fa9 0x1b1c4ea47838f3a 0xb8a4ecc65d0fae 0x3b447e49db858a) (w 0x277607e800b11fb 0x15fc4efc1d10411 0x278e24b862093c3 0x1dec36987930a59)) (q (w 0x279e31789e588a2 0x14b24f4c4ab0822 0x74444449eb8956 0x27be4b5863893db) (w 0x10c24f8c64b0c41 0x27ce31684ad01c2 0x19341cc85ad046d 0xc7433c86750c96)))) (q (q (q (w 0x120431949f5927a 0x27e64b5863493ef 0x1caa4fdc63f0cb9 0xfcc29748ed91da) (w 0x226e44d853093fb 0x16042ae49ff8cb2 0x237c19f4a0183a2 0xb744224a038a5a)) (q (w 0x281e2088854940b 0x1962504c45d0c65 0x10c43b986c90fb6 0x21642c4885a9417) (w 0x18cc22e8480941b 0x1972507c4290a4e 0xcfa508c30712e2 0x284e15d88e591ca))) (q (q (w 0x211250ac3f30a61 0x284625586251422 0x17bc1e785a50731 0x3744224a178be6) (w 0x80c16e8a109433 0x18f419282730c6a 0x11c50786950d36 0xc1c4ec4a0f8ae2)) (q (w 0x17cc12585ec9423 0x194413983369437 0xdd41ea86950d36 0x282434d4a1d808e) (w 0x28265048694943f 0x287c139833705e2 0x18ca50ec195143a 0x16244304a2188e2))))))) (q (q (q (q (q (q (w 0x18f43eb865b0b0e 0x146c39f86950d8e 0x20b43138307067e 0xb741098a21108e) (w 0x287c19282730406 0x258a416c0470c6a 0x1f5c32d85870b12 0xc1c19f873f0d8e)) (q (w 0xb7410988490c4e 0x18f419282730406 0xdd41ea86950d36 0x11c50e882d0c6a) (w 0x161c2b38a0c905b 0x1cfc36387d70cb6 0x211e3138307067e 0xb741098849908a))) (q (q (w 0x18f419282730406 0xdd41ea86950d36 0x20b422685d1008e 0x20b62b8856f0c6a) (w 0x1882430c28d0685 0x258e139833705da 0x28762f68a1b0b65 0xf54290849112c5)) (q (w 0x194419b44918d2a 0x2132248c2730922 0x84c10a8a17108e 0x193c11b863505ba) (w 0x211e02382030c7a 0xdd24b1ca17046d 0x289634a8a2387aa 0x9cc2488333108e)))) (q (q (q (w 0x11340238527064a 0x9ac10a82028923 0x289e511869a908f 0x15c422680470922) (w 0x1246507882d0ade 0x193c328821512c5 0x9cc43186950406 0x11c50f8a2108ba)) (q (w 0x28a6328823692c7 0x17cc50d869504d6 0x219c1ba83cf07aa 0x124431a863312c6) (w 0x15c40238a0f105a 0x20b6462865a8923 0x258e1838627068a 0x832507c2150541))) (q (q (w 0x1d5c3668717051a 0x28ae2c183f30716 0x20ec4338a2d80be 0x264a518c5f3145f) (w 0xd941f9805f0b06 0x28ca51ac8391467 0x17cc42d4a3389da 0x28d451bc375079e)) (q (w 0x13b4023820304d6 0x196c2e9852e946b 0x1f8c3eb879b0d02 0x1d1436986c70d9a) (w 0x28e631f873d0e7e 0xc1c2c8c5910cb5 0x224608888909477 0x28f62b88a3510a9))))) (q (q (q (q (w 0x17cc51fc26b0405 0x290e3ce87569483 0x290443c4a458e2e 0xdd41e7805f1456) (w 0x7d41b28a3d1086 0x196a51ec571008e 0x1f8c3eb86810baa 0x1e4c3ca86d30d8e)) (q (w 0xfcc51c852f068a 0x18fc4228627060e 0x28dc42f84ed0c5e 0x215451e82dd042a) (w 0x1bba51cc571008e 0x28f60a086ef8da2 0x28e4520ca2110a5 0x4fa51cc4911016))) (q (q (w 0xfe42974a478212 0x28e651c86349493 0x10b2525c34d085d 0x35c40d4a4d869a) (w 0x29461f08530949f 0x10bc529c8e70fb5 0x15a42c383470cb2 0x10c252ac6250ace)) (q (w 0x1f6c3bb865d0c12 0x1cb439886c90d9a 0x1f7c4958a4a94af 0xc1c52a865d10b2) (w 0x18d4109885f0c7e 0x37425586250ade 0xa52cc931108a 0x295a52dc6bd0d76)))) (q (q (q (w 0x295443a4a578c4a 0xadc30581cb03a2 0x18941838a570576 0x1dcc2184a558956) (w 0x1f6c3088a5d8d92 0x189452b865d0576 0x10bc4da838694bf 0x1b1c373814094c3)) (q (w 0x15bc52a884294c7 0x202c06e849114b2 0x25cc3b84a559472 0x1604217820b12e7) (w 0xc1c52f4a65869a 0x202c06e84ab14cf 0x295652a863f1472 0x2c32a8499018d))) (q (q (w 0xb1416781eb0c42 0x80c1718a69846a 0x16ca535c6350cae 0x29b62f785f3075a) (w 0x29be41e8a2d10e1 0x29b2538c5810711 0x80c537823104d6 0x16244ff4a7383ea)) (q (w 0x9ac536883f07e6 0x210c31f82030462 0x17bc42d49ff8cae 0x9f42ac85870b12) (w 0x1c5c216820d0c1a 0x1b1c36687710f4a 0x16041c487510eae 0x29cc1a689ff00be)))))) (q (q (q (q (q (w 0x12ac312865703ea 0x161c535856693ff 0x221a539c63f0cb2 0x159c2b48587068e) (w 0x29cc428820314d2 0x189432b87710fae 0xf842f94a738956 0xecc1c385b114eb)) (q (w 0x9ac2b38569068e 0xd941018a6b0462 0x1d4402f8657008e 0x116c22f8a730d8e) (w 0x149c21486330902 0x296452a836513fe 0x15bc2488a391016 0x296441c80470ae2))) (q (q (w 0x18d440584911472 0x27a627689e88923 0xd7a4ffc4ed10a9 0x17c40f58a558752) (w 0x296632c85870ace 0x1b1c53486e7148d 0x19641cc87d70842 0x15942b485870b3a)) (q (w 0x29a631f867b0cae 0x424271840f08cd 0x1dcc09f852d085a 0x1b1c36486e70f2a) (w 0x2964535c7d70fb6 0x20e402f8a69068e 0x10a431f820305c6 0x295252cc4ab0c4a)))) (q (q (q (w 0x159c2f88a55804e 0x25ee210897a94d3 0x167c2ce82370732 0x29de534856494e7) (w 0x296253cc02703d9 0x19ec32b86b3147e 0x29c251fc6310a4e 0xd344254a5980be)) (q (w 0x299e06e8a6694e3 0x1b242f8879714a1 0xe2432c87530b0e 0xd9402f858114d6) (w 0x1eea528c4ab0c4a 0x294442c4a6b8e46 0x17c253dc63f1072 0x196453ec3e10b0e))) (q (q (w 0x1e543ed8a7f8a62 0x1dc43b986c70d92 0x4ea540c4ab0c4a 0xd3442c4a838212) (w 0x80c1358a7b150b 0x15bc2b88047147e 0x195c359880b06de 0x124431885270cf6)) (q (w 0xd1c2b48a70947f 0x299c5028a3e94f7 0x281640584ab0c7e 0x29fa1d2c3a50cb1) (w 0x1b1c36687d70f36 0x12ac312873f0e8a 0xe041058838947f 0x14c442281e106fe))))) (q (q (q (q (w 0x1f5c36387110f2a 0x15a42c381cb0cb2 0x18942b781f50aca 0x299c54283470956) (w 0x28621bfc4ab0c7e 0x2a0411b842f0552 0x12ac2f5859f14e6 0x159c1088a6894e7)) (q (w 0x10a40fe8a730aca 0x1fdc4e2882a94d3 0xe1c29683f509ea 0x1f5c36387510f2a) (w 0x207453b85870cb2 0x17c540842f01ae 0x20e413a827304d6 0x11c1b28a690406))) (q (q (w 0xdbc31f856f0ae2 0x1acc25586250852 0x117c293867b0cae 0x27161bf863908ba) (w 0x1c4e298887d0e25 0x1c62178c2f10c41 0x299c42247198da2 0x272243ec63f0956)) (q (w 0xe1a108c211042e 0x2a10bc531131e 0xb4c07e89c98556 0x1f5c32e82f914d3) (w 0x14c440e87950d8e 0x10bc1f080c901ae 0x18941088a810be2 0x84631f81fd0956)))) (q (q (q (w 0x1b243a9805f070d 0xf8429888390f2e 0x844101826b0be2 0xd9443e863908b6) (w 0x12ac2b78571008e 0x149c33d86570d66 0x7f411b421186fe 0x20e418b831110fb)) (q (w 0x15640e5858105b2 0x211442c881d0abe 0x183406480d70f4e 0x1f6c216842f0d92) (w 0x161c2f586591502 0xdfc4e28a670422 0x15c429386b3140a 0x19ec24886571016))) (q (q (w 0x84625586250c7e 0xdfe1f985830715 0x1b44399455f80be 0x26664cc822e8bd7) (w 0x744e2c3b306bd 0x1b142b38569140b 0x8d41014a7383c2 0xe54310865514ef)) (q (w 0x2c1af84230556 0x11c2b28567004e 0x2a1e4c7853094ff 0xa2c1fa8713040d) (w 0x1c4e02f8a2b0ffe 0x1fd41f9805b042d 0x9ac0538713107e 0x1944352823704ea)))))))) (q (q (q (q (q (q (q (w 0xea41da862114fe 0xd7c03784230556 0x72c0f081e70016 0x15942b38347004e) (w 0x29fe02381f506ca 0x1c4c29883f3107d 0x9d413580a71513 0x16c411b83b9075a)) (q (w 0x2a2e0fa86a50ca2 0x4fc0648109018d 0x16741cc84990282 0x210c02f837f10f2) (w 0x1b9c3a887951516 0x18f432c87d70d8e 0x1bc21182ab0c42 0x72c0f381eb0016))) (q (q (w 0x161c32b804706ca 0x20041fa82169517 0x17a442180a700be 0x9d413585b10d4a) (w 0x7401082030462 0x15a41a383b306be 0xd9453f8a731516 0x213210bc657008e)) (q (w 0x15a22f4c05f1456 0xaea539c1cb068e 0xc1c3058a7f94ae 0x299e06e862514ce) (w 0x1882545c62514fd 0x299a546c651055a 0x2a464228a8f8956 0x202c2b78211042e)))) (q (q (q (w 0x12ac312836f0852 0x299c40542178922 0x1c7c1174a938956 0xfcc54289268e3f) (w 0x2a5642d84ab0c4a 0x156254bca530861 0x2a042c38a998c0e 0xe0c421829f0be2)) (q (w 0x1b9c3d4814100be 0xfd436386cb1002 0x249c3b8877507c2 0x1a9443a834d086e) (w 0x12ac3128571152a 0x10de2c088708707 0x2a0602f837f0712 0xe0a54ac75f0721))) (q (q (w 0x85c248880b0422 0xc5c18882368707 0x29a616e8a691537 0xb6416981df1391) (w 0x2a7654d881c9393 0xbae30c82eb1359 0x7f416e8a9d1391 0x11c10149ad808e)) (q (w 0x1a941fa8800953b 0x14c41f080a71512 0x19743eb86c70f2a 0x188400d801f0c7a) (w 0xd940e582c903e2 0xbe4255862503ea 0x2a7413582750462 0x10b4304865c9513))))) (q (q (q (q (w 0x2a7e36387710fae 0x160402f83890ea2 0x189443a8843069a 0x18e416186209543) (w 0x2a8e34e845d08c2 0x4fc1f9805f107d 0x1b9c3ca81090a62 0x1f5c31886c708ce)) (q (w 0x1a34544865d05aa 0x2a8c30b86190c7a 0x2a741398aa10d4a 0x189432b836505f2) (w 0x1f0a544c0c90956 0x2a863cc87c38f8a 0x1a72551c5310bc6 0x18c416c4aa589c6))) (q (q (w 0x138c08481cb08ce 0x14b409f820b081e 0x1e5c3758717085a 0x1b2436586cd0ee2) (w 0x1d4c3aa87570d8e 0xd342c08a810ea2 0x17c35281f510e2 0xfcc543837e954f)) (q (w 0xe12553c05f154e 0x2aa62be8531131e 0x20f4555c3f3069a 0x18943528aa7107e) (w 0x9ac5284aa78956 0x21e416c86310406 0x19642ae85890396 0x1f5c21686090c1a)))) (q (q (q (w 0x1d4436387710f4a 0xd342c0805f0712 0x2a2455388751086 0x15c40238365135a) (w 0x32425586250ade 0xfcc55449ad81ae 0x212c53886a5109a 0xe0c10889ad10a2)) (q (w 0x124425582171526 0x249a108c80b06ca 0x213c314834d01ba 0x15f41c2421790e6) (w 0x1a7c43a4383869a 0x1a9443b484f90e6 0x1aac43c49ad8d3e 0x2aac4d6c9ad10f6))) (q (q (w 0x19245044a51909e 0x85c53a88769413 0x85450488731556 0x287c13982031262) (w 0x85e02383650c6a 0x210a53ac8470be5 0x1d4c49883850b02 0x1e5c06e86c910a2)) (q (w 0xd343148531124e 0x21e41f08a749513 0x21d431a8aab1512 0x11c1b28a51042e) (w 0x241c30c82d6842f 0x72c4288a518636 0x50410580c901ba 0x1b2c36686eb0e2e)))))) (q (q (q (q (q (w 0x16041c487550eae 0x27d40fe884300be 0x21ec43a8827069a 0x12b424e81f506ca) (w 0x1d5c504885c8eaf 0x27223abc36f0ae2 0x32406e885105ba 0x2a9e34f885e9513)) (q (w 0x15c410b875710ba 0x8dc2d58566842f 0x193c32882130732 0x117413986950406) (w 0x11c3198635143e 0x15a41d989788eaf 0x2aa610982190ace 0xecc1af801d12f1))) (q (q (w 0x8da4bcc5670ad2 0x78c0ee800b151a 0x2aa431c845b12f2 0x1a94516884103fa) (w 0xd9443d8757135a 0x15c402381f50a4e 0x270a3abc36f0ade 0x77400582370846)) (q (w 0x12b4493484183c6 0x21440c8862d104e 0x8431082a905e6 0xe641af8421004a) (w 0x169c1a38a89046e 0x19bc33686650b52 0x7f442085670ad2 0x1a7c1f98a2d1086)))) (q (q (q (w 0x11c0fa8365135a 0x85c3ab836f0ade 0xfcc493487b8852 0x166c1a384ad10f2) (w 0x15a4413862d01ba 0x84c4fa88510ace 0x25e631a81fd1262 0x159c2cd8a2d10f1)) (q (w 0x1b9a4e1c1f506ca 0x1592544c72b0fb2 0x21e453a859b14aa 0x25e442189c3145a) (w 0x1d5c43d86351412 0x11c0fa8365042e 0xdbc214856f0ae2 0xb2c12681ec842f))) (q (q (w 0x9c1af83b10cf2 0x84c4ed47578aca 0xeac053871290f7 0x25e633c85ef093a) (w 0x15844e1c88d0ea1 0x18a41a685811502 0x25e42c385a110e2 0x72c0f8801b003e)) (q (w 0x169c3ab4979945a 0xfe42be888e8eaf 0x25e43fa883f0522 0x6c314834d014e) (w 0x7c4537827504d6 0x19ac1dc83ad046e 0x7d42c385ad0b42 0x2992335c64d0396))))) (q (q (q (q (w 0x20fc411805f01ae 0xeac2f68a6f1556 0x1fd61b2849d127a 0x19e4165824d03dd) (w 0xe643ab866b0fea 0xd9443d86210c96 0x84c0e5842903ea 0x15c4319845b0c6a)) (q (w 0x7be405836f0ade 0x82a335c28d13c1 0x2a042c087590e32 0x1dc449f82bc8eaf) (w 0x50437386c70e56 0x17c2f4862d01ba 0xed403780a68bd3 0x216a3fac0270752))) (q (q (w 0x84c41c8365145a 0x202c0fa81ef0d56 0x223e00d806e90f7 0xd944bcca2d1071) (w 0x278640581f513b7 0x1d5a504c24d05a5 0x1d5e02f8a6f069a 0x1994101894d0c41)) (q (w 0x1c013856503d6 0x17a412889d0929b 0x17a60e5875703da 0x1fd441184ad0e25) (w 0xe6413a826b01da 0x192c101856505a6 0xaac31086650cd2 0x1d5c4a6800b0bd2)))) (q (q (q (w 0x7d41b289e1107e 0xdbc405856f008e 0x116c0f786ab0396 0x8da2f4c87b0c72) (w 0x1d5e0ed82ab1382 0x15743068a190865 0x1d4436387710f4a 0x2164314857d0706)) (q (w 0x1d5c3d2c3f3150a 0xd94005885b1082 0x7f40e5856f008e 0x78c3d2885a8eaf) (w 0x116c2f4875703be 0x7bc355887b0c72 0x7be40583650396 0x17a631680dd0579))) (q (q (w 0xf84493859b1509 0x85453a84ad0bde 0x1aac4fa8635103a 0x11c31680dd10b6) (w 0x15c4405836f03fa 0x29c431489268eaf 0x12b406b859b1186 0x29d440d85ef07c2)) (q (w 0x1aac31a89f5042a 0x15c40238757109a 0x7f4405821106de 0x1e96355885a8eaf) (w 0x18823abc7571262 0x2aaa3fac2d10cd2 0x210640e8859095a 0x272407e80250ad2))))))) (q (q (q (q (q (q (w 0x2c02383651342 0x11c3fa82ab0552 0x27e04f82ee8feb 0x1bac43dc7c50ea9) (w 0x27e0db809e9187 0x26e04e809b044d 0x12b41a385691041 0xfcc1c18531070e)) (q (w 0x1d5437486c90f2e 0x293a04ec6eb0d96 0x2740a046cb81ba 0xbb40d6409d8d96) (w 0x8dc326862105e6 0x27402582270532 0x149c047809f0136 0xd94023867b0ba2))) (q (q (w 0xbcc17681b28137 0xaba04fc64d0c42 0x1fc12b40c38186 0x192c1cc87f70532) (w 0x30c31086650cd2 0x27c19c82370366 0x1fe3fa867b0136 0x27418e807b04ad)) (q (w 0x26e14c82270096 0xb9c33b893d1081 0x26c11b864d0c42 0xcbc48f409b86ca) (w 0x20ac1f9809d8c5a 0xa40648845150a 0x2c1dc83b300ce 0x174411982ad0b5e)))) (q (q (q (w 0x27e24d83988053 0xa411b80c30b5a 0x26c33686650c42 0xa602381fd0ade) (w 0x126c31082f3046d 0xe6433686650b52 0x1fda04dc35b0ace 0x11c03f809b0052)) (q (w 0xa62b781fd0fea 0xe0c03fc8c30281 0x211442c805b01ba 0x1fd401483f90136) (w 0x18e422e845f08b6 0xdbc2b7804706ca 0x230c09d402983fa 0x21641f980dd0706))) (q (q (w 0x119c084809b108a 0xd1c493409b86ca 0xd6e4da843284af 0x26fc42c8a850706) (w 0xfcc1cc862d01ba 0x26c2078421108a 0xdbc2b7804706ca 0x269c1c1409b83fa)) (q (w 0x138c1b2885907e6 0x211404e882a88bf 0x12540c886cb07e6 0x841cc80250a26) (w 0x19bc336834706be 0x117c2b38569137e 0xa416e86310136 0x7bc1b784290ade))))) (q (q (q (q (w 0x202c10882170eae 0x12b448e842e8053 0x95a04dca7b1036 0x210440e8569095a) (w 0xfcc365809b0c5a 0x1d5c014893113ea 0xdbc2b7836503fa 0x2784014c1ef1016)) (q (w 0x17c03f837e8137 0x27643f853080ff 0x10ca0f7c5a90acd 0x18d210bc569068e) (w 0x35c53042578f4a 0x20e222fca85103a 0x127449e845f00be 0x188417182c30cea))) (q (q (w 0x16842cd83990c96 0x216c53a85ef07c2 0xdbc2b883650c62 0x95c023820304d6) (w 0x15bc40580290136 0xb0e30586848053 0xa422fc7a50c65 0x116c22f40298136)) (q (w 0x1b9a014c09b0052 0xb744ee409b91ae 0x844014885c88b7 0x84624086388053) (w 0x188222fc73f0689 0x1f1438a40c18182 0x17a22d6c6eb092b 0x176429846698bd6)))) (q (q (q (w 0x1b1c38887950412 0x10b441c8771051a 0x159c1a381cb03c2 0x18942c38a0d0aca) (w 0x28522ecc85b0956 0x1f5c3aac6c70f2a 0x1a7427189e48eaf 0x207422d820304e6)) (q (w 0xbe418685ff0c7a 0x17643ab86630cb2 0x15c4023884510b6 0x104425586250ade) (w 0x1766352836503ea 0x1974296863d1549 0x1b1c36687d70f36 0x1fd61a2873f0e8a))) (q (q (w 0x4ea2ecc5d910bd 0x1762420c4310136 0x1766547836513d2 0x247e36384e313a9) (w 0x217424885d910a9 0x80a2ecc80b0052 0x18244e9494d94d2 0x198c32e88650b0e)) (q (w 0x1f5c3b8862512c2 0x2686516884292c3 0x50421983810a5d 0x1b4c372876f0f26) (w 0x2a9c27689b10ef6 0x37431683650822 0x27560b783989383 0x1d044eec7cf0dd1)))))) (q (q (q (q (q (w 0x21524fac13b13c3 0x12c52349c19382 0x1fdc0db80ab0352 0x1e4c29783e107f2) (w 0x20ac3bd86d30dca 0xd9427689b110b6 0x218250cc85f0a4e 0x217c42d8839065e)) (q (w 0x224c3bd86d30e7a 0x9d4139826b1432 0x207418d845b0406 0x2704422804706ca) (w 0xa42ec869f0d56 0x279a22dc4111016 0x1b443bc486189da 0x218442f46d18862))) (q (q (w 0xd94208845b095a 0xa442a85d90d3e 0x1766368874688b7 0x26c2368c6490d2d) (w 0x116c4fb48618822 0xa629384290052 0x28c222dc1111055 0x27061b283cf06de)) (q (w 0x7d44e08a4106e9 0x202c0148571008e 0xd9451a89a093cf 0x28dc50cc44d03ea) (w 0x7f436889e7089a 0x15c4023827304d6 0xca453549e79016 0x1a0434282650b7a)))) (q (q (q (w 0x36402a8140945b 0x11c4f382029463 0x17cc1e78374946b 0x28de2268a369483) (w 0x1fdc1a3805b070d 0x6060c081b70892 0x207417781b309b2 0x20ac2078109064a)) (q (w 0x1144229888b1182 0x1f8c39587531126 0x1b4c36386c90ef6 0x14bc3c987950f2e) (w 0x18bc276884507e6 0xf641ea899510be 0x149c1b2848106ea 0xb7410a8a37089a))) (q (q (w 0x202c2b88047146a 0xe1e4f386350c66 0x21524f3c02910a5 0x18cc1c389e708e2) (w 0x28d62628398870f 0x28de22384450762 0x110c51ac4d51469 0x28dc05b800b004a)) (q (w 0xdbc238841b08ce 0x138c4ff8a47808e 0x293e20d846693ff 0x14ba52ac4d9115d) (w 0x1cfc3ca83450bae 0x2304340872b0d8e 0x1dec3f189b10c12 0x5ea460c3050c5e))))) (q (q (q (q (w 0x1b84039811b0166 0x1ad435c839b0daa 0x144c38d871d0732 0xcb4144882b045e) (w 0xb402d832f0652 0x50419f8345001a 0x1ba43a282b70276 0x1b2436686f90e56)) (q (w 0x1e543cb879b0d8e 0xc1406a83f30a5e 0x211442d836f148e 0x1aac4ff881d10aa) (w 0x22bc20d88548167 0x5ee02380b309b2 0x26c440e840f14a9 0x1e4c369877b1182))) (q (q (w 0x211442d83f30a5e 0x1aac023836502f6 0x202c1c389e713fe 0x6a40c081b282f7) (w 0x103c4458109064a 0x224c4d884531056 0x1b243bd87e30ea6 0x14bc3c987970da6)) (q (w 0xd9442a885b07e6 0x23020c0c4d90a4e 0x211442d83f311f2 0xf540c0881d0166) (w 0x5ec238837507b2 0x202c023836513fe 0x279c1c386ab0d3e 0x2722059c387154e)))) (q (q (q (w 0x5ee0fe82dd0626 0x7d41b289ad1342 0x11c4ab869f0cae 0x11c420d8a368303) (w 0x28cc42d422f86ea 0x7d41b28205145e 0x255c355822f06de 0x279c0598181008e)) (q (w 0x20fa0c0c80b070e 0x5ec0fa836512f2 0x279c05989570302 0x202c02383870d56) (w 0x112400e800a8167 0xb54113861f0556 0x255c4e481db048e 0x77c20f800a82f7))) (q (q (w 0x26f44ab82d50c42 0xe5c4a684e102f6 0xbac23883750726 0x7f416e89c90c72) (w 0x5ee02389570ade 0x60605985271072 0x21da117c35d0ad1 0x8bc4ad43879432)) (q (w 0x1ad6155869d0016 0x1ae600581eb12b5 0x4240d481830365 0x13b4448882b08b2) (w 0x216c352832310be 0x2154248805f13b6 0xd941ba83d510ba 0x5ec405804703ea))))))))) (q (q (q (q (q (q (q (q (w 0x8c40c085270166 0x60e1398275046a 0x11c420d890d0645 0x2cc023818306de) (w 0xd620c1c2350462 0x1e5c095853107c2 0x1ba431086c90556 0x4241cc813f091e)) (q (w 0x119c02f849d0762 0x106c4a48445088e 0x149c1b78a2108e2 0x2cc405856f0ae2) (w 0x8c40c0804712ae 0xe1a1acc26b04e6 0x28e434d89c11482 0xa42b881f50c62))) (q (q (w 0x11c1ba83d50166 0x9c00543879016 0x187c20f82d70dc3 0x1be64ab84450896) (w 0x187c15586e10891 0x1be41c382d305b2 0x2cc0bd804712ae 0x60c13582730a4e)) (q (w 0x1a7435c46f986b2 0xb4c16c86190556 0xb1435a46b98c6a 0x1a7435942c58c32) (w 0x111c2d986170be2 0x29a35ac02703d6 0x17c438980ab030e 0x7c420f84470ac6)))) (q (q (q (w 0x72c44786b50016 0xe1c31982c505ae 0x1be424e84e10d72 0x15bc2b881f506ca) (w 0x2cc0bd89571016 0x9d411881810a4e 0xe4c0c1826b04e6 0xdd41ea83cf072e)) (q (w 0x4fa0c0c04706b2 0x4fa0c1c34513c2 0x604101418780be 0x2cc023852702f6) (w 0x196a014c02910a6 0xa344b1417b860e 0x196c13e8a7c8303 0x1e4c3ea83450a5e))) (q (q (w 0x138c23342c58e7a 0x1e5409d852d0212 0x19743eb86c70dce 0x243440e80d50966) (w 0x106c42e8627060e 0x21721acc471008e 0x202c1b783590c7e 0xdd21acc9e70166)) (q (w 0x17443594387808e 0x1ad6059867b0a4e 0x5b432a80c30c41 0xe5c1ec83d50366) (w 0xc944a8881d070e 0x20ac20786110212 0x224c4d884531102 0xb14369877b0fc6))))) (q (q (q (q (w 0x13b435a885b060e 0x189c31f88550c5e 0xd9433d835910ba 0x2cc405856f0ae2) (w 0x6dc3fb43598052 0xd1419282910362 0x4243668745067e 0x1ad629784530f36)) (q (w 0x26bc1488a0d12c5 0x5ac0db800b0fee 0x1a740d981b10c7a 0xa37cc85b10ba) (w 0x1d7c35e86bb1462 0x1e6c29884af0722 0x1d1436486cd0dd2 0x1be4192833f0e82))) (q (q (w 0xc1c084810d0226 0x1aee42d83f310ba 0x6dc03d82990159 0x4fc025805b0fee) (w 0x8dc3a086c90dd2 0xa661928333067e 0x1fdc02d82910305 0x4bc05e81af036e)) (q (w 0x139435d82990df2 0xd94449882b0d6a 0xfcc42a885d060e 0x1ec054418390b6) (w 0x1fdc4158a29036e 0x9f414884ef0d3a 0xcfc1a2852f064a 0x1dec369873d0f26)))) (q (q (q (w 0x215442e83070306 0x19720c1c85b07e6 0x1ad615d82998c16 0x1aee363872b0fae) (w 0x35425985310f2a 0x25e40fe8183103a 0xf3c1b783d507e6 0xd941c983bd07b2)) (q (w 0x15bc2b8804703ea 0x2174183885b0c4e 0xc9439f833e8307 0x18f4395869d0d8e) (w 0xc1c31389510576 0x29c3fb46bd81aa 0x25413e83e100e2 0xd14298817f0096))) (q (q (w 0x1cfc3ca86fd0282 0x1f7c36386cd0dce 0x1caa04ac4b30fae 0x189c15d86bd123e) (w 0x1af625980d5060e 0x5a436a87d10de1 0xa241f8848700e6 0xadc0bf817d001a)) (q (w 0x5041a285310a5a 0x1cb437e8093032a 0x244373873f0f2a 0x1b243668275011e) (w 0x1f6c3ef80950d8e 0xa9c152865d0fae 0x35425986bd0c16 0x2602006c3070c4e)))))) (q (q (q (q (q (w 0x3440e838708e2 0x217c352885b0306 0x202c2b8804710ba 0x361ac89e70166) (w 0x4fa039c9b708a5 0xd74225408f9186 0x195411985b28123 0x2112049c6a50be2)) (q (w 0x1a72006c029001a 0x28a411b80298666 0x34248885c812b 0x28841ba400d8166) (w 0x32451e879e8167 0x1cc435a417f8a5a 0x27ba0c1c6270fbe 0x3409a835988fa))) (q (q (w 0x121e4b2800c870f 0x216c43083f3136d 0x217c248c4ed10a6 0x1a7c355847910aa) (w 0x2174006863906ca 0x4d44fc8387090e 0x11e431c4387801a 0x1e743d585608d6b)) (q (w 0x1b1e03280a48d7b 0x28aa364c4270c41 0x219c3fc86cd80ba 0x291433546d39076) (w 0x11f431c46d58706 0x216c1f986d48dd3 0x1bc653c85648dab 0x15a237cc5a7137e)))) (q (q (q (w 0xabc00381ed06be 0x1be41cc864b0c42 0x1bf421083988dfb 0x13d441546f98df2) (w 0x7d436a88588dfb 0x199c37c86ab06ca 0x80c11882350c66 0x11e431c82e1008e)) (q (w 0x18cc33388530562 0xb840238203046a 0x20e415884790c72 0x11e41b7863905c2) (w 0x199e1c3800d0ade 0x2aa248c3650921 0x124442a46d580d6 0xb8431a86ab0dd2))) (q (q (w 0x238a248c667001a 0x20744158305065e 0x1fdc05581c10376 0x28ac1f9804b00ba) (w 0x216c42a828d09da 0x1be61ec83cf06ca 0x1be4389c6ab0be5 0x1244101883904d6)) (q (w 0xe1c006857103ea 0x11c3338375079e 0x21e43668800870f 0x55c42187130156) (w 0x18cc170884702aa 0xe1c5538635132a 0xdd41ea83cf07b2 0x11c1b281f50cce))))) (q (q (q (q (w 0x27ca1c3c00d0ae2 0x124620884ad123a 0x199e0b980c50c41 0x29fa1c3c38710b9) (w 0x1be6313830f01c2 0xae238dc6271421 0x162432c471d91ca 0x1cb623c88548e57)) (q (w 0x119c210842302e5 0x6c40d981b510aa 0x80c11a827504e6 0x11c396863905c2) (w 0x138c276882b02e7 0x23cc40e475f801a 0x188415180c30df2 0x20ac0b984610d1a))) (q (q (w 0x80c11a827504e6 0x11c23c863905c2 0x215425582b10cae 0x118653585bc82e7) (w 0x174c18083c304ca 0x14ac34088810486 0x1e4c3f486590cba 0x1dfc3f287cf0faa)) (q (w 0x189c31788610ef6 0x5cc121c4ab0c7e 0x342b783650ebe 0x1ba44294173870e) (w 0x199e32a86668ba7 0x1266333849913c5 0x6cc0d880c3036a 0x20ac11a827504e6)))) (q (q (q (w 0x11c2e982e10406 0x25a442941b38562 0xf54023837508f2 0x1d7e17086e88ccf) (w 0x342b786670365 0x5ce0b983870cae 0x267a0d9c36f12d1 0x127432c4667855e)) (q (w 0x1f941ae87d50896 0x114c415877b1176 0x18fc313836509da 0x161c2d988550212) (w 0xdd41c983cf0be2 0x50c02388470cae 0xdbc20d89668ef7 0x1acc11882350ef6))) (q (q (w 0x11f437482e10406 0x149c2b8856f008e 0xac41c38657001a 0x1954364477b82e6) (w 0x6bc157849902de 0x9cc4158123023a 0x514101823504ea 0x516158865705c2)) (q (w 0xbd617a82f30c41 0xbd40d782ed05e1 0x6be08e84270cce 0x20ba121c4ed0485) (w 0xe5c1ec8243035e 0x18e423c814706ea 0xd943bd8853028a 0x195c006856f008e))))))) (q (q (q (q (q (q (w 0x5160b982b1070e 0x11c0a3c4631445 0xb120a2c173028a 0xc1c1978685116e) (w 0x149c35988550c5e 0x13d431f86270cae 0x5ce0a283870ae2 0xcbc4298a3f067d)) (q (w 0x211c359896d060e 0x11e41b7863905c2 0x11c31f814502e6 0x3429385710ade) (w 0x217c15883870cae 0x1ddc3ce8182828b 0x236a0b9c9f301c2 0x13bc38d852d0bfe))) (q (q (w 0xe1c25583650822 0xc1c3aa8960835f 0x15bc0d7824390ce 0xe1c25581450d4a) (w 0xe44463878e835f 0x1e436342c589fe 0x90e255824285e3 0x91c174c2e90641)) (q (w 0x118e05481930316 0x28a40ac82ad0181 0x9ac0508a0f046e 0x27b441440a18d4a) (w 0xc840c6816b1066 0x284055806b14ee 0x118c03d85b10aca 0x25bc178800b06be)))) (q (q (q (w 0x1a9431382b10cae 0x28ac40c40a18852 0x252060c04b00d6 0x2ac052826b0492) (w 0x194401440958182 0x306034800a8053 0x2c45d816b0355 0xf541e783d905e2)) (q (w 0x205c1f984908357 0x9260dd81c1106a 0xc1c20884ab02e5 0x208c0d5883482e7) (w 0xe4c02380a08357 0x205a050c3d9079e 0x5cc0d580a1012a 0xf3c1ec84dd0492))) (q (q (w 0xdd41c9839707aa 0x15c4023836503ea 0x12ac21486570a4e 0x51435281af0486) (w 0x2561c3856f001a 0xc943fe82910681 0x18f41a3869d0aca 0x198c32e842d0b0e)) (q (w 0x1f643a287df0ee2 0x14c43cd87950f3a 0xd9425583f31556 0xc1c31385710ade) (w 0x159443840a1870e 0x10b42c38347069a 0x1f643ef87710cc6 0x14c43cd87950f3a))))) (q (q (q (q (w 0xf5405087ff07ea 0x189c2b7804706ea 0x2861c383070956 0x2820b9c28b0689) (w 0x1a941218411012a 0x2562b78387028a 0x2860a684e10889 0x2820d5c5d30019)) (q (w 0x1fdc02580ab0382 0xe4c1e786cd1456 0x1a7430b864f06ea 0x80c41c827504e6) (w 0x211c318885310b6 0xd940fa81ab05c2 0x342938571008e 0x51435283870cae))) (q (q (w 0x2560238a23012a 0x1fd2050c2e10c71 0x20e4101828d04e6 0x12ac23c863905c2) (w 0x11c183862710b6 0x109434e41ab8d4a 0x80c13981b312be 0x11c374841b05c2)) (q (w 0xe1c32b85270ae2 0x6be1b7800d08f2 0x2540d781ab10a5 0xe1c0068571028a) (w 0x51616f8638812b 0x3423c89650c71 0x25424341ab812a 0x25604a8844835f)))) (q (q (q (w 0xb5411382ab0181 0x340d785d28183 0x9ac13986b88367 0xaac005820303ca) (w 0x90e4e482d905a6 0x1f3c3b98a070859 0x198c2b487db068e 0x1acc2f885870b66)) (q (w 0x195c30c82c90d3a 0x2192124c62505f2 0xb2631288671112 0xb242088a850859) (w 0x19743ed87cf0ee6 0x18840f5863d0126 0x1ba432b800b084e 0xb540e586250956))) (q (q (w 0x27a442f4093916a 0x266c35288550593 0x24c003835f03e2 0x9cc0fe824905aa) (w 0x15bc1b2823104d6 0x12ac17c83970dd2 0xf541e782430366 0x22d40d583750726)) (q (w 0x195c0d78095001a 0xe1c02385710a4e 0x80c14f86d48127 0xfd441787f90376) (w 0x1e54296853109ea 0x12ac43489610fb2 0x92635282c90d4a 0x8dc12682470181)))))) (q (q (q (q (q (w 0x924359869d05ca 0x6cc049820305d6 0xf3c1ec824305f2 0x22d41ba839307aa) (w 0xd940d581af012a 0x149c2b8856f008e 0x24e1c38657001a 0x80c04ac2e10c69)) (q (w 0x306049800d008e 0x214c0d5c47d0c65 0x6ce50f8a26835f 0x55c05589e90da5) (w 0x17cc31a847902aa 0xd9423c8375079e 0x6bc13a81f50c66 0x30413581fd008e))) (q (q (w 0xe1c2b8800d0126 0x30413981b310be 0x362b880470126 0x6ca049c47f0c65) (w 0x306023820304e6 0xf5434d83251091 0x28a450b885d06ea 0x11c31e864f0c92)) (q (w 0x24c40fe8213144a 0x15c42b788470182 0x11d442b40c1808e 0x18d400680c10c66) (w 0x298c3b840c190be 0x1f14375814082af 0x6be2c1820d0e2a 0x6c40d683d913a9)))) (q (q (q (w 0x11fc0a241b39156 0x9261a3844a8487 0x9d63318a530859 0x27d41a242c9869a) (w 0x217c353885685d7 0xd12060c00d0182 0x12e437c42f1861a 0x13f41978684870f)) (q (w 0xc3c25c8a5e872f 0x118e307855a884b 0x1f3c39987a7057a 0x121e3f087db0e92) (w 0x12e44598a530cb9 0x1266313830f01c2 0x13762f983ad0bdd 0x6ba270c4710c71))) (q (q (w 0xdbc24041af80be 0x15be02f820c89ff 0x25042ee46558b06 0x1ae606b881c8ccf) (w 0x10c2363c0890155 0xb042f046c98972 0x4e604d81388583 0x18d2366c47b0c6d)) (q (w 0x15442bb46d38d62 0x1be64da838c8dab 0x1e9a09cc1390865 0x158432d871592a6) (w 0x1cce28284648e37 0x1d56210850108c9 0x19723b8c6290865 0x1dee25c8773952e))))) (q (q (q (q (w 0xb623bfc6250c7e 0xf5c2e7478f8396 0x1f5e3e787c08f37 0x24923f1c7bd0bc1) (w 0x1fd6070830f0972 0x164c21a8a530cc1 0x1e9a3fcc62306a6 0x24642ac47a78f9e)) (q (w 0x1ff6268854a8f9f 0x1ffe28084c30a89 0x15ea400c5890cb5 0x20ce0fa85b506ca) (w 0x1c6e1a685890e35 0x198235ec6bd0eed 0x1fd2330c5610e2a 0x18da3bbc7750e5e))) (q (q (w 0x1f143d447f588fe 0x57c00c815c8f53 0x1f16358863a8033 0x1d4a41dc0f505b1) (w 0xe342f187538fae 0xbda3ebc05d07ee 0xd1c2ae42f782da 0x21960b6818c9093)) (q (w 0x15da433c59b0ce5 0x22f42f14877807e 0x185434b488f8cb2 0x22be30e82d09157) (w 0xb5245ac3f70719 0x1b0c00148bd8c3a 0x2306283846a8d87 0xe5a461c05d0719)))) (q (q (q (w 0x282416a48c78c5e 0xd6e1ad838891b7 0x1d1a3c7c2f90f1d 0xd061a087478e92) (w 0x64a471c3f70bc5 0x261422a48e5803e 0x18bc31f84fd072e 0x23e612282a091e7)) (q (w 0x4b609880090259 0x1b22098c6250e35 0x15ca38dc62d01c2 0x1d24381490d8aa2) (w 0x1f1623f87c48e07 0xe5a35ec6bd0859 0xc3440e43978c7e 0x171c514491990ba))) (q (q (w 0x248234dc69b0d32 0x1a6a48fc397065e 0xa62df80290f96 0x15ae33886150ad5) (w 0x28a411b83330d31 0x4ce15581328f97 0x248600f824f03e1 0x2802061c2f30185)) (q (w 0x189436442f38c56 0xe5e31783968d93 0x10923bbc6250eed 0x18ac243442581c2) (w 0x6ce0dc81b2890f 0x22823fcc4b50ff1 0x188c44448a18c46 0xf2e27c83ca9113)))))))) (q (q (q (q (q (q (q (w 0x1982492c6251415 0xa3c3eb46618c46 0x4c62be81308faf 0xa48fc62f123d) (w 0x1adc00146c18d82 0xe35f80028d6f 0x2d200bc6cf002d 0x1c9413440b58dba)) (q (w 0x1afe3ad839084d3 0xe42367c75d0721 0x1d8c1c846dd8ec2 0xe463b283908e4b) (w 0x12221e6c7670799 0x1e842a744898f0e 0x1c063f287008a9f 0x12221e6c7e50799))) (q (q (w 0x1f6405a44898fca 0x1bb63ce86ec816b 0x1b6a37fc7490dfd 0x1d2400b46db8e92) (w 0x9a63a48268802f 0x1b5a35fc7d10d7d 0x1f4c35b46d78fa6 0x1b3e3e986ce8d6f)) (q (w 0x1d32384c7cd0e11 0x1ee400147498f9a 0x1b763dc86dc8007 0x1b0237ac7910de9) (w 0x1e4439246c18f22 0x1ce639d87388e4b 0x1c3237bc73b0ded 0x18bc1e5470d8e76)))) (q (q (q (w 0x1cee2c187d68797 0xae23a6c1d10ac1 0x20923adc1d1120a 0x26623aec305060e) (w 0x1d6a3b0c2a7054a 0x1d6e315890f111a 0x12e41a286bb0e7d 0x1aee070862d060a)) (q (w 0x17ac3d384630571 0x162432d87e10fb6 0x1d8e31381d10afe 0xc7a3b2c6231001) (w 0x19c42fa864d0536 0x19d23b3c59b0cf2 0x185c3c3c5af04a6 0x162447147918766))) (q (q (w 0x9e419b479d8522 0xcde32489950d32 0x10643d0c36914b5 0x21d23dcc45508a6) (w 0xcbc42f47cd869a 0x77e0ef82d48fa3 0x156a3c3c7870ce1 0x181c3e9c72f0f52)) (q (w 0x18ac2bf87630572 0x1d8c305858903a2 0x1f0c1f985e28ec7 0x16242bf83450e86) (w 0x24840c947d7851a 0x104c4cb47d985b2 0xfcc1c647e5882a 0x12b406b89269003))))) (q (q (q (q (w 0x1d5e3ab8662904b 0x504471c09b085d 0x12b44a0c0d7120b 0x2536543838c9293) (w 0x15724a8c719041d 0x32430682d90396 0x254e314842f085a 0x254a4abc2510b5d)) (q (w 0xaea4adc8d7111a 0x257e48788d7127e 0x258652f860b1515 0x1a624b3c4710c6d) (w 0x16d42ee49698c92 0x139c49b496d8b0e 0xfa41f88390926f 0x25e6274852c92df))) (q (q (w 0x26ea4c0c2a905ed 0x268632585130842 0xaac2118127018d 0x1b8a063c0ed02d6) (w 0xcc08dc11b0006 0x4fc10680db019e 0x1b8e38c86ef0282 0x166639287b30b31)) (q (w 0x139c49b88cd0a59 0x139c29647b3893e 0x25e24dac49f135f 0x42c09d4979893e) (w 0x222c21849bb819e 0x1e543c988d7116e 0x72c16b49bd8a5a 0x193433a49c18192)))) (q (q (q (w 0x5044e0820e9393 0x2a4eac9a313ba 0xc36f49db810e 0x26be25189ae8dbf) (w 0x278e26c81010889 0xe324f3c3b70ce9 0x155c2f149ed8ea6 0x1e40564557841e)) (q (w 0x17c1a6838c93df 0x27e62c385da93eb 0x4fa4ffc3f10a61 0x14c2500c04d021e) (w 0x18fc3b24a078956 0xed401083609413 0x282e08081930892 0x1a0a507c6430cb9))) (q (q (w 0x1a22508c25d04be 0x82a12fc25d04be 0x1bbc026813f0066 0x1afc3b44a178e32) (w 0x16fc35089948ed3 0xc4a50cc85b10be 0x8f43314a1f84ee 0x283e17f8a0e847b)) (q (w 0x164c1ce8a990cb1 0x39636f80e49447 0x50236fca1910b9 0x1c9a50cc05301b6) (w 0x42c35b472794b6 0x12f2085ca01027e 0x296c3c580cf0196 0x19d2065ca950dba)))))) (q (q (q (q (q (w 0x20aa512c2d70c32 0xf0c340451b8a36 0xcfa513c4f10a5e 0x2a6432d4a2f8652) (w 0x146e28d885e9463 0xcfa519c0b101c9 0x50251bc2ff064e 0x1bbc0268a171382)) (q (w 0x8f611f823c9383 0x8fe0e98053041d 0x285e0a085ad041d 0xd0a51cc5bf0af1) (w 0x191c3414a3d8656 0x17162e28994947f 0xc6618c85a311dd 0x10042e0836f07bd))) (q (q (w 0x23221efc5190116 0xe8444344018d42 0x26ec4cb439d873a 0x232650c89791402) (w 0x29061b687491529 0x286450089bb1331 0x9fc3a386ef146e 0xf0447d4a47850a)) (q (w 0x14b44bc8a0f073a 0x1de43cf87e10a62 0x12ac142827f148e 0xcac1858998873b) (w 0x28dc50c8a011376 0x1d1c3778343068a 0xf06255852d0f3e 0x1c824ccc2ff145d)))) (q (q (q (w 0xc62517c27f050a 0x263c1c64a478d42 0x16f4343498f8a5e 0x283c4628a3694ab) (w 0xc2c19588fb058a 0x27743a083450686 0x4fa162c2c51192 0x23144cc4a378236)) (q (w 0x25dc1064a5f941e 0xbe44fd4a618686 0x1cfc3a0889913aa 0x26464c8853093ab) (w 0x27040a08a190195 0x191c52a4a638dde 0x1b3c47d87b50652 0x2956209842c8f6b))) (q (q (w 0x29964ee8741067d 0x1a1a4f0c9e10281 0x23c4343c6890bfe 0x193433b46898686) (w 0x29ae377813e94d3 0x1562537c3510711 0x16d434047158e2a 0x15cc13b823694e3)) (q (w 0x168c30a864d0aee 0xf0253ac6790cea 0x29de27a83c1873a 0x111422383b106c1) (w 0x29f600380f114f7 0x27ea53fc1b70149 0x1aac510497192e2 0x2a1e2df89949503))))) (q (q (q (q (w 0x25a44ca82790f95 0x1a9451043198632 0x2a362e185789517 0x8dc18985a30ce5) (w 0x1194022812a952f 0x106c2388a7d08ce 0x217453b885e954b 0x1c92554c6ab0d4a)) (q (w 0x253427484f307d6 0x8e425583c10e42 0xcac4b4869b10ba 0x2ab619287d1064e) (w 0xfac3a288dd0589 0x25341a184e909e6 0x1b7c255839d0782 0x2aa455685d10cf6))) (q (q (w 0x21642c0882b0c52 0xdb44c68388858b 0x42c464874b0f2e 0x1c4a085ca011432) (w 0x1a1c1a185b504fa 0x1b944ee88b70e82 0xfac1f183e10216 0x296a085c4f5131e)) (q (w 0xe7650089bb1432 0x217c53b810b10b9 0x18a45548aad058a 0x20ac5528853150a) (w 0x17c42c8581026a 0x13a61a38388858b 0x1bac081887b088e 0x4a41b2813f0016)))) (q (q (q (w 0x29f423384650212 0x1982279c41b08e2 0x19860e7830b0b2a 0x23ec20989b91369) (w 0x25341f183eb0cc2 0x12ac31f8329065a 0x1aac352885d10be 0x2a36fc6290b02)) (q (w 0x6dc05680a90072 0x1fdc49081e5048a 0x3241f083f505ae 0x18642558905129a) (w 0x1a6c34c885d062e 0x252440e80c70632 0x59424487928073 0x1bd42738413136a))) (q (q (w 0xf8c1f5872111f6 0x24144a68661019e 0x25242c084ab0c7e 0x1d642548a6282cb) (w 0x7962c089f5129a 0x1de43d688d50859 0x23ec14281cf0dc6 0x18a42c0852907d6)) (q (w 0x79424e89288d37 0x13c4273869b129a 0x1a6e18d81650b02 0x1eb42c381cf0ac1) (w 0x127c531867911f6 0x28da37ac629093a 0x36c3cf86ef1382 0x1bd4482852d019e))))))) (q (q (w 0x14b44e687948deb 0x241c339849d0b0e 0xf8c1f586f50c32 0x217418d869b131e) (w 0x217c194832d02ca 0x81419286df0072 0x216431481950b02 0x2a234dc949103a)) (q (w 0xa7403d8189034a 0xf841fa87f7036e 0x1f2c482894d0192 0x217419a84ab1536) (w 0x207435283190072 0x399292 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(6,13356032097),(11,130868728892618215167950853),(12,7969822190145161576581),(20,9445881516150320627871),(28,190835670180922140826869285106644935006241044715216904),(36,7305671843998910709895),(57,3579091736498750930966),(63,4169401048307872243732),(71,180871340670984),(72,8449599696438547349637),(73,17181712537),(74,17181253785),(77,2793753),(78,154487894016080),(79,75566055071190431028576410),(80,14496899225),(89,1153038616421261446),(90,126033542186047456325828627),(96,13356032126),(97,12081062043),(99,968373436358566035),(101,2515249074903823188992562502352900),(114,25389360799403214108672004),(126,6936804533563372576901),(133,23112682052972049661572947750271949223772251430920),(140,14462382474972792766470),(141,3172975101312455720964),(150,117658348617879),(152,37783433377473435774976036),(153,7896021713497137275014),(156,287227781813447321254958891016),(162,14496997529),(163,122608902398086),(171,187468410421256),(178,1416267478073626089705727462536169963139571720),(184,9224371956933029240979),(185,175925887311889),(189,14020088513050675347509),(191,5497566634812522045448),(192,4612235519711582265385),(193,15790975927630359339028),(195,153934379556886),(212,5152286701149998147341654684778638),(213,17181614233),(215,4169180355983011160084),(217,68009604521225754697244822),(239,6789217068525546537093),(242,140694836825130816640565374888182205669968953487859720),(247,1139536614974136484),(264,1008923978503749784),(267,841868446055898499884641828884),(279,1031448573777313925),(286,14020088509750529368109),(287,89464348029139843910148101),(289,15100977305),(292,990910679572709445),(299,16980050032),(303,14093884494344268161071),(308,130870278536229392593764366),(314,309520072655024990792576434236),(332,14020088509750529458227),(347,1387141674136010772),(352,14130714927699528908848),(353,14093884494344268267571),(354,40047618312120587136029952793658073113),(356,309520072655065527037714907196),(372,1135011022027194523),(373,270242367599198228),(375,76774980683611986398986382),(376,175930249445405),(377,13134536697924198768681),(378,124258908332187),(379,75564874335441879278280861),(393,139100905971886),(398,139100905914525),(411,9445881522747390509214),(416,238048428654640),(428,117108256440344),(429,287233524321834030322677874696),(447,12101573072442370629640),(449,12101573074642400837702),(451,562996686222671901),(456,224306412503116),(459,1720444885033213983),(462,14647975849153043619865),(466,114852565098911131373248581),(471,13023973340269748404286),(480,309520072249205628367469273113),(485,14094852773211485626383),(486,124825649582289029129879566),(495,1085485721589112977),(512,1148557009375428796),(530,563017029335293981),(535,1531274456545656852),(539,1080989262411538473),(553,1540282755446259734),(556,3468379737509561810952),(557,86867257270295),(559,27917778992),(560,4132570614954423861292),(561,107598678076773038303895588),(579,115154169283443240294711316),(580,124826092304153396034289690),(584,3579060210201847570461),(586,3481897),(588,4612235505416387600413),(622,1153054011731583152),(624,14430150840),(628,1477288986652753928),(633,4624939099997645498002697621807112),(639,8265118742703144231064),(653,122609975935006),(655,175929444237353),(679,27381235811),(683,61150491679154695724429164440912732168),(687,12101573072442370629657),(693,77380587570812985120686244),(695,10920940892388331929625),(712,114852565098911132782395437),(716,37480722248671019093557292),(726,2433305),(738,9445881522748665872591),(745,12349284436),(748,11843332163461546917908),(756,11363577184513824161817),(757,3547445),(766,107598936367218867256721444),(777,124826092412252981700476978),(810,10920981424784978264089),(816,309521885896220996390659399721),(819,2576168112700828914875934930616368),(820,15975263202941212065817),(821,10920981453922841731110),(835,1720444884026638398),(836,572017632124321840),(838,1157563659545469103),(845,180358438907542128199033205123501934605076525343776776),(858,14429913241),(859,216055242866692),(860,85767611424789),(861,562996686222655517),(862,2353026940507877377978407697547300),(863,213861052039244),(864,222652312633348),(865,224851335888900),(866,77682782100701645718757512),(867,62870636662092569238446216),(868,12544348966810663755796),(869,810733700538114069),(870,140752589594808),(871,216060075294796),(872,1153061709319880894),(873,16175079608),(874,15369552038),(875,3219725),(877,3547409),(878,220458121805900),(879,5213175985766370848709987222757384),(880,108312969494662),(881,8782540875904385937068720820264968),(884,14295695513),(886,3514649),(887,3547417),(888,71335072983961363658637477),(890,474341620282116214464104554787043976384080243693368250903377446711377917995327496),(891,3350811),(892,1535784652907249672),(893,2352987320683521518265182873354252),(894,86869942214751),(895,3547421),(896,3383583),(897,3547423),(900,3252519),(902,3350823),(905,1139543212849496240),(906,115154464449364470646194244),(908,3547433),(909,12544348966810663952413),(910,4279923881266418958372),(911,217707194990636),(912,222105241501740),(913,224854020571180),(914,222657145061452),(915,167676731244548),(917,114852565098911132782731356),(918,14563876950),(921,8302007728900404797638),(924,3350847),(925,508966136084504593),(931,3547457),(932,3252551),(934,881448370804924729786653646889),(937,3023177),(938,1013430327178879174),(939,37783212016548400356622396),(941,126034354072493372836585513),(942,138548934582325),(943,14295572633),(944,1955584580685928644612),(945,4612194980714644938793),(946,14020088513050473963580),(947,5192923329040936262423041348542620),(948,185273749717068),(952,12544240880419607183380),(953,309521886338902317915691253780),(955,128150748948012475185659933),(957,309521886338870791067555569684),(959,38388006841633956014825492),(961,3514711),(963,77380587633869427754893516),(967,828761847171096613),(968,633901773527709959895014596805),(973,1144046262788087982),(974,13577366650333038419985),(976,1787976885586771972),(978,17249050736),(979,3449189),(980,3481957),(985,4686004472810677379134),(986,7748194939218307931000001173766188),(988,119998505701174801837768708),(993,3481969),(994,132506252148889),(998,1144039658134085701),(999,103065206253218178899132484),(1000,17046167583),(1001,93393799696301145501483044),(1003,4612194980717128024105),(1004,4624934140076169162931527503552660),(1009,15200626083974682902576),(1010,3136320334185749331972),(1018,140752589357209),(1020,309521885785468468857410125844),(1022,77379554463061318959366301),(1023,77379554476576516559077533),(1024,12101573076292473487368),(1042,35062427820024499074736153),(1046,11843372712352948256828),(1049,124252263604263),(1053,6936804533563037032601),(1056,35062243352584858605109268),(1059,101716705206406),(1060,107601666485341776270606372),(1063,1157550457016516708),(1072,12618144956902162473030),(1074,66497856896837421320347796),(1075,9445872513900143747260),(1083,124255955132551),(1085,3481929),(1086,102266125492391),(1087,2892057),(1088,14093884498194169839678),(1089,12618104422856248696854),(1090,6383316631413488566420),(1091,940937193163764747767149928516),(1092,4612194980716792684580),(1093,1720444882952806462),(1094,3416421),(1095,2535603292889062655211326757535792),(1096,3579060201952221798408),(1097,12618009843414641926169),(1098,3383639),(1099,2810185),(1100,3416445),(1101,209463475404880),(1102,309521886338974382107604516944),(1103,37783433390988083753369692),(1104,4612235513113774637133),(1105,7564052382712138514580),(1106,544759509646406076895413289100),(1107,2810137),(1108,10367601645863683375126),(1109,1153061708313157822),(1110,1540282755446104086),(1111,1022420481855627428),(1112,77380587570808037050065044),(1113,12544308438262644121620),(1114,12101573076290526912520),(1115,3383679),(1116,3137917),(1117,87421443301508),(1118,1022418282630906004),(1119,93091568025196665124397081),(1120,9408852906269715513494),(1121,12101532530699741241361),(1122,3121473),(1123,1720444884831887391),(1125,2892119),(1126,3137889),(1127,210562987049040),(1128,17114833112),(1129,3449141),(1131,3416405),(1132,2892117),(1133,828761849185280148),(1134,3514721),(1135,2892097),(1136,176478126587984),(1137,1265562078530797588),(1138,66497856797758229383905413),(1139,3449173),(1140,14093884494345342271571),(1141,1153060609605738557),(1142,2892085),(1143,1153061709319864508),(1144,3137857),(1145,4686035992509906411542),(1146,837769048171552933),(1147,9445872508951536042172),(1148,1080961229026295973),(1149,3320765255823988736044),(1150,846777897163399315),(1151,959370087072440467),(1152,959366236432547972),(1153,990910679707459732),(1154,3394583752915957219336),(1155,9445872513898734067869),(1156,21476401200),(1157,9335025395928627650708),(1158,15973785798),(1159,3416373),(1160,9445872508950931939516),(1161,9445872508949925167261),(1162,2793781),(1163,287227781813447336650000859156),(1164,16912711741),(1165,2353017036080758018233946767392788),(1166,187473242849360),(1167,572025877991653407),(1168,125355601207437),(1169,4169419057209629024276),(1170,37783433354950489835978772),(1171,35062427851552446051024916),(1173,3514709),(1174,25692699239112873404039188),(1175,17114833080),(1176,17181352105),(1177,725165861937872926),(1178,1153060607593250925),(1179,14093884494344469831742),(1180,9335052421375286984858),(1181,1153060609606516829),(1182,139103053660317),(1183,12544308434413078077460),(1184,3394583752916225695752),(1185,828759099801927815),(1186,9445872513899069612189),(1187,121510666289349),(1188,3579051193653321211912),(1189,9445818464103182999717),(1190,3837359667078345818120),(1191,3121461),(1192,15975348768584749056008),(1193,59157542297215069949358597127635902532),(1194,37783433305389451108974621),(1195,1080994217999302821),(1196,114852565098911131708653597),(1197,8458230325794783761826883509592132),(1198,959350843269759108),(1199,126034796722293547827896340),(1200,4612100396326377136148),(1201,563017030878797872),(1202,12416393268),(1203,140751918506168),(1204,1153061709319749822),(1205,12415565848),(1206,13577880128860883583024),(1207,1837530776884428881),(1208,4686036008453496356924),(1209,2793769),(1210,65288783381671362859958405),(1211,2629929),(1212,1585320401255964703),(1213,1017933926738911410),(1214,4132570621552836050990),(1215,38387527343386029132972095),(1216,75564874335441879479607453),(1217,3449175),(1218,3137879),(1219,14130737436900431904838),(1220,12416622616),(1221,175930383663135),(1222,3449161),(1223,3837359668177857445896),(1224,3837359667078345834504),(1225,3837359668177857462280),(1226,1153061709319880926),(1227,3320765255821304053764),(1228,175930384293947),(1229,9298240002969432588484),(1230,76171182140342292813521032),(1231,76776087722475478855401650),(1232,1139531116677685405),(1233,3449129),(1234,3023145),(1235,180876173099088),(1236,15385147574505182036028),(1237,37783433390982036103757884),(1238,141295700902000),(1239,1585336894333083677),(1240,12618144956902162448454),(1241,228704928890960),(1242,1585336894333083733),(1243,188572754493520),(1245,1261054626988498963),(1246,314471832406347153318309511188),(1247,1139536614974398628),(1249,2924873),(1250,130306356584580),(1251,4686022498754461564959),(1252,1153060607593251003),(1253,107598678076773038304157764),(1254,1032477055597741123325957677124),(1255,1932097572764876880),(1256,129757741858885),(1257,841870561787042513105321631826),(1258,3579515998375714855418144707680408873229033480),(1259,3121495),(1260,37783433390982036238073916),(1261,716152614832693380),(1263,89464348029142593159110694),(1264,176473294143496),(1265,9335025395928627847325),(1266,35666890770370808653692998),(1267,9445872513899875115196),(1268,4686035998007800537158),(1269,1585335794821480533),(1270,1661885442473623560),(1271,62870636594536924620849285),(1272,1139534965237235890),(1273,12544222866021097578525),(1274,99135754586077220890288153),(1275,1153044664272191640),(1276,13577871053491706593360),(1277,14020097521899197399100),(1278,193521630584926),(1279,1585329197751697485),(1281,436900847075967036),(1282,130306356584585),(1283,1585335794821406800),(1284,14020097521898996146236),(1285,564567156693471044646867304605),(1286,131956697178221),(1287,1711436585662906427),(1288,14093884496544902029359),(1289,4279923881266418958356),(1290,193521630584924),(1291,31433842382078812268691464),(1292,1261054627659587589),(1293,1153054011731607725),(1294,77380550699847784177729740),(1295,1139542110049312935),(1296,17181630677),(1297,7708197100478817927867838749089869),(1298,77380587498732848476881044),(1299,115465402853049208513765455),(1300,140204578291884),(1301,4169401048307872350216),(1302,945824577910340334819348168748),(1303,222105241526313),(1304,7708197100478817945883887129886780),(1305,25389360799404313821626372),(1306,139103053717710),(1308,140203907399846),(1309,114852565098911132782338093),(1310,175925082054687),(1311,14093884494345342009403),(1312,3320801285721727492102),(1313,3514697),(1314,2695465),(1315,1148557009375109293),(1316,1585329197751713809),(1317,1531279404817883156),(1318,12544308443210781990994),(1319,999917878962200726),(1320,77380587498728999045275796),(1321,3121493),(1322,12544308438262912557124),(1323,11400650838089163833364),(1324,12101519014403300991001),(1325,218254266122244),(1326,15532680978203457241108),(1327,572025879938170939),(1328,3837202016899514548232),(1329,324026241652410233580785644014649001099266035412049928),(1330,18858098748),(1331,563000536660877337),(1332,1139540462862303419),(1333,238045945315336),(1334,77380550699847784177467564),(1335,12101532542244747280389),(1336,14094388902452215595102),(1337,125909248548901),(1338,9445872508950931882172),(1340,887308094182588581),(1341,8412688192243149996164),(1342,8412688192243150266515),(1343,62870009391721022342922376),(1344,139104395911381),(1345,153941761531924),(1346,15301517381),(1347,1153061709319905502),(1348,2531609),(1349,140203907539157),(1350,132504440135846),(1351,563003285439946777),(1352,810716658913681433),(1353,684615869347307573),(1354,217709342736460),(1355,77380587633869974691815598),(1356,107598936367221066481573956),(1357,103915996954781),(1358,109413085282471),(1359,126035128903311658865688636),(1360,3023201),(1361,34156139369260889183748144),(1362,68916963040793620020183192),(1363,17249050750),(1365,4169419077553211744326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1460181,get4 s1460181 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1460181 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x187c1b2863108c9 0x1eb44ea838912a6 0x1b8c1a187590ef2 0x59412c827f1536) (w 0x1aac42e84ab14be 0x252440e86290b02 0x1f940fb820c834b 0x1de43a0842d1346)) (q (w 0xfac13f86e30686 0x253406d816507c6 0x1604255890514be 0x13c40f2429d8c52) (w 0x1ed20f2c581131e 0x1bd4531822b0fde 0x9640f2852907c6 0x186432685a3046e))) (q (q (w 0x127c25489070cf2 0xc6c2c085d1093a 0x136c1ef839883cb 0xac00580790326) (w 0x10b218cc1b71342 0x46c3f2813f0136 0xf8c1f587f70632 0x32406780db07ea)) (q (w 0xc6c0f28905129a 0x217c0d2829d10ba 0x2074063869b0072 0x214c54286291292) (w 0x1604162819509e6 0xe602f820510b2 0x276204dc63f13b1 0x69640e89190966)))) (q (q (q (w 0x1274080891913b1 0xb1642e8443088e 0x11a20d2c1a510b9 0xd841ea80050256) (w 0x111424583b10a46 0x18fc16281a50202 0x138c293885d0c46 0x217c20d8a7d10b2)) (q (w 0x11c409a8a8b1502 0x4041d8844487bf 0x18fc16281a50732 0x69642c885d0c46) (w 0xb162228947088d 0xb341cc84d51221 0x6943558967058a 0x65428985190a36))) (q (q (w 0x138c20d847107be 0x100426d8398834b 0xb3618d85110a2e 0xb3442f87d10215) (w 0x160427183c110ba 0x42e4a4881d0c52 0x1aac36f829d10b9 0x297c1968164859b)) (q (w 0x59631484ab053a 0x1e7c18c811b14d5 0x14b406480cf01b6 0x21740f2831b120a) (w 0xfd43fb82cd02ca 0x20ac28d80c7131e 0x2a144a4881d0216 0x21642c081a510a6))))) (q (q (q (q (w 0xe602f803909c6 0x1a54085c6150ae9 0x15ca08dc6a50b7e 0x3434a81658c2a) (w 0x46e352811b0b7e 0x1c920d2c82d067d 0x2a520f2c4f109ce 0x5fa14ec4f109ce)) (q (w 0x11c42218447093a 0x11c4222417f8836 0x237c29642cd8836 0xf0634f88ee8633) (w 0x21ec2af84f31069 0xd94084813f0dd6 0x106c238846508ce 0x10062c1843687bf))) (q (q (w 0x4fa21bc1351549 0x10da273c20d0b5a 0x100442983df032a 0x27d43718758832b) (w 0x216c14683f310b2 0x65c09f43df8802 0x1d643a386ef0686 0xa341a689f5131e)) (q (w 0x100442d885907e6 0x17c0ca819787be 0xd1c4c741958072 0x214c42d83f302fe) (w 0x17c0cb805f0802 0xe601c819509c6 0x1a720bfc69f12d1 0x21fc297419587ae)))) (q (q (q (w 0xdcc23441978282 0x2a7a21bc12907bf 0x2732279c95b05f2 0x146e31484ab0b12) (w 0xd122afc88d0ab1 0x9dc10145ad918a 0x10ba34ac5770ae6 0x3c4223469b91b2)) (q (w 0x1b7e46c843081e3 0x279c1e046e38a5a 0x1f2e46e852c8deb 0x1a02416c4230015) (w 0x1a02464c52d119a 0xe442a48cd8c7e 0x171c19a86968073 0x40454d82d28b8f))) (q (q (w 0x13d4197868891ab 0x248430f82d69223 0x251e35286329253 0xe12246c48d0c41) (w 0x24ac216494d86da 0xd4c44349538f56 0x226446b86230b26 0x13ce31184f292b7)) (q (w 0x259e1aa80db085d 0x15cc060c0c10ae9 0x1140a349b98cf6 0x27061fa852e828f) (w 0x18da4eac0f505a5 0x1a9c31b49dd8d5a 0x162431f866693cf 0x280627184508ccf)))))) (q (q (q (q (q (w 0x19c251bc47f13b9 0x1f0c2f04a5f8b36 0x1e9c4e5843494c7 0x1e72535c7db11ce) (w 0x10d23cec3f713da 0x11fc31c49ed9256 0x29f62c3856c94ef 0x279a01ec03d10ed)) (q (w 0x232c22a487788fe 0x1940b049e78a5a 0xfe61fc85e280cb 0x2a062f08aa10a61) (w 0xee0ae803b02c1 0x7c244dc89b0cc5 0x23ea46dc2d511b6 0x1a141e385b90c8e))) (q (q (w 0x225445b84510d0e 0x167c0f385669517 0x1af61a686bc954b 0x2aa62b9800d0ae9) (w 0x2932556c4ef0a5d 0x1aac31a4a4d8c52 0x2ac62a88566955f 0x18d2559c89508a9)) (q (w 0x15442b24ab58d4a 0x220255cc587156f 0x18245594abb8c5e 0x18bc29789c70f26) (w 0xebe1d7852c9567 0x16d455ec5511551 0x2b062db8680957f 0x2b0e08681130d85)))) (q (q (q (w 0x2b1654a83910f72 0x16dc1b383cb0799 0x293a1e5c8b7112a 0x11bc48143cd88e2) (w 0x240e02d88b488df 0x10ca527c74f0715 0x163c3ab4ac78f9e 0x8f41a24757895e)) (q (w 0x1544310423d8616 0x1d8e18387629593 0x2b2e22180250889 0x12b4471c8e30275) (w 0x1a44ba4acd81ae 0x4ae0cf812a92eb 0x1b820cfc6ef0275 0x112416c82d30556))) (q (q (w 0x35c256842e8dc3 0x13b4256852c81af 0x2b4648a82ba959f 0x151a569c4ef13cd) (w 0x2b5e3578ad58812 0x2b6616d81e105b1 0xaea1e9c3d30361 0x9440f64adb81c2)) (q (w 0x2b7e2b1844895bb 0x1b42570c4d90ced 0x1a1a571c3350b96 0x1ab44a245d78bae) (w 0x2b9616f8634928b 0x1eb22a4c3ff0a91 0x11f431d4ae78bd6 0x119c1ea84688c77))))) (q (q (q (q (w 0x2bae26a82cc95d3 0x2bb60dd806b02b1 0x18ca577c4271591 0x1ac43194af18d4e) (w 0x2bd6265844a95e7 0x11c4232804508cd 0xf6c2e74af78836 0x2be62bb85730402)) (q (w 0x2bca57dc1ff0aed 0x11ac57c8af388ea 0x15dc02184751182 0x16ac0f648c186e6) (w 0x2bf62da857895f3 0x159a2a2c1b90a89 0x3dc4854aff8596 0x11ce20d84731603))) (q (q (w 0x1112581c4cd0889 0x16fc2f64b05883e 0x2c1e12a85b08bdb 0x10ca584c5510ad1) (w 0xc2c2c84ad195a2 0xa441fb85e08b23 0x2c3635686329617 0xae2587c28d0bc1)) (q (w 0xb62588c627060e 0x26fc1af866f004a 0x78427085690ace 0x233c3434b1385ba) (w 0x2c563558632919f 0x14ba58bc31b11ed 0x13bc2964b1989c6 0x2c760ff82229637)))) (q (q (q (w 0x159258fc42108cd 0x2b7630d856915ba 0x23da590c3250679 0x1a843384b238d5e) (w 0x18da592c6490b36 0xe542914b278d3e 0x78407482d48a47 0x142e28585c49653)) (q (w 0x15a22e2c24f03d9 0xc1c19f4b2b8882 0x26061998980965b 0x11ac23383731059) (w 0xdcc0438048905b 0x21e13885ce8093 0xb460f082a905a1 0xc742e182970bdd))) (q (q (w 0xa5c1124b2f8cf2 0x11ec3194b3183fa 0x15941268a789667 0x19c430a8a798ace) (w 0x2cd6355859b11ee 0x2cde255863f1191 0x29a611b831d14d1 0x2ce606980e30d85)) (q (w 0x8da54fc4ab153d 0x19d4338825305ca 0x2ec16382ae9677 0x1d863b082ba858f) (w 0x256631f830f12b1 0xc8611882350641 0x27623e5c7cb0e61 0x4ea59ec4b3061a))))))) (q (q (q (q (q (q (w 0xfcc4c84a6594ca 0x2ac0c280a69323 0x61627a852c8157 0x15720efc10303bd) (w 0x23a422a4b3f869a 0x16602c814091d3 0x2d0623f82df13b9 0x7ba5a1c1eb06bd)) (q (w 0x16fc36841e783ce 0x161c17c8676968b 0x1260308048968f 0x18d25a4c2df0d69) (w 0xb7c31d4b4b8d4e 0x2d3627686808c77 0xfd42984b4f8c7e 0x2a360fe8a8c96a3))) (q (q (w 0x159c2b483b31339 0x2d561eb837496a7 0x16fc4dc4b578aea 0x16ba5adc55116b3) (w 0x27fa5aec3b904aa 0x1ab459949ff8952 0x2d8621e8ab696bf 0x1b1a124c0c90491)) (q (w 0xe7c25e46c7852a 0xefc30489b0897b 0xd1c55b4b63944e 0x2d9e013835e96cb) (w 0x2da62d084030be9 0xbd4061816f133d 0x2c1e1dc8b06933f 0x1225a2c6a11689)))) (q (q (q (w 0xb6c59440498252 0x1ba616f86e89653 0x256a3a6c62b0e99 0x192437a495b896a) (w 0x256631389588deb 0x27d24afc62d12bd 0x18a44e649f58b02 0x28c63118a30939b)) (q (w 0x1e72511c6231445 0x13e41e5479d8afa 0x23a631788e88797 0x2ca2559c4ed1565) (w 0x1a7c37a4b298556 0x2d3e3178b4e8deb 0xf2a511c39f1445 0x12a41c843cb87ca))) (q (q (w 0x134c58b4b6b893e 0x289430b8ade962f 0xc6c26c86750cf2 0xecc1b04adf8202) (w 0x185c224802716db 0xc6c4838a250cf2 0x64a5b7c4d90202 0xaf25aec67916ba)) (q (w 0x1be42164b7183ae 0x2dce208834d0df3 0x2b525bac6a31329 0x245415b46a98d52) (w 0x1c0dc8174922b 0x24840f881910326 0x192c264890682eb 0x2b561d986789243))))) (q (q (q (q (w 0x2dde2b383b116cd 0x10cc5bccb3916d5 0x15725bdc62d149a 0x2b9e31582bd15ce) (w 0x229e09d88a71105 0x184432e8a530d91 0xa4a364c6250c16 0x162444d42938e4e)) (q (w 0x133c1cc472787e6 0xb6c4ea44cf8982 0x2756086845485b7 0x17ec1a5858b0ab1) (w 0xe942164b7d8c1a 0xe9644c88d7096a 0x21a2032c0f900c9 0x20da434c4f509de))) (q (q (w 0x20be434882f09da 0x1882434c5cb0af1 0x172c34e4b7f8d16 0x265634f89949703) (w 0x2e0e20184d10a8d 0x2e1612d82630bc1 0x2b0630486031581 0x20b25c3c30b0cb9)) (q (w 0x2e260038509024e 0x1a02160c2c10d0d 0x23ea5c5c64509ee 0x1f825c6c4f709f2) (w 0xffc1cc43418682 0x186c2244b8f880a 0x2e4e088813e9723 0x2e56297839f0a59)))) (q (q (q (w 0x2ada5cbc3e311f5 0x166c5bbc55116ee 0xcfa5cdcb351733 0x18141614b9d865e) (w 0x1a142fc8a130587 0x1b0a5cfc32f09ea 0x3440cc819b0062 0x66a068c0df02f2)) (q (w 0x2ce40b381990062 0x1e2406884bd01a6 0xf0c1c886bf0dee 0x1c04296852f172a) (w 0xc63a288dd0e7a 0x1eda068c2e11015 0xf1c1b485bd14b6 0xc419f40df9362))) (q (q (w 0x24dc3428647173e 0x13d419786871102 0x2154166885282f3 0x1d1446e852d093a) (w 0x13d419780c9067e 0xb0c50981790c5e 0x5e42fb84f5065e 0x12f617086b48333)) (q (w 0x8ac11683f30f69 0x2e5425583c30062 0x23744bc852d0a5e 0x1a1c19f8a130e8a) (w 0xb0c0bc85f70332 0xcfa018c32f09ea 0xcbc01887ef0e8e 0x76436087048063)))))) (q (q (q (q (q (w 0x217c4ca885c82f3 0x8ae27c86868333 0x1782116c47513b9 0x127c37143c387e6) (w 0xd9c1c245f789ca 0x6840c9464787c6 0xec456a41a18322 0x1bde2c988fa8d6b)) (q (w 0x1ede112801b043d 0x220624c860b070d 0x64a164c6230591 0x15e24eec25504a6) (w 0x1adc08c4ad590fa 0x2e7e08888a68233 0x2e860ff83730aed 0x2e8e27584e51529))) (q (q (w 0x150a49bc62f126d 0x2b6a5d2c3b7075a 0x265a56dc62d060a 0x26941074ba78692) (w 0xfe01f8374934b 0xd7a5d4c8d70859 0x1bc42b34bab804a 0x2eb607981588de3)) (q (w 0xbba5d7c0430405 0xdd25d8c0450082 0x21242244bb388ea 0x2ed620b84509093) (w 0x1962530c05f14c1 0x83a5dbc641094a 0x235c4e94bb980be 0x2eee360870a93a7)))) (q (q (q (w 0x14aa5dec1cb056d 0x257a5dfc3f309da 0x270c1c24bc181ba 0xc641a249c38ab2) (w 0x16342c588fa8633 0x27864f083449787 0x19645e2ca531499 0x48c00c882c978f)) (q (w 0x18ac15c4bc9837a 0x25dc1074bcb83a2 0x3344cb4977868a 0x4e0098a32979b) (w 0x28ce06e834d12bd 0x29561a684a514a9 0x73e0e78285041d 0x4f23b4c76907f5))) (q (q (w 0x14c25e7c10d019e 0x2f461f5838d0746 0x114251fc329147d 0xe325e9c3bf1582) (w 0x12844b7438d80be 0x196a5eac52d0a5e 0x14c2180c6430602 0xca43904bd78952)) (q (w 0x10441d24bd9865a 0x24607f809097b7 0x27ca07fc0691759 0x235c4f9cadb0c22) (w 0x44c09e4bad8bd6 0x134c5284bdd809a 0x11441e388cc94a3 0x1e2c25d4bdf89f2))))) (q (q (q (q (w 0x143c35446dd8dba 0x1b0c52a83908d53 0x2f862ca865a8f17 0x82c107825b03f5) (w 0x2f8e01b820a84b7 0x196a58bc6af162d 0xde409e4be58c86 0x2f9e208843308ae)) (q (w 0xada5f4c305056d 0x2f825f5c30303aa 0xbfc5f24be18616 0xd3c1b3899697db) (w 0xefc1e385da97df 0x73418182b697e3 0x2fd6322839097e7 0x2fde3438685078e))) (q (q (w 0x153e361878b0a9d 0x1afa5fcc5bf1219 0xe8c25d878906ce 0xa1c140871e8d7f) (w 0x12d42528a948503 0xc9c195871e850f 0x208c49e8b5c8f13 0xbe45de856a927b)) (q (w 0x15ae2cd8b230d5e 0x2c8e1a4836917dd 0x2f8a5aec1bd102d 0xb41054be3805e) (w 0x2f8e5f184570066 0x1712590c2f91641 0xacc30945c5803e 0xda402883888567)))) (q (q (q (w 0x2dd62e58b748c27 0xe625f7c5a903d9 0x2c408c4bfb8b92 0x46614685e28163) (w 0x159a5fec1b51055 0x202a2cfc1dd0b3e 0x30064228bff81ba 0x115a601c3070cc5)) (q (w 0x182c15c4c05805e 0xa242c685e2980f 0xbec18187209813 0x301e603865c9817) (w 0x115a606c59b0ad9 0x3744264c0f86d2 0x3844044c119026 0x2e02365c6cb1006))) (q (q (w 0x2040054809866a 0x6340b6816b046e 0x2d7440f40818326 0x6ec3f8418d9266) (w 0x7043f94933836a 0x15823f9c933102e 0x78458448178b12 0xc7414a80a296bb)) (q (w 0x1e40c581930346 0x28e088813a80f3 0x2c2040c31d0101 0x1ae440540b181c6) (w 0x1ae6287882a8347 0x2e0618181d50571 0x71e0e181c70fe1 0x1fc62df829b0bdd)))))))) (q (q (q (q (q (q (q (w 0x5600a830302f1 0xe420bcc355132d 0x26d45ca8ac3077e 0x265e27680db0a5e) (w 0x562609c0b70015 0x2e9a60ac0630242 0x36c3614ba7869e 0x16e43414c17819e)) (q (w 0x306e01683889833 0x2060fe81ff0101 0x1772508ca110679 0x296c1434c1d8b72) (w 0x308623f815c983f 0x15d25abcb570aed 0x308e2bb86d30f36 0x1782610c1c31841))) (q (q (w 0x265c2284aa19542 0x10443c188dd1106 0x44447949978c5e 0xe8e1d186dc984b) (w 0x104456784ad0dbd 0x18fc186877a8dbf 0xd3402d879c8ef7 0x309e35684808f3b)) (q (w 0x10ca614c6350c72 0x7740f74c2b974e 0x30be5e289fa985b 0x15d2618c30d0972) (w 0x28a44c04c338b86 0x172c0854981846e 0x1b72085c1fd1012 0xfcc48e46dd86a6)))) (q (q (q (w 0xd9c5274809949a 0xc6c41d491d8796 0x293e2d482369077 0xb4445781ef046d) (w 0x88c113826b0626 0x305408e800a83df 0x30d60de80f51842 0x30d25e2cbc50cb9)) (q (w 0x25d623f81bd12ea 0x308416a803b0265 0x11fc07a89750386 0x190c2ca86f68267) (w 0x2f1416482590c82 0x3d416c82f91536 0x1bde2088c308c87 0x216c5068a990e55))) (q (q (w 0x13b451649758aa6 0x165455a885f1533 0x15742b086010c0e 0x191c3f386430396) (w 0x25d42e884f30ea2 0x1dd43d4892b0fbe 0x13ce2558411149a 0x1bdc321cab510bd)) (q (w 0x1f7c4ba84f3103a 0x29343ba892b0f52 0x217454288570956 0x13ce12185530822) (w 0x2c7237bc5cb1371 0x18c005497580c6 0xaa416d4bc580d2 0x9d261aca9b046e))))) (q (q (q (q (w 0x159c25583470b0e 0x22f417c88570ad2 0x21640f08ad90266 0x13cc07a8411089a) (w 0xaa412983228267 0x2b6445e82d50ace 0x25d4005427583c2 0x784594827501f2)) (q (w 0x27142b342d590b2 0x13cc09982d48647 0x3d454d82d88267 0x25d658e800a85ab) (w 0x9ac16a827501f2 0x2ca45e282270446 0x4cc135c87303c2 0x296c5d1413389e6))) (q (q (w 0x1894314826a84eb 0x12b440441338266 0x207442b885b04d7 0x88c0318b5685ab) (w 0xb6445e831303fa 0x7fc00544f3889a 0x5140a889749013 0x3a627980f901d2)) (q (w 0x89207cc7470f91 0x15d45ab827100c6 0x30d416d81fd0c3a 0x104422682d50636) (w 0xf02031caaf146e 0x1572279c6f50b5e 0x29322d7c62912a6 0x1efc604487391b2)))) (q (q (q (w 0x254e3d1888d1516 0x293446cc8d9177d 0x3a40ed806292eb 0x232c4d840638266) (w 0x18c42c40e9977e 0x22f4337856680c7 0x7840f741db85b2 0x18c5948bc503df)) (q (w 0xa5410f40638266 0x2024611413383fa 0xb6445780fd01da 0x1fdc40e81331536) (w 0x216c405879d1862 0x18a4369867b10ba 0x4ce42c80630822 0x2b1a10fcb4b10bd))) (q (q (w 0x4cc10f42958c52 0xfcc2c489c28267 0x10a409982109013 0x303a099c063089a) (w 0xe442198c170226 0x1eac44a83cb1256 0x158425a84a50f46 0x283442d88890c5e)) (q (w 0x104442e880b043e 0x72c031834d0c52 0x84436988590266 0x4ce0318429089a) (w 0x18c22684291851 0x28142b341338266 0x15445ae86350d8a 0x944e2421183c2)))))) (q (q (q (q (q (w 0x84210fc5690ace 0x24c424086ad0852 0x113421481330c72 0x2bc005406380c6) (w 0x84634f89308267 0xb4c16c82a911e9 0x42c362ca9b0ac3 0x2c076881c8217)) (q (w 0x130c268839881db 0x7f42e785729113 0x10b2465cb5706ea 0x3e41a147cf8f9e) (w 0x27162a8899a91eb 0x191a031c0631089 0x27e2502c3cb0e9e 0x27e655e8ab70b6a))) (q (q (w 0x307a031c2dd00c5 0xd7c4cd4ac786ce 0xea40f1835e95b3 0x19c430a85650ace) (w 0x7d41b286d4963b 0x271620289c49653 0x1f3a031c0631089 0x21f461947cf869a)) (q (w 0x18543268ba3846e 0x1d841968a10978b 0x17ac15b8beb03ae 0x257c39f87e70ef2) (w 0x153a508c62d0866 0x15645f8836901a6 0x1e9c3e184570866 0x1f6c3ee889511ce)))) (q (q (q (w 0x4c43b281d70faa 0xb2425a834d0c5a 0x1e2a098c4110b12 0x1efc22b8bf106d2) (w 0x1eac44688951256 0x156406980e30f46 0x12d40988607052a 0x18b4208834d0592)) (q (w 0x1f7c60141318b12 0x18b438d84b91256 0x67e0cf87e08a9f 0xa0c1c885bb0bb9) (w 0x75c0ea87611586 0x1f7424385eb0f86 0x4c22ddc1130fc2 0x6340ae878b8212))) (q (q (w 0x57623f852700c6 0x231c413878b1841 0x10442c4854f02ba 0xc1c3b287d5116e) (w 0xa0c60e415d80c6 0x23ec1b584508a9f 0xa942a78761171a 0xd34219436b8576)) (q (w 0x239c0ae80c90f17 0x104442d87650fb6 0x57603183070c5a 0x5743d1c63f10bd) (w 0x44c027813c82bb 0xd345198a110dce 0x21e431f8a338822 0x1ac403183070d4e))))) (q (q (q (q (w 0x1ac41588c111026 0xda460d4c0380c6 0x26341a681310162 0x22dc1cb80dd0fb6) (w 0x205418387650faa 0x67a098c06301ba 0xd541b588150b76 0x1fe42198beb094a)) (q (w 0x239c3e18131124a 0x1f6c3ee85eb112a 0x10443b287e10faa 0x18c2c483070c5a) (w 0x1a9c0ae8c030f46 0x1f342ac41318d62 0x16243b287db0f4e 0x17fc300862f10f2))) (q (q (w 0x1ac4353862d0262 0x18a098c063060e 0x75c1b5415d97fe 0x1fe42438beb094a) (w 0x22543e1815d12c2 0x1f843ea87dd0bd6 0x1044317863f0eca 0x162403183070c5a)) (q (w 0x4c4170885b10be 0x1142098c6b10d4e 0xacc3b7415d86ca 0x67e31684331236) (w 0x2172159cac30721 0x29f2098c8590262 0x22645e0817b068e 0x17ac5de83070c5a)))) (q (q (q (w 0x37418387850efa 0x121e46987c0872f 0x2254376892b17cd 0x29da2ddc7290e62) (w 0x1dec40e460185c2 0x10cc529817a8f47 0x15a42b383470b0e 0x72c2a887cd8c5a)) (q (w 0x18b420885bb056e 0x1fe631f862f060e 0x1cc41e5892b1855 0x1f340e582b70e52) (w 0x1fe408681130aa2 0x202c6008a67094a 0xc1c31682b10822 0x216c3fcc63f00c6))) (q (q (w 0x1a9c098885f0c02 0x20c2098c85d0d62 0x2762300c86f11e6 0x220a43ccad30bfe) (w 0x18bc469c9fb13ae 0x12ac4178879106e 0x1806208844d0c02 0x104442c8c2f10bd)) (q (w 0x23ce25583070c5a 0x234e25584ed11a5 0x297243cc4ef10f1 0x27ec01a87db0162) (w 0x18b420889e90062 0x234e46984ab060e 0x4c442b88f300c5 0x275e3a8838291e7))))))) (q (q (q (q (q (q (w 0xc1c2088a0d0591 0x215c42c84ab00c6 0xb2609888f30d4a 0x215a479ca890275) (w 0x18b44694a0d8262 0x38436f48d3860e 0xb2442e4a5d8c5a 0x3fe0da80fe8593)) (q (w 0x78c11385e71579 0x48408e800b00d2 0xb8408486b30c02 0x78c45d882a80d3) (w 0x18e40a4855116a6 0x4c417080690d4a 0x104425588790592 0x18b40848a0d060e))) (q (q (w 0x2834547880b00c6 0x234c42f406980c6 0x5ac577411d951e 0x6d40d680c302de) (w 0x19045918a9e8243 0x27644f28795022a 0x20ac27789eb15a6 0x1a3c34586910242)) (q (w 0xfcc248881d157a 0x1044226842910b6 0x12ac183862d0562 0x476031811d0d4a) (w 0x207458d81211055 0x2374347868b0d22 0x217c3ef8abd0932 0x4742ff862f0cba)))) (q (q (q (w 0x18b4158844d0852 0x202c2558063060e 0x18c5068a8f00d2 0x2ea43f340698592) (w 0x1a442e411d868e 0x4862db88fa80d3 0x4c625a84a511f5 0x5262ed83471571)) (q (w 0x27820b5c62d15a1 0x22b2164c05b0522 0x225447d82bb09f6 0xc9c1958289121e) (w 0x299417586e70dca 0x1f12193c1110276 0xd94500432b85c2 0x30cc5ab85771762))) (q (q (w 0x15443e68213089a 0xc1c5198859072e 0x37431f862f0822 0xcac40586d300c6) (w 0x3094415439790be 0x217c24cc80b0822 0xe5e195839709f7 0x180622b836517f1)) (q (w 0xa23e2c32b1015 0x183c14a85870fe2 0x104442c8a8502d6 0x1a42878b5b01ba) (w 0x1f14031830700c6 0x18143004029872e 0x2f0444a82bb150a 0x4ec37386e5121e))))) (q (q (q (q (w 0x18b4208882b0222 0x1f14300c30701ba 0xa603183970052 0xac4365877b1005) (w 0x6e424c43978c5a 0x18c2088815072e 0x217a1cbc0290656 0x37431684110f46)) (q (w 0xa40dc8063072e 0x55a1cbc32b09f6 0x20743fb871b00b6 0x6e40df80dd0822) (w 0x126430080628933 0x18c01483970f8a 0xb843fa402990ba 0x5aa1cbc80b00d2))) (q (q (w 0x16241a682950c1e 0xa5606e841110b6 0xa5224cc50f0a89 0x62a14ac063060e) (w 0x2e3c01284fb82de 0x2714202835f0042 0x6e42a382c90fee 0x217c193882b0a1e)) (q (w 0x127425a84a5103a 0x216453388810ff2 0x1a4316842910b6 0x18c18380dd026a) (w 0x21741cb8029052a 0xa5604a880a8053 0xa52193c09513ed 0x2a3c42b406980d2)))) (q (q (q (w 0x2174014806300d2 0x1a61b28afc8053 0x191c1c1836916f5 0xf1413387b4872f) (w 0x1c0c3f6819d0d0e 0x220c1cf87850f06 0x13b42088ab315a6 0x676317832f0f66)) (q (w 0x2b6c21986dd0861 0xe7e316890f11ae 0x28420bcc35302f1 0x67e307860b033e) (w 0x153a1a9c2a702f2 0x296c1c8871f0b16 0xbec2f58b710d86 0x10cc0b587790606))) (q (q (w 0x4f20bcc1790c5a 0x44c373877d180a 0x10cc1d18430878b 0x18063608bd88a8b) (w 0x18b415d80150bd1 0x154159401581ba 0x21ec1c2838907da 0x10445d384330eea)) (q (w 0x27fc13a45e9821a 0x18c06e88a684eb 0xe7c3df81788d97 0xa241a2417986a6) (w 0x243c5ec873f06a7 0x12ec1828adb1426 0xd5456186c10f1a 0x18b420884330862)))))) (q (q (q (q (q (w 0xe7e089810d01ba 0x2f4c115833b0bc1 0x225445b87c30576 0x1de43b787750bd6) (w 0x16dc1c7862d073e 0x1b2c086811302f2 0x18c014865701ba 0xa0c134422b8822)) (q (w 0x1c845ec83c903f2 0x260c3838beb08a2 0x1fa435b86c10bd6 0x67c34083550fde) (w 0x16dc115860b054a 0x195c102841102f2 0x43403180dd0052 0x1e2a0fcc6cb0226))) (q (q (w 0x8ae06e862d0822 0x2fac5b886010d09 0x1de43b785eb116e 0x43406e862d0456) (w 0x1a22115c6450226 0x2f6414182698b72 0x16343e9433b8e42 0x1b0419d8beb03aa)) (q (w 0x183c152819f06aa 0x43408981f90456 0x37431684110d96 0xc0c0ce419f80c6) (w 0xa441fc419d8062 0x1cf4380819a83ab 0x13f45cf416782ce 0x1ab442b419b8c5e)))) (q (q (q (w 0x13b455341f98052 0x1e2115c02903f2 0x1e645d8bbf093a 0x262a19dc7a50051) (w 0xe3e1978ab30bae 0x24cc035807915d9 0xb8440e882b0fee 0x18c07080c90052)) (q (w 0xe3c44a87931492 0x1d1c3c187ed0676 0x8ac31788830f0a 0x18c1588c0103f2) (w 0x16e4141891080f3 0xc0c17d86c10e42 0x1fda1c7c031022e 0x324170882b15da))) (q (q (w 0x22543c98a490212 0x18bc058803508a2 0x216c1c78c010822 0x7e401486ab0562) (w 0x18c07180d30456 0xfcc4fc407980f2 0x1f0c0fc833b150a 0x235c21983470f02)) (q (w 0x18bc11588830efa 0x1e4031862d0822 0xd542cc854e873f 0x25bc1f486c30e46) (w 0x1e4c3de84330a5e 0xbec2548a8b0ede 0x4542fb89bd0606 0x1044018832f022e))))) (q (q (q (q (w 0xa432b80630c5a 0x456317822b03f2 0x2bc2fb8035174d 0x2c48e898f1326) (w 0x10440ac8c150096 0xfcc07f822b0c5a 0x18c52e881d036a 0xb8408481151056)) (q (w 0xdc4043403583f2 0x9140f98abd0daa 0x2c0ff82250446 0x18e401a80e702a2) (w 0x207441582e101fe 0x297442d81151016 0x1aac34f80630562 0x42403c81f90052))) (q (q (w 0xa434f885f073e 0x235c1e58c2a806b 0xfcc29787950f26 0x1e631684110bee) (w 0x229c08681130676 0x8ac01a80dd0c5e 0x1a7c42f806303f2 0xd1c58440358052)) (q (w 0x202c195885a815f 0xc7453a40e790ae 0x25208aca8d01ff 0xac46008159806a) (w 0x5644fb41f380c6 0x149c01a844d0852 0x2a1424e856a82b3 0x235c2198431068e)))) (q (q (q (w 0xe620fcc62d121e 0xcee260822b8b82 0xa7c56b871316d2 0xf8402d87f7037e) (w 0x113c5d383850712 0x1d441e2813b021a 0x215c41581f90dce 0xd4014841110b6)) (q (w 0x13f427181f30c5e 0x18c07384f709f2 0x20742698a748713 0x17ac0b58adb05f2) (w 0x5ae31684330ef2 0x5f207fc4d301fd 0xa9456284b702d2 0x10cc3bc86ff02d6))) (q (q (w 0xd9c1b2862d1646 0xc379830508a2 0xf14373814100aa 0x7e43be8883021a) (w 0x1c437d41698822 0x2b40b484a706f2 0x1fdc0df829f0812 0xc140a0804b00b6)) (q (w 0xd9454680ff103a 0x7e4373877d08a2 0x104442d88571056 0x39c0cd80718c5a) (w 0xd401480630712 0xc9a073c1f30c5e 0x39a07fc44d0852 0x43409d40e782b2))))))))) (q (q (q (q (q (q (q (q (w 0x235c37783c502f2 0x10441a684330ef2 0x13dc27c862f0cae 0xd40f980e7052a) (w 0x5a6031862d0052 0x115a0b5c44f0275 0x22541e2816b0bd2 0x1de43b788d70dde)) (q (w 0x5ae031862d0822 0x72c56185bb056d 0xe8c2b48391060a 0x10c41a38349069e) (w 0x21642a8816b0866 0x18bc32b841102d2 0x39c14a84f709f2 0x18b4014803503e6))) (q (q (w 0xc7c33a416980c6 0xe6411a81b30c96 0xdc43cd8279008a 0x84c36a857516ae) (w 0x2adc2b485a90b4e 0x10cc2188347093a 0x154431a8411089a 0x1fdc0df81b082d7)) (q (w 0x2c2c28683dd064a 0x7fc2da88cb0d0e 0x4241b286d50ae6 0x22dc3e1888308a2) (w 0x5ac3b78775112a 0x20ac0cf88590aa2 0x5a414a819b10ae 0x18b41588411089a)))) (q (q (q (w 0x19ec01a802900c6 0x39c2e881f30c5e 0x44c03c40e782b2 0x216a03cc8a7021a) (w 0x2cea0acc85f150e 0x25a42e48b75099e 0x217c42b81990c92 0x5e627181698cae)) (q (w 0x5f6014803501ce 0x217c42b86b902d1 0x5424280b4833f 0x114c1a683690d7e) (w 0x235c44a8adb0866 0x181437386e5121e 0x4445cf80a31082 0x5606e862d0822))) (q (q (w 0x81414a817d033e 0xd4014865700c6 0x149c07f402981ce 0xe62014c0350052) (w 0x224a01ac5150a3a 0xc7433a406386ca 0x2d65388aa88147 0x245a073c1cb042d)) (q (w 0x3fe31681d1069a 0x5f61ea83cf0a8d 0x17341ed83dd05dd 0x9ec0d486d48367) (w 0x7ce2e7827704f2 0x230a10bc8730a55 0x2364218429587ea 0x183c07f431f8822))))) (q (q (q (q (w 0x10444ba40ff9236 0x7ce0d981f2864f 0x82a1bccb550d29 0x225424a84511652) (w 0xa02105c7290e5e 0x96e12d820f0e12 0x18b40e8834d01fd 0x1bd4245839881ff)) (q (w 0x2d2140c6490cea 0x32a05ac6150c7a 0x27fc4da804d07d2 0x104409f89e70a5e) (w 0x1e4c3c286ef01b6 0x13b43178883112a 0x19b45b2842c8197 0x173411b4389893a))) (q (q (w 0xbde17b8236873f 0xe8e2b28bef0ad1 0x15d21e4c0430aed 0x1e5429543f98b96) (w 0x3fe2c080fe890b 0xfe2253c29f0be9 0x17d21fcc23710fa 0xb8c31a44bb8b42)) (q (w 0x133e26486748983 0x193455485c3046d 0x8da28ec5a30c2a 0x147433a456b8b46) (w 0x168c12385ee8b53 0x262c1338166848f 0x28bc39086f31222 0x1ecc08b86c10006)))) (q (q (q (w 0xc40ce830305f6 0x38c52e84ed065e 0xb0c15e400381a6 0x18b406e86e2822f) (w 0x67647882c282cf 0x99e37882450acd 0x16d43b788b70d01 0x18b40e886bc8587)) (q (w 0x104407f88588b47 0x24ec2c085a28b77 0x147635585870a3a 0x192c489822b1551) (w 0x23bc33988270c2a 0x1aac20888590a3a 0x2dea115c5bb01c2 0x168e49586470c26))) (q (q (w 0x17ac2d7860f0571 0x2dec361877916d6 0x1d6c3a886470c26 0x10442c081d1069a) (w 0x216406980e30c5a 0x8ac2d7c5bb05f2 0x29341618aa88457 0x19cc24e86150c7a)) (q (w 0x1044355851d0cf2 0x8ac42c84ed0c5e 0xd944e1422b8b5e 0x17bc51c83e10b0e) (w 0x8dc13682730e26 0x2d142a6824705ca 0x91e3558b590b7e 0x1302115c22b1089)))))) (q (q (q (q (q (w 0x215c355826d8126 0x11fc171422b8456 0x159c35a8b668587 0x1aac43386150aca) (w 0x2e6c11542e58b36 0x168a115c8390852 0xd342c084111486 0x62612a81888983)) (q (w 0xbe415b81d110b1 0x1c6444a8be284ab 0x2c4441451d9672 0x16be2f58be88b47) (w 0x2b4052826f0541 0xc0c545873c814b 0x18bc018898b065e 0x25cc219426f89da))) (q (q (w 0x1e02150c355047e 0x25bc22a85b714c6 0x104459c80b116d6 0x127c276862f01ba) (w 0x1c443be8be28163 0x1c644c18be286ab 0x4822ebc7ef0fd2 0x181c2eb86810b72)) (q (w 0x1d6c2ae830305f6 0x9bc0588355111a 0x104421584a9093e 0x18bc2bf81d1051a) (w 0x9d2058c4ed0c5a 0x43437787951432 0x21043bc88d70226 0x293a090c4110862)))) (q (q (q (w 0x136c338426f8c9a 0x8cc19c42758b4e 0x175e1e785728673 0x22ec2f4c1f31579) (w 0x1806488882a8bdf 0x2c3c2ee83a10b31 0x19ce026813e8743 0x1a1e37185f91191)) (q (w 0x2f6412081fb040d 0xd14360832d0e16 0x1c5c08981370686 0x33c06d80cb0e8a) (w 0x13b41468657132e 0x95449d88b28197 0x1f243df85eb11ae 0x273c39841378c5a))) (q (q (w 0xf043388255093a 0x192409b85e30b0e 0x160c20880ff10ea 0xde209bc3f3051a) (w 0x10cc1a383a3000a 0x16d458787bf11ae 0x113409b8551157a 0xfcc2c1862d0822)) (q (w 0x2eec0fd413790b6 0x19ac1078b8500a2 0x74426087170f8e 0x160c06980e310ea) (w 0xc72120c28d07e6 0x2c84368425595c6 0x17842c385b50782 0x1e643a387c30bc6))))) (q (q (q (q (w 0x904344c52f0f3e 0x1ad614683f30b06 0x10ac309864716f1 0x263446e852b0c8f) (w 0x16d458787c10f8e 0xfcc2c186b5157a 0x7ca09bc13710b6 0x120431a81b50296)) (q (w 0x209c4178633157a 0x2c3a0f9c52710ea 0x5fc2da832511ea 0x3fc0f986b5932a) (w 0x138c208844d0852 0xfcc248828d0b06 0x154c0f946b990b6 0x124422684290482))) (q (q (w 0x1ad435c885b07e6 0xa341f9858309c6 0x19d209bc13710b6 0x2ab424e882904aa) (w 0xe5a0f9c6490a56 0xfcc208857d069a 0x1e5c4c6879511ae 0xe6418e84ce84ab)) (q (w 0x2af413a85c90b96 0x19240f98255107a 0x7ce1f984911032 0x2cec37a84c917f5) (w 0x26540bf8279063a 0x124440c81f309c6 0x20fc42183f30c92 0x29cc50b4137826e)))) (q (q (q (w 0x18d4161885683e7 0x70c2a542558c66 0x4dc12a427588fe 0x19d41378678826f) (w 0xa343004255863a 0x52c0aa85e910b6 0x18cc55e86350b6a 0x16ec0aac67b089a)) (q (w 0x9be226842913ee 0x17ac1e58bf311f5 0x1f0c5f983a08587 0xa343bc87750bd6) (w 0x4dc1378856872f 0xe861af83a284df 0x2782137c26d04dd 0x7d432a44cf80be))) (q (q (w 0x1de41b287190daa 0x17c2c1843306b6 0x1d1c33f833c86b7 0x152e1468779072e) (w 0x113435ac42913ed 0x28b41de893c8d73 0x181c15c8b8105f2 0x1cc43d5855d0c1e)) (q (w 0x7441a684c10fda 0x20d42008871036a 0x21b4276800302aa 0x384064862f0c5a) (w 0x2c605883268007 0x1d1c44a898b0b45 0x3a43cf879306d2 0x3743178411177e))))))) (q (q (q (q (q (q (w 0x225c4d844c189da 0xe4459c83690c26 0x10ac254849f140a 0xa342c184110982) (w 0x215a001c00310ae 0x2c4410415582aa 0x554001881f1046 0x4dc13780e10d72)) (q (w 0x6ba001c83904da 0x1fe146807f1652 0x6d433780f311c9 0x20dc55b83a30ad2) (w 0x10cc1c48aad068e 0x1efc3e388d711ba 0x154455e85b5161e 0x21bc32b89ad0822))) (q (q (w 0x1fc40a869f0d5a 0x18b420880ff10ea 0xfcc24888270b06 0x1ab44378657135a) (w 0x1441bf41378d3e 0x13ac2728ba71646 0x2374323842d0a56 0x1f043e388d7131a)) (q (w 0x160c31684110f7e 0x9020aac0d307e6 0x5541e185b5157a 0x21bc2c1828d026e) (w 0x1a7c3568657135a 0xca419682c2826f 0xf0c16087c90f7a 0xfcc276828d0b06)))) (q (q (q (w 0x16d455e85ba8483 0xc7c254849f0482 0x7cc1ad42418c5a 0xa342c1862d00be) (w 0x3fc356886b0aa2 0xf2c5c5854483e7 0x1efc3de88d7116e 0x1de2136c62f0822)) (q (w 0x2b4219804b12a2 0x70403d83470396 0x2adc2b386f104ce 0x2c2c1f085870ff6) (w 0x5dc1368b0f0bba 0xa342c186570822 0x2e2c47d407b8aa2 0x22dc1e58bf30692))) (q (q (w 0xca419685eb12be 0xb043e487bf0f7a 0xa342c1862f0bc2 0x72c10582b684cf) (w 0x15441a383810ad2 0xe5c3f38b8a8417 0xf94105843312be 0x18bc316865704ce)) (q (w 0x82e20880ff0b06 0x72c2ee8487056d 0xd1c55b85690b0e 0x13e427b83970866) (w 0x1ec40f83050416 0xa342c1862d0cae 0x3fc120886b0aa2 0x39c104407b8822))))) (q (q (q (q (w 0x1e143be871911ae 0x6a413982ee81cf 0xf641ea8177031a 0x16641b5418d9062) (w 0x1f0c25b834f17e6 0x1d0c4598433121e 0xc1419e854b0e7e 0x19fc084818d103e)) (q (w 0x114422b84fd09ee 0x11c1ba81f501ce 0x16dc2b9857506ca 0x7cc407807b0b6a) (w 0x18b432b844d0aa2 0xa342c1862f0d3e 0x1ab409b824110d6 0x147203dc41101fe))) (q (q (w 0xe443ac874f039a 0x127c32385b70b32 0x130458785e30952 0x18bc32b841102aa) (w 0x2c41f9828d0b06 0x16dc3f140b190ae 0x1ea073c3e50796 0x4dc356885b0162)) (q (w 0x18bc03c40038006 0xa0c605407989da 0xe001883880f7 0x2112058c38f1565) (w 0x2ab2001c22b0006 0x200207fc98b11be 0x2f645fb4137948a 0x1b042278ac307da)))) (q (q (q (w 0x27d452c81cf179e 0x104402f82a10272 0x184c314862f051a 0x9520aac34d0b06) (w 0x23841a2418d89a6 0x6760ce8a128353 0x3160628497084d 0x2e2a0e6c6a30a15)) (q (w 0x15f45be41f38c5e 0x82e3578b688413 0x2dc2115c1bf0d51 0x189c51d42418c56) (w 0x9b63148a5484cf 0x2602137c623102d 0x189c0bd42a19536 0xb06311872a82f7))) (q (q (w 0x2dca161c625153d 0x12e4364431f8c52 0xdae31283a486b7 0x2f6a1bfc5091791) (w 0x17240d943818c4a 0xe3e314891a8367 0x23f21cbc4170bed 0x145b643a38636)) (q (w 0x187c22485630dc2 0x136416986190cee 0xe9618d810105b2 0x2dba1ecc6ad0d99) (w 0x11dc1bf442795be 0x10ae311872686ff 0x285a090c1210dc5 0x18a4090444f80be)))))) (q (q (q (q (q (w 0xd0a090c41110b2 0x48440886290bb2 0xc9442b828d0822 0x127426f848b12d2) (w 0x192421486f50cea 0x2b8c18944578d3e 0xbe417581111056 0x13ca22bc4571016)) (q (w 0xc6c41d83c104a2 0xaa424683988783 0xc4c11b86f50cea 0xa0223bc69f0c92) (w 0x160431481cd048e 0x2164542885b02d2 0x1a7c35c85270d3e 0x73416f8256839b))) (q (q (w 0x25ac0908856839b 0x241c240849d0c6e 0xac42268429128a 0x4860e6869f0c92) (w 0x91e146869f08ad 0x17c287845b0271 0x2a1440581690c52 0x149c34f841110b2)) (q (w 0x4860e68121048e 0x4e62e882d510b1 0x4e20b4c34d0ee1 0x48416f88770782) (w 0x48620881cd0ba2 0x26e42e485cb08ed 0x217c090855103ce 0x2a5a090c0031072)))) (q (q (q (w 0xb7c55741cd8666 0x21640ab8168848f 0xb2c558415780be 0x2abc0ab859b05ca) (w 0x5520abc4110852 0x1bbc38c88b710f6 0x5a43bc876f0eea 0x175c2a341558822)) (q (w 0x169c1cc850d0b9a 0x134c0c681b90cf2 0xa062a8831b1242 0x159c3e1896d0ae9) (w 0x6bc0e586eb03ea 0x17c2a8844f0282 0x21640d7c28d0b06 0x5560ab885b02aa))) (q (q (w 0x2af425685b50d0d 0x5760ae857282af 0x21643ec849d064d 0xb940f585ee85cb) (w 0xc6c5fe80f51076 0x19ec42d8857089a 0x55c09c42e59056 0xa3407f82e5103a)) (q (w 0x215c42d84ed07e6 0x18bc2088aaf1016 0x3fe0aa82b112d6 0x25ac07f8a371015) (w 0x48441c81550562 0x19342b540ff8006 0x48618e86750cf2 0x149c0cf81790029))))) (q (q (q (q (w 0x217c34f86330902 0x11342148657108a 0xa200ac135040a 0x24bc42f41398afa) (w 0x5600a80d102ab 0x16c0a0415781fe 0x82c19d871282f3 0x6fc204829f15ae)) (q (w 0x1c427181790fee 0x1aac31984810a4e 0x66c422885b1056 0x4d4317844d0852) (w 0x1de437780290afa 0x17d2038c41102d2 0x166c0908b1d052e 0x207442d849d0d56))) (q (q (w 0x13b436f807902ce 0x1e631684110852 0x5e43fb8409094d 0x59e0fc859b0dce) (w 0x9e436385330361 0x1b542ba803d008a 0x15440fe808916ae 0xa243b04089837e)) (q (w 0xcfc1a28055065a 0x63440e83050282 0xf140bc87f70112 0x235c3a386ef0bd6) (w 0x216c319816b0ef2 0x1e442b86ad02ce 0x211442c882b0c5a 0x19ec208844d0336)))) (q (q (q (w 0x95a038c0710c5e 0x17a441540798afa 0x292455681090fe6 0x235c44a87951106) (w 0x19ec317844d0ede 0x216c42b83f309da 0xddc4db88608113 0x13b41f980890866)) (q (w 0x216c42b862d14ba 0x120442c8aaf108a 0x18e4208844d0852 0x59e03880d100f2) (w 0x18e40b3847f1015 0x55c014807101a2 0x544613407181fe 0x78449881db0c72))) (q (q (w 0x1e20a8c2dd03de 0x54442c802905ba 0x1c403cc429089a 0x7345a2407181fe) (w 0x3fe350864915c6 0x1cfc45b890f022d 0x67419f41178e7a 0x20e4065885a82a3)) (q (w 0x12044058b1510be 0x1c442b844d0852 0x271c4a985fc8197 0x127c25481cb065e) (w 0xc9c1f9883b05ca 0x216c200862905aa 0xb7c2088859150a 0x20e412384ed0c5e)))))))) (q (q (q (q (q (q (q (w 0x2374567881c82af 0xf0c48887c705ca 0x216c55f8583051a 0x91c0ab883905be) (w 0x32c001885710be 0x55e51782068197 0x32c226869f0d69 0x32c34f800315ca)) (q (w 0x4de09b820e8197 0x59e2a885c91371 0x2894326825102e9 0x251418d89210cf2) (w 0xc0d186ad09a6 0x2d0403880c90196 0x20aa0b5c0030196 0x1c3c45b88c70502))) (q (q (w 0x17c1468583041e 0x25ac42f883910b6 0x186431e82d30396 0x251458b831b144a) (w 0x68c15886ad09a6 0xc06580710192 0xc0658b4102d6 0x25145a081a282d7)) (q (w 0x1c4001816b0c92 0x38440e40038196 0x300403840cb908a 0x5600a800282d7) (w 0x256001809502d5 0x6d40408c1516ad 0x32c044882b0712 0x324208844d0aa2)))) (q (q (q (w 0x384001816b05c2 0x1aac00a862d00e2 0xfcc0584081812a 0x15f442c808110ae) (w 0x1c407180d310b6 0xa404a86ab002a 0xb8451b88450006 0xc03c800302d6)) (q (w 0x5618985608007 0x20aa038c55114f1 0x272411b407981fe 0xfc56a40818626) (w 0x22611a85c31662 0x222c3408a2712fd 0x18243cf87ef172a 0x2c61718aae812b))) (q (q (w 0xd0a07fc8a90275 0x23cc15e4117822e 0x28b20b5c2a7021a 0x2fcc15e860b144e) (w 0x1bbc48788b70f3e 0x74431586e70dca 0x28bc5ec811682eb 0x74431582fb0606)) (q (w 0x243c517845e822f 0x45c0a882b70652 0x5045ee80530d82 0x5ac276862f02ea) (w 0x1b020bac62b03a2 0x285c08b804d00a6 0x5d42bf828d1246 0x13b431581d102d6))))) (q (q (q (q (w 0x2f641348720822f 0x106408680fe82eb 0xbec181817481ff 0xadc0eb876082eb) (w 0x5d20c6c62b17d6 0x2d7c436417580f6 0x45c0aa419b90c6 0x214c17183d910ae)) (q (w 0x20e442c88451016 0x2d8424041178006 0x55658a859b166a 0x149c0aa807f10b5) (w 0x2ccc5bb407f889a 0x1aac2cd8b3502aa 0x6761b284e882ab 0x1fc0aa81af0335))) (q (q (w 0x20e408b8003089a 0x13b40bf881480ff 0xd0c297832509c6 0x1f243e3874711ba) (w 0x160c1f985b50bc2 0x203c4098abd051a 0x201c4068b5f02aa 0xc226811700fe)) (q (w 0x45e550852e80ff 0x444297887f0275 0x8c225415589de 0xaf20cdc35d045e) (w 0xd0a0cfc25b054a 0x1ee5ec833f00f6 0x67e2f58719033d 0x22dc1a2825f0319)))) (q (q (q (w 0x1e4c18288590e8e 0x14b440e8c0d0f3e 0x29d424e84d9087a 0x1ec0ba8352835f) (w 0x1e7c02a87470d82 0x7361f9852f032e 0x29d40d7849d0f95 0x1b0c0eb8858835f)) (q (w 0xf8c24e83910ece 0x14bc29689af07c2 0x76e40e8845172a 0x97c11d80550525) (w 0x22dc1a281790282 0x1e7c3c987470dde 0x73442d820503b6 0xf8c56241db908a))) (q (q (w 0x2e5429789af00aa 0x225437688dd0282 0x76c15b87290e62 0x6bc17c831d103a) (w 0x18bc27681cd10b6 0x4340018853108a 0x2fec0cc41af8226 0x1bd433a8035098a)) (q (w 0x7be42f86490cae 0x5642df84dd0069 0x7620acc85f10b6 0x1c141448283031a) (w 0x1543a386c1068a 0xfcc29781970f3e 0x28d459d41d9856e 0x6644b481f98b92)))))) (q (q (q (q (q (w 0x66642f86490cae 0x138c29788ed03b1 0xbe40ac83f30332 0x211c10981af03de) (w 0x8140fe81ff001a 0x214c3198635108a 0x20ac089810d0006 0x121c2ed41598222)) (q (w 0x16d41f981d90afa 0x169c368885b10b2 0x19c459d85870b42 0x664271803509aa) (w 0x7bc3248ae305f2 0x16a42fa41af90be 0x1fdc1f0849d053e 0x7664e0852f0a5a))) (q (q (w 0x13640e585af1039 0x12c33a829f0442 0x5e40a080b50fee 0x1e7c3c986ef116e) (w 0x63442c40b583b2 0x2cbc090859b04b2 0x216c15b81db09b2 0x2b120ecc845039a)) (q (w 0x1541f1837d176a 0x23740a08b950a5e 0x1ca439888950dda 0x216c05a82f903b2) (w 0x6bc31784ed039a 0x434089882b02b2 0x214c42282050222 0x2cec5a240b58006)))) (q (q (q (w 0x14b41f9849d10b6 0x66432484e30a5e 0xfcc04a415990be 0x13b422a852f082e) (w 0x20aa04ac79f0c5e 0x7f4571886900c6 0x1e7c04a885f02b2 0x4ec37286ef112a)) (q (w 0x18e0018853016a 0x3fc42d81130399 0x2d642f84ed0c5e 0x1b9437788950129) (w 0x217c05a813b012b 0x215c031869f0d56 0x176a031c07f108a 0x2d7c429407f87da))) (q (q (w 0x2f62031c00300c6 0x78c11740b58512 0xc2439040ff8aa2 0x2d41a2415985fa) (w 0x162c03f40b5867e 0x2a5203fc1f30722 0x11543dc84170412 0x2d41148c0a8333)) (q (w 0x2d6360807b80f6 0xd12031c0631015 0x6be18182b70476 0x2654402833503f1) (w 0x203427184ef02fe 0x5fe34f86490006 0x20720e6c4d90145 0x76e0fe81d98242))))) (q (q (q (q (w 0x242c22587911161 0xd5c1cc41ef89b2 0x36408980b483f3 0x22340cc4207819a) (w 0x66639e873f112a 0x82e027836908b1 0x7cc49b832d01bd 0x18bc1f18ac5082e)) (q (w 0x44c33940df89da 0x82e089820a8477 0x2d2123cb5f10ad 0xf1c42c819906d2) (w 0x114c474885b157e 0x2254317824709da 0x23744fe40b5916e 0x216c10384ed0e8a))) (q (q (w 0x33406c80b510ae 0x27f442d40b596be 0x2d43c9824709da 0x136440e40b580c6) (w 0xd8400280b28333 0x166c3898b91079e 0x2ce14b8c330b42 0x48459781150b86)) (q (w 0x2d435581db103a 0x18c06a80c90332 0x14ba0ccc00310a6 0x290c46e8bd101be) (w 0x2c405a40df89da 0x2c600188530332 0x2cbc08a81fd0165 0x1aac26c81210b86)))) (q (q (q (w 0x2c442240b385c6 0x192457181cc8163 0x4560b88398816b 0x217a059c0b3155d) (w 0x35440e40b18162 0x148205ac69f016a 0x732090c393072a 0x192434f8abd0b96)) (q (w 0x5c4059878682e3 0xc5419b88570242 0x2d440e84d90cea 0x2d7c05886490d3e) (w 0x18c06a80c9089a 0x18e422800310a6 0x14422980331455 0x18c40540b186d2))) (q (q (w 0xfcc14681a880c7 0x1d6c12482b68167 0x4860f882d6816b 0x5c6207860d1091) (w 0x20720ccc41d0c41 0x169c1cc41a9860a 0x76e30889b0839b 0xe2a0f8c3f50fed)) (q (w 0x192c52f408f811e 0x2adc2e0843d03f2 0x81e58a859b157a 0x80c21f80050241) (w 0x20613983130102 0x15b2090c63b1015 0x219c4a382cb087a 0x2ad43248b250b36))))))) (q (q (q (q (w 0xd940408a388493 0x2d1403c88910c3a 0x20e402f8b59162a 0x1e60908a470492) (w 0x15ea040c5fb02e1 0x4862e6820106e2 0x23dc59a861515fd 0x5c62cd8a5f155e)) (q (w 0x9261f583e30721 0x95e1f584b10a61 0x96e196827f0685 0x97e50589290325) (w 0x2002134c2a51795 0x2b0a02bc05706a2 0x302c134428180a6 0x4643358b851786))) (q (q (w 0xc24142834484d3 0x1a0413285bc8527 0xeb41d48564854b 0x3ec56e42a78816) (w 0xb9602a8a6e85ab 0x63217dc41913a9 0x2d1c3a643038226 0x255c16b43138eb6)) (q (w 0x74c00b43158cee 0xc763378a78802f 0x9a2193c3570891 0x1c9448789a30f86) (w 0x139439f87410e86 0xfcc059834509d6 0xf8c3da4269851a 0x25604a813e8667)))) (q (q (q (w 0x10640b184a30911 0x46452d867d1786 0x1c7c1a180b100ae 0x1d1c44a898d0f86) (w 0x1e642dc830905fa 0x2cc3cf87930f2e 0x13b41f9852f022e 0x15e2c0828d01ce)) (q (w 0x25a42da84e3022d 0x1ed2058c6490d2e 0x22dc12d8a2d0c8a 0xd2c1b380e78e8e) (w 0x263c4c9879f0f26 0x58e27685810a5e 0x39e3cf80e70f25 0x56612d8159067d))) (w 0x14bc4d7827f0665 0x237410781cf04ae 0x1d043a288b71346 0x107c5810e7a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(6,13356032097),(9,25389988096791959916683270),(10,9334881263145949929620),(11,1072086601907026440054445768709),(12,7969822190145161576581),(20,92915712581717),(24,572010483016966175),(26,140202699489439),(28,8412530502476195242009),(29,7969822190145161560199),(30,15167725703),(31,117661570228361),(36,968366839288701063),(43,38387564191842029172760605),(44,1261030437329993745),(49,139100301754455),(50,65288783476248604302254213),(52,11140980807),(56,1062975418825867432),(57,3579091736498750930966),(60,5192928284428313553105755893932119),(61,1819630179841876021),(63,67798376576661560934468368525093953614),(64,881479806750249125659288428580),(67,1144046262788145329),(68,72845676766087645517676713),(71,3837283093786361249800),(72,8449599696438547423365),(73,17181712537),(74,4685909891716514758664),(77,38388006981253793082736700),(78,154487894016080),(79,75566055071190431028576410),(80,14496899225),(81,9445872513898734010525),(82,594274089346039146732810502280),(85,62870636581021727692275848),(87,15369273413),(88,5192928284426431534807938820079664),(89,508960090515537961),(90,567642167764628043597491691458048284762148),(96,130857051938942),(97,12081062043),(98,117661972979867),(99,968373436358566035),(101,98966516178965),(104,12416524312),(107,12544222866020157857817),(111,4784029853368546820986405384960161561041764356),(114,25389360799403214108672004),(115,7160005062526462318928526701854761),(116,38387564173824881884545094),(118,815233455163998236),(120,7969952822025031950483),(124,3023169),(126,6936804533563372576901),(127,125908376952965),(133,631416522207749615694822744212),(138,75566055071188231870718099),(139,34156213156237184156172336),(140,13577312604388730732585),(141,140203907596385),(142,14131093233365957648466),(144,124258706907271),(149,5940549733249736392838),(150,117658348617879),(152,37782363340203724858834988),(153,8993669139),(155,279805884528780543951089467400),(156,761170466211291221),(162,14496997529),(163,14966907031),(164,111229624522298881059979333),(168,38387674840762030773149716),(170,3579060207449779937300),(171,122112428514800503626170376),(172,14906410433261225713693),(174,103371939245108273464664146),(177,21103888034747868135388621272319860744),(178,16846274758),(179,17114636495),(180,1531279404348096532),(181,35062058741003644666282003),(184,9445872508951536042152),(185,175925887311889),(186,14905541230838709461045),(188,153933305774097),(189,1711436586065690677),(190,9445746396615621009568),(191,77078355737534382970953752),(192,4612235519711582265385),(193,15790975927630359339028),(194,1585336894333091871),(195,153934379556886),(196,71635791567149200395419796),(198,93091014622874453569339398),(202,9408965499558397796542),(203,3579091732646768836616),(204,1126024166355148978),(205,8449626720235536687237),(206,1477290092405784584),(207,71946818311178478120033196695053467654),(208,67405731857672160349945996),(209,85772108210197),(210,4612235521360849780796),(212,10469482549),(213,17181614233),(215,1441321209106374676),(217,1076474121133744278),(227,1013398437112283152),(230,1139541013222342862),(231,10920940921525658525704),(234,13577312604388730871825),(236,9445872508950931685404),(237,12618144956902162350131),(239,7859141737249454235781),(242,1824027674583752780),(243,1139536614974202029),(247,633901773527669420900828291220),(248,9664471121),(249,1720444884026613847),(252,1031444175731146949),(259,9445872508951535984737),(260,1603343596529541197),(261,51682885181447),(263,53337849474218510918371261765757673480),(264,140204712566953),(267,30528956037008634526974032),(271,1031448573710205077),(277,9408924968811890991249),(278,139103322169528),(279,1031448573777313925),(285,1261055727171215367),(286,14020966716627279904813),(287,89464348029139843910148101),(288,11363649242107861958661),(289,15100977305),(291,16980287584),(292,224306882363473),(298,9445872502353861918877),(301,175930383654953),(303,4624934147632103109475549521879188),(307,14020088513050473570349),(308,2292169807269766122477857777557545),(309,4169419077552741957661),(310,1531292599561445461),(311,107599010140684363212816420),(314,9445746396615687774361),(320,15089828488003660734473),(323,1783494178157273166),(329,175924880678941),(330,12101532540045590077457),(332,14020088509750529458227),(334,1783495277937418316),(336,9408654724793481027741),(338,7748786679091591310113872567451711),(339,8855468603955100655822),(345,27204041026120535947534340),(347,1387141674136010772),(352,14020088513050473963612),(353,15385147560759206117436),(354,8043753310768959438996),(355,102266997989525),(356,508939744919584785),(358,120960709206164),(360,8449455565305607004329),(362,567040921078007448507069440149),(365,6936791021115223023769),(370,12101532542244747419653),(372,1135011022027194523),(373,270242367599198228),(375,76774980683611986398986382),(376,175930249445405),(377,13134536697924198768681),(378,124258908332187),(379,619027450555899340452879655069),(381,12618104422856248205331),(384,14020088509751603191861),(385,6247232248109000562014383411224596),(393,69293230444580865728946023984297058345),(394,42041906563379013144375681031152746644),(396,436900847075950640),(398,77682818994189793674821800),(399,31435797966662248050589704),(400,138551150149807),(401,8449626715836214706308),(403,8449599694789079048340),(405,132506252026009),(412,139650795946157),(416,209461126332464),(426,1030001779834429645858621652999),(428,117108256440344),(429,4612068857384486019092),(437,15385147574503101579341),(444,1076484570118160518),(447,1013428126007681177),(448,15385147574503235821645),(449,12101573074642400837702),(451,562996686222671901),(454,12101532530699741241369),(455,257522057164249056065618214932),(456,224306412503116),(459,4280081524298089144340),(462,14647975849153043619865),(463,131405532577964),(464,626466879220458553219195666564),(465,1139511872942481555),(466,1139527816062607517),(471,38387896309796550080167998),(481,13577312605488242499632),(484,124258102730887),(485,1860056472676393039),(486,122060220833942),(489,67103094659984316997820566),(495,972895731106103431),(508,1148542162277073065),(512,131956697014313),(530,563017029335293981),(531,1153060607123431581),(533,4612194980717128286268),(535,1531274456545656852),(539,972895731106177159),(553,1540282755446259734),(557,86867257270295),(559,27917778992),(560,4132570614954423861292),(561,107598678076773038303895588),(567,1013430876867567764),(569,1139528917520195737),(578,1873550777609060432),(586,3481897),(588,77380661308244735986753693),(605,9445872508950126633136),(606,14429790361),(615,270242368672964628),(622,1153054011731583152),(624,14430150840),(627,31433842382079911780335624),(637,66499000473372251483439244),(639,8265118742703144231064),(653,1032479775865302696979031826500),(655,175929444237353),(657,9371954918370355814558),(676,77379554490087314904318097),(679,13577375657532561621039),(683,61150491679154695724429164440912732168),(687,126034796825896133218549828),(688,6936804533563708219540),(695,10920940892388331929625),(712,14020088513050675388461),(719,1085493419445690537),(726,25568968752),(738,98967322140813),(739,9445881521099398045855),(745,12349284436),(757,3547445),(758,1153061708514558160),(768,711638567495671856),(777,12101532534548031938567),(797,140751784026265),(801,16174743678),(810,10920981424784978264089),(816,309521885896220996390659399721),(819,2576175540341064627155385100779568),(820,15975263202941212065817),(836,5192928284423590695684342410772528),(838,1157563659545469103),(842,124258102870150),(845,1589821251701473300),(859,216055242866692),(861,562996686222655517),(864,222652312633348),(865,224851335888900),(866,6789217066326523355284),(871,216060075294796),(873,16175079608),(874,15369552038),(875,3219725),(877,3547409),(884,14295670937),(886,3514649),(887,3547417),(888,8707894651362471149736),(891,17114611887),(892,287233524580101964751369175048),(894,86869942214751),(902,3350823),(906,115154464449364470646194244),(908,3547433),(910,4279923881266418958372),(912,222105241501740),(913,224854020571180),(914,222657145061452),(918,14563876950),(921,8302007728900404797638),(924,3350847),(925,508966136084504593),(931,3547457),(932,3252551),(937,3023177),(938,1013430327178879174),(939,4612208498113080041532),(941,126034354072493372836585513),(942,138548934582325),(943,14295572633),(945,563012082606710825),(946,14020088513050473963580),(948,33853465129440271045066768),(953,309521886338902317915691253780),(955,128150748948012475185659933),(959,38388006841633956014825492),(964,217707530518559),(967,828761847171096613),(973,1144046262788087982),(974,4612194980716322430993),(976,1787976885586771972),(979,3449189),(980,3481957),(986,7748194939218307931000001173766188),(987,828759099802173573),(993,3481969),(999,287234733948715503540509515858),(1000,17046167583),(1003,4612194980717128024105),(1004,4624934140076169162931527503552660),(1010,3136320334185749331972),(1017,725163654659670032),(1022,77379554463061318959366301),(1023,77379554476576516559077533),(1024,12101573076292473487368),(1028,2535588436701564793015233724072004),(1042,35062427820024499074736153),(1046,999917878961684612),(1049,124252263604263),(1056,35062243352584858605109268),(1059,101716705206406),(1063,1157550457016516708),(1074,66497856896837421320347796),(1076,140201021530278),(1083,140202833543321),(1085,3481929),(1086,102266125492391),(1090,6383316631413488566420),(1091,940937193163764747767149928516),(1092,123709890871453),(1093,1720444882952806462),(1094,3416421),(1095,2535603292889062655211326757535792),(1096,3579060201952221798408),(1097,12618009843414641926169),(1098,3383639),(1100,3416445),(1101,37783211994024354570174524),(1102,309521886338974382107604516944),(1103,37783433390988083753369692),(1104,4612235513113774637133),(1105,7564052382712138514580),(1106,544759509646406076895413289100),(1109,1153061708313157822),(1111,1022420481855627428),(1113,12544308438262644121620),(1114,12101573076290526912520),(1115,3383679),(1116,3137917),(1117,87421443301508),(1118,1022418282630906004),(1119,93091568025196665124397081),(1120,124259915194503),(1122,3121473),(1124,38387896309803697107091548),(1126,14093884498194169970782),(1127,4685968444013859700798),(1128,17114833112),(1130,7859141737249454276765),(1131,3416405),(1133,68915560935102388437680260),(1134,3514721),(1137,3394583752915957235732),(1139,3449173),(1140,115465033918161135642271766),(1141,1153060609605738557),(1142,2892085),(1144,3137857),(1148,1080961229026295973),(1149,3320765255823988736044),(1150,846777897163399315),(1151,959370087072440467),(1152,959366236432547972),(1153,12101573076290526978065),(1154,3394583752915957219336),(1156,21476401200),(1157,9335025395928627650708),(1158,15973785798),(1159,3416373),(1160,572017632325533727),(1162,1535760461839237140),(1164,16912711741),(1167,572025877991653407),(1169,4169419057209629024276),(1170,37783433354950489835978772),(1171,35062427851552446051024916),(1173,3514709),(1174,25692699239112873404039188),(1175,17114833080),(1176,17181352105),(1178,1153060607593250925),(1180,9335052421375286984858),(1183,12544308434413078077460),(1184,3394583752916225695752),(1185,828759099801927815),(1187,17114734808),(1188,3579051193653321211912),(1189,9445818464103182999717),(1190,812187197062818173496804802566),(1191,3121461),(1194,37783433305389451108974621),(1196,14020097521897922011165),(1197,1878069770868924493),(1198,959350843269759108),(1200,4612100396326377136148),(1201,563017030878797872),(1202,12416393268),(1203,12544240884268098854917),(1205,12415565848),(1207,1837530776884428881),(1208,4686036008453496356924),(1211,3837193009700259790856),(1212,1585320401255964703),(1213,1017933926738911410),(1214,4132570621552836050990),(1217,3449175),(1218,3137879),(1219,14130737436900431904838),(1220,12416622616),(1221,175930383663135),(1222,3449161),(1223,3837359668177857445896),(1224,4169432588352093732872),(1225,3837359668177857462280),(1228,175930384293947),(1229,9298240002969432588484),(1230,76171182140342292813521032),(1231,628949710622483077491944824987),(1232,1139531116677685405),(1233,3449129),(1234,13614165527149926449160),(1235,180876173099088),(1236,15385147574505182036028),(1237,37783433390982036103757884),(1238,141295700902000),(1239,1585336894333083677),(1240,12618144956902162448454),(1241,228704928890960),(1244,17114710242),(1245,1261054626988498963),(1246,314471832406347153318309511188),(1247,1139536614974398628),(1249,287234733948715503539704086596),(1251,4686022498754461564959),(1253,107598678076773038304157764),(1254,126034501659974905484714052),(1256,129757741858885),(1257,1032513327836991075439786762322),(1259,15348200031615281922118),(1260,37783433390982036238073916),(1261,716152614832693380),(1262,8744747577974843482260),(1263,89464348029142593159110694),(1265,9335025395928627847325),(1266,35666890770370808653692998),(1268,4686035998007800537158),(1270,129661574212671980068962324),(1271,62870636594536924620849285),(1272,1139534965237235890),(1273,12545173132139743846429),(1274,12101519022650443505689),(1277,14020097521899197399100),(1281,436900847075967036),(1283,1585335794821406800),(1284,14020097521898996146236),(1287,1711436585662906427),(1290,193521630584924),(1291,31433842382078812268691464),(1292,1261054627659587589),(1293,1153054011731607725),(1294,77380550699847784177729740),(1295,1139542110049312935),(1296,17181630677),(1297,114861087508177387602452557),(1299,115465402853049208513765455),(1300,140204578291884),(1302,945824577910340334819348168748),(1303,222105241526313),(1304,940942028867007175288410374204),(1310,175925082054687),(1311,1720444884563640379),(1312,3320801285721727492102),(1313,3514697),(1317,1531279404817883156),(1318,1531279404817883218),(1320,77380587521246997182128276),(1321,3121493),(1323,11400650838089163833364),(1324,12101519014403300991001),(1325,218254266122244),(1327,9445872513900143747292),(1328,3837202016899514548249),(1330,279256163923705876),(1331,563000536660877337),(1332,9335115471767049961629),(1333,7727885293725235147024144244703252),(1334,77380550699847784177467564),(1341,8412688192243149996164),(1343,62870009391721022342922376),(1344,34156213156237184021954608),(1345,153941761531924),(1346,15301517381),(1350,132504440135849),(1351,563003285439946777),(1352,810716658913681433),(1353,684615869347307573),(1354,217709342736460),(1356,7748194942241508022841750070083628),(1357,103915996954781),(1358,109413085282471),(1361,34156139369260889183748144),(1362,1085493419445756077),(1363,17249050750),(1364,15973761121),(1365,4169419077553211744326),(1367,16980517048),(1370,17114734776),(1371,15839568068),(1373,14093884498192559169598),(1374,15973785697),(1375,15368839265),(1376,14093884491595489370191),(1377,1842020078028251140),(1378,6936876266711220201467943093215236),(1379,309513120556767422680752242692),(1380,137454323122354),(1381,990910679573217413),(1382,3579051193653321211926),(1388,76171182104325592301797508),(1389,1387155418031472669),(1392,9335178530960543547549),(1395,257522057164172478927826354196),(1396,972895731106570390),(1397,1139528917520588948),(1400,17114603736),(1401,16175079639),(1402,8302007727800557535380),(1403,122060220833927),(1404,71637304344289428509073540),(1405,124258102878343),(1408,9335025395928627650713),(1409,8302007727800892760212),(1410,990910679572709523),(1411,138554573168781),(1412,15369535652),(1413,1657386792662138897),(1414,16980386008),(1415,13577312605488242360361),(1416,1387177408264028196),(1417,77682818994189795419660457),(1418,16980517080),(1420,193529012559952),(1423,999919528296767638),(1427,140204712853688),(1429,8449626718586067517589),(1430,175930249560117),(1433,17181712597),(1434,9335137994716076212392),(1435,38388006990268139364401237),(1436,1842018980395655174),(1438,4612235521360111845405),(1439,107598678058756990325923876),(1441,8449563661043385147557),(1444,14429888665),(1445,17114603704),(1446,115457101795695841518559319),(1447,14093884498193632993367),(1448,193520556802065),(1451,124259176595590),(1452,17114734818),(1454,125907236200617),(1455,16980386005),(1457,7748752081750438591184983821000783),(1471,9482775003198496850098),(1473,77380144799411770892746909),(1475,14020088513050675216429),(1476,1013428677843869843),(1478,38386900045993434027507756),(1480,1022438075987951764),(1481,1261055726500126728),(1482,193520556818509),(1483,29319771904421380357472300),(1484,1139543212245622996),(1486,175930383761439),(1488,124259243729031),(1489,1085491767493886121),(1490,8744770122914773704864),(1493,116561924366485),(1494,15976758422209103831069),(1495,95668787273879),(1497,1013429226996031622),(1499,14020088509751603454037),(1500,10920940892388331913241),(1504,15384967400829514850329),(1505,34156176249234388490338350),(1506,1139548710608666793),(1507,309521886338974384306493497426),(1509,11363649245956354228265),(1510,222852783928994738480156295172),(1514,15054128499942889365598),(1515,1585320400853270605),(1516,222109872152620),(1518,10330568516986596392967),(1519,945889557857643590370040889423),(1520,14020088513050675290157),(1522,14020088509751603200059),(1525,1387164214124453908),(1526,1711436585663037499),(1528,13577312604388730724423),(1530,1837538475210555468),(1536,98966247743509),(1539,940927521757207821935511511076),(1541,222105442885678),(1545,83023128215684),(1547,1842018978516606982),(1548,115457101795695841719599151),(1554,4686035992509906411545),(1558,1139536614974136489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1460181 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26bc3928bd902b1 0x58c1f183eb01ce 0x37a073c29309da 0x83c44a88b703a6) (w 0x13b42c0873d0e8a 0x25206fc0e700be 0x2072073c98900be 0x17c086885901be)) (q (w 0x39c4b580df8c5e 0x18c1588aaf0ba2 0x6ac03184271072 0x217a073c8570d56) (w 0x18c073885700f2 0x200203cc6ab0356 0x12541f9828d0aae 0x2422073c7c310f6))) (q (q (w 0xa3407380b10e86 0x216c42c885f07e6 0x1a22058c05f0802 0x20541f9828d02fe) (w 0x20e420080b11026 0x7ba058c85700f2 0x6ac058415981ee 0x18c23e81588163)) (q (w 0xc140594159884e 0x58e0d580628167 0x25602f80df0129 0x204c40880571005) (w 0x5fe02b881c81bf 0x25606f809510b2 0x2c40b1863b1072 0x2c642b807902b2)))) (q (q (q (w 0xc5204ac09510bd 0x185c30f8ae10766 0xc6c31889e30896 0x37e26c8101074a) (w 0x18c06f80951071 0x16d408b40958d3e 0x186c1f984ed1552 0x56623e8b0110b6)) (q (w 0x5660ac828d10b5 0x277c1c288330785 0xfcc38887510f7e 0x58c446831282c7) (w 0x26b44278851051a 0x185c30d834702b2 0x3dc06f8b010896 0x11f434f865709b2))) (q (q (w 0xc143ad845e82b3 0x7bc1a5826883df 0x209c1468851060a 0x20820f7c9ad109e) (w 0x216c276817f0166 0x213402b881a8167 0x5640f780b31096 0x20e434f86570802)) (q (w 0x1e442b80950dd2 0x146a02bcb5f0162 0x69203cc57d069a 0x18441c74095860e) (w 0x7442c0834d15ce 0x2ce23c8b268163 0x5ea0acc4751619 0xcbc04a417f9172))))) (q (q (q (q (w 0x7be3558206812b 0x81e22582d50885 0x83e28683d30a85 0x111420680b913b5) (w 0x10742a181ad0362 0xd5c10781f90a06 0x8c419c40b986ba 0x15440bd85870de2)) (q (w 0xc9419e873f1132 0x2164146885f0c7e 0x81a0d6c8390ec6 0x10d205cc1bd0172) (w 0xadc30881cb015e 0x1f8449585eb15b6 0x12e406589fb0306 0x1d8c42c8627103a))) (q (q (w 0x2e41ae88ba815f 0x16b44fd40b9840e 0x2bc42980b9093a 0x216414686270eba) (w 0x20e442e885b0ec6 0x3ac460800a815f 0x1274166855101f6 0x1aec4b8885510a6)) (q (w 0x2bc41587d1123e 0xa343b18859035a 0x1a9c358885f10b6 0x207442e88570c4e) (w 0xb7c31882e11072 0xf0a057c9650eba 0x12cc21540b98b06 0x16242bf85dc81d7)))) (q (q (q (w 0x15d454e85728307 0x3e607c85de835b 0x1b63db806d0449 0x6f62b3824f0de1) (w 0x198a103c5050a91 0x1142107c65f0bf2 0x25da034c8cd00d2 0x2e32127c2850616)) (q (w 0x8ba12bc30b05fe 0x1f92134c1eb117a 0x10bc218802d001e 0x11ba007c13b0282) (w 0xc429402d8202 0xc14018427f90aa 0xb5618380308527 0x17c217ec01d1339))) (q (q (w 0x18340b443058b66 0xc1c19e43098162 0xc5646e8b188627 0xfcc25580790909) (w 0xcde34d852a8667 0x221a19cc0dd0611 0x90219dc3490b1e 0x18ac487888d08c6)) (q (w 0x2bc43cd424183ae 0xd121a9c6d50aea 0x1334016435d8522 0x5f60be8374805b) (w 0xcea1b4c9350ab1 0x36c360433b896a 0x9dc2e74377819e 0x111a1bec5770ae6)))))) (q (q (q (q (q (w 0x18945e3438988e2 0xfcc03c89d68717 0x4fc00981408783 0x4fe32781988027) (w 0x182430385f90f9d 0x2fc40178a40878b 0x127c1f983831002 0x24fa017c34d0952)) (q (w 0x235c4878adb01c2 0xf66353849887a7 0x100639f8899041d 0x83e10788c50a3d) (w 0x18443b9440b861a 0x189452b82bf0c16 0x226414c8bca857f 0x22646034299921e))) (q (q (w 0x974198440d921e 0x18603089428833 0x14c2213c47b0c71 0x10343ca4435895e) (w 0x64a21fc627142a 0xc1c38e4449836a 0xf8c039444f8c4e 0x8c1c4445589d6)) (q (w 0x7e21c4c41b004e 0x20b4234848b07aa 0xf6c23244578836 0xf6c23544598ae6) (w 0xf2434a43db87ae 0x117e1b787328793 0x64a078c41f01e1 0xda20c5c18b05d2)))) (q (q (q (w 0x2f0421982f90c1a 0xba631688d7111a 0x1e521b4c501163d 0x2432231c79f175a) (w 0x28f2060c5510182 0xf8c39288fb145e 0x8f4298897907d6 0x22643a2879f141e)) (q (w 0x189437386ed0dde 0x2e1c2cb446f8956 0x2a5413686410cb2 0x18941f583f307c6) (w 0x226446b87b10956 0x8f43c4834288ef 0x11dc298879f0e8e 0x189444c8a0f145e))) (q (q (w 0x25e4124423d8956 0x1b0c11e87950a62 0x28640c3810f0d82 0x12ac237839d1376) (w 0x47e08f8468821f 0x2bd204dc4ed0135 0xf141c5418786ae 0x92623e8062847b)) (q (w 0xb8a1a1c05f1291 0xe76319863508f2 0x12ea1e2c5511859 0x2740bc4407880e) (w 0x49c005409d87ea 0x412093c82d0252 0x48c1714105800a 0x74c06d8a168253))))) (q (q (q (q (w 0x11be25c840a83a7 0xbf223bc7530231 0x78c2b385690766 0x12164558aa885fb) (w 0x5f2243c5870de1 0x15444868575008e 0x15d4023884682fb 0x3144cf40478ae6)) (q (w 0x119c24986208913 0x188205bc0b70176 0x111c2478457017e 0x154420d80b7088a) (w 0x2fe2ce8ab6816f 0x296a223c0c30935 0x2c7a22bc055009e 0x1192245c4790246))) (q (q (w 0xe32246c4710836 0x4e02f823b0026 0x1a12247c3930a45 0xf8c29542a5854a) (w 0x19c4f7449189e2 0x2bdc60983cc8927 0x4160048104879b 0xb3224ac4c709f5)) (q (w 0x106c2388acb079a 0x125e22b8a94879b 0x1efc44688991461 0x12662c4857d0bb6) (w 0xd7a13cc2790b9d 0x5a224fc021076a 0x235c1a685891396 0xf9447d44a7911a)))) (q (q (q (w 0x19541c685dd04c6 0xe9c392438d851a 0x196c32e84f917b2 0x1f840f988cd0d06) (w 0x18bc39485eb116e 0x18bc5b141f38c7e 0x13b429788b7112a 0xe4c1e78304874f)) (q (w 0x235414b8a8d0112 0xb742708aa90c3a 0xdd41ea81948113 0xa5e167821e832b) (w 0x27c2182cb430acd 0x4fc1cc43cf8842 0xffc053413f8b92 0x3841ad408b8116))) (q (q (w 0x7e42b2435b870e 0xe1c57c8b08870f 0x2ada1eac55103f2 0xfe21dcc3b9076a) (w 0x2e5a1ffc6150ca2 0x2e54296852f0942 0x2aec13288cc8963 0x12de48a843284cb)) (q (w 0x9a2245c5130915 0x189c18041038206 0x47e211811e84d3 0x2cfa180c625176d) (w 0xdbc22c44bb8c52 0xd6e187835a88b3 0x11521a9c55106a5 0x189c206445586ce))))))) (q (q (q (q (q (q (w 0x5ae066816a881b 0x12da14cc6230531 0x40412f44b78c5a 0x256313809484bf) (w 0x39a029c05303a5 0x15f403f40e78b02 0x74e06e82e880ff 0x64a0b1c57f02c5)) (q (w 0x9362e2818b049a 0xba658389dd0315 0x15445ae81e10645 0xe4427b82a48647) (w 0x2f5a152cbf50f76 0x16941dd43eb87d6 0x2403740838106 0x18fc160406f800e))) (q (q (w 0x189c18788be8583 0x24e35880928777 0xf32260c0ef1609 0x10440b444c78a12) (w 0x137e23b89f489a7 0x19a2274c60d13d9 0xce405887790c1e 0xe3a058c0dd03a2)) (q (w 0x126a06ec92d0c1e 0x2b620b7c16f0986 0xdf434a8393000a 0xdd434a43398aa2) (w 0x13ce24e87d8871f 0x121635285bf0909 0x13de32785150d31 0x1ea40b1854d0975)))) (q (q (q (w 0xd340e8877511ae 0x127c0ee818a82c7 0x15441748ab70ace 0x13ce17c84f28317) (w 0xc0227dc509024d 0x1d2c49586cf0fbe 0xcc3f2836d02d2 0x8fc52c83ed07ca)) (q (w 0x1efc2f1856f027a 0xa3437387110ea2 0x18a42c084a70b12 0x1da2019c05f069a) (w 0x10bc13683bf096a 0x24ac02c89f514b2 0x1eb43d586ef1486 0x1d400b4059869a))) (q (q (w 0xfec3b586d70d6e 0x2f941c640179446 0x160431485890676 0x22343df8a43069a) (w 0x24ac13687a90fba 0x183452640758f56 0x4ec140814084db 0x165420083448503)) (q (w 0x10d2180c2850616 0x13ac272839112de 0x13b4132433b97aa 0x2f845c688cc84cb) (w 0xca444c836b116e 0x199c3df87bd065a 0x18fc2bf86230306 0x2f921b5c4110c5e))))) (q (q (q (q (w 0xd0617f83290682 0x24ac17f81310859 0x15342ac87ab00ea 0x16d4131857b0fca) (w 0x60c0fa8365006e 0x8fc2b781cf14b2 0x15fc38887510f7e 0x17c14685890c46)) (q (w 0x1d60fb84e6806f 0x60e2c984b50715 0x72c36a819d1611 0x268c1068bb903ea) (w 0xb020cec05f131a 0x1e43ca41f794a6 0xf1c2304079942a 0xebc4f282ff065a))) (q (q (w 0x188c46483010136 0x836276862f0c7e 0x96c5f08bdf0f69 0x1d1c44c8895116e) (w 0x188c3cf87950f26 0x266211fc62f0c7e 0x1ed447d87ef0e8e 0x289c4c289b084c7)) (q (w 0x13b4297862f077e 0xa142d68be086db 0x96a185c6230616 0x2f641318abb11e2) (w 0x128411f836d0e4a 0xc2c27688a1041a 0x23c4132420d8c7e 0xe9a11fc62f04b6)))) (q (q (q (w 0xdb639e874511ba 0x1a52075c30d01d5 0x30c3104195832a 0x6743e040c5818a) (w 0xfcc55e85b5161e 0x55a186c583051a 0x8fc4cc801103f6 0x6000870d0502)) (q (w 0x264a008c79507d5 0x55e13183e306ce 0x2792008c95b0021 0x23a131c4e5082e) (w 0x1b0c22b820b0a52 0x188c404408f9586 0xe2e2d583868503 0x27ea1c6c3e30a5d))) (q (q (w 0x12844be43af893a 0x194c2cf8ba2877f 0x2cac16c43c78aa2 0x16fc06042d9915e) (w 0x5be281816e8803 0x15445848441043d 0xb0c42944358c72 0x15943f383470882)) (q (w 0x2aa42da85e5169a 0x190c42b863f0c5e 0x18d431c85510d62 0x214c20884b688c3) (w 0xc1c06483470882 0x41c0048bb289cf 0x215c5a5847f06fa 0x32442982bf0956)))))) (q (q (q (q (q (w 0xafe42286390aa2 0xb9c40e81b7031d 0x2dfc17a882b0966 0xfe40aa843f0fee) (w 0x1acc16483f31552 0x11ec21d880b10ae 0xe4c1db82bf08fa 0x139c55b899b160e)) (q (w 0x2174183846110b6 0x18e442a85510192 0x77401181cb0c6a 0xafe21a81e1108a) (w 0x78415f824904fd 0x92642a8639086a 0x115c12e87370661 0x504596834517da))) (q (q (w 0x1cfc3f08893169e 0x17ac44a88b70dda 0xadc3948731121e 0x1b54183836502d6) (w 0x7b442282130c4e 0x72c16780230b6a 0x2c24554858704a2 0x110442a8857156e)) (q (w 0x15440648a2108f6 0x5ae0a9880b0c62 0x84c083800916ad 0x54c2a8821f0046) (w 0xde40d6425d82d6 0x7b408382310012 0x97410f85510046 0xa5c0b581530aa2)))) (q (q (q (w 0x41e0b58551089a 0x87c42b82cf1521 0x214c083885508ea 0x15440a9880b02d6) (w 0x21742558336820f 0x2bcc42b8b3507ea 0x1fdc271868f0b9e 0x53c0a180ad105a)) (q (w 0xec41d482e3029a 0x15941a3835f0726 0x8c41228251035a 0x87c01185c503da) (w 0x214c31985510192 0x1094174881c8047 0xdd41e68853043e 0x2b41be85370a7e))) (q (q (w 0xd743fb81bf0116 0x7fc10c87e10e8e 0x2541a9817b1056 0x18cc42f86b30c7e) (w 0x167c583885b0462 0x7742b3824b0b0e 0x1544616885d060e 0x22e31c82dd108a)) (q (w 0xfcc222849d1135 0x214c20e8ac9058e 0x1a2c42b8399151e 0x22c57881671372) (w 0x161c1d98627060e 0x2c242b3885d10b6 0x8cc0ee8c2d0b3e 0x211406886330aa2))))) (q (q (q (q (w 0x16c2045c63905ba 0x1544584856706ae 0x10405587f6812b 0x3241ba82c9020a) (w 0xeb41db844b079a 0xc1c42d85630b62 0x211442e8a8f10a6 0x10fc24e849a8157)) (q (w 0x2ac1c3841d05ea 0x84c10e821b0daa 0xc1c42980950396 0x1a3c42b885d151e) (w 0x59c1ff83f91372 0x18cc2a88af111a2 0xb7442280d105c2 0x2ae42d808b0c72))) (q (q (w 0xf342c881f310a9 0x2b242f5868d0fc2 0x111406482c7056e 0x72c42d84bf083a) (w 0x15d43cd82350b6a 0x1acc10986d50aa2 0x211418386270c66 0x217431f863905ba)) (q (w 0xada082c0ab10be 0x161c064817b129e 0x4141cc8387030e 0x217435983070c7e) (w 0x217c16e88450c66 0x1b541eb81cb0156 0x154431c82130aea 0x2dc0e68386820b)))) (q (q (q (w 0x18c42a8ba10016 0x1b542ba83d7020a 0xb7417085510426 0x1882082c0ff0c72) (w 0x106c166800b0176 0x19b403188551742 0x4142b380950cca 0xb84319855101fe)) (q (w 0x2ee045863905ba 0xf3c1cc812b07b5 0x20740c881930186 0x9401083f3104a) (w 0x2e84554835f000e 0x9fc337866d10ae 0xd1c1d985b10d5a 0x18cc2a88b090ace))) (q (q (w 0x216c04580d105c2 0x211405d88530c5a 0x1cc2010c63905ba 0x30c15e8939062a) (w 0x19b41cc86210546 0x9642285a70cca 0x16c60581e5032d 0xe6c05387f70592)) (q (w 0x942b2835f093e 0x2c153842307e6 0x1ab413f88571742 0x217c42d80d10c66) (w 0x214c31682e11802 0x72c16e88450176 0xf5c10d821d03c6 0x1b543cd827b04b2)))))))) (q (q (q (q (q (q (q (w 0x8410985750156 0x2152082c5510c72 0x164441581f309f6 0x17ac39f87e1173a) (w 0xc1c31f82b7121e 0x16d4082885d0d66 0x72c0f182130aea 0x214c600862d0042)) (q (w 0x216c055885f0176 0x211417086330aa2 0x2152010c63905ba 0xdcc45b80ab969e) (w 0xab415c800b0e52 0x107436a86210546 0x3fc0e58213078e 0x17044298567070e))) (q (q (w 0x2aa454785b50bca 0x217442b8627060e 0x1aac3588ba310be 0x211404580210d4a) (w 0x18cc2a882dd01a2 0x7b404a40218c72 0x2ee09a82e28117 0x83a082c0210c72)) (q (w 0x211418386f10b0e 0x159c12981888257 0x13bc4154143910a 0x4ac0a181b50632) (w 0xd6c4b0881d0192 0x215442980c50956 0xa3442e8845060e 0xe62062c83910b6)))) (q (q (q (w 0x240ca412b8716 0x4ac20e8b7f055e 0x1a4434585510466 0x16c41db819a8287) (w 0x3140a186f10116 0x18cc35981670d16 0x202c2a88aa90042 0xe1a0a1c857020a)) (q (w 0x214c40e87f3092a 0x32425584b302e6 0x7cc15b840d0e8e 0x72c41587ef0fce) (w 0x159c16a8b4f0472 0x170442f81bd0de2 0xc1c0a186a50bca 0x2aa42da81051016))) (q (q (w 0x20e4319855110ae 0x211431388550042 0x9342b3410590ba 0x70c26680f705d2) (w 0x6b43cd83388287 0x18cc35386b10aa2 0x1494244818e829b 0xe4c1ca83b7174a)) (q (w 0xc843788b070b62 0x70c0a1814d0462 0x1ac435382e3015e 0x18cc2a881050a4e) (w 0x64a082c0210c72 0x2c2416781438596 0x2c1c2d883b70766 0x6e424f8192829b))))) (q (q (q (q (w 0x53c268835e829f 0x159c01382cf0596 0x9e31c85510aca 0xd4c2e78baf0365) (w 0x9c0a68231035a 0x18e401085510372 0x1dfa013c6330d4e 0x9c48c881d0346)) (q (w 0x1a9c42f891f1056 0xa3416f885d0c66 0x1044010883910b6 0x215431c810510a6) (w 0x9c1868856804f 0xac44b580211072 0x9e42d8639020a 0x23428683c905dd))) (q (q (w 0x10741cc83710242 0x24426084450016 0x6e408084cd030e 0x262c178882b103a) (w 0x674353874110be 0x18cc2a8830d10ae 0x18e414682b112d6 0x9c01088390b06)) (q (w 0x9e082885d10b6 0xb3c222841d070d 0x2cdc2b3849d10a6 0x16d42f285c11192) (w 0x18fc31784ed1552 0x1a94358885f10ae 0x154442a8105004e 0x9e42e86330c72)))) (q (q (q (w 0x2361b983c907bd 0xe640fc80f107a9 0x23422c800b016e 0x2362a880210836) (w 0x15440468389045d 0x215c1018352811b 0x216c2d8830d0462 0x159c58483b31072)) (q (w 0x18e4158896b0aa2 0x2aa442b40918042 0x2de2a886b10bca 0x6b42e782af16fd) (w 0x16c404882310466 0xecc1cc8421016e 0x1c3198b090ace 0x1544002869506de))) (q (q (w 0x1efa048c0270042 0xc1c25583c3081a 0x21741a98857051a 0x21140e5808d10a6) (w 0x1bc405b885b0b06 0x18cc04881eb03d2 0x15c42da80271072 0x842a880050d2a)) (q (w 0x1744d285dc81e3 0x9ec05387f7051e 0x72c2da80f104e2 0x160c2c3801f0036) (w 0x16c41d6883910b6 0x7a43788633016e 0x2440f585510042 0x30431f81808037)))))) (q (q (q (q (q (w 0x161c05b885b0036 0x7ac0f488450de2 0x20e431985510122 0x5ea00dc85d0042) (w 0xac42438313118a 0x20ac3e88a6112d6 0x216c5c48583051a 0x80431f86b10016)) (q (w 0x30442b823103ea 0x2aa40d685751372 0x20e431c86330aa2 0x6c010802710ba) (w 0x70c44482e8803f 0x149c11880af0de2 0xce4359836f0f36 0x8c00f86330aa2))) (q (q (w 0x841718027011a 0x12ac54040918c72 0x2174578885707e6 0x7c2da808d10a6) (w 0x8401388390b06 0x20ac3a0898a815f 0x2c4b58b89033a 0x1acc04883730562)) (q (w 0x18cc057885f0672 0x174400d808d0c72 0x8401388390b06 0x2460108839051a) (w 0xb2c057c1a1024d 0xb8c415881d059e 0x20e409a810f0686 0x20ac057881c8183)))) (q (q (q (w 0xb541ad802300e2 0xec4060896b0562 0x159c1a3849f06be 0x179442f88570aca) (w 0x24442d86a50d62 0x234429801b003e 0x18cc2a8885d004e 0x112200dc0210c72)) (q (w 0xe6440e83b909b6 0x27cc011831d07b6 0x235c15881230916 0x1efc4b5880b0bd6) (w 0x160c1e1830d0f92 0x1544554842904fe 0x20e414689111056 0x1aac42d8abf0042))) (q (q (w 0x18cc31c86ad10ae 0x7e00d88d110be 0xa342c183f3022d 0x216c55f80211072) (w 0x23442a84ed0d56 0x1ab442b801f10a6 0x6c468885f0c66 0x7e18688388037)) (q (w 0xf4053402185ba 0x72416888f90016 0x8dc16c88ff010a 0xe4c1e883dd0366) (w 0x15dc1be8277143e 0x42430489b106ca 0x225445b88e9169a 0x14bc19787931056))))) (q (q (q (q (w 0x217c31784ed119e 0x8449783a50206 0x202c55485b50a4e 0x79c0f7885b07e6) (w 0x11f4238885500c6 0xf3a010c5510036 0x1e6c1cc8235055e 0x1c002869509fe)) (q (w 0x8e13f85510742 0x169c2e782310de1 0x8e2a880230726 0xf145e28b9914bd) (w 0x2c241a38824804f 0x15dc12a8213103a 0x1544554836f0b9a 0x9fc23c880b10a6))) (q (q (w 0x1b5201ec6350036 0x30c43e893908ba 0xe641e7842105ce 0x154433a86710b4e) (w 0x1fda038c3c50036 0x19e405382f90592 0xee44df85a7043a 0x173c043839904f6)) (q (w 0xa9c03886490c96 0x15445548527007a 0x6c23c880b1802 0x18d442988450c5a) (w 0xe74013885b07e6 0xe6201ec02104fe 0x3c26484db077a 0xd2437788d7103a)))) (q (q (q (w 0x249c3cf879508c6 0xfcc01e849d142a 0x30041ce802710b6 0x6c13f84791016) (w 0x8442988450c5a 0x19b44e88926801f 0xab41cf4027893a 0x2c2118621004a)) (q (w 0x2c2433281cb03c6 0x21143168c01156e 0xf1442d83f310a6 0x1aac34f80231742) (w 0x149c5548479001e 0x8413f85510036 0x9f40b68600804b 0x74111822710fa))) (q (q (w 0x158c1af8bab0322 0x127c1e285a70cde 0x6dc37e8196807b 0x1b4153804b0152) (w 0x1734138827b044a 0x207401e8a6903fa 0x941a3849f104a 0xfcc1e28ba1004e)) (q (w 0x1a7c42d885f0046 0x18b400786310d56 0x16d429388451802 0x202c42985511552) (w 0x6c010827f08f2 0x2c4c00f885a801f 0x11e440585510d56 0x3c00d802104fe))))))) (q (q (q (q (q (q (w 0x8e186885a803f 0x20e40118b9902e1 0x202c007801f1262 0x6c010827f08f2) (w 0x11ec23a827e801f 0x3e00d800f10ae 0xacc12b828505d5 0xd3c2528ac50262)) (q (w 0x10c45ef825b1332 0x225445b87450866 0x1b9437688d70702 0x104431281410dce) (w 0x7e317863f00be 0x170c11b8a9b10c9 0x7c0d181b902fa 0x2a9408386b11072))) (q (q (w 0x309441586d305c6 0x21742a88b5910be 0x11d442a8411001e 0x11fc405847b10a6) (w 0x17ca00fc01b10ae 0x130c0d14021808e 0x161c1db89250732 0xec45a14025893a)) (q (w 0x170401285650ace 0xb8c00f85390042 0x11d442a841108fe 0x1ac400d847b10a6) (w 0x217c31f88570da6 0x3c42e855116b2 0x159c0f586f0803f 0xe4c4cd85b106be)))) (q (q (q (w 0x15cc118820106ea 0x862a881ad0aea 0x159c0e2849f0285 0x20742c387f70aca) (w 0x1f0417885dd1616 0x1544146819d0e82 0x216c2c1847f1016 0x7c01085b51072)) (q (w 0x41c42b847b08ea 0x3c42e801b0c6a 0x18141aa819e804b 0x10cc496877911ae) (w 0x15942b383470396 0x9417140278822 0x6c31a885708fe 0x22d405687f6804b))) (q (q (w 0x21ec1a3824b003a 0x1dd44cd85b106be 0x9c4598b07076e 0x214c31288451802) (w 0x160c405805f10ba 0x159200ec49d10b6 0x20742c384d1060a 0x1d043e082f10bba)) (q (w 0x14e400e828d033a 0x21742a880250a7a 0x160c42a847f1016 0x842da883910b6) (w 0x215c23d8475003e 0x6c200ec00f0036 0x9e45d9827b008a 0x30941eb879b1056))))) (q (q (q (q (w 0x14d42a0885f0672 0x7c010801d0d4e 0x11fc405800f10ba 0x214c23a88550822) (w 0x7600d885708f6 0x21140c5835b1039 0x14ec17e82490646 0x21742a886310a82)) (q (w 0x11ec4298475001e 0x7e00e801b10ae 0x127440e81c50315 0xb244b0835b0fee) (w 0x41c4228c01060e 0x216c00f86351262 0x11ec429800f10ba 0x6c42b847f1016))) (q (q (w 0x261c466401f803a 0x5f41b384f90b6a 0x12943d781b90d9e 0x161440e849d096a) (w 0xa4415835b14ce 0x217c422862f184a 0x17443588b591262 0x104400e8205003e)) (q (w 0x11d4429880b10aa 0x154c42b847b08fe 0x3c42e801b0aa2 0x24c454880d0803b) (w 0x74007885d0c6a 0x12f43f380aa803f 0x2a3c183880b0586 0x159c1a381e1108a)))) (q (q (q (w 0x2d6442f85e50aca 0x2aa42da800f10ba 0x8600f8551003a 0x12ac1a382c31365) (w 0x2adc2c3889a804b 0xfcc4228307004a 0x217425586250646 0x7c31882fd003a)) (q (w 0x216c2a8800f0036 0x2c4200fc8530042 0xf1c56488450546 0x17ac21c81cb03c2) (w 0x1fbc2b28567070e 0x1acc5a785c10bca 0x149c007885d10be 0x154400e8aa90b6a))) (q (q (w 0x6c00f847110aa 0x9607c83448043 0x2c20f83270229 0x9f414887f700c2) (w 0x1274259881d004a 0x2dfa013c0ff1136 0xe1c21e8439088e 0xc1c01385870aca)) (q (w 0x3c42e88450c4e 0x59c23882490b6a 0x1544554868b0d1e 0x8455a885b07e6) (w 0x6c00f801d0c62 0x159c1298094804f 0x1bdc01381e10ac2 0x18c41248021156a)))))) (q (q (q (q (q (w 0x7c238800f0aa2 0x3645e640218036 0x13bc0aa84550416 0xba40db882b08b6) (w 0x1284148881d0fee 0x226c012849d0966 0x189c42d83f30eae 0x161c42e8845060e)) (q (w 0x18fc0bf8b4e804f 0x161c0138b5910be 0xae2013c84510ba 0x1fa42f5898303b6) (w 0xf63138b4f0fde 0x13dc271845b00e5 0xbd417683f30936 0xfe41ff813f10b6))) (q (q (w 0xe6401e885f0802 0x84c36a836507ae 0xd5c21c81cb03ba 0x9c2b28567087a) (w 0x24c40838845060e 0x202c42a80210c6a 0x6c00f847d08e2 0x2aa42da800f10ba)) (q (w 0x1efa00fc551003a 0x2e4255863d1352 0xb8c0d58853018a 0x2aa42da828d060e) (w 0x189c00f88390aa2 0x217400e885b108a 0x8600d8631001e 0x9e514864f0255)))) (q (q (q (w 0x8cc09582af0331 0xe3c00480050116 0x100400f800f004e 0x2aa42e581670cf6) (w 0x82004c551003a 0x18c41ce867b0802 0x202a010c01f0036 0x7400d84790046)) (q (w 0x2a4a013c01f1072 0x9c0048853018a 0x100401086350d16 0x2aa4007885d0cf6) (w 0x211400f8551003a 0x1fdc0db824c8013 0x5cc4158567093a 0xb542f284610cba))) (q (q (w 0x20e429386b3060e 0x1d1c31f8627003e 0x22644ac881d0fde 0x2aa42da8b4f0fce) (w 0x2442f88450aa2 0x18c400e800f10ba 0x12ac42940218036 0xb8c18381ab0cba)) (q (w 0x1f9c44c80210c6a 0x154455485b5169e 0x744228627003e 0x2174004885f0c7e) (w 0x2a3c4294009801e 0x215423c84711016 0x217400d88450012 0x228a004c01d001e))))) (q (q (q (q (w 0x2074064831102da 0x2fc1a38343120a 0x8dc154897b0732 0x20ac2e085c3154a) (w 0x214c02f810f004e 0x6c23c84711016 0x74554800f10ba 0x2400f88390aa2)) (q (w 0x2d3c08e85648043 0x2aa42da8643016e 0x21743128551003a 0x9e31a8411001e) (w 0x2e42c389d30f7d 0xa341f98583111e 0x120416f802710b6 0x2aa42da85270036))) (q (q (w 0x7c41c8551003a 0x3c42e86250012 0x8442a88530822 0x18bc27688c8804f) (w 0x202c0118b5910be 0x16d400d802708fa 0x20e42a8801d1552 0x860108855003e)) (q (w 0xa341f985831501 0x18fc42f840110b6 0x16d400f88390042 0x217400e85511552) (w 0x10040114021801e 0x7c41c801d0cf6 0x8e00d847d1016 0xfcc2c181491001)))) (q (q (q (w 0x9e2a88aa90b6a 0x39439280010721 0xac297814107c6 0x9c42d85c1071e) (w 0x26343e188dd05f6 0x1d1c37787191306 0x1fbc3f487eb0fda 0x217c5a7862f09da)) (q (w 0x202c42a805f0046 0x12bc429847d08e2 0x8425584b30942 0x16d4007885d0036) (w 0x20e42a8801d1552 0x600482b1003e 0x2eca004c60b02f5 0x15f44c8400f87ae))) (q (q (w 0x138c080810a8037 0xfcc0758073103a 0xb7400088590902 0x215c42e885b06ca) (w 0xf04429401d90aa 0x442c875f003f 0x7e238801e8043 0xd9400f80210039)) (q (w 0x216442d885710ba 0xfcc039401d8002 0x215400e882b09de 0x215c42e8365003e) (w 0x1acc000885910b6 0x7f4434401d9262 0x235416d84808043 0x187457d40239536))))))))) (q (q (q (q (q (q (q (q (w 0x1b1401180fd01da 0x8e01081771536 0x113401180eb1039 0x215c42e800110b2) (w 0x1e2011c2dd10b6 0x215423888530956 0x216c00088590046 0x1acc011c85d10ae)) (q (w 0x1c8200ec931003a 0x22dc133826904ca 0x1c943ca87931132 0x18bc31f84550a5e) (w 0x128425783f309da 0x188c2c483f3113a 0x211442d800110b2 0x13b442e863f003a))) (q (q (w 0x292a013c85f10ae 0x214c60084ab03ee 0x9c42a847108f2 0x216c000885910be) (w 0x9e00e885d10ae 0xf62c4857d0479 0xc1c21540478822 0x2114000885900db)) (q (w 0x2994141833080e3 0x23a039c15505d6 0x1e606c80cd0f42 0x1cc373889917d9) (w 0xe4439c80790276 0xfcc1838455152a 0x11c440588550afa 0x128425788530ebe)))) (q (q (q (w 0x9c33d80710956 0x188c2c4801d108a 0x215c42e800110b2 0x1d44400401d90b6) (w 0x1541a880d90482 0x2fb420c40278afa 0x1d1c44c8b2d068a 0x1cd419d879f0f2a)) (q (w 0x44401386b71586 0x11c442a810d0226 0x188c2c48a8f10a6 0x2152013c845060e) (w 0x1d7c23c88530052 0xd1c26b8b9080e3 0x153434e8281006a 0x1bdc2e5833507fe))) (q (q (w 0x116c08086c50462 0xd9400f88550902 0x202c01382dd0046 0x15f4075881d00e2) (w 0x215c42d800110b2 0x7633d801d10ba 0x11c4391833b10a9 0x2664429832d0512)) (q (w 0x1d1c5478b2d12c6 0x5ec3ef88dd0fc2 0x1c200fc63f108a 0x24c400f880b0afa) (w 0x215c00e885f0d66 0x216442d885d0b12 0x240400a401d8002 0x187400ac1fd03be))))) (q (q (q (q (w 0x9f403085730af2 0x176c2f187f70b6a 0x28fc391401f83aa 0x18bc14185d500fe) (w 0x7fc00a40238b1a 0x16d42b985790c3a 0x15f400f8023022e 0xf2c45b844d04fe)) (q (w 0x14bc3cc87c30f26 0x125a00ac3f309da 0x3a400d82630412 0xbec1e58795111a) (w 0xfcc2978793112a 0x114a00dc62f09da 0xd2c25183911586 0xd9417283850036))) (q (q (w 0x22541e5898d002a 0x13b429787930f2e 0x84406f885f103a 0x18c13f82dd1262) (w 0x442c857d089a 0x56405885b07e6 0xe8c18d80fd0015 0x79403d401b85ba)) (q (w 0x21140e98aa7003f 0x1d1c3cc852f0036 0x12a43ac875110f6 0xdcc5558383093a) (w 0x209440e857d06ca 0x442c8629069a 0x182460c402387e6 0x5a46058bd90c06)))) (q (q (q (w 0x243c46b8bc117d6 0x79439e873f116e 0x18a449384a9003e 0x1b0200fc34d07e6) (w 0x235c03d8169082a 0x1e5402780550e8e 0x7c297898f0f3e 0x7e1a683f30afa)) (q (w 0x1a7c32480210145 0x249c24e801f10be 0x209440e88451802 0x2164314834d1016) (w 0xba00fc3f30002 0x290c3df86770b0e 0x249c3d5888d093a 0xb4c0e580c90976))) (q (q (w 0x185430e854d115e 0xb7418d801b1742 0x209440e8023003e 0x11c44298629069a) (w 0x1c4405801510aa 0x215c00e857d07e6 0x6e42d800110b2 0x11d4429813910a9)) (q (w 0x442c801b08f6 0x8c00f401b90b6 0x18e405082dd01a2 0x138c2078464803b) (w 0xf04199803d06ca 0x7442e801f8956 0x21642be802910aa 0x215c00d885b0002)))))) (q (q (q (q (q (w 0x1e542a6855e803b 0x110c29789b9068e 0xf3420d84e30d1e 0x10453f40218c66) (w 0x15e441587f7007e 0x7fc0aa82c90b6a 0x32424c83930752 0xd1c1b083b50016)) (q (w 0xfcc2218acb088a 0x2164075881d0982 0xc0c09d402390aa 0x1bbc2f580c9004f) (w 0xd1c3e482830896 0x16d424c85db004a 0x2154011861b1552 0xc1c036849d0042))) (q (q (w 0x18cc42e86b30b12 0x18e416e88450c56 0x214c3af880b0036 0x442c857d003a) (w 0x8642b885b07e6 0x1ec02481330d81 0x13c02a87470fee 0x263c247879f00b6)) (q (w 0x138c1a383610a5e 0x21141e684431596 0x1d7c405863905ba 0xfcc00088590afa) (w 0x8e20d885f10ae 0x2ba406a86ef1505 0x28541cc881d0f3e 0x127426a84d9098a)))) (q (q (q (w 0x5442a841b0046 0x202c42d802111a2 0xb7442288570ebe 0x6c00e88530c72) (w 0x354485881c802b 0x19fc0ae401d8192 0x18bc1e5807f0b6a 0x10ca010c8b7112a)) (q (w 0x214c011cc01150a 0x1c8c01088550836 0x6944cc82830512 0x18ac30d840f12c6) (w 0x1f0c3ed88e70faa 0x5ec3f087470fba 0x21642c4863f060e 0x18ac0114021908a))) (q (q (w 0x2172011c859108a 0xb74356885f0042 0x18e431980a115e2 0x5400d885b0002) (w 0x2a144e580228043 0x9642c88450c56 0xeec0648b031039 0x117c1cc402f8576)) (q (w 0x9c26584bf10aa 0x156c1a382b50886 0x214c017860f0ab2 0x1e9c3e1854f004a) (w 0x1f7437785eb11ce 0xc1c0bd87e10fb6 0x217c42e863f0b12 0x18ac3198af10d5a))))) (q (q (q (q (w 0xb7417080d1108a 0x54010857d0c72 0x442c885b0036 0xd1c38a8a08802b) (w 0x97c225885f05f2 0x20ac0dc810107b2 0x1bbc1788b93103a 0x188c2c4857f0e8e)) (q (w 0x20e4146805f10b2 0x40448c84ce8037 0x15641a3844b0192 0x195c2bf801b0f5a) (w 0xa3442c86230b12 0x18fc0d2401b9072 0x246428387d110be 0x131c01683cd1056))) (q (q (w 0x162432b801b10aa 0x207200dc8590c46 0x6c24e84cd0816 0x6e42c85891072) (w 0x1bac3e0898d0025 0xfcc07580e70232 0x17c2c4857f0072 0x11ec00d40138562)) (q (w 0x216405d801310ae 0x177200dc4291072 0x1f0c32a8a591066 0x1f6c3ee8719131a) (w 0x97c17c87650fc2 0xd1c39d87f7038a 0x15fc08084cd0896 0x8642c85891072)))) (q (q (q (w 0x20743b288c505e1 0x215c23d80211232 0x442c828d0026 0xb8c32b84291072) (w 0x5400d86070a9a 0x6e000885b026a 0x15c1718039048d 0x4d400080151072)) (q (w 0x217200dc01b10ba 0x20e442d876300ae 0x860008859002a 0x122c5758ae90731) (w 0x248c41580c90252 0x234442b885f0526 0x106c16f847d16be 0x217423981a9103a))) (q (q (w 0x442c88390ec6 0x202c4b5802110aa 0x6e00a885b0036 0x20ac27a81750061) (w 0x1440ad86c10252 0x32c0e081370096 0xc2406480d301c6 0x214c2bf8a8502c6)) (q (w 0x20e4146885903a2 0x215c468885f05be 0x217423c86330d5a 0x4d44b588390ec6) (w 0x4da010c00110b2 0x843fb8a8500ba 0x217431986ad10ae 0x25ac0e88763051a))))))) (q (q (q (q (q (q (w 0x20e42bf813508f2 0x442c885b002a 0x2942010c01b10a6 0x2ee406481a30396) (w 0x1ab4377871902f2 0x1e74481885d0eb2 0x202c05888450afe 0x10143fe4025851a)) (q (w 0x71410387ff0732 0x56442e80330346 0x943fb885508ea 0x2c4422803910ae) (w 0x216441c8a851016 0x229403780a4804f 0x150c0c98509062e 0x714202807d09a2))) (q (q (w 0x11ac30d83c8805b 0xbe1b7850508be 0x11da016c02d0731 0xd942a18a5907c2) (w 0xb426187550a02 0x3240d181c5005e 0x1ab442e85890066 0x11d401287f7004e)) (q (w 0x2c4422803910ae 0x5441c857f150a 0x214c000885910b6 0x2154010880b0036) (w 0x21041cb82b28043 0xc42e84ab0822 0x1904272889e804b 0x305c0268074804f)))) (q (q (q (w 0x9c4b788fb1586 0xbfc1f883e9004a 0xc043eb80531546 0x18a42bf880b051a) (w 0xc42e84ab0b12 0x4d43b1896a804b 0x16e418588fa804f 0x18fc1b583410b6e)) (q (w 0x12d42c4828d0c52 0xb6001885d094a 0x1d4401b836714b1 0x15fc25a8a85094e) (w 0x217400088590c52 0x2164208803d0006 0xce001885d0002 0x2174000804710b1))) (q (q (w 0x15fc26f40358006 0x138c1058a5a807f 0xf841f28547050e 0x1e743fb81c5007e) (w 0x1274016885f0d4e 0xcc06d80cf006a 0x9442b846f103a 0x21742c480271016)) (q (w 0x6c42980210006 0x20e442d800110b2 0x324279401b802a 0x129c4e681c51462) (w 0xdc40e888d1132 0x18a42bf858908de 0x21640588845069a 0x215c1f283ed1072))))) (q (q (q (q (w 0x861fb87f707e6 0x8442e822d04fd 0x10a400083f310ae 0x8b401c88568043) (w 0x96214827f0006 0x9442e8589007d 0x216405888450042 0x216c00a88390002)) (q (w 0x12ac01e40218036 0x2164001885d0822 0x1d8c42240258002 0x2164001885d004f) (w 0xaac46d402d8002 0x71c032803b0016 0xf439d84b90fee 0x1044064802d150a))) (q (q (w 0x2164001885d0b12 0x9442b847f0002 0x216c00a88390036 0x4c2016c0211016) (w 0x2f7c3ef834117c2 0x1f9c495828d0a9e 0x18bc01e877d0f7e 0x217c25384d30c7e)) (q (w 0x1044314857f10ee 0x2164001885d0b12 0xb401288570002 0x6c42d80151072) (w 0x692001c0211016 0x70c07a87d905f2 0x18a424e84b9103a 0xb02012c8590b12)))) (q (q (q (w 0x1f4431f802514d6 0x1d8c422887710be 0x162431488390afe 0xb642c822d10ba) (w 0x1e9c19e878f04dd 0xb043f087db0e8e 0x1f44146863f004a 0x20e42bf887710be)) (q (w 0x324116885d10b2 0x21744158027005a 0x216c42c822d06fe 0x2a14010880b1072) (w 0x5400d800310aa 0xcb45e140258002 0x22dc4458ac10652 0xd941c189c30e9e))) (q (q (w 0x48c233846909c6 0x183420989c71056 0xfcc31486030c12 0xb6091882a804f) (w 0xce09280f30015 0x70408f846902c2 0xe0c02587f706ca 0xfcc2bf8801052a)) (q (w 0x13d40168466806b 0x207401a89a709c6 0xfcc2bf802704d6 0x6d400c8126804f) (w 0x138c27a882b0246 0x584019815e8033 0xa5402587f70382 0x207400c89a71002)))))) (q (q (q (q (q (w 0x9c207842304d6 0x7c42e80b310be 0x2a14012885707e6 0x202c001885508f2) (w 0x5441c857f0042 0x6c000885910b6 0x106c4ae8a7a8007 0x6c00185d28033)) (q (w 0x1d8c0098844803f 0x2174009c83910b2 0x96429802180ae 0x215c00f80131015) (w 0xc000801510b6 0x1bac00e81408027 0x217401c80e7108a 0x9442a841b0026))) (q (q (w 0x17c42d800110b2 0x7c40580151072 0x4e42b800310a6 0x4c238802110a9) (w 0x5442b801f1016 0xc429800110b6 0x6c0018853084e 0x1f7c00482ba8007)) (q (w 0x189c3bc892b0bd6 0x18bc2284009860e 0x74448780b48027 0x5424e8298802b) (w 0x6e25c8940802b 0x8fc45084a102ad 0x76276863f0136 0x1ea4255826d0975)))) (q (q (q (w 0x7e398892b0e5e 0x8605880391089 0x2ecc1c983fd1439 0xbca007c6b1001e) (w 0xadc3d4873109d2 0x74418780e10eee 0x52c09740258972 0x1ac431a863315e6)) (q (w 0x160018005000e 0x17cc2bc8043108d 0x27a003c533028e 0x17cc26e83fd0a72) (w 0x10c0058847017a 0x3e022800e804f 0x1e00380270af1 0x1fdc40e805b0035))) (q (q (w 0x12da013c1bf0372 0xc1c00480290aaa 0x2114600802305c6 0x26542841110b2) (w 0x134404181a705ed 0x5bc1cc84031706 0x17c00d881d1536 0x9c00482dd1072)) (q (w 0x3c00385c10b86 0x18d43198a8506c6 0x1430a861d0c36 0x214c42a812d0002) (w 0x2ccc13f885d1016 0x1642b80030d62 0x3c00482dd0791 0x2ccc42980010c66))))) (q (q (q (q (w 0x1b4c42e80030d62 0x215413f80050006 0x215c00186b11666 0x24c42b800315e6) (w 0xa92002c8570006 0x2172003cbdf1672 0x214c42a827f0012 0x1ac4599813515e6)) (q (w 0x1b4c00088570006 0x5a004c8570006 0x29644fa810d06ce 0x2f740bc813d039e) (w 0x1bbc38c887b0fbe 0x1643bc87751256 0x17c00d858109a6 0x5e51183fa801f))) (q (q (w 0x151c42f84e30025 0x262009c4090456 0x4c3fb828b07ce 0x1b6c44a81cf00ee) (w 0x29643ac874f0e32 0x127425a828706ce 0x17c00d84110b02 0x25a009c6d9004e)) (q (w 0x15bc03b81fb04c2 0x5c02f828b07de 0x1f7c0e78a5906ce 0x1c6436d887b0f52) (w 0xc7c3bc87751256 0x1db436c8013149a 0xddc60b8a5b0e16 0x16045c9882b0476)))) (q (q (q (w 0x33c02f801b0822 0x174442c800f01b6 0x29643098ac68027 0x1bac46b887b149a) (w 0x33c06d80130dce 0x1604208885d001e 0x2bcc41c885504fe 0x174454280091262)) (q (w 0x2ccc429800110b2 0x2642b80030d62 0x1df43f38355000d 0x160406e875b0306) (w 0x104431f81d1069a 0x134413a40078c5e 0xbc1b483990806 0x94003881d10aa))) (q (q (w 0x217c42e8307150a 0x20e44a38b15108a 0x202c195847f0486 0x216442986290012) (w 0x215c3588b33000a 0x1600185d10002 0x215423c80211015 0x13b410b400790b2)) (q (w 0x1d244a640098822 0x13c414e805110f6 0x10b410b86f90eea 0xd342c086230306) (w 0x3e25580090c7e 0x21545a480391015 0xc1c00f82b88027 0x1044009884503a2)))))))) (q (q (w 0x21642c086230c22 0x4c3178a98802f 0x1f7c32e8307108a 0x1dbc49583e3116e) (w 0x198400b842d001e 0x188c00185d10c7e 0xd3400284ab0b02 0x3e000885910a6)) (q (w 0x1dd44b587a905e5 0x1044240842d026a 0x2d64003854d089a 0x3c42f8643128e) (w 0xc42984ab069a 0x216431180050a4e 0xf8002 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,240),(2,96),(3,8412692632062780940329),(4,38387121451967112855330896),(6,13356032097),(7,14228103209),(8,563005485268770893),(9,1026920227353051177),(10,8458299659199629899992081759641641),(12,68916741679864733626318980),(14,1416267480566232864998196069174134327159889928),(24,572010483016966175),(43,1139536064345866327),(48,828759099802001543),(49,139100301754455),(52,7748727269756916852072544884940882),(56,119308354265192),(64,881479806750249125659288428580),(68,41875570517267705379729359903497887841),(77,38388006981253792948478012),(78,436899743067701265),(99,968373436358566035),(104,12416524312),(107,12544222866020157857817),(126,6936804533563372576901),(141,140203907596385),(147,999917878961758340),(148,7932933216593492828311),(162,14496997529),(168,38387674840762030773149716),(171,1416267479901456590495632490924781533659496456),(178,16846274758),(194,1585336894333091871),(198,93091014622874453569339398),(203,3579091732646768836616),(209,85772108210197),(210,4612235521360849780796),(212,10469482549),(215,1441321209106374676),(236,9445872508950931685404),(248,9664471121),(261,51682885181447),(262,314474553042875136391544193065),(287,4686035998007800225833),(295,4612154417530397818888),(306,115457101809206639528173615),(319,16980295892),(336,9408654724793481027741),(353,15385147560759206117436),(354,8043753310768959438996),(362,572025878662783007),(389,563017030408970281),(428,117108256440344),(438,1445725305884565583),(452,118211795525765),(454,193520556818511),(456,224306412503116),(467,15238595941778422685775),(471,14020520861364286029884),(479,309518863839908363001574031406),(489,15385107021764349042717),(495,972895731106103431),(501,193520556744781),(515,9445872508949925068945),(535,1531274456545656852),(539,972895731106177159),(551,562984041838952484),(561,1589824000480419869),(578,140203907334241),(581,120410952949913),(582,122060220833990),(584,1585336894333091919),(585,62870636635070971340005509),(600,106390084249006639556182060),(622,1153054011731583152),(624,14430150840),(739,9445881521099398045855),(757,3547445),(758,1153061708514558160),(797,140751784026265),(801,16174743678),(864,222652312633348),(865,224851335888900),(866,6789217066326523355284),(914,222657145061452),(918,14563876950),(943,14295572633),(980,3481957),(1000,17046167583),(1010,3136320334185749331972),(1042,35062427820024499074736153),(1096,3579060201952221798408),(1098,3383639),(1104,4612235513113774637133),(1115,3383679),(1134,3514721),(1137,3394583752915957235732),(1139,3449173),(1141,1153060609605738557),(1142,2892085),(1150,846777897163399315),(1164,16912711741),(1171,35062427851552446051024916),(1176,17181352105),(1187,17114734808),(1189,9445818464103182999717),(1194,37783433305389451108974621),(1203,12544240884268098854917),(1214,4132570621552836050990),(1225,3837359668177857462280),(1232,1139531116677685405),(1237,37783433390982036103757884),(1246,314471832406347153318309511188),(1260,37783433390982036238073916),(1263,89464348029142593159110694),(1268,4686035998007800537158),(1281,436900847075967036),(1283,1585335794821406800),(1293,1153054011731607725),(1299,115465402853049208513765455),(1302,945824577910340334819348168748),(1318,1531279404817883218),(1328,3837202016899514548249),(1334,77380550699847784177467564),(1341,8412688192243149996164),(1350,132504440135849),(1351,563003285439946777),(1357,103915996954781),(1364,15973761121),(1367,16980517048),(1378,6936876266711220201467943093215236),(1381,990910679573217413),(1382,3579051193653321211926),(1396,972895731106570390),(1418,16980517080),(1430,175930249560117),(1438,4612235521360111845405),(1444,14429888665),(1447,14093884498193632993367),(1448,193520556802065),(1452,17114734818),(1488,124259243729031),(1506,1139548710608666793),(1509,11363649245956354228265),(1516,222109872152620),(1519,945889557857643590370040889423),(1520,14020088513050675290157),(1536,98966247743509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1460181 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x190c4a3847d05c5 0xac4102800310be 0xc1c127801c802f 0x188c00185d100be) (w 0x442c81d10b02 0x6e0078017000a 0x28b40fa828513bd 0x1df43f38bdf00d2)) (q (w 0x11f418380150e22 0x18bc276801b1016 0xc2e880170c7e 0x442c8581000a) (w 0x3ec00c4015801e 0x122c1ef8ae9058a 0xb8c16a882b0252 0x11c420d894710be))) (q (q (w 0xac400a885509c2 0x81400280030002 0x4c4224015801e 0x171c50d82a08027) (w 0x22444c9882b07c2 0xb5c4a58a6c802f 0x9cc5308a9b04fa 0x5c1b2857903ea)) (q (w 0x17c42c85810202 0x280a00bc3250b7e 0x5c40e89190966 0x138c349861d064a) (w 0x217c08d8b59090a 0x174431d880b041a 0x3c009865710b2 0xc00a88450002)))) (q (q (q (w 0xd644054019800a 0x1a94106885e803b 0x174400a80130032 0x442c80050006) (w 0x8fc4508156802b 0x66185858109da 0x187459e80171039 0x2d6424284e30d26)) (q (w 0x6442f811b0d4a 0x4c20b801d00be 0x1400185d1108a 0x442c86230cae) (w 0x4e00a8609001e 0xb8c27040178036 0x81409a801710aa 0x5e00982b1001e))) (q (q (w 0x1ea43f083af0101 0x207439785eb01ee 0x217c18389551796 0x5c405847d128e) (w 0x1844304801303a2 0xc2c0800f002a 0x442c8623000a 0x3243968160801f)) (q (w 0x10bc03581bb0822 0x2d4447387f7149a 0x197441587950fb6 0x188c18382d50586) (w 0x4e1a684ab0c7e 0x1c4004837b13d1 0x21145a4814510aa 0x1d7c42984ab0026))))) (q (q (q (q (w 0xc40580d10c86 0x20e40008859000a 0x23b42584009801e 0x5441968329031a) (w 0x2cb2009c3070c46 0x1b041c88bd906da 0x4c06c80cd0d86 0x13b4105863f1142)) (q (w 0x188c183809b0942 0x2d3c513897c8027 0x1f543ef88b711ba 0x1284009822917c2) (w 0x13b4317809b1142 0x2a3c42984e110aa 0x5631f8623060e 0xe9c29688a1077d))) (q (q (w 0x13b43178b4f04ca 0x23743ea88b70c7e 0x124c00540178fbe 0x31c015829f036e) (w 0xf843f287f71056 0x2d440c284910346 0x10bc5038a4d12ce 0x214c255834d0022)) (q (w 0x237400b885509c2 0x4d43ed87df11ce 0x17443218015108a 0x1840f889268023) (w 0x15e416985e70192 0x7fc5d083730c3a 0x246407e88fd0016 0x12ac1a6865d05f2)))) (q (q (q (w 0x188c32b84e110a6 0x5442289310c7e 0x2400885d10c86 0x442c800f1072) (w 0x222008c003000a 0x40436282310b86 0x12042768b3d103a 0x211431c801110aa)) (q (w 0x1744321863f002a 0x188c32b85270006 0x3c41c800110b2 0x460028009026a) (w 0x188c009801717c1 0x14bc1f085ec8027 0x6943a2858711ba 0x12142718325165a))) (q (q (w 0x4c42f811b0d4a 0x216431180030ba2 0xc1c00280090002 0x20e400882dd108a) (w 0xe345624013801e 0x12bc0eb889511ba 0x280c227873d0e8a 0x12142718325165a)) (q (w 0x18fc320885f0236 0xc009860b0bfe 0x14004800110b2 0x4416e8845060e) (w 0x2072009c00f1072 0x2c27180ef167a 0x2164311812714f6 0x882005c41b086e)))))) (q (q (q (q (w 0x1fdc006829f00ce 0x26ac27183f5091a 0x2b2c1c4849d13b2 0x18fc16a882b0016) (w 0x11c420d894710be 0x2a3c429801310aa 0x4416e8845060e 0xc00788390012)) (q (w 0x442c8623000a 0x11f416e80628013 0x4226827f00ae 0x21740018b15155e) (w 0x23ac4de400b8012 0x363e884f50062 0x17ac19f81af17b1 0xfac3bc873f0e4a))) (q (q (w 0x35c25683d30922 0x268440e81a908c6 0x120c42f800d1056 0x144408d400f8c96) (w 0xd34314880b001e 0xb74600884510b2 0x1435580071072 0x214c23c8aaf0002)) (q (w 0x2c54005885508e2 0x3e001800910ba 0x15e41cc821509b9 0x46c2df851708ba) (w 0x214c0038839155e 0x2c355885508e2 0x14004885d162a 0x4600780010006)))) (q (q (q (w 0x1fdc338849d0139 0x4e14d829f178a 0x1fdc1f0805b032d 0x168400984070bea) (w 0x594006882a802b 0x541cc85c10a32 0x3642f84e308ba 0x238c566849d03b1)) (q (w 0x2a3430d846d0212 0xd342e0836f1552 0x30040078011001a 0x1c41c82dd108a) (w 0x202c00088590c52 0x2154238885308f2 0x1aac5578b150016 0xc002800910ba))) (q (q (w 0x170c41281d8801b 0x17d426e83e10756 0x341cc85a10026 0x20e416e8c01001e) (w 0x202c314834d000e 0x2154238847910a6 0x1aac5578b150016 0x442c800910ba)) (q (w 0x50006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h32 h44 h64 h91 h100 h115 h116 h122 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u36 := (R (R (R Z4053 u27 27) u91 91) u100 100)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s1460181 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3917,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u115 Z981 115),Z2047,(R u57 Z2920 57)⟩,⟨Z290,Z1189,(R Z2271 u100 100),(R Z3232 u64 64)⟩,⟨Z504,Z1507,Z2409,Z3460⟩,⟨Z698,(R u36 Z1831 36),(R u36 Z2663 36),Z3721⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3953,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1038 u116 116),(R u121 Z2102 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z391,(R Z1230 u96 96),Z2332,Z3292⟩,⟨Z543,(R Z1548 u96 96),Z2430,Z3524⟩,⟨Z754,(R u37 Z1908 37),Z2793,Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1081 21),Z2158,(R u57 Z3111 57)⟩,⟨(R u65 Z447 65),(R Z1314 u28 28),Z2358,Z3325⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2480,Z3616⟩,⟨Z814,(R u37 Z1960 37),(R u115 Z2838 115),Z3828⟩⟩,⟨⟨⟨Z173,Z4116,Z173,Z173⟩,(R u21 Z1141 21),Z2207,Z3183⟩,⟨Z478,(R u124 Z1440 124),Z2379,Z3424⟩,⟨Z617,(R (R Z1761 u97 97) u100 100),Z2567,Z3666⟩,⟨Z924,Z2011,(R Z2884 u64 64),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3923,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1011 u28 28),Z2057,(R u57 Z2924 57)⟩,⟨Z334,(R u32 Z1197 32),Z2299,(R Z3236 u64 64)⟩,⟨Z512,(R u32 Z1514 32),Z2415,Z3501⟩,⟨Z718,(R (R u36 Z1842 36) u44 44),Z2764,Z3742⟩⟩,⟨⟨⟨Z87,Z3963,Z87,Z87⟩,(R u21 Z1044 21),Z2117,(R u57 Z2954 57)⟩,⟨Z403,(R u121 Z1268 121),Z2340,Z3298⟩,⟨Z556,(R u32 Z1557 32),Z2437,Z3563⟩,⟨Z771,(R u101 Z1932 101),Z2797,Z3780⟩⟩,⟨⟨⟨Z139,Z4040,Z139,Z139⟩,(R u85 Z1105 85),(R Z2168 u122 122),(R u121 Z3132 121)⟩,⟨Z459,Z1319,Z2365,Z3333⟩,⟨Z600,(R u36 Z1723 36),Z2486,Z3620⟩,⟨(R Z829 u96 96),(R u37 Z1971 37),(R u115 Z2849 115),Z3832⟩⟩,⟨⟨⟨Z181,Z4132,Z181,Z181⟩,Z1154,(R Z2220 u123 123),Z3188⟩,⟨Z488,(R u85 Z1481 85),Z2386,Z3434⟩,⟨(R Z644 u5 5),(R u36 Z1774 36),(R (R Z2591 u116 116) u122 122),Z3689⟩,⟨Z928,Z2019,Z2899,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3932,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1016,(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨(R Z352 u69 69),(R u32 Z1202 32),(R u101 Z2313 101),Z3246⟩,⟨Z519,Z1532,Z2420,Z3509⟩,⟨Z722,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2768,Z3756⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3972,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1060 85),(R Z2140 u44 44),(R u124 Z3097 124)⟩,⟨(R u1 Z408 1),Z1288,Z2344,(R u124 Z3307 124)⟩,⟨(R Z563 u91 91),(R Z1579 u27 27),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3569⟩,⟨Z775,(R u101 Z1936 101),(R Z2803 u117 117),Z3813⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4049,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1109 85),(R Z2191 u44 44),(R u121 Z3144 121)⟩,⟨Z465,(R Z1336 u122 122),Z2370,Z3339⟩,⟨Z606,(R u36 Z1728 36),(R u121 (R u115 Z2516 115) 121),Z3653⟩,⟨Z898,(R u101 Z1987 101),Z2859,Z3866⟩⟩,⟨⟨⟨Z247,Z4144,Z247,Z247⟩,(R u85 Z1159 85),(R u124 Z2252 124),(R Z3205 u122 122)⟩,⟨Z495,(R u85 Z1488 85),Z2390,Z3441⟩,⟨Z651,(R u115 Z1810 115),(R u115 Z2639 115),Z3708⟩,⟨(R Z932 u81 81),Z2025,(R Z2908 u116 116),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3943,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1023,(R u57 Z2080 57),(R u121 Z2941 121)⟩,⟨(R Z379 u16 16),Z1220,(R u101 Z2322 101),(R Z3260 u123 123)⟩,⟨(R Z533 u27 27),Z1544,Z2426,Z3515⟩,⟨(R Z747 u16 16),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2778 u53 53),Z3761⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4018 u27 27) u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,Z2145,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124)⟩,⟨(R u65 Z437 65),(R Z1310 u28 28),Z2348,Z3320⟩,⟨(R (R Z587 u16 16) u44 44),(R (R Z1601 u91 91) u96 96),Z2472,Z3612⟩,⟨Z807,(R u101 Z1941 101),Z2815,Z3823⟩⟩,⟨⟨⟨Z158,(R (R Z4057 u27 27) u91 91),Z158,Z158⟩,Z1129,(R Z2195 u44 44),(R Z3179 u64 64)⟩,⟨Z473,(R Z1340 u122 122),Z2374,Z3375⟩,⟨Z612,Z1756,Z2562,Z3660⟩,⟨(R Z906 u17 17),(R u101 Z1997 101),Z2871,Z3875⟩⟩,⟨⟨⟨Z284,Z4164,Z284,Z284⟩,(R u85 Z1170 85),(R u124 Z2259 124),(R Z3210 u122 122)⟩,⟨Z499,Z1500,Z2399,Z3452⟩,⟨Z678,(R u36 Z1822 36),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3715⟩,⟨(R (R (R Z960 u17 17) u27 27) u51 51),Z2031,(R u57 Z2915 57),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3918,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R Z983 u81 81) u91 91),Z2051,(R u57 Z2921 57)⟩,⟨Z293,(R u32 Z1191 32),Z2276,(R Z3233 u64 64)⟩,⟨Z505,(R u32 Z1511 32),Z2412,Z3467⟩,⟨Z700,(R u36 Z1837 36),(R u36 Z2666 36),Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3957,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1039 u116 116),(R u121 Z2106 121),(R u57 Z2951 57)⟩,⟨Z400,Z1235,Z2333,Z3293⟩,⟨Z545,(R Z1550 u96 96),Z2432,Z3525⟩,⟨Z761,(R u37 Z1910 37),Z2794,Z3775⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4033,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),(R Z2164 u122 122),(R u57 Z3112 57)⟩,⟨(R u65 Z449 65),Z1315,Z2359,Z3327⟩,⟨Z594,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2483,Z3617⟩,⟨Z816,(R u37 Z1961 37),(R u115 Z2839 115),Z3829⟩⟩,⟨⟨⟨Z175,Z4120,Z175,Z175⟩,(R u21 Z1142 21),Z2214,(R Z3184 u64 64)⟩,⟨Z479,(R (R Z1441 u91 91) u96 96),Z2382,Z3427⟩,⟨Z625,(R (R Z1762 u97 97) u100 100),Z2586,Z3668⟩,⟨Z925,(R u36 Z2016 36),(R Z2885 u64 64),Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z3924 u27 27) u91 91),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z1013 u28 28),(R Z2058 u100 100),(R u57 Z2925 57)⟩,⟨Z335,(R u32 Z1199 32),(R u101 Z2304 101),Z3239⟩,⟨Z513,(R u32 Z1515 32),Z2416,Z3505⟩,⟨Z719,(R (R u36 Z1843 36) u44 44),Z2765,Z3746⟩⟩,⟨⟨⟨Z88,(R (R Z3965 u27 27) u91 91),Z88,Z88⟩,(R u21 Z1046 21),Z2135,(R u57 Z2955 57)⟩,⟨Z404,(R u121 Z1271 121),Z2341,(R u124 Z3301 124)⟩,⟨(R Z559 u91 91),(R u32 Z1561 32),(R (R Z2456 u44 44) u64 64),Z3564⟩,⟨Z772,(R u101 Z1933 101),Z2798,Z3782⟩⟩,⟨⟨⟨Z141,Z4042,Z141,Z141⟩,(R u85 Z1106 85),(R Z2169 u122 122),(R u121 Z3137 121)⟩,⟨Z460,Z1325,Z2366,Z3335⟩,⟨Z601,(R u36 Z1724 36),Z2487,Z3644⟩,⟨Z883,(R u37 Z1974 37),(R u115 Z2850 115),Z3833⟩⟩,⟨⟨⟨Z184,Z4133,Z184,Z184⟩,(R u85 Z1156 85),(R Z2221 u123 123),Z3193⟩,⟨Z489,(R u85 Z1482 85),Z2387,Z3436⟩,⟨Z645,Z1783,(R Z2592 u122 122),Z3690⟩,⟨Z929,(R u36 Z2022 36),Z2900,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3936,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1017,(R u57 Z2070 57),(R u57 Z2929 57)⟩,⟨Z353,Z1205,(R u101 Z2316 101),Z3253⟩,⟨Z521,Z1533,Z2421,Z3510⟩,⟨Z723,(R u101 Z1889 101),Z2770,Z3758⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3973,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1062 85),(R Z2141 u44 44),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124)⟩,⟨(R u1 Z417 1),Z1293,Z2345,(R Z3314 u96 96)⟩,⟨(R Z564 u91 91),Z1595,Z2466,Z3570⟩,⟨Z776,(R u101 Z1937 101),(R Z2804 u117 117),Z3816⟩⟩,⟨⟨⟨Z155,(R (R Z4054 u27 27) u91 91),Z155,Z155⟩,(R u85 Z1111 85),(R Z2192 u44 44),(R u121 Z3150 121)⟩,⟨Z469,(R Z1337 u122 122),Z2371,Z3341⟩,⟨Z607,Z1729,Z2541,Z3654⟩,⟨Z899,(R u101 Z1988 101),Z2862,Z3868⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4146,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1166 85),Z2253,(R Z3206 u122 122)⟩,⟨Z496,(R u85 Z1490 85),Z2391,Z3446⟩,⟨(R Z669 u69 69),(R u115 Z1811 115),(R (R (R u115 Z2641 115) u116 116) u123 123),Z3710⟩,⟨(R Z934 u81 81),(R u36 Z2028 36),(R Z2910 u116 116),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3944,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1026,(R u121 Z2093 121),(R u121 Z2942 121)⟩,⟨Z384,Z1221,Z2325,(R Z3262 u123 123)⟩,⟨(R Z538 u27 27),Z1545,Z2427,Z3517⟩,⟨(R Z748 u16 16),Z1905,Z2790,Z3762⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4024,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1077 21),Z2147,(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩,⟨(R u65 Z440 65),(R Z1311 u28 28),Z2353,Z3321⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u32 Z1608 32),Z2473,Z3613⟩,⟨Z808,Z1957,Z2816,Z3825⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4061 u27 27) u91 91),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1130 21),Z2198,(R Z3180 u64 64)⟩,⟨Z474,Z1434,Z2375,Z3399⟩,⟨Z613,Z1757,Z2563,Z3661⟩,⟨Z920,(R u101 Z1998 101),(R Z2880 u64 64),Z3876⟩⟩,⟨⟨⟨Z287,Z4167,Z287,Z287⟩,(R u85 Z1171 85),(R u124 Z2261 124),Z3211⟩,⟨Z500,(R u32 Z1501 32),Z2400,Z3454⟩,⟨(R Z692 u16 16),(R u36 Z1824 36),(R (R u115 Z2646 115) u123 123),Z3716⟩,⟨(R (R (R Z962 u17 17) u27 27) u51 51),Z2035,(R u57 Z2917 57),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3919,(R u65 Z19 65),(R u65 Z19 65)⟩,Z989,Z2052,(R u57 Z2922 57)⟩,⟨(R Z298 u69 69),(R u32 Z1193 32),(R u37 Z2285 37),(R Z3234 u64 64)⟩,⟨Z506,(R u32 Z1512 32),Z2413,Z3495⟩,⟨Z708,(R (R u36 Z1839 36) u44 44),(R (R Z2669 u51 51) u60 60),Z3724⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3959,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1040 u116 116),(R u121 Z2109 121),(R u57 Z2952 57)⟩,⟨Z401,(R u57 Z1242 57),Z2335,(R u124 Z3295 124)⟩,⟨Z547,Z1553,Z2434,Z3543⟩,⟨Z764,(R u37 Z1911 37),Z2795,Z3776⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4034 u27 27) u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1103 85),(R Z2166 u122 122),(R u57 Z3117 57)⟩,⟨(R u65 Z450 65),Z1316,Z2361,Z3328⟩,⟨Z597,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2484,Z3618⟩,⟨Z818,(R u37 Z1962 37),Z2840,Z3830⟩⟩,⟨⟨⟨Z178,Z4125,Z178,Z178⟩,(R u21 Z1144 21),(R Z2217 u123 123),Z3186⟩,⟨Z484,(R u85 Z1475 85),Z2383,Z3432⟩,⟨(R Z639 u5 5),Z1765,(R (R Z2588 u116 116) u122 122),Z3670⟩,⟨Z926,(R u36 Z2017 36),Z2887,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3929,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1014 u28 28),(R Z2060 u100 100),(R u57 Z2926 57)⟩,⟨Z344,(R u32 Z1200 32),(R u101 Z2307 101),Z3240⟩,⟨Z516,(R u32 Z1516 32),Z2417,Z3506⟩,⟨Z720,(R (R u36 Z1844 36) u44 44),Z2766,Z3749⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3970,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1050 21),(R Z2138 u44 44),(R u57 Z2956 57)⟩,⟨Z405,(R u121 Z1280 121),Z2342,(R u124 Z3302 124)⟩,⟨(R Z561 u91 91),(R u32 Z1562 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3566⟩,⟨Z773,(R u101 Z1934 101),Z2799,Z3783⟩⟩,⟨⟨⟨Z149,Z4046,Z149,Z149⟩,(R u85 Z1107 85),Z2170,(R u121 Z3138 121)⟩,⟨Z462,Z1326,Z2368,Z3337⟩,⟨Z603,(R u36 Z1726 36),Z2488,Z3645⟩,⟨Z894,Z1983,(R u115 Z2851 115),Z3854⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4137,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1157 85),(R Z2222 u123 123),Z3198⟩,⟨Z491,(R u85 Z1484 85),Z2388,Z3437⟩,⟨Z647,(R (R Z1791 u33 33) u51 51),(R (R Z2593 u116 116) u122 122),Z3696⟩,⟨(R Z930 u81 81),(R u36 Z2023 36),(R Z2906 u116 116),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3939,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1020,(R u57 Z2074 57),(R u121 Z2939 121)⟩,⟨Z372,Z1214,(R u101 Z2317 101),(R Z3258 u123 123)⟩,⟨Z525,Z1536,Z2424,Z3512⟩,⟨Z724,(R u101 Z1891 101),Z2771,Z3759⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3977,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1066 85),Z2142,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124)⟩,⟨Z429,Z1296,Z2346,Z3318⟩,⟨Z565,Z1599,Z2467,Z3608⟩,⟨Z804,(R u101 Z1938 101),Z2806,Z3820⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4055 u27 27) u91 91),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1112 85),(R Z2193 u44 44),(R Z3155 u117 117)⟩,⟨Z471,(R Z1338 u122 122),Z2372,Z3372⟩,⟨Z610,Z1732,Z2554,Z3656⟩,⟨Z901,(R u101 Z1995 101),Z2863,Z3873⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4147,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1167 85),(R u124 Z2255 124),(R Z3207 u122 122)⟩,⟨Z497,(R u85 Z1493 85),Z2392,Z3447⟩,⟨(R Z670 u69 69),(R (R Z1813 u97 97) u100 100),(R (R (R u115 Z2642 115) u116 116) u123 123),Z3712⟩,⟨Z936,(R u36 Z2029 36),(R Z2911 u116 116),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z3945 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1029,(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨Z387,Z1224,Z2329,(R Z3263 u123 123)⟩,⟨Z539,Z1546,Z2428,Z3519⟩,⟨(R Z749 u16 16),(R u37 Z1906 37),Z2791,Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4026,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1078 21),Z2154,Z3105⟩,⟨(R u65 Z443 65),(R Z1312 u28 28),Z2354,Z3322⟩,⟨(R (R Z589 u28 28) u44 44),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2474,Z3614⟩,⟨Z810,Z1958,(R (R Z2829 u51 51) u53 53),Z3826⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4063 u27 27) u91 91),(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1131 21),Z2201,(R Z3181 u64 64)⟩,⟨Z475,(R u124 Z1435 124),Z2376,Z3403⟩,⟨Z614,Z1758,Z2565,Z3663⟩,⟨Z922,(R u101 Z2000 101),(R Z2881 u64 64),Z3877⟩⟩,⟨⟨Z288,Z1182,(R u124 Z2265 124),Z3226⟩,⟨Z502,(R u32 Z1503 32),Z2401,Z3456⟩,⟨(R Z694 u16 16),(R u36 Z1825 36),(R u36 Z2659 36),Z3718⟩,⟨(R u115 Z969 115),Z2045,(R u57 Z2918 57),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3922,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1010 u28 28),Z2053,(R u57 Z2923 57)⟩,⟨Z331,Z1195,(R u37 Z2291 37),(R Z3235 u64 64)⟩,⟨Z509,(R u32 Z1513 32),Z2414,Z3500⟩,⟨Z712,(R (R u36 Z1840 36) u44 44),Z2753,Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3960,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1041 u116 116),(R Z2112 u97 97),(R u57 Z2953 57)⟩,⟨Z402,(R u57 Z1245 57),Z2336,(R u124 Z3296 124)⟩,⟨Z551,(R u32 Z1556 32),Z2435,Z3547⟩,⟨Z769,(R u37 Z1913 37),Z2796,Z3778⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1104 85),(R Z2167 u122 122),(R u57 Z3118 57)⟩,⟨Z455,Z1317,Z2362,Z3331⟩,⟨Z598,Z1712,Z2485,Z3619⟩,⟨Z821,(R u37 Z1970 37),Z2841,Z3831⟩⟩,⟨⟨⟨Z179,Z4129,Z179,Z179⟩,(R u21 Z1145 21),(R Z2219 u123 123),Z3187⟩,⟨Z486,(R u85 Z1478 85),Z2385,Z3433⟩,⟨(R Z643 u5 5),(R u36 Z1770 36),(R (R Z2589 u116 116) u122 122),Z3680⟩,⟨Z927,(R u36 Z2018 36),Z2894,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3931,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1015 u28 28),Z2064,(R u57 Z2927 57)⟩,⟨(R Z349 u69 69),Z1201,(R u101 Z2310 101),Z3245⟩,⟨Z517,Z1519,Z2418,Z3508⟩,⟨Z721,(R u37 Z1873 37),Z2767,Z3752⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3971,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2139 u44 44),(R u57 Z3011 57)⟩,⟨Z406,(R (R Z1282 u81 81) u91 91),Z2343,Z3304⟩,⟨(R Z562 u91 91),(R u32 Z1563 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3568⟩,⟨Z774,(R u101 Z1935 101),(R Z2802 u117 117),Z3794⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4048,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1108 85),Z2188,(R u121 Z3143 121)⟩,⟨Z463,Z1328,Z2369,Z3338⟩,⟨Z605,(R u36 Z1727 36),(R (R (R (R Z2511 u17 17) u33 33) u51 51) u53 53),Z3652⟩,⟨Z896,(R u101 Z1985 101),(R Z2856 u117 117),Z3861⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4140,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1158 85),Z2250,Z3199⟩,⟨Z492,(R u85 Z1487 85),Z2389,Z3439⟩,⟨Z648,(R u115 Z1808 115),(R u115 Z2636 115),Z3707⟩,⟨(R Z931 u81 81),(R u36 Z2024 36),(R Z2907 u116 116),Z3886⟩⟩⟩,⟨⟨⟨⟨Z61,Z3940,Z61,Z61⟩,Z1021,(R u57 Z2076 57),(R u121 Z2940 121)⟩,⟨(R Z374 u16 16),Z1215,(R u101 Z2320 101),(R Z3259 u123 123)⟩,⟨Z530,Z1543,Z2425,Z3514⟩,⟨Z743,(R u101 Z1895 101),(R Z2776 u53 53),Z3760⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3980,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2143 u44 44),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨(R u65 Z434 65),(R Z1309 u28 28),Z2347,Z3319⟩,⟨Z567,(R (R Z1600 u91 91) u96 96),Z2469,Z3609⟩,⟨Z805,(R u101 Z1939 101),Z2814,Z3821⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z4056 u27 27) u91 91),(R u36 Z157 36),(R u36 Z157 36)⟩,Z1128,(R Z2194 u44 44),Z3158⟩,⟨Z472,(R Z1339 u122 122),Z2373,Z3373⟩,⟨Z611,Z1755,Z2560,Z3658⟩,⟨Z903,(R u101 Z1996 101),Z2869,Z3874⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4163,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1168 85),Z2256,(R Z3209 u122 122)⟩,⟨Z498,Z1496,Z2394,Z3449⟩,⟨Z671,(R u36 Z1821 36),(R (R (R u115 Z2644 115) u116 116) u123 123),Z3713⟩,⟨Z942,(R u36 Z2030 36),(R u57 Z2914 57),(R (R Z3902 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3952,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1037 u116 116),(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨Z389,Z1227,Z2330,(R u124 Z3291 124)⟩,⟨Z542,(R Z1547 u96 96),Z2429,Z3521⟩,⟨Z751,(R u37 Z1907 37),Z2792,Z3764⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4030,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),Z2156,(R u57 Z3106 57)⟩,⟨(R u65 Z446 65),Z1313,Z2356,Z3323⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2475,Z3615⟩,⟨Z812,(R u37 Z1959 37),(R u115 Z2837 115),Z3827⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4064 u27 27) u91 91),(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1133 21),Z2205,(R Z3182 u64 64)⟩,⟨Z476,(R u124 Z1436 124),Z2377,Z3417⟩,⟨Z616,(R (R Z1760 u97 97) u100 100),Z2566,Z3665⟩,⟨Z923,Z2009,(R Z2883 u64 64),Z3878⟩⟩,⟨⟨Z289,(R u32 Z1187 32),(R u124 Z2268 124),Z3231⟩,⟨Z503,(R u32 Z1504 32),Z2408,Z3458⟩,⟨(R Z697 u16 16),(R u36 Z1830 36),Z2660,Z3719⟩,⟨(R u115 Z972 115),Z2046,(R u57 Z2919 57),Z3914⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
