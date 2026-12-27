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
private def s1465376 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 7315365933) (lf 12618104422856248672278) (lf 1153060608667254972)) (node (lf 927837191354310790) (lf 103915996881045) (lf 8265136760400524181660) (lf 3227943)) (node (lf 87421443301511) (lf 8523341883) (lf 16040648871) (lf 3539297)) (node (lf 8191210140077751713934) (lf 5436465167) (lf 974965) (lf 138548935098396))) (node (node (lf 11074183301) (lf 12819243183) (lf 999917328870719638) (lf 1153061709118554334)) (node (lf 10134659219) (lf 104465954128022) (lf 69825364418639) (lf 3506485)) (node (lf 153933305790472) (lf 175926021685296) (lf 139104396091621) (lf 3539313)) (node (lf 55528894341157) (lf 62128917192783) (lf 2056371) (lf 125355600674856))) (node (node (lf 13355835527) (lf 7583703081) (lf 16846151899) (lf 3162371)) (node (lf 29138736029701) (lf 12685107355) (lf 8265145767599913156766) (lf 3342663)) (node (lf 981886983818403986) (lf 1630279) (lf 62129856700463) (lf 3441023)) (node (lf 161631296610310) (lf 5704933395) (lf 1769656) (lf 2064508))) (node (node (lf 756688309946753158) (lf 12550840499) (lf 68725718556749) (lf 3178765)) (node (lf 117110136348821) (lf 68723570810909) (lf 1876195) (lf 3359063)) (node (lf 10551960982613777399830) (lf 7315497029) (lf 13577312605488510992464) (lf 116558433779736)) (node (lf 101716705222823) (lf 102762974726246480931749908) (lf 14020088513050675347548) (lf 139653010145376)))) (node (node (node (lf 9798992004) (lf 12684992677) (lf 119311441748167) (lf 14093884496544902529086)) (node (lf 114910844559503) (lf 846776247694688404) (lf 1826911) (lf 3424553)) (node (lf 118208171532435) (lf 69823216705567) (lf 15973531814) (lf 3457381)) (node (lf 88521357598865) (lf 7449731087) (lf 1007735) (lf 1294366))) (node (node (lf 1105927) (lf 16040452263) (lf 14564384921) (lf 1148555359906676926)) (node (lf 10403111059) (lf 12416622761) (lf 123710025195735) (lf 3350935)) (node (lf 119307817394325) (lf 55531042086981) (lf 139104396091565) (lf 3187075)) (node (lf 125905692598437) (lf 12396644407632502292496) (lf 137454121795762) (lf 116560312827956))) (node (node (lf 1122313) (lf 132503030849705) (lf 9224371956933029675162) (lf 3227907)) (node (lf 46732801187861) (lf 12550824091) (lf 193520556818524) (lf 3260747)) (node (lf 10478164998020038557708) (lf 13893165191) (lf 16175194319) (lf 92368640737296)) (node (lf 1384615) (lf 14698586323) (lf 8389615707) (lf 125358553464916))) (node (node (lf 112709673787525) (lf 1482805) (lf 105181121517887267174711324) (lf 3277079)) (node (lf 7822230218758660702340) (lf 139100906021021) (lf 107598678076773038304280644) (lf 3490135)) (node (lf 105014166282391) (lf 15906513101) (lf 13577312604388730732592) (lf 131951596797976)) (node (lf 828759099802173576) (lf 117112149942421) (lf 114852565098911132447113276) (lf 138554572243056)))) (node (node (node (lf 4630814725) (lf 8707709976289488437388) (lf 119311441649815) (lf 141304358985967)) (node (lf 6493974569610265067656) (lf 12416606359) (lf 53332690001999) (lf 3244331)) (node (lf 14429642887) (lf 140200551866527) (lf 68727060930661) (lf 3211631)) (node (lf 123705863938193) (lf 16040730831) (lf 1007715) (lf 125354929586206))) (node (node (lf 1543626759) (lf 1450033) (lf 1008925627905638552) (lf 17249067249)) (node (lf 1220629) (lf 1515689) (lf 123710025097375) (lf 3473729)) (node (lf 7969822190145161576596) (lf 125908377247941) (lf 130307497500845) (lf 3416479)) (node (lf 125906229502117) (lf 132505178595473) (lf 7852564565) (lf 131953475846196))) (node (node (lf 9739988966106397196292) (lf 132503030833297) (lf 53332555816989) (lf 3326211)) (node (lf 99516339626131) (lf 4094124085) (lf 123710025179345) (lf 3178833)) (node (lf 121508719730829) (lf 1695949) (lf 17114718383) (lf 117657408552976)) (node (lf 1384489) (lf 14698569875) (lf 17114833147) (lf 123159664394326))) (node (node (lf 95118293049477) (lf 64325524299797) (lf 139103053766813) (lf 3473689)) (node (lf 17044108140551) (lf 139100905906333) (lf 107598678076773038304034852) (lf 3211615)) (node (lf 105014032031895) (lf 13758931085) (lf 141303419363537) (lf 92369446043676)) (node (lf 483375) (lf 990910679573217476) (lf 141304224768189) (lf 483375)))) (node (node (node (lf 13221568645) (lf 4228243495) (lf 999917878962176198) (lf 141304358887615)) (node (lf 7674638256168252850312) (lf 12819259559) (lf 53332689936415) (lf 3375413)) (node (lf 1261021641035644936) (lf 1144019321196232862) (lf 68727060930605) (lf 3408241)) (node (lf 55528357437477) (lf 16040845519) (lf 679987) (lf 1376296))) (node (node (lf 10134560903) (lf 3288703017) (lf 14967087323) (lf 17249050849)) (node (lf 29139004465171) (lf 12416622745) (lf 140202699612319) (lf 3178821)) (node (lf 102815008792731) (lf 125358554316997) (lf 1135037413527748780) (lf 3539325)) (node (lf 1026919682631073957) (lf 1008921229322190992) (lf 17248755897) (lf 1753174))) (node (node (lf 84122371432581) (lf 1466419) (lf 68725987057749) (lf 3514795)) (node (lf 99516339658901) (lf 4094074909) (lf 123709890961569) (lf 3424597)) (node (lf 8117414157133615939724) (lf 5436448837) (lf 62129856946257) (lf 86871619387416)) (node (lf 10920940888539839889416) (lf 12544308438262509879364) (lf 17114816699) (lf 139652339056726))) (node (node (lf 9961593105863934074886) (lf 11363716796102272647188) (lf 121510330736797) (lf 3391773)) (node (lf 10256524826167014998022) (lf 1135011022429847708) (lf 125909249589412) (lf 3440993)) (node (lf 8191075032088930599054) (lf 1695823) (lf 1153054011731837104) (lf 117658213859356)) (node (lf 1532079) (lf 990910679573102740) (lf 1153060609606910172) (lf 1532079))))) (node (node (node (node (lf 1106053) (lf 11879686309) (lf 12618104419007622332438) (lf 2089087)) (node (lf 44531361898505) (lf 846777897163571364) (lf 9298167940976811344028) (lf 3309863)) (node (lf 10671562903) (lf 4228243487) (lf 15973761222) (lf 3375461)) (node (lf 88521357631641) (lf 6375989319) (lf 1007733) (lf 139648446742556))) (node (node (lf 13221666949) (lf 16040468655) (lf 123709622509781) (lf 1153061709118554302)) (node (lf 10403094675) (lf 101167016493206) (lf 52232641437727) (lf 3522869)) (node (lf 153933305774088) (lf 21475344432) (lf 132507057823949) (lf 3359091)) (node (lf 55528894275589) (lf 53331750412305) (lf 1859795) (lf 131952670539816))) (node (node (lf 11208417415) (lf 62125695639569) (lf 14967070875) (lf 3187075)) (node (lf 46730922074117) (lf 16845873339) (lf 9371954918371161129118) (lf 3162443)) (node (lf 981886983952621714) (lf 47834057990151) (lf 1648379043718479918) (lf 3506559)) (node (lf 11745435815) (lf 6107619411) (lf 17181638840) (lf 2080894))) (node (node (lf 9887797121271134789636) (lf 12148170899) (lf 68725718556701) (lf 3326223)) (node (lf 117110136283269) (lf 68723570745373) (lf 1876069) (lf 3408215)) (node (lf 10551960982613777399822) (lf 7315628109) (lf 13577312605488510992432) (lf 117657945423896)) (node (lf 6789194545579406164104) (lf 12544308438262509764628) (lf 14020088513050675347516) (lf 131956697071716)))) (node (node (node (lf 1089541) (lf 11611185293) (lf 119311441748119) (lf 14093884496544902398014)) (node (lf 97316510998665) (lf 846777897163456660) (lf 53332690034775) (lf 3457321)) (node (lf 14429642899) (lf 11732696719070832476190) (lf 130857051930790) (lf 3539301)) (node (lf 123705863954585) (lf 100949364644900102929432590) (lf 974947) (lf 116558836432926))) (node (node (lf 1543577607) (lf 12819226767) (lf 15101272277) (lf 17249067261)) (node (lf 14161207443) (lf 12416622745) (lf 140202833862875) (lf 3375425)) (node (lf 119307280490633) (lf 55531042021381) (lf 132507057627309) (lf 3219847)) (node (lf 99517145063557) (lf 12396716465226540220432) (lf 8389566565) (lf 117659824472116))) (node (node (lf 22541666164743) (lf 132503030849681) (lf 1810525) (lf 3252619)) (node (lf 46732801122309) (lf 16845856923) (lf 193520556818512) (lf 3293515)) (node (lf 88521223397525) (lf 14430036103) (lf 16175194287) (lf 98965710602256)) (node (lf 11342766215) (lf 14295916691) (lf 8389615675) (lf 131955623329876))) (node (node (lf 95118293082253) (lf 33538661834789) (lf 123709890977949) (lf 3375385)) (node (lf 1237015) (lf 103915996946589) (lf 107598678076773038304280612) (lf 3539287)) (node (lf 105014166282383) (lf 14027432077) (lf 141303419363565) (lf 138548666662936)) (node (lf 828759099802157192) (lf 121510599237829) (lf 14020088509751603462204) (lf 139654083887216)))) (node (node (node (lf 9463472261) (lf 1433647) (lf 122609976631495) (lf 141304358985951)) (node (lf 7674566190327676371080) (lf 12819308711) (lf 69825498701911) (lf 3260715)) (node (lf 7895918115861830975622) (lf 12819226783) (lf 62129722662989) (lf 3285391)) (node (lf 1008894837821505688) (lf 14966972615) (lf 1007699) (lf 131951999451166))) (node (node (lf 2617434119) (lf 3288719401) (lf 6376104027) (lf 17249067233)) (node (lf 15944596496403) (lf 1515673) (lf 140202833862815) (lf 3506497)) (node (lf 7969822190145161560200) (lf 117111747289221) (lf 139104127393965) (lf 3441021)) (node (lf 125905692565637) (lf 132506252353741) (lf 7852564533) (lf 138550545711156))) (node (node (lf 9740061023700435124228) (lf 797232803100295312) (lf 68725718605909) (lf 3350935)) (node (lf 117108525670547) (lf 8389107771) (lf 123710025179297) (lf 3293521)) (node (lf 6936696433977169445004) (lf 1794253) (lf 16040714415) (lf 131951059927056)) (node (lf 26940786647049) (lf 981902380739747986) (lf 16980599003) (lf 125358687682646))) (node (node (lf 918828892453707908) (lf 11363464594523139899412) (lf 123709890863261) (lf 3490073)) (node (lf 47830836387863) (lf 851282596235411612) (lf 130307497435301) (lf 3318163)) (node (lf 122608365592731) (lf 15906611405) (lf 141303419363505) (lf 98966515908636)) (node (lf 163831125229612) (lf 990910679573217428) (lf 139105067180221) (lf 163831125229612)))) (node (node (node (lf 10000375941) (lf 7449600047) (lf 999917878962176150) (lf 140204578824415)) (node (lf 7674638256168252833928) (lf 12013854871) (lf 69825498701855) (lf 3391797)) (node (lf 1261021641035644936) (lf 175926021685296) (lf 68726792429645) (lf 3457393)) (node (lf 29139809902597) (lf 16040714383) (lf 111830139851395718072385586) (lf 116559507521576))) (node (node (lf 11208302727) (lf 62125695672361) (lf 14832853203) (lf 141304224686305)) (node (lf 46732801122323) (lf 12416524441) (lf 122609976598687) (lf 3227973)) (node (lf 120407194837147) (lf 116561924366468) (lf 1957999) (lf 3359103)) (node (lf 1026915284316102788) (lf 1728595) (lf 2097368) (lf 1835104))) (node (node (lf 92919001325701) (lf 3959857203) (lf 53332555767837) (lf 3547567)) (node (lf 117108525703317) (lf 8389107765) (lf 123709622460577) (lf 3473749)) (node (lf 8117414155484147122316) (lf 6241787981) (lf 62129856913489) (lf 92369177608216)) (node (lf 10920940892388331929608) (lf 12544200348022960848916) (lf 16846119099) (lf 125359358771296))) (node (node (lf 113810124972175) (lf 11363716799950764670996) (lf 139103053717661) (lf 3359007)) (node (lf 10256777031044682629126) (lf 1135011022027194524) (lf 1062975421309026468) (lf 3473761)) (node (lf 8191210140627843104918) (lf 5436465223) (lf 1085498367919390896) (lf 123155772080156)) (node (lf 12483674284) (lf 1761367) (lf 1153060609606910140) (lf 12483674284))))) (node (node (node (node (lf 1204357) (lf 12685025453) (lf 12618104422856248573974) (lf 69826438225983)) (node (lf 44533509398537) (lf 846777897163571348) (lf 9298167940976811278492) (lf 3375401)) (node (lf 10268893319) (lf 8523341871) (lf 15973761190) (lf 3391845)) (node (lf 88521357631633) (lf 7449731143) (lf 958547) (lf 92369580261406))) (node (node (lf 13221798021) (lf 12819226791) (lf 14564384981) (lf 1153061709118423230)) (node (lf 12013707411) (lf 104465954029718) (lf 69825364418591) (lf 3211583)) (node (lf 119307817394327) (lf 21475328048) (lf 132507057823917) (lf 3252619)) (node (lf 99517413531813) (lf 62128917192781) (lf 1859763) (lf 139649252048936))) (node (node (lf 13355901063) (lf 7583703057) (lf 14698569883) (lf 3195139)) (node (lf 46732801155093) (lf 12819325107) (lf 1843297) (lf 3195211)) (node (lf 1286173) (lf 179225630400518) (lf 1648386740299874350) (lf 3539327)) (node (lf 11745435815) (lf 5839151123) (lf 2056315) (lf 117661971955796))) (node (node (lf 86321394720901) (lf 1532083) (lf 68725718491165) (lf 3457297)) (node (lf 6641530511650192507012) (lf 103916399665309) (lf 59930430971973) (lf 3424599)) (node (lf 10551960982613777367054) (lf 14027432133) (lf 13577312605488510795824) (lf 123155503644696)) (node (lf 828759099802173604) (lf 121510599237843) (lf 14020088513050675216444) (lf 138553766936676)))) (node (node (node (lf 872488965) (lf 15906218149) (lf 122610110881991) (lf 14093884496544365527102)) (node (lf 97317584773261) (lf 12819308723) (lf 69825498701915) (lf 3522857)) (node (lf 10671546503) (lf 12819325087) (lf 62129454227497) (lf 3178861)) (node (lf 123705863954577) (lf 14027448519) (lf 974931) (lf 117658348077086))) (node (node (lf 2617319431) (lf 16040583343) (lf 14564368537) (lf 141304359002353)) (node (lf 14161240211) (lf 1515701) (lf 123710025195679) (lf 3408193)) (node (lf 119307817394313) (lf 1459212463857246212) (lf 139104127590605) (lf 3375485)) (node (lf 125906229469349) (lf 132506252353743) (lf 8389566549) (lf 123157382692916))) (node (node (lf 22541666164741) (lf 97318390276241) (lf 53332555817045) (lf 3260675)) (node (lf 86321931657363) (lf 9224227824150620029082) (lf 193520556802128) (lf 3342667)) (node (lf 88521223397517) (lf 117661570228358) (lf 140203907735759) (lf 1179664)) (node (lf 1433767) (lf 14698602707) (lf 8523833435) (lf 138552693194836))) (node (node (lf 112710479126669) (lf 33538661834773) (lf 139103053766869) (lf 3408153)) (node (lf 17044108140563) (lf 139100905971885) (lf 107598678058756990325784612) (lf 3178845)) (node (lf 122606352326799) (lf 14832738501) (lf 132507192107217) (lf 139648178307096)) (node (lf 385069) (lf 121510599237781) (lf 141304224768237) (lf 139654889193596)))) (node (node (node (lf 10000343173) (lf 4228259887) (lf 118211661586583) (lf 141304358985919)) (node (lf 7674638247921714299016) (lf 12819308695) (lf 53332690001951) (lf 3309867)) (node (lf 1253401) (lf 17114325167) (lf 62129722662957) (lf 3342703)) (node (lf 1351717) (lf 16040714439) (lf 1007667) (lf 138549069316126))) (node (node (lf 4764917767) (lf 62125695688745) (lf 6241869851) (lf 141304358904033)) (node (lf 29138736029715) (lf 101716973658265) (lf 140202699612375) (lf 3522881)) (node (lf 10404369013426366930962) (lf 125907840311429) (lf 1080994217999302828) (lf 3473789)) (node (lf 125906229436549) (lf 132506252353681) (lf 7852433461) (lf 139650057355316))) (node (node (lf 84122371432583) (lf 1080961229026328744) (lf 68725718605853) (lf 3416479)) (node (lf 117110136283283) (lf 68723570860085) (lf 123709890961617) (lf 3375445)) (node (lf 8117288054694580748428) (lf 1794255) (lf 1144046262788145326) (lf 139647641436176)) (node (lf 10920688686960707141640) (lf 1744981) (lf 16980598971) (lf 131955757547606))) (node (node (lf 1171471) (lf 11363716799950764785700) (lf 139103322218653) (lf 3522841)) (node (lf 47830433718279) (lf 1135011022429913260) (lf 129757741859012) (lf 3375457)) (node (lf 122608365592719) (lf 15906480269) (lf 141303419347121) (lf 1277980)) (node (lf 1433773) (lf 972894631594852500) (lf 141304224653533) (lf 1433773)))) (node (node (node (lf 11074117765) (lf 7449468943) (lf 972895731106496662) (lf 140204578824383)) (node (lf 1543675923) (lf 12819161239) (lf 69825364451415) (lf 3424565)) (node (lf 153933305790484) (lf 175926021685296) (lf 68726792429613) (lf 3482023)) (node (lf 55528894308389) (lf 8781650092566125265038) (lf 2056419) (lf 117659019165736))) (node (node (lf 13355786375) (lf 7583703085) (lf 14832853147) (lf 17248952545)) (node (lf 29139004497941) (lf 1531963) (lf 140202699514015) (lf 3211591)) (node (lf 102814874558611) (lf 125358017388676) (lf 69826572574799) (lf 3383707)) (node (lf 1026919682631049348) (lf 5839167571) (lf 2097336) (lf 1867876))) (node (node (lf 684626317392527492) (lf 3557187603) (lf 68725987057741) (lf 3383707)) (node (lf 99516071190661) (lf 8389107757) (lf 141302345441441) (lf 3490133)) (node (lf 8117414157133615890572) (lf 7315529805) (lf 62129856716849) (lf 98966247473176)) (node (lf 10920940892388331913224) (lf 12544308438262509879316) (lf 1144052860663316666) (lf 131956428636256))) (node (node (lf 113811198828687) (lf 103916265447589) (lf 139103053652125) (lf 3522847)) (node (lf 87421443301523) (lf 1564735) (lf 16040878279) (lf 3490145)) (node (lf 8191210140627843104910) (lf 6376005711) (lf 1153054011731607728) (lf 125354795368476)) (node (lf 1417261) (lf 12618104422856248672326) (lf 1153060609606779068) (lf 1417261))))) (node (node (node (node (lf 1204359) (lf 15906250925) (lf 122610110882003) (lf 14093884496544902529118)) (node (lf 10035244958226898321416) (lf 828761849185206420) (lf 9298154428528259072156) (lf 3408169)) (node (lf 10671546515) (lf 8523341855) (lf 15168225446) (lf 3424613)) (node (lf 123705863954589) (lf 7449862223) (lf 958515) (lf 98966650126366))) (node (node (lf 7231862348606289805445) (lf 11745419407) (lf 15101272279) (lf 1153061708313116862)) (node (lf 14161191059) (lf 104465551376534) (lf 105785658228184424664121374) (lf 3277119)) (node (lf 119307280507017) (lf 1613893) (lf 139104396091597) (lf 3449251)) (node (lf 95119098552453) (lf 62128917192721) (lf 1728691) (lf 1474612))) (node (node (lf 13356032135) (lf 97318524493969) (lf 16846119067) (lf 3219847)) (node (lf 29139004465157) (lf 16845889723) (lf 1585320401457348688) (lf 3244363)) (node (lf 51129237069845) (lf 14430101703) (lf 17114734831) (lf 83572547584016)) (node (lf 11342766215) (lf 14430150867) (lf 8523849851) (lf 123159530176596))) (node (node (lf 95117487743109) (lf 1466515) (lf 105181121531399715726917660) (lf 3211543)) (node (lf 7822122132367603810436) (lf 139100906021045) (lf 59930162274341) (lf 3473751)) (node (lf 88521357582479) (lf 14832771277) (lf 13577312605488242360368) (lf 125354526933016)) (node (lf 828755251310133384) (lf 119311307530437) (lf 14020088513050138345532) (lf 139653278580836)))) (node (node (node (lf 4630585349) (lf 15906349229) (lf 122610110881943) (lf 14093884494345342271550)) (node (lf 97317584773257) (lf 12416606375) (lf 53332690034719) (lf 3195179)) (node (lf 14429708439) (lf 17114325179) (lf 1941613) (lf 3309933)) (node (lf 88521223381137) (lf 14966989007) (lf 974899) (lf 123155906297886))) (node (node (lf 4764803079) (lf 16040452239) (lf 15101272217) (lf 141304359002337)) (node (lf 7748434236364146507923) (lf 12416524441) (lf 123710025162911) (lf 3440961)) (node (lf 6789122479188201341064) (lf 1459221259950268420) (lf 139104127590573) (lf 3391869)) (node (lf 125905424130181) (lf 123709085573265) (lf 8389566517) (lf 125356405981236))) (node (node (lf 22541666230281) (lf 132503030833321) (lf 68725987057755) (lf 3293443)) (node (lf 99516071190675) (lf 1548349) (lf 123710025212121) (lf 3359055)) (node (lf 121506840682651) (lf 181425459019852) (lf 17114718415) (lf 116557896908816)) (node (lf 1368199) (lf 14430134419) (lf 8523833403) (lf 139652204838996))) (node (node (lf 112711552868493) (lf 33538661720085) (lf 121510733455517) (lf 3424537)) (node (lf 47830433718291) (lf 139100905971869) (lf 107598678076771388835266596) (lf 3277149)) (node (lf 122608365609119) (lf 15906480325) (lf 132507192107185) (lf 86871887822876)) (node (lf 483373) (lf 119311307415701) (lf 141304224768221) (lf 483373)))) (node (node (node (lf 11074084997) (lf 7449485359) (lf 122609976533143) (lf 141304358887647)) (node (lf 7674638256168252850316) (lf 12416508055) (lf 69825498701903) (lf 3326251)) (node (lf 13745439023113) (lf 17114325151) (lf 68727060930637) (lf 3375473)) (node (lf 29140078370853) (lf 13893165199) (lf 811059) (lf 139648580960286))) (node (node (lf 4765048839) (lf 7583703087) (lf 6376087635) (lf 17249050865)) (node (lf 46730922074131) (lf 12416622761) (lf 122610245099679) (lf 3547567)) (node (lf 87421711769747) (lf 125908377182341) (lf 1135039063399170220) (lf 3506557)) (node (lf 810742502202318980) (lf 1080987069898670284) (lf 8523800663) (lf 1736788))) (node (node (lf 92919001325703) (lf 1080961229026328720) (lf 53332555767885) (lf 3449251)) (node (lf 86321931657349) (lf 4094074925) (lf 141302345474265) (lf 3391829)) (node (lf 8117414157133615939732) (lf 14631420108) (lf 1974385) (lf 85772107743256)) (node (lf 10920940892388331929636) (lf 51132995510293) (lf 17114816731) (lf 138552827412566))) (node (node (lf 25840603766799) (lf 11363716799950764785684) (lf 139103053717709) (lf 3326235)) (node (lf 47830836371463) (lf 1135011022429913244) (lf 129757741858980) (lf 3408225)) (node (lf 7010483411371519295630) (lf 8707854109071898083468) (lf 1153054011731837136) (lf 116558702215196)) (node (lf 1532077) (lf 990909030104334484) (lf 139104127525053) (lf 1532077)))) (node (node (node (lf 13221601413) (lf 11879702695) (lf 999917878962077846) (lf 140203773386943)) (node (lf 5570224147) (lf 104465954128038) (lf 52232909938719) (lf 3473717)) (node (lf 1261021641035644936) (lf 21475344444) (lf 13429734148748914294828) (lf 3506545)) (node (lf 55528088969221) (lf 1712209) (lf 2056403) (lf 123156577386536))) (node (node (lf 11208351879) (lf 3288670225) (lf 14967070931) (lf 1157564759124345056)) (node (lf 46731190542357) (lf 12819341499) (lf 9371954918371161194702) (lf 3227975)) (node (lf 120407060603027) (lf 125358554259588) (lf 69826572574767) (lf 3408255)) (node (lf 1368103) (lf 6107603027) (lf 17181638840) (lf 1966192))) (node (node (lf 756688309476966532) (lf 1482931) (lf 68725987057693) (lf 3178761)) (node (lf 99516339626117) (lf 8389107741) (lf 9445746397716005126304) (lf 3539285)) (node (lf 52231030431767) (lf 6241755205) (lf 62129454063665) (lf 1245208)) (node (lf 101716168335525) (lf 12544308434414017740820) (lf 2072701) (lf 138553498501216))) (node (node (lf 927837190414786694) (lf 101716973625493) (lf 9298167940976811344076) (lf 3211559)) (node (lf 10268893331) (lf 4228341791) (lf 15235342503) (lf 3514795)) (node (lf 8191210140627843072142) (lf 7449747535) (lf 1153054011597390000) (lf 131951865233436)) (node (lf 7315267629) (lf 12617996332616565440534) (lf 1139548160517701820) (lf 7315267629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa823f7c7270df1 0x171c30547f184be 0x1fd61de84008fe7 0x1fde104820b02a5) (w 0x1fe62f0859307b1 0x1fee2c685930c15 0xffa382c7310e09 0x12541ffc4050b1a)) (q (w 0x16360628276880b 0x1cba3fec73d0dc1 0x200637b87ff8e62 0x146c22e84c90bc2) (w 0x12c02680009007 0x201e2d28504900b 0x5540ae82c10285 0x202e3fe866a9013))) (q (q (w 0x1664200480d8802 0x34c004480f8b1e 0x20461f883f30046 0xf72409c5d10bf1) (w 0x3740044815877a 0x1cea40cc0cf102f 0x182c396881b8e7a 0x171c2db84a50bca)) (q (w 0x3f40808008903b 0x46605f81188203 0x101240fc0bd04ed 0x10b43db440581e6) (w 0x1eea411c75f1043 0x209e3af8825885e 0x1b5233cc7310cf1 0x1ab2414c6e10e7a)))) (q (q (q (w 0x1cac362482b8e62 0x20be2e885fc905b 0x1cec418c73d0de9 0x166a41ac4cb1067) (w 0x16ea2cdc65d0e46 0x1f843ef87238c56 0x20e6393869c906f 0x72441dc3170549)) (q (w 0x20fe18b82a0907b 0x1bdc420c7310dad 0x20c641886e09087 0x724283484587fa) (w 0x212637f86fc908f 0x1a6a425c4cb0d66 0x9cc18d884d9056 0x214639386d8909f))) (q (q (w 0x1d0a429c5930c0d 0x17442fd48558cb2 0x216639e86aa90af 0x3e242dc62f105d) (w 0x20e413d40f98cce 0x213c18d85870d5e 0x199e0c181788637 0x165412d86070615)) (q (w 0x9ec2c38272909f 0x9ee31587c284e7 0x1cf438b45878f82 0x217629086008e2f) (w 0x217e32e86f50995 0xd3c34a86f30d95 0x98c142486183e6 0x219606a800890c7))))) (q (q (q (q (w 0xf6e1ed858507c5 0x1a5e0f986530d2d 0x13b2433c7fb07f9 0x17540fd48698b2e) (w 0x21b617e832290d7 0xd5a437c47b07e5 0xa12438c46f08f2 0x80c0fd487384be)) (q (w 0x21de398869a90eb 0x1b7443cc6ff0d41 0xf7c43ec27910f7 0x220621487b890ff) (w 0xf7c384871d0db5 0x724284488389da 0x221e1778284910b 0x7ea444c1c30549))) (q (q (w 0x216439d430f861e 0xc92445c32310b3 0x1bfc36e488d909a 0x21fe2da887e911f) (w 0x16f2448c62b0b79 0x143c3004893856e 0x225e2e6860a912b 0xd5a44cc5a70545)) (q (w 0x16641ef489b88e2 0x1a5634a81f2913b 0x112238bc7170e75 0x221a09fc3d1027e) (w 0x3fc004488784be 0xd1c3dc489f820a 0xf1c14b841a9143 0x20e439948a38b82)))) (q (q (q (w 0x21c643888109073 0x9cc452c8390bc9 0x1e642d4819d0b8a 0x16ac17082b1051e) (w 0x38e0718864914f 0x1ef405888a70f4e 0xdb43e084f507ea 0x10e41ab847706e6)) (q (w 0x21c43ba85c10896 0x117c4534439878e 0x904446827290cb 0x8440fd48a7833a) (w 0x1e640e281e103be 0x17c43df82d9114e 0x21943e086370baa 0xcc41b783710f7a))) (q (q (w 0x1e9c2d4844106ae 0x8c00480d5014a 0x10e41f983f10162 0x16ec45188710eea) (w 0xd343db83c70b82 0x1d72052c4ff008e 0x1d820f0c2b3055a 0xacc3af44398566)) (q (w 0x35c066800890cb 0x20ae415872e90e3 0x1cc434348a3863e 0x1c9c35748a98d36) (w 0xdbc29b48ab8d12 0x10e621c85c0915b 0x5dc1c98443097d 0x17bc1f9417782fe)))))) (q (q (q (q (q (w 0x90419244438b52 0x22c62ed85a8915f 0xb8422f88a504e9 0x166413b48a58b5e) (w 0xd3c41687109167 0x1b92416c3050a86 0x22de3a088b58e4e 0xc8a45cc2d90649)) (q (w 0xa4c31348bb860e 0x22fe2e88620917b 0x1a44460c7250c91 0x83429b48c38002) (w 0x7ea462c4f509f2 0x1c9c34448c785da 0x231e17388c69193 0x230436348cb850a))) (q (q (w 0x150a460c34f0002 0x171c3f98607060a 0xa8416385dc919b 0xa82467c2670b52) (w 0x234613385a90c2a 0x234e32a872f0bc9 0x2312400c8010bc9 0x1c9436348d5866e)) (q (w 0x236612f828691af 0x16dc46dc49307f9 0x217e42f86e091bb 0x237e09d84710891) (w 0x132a470c52d09ed 0x6140bf46058c0a 0xba417881fa91c7 0x226e23e889a85d3)))) (q (q (q (w 0x24299802306ed 0x4e4051835703f6 0xba40ae81590276 0x174c09f48e59136) (w 0x1b403283570012 0x614036c89b11ca 0x240108210827f 0x5642ea80a303f6)) (q (w 0xdac04485ff02ba 0xba403683b706d2 0x226c113807f0102 0x226419860a80db) (w 0x566183849b0996 0x2ba108c6530ca1 0x15d4456436b84c6 0x13dc0f584f9040e))) (q (q (w 0x7ea328c2b7035a 0xa1c142830d0412 0x22329c25f0fe2 0xa14456c0df01a2) (w 0x23a613285a891cf 0x1322475c849098d 0x1ff439648ed8dee 0x23c637f86e891df)) (q (w 0x1794397865511d9 0x218e068886291db 0x75a479c0d1110d 0x7ea47ac50d033a) (w 0x1bd426448f784ca 0x23ee370865d11f3 0xef447ec5b707fa 0x116426448ff88b2))))) (q (q (q (q (w 0x7860f085c09203 0xf72481c5d30b51 0x24162da845b0192 0x1792483c4310b75) (w 0x10342dd49098b8e 0x195c39985e09217 0x1792486c3dd0db2 0x213418f48a39146)) (q (w 0xd5a488c277121f 0x15f42bc838d0a56 0x13d416d87ae9227 0x17842f2850f0a22) (w 0x245e16d88ec922b 0x24662be82070aed 0x22f247dc8fb0809 0x11c2de834d0726))) (q (q (w 0x246e4858626917b 0x246a310c90b0c41 0x22f645e85bd0526 0x22f2485c4250b75) (w 0x90419148bd8a02 0x24761c9834c9237 0x178a48fc5d903f5 0x248e19289219056)) (q (w 0x132a492c2db0b5e 0x1bf430385e30ab2 0x195432c873b0e5e 0x1aac35686b30cba) (w 0x9043cc49278b8e 0xb6c49383251253 0x178a493c7a70b5e 0x16dc493492b8a32)))) (q (q (q (w 0x143c49149278926 0x1efc2be85770462 0xb6c1a68501071a 0x249c02387a70b5e) (w 0x1f0c3dc85c7055a 0x196c33a49238392 0x248c48587b68ceb 0x3ac0904923917a)) (q (w 0x24b61d384ca924f 0x1dca491c9230b79 0x21443994773817e 0xc9c2f083db125f) (w 0x16b427b84f90a1e 0x17942c983dc9263 0x195c32c87330dba 0x2499c69d0d42))) (q (q (w 0x24ca49ac64b0c92 0x24c43f349338b5a 0x9cc2ca8195033a 0x16b416d893304ee) (w 0x1b641ee493188b2 0x9dc39985990cae 0x24de2d689330bca 0x72427f89310f49)) (q (w 0x248c3af80c5117a 0xf7441488da9263 0xf7249cc3bd0b6e 0x1a6c36b82790b32) (w 0x24f616d89369277 0x248c3af80c508b2 0x2ba491c9310b8e 0xab42de4931888e))))))) (q (q (q (q (q (q (w 0x250609c817a927f 0x1efa47fc49311fd 0x1e9a4a1c7bd0a22 0x248c2de8945855a) (w 0x251e1e688b09247 0x149429181fb06ae 0x252e01281b69293 0x1e9c49ec0c51279)) (q (w 0x1a5c38a494d88b2 0xe7c287857a8e2b 0x254626685e1129f 0x195432b86f70e66) (w 0x11642d686d70db2 0x2556075811c92a7 0x1d7c2e382ad1299 0x255e0e48798929b))) (q (q (w 0x147c27384e503ae 0xd3c36186430e1a 0xb741b0848d092e 0x1bf42f285e10992) (w 0x195c32c872f0d12 0x1ab435786b30caa 0x16b42e381bf0646 0x1bf44a844e588b2)) (q (w 0x1acc32a86590e5e 0x1c3622c85ad0d5a 0x8400480d10ee9 0x254612f82850506) (w 0xc7c16782df0f4e 0x155c27282310e1a 0x131430185df0c7e 0x13962e38459127a)))) (q (q (q (w 0x1c360e688f70541 0x1e9c3f884110b81 0x11c49e84e505fa 0x139622c85c70a02) (w 0x73438682991291 0xd4c46748f78a4a 0x13dc01280090676 0x102447b88cf89ea)) (q (w 0x13fc02385c10822 0x177c31f83d5068e 0xcfa47bc4c50c06 0x21cc3d3433f804a) (w 0x195439785e5059e 0xe7c06284cd0dee 0x16b44a9857b07b6 0xb1c0fd494988b2))) (q (q (w 0x6e412f85a90fe2 0x252405883da92b3 0x25624a4c45912a6 0x97c14149598406) (w 0x179416d87a692b7 0xf8c36c86570e66 0x1a221f1c4590b5a 0x1e9a3f7c4cd0fde)) (q (w 0x8144ad83e3018a 0x99416385a887c7 0x25760e681fb0e1a 0x10244a4895907c6) (w 0x72427f85010822 0x196c34643e3839a 0x171c1f185c08d1b 0x131430185df0c7e))))) (q (q (q (q (w 0x7ea1f1c8f709ca 0xb1c18c48f7838a 0x97c3f886530b52 0x13fc2e08411039a) (w 0xf6c1dd80b10f4e 0xf8c2ba895307b2 0x18fc4a684e5127a 0x177c3af8501098a)) (q (w 0x16b42e386031246 0x102446743e388b2 0x7ea272c5c10822 0x196c35145758272) (w 0x233e19587bc8cb7 0xcea461c8c303e5 0x13e400c894986de 0x19460d6865109ee))) (q (q (w 0x139602382ad09c9 0x7524a6c2ad11b1 0x90402783a70fde 0x2543cc87bf0e9a) (w 0x7ec3f7c227043e 0x16a427285d90c62 0xf3c131836506e2 0x6c4004833b00be)) (q (w 0x13dc0128195035a 0x139602381bf09ea 0x7ec1ba83690fdd 0x6fc31885d90a6e) (w 0xf3c13185a90f86 0x6c40da800900be 0x1fbe2ef8047032a 0xdbc19d80231299)))) (q (q (q (w 0x139432887ef09f2 0x31449d44e58bbe 0x65419384f88ca3 0x31436b865107b6) (w 0x1fbe49982768ca3 0xb6c06289338b2a 0xb6c4994953927a 0x254c3d34933927a)) (q (w 0x24ca49ec4590b5a 0x1fba499c0c50b5a 0x116449949538b5a 0xf8c272893c92b3) (w 0x11641ea875f09fe 0x24cc3af44e59246 0x1a440f9493d88b2 0x258649783dc92bf))) (q (q (w 0xb3c16f82ad12a1 0x1b6432b87330bd6 0xac1d088c08db3 0x1bdc091811d099a) (w 0x178439786550cda 0xca42c983bf0782 0x1b641ed83dd119e 0x1ef428884590b5a)) (q (w 0x1f0a36cc0470f7e 0x1e9c36c88cf8c62 0x2546363834e8db3 0x248c3af83e30db1) (w 0x7ea36cc93d09ca 0x1792172c2eb05ca 0x1b5c39783d90b26 0x24a43df49638caa)))))) (q (q (q (q (q (w 0x158c10d85449253 0x195435687190646 0xd3c2e485e10e5e 0x191c38883a1074a) (w 0x192432586c70c8a 0x1c6e38e871a8a8b 0x13342b489658df6 0xbf4244862892cf)) (q (w 0x178419184c90b8a 0x195c39786af0df2 0x76c34386890caa 0x9044b38545100a) (w 0x1efc3cc89430a1a 0x16b40df86310f7a 0x14040e487c308b2 0x139436c83e3016e))) (q (q (w 0x1f9a1f1c75f1246 0x1fa2272c7e50c56 0x1faa2a2c62b0c62 0x15162a287ed0c6e) (w 0x1f0c3e085d10c41 0x7ec2ea88e88c43 0x1b662be8919043e 0x175c25c813b0891)) (q (w 0x161c28086208277 0x1a6c398866c8893 0x188610481b68b0f 0xcec1b6860104fa) (w 0x6e24b4c4f5004a 0x7ea4b5c27d0412 0xa3c2d485d5039a 0x25124b6c5bd041a)))) (q (q (q (w 0x75c34386551276 0x2fc3df850d0482 0x12041b387750aee 0x16c42e9844b1136) (w 0x25ac3de85fb0c02 0x77c3cc896d12d2 0x13142dd85bd0812 0xf5427f8501037e)) (q (w 0x12060ca875f068e 0x1ef44a2c24111e9 0x25a63cc87bf0f4e 0x1be432b896d8d12) (w 0xddc1cf86f98996 0x9e219fc3d5067e 0x16d434d86d7113a 0x1dd40c2809a92df))) (q (q (w 0xc9402782d90e9a 0x195433686ad0246 0x1e9c12080c512de 0xc9c1b287990f7e) (w 0xcfc0d984f500be 0x80c10584890986 0xab414b81fb0836 0x13fc02384c5039a)) (q (w 0x77c1f184490c06 0xd5c3af81bf032a 0x17c04a433f868e 0x130e012836506e2) (w 0x17bc2e985d5067d 0xa3c2dc84ff0b52 0x1dd219fc4810c6e 0x226c1ee8971817e))))) (q (q (q (q (w 0x75c34387310dae 0x9043de85b10a1a 0x1efc4b9c44b0f32 0x9427a896b0bfe) (w 0xeec2cf83cf0012 0xd1c27f8047067e 0x654240863703be 0x6e219fc1bf0ebe)) (q (w 0xf341ab852d055a 0xcfc2f6820d0b52 0xd1c27f81df051e 0x8344ae41b98902) (w 0x9e4454896883bf 0x1e9c0d985b5018a 0x2574133825f0012 0xcfe0ca81bf04b2))) (q (q (w 0xd94261816b0135 0x14343a687bd09ea 0x7540eb8049009e 0xc8c35786570d12) (w 0x80c10582fd0632 0x6fc0e6895d0542 0xd5c3cc8241032a 0xcfc2d485d30baa)) (q (w 0x5ae31b860303be 0x5aa0efc0210509 0x6e42e084110812 0xd1c1f184490902) (w 0x5ae02384ff0ebe 0x1efa0dcc2090509 0x724240863702d6 0x16d4062827882d7)))) (q (q (q (w 0xa0c2f885a8867f 0x130e06287728903 0x16a416482c50301 0xe9c3a642c58baa) (w 0x5fc0c287488be3 0x22a6156895a8ee7 0x13da4b5c2ad0fe1 0x9c00449758a5e)) (q (w 0x4dc0a5832700c2 0x1dd44b78185029a 0x229c34382d90caa 0x3143de8969033a) (w 0x7ec4b587a712ea 0x155c0df82c5039a 0x1860c0817f0f32 0x17fc3ba85330ae9))) (q (q (w 0x229c4b982cf05b2 0x25ac3d380c5033a 0x7343de8799037e 0x167c1e6835711c2) (w 0x11c0c080610776 0x7240b5834709fe 0x61403640618ebe 0x1942036c22700fe)) (q (w 0xc943de86ad0e62 0x1dd422d82d9114e 0x1e9c2da80c500da 0x11c262806112d6) (w 0x9042ab834709fe 0x1860e487990ebe 0x10244ba848112d1 0x16f42e081fb0d12)))))))) (q (q (q (q (q (q (q (w 0xa4c14c830d0cae 0xbf411283230d5e 0x614472406d837e 0xb643a6806f0eea) (w 0x229c1cf83a703f6 0x1ef437c85d5018a 0x25ac47085a90f4e 0x17041ab828f039a)) (q (w 0x12242068413096e 0x6fc087806d00c2 0x5ac1a384ff008e 0x1e643af82410aae) (w 0xc9c1ef40618392 0x25a42da80c509f2 0xbbc454406d8f4e 0x132422d877500da))) (q (q (w 0x1b5c34486fd0ff6 0x195432b86590e76 0x1ab435786b30cba 0xc1c24d83230d56) (w 0x1e6412080610f12 0x112427f81bf0aae 0x7240b5875f07c6 0x244c102860080c3)) (q (w 0xd5c0fd852706ce 0xa3c2d485d30baa 0x16f420486d9039a 0x14043df86370b76) (w 0x182a036c34709fe 0x184036406f8b2a 0x1b6420866c80c3 0x1fe32186410001)))) (q (q (q (w 0x1861f180610f81 0xab40a6c4310b81 0xc920b5c3d5098a 0xb9447343e38d5a) (w 0x1a2a204c25f055a 0x112633884138e3a 0x1924402812303aa 0x12061a786c70c96)) (q (w 0xdfc37488550c0d 0x132c2c7859511b6 0x2514248833f0a8a 0x1b1c197834f033a) (w 0x1924321864b0d72 0x13407780010c82 0x48c08e83df0096 0x1a1434c86d50dea))) (q (q (w 0x3142da83bd0cd6 0xffa299c44d08ae 0x284468465981d6 0xa140108009014e) (w 0x1a2612f82ad1152 0x1a2e07582fd12d5 0x19b4356811d063e 0x1ba61ee86d70caa)) (q (w 0x25aa37cc49511f5 0x10fc1e94855861e 0x247c2d486290156 0x25341048855053a) (w 0x1a2416786e90162 0x245221fc3d504be 0xf642c48689864e 0x1b8436b872f07fa))))) (q (q (q (q (w 0x1bd437b865d0caa 0xef422c85ad0992 0x1cbc34483d890ab 0x1e9a344c5ad0dae) (w 0x140402381cd087e 0x11641de85ad09fe 0x2fc16f86e8887f 0x1ed40e684090f06)) (q (w 0x11642d68047087e 0x1b408e443f877a 0x23fc21f406d87ba 0xc7a21fc9590682) (w 0x3ac4b582fd05be 0x1ba633686ad023a 0xf742c982df0bc9 0x1ba432a86d70e5e))) (q (q (w 0x11c0e684090ef2 0x24f43d584590b5a 0x1843e08923087e 0x73420446e98ebe) (w 0x1eac37480bf0ef2 0x1d7c023843f127a 0x10263e0892300c2 0x194449d819d0fa5)) (q (w 0x1de221fc0c50b6a 0xe7c3c68751027e 0x57c02782d90912 0xc9419184c9099a) (w 0x1ab437b811d0246 0x228421f86550cda 0x7240e6879d0482 0x1f5406284ff008e)))) (q (q (q (w 0x16d41a089390c6e 0x4fe31587c3018a 0x86c24883a10715 0x1b1c03a830b069e) (w 0x191c32581770d4a 0x1d543228649030a 0x13c16882fd100a 0xc9419180eb01de)) (q (w 0x19b4356811d0246 0x1e5c12084c50682 0x67427c84e480eb 0x1202185c5df032a) (w 0x163c12e83fd0922 0xf7c193830b067e 0x1d432a869b0dae 0x197436786e1080a))) (q (q (w 0x7243d282410a66 0x13fc0df85450f06 0x116c2da862b0bbe 0xef409f844d08ae) (w 0xd3a03ac341018a 0x1b1c29980530746 0x1924321864b0cbe 0x3d400780010c82)) (q (w 0x48c1ef84cb01de 0x19ac36a86f5023a 0x124c46e86e10cba 0x6fc1a083bd00ea) (w 0x115c06285b50bbe 0x19ba029c13f089a 0x4fe35780758e4e 0xe2e191830b823a)))))) (q (q (q (q (q (w 0x23f2029c0530f71 0x1a2c19143a38926 0x5ac3d3443f823a 0x1d7c204806100a6) (w 0x5ae2e8862280a7 0x241a204c3bd11b9 0x13141ea806100a6 0x186482878280a7)) (q (w 0xb04240c20f05e5 0xf942fe85f905d2 0xc0438a44918b52 0x181c305821b0a86) (w 0xe342be87be89cb 0x140402383fb069a 0x1e2447187748a67 0xc8c192830705b2))) (q (q (w 0xe4c3cc874d0482 0x1e9c1a68545872e 0x1aac37a84cb074e 0x11c1498297055a) (w 0x161c13c46418b7a 0x2014060819b0246 0x1a4432586490002 0x1e64321c7a703e6)) (q (w 0xc142ea81fb03fa 0x1fec07a85a90602 0xeec2c28599078a 0x1b8439d83fd07fe) (w 0x16dc24986410cba 0xab41fd84ff0682 0x1f0c3af85bd051e 0xa4c0b585330c83)))) (q (q (q (w 0x14ce28085bd039a 0x734149816b0c81 0xc6a320c5010b7a 0x1dd4183819d017a) (w 0x1e9c3e187890f7a 0x17f40c082cf05d2 0x14842cf83e50922 0xa5c3df85770db2)) (q (w 0x8c4149816b051e 0x197435583248637 0x17f437082cf0923 0xeec2cf83e511ba) (w 0xc6c3d287a30db2 0xd341cb838d0726 0xfec26283410862 0x8c4023829302d6))) (q (q (w 0xab42dd875f09fe 0x14cc28085bd039a 0x1ee218dc1c90c82 0xc6c3db83e5884a) (w 0x1eda18dc5bb00a6 0x1a2c3fd453380a6 0x1b8439d88dd07fe 0xf1c20d46418926)) (q (w 0x170414b87b90c8f 0x122424983e50c93 0xc04182864287cb 0x23743fd85850b32) (w 0x3d407786e10e76 0xbf41d385448c97 0x1aac37a83230996 0x192c0fe895c8a8b))))) (q (q (q (q (w 0x1b8446e83ff0776 0x13fc1a085450cba 0x7243cc82410f4e 0xc1416b86428c97) (w 0x2d4138826d0602 0x47419183250096 0x197433586ab0242 0x192c07583ff0dc2)) (q (w 0xd043d387990482 0x9b6023834d0392 0x9c60fd85ed11d1 0x10943dc826d0f7d) (w 0x14cc1f286370b72 0x502136c75f0636 0xb14221814b0146 0x1e241dd817f0302))) (q (q (w 0x1974370840511ba 0xd0412087a70a8a 0x1e641c9839706aa 0x28e3df83fb069a) (w 0x28c32483930149 0x18dc02984ff008e 0x1d7c18d853307ca 0xa3c14982970392)) (q (w 0x18ac3e1826d0b82 0xab42e040a38636 0x9b612f88ca8297 0x38c0a585b9039a) (w 0xc6c29980a3008e 0xb1619b84f88147 0x190218dc8ab03a9 0x8c43dc87c30922)))) (q (q (q (w 0x240da85390af6 0x18a42d4863f0796 0xe4c0fd82c3057e 0xb3c1a68351071a) (w 0x17041428209084a 0xab412f894d0b7a 0x13141a080e3039a 0x28c27f8501008e)) (q (w 0x178a1f2c0530f6e 0x904492444385b6 0x178c118894e8923 0x1bd439683250996) (w 0x11c1a645458d56 0x190e2ca85e48c83 0x1a6c397864984ee 0x21e413b464b8caa))) (q (q (w 0xffa328c5810ce6 0x1be43c4466f90be 0x1f02345c3411142 0x109405246918146) (w 0x14cc0298347014b 0x184c22084be8d4b 0x20443ba44bf8726 0x1dcc3c24613808e)) (q (w 0x9cc0af808503a6 0x48c18f8325099a 0x1ab437b869d023a 0x1ccc32a86570cda) (w 0x12142f288ed0e5e 0xb6c2d784c50896 0x170414b82930c26 0x7dc30a85dc82bf))))))) (q (q (q (q (q (q (w 0x16842cf895d0542 0x166420187b883a7 0x1b8434d82770b1e 0x19ac336865d0caa) (w 0x16e40e980eb023a 0x16bc27f834102be 0x12fc2e2859f05b6 0xe5c1aa8351098a)) (q (w 0x72434886a50c82 0x57e3af80a30a66 0x1dd2309c15b0edd 0x82c10480a902b6) (w 0x250c19b84f70012 0x143c262863f123e 0x55a30ac59f07ee 0x94c3ba815b011a))) (q (q (w 0x17740fb82cb0586 0x143c30a86310af6 0x17142f285e30896 0x1e2420287b8811b) (w 0x17740fb853884a7 0x25a430ac6310af6 0x23544b4469b866e 0x166420187508d8f)) (q (w 0x7413a80950b1e 0x1b1c30a84f9032a 0xfdc22584cd010a 0x94c08380090d36) (w 0x48419280490462 0x1a1c35686f70d3a 0x195432b86e10cda 0x1cb439787330cba)))) (q (q (q (w 0x16bc1a080eb011a 0x5fa042c59f05b6 0x12143458181029e 0x16e414983f30896) (w 0x57c058808503a6 0xd441aa8397071a 0x13142cf84bf0c82 0x13fc2808047037e)) (q (w 0x72429983e50146 0x1a94348875f039a 0x195c462896c810b 0x17042d486af07ce) (w 0xbf41498299063e 0x6fc262863f0c52 0x53e2e387c2811b 0x1f0a0afc6311251))) (q (q (w 0x57c129c8a10926 0x1ab437b83250992 0x2320afc69105b6 0x17942e285c7119e) (w 0x13fc0af87310e5e 0x14cc1f280a30a02 0x16bc16d839306a2 0x99c2d4415f8d22)) (q (w 0x1cec46644858796 0x1514395873d0e22 0xd3c2db85c70d8a 0xde445087c304a6) (w 0x21404686310aae 0x57c22f845d089e 0x13fc34882db0b5e 0x14cc1f280a30a02))))) (q (q (q (q (w 0xf943d3839306a2 0x2361888628810b 0x1f02042c1c90109 0x21605180851246) (w 0xd32051c90b0699 0x14cc0428053014a 0x1a843244053808e 0x782042c5af0e6e)) (q (w 0x2960298115085a 0xf4a0afc2b300a5 0xb0c3f885a901fe 0xa1410481fb057e) (w 0x206412f81cd129a 0x10a41a683550f4e 0x13fc023815f0b82 0x24e2052c0a500a6))) (q (q (w 0x1e04064825388b6 0x11fc3f681570b6a 0x176416587cd0fae 0xc4626285d50586) (w 0x1702129c5b504a5 0x14c1f2c2b30852 0x16602c809288ff 0x13dc4ba83d304e1)) (q (w 0xce419d8025000a 0xce61e985a884e3 0x7ec0db8265000a 0x13d427c85ed0a5e) (w 0x32412987c2897f 0xe8c3e142538eea 0x50c0ad85338896 0xef409482530306)))) (q (q (q (w 0x1401382091102 0x9e0fb8129025a 0x4a603882531101 0x1704092895d004e) (w 0x1f041a882710c56 0xf4c0e683410566 0x11fc1a68355000a 0x11c27f8053014a)) (q (w 0xc4409481fa804f 0x6c097829b0b52 0x50a00dc2b30026 0x99414c829b02ee) (w 0x54c0ae85ef0b52 0x94c02382e910e2 0xf4c013801b1102 0x17041cb84c5000a))) (q (q (w 0xacc3e083510c56 0x11c1a683550682 0x2940e6805308fe 0x4f418c401b89fe) (w 0x14cc2ff4027826e 0xc642cf81f70a6a 0x21c40138667015e 0x22041de825305d2)) (q (w 0x227c00482670542 0x18ac13884bf0036 0x73413487c10c6e 0xe5c1c9835506a2) (w 0x11fc023834d0b82 0xd0405281c909fe 0x170441080530566 0xacc2de80530566)))))) (q (q (q (q (q (w 0x10b42e0401b80a6 0x14c159801b004f 0x29639e86848037 0x21ba094c6370af9) (w 0x3243f7412d8796 0x245a09ec5af05c2 0x243c13a41438b5e 0x9c617088ec84a7)) (q (w 0x5dc09b82990671 0x24da188c1830cce 0xc443bc82e10192 0xd341aa839703a6) (w 0xacc2e084290f1a 0x14c26284ff008e 0x6c22c83d50bbe 0x171c24484930673))) (q (q (w 0x1c542a144bf8036 0xb541bf821b0a67 0x181c3f982010ab2 0x1d042f085e5098e) (w 0x1cf4393872d0dea 0x16dc20486e10dca 0x80622c85c70b5e 0x17041c984290699)) (q (w 0x12fc10082b30672 0x171c02980470682 0x117c13843398036 0xe5c0e983110eee) (w 0x10a41a683550726 0xacc01385c10f16 0x14c26284ff008e 0x171c00d85af0bbe)))) (q (q (q (w 0x9a138c3390036 0x151602984bf8566 0x15143e284290871 0x45419c82710926) (w 0x40c3c5427180a6 0xb2c16485a88673 0xb2e24982008593 0x10a416581030f19)) (q (w 0x151419c82b30b82 0x9c400d80530682 0xce620b891c84e3 0x6c1a082010f6d) (w 0xacc01382710936 0x11640a1420180a6 0xacc01382010f8a 0x126c00d85c700a6))) (q (q (w 0xacc2e0420184e2 0x14c1f2820084e3 0x1b7437f80848403 0xb84042c9050192) (w 0x40c0e983110f06 0x11642ef84c509fe 0x74e3e787d9077a 0x50c26485891089)) (q (w 0x74c3cb8143892a 0xef41aa8393072e 0x10a422c87d9069a 0x57c01385c10f9e) (w 0x14c02383410402 0xef40a141d38036 0x1ee400d84590682 0x19603280588287))))) (q (q (q (q (w 0x232100c2c105e9 0x4dc0bc408d8bb2 0xe5c03280090202 0x1e22032c393071a) (w 0x116404241018312 0x1e22042c2db077a 0x2143ba804700ca 0x1ee4023834d0202)) (q (w 0x21600d80530286 0x1bf437f86b30649 0x1d3412283a7099a 0x1efc00d82db08b2) (w 0x50e11f83248203 0x74c31880850201 0x14c41085c0810b 0xf9404280530566))) (q (q (w 0xae42e0408580a6 0x18a42e286888203 0x215437b84890e62 0xef422c83a7099a) (w 0x11c032834c82f3 0x5f407e814080cb 0xe4c1cb808d02fe 0x11c032834d06aa)) (q (w 0x5e43a540658312 0x1e1c47f87b500ca 0x9c3d48855092a 0x1e1c18b87ab0682) (w 0x18c43d88855092a 0x13fc1a088ff0f6a 0x9c3d4801b0a02 0x11fc3d5805302be)))) (q (q (q (w 0x82417c401b810a 0x1c3405583d280cb 0x7ec16182bf0b52 0x13fc12f894d0412) (w 0xd341aa8873039a 0x57c013801b1032 0x6e029804708fe 0x21617b81f705f5)) (q (w 0x158a046c2bb0b79 0x16f207ec6070e2e 0x6e00d80530566 0x16ea029c42d0b75) (w 0x22f43e14141884e 0x406217810082bf 0x1f0c0bcc6330f75 0xc920afc01b02be))) (q (q (w 0xb7c19241d38616 0x4f6231813c85eb 0xbde25283070c15 0xbee15981030541) (w 0x9e4185c59709d5 0x1c9c35187070623 0x105e39c87330d6e 0x118c40a892f0bc9)) (q (w 0x10e62d782e10192 0x20223fc4250b81 0xd1c21844ff844e 0x178623183dc8a8b) (w 0xc622f7c63d0b79 0x141a30ac1f503ee 0xc089464189c2 0x77c4544649800a))))))))) (q (q (q (q (q (q (q (q (w 0x29437041df84be 0x1fd441483dc814b 0x195e027874c8cab 0x179232ec4b30c49) (w 0x16b42e3846312c2 0x9840dd82828d13 0x11c151468b83ee 0xe542aa4691808a)) (q (w 0x1a7627085048d37 0xf84351c92f0bd1 0xf862d583290a36 0x178a28dc7270e0d) (w 0x12943ca46a58a22 0x1c22363c7d70fda 0x18f42e146cf8e3a 0xa1415f80648b87))) (q (q (w 0x73414f4065850e 0x1b6609c82cc8daf 0x140a211c4230c8d 0x88443a46dd8a76) (w 0x1b9601e85068dc3 0xa0a374c59d0c45 0x84400046f98b4a 0x1bf60e782a28423)) (q (w 0xc62383c5b705ed 0xc1c40e4319857e 0xc3e18a830e8e13 0xa7a38ac1b5050d) (w 0xc5431187178452 0x89415147278ba2 0xc64112c25f0fe2 0x6e414343198fe2)))) (q (q (q (w 0x90411f87528373 0x118c2d687088e5f 0x1adc35a470985be 0xa94113817e8d6b) (w 0x22dc20042278626 0x16dc2e384a505ee 0x1cee10182548e63 0xa1411286530631)) (q (w 0x90c3b4474b84be 0x1c9c46342438e8e 0xc5436b472784be 0x10e021829e8ea3) (w 0x1b723aac3130dad 0x3242f046dd8682 0x138428147738b6a 0x19561de86548f53))) (q (q (w 0x170a33ec6b70cf9 0x171c17b45c3885e 0x1f0416f877485ef 0xd3c46b86ba8d6f) (w 0xc1c44546bb865e 0x82c0dd47ed85ee 0xfc27f47ef803a 0x77e15681de807f)) (q (w 0x178227fc2b10b81 0x16dc17b45e18b5a 0x105e2d9841685ef 0x200a1f0c46107c1) (w 0x16b448648038b56 0x1fb62db87ec900b 0x2329c2250ca5 0x1914000464f8c9e))))) (q (q (q (q (w 0x632680008c8b 0x7ca326c68f03e5 0x1b0c1a741f38d26 0x1a4e362834e8d1f) (w 0xd3a361c6c9069d 0x1b341a746c58d96 0x19ee39e867a869f 0x19ca332c71d0cc9)) (q (w 0x1ca434746738dfe 0x191639586448d1f 0x1a4a326c72b0c99 0x1c9434046938e56) (w 0x1afe39286be8d03 0x7ca000c7130001 0x1c4c36141f38e26 0x1b2637986d28d87))) (q (q (w 0x1b12327c6f30c9d 0x1aa433146c58de6 0x19de35486768cc7 0x213a354c70d0549) (w 0x67418846cb8b1e 0x13c60ce84f08623 0x1b360ce886904e9 0x1b4e12e825b1185)) (q (w 0x1bce13982770336 0xa1c0dc80170375 0x21dc38286cc8dff 0x192c35646cd8b66) (w 0x16d416c8463064a 0xc2c13a464b8192 0x1ce4399865b0a36 0x67428685110bc6)))) (q (q (q (w 0x16ac352430b8b5e 0x1c36032829e8d4b 0x14d4389c20f0bf9 0x95e11082568e3b) (w 0x17640dc82f90509 0xc3c15042f98b42 0x7fc1b088608bb3 0x1b120ffc4eb09da)) (q (w 0xa1a24fc4a3093e 0x22392c25f0356 0x1c742fc4729838e 0x1cae36784ea8e3b) (w 0x9d42c8873d8d3e 0x6742d9850d0616 0xc2e18585950a22 0x8ae110822b0121))) (q (q (w 0x1a2c13080210505 0x67c35c832c8d17 0xe8427584e90d1e 0x16442e4845908ba) (w 0x1c6c35285eb0ad2 0x1ab435887050ffe 0x14442d5850d064a 0xefc460432d8482)) (q (w 0x13341d083bf8782 0x16c422d80bf07ba 0x13401687750f6e 0x144c12081dd03ae) (w 0x1dd405f83da8783 0x172635688410f6e 0x17243ba845b0f6d 0x1ab442083c109ce)))))) (q (q (q (q (q (w 0x1acc42486af1192 0x3401583be8783 0x5240e9812307ba 0x1dd42d880bf08b6) (w 0x15a41d083a50f6e 0x1ab442086790782 0x1ac438d86af00ea 0xbbc3de8241064a)) (q (w 0x11643db400d859e 0x1ef42d585110bd6 0x1ab43ff800d0f82 0x361678241064a) (w 0x52635a8675087d 0xf0628983a512cd 0xefa21fc20d0a69 0x227413b45c98096))) (q (q (w 0x21aa33cc8771082 0x204630085fd040e 0x206649b859512a5 0x158a40ec5d10c49) (w 0x8340dd48298a76 0x168414182850042 0xa12422c6010bfa 0x225a345c2610d16)) (q (w 0xe941a7484f891a 0x167c20e48558742 0x123e24784c890bf 0x237a302c6050acd) (w 0x21a62e984b7079a 0x98c1e78109015d 0x1812057c0d1026e 0x19a2084c7010e42)))) (q (q (q (w 0x1722000c0fb0002 0x2fc09183dd009a 0x20cc26440fb88b6 0x1726226848d109e) (w 0x1134302c48d0991 0x20ce22588948cd3 0x472247c44d091d 0xf72076c0b701da)) (q (w 0x1bd4420881b0ff6 0x112c435c4c90dee 0xf0622b83c090df 0xfca302c4510c09) (w 0x17f2438c47b01c2 0xe84266487386e6 0x16c41e0845b01f6 0x21d61d284cc81f7))) (q (q (w 0x482184c3090c15 0x1792078c04b01e2 0x85c30445cb8b96 0x1a3c3684215842a) (w 0xc5c40e42178756 0x1b4611488c68757 0x48a2e5c2d30b95 0xefa43cc04d0186)) (q (w 0xefe1ee83db0652 0x1bbc05b80b308d1 0x2ce4a886c3126a 0x125c265837f0c0d) (w 0x227601280089117 0xb4e16982ff063d 0xf7245ec1cd054d 0x77204fc0b7013e))))) (q (q (q (q (w 0x182a05bc1230892 0x14a442b48cb85fa 0x1a2c0fd42ed85da 0x15241a3839c8d17) (w 0xe7625d807b0762 0xd661ac835d0ff1 0x123c07880ed1181 0x1c3c28f435d90f2)) (q (w 0x3b446143b18d8a 0x19d4169887901e2 0x147e11c82330d6a 0x172c1ac837d10c1) (w 0x1ce426684c9091e 0x8cc28f86df0e02 0x230a1acc4590472 0x3c4076830305ba))) (q (q (w 0xc8c19282d310f2 0x132438086b50cea 0x8e434a40ed88b2 0x73428240f18466) (w 0x150c30642d38a96 0xc8c45581da8a3f 0xc042e7851e8a87 0x147e34988610e22)) (q (w 0xc7a2e5c8c70d15 0x48a345c0750d5e 0x1624306413f827e 0xc8c42c860d8c1e) (w 0x1c3e29d86068c1f 0x126c076c35901d9 0x15c4241837686b3 0x8c1ab80670a1e)))) (q (q (q (w 0x24402850301be 0xeec2d183cf079a 0x6c0e781fb0842 0x194c151830d0162) (w 0x43c1ce896b044a 0x171c22c83590f12 0x1edc3e087c30b62 0x24fc23f86370c62)) (q (w 0xab412f8657098a 0xefc0a486de80cf 0xab412f82850162 0x18020a4c7bd0b62) (w 0x6ec10680b110de 0x97c4ad81df050a 0x19c3de439d855a 0x172c176861480cf))) (q (q (w 0x16fc207896b044a 0x1e2407687c10c6e 0x11fc3db85b10912 0x1ef40e882ad00ce) (w 0x244035877485db 0x7ec435825108b6 0xc340b781750162 0x89432987c305fa)) (q (w 0xbb4087883f12d6 0x122423f87b70b62 0x12412f82ad00ce 0x1322033c7bd0cae) (w 0xab423f417586fa 0x103e318893e85db 0x3ac35780750231 0xbbc18c831f0eea))))))) (q (q (q (q (q (q (w 0x1f0431b839d059e 0x1f0c24d830706b2 0x16c41568789081e 0x1ef40e882ed0f6e) (w 0x1adc05780088233 0x77c49f8637039e 0x1d4357831f059e 0xa8c17e80b10246)) (q (w 0x97c087896b0ca6 0x6ea057c119055a 0x466156895b03be 0xc8a18cc54b0a11) (w 0x19c057413f827e 0x2be2e388ec80cf 0xfcc1fa836d06ad 0x117c16f88a286b3))) (q (q (w 0x103e490831e873b 0x120e24b848d12a1 0x12362a488a10a11 0x125e1e3842507e5) (w 0x322e5c10f107d 0x215a006c7bd0a1a 0x12640a447118c56 0x1c443e0845901da)) (q (w 0x344ad8119041a 0x1340e885cb0f12 0xab412f82410096 0x363de87b70b62) (w 0x1dd40ca82eb1151 0x232442480fb03ae 0x1abc359884100ea 0x6fc19181fb0d5a)))) (q (q (q (w 0x89415182fd061a 0x904286810f12d6 0xd72076c2ad04be 0x1abc35980751092) (w 0xc1c30783230a7a 0x1f0c07687890936 0xbb43db83c1001a 0x1ef43df850d0482)) (q (w 0x76c2248120801b 0xa7c3f881bf01d6 0x249c15140ed84be 0x150c35781bf00ea) (w 0x3b417e80758646 0x904286825f055a 0x19c00687bd0f7e 0x19e315881c801b))) (q (q (w 0xc92076c34b0839 0x210c1ee40fb9056 0x17fa0e8c4c90293 0x206c30441d7841a) (w 0xbae439871083b7 0x462176c5c70c0d 0xa121aec2ad0e4e 0x1ee21e0c0e105ca)) (q (w 0x834454400d801a 0x1744393835d0bf6 0x183a1aec2ad0c56 0x126624d8449860e) (w 0x13322a1c3910aa9 0x70c14f417582ea 0xcac06183da8b97 0x1c9e0af850487b7))))) (q (q (q (q (w 0xce23fcc6030a06 0x4c0394339808a 0xa12039c0970132 0x18e42df409981b2) (w 0x215e31985be9087 0x210a437c63b0bf1 0x14842fc4843885e 0x22863a1860c90e7)) (q (w 0x1b92451c71b0acd 0x10bc42b46e58076 0x22ae2c9840090af 0x230e26488310801) (w 0x23362e388d30e7d 0x233e09880390265 0xcbe03f86b9065d 0x6ee14381b90375))) (q (q (w 0xe1429f85cf10c1 0x206c1fe860d0c16 0x6c427b46b98ffa 0xc3c0b548d18a4a) (w 0x140c00d850491a7 0x1b7636e860c91af 0x132a46dc8f11141 0x18dc2de48df892a)) (q (w 0x239627084f691c7 0x16f2473c7fd0801 0x138427a48fb8c62 0x24362db87f291fb) (w 0x107238bc22d0e2d 0x73c320490f878e 0x25aa48ac6911227 0x1bf2021c25f0086)))) (q (q (q (w 0x164c4734917821a 0x16dc26581590dea 0x22604484c882b3 0x14ec473c4e111ad) (w 0x1094323491d8c0e 0x248600d84208c8f 0xf72487c111121d 0x16a221bc433086e)) (q (w 0xb6c185492389c2 0xfc401183f2924f 0x24de33a811c9253 0xa2c14282631139) (w 0x116c264493987ee 0x1254461493b8926 0x254e1da84de929f 0x8340db495d8c76))) (q (q (w 0x153425e862692c3 0x259e23d85fe8a9b 0x16f24b4c55d0c19 0xe4c20e496d8572) (w 0xdb41fa496f8836 0x18cc2dd43f387e6 0x25de31e85ba92e7 0x9f427b4979884e)) (q (w 0x25f627084f892f7 0x24aa4bfc87704ed 0x18e42dd492b85ba 0x260e31b85ba9303) (w 0x79a4c2c4950991 0xf3420d41cb8396 0x26260e482a2930f 0x258427a498b84ce)))))) (q (q (q (q (q (w 0x26362d1896189f2 0xa1a4c7c1c903cd 0x7024c8c1ad019e 0x82c0db46818d02) (w 0x265615482849327 0x236615481ad11b1 0xc7a4cbc4110545 0x88c2aa499985b6)) (q (w 0x6b413082828447 0x71412481e89337 0x267e21585ba933b 0x13dc27a82091295) (w 0x21742fc859d1343 0x211a4d1c6370a42 0x38414349a589c2 0x8424d3c25f055a))) (q (q (w 0x258a4d4c0bb0196 0xafc0fd496388b2 0x26ae2fe85f9041e 0x26b6010801503c5) (w 0x23b2369c6d304ed 0xa7a4d7c45f05be 0xe40f449b18392 0x1a2e345811c9367)) (q (w 0x4fa4d6c2051359 0x1c9209fc04f047e 0x79a4dac2a901ba 0x1a724dbc1ab002a) (w 0x214c200469d839a 0x26e6027812290a7 0x5aa4ddc1b112e9 0x13f421049bd8a8e)))) (q (q (q (w 0x18cc2de44fd8b52 0x171c2498606937f 0x205622c88149383 0xd320e2c1c50631) (w 0x270e2828319872a 0x26924e2c5470ff1 0xb3c44a49c78682 0x21d622b8874912b)) (q (w 0x13fa4e4c2b10b79 0xf541fd89cb8862 0x273e1598842939b 0x267a4e8c4750bf9) (w 0xfac47e49d38c72 0x11a61ad846893ab 0x243a36cc2650db1 0x9419d490f8696))) (q (q (w 0x10e156804293af 0x1c924dec62d1379 0xad44c847258552 0xae615c80269323) (w 0xbe2278c5b309e1 0x174417542f98ba2 0x19e62da867885d7 0x214a188c5b30621)) (q (w 0x124c0ac48538b6e 0x98e131899082b3 0x2702175c62b05d5 0x115c1a749918b6e) (w 0xdbc19e49c1889a 0x276e32b875e93b3 0x254a4eec1a304f1 0x9442bf49538c6a))))) (q (q (q (q (w 0x21ec13942518a52 0x112c16783dd10f7 0x16fa4efc5f90bf6 0xfb414249e1855a) (w 0xdb44eb4845908a 0x202c3fa49d789ee 0x24bc2f0480b823a 0x16b42ca85990bca)) (q (w 0x24be2e885a88bc3 0x100204cc2b50131 0x15c0e542b581de 0x1a4c37884a680af) (w 0x126c24a87d88397 0x1e342498796894f 0x18442d444a7894e 0x20c641883fe8de3))) (q (q (w 0x22fa4f1c3a70f7d 0x11cc26f48bf8c56 0x1c1418844738766 0x265612f899493cb) (w 0x13ac1b0851510c1 0x1274303436189da 0x1b041a245158b9a 0x127425088608d83)) (q (w 0x163612d858c893b 0xfda4f3c62f0755 0xd6c26449e98b46 0x275c47e49eb8996) (w 0x268c29089d789c2 0x27be183831e93db 0x1d8a037c58f00dd 0x6f24f8c425085a)))) (q (q (q (w 0x10a43b049f38c2a 0x18dc3e549f58f8a 0x18dc4e447cd8f9a 0x160c037891093ef) (w 0x27e6183849b0c16 0x8424fdc84d04e9 0x2e40b081630062 0x58a05cc0c7028e)) (q (w 0x26a409a81610062 0x1bb405c84690176 0xdfc1a7868f0cee 0x19ec26484cb13d6) (w 0xc635988490d56 0x27d205cc0f70801 0xc418f40c793e2 0x213c30585cf13f2))) (q (q (w 0x126c183860d0fe6 0x14244038996826b 0x1e6c15881c90b82 0x125c47387c9033a) (w 0x2124264844b0f72 0x94c058831f0d66 0xc1c306853b00de 0x4d42db85810936)) (q (w 0x58e40382a2828f 0xc1c03781471221 0x51e09a85810936 0x156427488e70f79) (w 0x7bc0f8851f0ab6 0x11641eb837f0062 0x123c26484cb13d6 0x1ab435987051092)))))))) (q (q (q (q (q (q (q (w 0x183429d831f1222 0x4d42c081470b16 0xc6183849b00de 0xc43a286b5063d) (w 0x1fc32f4031860e 0x122c22681d080ff 0xf3c085841a826b 0x7be0ce8278828f)) (q (w 0x7c60f4801703c9 0x4f21bfc0bd0eed 0x142221cc4390b2a 0x9dc3da446991ee) (w 0x123e2f285950b8e 0x202a07cc64501f1 0xaa44ad449781e6 0x1916187862889d3))) (q (q (w 0xd1201ec03d0699 0x47a32fc9510d7e 0x146443046778cea 0x1afe475871e8cf7) (w 0x1962360c2110d81 0x142c32cc2a70682 0x1dde011833a8ddb 0x213e27b894b09e9)) (q (w 0xd322bbc3b50aed 0x206c43348eb884e 0x40c15248678ffa 0x1fc028494b855e) (w 0x1fe18b865c80a3 0x226608788990841 0x9d24a8c26f0649 0x9d24cbc19d0b66)))) (q (q (q (w 0x8e40ee49f184b6 0x90418e41998332 0x3bc07a821093eb 0x27f61ad856893f3) (w 0x27fe18283010d29 0x47a266c44b0999 0x159a500c04b01ea 0x279a1bec38706fa)) (q (w 0xe1417649e78966 0x119a501c4a107fa 0x189a233c6c30dde 0x151c25983170c6a) (w 0x1b0e28e85e28c4f 0x762377c9f91381 0x6fc2834a05806e 0xe0c00786ba940f))) (q (q (w 0x1fd421b8403023e 0xef41ee83df06be 0xe0e16c8272801f 0x6841394437833a) (w 0xb7436146bb85ae 0x1e244f387c28d87 0x364155888693cf 0x28260e785068557)) (q (w 0x232e2e288cb0541 0x15861bd83850ac1 0x282e0cb82d704e5 0x1dd2184c5cf0611) (w 0x27c22e7c7bb08ea 0xc0c4af42d585aa 0xd7c19742ff85fe 0x13ea197c3dd07be))))) (q (q (q (q (w 0xbc50245f78bee 0xcc01581d892bf 0x27f20ecc95f0806 0x264a4afc46706c6) (w 0x10cc4af4993803a 0x9ac2cd437d86fa 0x166e29781b684d7 0xa9204ec09d01f1)) (q (w 0x9042b440f9821a 0x27c638b864492bf 0x27f60d4852509ed 0x28163ac80c50f0d) (w 0x100a506c2db0bd5 0x165413a402f805e 0xb4416b8694941f 0x1d9406287ac9423))) (q (q (w 0x283e50785e49427 0x1ec24f8c5d113e1 0x1d723d8c769018a 0x285626187570192) (w 0x26540dc89f1118d 0xba441749f184be 0x3cc08e462f8c5e 0x116421981cb142f)) (q (w 0x1ac2ba41cb88c2 0x10ce174815d02ae 0x7ea2bac1ad09d1 0x272186c313061a) (w 0x6942744a198196 0x286e0ca84ea89d3 0xd5a50ec8ad0ead 0xcba25ec4b9097a)))) (q (q (q (w 0xe40f140118022 0x230619588c083c7 0x2c405f88870f05 0x288612f8988943f) (w 0x288e4c485a5108d 0x3e2512c5a5053d 0xc3444440f9838e 0x7244a54889918e)) (q (w 0xb9418685ca9297 0x289e08680088b97 0x6e44448a29820e 0x97c392c725132a) (w 0x28ae08380089113 0x1d6412f87250ed5 0x28b629f86088e4b 0xeb631d83ad09bd))) (q (q (w 0x18ee186894103f5 0x158a10ac2150639 0xb8435149418a7e 0x1e1a351c77308c6) (w 0x62c09841018202 0x97c38641318206 0x10bc09881008317 0x1e3c08186528203)) (q (w 0x172a080c1010f5a 0x172e12f82850372 0x1c40a9820503c9 0xa7c18681710fee) (w 0x72408681070012 0x1c60588989030e 0xfec329c9c30a0d 0x14123b9c10d0e1b)))))) (q (q (q (q (q (w 0x89c28385ef0d36 0x72430184890ee6 0x1c60c380710b4a 0x28540c5c1c90315) (w 0x4042ef878900e2 0x1c60588493094a 0x1d942e580bf0ef5 0x40403887ad0f1e)) (q (w 0x1c625284930162 0x1ecc080c6391391 0x221c3ca42278b96 0x22243ef47738f0e) (w 0x1dcc11387ad0fef 0x3e4515896a844f 0x6e4143830d0356 0x1eca143c0b104be))) (q (q (w 0x1c92444ca15139e 0x1e543b789cf017e 0xa1e0588889050e 0xa1c3d687f70f1d) (w 0x124c2528071044e 0xc543e140718162 0xa1417281c3053e 0x26fc3da422784be)) (q (w 0x129c3f04287844e 0xb940e1829f062a 0xc5612f85cb050a 0x1ed43c383171361) (w 0x169414d870c8e4b 0x1fde4b285668e1b 0x3e4392870d1079 0x1eb424a8787062e)))) (q (q (q (w 0xfec14383150f6a 0x1e0c05f876c81f3 0xa1e058874b113e 0x6ac14389f10315) (w 0x62e24480b1129a 0x252a18ac8571429 0x1eb424a8787062e 0x62c3da8a15062a)) (q (w 0x1c6058807101f2 0xa7c17e890d0f81 0xa1444382e50386 0x28aa07cc0b104be) (w 0x1cc403287890086 0x25340d583bd0bbe 0x180c3a580eb04be 0xc5631c893e8317))) (q (q (w 0x1d0c07c818b0f82 0x1d2c07587f511e2 0x62e2db80b10c06 0x242423184590ef5) (w 0x1e0449d87de8e1b 0x1dbc49d878e8e4b 0x1dec05f87648edf 0x1dfc2ae83208f03)) (q (w 0x227c3c0893b11be 0xbf4189860d0ede 0x27dc46381c3053e 0x3e40c5870d0e4a) (w 0x1ad43ff86f50e86 0x1bac37187fd11e2 0x6ac16780eb0fea 0x97c4a682850e96))))) (q (q (q (q (w 0x16dc30180710162 0x8b434d40718f4e 0x288c4c48807054a 0xc3c4d840f98392) (w 0x25340dc81ab050e 0x1e9c058825f044e 0x3cc398407180e2 0xc3417284e88317)) (q (w 0x116c0a442878626 0x7fa0a4c3bd1276 0x8920ffc3890b22 0x253417281ab113e) (w 0x26612f80d90132 0x13a61de87310f11 0xc24306843503fd 0xc840b081650e0e))) (q (q (w 0x1ad433e87050e86 0x1fd437586e311e2 0x1f9436387730caa 0x70c14f82fd09d2) (w 0x65416782e50426 0x221c4a682850b96 0x180c12f83fb11b2 0x78c08941ff8b6e)) (q (w 0x70c14f82870442 0x70e140825f05ca 0x26c20f1c0d107f6 0xef43988789061a) (w 0x84e0d280eb04be 0x173429f853d06c1 0x1c1c184860d0b22 0x1b8c47887050e86)))) (q (q (q (w 0x27dc25287690fea 0x16dc3b587670eb2 0x56404180788503 0xd7c1a784670cc6) (w 0x183421a821d0712 0x46c0b0816507be 0x19d433e88410e86 0x1fd437586e311e2)) (q (w 0x16dc1de84a50caa 0x170431c843080f3 0xa0403c8795127e 0x44c014804305fa) (w 0x15d40ca8213144e 0x34406f81e31152 0xfec1ea80eb03fe 0xa604c814500e2))) (q (q (w 0xa8c0e388ad0e95 0xa612f86030052 0x1f0a038c0d10385 0x289c0898043061e) (w 0xfec03888a9034a 0xa8a038c0df01a2 0x34406f80710e52 0x97c04c8029044e)) (q (w 0x25340d5889e8053 0x18e42a2834c80e3 0xf5449f85c10a12 0x1b8438b89b307f6) (w 0xa7403282bf118e 0x1c44a6825f050a 0x1c612f89b10052 0x1e60508105102d))))))) (q (q (q (q (q (w 0x26c414e89ad0619 0x1e407381df0c92 0xfec1ea80710142 0xa6510802904be) (w 0x19614288c700c9 0x20ba014c0290f4d 0x18e44e840718c56 0x93c01e81e880f3)) (q (w 0x8b434d839503f6 0x16941528807108e 0x16f2041c2a304ca 0x116c46140998c72) (w 0x15c00440d18926 0x18e421889b504c6 0x1f040d6893f0b82 0x16b42d883fb0f7a))) (q (q (w 0x6a44ba40df87aa 0x22d44e383fc81cf 0x1ed4249891d0e82 0x272431c862b0f5a) (w 0x16c406f87b30f5e 0xa42c085830b5a 0x1412014c2b1077a 0x12c41d640df8a96)) (q (w 0x1be44ba81fa8237 0x7ac10f88c71336 0x18fc2de416183ce 0x70e4a484f68353) (w 0x5820e3c6b50e41 0x19dc3754161835a 0x13dc0118948835b 0x18ac44941e389f2)))) (q (q (q (w 0x9840d281fa83d7 0x19ea0ffc2850516 0x16441b042138a2e 0x89e19d88c4843f) (w 0x19c45f822d1355 0x1544174424f8ba2 0x1b4c182821484c3 0x196c13986bb0346)) (q (w 0x19e4356873f0dbe 0x72a10ac5b507be 0x19cc20187f50ac2 0x1a7c35087fd0e36) (w 0x1ce20e5c2770d32 0x16540e54263926e 0x16d41de82630886 0xa449980c505b6))) (q (q (w 0xd3c2a085628397 0x68436989f9046e 0x105c32d871b0346 0x68607a87390e6a) (w 0x4c621781310f11 0x206c09887070f85 0xa416d86a50e5a 0xa0611b89408263)) (q (w 0x1274430834307f9 0x9dc12d82810da6 0x114c0d187c30503 0x20641f084170d76) (w 0x1ff438d81310162 0x1ce439687350cb6 0xef43df85110d4a 0x53c01482db0b6a))))) (q (q (q (q (w 0x53e31e87be8263 0x13fa07cc0eb01f1 0x68e01480c5104e 0xa043b681a104c5) (w 0xf7c35d84530656 0x1c6c0d1880507c2 0x1cd432d87fd10a2 0x1a9439c872d0e66)) (q (w 0x144416d85b5077a 0x3e40e541a18052 0x14440d085c70eda 0x18cc2628131029e) (w 0x16dc3e141318c7a 0x1f0415886330262 0x53e0e480828263 0xf7c441826b0da9))) (q (q (w 0x3ac0a741a18b6a 0x4c609887bc8347 0x1ff4339888f001d 0x194a007c6990d42) (w 0x98e27081cb8392 0x9ae1fd89a5008a 0xac4140c3fb029d 0xa76158814e850f)) (q (w 0x4c41358633050d 0x1f84398878e8263 0x253c2c488ec84d7 0x242447787f48643) (w 0x129c19087970b6e 0xef41fd826b08b2 0xb6c2da86310206 0x1e22135c0eb0052)))) (q (q (q (w 0xd7e22c83bd129e 0x263a190c4950641 0x1ccc28d85111436 0x2402d87910bca) (w 0x16242c583210f26 0x3fc3dd845906be 0x16d41de8103020a 0x3ac15d802905b6)) (q (w 0xa02135c13104d6 0x201a140c26b0576 0x7244c482a50c32 0x9ac14082bb0643) (w 0xa062c3811c84d7 0x4c43dd435f84e6 0xd8449e802886c3 0x1a44004426b84d6))) (q (w 0x16d4064814886c3 0x9ae13587c08713 0x10c41fd810504c5 0x9ac27f83fb07aa) (w 0x1318262 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3172975101312455720964),(6,8412530502476195242009),(7,6267556756440176020243463320813588),(8,56494542827986648748500640597813641222),(13,13356032097),(19,14295695513),(20,761165517469425716),(23,103367511400510438926000135),(24,572010483016966175),(30,117661570228361),(31,113260906135695),(33,12752167047),(40,885524789128048197636),(41,17181614233),(43,828755251175825543),(44,62870046267194771252543621),(48,841875999259555773766445973557),(50,57732997103667068974366868),(51,140204712902846),(54,35062243352584858605109268),(55,1720444882952634419),(56,140204712886460),(57,515044718053547161499015979150),(58,455615735493194809060666581000),(60,1139548159779242141),(63,1153061709118447775),(65,9371909860931122020502),(66,138551150149788),(68,38387896309796550080167998),(70,17181253785),(76,16980385976),(78,1106912743459423043588),(79,102762974726246477106176019),(81,1153038616421261446),(82,2810153),(87,38388006981253793082736700),(89,2515249074903823188992562502352900),(91,31433842382078812268691464),(92,103367511432038389123375111),(99,119302783664152),(104,314472436869225431587012976662),(111,132506319184038),(113,117110136283270),(115,1139536614974136489),(118,972895731106103431),(120,222105241526313),(124,1144046259096854551),(125,25568968752),(126,2576168112700828914875934930878512),(128,16980385961),(132,1069618581506773910340428619824),(140,1026924081281597608),(141,76473450434699699634307231),(148,1139543212849496240),(150,9335025395925070807187),(152,77682781830444431222431829),(154,35062427847049946270941204),(157,9408830389920510238877),(158,562996686222671901),(159,279245718563225617),(160,17181712599),(161,175925887311889),(163,122060287959187),(164,38387674854286575228133396),(165,1769653),(166,1008923978503749784),(167,1144031965445693590),(172,4685909891720205819926),(175,13356032126),(176,9335083926778918805640),(177,130854233096342),(181,1153061709319880894),(186,193520556802127),(187,5152286701149998147341654684778638),(188,17249067104),(197,4686035992509906411545),(204,10920940921525658525704),(208,166077403279976489968780406870388116987924),(209,1144031965445693463),(212,1144052859925168312),(214,1544748417559986184),(220,828761849185280148),(221,68915560935102388437680260),(225,8449626715836214706308),(226,132504440135849),(227,3023169),(229,124259176620166),(232,35062427860563493932122132),(233,270242367599198228),(235,9335178522162772680869),(236,6937316980619277223369842771656711),(237,15237582629114894729278),(239,12617949317),(240,14495940632),(241,1031448573710205077),(245,140204712566953),(247,93091568209844249846685716),(248,828759099802173573),(249,220455974060076),(255,6936804533563708219540),(256,1135011022027194523),(264,224851335888900),(265,37783101318059662709833774),(266,172883715516346882217988079591034697449478),(267,4132476041012858945552),(271,484582529728890884961661559786497275969572),(273,1144046262788145329),(274,101167217893526),(275,76171182104325592301797508),(277,7047444454062500708488),(289,8855121781692070961176),(295,1153061709319749852),(296,9445872508950126370961),(297,4279923881266418958372),(299,1080968925809049744),(304,1148557009240957085),(310,1139511872942620820),(312,1769625),(313,1387141674136010772),(317,17249050750),(320,169876224393236),(323,139649319354455),(334,139652339409046),(341,139100368904345),(346,103367511432038389123325971),(348,14295670937),(354,1031448573777313925),(356,124258908332187),(357,38388006895679902000398389),(361,16175087791),(362,11363757363134139375652),(370,103915996954781),(372,139100905914525),(373,140204712763580),(374,14093884498194169970782),(378,175930249445405),(379,1720444885033213983),(380,9408969982265559056532),(381,104465551319193),(383,217707530518559),(388,14093884494344268242975),(389,4612194980714644938793),(390,12819202207),(391,17114325164),(392,881506399244266231986032812052),(394,16980385973),(396,131406002446470),(397,11843025890646184722440),(400,1157565304316174486),(406,4612194980717128024105),(407,6896306497556963958530267794161668),(412,14966907031),(415,11363577184513824161817),(423,224306412503116),(428,8043753310768959438996),(430,1148557008502694056),(431,2213847999418284032020),(432,896317492863058052),(437,7748447747163028619411),(446,7464233777429549249599166499651612),(447,7822122094977765023765),(449,1387137824704405524),(452,4685909891720541544477),(453,279249566853939220),(462,4612235521360111583261),(465,4685909894469455069254),(469,1153061709319749791),(472,33853944789827131569438764),(479,6896306497859453681393641875095556),(480,7859141737249454276765),(493,12544240884268098854917),(497,27917778992),(498,1761433),(505,972894631594926228),(511,1540282755446259734),(514,12618009843414641926169),(516,12618144956902162473030),(519,4612235521360849780796),(521,3481897),(529,1013431976379195542),(537,626464157218668824716580651153),(539,11363649242107258052628),(540,562997787881807901),(543,1080994217999302821),(545,14020088513050675347509),(548,572017632124207135),(564,1071965575448985769),(569,77380144799411770892746909),(575,14430150840),(576,1067457028019355804),(577,1783495277937418316),(578,137454121820307),(582,132505044041814),(583,7708078297225265491758512651862036),(584,4612235519711582265385),(587,35666780058377316955529236),(588,572017632325533727),(591,1824010081726464031),(595,1144031963700273247),(606,140202699489439),(607,1745049),(609,810733700538114069),(614,193528878342224),(626,945824577910340334819348168748),(632,107598382910851808959569961),(638,75566682269498885455364246),(639,1769641),(650,14093884494345342246999),(653,3449189),(655,7748194939218307931000001173766188),(665,4132570614954423861292),(673,1144046262788169902),(678,9445881516149314142367),(688,13577312604388730724423),(699,9445818464107209957521),(707,2531609),(710,93091568137790504703533081),(717,76473302878739515617616004),(737,132506252148889),(740,4686004472810677379134),(743,139103052759068),(748,1148519071996018838),(752,37782326446705681365180436),(759,16175079608),(760,79172421296209),(763,76473007717346079250292900),(770,1585336894333083677),(774,1720444884026638398),(775,572017632124321840),(777,544750442628953971534915158044),(778,139650795937950),(784,851279296895164548),(787,140203907621023),(791,9408979012007419560093),(797,67101803230256677629698198),(800,15369552038),(801,14020088509750529458227),(802,1148555359906676908),(803,122060220833942),(804,963857191877664901),(805,562996686222655517),(806,216057927548972),(807,222652312633348),(808,10367606130769331109908),(809,124259176595590),(810,292188911588520833979833827348),(811,79167588868105),(812,103370500236973927715029079),(813,3547445),(814,9445881521098324426911),(815,405366852517683206),(818,3481873),(819,67101249760377172994998414),(820,1585336894333083733),(823,3579091736498750930966),(825,3514649),(826,3547417),(828,15384967400829514850324),(830,3547423),(832,218256145440774),(836,38388006841633956014825492),(837,279256163923705876),(838,3547433),(839,213861052039244),(840,109413756452999),(841,216060075294796),(842,222105241501740),(843,224854020571180),(845,1144046262788087982),(846,15973785775),(849,309521886338974375509729124381),(852,104465954078870),(858,3547457),(859,16912711741),(860,562167574041427563273830372117571873259564),(861,1387164214124453908),(863,1661881595122647120),(864,351319804805693444),(865,14020088513050675290157),(866,222657145061452),(868,3318097),(869,7748667831708851914846762539794462),(870,126034354072493372836585513),(871,3481957),(872,1139542110049312935),(875,104465954128047),(876,9224227824150619873437),(878,14094330355655180345406),(882,15167725703),(884,1153061708313157822),(886,846822926296251281580489424983),(887,240188478356786131135161884676),(888,9482775003198496850098),(889,6247269378149671555080555692457990),(894,101167016362119),(895,68915560935102388437680265),(898,3416421),(899,1720444884831887391),(900,4686035992510107738141),(903,14094388902452215595102),(904,140204713017532),(905,9445872513899875238061),(906,8449437547608159715461),(907,131403989008559),(909,3481969),(910,77380587633869427754893516),(913,17114833112),(915,130857051938942),(917,128452648465125391567962148),(919,131951059410985),(920,4686035992509906411542),(925,1080961229026295973),(926,93393799696301145501483044),(933,1144015472569794708),(936,140200082030767),(938,101167016566943),(955,116561924366485),(960,8264843990133075779605),(980,15973785798),(984,8855247886883912065045),(998,1157541660789178452),(1014,572025877991653407),(1015,125355601207437),(1016,104465954152598),(1017,14093884498194169839678),(1018,12618104422856248696854),(1019,13023910283276955811888),(1020,17114710242),(1021,1720444882952806462),(1022,3383639),(1023,3416445),(1024,13023964333070359429180),(1025,4612235513113774637133),(1026,37783433354950489835978772),(1027,15973376166),(1028,544759509646406076895413289100),(1029,35666780058377316552851476),(1030,10367601645863683375126),(1031,1540282755446104086),(1032,9445872497403912134830),(1033,1153061709319864540),(1034,102763306875732796166021140),(1036,4612100396326377136148),(1037,3383679),(1038,1153061709319749822),(1039,93091568025196665124397081),(1040,14563876948),(1041,14563311640),(1042,14563876960),(1043,14563409944),(1044,13577880060690827116592),(1045,3121473),(1046,38387527343386029132972095),(1048,1589822351347335190),(1049,1153060605445120093),(1050,210562987049040),(1051,1008925072243523680),(1052,3121461),(1053,1148519071190605974),(1055,1148519071995912342),(1056,3416405),(1057,139103321915545),(1058,42540427879313281804546336867707404456),(1059,15168225449),(1060,3514721),(1061,176478126587984),(1062,2629941),(1063,8707894651362471149736),(1064,3449173),(1065,115465033918161135642271766),(1066,1837530776884428881),(1068,3137857),(1069,1148557008301686972),(1070,9445872508951536042172),(1071,1130522268155822230),(1072,3320765255823988736044),(1073,846777897163399315),(1074,1515544),(1075,124826276879681623429791806),(1076,1139531116677685405),(1077,314471832406347153318309511188),(1078,21476401200),(1079,9335178533710866424028),(1080,9335025395928627847325),(1081,9445872513900143747292),(1082,1585329197751640141),(1083,3416373),(1084,1261054627659587589),(1085,1535760461839237140),(1086,12581201904967103053844),(1087,25692699239112873404039188),(1088,14563876950),(1090,15973531817),(1091,1139511872942481556),(1093,115465402853049208513765455),(1094,20737130544),(1095,3514709),(1096,17114833080),(1098,1153060607592603709),(1099,14093884494344268505150),(1100,8191322751510926114975),(1101,139103053660317),(1102,108312969494662),(1103,10268893316),(1104,1927610466885681214),(1105,15680241429891131244592),(1106,37783433305389451108974621),(1107,4169419057209629024276),(1108,12617949348),(1109,12618126954048994861078),(1110,99516339626118),(1111,175929444237353),(1112,1017933926403367090),(1113,11363716812595618291732),(1114,3449175),(1115,3137879),(1116,175925417607197),(1117,175930383663135),(1118,104465551450262),(1119,140204713033950),(1120,250091091902885959773685170182),(1121,35666890770370808653692950),(1122,9298240002969432588484),(1123,139100905971886),(1124,3449129),(1125,945862056898414890334326538334),(1126,14130777986341454708796),(1127,7969822190145161560199),(1128,1085493419445756077),(1129,1153061709319880876),(1130,76171182104325592368906373),(1131,15973761121),(1133,1544804498559189054),(1134,12618144956902162448454),(1135,1585320400987488287),(1136,1139536614974398628),(1137,16980517048),(1138,15839568036),(1139,15973785697),(1140,137454121795771),(1141,1013429226996031622),(1142,37783433390982036238073916),(1144,3514711),(1145,1139511872942481555),(1146,89464680070535919931039782),(1147,102266125492391),(1148,226505905651804),(1149,17114734776),(1150,15839568068),(1151,4686035998007800537158),(1152,1585335794821480533),(1153,1139534965237235890),(1154,12544222866021097578525),(1155,1153044664272191640),(1156,14020097521899197399100),(1157,17181630677),(1158,14093884498192559169598),(1159,118761685950599),(1160,4279923881266418958356),(1161,15369552007),(1162,125906430869639),(1163,101167016435847),(1164,1153054011731607725),(1165,175929444253737),(1167,140204578291884),(1168,8191322758106854899809),(1169,137454323122354),(1170,563017030878797872),(1171,563012082606710825),(1172,990910679573217413),(1173,14020088513050675388461),(1174,1585329197751713809),(1175,1148557008368713906),(1176,75868175800576053846638739),(1178,218254266122244),(1180,544758000333941088814342766726),(1181,12987079838376353505309),(1183,2097333),(1184,111225861386506744799559727),(1185,131956697178221),(1186,10920981453922841731110),(1187,1017933926738911410),(1190,12148048020),(1191,35666890761360860283920406),(1192,1441181021038223381),(1193,77077913344508114605703313),(1194,153941761531924),(1195,1368104),(1196,563003285439946777),(1197,103366442524836),(1198,76473450434700800018350225),(1199,13577312604388730732585),(1200,8449626707038980866180),(1201,126035128903314407644758076),(1203,9335178530960543547549),(1204,115457101755150248786247729),(1206,17181352089),(1207,972895731106570390),(1208,85767611424789),(1209,17114603736),(1210,1139536614974136484),(1211,16175079640),(1212,16175079639),(1213,8707894651363075236021),(1214,15369535652),(1215,15385107008019447037972),(1216,16980386008),(1217,16980517080),(1218,1585320401323089951),(1219,999919528296767638),(1220,101167016517782),(1221,101166412382355),(1222,8449559153044570308740),(1223,101166412497032),(1224,14093884498193632993367),(1225,98967322140813),(1226,103366241099924),(1227,11363649245956354228265),(1228,175930249560117),(1230,1085468677011480712),(1231,17181712597),(1232,8707894651363075195048),(1233,9335137994716076212392),(1234,15369552041),(1235,117110136406173),(1236,1842018980395655174),(1239,4612235521360111845405),(1242,99517144965253),(1243,6789217063577542893701),(1244,1261030437329993745),(1245,1139536614974202029),(1246,140204713058494),(1247,17114603704),(1248,1837521980522930254),(1250,17114734818),(1252,2097321),(1253,1008923978503626904),(1254,1008899235464798293),(1255,16980385945),(1257,16980386005),(1258,1062975420973654229),(1259,129757741818068),(1260,130307430326404),(1261,83572547723273),(1262,93091568209844249846513669),(1263,42540427933788382351613961306892435476),(1264,17181638837),(1265,131947905556497),(1266,1032535084037082625523725967380),(1267,139103321440286),(1268,1022438075987951764),(1269,193520556818509),(1270,9335137994715539341480),(1271,175930383761439),(1273,76775202121113060097900676),(1274,1441214007326769193),(1275,16980517033),(1277,11843332145867213127716),(1278,1085493419445690537),(1279,222109872152620),(1280,10330568516986596392967),(1281,945889557857643590370040889423),(1282,6641539518845151330325),(1283,15168225319),(1284,15168225415),(1285,1387137825308483604),(1286,14020088509751603462197),(1287,940927521757207821935511511076),(1288,222105442885678),(1289,8264952076524132671509),(1290,810733705034899477),(1291,1261055726500126740),(1292,25691629156803867679301638),(1294,6678405983748827086872),(1295,628950011304280844876661334037),(1298,124807321944230),(1300,10671546500),(1302,115457101795695841719599151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1465376,get4 s1465376 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1465376 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac40988321050d 0x3e00782768263 0x1902131c53d10c1 0xac4190426b808a) (w 0xeb61d9833a850f 0x27221d9c313054d 0x122440741318262 0xe0410e851e87c3)) (q (w 0x19f43a181650c1a 0x1fd41ad86eb11e2 0x124c1de8159129e 0x5962db83070b92) (w 0x230210ec2450645 0x91c0fd43818652 0x212c10e4247849a 0x2154265421d874e))) (q (q (w 0x16540d08214882f 0x68612e83810b2e 0x19b4371802f023d 0x193c4ff402f81ea) (w 0xf7419586ee823f 0x15a210ac3bd07be 0x14fc3074381846e 0x277437784c8886b)) (q (w 0x1b7c420865b0dee 0x85606285b5042a 0xb4427383810d29 0x9dc19f83df0c9e) (w 0x210438d86bb13ba 0x1c0437b86fb0cb6 0xef410a83a10996 0x3d407780c50b6a)))) (q (q (q (w 0xc416b8164842b 0xe0623a862e82cb 0x119e2db84a5092d 0x14f41d088350c0d) (w 0x4d410a85950342 0x202c07a85b5077a 0x68606285b70926 0x169413280df03f5)) (q (w 0x9ca10ac30d054e 0x21dc42086790022 0x40c0a740118b6a 0x68a24bc3fb029f) (w 0x4c431582b107f6 0x127631c87ba8347 0x53c3b644e78262 0x18ac15883fb094e))) (q (q (w 0x4540a644e98926 0x18e41ea82b109d2 0x13a609884e707f6 0xfec3b4814f0f25) (w 0x4c43158496829f 0x18e41fd83d5029a 0x5940a7414d8262 0x18dc31587690576)) (q (w 0xa601484e70262 0xc1c0ac89691175 0x53c0a68788829f 0x1ad447887430052) (w 0x13a42db87f50dd6 0x5320b2c2bb09ce 0x53c0b287590562 0x1bac35a84e70052))))) (q (q (q (q (w 0x13a43fa88f10e86 0x8dc24c40298b6e 0xb4432786950a7e 0x3de01880f705ae) (w 0x1e22014c1a30051 0x1fdc496414d8206 0xa720a7c3a7048a 0xa43e141658206)) (q (w 0x197a014c1310c56 0x27320d1c4cb0742 0xa408a81310c72 0x209c2dd40299392) (w 0xe9e17485fc8263 0xf7224bc70f11ad 0x143c27844e790fa 0x13a622583d70c02))) (q (q (w 0x13c61c9838d09bd 0x174431183991039 0x151622588108a83 0x14bc4ba889d09e9) (w 0xe64333863b026e 0x40c27085530736 0xd341148640826f 0x1a6a09bc1370aaa)) (q (w 0x73c48982a50626 0x1fd209bc103026e 0x1b3c18841ad835a 0xc4e36f86db0cb6) (w 0x125e2ce85c5092d 0x19a402583a10165 0x48446184cb10ea 0x1bac33a80c3077a)))) (q (q (q (w 0x16dc3fa87fd0dea 0x16742fe40b38926 0x157624987dc8aa7 0x5da195c32b0d81) (w 0x158432f4177845e 0x14fc29e821e8ad3 0x87e184860d0c16 0xc2627a859b09f1)) (q (w 0xc422bac5510a09 0x210438283dd1066 0x24a188c5b510ee 0x5dc283407b80f6) (w 0x994147880703f6 0x14d629a85fe82ef 0x15d22c0c58704e5 0x21ea2bac1fb11ee))) (q (q (w 0x112c2e783dd05b2 0x162629481fa8b0f 0x16742ea82d30c02 0x13142c3859b8bfa) (w 0xf5408a80c50862 0x21943d383bd07f6 0x1e9c2de85bb033a 0x8142bc45cb8b62)) (q (w 0x151c46985798a52 0x12b625683568b9b 0x195c075818d02f6 0x21bc091811d0a4e) (w 0x15240fd85d50582 0x4341a6417b8a96 0x73408d8509042a 0x12b2160c2e9030e)))))) (q (q (q (q (q (w 0x149c0c6895d0236 0x1754091886f0cae 0xc340bd82c105e6 0xed44ed81228237) (w 0x46c29482050afe 0x119c35087890ce6 0x1314062858704e6 0xf5415984310ebe)) (q (w 0x16ec2de83bd07f6 0x1f0c16787a70b6a 0x1ef40ce85cb0b9a 0xd4360411b8f4e) (w 0x46e31b811a82f7 0x7ea0c6c06f04f1 0x3140e842c18db2 0x216403742f38b6a))) (q (q (w 0x12b6101857e876b 0x14841ea89d71345 0x12b427b411b8236 0x80c27b44ad909e) (w 0x46c3cc4587909e 0x16ec15984308237 0xfec1ea85cb8b7a 0x188e50586f28b9b)) (q (w 0x1fac3f3850d0625 0x22fc2a783568c5f 0x1c443e1463b8c5e 0x1eea31dc63b0a1e) (w 0xff4244863b0926 0x198e36a87fd077a 0xd5c27783790655 0x674273859704ba)))) (q (q (q (w 0x16d41ee86db0d9e 0x1c4428787bd0657 0x122432a80350f86 0xef41ee86630c76) (w 0x157432a44ef8b6a 0xcac18980350a1a 0xcae2da83bd07ba 0x15761de849303a1)) (q (w 0x15743ee8a071289 0xcac28785fb0b3a 0xef41ee86df0d1a 0x13bc3de83410b6a) (w 0x16d41de83dd0cc6 0x13be48d87be8657 0x1fd231dc827106d 0x1aac3fe83fd02f6))) (q (q (w 0xbf445f848909de 0xef43e185410a9e 0xb4028465586f2 0x1002028c94503ba) (w 0xdc01a88f5014a 0x124c12083a30d82 0x1ef43df87bb006f 0x2ec1ab83790caa)) (q (w 0x1f8a1bcc3bd0196 0x196c139819d115e 0xcac36f82cf0d6a 0x16d41de837907ba) (w 0xde62da855c8657 0x112c238847d0655 0x143c31743a38236 0x234a238c60105d6))))) (q (q (q (q (w 0x6743f3847d84c2 0x157616782f104e6 0x17f423885d30655 0xf7436f865b0aba) (w 0x1f72195c5b5077a 0xf7418983790a1a 0x9ca238c5b5077a 0x1ef40ce8471112a)) (q (w 0xf7436f865b0656 0x20a2195c5b5077a 0x143418888d70e32 0x17443f587e10482) (w 0x18042fe850f0b3a 0x157645387ea88e3 0x18be16788a70f7d 0x198e3de83bd08e2))) (q (q (w 0x2372333c30d1179 0x1b8c38c81d90ad2 0x1efc28683110d0e 0x6741de8457089a) (w 0xbf437645698a1e 0xdf430581bf0a76 0x1c6439f89450ac6 0x143418886870dc6)) (q (w 0x17142b487dd0482 0x17f4287859d0b42 0xdf62ef83bd0c02 0xdf22b4c8a70fb9) (w 0x44356437d8c5e 0xdf43de462f864a 0x51408d832b0cc6 0x171407e432b8746)))) (q (q (q (w 0x3f630085fd0a1e 0x13040b9816f02a9 0xdd4130816b117e 0x17f42fc871d06a6) (w 0xfec32a87c30ba2 0x1ff40ec416b8162 0x1c2c38189a90d1a 0x14f401b84e91382)) (q (w 0x32c1de849301fa 0x1434120819d0176 0x14f435f856681fb 0x143412080370742) (w 0x28643fa40378926 0x1b3434386e303b2 0xb3c018803707ae 0x5ac3dd849301fa))) (q (q (w 0x1ef43df819d0a1a 0x2ec06580c5077a 0x3f608d83a30656 0x1ef20b5c2930a11) (w 0x16d422584e7033a 0x5ce2a888d282df 0x986178847d0fd5 0x143c2fc85d10ab9)) (q (w 0x1b3c130850d09d6 0x11c413c82cf0d3e 0x11f2130c5b5033a 0x1f9c2e885fd05e2) (w 0x163c1de816f04c2 0x1420b7c5b70b16 0x87427786af1192 0x150445f82fd0912))))))) (q (q (q (q (q (q (w 0x31405d80cb0a9e 0x146286819d0482 0xb3c287873d04e9 0x14444d85fd0bf2) (w 0x1f0c0ce850d0ba2 0x1efc31d85b50f7a 0x162c2db816f018a 0x46c2ef80fd0b1e)) (q (w 0x1c44287831280a3 0xb643bf87830a1a 0x196c0ce8273059e 0x90445c40fd8dbe) (w 0x1ad407e87e30efa 0x24143bf40fd8dbe 0xb3c453416f8fba 0xf74225847104c3))) (q (q (w 0xef407e816f0b6a 0x1f6c482877c82df 0x5be1de80fd02de 0x1b7c3bd865b0705) (w 0x16d41de83dd06f2 0x116c16c85688657 0x674195844b06fa 0x46c0b787bd0b6e)) (q (w 0x3243ba416f80a2 0x5ca028c05102de 0x1f0c42d838105e2 0x1b241d4416f88ea) (w 0xd6c027853d0d06 0x7742b181c107ba 0xc4c4a0895f128a 0x143c3438719005e)))) (q (q (q (w 0x16d41de86010622 0x67428682410b6e 0x273c3af404f84c2 0x1efc3de804f04c3) (w 0x46c0b78475098a 0xb64453404f80a2 0x1efc3de877502df 0x982027c11b009e)) (q (w 0x1e64028804f018a 0x1554035807a809f 0x1460c2854303f6 0x5da03dc30d0d51) (w 0x5de03d830d0b4a 0x1efc3de850d0341 0x53c18282628343 0x1ae4355414f843a))) (q (q (w 0xc445d830705ae 0x201a130c4930b6e 0x73c02a82a300a2 0x57406b80cd0012) (w 0x1ec0fa81f700d6 0x1d3415981830206 0xb440a7875f0f12 0x18ac45382cf05ae)) (q (w 0x115c22682610896 0x904249850d06f2 0x1ef41de81a10f7e 0x14631c827b0f76) (w 0x15607e80610fc1 0x1dea030c3890ee9 0x1843ee87db02de 0x46c1de805100aa))))) (q (q (q (q (w 0x146027862b0c72 0x100429e88a30dcd 0x26a450c89c110aa 0x124c2db80c5077a) (w 0x1b8c0ec4055889a 0x22d40ec40618d0e 0x1ae3a287410d1a 0x1ac303853f04c5)) (q (w 0x13b416b82d10b22 0x15403087050d9a 0xf5c22b844d04c2 0x14340ce8241077a) (w 0xdc24985b50b6e 0x16dc05d80cb077a 0x9ec3de87bf093a 0x1e64027811b00a2))) (q (q (w 0x13e26285cc806f 0xc3c13b83e100cd 0x17f42fc82cf0a5e 0x1b443b87fd0896) (w 0x285c079866d0cd6 0x1eec3e189e70ba2 0x13c09885b5077a 0x3bc3174051806e)) (q (w 0x1561de81d301ea 0x17fc297830d0581 0x14613d805080c3 0x19e062804f0261) (w 0x47a028c27b00a2 0x1ad4120832310f2 0x12c0d6406b8cea 0x138418440cd81ea)))) (q (q (q (w 0xf7c19783270016 0xc1431186a1111e 0x2e00886ad063a 0x3e12e80ef001d) (w 0xebc07589db0359 0x12c403e84df02fe 0x14bc1ab81fb061a 0x18042e985d50a5a)) (q (w 0x1dd42e7818700f2 0x1eec08a82cf05b2 0x16d41de800a8023 0x3a005c24109c6) (w 0x334008800b0b6a 0x138c23387890b6e 0xe441c685028017 0x16742e9852d06ae))) (q (q (w 0x61c03c84df0c02 0xb3c16c87750b9e 0x2c24480550f76 0x119c3df87890482) (w 0x13c098804f09c6 0x1e6408d803700a2 0x10044ff88da8017 0x16dc1de8a190c9e)) (q (w 0x124c06280bb0196 0x237405281d4801f 0x4601a80330056 0x2a007c499001d) (w 0x68c46e400b80ce 0xb5c03586eb0e02 0x202c02a845701de 0xef417980cd026a)))))) (q (q (q (q (q (w 0x90424985b70b6a 0x13e34b84168067 0x14ec09b84990f11 0x8743a6818f11ce) (w 0x904249860307f6 0x239a02ac2b30f7e 0xc1c3c48183026e 0x180c1fd82b300aa)) (q (w 0xcc3af83890eea 0x1eec3cc84e30f7e 0x14fc00740338c72 0x2ec065864f1422) (w 0x14ec450400f85ae 0x4420088e711e2 0x16dc1de826f001e 0x272007c2410926))) (q (q (w 0x1ff446e87f5006a 0x3c018831d0d56 0x32c06285b7077a 0x13e2007c2410926) (w 0xec0048019002e 0x4bc15285a504ce 0x1e24081818305f6 0xacc00782fd060e)) (q (w 0x31405887750ebe 0xcc3df87990192 0x14400586390f76 0x2e3d3811b006e) (w 0xc22007c1cd0765 0xf5448340118676 0x7ec13282fa8067 0x8dc5084035861a)))) (q (q (q (w 0xee07b8158806f 0xbfa028c5510d39 0xb5c01683030d02 0xc94191894503ba) (w 0x67412086b50d1a 0x5dc33340558a1a 0x1ae1da891080cf 0x1e6056844507a5)) (q (w 0xb3203ec06b0639 0x27613288e900f2 0x145202bc2af00ad 0x16d42c640a58b6e) (w 0x35e2d78442815b 0x258a07bc5af1419 0x118c2f040fd8b5a 0x47e2d786a28237))) (q (q (w 0x232a097c3c30269 0x16c41df41318b42 0x4de2da89de826b 0x27620a7c5b70d71) (w 0xfdc27989390006 0xa142d085ff0b4e 0xbbc070828b08f6 0x186174806082b3)) (q (w 0xab40b7c8910f85 0xdec36041778016 0x212443c84090996 0x1d043a18675116a) (w 0x4620c7c4930e8a 0x744473844b03ae 0x4c4305853b0b06 0x231c4ad818f0c1a))))) (q (q (q (q (w 0x3bc11287f105fa 0xef4066880b01d6 0x33624982ad0b6e 0x10c151810d0c29) (w 0x221c08c8a1d039e 0x16c40a4875705de 0x97c15686030ece 0x1dd42d881488233)) (q (w 0x46415581318f7a 0x23a405380088233 0x1b440fd81df0baa 0x1a6c489864104da) (w 0x138447389bb0e2e 0x97c30180cd0232 0x24fa066c2ad11c6 0x2c0bb80cd093a))) (q (q (w 0xac40b740cd8f32 0x16220a4c0cd0233 0xba42fe86010baa 0x202c4fb80f882df) (w 0x1eec2db86030926 0xd1207cc2b10202 0x1d0445a88dd0172 0x156c349860d0d7a)) (q (w 0x53c37a88df0742 0xb5c09781d108ae 0x5943c48031060e 0x27dc3af87bf0052) (w 0x16dc30183bd07f6 0x1e9c24985b501f2 0x52406681010f76 0xf5408a89ca8173)))) (q (q (q (w 0x58207cc10107f6 0x227c098874b0256 0x1d7c4da84ff0556 0x40407c87bb0f86) (w 0x33405c82b703d6 0x3362d082a68173 0x63207cc53d0d81 0x1ab43a2812b90ee)) (q (w 0xc1c120832300aa 0x206c095412f833a 0xc7a095c6ab0d5a 0x2cc3b8406b80d6) (w 0x177c50f80bf0efe 0x342059c0b1110e 0x2cc3b687570b6e 0x1e040588887077a))) (q (q (w 0x18dc443874b01d6 0x10c405889e1055a 0x2e41ea83fb0016 0x1bd449d87748167) (w 0x1f0c2db84010ffa 0xaac1de83fb094e 0x2c43a5810301d6 0x2c05fc7bb0566)) (q (w 0xca059c0b30172 0x25b405983fb0c56 0xce059862b0016 0x2ce270854f0ff1) (w 0x1d7a068c7550c91 0xc54019413192e2 0xce4e4800b8016 0xa7c0f48265048d)))))))) (q (q (q (q (q (q (q (w 0x53e4e6800a8293 0x5860a786390065 0x2c0b0827b0119 0x157c1d28260811b) (w 0x1e24183803b0b92 0x1eec3df802902ca 0x58400583bd07f6 0x180c05c80cb0176)) (q (w 0xcc31b808d0b6e 0x58415d88430f4e 0x7ac05f40298016 0x53c01480b90016) (w 0x2c01482b70132 0xa646381fe8017 0xc3c29485790bf5 0x174431689bd0a8e))) (q (q (w 0xee27089a08067 0xc1c25286dd07f9 0x2661bd865e811b 0x14ec15382fd0c19) (w 0x3ac28385090b4a 0x206c46e84010682 0x11a205cc4930ffa 0x7e42a5899d007a)) (q (w 0x27ac10b84ca807b 0x19cc424888b1372 0x9e434c86a11036 0x9cc05c8698817f) (w 0x166c0b782cf039a 0x2620a7c5b708f6 0x23744f584cb0c0a 0x21dc3fe8849005e)))) (q (q (q (w 0xb6413986990d42 0x124c2db814f0eea 0x2fa017c00b0f6e 0xbc2cc85930786) (w 0x1e643de819d0b66 0x124c2db85570f4e 0x181c445882c805f 0x1c043a289eb0ff6)) (q (w 0xbc3e140998b26 0x1eea017c6370066 0x2c05fc7b7133e 0xbe3af802f0c6e) (w 0xc8a0a7c80d0239 0xa0413c412b8256 0x13920b0c25d01de 0x9e42ca81659116))) (q (q (w 0x21dc40d87011416 0x16cc336866b0cea 0x27fc0954177833a 0x16cc16882d701e2) (w 0x3c41f1418d833a 0x1ac139830110ee 0x2804026864f031a 0x124c2db81770246)) (q (w 0x5de2d9819d02c2 0x634025804d0c9d 0x143412088a7016e 0x16cc0ce816102ee) (w 0x223450541778926 0x193c18289ff1422 0x12c24981610256 0x10d434a418d809a))))) (q (q (q (q (w 0x3bc0a7418f93fe 0xb4403e40ef878a 0x65c32789ff031e 0x904025804d031a) (w 0x1f62db849301de 0xdc16882d7031d 0x63643b89e4829f 0x183c35580f910cd)) (q (w 0x3e624985b70646 0x1dd20bbc1770f79 0xb3c16c85fd08f6 0x172c3de88a7031f) (w 0x18ac2e884c507f6 0x1e640bb87c30f7e 0x2fa0bbc02f0f4e 0x2c05fc7bb0c72))) (q (q (w 0xb40e0417782ee 0x9e42ac86ca805b 0x21dc0c6881b0212 0x143434386850d1a) (w 0x772084c19d0b66 0x19fc0848945005a 0xc140f9864d0d4e 0x4bc16882d70256)) (q (w 0x6742d9850d114e 0x19fc01641098482 0x124c084402d8c9a 0x424038876c8213) (w 0xb3c16c875708f6 0x1c60058761114e 0x1d8403889d30ec9 0x86401640718016)))) (q (q (q (w 0x1da2016c2d105ae 0x1d743ad876700e2 0x282a017c02f02ee 0x181c4ff87450cb6) (w 0x3bc30785830c9e 0x9042db849300fa 0x13a038c04d0096 0x206c3808a0b014a)) (q (w 0x19b4335867510ee 0x183c0918301060a 0x10c2027c49300e2 0x260c29089a313aa) (w 0x13e120804e80e3 0x9cc25e819511c1 0x1ab43c488770756 0x63c0e9832501e6))) (q (q (w 0x13c3e185d10c56 0x1c43df82410f6e 0xfec26288e70a76 0x2c05f84e10016) (w 0x11dc1ab402f805e 0xbc3cc404f88da 0x4b2017c75f0f4e 0x841fc407181a6)) (q (w 0x204a03ec337058a 0x1b02069c5d10e26 0xdc19140ef870a 0x13ea01bc9ff063e) (w 0x20a084c52d0662 0x20e0e482b1050e 0x4b6075812b9392 0x124c08c412f87f6)))))) (q (q (q (q (q (w 0x47433a87010992 0x211a08cc44b025e 0x6f2097c1cb008a 0x5de0f281f1041a) (w 0xbf40bb82310715 0x169427085ff053e 0x20c075812f0b3a 0x27240e483fb0562)) (q (w 0x7ea08cc02f0232 0xa7c15f81778442 0x79409782050b4a 0x27240e482b10106) (w 0x4641678273032a 0x20a08cc02f07f6 0x19cc4e483fb12aa 0x2fc01781190d42))) (q (q (w 0x27fa05fc7a70016 0x201c32c4119847a 0x181c17e853b0a12 0x124c05c85930ff6) (w 0x263a05cc81b0ffa 0x2414a830d034e 0xc920c7c10d020e 0x284208cc31f0232)) (q (w 0x193c01b811903da 0x1c1c25288aa806f 0xbf4512850a832f 0x214c3fd83410a76) (w 0x1ff440d840107fe 0x2fc41184fe8343 0x7ba017c00b005e 0x68e32d80bf8b66)))) (q (q (q (w 0x6820d6c47b074d 0xcc41ab41a181d6 0x72e0e6816e8383 0x2d4060804b006d) (w 0x16dc0e480b883a7 0x30407a803683ab 0x1141524037816a 0x766178821483af)) (q (w 0xffc429804b01dd 0x7543bd40ef8242 0xa7c00c818e83d7 0x43432985a513d2) (w 0xac40e4878f1452 0xfec0cb89c90106 0x206c3fe89d30b6e 0x2c41fd812d03aa))) (q (q (w 0x263c32489f28107 0x1384024829f031e 0x4ac09781210b4a 0x180c1fd82b10392) (w 0x20c335812b01d6 0x23e2041c02f07f6 0x11ec3bd81eb0926 0x2f44e980830896)) (q (w 0x8c44364083805e 0x1243a781e90292 0x19ac37a8121125a 0x2e407584930d56) (w 0x72409587cd0f8e 0x20c4e482b10202 0x16dc00585df07f6 0x1acc4a881dc8107))))) (q (q (q (q (w 0x48433886730826 0x4b64e987ba8203 0x4020a4c42b0f75 0x1acc04c81d30482) (w 0x30407786730cea 0x10041e1881b016a 0x2663fe84930b6e 0x3be3df850d0f79)) (q (w 0x14ec47387990132 0x206c3fe849310a6 0x1ef446481988133 0x1844ff86af01de) (w 0x1e2401b864f08f6 0x125c0e6877501f2 0x30405e82410172 0x16dc249881b016a))) (q (q (w 0x1efc08b80f501e6 0x1e62030c0990f32 0x1aac09087bf03a6 0x19a04cc0610cd6) (w 0x1d4c0c2843303ea 0x278c01b877f0f26 0x3cc26484cb0896 0x1aac37a809901d6)) (q (w 0x180c05883fb00c2 0xbc24984c5017a 0x1dd201bc12d0106 0x2e424b81cd035a) (w 0x124c05e85b71036 0x152c125857c80c3 0x1e643ba865702de 0x132c090844b073e)))) (q (q (q (w 0x19e24980bd0992 0x1e242cd81cb03b1 0x112c07580f30eea 0x19ac37a84c900ce) (w 0x124c01b863700c2 0x20c01780bd025a 0x18600587b6806f 0x6b201bc7a7006e)) (q (w 0x174423d80d302e6 0xde01b87c280cf 0x19c041c0bd0ee9 0x18401780370c56) (w 0x1d22017c75f0f4e 0x262a01bc241048a 0x1202033c2af01fe 0xa9c2fe85f904ca))) (q (q (w 0x185412b4099819a 0x34e13382a68173 0x3d623683c907e1 0x1004407858504ed) (w 0x19b433588770ffa 0xf242d440f9823a 0x4742c786508203 0x166446e40f981f2)) (q (w 0x4b62c08122822f 0x13d20b9c2d9017a 0x174c439419787d6 0x23f42a483eb0382) (w 0x6664c1852111ce 0x25ea0b9c19d02e5 0x238c42e89a30b3a 0x7720d6c52110e6))))))) (q (q (q (q (q (q (w 0xcea0e9c72f13b6 0xc8a0ecc30906a2 0x21820f5c3050466 0x21520f6c2350476) (w 0x7be26584c908a2 0xedc1b4836509e9 0x4ee1e4813a83e7 0xa220fcc3c50569)) (q (w 0xba10bc5ff087e 0x86631b8053127e 0x876017835d0f85 0xb64192884d132d) (w 0x876029821c8443 0x892029c053005d 0x1aac46381cd0342 0x97c42282cf064a))) (q (q (w 0x1efc12084930b6e 0x14c15685bf0f32 0x14e3dd8219043a 0x1c2c3a28897043d) (w 0x734071826c8343 0xab412f8043053e 0xdbc10b40e3805e 0xfe42cf85a712ce)) (q (w 0x56417785b910e2 0x38a0acc47b01c2 0x8440f740e385fa 0x1acc3fe884903f2) (w 0xc8c026804b0d56 0x16dc249824100ea 0x1d7c3e187bf01de 0x97c15687990eea)))) (q (q (q (w 0x18ac017815901c6 0x233c00c800880eb 0x1540d040e38266 0x38c0c18789060e) (w 0x36c03883f90566 0x16cc0ce842d08f6 0x124c2db80ef0f7a 0x1563df862b0f86)) (q (w 0x206c17d82fd00dd 0xc9412c87890d56 0x1dd416c82210062 0x1efc249824100aa) (w 0x1ef43cc87a70f86 0x18ac3dd80750572 0x14e4e9821900a6 0x15615882870b79))) (q (q (w 0x201c15286190b79 0x1d616d840e80df 0x1ea206dc4271301 0xc1c03a40e38a92) (w 0x4ce120849880eb 0x158a0acc6370331 0xd320ccc5110a1a 0xa8c2a484110d22)) (q (w 0x17a20d0c5050a0e 0x32423182771072 0x15920f7c2e10b5e 0xa5c28241c7838e) (w 0x7c402e81e883f3 0x13dc105884e8423 0x179c2c185ea8417 0x4ee237813a842f))))) (q (q (q (q (w 0x866088810b0011 0x474091802b0269 0x169c1f9412387b6 0x87616c8030826b) (w 0x58a10fc82104e1 0x7d40e686a9045a 0x89616d80308443 0x22119c2b1131d)) (q (w 0x7240f3805700b6 0x15ea02bc067055e 0xb6c18e405b8a72 0x8d617e899883cf) (w 0x2da11bc5910e55 0x25cc34d423b8482 0xd3211ec6410a0a 0x109c20c424589e2))) (q (q (w 0x92e315890a848f 0x141c28182290aa9 0x95e21283f48453 0xf7440282370db5) (w 0x52e215814a846f 0x178a080c5d70201 0x84e34b821305c6 0xb7c10b882b115d)) (q (w 0x1ffc321899684c3 0x1ffc507426390ee 0x6740b0426d90ee 0xb6c09640b5816a) (w 0x6dc10688fc825b 0x9be29184f482c3 0x261a0c1c18302b9 0xb6c1294279896e)))) (q (q (q (w 0x8412b42538b5e 0x23f212bc3c7004a 0xe6420c427b86e6 0xe6420f42818a06) (w 0x2a40a94287872a 0x8040ae428b8142 0x12a44c3420182aa 0x16542cc811e852b)) (q (w 0x138439387a8823f 0x2be24980ae8557 0x1fb2157c22f0101 0x1384073423f847e) (w 0xad621d892281cf 0x1044110869b02c5 0x39600180e48573 0x2de0cf80c3016d))) (q (q (w 0x108a061c46304c1 0x2004263419f821e 0x235a15dc5ad08b2 0x1e416442c18dd2) (w 0x1414023824485a3 0x1082023c4e10f52 0xe6c15742d7821e 0x169c14d8420855f)) (q (w 0x99c08582a285c7 0x39600380e485df 0x196c06488b31209 0xbc637b88410e02) (w 0xcea179c22d0aa9 0x1b1217dc01f06e2 0x179425089ff06c6 0x29417686090bc6)))))) (q (q (q (q (q (w 0x1a6432d881b0e72 0x5da052c5c70b6e 0x25320bbc2bf040a 0x6ac0e482a9136e) (w 0x1d8c05e87788357 0xe3402d42058f56 0x9240e2803d06a2 0x11fc46b85a50782)) (q (w 0x43c4c4403d856e 0xccc034837680b7 0x13dc10788a880d3 0xf4445841c58362) (w 0xa1414b836a8493 0x8b415342a984be 0x141a15bc1cd0d3a 0xf3c00384e10632))) (q (q (w 0xafc149828485ff 0x70c27c430184be 0x138404e87f104fa 0xf3c1e5859f000a) (w 0xbfc28240ab8156 0x138405380ab0602 0xe54085834c8157 0x1c2838505054e)) (q (w 0x97c05585a9058e 0x9fc0f141c389c2 0xaa406a80a10fe2 0xb2416182c70386) (w 0x97c27080ab0b52 0x7340e281fa8157 0xbca06ac0ab09c2 0x9fc30e84f70a4a)))) (q (q (q (w 0xa9c15185a903f6 0x97c05080a7056e 0x141428383950156 0xa220e1c4e101aa) (w 0x7160d884f7041e 0x83e3e882f70f1d 0x7140fd82ad0e2d 0x2ac06a85050386)) (q (w 0x1c52055c25f09c2 0x1dd206ac1b503c6 0x70e3e187890e12 0x13840d881e30389) (w 0xab4348427d84be 0x97c27081cf0a0e 0x13d42b5893e84ff 0x2ac13f80088547))) (q (q (w 0x9fc15680d484ff 0xd5a06ac25f09c2 0x16a41e481c104de 0xd3402282a7058e) (w 0x23440fd825f0a02 0x152406a84e105a6 0xaa6162800884ff 0x73c154889d0545)) (q (w 0x2ac270827f0a0e 0x6d4154427f81aa 0x14140e782a38012 0xaa606a80ab09c2) (w 0x13e2162c1b50011 0x16a40d881c507d2 0xa9c34d861d061e 0x73c2838045056e))))) (q (q (q (q (w 0x2ac12f84e10546 0xaa413f82a901aa 0x138405582a281ab 0x7161a58a088363) (w 0xd5c17385490a6d 0x227419a828909ee 0x8e27080090046 0x251c01182c509f1)) (q (w 0x140c0e6827d03f6 0x6c4055825f0a0e 0x8e27080d5038a 0x73406f85f30a6d) (w 0x251c1e681fb0b52 0x78c19a828906ae 0x240da84f909ee 0x6c4055825f04fa))) (q (q (w 0x8c1a384e1038a 0xf34481402381aa 0x17741aa85548157 0x1e2417b87c281ab) (w 0x17fa06fc7c10f72 0x4041ab41b188ee 0x41437e41018a9e 0x44608886fc836b)) (q (w 0x97c0dc85d90e95 0x1e6c005879c83c7 0xdb431085f684fb 0x187c30c824f0bf6) (w 0x6c2127c52d0ba2 0xd2c1e981090c42 0xc3c073824f0a16 0x8c270892f054e)))) (q (q (q (w 0x39e29685d1039e 0x15d2084c52d11c9 0x42417586210412 0x39c132802309c2) (w 0x39e0e7826b06ae 0x4262d4861d054d 0x32609e80c90235 0x1de208dc9130011)) (q (w 0x1f143d587d7027a 0xef443f87a6827b 0x65409e87b7142a 0x13dc1058809064e) (w 0x14c426984cf09ea 0xa3432e81fb0c4a 0x42412c85a104ca 0xf4c07485bd00a2))) (q (q (w 0x10ac31989c90ff2 0xd5c0e7802309c2 0x46c022834b01ce 0x5844be40e78012) (w 0x4ac09ec1c101d3 0xd2c01180e70862 0x39e004811b008a 0x73c159806f0d21)) (q (w 0x46c073806f808a 0x1bc004411b8012 0x3a601180e882c3 0x1e9c43f80c50ebd) (w 0x1f420d8c7b7077a 0x1eac3b187d712b2 0x9640ca81b10f8a 0x25cc31586f109ee))))))))) (q (q (q (q (q (q (q (q (w 0xf4c27085bb0ff2 0x3a41b783270046 0x241a5811b06ae 0x11e407240e982c2) (w 0x3962d3813507e2 0xa9c187853111f9 0x8c07481c101ca 0x11408d8357039e)) (q (w 0x11409581610012 0x23f2072c0090696 0x254a074c37506e2 0x86c176411b8322) (w 0x21ec1ef4135921a 0x4e609c817c82c3 0xa020bec4af033d 0xb84064419f868e))) (q (q (w 0x6c6270823c8193 0x98a10dc5af04d9 0x16d40b0423d8b56 0x1d62d7807482c3) (w 0x8da05bc04d016d 0x16dc04642378b5a 0x804104815c811b 0x21644f7415d9326)) (q (w 0x1c02f424f85ee 0xb8440f405f800a 0xacc2e142638b5e 0x4c41de806c84d7) (w 0x4c63af814508c6 0x3c40318077010d 0x1a5c3a689db0336 0x282c13980ad0cc2)))) (q (q (q (w 0x1994347834f0236 0x1224251849f10ee 0x19c4225846108a6 0x47403680f90cda) (w 0xab43d380c505b6 0x1e643c488fb01e6 0x2c3e085ad077a 0xd5a031c145022a)) (q (w 0xc5c23985d70a9a 0x18c259818700fe 0x4c2031c7c30c6a 0x2c3e085ad01e6) (w 0x189c3c4406d822a 0x1f0c031877500da 0x9944fe81fa80c7 0xd34114406d8b4a))) (q (q (w 0x1fe0e481a080ef 0x21e31885470581 0x12dc16b40ad862e 0x124c09a40f1879a) (w 0x84c4ff8a2c81f3 0x1ab440d87ff1256 0x1b141a781190d56 0x115423282df0b8e)) (q (w 0xc1c24d80888233 0x1b0c501851e8113 0x1ffc3fe881b03d6 0x1c0437b86f50d6a) (w 0x46e2db85c70b56 0xdec44588b711b9 0x47624984cb0b6e 0xb7411c80fb0d85))))) (q (q (q (q (w 0x216407c40fb8b56 0x261207cc5b703d6 0x2692098c4951062 0x23a202ac0550822) (w 0x18a209ac1fb123e 0x22920a2c4210a02 0x175c312419b8b8e 0x7ae19e83f68343)) (q (w 0xe1c4308a2d0761 0x22109c7f30c12 0x33c004423981da 0x15bc2c340cf8376) (w 0x9fe25a898684db 0xdfa091c1750245 0xd7c0bac7a70986 0xcc429b428184d2))) (q (q (w 0xa26270897d09ee 0xa3606b883904e5 0x1242144c1b70511 0x20ac06b42a38b8e) (w 0x941d641e783ce 0x71e0e383248553 0x196c45a811704e9 0x16bc4c887450e82)) (q (w 0x5660ac89ec822f 0xb4c158806d00fd 0x75c489406d89c2 0x94c44e82fd039e) (w 0x8c3d3825904ce 0xfac309407f832a 0x2a4253878b135e 0x2a608580a1020e)))) (q (q (q (w 0x94c355858f03b5 0x2a415082fd1332 0x89403f89150012 0x940ca87c30b8e) (w 0x13d427b803b0416 0x271429d856b0b72 0x138446b806d0b5e 0x1fe01187a712b2)) (q (w 0xfbc1f389310909 0x894054833b06ae 0x9444e83650b8e 0x15fc01d820b0f86) (w 0x16bc2a489c509ee 0x8c036826d0f4e 0xd5a054c4e111ae 0x251c218410b8492))) (q (q (w 0x42c004833706ae 0x2a4292852303f6 0x235c2a482d3098a 0x1e9c4ac811509c2) (w 0x45c3bc40a98046 0x82c0ca87c302b6 0xe7428784f70076 0x248c2e28447081e)) (q (w 0xfbc1f583e70382 0xa9c218834105fa 0x73c0e28913008a 0x271429d84c50152) (w 0x1b416d85af0a92 0x1e9c08a84e111ae 0x1f12054c07f0046 0x1cb41e4881b1322)))))) (q (q (q (q (q (w 0x251c2ed80d70b52 0x1f0c1ab81fb0b8e 0x23f4137850f0a4a 0xb4c4e2853b0152) (w 0x256427088d70a92 0x1e32054c0230f4e 0x66c0488779030a 0x1b940208117044a)) (q (w 0x1f0c1b283b9038a 0x15fc105889d032a 0x14941a084f509ee 0x99414781fb0c82) (w 0x16f4054825904ce 0x271429d84c500fe 0x9b416d854905a6 0x1e9c27088d700da))) (q (q (w 0xfbc0ae40418046 0x112c0c284f509ee 0x35c2f287470a1e 0x1ad43ff87570286) (w 0x1d643a2873f135e 0x171c11289910926 0x16bc216875b0eda 0x1d8203fc7a705b6)) (q (w 0x31c03f8091843e 0x1e5c0c187828153 0x1cfc1b689851322 0x9407e833b0dee) (w 0x13dc01d820b064e 0xacc2de856b09ea 0x13844e288d70a76 0x206405880c907aa)))) (q (q (q (w 0x8c3d382db08b2 0x1db446689908077 0x271446b853b0076 0x1e9c16d85af09c2) (w 0x1d7a01dc4590046 0xec44087c10082 0x14ec03680410152 0x1f0427089c511ae)) (q (w 0xdec1d8403b8046 0x1ffc42485e30996 0x1cfc3a1844f08ba 0x26442498117015e) (w 0x1772020c5c70b5e 0xf3c491841b0882 0x71410c889d04ce 0x7f43e180410f72))) (q (q (w 0x213c0ca802503ee 0x16ec2b584f509ee 0x1f0416d803b09fe 0x1e9c2718557138a) (w 0x138446b853b0046 0x10619b87b68077 0x2a60a384850f89 0x2be27081c50f71)) (q (w 0x1f446a833704f5 0x3f63db80c789c2 0x185c05480af0012 0x18fc27088d70c22) (w 0x2564262803b0b76 0x3f2054c0230f4e 0x8c3d389590076 0x42e4ac87b681fb))))) (q (q (q (q (w 0x1dd20a3c0230f4e 0x101413187890276 0x1aac35687fd10ee 0x1efc3cc82db115e) (w 0x39415382590277 0x73c48980450682 0x3f40a384850012 0x8c3d384ff0152)) (q (w 0x138446b86110c32 0xec2dd863f0166 0x31c00440a9898a 0x1f0207ec4e1090a) (w 0x2a6138875f0152 0x51e05483d51045 0x10c4159806f0351 0xec2628913028e))) (q (q (w 0x186431f406f8152 0xacc07f85bd0542 0x99c27088d7098a 0x175c059813c81ff) (w 0x1d8c242807f027b 0x1bc00480ff0862 0x235c29d84c50046 0x1be054803b09c2)) (q (w 0x1f0203fc12f0255 0x1be270807f00de 0x1384242813d01a9 0x8c14481f703ea) (w 0x12e42dc81a081ff 0x1f02095c3171076 0xd4c08082590276 0x2bc1a0869b01ce)))) (q (q (q (w 0x3fc00489130692 0x454218828903ea 0x8c3d3807f00de 0xec27088d7098a) (w 0x14dc427406f8152 0x42430d8920815f 0x16a411383510aaa 0x2413383cf056e)) (q (w 0x1bc21281c50432 0x2a401d84e111ae 0x39e2dc862480df 0x169c20584070542) (w 0x14409a891f061e 0x25643e540ff89c2 0x171c3e741018fd2 0xdc3e08959124a))) (q (q (w 0x8bc04a875f0202 0x109407f85550446 0x3a405488d70852 0x1384262835103e6) (w 0x23f4298850f0076 0xcd44be81af002e 0x40601187a700de 0x2494192859513f5)) (q (w 0xdc3e085af05b6 0x25f40d781950a1e 0xcd447e80230f4e 0xc6c0a1410980de) (w 0x1d4c16d89db0e5e 0x65408487e90f46 0x8c3d3897d035e 0x4d41e9842d037e))))))) (q (q (q (q (q (q (w 0xcd447e85310452 0xd441a68507039a 0xd4c01d84e10006 0x2a403780050202) (w 0x5b4073883e8213 0x26c04a803f02ce 0xc3c39d85a70212 0x8a40e68135123e)) (q (w 0x5c080834d0a0e 0x23f44be8531035e 0xd44074833503e6 0x2a401d84c509c2) (w 0x51201fc06f0006 0x59c218812b079a 0x12e404d85d70312 0x7cc1ab8555062e))) (q (q (w 0x235c262839b055e 0xeda04dc00309c2 0x26c04a40e78722 0x131427088d701ce) (w 0x1f044ac80408137 0x138401f88c50ebe 0x8c3d3806f0076 0xf641de87b88083)) (q (w 0x116407b873310a2 0x10a43e0821f0b5e 0x227427b850f0082 0x1e9c01f88c5064e) (w 0x2a401d84e10046 0xee0378003000a 0xae201fc0510269 0x13fc4d2807f00aa)))) (q (q (q (w 0x10627082b10392 0x159202ac5010571 0xc8c358871b0be2 0x102c01b86a905fa) (w 0x954037c9230136 0x13dc4ba850f0bda 0x14ec44e8019003e 0x10c40e285bd11ae)) (q (w 0x4400284c50b82 0x138401d80410046 0x5c39d806e8153 0x143c29785ed1326) (w 0xb8c05488fd12fa 0x7341a883990022 0x10c402a85070452 0x14ec26285c10b7a))) (q (q (w 0x10401d84e111ae 0x13342fe40558046 0x1c7c42481c7059e 0x26c01b85f10aca) (w 0x264c00b873b006f 0x14ec47e897d0a1e 0x104011801111ae 0xda00bc4e10076)) (q (w 0x13dc4ba850f04aa 0x5c44e8019003e 0x442dc859f079e 0xd4414383990842) (w 0x141c11481cd052e 0x10401d88d70a76 0x13840e280550046 0x21a421e80988023))))) (q (q (q (q (w 0x4cc3c440178302 0x5c00fc7990f86 0x7a00bc5b9081a 0x2ac148801704f2) (w 0x8bc427852d06ae 0x140434d82f303ea 0x235c29d8011068e 0x8c020803b09c2)) (q (w 0x824388401180aa 0x1c8c07f89750a5e 0xbc27087b90022 0xa1a008c0230076) (w 0x443df4017852e 0x15540d981d88023 0x40c03d822112ea 0x1f6412084990f1a))) (q (q (w 0x10413e800b0faa 0x9c4214821f1122 0x14ec01180110566 0x4601d84e111ae) (w 0x17d4242807d0011 0x15540fa884f0bda 0x242c0e283c7033e 0x13840118041084a)) (q (w 0xde01787b8803f 0x7a02ac0230076 0x4425f80550496 0x4601d84e111ae) (w 0xec00889f702b1 0x27dc4f640118046 0xf3c491401f8046 0x13840e2889d04ce)))) (q (q (q (w 0x15603684fe8077 0x255a036c2970839 0xc03b406f93b6 0x231410681b706a2) (w 0x1de27088fd12fa 0x178a03ec4270f75 0x2662e382731072 0x1f2c3f587b105b6)) (q (w 0x26204dc7a70b5e 0x1f0c04cc2db018a 0x1f04054c5af0f6e 0xa8c3b640e78f4e) (w 0x95c3e0809b01ce 0x25f40ca820d036e 0xf943d388fd0a1e 0x2643d2409b8046))) (q (q (w 0x16bc04d875b0f36 0x143c3d383e50f82 0x8340db8257032a 0x2664be802311fa) (w 0xa9a04dc0db0f75 0xc3c0af85a7082a 0x2643018051026a 0x25f410684e10136)) (q (w 0xa5c20f409991fa 0x3fc2dd85c10c2e 0x26e27085030a0e 0x8a403e80170b81) (w 0x26428385030136 0x138447e897d041a 0x1a6c0fa80ae802f 0x10541ab86f10156)))))) (q (q (q (q (q (w 0xa4414b8641068e 0x8c27085bb0b82 0xcd403e85c103f2 0x26600b84e10432) (w 0x26e05582950c7d 0x1772055c33506ad 0x16a442781f7093a 0x2419d83cf06de)) (q (w 0xa3c04d81c10156 0x8c0e285bb0b82 0x1fe42828099002e 0x1f42708503068e) (w 0x217c308869a8137 0x13dc427803b03ea 0xee2dd802309c2 0x1f8424484490f1d))) (q (q (w 0xd5c13f898704f2 0x36e3cf87dd0482 0x2bc11481f50d35 0xdbc06d863912e6) (w 0x1f42dd82870076 0x5c04c809b0a76 0x5e008802309c2 0x2494356859512fd)) (q (w 0xb6c2d78241115e 0xf4c00282268077 0xd5403ec0fd0b52 0x155406a8913051e) (w 0x7d40fb869b0362 0x17042708639015e 0x18fa04cc5bb0046 0x26204dc7d1005e)))) (q (q (q (w 0x5d4096409986de 0x3f411340db8f4e 0x155406a891306a2 0x940fa81f70d36) (w 0x18e404c84f7109e 0x9c42dd84e10136 0x165406b40998046 0x1cdc27b82770a1e)) (q (w 0x1b7c44781950cb6 0x3141de83df02c2 0x26204dc2db0b5e 0x1da04cc5bb02f2) (w 0x31c1a983d3007e 0x6dc00284e1118a 0x25f401188fd041a 0xbc31c87d0807f))) (q (q (w 0x90c3f68758818f 0x93c3c540e78eb6 0xb6c073809b01ef 0x7dc2ee807c81cf) (w 0xd341a88355015e 0x140c3fc81cf051e 0x31c01f80990a0a 0x138413885bb0b82)) (q (w 0x5fc073403f8046 0xa6c14c85bd09ba 0x81c2d48095051e 0x7dc1e984f70bba) (w 0x2bc00280250032 0xe4c193833b05f6 0xd441aa838d072e 0x1e9c21588eb00ee))))) (q (q (q (q (w 0x73c15585030046 0x177200cc4e10a0a 0xf9c057892303ee 0x28c03b835106aa) (w 0x16f4147843109c2 0x8c01f80190c7e 0x138428281cf0a06 0x961ca88ea8033)) (q (w 0x1edc0bf88090385 0xa642de84dd09ae 0xf4c491828f0536 0x1ddc0fb800501aa) (w 0xe641cd80af044e 0x8a40e6835106aa 0x1dc17d84e10a0e 0x2ba03ec42b0046))) (q (q (w 0x1a6c0fa884f06de 0x8c270807700fa 0x213c287892480ef 0x1e9c270869b03ea) (w 0x171c3ee879f0482 0x16a203ec7c10fc2 0x26c06a87c707ce 0x2314057832703ee)) (q (w 0x8a40e6828f06a2 0x18fc2de807d0a0e 0x138400c80770eca 0x8c3d387c1007e) (w 0x89c1a980e48033 0x2cc01280070006 0x1e21584e10ff2 0x1eda012c4ab0341)))) (q (q (q (w 0xc9c41387a70136 0x189448f853109ea 0x1d5a03bc6330856 0x36a03ec0910872) (w 0x13dc0ca807d00de 0x2634049815506de 0xf4c002805f014e 0x12cc2d4808100f2)) (q (w 0x1344267861b09a6 0x941ab80e900ee 0x141c489828f0526 0x10ac4df8633000e) (w 0x2cc3fc80510f76 0x5c01f84e10032 0x8c3d380110f82 0xfc41280170f72))) (q (q (w 0x1f42003c011002e 0xdc217821f0016 0x8c00b803f000e 0x65c00f40078022) (w 0x18dc2908983035a 0xd4107401789c2 0x206c1398a130852 0x35c39c872d0cb6)) (q (w 0x1f843e382db0b8e 0x3143e740198f4e 0x1ff440d808d0eda 0x16542cc80d70e5a) (w 0xb6c2d7827504e6 0x1a6440d80de803f 0x171c03a401f803e 0xa3200fc01f0fb2)))))))) (q (q (q (q (q (q (w 0x1e2c50280258b8e 0x1e9c16d801f0f2e 0xd5c1cb80e2803f 0x27201ac46b0272) (w 0x214243803f8bb6 0x138426c84cf006a 0x285401240358046 0x963d382db0f06)) (q (w 0x7ba028c1870401 0x1edc3d38025023e 0x144042809d0b8a 0x109c00f830d006a) (w 0x840fd8019085e 0x143c29281951326 0x23f44be896104de 0x138416989c50046))) (q (q (w 0x660a480170f82 0x7e27b82a90959 0x135426d856d008d 0xfa010c63d084e) (w 0xe6428383570526 0x137c0238245010a 0xc01184e10402 0x1f1407b87ce804b)) (q (w 0x19e439f80de806b 0x8fc3a3403f818a 0x1d6c3b1876d0eb2 0x61c0c88035007e) (w 0xd63d382cf010a 0x15242be82311249 0x1e9c2e285db0156 0x23ac320403f8046)))) (q (q (q (w 0xb341e9829306aa 0x9401a803f1246 0x10bc1938017138a 0x1ddc28782fb0bde) (w 0xcec001800504ca 0x7ec16880210a46 0x8c31e801f0a4a 0xe270842705a6)) (q (w 0x54a010c5db0569 0xf4c24388e90586 0xb4400184d90042 0x1ddc19d8265000a) (w 0x7c292852303f6 0x8c213863d05f6 0x1eec00b84e105a6 0x5c3e081490032))) (q (q (w 0xc4bb87ba8007 0x102001c011000e 0x1fa001c00300aa 0x162d288470822) (w 0xac41908619053e 0x1e4e484ff0392 0xac414f80050549 0xe2a002c4ff0392)) (q (w 0x1e2a008c0eb018a 0x1d7c00887cf0932 0x7c43d382310f76 0x91c44c82190356) (w 0x13fc0e483e5084a 0xbcc1cc853b05fa 0x211c2d289890b46 0x1c002822d0d36))))) (q (q (q (q (w 0xdc31f40118562 0xfb41018534802f 0x18fc00b80290506 0xef40c540178862) (w 0x209c3dc87890f86 0x1edc1418203061a 0x18e43e0842b098a 0x16940088177002e)) (q (w 0xd4434d88470b3a 0x14003822d05e6 0xc4e482b109fe 0x2414581c28033) (w 0x6f411980390116 0x5dc32480b90c2a 0x1f0427f84dd000a 0x1d5a00fc9c90c72))) (q (q (w 0x2854345876d0d12 0x63c004801502ae 0x7c086810702e2 0x262407582fd077a) (w 0x140bb82b10b4a 0xb6c27f84d709ba 0x272431c87c10f4e 0x7e27f842b0f6e)) (q (w 0x1f6428885c703cd 0x1417e801f0faa 0x272431c87c10462 0x6400fc7bd0f4e) (w 0x27241588177002e 0x1674179835109fe 0x8b434d88470b4a 0x440018007000a)))) (q (q (q (w 0x6f415f81fe8023 0x41c050861503f6 0x7940f480390012 0x26240e4801103e2) (w 0x8b434d88470b4a 0xac40018007000a 0x2e400e80588023 0x49c08281e90012)) (q (w 0x15c0338103024a 0x211c2d289890022 0xbcc34d85430736 0x7241588007045a) (w 0x2e2003c00509fe 0xd840f4801d0126 0x19c0818125024e 0xe2a008c1c900ae))) (q (q (w 0x18fc0178763040a 0x1417e8017803e 0x22c14589c90462 0x26540de8233011e) (w 0x44c05c86150142 0x140bb80eb0c92 0x6e40a980168033 0xc341b080150026)) (q (w 0x41c0b88169031e 0x272411881770032 0xe5c00880eb05fa 0x114208834d071a) (w 0x4e15884ff000a 0x1ee43e183bd0e61 0x7ac00ac7890f6e 0x25c47981510f82)))))) (q (q (w 0x18fa00bc2b100e6 0x5c26e819311e6 0x28430a81bd050a 0x7941088009020e) (w 0xac4008801303e2 0x168c00289c90392 0xe5c1c6835101d6 0x11427f8411069a)) (w 0x23 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3172975101312455720964),(1,229),(2,1556649),(3,16108085417),(5,16979255381),(6,8412530502476195242009),(7,97868280225942),(8,628946083918887781539559841943),(10,9371909876323546275862),(13,13356032097),(19,14295695513),(22,283760315186077705),(23,139100301754455),(24,572010483016966175),(25,17114833137),(27,139102583685272),(29,4612194984562465775636),(30,41875570517267705379729359903497887841),(33,12752167047),(39,139103053717710),(41,1139536064345866327),(43,11342741657),(45,968375086901174431),(48,16980279383),(49,72846082423288589544235033),(50,57732997103667068974366868),(51,11342651539),(52,71334740884036637108084869),(53,38387674840762030773149716),(54,7969961829224420941991),(56,1139529467276009619),(61,101166613782678),(65,85765463941141),(67,140203907334241),(68,4686022498754461663263),(72,14227767320),(79,102762974726246477106176019),(82,765085332285346270827097063468),(84,76774611528025536050003993),(86,140203907080289),(90,35062575402969442786942995),(91,31435797935115607229014021),(95,11363649242107862130708),(97,4612194984564613259293),(100,68725181423645),(102,138001461330070),(103,564556275180358766081812250756),(104,64684320552938737102938245),(105,104464745939091),(118,972895731106103431),(119,131956697014313),(120,120410953269407),(122,1139531116745236676),(124,4686035998007800225833),(125,563017030408970281),(133,954831846989275161),(136,118209849475207),(139,2576175537922622588514282166984740),(140,2576175540341175321124577382711325),(141,480499806122376725503871360332767259361321),(142,106390158148574576292544591),(145,7140250064340636100043042510282772),(148,1139543212849496240),(152,3579082729298824781846),(155,5192923331761277002917761473871892),(159,279245718563225617),(160,17181712599),(161,175925887311889),(165,15101239477),(166,10268893214),(167,14905541230838709461045),(177,130854233096342),(178,7748752016770491319466175593431084),(181,130855172825273),(183,9445872508950931685533),(185,3726481016211514793992),(189,351319805141336068),(190,123709488275615),(198,126034501659974902867107860),(204,111225787599531549271654441),(209,15975335260535250034708),(213,12148088965),(218,101167016386695),(220,828761849185280148),(221,68915560935102388437680260),(226,15168364679),(229,9445872508950931628189),(232,35062427860563493932122132),(233,89469365773264254690205732),(234,1860079563360182359),(239,12617949317),(240,14495940632),(241,101167217688724),(246,34155475169369098174210089),(248,828759099802173573),(265,4259615217133407037070513791978543282611765292),(266,1085462079337652374),(267,1711436585126035516),(268,14429642884),(269,15385147558008749203492),(270,572010482547023901),(274,572025878662783007),(277,7047444454062500708488),(281,11342741640),(282,175934679261237),(283,2535568626940742411793932958859284),(284,7969961829221199396996),(285,34155991511547983381561352),(286,126035128835757662777286697),(293,140204712845525),(296,9445872508950126370961),(304,4612194984565083021341),(309,16175079577),(312,1769625),(313,1387141674136010772),(316,986407080079646870),(320,64078824093971460756021270),(334,139652339409046),(349,37783433305411993446514748),(352,1153061708312854625),(357,38388006895679902000398389),(361,16175087791),(362,11363757363134139375652),(363,999917328870719647),(370,103915996954781),(372,139100905914525),(374,14093884498194169970782),(375,118209849376915),(376,106691983662512022409879581),(378,175930249445405),(380,9408969982265559056532),(389,4612194980714644938793),(391,17114325164),(394,16980385973),(406,4612194980717128024105),(412,14966907031),(415,11363577184513824161817),(428,8043753310768959438996),(430,1148557008502694056),(453,279249566853939220),(480,7859141737249454276765),(498,1761433),(539,11363649242107258052628),(575,14430150840),(577,1783495277937418316),(582,132505044041814),(583,7708078297225265491758512651862036),(626,945824577910340334819348168748),(638,75566682269498885455364246),(639,1769641),(653,3449189),(665,4132570614954423861292),(674,9445872479810987868253),(681,1153060608063275196),(688,13577312604388730724423),(699,9445818464107209957521),(700,9445872508952139767981),(759,16175079608),(802,1148555359906676908),(803,122060220833942),(804,963857191877664901),(805,562996686222655517),(807,222652312633348),(813,3547445),(823,3579091736498750930966),(825,3514649),(842,222105241501740),(859,16912711741),(875,104465954128047),(894,101167016362119),(895,68915560935102388437680265),(898,3416421),(904,140204713017532),(909,3481969),(936,140200082030767),(938,101167016566943),(1014,572025877991653407),(1015,125355601207437),(1018,12618104422856248696854),(1022,3383639),(1023,3416445),(1025,4612235513113774637133),(1027,15973376166),(1034,102763306875732796166021140),(1036,4612100396326377136148),(1037,3383679),(1040,14563876948),(1041,14563311640),(1043,14563409944),(1062,2629941),(1064,3449173),(1072,3320765255823988736044),(1073,846777897163399315),(1074,1515544),(1077,314471832406347153318309511188),(1083,3416373),(1090,15973531817),(1095,3514709),(1096,17114833080),(1107,4169419057209629024276),(1108,12617949348),(1110,99516339626118),(1111,175929444237353),(1124,3449129),(1131,15973761121),(1142,37783433390982036238073916),(1151,4686035998007800537158),(1152,1585335794821480533),(1156,14020097521899197399100),(1159,118761685950599),(1163,101167016435847),(1164,1153054011731607725),(1171,563012082606710825),(1172,990910679573217413),(1178,218254266122244),(1183,2097333),(1185,131956697178221),(1186,10920981453922841731110),(1190,12148048020),(1196,563003285439946777),(1207,972895731106570390),(1209,17114603736),(1211,16175079640),(1212,16175079639),(1227,11363649245956354228265),(1231,17181712597),(1235,117110136406173),(1239,4612235521360111845405),(1247,17114603704),(1252,2097321),(1255,16980385945),(1264,17181638837),(1274,1441214007326769193),(1281,945889557857643590370040889423)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1465376 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x8cc0f2824d00b9 0x19b2009c1c90562 0x1f0416d81210436 0x4c43c440178eca) (w 0x65400b40198f72 0x80c0f480490032 0x10c41fb844b0026 0xac4004833d00ce)) (q (w 0xd441a084ff0392 0x69c02b4013869a 0x4c3d340178c92 0x5c00480a10372) (w 0x191444889bf062e 0x16742d180eb0022 0x201c19c80450822 0x1c442850502c6))) (q (q (w 0xac40e484ff000a 0x9c43ad40078006 0x1ef40f08007124e 0x4626288270006) (w 0xc3de89270f31 0x6441154013800e 0x27d435788c903a6 0xb3c17286d705fa)) (q (w 0xa1437f81950fde 0xab4077825f129a 0x2c4120838a802f 0x3ac456804305fa) (w 0x1e6400b88ad0dfa 0x4c3d382ad04be 0x4408a80070006 0x1edc06187748027)))) (q (q (q (w 0x4c001814b1286 0x1f4a00bc0070f32 0xbb43c884a102fa 0x464109853d060e) (w 0x123c2c7825b08aa 0x206c43b87ff04ee 0x1aac35685190a2e 0x9042e382f50076)) (q (w 0xb8418589730fce 0x10ac3d385af017a 0x76493877c8033 0xc3cc87a70032) (w 0x5c0098011000e 0x66064879a8023 0x249c120864b0f91 0x743b840198032))) (q (q (w 0x5c3d380110032 0x4600380030026 0x1ee2009c8a70f79 0x273c18a802f0282) (w 0x4600887c10c72 0x77c43189170011 0x97c156875505ca 0x4600887be802f)) (q (w 0x1164480823d0ded 0x8e200cc49505b6 0x11ec03889290432 0x7e0b582c0803b) (w 0x863e089270f79 0x1efc011c7a7006e 0x1e6400182ad0566 0xb40ee4025800e))))) (q (q (q (q (w 0x1a1c4578323128a 0x904286819d0d5a 0xd5c1cc85088053 0xb620e8419052e) (w 0x193c49a8483029d 0x1f0c05b823b0096 0x14340ce82410f6e 0x1c44017c25d114e)) (q (w 0xb3c05f850f0a26 0xa44538877031a 0x1efc15687a70a1a 0x1e6400187bd10ca) (w 0x3143db4035800e 0x219415687a7006a 0xb3c2878710806b 0x143401488a7031a))) (q (q (w 0x1e9c16c80128073 0x13c1a3802c8027 0xc9c07a83f108ee 0x1c1405f859709da) (w 0x674286802910ee 0xc009877d0b66 0x109415687a70f7e 0x20c0128035078e)) (q (w 0x4e43282ad0f4e 0x761e384250039 0x24a417e80d30011 0x122400d804f00d6) (w 0x191c20e896f01da 0x2f410e8785021e 0x1dc43d285b305b2 0x1c00180130f42)))) (q (q (q (w 0xf1c21282ad0f4e 0x21940128035003a 0x4e01280350496 0x1e9c00980210f31) (w 0xc00387bf055a 0x7600387988027 0x1702012c3e50ebd 0x343d3402d8026)) (q (w 0x144c017833e806b 0xa401c818d10ee 0x1e9c010819d018a 0x941fd87bf001a) (w 0x109400e800301de 0x1edc00187bd005a 0x8a00ec02d084a 0x9a400e87bf022a))) (q (q (w 0x14c04840238006 0x1ee4010800b8016 0x1c3df801d0046 0x8600387990006) (w 0x1fb435b80170f11 0x1ef43e187c1065a 0x5e3cc80530482 0x5c00680270ec5)) (q (w 0x40c00a400d8f32 0x1f0406e81e301d6 0x4540da800b019e 0x2e00687b904be) (w 0x10c44f080610c7d 0x1e9c00687b90016 0x65405882368017 0x3612f88a9050a)))))) (q (q (q (q (q (w 0x18a429d81ed0331 0x1fd42b084890916 0x13ac15e858b0806 0xbe40ca81fb01d6) (w 0x25340dc81e300ca 0x20541ec80b10652 0x1ff4428851b0e36 0x85c39687330e6a)) (q (w 0x144400682cf05ca 0x16b41de825f0a1a 0x97c3a887bd08b2 0x117c130400d8f82) (w 0xf043de85110eea 0x3412f87510f6e 0xd743e0879906ba 0x843d3800b0f72))) (q (q (w 0x1c0018013003a 0x1eea003c7bf0022 0x9ca003c0070022 0x2e0628143109a) (w 0x3600385ef0f75 0x1ef2008c063000d 0x14ec2bb40138006 0x143c28e80a50e9a)) (q (w 0x67405482730016 0x1ee400886030026 0x3143e082db0f32 0x9ac3db80370b6a) (w 0x18f449f87a7133e 0x3415880070f76 0x2e00387bb12f2 0x1eec005882712ed)))) (q (q (q (w 0x46c08e400b800e 0x462a5803c801b 0x4e005801b00d9 0xc1c167854510d5) (w 0xe3c3c481290062 0x168c21084890976 0x123446b81cd052e 0x16d41fd8549068e)) (q (w 0xcc3e1875f018a 0xacc2dd84250f6e 0x1c49f87a70b7a 0x68c38040158016) (w 0x16d40e884c90b32 0x17ec27e8578802f 0xb5c00d82150a52 0x1c2ce85a50b46))) (q (q (w 0x48a00ec10f0016 0x1a841788673111e 0xb3c17482730eea 0x1d32010c0c50b6a) (w 0xbf41b3813f04a2 0x17ec2e980cd06ae 0x67410a85290042 0x8608780c50896)) (q (w 0xeec1ab8527026d 0x6c16b80f10b3e 0x1e2400e82d30042 0x112c00b84890936) (w 0x1e640ce875f018a 0x1edc01987c30f7a 0xacc4e485bb084a 0x1c49f87a70b7a))))) (q (q (q (q (w 0x5600a800b0006 0x1a84000888f013d 0x10dc140802b009a 0xb640b9845b043a) (w 0x1edc06285b50eea 0x3c3c44001833a 0x142416784110062 0xb4c2a585a50aa6)) (q (w 0x5400081cb02de 0x1e643de80330f86 0xfec21287c10ebe 0x24fc3d3800b0006) (w 0x16f415985bb1392 0xdc3e04001800e 0x16f4159893f0002 0x1ee4212810a8003))) (q (q (w 0x1e9c00085bb0016 0x16f4159875f127e 0x2c0568006801f 0x280c0bd8400802b) (w 0x1f0c24985b70596 0x32c371873f002a 0x206410d87590176 0x208c22c83bd0032)) (q (w 0x1d6c3b3819d05b6 0x24fc3d3800b0006 0x16f415985bb1392 0x59200bc00f0002) (w 0x193a00cc6f70e7e 0x1a5443080c10686 0x6443b82d504e6 0x3ec07c8803089e)))) (q (q (q (w 0x16bc16d80b511da 0x6742db84930b8e 0x1664006401b8f4e 0x21dc16a89970a66) (w 0x45c07d88030032 0x3e42db819d0036 0x171c16d88ed089e 0x3624987a70b5e)) (q (w 0x5c2ab80030f7a 0x2c49f8001001e 0x27243cc4019800e 0x1e2200cc7c30032) (w 0x19ba00ac019002a 0x7c48c8341073e 0x16f42a38087061e 0x3c0798495000e))) (q (q (w 0x1f0c0058017002a 0x1e9c0008015044a 0x6ea000c00b127e 0x3841e081e301a2) (w 0x7c4004400f84be 0x1c46b81c50ae6 0xac417780010016 0x5e1f287b8802b)) (q (w 0x2200cc9590069 0xbbc12f81ab0222 0x5200dc2b10392 0x25643ac805b0b4a) (w 0x72400d87a7044a 0x1e6200ac00b0562 0x1ee400a875f0032 0x560058003002e))))))) (q (q (q (q (w 0x112c004857100d1 0x242413388070e9a 0x1ab439c82a70286 0x1ac43b865b05fa) (w 0x122429580b104e6 0x9e4323835706b2 0x6743c4810f042a 0x1e64246822505b6)) (q (w 0xac4009890f0f4e 0xf1c23f8425055a 0x1ef43dc87b70b56 0x400580070006) (w 0x18dc3e04009802a 0x24009c0070002 0x1435582348013 0x4c004800b03aa))) (q (q (w 0xdec39f84e4800b 0xaec3cc81fd047a 0xa7403d845911fe 0xacc01381030122) (w 0x431885570ebe 0x241fd85b70926 0x1ef416d85c7000e 0x4c11287890006)) (q (w 0x343cc40158016 0x9a43de8015000a 0x1c00585570006 0x42002c0130012) (w 0x3c4d383c1034a 0x2c26280030862 0x170412f80010c6e 0x532006c007055a)))) (q (w 0x36422c81e30112 0x26bc3ba800d1042 0xfec00187bd0b56 0x242db800b0926) (w 0xab42e080130b8e 0x18c43e180050f4e 0x70002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h32 h36 h44 h64 h91 h100 h115 h116 h122 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s1465376 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1085 21),(R Z2193 u44 44),(R Z3210 u122 122)⟩,⟨(R Z352 u69 69),Z1331,Z2377,Z3501⟩,⟨Z543,(R u32 Z1557 32),(R u115 Z2639 115),Z3764⟩,⟨Z776,(R u37 Z1962 37),(R u57 Z2914 57),Z3959⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1157 85),(R Z2222 u123 123),(R Z3258 u123 123)⟩,⟨(R u65 Z434 65),(R (R u91 Z1390 91) u123 123),Z2399,Z3569⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2790,Z3832⟩,⟨Z901,Z2019,(R u121 Z2941 121),Z4026⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1200 32),(R u101 Z2316 101),Z3317⟩,⟨Z473,(R u85 Z1481 85),Z2430,Z3651⟩,⟨(R Z669 u69 69),Z1765,Z2816,Z3883⟩,⟨(R (R (R Z962 u17 17) u27 27) u51 51),(R u57 Z2074 57),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨(R Z192 u100 100),(R u121 Z1268 121),Z2346,Z3372⟩,⟨Z504,Z1519,(R u121 (R u115 Z2516 115) 121),Z3716⟩,⟨(R Z747 u16 16),(R u37 Z1911 37),(R Z2880 u64 64),Z3929⟩,⟨Z1020,Z2142,(R Z3179 u64 64),Z4140⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1107 85),Z2198,(R Z3233 u64 64)⟩,⟨Z389,(R Z1339 u122 122),Z2382,Z3510⟩,⟨Z551,Z1569,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3780⟩,⟨Z808,(R u37 Z1974 37),(R u57 Z2919 57),(R (R Z3969 u36 36) u100 100)⟩⟩,⟨⟨Z88,(R u85 Z1168 85),(R u124 Z2259 124),(R Z3263 u123 123)⟩,⟨(R u65 Z443 65),(R u91 Z1422 91),Z2409,Z3613⟩,⟨Z604,Z1729,Z2794,Z3866⟩,⟨Z922,(R Z2033 u36 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4039⟩⟩,⟨⟨Z141,Z1215,Z2325,Z3321⟩,⟨Z478,(R u85 Z1490 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3666⟩,⟨(R Z697 u16 16),(R u115 Z1810 115),(R u115 Z2838 115),Z3900⟩,⟨(R u115 (R u91 Z971 91) 115),(R u121 Z2096 121),(R u57 Z3111 57),Z4116⟩⟩,⟨⟨Z286,Z1288,Z2354,Z3427⟩,⟨Z509,Z1536,Z2562,Z3722⟩,⟨Z756,(R u101 Z1934 101),(R Z2885 u64 64),Z3936⟩,⟨(R Z1040 u116 116),Z2152,Z3183,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1128,Z2205,Z3239⟩,⟨Z400,(R u91 Z1370 91),Z2387,Z3521⟩,⟨(R u91 Z558 91),Z1595,Z2764,Z3820⟩,⟨Z818,(R u101 Z1987 101),(R u57 Z2923 57),Z3973⟩⟩,⟨⟨(R u1 Z99 1),Z1182,(R Z2271 u100 100),(R u124 Z3295 124)⟩,⟨Z459,(R u124 (R u91 Z1429 91) 124),Z2417,Z3617⟩,⟨Z614,Z1755,Z2798,Z3875⟩,⟨Z927,Z2047,(R u57 Z2954 57),Z4046⟩⟩,⟨⟨(R Z163 u36 36),Z1224,Z2333,Z3327⟩,⟨Z491,(R u32 Z1501 32),Z2466,Z3689⟩,⟨Z717,(R u101 Z1889 101),(R u115 Z2850 115),Z3908⟩,⟨Z989,(R u121 Z2109 121),(R u121 Z3132 121),Z4124⟩⟩,⟨⟨Z290,Z1307,Z2365,Z3436⟩,⟨Z517,Z1546,Z2567,Z3752⟩,⟨Z762,(R u101 Z1938 101),Z2893,Z3943⟩,⟨(R u21 Z1050 21),(R Z2164 u122 122),Z3188,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1140 21),(R Z2217 u123 123),Z3246⟩,⟨Z404,(R u91 Z1378 91),Z2391,Z3563⟩,⟨(R (R Z586 u16 16) u28 28),(R Z1603 u96 96),Z2768,Z3827⟩,⟨Z896,(R u101 Z1998 101),(R u57 Z2928 57),(R (R Z4022 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1193 32),(R u101 Z2304 101),(R u124 Z3302 124)⟩,⟨Z465,(R u124 Z1436 124),Z2424,Z3632⟩,⟨Z647,(R (R Z1759 u97 97) u100 100),(R Z2804 u117 117),Z3879⟩,⟨(R Z931 u81 81),(R Z2059 u100 100),(R u124 Z3097 124),(R (R Z4104 u36 36) u100 100)⟩⟩,⟨⟨Z178,Z1235,Z2341,Z3337⟩,⟨Z497,(R u32 Z1512 32),Z2474,Z3710⟩,⟨Z721,(R u37 Z1906 37),Z2862,Z3919⟩,⟨(R Z1013 u28 28),(R Z2138 u44 44),(R u121 Z3144 121),Z4132⟩⟩,⟨⟨(R Z323 u5 5),(R Z1312 u28 28),Z2373,Z3452⟩,⟨(R Z533 u27 27),(R Z1550 u96 96),(R (R Z2591 u116 116) u122 122),Z3760⟩,⟨Z772,Z1958,(R Z2907 u116 116),Z3951⟩,⟨(R u85 Z1066 85),(R Z2169 u122 122),(R Z3205 u122 122),(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1103 85),(R Z2194 u44 44),Z3211⟩,⟨Z360,(R Z1336 u122 122),Z2378,Z3505⟩,⟨(R u91 Z544 91),(R u32 Z1561 32),(R (R (R u115 Z2641 115) u116 116) u123 123),Z3775⟩,⟨Z804,(R u37 Z1969 37),(R u57 Z2915 57),Z3960⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1159 85),Z2250,(R Z3259 u123 123)⟩,⟨(R u65 Z437 65),(R (R u91 Z1391 91) u123 123),Z2400,Z3570⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2791,Z3833⟩,⟨Z903,Z2020,(R u121 Z2942 121),Z4030⟩⟩,⟨⟨(R u65 Z128 65),Z1201,(R u101 Z2317 101),Z3318⟩,⟨Z474,(R u85 Z1482 85),Z2432,Z3661⟩,⟨(R Z670 u69 69),Z1783,(R (R Z2829 u51 51) u53 53),Z3885⟩,⟨(R u91 Z967 91),(R u57 Z2076 57),(R u124 (R (R Z3103 u116 116) u123 123) 124),(R (R Z4113 u36 36) u100 100)⟩⟩,⟨⟨(R Z272 u5 5),(R u121 Z1271 121),Z2348,Z3390⟩,⟨Z505,Z1520,Z2541,Z3718⟩,⟨(R Z748 u16 16),(R u37 Z1913 37),(R Z2881 u64 64),Z3930⟩,⟨Z1036,(R Z2143 u44 44),(R Z3180 u64 64),Z4144⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1108 85),Z2200,(R Z3234 u64 64)⟩,⟨Z391,(R Z1340 u122 122),Z2383,Z3512⟩,⟨(R u91 Z554 91),(R Z1579 u27 27),(R (R u115 Z2646 115) u123 123),Z3783⟩,⟨Z810,Z1983,(R u57 Z2920 57),Z3970⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1169 85),(R u124 Z2261 124),(R u124 Z3291 124)⟩,⟨(R u65 Z447 65),(R u91 Z1423 91),Z2411,Z3614⟩,⟨Z606,Z1732,Z2795,Z3868⟩,⟨Z923,(R Z2034 u36 36),(R u57 Z2951 57),Z4040⟩⟩,⟨⟨Z149,Z1218,Z2329,Z3322⟩,⟨Z479,(R u85 Z1493 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3668⟩,⟨Z698,(R u115 Z1811 115),(R u115 Z2839 115),Z3901⟩,⟨(R u115 Z972 115),(R u121 Z2100 121),(R u57 Z3112 57),Z4120⟩⟩,⟨⟨Z287,Z1293,Z2359,Z3432⟩,⟨Z512,Z1543,Z2563,Z3724⟩,⟨Z758,(R u101 Z1935 101),Z2887,Z3938⟩,⟨(R Z1041 u116 116),Z2154,(R Z3184 u64 64),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1129,Z2207,Z3240⟩,⟨Z401,(R u91 Z1372 91),Z2388,Z3522⟩,⟨Z560,(R u91 Z1596 91),Z2765,Z3823⟩,⟨(R Z826 u96 96),(R u101 Z1995 101),(R u57 Z2924 57),Z3977⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1187 32),(R u37 Z2278 37),(R u124 Z3296 124)⟩,⟨Z460,(R u124 (R u91 Z1430 91) 124),Z2418,Z3618⟩,⟨Z617,Z1756,Z2799,Z3876⟩,⟨Z928,Z2051,(R u57 Z2955 57),Z4048⟩⟩,⟨⟨(R Z164 u36 36),(R Z1229 u96 96),Z2335,Z3328⟩,⟨Z492,(R u32 Z1504 32),Z2468,Z3694⟩,⟨Z718,(R u101 Z1891 101),(R u115 Z2851 115),Z3914⟩,⟨Z1001,(R Z2112 u97 97),(R u121 Z3137 121),Z4125⟩⟩,⟨⟨(R Z298 u69 69),(R Z1309 u28 28),Z2370,Z3437⟩,⟨Z519,(R Z1547 u96 96),Z2586,Z3756⟩,⟨Z766,(R u101 Z1939 101),Z2894,Z3944⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2166 u122 122),Z3193,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u21 Z1144 21),(R Z2219 u123 123),Z3251⟩,⟨Z405,(R u91 Z1381 91),Z2392,Z3564⟩,⟨(R (R Z587 u16 16) u44 44),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2770,Z3829⟩,⟨Z897,(R u101 Z2000 101),(R u57 Z2929 57),Z4023⟩⟩,⟨⟨(R u65 Z117 65),Z1195,(R u101 Z2307 101),Z3304⟩,⟨Z469,(R u124 Z1440 124),Z2426,Z3635⟩,⟨Z648,(R (R Z1760 u97 97) u100 100),Z2806,Z3880⟩,⟨(R Z932 u81 81),Z2064,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),(R (R Z4105 u36 36) u100 100)⟩⟩,⟨⟨Z181,(R u57 Z1242 57),Z2342,Z3339⟩,⟨Z498,(R u32 Z1513 32),Z2479,Z3712⟩,⟨Z722,(R u37 Z1907 37),Z2865,Z3922⟩,⟨(R Z1014 u28 28),(R Z2139 u44 44),(R u121 Z3150 121),Z4133⟩⟩,⟨⟨Z335,(R Z1314 u28 28),Z2374,Z3460⟩,⟨(R Z538 u27 27),(R Z1552 u96 96),(R Z2592 u122 122),Z3761⟩,⟨Z773,(R u37 Z1959 37),(R Z2908 u116 116),Z3952⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2170,(R Z3206 u122 122),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1104 85),(R Z2195 u44 44),Z3231⟩,⟨Z372,(R Z1337 u122 122),Z2379,Z3508⟩,⟨(R u91 Z546 91),(R u32 Z1562 32),(R (R (R u115 Z2642 115) u116 116) u123 123),Z3776⟩,⟨Z805,(R u37 Z1970 37),(R u57 Z2917 57),Z3963⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1166 85),(R u124 Z2252 124),(R Z3260 u123 123)⟩,⟨(R u65 Z440 65),(R (R u91 Z1392 91) u123 123),Z2401,Z3608⟩,⟨Z598,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2792,Z3854⟩,⟨Z920,Z2025,(R u121 Z2943 121),Z4033⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1202 32),(R u101 Z2320 101),Z3319⟩,⟨Z475,(R u85 Z1484 85),Z2435,Z3663⟩,⟨Z671,(R (R (R Z1788 u33 33) u36 36) u51 51),(R (R Z2832 u51 51) u53 53),Z3886⟩,⟨(R u115 Z969 115),(R u57 Z2080 57),Z3105,Z4114⟩⟩,⟨⟨Z284,(R u121 (R u91 Z1274 91) 121),Z2349,Z3395⟩,⟨Z506,Z1532,Z2553,Z3719⟩,⟨(R Z749 u16 16),(R u101 Z1932 101),(R Z2883 u64 64),Z3931⟩,⟨(R Z1037 u116 116),Z2144,(R Z3181 u64 64),Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1109 85),Z2201,(R Z3235 u64 64)⟩,⟨Z393,(R u91 Z1368 91),Z2385,Z3515⟩,⟨(R u91 Z555 91),(R u91 Z1591 91),Z2660,Z3810⟩,⟨Z812,(R u101 Z1985 101),(R u57 Z2921 57),Z3971⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1170 85),(R u124 Z2265 124),Z3292⟩,⟨(R u65 Z450 65),(R u124 (R u91 Z1424 91) 124),Z2412,Z3615⟩,⟨Z609,(R (R Z1734 u33 33) u36 36),Z2796,Z3873⟩,⟨Z924,Z2045,(R u57 Z2952 57),Z4041⟩⟩,⟨⟨Z155,Z1220,Z2330,Z3323⟩,⟨Z486,Z1496,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3670⟩,⟨Z699,(R (R Z1813 u97 97) u100 100),Z2840,(R (R Z3906 u36 36) u100 100)⟩,⟨(R u115 (R u91 Z980 91) 115),(R u121 Z2102 121),(R u57 Z3117 57),Z4122⟩⟩,⟨⟨Z288,Z1294,Z2361,Z3433⟩,⟨Z513,Z1544,Z2565,Z3742⟩,⟨Z759,(R u101 Z1936 101),Z2888,Z3939⟩,⟨(R u21 Z1044 21),Z2156,Z3186,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1131 21),Z2211,Z3241⟩,⟨Z402,(R u91 Z1373 91),Z2389,Z3524⟩,⟨Z565,(R u91 Z1597 91),Z2766,Z3825⟩,⟨Z883,(R u101 Z1996 101),(R u57 Z2925 57),Z3979⟩⟩,⟨⟨(R u1 Z103 1),Z1189,(R u37 Z2285 37),Z3298⟩,⟨Z462,Z1434,Z2420,Z3619⟩,⟨(R Z643 u5 5),Z1757,(R Z2802 u117 117),Z3877⟩,⟨Z929,Z2057,(R u57 Z2956 57),Z4049⟩⟩,⟨⟨Z172,(R Z1230 u96 96),Z2339,Z3331⟩,⟨Z495,Z1507,Z2472,Z3707⟩,⟨Z719,(R u101 Z1895 101),(R Z2856 u117 117),Z3917⟩,⟨(R Z1010 u28 28),Z2117,(R u121 Z3138 121),Z4129⟩⟩,⟨⟨Z300,(R Z1310 u28 28),Z2371,Z3439⟩,⟨Z521,(R Z1548 u96 96),(R (R Z2588 u116 116) u122 122),Z3758⟩,⟨Z770,(R u101 Z1941 101),Z2900,(R (R Z3949 u36 36) u100 100)⟩,⟨(R u85 Z1060 85),(R Z2167 u122 122),Z3198,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u21 Z1145 21),(R Z2220 u123 123),Z3252⟩,⟨(R u1 Z408 1),(R u91 Z1384 91),Z2394,Z3566⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2771,Z3830⟩,⟨Z898,Z2009,(R u121 Z2939 121),Z4024⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1197 32),(R u101 Z2311 101),(R u124 Z3307 124)⟩,⟨Z471,Z1447,Z2428,Z3644⟩,⟨Z650,(R (R Z1761 u97 97) u100 100),Z2814,Z3881⟩,⟨(R Z934 u81 81),(R u57 Z2067 57),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨(R Z189 u100 100),(R u57 Z1245 57),Z2343,Z3341⟩,⟨Z499,(R u32 Z1515 32),Z2480,Z3713⟩,⟨Z723,(R u37 Z1908 37),Z2869,Z3923⟩,⟨(R Z1015 u28 28),(R Z2140 u44 44),(R Z3155 u117 117),Z4137⟩⟩,⟨⟨Z346,Z1325,Z2375,Z3467⟩,⟨Z539,Z1553,(R u115 Z2632 115),Z3762⟩,⟨Z774,(R u37 Z1960 37),(R Z2910 u116 116),Z3953⟩,⟨Z1076,(R Z2191 u44 44),(R Z3207 u122 122),Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u85 Z1106 85),Z2197,(R Z3232 u64 64)⟩,⟨(R Z374 u16 16),(R Z1338 u122 122),Z2380,Z3509⟩,⟨(R u91 Z550 91),(R u32 Z1563 32),(R (R (R u115 Z2644 115) u116 116) u123 123),Z3778⟩,⟨Z807,(R u37 Z1972 37),(R u57 Z2918 57),Z3964⟩⟩,⟨⟨Z87,(R u85 Z1167 85),(R u124 Z2255 124),(R Z3262 u123 123)⟩,⟨(R u65 Z441 65),(R (R u91 Z1393 91) u123 123),Z2406,Z3610⟩,⟨Z600,Z1712,Z2793,Z3861⟩,⟨Z921,Z2031,(R u121 Z2944 121),(R (R Z4038 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z130 65),Z1214,(R u101 Z2322 101),Z3320⟩,⟨Z476,(R u85 Z1488 85),(R (R Z2456 u44 44) u64 64),Z3665⟩,⟨Z678,(R u115 Z1808 115),(R u115 Z2837 115),Z3895⟩,⟨(R u91 Z970 91),(R u121 Z2093 121),(R u57 Z3106 57),Z4115⟩⟩,⟨⟨Z285,(R u121 (R u91 Z1277 91) 121),Z2353,Z3424⟩,⟨Z507,Z1533,Z2560,Z3721⟩,⟨Z755,(R u101 Z1933 101),(R Z2884 u64 64),Z3932⟩,⟨(R Z1039 u116 116),Z2145,(R Z3182 u64 64),Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1111 85),Z2203,(R Z3236 u64 64)⟩,⟨Z396,(R u91 Z1369 91),Z2386,Z3519⟩,⟨(R u91 Z557 91),(R u91 Z1592 91),Z2753,Z3816⟩,⟨Z814,(R u101 Z1986 101),(R u57 Z2922 57),Z3972⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1171 85),(R u124 Z2268 124),Z3293⟩,⟨Z455,(R u91 Z1428 91),Z2415,Z3616⟩,⟨Z612,(R (R Z1735 u33 33) u36 36),Z2797,Z3874⟩,⟨Z925,Z2046,(R u57 Z2953 57),Z4042⟩⟩,⟨⟨Z158,Z1221,Z2332,Z3325⟩,⟨Z488,Z1500,Z2462,Z3680⟩,⟨Z701,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u115 Z2849 115),Z3907⟩,⟨(R u115 (R u91 Z982 91) 115),(R u121 Z2106 121),(R u57 Z3118 57),Z4123⟩⟩,⟨⟨Z289,Z1305,Z2362,Z3434⟩,⟨Z516,Z1545,Z2566,Z3746⟩,⟨Z760,(R u101 Z1937 101),Z2889,Z3940⟩,⟨(R u21 Z1046 21),Z2158,Z3187,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1133 21),Z2214,Z3245⟩,⟨Z403,(R u91 Z1375 91),Z2390,Z3525⟩,⟨Z567,(R u91 Z1598 91),Z2767,Z3826⟩,⟨Z894,(R u101 Z1997 101),(R u57 Z2927 57),Z3980⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1191 32),(R u37 Z2287 37),(R u124 Z3301 124)⟩,⟨Z463,(R u124 Z1435 124),Z2421,Z3620⟩,⟨Z645,Z1758,(R Z2803 u117 117),Z3878⟩,⟨(R Z930 u81 81),(R Z2058 u100 100),(R u57 Z3011 57),(R (R Z4103 u36 36) u100 100)⟩⟩,⟨⟨Z175,(R Z1232 u96 96),Z2340,Z3333⟩,⟨Z496,(R u32 Z1511 32),Z2473,Z3708⟩,⟨Z720,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2859,Z3918⟩,⟨(R Z1011 u28 28),Z2135,(R u121 Z3143 121),Z4131⟩⟩,⟨⟨Z308,(R Z1311 u28 28),Z2372,Z3449⟩,⟨Z530,(R Z1549 u96 96),(R (R Z2589 u116 116) u122 122),Z3759⟩,⟨Z771,Z1957,(R Z2906 u116 116),Z3950⟩,⟨(R u85 Z1062 85),(R Z2168 u122 122),Z3204,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u85 Z1156 85),(R Z2221 u123 123),Z3257⟩,⟨(R u1 Z421 1),(R (R u91 Z1389 91) u123 123),Z2395,Z3568⟩,⟨(R (R Z589 u28 28) u44 44),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z2776 u53 53),Z3831⟩,⟨Z899,Z2011,(R u121 Z2940 121),Z4025⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1199 32),(R u101 Z2313 101),(R Z3314 u96 96)⟩,⟨Z472,(R u85 Z1475 85),Z2429,Z3645⟩,⟨Z651,(R (R Z1762 u97 97) u100 100),Z2815,Z3882⟩,⟨Z936,(R u57 Z2070 57),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R Z4110 u36 36) u100 100)⟩⟩,⟨⟨(R Z191 u100 100),(R u121 (R u91 Z1265 91) 121),Z2345,Z3351⟩,⟨Z502,(R u32 Z1516 32),Z2485,Z3715⟩,⟨Z743,(R u37 Z1910 37),Z2878,(R (R Z3928 u36 36) u100 100)⟩,⟨Z1017,(R Z2141 u44 44),Z3158,Z4139⟩⟩,⟨⟨(R Z349 u69 69),Z1328,Z2376,Z3500⟩,⟨(R u91 Z541 91),(R u32 Z1556 32),(R u115 Z2636 115),Z3763⟩,⟨Z775,(R u37 Z1961 37),(R Z2911 u116 116),Z3957⟩,⟨(R u21 Z1080 21),(R Z2192 u44 44),(R Z3209 u122 122),(R u21 Z1080 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
