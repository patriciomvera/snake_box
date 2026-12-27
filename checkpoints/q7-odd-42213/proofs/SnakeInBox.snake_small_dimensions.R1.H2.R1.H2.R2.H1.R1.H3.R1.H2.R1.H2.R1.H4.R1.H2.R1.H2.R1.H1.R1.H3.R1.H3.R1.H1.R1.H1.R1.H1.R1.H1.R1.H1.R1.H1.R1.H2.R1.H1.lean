import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304359002361) (lf 57349) (lf 57349)) (node (lf 125906229436549) (lf 2080894) (lf 125906229436549) (lf 125906229436549)) (lf 55530505183301) (lf 1826911)) (node (node (lf 11342585993) (lf 3227943) (lf 11342585993) (lf 11342585993)) (lf 7315267629) (lf 8560226109437932765320) (lf 59930430971973)) (node (node (lf 29139004465171) (lf 3195235) (lf 29139004465171) (lf 29139004465171)) (lf 12550856883) (lf 114912858284177) (lf 1639378441399468108)) (node (node (lf 33537319477269) (lf 125355600674856) (lf 33537319477269) (lf 33537319477269)) (lf 68723570745373) (lf 123709622493385) (lf 16577781943))) (node (node (node (lf 2508919334607006007301) (lf 3260675) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 10847144912193109417990) (lf 117111747289221) (lf 105785658228184424664121374)) (node (node (lf 918828892453707908) (lf 3162419) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906349229) (lf 6241755205) (lf 61029942616135)) (node (node (lf 12147990677) (lf 3219847) (lf 12147990677) (lf 12147990677)) (lf 846776247694688404) (lf 14430150867) (lf 140203773452495)) (node (node (lf 1302559) (lf 109963377180726) (lf 1302559) (lf 1302559)) (lf 16980091037) (lf 8255135771) (lf 8523833403))) (node (node (node (lf 1543626759) (lf 3244303) (lf 1543626759) (lf 1543626759)) (lf 57727112241189) (lf 118211393167559) (lf 140202699514015)) (node (node (lf 9346855575561) (lf 3350935) (lf 9346855575561) (lf 9346855575561)) (lf 11879702671) (lf 1695823) (lf 8781695141208057757862)) (node (node (lf 10256632915856606773254) (lf 86871887822876) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 104465887019174) (lf 8117540287063797563540) (lf 2007267)) (node (node (lf 3468267126628559273998) (lf 138551887888456) (lf 3468267126628559273998) (lf 3468267126628559273998)) (lf 11732696719070832541726) (lf 68725987057749) (lf 68727664771132))) (node (node (node (lf 40134925950983) (lf 3277083) (lf 40134925950983) (lf 40134925950983)) (lf 1044931881915957412) (lf 44535120437257) (lf 141302345474265)) (node (node (lf 936845489248256140) (lf 3293515) (lf 936845489248256140) (lf 936845489248256140)) (lf 11879686313) (lf 16040714439) (lf 128108608659657)) (node (node (lf 10404369013426366930962) (lf 100066161770526) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 8254906427) (lf 135804250415303) (lf 16712114389)) (node (node (lf 55528894308389) (lf 139652339056726) (lf 55528894308389) (lf 55528894308389)) (lf 140200551833775) (lf 121510733455517) (lf 69827243532351)))) (node (node (node (node (lf 1106053) (lf 17249067257) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 55530236715013) (lf 69825498701911)) (node (node (lf 7379454313395251101828) (lf 3162411) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094009357) (lf 647245) (lf 468429893160960036)) (node (node (lf 46731190509573) (lf 3178861) (lf 46731190509573) (lf 46731190509573)) (lf 1482805) (lf 123709085556881) (lf 139104127590573)) (node (node (lf 51129237020685) (lf 139649252048936) (lf 51129237020685) (lf 51129237020685)) (lf 11658900734476825231388) (lf 16711885013) (lf 141303956185305))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (lf 100616656707719) (lf 1026937276696404100) (lf 123710025162959)) (node (node (lf 9961593105864873598982) (lf 3178813) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3288719399) (lf 6241755149) (lf 61029808136231)) (node (node (lf 14295670933) (lf 85771570872336) (lf 14295670933) (lf 14295670933)) (lf 9002857884217955877012) (lf 14430134419) (lf 139654017630382)) (node (node (lf 34636831121431) (lf 125356540198966) (lf 34636831121431) (lf 34636831121431)) (lf 139100905906333) (lf 14967070875) (lf 16980599003))) (node (node (node (lf 4764917767) (lf 3227925) (lf 4764917767) (lf 4764917767)) (lf 3837174995301750325284) (lf 127007083520135) (lf 1843297)) (node (node (lf 26940249612297) (lf 3293509) (lf 26940249612297) (lf 26940249612297)) (lf 16040452263) (lf 6375989319) (lf 1908841)) (node (node (lf 14496727176) (lf 109961632350236) (lf 14496727176) (lf 14496727176)) (lf 135252682399910) (lf 9003002018649834291348) (lf 2023651)) (node (node (lf 122058542669966) (lf 125358553464916) (lf 122058542669966) (lf 122058542669966)) (lf 12819325087) (lf 68725987057693) (lf 141304224653533))) (node (node (node (lf 9740061023700435124228) (lf 3211553) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 385069) (lf 468418346611163144) (lf 1153045214564942032)) (node (node (lf 1543675923) (lf 3244369) (lf 1543675923) (lf 1543675923)) (lf 797232803100295312) (lf 16040714383) (lf 128108608430249)) (node (node (lf 120407194837147) (lf 123155906297886) (lf 120407194837147) (lf 120407194837147)) (lf 12685107355) (lf 1108004270019068102) (lf 16980549813)) (node (node (lf 55528894275589) (lf 136354475212896) (lf 55528894275589) (lf 55528894275589)) (lf 12819341489) (lf 123709890928797) (lf 69827176415294)))) (node (node (node (node (lf 1089541) (lf 17249050849) (lf 1089541) (lf 1089541)) (lf 30239321546759) (lf 11953940561512800755716) (lf 69825498701855)) (node (node (lf 95117487743109) (lf 3309867) (lf 95117487743109) (lf 95117487743109)) (lf 11879686309) (lf 1695949) (lf 130307766132901)) (node (node (lf 10182981046450943836164) (lf 3211631) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 33538661720085) (lf 1008921229187940496) (lf 130307430383788)) (node (node (lf 86322065875085) (lf 117659824472116) (lf 86322065875085) (lf 86322065875085)) (lf 103916399665309) (lf 16711885001) (lf 1121531563521933528))) (node (node (node (lf 11074183301) (lf 3326217) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 43435608825863) (lf 123710025097375)) (node (node (lf 96217938927759) (lf 3309885) (lf 96217938927759) (lf 96217938927759)) (lf 4228243495) (lf 14027432077) (lf 495453140528185382)) (node (node (lf 7822230220957683957892) (lf 100065222246416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 34638307680279) (lf 46734814781461) (lf 1007699)) (node (node (lf 34636696870935) (lf 138550679928886) (lf 34636696870935) (lf 34636696870935)) (lf 69823216705591) (lf 1810525) (lf 1144052860663316666))) (node (node (node (lf 13355786375) (lf 3211543) (lf 13355786375) (lf 13355786375)) (lf 3837174995301750308872) (lf 127008023044231) (lf 53332555735073)) (node (node (lf 2951623176328392572936) (lf 3227975) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 8781505959783715618958) (lf 6375989263) (lf 66527500755017)) (node (node (lf 14496727176) (lf 125354795368476) (lf 14496727176) (lf 14496727176)) (lf 66524279136297) (lf 51682885648454) (lf 2056403)) (node (node (lf 1297054836638056464) (lf 138552693194836) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 17114325175) (lf 68725718491165) (lf 9445872513900345131228))) (node (node (node (lf 11342520455) (lf 3178789) (lf 11342520455) (lf 11342520455)) (lf 1433773) (lf 119310502125705) (lf 6913040483)) (node (node (lf 3422740499) (lf 3244381) (lf 3422740499) (lf 3422740499)) (lf 3557187603) (lf 53331750412305) (lf 136904835670185)) (node (node (lf 981886983952629915) (lf 136350046027806) (lf 981886983952629915) (lf 981886983952629915)) (lf 9224227824150620029082) (lf 136903762043093) (lf 17114800375)) (node (node (lf 95119098552453) (lf 1867876) (lf 95119098552453) (lf 95119098552453)) (lf 12752224432) (lf 139103053717709) (lf 141304358887615)))) (node (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (lf 56628540203047) (lf 125908377215173) (lf 69825364418639)) (node (node (lf 112710479093893) (lf 3244337) (lf 112710479093893) (lf 112710479093893)) (lf 12684992677) (lf 1679437) (lf 9003074085041039229092)) (node (node (lf 99516339626131) (lf 3342703) (lf 99516339626131) (lf 99516339626131)) (lf 270245118056103956) (lf 5704933395) (lf 69826438291503)) (node (node (lf 990878240020267148) (lf 1474612) (lf 990878240020267148) (lf 990878240020267148)) (lf 12685058205) (lf 8255152219) (lf 8523849851))) (node (node (node (lf 1105927) (lf 3293453) (lf 1105927) (lf 1105927)) (lf 1035923583082487942) (lf 56630687948871) (lf 140202699612319)) (node (node (lf 113810124955783) (lf 3244351) (lf 113810124955783) (lf 113810124955783)) (lf 7449600047) (lf 15906611405) (lf 131407143526599)) (node (node (lf 30238650327047) (lf 1179664) (lf 30238650327047) (lf 30238650327047)) (lf 279253966913945622) (lf 46734747664404) (lf 679987)) (node (node (lf 52231030431767) (lf 125357748158536) (lf 52231030431767) (lf 52231030431767)) (lf 69823216672799) (lf 68725718605909) (lf 68727731888189))) (node (node (node (lf 891803995215036551) (lf 3326231) (lf 891803995215036551) (lf 891803995215036551)) (lf 97318121808009) (lf 44535120453701) (lf 436900847076114464)) (node (node (lf 97316510998665) (lf 3162443) (lf 97316510998665) (lf 97316510998665)) (lf 1369121227842879504) (lf 14966989007) (lf 66527500738601)) (node (node (lf 50031738740763) (lf 138548935098396) (lf 50031738740763) (lf 50031738740763)) (lf 4094124059) (lf 122610110882003) (lf 1728691)) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 105015911309471) (lf 123709890978005) (lf 9335178535360133824700))) (node (node (node (lf 92918464454789) (lf 3309861) (lf 92918464454789) (lf 92918464454789)) (lf 1417261) (lf 128106595131529) (lf 1876069)) (node (node (lf 12013756563) (lf 3277151) (lf 12013756563) (lf 12013756563)) (lf 11289668611578937106450) (lf 12396644407632502292552) (lf 1117020815994978472)) (node (node (lf 18143888236565) (lf 100066832859176) (lf 18143888236565) (lf 18143888236565)) (lf 68723570860061) (lf 15101272279) (lf 17114783975)) (node (node (lf 125905424130181) (lf 138553901154406) (lf 125905424130181) (lf 125905424130181)) (lf 17181425840) (lf 9298167940976811344076) (lf 9445881521099733975230))))) (node (node (node (node (node (lf 155653) (lf 141304359002337) (lf 155653) (lf 155653)) (node (lf 810742502202318980) (lf 138555109113976) (lf 810742502202318980) (lf 810742502202318980)) (lf 42336097181701) (lf 53332690034775)) (node (node (lf 13490069641) (lf 3260711) (lf 13490069641) (lf 13490069641)) (lf 4094009381) (lf 8560262138234951729288) (lf 59930162274341)) (node (node (lf 46731190509587) (lf 3228003) (lf 46731190509587) (lf 46731190509587)) (lf 12282388627) (lf 123709085573265) (lf 1639370194458083372)) (node (node (lf 51129505521685) (lf 126455112319016) (lf 51129505521685) (lf 51129505521685)) (lf 11658617006051033448476) (lf 136904298930389) (lf 16577650871))) (node (node (node (lf 9463472261) (lf 3293443) (lf 9463472261) (lf 9463472261)) (lf 100617059377319) (lf 125908377182341) (lf 123710025195735)) (node (node (lf 1171471) (lf 3277107) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 7315497029) (lf 61029808365639)) (node (node (lf 14295474325) (lf 3277179) (lf 14295474325) (lf 14295474325)) (lf 1098981675319574692) (lf 14698586323) (lf 140203773452463)) (node (node (lf 18144022454295) (lf 116560447045686) (lf 18144022454295) (lf 18144022454295)) (lf 103915996946589) (lf 4501428942933745877018) (lf 8255135803))) (node (node (node (lf 2617368583) (lf 3293455) (lf 2617368583) (lf 2617368583)) (lf 26940786663433) (lf 127007486189767) (lf 9371954918371161194702)) (node (node (lf 26939175854089) (lf 3178821) (lf 26939175854089) (lf 26939175854089)) (lf 16040468655) (lf 5436465223) (lf 9076843046387410583718)) (node (node (lf 10256777031044682629126) (lf 92369446043676) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1107989974220161190) (lf 9003002018649834406036) (lf 2007251)) (node (node (lf 104464276209806) (lf 139651399532616) (lf 104464276209806) (lf 104464276209806)) (lf 11732696719070832476190) (lf 53332555767837) (lf 563017030879117372))) (node (node (node (lf 40133315338245) (lf 3293467) (lf 40133315338245) (lf 40133315338245)) (lf 1044928033423917192) (lf 468418346611163204) (lf 141302345441489)) (node (node (lf 936845489248256136) (lf 3342667) (lf 936845489248256136) (lf 936845489248256136)) (lf 97318390276241) (lf 13893165199) (lf 128108608659625)) (node (node (lf 10404369013426501148690) (lf 109961766567966) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8254873627) (lf 9076798002144061571270) (lf 16712114357)) (node (node (lf 55528088969221) (lf 125359358771296) (lf 55528088969221) (lf 55528088969221)) (lf 140200551833759) (lf 139103053766813) (lf 69826438225983)))) (node (node (node (node (lf 1204357) (lf 17249067233) (lf 1204357) (lf 1204357)) (lf 30239724216359) (lf 55531042086981) (lf 53332690001951)) (node (node (lf 1155085) (lf 3195179) (lf 1155085) (lf 1155085)) (lf 7315365933) (lf 745549) (lf 486445941139210276)) (node (node (lf 46732801187861) (lf 3244397) (lf 46732801187861) (lf 46732801187861)) (lf 33538661834789) (lf 1008921229322191048) (lf 130307497500845)) (node (node (lf 51131384569877) (lf 100067638165556) (lf 51131384569877) (lf 51131384569877)) (lf 12685107381) (lf 136904298930377) (lf 9445854497302812360920))) (node (node (node (lf 10000375941) (lf 3178761) (lf 10000375941) (lf 10000375941)) (lf 127005875314855) (lf 1026937276964839556) (lf 140202833862871)) (node (node (lf 87420906365063) (lf 3195197) (lf 87420906365063) (lf 87420906365063)) (lf 4228259887) (lf 14027432133) (lf 495453140528414790)) (node (node (lf 99516339626117) (lf 86871082516496) (lf 99516339626117) (lf 99516339626117)) (lf 1098981675319459988) (lf 981902380739747986) (lf 131407076245678)) (node (node (lf 52229017165847) (lf 126456051843126) (lf 52229017165847) (lf 52229017165847)) (lf 9298010295745849426076) (lf 14698569883) (lf 16980598971))) (node (node (node (lf 4765048839) (lf 3277077) (lf 4765048839) (lf 4765048839)) (lf 3837138962656239321096) (lf 127008023109831) (lf 53332690051153)) (node (node (lf 44533509398537) (lf 3342661) (lf 44533509398537) (lf 44533509398537)) (lf 12819226767) (lf 7449731143) (lf 66527500755045)) (node (node (lf 1769620) (lf 116558702215196) (lf 1769620) (lf 1769620)) (lf 1107989974220161190) (lf 1761367) (lf 2023635)) (node (node (lf 53328528793629) (lf 126458065109076) (lf 53328528793629) (lf 53328528793629)) (lf 17114325179) (lf 68725718556749) (lf 141304224653501))) (node (node (node (lf 9740205138888510980100) (lf 3244321) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 483373) (lf 468418346611146760) (lf 1153045214564909264)) (node (node (lf 1812111379) (lf 3342673) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 8781650092566125265038) (lf 136904835899593)) (node (node (lf 102814874558611) (lf 125354929586206) (lf 102814874558611) (lf 102814874558611)) (lf 12819325083) (lf 1108007568621101254) (lf 16443547861)) (node (node (lf 10773348923201055662084) (lf 138553498501216) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 17248542909) (lf 139103322218701) (lf 69826371108926)))) (node (node (node (node (lf 1409359877) (lf 17249018081) (lf 1409359877) (lf 1409359877)) (lf 56628540153895) (lf 11953940565911115702276) (lf 69825364451415)) (node (node (lf 95118293082253) (lf 3326251) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 1794253) (lf 128108474179749)) (node (node (lf 10537312403) (lf 3244399) (lf 10537312403) (lf 10537312403)) (lf 270246767524986916) (lf 1728595) (lf 138554371571884)) (node (node (lf 103914386186381) (lf 123157382692916) (lf 103914386186381) (lf 103914386186381)) (lf 139100906021045) (lf 9150593986187843240136) (lf 1153058410315186392))) (node (node (node (lf 13221666949) (lf 3178765) (lf 13221666949) (lf 13221666949)) (lf 127005338427527) (lf 56630687899719) (lf 140202833862815)) (node (node (lf 113810124972175) (lf 3326269) (lf 113810124972175) (lf 113810124972175)) (lf 3154436111) (lf 14832738501) (lf 131407277777095)) (node (node (lf 30238650327059) (lf 109960827043856) (lf 30238650327059) (lf 30238650327059)) (lf 30239992635415) (lf 51132995510293) (lf 1007667)) (node (node (lf 52231030431771) (lf 139650191573046) (lf 52231030431771) (lf 52231030431771)) (lf 69823216705567) (lf 53332555817045) (lf 2072701))) (node (node (node (lf 11208351879) (lf 3227927) (lf 11208351879) (lf 11208351879)) (lf 97318121824421) (lf 963883583378350214) (lf 53332622934096)) (node (node (lf 2951695233922430500872) (lf 3260743) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1450033) (lf 7449731087) (lf 66527500754985)) (node (node (lf 1269787) (lf 126454307012636) (lf 1269787) (lf 1269787)) (lf 66524279119913) (lf 51682885648406) (lf 2056371)) (node (node (lf 1297089471455674396) (lf 139652204838996) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 12819226783) (lf 105180088500219139439820828) (lf 9445872513900345131196))) (node (node (node (lf 13490004103) (lf 3195173) (lf 13490004103) (lf 13490004103)) (lf 1532077) (lf 128106595147913) (lf 194620404039779)) (node (node (lf 3025491222364862709779) (lf 3277149) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3959873587) (lf 53331750395977) (lf 1117020816129425608)) (node (node (lf 981886983818403986) (lf 138549069316126) (lf 981886983818403986) (lf 981886983818403986)) (lf 1548349) (lf 14564384981) (lf 16712130791)) (node (node (lf 125905692598437) (lf 138553766936676) (lf 125905692598437) (lf 125905692598437)) (lf 140750240579760) (lf 121510330736797) (lf 141304358756543)))) (node (node (node (node (lf 2483200005) (lf 3195139) (lf 2483200005) (lf 2483200005)) (lf 56628540137479) (lf 117111478853765) (lf 52232641437727)) (node (node (lf 112711552966797) (lf 3260721) (lf 112711552966797) (lf 112711552966797)) (lf 11611185293) (lf 5436448837) (lf 9003056068993060733092)) (node (node (lf 117108525670547) (lf 3252619) (lf 117108525670547) (lf 117108525670547)) (lf 270246767524872212) (lf 6107619411) (lf 1648386740300070990)) (node (node (lf 990895282651873428) (lf 136351522422836) (lf 990895282651873428) (lf 990895282651873428)) (lf 16980091061) (lf 6241869851) (lf 8389615707))) (node (node (node (lf 1543577607) (lf 3326221) (lf 1543577607) (lf 1543577607)) (lf 1384489) (lf 56630687883271) (lf 140202699579599)) (node (node (lf 927837190414786694) (lf 3277119) (lf 927837190414786694) (lf 927837190414786694)) (lf 4058562945784431820814) (lf 14832738445) (lf 131407143297191)) (node (node (lf 47830836371463) (lf 136349106503696) (lf 47830836371463) (lf 47830836371463)) (lf 252231819058266134) (lf 50583239688212) (lf 67076786634802)) (node (node (lf 52231030431759) (lf 126457259802696) (lf 52231030431759) (lf 52231030431759)) (lf 69823216607263) (lf 51133398294557) (lf 68726792364093))) (node (node (node (lf 1122313) (lf 3162395) (lf 1122313) (lf 1122313)) (lf 128104984289445) (lf 57729259987013) (lf 53332622835744)) (node (node (lf 114910844559497) (lf 3195211) (lf 114910844559497) (lf 114910844559497)) (lf 11879702697) (lf 16040730831) (lf 57731139051561)) (node (node (lf 10404224882845128286226) (lf 139648446742556) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8254890043) (lf 119311441748167) (lf 9224480056518695862450)) (node (node (lf 29140078370853) (lf 1753174) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866551) (lf 139103322218715) (lf 9445872510601273245884))) (node (node (node (lf 11342520453) (lf 3326245) (lf 11342520453) (lf 11342520453)) (lf 3288703013) (lf 128107668906121) (lf 59930162520133)) (node (node (lf 14161240211) (lf 3318163) (lf 14161240211) (lf 14161240211)) (lf 12282405043) (lf 12396576851988690042896) (lf 1941613)) (node (node (lf 33537319477275) (lf 109962437656616) (lf 33537319477275) (lf 33537319477275)) (lf 33538661785629) (lf 136903762043081) (lf 17114783959)) (node (node (lf 99517413499013) (lf 139653412798566) (lf 99517413499013) (lf 99517413499013)) (lf 17181409456) (lf 8265136760400524181660) (lf 9445881521099197104318))))) (node (node (node (node (node (lf 155655) (lf 17249067261) (lf 155655) (lf 155655)) (node (lf 1026915284316102788) (lf 139654620758136) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 55531042054213) (lf 69825498701915)) (node (node (lf 110512261177481) (lf 3309863) (lf 110512261177481) (lf 110512261177481)) (lf 3020201997) (lf 8560262142083443769480) (lf 486445941139456068)) (node (node (lf 46732801122323) (lf 3309923) (lf 46732801122323) (lf 46732801122323)) (lf 12550824083) (lf 123709085556937) (lf 1639378441399271468)) (node (node (lf 51131384602653) (lf 1376296) (lf 51131384602653) (lf 51131384602653)) (lf 11658900734477227950108) (lf 15101272277) (lf 2039929))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (lf 96218610196615) (lf 954875284611965060) (lf 140202833862875)) (node (node (lf 25840603766799) (lf 3309875) (lf 25840603766799) (lf 25840603766799)) (lf 8707709976289488437388) (lf 5167947789) (lf 61029808365607)) (node (node (lf 12147925125) (lf 3309947) (lf 12147925125) (lf 12147925125)) (lf 1098981675319574676) (lf 14295916691) (lf 131407143362735)) (node (node (lf 34636831121435) (lf 117659958689846) (lf 34636831121435) (lf 34636831121435)) (lf 139100905971885) (lf 14967087323) (lf 13946306041455445753914))) (node (node (node (lf 4764852231) (lf 3326223) (lf 4764852231) (lf 4764852231)) (lf 26940786647049) (lf 127008023060679) (lf 8265145767599913156766)) (node (node (lf 44533509398543) (lf 3227973) (lf 44533509398543) (lf 44533509398543)) (lf 12819226791) (lf 6376005711) (lf 9076870068535266164902)) (node (node (lf 14563844233) (lf 98966515908636) (lf 14563844233) (lf 14563844233)) (lf 135252682399922) (lf 9002984002601856041108) (lf 2007219)) (node (node (lf 122056462254222) (lf 117661971955796) (lf 122056462254222) (lf 122056462254222)) (lf 11732696719070564040734) (lf 68725987057741) (lf 68726725247036))) (node (node (node (lf 40134925950981) (lf 3326235) (lf 40134925950981) (lf 40134925950981)) (lf 1044931881915957384) (lf 3837283095438648967176) (lf 1013431976714764496)) (node (node (lf 936845489248239752) (lf 3178833) (lf 936845489248239752) (lf 936845489248239752)) (lf 11879686289) (lf 16040845519) (lf 136904835915977)) (node (node (lf 87421711769747) (lf 116558836432926) (lf 87421711769747) (lf 87421711769747)) (lf 4501284810151336230938) (lf 999917878962176198) (lf 16980549861)) (node (node (lf 29140078338053) (lf 126458870415456) (lf 29140078338053) (lf 29140078338053)) (lf 140200551768223) (lf 123709890928845) (lf 69827176546398)))) (node (node (node (node (lf 1204359) (lf 141304224751841) (lf 1204359) (lf 1204359)) (lf 25841275035655) (lf 55531042021381) (lf 69825498701903)) (node (node (lf 9887797121271134789636) (lf 3244331) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315234829) (lf 745551) (lf 130307497681061)) (node (node (lf 46732801122309) (lf 3309933) (lf 46732801122309) (lf 46732801122309)) (lf 33538661834773) (lf 941365585509941392) (lf 139104127393965)) (node (node (lf 2213753419977885646860) (lf 109963242962996) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 12685107357) (lf 15101272265) (lf 1153058410315284712))) (node (node (node (lf 11074117765) (lf 3211529) (lf 11074117765) (lf 11074117765)) (lf 127004935774343) (lf 1630279) (lf 123710025162911)) (node (node (lf 96216999387271) (lf 3244349) (lf 96216999387271) (lf 96216999387271)) (lf 3288719375) (lf 14832771277) (lf 495453140528414758)) (node (node (lf 117108525670533) (lf 92368640737296) (lf 117108525670533) (lf 117108525670533)) (lf 1499191) (lf 1744981) (lf 139654017433774)) (node (node (lf 52231030448159) (lf 1490998) (lf 52231030448159) (lf 52231030448159)) (lf 1564735) (lf 16846119067) (lf 17114816731))) (node (node (node (lf 9597689991) (lf 3293461) (lf 9597689991) (lf 9597689991)) (lf 3837174991453258285064) (lf 118211393151111) (lf 53332690051105)) (node (node (lf 44533509529617) (lf 3162439) (lf 44533509529617) (lf 44533509529617)) (lf 16040583343) (lf 5302181903) (lf 57731273498697)) (node (node (lf 14496727176) (lf 117658213859356) (lf 14496727176) (lf 14496727176)) (lf 31339772813353) (lf 52232641470487) (lf 2023603)) (node (node (lf 53328528793617) (lf 1736788) (lf 53328528793617) (lf 53328528793617)) (lf 12819292335) (lf 51132995575837) (lf 141304224522429))) (node (node (node (lf 9731907719) (lf 3293473) (lf 9731907719) (lf 9731907719)) (lf 483375) (lf 114912455614661) (lf 1153045214430691536)) (node (node (lf 3422724115) (lf 3227987) (lf 3422724115) (lf 3422724115)) (lf 3691421747) (lf 1712209) (lf 136904835899561)) (node (node (lf 120407060603027) (lf 126454441230366) (lf 120407060603027) (lf 120407060603027)) (lf 12550824091) (lf 1108007568553951430) (lf 16443547829)) (node (node (lf 10773348927599370608644) (lf 139653010145376) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 17248542897) (lf 123709890863261) (lf 572024230268092478)))) (node (node (node (node (lf 4630585349) (lf 1157564759124410592) (lf 4630585349) (lf 4630585349)) (lf 56627600613383) (lf 117111747322053) (lf 52232909938719)) (node (node (lf 112710479126669) (lf 3178801) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 1794255) (lf 130307497435301)) (node (node (lf 12147925139) (lf 3285391) (lf 12147925139) (lf 12147925139)) (lf 270246767524986900) (lf 5839167571) (lf 1957999)) (node (node (lf 121506572181645) (lf 125356405981236) (lf 121506572181645) (lf 121506572181645)) (lf 139100906021021) (lf 1794139) (lf 1153058410180968664))) (node (node (node (lf 13221798021) (lf 3244301) (lf 13221798021) (lf 13221798021)) (lf 127005875298439) (lf 47833655336967) (lf 140202699612375)) (node (node (lf 113811198713999) (lf 3162431) (lf 113811198713999) (lf 113811198713999)) (lf 7449468967) (lf 15906480325) (lf 131407277777063)) (node (node (lf 47830836371475) (lf 125353990062096) (lf 47830836371475) (lf 47830836371475)) (lf 34638307581975) (lf 50583239802948) (lf 811091)) (node (node (lf 34636696838159) (lf 116561655005256) (lf 34636696838159) (lf 34636696838159)) (lf 34638307647519) (lf 68725987057755) (lf 68727732019293))) (node (node (node (lf 13355835527) (lf 3277079) (lf 13355835527) (lf 13355835527)) (lf 92919941079177) (lf 1035941177416278150) (lf 436900847076114464)) (node (node (lf 2951695242168969052172) (lf 3293511) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 26941189333009) (lf 4058707078566841466894) (lf 57731273269289)) (node (node (lf 17044376608787) (lf 1277980) (lf 17044376608787) (lf 17044376608787)) (lf 4228358203) (lf 47834259308566) (lf 1859795)) (node (node (lf 1297089471455674384) (lf 123159664394326) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 17114325167) (lf 105181121531399715726917660) (lf 9445872513900345000124))) (node (node (node (lf 110512261111943) (lf 3227941) (lf 110512261111943) (lf 110512261111943)) (lf 1532079) (lf 114912455598217) (lf 15504023779)) (node (node (lf 10403094675) (lf 3342685) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 44535388905489) (lf 1049465172316979368)) (node (node (lf 981886983952621714) (lf 139648580960286) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064504349) (lf 123709622509769) (lf 16712130775)) (node (node (lf 99517145063557) (lf 139653278580836) (lf 99517145063557) (lf 99517145063557)) (lf 17181425852) (lf 139103053717661) (lf 9445881521099734106334)))) (node (node (node (node (lf 4630683653) (lf 3227907) (lf 4630683653) (lf 4630683653)) (lf 10846928735012546469894) (lf 125907571875973) (lf 69825364418591)) (node (node (lf 774704907479523460) (lf 3309873) (lf 774704907479523460) (lf 774704907479523460)) (lf 15906218149) (lf 6241787981) (lf 9003074083391570215076)) (node (node (lf 117110136283283) (lf 3162491) (lf 117110136283283) (lf 117110136283283)) (lf 103915996881045) (lf 5839151123) (lf 1648378493358686254)) (node (node (lf 990895282651873420) (lf 138550545711156) (lf 990895282651873420) (lf 990895282651873420)) (lf 12684992669) (lf 6376087635) (lf 8389615675))) (node (node (node (lf 2617319431) (lf 3162383) (lf 2617319431) (lf 2617319431)) (lf 26940786663461) (lf 12027736546106405347334) (lf 122609976598687)) (node (node (lf 927837191354310790) (lf 3309887) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702695) (lf 15906480269) (lf 9076870068535266394310)) (node (node (lf 47832447049751) (lf 138548129792016) (lf 47832447049751) (lf 47832447049751)) (lf 279253966913847318) (lf 121510330671253) (lf 2023669)) (node (node (lf 2287540397372235497486) (lf 1638472) (lf 2287540397372235497486) (lf 2287540397372235497486)) (lf 11732412989545260630046) (lf 68725718605853) (lf 68727664902236))) (node (node (node (lf 22541129293831) (lf 3195163) (lf 22541129293831) (lf 22541129293831)) (lf 128104447385737) (lf 40136939708425) (lf 53332488618016)) (node (node (lf 792713258540826760) (lf 3244363) (lf 792713258540826760) (lf 792713258540826760)) (lf 97318524493969) (lf 14027448463) (lf 66527500509225)) (node (node (lf 10404368998033204142098) (lf 92369580261406) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228341811) (lf 122610110881991) (lf 16980582645)) (node (node (lf 55528357437477) (lf 136353804124246) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866527) (lf 123709890977949) (lf 2089087))) (node (node (node (lf 13490004101) (lf 3162407) (lf 13490004101) (lf 13490004101)) (lf 4094042157) (lf 8560262142083443769540) (lf 59930162520101)) (node (node (lf 945853788618653843) (lf 3342687) (lf 945853788618653843) (lf 945853788618653843)) (lf 12550840499) (lf 12396644407632502292496) (lf 68726792429645)) (node (node (lf 33537051025429) (lf 117659019165736) (lf 33537051025429) (lf 33537051025429)) (lf 68723570810925) (lf 14564384969) (lf 17114783927)) (node (node (lf 125906229502117) (lf 2031736) (lf 125906229502117) (lf 125906229502117)) (lf 1613893) (lf 9298167940976811344028) (lf 9445881518900173848766))))) (node (node (node (node (node (lf 141838207991812) (lf 141304358969569) (lf 141838207991812) (lf 141838207991812)) (node (lf 1026919682631049348) (lf 139654889193596) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 46734143692805) (lf 53332690001999)) (node (node (lf 13490266249) (lf 3326247) (lf 13490266249) (lf 13490266249)) (lf 7315234853) (lf 8560262142083443753096) (lf 486445941139456036)) (node (node (lf 29139004465157) (lf 3342691) (lf 29139004465157) (lf 29139004465157)) (lf 837769598330101906) (lf 114912724066449) (lf 139104127590605)) (node (node (lf 33537050976269) (lf 138549740404776) (lf 33537050976269) (lf 33537050976269)) (lf 11658900734477227884572) (lf 14564368585) (lf 141303956283609))) (node (node (node (lf 11074084997) (lf 3326211) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 1026932878649892996) (lf 123710025195679)) (node (node (lf 9961593105863934074886) (lf 3326259) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1433647) (lf 7315628109) (lf 56631493189671)) (node (node (lf 14295408773) (lf 3342715) (lf 14295408773) (lf 14295408773)) (lf 1098977826827436180) (lf 14698602707) (lf 140203773255855)) (node (node (lf 18144022421519) (lf 123157516910646) (lf 18144022421519) (lf 18144022421519)) (lf 139100905971869) (lf 14832853147) (lf 17114833147))) (node (node (node (lf 2617434119) (lf 3178773) (lf 2617434119) (lf 2617434119)) (lf 2066251531580122365960) (lf 118210990497927) (lf 9371954918371161129118)) (node (node (lf 18143082815497) (lf 3260741) (lf 18143082815497) (lf 18143082815497)) (lf 11745419407) (lf 7449747535) (lf 9076870067985174806694)) (node (node (lf 1212552) (lf 100066027552796) (lf 1212552) (lf 1212552)) (lf 135252212596902) (lf 9003002017000365523092) (lf 2056439)) (node (node (lf 122058542669978) (lf 123159530176596) (lf 122058542669978) (lf 122058542669978)) (lf 12819325111) (lf 53332555702301) (lf 141304224768189))) (node (node (node (lf 40134926016521) (lf 3178785) (lf 40134926016521) (lf 40134926016521)) (lf 1044931881915941000) (lf 468414498119122952) (lf 1153045214564942040)) (node (node (lf 1204243) (lf 3211601) (lf 1204243) (lf 1204243)) (lf 11879653521) (lf 14966972559) (lf 136904835915945)) (node (node (lf 102815008792731) (lf 117658348077086) (lf 102815008792731) (lf 102815008792731)) (lf 12819341499) (lf 1108007568621101266) (lf 16980549845)) (node (node (lf 55528894341157) (lf 1835104) (lf 55528894341157) (lf 55528894341157)) (lf 9371806279240076607646) (lf 139103322218709) (lf 69827176546366)))) (node (node (node (node (lf 9798992004) (lf 17249050873) (lf 9798992004) (lf 9798992004)) (lf 56628003282983) (lf 11953868503918762827780) (lf 53332689936415)) (node (node (lf 86321394720901) (lf 3260715) (lf 86321394720901) (lf 86321394720901)) (lf 3984766962290204639244) (lf 181425459019852) (lf 130307766132933)) (node (node (lf 10182836931262867980292) (lf 3342701) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 29140480991253) (lf 1008921229322158224) (lf 138554371768492)) (node (node (lf 3394471143134332141580) (lf 116560312827956) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 16980091067) (lf 16711950553) (lf 1153058410315284696))) (node (node (node (lf 13221601413) (lf 3227913) (lf 13221601413) (lf 13221601413)) (lf 100617059360903) (lf 47834058006599) (lf 140202833862863)) (node (node (lf 113809185431687) (lf 3277117) (lf 113809185431687) (lf 113809185431687)) (lf 7449485359) (lf 15906513101) (lf 468430992672604198)) (node (node (lf 117110136348821) (lf 98965710602256) (lf 117110136348821) (lf 117110136348821)) (lf 34638307680295) (lf 51132995625029) (lf 1007715)) (node (node (lf 17044242358287) (lf 136351656640566) (lf 17044242358287) (lf 17044242358287)) (lf 34638576148511) (lf 9224371956933029675162) (lf 17114816699))) (node (node (node (lf 11208302727) (lf 3326229) (lf 11208302727) (lf 11208302727)) (lf 3837174995301750325256) (lf 127007486173319) (lf 53332689952801)) (node (node (lf 1771031555610981269512) (lf 3211591) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 16040452239) (lf 7449862223) (lf 57731273498665)) (node (node (lf 1769608) (lf 123155772080156) (lf 1769608) (lf 1769608)) (lf 66524279136309) (lf 52232641372183) (lf 2056419)) (node (node (lf 53328528777233) (lf 136353669906516) (lf 53328528777233) (lf 53328528777233)) (lf 12819292319) (lf 68725718556701) (lf 139104127525053))) (node (node (node (lf 92918464454791) (lf 3326241) (lf 92918464454791) (lf 92918464454791)) (lf 163831125229612) (lf 114912455614601) (lf 1859683)) (node (node (lf 1812127763) (lf 3178845) (lf 1812127763) (lf 1812127763)) (lf 3959857203) (lf 53331750412361) (lf 128108474212521)) (node (node (lf 981871590655615122) (lf 1294366) (lf 981871590655615122) (lf 981871590655615122)) (lf 16845856923) (lf 119311441764553) (lf 16443416757)) (node (node (lf 99517413531813) (lf 126459138850916) (lf 99517413531813) (lf 99517413531813)) (lf 17248526513) (lf 139103322218653) (lf 141304358887647)))) (node (node (node (node (lf 1409392645) (lf 3162371) (lf 1409392645) (lf 1409392645)) (lf 30239724199943) (lf 125907840344261) (lf 69825364451359)) (node (node (lf 112711552868493) (lf 3211569) (lf 112711552868493) (lf 112711552868493)) (lf 15906250925) (lf 14631420108) (lf 9003074085041039229124)) (node (node (lf 14295408787) (lf 3309935) (lf 14295408787) (lf 14295408787)) (lf 252230719546621972) (lf 6107603027) (lf 69826438291535)) (node (node (lf 846763051944411276) (lf 126455917625396) (lf 846763051944411276) (lf 846763051944411276)) (lf 12685058221) (lf 6376104027) (lf 2056315))) (node (node (node (lf 7231862348606289805445) (lf 3260685) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 819750800968704134) (lf 56629748359175) (lf 122610245099679)) (node (node (lf 96217938911367) (lf 3211583) (lf 96217938911367) (lf 96217938911367)) (lf 4228243471) (lf 13758931085) (lf 128108608413863)) (node (node (lf 47832446984211) (lf 126453501706256) (lf 47832446984211) (lf 47832446984211)) (lf 279253966913945638) (lf 50583239802900) (lf 811059)) (node (node (lf 52228882882575) (lf 123158724870216) (lf 52228882882575) (lf 52228882882575)) (lf 69823216672815) (lf 53332555816989) (lf 68727732019261))) (node (node (node (lf 13356032135) (lf 3293463) (lf 13356032135) (lf 13356032135)) (lf 97318121824393) (lf 1646665) (lf 53332622934048)) (node (node (lf 2951695242168969035784) (lf 3342663) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 26941055115281) (lf 14027448519) (lf 66527500738633)) (node (node (lf 32437673631771) (lf 136349911810076) (lf 32437673631771) (lf 32437673631771)) (lf 4094124083) (lf 51682885550102) (lf 1859763)) (node (node (lf 1297089471455658000) (lf 125358687682646) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 17114325151) (lf 105181121517887267174711324) (lf 9445872513899808129212))) (node (node (node (lf 9731907717) (lf 3260709) (lf 9731907717) (lf 9731907717)) (lf 12483674284) (lf 119310502109321) (lf 15436906723)) (node (node (lf 12013707411) (lf 3211615) (lf 12013707411) (lf 12013707411)) (lf 3959840787) (lf 53331750363153) (lf 1117020816129196200)) (node (node (lf 1286173) (lf 98967321215016) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 136904298930391) (lf 16712130743)) (node (node (lf 125906229469349) (lf 1884262) (lf 125906229469349) (lf 125906229469349)) (lf 140750240579760) (lf 139103053652125) (lf 9445881521099734106302)))) (node (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (lf 10847144907794660253702) (lf 125908377247941) (lf 69825364353055)) (node (node (lf 918828891648401540) (lf 3326257) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992653) (lf 7315529805) (lf 1892455)) (node (node (lf 10537312389) (lf 3187075) (lf 10537312389) (lf 10537312389)) (lf 134702859460757) (lf 12470404365078758055954) (lf 1648386740299874350)) (node (node (lf 990895282651824268) (lf 139650057355316) (lf 990895282651824268) (lf 990895282651824268)) (lf 16980091053) (lf 8255168603) (lf 8523833435))) (node (node (node (lf 4764803079) (lf 3211535) (lf 4764803079) (lf 4764803079)) (lf 22542605918217) (lf 12027736550504854511622) (lf 140202699579551)) (node (node (lf 1187857) (lf 3326271) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 8707854109071898083468) (lf 9076870068535266394278)) (node (node (lf 47832446984199) (lf 139647641436176) (lf 47832446984199) (lf 47832446984199)) (lf 279253416822489110) (lf 9003002018649834406084) (lf 2056437)) (node (node (lf 3468267126628559306766) (lf 136352864600136) (lf 3468267126628559306766) (lf 3468267126628559306766)) (lf 11732696719070832541742) (lf 53332555767885) (lf 68727664902204))) (node (node (node (lf 40133315338247) (lf 3244315) (lf 40133315338247) (lf 40133315338247)) (lf 792726454291169416) (lf 44535120453641) (lf 141302345490649)) (node (node (lf 936828446616682632) (lf 3260747) (lf 936828446616682632) (lf 936828446616682632)) (lf 11879702673) (lf 14966972615) (lf 136904835916005)) (node (node (lf 10404369013426501156891) (lf 98966650126366) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228341787) (lf 135804653084887) (lf 16712114405)) (node (node (lf 29139809902597) (lf 138552827412566) (lf 29139809902597) (lf 29139809902597)) (lf 105015642808479) (lf 139103053766869) (lf 69827243663455))) (node (node (node (lf 110512261111941) (lf 3211559) (lf 110512261111941) (lf 110512261111941)) (lf 3288702989) (lf 7969930299079227113608) (lf 55531981545509)) (node (node (lf 1220629) (lf 3162467) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 123709085573321) (lf 68726792429613)) (node (node (lf 51131384569883) (lf 123156577386536) (lf 51131384569883) (lf 51131384569883)) (lf 68723570810909) (lf 16711885015) (lf 16577781975)) (node (node (lf 125905692565637) (lf 2064508) (lf 125905692565637) (lf 125905692565637)) (lf 46734412161093) (lf 9298167940976408625308) (lf 9408965512754617893054))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1542504c4330aa1 0x3a505c4390c0e 0xd22506c06d00ee 0xcaa1a0c3410e9a) (w 0xd12190c3210e8a 0x7d4190434985f6 0x1e643f44a0f8256 0x154a509c3b91423)) (q (w 0xa6c0cb4a158a2a 0x1cc429a4a178532 0xf5413b4a198f7a 0x1cc43f443cb8796) (w 0x120637484809437 0x2876039807d001d 0x1f5a50fc80b0cd9 0xc923ebc7db0e7e))) (q (q (w 0x18ec2b147db8732 0x1cdc19d4a218ef6 0x18445094a238d5e 0xedc1058336944b) (w 0x21c444681eb04de 0x205c40e8819103e 0x95c1f84a27800e 0x28ae16780ba9453)) (q (w 0x28b63a687570d7d 0x28be3a587510fe9 0x28c63188627092d 0x125a519c7390aa5) (w 0x28de3178a358c4a 0x15062a487430a81 0x4f42a4c2ed0671 0x1d9c3d387d09473)))) (q (q (q (w 0x28f628a85369477 0x3a51fc77b0acd 0x1f02520c115024a 0x4f42aa4a438f32) (w 0x1d2c2b54a458a2a 0x18a422085658aca 0x291e39e83248ad7 0x280a441c9151105)) (q (w 0x27aa524c7630ed2 0x1f42525c80f1026 0xf4c13b4a4d8e8e 0x19c43554a4f8792) (w 0x16242c889b494a3 0x26fc2c389ce94a7 0x163c4db4a5394a6 0x16344df4a558b22))) (q (q (w 0x263a4dfca5513d2 0x1f5252ac98d0b0e 0x150a52bc7a7100a 0x1f4c5034a598252) (w 0x296e3c787470ee2 0x1e4a52ec7711401 0x236a3cac7950e7a 0x123c41f8a5f9242)) (q (w 0x70a530c0010152 0x1e9c3ea4a6387ae 0xe6c3b48a5694cb 0x29a6405866694cf) (w 0x161c4e34a6b8c66 0x16144da4a6d936e 0x1e52536ca6d0b1a 0x1cd43444a6f8de2))))) (q (q (q (q (w 0x1df41f1834494e3 0x29d61a7831694e7 0x58a53bc4450d85 0xd120b1c5a106c6) (w 0x11142b44a798f06 0x29f63ae878e94f7 0x1f9253fc62d0acd 0x2a0e2a88a818e62)) (q (w 0x27b2542c4150a7d 0x25a2543c9c30b1a 0x1f4a544c9630b1a 0x161c4d14a8b8f4e) (w 0x200c5324a8d9342 0x2176490885c94cb 0x9da547c1ef04ed 0xacc19b4a9185c2))) (q (q (w 0x10542a04a93856e 0x2a5e25e87d8952b 0x2a664a4858d129d 0x268a53ac2ed14e9) (w 0x1e4254dc98b0252 0x1bc63788a9d8eee 0x1f4a412c82510ad 0x1d9c4e748578ea6)) (q (w 0x4a44ce4a9f8eba 0x1d9c4c74aa193a2 0x4a44e64aa38ed2 0x23ec4704aa59332) (w 0x2a9e137848f1122 0x1e3a554c7750f1d 0xbfc1924aab8eee 0x2a0a557c11d155b)))) (q (q (q (w 0xc82269c4cd09a6 0xeb41a24ab183de 0x2ad61cd87d49567 0x224a55bc3d707f1) (w 0x150a449c26f1052 0x1df41a24ab98a42 0x2af611483409577 0xf5c0e44abf879e)) (q (w 0x2b0e39b86889583 0x28fa562c7ab04ed 0x246c4294ac78c7e 0x2b2617d832490a7) (w 0x2b2e24184ab0909 0x9da42cc82910b1 0xe9c1924acd8522 0x2b461118340959f))) (q (q (w 0x1f5a1edc3db04ed 0x145429c4ad38df6 0x2b5e316856495ab 0xd1a56cc79f0fd1) (w 0xd1a56dc74b0eb2 0x1ce429c4add8efa 0x2246448826e95bf 0x992570c7710f1d)) (q (w 0x712571c6e9045a 0xb343954ae582d2 0x2b9e3d687f50ff2 0x99a574c7450fa1) (w 0x2b02575c2e103de 0x286c2a94ac18c66 0x2bbe3c1834695db 0x2b3e17d8769159d)))))) (q (q (q (q (q (w 0x1f02578c3a107f5 0x17cc54a4af38b92 0x2bd60418148952b 0x1e4257bc083029d) (w 0x17044e64af98ec2 0xaf41f84afb8f82 0x44c0074afd858a 0x52c580c11f15ff)) (q (w 0x2c1608f81509607 0x53c0a581131439 0x6460c880dc960f 0x190a584c4b50e25) (w 0x106434d4b0b8b52 0x2c3e1bf8312961b 0x2442588c7390629 0x297e38e848f14be))) (q (q (w 0x2072589c7a70fe9 0x1c4468b159236 0x1a6c14e8712962f 0xe9413b4b198d2e) (w 0x2c5446e4b1b8726 0x2c6258ac48f000e 0xbb41894b1d8846 0x2c8648d88dc963f)) (q (w 0x1542591c72f0d0d 0x178c2d74b258c12 0x1c1c34b4b2782d2 0x2cae38386989653) (w 0x9da596c2ed066d 0x1a221cac3950752 0x20a441343a983c2 0x20a617f80fc904f)))) (q (q (q (w 0x99c34d82971611 0x1a12597c1f70d32 0x9da598c5350e6a 0xc9c19283d90532) (w 0x1d6a599c2fb0692 0x4645564b358602 0x2cde0f08248955b 0x1ef259cc30104ed)) (q (w 0x42c29b4b3b8f32 0x1b6c3444b3d8b86 0x14542a84b3f83c2 0x1cfc2ae87f49683) (w 0x9da5a1c78d0f2a 0xe745274b458f5e 0x2d261fd83f9168f 0x9dc527838d07e9))) (q (q (w 0x2d3620285349697 0x1a5a7c7630f19 0x1a5a40ec81f103a 0x1ce429b481f8ebe) (w 0x59c0e34b51862e 0x2634202899496a7 0x2d5e449891896ab 0x2d664d484051341)) (q (w 0xd125adc4a30f79 0xc8a5aec2311672 0x89c13b4b5f85f6 0x26f459f898496c3) (w 0x2c5e58b826e967f 0x28025b1c1fd16bd 0x22341374b659012 0x2d9e39b8336911b))))) (q (q (q (q (w 0x2da629b87310f79 0x123a5b5c72f0d09 0xe2c13b48dd91ba 0xe8c1c8827696db) (w 0xe8e39887c08723 0x5a42d74b6f8a6a 0xc5a2d7c7ad0c72 0xa641924adf95be)) (q (w 0x2dc6047819e8533 0x1fa25b9c7090d31 0x16fc29a4b758e66 0x206440b800696ef) (w 0x20662e18656902f 0x195a5bcc6390ffd 0xff429a4b7b8c02 0x2dfe0b4849696fb))) (q (q (w 0x2c925c0c7a70fed 0x2e165008b838a2a 0xcea5c3c5c3128d 0x108c34d4b8985da) (w 0x2e361dc896e9717 0xd125c7c3e30ffd 0x1b6c1264b918e8a 0x5940cd4b9383c2)) (q (w 0x2e5e39987c0972b 0x247c42d4b99862a 0x2e6e22589da90b7 0x26225cec4230a81) (w 0x1d6a4bec97d0c12 0x3f25cfc5250606 0x203c4ff4ba182ca 0x203c3c64ba38f1a)))) (q (q (q (w 0x2e9e2e18a3c974b 0x2e8e5d1875d13fd 0x2e8a5d4c07701bd 0x2e9a5d1c7730d6e) (w 0x162457c4ba78216 0x2eae2bf879095f3 0x38c06e84b10a15 0x2ebe2fa8542975b)) (q (w 0x1e425d8c1690335 0x3fc0a54bb38b22 0x2ede0858314976b 0x3d40e24bb986fe) (w 0x25541bf8afa9777 0x15c3c38b030ec2 0x1e1c3cc8b648f0f 0x222c13747879746))) (q (q (w 0x2d5c38e488b9242 0x2c0e0e5865695f7 0x2e8e26382b915f5 0x2be25dec5210acd) (w 0xdb43ad4bbf8ee6 0x2e0c4e6436d86de 0x1adc3b98af9085a 0x1adc3b98bab13b6)) (q (w 0x16c0a347878f0e 0x1e1e3c38a009757 0x2ea5d4c08f1751 0x21c0a84bc1858e) (w 0x2c1e2c88b069787 0x1e1a5e2c7310aa1 0x1d8c3c847879012 0x1dcc2bf8999178f))))))) (q (q (q (q (q (q (w 0x26625e4c7870d6e 0x2c9450047878f0e 0x2e162168b849797 0x2e6a5b6c39716d9) (w 0x2f1c2c88453170a 0x2f243b986b70f0e 0x2be44e6880900ae 0x276a3c3c7730d6e)) (q (w 0x15fc5c2c42d1706 0x137c3fa89cd1402 0x1cfc2bf859108a6 0x1dcc57c878d0f26) (w 0x1e1c35d86b700ae 0x2e6e2c787948f0f 0x137c2294bc993da 0x2d0c39f85910fea))) (q (q (w 0x15c5e4878d0f26 0x1e1c35d86b70ee6 0x71c2718b7e8f27 0x2f1a3faca310392) (w 0xff42a04a318b1e 0x1e1c40989ec9687 0x14842a24bc98f26 0x1e4c4048bc8979b)) (q (w 0x2f2639b86868f27 0x173c51e4bcf862e 0xcfa5e9c10b17a3 0x1e4219fc3b9027a) (w 0x2f25eac7610ae2 0xa441024bd7858e 0x81414883fa97b3 0x2db25edc3250062)))) (q (q (q (w 0x2f761fc83f505be 0x2f7e3e986910645 0x1e543c787470e9a 0x1c241e54be18ec6) (w 0x15dc5544be387ea 0x1d4c14883229553 0x293a5f2c2970fa6 0xfd45ed8be783fa)) (q (w 0x2c40714be98646 0x2fb62e7853697d7 0x2fbe3b085830f1d 0x1dcc36f86750d85) (w 0x2fce1e6827697e3 0x1c8c13b4bf5878e 0x2fe614982e897ef 0x2fee1fc83f50586))) (q (q (w 0x1d8c5fec8131551 0xa4c1c6827697ff 0x158a600c3f907ea 0x15a2601c5270c46) (w 0x301e3c18c058a52 0x30261fd82910641 0x302e1c6839d04ed 0x1f02606c6330ff1)) (q (w 0xc8a607c7990b9e 0x304613982fd040a 0xd1a5edcbdb0645 0x13843964c1380ae) (w 0x1c5c38c8aa6982b 0x306639a86ae982f 0x8e260dc6750d7d 0x13c0a74c1d858a))))) (q (q (q (q (w 0xd146098c1c983f 0x8e260ec569068e 0xd1c1a282c5183e 0x5440138326983f) (w 0x18745094c21824a 0x2e6e4098b9a9847 0xfe41fd83cd1815 0x293c1cb8be8984b)) (q (w 0x70c3138172984f 0xfe408a82c10392 0x30ae282866c9853 0x28740a74c2d8bd6) (w 0xe5c1028327022a 0x8ec4de86eb17b6 0x1cf43a68c211026 0x2f845ed4c2f8b1e))) (q (q (w 0x30bc4cc4bdb8736 0x1dd44ed8433185f 0x1ddc4d68b9b069a 0x30ce3bb89ac9863) (w 0x1d3439e881317b5 0x1abc39b833e97b7 0x1dc436489db1402 0x2db219fc2130eea)) (q (w 0x52c1cc838b1852 0x25bc5f4cbe9184e 0x1d34409823b067e 0x14e219fc58f0e7a) (w 0x309e22b851516aa 0x30cc1a6833f1331 0x26b219fcb9b1862 0x8ec4cc834d183e)))) (q (q (q (w 0x204c3c787630e8a 0x1f45824c1f8b1e 0x26cc1a6899e9853 0x30ce1bf8c0e9863) (w 0x109a19fc33f183d 0x15142f2869308f2 0x4a452c8151064e 0x26ac1a689971842)) (q (w 0x1e3c3a5874d0eee 0x11e62c787950ec2 0x265c5f48c2312d9 0x27ec4ec89ab069a) (w 0x1d343b887750eee 0x204c2c7823b0e7a 0x27ec619895294b3 0xd344d583d1160e))) (q (q (w 0x1d7c3b186f5132e 0x1e5411d8a590f1e 0x204c23c89cb0b1e 0x265c1a689aa88f3) (w 0x1d143b18345160f 0x204c23c8a590f1e 0x2f6c58344798b1e 0x27e43ae878f0eee)) (q (w 0x204c19f858f08f2 0x10b4363433f8476 0xd344d64a598e2a 0x204c3c787631332) (w 0xd0a583c7730b1e 0x1ad61e887f70d6a 0x1e3c3a28345160d 0x2f6e3b988130b1e)))))) (q (q (q (q (q (w 0x2fa613b82e51849 0x42c59f87370631 0x8ec0f0840512aa 0x15a435b83468633) (w 0x2fa45e989508d6f 0xdfc18c4b3f93ae 0x252218ccbe912aa 0x2cfc18c8be91866)) (q (w 0x8241a34319939a 0x13c0128088967f 0x2fa60a7814b068e 0xf1c11d8a010632) (w 0x3fc29c4319879a 0x30ce28a814b183f 0x27cc4e089df080a 0x1b9436f831913a2))) (q (q (w 0x1cfc35a87610eba 0x1d1458386b717b6 0x204c3ca878f0e86 0x1d8c4cc87730b1e) (w 0x163c3b988130f1e 0x53c012814a8633 0x2c1e3af87908d6b 0xc825edc7730dbe)) (q (w 0x4545064c358242 0xcfa506c14f0296 0xaf41fc43198632 0xe5c5b68a4f067f) (w 0xfec1728a4e986f 0x2c41684c3987ea 0x2db461b8a4f05be 0xc9261bcc39072e)))) (q (q (q (w 0x3fc61dc7d50ea6 0x30f629a85390b62 0x14d261fc29707f5 0xd0a620c4050b9e) (w 0x30642aa4c438462 0x311e2198556988b 0x3a624c3c704ed 0x9c1904c139826)) (q (w 0x12f434b4c4b804a 0x1bdc626c0a1096e 0x2834331858d01be 0xd14029804f0e92) (w 0x283617482fb0472 0x81450682351481 0xc941488121024a 0x283611d82fb16be))) (q (q (w 0x2774627cc2312e1 0x31465018a05135e 0x3144629c3511359 0x53c2bc865f0392) (w 0x283411b8053009e 0xfc41fa88111016 0x2db2506c23b15fa 0xd444d68a41045e)) (q (w 0x197c0e48c5098ab 0x13c117814f0af2 0x31540078b6d00a6 0x454092839b1016) (w 0xfe415e8b6c845f 0x26ea117ca0d045e 0x92c32fc6dd0da6 0xd242c6805b0f02))))) (q (q (q (q (w 0x764104814b028e 0xd444d682fb064e 0x8da506c22f13fa 0xc940a382fb009e) (w 0x2d7c56683fa98a3 0x2fb44e64c5596da 0x316630e8a1098af 0x315c4ad894d1282)) (q (w 0x272c28a89d898b7 0x276c21989bc98bb 0x1cd462e86af18bf 0x163432f89ff18b6) (w 0x13c11a814f0af2 0x3fc09081291482 0x315440883eb18a2 0x26b41e783d1078e))) (q (q (w 0xeb416289fd06a2 0x283611d8209141a 0x268c628c2fb15b9 0x316e4e789d306a2) (w 0x27841a88c511349 0x314662d851513ba 0x2a8262ec57913b5 0xc945088c551022)) (q (w 0xf344b28b6d0c3a 0xd041d683cf078e 0x273c1a889a305f6 0xc246288c5d0a2a) (w 0x27fa550c5790b0a 0xf1c62a8c5d9022 0x2fb44a04c61879a 0xc9407f812118c7)))) (q (q (q (w 0x284430e896516da 0xeb417d858518c2 0x256a632c3cd079e 0xc9407f812118ae) (w 0xf346328c6116da 0x155262bc2fb0b0a 0x315c1a04c658866 0x283417d8add1542)) (q (w 0x2b3615f8acc9543 0x2b3262bc0510d85 0xfec192832b05fa 0x2a8462989fc8657) (w 0x276a550c57913b6 0x319e17d83470f06 0xf341e3881118a9 0x284430e8c6298ab))) (q (q (w 0x31644b24c638a2a 0xeb46308c6318b3 0x4a409080ff079e 0x2fb44ad4c618296) (w 0x318462d8c51140e 0x52c07f81210252 0xbec633854b15ba 0x4a42a24c5198aa)) (q (w 0x3146628834098ab 0x316e629831913f9 0x31863a087570645 0xc9a633c7790d85) (w 0xfe2634c7410eae 0x148462a4c6b8586 0xb0c3fb4c6d8ede 0x19b2637c3cb07f2)))))))) (q (q (q (q (q (q (q (w 0x209c0034c71895e 0x31ce3118564904f 0x11aa63ac2970d39 0xeb41fa4c7780ce) (w 0xd0a63dc37318f3 0x2b3263ec3cd067e 0x28346284c7f878e 0x2fa2506cc5b0632)) (q (w 0x9dc172814f143a 0x4541fa83fb078e 0x31f411d814b16da 0x316c17d8a0d0e7a) (w 0x3146607895497d3 0x2902640c6d913e1 0xbec0a78347009e 0x321639e8c838296))) (q (q (w 0x276a506cc5b141a 0x274a631ca0118c6 0x316663189c518b2 0x2b3419080ff0242) (w 0xeb41e883cf078e 0x31f45b683f507f6 0x3142643c73d05f6 0x1af2628c3730732)) (q (w 0x2f5c644c4e909c6 0x22411c829b01c2 0x312c02782770642 0xf3c1e383eb07da) (w 0xd1c1a48147058a 0x318a645c2fb0476 0x4841a483ad079e 0x1be44e68c8b01fe)))) (q (q (q (w 0x1db4643880b0cc6 0x1634550873d0e82 0x8ec50685850af2 0xd1a506cc5b0632) (w 0x1da44ff4c5b846a 0xc645068be91542 0x2fca506ca0d18ba 0xfec1fc838b072e)) (q (w 0x2fa640989fc9543 0x27f25f9c2d31542 0x2fcc5064c638b1e 0x1e14117834097e7) (w 0xf3c62c422f97e6 0x8be1178c59875a 0x4840948c830f06 0x202c642814b01fe))) (q (q (w 0x27fc50682d31542 0x28341698aa11022 0x38464480bc9907 0x312c04482050536) (w 0xfac02782390642 0xd1c37c83cf079a 0x1cf43a0876d0692 0x31340704c8585f6)) (q (w 0x22437b8239058e 0xd2402787490f02 0xfac01382050682 0x1f6c1928327072e) (w 0x313617d8147190a 0x3fc39e8c590691 0x3fc090822f0242 0x16343c2823b189a))))) (q (q (q (q (w 0x15e455086631016 0x28341698bf30b0a 0x2a8440889ff1906 0x1552117ca0d05a6) (w 0x276c62f8aa18a2a 0x115c6174bf3939a 0x25ba5f9c30917e6 0x2fcc617c9ad027a)) (q (w 0x1dcc23c8a4f0252 0x1e54554878f13b6 0x8bc0a5831f13fa 0xb4c1fc83fb072e) (w 0xfec1cd89ff141a 0x318c5f48a0d05a6 0xf6a117c22f18a6 0x804193431f87c2))) (q (q (w 0xb241a143db8eda 0xd24162834688f3 0x19c43564a0d85f6 0x2fa63c08c429553) (w 0xc9a5f9c7810691 0xb1c0e442998532 0xd02621c3df0682 0xc7c1a44c4d857a)) (q (w 0x3166016819e98a7 0x10cc631c6710d5d 0x314e3be8c529907 0x32161e8877d0691) (w 0x2aaa643c43308cd 0x322e3b18c899026 0x372646c2d307e1 0xfe2647c04f00a6)))) (q (q (q (w 0x163c6454c91949e 0x324e2f385429917 0x8be11783531331 0x263264ac2c31689) (w 0x9da64bc14b0b1a 0x27f264cc39f071e 0x42c5f6422f845e 0x32641618b809937)) (q (w 0x327e3a987f6993b 0xf441fc8c7d0586 0xfd45fc83f89943 0xfe25fcc3d11942) (w 0x1b1a626c3cd189a 0xa42a24ca18e2a 0xd02652c1511947 0xc641174ca7879e))) (q (q (w 0x266c1a8898a845f 0xd4c1a689ae8633 0x2c8446243198632 0x26f24cdc411091e) (w 0xbec5394b218dba 0x25cc09e89b09953 0x1f443a7869c9957 0x9dc1ee87f8995b)) (q (w 0xcac1fa4caf968a 0x1d1c3fe432b8736 0x4f44d547fb8ff6 0x10144f947fd92da) (w 0xa6c1024cb19382 0x13a45154cb3805a 0x2f5e0298bd69457 0x15aa5e0c0531781)))))) (q (q (q (q (q (w 0x1d8c5af456b8aea 0x2f563ba8bd4996b 0x1f6a636c57318d9 0x1d3452347db8242) (w 0x2b8e03a8ae2948f 0x2c32595c7651655 0x1d945b94b0d8ed6 0x2e2e3b58b8a96e7)) (q (w 0x320a62ac76f18a9 0x1d946564c838d9a 0xe961d28be4995b 0x134a5aec78116b9) (w 0x1dac58e44d38c32 0x2f962e48b02963b 0x327235bc77f0d6d 0x28345994c9d87de))) (q (q (w 0x2cbe3b18b2e9667 0x1a61ec7691879 0x206c00348239046 0x1e41080069037) (w 0x9ba410c88904dd 0x228c17c426f911e 0x223e45282f89113 0xbe2450c8a105f1)) (q (w 0x236424742f9914e 0x229646d848e9147 0x123a453c8df091d 0x238c24748d991c2) (w 0x147e476851e891f 0x19ca46dc9030ce5 0x240433948df920e 0x238e482867291c3)))) (q (q (q (w 0x1e92339c8ff0ce5 0x249c3d248ed9246 0x240649287a491ff 0x22d23d2c91d0f49) (w 0x247c41e48b5923e 0x21f648f887c907b 0x2082466c91f1199 0x247c4504821923e)) (q (w 0x228e48f88a29143 0x1e92339c91f0ce5 0x248443947a5923e 0x22ae49088aa90e7) (w 0x229240dc9211035 0x248447048a59242 0x20be48d882e91c3 0x21d2424c91b1091))) (q (q (w 0x246c44048759236 0x231648d88c49103 0x147a468c91b11a1 0x246c46d451f9236) (w 0x21de48a887691b7 0x20da463c915118d 0x245444d4837922a 0x234e48a88d29137)) (q (w 0x9ba003c915000d 0x2454453426f922a 0x20e647d8838914f 0x2132421c8fb1085) (w 0x23ec431484d91f6 0x21b647d886c90c7 0x2352464c8fb1191 0x23ec41148d591f6))))) (q (q (q (q (w 0x236647d88d89047 0x211245fc8c1117d 0x230443d48459182 0x2196460886490f7) (w 0x20c2443c8c1110d 0x230442748319182 0x22ce46088b2909f 0x21ba41dc8c11075)) (q (w 0x230444f486f9182 0xbe646082f8913f 0xd021d2c7690749 0xfa464e48c196ba) (w 0x23ee3768b2e87d3 0x2f3a481c7831839 0x1bec34e490583c2 0x15142d887550f8a))) (q (q (w 0x1a2a483c76b0a82 0x2b0c189491583c2 0xbbc58b491b83c2 0xc6c18a81df05e2) (w 0x247e09e8338923b 0x248611587810d85 0x1c44491c2a10fa9 0x98c1488206924b)) (q (w 0x8b43748ae3124f 0x2d761a78a38965f 0xbb418a4bcf8772 0xc9a64ec34f183b) (w 0x2aea65bc1f705fe 0x49c0074cb9863e 0x128c5534cbb822e 0x32f634386890502)))) (q (q (q (w 0x32fe4c68433132d 0x1474660c4351039 0x2362661c5530aae 0x270a662c61b0c2a) (w 0x2682663c9f5080a 0x26d2664c9a90dae 0x27da665c9c90dae 0x24943e84ccd8d96)) (q (w 0x333e29f84b5124b 0xfe2149c2931929 0xfa664c83e907aa 0xfd416f82e51891) (w 0xf341fc4c4987f6 0x312464c82df192b 0x334e1fe854699a3 0xd1a66ac3e907e9))) (q (q (w 0x37266bc783191e 0xc8a66cc2bf0596 0x304417e8cdb8062 0xe9415f82771823) (w 0x337619583fb07ea 0x337e1908cb3033d 0x3386343872f0f79 0x338e28c85171629)) (q (w 0x1cd419081d90d11 0x339629d853501fe 0x339e25c829d0e21 0x1d343e987d50646) (w 0xa5c5624ce98e8e 0x1e3a562c7d70faa 0x33ae3ba87610ae2 0x33b61078215162d))))))) (q (q (q (q (q (q (w 0x3372677c7a70ff1 0x81266ec39b0ed2 0xc8c1928031053a 0x33c63eb87d50ea6) (w 0x304617e8c110649 0x33ce17282df04ed 0x259267ac3ad07e1 0x181456c4cf78772)) (q (w 0x33ee077815c99f3 0x2aa267ec7510ad1 0x149c5934cff8426 0xce2593c7a90c6e) (w 0xf3c1a24d0185ea 0x34162d985349a07 0x16cc683c6050cad 0x342e11082489a13))) (q (q (w 0x2b4a686c77b19dd 0x9b41e24d0f8b62 0xf5c4b043c18782 0xf444ba43c59366) (w 0xce21e2c3c5079e 0x19ec39d4d118e72 0x345605980e09a27 0x201431f83d71a19)) (q (w 0x341e2db8d069a1b 0x109a68bc4b70141 0x1aba68cc4b5006a 0x18443f54d1b8426) (w 0x12e43ea4d1d8772 0x34862208a209a3f 0x125a542c5f11509 0xcda691c63d0c6e)))) (q (q (q (w 0x84419d4d258e66 0x34a64028cee9a4f 0x1fa2695c3cf07e1 0x11144a94d2d8766) (w 0x22a41c14d2f9292 0xf4440a4d319042 0x22ea699c3fb07e2 0xd5445dc3c304de)) (q (w 0x12dc01784269a6b 0x34e631e85649a6f 0xde469dc79d0f81 0x34fe3bd87fe9a7b) (w 0x350615582af0fcd 0x350e15582af0fd5 0x1c126a2c8051515 0x127c6a3c8a31212))) (q (q (w 0x34946a04d498502 0x2252692c2ab0552 0x1a2a6a5c2d91042 0x228c4724d4d803a) (w 0xcda6a8c4fb1a9f 0x11142b14d538762 0xa043824d558efe 0x354e1798d529aaf)) (q (w 0x7420788271195 0x356e1f18cee9ab3 0x357615582a90679 0x1f126afc2ab066d) (w 0x102c5984d6184fa 0x1243574b318dfa 0xabc1548aa89ac7 0x359e1cd83289acb))))) (q (q (q (q (w 0x25626b4c6710d0d 0x2b226b5c39b0732 0x358a6b6c7690736 0x18fc4b94d63808e) (w 0x103e24d840e9adf 0xf0a6b7cd6f140d 0x19c43424d7186c2 0x35d60b081be9ae7)) (q (w 0x23726a6c1e31a99 0xe6c5af4d7789de 0x129c3454d798ed2 0x224c4874d7b8942) (w 0x20145004d7d9aae 0x1a126c0c9ff1aff 0x14842a34d83894e 0x361e37d87d09b0b))) (q (q (w 0x1f926c4c6ff0d15 0x183432d8d8b898e 0x1bfc13e87be9b1b 0x1ed433e873a9b1f) (w 0x2dae5b587be8cfb 0x3a6c8c4ef08d1 0x19c439d4d93806a 0x35d61568d749b2b)) (q (w 0x365e15582ad0379 0x2c8e37f8b231b1d 0x35826c7c01b0499 0x15bc53d4d618502) (w 0x1e0c1a44d998a42 0x36761d687e89b37 0x1f9a6cfc9130e39 0x127c50c4da18f42)))) (q (q (q (w 0x24343814da38936 0x369e1458da591b2 0x14d26d4c17d0b45 0x178c24b4dab8a2e) (w 0x14846aa4dad8bee 0x12cc2134d558ade 0x4746d7c5430a8a 0x181446c4db18016)) (q (w 0x181446e4db38c1a 0x145c6824db58c1a 0x270c31f89629a0b 0x36e64008a8a9b6f) (w 0x2db26ddc4e10ffd 0x30e461b8bdd059a 0x36f63a98326986f 0x36fe3a98ce70fa5))) (q (q (w 0x3706672837316dd 0x125a6e1c3990641 0x11142b24dc58882 0x2b2c21584829b8f) (w 0x1af416482369b93 0xa423e42378d86 0x10ac23e4dcb890a 0x336e66d83249b9b)) (q (w 0x36e26e7c29d0fb1 0x14a40074dd19a3e 0x37563cc87e49ba7 0x1cb26ebc095033d) (w 0x132432d4dd989b6 0x1a126edc4ef08c6 0x24326eec4010dfa 0x377e38184111192)))))) (q (q (q (q (q (w 0x378629b828b003a 0x286637e840b1431 0x1aaa6f1c21b0675 0x196a6f2c4c70986) (w 0x88c1a14de78c1e 0x37ae31a85629bd3 0x1f7435e87930d7d 0x138422a47938ee2)) (q (w 0x15fc3c746b38d66 0x124c2fe4ded8eea 0x4a419245fd8bfe 0x1c42a81408bff) (w 0x37c627b865a9bdf 0x38407180230141 0x37d627f866a9be7 0x203453e4df78c62))) (q (q (w 0x201e4038ae094fb 0xac25d81950141 0x37e06f80e3052a 0x3a0cac7610a89) (w 0x53c08a8df980e6 0x4940a84dfb8296 0x37ee6fd8dfd80fa 0x202c1e583971811)) (q (w 0xcae3b4832a9813 0xb0c5b64dff9022 0x1ddc53e4e0187f2 0x340444a7d8b1e) (w 0x1ad40a5814f0262 0x313464c83f49c07 0x1df466a4e05879e 0x1a3c4924cd587a2)))) (q (q (q (w 0x316e3c08c5a8d1f 0x202c1e88c4d1801 0x382620284669c0f 0x18a4705c05108a9) (w 0x29fa706c5670ad2 0x13c62b4a7f8af2 0x163c3af880698af 0x38461be888c9c1f)) (q (w 0x2be2570c80915c1 0x203c3c74e138eee 0x385e2e486569c2b 0x195a5f2c61117c9) (w 0x201466a4e198b82 0xb2435d823899ab 0x20145c04e1b80ae 0x387e03b81509c3b))) (q (q (w 0x2b82710c0b10385 0x38525c8c7771722 0x47c0cf4e158eba 0x389656d85689c47) (w 0x1152713c6eb160d 0x14a42b4856709be 0x1b40a74e298eea 0x38b608a800e9c57)) (q (w 0x2852717c2c305d1 0x4f450a4e318c16 0x25ec36889829c67 0x38de08a814a9c6b) (w 0x104271cc5b10cad 0x1ffa71dc8171186 0xa641024a2b9456 0x8e271fc3271c7b))))) (q (q (q (q (w 0x1f62720c2c70f02 0x1e843f44e438e12 0x391e17283f09c8b 0xc92515c7531455) (w 0xe741f84e498ede 0x306660c8a089c97 0x39361d683410412 0x393e21986d11422)) (q (w 0x27a728c7730f19 0x1e1c35f4e5380da 0x1dc0a347878d7a 0x19d440f4e55823e) (w 0xb3423c481f8dbe 0x395e290856888f3 0x2fc272cc119001d 0x13943954e5b846a))) (q (q (w 0x1c8c64f8adc9cbb 0x33cc5a44c9f8462 0x17d452b4e5f871a 0x1b7c3c64e618742) (w 0x134c26a4e638ee6 0x1356290853e89a7 0x302a72fce5f1871 0xf5c1fa87fb0586)) (q (w 0x10143444e659692 0x39a667983f09ccf 0x1fe2735ca67130d 0x106429f4e6d9012) (w 0x187450a45818b02 0x31fe63f8b5e9cdf 0x3962738c4050a75 0x1e643f34e598256)))) (q (q (q (w 0x165c2ce85369ce7 0xfd41b58acc8b3b 0x204c3334e7587f6 0x14fc01985429cef) (w 0x39ee03d8b049cf3 0xc8419282ff1b25 0x163c73b4d938a8e 0x1fec16781c89cef)) (q (w 0x182c5814e7d87aa 0x1c8422186bc9cff 0x7dc1904e818ef2 0x3a1631787fa9d07) (w 0x5ca65bc76d196d 0x15a2743c3690732 0x10644834e898efe 0x3a2e1d087d6920f))) (q (q (w 0x1f5253dc77f14f5 0x20143b28e8d8742 0x39d673a83209d1f 0x1fea748c4190a89) (w 0x17d43ec4e938c66 0x372c6e64e958ece 0x1e9c1cf87d29b97 0x324a6e6c7090eca)) (q (w 0x140c3354c938ece 0x159c26f85689d2f 0x3a6e2c7814a9d33 0x203c74ec75d1bd9) (w 0x3a862c48e149d3f 0x1e2a751c081028d 0x12cc2a24ea58ee6 0x1ec0a84ea78a86))))))))) (q (q (q (q (q (q (q (q (w 0x3aae3b183249d53 0x1c42752c6df1d49 0x149c24b4ead896a 0x2b2c2b4856509b2) (w 0x13c3ba857b090a 0x15ee3858202890b 0x53a385c071029d 0x1c41324eaf80e6)) (q (w 0x3a463b58e909d63 0x15bc542c7671509 0x48c5d74eb38a42 0x14842b98baf8ece) (w 0x3ade2be8eae9d6b 0xc5275cca4f07e1 0x4a40a34ebb86fe 0x3afe03881469d7b))) (q (q (w 0x2f0a760c1290655 0x31c43eb4ec38b0e 0x3b1e40886669d8b 0x3aee176834f1d75) (w 0x19a2764c5050cc9 0x10642a04ecb8c66 0x14a407e4ecd8252 0x1c4a767c11505fe)) (q (w 0x14947484ed18546 0x3b5633a869a9da7 0x2ad2318c6310cc9 0xb9c1fd4ab59022) (w 0x3b6602d814e9daf 0x1fea730c7671cc1 0x1f4276dc4d909b6 0x12ac257853f0ea2)))) (q (q (q (w 0x1e6439d4edd8ece 0x3b863b1878e9dbf 0x1e42771c5270acd 0xa445b94ee58dce) (w 0x3ba62948a7a9dcf 0x1dd411b84850d85 0x52a242c6e5088a 0x14846904eeb8242)) (q (w 0x3bb6090819a9a43 0x14d2766c5871d99 0x15cc55c4eef8b82 0x45c7694ab98252) (w 0x3bce40586689de3 0x1e3a77ac0ff028d 0x361a77bc7610b12 0xd026c3c6850b62))) (q (q (w 0x21c0a74ef987a2 0x3bf6409878e9df7 0x3bfe2f387670a7d 0xc9a780c22b068d) (w 0x532781c1290ede 0x3892782c0290066 0x38963c1804f00a2 0x53a783c4930c8d)) (q (w 0x1b945cd4f099c4a 0x2ef63c18bbc9e17 0x35b277bc7771ded 0x20447024f0d8252) (w 0x16443bb8e269c0b 0xbec3b683269e1f 0x7dc08a83269e23 0x163477d4f138eda))))) (q (q (q (q (w 0x3c5e14d82029e2b 0xcea5c7c77d171d 0x11446e94f199466 0x374e3bf85650ace) (w 0xc8a78dc2c30e59 0x2a4278ec1f705fa 0x1e041a14a9185b6 0x16443ae87909e3f)) (q (w 0x1de435e4f218ee6 0x129c2cb848e9e47 0x36663bf8d989e4b 0x2a9a59ac7811669) (w 0x80a793c3b1076e 0xad410e4f29806a 0x248210ec6ab0d5e 0x4344134f2b8cea))) (q (q (w 0x17045b74f2d820a 0x149408e882896df 0x20a61b58172823b 0x3cbe27f8505092d) (w 0x9da798c6d113ed 0x209c792436786ce 0x1f0418a87bf0036 0x2f041a04f338626)) (q (w 0x17cc2f084969e6b 0xc4012825e8be7 0x202c2e489e69e6f 0x37aa79cc7dd1b02) (w 0x7126f5c77b0a4e 0x203c19548299052 0x2bce1bf8af29e77 0xdf43e04f3d8f32)))) (q (q (q (w 0x13dc0e6865a9e7f 0x52c04185929e83 0x7c6f74f43828e 0xc5418d82ed05e2) (w 0x1b8c7954f458a66 0x4fc69381ea9e57 0x2244446882310ea 0x3d2614387c49e8f)) (q (w 0xb3e16784e90e55 0x3d261be8f490625 0x4fc19d804b0aa9 0x3d36261843c9e97) (w 0xf6a7a7c51518c9 0xf346f443db824a 0x201e2c788069bd3 0x240a7a8c58918a9))) (q (q (w 0x202c1fa46b78d6e 0x3d563a180fc9ea7 0xd0a60dc2311835 0x3d5e3c08231079a) (w 0xc9a540ca810aa5 0x1c443e94f598eb2 0x7f45b94f5b8bd6 0x14842b78e909ebb)) (q (w 0x3a46418806a8adf 0x3d7e37d83730fb1 0x1ae63ad86b90ad9 0x37b27b0c4a308c5) (w 0x18043fd4ded8ec6 0x12d42124f638e2a 0x1ffc3a8856c9ecb 0x3da63a885669ecf)))))) (q (q (q (q (q (w 0x1f927b5c3970795 0x28f27b6c7990c12 0x1de43fc4f6f8b82 0x101436b8dc09ee3) (w 0x1db41c58f1c9b83 0x3dd622c86529ee7 0x3dde35f84e108a5 0x11243614f799242)) (q (w 0x12bc34b4f7b845a 0x3dfe18083429efb 0x2b4a2c5c58b0f29 0xe841fa4f8186e6) (w 0x12f415187109f07 0x3e1e2c68bc29f0b 0x52c0a380870b25 0x3e2e0e8865a9f13))) (q (q (w 0xe1c20888c7115d 0x3e3e2f787d49f1b 0x2d0a7c8c5890f29 0xb745f54b4381fe) (w 0x2fae26c866c85bb 0x175a7c9c79f0e75 0x1cc459245d7893a 0x306a7cacd8d0986)) (q (w 0xf4470e4c1b8f02 0xdcc6874f978efa 0x3e662be8a7a9a1f 0x34da762c5eb1d89) (w 0x150c0cf85410ed6 0x3e761b983fa9f37 0x3b427cfc3d11575 0x1d746dc4ed1897a)))) (q (q (q (w 0x37364028dcc9b73 0x2ae2778c5871de1 0x15f47744ab98ede 0x318e3658c629dd3) (w 0x16023c3c7730f0d 0x12b476e45818ed6 0x39b63b88e6c9dbb 0x3bb255ac7691569)) (q (w 0x1b947904eed8732 0x3c763b68f1c9e43 0x36c26b4c6cb1ad1 0x172c50c4db18ede) (w 0x38a60068e289433 0x2cba6e8c7a71ba1 0x1cf46744b2f8012 0x33c63b48cf099d3))) (q (q (w 0x327a6c9c76f1b25 0x20446684c9f8f02 0x2c8e13d8b2299a3 0x143a35cc77f0d71) (w 0x1b12287c5110922 0x3c4a288c6c10e92 0x1b3c67f46c185fe 0x33fe2928db08d8b)) (q (w 0x2cba400c8011ba1 0x172c5984b2f80ea 0x327e1f08c9e9663 0x37226d1c5cb1b45) (w 0x27ba6d8c4830066 0x29d24f7c6d30db2 0x16fc2474dd183c2 0x19c41d44f138b66))))) (q (q (q (q (w 0x197e32f8e348753 0x245271ac6cb0751 0xd4c48d8b4d1a1e 0x3e140cf4fa18dae) (w 0x2c5a7d1c7d71f0b 0xaac1aa80e91ac6 0xcec12483170626 0x3e9610982ed165a)) (q (w 0x3e94124827d0625 0xc5a7d2c21305da 0x9341768fa50026 0x19c410986cf1f4b) (w 0x208448487029f4f 0x3eae46f873a9f53 0x10cc09b8331104e 0x15442a98a11086a))) (q (q (w 0x145420284071f5b 0xc5a7d7c5150a6a 0x14545a64fb183d2 0x3ed63bb878c9f67) (w 0x1f447dbc5b10a6d 0x3eee109833a9f73 0x2d3429c8f2d1e25 0x356e3be8d5a9f7b)) (q (w 0x3efe1aa8357066d 0xabc1558b670d59 0xd4349842696cf 0x3f06038800e8d27) (w 0x19c47e1c4330d55 0x118c2898cd29f8b 0x20147b84fc78aa2 0x20147454f718f4e)))) (q (q (q (w 0x3f2e39a85369f93 0x26c45038ca912e5 0x6d41b24fcd933a 0x4c20acc7a302b2) (w 0x18827e7c00d0012 0x3f4e4528fd191ee 0x3f5624785b90a69 0xcea7ebc8271c76)) (q (w 0x14d27ecc13705ea 0x43a7edc5cb16b6 0x11a27eec817108e 0x3f7e2178b41098a) (w 0x13f27f0c27b03d9 0x49470f4fe385ae 0x1dbc71e8f029c3f 0x16140a84e3d8252))) (q (q (w 0x3f9654883f89e07 0x13dc7f3c1cf0cb9 0x1ec0a34fe98b92 0x109c2a34feb8252) (w 0x3fbe2e48a429fdb 0x3fc64f886d71379 0x1b047f9cebf001d 0x3fb27facfeb0252)) (q (w 0x4740b884930b4e 0x24e208ec76f0a4a 0x3fb64de865d09ee 0x24e27fbc39912a9) (w 0x3fb47fb8ff9839e 0x3fec79c8ff69ff7 0x47452783f9102a 0x3af40408071001e))))))) (q (q (q (q (q (q (w 0xe2c1cc8ff51522 0x3fac09483970736 0x3a08ec5890b0e 0xc9417f8ebd9d62) (w 0x3ce616d81290ede 0x51a7fac7230ffd 0x3fac57e8f3904ba 0x9dc094811d0642)) (q (w 0xc840f7832505fa 0x4763b78129023a 0x4f430e83b915d9 0x3fde112825e9e73) (w 0x109a08ec11d13cd 0x1d6475385451d86 0x4a43b78e83064a 0x4a412e81509ff7))) (q (q (w 0x3fac75e425d823a 0x3ff612c81509d7b 0x99475e808719fd 0x4a408e8ffd03ee) (w 0x33fc12a815099ff 0x95608e812904ba 0x1c45488ff704ed 0x95419382ff001e)) (q (w 0x1dbc7fd83970716 0x47608e8feb0252 0x95649581cf1281 0x9540e581cd1251) (w 0x1de45fb86c684ab 0x24ae27b89bc84bb 0x3f725f5cbeb0ccd 0x19a25fbc137027e)))) (q (q (q (w 0x303267fc4ff0c5e 0xa7c1b34c0d87ae 0x7140cc819b0596 0x11c0a14367838e) (w 0x159275ec339066e 0x11146014feb80a2 0x184c3f24c038efe 0x235c21e4ff78f3e)) (q (w 0x3ff677d89849ff7 0x2a9a7ffc58d045e 0x125a800c6130c32 0x356a801c5090a06) (w 0x1c243e850059006 0x127432b5007924a 0x13bc55350098cb6 0x1c41148264a017))) (q (q (w 0x403e2c489cca01b 0x175e2eb88a711e5 0x6fa323c5a50c8d 0x28b41a35011814e) (w 0x8ac37186bea027 0x13dc49e50158cea 0x3cb424750179382 0x1a1c2518704a033)) (q (w 0x406e0f086710752 0x21e280ec8171055 0x35d280fc1eb1046 0x208c40e889110be) (w 0x1e343b889b29aeb 0x18643f550219f6a 0x23b430487eaa047 0x1c2c00750258e76))))) (q (q (q (q (w 0x1dc43b989faa04f 0x40ae2618b14a053 0x2cb2816cc0b07f5 0x159a817c219076e) (w 0xc5a818c5290f06 0x9c130503383c2 0x1d4c574503584ca 0x40de2bc866c95d3)) (q (w 0xa8615182a1033d 0x16ae07d85ab02e5 0x40e63ac874b0689 0x174e45188ef0ba5) (w 0xc4c18a801b203d 0x33cc04880dca077 0xad4596503d80ee 0x16e47938aa71ce6))) (q (q (w 0x40fe1be83770b96 0x1b5c29c83110d15 0x10bc2a85041880a 0x237a822c6192087) (w 0x411e21984351e5a 0x1b0a824c1e70625 0x412e3bf822d08a2 0x3f7257ac57d15e9)) (q (w 0x180c46e504d81d2 0xabc38e504f8c0e 0x2ce61118b38a0a3 0x414e3bb8341068a) (w 0x2ce61a08b391971 0x41562e7810b1731 0x2c5282bc31f0ffd 0x424081905987fe)))) (q (q (q (w 0x10bc28a8bd10a6a 0x1e04780505b886a 0x41762c385409e03 0x1afa20dc41b024e) (w 0x1e0480a505f8412 0x418e0f08250a0c3 0x52a62ac75918a9 0x234421e50658252)) (q (w 0xd44124506791ba 0x1e643048faea0d3 0x15261a785489f5f 0x2cb2835c5b11479) (w 0x185c60b506d8426 0x162a837c7e71422 0x163c3c7458b8dd6 0x1fda839c77720e3))) (q (q (w 0x52a83ac8090ee2 0x84c1275077822e 0x49c781507986a2 0x41f60938150a0f7) (w 0x109283fc8271ff5 0x163c70a50818066 0x1a647948696a107 0x421628e873a9e53)) (q (w 0x154a843c11f028d 0x1de470e5089826e 0x42361178984a117 0x5325dfc6e5177d) (w 0x3d4007508f822e 0x16ec2e688dc81eb 0xcda848c81d1fba 0x153c19e509396ea)))))) (q (q (q (q (q (w 0xa2c343509598c6 0x84c59b50978506 0x209c46b50998d9e 0x427620283a8a137) (w 0x306284fc1df04a1 0x40740354c198866 0x10ec09f8c44a03b 0x1e6c2dc87bc988b)) (q (w 0x1cf43a68322a143 0x15a47058148a147 0x429e1d68340a14b 0x1efa854c05708a9) (w 0x76418d50ab8f32 0x282439a8fc2a15b 0xeb46d987e8a15f 0xdcc1bb83f11122))) (q (q (w 0x42ce091814aa163 0xc4a85ac6b51ba5 0x15422a50b783c2 0x42ee2e08dc0a173) (w 0xc4a727c6091c9d 0x1c5c3f250bd85de 0x16e46d550bf8c1a 0x1aa412650c1880a)) (q (w 0x353e6a784fca187 0x43160f1840d0d11 0x431e10a843b18c5 0x2072864c3551ce5) (w 0x3c62865c88d0422 0x165c3de4f198426 0xddc3df50cd8f36 0x5741b250cf8f3a)))) (q (q (q (w 0x434e2008462a1a3 0x57a86ac5bf0cb9 0x222c43f415f86be 0xf3c1fc50d7843e) (w 0x436e28a8fdaa1b3 0x3a2a86ec0290a81 0xc4a745c8110bde 0x4847c450df84f6)) (q (w 0x438e202891aa1c3 0x3f62872c72f0d59 0x1ec84350e78426 0x43ae09f881ca1d3) (w 0x1ab2876c21b1889 0xc4a877c2b10572 0x2152878cb2d047a 0x2f0a879cebd000e))) (q (q (w 0x15f477d50f58afa 0x7843388fa4a1ef 0x29c62028a709f4b 0x15b287cc7590ad9) (w 0x43440e50fb80a2 0xfc025824ea1fb 0x12482650ff887a 0x145450a85512203)) (q (w 0x4c0f18250a207 0x40163199004a20b 0x3d32883c4c90aa9 0x4fc413509ba136) (w 0x442e71d8534a213 0x123c20885971b55 0xec550510d9196 0x443e10a843b049e))))) (q (q (q (q (w 0x360e2058d830a69 0x2aa463184cb0e3d 0x24646ab8d69047a 0x3f52631cd65121e) (w 0x1cea7eac8cb0822 0x77460b51118b32 0x3752889caa90492 0x18642a891158996)) (q (w 0x229c47985d4a22f 0x446e24685d4a233 0x1f9a88ecf4d0aa1 0x123c8288d830e5e) (w 0x360c452511f9232 0x1c741b289110e6e 0x224c0ae8da10f42 0x1f0288fd11f10ca))) (q (q (w 0x448e2dc91218f36 0x10f288fd11f1fa5 0x449646b848f2182 0x1bfc3df5127904e) (w 0x44ae2058534a253 0x44b61098fd91629 0x44be4ad8c85128d 0x295c4fd8bf31365)) (q (w 0x44c63b4839b078a 0xd22899c35d111d 0x27ea89ac781079e 0x44de64283490f02) (w 0x71c33481691e5d 0x25ca89cc6331016 0x44d64fc89b1226a 0x93412882a90441)))) (q (q (q (w 0x35ac7a98a06a277 0x256c1cc8a46a27b 0x27aa1a1cadd0686 0x1324451513da27a) (w 0x186430d9130a27f 0x450e025824ca283 0x33c61cd881119e1 0x44a27b8c3d71ee1)) (q (w 0x44a63098f27212e 0x45160f6826b111d 0x451e3ec87970fc9 0x8828a4c79d0f7d) (w 0x3f840f6824f04d2 0x20444b4514ba276 0x45361cd8d2b07f6 0x453e4d88ca712e5))) (q (q (w 0x123c8a8c8872275 0x269a8a9c6a90996 0x1a9439d51559016 0x456667d8364a2af) (w 0x452a480c9010e75 0x206c411887f10f2 0x41e47f0824ca2b7 0x208c83f88790426)) (q (w 0x26c453389b2a2bb 0xe641e88f52a2bf 0x25444d489e313ea 0x9347f0824e9ea7) (w 0x458e15c83c2a2c3 0x459600a845d1c75 0x267a8b3c1670385 0x257c4ce8993200a)))))))) (q (q (q (q (q (q (q (w 0x9bc45751699316 0x45ae13e826f870e 0x45b66ea84cb154d 0x18643cc90db091d) (w 0x1aac89d516f8c26 0x2a9c44584cf10fe 0x45c612682510552 0x375450882b922d9)) (q (w 0x45ce0ee8248a2db 0x23440788d950879 0x132c24788dd104e 0x45d60248dd50f32) (w 0x26844b190051385 0x45e6775895aa2ef 0x37ea8bdc2351c59 0x37ee6788cb10b1a))) (q (q (w 0x1e041a38cdb22f5 0x279a8bdc2fb1592 0x45f64cc86791bf6 0x337a89cc3d72271) (w 0x25028bfc1210732 0x202c71986670c66 0x45fc4ad912f1532 0x460e8bf894ea303)) (q (w 0x141451a5181a302 0x202c67f8a1f0cce 0x264c5aa899f0b1a 0x2f442dc91752302) (w 0x16c42a88a1522fa 0x103433c85370942 0x287e28a8539080a 0x237443888812295)))) (q (q (q (w 0x3eb48a54a359146 0x1e644cd845d0866 0x33fe247888710f6 0x4582567c121159d) (w 0x452a7d6c73b0666 0x19cc46f8871110e 0x1a9c76c9160a2eb 0x10e44cd85990e76)) (q (w 0x1044465887b0a2a 0x3b668bb858d0942 0x45d439d85991469 0x3eb251ad15b01e2) (w 0x3eb646f88790b32 0x934353915111bd 0x1cec46a88e2a2a3 0x45de2468599087a))) (q (q (w 0x9328bec1ed0491 0x10cc1098e3b003e 0x10bc58a5185a2ca 0x1a9c8b05187880e) (w 0x1664465873b10f6 0x38ec4cd841101e2 0x26c28c4c0490942 0xfec1cd8b6d189a)) (q (w 0xb4c4cc89e718ba 0x462462ec01f04a2 0x154421c8433142a 0x1a8c7fb51898a2a) (w 0x266c07885990e76 0x10e48c4801522ca 0x154402484a10866 0x452a8c4ca150a2a))))) (q (q (q (q (w 0x230c465887d10f6 0x317662e918b8822 0x3174203842f1469 0x317602484a10a2a) (w 0xe6c4d3917b13c9 0x45ee89a8ab50ed2 0x26348c6c58d029d 0x1cec3cb917b1326)) (q (w 0x3c409a88c30ce6 0x5422e91650822 0x16c48c48c5d00b6 0x14542a880490942) (w 0x132c8114c5d942a 0xcd4199917720ce 0x459471d801f049a 0x12840248137230a))) (q (q (w 0x209c4118faca2f7 0x459428a8407230e 0x12840248137230a 0x154462e917b1f5b) (w 0x2ad262eca150a2a 0xd1c4f68a070e8e 0x2ad68af82fb190a 0x2ad44cf8ef91315)) (q (w 0x45a42199130956b 0x232409a84111f9a 0x3f844388879102e 0x124127824d003e) (w 0x44c476c89eca2f7 0x4d47e6916914ce 0x5422e916501e2 0x16c455a820922f6)))) (q (q (q (w 0xfea76cc0490942 0x2ada898c39b1022 0x44c450389731016 0x462653389eca2f7) (w 0x3b1a8c7d17b13d6 0x267c4af858d0c66 0x463c4c9898d133a 0x38ec00f825105a6)) (q (w 0x38cc09b8fad22ca 0x12842d88c5d1db2 0x285428a85510092 0x7c861843c98bb) (w 0x237467f88d1080e 0x15440248dd50996 0x26ca67fca150a2a 0x1db473a8ac922aa))) (q (q (w 0x3d4c0908eed0732 0x381c4a24ed9a25e 0x3b644c9899f1316 0x3d4e54391789db3) (w 0x3dae1fd8f6b07f1 0x319a7a9cf531016 0x27b44f286e10cea 0x10b48c08f53136e)) (q (w 0x2632633c5150aa2 0x267c4a2895f2272 0x824861cc671326 0x7c128824d05a6) (w 0x4dc7d691851c76 0x16c467f8ed91c66 0x14542a880490942 0x33fe62e85b9142a)))))) (q (q (q (q (q (w 0x4dc2658dd51db1 0x5422e91651336 0x31745e885b919fe 0x14dc29c84a10b62) (w 0x285428a85510092 0x83c5534a1f943e 0x2b3c4d94c5d8872 0x32a44b74cff92b6)) (q (w 0xd6c39d4ca9935a 0x11747d68a34a273 0x14545048407085e 0x408a51ac0490942) (w 0x7c265824d066a 0x46148b28e3b20ce 0x232a7d6c049026e 0x3a46208918b1d22))) (q (q (w 0x305c88981dd1979 0x444e33886a90e32 0x2aa43f5820f0779 0x4d439d87a12226) (w 0x22fc413867101e2 0x12428a8f1320ce 0x2fcc4a951138b66 0x408c1d6917f128e)) (q (w 0x15448898a0b0996 0x19e42e185b10a2a 0x22341699172a2ab 0xec41db833507e2) (w 0x3c4c2659023075a 0x455409b8827103a 0x14542a880491ad6 0x451a8aac5c30b82)))) (q (q (q (w 0xfc44608745052e 0x408c3c083ad068a 0x444c50584cb132e 0x16c428a85511316) (w 0x26742e189450742 0xb5c83451138b82 0xedc19a888d03ba 0x196c81181d10762)) (q (w 0x3c4c43584c30996 0x38cc09b8827103a 0x154402491552226 0x444e2e18a150a2a) (w 0x45fc4ac8a6712b5 0x1014889899922ab 0x12842d88679081a 0xba2889c5c30b82))) (q (q (w 0xfc41de8297054e 0x1da41d68361228e 0x44d481187e5017e 0x282c26588b51d22) (w 0x10444cd81351186 0x15447d680491c76 0x132c3549066916b 0xb4c1f883ad0fd6)) (q (w 0x5400f8251049a 0x15440248d6b116a 0xbec3ed48b59332 0x3eb6897915f1d23) (w 0x9441698d8107f5 0x4dc8b28e3b003e 0x35ac8aa876d1f5a 0x154402484a10b62))))) (q (q (q (q (w 0x170c2e08a150a2a 0x25143d38e8e9f5b 0x2674747c99f132a 0x444c51a88b51f5a) (w 0x16c428a8551142a 0x170c2e085b30942 0x145429b8539143e 0x19e48bf8954916b)) (q (w 0x279c4cc85c30b62 0x3e0a50fc8b5045e 0x251418c880507a2 0x28d68aa899d133e) (w 0x1b0a50fca1f1479 0x45fc4a84f83846a 0x2b3e56789549f5b 0x3e42c982011bf1))) (q (q (w 0x1f6c0a58321028e 0x2b3c4a381211dda 0x26c207cc54b0ed2 0x3e43b689591d22) (w 0x16c429687851f5a 0x287c2e085c31ad6 0x22d4117835113ce 0x1e5c6ce834481f3)) (q (w 0x2fd41a248b58e8e 0x28f407c8998943f 0x16ec2e68b1481f3 0x4c6c74acf8212) (w 0x4c00d82509b1f 0x3a4606a806a9b3b 0x269c4a3881115e1 0x1fac65089e4a227)))) (q (q (q (w 0xc94408874d0eae 0x444c19a8213187a 0x10b43b4839b1ada 0x328610485150aa2) (w 0x26c48bf876d1591 0x3752889cd6b12b2 0x444c2e585b922a6 0x93402485b101fe)) (q (w 0x3e488180130036 0x285428a85510612 0x45fc5f383f0a25f 0x35ac4ac8cab0642) (w 0x44bc19683351422 0x367412682d31942 0x3fc88180130036 0x285407c85330b62))) (q (q (w 0x20444f34be78612 0x14cc1cd8c3d1943 0x16344e04c3d8a2a 0x2b3c0a5842f225f) (w 0x2f9c2e78c3d13d6 0x285407485510092 0xc2407c80ff0a2a 0x30f611789e697cf)) (q (w 0xffc2474be797ce 0x454e15c888ca28f 0x37545088d3d0702 0x37fc4d3515f981e) (w 0xb5444651739ada 0x7ec6fc8592a2f3 0x25a475c814b028e 0xc9417f83212262))))))) (q (q (q (q (q (q (w 0x9428c5c7690736 0x462c16991919756 0x45cc719832103b2 0x152c29687850736) (w 0x464e18480f901fe 0x10cc3548dd51381 0x32c28cac23d2276 0x458433c86831676)) (q (w 0x163402d9195049a 0x12429a814b028e 0x465650a85150aa2 0x284469e8d6122a5) (w 0x46544f591539baa 0x32ac7888cb0a32b 0x7641908373181e 0x51c2c6805b04a2))) (q (q (w 0x457c4f54f118296 0x6848ca8f1122bf 0x21fc29a83091bde 0x207441188791036) (w 0x285428a85510092 0x461c19a8ad89e23 0x21e420283ff22c2 0x14542a880491046)) (q (w 0x454c4e05195942a 0x12440e8535232a 0x454e50a85150aa2 0x270412783351421) (w 0x163402d919522a6 0x14d450a814b028e 0x464c788915f0a2a 0x74024904d103a)))) (q (q (q (w 0x285407485350aa2 0xc2407c80ff0a2a 0x1cf41a44f1197ce 0x28441b983ad1592) (w 0x269c8b989eb1486 0x2f9c788822f06a2 0x2f9e18480f901fe 0x3c460ed827d0635)) (q (w 0x2232696c7a11a59 0x123a8a9cf111a86 0x1fac3f484cb0f3e 0x1cdc84b9164a2bf) (w 0x76c18b831b04a2 0x454c8af83bb111a 0xa0412851539a5a 0x461c1d88ad8a327))) (q (q (w 0x7840ed8e3b144e 0x124176813714ea 0x14e42508a150aa2 0xe1a8cbc5150a6e) (w 0x4666345891b0516 0xffc8c390471f25 0x466e0828515080a 0x467600e840522b5)) (q (w 0x46528cfc5db092d 0x465628a855108ba 0x1c128d0cbe71331 0x241418d91a38516) (w 0x77c8cb51a583c2 0x12848a9519794ea 0x209c40e85370a72 0x285428a85510092))))) (q (q (q (q (w 0x14542a880491bde 0x1d4c50f5153942a 0x1c243ea89ad0e8e 0x20443eb89f10eca) (w 0x46a61e783f4a34f 0x7848d5c373234d 0x454c1788317062a 0x46b628a85370b62)) (q (w 0x77c20691ab0635 0x14dc2d88539235a 0x123a8d5d1970a2a 0x93421c86a91fee) (w 0x102c0a3805b2276 0x2454687891aa35b 0x7848d68d0f8a6a 0x469a8d6c8110a2a))) (q (q (w 0x469e4aa83a10bde 0x206c43f91ad0216 0x3fc7968105021a 0x285428a85510092) (w 0x46be219913aa35b 0x46b48d551b188ba 0x46ce06a901ca35b 0x9f414491b584a2)) (q (w 0xec43d087ec8513 0x132c2668289070e 0x20744568f4d20fe 0x3e862028fa08fdb) (w 0x7847d383130fda 0xc4a8dbc2ed0f66 0x223405481db0512 0x41fc83683b70762)))) (q (q (q (w 0x466c20884890936 0x20744208f2d1196 0x46e61768105021a 0x289a8ddc3b11c89) (w 0x1c428dec2ed03b6 0x12643cb87d50eca 0x2b6446f85d50e76 0x9f412483350426)) (q (w 0xdcc1c387d704f2 0x16c48dd91bd0626 0x74c8db91b90a6a 0x22b48d68e3305da) (w 0x207446b88f510d6 0x42c08681051e5a 0x154402488112356 0x46843d98a150a2a))) (q (q (w 0xc5c178915295b3 0x145429c81e1081a 0x46ae0f091bca343 0x456a56ccad913cd) (w 0x934219801b224e 0x163402d8209131a 0x262c0a581470682 0x449c46f51ad81fe)) (q (w 0x1cec3518d8f104e 0x132c8d683350662 0x28446ea8fdb075a 0x264c4ce80e90f32) (w 0x15440248be701f2 0x449e56c8a150a2a 0x46b62dc837722d9 0x16c22e912f029d)))))) (q (q (q (q (q (w 0xd041698209049e 0x26c44b983cf07e2 0xc541b991ad225f 0x154450a82f1026a) (w 0x145429b85390942 0x37542dd8386a36f 0x22a489d86a918ba 0x3c4444688211102)) (q (w 0x93412882ef0552 0x77c00a83170636 0x128450a85510092 0x46f628a85370a72) (w 0x76c8db91ad13d5 0x454c1788317062a 0x14dc29c84a1237a 0x168a8d6c5150aa2))) (q (q (w 0x6c426588dd0b72 0x1e645088dd51fb6 0x12743cf88dca36f 0x411c29a846b0e76) (w 0x16c4e0842f2336 0x27ac0a581470b1a 0x41440e80ff0a2a 0x3f6c8b651bf821a)) (q (w 0x46fc3cc91231a5a 0x7840ed830f0622 0x12408681051bde 0x145450a8551235a) (w 0x16c8d789c09fb7 0x27ac0a581470b1a 0x37bc43f8fdb236e 0x434082881d1036)))) (q (q (q (w 0x154402491ad01fe 0x22327edca150a2a 0x45b6508837d076e 0x3c8d6c0ab00b1) (w 0x66c0cf8165011e 0x19c29a893d0b62 0x82410987ed08ba 0x9f4128824900b6)) (q (w 0x25cc4ac81d3070e 0x46ac189837322da 0x235c43588ad2376 0x42c0868f2d103a) (w 0xbb409b919701fe 0x2b648938fdb1c66 0x28542a8842d0092 0xd4c4c947ed8a2a))) (q (q (w 0x1fb65f387ed045e 0x206408481cb1bdd 0x132c46c4ad981d2 0x1ccc5ba87e52266) (w 0x220c505913a97cf 0x3f6e4288855114a 0x223462e88812275 0x6a432d5127849a)) (q (w 0x1aa46a887eb235f 0x46ba8dbca0b1412 0x22948d7d15f0986 0x46dc89d887f110e) (w 0x504696912705ae 0x34146a185bf1fb6 0x6c6ce824d0a6a 0x2b648818013003a))))) (q (q (q (q (w 0x3a428a85510092 0x126c27d4fdb942a 0x194c0e791950986 0x170c40c88eb0a6a) (w 0x1544024904d104e 0x3f6c50a80e90a2a 0x236448b905089f7 0x84c2df87eb0996)) (q (w 0x93429a8d05066a 0x4c00e801b1b3a 0x285407c8fdb09f6 0x13ee3f685150aa2) (w 0x3f6e5058a091335 0x46563d083550fd1 0x170478988b3070d 0x10bc7c651b7a32a))) (q (q (w 0xbc418a9195236e 0x15440ef81db22a6 0x46842df8539167a 0x3e3628a85370b82) (w 0xc5c17891bd22a5 0x46bc7894f8d9f1a 0x126c8af51538b7e 0x14d432b86530352)) (q (w 0x4147968def22a6 0x15440248f8d021a 0x9227c6ca150a2a 0x468619a838704fa) (w 0x1fac10584cb0e39 0x45b48d0906d165a 0x22b48dd91ab0626 0x434796881d1232)))) (q (q (q (w 0x3e341768137232e 0x154402484fb167a 0x13ee3f68a150a2a 0x50426588591e25) (w 0x1243d08d2d0fca 0x7446a180d29f1b 0x214c45e886b077a 0x13340a0865b104a)) (q (w 0x3c4c8a9915f0986 0x454e7c685bf0092 0x3d0c4978d6d1261 0x444e889899c9263) (w 0x350e6a182b50495 0xb5c21e86a90495 0x350c44889311e82 0x33a6a1c6490fd6))) (q (q (w 0x6a40da889105ae 0x22944678d430776 0x196a6a1c04911b2 0x24c46a181cd0986) (w 0x454c42c81412226 0x16c42df85c11f1a 0x5c00d85351a0a 0x3a47ee8013003a)) (q (w 0xd4407c8ad901fe 0x154402484fb06a6 0x1e143f68649142a 0x13ee28a854b0a5a) (w 0x25541ca8a6513cd 0x1fb64f887651402 0x278c4fa900512d5 0x44bc4f549319352)))))))))) (q (q (q (q (q (w 0x281c7cf89b094cb 0xbbc44682a70fda 0x16ec2dc873b05d6 0x10cc8c388e30b32) (w 0x76c40e88231c76 0x16c428a81df03c2 0x1eec38247ed8942 0x46c471d8905212e)) (q (w 0x209c40d890f10fe 0x12429b85390942 0xc6c50a85150aa2 0x350e1a983170e6e) (w 0x22a42dd85b9070d 0x3c441548821224e 0x350c00a824d04a2 0x1fb418b831b05de))) (q (q (w 0x12429b85390942 0xd4c50a85150aa2 0x231c21784108fdb 0x175447788f31146) (w 0x10cc20848f38942 0x22a44578673118e 0x16642dc873b070e 0x238a457c4a10a2a)) (q (w 0x10bc21988c791b2 0x230c21c86729a87 0x1cec6a184111336 0x3e3625088f30f72) (w 0x88406882d9049d 0x221c04680a903a6 0x20e4421886d1132 0x116447188db11be)))) (q (q (q (w 0x35241cc43308ba 0x210e127806b09f2 0x27b44ba88111921 0x1d9434e8a570e12) (w 0x210c1698a651262 0x23a4054808d03a6 0x20f4418883b10de 0x1a9c46188cb118a)) (q (w 0x19bc41c91770822 0x16e4457873b04da 0x14547c6848d0b32 0xdcc25083fd0b62) (w 0x350c46c89008cdf 0x238c39d4831885e 0x230c46484390f4a 0xdd441884111336))) (q (q (w 0x76c3378c9b0b76 0xc5c18a81d903c2 0x1fb400182f1026a 0x12429b85390942) (w 0xd4c50a85150aa2 0x251a337c4fb01f2 0x2a1c0a547a58742 0x172c2dc88dc8fdb)) (q (w 0x20ee16b91789073 0x20f64db85ef1291 0x26a44f18e0712a1 0x23a60eb9010915f) (w 0x20ec154901d0499 0x42f2480c81d111a 0x3654110493186ee 0x44ea532c26d06b6))))) (q (q (q (q (w 0x11748ce4d95a03a 0xde43e150058866 0x82455a50bd8f3a 0x454e64289aca25f) (w 0x122488d51779332 0x11ac03388e8a237 0x17541368361093a 0x23d42cc88ff06c6)) (q (w 0xac415981bea2f3 0xab415581bea32f 0x40428ced1970492 0x582808d19d077e) (w 0x19c0eb90110b36 0x1cec177830f2276 0x10cc823883922f2 0x3cb428a8551085e))) (q (q (w 0x21ac42f88411172 0x43440d887f103a 0xaea8bcc5330216 0x407405288430352) (w 0x468640d882d049e 0xab415581d7037d 0x22348d082ad9076 0x207441a808d10d6)) (q (w 0x46be06882d8a343 0x210c12291b789f2 0x9b40ac83650352 0x1cec35386a32342) (w 0x175404685990b36 0x20b440e8899106a 0x12488d907f1036 0xaec0d480d482b3)))) (q (w 0x296127901d014a 0x58439d86a3055a 0x217c47f8ced111a 0x4686024881d10d6) (w 0x68c8d9d1b3049d 0x1cec1b286a7035e 0x11bd8092 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(82,674375867328486783309149406847327218692040371526002851844),(111,8154397711225463095432),(122,85222151471236),(124,3407744426338527382975780057587732),(142,123159597981865),(172,5282253577056708785629699164044651943475556304522183173587304315213540106649074810884),(175,10404369016175280226331),(177,1270082716897075218),(200,53198529038822694076924040),(202,9187451443338951557268),(270,727940178971584252433408524294),(279,15099961385),(283,609136625549358428175966994566),(298,711654512695975969),(302,77077544414117043620905126),(311,4575067281746162974748),(324,9500652770470268365874115103216712745535425003524),(329,1148555909729329329),(332,1098977826827509908),(336,1067474069576982676),(342,539055123357958855306588304439779222847514),(359,16040902799),(366,7674633757517367353480),(380,15089697890763104739346),(396,1116992775226073129),(399,140200551833772),(400,103366241058964),(405,140754468380820),(415,140750240473255),(416,12752183462),(417,470472529963214960432337895452),(420,135252682399925),(435,8191345248066774188180),(438,9076897086833086128283),(456,103915996954781),(458,139100905914525),(465,68725651431484),(466,1153060604975915181),(468,3837386693623106936873),(480,1432213954964668446),(482,105011816611870),(485,17114325164),(493,125906229543045),(500,1153061709319946429),(519,11953868506667541897220),(525,120960574890117),(572,1108016912255041711),(576,69823140833611887920095368),(578,75264155684704446714396840),(583,224306412503116),(617,38387453479846891496267846),(618,9003002018649968648388),(637,415986241059241028724246356009),(647,123159329702032),(648,1071984270166769830),(655,14647120165776485146642),(672,990910679573102740),(676,544969643463712790),(690,122060287959238),(693,123709488226505),(695,1031442526463664276),(701,71637304344289428509073540),(704,8449622216635707965641),(709,1153058409174278345),(718,52232909922324),(725,116010960257179),(727,9408830389920510238877),(745,29017651170518961356374044),(747,307037240588872628475169177628),(761,121510330744989),(766,1135030266232471708),(767,1098995419684708530),(792,8302025743848535875743),(803,9371954918371362455710),(815,1035937876733272169),(823,27916242340565821042510839920348962836),(825,213861857525859),(830,37782953708079925550268453),(839,5192923331761572835453108523466949),(841,1049450876786745509),(857,1076488417469587590),(858,1769605),(859,70427898954381372840886440),(860,619043772936270750636528255154),(864,125906229469331),(866,495452590638030889),(888,9187577545777181286569),(901,14496899207),(963,9187550532977523703905),(969,9408961004756541432034),(970,140754200363224),(978,1139514621787815964),(1003,1153060608667254972),(1005,134152566751389),(1014,1143995677669064776),(1018,8301953676907440758941),(1021,1153061708313116862),(1022,8486322015906839584791),(1024,9408979025203169960124),(1027,140204444647649),(1035,213856219611140),(1036,436900846605959197),(1037,216055242866692),(1038,218254266122244),(1039,1121526065091354820),(1040,213858904293420),(1041,222652312633348),(1042,3318039),(1043,224851335888900),(1044,67103426629303007033049230),(1047,3252489),(1048,171522917990551467650971406959234030977074),(1051,3285261),(1052,1783494178157273166),(1053,1783457341564592145),(1054,9335047906772287815708),(1057,16874467857841361336077452936488073803923860088168153908035588),(1058,3350799),(1060,3252501),(1062,3318037),(1063,3350805),(1065,3252503),(1067,9445872510601272983731),(1068,3350807),(1069,3186971),(1070,3219739),(1073,3318043),(1074,3350811),(1078,3318049),(1079,3350817),(1081,3219749),(1082,3252517),(1083,3285285),(1085,3350821),(1086,3186983),(1088,3252519),(1089,3285287),(1091,3350823),(1092,14757656497436332810258),(1093,216057927548972),(1094,217707194990636),(1095,14905230450026009223186),(1096,222105241501740),(1097,224854020571180),(1101,3285297),(1103,3350833),(1104,14351828127814722674706),(1105,213861052039244),(1106,216060075294796),(1107,220458121805900),(1109,3219773),(1111,9408866353288936079388),(1113,3350845),(1114,1130504123730354270),(1117,4648863265240255922206),(1119,3350847),(1120,127006345191596),(1122,3252549),(1123,3763586205431351590988),(1124,3318085),(1126,3187015),(1128,3252551),(1129,3285319),(1130,3318087),(1132,222657145061452),(1133,218259904036963),(1134,217709342736460),(1135,224307217989731),(1136,216060880781411),(1137,222108194734179),(1140,3211674829497327034980803783666357532620881926),(1142,14757962780698666025018),(1145,20605062413339159585956242541011763204),(1149,76171514145718916993065096),(1151,15053110685878018850874),(1152,141569428867590886150781606559958345760772),(1153,69521204589670400959856808),(1154,32644834507256671550906388),(1155,567041827846181644974490099772),(1162,3984965149812410720297),(1165,31435797858561011640344617),(1166,148569731631282299384419745798),(1167,3210012722792375926815),(1168,8560329705973257527465),(1169,77380587633871627382128813),(1170,77380587633871626778149068),(1171,574473093641759578005508784260),(1173,109957673000977),(1176,562982392772861988),(1214,9371909852130196578344),(1229,30226466255621554296102916),(1247,119305065463880),(1271,1035953266741813289),(1284,463922444504809545),(1285,463924093772251215),(1286,135252212621487),(1287,846776247090651269),(1288,69827377741886),(1289,572025878461472799),(1290,51682885672982),(1291,779213455781740692),(1292,68726255427661),(1293,69825297276990),(1294,13490077833),(1295,135252212596908),(1296,9408812373322977894598),(1297,31435871654542306642804758),(1298,572025878662799391),(1299,172880058922302473808577337630568917024772),(1300,855787294636171401),(1301,631423777164660390964994629766),(1302,1071984270166614182),(1303,1153061708313116883),(1304,1121531562716569781),(1305,51682885394454),(1306,41210692803466421460003798491108548636),(1307,140202833862860),(1308,3210012722792375951391),(1309,9445881522748330311893),(1310,50583374045204),(1311,1148539965267435730),(1312,12147925126),(1313,69827377725500),(1314,391859901523484703),(1315,135802303979668),(1316,134702322122872),(1317,141303955292256),(1318,9445872512251077689564),(1319,12819202207),(1320,495453140528439366),(1321,119305065365576),(1322,977380080823631924),(1323,1148557009576755388),(1324,9076838540034976899143),(1325,633900564749459787656670986364),(1326,16712130686),(1327,4095636601008770613294),(1328,27203708975703517581926405),(1329,140198404112526),(1330,5963278512146756822074980332527622),(1331,140204712886453),(1332,1148541614937571544),(1333,1148541614803320991),(1334,119303454752840),(1335,1153058408301666473),(1336,3837377677628765970468),(1337,140200014921887),(1338,544965795038658580),(1339,74357498236005668642955430),(1340,118210252169394),(1341,1040450275608510665),(1342,139104932864183),(1343,1108009217821393055),(1344,572017632124526614),(1345,572017632124526662),(1346,9335025395928628043977),(1347,1144033610820223048),(1348,977367987001032734),(1349,9445881522748867313852),(1350,977381180335259702),(1351,837769048171552933),(1352,12483698857),(1353,252231819058339855),(1354,7969952819276588228756),(1355,76473782561661419192287373),(1356,977366887489404956),(1357,819737051435286580),(1358,1121530463204868279),(1359,139104663568468),(1360,47834460635158),(1361,139104663273524),(1362,9999908916),(1363,3320765255823988736044),(1364,495453140528439334),(1365,1153058410180837559),(1366,1098981675319402643),(1367,1098995419684708499),(1368,846776247359185044),(1369,135252212596799),(1370,66497044965358805392474164),(1371,140754602557599),(1372,120960709206197),(1373,140200484724914),(1374,104465886945415),(1375,100616656642183),(1376,140202833338510),(1377,468429891147554852),(1378,77380587606836832189685934),(1379,1148536666665402527),(1380,1098981675453816980),(1381,8560262140434176327816),(1382,105015844151461),(1383,28110661603829374198628358),(1384,104465886994601),(1385,1153060607593250925),(1386,47834460618772),(1387,1013428677844189343),(1388,240188780514314419970999754758),(1389,14161469606),(1390,140200014921894),(1391,3136252768095167610900),(1392,140204444647640),(1393,1040442026653720711),(1394,999919524471087246),(1395,77380661402825826122817742),(1396,1153060608667254963),(1397,1044934630963486856),(1398,572008835561537558),(1399,118209782366374),(1400,140754468339869),(1401,563017030140600349),(1402,118210990080145),(1403,14497161361),(1404,136905708339413),(1405,4095636594410358423596),(1406,12617900199),(1407,86321663099012),(1408,10537312390),(1409,436900847075713053),(1410,118757793005701),(1411,1121531562716602584),(1412,138554371514540),(1413,9371954918370892693659),(1414,8560320698775009566884),(1415,4611938249146934525981),(1416,373831758179115028),(1417,9445881522749001547998),(1418,3320765255821304053764),(1419,2140029502323630850052),(1420,76171329691790631067287748),(1421,139100905971886),(1422,76170886956420413016080517),(1423,270246767659229220),(1424,109959283810345),(1425,563007134804353069),(1426,572010484829143110),(1427,1139531116677685405),(1428,76473561146694288360972484),(1429,9335097462319832735908),(1430,279253966913970214),(1431,8523422693281852891271),(1432,563007134804648013),(1433,9076897063191639744660),(1434,75566866777478066511241399),(1435,31435797804513967284232230),(1436,1148522370866446505),(1437,69827377856604),(1438,436895898602479645),(1439,135252212596775),(1440,51682885673030),(1441,990910679572062229),(1442,140204578291884),(1443,105016045330589),(1444,140749300818077),(1445,1153017173662490781),(1446,454914145604223049),(1447,1153058410315186357),(1448,3394583746320766631956),(1449,999903583431549085),(1450,8412616116498780954676),(1451,201764276387884),(1452,8412616117598292582454),(1453,563017029805252677),(1454,4464503913093844607007),(1455,1098981675453816996),(1456,1040433780048076967),(1457,9003042535651304448173),(1458,17249017982),(1459,31435871591491361701224486),(1460,563009333223923732),(1461,4612172464368527114300),(1462,12685058222),(1463,563003285440069692),(1464,8117414155483744444549),(1465,9335097462319832473764),(1466,69825297104947),(1467,436895898602676292),(1468,77078245480485829578571935),(1469,122602056810528),(1470,108308070047826),(1471,927853684095951003),(1472,9445881522749001547966),(1473,572010484829167686),(1474,963879730187870293),(1475,6715317457704702353462),(1476,252231819259592726),(1477,8560320698775009263749),(1478,86869941936183),(1479,9408965508355497320607),(1480,1148554808674205879),(1481,30528070422134867198525448),(1482,8117414156583860076691),(1483,68725651243059),(1484,4612100382582213353492),(1485,16712007905),(1486,8449599696438547349637),(1487,75566940623001156706558099),(1488,7748434239113395339411),(1489,4095636596059961507884),(1490,1139547611433173224),(1491,436896998315434013),(1492,936835043887792261),(1493,1212425),(1494,67707446857794294348103816),(1495,1139529467276443805),(1496,8117553784115361456276),(1497,1121531563521933513),(1498,1769493),(1499,3136216739298148761629),(1500,4612068855185597153309),(1501,999886538451083406),(1502,999917878962200759),(1503,136904701550793),(1504,113260906021007),(1505,118760746066068),(1506,67626274054214),(1507,1121531562716496053),(1508,486445941139071012),(1509,1143967637505196102),(1510,9002984003701568995476),(1511,4686017978109585170463),(1512,562997787881611284),(1513,562997787881807901),(1514,136904768676053),(1515,113260906135695),(1516,1026918033095172228),(1517,136904701681880),(1518,140750240522385),(1519,5192923331761572817436508843057330),(1520,77380587629359780008001717),(1521,9445881522748397494460),(1522,572025878662602781),(1523,2576098779594782961546606078746642),(1524,1040435979809603759),(1525,1153045214430691535),(1526,562996688168656916),(1527,1153058410315129045),(1528,1121523316177813670),(1529,127006345191605),(1530,12819292332),(1531,26296165952668867930267652),(1532,9445881518896482418832),(1533,1153052908998426768),(1534,136905574064343),(1535,136904298913973),(1536,140750240465053),(1537,8523409192380991725769),(1538,1108004270018969747),(1539,972895730301067411),(1540,1148541612856877204),(1541,12685000861),(1542,9445881521099733999775),(1543,572025877857533981),(1544,9003038032051945513128),(1545,9076694401208206639236),(1546,139654017376430),(1547,38387490413869084560539692),(1548,3837386689776091471910),(1549,8781695141208258961583),(1550,270246767659229204),(1551,81919321194564),(1552,1098997068482363525),(1553,572025877991710751),(1554,140749770719389),(1555,68915412937760300121620500),(1556,118760745967749),(1557,9445746396616225038537),(1558,9445872500154570481865),(1559,100066162040855),(1560,9371765743541136334889),(1561,118753094967364),(1562,103366241058973),(1563,140749636362385),(1564,140750106124433),(1565,77380587606836832189718676),(1566,6442917929),(1567,140753394696365),(1568,4612140928724500029469),(1569,122058073039007),(1570,3837386685925653004295),(1571,463922444504735766),(1572,140750106321041),(1573,103366240837765),(1574,17181368495),(1575,74959230559260181256658999),(1576,851279843899187285),(1577,140200014946476),(1578,972894630655205555),(1579,9076843046387410083975),(1580,8117414159882394960005),(1581,127005875388551),(1582,2089311044680134223620899460161575),(1583,117661166788679),(1584,124807187701924),(1585,67793183675686473214771921759121055785),(1586,463918595878494230),(1587,20097665970327085614139122871127074403129986973724),(1588,124806717800596),(1589,140753528930479),(1590,118211795779765),(1591,9445881521099733590188),(1592,9445800442560801079501),(1593,1013430327178879174),(1594,73752924623199418436657316),(1595,3837283095438514528273),(1596,17181409343),(1597,17180385341),(1598,1153056756819443887),(1599,9002871398865464369329),(1600,125352446599209),(1601,463926292795432998),(1602,17114259637),(1603,3837386685926861209608),(1604,1121530462735106231),(1605,136904298651829),(1606,12752224305),(1607,792725353370058887),(1608,140749300924575),(1609,9335065929974743187604),(1610,140749770719407),(1611,1013408882137563188),(1612,16980091054),(1613,562996688168853533),(1614,544968543952085012),(1615,1153061707843035311),(1616,17249050720),(1617,73752444949314401467441285),(1618,9002984002601855647877),(1619,12282282143),(1620,140199879688222),(1621,9297978755151536250903),(1622,77380587570812985120686244),(1623,77380661402821424854696095),(1624,9298185943824139460677),(1625,125355601207437),(1626,1121499673590669476),(1627,1031423831812767891),(1628,140200014921900),(1629,14295408774),(1630,2109620692289712716710386317246500),(1631,8486403092793753395252),(1632,14647106647829904506884),(1633,14647138180724011745284),(1634,1824010081726464031),(1635,9371972920119111884869),(1636,8412616117600708796470),(1637,8412670170691841892436),(1638,126451958227045),(1639,42540427933790804668009347026909831378),(1640,139103321907345),(1641,9003002017000365129797),(1642,17114833079),(1643,64986515114354796263473287),(1644,860283745827127432),(1645,1098981675319574661),(1646,1153060608130064552),(1647,68916889132202542184505492),(1648,4612172464368527310884),(1649,3136320334185749331972),(1650,56826191711672146827321412),(1651,130307430523045),(1652,9445872512250003554485),(1653,140754200223957),(1654,31131979875570177766735876),(1655,9445881522749001416894),(1656,9335079445721897148584),(1657,12483698833),(1658,12617908287),(1659,7822131125818600448055),(1660,69825498669118),(1661,10404368998033204142103),(1662,1130538760897487046),(1663,9372085499664435429404),(1664,279253966913716243),(1665,135252212596895),(1666,53332421550148),(1667,572010485097168925),(1668,572010485097603104),(1669,48851238468251133071095738901568192518),(1670,140204712845471),(1671,42540427572269088490159276236447588393),(1672,373832857690759190),(1673,4501496501875354673202),(1674,7674777876553733906572),(1675,887303695062114436),(1676,1067478469435760805),(1677,3837386691973973729321),(1678,572017632325591071),(1679,77380587633871627382005948),(1680,9408812373323179221193),(1681,122609976574111),(1682,571987942693019695),(1683,2066283061725517496327),(1684,1148557009710989502),(1685,103366375375007),(1686,69825297080351),(1687,7932996253789706584092),(1688,2250764014361342476316),(1689,9298276029015122174128),(1690,4648863266889523363870),(1691,125357748953229),(1692,972895730905170079),(1693,68725651243067),(1694,68725651234845),(1695,9408965508355497582782),(1696,69827176046639),(1697,30226798351064124178899015),(1698,1148557009576886460),(1699,4575283472122610548780),(1700,4575283472122811891761),(1701,261235719509737488),(1702,3984965149810598518789),(1703,3542180230654153293840),(1704,3320778767723590647824),(1705,571989592027619366),(1706,1040453574143418569),(1707,1639378441399271473),(1708,25390246441303524251942918),(1709,9445881522747390484639),(1710,252231818991230998),(1711,2066283061726054572070),(1712,68725651152941),(1713,468430992672219143),(1714,468430992873758767),(1715,9335151479123860553876),(1716,544994935452770340),(1717,103915996545052),(1718,139100503318676),(1719,9298163434072474353694),(1720,11732696752056516853790),(1721,486445941273698372),(1722,1048257536285724293920558600276517646350991364),(1723,14610258205025279508553),(1724,139100503318692),(1725,468429892825489444),(1726,37480722140567033904218156),(1727,17249050750),(1728,17248010364),(1729,3837377684775725842509),(1730,9003002018100078477460),(1731,5192923331761572236401782127566916),(1732,4612154448318535409700),(1733,572024229194244175),(1734,572024229395554336),(1735,3837174991453258162181),(1736,3837359659931050491912),(1737,66498779337639292866560134),(1738,3278351118597758130621298061032606787629531140),(1739,1807992606000289103894),(1740,127008023158985),(1741,118210252169397),(1742,3837174995301750185989),(1743,1783486482179801134),(1744,69826370846779),(1745,68725181653069),(1746,4021840617514677665836),(1747,4021840617514677665853),(1748,302085782737004513073710735381),(1749,50583642480708),(1750,139103053660317),(1751,604183655912936430039030988932),(1752,574473094970082794893888102536),(1753,1824027674583752780),(1754,1783495277937418316),(1755,8228216240753963761694),(1756,1148557009912430780),(1757,77078245480477032680317118),(1758,1130537659036631188),(1759,633901773675243376237606232229),(1760,54708505568571483967103049),(1761,99516809453716),(1762,981902929958609095),(1763,1040453574210543817),(1764,574473094970082794893887996036),(1765,574473094970082798742581878982),(1766,140204712960173),(1767,76473782561661418051313829),(1768,4464566959640202780692),(1769,1040453574210543748),(1770,69827377872990),(1771,8117490733720443977873),(1772,139654017458350),(1773,3837359659931050475552),(1774,4612154448320548937801),(1775,32946918275626545650696196),(1776,2211030262614319319231187575676989),(1777,3800281511003225767943),(1778,468430992672694351),(1779,436893149621911583),(1780,1107986125593895081),(1781,1148538315999994054),(1782,140754200223925),(1783,1992383480595044417540),(1784,436900845800652817),(1785,62871669684270893469147278),(1786,9445746397715736682697),(1787,9445746394416597770399),(1788,110510717608068),(1789,564568668108869364577133568069),(1790,118760746164357),(1791,139103321890964),(1792,1153052908998598837),(1793,65289816579496121080184976),(1794,139103321907359),(1795,140202833535133),(1796,3837377677628094857224),(1797,1035941177416278153),(1798,609136020865042665328319463561),(1799,140204444524769),(1800,14610384289870383587374),(1801,136904768659639),(1802,139104933036248),(1803,563003286043754525),(1804,563003286044188704),(1805,131404995559591),(1806,1148557009711120574),(1807,118759403692165),(1808,855780147139395729),(1809,990895282651758725),(1810,972895729294057607),(1811,1121531562515169481),(1812,9187514495383337762963),(1813,14496702599),(1814,99515802632324),(1815,1076457629264707728),(1816,436896998315253782),(1817,423386199433338911),(1818,4464575992129231691817),(1819,14496997523),(1820,121502545199136),(1821,30225949719762040749342724),(1822,8412674663849934520452),(1823,73752887527039391577047172),(1824,9113515823514512384134),(1825,76473782561666368001245357),(1826,69825297104955),(1827,104466222522513),(1828,959370086871089300),(1829,104465417216157),(1830,453117490250211826354417614911),(1831,453124442385452955703035224137),(1832,1153058410180968679),(1833,7527046278734169563268),(1834,10537279621),(1835,1108004270019092678),(1836,99516339626118),(1837,9187519006128649724039),(1838,131407076384942),(1839,140748159950993),(1840,140204712829085),(1841,1153058410180960485),(1842,1153061707238858909),(1843,3837377684775725768740),(1844,104466222629009),(1845,9408830369026970452008),(1846,1148555360644874430),(1847,572004987136368662),(1848,454914145604149268),(1849,69827377872958),(1850,1153024870847832212),(1851,136904298971356),(1852,9003002018649834406021),(1853,118758598484101),(1854,1153061707238989983),(1855,436899747228540957),(1856,9408884439714182586569),(1857,1031427680908943508),(1858,9445881514501254799550),(1859,981888634763567250),(1860,1040450275608510662),(1861,139104060448925),(1862,9445872513900345000093),(1863,76472675468734936373428252),(1864,43866146631948389887044361614792900612),(1865,9445881514501254660255),(1866,9335178530960543547549),(1867,9445746397715736682641),(1868,1108004270019068111),(1869,16711950484),(1870,140754468937943),(1871,16980582615),(1872,139104933036245),(1873,11342610577),(1874,9445854496202428293336),(1875,9002984002601856114836),(1876,118758598410373),(1877,1121499673456427156),(1878,130307430326444),(1879,14497161351),(1880,1044931881915957383),(1881,1139528917520589001),(1882,139102651064477),(1883,14430052487),(1884,103365905580191),(1885,4612230984222426505236),(1886,688320656035441644330211852306),(1887,11342610567),(1888,140754468642997),(1889,117111478624404),(1890,9445872500154570481852),(1891,1139534415682830552),(1892,8302034753247350726857),(1893,9445881507354093682847),(1894,1031445275242733749),(1895,118209647952019),(1896,16913375373),(1897,8449581680389965119635),(1898,9003056070092773687460),(1899,140750106206353),(1900,66495569108723922335334428),(1901,1153061706366836926),(1902,9445872495206566863053),(1903,572025878730129458),(1904,1153058410315055285),(1905,1108007568822436055),(1906,9187586568371612352681),(1907,9335097462319832506541),(1908,127008023060627),(1909,14496997533),(1910,120958427046042),(1911,563003285440184388),(1912,125908377215123),(1913,1148541614937571536),(1914,1114133),(1915,140754200207543),(1916,17114259622),(1917,14497161385),(1918,1121531563521876184),(1919,9335065929974743187652),(1920,127005875388585),(1921,123709353525384),(1922,14497128581),(1923,9371954918370355814558),(1924,118761685704839),(1925,136904701649097),(1926,139102516601013),(1927,136904567234743),(1928,2066274053976775532564),(1929,1837521980522930254),(1930,15101141161),(1931,810740302977540228),(1932,31133308234806516242522134),(1933,139654017433777),(1934,1031427681311695017),(1935,1040435979809603750),(1936,139104932913353),(1937,9408911461862038323398),(1938,1837528577726980174),(1939,38386715538020300621275180),(1940,604186074354943536044875022504),(1941,1040457421293019305),(1942,1842018980395655174),(1943,123709689569481),(1944,126451958227017),(1945,20771662123343139749479963945970319366),(1946,927845989125062799),(1947,792726454291046533),(1948,69824827285535),(1949,139104932503700),(1950,572025878662783005),(1951,563017029805056045),(1952,436900845800644625),(1953,9150593984538441056401),(1954,1886474563802468113945743834931206),(1955,136127403299347969266239420352513815232516),(1956,4612100380382988746797),(1957,3210102794784923336711),(1958,12027736547755672788998),(1959,463918596079820822),(1960,1121513419298078901),(1961,68008755867380384027705372),(1962,1103479775576621203),(1963,127005875388591),(1964,1098994319703179412),(1965,5192923331761572794916313897599148),(1966,9335097462319832539309),(1967,9335178535359059173437),(1968,4021858626415561875526),(1969,1153061705090981983),(1970,1067469673342738564),(1971,77078097870495646521802942),(1972,1130538761300148439),(1973,140754602598576),(1974,572025879535558743),(1975,563003285574426644),(1976,1148557008704356511),(1977,125906632220841),(1978,3579091739247060246597),(1979,4990047236500344315685013342699654),(1980,40878466961410820634091620507504132230),(1981,74357498236005667703169159),(1982,73753035317191154398240964),(1983,1107989974488637606),(1984,1153060607592603709),(1985,74357498236005667501957255),(1986,8744783632612264747156),(1987,123708548391060),(1988,9150593984538441228436),(1989,87046238103985947683291152),(1990,1115167943809529880737083957033292312701272068),(1991,77380587633871626576560285),(1992,140754200363221),(1993,572011034853392434),(1994,4685909891720273322016),(1995,140204713033911),(1996,127008023134409),(1997,544758907139085352216846114964),(1998,17181311037),(1999,17114259634),(2000,5192923292768438699446070352977961),(2001,77380587534779238151594132),(2002,257522661737708708588855566374),(2003,31133566349611409837727780),(2004,4021840609816753848364),(2005,15053092659383337893938),(2006,8412706189046654468124),(2007,314474552489432276285918879799),(2008,3726494533608875917317),(2009,454914145738465353),(2010,1153058410180968631),(2011,121501739794452),(2012,633901773896676370955582980116),(2013,3800281511003225923606),(2014,2048763556029139360751868812107782),(2015,274752016621166630),(2016,92918531563652),(2017,4058752127208774099017),(2018,4058752127208975425609),(2019,40545916528959928319303275651009159238),(2020,1148557009039884445),(2021,54432000286740),(2022,9297726534876007923742),(2023,954862087519248519),(2024,118479379334138030998536222),(2025,38084705520614419095715870),(2026,8275532633525984684235518795907076),(2027,20771215885574268217015515326938398724),(2028,391843957598109715),(2029,17115838926879937729609419262651834372),(2030,1918587496001439842308),(2031,3837314627233714348040),(2032,10773348927599706152964),(2033,831924723608170158329017245737),(2034,140750240563369),(2035,436899746758762513),(2036,563003284634443793),(2037,999917878961578119),(2038,900799096821612576),(2039,572025878662840349),(2040,125357748330601),(2041,92918665855108),(2042,77078245480481981489201327),(2043,69826371084375),(2044,79171347030045),(2045,15053002574194771812358),(2046,14497161256),(2047,15101141049),(2048,38386900045993434027507756),(2049,123709689569425),(2050,9500730840775140449233157662932253350397340696582),(2051,77380587633871626241147053),(2052,53332622811168),(2053,240187571441019956135555612716),(2054,1044935730676441223),(2055,16711884884),(2056,15970602004301745459540337303011604117229171062798858917642246),(2057,9076870068535266042022),(2058,9076870067985376010409),(2059,9298059812248247607377),(2060,27203967239144242988359686),(2061,901257829137551587253078556713),(2062,2656412220204165152772),(2063,30224768984008543076139012),(2064,9445854496202494558262),(2065,572017631654699070),(2066,544472392338743929706584993514618278592562),(2067,118758598393988),(2068,136905774579814),(2069,27203819656181702929203204),(2070,140749300940957),(2071,4685936896273862271023),(2072,999917878961954963),(2073,3726494533608876089364),(2074,1044931881915957381),(2075,1153045214430683344),(2076,14161526967),(2077,2028389530096798342708507990704134),(2078,837764648178663557),(2079,2576175532784245092756994428166197),(2080,299614134230816775455837233205),(2081,423386199232208969),(2082,572004986935435337),(2083,247617931981227831982626873365),(2084,3726512549656854413357),(2085,8560329705974398263431),(2086,1918587497101152796676),(2087,1783478785128718412),(2088,1648378493358686257),(2089,1121500773102223529),(2090,4612068857384821760029),(2091,77078245480485829779841196),(2092,222854899623056136557652131844),(2093,309512818436001998365243531293),(2094,990909029500354708),(2095,9076870068535266394151),(2096,1071983720276615337),(2097,31435797804513967284232200),(2098,14497259701),(2099,30830929165428868883472390),(2100,36573843213834234657816612),(2101,121501874036756),(2102,3800308533151081603113),(2103,2576175541549621358743060123844639),(2104,1153058410315284705),(2105,1153058410180911287),(2106,1148555360645005502),(2107,14497259667),(2108,36573843430010865532084232),(2109,123709353427077),(2110,118761551102085),(2111,30830486416546749686530052),(2112,954875284611965077),(2113,139104933036257),(2114,549493036447842323),(2115,10537205893),(2116,423386199232012307),(2117,1148557009174192318),(2118,15100870713),(2119,118761551192200),(2120,230282539858673816226593030148),(2121,4685896367175817945126),(2122,2454426608218827128124894301577254),(2123,468429893160902701),(2124,31133566349611409837785129),(2125,30830597097011191943839748),(2126,31435871794169839217975337),(2127,31434137584033785293373445),(2128,68726725238869),(2129,135802303979684),(2130,609136020532996765652872659092),(2131,12282282047),(2132,1035941177416278183),(2133,69827377856572),(2134,743126927623495700),(2135,4058752127208505663561),(2136,29245592082809698603881568951685464108),(2137,14497259677),(2138,127008492945623),(2139,3726512549656854413353),(2140,1035941177416278159),(2141,54708505568571484302647369),(2142,563009333223710749),(2143,572024229798355023),(2144,563005484866117705),(2145,164639622820452109744181124223959992377532282474577948),(2146,3837377684775725506565),(2147,4464575992130506661895),(2148,572025879535263803),(2149,143617668984422448746939432964),(2150,68726725271643),(2151,68726724976693),(2152,46857761528237877659098425386554589202),(2153,3837377674879584247878),(2154,436895898468458528),(2155,30829748429675369062522886),(2156,140749770719391),(2157,563017029469773901),(2158,8117540287059636330629),(2159,2213861519564692922413),(2160,74961665921338911348826269),(2161,257522056684579654858208354345),(2162,554003234286264358),(2163,3800421123141765767187),(2164,11342684293),(2165,14647106637931078631428),(2166,468430991934283783),(2167,468430992672546863),(2168,153522700824964436900501135401),(2169,1744440747405905885262942849515524),(2170,118210990252180),(2171,14430052521),(2172,1108007568553853107),(2173,9076798001593969614983),(2174,14647097629632178044934),(2175,6612323053149102333850735174090793),(2176,2619671861042086060036),(2177,28412966877247168575610884),(2178,31435797804511218035236869),(2179,427889798859579414),(2180,15089828495700107870212),(2181,2028468767025094827517420203196420),(2182,1010189298707624892906248667140),(2183,257522661221330479463602135047),(2184,441403896880578610),(2185,623988276918683072838372851740),(2186,572025878461669447),(2187,572025877991931983),(2188,37480242601799905253621788),(2189,12839492374438441771036),(2190,807167736690847856388574085126),(2191,350521272111656759660538240724738656163632997490716954155179808358418),(2192,68725651497020),(2193,68725584339004),(2194,8275532634131037903363990971015174),(2195,77830261101491778691125758663104042795388234125869062),(2196,1416267481562991595131506756624639025998192695),(2197,454914145604223053),(2198,17115636078020264207270655277385433092),(2199,66495569216810313392226343),(2200,139103321890992),(2201,14905252968024146075666),(2202,9297974232858734542878),(2203,855784546662072422),(2204,441397847553171506),(2205,5963285945831437142463892603076614),(2206,76169337213690457744998428),(2207,1751952487889862727),(2208,626464157476661997781056610358),(2209,31434690999862946835791879),(2210,8194816467083355486296141260275716),(2211,15052948534847936733253),(2212,68726724984891),(2213,3278607011270598256519489436786753319976615940),(2214,9334876759546456178718),(2215,1134998373884411934),(2216,17281992431297859792873893784402853894),(2217,17114243126),(2218,68916889100670195148488732),(2219,4501505510174120886311),(2220,46857761528237877659098425386554589207),(2221,141574414324436284450127576055788496535556),(2222,90552450311710188447025648397249481345985767320633348),(2223,15053115172981817532478),(2224,5922721126019670882801484392628228),(2225,11732696745459447185438),(2226,30225949715258441121996806),(2227,855786744209186958),(2228,54406311020664021645164574),(2229,4575067281746364317724),(2230,980486899120903332527761449013),(2231,15053115190025522962517),(2232,77830991941532481580265816858798378814708060363227142),(2233,1139510221459947574),(2234,141574414324542747898042865095279531573252),(2235,17113202740),(2236,51838616717331892708469894914105543181532214055480435475115819014),(2237,8301850081467332263966),(2238,48518931464353143871941288642551791620),(2239,1026941673467609245),(2240,310374076073312088063960247287919577464860),(2241,68917036850270319936274460),(2242,1159778963275878535142117317719323794070454278),(2243,1825632291587963895034968969199622),(2244,9335061428571990900832),(2245,5132063712668711749993217747845150),(2246,15101141128),(2247,66497598592862099438567454),(2248,5460704650968820949028),(2249,32947065759492297493610504),(2250,69825297096763),(2251,3468199576482506596378),(2252,430137516931621567235323891701198342094876),(2253,21103259213192929372145870189560504326),(2254,2109603348433855028797310392066074),(2255,1139534415615606988),(2256,50728882658244050360707890140445703322119861269391008124574306175923441558184985217826820),(2257,1639378441399271485),(2258,7383104136294748703212583885545492),(2259,1139534407494189084),(2260,140750106321055),(2261,21102670951508460364754357702486966276),(2262,7305658338148032249991),(2263,6166050604727432058633913649692680),(2264,400189345227719233163686481308197662785542),(2265,9500652770469437436107568274426499716190048403460),(2266,9500652770469437436107567669963589908875461050372),(2267,30694924227900528349235575870138683225902189477896),(2268,778585565934411567406711171688613817108348085493913788422),(2269,69825297080375),(2270,3368402738916328706797417139606773919164409798673600429050073440160153604)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69e0eb81a701a5 0x69c0df80d7014d 0x1cbc1b186ad047e 0x20744358841237a) (w 0x35e136804920fe 0x1cec80e86a7049d 0x6a40da836101aa 0x12483f871f01ae)) (q (w 0x1c7c35640d784da 0x68c1b246ad84da 0x6bc1b241a38352 0xb640d180d1036a) (w 0x8f412286ad0e5e 0x35e8d0826d01ae 0x56424584a9093a 0x23ac0ed830f0622))) (q (q (w 0x41fc40e88991232 0x3a402488f52236 0x33b4480824882b3 0x6be380828e8347) (w 0x3040d740c7818e 0x94480e80c7037e 0x20ec0eb90108183 0x9a41df80c1018f)) (q (w 0x22e4177830d0346 0x41fc40e886b1082 0x20ec1aa81be8183 0x407412480c90186) (w 0xc4c39d91510d4e 0x17542cc859b0182 0x30688d907f103a 0x5840d180c7051d)))) (q (q (q (w 0x210445c82ef061a 0x31e40e886b10be 0x9f439d86a70491 0x6fa0d7c38711fe) (w 0x924061c0c90186 0x1cec8a886a7203a 0x6d61ad835506b2 0x129c0638313035e)) (q (w 0x564060848b0952 0x23d46f7911b20fe 0x3a440e88ad121e 0x69c8cb40c18092) (w 0x21ac052823f02b3 0x75c6ba40a5903a 0x2234052883b0556 0x23439d879d02c2))) (q (q (w 0x217c41a81db061e 0x296074881d10d6 0x21fc0d3cbab2275 0x14542a880491036) (w 0x10e447180a5142a 0x16e441c84c30996 0x3fc8bc80c10b96 0x20746f78f2d06a6)) (q (w 0x124074810d1046 0x42c50a85150aa2 0xab40ac824e814b 0x1cec2d087a3111a) (w 0x461c0ed830f011a 0x116482383ff2362 0x37bc085851508ba 0x21fc40e886b106a))))) (q (q (q (q (w 0x3a4024810d1036 0xc443e280d68183 0x226448c81db061e 0x3a4024907f103a) (w 0x68c1be81ae81af 0x6d40acc81d115a 0x41fc06b80c70626 0x122c24d84a3094a)) (q (w 0x14d40608e3b0912 0x37bc7968353014a 0x15440748049021a 0x2960858a150a2a) (w 0x166c136835511d1 0x35ec2ea919900ce 0x2d3487188392276 0x14542178433080a))) (q (q (w 0x784456886b1082 0x41fc3dd911a8183 0x14cc48a83a91236 0x3cb447a810d0216) (w 0x3fc0f081a6818f 0x294086881b10fe 0x1544024835309f6 0x14543378a1501d2)) (q (w 0x68c140919081af 0x30407f81e11ad2 0x3cb447a881b10fe 0x42c0868def103a) (w 0x1241a984fb014a 0x19bc50a80e90aa2 0x407206bc0d70a2a 0xd6459b824d0186)))) (q (q (q (w 0xbbc1898a6506aa 0x2940f080c101ae 0x207440d88f510fe 0x42c0868f2d1bde) (w 0x19bc07484fb06a6 0x285428a85510092 0x3065678534814b 0x30e28a842f200a)) (q (w 0x1fb206bc245235d 0x440c06181a7a2ee 0x154402480e901fe 0x882061ca150a2a) (w 0x10bc219848f110e 0x19e48c08998835f 0x172c2dc81af1db2 0x82415485b1156a))) (q (q (w 0x6c6ce824d0a6a 0x30c0848013003a 0x1544024866f09f6 0x30e0528a150a2a) (w 0x27b44d38c851325 0x13ec05280c3045e 0x461c4719110814b 0x14dc29c81e10942)) (q (w 0x10cc28a82ed14ea 0x2cb411f846a8187 0xab6105888c836b 0x14dc29c84a11c75) (w 0x122488d910a86b3 0x16861ad88fe877f 0x82c124466f8b32 0x4340ef8a748d5b)))))) (q (q (q (q (q (w 0x374406183588e03 0x1fb638088230a2a 0x23fc24e83610369 0x23d429985990baa) (w 0xaac12741b58216 0x1e8c7a3820b165a 0x14d422e83ff091e 0xbb428a81db036a)) (q (w 0x117412841b5885e 0x19bc1c3853504fa 0x14540da831306b6 0x14d20dac10b05da) (w 0x6d441c879b228e 0x145417690470e76 0x468a0dac42f115a 0x438c48a88391af6))) (q (q (w 0x6d40f08405169a 0x209c4878515085e 0x4fc3f68701103a 0xefa2ccc351026e) (w 0x210a1dfc82711ea 0x12748d94843811a 0x2a4c421c8430952 0x207441a882711d6)) (q (w 0x210a474c81b105a 0x209c47588e90152 0x20b440e8841106a 0x20b683f82131036) (w 0x46ba421c08d236d 0x2a442184a9093a 0x23ac4168b67048a 0x22644208835104e)))) (q (q (q (w 0x21ac0e9907f0426 0xadc054482d903a 0x46cc5b380d6856f 0x14d471d849b094a) (w 0xbb40ed81d3105a 0xadc109889910d6 0x42c1df907f20da 0x20b640e88410a2a)) (q (w 0x23a613e8fbf1201 0x84c41682490626 0x145417683bf20fe 0x90c8d7482d8216) (w 0x9b47df8ceda36a 0xa2404683871aeb 0x3d340e9840b099a 0x3e9c189853520fe))) (q (q (w 0xbb441681e1018e 0x20d441388d70a2a 0x2074456889910d6 0xab48d9482d8216) (w 0x133439d808d0f3a 0x41fc7a688e30912 0x20d441388d71046 0x128c3e242ad903a)) (q (w 0x20e47eb85352023 0xaac44650e3903a 0x8f43ce8b2d2217 0x10e447182ad0e76) (w 0xbb40ed831121c6 0x42c411881d0a2a 0x24040d182aca223 0x4444189837706fa))))) (q (q (q (q (w 0x21ac28a82ed03a6 0x46d2156c10b103a 0xddc0e984cd1202 0x3d2483f8f4d011a) (w 0x31c7d38a190626 0x166441682ad03c2 0x20d443587ed0216 0x1c04413881d11ae)) (q (w 0x4fc09e813705da 0x117406040c786a2 0x1e6c82d40c184a2 0x16665678b4c855b) (w 0x14542a88bab22b9 0x285409f813701fe 0x1de460647ed86a2 0xccc15d888c905b))) (q (q (w 0x27aa888c2f30662 0x451e4f6899314ce 0x246483f871f0d89 0xd8439d5151904e) (w 0x27aa8bcc33722ef 0x22328c0c9932316 0x774341820b217a 0x3fc5d58251049e)) (q (w 0x285409f8137103a 0xd4488185cf0a6a 0x35948a8518b8a2a 0x58c0c75151a0fe) (w 0x34c199873b03aa 0x14d422e845922c2 0xa1413480a9159e 0x210406081ed0506)))) (q (q (q (w 0x21e440e886b10be 0x7540c740c19046 0x20ec13e827f050b 0x1cec0b187a3111a) (w 0x461c8b0820b0666 0x2b3c29a845d07fe 0x10bc21988e30182 0x31c07c9103027a)) (q (w 0x217c27d85150aa2 0x208c43c881d10d6 0xd4450a813f026e 0x12243f640c1814a) (w 0x285409f81371c76 0x1cec13588fe84ff 0x46d4471833303da 0x130c26684392366))) (q (q (w 0x6242dd8183159e 0x14542a8827f0a6a 0x208c43c88272206 0xd4450a813f026e) (w 0xcdc1af818e8313 0x32441d82f31f7e 0x41fc8ae8213203a 0x14cc71d8489094a)) (q (w 0x20b2064c81d06a2 0x265c4ce87a71016 0x45ec21c899f12be 0x46040648535159e) (w 0x1e14060818905a6 0x4f409b854b0a5a 0x3e488180ff027e 0x285428a8551018e))))))) (q (q (q (q (q (q (w 0x36a2060c0a509f6 0x173c28a91230f36 0x84c1c0917c8313 0x32424490ff21c6) (w 0x14d40c4905b1c76 0x3e488180c10b9e 0x13ec28a8551018e 0x208c43c882711ae)) (q (w 0xd4450a813f026e 0x10bc2cc40c1814a 0xe6c4ff427f8a2a 0x9440ec832106bf) (w 0x3fc0a3899900b6 0x154427d80c701f2 0x2941a88a150a2a 0x46048bd89988b33))) (q (q (w 0x4f42a5852d0f0a 0x13ec06380f901fe 0x29450a85150aa2 0x1ef22ccc59905a6) (w 0x1fb619b87a38e66 0x240410582ab0d06 0x462c6b0883b1a96 0x16642e785351a7a)) (q (w 0x440c40e80c104fe 0x31c07c813f026e 0xd4450a85150aa2 0x3b2a060c4fb014a) (w 0x463c4cf895f1016 0x152c29687852302 0x367416980ff027a 0x30400e85350b62)))) (q (q (q (w 0x28542a880c701f2 0x1454052835109f6 0x1e747f1889284ff 0x123c452873b11ce) (w 0x9fc41c85b911b6 0x10bc23584ed093a 0x82c00e85351b3a 0x4c12683330426)) (q (w 0x31c07c80c10036 0xd4450a84fb0aa2 0x4f48618515014a 0x8246ce82d30212) (w 0x6c009824d0426 0x30400e85350b62 0x28542a880c701f2 0x1454052835109f6))) (q (q (w 0xe261c4836484ff 0x3524487859b1166 0x166614087051afa 0x1eec553886522b1) (w 0x11ac2cc90c1224a 0xa0428a8535085e 0x166463389988b33 0x43146a68d7b0e5e)) (q (w 0x84c19985b104fe 0xb4c104820b066a 0x3674084824d0a6a 0x304009801d0036) (w 0x4fc2a880c701f2 0x2941a88a15027a 0x14d2052c4fb0a2a 0x44e418a40c19eea))))) (q (q (q (q (w 0x350c8c382f11062 0x3cb429c80c78a2a 0x14542d985bf1e26 0x124060827f885e) (w 0x14541a98a150aa2 0x16642e080c08b33 0x427a060c5150aa2 0x238a2ccce3b22ca)) (q (w 0xe1c1ad873b1fb6 0x232c46481db1166 0xbc42088315062e 0xaa4893459b8006) (w 0x3c4418b824d05de 0x45942cc81df0e02 0x2cf4299859b1c76 0x285428a85510092))) (q (q (w 0x16fc2d980c106a6 0x9248ce82208b33 0x166e177830f02c2 0x23fc1b18361037d) (w 0x40922cdc59b0e76 0x944110830f04da 0x6a40e6901d049e 0x217c0038def0b36)) (q (w 0x3a440d887f103a 0x8fc0698f8a8b37 0x9ac1898b2d011a 0x1cec47f866f06c2) (w 0x238c2cd82ed027a 0x282c26184cb099a 0x21ac41a882306a6 0x154402480e9103a)))) (q (q (q (w 0xc3c41d8d948b37 0x206c43f881d05de 0x6fc0e682d8905b 0xd8c1b0826b04da) (w 0x37bc416873b11fe 0x208c471881d1132 0xd84878436381d2 0xbb439d88ff0cde)) (q (w 0x13342cd88e306c6 0x3cb44118f131416 0x166429c80e9021a 0x12459e85b30b7e) (w 0xd4c50a85150aa2 0x126c32943638182 0x14d4074810d1c76 0x154402483630a6e))) (q (q (w 0x2940608a150a2a 0x126c7ea436389f6 0x194c0868f2d0986 0xd8c2e085370a6a) (w 0x28542a880490182 0x30605284fb0a2a 0xfea1b1ca6719fd 0xb4c6c089991ad6)) (q (w 0x440c009801b04a2 0x170c2e080c101f2 0x3a3a266c4fb014a 0x13341a8911306c6) (w 0x13ec2d885c10b86 0x30407c80ff014a 0x72c24d8654899b 0x3a48028def1c76)))))) (q (q (q (q (q (w 0x40722ccc049003a 0x126c8ae8655039e 0x16647ba8e3b0912 0x154400e80492206) (w 0x145450a80e90a6a 0x133406080f9014a 0x154400e91008b33 0x166e28a8a150a6a)) (q (w 0x20b64cf8d6d1365 0x28542a8804915b1 0x282e2cd885f8a2a 0x3e4266859906a2) (w 0xe1a060c0a50182 0xbc4177881d115a 0xc6c2e0840d0516 0x14dc29c8905062e))) (q (q (w 0x13360f08b3d06a6 0x14cc48a91a31235 0x1334796890f0b7e 0x14542a88a150092) (w 0x318c89d459986a6 0x2b744d64ad984a2 0x82418982eb1402 0x35a480d8b370516)) (q (w 0x73432a8f4d0196 0xd4c6f78ad9203a 0x21fc48788d703c2 0x3e8a065c0491036) (w 0x27fc4aa86559b5a 0xc4c83f83730982 0x360406582ed1f4e 0x3fc59e867909f6)))) (q (q (q (w 0x133408681051e5a 0x7842a88a150092 0x166429a840b169a 0x30428a8353014a) (w 0x123c1bb91228197 0x1bfc2618f4d0346 0x28646708b4d0ca6 0x41446b80cb0b82)) (q (w 0x124266810d1e5a 0xd4c0f08a150aa2 0x32e06080a50a2a 0x4f419a8cfb0711) (w 0x216c43e88b30442 0x355c6be8909121e 0x19c414082a90092 0x353412687370e5e))) (q (q (w 0x4c00d9105218a 0x16cc2df85c32206 0x32c07c80c1014a 0xe2628a8551142a) (w 0x41e2266cb6d0641 0x130c7a6901d22a2 0x217c32b8653039e 0x1034881882711ae)) (q (w 0x13ec1c48b4d0a6a 0x3e407480c1014a 0x14542a880490196 0x6248154389942a) (w 0x14d42cd8653081a 0x1241c485c11432 0x145450a80e90aa2 0x32c07c80c1014a))))) (q (q (q (q (w 0x16c42e18a348313 0x16664168a068713 0x13ec3c283891415 0x3e40608679014a) (w 0x3060c483510196 0xd4406085c11415 0x29406580f90312 0x1df418f8cee814b)) (q (w 0x1e9c3e889ad0e12 0x200c4f340c18eca 0x31e21a80c68197 0x3e61ff8435230d) (w 0x123c2aa813b1e59 0x41428a83ff01f2 0x450a0c4c61b0c2a 0x4ec2aa8389807e))) (q (q (w 0x186c30a848f1e5a 0x356c4b744fb8a2a 0x102c27d859b935a 0x180428a80cb1a1e) (w 0x26c0cf40cb83c2 0xe5413b84970bee 0x59c167872309d2 0x71c0e487ff02d2)) (q (w 0x25544b7877d07c6 0x1e9c065860b135a 0x42c07f83530c02 0x200e01d824c8197) (w 0xe261c48555008e 0x20b62478d7b2255 0x27fc4f880c11401 0x180428a85370b62)))) (q (q (q (w 0x381c4aa40c19b02 0x217e50089e7135a 0x18042cd487d8216 0x280443e860b13fe) (w 0x25ba060cd810182 0x27fc4f389ad1c0a 0x30606086090c3a 0xbc48d2881d1215)) (q (w 0x14e418b8d7b081a 0x27fa2cdc1e10a6e 0xe242cd8a010196 0xd4c05280c103c2) (w 0x186441640cb8a2a 0x166c79680cb0c26 0x145406081e10712 0x3c5a060c353014a))) (q (q (w 0x34a2065c69d005a 0x27b22cdc77d07a2 0x33ba416c8051022 0x256243ec77d07a2) (w 0x281c4d889eb1c0e 0x22be45789f49417 0xc6a50cc06108d1 0x209a51ac1db06f6)) (q (w 0xc5c2068f2505e2 0x78429b8539120a 0x186c6f7855495b3 0x103417884c918c7) (w 0x145429c831715b2 0xbbc0d14ad983c2 0x155409b881698cf 0x12842ea88f311de)))))))) (q (q (q (q (q (q (q (w 0x23ce09b80f291df 0x1cec26786b111c5 0x23b4061848f0416 0xd6441391ab1e8e) (w 0x5fc47980071046 0x16747a5870106ea 0x14e425082ed062a 0x29d40ed85150a6e)) (q (w 0x4dc2aa40c386a6 0x413c4cd881d018e 0x30c47786070c12 0x14dc29c859d0942) (w 0x14541768f4b0e02 0x84c83f40c386a6 0x1554476c33b018f 0x145409e861b0312))) (q (q (w 0x1c7a67fc10505da 0x84c83686b10572 0x1cec82388e31a1f 0x1234245859f221a) (w 0x352648c851505da 0x237c39d836111fd 0xd861768b2d0d62 0x237c18985a10e75)) (q (w 0x11a41b08213047e 0x132426284cf077e 0xd8647e82ed0c42 0xd821dfc7650d35) (w 0x208c796810b1a92 0x168628a8cff020a 0x289c1d887a106c9 0x355e17681db0622)))) (q (q (q (w 0x84c83687e30d61 0x9a405482889ab7 0x237c39d835b070e 0x355c1898d7d9ab6) (w 0x57424783ff0936 0x16848dc86130c32 0x14541768cff03a6 0x22a44338f2d0216)) (q (w 0x20fc0038861102e 0x31a2d0c1051036 0x4f42aa833b036a 0x42c176851506c2) (w 0x31e082881d1e5a 0xce410987e11f55 0x118c6be41b58676 0x355c18981b50a9e))) (q (q (w 0x31c30e81d302ba 0x165c2ea911b093a 0x23d408585a10a6a 0x205c45488671e5a) (w 0x206c41f800710c2 0x1c0405280c3020a 0xd4c28a82ed1e96 0x153c47640c78182)) (q (w 0x28047b889f682bb 0x343c19689ff185e 0x14d41ff815d0aaa 0x181c304904f1e26) (w 0x3cb440e8919018e 0x29430080c3020a 0x14541768f4b0e02 0x210a061c0c106a6))))) (q (q (q (q (w 0xa2404691b50486 0x205c44a883309f2 0x20fc0f0820b0152 0x74c202840b1036) (w 0x2cda063c81710ce 0x31a1b0c1e111d2 0x31e202836111d6 0x1344144808d19d9)) (q (w 0xd8410580c7098a 0x10142058cff03a6 0x20cc796810b03c2 0x41440b889510ce) (w 0x35ec2cb85d4818f 0xd84063853486c3 0x23d408581e10a2a 0x3c4c89540c79e5a))) (q (q (w 0x20740638607209e 0x29d418981051e5a 0x1c047a580c303c2 0x29428a80c105da) (w 0x318c24740c186a6 0xbc471d8827230e 0x305c35840c38a2a 0x23dc09a820f0c42)) (q (w 0x2294553882711b6 0x11a2063c48f11ba 0x237c20886b1047e 0x8fc15d43619196) (w 0x83c3584245848a 0x11a420888c30ce6 0x22fc44983c1048a 0x133c30c861b06c2)))) (q (q (q (w 0x155406384c509a2 0xddc3dc8f8d0e76 0x30c18b831503b6 0x14dc2e585c11936) (w 0x14541a985390b3a 0x93c16a84fc8187 0x184473820d08d2 0x266c4528aa7086a)) (q (w 0x13f638187be848b 0x11a420888c9121a 0x132426285550076 0x1ccc177830b048a) (w 0xc2e1a9838903b6 0x1ac420888c911c5 0x133c01d804708d2 0x91439d8555098a))) (q (q (w 0xc541bb87b91f1a 0x30c1c481db0616 0x14dc2e585c11936 0x14541a985390b3a) (w 0xaa489391708187 0x94439b82ef06fa 0x5418b831b049a 0x172c061800103be)) (q (w 0xd4c29b85390b3a 0x46c42aa40c38a2a 0x128c27d8e3b1bde 0xc3439985330f86) (w 0xc3c1c4881b10fe 0x916082810d0a2a 0x13ec41c8def220d 0x43428a8389103a)))))) (q (q (q (q (q (w 0x14d4185c5cb020a 0x14541a9830f048a 0x167c39d42458186 0x37bc2aa80f9208e) (w 0x1454082810d0312 0x1df41e887f8861b 0x175618887c48b43 0x155415981ab01a9)) (q (w 0x44ec21e824900d6 0xdf444881a31202 0x18842ea831306ee 0x205c415882306a6) (w 0x41fa035c81b10fe 0x1554188837702b2 0x1ac3058def21c6 0x122c24d84a3094a))) (q (q (w 0x45bc18684110912 0x3cb446588d711fa 0x914082810d1936 0x30c299851506a6) (w 0x22940c48fd080d7 0x1f120acc10d1336 0x232448681a38e06 0x155401d84690822)) (q (w 0x4340ac84c9098a 0xe2418881db0a66 0x290c89190110a2a 0x14cc03583890622) (w 0xd4c06080c30a2a 0x128c6d24159814a 0x56430386030f8a 0x1ac1c481db0622)))) (q (q (q (w 0x29406080c30a66 0x1552035c51506a6 0x132430d81598282 0x3cb4003848f10aa) (w 0xc36082810d0a2a 0x175621a806108cd 0xb5415581d70379 0x1cec3ce8aa702c2)) (q (w 0x10ec022824f11b6 0x4ec2aa803f0096 0x210e247886f10ca 0x210c310879909f9) (w 0x2364452890d11ee 0x165c2e085151072 0xf0486844fd8b96 0x13f430c885e9087))) (q (q (w 0xc2c0ed8311061a 0x14d42e085970b96 0x30c082824500d6 0xd4c0608c9b014a) (w 0x1bfc633406b8a2a 0x41fc3388d690e76 0x2d34246859f0aaa 0x13ec185830d1bde)) (q (w 0xe2456c810d020a 0x145403581e11662 0x1ae0608353014a 0x1314267882706c1) (w 0x1cec2aa80c7026e 0x76c1bb87b91f1a 0x167418a85c10b96 0x326c29b853914ea))))) (q (q (q (q (w 0x14541768f4b0e02 0x84c35840c386a6 0x2cb415591b2818f 0x76c0468f470416) (w 0x91640b883305da 0x1e7412287b90625 0x74c06388df0e76 0x1344267861b08c6)) (q (w 0x172c41c84c9098a 0x3cb464d85c10a66 0x41440b8867103a 0x14541768f4b0186) (w 0x3522122c3530e02 0x45bc38081051046 0xbb47a580c31e5a 0x2242185c3530a2a))) (q (q (w 0xc441bb883b0d5a 0x19747a487c503a2 0x123c310849b0946 0xc3647e82ed06a6) (w 0xd4c18981db0345 0x9220d1c48905da 0x22441058b2d0556 0x1e740d1831106fa)) (q (w 0x133c06388df0e76 0x33fc185830d0992 0x45bc43382450a6a 0x205c411881d121e) (w 0x29406181051e5a 0x3d2c38080c11936 0x1ac1a9851505da 0x2cdc1558b2c8187)))) (q (q (q (w 0xdf441188910416 0x29d4189810506ee 0x1c047a580c303c2 0xd4c060806b05da) (w 0x11748a5406b8a2a 0x3c4060c55518ca 0x3682061c411104e 0x221489d824d0d52)) (q (w 0x2ad430e815911b2 0x82445288510b62 0x29848d741a3849a 0x68c305864b0c9a) (w 0x44cc128826b04da 0x7c00a8019111e 0x227446180c30006 0x228c2478879110a))) (q (q (w 0x14e4250859d11b2 0x44ea061c5150a6e 0x215400f80151106 0x1aac07881411bde) (w 0x1324267861b0aaa 0x145429c87370186 0x68e43c91448187 0x104426484c51431)) (q (w 0xe240d188c911b2 0x128406180050002 0x145429b85390b3a 0x269c6bc89928187) (w 0xd8c4cc41a393d6 0x182c30485c31f9a 0x9162d8806b014a 0x72405580b91e69))))))) (q (q (q (q (q (q (w 0x3c30e8969079e 0x35b4533811513da 0x9144f589a71326 0x1ac05286010b62) (w 0x264c1ed8a3d045e 0xc2e117806b13c6 0xc2c122c2451479 0xbac03580a50186)) (q (w 0x55409a80f28187 0x1044464887881e7 0xec023846922c2 0x426484c50aaa) (w 0x4584023855482ab 0x266c43c843500c2 0xc36000815511b2 0x7c00a912f0499))) (q (q (w 0xd8631080f3104e 0xe6c1fa8c7f07f5 0x26b465083638ed2 0x14c72043db9332) (w 0xf3c0e4914f0692 0x26741a4c9b112e6 0x23dc1b0861d07b6 0x1804452848f2232)) (q (w 0x14dc250830d0b62 0x1ac06185390b3a 0x1ac2061c515014a 0x45a47e69141225e) (w 0x132426786190c36 0x145429b85b10186 0x264a061c06b014a 0x8bc18589a705f6)))) (q (q (q (w 0x30e122806b0186 0x3f842aa843b21fd 0x2b3c1c485d50276 0x21e446781030212) (w 0x145446c88a52232 0xa6462942458a66 0x26c4503876d05f6 0x2c52185c99d13e6)) (q (w 0xd8630a861b061a 0x3a443c88850181 0x3314186899b0183 0x185430d801d06c2) (w 0x37bc802855487b7 0x38ec27dc01d0a2a 0x267c43e898a89fb 0x1aae41691730d53))) (q (q (w 0xc2e07f86010616 0xc3446c80c109f5 0x30628a801d07fe 0x2b3a356c01d1336) (w 0x30464b48338206 0x3fc8b980ff1326 0x36c26e8bc090fb 0x19a41a081c907f2)) (q (w 0x257c1e78811028e 0x16c48b989931316 0x180428a887d0a6a 0x1864309861d01fe) (w 0x321c4fc40db8616 0x2ccc4e087810182 0x51c0a5805b0b1a 0x26c44f589730eda))))) (q (q (q (q (w 0x186406d899d13e6 0x3fc185861d0c26 0x269c6b6899281b7 0x36c117830b93d6) (w 0x30c07f806b014a 0x1df41f18d2881b7 0x18044cf898b12be 0xfd243ec6090c16)) (q (w 0x26cc1e2839b100a 0x182c07f887d1ada 0x2014354487d8c12 0x21f47e64883933e) (w 0x30c06d860b0c12 0x3ca061c06b014a 0x31a06dc36105ea 0x1fec4cb8cbf0e2a))) (q (q (w 0x1e9c60683d70ef2 0x1f8439d40f39022 0x155419c8d4310fb 0x123c413813705ea) (w 0x257c079899f0c32 0x263420388ef01b6 0x264c1868ec70b1a 0x12842d8859d0c02)) (q (w 0xd4428a85370a72 0x101c8c2843c911f 0x229406d88cf0006 0x186c2aa830d2232) (w 0x14e4250859d027a 0x36e1a885150a6e 0x143244ac1371a01 0x1f5c61c858d0e0e)))) (q (q (q (w 0x25d41cd8ec70cd2 0x13048c48a6713ea 0x2276300882d1fa6 0x21f617a887d1129) (w 0x93421e83330aa9 0x209c00f8407002a 0x1454471887d0e76 0x5412648a98c32)) (q (w 0x239e7ec8827003e 0x23a6169913113cd 0x209c00f801504a2 0x239c10988e310fa) (w 0x145418688d9091e 0x1674447889d0c32 0x14dc29c84a10b62 0x223e06d83510a2a))) (q (q (w 0x2b041fa82c116d9 0x281c405918f07ae 0x63244ec9eb12e6 0x94413e82d703aa) (w 0x400400f80150032 0x21f43d08163104e 0x82c10988e31152 0x21a4467886111ce)) (q (w 0x236445288a7091e 0xc3444e86192232 0x128406d888f133a 0x14dc29c859d0b62) (w 0x41fa00cc3510a2a 0x11aa06dc01d01f2 0x40c07c418d8026 0xe842c68945131a)))))) (q (q (q (q (q (w 0x125a16bc7d51d8e 0x26342c6866b09fe 0x176c4a2810301f2 0xb5e16b85eb0bde) (w 0x1f542e683a11289 0xb5c29a85b1048a 0x26544cf87650f4e 0x91641685151326)) (q (w 0xfd216bc82d0655 0xb5c122488f9812 0xd4428a813d0aaa 0x3fc30e861b0c2a) (w 0x9164ff86010032 0x844475c03f22c1 0x844475855491db 0x23ae439881b027e))) (q (q (w 0x10f2477c7090405 0x23b447388cd0426 0x4434208887b1186 0xffc21e48cd8916) (w 0x298616b89989433 0x298216bc2d7133d 0x3cc4af4a6181fe 0x20ec13d8d4a81e7)) (q (w 0x43fc17988751aba 0x23b67a5838911da 0x23ac46780db01f2 0x236255ac01d0a2a) (w 0x21f447188d51432 0x184c28a8ab5000a 0x64530854f0c32 0x298400c4a1986a2)))) (q (q (q (w 0x29403587b30186 0x12740c64a618476 0x44645fb898d031b 0x264c7638acf0b1a) (w 0x4fc07485b10f66 0x23a64748d9c95b3 0x4fc56c8acf17ee 0x64300855501d2)) (q (w 0x298430c861300d6 0x30c1a88535014a 0x2b3e28a823b0f66 0x3f7256cc2f30e75) (w 0x17544199119031a 0x23a61a888e8831b 0x23ac83f88cf11d9 0x1864309818d11d2))) (q (q (w 0x14541a8853514c2 0x30c00c8acf0a9e 0x8ec052806b0f66 0x90c11f828e91d3) (w 0x23541c2843d08d6 0x129c24e88b31126 0x82c1d888e30952 0x225443e9119036a)) (q (w 0x1408180ed1fb2 0x184c035801911d2 0xd4429a8a610c32 0x153c28a87b30186) (w 0x266411d80a5159e 0x20ea1c2c23b00d6 0x207480e82431aa6 0x20ec13e82848487))))) (q (q (q (q (w 0x1cec3d081631202 0x3f8412191610666 0x21c40038861103a 0x6041474285902e) (w 0x8fc0548891236a 0x1e843f083370416 0x359a147c8230e76 0xbac199824903b2)) (q (w 0x34c0ea48e98ed2 0x82c14180a9031e 0x58c128824f144e 0x23a439d828f0f42) (w 0xffc25184a5050a 0x3fc1a8848f0936 0x1c43088270a66 0x237c4cc801d01d2))) (q (q (w 0x23ac413883f10d2 0x1554074813f17ee 0x14541c2801d1432 0x30c122801906a2) (w 0x186430987b300d6 0x75611d80a514c2 0x57419b87e3018d 0x7641cd832905d6)) (q (w 0x123c1ff82430492 0x186430980ff0ed2 0x21c48b088e714c2 0x84c7ec8c45102e) (w 0x1ac00c801d03aa 0x1ecc0618351014a 0x8ec03589990476 0x14d46c7909082bb)))) (q (q (q (w 0x84c7ec8c4502ba 0x64530861903aa 0xd4403580a50a2a 0x57611d87b30186) (w 0x1cea0eac2f322f1 0x75447f883b11d2 0x209c3d99161203a 0x90e40b8871103a)) (q (w 0x73c80e82d904a1 0x9ac1ad81ed031e 0xccc39d88ff02c6 0x209c3d982430416) (w 0x205c438800710c2 0x123c2aa83ff094a 0x3f7441380db11be 0x180c30486070c16))) (q (q (w 0x14cc07f80a502ba 0xd4400e88eb112e 0x8ec03587b30186 0x2ad42aa41638a2a) (w 0x1ac28a8163027e 0x181c3d980c306a2 0x8ec052815d0c06 0x267c7b8899682c7)) (q (w 0x35c439d418f92be 0x235c47088bf0487 0x45dc4184285919e 0xa1421e83ff1a86) (w 0x3f6444a85550416 0x58c002813701da 0x18040358515031e 0x182c3d980c306a2))))))))) (q (q (q (q (q (q (q (w 0x57430186090c0e 0xcda0b1c23b014a 0x1abc38f87370572 0x4072142c213018e) (w 0x123c24d83ff1fce 0x2940ae86030c0e 0x45844738fdd0a66 0x3f64622881710e2)) (q (w 0xd4400e821300d6 0x58c11d87b30186 0xa3e5338a0082c7 0xcce7ec8d8f021d) (w 0xa3e109828f031d 0x16fc45188470666 0x58c29a85b10b86 0xd44300806b0a2a))) (q (q (w 0x181c30587b30186 0x2940ae86030c12 0xa3c47341638476 0x16c42df830d1e26) (w 0x14540b185370a72 0x30c1a8860100d6 0x1824303860b0f66 0x8ec052815d0c06)) (q (w 0x27043708b1882bb 0x1db41fe849907fe 0x90c44a41638cea 0x239c413820b01da) (w 0xc34121c8bf003a 0x182c247904f11b6 0xa3e30186090c0e 0x26744f9816313f1)))) (q (q (q (w 0x90c7fd855482c7 0x1cbc0c08f4b17ee 0x436c3e2865d0e66 0x126c1ff84a302c6) (w 0x182c0ae806b0a2a 0x8ec05286090c0e 0x1454147801d0a66 0x58e11d806b014a)) (q (w 0x9a46b082831a15 0x235c45588870706 0x41342aa843d119e 0x212c43b81ec851f) (w 0x141c4810f0506 0x19743ce8181051e 0x126c25190db0f8a 0x58c06180c10d5a))) (q (q (w 0x181c305806b0a2a 0x14cc11d80a50c06 0x2eac12540c1803a 0x3584141822102c7) (w 0x22ac443838304d2 0x155421e88cf11ae 0x9a630380ff209a 0x174125804301a5)) (q (w 0xe0c0e88d610506 0x213442488b110d6 0x6041348005021e 0x436c32e87c50f3a) (w 0x126c1ff84a3094a 0x294305806b0a2a 0xd4400e85330476 0x34e14381ec8087))))) (q (q (q (q (w 0x115c0f6c5930295 0x30c02182699336 0x14b400e80c106a2 0x192407f87850a96) (w 0x8ec05286030c0e 0x10c77789fe8087 0x287a021c15d0a2a 0x1db43c080c18532)) (q (w 0x278c4c989e505f6 0x222214cc22f134e 0x21dc339873b06ae 0x433489180d310e2) (w 0x7406186ad0b3e 0x1ac0aa8389000a 0x34e28a823b014a 0x155439d845d22e9))) (q (q (w 0x145427d80e901da 0xe1600e823b00d6 0x3b446186730e75 0x167c1c28fd70822) (w 0x1ac05285150d5a 0x34c00e823b0186 0x11760748dee870b 0x2940698385220e)) (q (w 0x34e28a823b003a 0x11c1c2c03b22c1 0x3f8487f84fb8aaa 0x10f42aa46738712) (w 0x234c339845d0e3f 0x188447b88f910e6 0x122c1ff84a31676 0x29428a80d30912)))) (q (q (q (w 0x14cc11d80c300d6 0x6040de40d3803a 0x208415587c502fa 0x9ec426810f217a) (w 0x4584127887110f2 0x155401f80450096 0xa6400283890276 0x20ec06a417d81fe)) (q (w 0x456c40e90bd203a 0x3a40d581b7209a 0x1e7414787c4836f 0x3b446788e10e76) (w 0x155406d843d0206 0x128c252817d036e 0x18541ed849b07fe 0x14cc00e80d30c36))) (q (q (w 0xa6406180a50a2a 0x8ec03580ff0086 0x21dc26484fa81a7 0x43c423884b1146) (w 0x3f4a06dc0050002 0x13248338d431dbe 0x11747ee855501da 0x2094264815882fb)) (q (w 0x44ec43f8885114a 0x5f400180130036 0x36e07f829901b6 0x172c06d861d10bd) (w 0x34c29a85cf0b2e 0x29403585150186 0x2332069c0430476 0x4fc1868555086a)))))) (q (q (q (q (q (w 0x8ec03580a50a2a 0xa2c38140db86a2 0x2942cf87bd2246 0x209c487848f0476) (w 0x2eac7ef415981b6 0x40c0ac81551c76 0x8ec052806b0a2a 0x14cc069835101fe)) (q (w 0xd543e04159803a 0x1cec46f88bf0786 0x3c9a0becfd30b3e 0x184c5218b3b0516) (w 0x3f6444a820b02fa 0x132406d8fdd01da 0x14540ac8bf70aaa 0x10c11d806b014a))) (q (q (w 0x7429980d306a2 0xfd43918b6c81b7 0x56640583d70ff6 0x237441388db10f9) (w 0x184c30c830d091e 0x25cc4f58159140e 0x145406d899d13f2 0x8ec052860100d6)) (q (w 0x34c1a8804302ba 0x19cc12140db803a 0x23f443988e111a6 0x7431088f711f2) (w 0x6de2c6814a82fb 0x5f459d89eb1382 0x122424583ff0946 0x1ac052851501b6)))) (q (q (q (w 0x10c07f815d0476 0x36e29980d306a2 0x1fec4058e01111d 0x28044f3880b02fb) (w 0x2ad413dc895075a 0x185430d861d0c02 0x4f42aa80ff014a 0x1454069835101b6)) (q (w 0x266411d806b0086 0x281a06dc23b00d6 0x27e44b989eb02b2 0x3f4c2e5899d02b3) (w 0x1f9a147c5970c02 0x3f741978d9d20a2 0x84448b887d0e76 0x213c19988d911b6))) (q (q (w 0x1e642e785cb1072 0xd44035851522de 0xa6611d80a50b2e 0x424419818d0ce5) (w 0x446443d88d10206 0x165c035848f11ba 0x8ec05285150a6a 0x27c6798eb8865f)) (q (w 0xc840b3802d0536 0x13ee6b58eed033e 0x12642e68959133a 0xa3c14c8973065e) (w 0x57411d806b014a 0x14d42d8804301fe 0x1454069835101b6 0x26647a989e6851f))))) (q (q (q (q (w 0x173c5fb8d9d05a6 0x186429a804300d6 0x155426280db08c6 0x8ec052828f0992) (w 0xa6628a80d306a2 0x186414c889d1339 0x10c0ae806b051e 0x145406d85350b62)) (q (w 0x9ea147c23b014a 0x1e7456c427b81fe 0x36747f1846a8533 0x9ec4cc432f8026) (w 0xa64448832f021e 0xccc108820b20ce 0x228c42488db11ca 0x173c2e58839198a))) (q (q (w 0x187430d82450aaa 0x1804035828f027a 0x36c29a85970086 0x29428a80d306a2) (w 0xe0438140438476 0x358c39787bd0f82 0x228c4138c651212 0x1f12069c48f1336)) (q (w 0x126c251865d0302 0x180c303810301a6 0x742e0823b014a 0x43a069c5151dde) (w 0x266c4278c6501d2 0x280206dc01d091e 0x1ac1a889991952 0x8ec05286090c16)))) (q (q (q (w 0x443c43b8fe0848b 0x43c7ee884b0712 0x9ee11d806b0a2a 0xfc40ec82d30491) (w 0xbec1a1428f8642 0x32a414789b30412 0x9ec8738999078a 0x36c25187c506e6)) (q (w 0x1704777801d01a6 0x10c07f806b0a2a 0x180c30486070c16 0x27fc122823b014a) (w 0x32144f640d382ba 0x1f6c1b9894f181e 0x269c3b682fb1592 0x8bc1a889e31326))) (q (q (w 0x34c07f823b00d6 0xa3c1b9912281b7 0x85427e4245878a 0x1ac0528fd3048a) (w 0x42408180ff0476 0x91628a85cf0a6a 0x10ec10a83850aa9 0x91213dc8731036)) (q (w 0x23dc05286210916 0x1ac081810904f6 0x1552122c5150476 0x1224264815508ba) (w 0x34c122804282ab 0x4242e7853502aa 0x8ec052806b01b6 0xb3c0e441558a2a))))))) (q (q (q (q (q (q (w 0xf8c40582458ff6 0x264c4c5895f133e 0x294300806b02aa 0x34c021869f0476) (w 0xf6c1ff81a682ab 0x8ec052806b02aa 0x173c29a80d301fe 0x1ab20aac51501b6)) (q (w 0x184c30c879921b6 0x173c29a81550c3a 0x8ec03580a50a2a 0xe64564415581b6) (w 0xa3e4d9895b04f7 0x9ee4d3827b129d 0xcbe4058c0902f9 0x22bc3b6828f04f6))) (q (q (w 0x16843a9834484f7 0x267c405877d07a2 0x9ee13d89931316 0x26b417d87db12a9) (w 0x119a147cfad0eda 0x163402d898d197e 0xa3c4c9814b028e 0x436c35685350b62)) (q (w 0x187430986190f32 0x1ac28a815504f6 0x3fc11d80a50c02 0x36c06980430d3e) (w 0x31c267828482ab 0x10cc466862084f7 0x23dc069827b0992 0x209c8b788eb1222)))) (q (q (q (w 0x3f742e78535014a 0x311411d806b1b1e 0x55402182131fb2 0x46ca069c51501b6) (w 0x12940d681bb0192 0xcf463285550936 0x29428a813d06c2 0x8ec0358d8f1fba)) (q (w 0x34c1098fd9188a 0x363c7ee85cf0a6a 0x5541098fd9188a 0x10c11d806b0a2a) (w 0x2eac8b040c981b6 0x363c622881710e2 0x30c1a882131fb2 0x1ac07f80430192))) (q (q (w 0x84c45440438476 0x3b62064c8e711a2 0x145429b8bd10b62 0x10c7b7823b00d6) (w 0xf5c646825081a7 0x2a1c544801f0732 0x16c23483591532 0x36e29c81470296)) (q (w 0xfd405b839705d1 0xf5c5608ab7186e 0x25044ad800f1016 0x4840928115129e) (w 0x13142aa813701b6 0x1ac1868fd30992 0x172c052859d0a72 0x8ec28a85371ede))))) (q (q (q (q (w 0x10c069835117a2 0x23cc0d98894816f 0x461483340db85ea 0x29428a830d01f2) (w 0x36c1a8823b00d6 0x2dc09e861b0aaa 0x8ec052859d0a72 0x34c1a885370b96)) (q (w 0x2dfa05bc0430a2a 0x19c49781c70a12 0x257c2608fdf07ae 0x264c05286011fa6) (w 0x55611d806b133e 0x101c0aa80db06c1 0x19a4333858d131a 0x264c4cf89451016))) (q (q (w 0x2f442d885cb016e 0xd4429b85390b3a 0x1ac28a8f6f01a6 0x10c11d80a50c02) (w 0x34e6c083f4816f 0xf5c29b85c31ad6 0x281c00c860b12e6 0x145405b80c3133a)) (q (w 0x57411d806b014a 0x16c414740b78086 0xa5471140db8476 0x302c13b800f07e2) (w 0xb1c0b3816500a6 0xf3c1a081c70392 0x36c4c5894512be 0xc3406440538b62)))) (q (q (q (w 0x14548b7883911b2 0x29430c861300d6 0xd442e587990476 0x36e3b687da8193) (w 0x2f4429c80c900a5 0x18040358515147a 0x29405b861d0086 0x6406140538476)) (q (w 0x10c05b860900a6 0x6611d806b014a 0x3542021c13b2099 0x3d0c497405385aa) (w 0x33c0ec8321016f 0x10401d80c38496 0xfc02280c28193 0x83402980c90aaa))) (q (q (w 0x6040c38aa70cba 0x3fc2a583730702 0x454c4d940458c92 0xb5405b83c5226e) (w 0xf0432480410576 0x245c38d848f117e 0xfc2020c20d11b2 0xb4c4cc83c516da)) (q (w 0x1042aa803f0496 0x1bfc55382a7041a 0x152c02287c50d06 0x20748638d3d01fe) (w 0x182c3038603209e 0x1ac29681a70f0a 0x40c07f823b014a 0x645a68b310212)))))) (q (q (q (q (q (w 0x344a020c5150a6a 0x1e648b78b3b05f2 0x145429a8d3d0082 0x6411d806b014a) (w 0x425c1c140418206 0x2a9c6b28162808b 0x1f1434186ff18ba 0x19c439d879d008a)) (q (w 0x3a4076855520ce 0x2124459810f000a 0x1014205904f091e 0x181c3018eef081a) (w 0x8ec052806b0a2a 0x14e02080ff0032 0x2de62e8d650491 0x15542649067154e))) (q (q (w 0x1a0c37f8389209a 0x448c3e087c50f3a 0x2cc411d806b014a 0x145429a840d169a) (w 0x1e7402240c38032 0x419c338873b0193 0x1554087800501da 0x123c02188491166)) (q (w 0x3f72067cfd311ba 0x19ec1c4873b01da 0x5562cf90cd0d06 0x1a0c45880c90f79) (w 0x43c1c4884d0cfe 0x186c2aa80e908ba 0x30c0aa80cf0992 0x8ec052806b187a)))) (q (q (q (w 0x2d3459880530082 0x6428a8535081a 0x43c076873a80a7 0x45bc59d884f0cf6) (w 0x14d420680530f32 0x8ec03580a50a2a 0x10651e80410032 0x6f2029d1831325)) (q (w 0x365c12482b30562 0x32616c8d0a8187 0x419c03381d70186 0x1cec33e86712276) (w 0x43c00280ed01d6 0x2204437889f0aaa 0x237424780431092 0x14c84685971fa6))) (q (q (w 0x1ed411d86790b62 0x9b48d740438dfe 0x21ac450808d03a6 0x212433e88371136) (w 0xe2412788471096 0x1174023803b021e 0x134430d855501d2 0x423402184c9098a)) (q (w 0x8ec33c85b100a6 0x22e442140438dfe 0x220442e888b198a 0xaa489d887f110a) (w 0x43146c787370ce2 0x4009801b220a 0x1ed437f80430006 0x2942cb851516d6))))) (q (q (q (q (w 0x173c029908d0b96 0x6433c85b10b82 0x104299823b00d6 0x75c05381bc8007) (w 0x31406681bc8087 0x10c63b8067049e 0xe0c136835514ca 0x211444388b310de)) (q (w 0x132489290671fa6 0x1407480eb0aaa 0x172c05285970a2a 0x77434286710e6e) (w 0x423429987bb0d16 0x16c42e085cf00a6 0x8ec03586790082 0xec12740438032))) (q (q (w 0x155413680d7008e 0x186c046838303a6 0x21ac26484c509a2 0x228c41b889b1162) (w 0x211c425884d1092 0x774021810f1fba 0xc3dd8d4d0d16 0x172c05285970a2a)) (q (w 0x17042e78053211a 0x1ac00c86790b62 0xe02085330476 0x10e15a82b11ce5) (w 0x29e3cc8d410492 0x19f489d80670192 0x1f9a061cb6b0dfe 0xe0c13683550e3a)))) (w 0x30c3dd868b03ba 0x155439d867120ce 0x1e6400280e901da 0x61c8d9122e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2555893131643775176455843014320149),(3,220453289377796),(12,4464580495180378578985),(32,309521583664725557589081243689),(33,69827377356839),(34,782409540626354003286597992476),(41,68917036850263168278495260),(53,50779349004302458756177961),(82,50779349004306307181355049),(83,38388006927188054411386916),(91,9500909268517625111185283909160467635077927739428),(96,9076897063191639900308),(97,585513562853737084958892260035616332891158700127881402306283413514144158165671955),(99,4058752127206894788649),(101,604186074244249544311061151885),(105,104466222137468),(109,125906229543069),(111,8154397711225463095432),(121,2843689415957019011884019824468455913351880734),(122,85222151471236),(124,27204041057644087159070738),(142,123159597981865),(172,623988881861109146880827981854),(175,10404369016175280226331),(190,77380661308245833753731220),(196,235234904737074163655513464853),(198,92797316782069384865428099202231575655382545995046930),(199,76472749255711231345852446),(200,53198529038822694076924040),(202,9187451443338951557268),(209,8264880003536931700788),(215,1825632288867770111421064421892102),(218,67793203898667096151048163705359769622),(219,15101141140),(234,3615931166055868063782),(246,9150593984538441482388),(270,727940178971584252433408524294),(279,15099961385),(283,609136625549358428175966994566),(289,37361040692792462722671054846942870522458221486086),(290,9445881510103006822559),(298,711654512695975969),(302,77077544414117043620905126),(308,337597330710413519892168469054144811409412),(311,4575067281746162974748),(319,1405115744178739614720775288243487724418801670),(324,9500652770470268365874115103216712745535425003524),(329,1148555909729329329),(332,563003834994483255),(336,1067474069576982676),(342,309522187684890988036185710621),(347,9961593115210722435078),(359,16040902799),(363,9372085481522493915188),(366,7674633757517367353480),(380,15089697890763104739346),(389,8264807945942893772852),(396,1116992775226073129),(399,140200551833772),(400,103366241058964),(405,140754468380820),(407,1148541614937251988),(415,140750240473255),(416,12752183462),(420,76170517805334264900141086),(428,247613700556333164107648778244),(431,12685058172),(433,140754468397237),(435,8191345248066774188180),(438,9076897086833086128283),(452,31435281412775142526058503),(456,103915996954781),(458,139100905914525),(465,68725651431484),(466,1153060604975915181),(468,3837386693623106936873),(479,9335097462319832662180),(482,105011816611870),(485,17114325164),(500,1153061709319946429),(519,11953868506667541897220),(525,120960574890117),(558,1992383480595245744132),(572,1108016912255041711),(576,69823140833611887920095368),(578,75264155684704446714396840),(583,224306412503116),(614,99517480599700),(617,38387453479846891496267846),(618,9003002018649968648388),(637,544755279180805180388730175516),(647,123159329702032),(648,1071984270166769830),(655,14647120165776485146642),(672,990910679573102740),(676,544969643463712790),(690,122060287959238),(693,123709488226505),(695,1031442526463664276),(701,71637304344289428509073540),(704,8449622216635707965641),(709,1153058409174278345),(716,9371612591466857545780),(717,140204712902839),(720,1153061709118423223),(725,116010960257179),(727,9408830389920510238877),(745,29017651170518961356374044),(746,3837314620635906121735),(747,307037240588872628475169177628),(761,121510330744989),(766,1135030266232471708),(767,1098995419684708530),(792,8302025743848535875743),(803,9371954918371362455710),(810,77380587534771541570199700),(815,1035937876733272169),(823,15053110685878018875453),(839,5192923331761572835453108523466949),(841,1049450876786745509),(852,77380587507735645993222196),(853,76472749111596042867359796),(857,1076488417469587590),(858,1769605),(859,70427898954381372840886440),(860,619043772936270750636528255154),(864,125906229469331),(866,495452590638030889),(888,9187577545777181286569),(896,4464494902046164852741),(901,14496899207),(911,807167736432570919158875865094),(963,9187550532977523703905),(969,9408961004756541432034),(970,140754200363224),(977,68726725247027),(978,1139514621787815964),(1003,1153060608667254972),(1005,134152566751389),(1014,37782916774042337309810726),(1018,8301953676907440758941),(1021,1153061708313116862),(1022,8486322015906839584791),(1024,9408979025203169960124),(1025,31434137529985091871367175),(1027,140204444647649),(1035,213856219611140),(1036,436900846605959197),(1037,216055242866692),(1038,218254266122244),(1039,1121526065091354820),(1040,213858904293420),(1041,222652312633348),(1043,224851335888900),(1044,67103426629303007033049230),(1046,141304223744096),(1047,3252489),(1049,3431477246561202905094),(1052,1783494178157273166),(1053,1783457341564592145),(1054,9335047906772287815708),(1058,3350799),(1060,3252501),(1063,3350805),(1065,3252503),(1067,9445872510601272983731),(1068,3350807),(1069,3186971),(1071,69275675443228),(1073,3318043),(1074,3350811),(1078,3318049),(1079,3350817),(1082,3252517),(1088,3252519),(1089,9335052399378812026932),(1091,3350823),(1093,216057927548972),(1094,217707194990636),(1095,9445881507351945978004),(1096,222105241501740),(1097,224854020571180),(1098,391847256200241171),(1101,3285297),(1102,76170444018334880318095390),(1103,3350833),(1105,213861052039244),(1106,216060075294796),(1107,220458121805900),(1111,8412282806146628501532),(1113,3350845),(1114,1130504123730354270),(1117,4648863265240255922206),(1119,3350847),(1120,127006345191596),(1122,3252549),(1123,3763586205431351590988),(1124,3318085),(1128,3252551),(1130,3318087),(1132,222657145061452),(1133,218259904036963),(1134,217709342736460),(1135,224307217989731),(1137,222108194734179),(1143,76473302878739515617616004),(1145,26297162090371741957390355),(1149,76171514145718916993065096),(1151,15053110685878018850874),(1152,141569428867590886150781606559958345760772),(1153,69521204589670400959856808),(1154,32644834507256671550906388),(1155,567041827846181644974490099772),(1162,3984965149812410720297),(1165,31435797858561011640344617),(1166,148569731631282299384419745798),(1167,3210012722792375926815),(1168,8560329705973257527465),(1169,77380587633871627382128813),(1170,77380587633871626778149068),(1171,574473093641759578005508784260),(1173,109957673000977),(1176,562982392772861988),(1214,9371909852130196578344),(1229,30226466255621554296102916),(1247,119305065463880),(1271,1035953266741813289),(1284,463922444504809545),(1285,9297726534878826512412),(1286,135252212621487),(1287,846776247090651269),(1288,69827377741886),(1289,572025878461472799),(1290,51682885672982),(1291,779213455781740692),(1293,69825297276990),(1294,13490077833),(1295,135252212596908),(1296,9408812373322977894598),(1297,31435871654542306642804758),(1298,572025878662799391),(1300,855787294636171401),(1301,631423777164660390964994629766),(1302,1071984270166614182),(1303,1153061708313116883),(1304,1121531562716569781),(1305,51682885394454),(1306,2066274051777483743252),(1307,140202833862860),(1308,3210012722792375951391),(1309,9445881522748330311893),(1310,50583374045204),(1311,1148539965267435730),(1312,12147925126),(1313,69827377725500),(1314,391859901523484703),(1315,135802303979668),(1316,134702322122872),(1317,141303955292256),(1318,9445872512251077689564),(1319,12819202207),(1320,495453140528439366),(1321,119305065365576),(1322,977380080823631924),(1323,1148557009576755388),(1324,9076838540034976899143),(1325,633900564749459787656670986364),(1326,16712130686),(1327,4095636601008770613294),(1329,140198404112526),(1331,140204712886453),(1332,1148541614937571544),(1333,1148541614803320991),(1334,119303454752840),(1335,1153058408301666473),(1336,3837377677628765970468),(1337,140200014921887),(1338,544965795038658580),(1339,74357498236005668642955430),(1340,118210252169394),(1341,1040450275608510665),(1342,139104932864183),(1343,1108009217821393055),(1344,572017632124526614),(1345,572017632124526662),(1346,9335025395928628043977),(1349,9445881522748867313852),(1350,977381180335259702),(1351,837769048171552933),(1352,12483698857),(1353,252231819058339855),(1354,7969952819276588228756),(1355,76473782561661419192287373),(1356,977366887489404956),(1357,819737051435286580),(1358,1121530463204868279),(1359,139104663568468),(1360,47834460635158),(1361,139104663273524),(1362,9999908916),(1363,3320765255823988736044),(1364,495453140528439334),(1365,1153058410180837559),(1366,1098981675319402643),(1367,1098995419684708499),(1368,846776247359185044),(1369,135252212596799),(1371,140754602557599),(1372,120960709206197),(1373,140200484724914),(1374,104465886945415),(1375,100616656642183),(1376,140202833338510),(1377,468429891147554852),(1378,77380587606836832189685934),(1379,1148536666665402527),(1380,1098981675453816980),(1381,8560262140434176327816),(1382,105015844151461),(1384,104465886994601),(1385,1153060607593250925),(1386,47834460618772),(1387,1013428677844189343),(1389,14161469606),(1390,140200014921894),(1391,3136252768095167610900),(1392,140204444647640),(1393,1040442026653720711),(1394,999919524471087246),(1395,77380661402825826122817742),(1396,1153060608667254963),(1397,1044934630963486856),(1398,572008835561537558),(1399,118209782366374),(1400,140754468339869),(1401,563017030140600349),(1402,118210990080145),(1403,14497161361),(1404,136905708339413),(1405,4095636594410358423596),(1406,12617900199),(1407,86321663099012),(1408,10537312390),(1409,436900847075713053),(1410,118757793005701),(1411,1121531562716602584),(1412,138554371514540),(1413,9371954918370892693659),(1414,8560320698775009566884),(1415,4611938249146934525981),(1416,373831758179115028),(1417,9445881522749001547998),(1418,3320765255821304053764),(1419,2140029502323630850052),(1420,76171329691790631067287748),(1421,139100905971886),(1422,76170886956420413016080517),(1423,270246767659229220),(1424,109959283810345),(1425,563007134804353069),(1426,572010484829143110),(1427,1139531116677685405),(1428,76473561146694288360972484),(1429,9335097462319832735908),(1430,279253966913970214),(1431,8523422693281852891271),(1432,563007134804648013),(1434,75566866777478066511241399),(1435,31435797804513967284232230),(1436,1148522370866446505),(1437,69827377856604),(1438,436895898602479645),(1439,135252212596775),(1440,51682885673030),(1441,990910679572062229),(1442,140204578291884),(1443,105016045330589),(1444,140749300818077),(1445,1153017173662490781),(1446,454914145604223049),(1447,1153058410315186357),(1448,3394583746320766631956),(1449,999903583431549085),(1450,8412616116498780954676),(1451,201764276387884),(1452,8412616117598292582454),(1453,563017029805252677),(1454,4464503913093844607007),(1455,1098981675453816996),(1456,1040433780048076967),(1457,9003042535651304448173),(1458,17249017982),(1459,31435871591491361701224486),(1460,563009333223923732),(1462,12685058222),(1463,563003285440069692),(1464,8117414155483744444549),(1465,9335097462319832473764),(1466,69825297104947),(1467,436895898602676292),(1468,77078245480485829578571935),(1469,122602056810528),(1470,108308070047826),(1471,927853684095951003),(1472,9445881522749001547966),(1473,572010484829167686),(1474,963879730187870293),(1475,6715317457704702353462),(1476,252231819259592726),(1477,8560320698775009263749),(1478,86869941936183),(1479,9408965508355497320607),(1480,1148554808674205879),(1481,30528070422134867198525448),(1482,8117414156583860076691),(1483,68725651243059),(1484,4612100382582213353492),(1485,16712007905),(1486,8449599696438547349637),(1487,75566940623001156706558099),(1488,7748434239113395339411),(1489,4095636596059961507884),(1490,1139547611433173224),(1491,436896998315434013),(1492,936835043887792261),(1493,1212425),(1494,67707446857794294348103816),(1495,1139529467276443805),(1496,8117553784115361456276),(1497,1121531563521933513),(1498,1769493),(1499,3136216739298148761629),(1500,4612068855185597153309),(1501,999886538451083406),(1502,999917878962200759),(1503,136904701550793),(1504,113260906021007),(1505,118760746066068),(1506,67626274054214),(1507,1121531562716496053),(1508,486445941139071012),(1509,1143967637505196102),(1510,9002984003701568995476),(1511,4686017978109585170463),(1512,562997787881611284),(1513,562997787881807901),(1514,136904768676053),(1515,113260906135695),(1516,1026918033095172228),(1517,136904701681880),(1518,140750240522385),(1519,5192923331761572817436508843057330),(1520,77380587629359780008001717),(1521,9445881522748397494460),(1522,572025878662602781),(1523,2576098779594782961546606078746642),(1524,1040435979809603759),(1525,1153045214430691535),(1526,562996688168656916),(1527,1153058410315129045),(1528,1121523316177813670),(1529,127006345191605),(1530,12819292332),(1531,26296165952668867930267652),(1532,9445881518896482418832),(1533,1153052908998426768),(1534,136905574064343),(1535,136904298913973),(1536,140750240465053),(1537,8523409192380991725769),(1538,1108004270018969747),(1539,972895730301067411),(1541,12685000861),(1543,572025877857533981),(1544,9003038032051945513128),(1545,9076694401208206639236),(1546,139654017376430),(1547,38387490413869084560539692),(1548,3837386689776091471910),(1549,8781695141208258961583),(1550,270246767659229204),(1551,81919321194564),(1552,1098997068482363525),(1553,572025877991710751),(1554,140749770719389),(1555,68915412937760300121620500),(1556,118760745967749),(1557,9445746396616225038537),(1558,9445872500154570481865),(1559,100066162040855),(1560,9371765743541136334889),(1561,118753094967364),(1562,103366241058973),(1563,140749636362385),(1564,140750106124433),(1565,77380587606836832189718676),(1567,140753394696365),(1568,4612140928724500029469),(1569,122058073039007),(1571,463922444504735766),(1572,140750106321041),(1573,103366240837765),(1574,17181368495),(1575,74959230559260181256658999),(1576,851279843899187285),(1578,972894630655205555),(1579,9076843046387410083975),(1580,8117414159882394960005),(1581,127005875388551),(1582,2089311044680134223620899460161575),(1583,117661166788679),(1584,124807187701924),(1586,463918595878494230),(1588,124806717800596),(1589,140753528930479),(1590,118211795779765),(1591,9445881521099733590188),(1592,9445800442560801079501),(1593,1013430327178879174),(1594,73752924623199418436657316),(1595,3837283095438514528273),(1596,17181409343),(1597,17180385341),(1598,1153056756819443887),(1600,125352446599209),(1601,463926292795432998),(1602,17114259637),(1604,1121530462735106231),(1605,136904298651829),(1607,792725353370058887),(1608,140749300924575),(1609,9335065929974743187604),(1610,140749770719407),(1612,16980091054),(1613,562996688168853533),(1614,544968543952085012),(1615,1153061707843035311),(1617,73752444949314401467441285),(1618,9002984002601855647877),(1619,12282282143),(1621,9297978755151536250903),(1622,77380587570812985120686244),(1623,77380661402821424854696095),(1624,9298185943824139460677),(1625,125355601207437),(1626,1121499673590669476),(1627,1031423831812767891),(1628,140200014921900),(1629,14295408774),(1630,2109620692289712716710386317246500),(1632,14647106647829904506884),(1633,14647138180724011745284),(1634,1824010081726464031),(1635,9371972920119111884869),(1636,8412616117600708796470),(1637,8412670170691841892436),(1638,126451958227045),(1639,42540427933790804668009347026909831378),(1640,139103321907345),(1641,9003002017000365129797),(1642,17114833079),(1643,64986515114354796263473287),(1644,860283745827127432),(1645,1098981675319574661),(1646,1153060608130064552),(1647,68916889132202542184505492),(1648,4612172464368527310884),(1649,3136320334185749331972),(1650,56826191711672146827321412),(1651,130307430523045),(1652,9445872512250003554485),(1653,140754200223957),(1655,9445881522749001416894),(1656,9335079445721897148584),(1657,12483698833),(1658,12617908287),(1659,7822131125818600448055),(1660,69825498669118),(1661,10404368998033204142103),(1662,1130538760897487046),(1665,135252212596895),(1666,53332421550148),(1667,572010485097168925),(1668,572010485097603104),(1670,140204712845471),(1672,373832857690759190),(1673,4501496501875354673202),(1674,7674777876553733906572),(1675,887303695062114436),(1676,1067478469435760805),(1677,3837386691973973729321),(1678,572017632325591071),(1679,77380587633871627382005948),(1680,9408812373323179221193),(1681,122609976574111),(1682,571987942693019695),(1683,2066283061725517496327),(1684,1148557009710989502),(1685,103366375375007),(1686,69825297080351),(1687,7932996253789706584092),(1688,2250764014361342476316),(1689,9298276029015122174128),(1690,4648863266889523363870),(1691,125357748953229),(1692,972895730905170079),(1693,68725651243067),(1694,68725651234845),(1695,9408965508355497582782),(1696,69827176046639),(1697,30226798351064124178899015),(1698,1148557009576886460),(1699,4575283472122610548780),(1701,261235719509737488),(1703,3542180230654153293840),(1704,3320778767723590647824),(1706,1040453574143418569),(1708,25390246441303524251942918),(1709,2576123542325278554671949927587881),(1711,2066283061726054572070),(1712,68725651152941),(1713,468430992672219143),(1716,544994935452770340),(1717,103915996545052),(1718,139100503318676),(1719,9298163434072474353694),(1721,486445941273698372),(1722,125063569395507956368249110870820010805923681013061917536849805316),(1723,14610258205025279508553),(1725,468429892825489444),(1727,17249050750),(1728,17248010364),(1729,3837377684775725842509),(1730,9003002018100078477460),(1731,5192923331761572236401782127566916),(1732,4612154448318535409700),(1733,572024229194244175),(1734,572024229395554336),(1735,3837174991453258162181),(1736,3837359659931050491912),(1737,66498779337639292866560134),(1740,127008023158985),(1741,118210252169397),(1742,3837174995301750185989),(1743,1783486482179801134),(1744,69826370846779),(1745,68725181653069),(1746,4021840617514677665836),(1747,4021840617514677665853),(1749,50583642480708),(1750,139103053660317),(1751,604183655912936430039030988932),(1752,574473094970082794893888102536),(1753,1824027674583752780),(1754,1783495277937418316),(1755,8228216240753963761694),(1756,1148557009912430780),(1757,77078245480477032680317118),(1758,1130537659036631188),(1759,633901773675243376237606232229),(1760,54708505568571483967103049),(1761,99516809453716),(1762,981902929958609095),(1763,1040453574210543817),(1764,574473094970082794893887996036),(1765,574473094970082798742581878982),(1766,140204712960173),(1767,76473782561661418051313829),(1768,4464566959640202780692),(1769,1040453574210543748),(1770,69827377872990),(1771,8117490733720443977873),(1772,139654017458350),(1773,3837359659931050475552),(1774,4612154448320548937801),(1775,32946918275626545650696196),(1776,2211030262614319319231187575676989),(1777,3800281511003225767943),(1778,468430992672694351),(1779,436893149621911583),(1780,1107986125593895081),(1781,1148538315999994054),(1782,140754200223925),(1783,1992383480595044417540),(1784,436900845800652817),(1785,62871669684270893469147278),(1786,9445746397715736682697),(1787,9445746394416597770399),(1788,110510717608068),(1789,564568668108869364577133568069),(1790,118760746164357),(1791,139103321890964),(1793,65289816579496121080184976),(1794,139103321907359),(1795,140202833535133),(1796,3837377677628094857224),(1797,1035941177416278153),(1798,609136020865042665328319463561),(1799,140204444524769),(1800,14610384289870383587374),(1801,136904768659639),(1802,139104933036248),(1803,563003286043754525),(1804,563003286044188704),(1805,131404995559591),(1806,1148557009711120574),(1807,118759403692165),(1808,855780147139395729),(1810,972895729294057607),(1811,1121531562515169481),(1812,9187514495383337762963),(1813,14496702599),(1814,99515802632324),(1815,1076457629264707728),(1816,436896998315253782),(1817,423386199433338911),(1818,4464575992129231691817),(1819,14496997523),(1820,121502545199136),(1821,30225949719762040749342724),(1822,8412674663849934520452),(1823,73752887527039391577047172),(1825,76473782561666368001245357),(1826,69825297104955),(1827,104466222522513),(1828,959370086871089300),(1829,104465417216157),(1830,453117490250211826354417614911),(1831,453124442385452955703035224137),(1832,1153058410180968679),(1833,7527046278734169563268),(1834,10537279621),(1835,1108004270019092678),(1836,99516339626118),(1837,9187519006128649724039),(1838,131407076384942),(1839,140748159950993),(1840,140204712829085),(1841,1153058410180960485),(1842,1153061707238858909),(1843,3837377684775725768740),(1844,104466222629009),(1845,9408830369026970452008),(1846,1148555360644874430),(1847,572004987136368662),(1848,454914145604149268),(1849,69827377872958),(1850,1153024870847832212),(1851,136904298971356),(1852,9003002018649834406021),(1853,118758598484101),(1854,1153061707238989983),(1855,436899747228540957),(1856,9408884439714182586569),(1857,1031427680908943508),(1858,9445881514501254799550),(1859,981888634763567250),(1860,1040450275608510662),(1861,139104060448925),(1862,9445872513900345000093),(1864,43866146631948389887044361614792900612),(1865,9445881514501254660255),(1866,9335178530960543547549),(1867,9445746397715736682641),(1868,1108004270019068111),(1869,16711950484),(1870,140754468937943),(1871,16980582615),(1872,139104933036245),(1873,11342610577),(1874,9445854496202428293336),(1875,9002984002601856114836),(1876,118758598410373),(1877,1121499673456427156),(1878,130307430326444),(1879,14497161351),(1880,1044931881915957383),(1881,1139528917520589001),(1882,139102651064477),(1883,14430052487),(1884,103365905580191),(1885,4612230984222426505236),(1886,688320656035441644330211852306),(1887,11342610567),(1888,140754468642997),(1889,117111478624404),(1890,9445872500154570481852),(1891,1139534415682830552),(1892,8302034753247350726857),(1894,1031445275242733749),(1895,118209647952019),(1896,16913375373),(1897,8449581680389965119635),(1898,9003056070092773687460),(1899,140750106206353),(1901,1153061706366836926),(1902,9445872495206566863053),(1904,1153058410315055285),(1905,1108007568822436055),(1906,9187586568371612352681),(1907,9335097462319832506541),(1908,127008023060627),(1909,14496997533),(1910,120958427046042),(1911,563003285440184388),(1912,125908377215123),(1913,1148541614937571536),(1914,1114133),(1915,140754200207543),(1916,17114259622),(1917,14497161385),(1918,1121531563521876184),(1919,9335065929974743187652),(1920,127005875388585),(1921,123709353525384),(1922,14497128581),(1923,9371954918370355814558),(1924,118761685704839),(1925,136904701649097),(1926,139102516601013),(1927,136904567234743),(1929,1837521980522930254),(1930,15101141161),(1932,31133308234806516242522134),(1933,139654017433777),(1934,1031427681311695017),(1935,1040435979809603750),(1936,139104932913353),(1937,9408911461862038323398),(1938,1837528577726980174),(1939,38386715538020300621275180),(1940,604186074354943536044875022504),(1941,1040457421293019305),(1942,1842018980395655174),(1943,123709689569481),(1944,126451958227017),(1945,20771662123343139749479963945970319366),(1947,792726454291046533),(1948,69824827285535),(1949,139104932503700),(1950,572025878662783005),(1951,563017029805056045),(1952,436900845800644625),(1953,9150593984538441056401),(1954,1886474563802468113945743834931206),(1955,136127403299347969266239420352513815232516),(1956,4612100380382988746797),(1957,3210102794784923336711),(1959,463918596079820822),(1960,1121513419298078901),(1962,1103479775576621203),(1963,127005875388591),(1964,1098994319703179412),(1965,5192923331761572794916313897599148),(1966,9335097462319832539309),(1967,9335178535359059173437),(1968,4021858626415561875526),(1969,1153061705090981983),(1970,1067469673342738564),(1971,77078097870495646521802942),(1972,1130538761300148439),(1973,140754602598576),(1974,572025879535558743),(1975,563003285574426644),(1977,125906632220841),(1979,4990047236500344315685013342699654),(1980,40878466961410820634091620507504132230),(1981,74357498236005667703169159),(1982,73753035317191154398240964),(1983,1107989974488637606),(1984,1153060607592603709),(1985,74357498236005667501957255),(1986,8744783632612264747156),(1987,123708548391060),(1988,9150593984538441228436),(1990,1115167943809529880737083957033292312701272068),(1991,77380587633871626576560285),(1992,140754200363221),(1993,572011034853392434),(1994,4685909891720273322016),(1995,140204713033911),(1996,127008023134409),(1997,544758907139085352216846114964),(1998,17181311037),(1999,17114259634),(2000,5192923292768438699446070352977961),(2001,77380587534779238151594132),(2002,257522661737708708588855566374),(2004,4021840609816753848364),(2007,314474552489432276285918879799),(2008,3726494533608875917317),(2009,454914145738465353),(2010,1153058410180968631),(2011,121501739794452),(2012,633901773896676370955582980116),(2013,3800281511003225923606),(2014,2048763556029139360751868812107782),(2015,274752016621166630),(2016,92918531563652),(2017,4058752127208774099017),(2018,4058752127208975425609),(2019,40545916528959928319303275651009159238),(2020,1148557009039884445),(2021,54432000286740),(2022,9297726534876007923742),(2023,954862087519248519),(2025,38084705520614419095715870),(2028,391843957598109715),(2030,1918587496001439842308),(2034,140750240563369),(2035,436899746758762513),(2036,563003284634443793),(2037,999917878961578119),(2038,900799096821612576),(2039,572025878662840349),(2040,125357748330601),(2041,92918665855108),(2042,77078245480481981489201327),(2043,69826371084375),(2044,79171347030045),(2046,14497161256),(2047,15101141049),(2048,38386900045993434027507756),(2049,123709689569425),(2051,77380587633871626241147053),(2052,53332622811168),(2053,240187571441019956135555612716),(2054,1044935730676441223),(2055,16711884884),(2056,563000536124137532),(2057,9076870068535266042022),(2058,9076870067985376010409),(2059,9298059812248247607377),(2060,27203967239144242988359686),(2063,30224768984008543076139012),(2064,9445854496202494558262),(2065,572017631654699070),(2067,118758598393988),(2068,136905774579814),(2070,140749300940957),(2071,4685936896273862271023),(2072,999917878961954963),(2073,3726494533608876089364),(2074,1044931881915957381),(2075,1153045214430683344),(2076,14161526967),(2077,2028389530096798342708507990704134),(2078,837764648178663557),(2079,2576175532784245092756994428166197),(2080,299614134230816775455837233205),(2081,423386199232208969),(2082,572004986935435337),(2083,247617931981227831982626873365),(2084,3726512549656854413357),(2085,8560329705974398263431),(2087,1783478785128718412),(2088,1648378493358686257),(2089,1121500773102223529),(2090,4612068857384821760029),(2091,77078245480485829779841196),(2092,222854899623056136557652131844),(2094,990909029500354708),(2095,9076870068535266394151),(2096,1071983720276615337),(2097,31435797804513967284232200),(2098,14497259701),(2099,30830929165428868883472390),(2100,36573843213834234657816612),(2101,121501874036756),(2102,3800308533151081603113),(2103,2576175541549621358743060123844639),(2104,1153058410315284705),(2105,1153058410180911287),(2106,1148555360645005502),(2107,14497259667),(2108,36573843430010865532084232),(2109,123709353427077),(2110,118761551102085),(2111,30830486416546749686530052),(2112,954875284611965077),(2113,139104933036257),(2114,549493036447842323),(2115,10537205893),(2116,423386199232012307),(2117,1148557009174192318),(2118,15100870713),(2119,118761551192200),(2121,4685896367175817945126),(2122,2454426608218827128124894301577254),(2123,468429893160902701),(2124,31133566349611409837785129),(2125,30830597097011191943839748),(2126,31435871794169839217975337),(2128,68726725238869),(2129,135802303979684),(2130,609136020532996765652872659092),(2131,12282282047),(2132,1035941177416278183),(2133,69827377856572),(2134,743126927623495700),(2135,4058752127208505663561),(2136,29245592082809698603881568951685464108),(2137,14497259677),(2138,127008492945623),(2139,3726512549656854413353),(2140,1035941177416278159),(2141,54708505568571484302647369),(2142,563009333223710749),(2143,572024229798355023),(2146,3837377684775725506565),(2147,4464575992130506661895),(2148,572025879535263803),(2149,143617668984422448746939432964),(2150,68726725271643),(2151,68726724976693),(2153,3837377674879584247878),(2154,436895898468458528),(2155,30829748429675369062522886),(2156,140749770719391),(2157,563017029469773901),(2158,8117540287059636330629),(2159,2213861519564692922413),(2160,74961665921338911348826269),(2162,554003234286264358),(2164,11342684293),(2165,14647106637931078631428),(2166,468430991934283783),(2167,468430992672546863),(2169,1744440747405905885262942849515524),(2170,118210990252180),(2171,14430052521),(2172,1108007568553853107),(2173,9076798001593969614983),(2174,14647097629632178044934),(2175,6612323053149102333850735174090793),(2178,31435797804511218035236869),(2180,15089828495700107870212),(2181,1783460090947706924),(2184,980481758603432138102689423374),(2186,572025878461669447),(2187,572025877991931983),(2188,37480242601799905253621788),(2189,12839492374438441771036),(2190,807167736690847856388574085126),(2191,350521272111656759660538240724738656163632997490716954155179808358418),(2192,68725651497020),(2193,68725584339004),(2194,8275532634131037903363990971015174),(2196,1416267481562991595131506756624639025998192695),(2198,17115636078020264207270655277385433092),(2200,139103321890992),(2202,9297974232858734542878),(2205,5963285945831437142463892603076614),(2206,76169337213690457744998428),(2207,1751952487889862727),(2211,8265132206217455468596),(2212,68726724984891),(2214,9334876759546456178718),(2218,68916889100670195148488732),(2219,4501505510174120886311),(2223,15053115172981817532478),(2225,11732696745459447185438),(2227,855786744209186958),(2228,54406311020664021645164574),(2229,4575067281746364317724),(2230,980486899120903332527761449013),(2231,15053115190025522962517),(2233,1139510221459947574),(2239,1026941673467609245),(2246,15101141128),(2249,32947065759492297493610504),(2250,69825297096763),(2253,21103259213192929372145870189560504326),(2255,1139534415615606988),(2258,7383104136294748703212583885545492),(2259,1139534407494189084),(2260,140750106321055),(2261,21102670951508460364754357702486966276),(2262,7305658338148032249991),(2265,9500652770469437436107568274426499716190048403460),(2269,69825297080375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c86286712275 0x30c08780010026 0x221c42788b3113e 0x1454001861922de) (w 0x42342e580a50b2e 0x16c42e085cf00a6 0x8ec03580190cf2 0x2242001c0410a66)) (q (w 0x1bfc39d82f7016e 0x2de33886870f6a 0x217a061c7b51a25 0x31602085c10b9e) (w 0x15543df8683016d 0x1cec17b80f1008a 0x432444840b78ce2 0x8841248b2320a2))) (q (q (w 0x1cec3df867f014e 0x419c2aa80f10186 0x245c3cc8005016e 0xd5c17c40a791b2) (w 0x19fc341873b0f7e 0x22cc05388270712 0x18643cc916f110e 0x14e42068405018a)) (q (w 0x172c029908d0006 0x16c42e085970b9e 0x1ac05285150082 0xe00c86790476) (w 0xf0c33d83550f85 0x167c30988bf0486 0x84c83391250c2a 0x147ec88950416)))) (q (q (q (w 0x2d3429b8b3106a2 0x145400c80030a6a 0x10611d80a50992 0xcf40ee910b049d) (w 0x8441c4803f05e6 0x43c7ee88491e96 0x10345fb85550082 0x1ac28a85370a6a)) (q (w 0x6400183510476 0x2a9c1d78fd28083 0x7746c440a79e4e 0x13248338405014e) (w 0x22542aa820b0426 0x145400281371fb2 0x640018b3106a2 0x8ec05285970b82))) (q (q (w 0xa644809110816f 0x207433d86ff0186 0xe0c0468d74818b 0x226441a87bf0512) (w 0x1a1c397881d115a 0x186c2aa81d3018a 0x132426284d1099e 0xe2440e886b1072)) (q (w 0x2cc41a880a50a2a 0x8ec03585c10006 0x10142068041016e 0x1ccc3df40c58032) (w 0x74c8d982ab066e 0x1314268861b0416 0x20e4446808d008a 0x207441a886b115a))))) (q (q (q (q (w 0x17045988351014a 0x10405b823b00d6 0x1a0c0ee8405081a 0x64062867f0532) (w 0x3f4a022c5150006 0x132489480a7076a 0x8442aa8733067a 0x19fc022813f1e96)) (q (w 0xd4428a80c503ba 0x170400c80031662 0x8ec05280410b2e 0x29c48f911e808b) (w 0xd4411d80a50a2a 0x23600c80031662 0x21b4062c1d301a1 0xb62064c8911a96))) (q (q (w 0x216c44d8867018a 0x3241b28cfb10c2 0x134430d8555066a 0x82c04684c9098a) (w 0x4c00b91051b1e 0x1eec39b86711fba 0x1a241c487b50dfe 0x17041a8806b0d16)) (q (w 0x2dc11d80a50b2e 0x145402285390082 0x211a00bc0190006 0x2fdc0878555227e) (w 0x11429c80170036 0x14540208597016e 0x2cc411d806b014a 0x41a200bc0190006)))) (q (q (q (w 0x106480888d0416 0xd4433d86ff0532 0xd440204045903a 0xe043e14041903a) (w 0x42f434380410e5e 0x1061a88389008a 0x2cc434190cd11b9 0x424020881d014a)) (q (w 0x2d3429a8bed0206 0x145411d80170b9e 0x1f12022c0030032 0xaac3f6408d8b9e) (w 0x2340c081872366 0x82c02284c509a2 0xd44052881d111a 0x1a0c33f829903ba))) (q (q (w 0x2fb408181090082 0x145429a823b169a 0x6400180170b9e 0x1143d18f4a808b) (w 0x40c08480410d06 0x173c5f68b4d0a6a 0xc1a88515002e 0x201467440038032)) (q (w 0x3f3469488830736 0x182c3048599078a 0x28f407f830b002f 0x8ec052860100d6) (w 0x8bc00180190cf2 0x5e30080168083 0x942022c6ab1415 0x32f414684f91d22)))))) (q (q (q (q (q (w 0x317405481dd1ad2 0x1f7c3d08aa9041e 0x239433881d30e76 0x419c417884510de) (w 0x184c46e848f1146 0x132400b80450c3a 0x40c07680e90aaa 0x14020853701fe)) (q (w 0x294300806b0a2a 0x103400186790476 0x5e00c840b080a 0xc82022c0ff1479) (w 0x220c1c481d90736 0x18248278fcd103a 0x45a2046c6010c16 0x27e2054cfcd22e6))) (q (q (w 0x45cc26689b1193e 0x2dc354899c816f 0x7640d185991016 0x237440e8389218e) (w 0x1804054861b0c2a 0x45cc89a40a9811a 0x2dc0db8b54816f 0xe2486381d90346)) (q (w 0x184c30c88dd103a 0x5c04680a90c3a 0x1ac052840d0816 0xc00c86790476) (w 0x1454020853701fe 0x1c7a00bc5150a6a 0x1060028137225a 0x77487f82ab1121)))) (q (q (q (w 0x431c2aa82f3067a 0x4fc7a582110712 0x23644688041103a 0xd443038603209e) (w 0xfd4416913c811b 0x63c4ce40b79ad6 0x185430980b7018b 0x84c1d684c920ce)) (q (w 0x3f6444a81030aaa 0x180428a8005026e 0x458c84a40b786a2 0x19c4362821303aa) (w 0x20b466e40c986a2 0x145406480c502b2 0x33e33c86010476 0x33c30d861511b9))) (q (q (w 0x33a068c40b1172 0x29c4458615116e 0x77426490ff0556 0x431c2aa82f3067a) (w 0x4fc7a582110712 0xd4406888d1103a 0x102c206808d016e 0x145429b8b4d0a6a)) (q (w 0x1ac00180170032 0x4002067c23b014a 0xbcc19e81dd076e 0x4fc7a582110712) (w 0x186446e881d01a3 0x23405b80cf0c26 0x2d3429a840d0816 0x145400b83510a6e))))) (q (q (q (q (w 0x6411d806b014a 0x455444140178006 0x182c30485c31f9a 0x2672046c5b10c02) (w 0x42405440b79106 0x173429c80ff0206 0x423405b91551bf6 0x16c43008515228e)) (q (w 0x19e40018017011a 0x8ec052806b0032 0x45340188bd88153 0x45cc67889a70346) (w 0x38144af40b78692 0x2dc4c9899d1316 0x1ac04680a90c3a 0x19e411d80a50c02))) (q (q (w 0x5c2d880030032 0x3248aa80c4811b 0x18242e18f13117e 0x1ac28a860b0c0e) (w 0x16c400186790c02 0x23411d80a5002e 0x20cc29c40a98032 0x27046588435016f)) (q (w 0x186c33385550b1a 0x281c44e880b027a 0x180428a915519e2 0x6404680a50cf2) (w 0x5c2d880a9228e 0x31611d806b0006 0x20cc4a283a11f45 0x1754613861b01fe)))) (q (q (q (w 0x16344c680f316aa 0x26744cf882d1d8e 0x19e40528601018a 0x2a48a38019011a) (w 0x1ac00180170b62 0x34441940c58476 0x25642e68dfb0a72 0x19e428a89eb22fe)) (q (w 0xd4400b85b10006 0x31430c8019011a 0x32611d80a9014a 0xe2417581d90645) (w 0x10440e40cf9e96 0x20cc29c840d080a 0x173446e88d1019e 0x19e4035851500a6))) (q (q (w 0xd4400b85970b62 0x18640548019011a 0xe6c11d80a5018a 0x32467880c90ed2) (w 0x5c2d880190cf2 0x8fc6bd40418476 0x6344198fd92232 0x2d542ea846b184e)) (q (w 0x19a42c684ed131a 0x264c4ce88111d8e 0x19e4300806b0082 0x5c2cb85b10006) (w 0x2a400c808d06a2 0x8ec05280c50c32 0x5e40589e68007 0x3e2200cc0031309))))))) (q (q (q (q (q (q (w 0x19243c2854b0a5a 0x10651e801901fe 0x5f2029c32f12fd 0x5c4f3896f07ae) (w 0x1ae3008041008a 0x236176834f1e95 0x2964de8087028d 0x14546c08eef080a)) (q (w 0x39944aa40a981fe 0x3164cc896f0216 0x1ac00c86010152 0x5c06240a9947a) (w 0x28f4054806b0c02 0x1324262846280d7 0x3260468f2c8153 0xfd2035c06b1401))) (q (q (w 0xb845b680cf8796 0xf2a068cf6b05b6 0x35e1fc83fb073a 0x3e1c28a8b4d1379) (w 0x182c51e89e701fe 0x1ebc17083aa81d7 0x1ac075801881db 0xfec17083ca80d7)) (q (w 0x1ec00740eb87ea 0x1fe44058f8881e3 0xe5c3a687530796 0x7dc3b68e83064e) (w 0x14b4300854b13e2 0x2a42079c0ff0f0a 0xf5c087c3f116a6 0x1f14251826882ab)))) (q (q (q (w 0x3bbc4b7815506e6 0x192430586070c06 0x1e1428a854b0a5a 0x14d20aac9ff0c02) (w 0x3147c389bd0312 0x25540aa801713ce 0x14544cc810b021a 0x6407980ff0c02)) (q (w 0xec234406b80d6 0x28f40358a00818b 0x3a8c51581c880d7 0x1df475f83e314e6) (w 0x293c54883f081e7 0x5661c78a9082ab 0xe3c0aec3cb1fc9 0x58e40280eb073e))) (q (q (w 0x5f6402839b01d5 0x61e03581630031 0x152c29680451f11 0xc4c480458f0a) (w 0x28a41a041898c92 0x7cc133418d828e 0xdac548418f9d72 0x17bc57883f50336)) (q (w 0xb5c085895b0742 0x68e4f6882d01fe 0x2b147b987ab1eb5 0x44c416d83a51522) (w 0x2a420d3c7690736 0x6ce1fd83f5078e 0xe3c64c8a911929 0x68c29b41b78366))))) (q (q (q (q (w 0x14540c389890312 0x9da035c06b0006 0x20a40e4418787ca 0x145406441898172) (w 0x68e6b1821c8193 0x3b520ddc7330625 0x1a9c10f41bd8dc6 0x6ee0dd87c083ab)) (q (w 0x9dc3bc83dd0489 0x25438841d7995e 0x7760cf87d90126 0x8363bc83e51fe9) (w 0x25620ebce7d03ad 0x14b4533898721c2 0x16c400187850a96 0x1ac2e185c10c92))) (q (q (w 0x88640580d0843b 0x279a11fcf8912fd 0x4840294243843a 0x173c30080031286) (w 0x1db40fb81bc80a7 0x1ac1108052837b 0x39aa029c243043a 0x88403585b10006)) (q (w 0x572029c24300a6 0x576075838d073a 0xc4bb821d9016 0x17044c985cf128a) (w 0x2672121c05300d6 0xc4bb824302c6 0xdf4053405380a6 0x32451c8c9d076a)))) (q (q (q (w 0x279a053c48f069e 0x23ca121c06b0b82 0x7c40e889502be 0xbb406483170a72) (w 0x219428a834f011a 0x26c40b1897882bf 0x3cc4b942458006 0x9da079ccd5130e)) (q (w 0x67c0cd809302ce 0x90c122424b872a 0x3c4c2df88dd02be 0x165c30585c30c0e) (w 0x3a122c05300d6 0x33544c38973157e 0x3ce0798113023e 0x250c134c16312b1))) (q (q (w 0x170c001824501e6 0x1804121860b00d6 0x23f4796853881e7 0x165c7e986210942) (w 0x23d40af88f0848b 0x2342cb82452236 0x58c4f5415f8a2a 0xc12180f312fe)) (q (w 0x90e43881ea81e7 0x9b64bc821d128d 0x87413dce071285 0xfe2142c00304da) (w 0xf440d985a101da 0x1ecc14280ed9016 0x9ec30080530612 0xa16079800304da)))))) (q (q (q (q (q (w 0x9b4142859b1415 0x3cc32486010006 0x118c01f8244850b 0x26c2054c0a908d6) (w 0x166c4bc424582c6 0x166c0764289930e 0x18040018289048a 0x14c0bb80f30612)) (q (w 0x3b603582850b9e 0x29d440b837d0485 0x14cc20284071e8a 0x3f4c262834f0152) (w 0x2522054c5cb0b2e 0x3c540548243843a 0x3f4c2648555026e 0x23432485970006))) (q (q (w 0x14c07685cb0a2a 0x2a600c80f300d6 0x172c2cb861b014d 0x3cc324806b0152) (w 0x1cea053c05301da 0x23fc43f80a983aa 0x43408280c91036 0xed41d784a10a72)) (q (w 0x28e488c833b0aaa 0x29c0af861b027a 0x192403585970006 0x1454046834f01e6) (w 0x29e02980ed05da 0x21c439d867f03d5 0x23cc413881711fe 0x7c1ba817f06f6)))) (q (q (q (w 0x173c53a83150a72 0x23417680a70216 0x145402980ed069e 0x14e03585970006) (w 0xc8452381ef143d 0xf7c1ec827680d7 0x14e0298a00814f 0x4362076c3a10365)) (q (w 0x7dc0ee40f382b2 0xe9c19283210ea6 0xb8472541598ed2 0x5fe086845c82bf) (w 0x3e220eac40504fd 0x192402241dd81fe 0x2e042728644850b 0xc7c59c428999de))) (q (q (w 0x25e466a8986851b 0xf440af828c851f 0xa3c0b189b112b2 0x1042e085c30006) (w 0x19fc337873a8083 0x7c1ac82b3904e 0x3fc53a8c9d0a72 0xbb422b8087028e)) (q (w 0x10bc0ea8fbc858f 0xd3c16389c104fe 0x15444ac90e1133a 0x285409b813f02c6) (w 0x1e1428a854b0a5a 0xa142e185c10c92 0x10602980410032 0xc5c18a8fb10565))))) (q (q (q (q (w 0xb8414641d58a72 0x9fe40583d107f2 0x28f407f82211f11 0xace3c2854b0a5a) (w 0x27ac2e790e1129d 0x152c2968a670442 0xd9a110c5b10f0a 0x88415942c782ca)) (q (w 0x2632110c0410032 0x3e1c3e08551055a 0x173c28a8a3d01fe 0x26744a280eb06e6) (w 0x264c0b1821d1016 0x10402980190442 0x8863cd85a281d7 0x145421780f9016d))) (q (q (w 0x3cac4f140b78b76 0x2c047c442ad93ca 0xfca16ac94f0567 0x2f4c4f58805073e) (w 0xa3455e82e105aa 0x1e142a5852d07a2 0x3e3216bc00312fe 0x1ee42dc873b0cfe)) (q (w 0x14dc29c8551003e 0xb6653a83151936 0x58c7c489eb01fe 0xb5c4d3834f05da) (w 0x1e1428a854b0a5a 0x104029800312fe 0x3cac4fc42d781d6 0x381c4a942f79962)))) (q (q (q (w 0x20e45a688af1e56 0x10cc2178435103a 0x90c2a88515085a 0x1454136827b1f0e) (w 0x3fc02080530006 0x3ac085810d020a 0x17b424b42f985ae 0xfdc13b8295033e)) (q (w 0x13a4605816702d2 0x2b0473e81c70ff6 0x250c405863307ae 0x1e6c39d429592ba) (w 0x14d45a680f9208e 0x3e1c121842f1072 0x207409e8551052a 0xbe4176808d142a))) (q (q (w 0x3fc02980030a2a 0x3ac085810d020a 0x3354505424385ae 0x87413442f984da) (w 0xbe450a813d052a 0xc07f810b0486 0xb5c075804100a6 0x9b413f827a8487)) (q (w 0x90c16b8bd10006 0xd3c17682d884d3 0x104029851504d2 0x912020c24301d6) (w 0x916001828f04fe 0x7c14181d5203d 0x29d418a85370a72 0xbb40468a15026e)))))))) (q (q (q (q (q (q (q (w 0x90c0208245069e 0x3ac02980030a2a 0x3c544e0404185ae 0x3ae17b89b080a7) (w 0x28020eac5c312b5 0x313464c40418082 0x3c043ab89208487 0x87a134c6e9048b)) (q (w 0x9b67ec88950562 0x7bc04f8753152d 0xc840cf832502b2 0x5520acca0f0ed2) (w 0x293c0e3415582ce 0x5540cd427b82aa 0x12ec173809e84ff 0x293c13f819707e2))) (q (q (w 0x20440d3427f82aa 0x269c6b689ea834f 0xa5617d8a1e851f 0x6ca16bc1a71361) (w 0xedc05440f381e6 0x2a619c833b0fc2 0x30c39d86a311c5 0x1f948ca914906ba)) (q (w 0x1a8c83340c38f32 0x2f9c16cc0f90e76 0xae402483bd026a 0x1f9426588d9117a) (w 0xb6217bc5150aa2 0x30c17b81370662 0x1f9402484cb11b2 0x172c2dc85390aa2)))) (q (q (q (w 0x1e645088a3d142a 0x30ea16cc0410a2a 0x3b217bc7690736 0x204407940ed9022) (w 0xbe612c814681e7 0x25bc19081ef1d72 0xc2e020861d18a2 0x8fc186c1a713fd)) (q (w 0xc3c2854b0a5a 0x3fc18580410c12 0xcc66a1873a865f 0x209c09b82f50aaa) (w 0x251c54c8407080a 0x1c455f8539029e 0x3c4a0916f0072 0x48408a81250b96))) (q (q (w 0x1e645e8830b147a 0x184c30e86090a2a 0x279a185c32f0082 0xc32197c0410c12) (w 0xc2e00c832f0616 0x26620c6c3cf0319 0xb84527430b8616 0x3242186c3f507f6)) (q (w 0xc341cf838f1522 0x255219ec8110667 0x192414285c321c2 0xa163c2854b0a5a) (w 0xd0e190825907e1 0x2a642dc843314bd 0xdcc1cc8c0f1486 0x375426582b90686))))) (q (q (q (q (w 0x436c0a3814b0aa2 0x14543cc8a11075a 0x6418582850082 0xa3c14a82d68693) (w 0xa3e19081ef148e 0x1e142a5852d047d 0x293c1a1423f8006 0xc840f78cab028e)) (q (w 0xcb411f81a7142a 0xa141a4835f051e 0x279a11fc0190616 0x4dc0754285850a) (w 0x16344e080f90866 0x3c2dd8071029e 0x14e42a8842d12b2 0x69c28a8a15147a))) (q (q (w 0x1c412f4285850a 0xa3e5488225844a 0x45409282d90509 0x6411f80ff0242) (w 0x87a11fc9990616 0x4c233421f856a 0xb1a142c4070a72 0x101c82c42958bde)) (q (w 0xb661c8832885af 0x14543cc85b90661 0xca678a89a08617 0x4052198c8df1f25) (w 0xd0e3c08f2b182a 0x43a1a4c2870625 0x310c4aa83cf1816 0x3cc4ff410f8b9e)))) (q (q (q (w 0x25ba079c601021e 0x3ce07980410c3a 0x28f41b980ff0319 0x3a087c0411486) (w 0x255475f89ff052a 0x3fc0858ef500f6 0x43c300823f147a 0x10430e896f01e6)) (q (w 0xbc418540f3865e 0x26b2087c40501f2 0x3ce001898501e6 0x414086881d1071) (w 0x3f20c6c5390a6a 0x3c4a4811302d6 0xb5413b874b1e2a 0xa5655e8ad1068a))) (q (q (w 0xa5614a8329134d 0x1cec41382eb0022 0xef43518279026a 0x22dc061843d1122) (w 0x2364247810f11a2 0x16e441c85c1114a 0xeb43c2854b0a5a 0xae464d879921b6)) (q (w 0x1246ea84cb031a 0x2c5a061c5150aa2 0x3cfc8ca8105021a 0xae40618a430a6e) (w 0x28542a88dd50092 0x10428a87991422 0x27e2061c0f3047e 0x3b6115895301da)))))) (q (q (q (q (q (w 0xc0407684330529 0x2b44446827904ee 0x152c1d683bb0682 0x469c02940ed8c92) (w 0x1cbc24e8d8308d6 0x1ec07687e922be 0x209c696814700b6 0x434024845d103a)) (q (w 0x154407f81050216 0x14542968a150a72 0x3cc11f80410f0a 0x6dc02940ed8186) (w 0xb560ee8538852b 0x1e1428a854b0a5a 0xa8404f40ed81da 0x1e94745819f097a))) (q (q (w 0x16c40a3807b0102 0x14e407f810b128e 0x3b44d8823f0a2a 0x152c29682d50186) (w 0x6da076c7850a2a 0x115c21980eb1022 0x204414a40eb885a 0x1544075805380a6)) (q (w 0x3b406180f30a2a 0x40d4103826081d7 0x39c35a9026852b 0x16cc07c81351bde) (w 0x10142198593055a 0x152c2968457080e 0x10b407580ed0f0a 0x285428a85510092)))) (q (q (q (w 0x9a44fb42ad81e6 0x9e460b4269937a 0xf3469687eb04ee 0x2af44b783ad078e) (w 0x47c089800f157e 0x279a16ac9551f12 0x14b413482d50b66 0x10b425087850a96)) (q (w 0x9a459e89e684d3 0x14542a882ad0a2a 0x3b4079823f0082 0x168a075c9ad01d6) (w 0xb5c8af87330362 0x14d41ff90452336 0x15440248f2d020a 0x14c076c5150a6e))) (q (q (w 0x28542a8804902fe 0x14dc06180f30082 0x11411f80eb0a2a 0x3e1c022405381d6) (w 0x1240bf80ed1342 0x285451e80ff0aa2 0x3ac02980f30082 0x43a022c515047e)) (q (w 0x1e6486d818d0b72 0x2612029c515208a 0x7aa022c003008a 0x410482440c38506) (w 0x222c792873b11be 0x221c15887e10762 0x2a419d833910fe 0xd3c28a854f0866))))) (q (q (q (q (w 0x118a075c61905da 0xb5c24780ed893a 0x15541428137104e 0x1454046800301d6) (w 0x1864309823f008a 0x1a9c21e40eb8082 0x22143f088d50e76 0x153c054833b0672)) (q (w 0x40fc79940a98c32 0x3ce176834f0f32 0x3bd4751807b013d 0x3a2c1d082a1033e) (w 0x3e1c24c89c11292 0x16c407f810b2232 0x7c58a410f8c92 0x63629c83170942))) (q (q (w 0x155409b80f3021e 0x184c30c80eb0152 0x234176834f0006 0x11411f80410a2a) (w 0x3fdc1db871c81e7 0x43e48c911922be 0x6c6596821f0fd5 0x223406a827d21bd)) (q (w 0x6c41db83b1056e 0x1274254846b00d2 0x20ac43f81d3021e 0x205c40d884110d6) (w 0x14e408680c9103a 0x41145e782ed0006 0x2dc02080530866 0x4dc28a808d1682)))) (q (q (q (w 0x11411f834f142a 0xb5c413833080a7 0x14c034c407080a 0xbb402090450866) (w 0x4dc5a08515011a 0x14e022823f142a 0x3fc05bcf871379 0xedc8af40c98a72)) (q (w 0xa0c413881d111a 0xc5c06ad195003e 0x32429984a11e8a 0x2d0450a813700a6) (w 0x234176834f01e6 0x8fc0208bcf0a2a 0x632029c649008a 0x155409b80871dea))) (q (q (w 0x186407589b70152 0xd3c00186090c26 0x10428a808d05da 0xe0298045047e) (w 0xc5c18a84a101a9 0x4dc0ee82ed0a72 0xc5a08a150153 0x1e142a5852d00a6)) (q (w 0x10428a808d069e 0x3e22001c045047e 0x184c30c82d7016e 0x1043c2854b0a5a) (w 0x41404680ff0a6a 0x11428a80030a6e 0xec48b64053847e 0x270205bca111486))))))) (q (q (q (q (q (q (w 0x3e247c38963067a 0x466c05b80ff0a5a 0x43440e80531682 0xc29a8537020a) (w 0x23417687850a96 0x8fc0208bcf0a2a 0x302a001c019008a 0x6cc612801985b6)) (q (w 0x1b9c7bb86c28083 0x14e60a86be808b 0x30205bc2cd1829 0x1ddc3b180c185f6) (w 0x34c2064c0ff13fa 0x266206ac2b90516 0x37a45b640c98192 0x32600180c881d7))) (q (q (w 0x2fd2035c2fb00d5 0xd1c1a090a303de 0x1ac08c800f0452 0x1ae17d8399141e) (w 0x3ce6b68bed1405 0xe5c5b68bf515a1 0x14545f68a48821f 0x8a407a8370831b)) (q (w 0x1d1c568834104ee 0x2d7c0f78a1f17ea 0x3cc087818d19b6 0xbec001851512ae) (w 0x3ae17d80ea81e7 0x3ac50f81ef1969 0xbec03580f30eee 0x20347c7406b8192)))) (q (q (q (w 0x28b405b89208193 0xd1c3ab83410dce 0x164477d40b78eee 0x1ae035899881d7) (w 0x2dca079c6e71ca1 0x2ac413f40f583e6 0x27f2087c399141e 0x484087418d8006)) (q (w 0x6c62848496821f 0xc920e9c13d1c61 0xbfc08c81651eaa 0x77624f84628233) (w 0x9da0f5c3a71869 0x2c6c78e8c6116e6 0x87e1318267057a 0x8fe0fb80870dde))) (q (q (w 0x370a134c1211d35 0xbfc078427d8242 0x454092902681e3 0xfd213fc58f0296) (w 0x9fc0c64285949e 0xa862e08fae84ff 0xab637387230f25 0xc9c75f80f1028d)) (q (w 0xade2e08b4c81e3 0x34216ac51513ce 0xb544de430b9012 0x1ec7e0427f84fe) (w 0x9fe13f89fe85ab 0x1a642e086fb0f89 0x9a46348373134e 0x26a437681f71d06))))) (q (q (q (q (w 0x23ea194c1210ec6 0x3afc634800f00f6 0x278c197c1f70d82 0x7dc07843318242) (w 0x1d8c19882a11372 0x2c2434c40f18242 0x7dc18589f48663 0xca413480f104fa)) (q (w 0x1ae13f818d00d6 0x1a62078c32f13e1 0x163c81342699eca 0x14545f6894e84fb) (w 0xca62e085368617 0x454092827d0616 0x1ac28a80f101fe 0xc82035c18d04fe))) (q (q (w 0x23ea078c1210722 0x9f63768a310e92 0x9f44f585c30a6d 0x3c44ac832f01fe) (w 0xb541338263057a 0x27cc37681f70d82 0x63428a827f00d6 0x1f42035c18d01d6)) (q (w 0x3edc078c92518e2 0x20342c790830e8e 0x2a441fd427d8a2a 0xe6c407832305fa) (w 0x3c6c35e427f8ec6 0x20043888db8857b 0x63479d806a8617 0x258c4078284865f)))) (q (q (q (w 0x25244db85c31cfe 0xd7e202853886bb 0x9f41ae83618a2a 0xcbc07f8121063a) (w 0x1ac13f81ef0ec6 0x87a13ec9f1031a 0x1bb436082d503ee 0x3ac035818d04fa)) (q (w 0x12c83f406b831a 0x9f63b98ee4843f 0x1a6c34c80331ec9 0x1244215848084ff) (w 0x14441618f1b1bb2 0x1d41168ae30892 0xc8417e8a8e80eb 0x1b9c5cd432f864a))) (q (q (w 0x1ae035899886bb 0x39b21b5c92704c9 0x203c079438387ae 0xe366c38534870b) (w 0x2c621c8c2b50fcd 0x18642a84395884a 0x41c44f343ab8872 0x16942fd43bb8eee)) (q (w 0x3a0c630827e8783 0x279c4038a0084ff 0xf662c88a6e878f 0xf6e2ed85eb092d) (w 0x1f4c1fa8709149d 0x14e41878688881b 0x10b42a8430f8e76 0x10f638a85108857)))))) (q (q (q (q (q (w 0x1ffa240c22b016d 0x414a244c1c9059e 0x1d2434d449d814e 0x132410f44a58e7a) (w 0x14542aa8a150676 0xd043f88a2c843f 0x2822254c22b1e02 0x1b9c25444cd8a2a)) (q (w 0x13e6104833a89a3 0x13f60c6881313cd 0x9ee17083ef04f5 0xb841f781550339) (w 0x172c2dc8aa6833b 0x165e3768b068a23 0x57e1e7815f0939 0x34d224ec37319e9))) (q (q (w 0x3a2ccc33b0562 0x2f4c4aa459b8606 0x1c647b6415f82be 0x1ac086881d111a) (w 0x290c1bb837d147a 0x57c4b781350276 0x182424089f7142a 0x1704404806b1402)) (q (w 0x26f20afc4fd031a 0x26b450082a101d6 0x202427e815f0903 0x2d4a0afc9ff031a) (w 0x447432944fd87ba 0xd0c1ef834a8b3b 0x313c4d7434b8456 0x1bb43af8fb487bf)))) (q (q (q (w 0x16ee37387948b3f 0x1736376875f0f19 0x6618680191691 0x27dc1aec35d13cd) (w 0x53c02d84668bab 0x10cc20286158b1e 0x26f22eac9e70baa 0x26fc0c6815f14de)) (q (w 0xadc0c680030baa 0x17047d942b78a2a 0x186e1ec89bc8bab 0xf2c83a8e5d1cd9) (w 0x186a310c2e105b6 0xade0c6815f056e 0x2542022c7730089 0xf644dc46698082))) (q (q (w 0x19ce37689f08cdf 0xadc3398b9b13cd 0x1bb43ca4673831a 0x19f64df866f0cf7) (w 0x26b2334c6691351 0xa845e986690b3e 0x19bc2cf84808cff 0x57c03587dd0cfe)) (q (w 0x120633982b7031a 0x1e3215bc2b713e1 0x167e376875f14ba 0x12040c6815f056e) (w 0x10e458a415f93fe 0x10b421e42b78876 0xd6400f85388877 0xfb48064317862e))))) (q (q (q (q (w 0x27c0ce4359957a 0x139c32184930bc6 0xfb413d81550386 0xe840c782e105ce) (w 0x1e041a54155a1d2 0x9ee26d8496833b 0x2b121a5cc7d1931 0x10f657883a105b6)) (q (w 0x99a137c28304dd 0x203c0c64085810a 0x1d741dd415f82be 0x26ac53e89e48777) (w 0x19e43a380f08903 0x19f43c789b7107a 0x178e4df875d07b2 0x26b2337c3d91341))) (q (q (w 0x1e5c1c643bb8776 0x1d741e3430f861e 0x19c4202830e871b 0xf1e3ae830f8a2a) (w 0x278a339c9bf0f1d 0x133233fc5cd2106 0x6dc4d546a38c12 0x1a8e3ae80f30d46)) (q (w 0xc3e0af830f00d5 0x14541878b3d0cd1 0x27ea187c15f00d6 0x1bb418789ab19aa) (w 0x1d7407986a32042 0x19ba187c15f0776 0xc3e0af830f036e 0xccc1ddce3312dd)))) (q (q (q (w 0x19a60af830f0c12 0xf1c19981d312d5 0x1ac0af86690b3e 0x57c07989f7061e) (w 0xf1e0af861b0eba 0x167e078810b20d5 0x19e43a389b70bc6 0x26fc33e867314de)) (q (w 0x2a422f1c7850eba 0xe8406483fb0f56 0x18544b446698eba 0x10cc7a78405027a) (w 0x163c3a3859e8c2b 0x18544f1867f12a2 0x25a22cfc3330eba 0x1bb45cd8333148a))) (q (q (w 0x10cc035815f0b3e 0x57c18783c70bc6 0x19a44f3406b80d6 0x1ae0af83c700d6) (w 0xcf43fe8e6f12d9 0x57c079806b13ca 0xf1c187832d0eba 0x40ca035c3c7071a)) (q (w 0x46aa0afc34d05da 0x4fc18b430f83be 0xd341768515026e 0x16440a5415f82be) (w 0xcf607f8949062f 0xb4c1c6c05b049d 0x42c19e8af1028e 0xd342a9815f01fe))))))))) (q (q (q (q (q (q (q (q (w 0x145430489850426 0xbb40af833a867b 0x26145da834d0426 0x1ac3c2833d137e) (w 0xd346ad8550867b 0xfd415f8ac4878f 0xdcc2d8859f87f6 0x178e3ae83150a6e)) (q (w 0xcf421983c71309 0x420a19ec06b0a2a 0xf1e4c1897f0ee6 0x18564f28e6313c5) (w 0xd3417685150bc5 0xe8406443c7878e 0x420c3a3877312a6 0x16c429a45e38eba))) (q (q (w 0x19e420283a11f46 0x14542f18615129e 0xf1c08580ff0eba 0x16cc07c8550878f) (w 0x182409b85370a72 0x3e63048a150a2a 0x19a64a98e6312a1 0x410c78980690a69)) (q (w 0x41430482ed0a2a 0x3e450a813f1e5a 0xcf403583c70c12 0x24940858fb680d3) (w 0x26ec61685e30b16 0x1e3c3a3877313ca 0x3e63ae8785137e 0xf1e4c18f2112f5)))) (q (q (q (w 0x162e4a48f2112a5 0x57e304815f1429 0x16c4499892b0ca5 0x16444b18ac51872) (w 0xafc50a813d0296 0x162c1d08af107ea 0xf1c0af80ff0216 0xcf403480f90c12)) (q (w 0x1a6035875d0a2a 0x1dcc37285910f15 0x39443bb89aa81f3 0x3e44d0415f8f1a) (w 0x16444de40f99356 0x1ddc1e3ce15067b 0x3eca2f1c75d01f2 0x25541d08fa30b62))) (q (q (w 0x42c2f180ff0cf2 0x27c436f89f68bc7 0x1d740af85e30cdf 0x73471c45e380d2) (w 0xf3c4998ac512c6 0x2bc41fa8c49057e 0x2cf44a446738742 0x1ddc70a85910ce6)) (q (w 0x18243ae851501f2 0x19ce27b8c7681f3 0x57a07cc36101f1 0x3e607c875d0cde) (w 0x12043b9908313cd 0x3e603485e301f2 0x1e342c887771341 0xc5c4d0415f8f2a))))) (q (q (q (q (w 0xd862c886f4862f 0x57c18b87771c2a 0x1bac4de43178eba 0x1a7c3ae815f062e) (w 0x1a428a86091412 0x57e07f80f900d6 0x269c4a387a50191 0x3263ae87470eee)) (q (w 0xf3c4b4861d1411 0x269c4a783a107ea 0x32470a9083137e 0x1e1428a810b02be) (w 0xfd2064c0f900d2 0xe845788ac5079a 0x28f42d889ad12aa 0x324034875d174e))) (q (q (w 0x26b453e89e68193 0x1a1a034c0690192 0xf2a064c67103c2 0x57e3fc80f99b9a) (w 0x270c1e582971515 0xe84578859107ea 0x1d74814858b1c2a 0x38541b0878c862f)) (q (w 0xc5e18b869f0eba 0x25246e683a1019d 0x385418b85911386 0x1bac2fb8710862f) (w 0x296c3ca87d5052e 0x256c2c883a115e2 0xc5c3a387711386 0x245218bc75d0f66)))) (q (q (q (w 0xd862028a8b0df6 0x32641e587230fed 0x1e9c1cf83a112a6 0x2bc414b830a8903) (w 0x1d7454589430617 0xd8418586688b17 0x2f8c3ae8a8b0b16 0xc2e3ae84811516)) (q (w 0x1e3437a8dcd019d 0x31bc64c43618eba 0xc2c34f8361073e 0xc5c22b8a010f4e) (w 0x25d2185c06b0216 0xfd42aa8a4f027a 0xe8457887d3052e 0x40a44ad89b30866))) (q (q (w 0xc2c3a387710eee 0x1d7428a810b062e 0x2cf44df430b80d6 0xc5c3c285151c2a) (w 0x3ee437d80c8862f 0x16443ca86eb13ea 0x1dc481489891386 0x1d7428a83170e8e)) (q (w 0x14547db8a56862f 0xc2c50083e90eba 0x10341b9831486c3 0x27d42aa813d12ea) (w 0x30c4219909d05da 0x1ddc81489891366 0xc5c1b087470ee2 0x1ac3ae85150616)))))) (q (q (q (q (q (w 0x33ba034c0690612 0xc2e3d387f709ca 0x266218bcc3f0e21 0x33a44cc43618736) (w 0x1644375879487d3 0xf1c1f489bd0903 0x3aaa1e3c06906c2 0x266417b83211b7e)) (q (w 0x1a4442b42f78eba 0x26643ae83211d56 0xd843ae878d05ee 0xfa6523899885ef) (w 0x266217bc36105ee 0xbf45ef458b99ba 0x26641d282770f56 0xfd41fd82bf0b16))) (q (q (w 0x162e1b0875d0f1a 0x178e6748fb31329 0x18544a98e7f12d9 0x10cc61785548c2b) (w 0x2f842c7840d0c2a 0x178c33c89990242 0x1d7428a87d50b62 0x162c3bb87730e8e)) (q (w 0x1ac1e382f706c2 0xd02034c80f00d2 0x28d448e406b8592 0xc6c7c0890485ef) (w 0xfd414b83ca878f 0xa5e1d08af11516 0x1a4364875d1749 0x162e3b989f6881b)))) (q (q (q (w 0x203c3ca86d50679 0x10cc5e545e38d92 0x162c2f189850c36 0x10343b880690a2a) (w 0x163c4f3440d901e 0x1a4364840d0f2a 0x169424b4069901e 0xb43e4819e881b)) (q (w 0x39ba2c5c69b0d2e 0x4fc2a945a5827a 0x185603489fc8bc7 0x2fd20c6c0690319) (w 0x484195461b9dce 0xfd430d83fa8cd3 0x2fd46358c1a8c37 0x19d430d839f1932))) (q (q (w 0x19be03e90868c37 0x1d9420e811f0b15 0x19f603981468b17 0x9dc22482330d85) (w 0x1a5c477869a8467 0x11dc0a3467f8eca 0x80434d44778296 0x1d40074691883a)) (q (w 0xb6c1f94075822a 0x235a351c34317ea 0x145429b859d1e5a 0x1aa61a989848d4f) (w 0xfdc39e87410579 0x1f941d687970faa 0x419c26084cb2046 0x1a9c2d885bf0b66))))) (q (q (q (q (w 0x2c9450a842d0092 0xaf63ee85150c12 0x1f52355cc811309 0x37dc24b87a90bb6) (w 0x16942c6896f185a 0x25ea356c9ad13ce 0x186c35646c59642 0x1aac36482bd0eca)) (q (w 0xaf60c686150d8a 0x2b541fe90ad0d35 0xdcc1d089550216 0x1aac3b28675057a) (w 0x18540c686c90d52 0x1ab6199896e857b 0x6cc35685a51359 0x2a4413246ad857a))) (q (q (w 0x169430d89a08dd7 0x21c7f8833312c6 0xe7c1c78b610dd6 0x63436482bd0d5a) (w 0x103215ec9f70c2a 0x12e407c8cef0616 0x28043bc8a571516 0x422a206c6ab0eca)) (q (w 0x3e464c86ad8e46 0x103620686ab1402 0x1bb628a8b3d12a9 0x1afa38dc1631401) (w 0x1c6c206471f8e46 0x18540c682bd13ee 0x25bc6178e6e857b 0x19d47ae82850c36)))) (q (q (q (w 0x6344cc86ab0d92 0xaf41b082bd0c2a 0x2a445b08260850b 0x19d47b981f701ea) (w 0x1cde2e18b028c37 0x279c304896f12aa 0x26640d383330cd2 0xa164fb8285057a)) (q (w 0x267a206c40d13ed 0x5f4500466982c6 0xaf4142840d0cd2 0x26b20bec615031a) (w 0x3d44b785a50d46 0x1b247f886750666 0x2614798871b0fba 0x2302142c4570dba))) (q (q (w 0x169438d42bd97ea 0xccc4b782bd135a 0x26141428f31073e 0x18540c6817d0dba) (w 0xff460f847682fb 0x2cf44aa858b0cfe 0xc24408851513ce 0xa1635586c50d92)) (q (w 0x1d3417e8233001d 0x426a119c7db155a 0x194c07481090092 0x145429b8b25142a) (w 0x8cc4aa85c30c12 0x2014500881113ce 0x19d436286911eba 0x266436486ab0eca))))))) (q (q (q (q (q (q (w 0x4263558675050a 0xe7c1cd87cb1e51 0x1d944fb86750212 0x18540c686c90d56) (w 0x44c7c4410982fa 0x3a119c54b0a5a 0x1bb41198285a1d2 0x2a4353440d93ce)) (q (w 0xbb47a58b25142a 0x14542a5852d069e 0x2cbc20640a98c12 0x2a44d6440d9fe2) (w 0x19d407a89e7057a 0x20443648069081a 0x2a64028a011332 0x1b2466d80750649))) (q (q (w 0x2d8437540759fe2 0x21c575807505fa 0x2a43b4861b1fe2 0x5f440286150a5a) (w 0x1d60c686c90212 0x994054c0871379 0xe7c1f7838f16c2 0x1b2408489f700ea)) (q (w 0x25ba03ac17d031a 0x26b403885a502aa 0x39ec11982bd001e 0x204440280690a96) (w 0x19d407a87b31b02 0x186c4cc8ba712aa 0x3fc42c9898513ce 0x1d422b86dd1e62)))) (q (q (q (w 0x1b2430a817d1022 0x1a42a5852d031a 0x426161872a80eb 0x25bc2d281b71359) (w 0x5f64c2871b0666 0x2cf44b7815512a9 0x1b2428a854b0b4a 0x20444f388050006)) (q (w 0x2cf4159895482ab 0x26640aa89ad06b2 0x27c44f38087047e 0x20446c089bd130a) (w 0x1b2436986cb02fa 0x152c29686150006 0x1d403487b30a2a 0x1854368800280d3))) (q (q (w 0x1b0a034c07500d2 0xf2c356405380a6 0x9fa03acc99073e 0x2d8438f415583ee) (w 0x2ca20bec77904ee 0x1e04809418d882e 0x8fe1048b928467 0x2e020c3c3dd030d)) (q (w 0x29c460427f8e56 0xace278865a814f 0xd6638385f70fa1 0x11721eec30f0625) (w 0x12bc492440d8092 0x9fe185827e882f 0xc4a20bc4170fa1 0x47c5b8445d83b6))))) (q (q (q (q (w 0x13c62d4817488ef 0x345a2c5c061049d 0x15d46014615805e 0x1a462b98bbc8c37) (w 0xea2351c75f1d49 0x15cc84743a98d9e 0xd663b283588d4f 0x415a356c6d320f1)) (q (w 0x1b6c84e46c58efa 0x1bb61a690988dd7 0x223a38fc62d2169 0x340c4478b9016) (w 0xa5e40282968313 0x2d9a0aac76d02a9 0x1d4c45a478d8432 0x5661d381588f4b))) (q (q (w 0x322002c00504d9 0x10d40d740c98d9e 0x9b61a6830e835f 0xc3e3b483a71559) (w 0x151c34a829d1d59 0xc943a987d90eb2 0x4bc19087690bea 0x1a3c3ca412f874e)) (q (w 0x160c3a5853f096a 0x2fbc3a385e70fa2 0x3f12347c80d0eba 0xd3483646958d9a) (w 0x1ed61bf90548d9b 0x62238fc5790e3d 0x44c1634189892a 0x13ee09084fa858f)))) (q (q (q (w 0x1ee61d38121148d 0x3c63d485db01e1 0x1f6218bc3170fa5 0x347c54547c38e9e) (w 0x1f6e0b481c68f97 0x38523efc62f1be9 0xe4c60847ed8eee 0x1c843c943938ed2)) (q (w 0x251a3c9c6750dbe 0x42c4a847fd8216 0x1b2c4c14801932a 0x2612406c9ef1302) (w 0x2c844c248258da6 0x13fe27f86309053 0x18c63a487570689 0xd9a415c449001d))) (q (q (w 0x1a842a8436781fe 0x20b666689f08d43 0xf1a1a1c2cd0685 0x1ea449243c783c2) (w 0x177c2f88496905f 0x20ce1e8830a9063 0x316241ac07514ad 0x1064586867f0062)) (q (w 0x20de33a85f50dc2 0x20f61fb82df1589 0x1d9c3d389231475 0x1d43b38a56907f) (w 0x27c2420c96512ea 0x196a421c999120a 0x182424788459f2a 0x36042db85c7104e)))))) (q (q (q (q (q (w 0xe246f7484b92aa 0x213e36c8904909b 0x72242bc1df2275 0x1364071485b8166) (w 0x2da42ec0b30392 0x3de205bc22b09a2 0x2e2a268c22b0f02 0x418242fc67503f2)) (q (w 0x1e7c2d143438686 0x22422d1c6130a36 0x2b0a3cfc37506f6 0x21860f48fb10812) (w 0x2e52437c2ef0629 0x12c2ab48718236 0x125a025c13f0676 0x107c36186bf09c2))) (q (q (w 0x1eac3d4854716c2 0x19d43b387470ea2 0x1c5454147ab8dc6 0x21ce7959061085a) (w 0x246a43bc41f092d 0x132c6cf487b87fa 0x21f62ab8a811986 0x286a441c8c30825)) (q (w 0x21f454085530572 0x7840ed8f4690fb 0x1b9c05b8fb49113 0x22261768888816f) (w 0x191624884930c89 0x1542447c51b0aa5 0x184c28d887d081a 0x205c4238110881b)))) (q (q (q (w 0x207409d8cc2908f 0x21f600d83128277 0x35da44bc51d2111 0x2266804865b1a0e) (w 0x226e1db820b1659 0x286c3f58a590aa1 0x227e05680dc913b 0x224a450c2df07f1)) (q (w 0x225444b81b50562 0x9b428e81371fb2 0x327414182ed1ba2 0x4fc69341b594ea) (w 0x6d617681b51153 0x22ae0f08bc9216d 0x246c456c0ff19a5 0x2c52457c767078e))) (q (q (w 0x100420690450712 0xc6c39c82f1003a 0x1b740f090b71236 0x246c5a1831a881b) (w 0x40408388229167 0x22fe2138efe916b 0x23362c487731c29 0x273245ac8b50f3d)) (q (w 0xbb485b48d380d2 0xfec1628c9891af 0x1df441948df87f2 0x23860838fb09067) (w 0xbc46ac42b7856e 0x35141b983130636 0x35a486386fb0946 0xd4c0348e3503c2))))) (q (q (q (q (w 0x26b46178f1891cb 0x177c291853e91cf 0x1df447348e98ece 0x152c4b782890c16) (w 0x1c1c51d48eb8c92 0x75c32084970be2 0x373420c88e911d6 0x1d9c47289f101f2)) (q (w 0x155a472c35308ae 0x23ae4b7860b185e 0x1df41e88ad104fd 0xccc4fb843311d6) (w 0x23ae08b800e84ff 0x31e0638f631831 0x190a476c3b521ad 0x190e0e381c309ce))) (q (q (w 0x26ea21ec5f50879 0x31a477c93709ee 0x26f462f89ad0426 0x161c66a8985104a) (w 0xf5c2a589f70666 0x23c609e8556818f 0x434a456c8ad1229 0x2c2c0e448f389e6)) (q (w 0x2176058885d0386 0xf9a47ac6490239 0x261247bc27104e6 0x3dc18348f9869a) (w 0xb4207bc75b0a8e 0x17d474642d18412 0x13e436143078ece 0x23ee1fe891489f3)))) (q (q (q (w 0x226c53a88a91169 0x84c64148fd85da 0x240659f8c8291ff 0x179c3b38e79117d) (w 0x24562c38a84917f 0x22ae4c288ab13e1 0x19b40788edd092d 0x3c62f387670b0a)) (q (w 0x227e007806d113d 0x3264286811719e6 0x39e42a18615071e 0x1f5418390070b02) (w 0x125c3d4852311d2 0x179c3368edd0ece 0x16145f5491d8b0a 0x26f2490c5e7123f))) (q (q (w 0x1d2c2a349239e62 0x179c48f80f0924f 0x45c16f889e81e3 0x150c73c8c990c2a) (w 0x23a43ea9007060e 0x143424b87a90a46 0x161448f866d1dba 0x22fa183c5e70ece)) (q (w 0x1d9c20b8edd0ea2 0x425c6a346158bce 0xea485b8d690802 0x22fe33886d703c2) (w 0x286a4a2c2131f49 0x30646238a09066a 0x13cc277848e92bf 0x60c4bbc5a30ca6)))))))) (q (q (q (q (q (q (w 0x209c40e889902f2 0x225c64e83130036 0x36720bcc2ed0096 0x465444b884722d6) (w 0x22a4304889b11fa 0x1c5c45f48fd85da 0x282434a87390a36 0x13cc2e3865c8d2b)) (q (w 0x5242928df8917f 0x14962c3841b0a86 0x25e61dc813d15d9 0x25ee09185f50a49) (w 0x22a444b83b107b9 0x391413643dd85da 0x225c1ee83131152 0x3fc49343dd85da))) (q (q (w 0x1aac1b988aa924f 0x267a455c9990df6 0x25fe4fa8989115e 0xf74457834b1351) (w 0x18244c2899906e6 0x2ba43a3875112fe 0x1d9c4558a3b0fa2 0xd2e1cd86ab06e6)) (q (w 0x13b467980b51be5 0x72c4ae48ab925a 0x1fec30086410cae 0x22aa457c3d50e4e) (w 0x25f432b8653039e 0xe3c1cf8c99115e 0x16c42a588311286 0x1fea455c5f10bea)))) (q (q (q (w 0xe7c64c83cb0e4e 0x182424b8a01115f 0x33cc6f9492d8c02 0x22bc32084e704aa) (w 0x2132457c39f071e 0xbb41788a33020e 0x42dc0e5831b0e72 0x27d44cf895b03c2)) (q (w 0x21361b98497115e 0x741c481a91bdd 0x1ce45ba82f11466 0x246c0f090b70636) (w 0x26644f888af87ba 0x195c32984ed109a 0x22ac1cd8373125a 0x16c42fa85df0be2))) (q (q (w 0x26621a5c6ab0696 0xd2c1cd884d8d52 0x1aa445683c68697 0x17fc4cf43c78ece) (w 0x1bec3a88753078e 0x295c3eb87d513ea 0x1e9c18b43c78ece 0xf1c2f88a010ece)) (q (w 0x25ba1e3c6ab130a 0x22b64d688ab9e72 0x27c434381e11331 0x1e5c39787d30df6) (w 0x337463c86090fd2 0xf1c4c286ab0ece 0x10ac23f434b8696 0x306447289bc878f))))) (q (q (q (q (w 0x26b410988e7018e 0x39f461740c793ee 0x84c063833b0c02 0x33544fb89ad05da) (w 0x26644fb86a9104a 0x280464c839b00ea 0x10ae2c3853e818f 0x211a063c0c71309)) (q (w 0x13a40e448e5912e 0x125c4b780f90ff6 0x239e32b86010c16 0x72c4b7864103ad) (w 0x1c244738955092e 0x16c41a58a8b0e0e 0x1e9c3ea85df0bea 0x31e50080c70ece))) (q (q (w 0xdcc1ee82431359 0x3abc00741d78c12 0x161c778841b11cf 0x75c4cc492d92c6) (w 0xd020ebc39b130a 0x21340eb495d8462 0x2fd445041d78736 0x75e0eb80c6909b)) (q (w 0x22862ff858718a9 0x24e449584190855 0x1e5c3f483ad107a 0x196c2d887d50ea2) (w 0x75c30487670cae 0x26b2215c34b018e 0xd443cbc9991e1a 0x23f241ec6a9130a)))) (q (q (q (w 0x225c8ca81b504da 0x18241ee82ed0096 0x46a42fa825491fb 0x25f63b3859f1892) (w 0x27dc0c0883712a9 0x46544128829036a 0x1ecc18483dd11fa 0x6d64c2860900d2)) (q (w 0x26b40da8ec11331 0x75c063834b12fa 0x2a6c19540c78856 0x26141a8897d0632) (w 0x1a421580c70d52 0x3a063c1d70f0a 0x31c4f341b580da 0xfac4ae8c98818f))) (q (q (w 0xc6606f815083af 0x2ebc2a385871a6d 0x3e140cf8e950ea2 0xe842fa87670246) (w 0x41c09d840c8697 0x46940bc86950202 0x236448688dd0db2 0x1824804865b1f2a)) (q (w 0x4d409d43dd9a0e 0x41c20741359986 0x351a09dd1a51236 0x213c399849f1b16) (w 0x4ea206c37b2066 0x149468c413b87ba 0x1d4c3ac87d90a8e 0x2a941cd85ff0642)))))) (q (q (q (q (q (w 0xf763b380691332 0xf748d2818b0275 0x236446e890d118a 0x1ecc4f88d811f2a) (w 0x31c2db85b100d2 0x195c80489850c92 0x103209dc6ab0cb6 0x6040bd86530b46)) (q (w 0x34520c5c8af030a 0x125c6798cb309da 0x17c41c983210ca6 0xf741cd85b10bbe) (w 0x25bc0c58999154a 0x1ecc4f88d811272 0x261432480c700d2 0x4ec0e581cf0d56))) (q (q (w 0x1f6414e8eb88277 0x38ac007418b99e6 0x10363048d8087bb 0x1b40a3440f8f66) (w 0x31c207813a8857 0xd2c4aa413b8c92 0x256a09dc13b081f 0x442234ac8050696)) (q (w 0x28cc0254837912e 0x20de44b8827106e 0x1064766841b0cfd 0x19fe33a86970f92) (w 0x1e7c40e887d05ed 0x83c02387390a3a 0xbde60c8a09188e 0x84c50d90a71359)))) (q (q (q (w 0x182460c8a090412 0xae438e47c99b02 0x1cc450d884f8fca 0x1c24053896e90fb) (w 0x1e940ef87d9026a 0x154421a845f2276 0x26b44fb81d710fa 0x360403488fd05ee)) (q (w 0x62c45640a78f66 0x3c343a982fd0642 0x2664552839b0bfe 0x1a427b8939014e) (w 0x29e3d98d810ece 0x3c2898073078d 0x161c20d8ef10a7e 0x244405389bd0832))) (q (q (w 0x229446e88d910fe 0x1d9c3d98d81108a 0x13b432b85b70b62 0x41f4007418b8cb6) (w 0x1ecc206818a85ef 0x22b427d89988317 0xf1e4aa832d11fa 0x24c1e388c11359)) (q (w 0x2554091819f012a 0x255449c89f70742 0xeb42d884f71412 0x21142eb851b19f2) (w 0x62c32d86571afe 0x1924063813b130a 0x14921e3c7b300d2 0x25544de84fb8246))))) (q (w 0x48c4a945258ece 0x16c41e385248baf 0x4ec4c2818b0cae 0x1ecc2068649018e) (w 0x15020c5c649018e 0x103480443c78246 0x192406387b30316 0x317))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,88859811269310238687559699),(3,220453289377796),(11,17249067104),(12,140748831056029),(32,140749770662045),(33,69827377356839),(34,616563963369094323334083297414),(37,3468379729814993911815),(41,76775866388575340004229286),(52,16979255381),(53,131404391702703),(58,140204712976573),(66,8560194570494699405457),(70,4464503924088960884743),(82,11342610504),(83,91378156620557031381083030821455355125079969227344084077794774681766894837789),(84,11342520392),(91,1121530463137489065),(96,1108019661034135700),(97,10773348932546904498180),(98,3837283095438648598535),(99,77380587516760990008942679),(100,486445391383273513),(101,604186074244249544311061151885),(103,140754602655916),(104,140754602598569),(105,104466222137468),(106,33551713168274343802077212),(107,140754602557597),(109,125906229543069),(111,8154397711225463095432),(117,16711753897),(118,3837341644433029382212),(120,1153060608130425045),(121,1153058410180960425),(122,9335097462319832473769),(123,340323245631276408314010312469946798882996),(124,140204712960191),(132,131407076245681),(135,99517145014429),(140,846776246419562643),(142,123159597981865),(151,139102516584605),(154,14647138180724011819012),(157,626466576509190099626546094136),(170,70126147101307335890870441),(172,9335043392732199624852),(174,140754602500253),(175,77380661434362020241383646),(177,17114833065),(188,172883548936899476870399724771403205353501),(190,77077581330138582339649705),(191,25691666153878105062809606),(195,140200551743647),(196,999912927401312391),(197,5131977042959957193563718050840608),(198,76473561146694288360972489),(199,70126146993207749419196552),(200,53198529038822694076924040),(202,9187451443338951557268),(206,76775312972715938335236255),(209,727940178971584252433408524311),(211,139103321890985),(215,222855504012178968679329153063),(216,1013429776953229457),(217,140750106321065),(218,80274080735364),(219,140754468397225),(221,4612100382582213353508),(222,1040457421158785193),(233,436896998315450399),(234,9371648620262064889941),(235,1157564207958827191),(238,4021858624766025973828),(245,139100368961693),(246,9150593984538441482388),(262,9408965504507206557855),(270,140202833420445),(271,16949421726364764484401195211674501124),(272,4612109407376003186714),(274,792729753027379335),(279,15099961385),(281,1071984270166646950),(283,609136625549358428175966994566),(287,50476379540007220054138888),(289,140754468446391),(290,1044962120432017577),(293,76472675441731484377055377),(298,711654512695975969),(302,77077544414117043620905126),(308,4949482416688578056022604863799428),(310,314454301432251563378183651334),(311,4575067281746162917404),(317,131406270963916),(318,1121530463137759401),(319,633902378470203555484810272841),(322,92919269834886),(324,5192928284428498070106432943407262),(326,140200014872745),(327,837765749301084295),(329,1148555909729329329),(330,70126110063690805182537894),(331,140204713083037),(332,563003834994483255),(336,38388006895679902000422967),(342,9408961000907847622825),(345,436900846203306001),(347,140213118500505720377502005716250228138002),(350,15503646892),(355,999920074226901139),(359,16040902799),(360,8781505959783715422247),(362,11342594185),(363,27203967239142594794635270),(364,73751153519583464705466516),(366,7674633757517367353480),(379,972894627299393670),(380,97318121808020),(387,1153060607929000136),(389,9445881522749001294014),(390,140750106206367),(391,139100368904339),(395,77380587633871626778017980),(396,8154433772458075078792),(399,140200551833772),(400,103366241058964),(404,563003285440184340),(405,140754468380820),(407,9002857884217687482516),(408,623995532835148849702751273124),(409,140754468282527),(414,16711884872),(415,140750240473255),(416,12752183462),(417,9371986446865275478185),(420,4021660454836207239213),(421,139103523479709),(428,9445872513899338244253),(430,136904701190240),(431,454910297112125460),(432,16980090932),(433,140754468397237),(435,8191345248066774188053),(437,70126110063686956488917124),(438,9076897086833086128283),(449,1148555360644874399),(450,1139547611298848937),(452,31435281412775142526058503),(454,5054876281347210813478),(456,572024227046481959),(457,1139536062601142440),(458,5111771404985539376773186914418820),(465,68725651431484),(466,1153060604975915181),(468,463926291520200745),(469,572013783364026447),(477,711620424010211383),(479,9335097462319832662180),(480,8265145769249046364316),(482,105011816611870),(483,990910679573102749),(485,17114325164),(492,140754200109225),(493,139103322218702),(494,118757054881924),(495,74960116142588407611064407),(500,135802303709236),(518,1157493280465477719),(519,139103523479580),(523,77380587633871626778149073),(525,120960574890117),(533,9933299847),(541,1044962118283944007),(542,9445872510599729324189),(558,2213861519564692889641),(571,990895282651799685),(572,1108016912255041711),(576,140754200338633),(578,75264155684704446714396840),(580,77078245480481431733387423),(583,224306412503116),(590,11811676221),(594,1112516666678870180),(596,9482774999350541476009),(614,463922444504834121),(616,574474002033391393988452622470),(617,38387453479846891496267846),(618,9003002018649968648388),(632,1004404982089474194),(636,4990047236500344243548244802945046),(637,1098999269653291165),(638,1148539963320819869),(639,8302025743848468717727),(647,123159329702032),(648,37782363340203724858834988),(655,14647120165776485146642),(672,990910679573102740),(676,544969643463712790),(690,122060287959238),(693,123709488226505),(695,1031442526463664276),(701,71637304344289428509073540),(704,8449622216635707965641),(709,31434764786843090300485639),(715,1121531562515169449),(716,2555739608943245463516811584847894),(717,100617327526020),(718,6612318099878378303702498200322054),(719,1153060609204125884),(720,1153061709118423223),(721,572007736318550042),(722,572004987136565279),(725,116010960257179),(727,9408830389920510238877),(733,1153058409308422313),(742,1153058410315161769),(745,29017651170518961356374044),(746,4612140935321905438793),(747,1035945022283628572),(753,423386199232012295),(761,121510330744989),(766,1135030266232471708),(767,1098995419684708530),(778,633901773084934052332917366984),(781,1040455223679312073),(784,9408965514403348095145),(792,15235268791),(801,76775054668776353735893146),(802,1008928926440464542),(803,9371954918371362455710),(810,77380587534771541570199700),(815,1035937876733272169),(820,1139509673113665588),(823,13490167941),(825,3837359656632179826705),(829,1153058409174204585),(830,13490094215),(831,42706581418405011681882486588946546856),(839,139104932864213),(840,122060220833975),(841,1049450876786745509),(842,9482765989951055052828),(848,4095650118955552137298),(849,1153058409308528856),(851,118211795378312),(852,92367097372725),(853,125355600846953),(854,4464575966839121977352),(857,1076488417469587590),(858,1769605),(859,70427898954381372840886440),(860,619043772936270750636528255154),(864,125906229469331),(866,9408965508355497320620),(870,463904850171043881),(885,3800484189480675614761),(886,3800484172986658979881),(888,9187577545777181286569),(896,4464494902046164852741),(901,14496899207),(909,16979927166),(911,127008694263967),(923,436900846605951005),(963,9187550532977523703905),(965,1148541612655550612),(966,3837386668883222863919),(969,1148554809681158351),(970,140754200363224),(971,139102515544116),(975,1819487788119474205),(977,68726725247027),(978,138000991248478),(981,5132071145447509560596275303620756),(986,562996686424023069),(988,139104798285981),(993,9335151509363719110844),(996,636338660730480206227924656169),(997,77380661434362020106969276),(1003,1153060608667254972),(1005,999919526551478429),(1007,9445881507353825239241),(1014,139104932790455),(1018,8301953676907440758941),(1021,1153061708313116862),(1022,6715317451105015078933),(1024,8412526031313100775445),(1025,31434137529985091871367175),(1027,140204444647649),(1030,1035953269896061033),(1035,213856219611140),(1036,436900846605959197),(1037,216055242866692),(1038,218254266122244),(1039,1121526065091354820),(1040,213858904293420),(1041,222652312633348),(1042,92367097765991),(1043,224851335888900),(1044,109962438058089),(1045,1040442028197036164),(1046,126459139006569),(1047,77380587606841232384024780),(1048,139103053717710),(1049,1153061709319626935),(1050,1148557009576845532),(1051,15089860038491900403716),(1052,1783494178157273166),(1053,1783457341564592145),(1054,1139527814988374073),(1055,9445881522747256512685),(1056,76473081477266137009520670),(1057,68915413032346336515923988),(1059,3099179116718851145732),(1060,3252501),(1061,42704613727527041703007128986128007172),(1062,1153022121666248849),(1063,110621398517228527652814911),(1065,3252503),(1067,48851238468251133071118254148711137285),(1068,3350807),(1069,999912929481711761),(1070,5152286701149666042906179466829960),(1071,8560329707623531487365),(1072,31435797881076810552344581),(1073,3318043),(1074,3350811),(1078,3318049),(1079,270248416993779732),(1080,8117526762517597233299),(1081,69823915515782242878865495),(1082,3252517),(1083,1031444175731146949),(1085,59543433993684369912799273),(1086,13503588675189469765710),(1088,3252519),(1089,14315123807345938309124),(1091,3350823),(1092,14456530972583881000257842599520518148),(1093,216057927548972),(1094,217707194990636),(1095,51683154124822),(1096,222105241501740),(1097,224854020571180),(1098,391847256200241171),(1099,51682885427219),(1100,119688342051743856322674717),(1101,4685725226541485776937),(1102,609136323133165828765366542398),(1103,6494042124154632765572),(1104,9002970485204964573365),(1105,213861052039244),(1106,216060075294796),(1107,220458121805900),(1108,3209985700644520271879),(1109,86869942132791),(1110,100066162368599),(1113,36558151411953467799060793886410874916),(1114,2250741493063529701382),(1117,4648863265240255922206),(1119,436891499951816733),(1120,127006345191596),(1122,3252549),(1123,3763586205431351590988),(1124,3318085),(1126,139104932913365),(1128,3252551),(1129,16980279383),(1130,3318087),(1131,3726512549656988655657),(1132,222657145061452),(1133,218259904036963),(1134,217709342736460),(1135,140754468339879),(1136,3726494533608875991045),(1137,222108194734179),(1138,232759024621528827622867386372),(1139,118760745877636),(1140,1139531116745236676),(1141,117107988676740),(1142,2068961777548874065597864459100166),(1143,8486403073003550941265),(1144,423386198426705951),(1145,3837377684225433083974),(1146,117110136447073),(1147,1144019320927789214),(1148,92362802389045),(1149,7268503610982702424105),(1150,172884047884200488525109027436310684934185),(1151,3800484190580187258921),(1152,74355690216328037239808073),(1153,69521204589670400959856808),(1154,32644834507256671550906388),(1155,567041827846181644974490099772),(1162,1139527817807634633),(1165,31435797858561011640344617),(1166,9445872502354197782734),(1167,1153045214430666959),(1168,1153060607929000143),(1169,126457259958377),(1170,77380587633871626778149068),(1171,9113790571682171748373),(1173,109957673000977),(1174,8449599694785588297758),(1176,562982392772861988),(1186,31435871794153895091413033),(1199,38387232159454252388393015),(1211,1010197459030734808041982074906),(1212,572008835561480223),(1213,1139544860439158941),(1229,30226466255621554296102916),(1247,119305065463880),(1284,463922444504809545),(1286,135252212621487),(1288,69827377741886),(1289,572025878461472799),(1290,51682885672982),(1291,779213455781740692),(1293,69825297276990),(1294,13490077833),(1295,135252212596908),(1296,9408812373322977894598),(1297,31435871654542306642804758),(1298,572025878662799391),(1303,1153061708313116883),(1306,2066274051777483743252),(1307,140202833862860),(1308,3210012722792375951391),(1309,9445881522748330311893),(1310,50583374045204),(1311,1148539965267435730),(1312,12147925126),(1313,69827377725500),(1315,135802303979668),(1317,141303955292256),(1318,9445872512251077689564),(1319,12819202207),(1320,495453140528439366),(1321,119305065365576),(1322,977380080823631924),(1323,1148557009576755388),(1329,140198404112526),(1331,140204712886453),(1332,1148541614937571544),(1333,1148541614803320991),(1334,119303454752840),(1336,3837377677628765970468),(1337,140200014921887),(1338,544965795038658580),(1339,74357498236005668642955430),(1340,118210252169394),(1341,1040450275608510665),(1342,139104932864183),(1343,1108009217821393055),(1350,977381180335259702),(1352,12483698857),(1353,252231819058339855),(1354,7969952819276588228756),(1358,1121530463204868279),(1359,139104663568468),(1360,47834460635158),(1361,139104663273524),(1362,9999908916),(1363,3320765255823988736044),(1365,1153058410180837559),(1367,1098995419684708499),(1369,135252212596799),(1371,140754602557599),(1372,120960709206197),(1373,140200484724914),(1374,104465886945415),(1375,100616656642183),(1379,1148536666665402527),(1380,1098981675453816980),(1381,8560262140434176327816),(1382,105015844151461),(1385,1153060607593250925),(1386,47834460618772),(1387,1013428677844189343),(1389,14161469606),(1390,140200014921894),(1391,3136252768095167610900),(1392,140204444647640),(1394,999919524471087246),(1395,77380661402825826122817742),(1397,1044934630963486856),(1399,118209782366374),(1400,140754468339869),(1401,563017030140600349),(1402,118210990080145),(1403,14497161361),(1404,136905708339413),(1405,4095636594410358423596),(1406,12617900199),(1407,86321663099012),(1408,10537312390),(1409,436900847075713053),(1410,118757793005701),(1415,4611938249146934525981),(1416,373831758179115028),(1417,9445881522749001547998),(1420,76171329691790631067287748),(1422,76170886956420413016080517),(1423,270246767659229220),(1424,109959283810345),(1426,572010484829143110),(1427,1139531116677685405),(1429,9335097462319832735908),(1430,279253966913970214),(1434,75566866777478066511241399),(1435,31435797804513967284232230),(1437,69827377856604),(1438,436895898602479645),(1440,51682885673030),(1442,140204578291884),(1443,105016045330589),(1444,140749300818077),(1445,1153017173662490781),(1447,1153058410315186357),(1448,3394583746320766631956),(1450,8412616116498780954676),(1451,201764276387884),(1452,8412616117598292582454),(1453,563017029805252677),(1454,4464503913093844607007),(1455,1098981675453816996),(1456,1040433780048076967),(1457,9003042535651304448173),(1458,17249017982),(1460,563009333223923732),(1462,12685058222),(1463,563003285440069692),(1467,436895898602676292),(1468,77078245480485829578571935),(1469,122602056810528),(1470,108308070047826),(1471,927853684095951003),(1473,572010484829167686),(1474,963879730187870293),(1475,6715317457704702353462),(1476,252231819259592726),(1478,86869941936183),(1479,9408965508355497320607),(1480,1148554808674205879),(1483,68725651243059),(1484,4612100382582213353492),(1485,16712007905),(1486,8449599696438547349637),(1487,75566940623001156706558099),(1488,7748434239113395339411),(1489,4095636596059961507884),(1492,936835043887792261),(1493,1212425),(1494,67707446857794294348103816),(1496,8117553784115361456276),(1497,1121531563521933513),(1498,1769493),(1499,3136216739298148761629),(1500,4612068855185597153309),(1501,999886538451083406),(1503,136904701550793),(1504,113260906021007),(1505,118760746066068),(1506,67626274054214),(1507,1121531562716496053),(1510,9002984003701568995476),(1511,4686017978109585170463),(1512,562997787881611284),(1513,562997787881807901),(1514,136904768676053),(1515,113260906135695),(1516,1026918033095172228),(1517,136904701681880),(1518,140750240522385),(1522,572025878662602781),(1524,1040435979809603759),(1525,1153045214430691535),(1528,1121523316177813670),(1529,127006345191605),(1530,12819292332),(1531,26296165952668867930267652),(1532,9445881518896482418832),(1533,1153052908998426768),(1534,136905574064343),(1535,136904298913973),(1536,140750240465053),(1538,1108004270018969747),(1539,972895730301067411),(1541,12685000861),(1544,9003038032051945513128),(1545,9076694401208206639236),(1546,139654017376430),(1547,38387490413869084560539692),(1548,3837386689776091471910),(1549,8781695141208258961583),(1550,270246767659229204),(1552,1098997068482363525),(1553,572025877991710751),(1554,140749770719389),(1556,118760745967749),(1557,9445746396616225038537),(1558,9445872500154570481865),(1559,100066162040855),(1561,118753094967364),(1563,140749636362385),(1568,4612140928724500029469),(1571,463922444504735766),(1572,140750106321041),(1573,103366240837765),(1574,17181368495),(1579,9076843046387410083975),(1581,127005875388551),(1583,117661166788679),(1584,124807187701924),(1586,463918595878494230),(1590,118211795779765),(1593,1013430327178879174),(1594,73752924623199418436657316),(1597,17180385341),(1600,125352446599209),(1602,17114259637),(1604,1121530462735106231),(1605,136904298651829),(1607,792725353370058887),(1609,9335065929974743187604),(1612,16980091054),(1613,562996688168853533),(1614,544968543952085012),(1617,73752444949314401467441285),(1618,9002984002601855647877),(1619,12282282143),(1622,77380587570812985120686244),(1625,125355601207437),(1627,1031423831812767891),(1628,140200014921900),(1629,14295408774),(1632,14647106647829904506884),(1633,14647138180724011745284),(1634,1824010081726464031),(1635,9371972920119111884869),(1636,8412616117600708796470),(1637,8412670170691841892436),(1639,42540427933790804668009347026909831378),(1640,139103321907345),(1642,17114833079),(1643,64986515114354796263473287),(1644,860283745827127432),(1645,1098981675319574661),(1647,68916889132202542184505492),(1648,4612172464368527310884),(1649,3136320334185749331972),(1650,56826191711672146827321412),(1651,130307430523045),(1653,140754200223957),(1657,12483698833),(1659,7822131125818600448055),(1660,69825498669118),(1662,1130538760897487046),(1665,135252212596895),(1666,53332421550148),(1668,572010485097603104),(1670,140204712845471),(1672,373832857690759190),(1677,3837386691973973729321),(1678,572017632325591071),(1680,9408812373323179221193),(1681,122609976574111),(1682,571987942693019695),(1684,1148557009710989502),(1685,103366375375007),(1686,69825297080351),(1687,7932996253789706584092),(1689,9298276029015122174128),(1690,4648863266889523363870),(1692,972895730905170079),(1693,68725651243067),(1694,68725651234845),(1695,9408965508355497582782),(1696,69827176046639),(1698,1148557009576886460),(1699,4575283472122610548780),(1701,261235719509737488),(1703,3542180230654153293840),(1704,3320778767723590647824),(1706,1040453574143418569),(1711,2066283061726054572070),(1712,68725651152941),(1713,468430992672219143),(1719,9298163434072474353694),(1721,486445941273698372),(1725,468429892825489444),(1728,17248010364),(1730,9003002018100078477460),(1734,572024229395554336),(1735,3837174991453258162181),(1736,3837359659931050491912),(1737,66498779337639292866560134),(1740,127008023158985),(1741,118210252169397),(1742,3837174995301750185989),(1744,69826370846779),(1745,68725181653069),(1746,4021840617514677665836),(1747,4021840617514677665853),(1749,50583642480708),(1750,139103053660317),(1751,604183655912936430039030988932),(1752,574473094970082794893888102536),(1753,1824027674583752780),(1754,1783495277937418316),(1755,8228216240753963761694),(1757,77078245480477032680317118),(1758,1130537659036631188),(1760,54708505568571483967103049),(1762,981902929958609095),(1763,1040453574210543817),(1764,574473094970082794893887996036),(1765,574473094970082798742581878982),(1767,76473782561661418051313829),(1768,4464566959640202780692),(1769,1040453574210543748),(1770,69827377872990),(1771,8117490733720443977873),(1773,3837359659931050475552),(1774,4612154448320548937801),(1775,32946918275626545650696196),(1776,2211030262614319319231187575676989),(1777,3800281511003225767943),(1778,468430992672694351),(1779,436893149621911583),(1781,1148538315999994054),(1782,140754200223925),(1784,436900845800652817),(1786,9445746397715736682697),(1787,9445746394416597770399),(1788,110510717608068),(1790,118760746164357),(1791,139103321890964),(1793,65289816579496121080184976),(1796,3837377677628094857224),(1797,1035941177416278153),(1798,609136020865042665328319463561),(1799,140204444524769),(1800,14610384289870383587374),(1801,136904768659639),(1802,139104933036248),(1803,563003286043754525),(1804,563003286044188704),(1805,131404995559591),(1806,1148557009711120574),(1807,118759403692165),(1808,855780147139395729),(1810,972895729294057607),(1811,1121531562515169481),(1812,9187514495383337762963),(1813,14496702599),(1814,99515802632324),(1815,1076457629264707728),(1817,423386199433338911),(1819,14496997523),(1820,121502545199136),(1821,30225949719762040749342724),(1822,8412674663849934520452),(1823,73752887527039391577047172),(1825,76473782561666368001245357),(1827,104466222522513),(1828,959370086871089300),(1830,453117490250211826354417614911),(1831,453124442385452955703035224137),(1832,1153058410180968679),(1833,7527046278734169563268),(1834,10537279621),(1835,1108004270019092678),(1836,99516339626118),(1837,9187519006128649724039),(1839,140748159950993),(1840,140204712829085),(1841,1153058410180960485),(1843,3837377684775725768740),(1844,104466222629009),(1846,1148555360644874430),(1848,454914145604149268),(1849,69827377872958),(1850,1153024870847832212),(1851,136904298971356),(1855,436899747228540957),(1856,9408884439714182586569),(1858,9445881514501254799550),(1859,981888634763567250),(1860,1040450275608510662),(1865,9445881514501254660255),(1866,9335178530960543547549),(1867,9445746397715736682641),(1868,1108004270019068111),(1869,16711950484),(1870,140754468937943),(1871,16980582615),(1872,139104933036245),(1873,11342610577),(1875,9002984002601856114836),(1876,118758598410373),(1877,1121499673456427156),(1879,14497161351),(1880,1044931881915957383),(1881,1139528917520589001),(1882,139102651064477),(1883,14430052487),(1884,103365905580191),(1885,4612230984222426505236),(1886,688320656035441644330211852306),(1887,11342610567),(1889,117111478624404),(1890,9445872500154570481852),(1891,1139534415682830552),(1892,8302034753247350726857),(1895,118209647952019),(1896,16913375373),(1897,8449581680389965119635),(1899,140750106206353),(1901,1153061706366836926),(1902,9445872495206566863053),(1904,1153058410315055285),(1905,1108007568822436055),(1908,127008023060627),(1909,14496997533),(1910,120958427046042),(1912,125908377215123),(1913,1148541614937571536),(1914,1114133),(1915,140754200207543),(1916,17114259622),(1917,14497161385),(1918,1121531563521876184),(1920,127005875388585),(1921,123709353525384),(1922,14497128581),(1923,9371954918370355814558),(1924,118761685704839),(1925,136904701649097),(1927,136904567234743),(1929,1837521980522930254),(1933,139654017433777),(1935,1040435979809603750),(1937,9408911461862038323398),(1939,38386715538020300621275180),(1940,604186074354943536044875022504),(1941,1040457421293019305),(1942,1842018980395655174),(1943,123709689569481),(1945,20771662123343139749479963945970319366),(1947,792726454291046533),(1950,572025878662783005),(1951,563017029805056045),(1952,436900845800644625),(1953,9150593984538441056401),(1956,4612100380382988746797),(1957,3210102794784923336711),(1960,1121513419298078901),(1963,127005875388591),(1964,1098994319703179412),(1967,9335178535359059173437),(1968,4021858626415561875526),(1971,77078097870495646521802942),(1972,1130538761300148439),(1974,572025879535558743),(1975,563003285574426644),(1977,125906632220841),(1981,74357498236005667703169159),(1982,73753035317191154398240964),(1983,1107989974488637606),(1985,74357498236005667501957255),(1988,9150593984538441228436),(1992,140754200363221),(1995,140204713033911),(1996,127008023134409),(1997,544758907139085352216846114964),(1998,17181311037),(1999,17114259634),(2000,5192923292768438699446070352977961),(2004,4021840609816753848364),(2009,454914145738465353),(2010,1153058410180968631),(2013,3800281511003225923606),(2015,274752016621166630),(2016,92918531563652),(2017,4058752127208774099017),(2019,40545916528959928319303275651009159238),(2020,1148557009039884445),(2021,54432000286740),(2023,954862087519248519),(2028,391843957598109715),(2035,436899746758762513),(2036,563003284634443793),(2037,999917878961578119),(2038,900799096821612576),(2039,572025878662840349),(2040,125357748330601),(2041,92918665855108),(2043,69826371084375),(2044,79171347030045),(2046,14497161256),(2047,15101141049),(2048,38386900045993434027507756),(2049,123709689569425),(2052,53332622811168),(2053,240187571441019956135555612716),(2055,16711884884),(2056,563000536124137532),(2059,9298059812248247607377),(2060,27203967239144242988359686),(2070,140749300940957),(2071,4685936896273862271023),(2072,999917878961954963),(2073,3726494533608876089364),(2075,1153045214430683344),(2076,14161526967),(2077,2028389530096798342708507990704134),(2078,837764648178663557),(2082,572004986935435337),(2085,8560329705974398263431),(2087,1783478785128718412),(2094,990909029500354708),(2095,9076870068535266394151),(2096,1071983720276615337),(2097,31435797804513967284232200),(2098,14497259701),(2099,30830929165428868883472390),(2102,3800308533151081603113),(2103,2576175541549621358743060123844639),(2105,1153058410180911287),(2107,14497259667),(2109,123709353427077),(2110,118761551102085),(2112,954875284611965077),(2114,549493036447842323),(2115,10537205893),(2118,15100870713),(2121,4685896367175817945126),(2128,68726725238869),(2130,609136020532996765652872659092),(2132,1035941177416278183),(2133,69827377856572),(2135,4058752127208505663561),(2136,29245592082809698603881568951685464108),(2137,14497259677),(2138,127008492945623),(2139,3726512549656854413353),(2140,1035941177416278159),(2141,54708505568571484302647369),(2143,572024229798355023),(2146,3837377684775725506565),(2149,143617668984422448746939432964),(2150,68726725271643),(2151,68726724976693),(2154,436895898468458528),(2155,30829748429675369062522886),(2157,563017029469773901),(2158,8117540287059636330629),(2162,554003234286264358),(2165,14647106637931078631428),(2166,468430991934283783),(2167,468430992672546863),(2169,1744440747405905885262942849515524),(2170,118210990252180),(2171,14430052521),(2172,1108007568553853107),(2173,9076798001593969614983),(2174,14647097629632178044934),(2186,572025878461669447),(2187,572025877991931983),(2192,68725651497020),(2193,68725584339004),(2200,139103321890992),(2219,4501505510174120886311),(2223,15053115172981817532478),(2227,855786744209186958),(2229,4575067281746364317724),(2239,1026941673467609245),(2246,15101141128),(2249,32947065759492297493610504),(2250,69825297096763),(2255,1139534415615606988),(2260,140750106321055),(2262,7305658338148032249991),(2269,69825297080375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a44fb84190cfd 0x1b4c292c6c90ece 0x192406389850316 0xbf4734418b8276) (w 0x26641cd85ff0cff 0x1ce450d8315075a 0x23f44d648458ece 0x1a41cd81d71332)) (q (w 0x364a0ebc7b31b02 0x17fc0a3875900da 0x502457c999154a 0x22bc47e831505e2) (w 0x10d44fb885503ae 0x15445048553114e 0x60c2e38845208a 0x1d9c03485b7030a))) (q (q (w 0x73c49c87b31b02 0x245c05341418396 0x13cc46c88dd110a 0x54c32140a789de) (w 0x165467c85a3075a 0x152c0a08653014e 0x1ecc6c088050c92 0x21f2053c1cb12de)) (q (w 0x146c46c89170f92 0xbfc0da41419b02 0x2a9400885ff028e 0x4647e88371332) (w 0xf3c0a9ce471181 0x17fc1d6867e836b 0x23f4008899922be 0x28244fb81b5135a)))) (q (q (q (w 0x13cc27781410aa2 0x29c2d887cd0ca6 0x73c0e5893912de 0x1ecc6c0876700d2) (w 0x51c06c89388023 0xeb41fe83f10ce6 0x29e2898a1b0a8e 0x3c38487071ca5)) (q (w 0x51c5cf87d90046 0x27dc33a87810f4a 0x23f44d680a71412 0x48c097819f1332) (w 0x444aa85f50742 0x1d9c03487b31b02 0x31c4c2818b0276 0x31c3d9840d0c92))) (q (q (w 0x106c1ee40118c92 0x29e77885870047 0x125c27680b30631 0x29c2d885f10ca6) (w 0x72c49c896f0106 0x1ecc6c08609039e 0x20e2c3841911d2 0x26f4041897b12a9)) (q (w 0x4ec32480c70ece 0x125a008c0110316 0x17d41e340838a02 0x270c4ad84190b0e) (w 0x31c4128524814f 0x4609d80110c92 0x10cc39a81a30aad 0x286c50440c79412))))) (q (q (q (q (w 0x4ee20c905c81b3 0x25b2008c83d0021 0x72c4ba41418666 0x4413f8a008317) (w 0x28042d8883483af 0x62c4ad427f8cae 0xc6619981630317 0x75e3b3827f03ad)) (q (w 0x12d464e89270511 0x295c49283730926 0x1e9c41f83cb1476 0x23c213fc7670a96) (w 0x27ec4ba85b7056e 0xccc13f89f512b6 0x195c2d89009112e 0x44324834b0632))) (q (q (w 0x16dc833428985da 0x1a7c478895b0986 0x12c144884104fe 0x16c4804806905da) (w 0x196c0eb83330cae 0x44324834b0632 0x44324811d0cd2 0x6140c18c9c84ff)) (q (w 0x1ecc6c0827e8307 0xa2619988ac84ff 0xade008827f065a 0x25541e3c10710c1) (w 0x103632b884b13e2 0x20dc0c2817b12ed 0x27c44aa88e102f2 0x225c3d9840d05da)))) (q (q (q (w 0x12c15b827f0696 0x2384425417985da 0x53a0c2c9f112aa 0x2a44de827f8b0e) (w 0x26640088179056f 0x5e60088649023a 0x75e3d98d8103ad 0x10360db81631365)) (q (w 0x270c21ac5871df5 0x440eb840d100a 0x140664c83f0881b 0x24fc1a082e70446) (w 0x26cc0e581cf078a 0x103418c88050d2a 0x3262206c34b0022 0x38c1fd83f90596))) (q (q (w 0x32ea165c2e70102 0x25bc0a38525957e 0xf1c44c8081026a 0x27c44aa89ad1272) (w 0xade15b865b09ee 0xb9c040885d0a01 0x24e4280c3cf078f 0x26b40e581cf12de)) (q (w 0x3bea2e3c64912aa 0xada2ffc9a1151a 0xd2c008854b0b8e 0x1e5c0bc840d0fba) (w 0x6c423417982f2 0x10363b3897a856f 0x146c44090bf11b9 0x190e50480c70e62)))))) (q (q (q (q (q (w 0x13ee4b184fb1281 0x3b0c334cea31265 0x1a564bc81d68cff 0x257c0c786e313ed) (w 0x20416ec2dd1932 0x24e44b781d705ce 0x4432d84f709da 0x28020ebc1790d2a)) (q (w 0xb9c04084ed05ba 0x24e44b7865302c6 0xb760e781cb0306 0x63c13282271931) (w 0x47416e8998831f 0x75c0bc80110c92 0x25546c0843c83af 0x25e416ec7670f66))) (q (q (w 0x3afc4388284887b 0x17d4142c1230742 0x10f44aa869592de 0x28020ebc01103ae) (w 0x1b8c43980f5051a 0x221c06389f70cea 0x13bc2db89ad091e 0x8ec32d86572012)) (q (w 0x26b466a85c6851b 0x152c0bb828d087b 0xa360eb81790022 0x10cc32184f31f8d) (w 0x17d4091887313ee 0x26b44aa82dd85ba 0x5e4008823b0ece 0x121a0ebc28d03ae)))) (q (q (q (w 0x10642c3828d8dde 0xa32243c0a9137a 0xa3620c8587010e 0x196c27681d7090d) (w 0x8a2e3c01102f2 0x263452a892f1de2 0x121a011c5b10306 0x8c329879789da)) (q (w 0x1a42e381cf023a 0x75c0bc80110c92 0x1e5e3cb865a8047 0x398418c47c98022) (w 0x29e4bc80a7100a 0x13ec14284351291 0x13b414642858ece 0x16c42fa86531292))) (q (q (w 0x141c47480828633 0x24a420c8587051a 0xc6414240839292 0x4401187c9014e) (w 0x19fa011c1d702f2 0x24ca053c92d0a4a 0x13b414689630a02 0x335405385b10ca6)) (q (w 0x152c0e581cf0bfe 0x19a2053c0690c92 0x73404181230276 0x20e0538319050a) (w 0x5e40eb80230b8e 0x4744cc40238022 0xd3c0088649014f 0x15420bcc0230277))))) (q (q (q (q (w 0x22c43e802108be 0x31c20481e9020e 0x244409a80e51b02 0x20417382cb110e) (w 0x24e424788a511ba 0x1ecc08e89f11332 0x13bc276823b0c92 0x8600885b709ee)) (q (w 0xccc1e78805078d 0x152c4d6893912de 0x103c01084f70c92 0x4432d86572012) (w 0xd2c21e402182f2 0x84008808b8a96 0x190c4fb402182f2 0x26b4804871b10e6))) (q (q (w 0x5e401080110476 0x204173818e818f 0xb744d641798dc6 0x8ec3b3854b087a) (w 0x8406381cb0276 0x10f2010c0110046 0x4ec008854b0d2a 0x860108023018e)) (q (w 0x239a063c11d1319 0x161c20d814d022e 0x8400889bd0152 0x31a08ec6570b62) (w 0x31e324834f086a 0x47406380830115 0x8600880230042 0xcca011c13721d5)))) (q (q (q (w 0x18244b787b31b02 0x4401080838c16 0x118c00a84128043 0x20c008401588d2) (w 0x54462904e8107 0x31e3048a008117 0x476216854f09f1 0x63209dc74f0d8d)) (q (w 0x1e5c416418d8eaa 0x8400886d10d3e 0x38e441a40838106 0x63e041876713ee) (w 0x34a40ebc3d712dd 0x180430581410ef2 0x20c0088805031e 0x3fc40bc89388283))) (q (q (w 0x6120c7c45709ee 0x63c4de8487081a 0x12c32d865709da 0x25e44b78289112e) (w 0x26b450082ed069e 0x443d989f71332 0x20e04181410042 0x3bc420c882b0905)) (q (w 0x61642f8587010e 0x20e0a080c70105 0x20e04188f50021 0x135c24b818d1229) (w 0x21c14688e90906 0x248c20c87670b0e 0x843648011105a 0x4421a8ff0818f))))))) (q (q (q (q (q (q (w 0x5e44b741418042 0x5e60e581cf1272 0x3a543838ea3013d 0x48c1d087ab033e) (w 0x3d40bc89550bea 0x31c0a0867510be 0x20c01086c90022 0x2af418f83428107)) (q (w 0x138407a818508a6 0x5048308f2b0cea 0x843648083018e 0x464f3854b0022) (w 0x3c2010c5230b5d 0x2472041c0111022 0x4404188111242 0x20e6888c648023))) (q (q (w 0x1d543a586e91ef5 0x3a60748846818f 0x27f2078c80f13f9 0x1bd400880f11f22) (w 0x3d600889fc81e3 0x38ac0a0ccbb0295 0x3c446680f482f3 0x3d6270872a81e3)) (q (w 0x399a0c2c5a70bf1 0x41f20c6c1e10db6 0x2c4429b418f80fa 0xa1637286bc83d3) (w 0x211a144c20b2195 0x207446e88390b7a 0x55e0ab8364851b 0xb7631385d90cc9)))) (q (q (q (w 0x154218cc4a30e05 0xd0e6f284c50e6a 0x70c273804d0175 0xf7c501434b838e) (w 0x101c29c436580d2 0xcfe162833e878f 0xf7e24984950a19 0x1ea41ef8581082d)) (q (w 0x273c54f85230bb6 0x10362ed8ec687bf 0x1032207c39f0fad 0x2a7a20bc6230af2) (w 0x168221ac9dd00d2 0x105c4ed443d8c4a 0xf7c4268c98882f 0x1f541cf8aab0cda))) (q (q (w 0x204420b8069153e 0x273a1efc7a90bb6 0x115c53e8811060e 0x105c03483df14a6) (w 0xc1c00889cc860f 0x35ca183c41700d2 0x18a46fa43df880a 0x117e24b84178aea)) (q (w 0x2734243c06913b5 0x1634616845f09c3 0x117e40885e7060e 0x117c27ccbeb092d) (w 0xc1c408858d185a 0x14341218ec4860f 0xc1c4088beb0cda 0x15e4270424399a2))))) (q (q (q (q (w 0x1614121445f8486 0x20441b1424388be 0x90c2f384e086c7 0x13ee2bc8e0288bf) (w 0x6dc668836308be 0xc1c12185e70bde 0x144c29b41b79022 0xc1e2f784fa8487)) (q (w 0x12bc2558cad1001 0x7644a18497216e 0xbb464e83130216 0x14321b1c3730742) (w 0x2fac84683631d8a 0x40dc74e89fd1022 0x20442bc86670c46 0x26640db89ad139a))) (q (q (w 0x125c2848363860e 0x199c3118beb206e 0x117e29688110af2 0xf6a27dc50307b5) (w 0xc1a280c66b0c52 0x140422f852d09f6 0xc1e2bc881108be 0xf6c3148e9706c5)) (q (w 0xd8e2bc88110bce 0x6c44e68edd0a19 0x40dc3338beb0c46 0x15e4408830706c6) (w 0xf6c3148e968363 0xfd42cf82bf05d2 0x1da4898839b074a 0x6c640885790362)))) (q (q (q (w 0x33642848f370141 0xe7c64c82cb11be 0xfec1fc8af102a2 0xafe40882e70102) (w 0xafc286919f206d 0xafe40881b10af2 0x27f2165c73d1499 0x2d642324307993a)) (q (w 0x11921b1c9a11346 0x26344c783a596aa 0x1b243718363060e 0x69c0db874f0d7e) (w 0xb341fd8373067e 0x13b440882db07f2 0x2a8c1d2898c88bf 0xd8c1838765034e))) (q (q (w 0x1d043b286bf0d92 0x3834216845f0fa2 0x14a402d82cb0ad2 0x3b742578131029e) (w 0xafc2f5903709da 0x69c74e81b701fe 0xdcc578833f0af2 0xb6c1fc82cd07f6)) (q (w 0x15e40a581b11022 0x69c79b8ea8834f 0x15e440882db067e 0x188c20641a78362) (w 0x15e464c8ec48363 0x6c40d384971022 0x135c2b241a78af2 0x15e40d386290cd6)))))) (q (q (q (q (q (w 0x6c424b41a79022 0x20440d38c2d082e 0x1d1c67e41a78af2 0x862f080208363) (w 0x6de6ea843b0aa1 0xafe1a383011521 0xba2165c3cf14f1 0x1172183c27304ea)) (q (w 0x16d4247436386fa 0x103631e81c6874b 0x10ee4d280691345 0x1a6a22ec7771a05) (w 0x302c0cf445f8dbe 0x2304166823288cb 0x2822257c2710462 0x1bca27dc51b0c26))) (q (q (w 0x97c1318a911ee6 0x140e2bc866a8a03 0x109a076c4a101d9 0x17b476445079d4e) (w 0x41408690f28a13 0x1324553452585da 0x138c2748f668b03 0x43f2274c1c90ef6)) (q (w 0x10dc35845a1820a 0x146429b45af8436 0x73c6f845b7820a 0x194c0d6865c8b8f) (w 0x176e22a856c835b 0x14da2f5c5e51855 0x183c32943a38746 0x202c31585028bdb)))) (q (q (q (w 0x17be2b985628a07 0x15b22fac3b11b41 0x15022ffc7ff0d66 0x2b4c34246298bd2) (w 0x190e29d87350b62 0x1cb2334c57915ad 0xb2636186bd0592 0xfea33fc5710329)) (q (w 0x33aa34ac3f5159a 0xa4c1fa471b9012 0x31d2149c7fb07f2 0x8ac37c474f8522) (w 0x15423cbc6c70d7a 0x18a23d5c51b219a 0x1cc42aa46298b0a 0x11f47be8b188aab))) (q (q (w 0x1f260948e4888fb 0x1f3637284431b95 0xc8475386930329 0x2e5c85b41958ec6) (w 0x145464d8a068d27 0x1f1c19247d780d2 0x14d23e3c7690ea6 0x141c7a847fb94e2)) (q (w 0x1972283c5890ec2 0x2e22400c4f30b8a 0x137406e482b8426 0xb7c605483781ca) (w 0x20fe31b8ee2907b 0x158a33fc5210cfd 0x158e3bf86bd09ca 0xa222d3c5a702e9))))) (q (q (q (q (w 0x166419c484186ee 0x211601381468b33 0x522425c81507e9 0x188c771484d80b6) (w 0x1d7c33a845e90bb 0x217e2bf8bc688bf 0x27fa314c1230c51 0x368c32e468f8d1e)) (q (w 0x182432b48618b82 0x124426d87cc90e7 0x1fda142c2850592 0x3e418547cd97f6) (w 0x9f62bf827c8617 0x21f62578c150465 0x4263fb810907e5 0x1e423fbcedb0cd5))) (q (q (w 0x221e3b987870e82 0x398a14ac2710529 0x20f462448998ebe 0xc1407e483d984a) (w 0x229e3c1856c860b 0x11d4456c76b084d 0x11d62a085430956 0xcea2f7c5210bdd)) (q (w 0x22be39c85190512 0x28822f7c77f0bdd 0x135e26d84d7145e 0x136e3ba857f1dc5) (w 0x23362a088ad0a85 0x266a46fcd631bc5 0x1dec18548f5803a 0x20143bd815e8617)))) (q (q (q (w 0x23f6402830a82bf 0x3c1a48ac07308fd 0xffc5bb49178922 0x213e42787e8923b) (w 0x1f94265c4cb08c5 0x10fa493c60d09de 0x10fe231846b007e 0x24b630684ef0ca5)) (q (w 0xd543de80d51ba9 0x3563cc8a111486 0x3a2214fc29f0141 0xc0c1a3492f88a2) (w 0xafc13249438f06 0xafe3c0867518ae 0x43724aec1271945 0x1dfc2b34975824e))) (q (q (w 0x25e6141868a92ef 0x375415c91950779 0x236445e87990fd2 0x25ee2778de6917b) (w 0x15762ae85610ffd 0x10922b0c2cd0e59 0x2522017c02f096e 0xd0a4bec98d0242)) (q (w 0x11cc70543438986 0x459a239ce990ad2 0x12fa1e4ccf30792 0xae45ab40cb8196) (w 0x3fdc508884f232a 0xdaa4bfc7990c26 0x1d04022800900e2 0x15fc3b98e51169e)))))))) (q (q (q (q (q (q (q (w 0x68a022c6e70b22 0x68e2ab85510e6a 0xdae22984df1b75 0x26063c084491f05) (w 0x260e3c084511f05 0x1ec63d884950e59 0x1db45fa8b6d16c5 0x1e045f98a0d130f)) (q (w 0x262e017869c9313 0x1a5a4c6c3d107e1 0x2ee44a6498f90ee 0x26464e2899113be) (w 0x27fc4aa8bd313b5 0x265611a8ef89327 0x263a414c82913f9 0x15ec22f498f8ed6))) (q (q (w 0x1b7c33a8877131e 0x145c2dc82208af7 0x263e1808acc8443 0x103a0c7c587031d) (w 0x16d4805440f8e1a 0x1c3680486570cb6 0x208c59d840303b9 0x1c6460b889101da)) (q (w 0xa64352833683bb 0x184c0ee854d05e6 0x10cc50888950106 0x146c0ee4083a1da) (w 0xec43f188971412 0x20e21990ed0106 0x131c381840908c5 0x127c7b041dd91b2)))) (q (q (q (w 0x207214cc0ed1676 0x2a9c0ee84c7018a 0x155c2a8851b0a3a 0x2234800890f1baa) (w 0x3752062c8911126 0xbce50881dd8572 0x27da201c75d0869 0x1d741c24435904a)) (q (w 0x15364028832870b 0x2aba3aec77510bd 0x18dc26d48338ede 0x217e139903c89b7) (w 0x10f244ac58d1bed 0x18ec26b443d8f5a 0x261e1e6898689af 0x228244dc34d1135))) (q (q (w 0x1b5c70448a18ede 0x13a632084e88daf 0x141a2b1c44b0ac5 0x10143fd45078252) (w 0x1e5e3c087968ff7 0x25124cbce992149 0x4341e346cf8d9e 0x22261a68888878f)) (q (w 0x27e2142c7730509 0x3fc24a2c9c10da2 0x1b444d5499b9ffe 0xafc268499d9342) (w 0x26641a789ad0456 0x423436489230cea 0x89c49142bf9336 0x5545488b6d04c2))))) (q (q (q (q (w 0x1b2415f81f71ee6 0x152c7ff899b211a 0x255215fc0030a5a 0x27fc0a581130f6a) (w 0x463403e8073001e 0x1a44cc858d057e 0x267e611896e9337 0x11244d4ce37001d)) (q (w 0x112600184350b1a 0x112423e83fd1865 0x1aac21a86750eda 0x163400186c900d2) (w 0x16344cd8dfd1df6 0x14d447a85368893 0x42846f08daa88fb 0x145424585b92246))) (q (q (w 0x1a863508dd48917 0x36aa47ac31f1efd 0x16e4850848b0d02 0x2654268448b8006) (w 0x264a4cac6750b73 0x1a40de8999043a 0x1e144148ff11246 0x87600184490a96)) (q (w 0x87425984ab1de5 0x26645be81bc843b 0x3fc43c288290f6a 0xeea255c5cf1246) (w 0x26b410e86010c66 0x20a4364854b132a 0x11244918ff10f0a 0x152c2dc421d8006)))) (q (q (q (w 0xd9c56a43bb8cea 0x125c22d81690bba 0x2554319821d137a 0xafc03489ff0956) (w 0x10b479187210a2a 0x248c7f886750d92 0x25bc2a884490006 0x248c1dd89ad1c66)) (q (w 0x145436488291fe2 0x5a600184490f0a 0x114c24b805515c9 0x4ac3b682d880ab) (w 0xcdc007899905d6 0x7141048165165a 0x1c84271844f0d7e 0x61c1f281f300aa))) (q (q (w 0x4f44b787f5075a 0x1de433a842d1542 0x12ac4aa8995135a 0x180428a82bf13fe) (w 0x3fc4491821d02d2 0x152c03486c91052 0x15600184490f0a 0x1db4095ce5905b1)) (q (w 0x2cb419b899905d6 0x7cc5bf81c7075a 0x20a436484fd02fa 0x248c7f886750f0a) (w 0x1db40fb812a82fb 0x20a417582ed1332 0x25ba095cff10f0a 0x4ac19d813d02fa)))))) (q (q (q (q (q (w 0x82411682270e42 0x26b402a86c31e46 0x18042558955132a 0x1de44ff821d02d2) (w 0x20a47f889230cea 0x14543c280690a96 0x112415f80030d92 0x20e40ad85a280ab)) (q (w 0x238c46d886311b2 0x4ac19b873b0762 0x145410482271fb2 0x25543cc869f0cf2) (w 0x152c26889ad1846 0x19d436487851052 0x1a44ff89231fe2 0x231c39d415b8006))) (q (q (w 0x6f40fb833082d3 0x4ac4cc82710eda 0x6dc309816905da 0x152c26889ad02b6) (w 0x19d433c88290d92 0x2554491869f1fe2 0x1e6486d87850956 0xc03489ff222e)) (q (w 0x7dc134412b8a2a 0x56e33a876d037a 0xbac176819d1359 0x25bc0ad899902d2) (w 0x8b40db861d0c26 0x436c88b812b0012 0x280433c869f0f32 0x20a47f8892313fe)))) (q (q (q (w 0x14543c280690a5a 0x154095c0030d92 0x2c7a02ac2bf0892 0x56e1be90ab050e) (w 0x43520bec5c10f81 0x357c124418789e6 0x194c60b8ba2833b 0x24ca0dbca111baa)) (q (w 0x1aa43da41bd839e 0xd5c1aa8338843b 0x19d43708a7684d3 0x49419042bf8efe) (w 0x261483689f685b3 0x444e54331935a 0xb34394435780d2 0xd9e22681c909d6))) (q (q (w 0x37521ddc4c92229 0x56a1f2c4c7098a 0xb9c042415b869e 0x1b2421a882d03ee) (w 0xac415c86b0810b 0x116e31c87da889f 0x12ae33384ad0cd5 0x3a264c6db20c5)) (q (w 0x2662268c9991bfa 0x114c16444eb986e 0x3dcc54882608aa3 0x15f46e345b983ee) (w 0x18e61818f9e8c27 0x2eca333cc111cd1 0x3082354c7730dca 0x29d2358c95d0eb2))))) (q (q (q (q (w 0x1b0e1a78b1f116a 0x2f6c28387591c79 0x1dbc3584507977e 0x182472680d88d63) (w 0x45460940d98866 0x36f2370c2fb024a 0x1d0c7ac47298e7e 0x145c28c82d68fb7)) (q (w 0x2bba16bc53b0a6e 0x3adc4d447f585f6 0x218e2be882d9bfa 0x338a45ac6cb1ae5) (w 0x1b6c39a8ddd218a 0x3c9c42c8ebc918f 0x1ce428b8519091e 0x290c0bd80d490b3))) (q (q (w 0x18242da85a30cae 0x168e30482f282f7 0x1502471c42f1b21 0x12ec0cb44218842) (w 0x124424a85f892bb 0x123c38190a09327 0x1d947214995921e 0x10f6405843c9337)) (q (w 0x26be13b8b451669 0x26de2b686bb0ffd 0x123a4dcc4ef0cb5 0x127c3de43438686) (w 0x2fe24e2c5c50ca6 0x18447a049ef907a 0x283e1ff86729417 0x13a250cc85922ad)))) (q (q (q (w 0x125457344e987ae 0x138e27190b89443 0x1f941bd84c71e4d 0x145c24d8c9d1436) (w 0x42c59e853b0e62 0x62224dc5c30ca6 0x374258850b09b2 0x376055806d01c6)) (q (w 0x62617f81151d55 0x336407184b10141 0x672050c27105be 0x1f7c24b419d8416) (w 0x131e0858eba85bf 0x2662285c62514d1 0x3dcc4cc47df96da 0x12862508b5a8fcb))) (q (q (w 0x293c5b681fd0641 0x1eb43fc43d387a6 0x2742513c7790ff3 0x17845d84a298b86) (w 0x64c7108c0a8bc3 0x28ae2f284208327 0x235a516c3d11721 0x28be37682d31f3a)) (q (w 0xcc41d68af70f99 0x28b44cc89ad11f2 0xf6439f87630dca 0x1dc44048ae10f2a) (w 0x27da198c9bd067a 0x27c44c288f9145e 0x1e5424083d90dca 0xa0437e90b087b3))))))) (q (q (q (q (q (q (w 0x32446b902f05a6 0x3261a687990dda 0x1d042428b850509 0x2efc37286a9139a) (w 0x279c11d80c913ee 0xf6440789ff1026 0x53a064c679135a 0x280406489850152)) (q (w 0x2a64de833d0662 0x3abc00781131741 0x3266148a2512de 0x1d340648f3d12a9) (w 0x2a44f88e270e96 0x204c40789e713fe 0x26f44d6833d07b2 0x3aba054c3311402))) (q (q (w 0x37f44d489bd067a 0x26f419e80a91332 0x2e6c7f789e68153 0xf341bf82390dca) (w 0x44c1a2834712aa 0x3ac35a800f0606 0x1ddc1988a010296 0x26f475787ed13fe)) (q (w 0x38fa064c33d0152 0x37f437880eb9c5a 0x3244cc876305f6 0x26f40548f0f1d5e) (w 0x18d451040a9867a 0x178c2d08f6e8193 0x436c38142858a2a 0xd8c142890b0f7a)))) (q (q (q (w 0x170417687990c12 0xcc63048e18850b 0x56c50889c51e4d 0x1e3415d433d8f32) (w 0xedc54987190432 0x86469282ba87b3 0x12061db8a930e32 0x34ea242c01111a5)) (q (w 0xac413745e386ee 0x1aa619d833904d2 0x15bc4c288d713e1 0x1a4a372c34f21ea) (w 0x3b0c4c246ed8b62 0x1a0c2518dde8de3 0x14d47a481bb0f8a 0x5f45cc8731021a))) (q (q (w 0x1f36176834f0b82 0x241c4f890b70de1 0x2c7c18a81d901fe 0x26f43e689cd0b0e) (w 0x27f44ff82ed069e 0x23ec2a047cd8152 0x16723f6c5b10f76 0x125a2cec8d5198a)) (q (w 0x25bc42785e10982 0x1ffa2f0ca251b66 0x1c8432084430276 0x8419b84970412) (w 0x1de44b78d3507ae 0x146c2ce40219402 0x4ee176834f1152 0x2a9c09d8d2113b5))))) (q (q (q (q (w 0x4ee44889bd0982 0x276c01c87350b39 0xff46aa800f0d12 0x15040cd85a902da) (w 0x4ec2f984970836 0x1bf42f08a010042 0x27dc3f68ce10f6e 0x224444986cf1232)) (q (w 0x19e435581e1033a 0x2a44fe82ed069e 0x2a541be837706e6 0x48c76189850b0e) (w 0x27fc3e6837f12aa 0x28740a44021937a 0x27c209dc5871da6 0x26f4091813b0042))) (q (q (w 0x27fc3e6837f12aa 0x208c401833a8043 0x41408688910512 0x1b640f08dd1033a) (w 0x104209dc34f05da 0xca429d87310942 0x20ec18881df118a 0x27dc10986ad049a)) (q (w 0x1cc49c800f1dd2 0x30a40a48af500b6 0x17041bf8955137a 0xddc1be813b069e) (w 0x29d20b6c00313b6 0x844120888d0b42 0xd3c2a4833b0562 0x3a0424b424185da)))) (q (q (q (w 0x2804221c3d708b6 0x3ba44ed8285185e 0x30a40a48073001e 0x1b2421a86750482) (w 0x255419689bd02da 0x27c411d834f06fe 0xdf401089cd0276 0x27f44ff87cd06ee)) (q (w 0x110c617416d8152 0x10d41208a010cea 0x276c00182850d92 0x4ec4f8816d0afa) (w 0xddc19689bd0476 0x1f341bf895506fa 0xd3c01089cd13fe 0x26120b6c0a913fa))) (q (q (w 0x5b60b680a5814a 0x7c34180391c75 0x14ec00785190946 0x47c53a832916d2) (w 0x9062e080ff0226 0x14ec00f86831bbd 0x2612142ca7516d2 0xaac01d90f5048e)) (q (w 0x208410b8b2d0676 0x104404688c313b6 0xd3c4de85311c76 0xee086810505da) (w 0xed45008ac712dd 0x208410b8b2d076e 0x1c0c2be8909102e 0x144c28a87bd13b6)))))) (q (q (q (q (q (w 0x26f401d85350e62 0xa140868105069e 0xec09d80a48077 0x5b424c82850622) (w 0x844e685c10482 0xdfc1bb837d12aa 0x2a44fe89ff0f9a 0x111448a800e8043)) (q (w 0x32a01dc57d1dd2 0x1b3c4f887650f86 0x2f0c4c2803b13ee 0x12dc25e84b10132) (w 0x25541d085f7033e 0x15f418480ff0216 0x42fc3088a188077 0xd6c7df91950bea))) (q (q (w 0x236141848104de 0x261441286fb1085 0x58c3d38fc906b2 0x1ecc0468a011b02) (w 0x17dc0bb8499090a 0x1c1c36488428133 0x1f6416489850df6 0x1d0c3aa80c7106a)) (q (w 0x111453d800f0362 0x2644fb8ee90efe 0x276c2be85f71852 0x2661b98491090a) (w 0x2963008b0312dd 0x32e59e85131f31 0x1dec300849b1401 0x2cf428985690aca)))) (q (q (q (w 0x120485f8aa68277 0x34340528a3e82db 0x32c4fb816d1402 0x2cf439885130a2e) (w 0x2644aa85c306ea 0xec53a8c9d0506 0x15f417683090932 0xee1a7848513b6)) (q (w 0x2663bd88050191 0x1cf43a486c90d35 0x208c77189f111be 0x5b43cf86010816) (w 0x26450084810936 0x7c4fb813b1b8a 0xa0c1ba80cb07fa 0x1cd428c851703b2))) (q (q (w 0x29d464e853b0e62 0xbb408585c3167a 0xd3c24289db0afa 0x159c37784a4814b) (w 0x1b3430089f1130a 0x465428983fd0816 0x9bc29b853b06aa 0x15f404684810b7e)) (q (w 0xbb418881d913b6 0x261444d826e811b 0x3c30080c7232a 0x27dc7748a7b1ba6) (w 0x276c2be8c29011a 0x37e40a4408d92aa 0x103424b40c79852 0xee44b78b2702ca))))) (q (q (q (q (w 0x3ba44fb86cd075a 0x15f487a80c7130a 0x29d40468c9c8197 0x276c3d980cb01fe) (w 0x2944aa834f090a 0xc2c6f58496811b 0x374400789f1088e 0x276c2be80ff0226)) (q (w 0x32e0b18985090a 0x3ba460280991b89 0x31a04cc77b0afa 0x2642be8c290196) (w 0x28046c0848513b6 0xec0528955011a 0xea4378403b8f66 0x15bc5e689f107fa))) (q (q (w 0x2366cc89f70afa 0x27c445a8f5f1939 0x1d9c1fe84190a7a 0x125a04cc0ff13ee) (w 0x264474847f09b2 0x1cc22385650362 0x3acc6cc808d1976 0x15f401d89cd0ece)) (q (w 0x27f4010848513b6 0x125a010c9bd0152 0x1dec00b85050192 0x255201dc9e70a06) (w 0x17642ee89cd098e 0x1994237814e811b 0x27fc2c68623011a 0x32ec3724099834e)))) (q (q (q (w 0x2961bf84c7139a 0x18b4063ca1312dd 0x2944aa85090c02 0xec50080991b8a) (w 0x1114220844713fe 0xee4f3858d034e 0x13fc23682dd092d 0x48c2f48629152a)) (q (w 0x3fc64e40998b1a 0xb7423680a58a82 0x25541bf858d011a 0x16c43e0408d8132) (w 0x292065c58d09fe 0x32c24b85e5082a 0x2644aa837f011a 0x28043cc8c2312de))) (q (q (w 0x27fc22489cd0b1a 0x1764534408d890a 0x5c2f58a3705be 0x276c22489cd011a) (w 0xee4f3858d0076 0x522046ceaf1975 0x106c291808d08ea 0x26663989da811b)) (q (w 0x16342ec808d0cc9 0x29661189fe811b 0x188c4b78bcf13b5 0x142c500808d0c4e) (w 0x262046c58d0bb2 0x163404689cd0892 0x15943008a12811b 0x25bc4ff858d1402))))))))) (q (q (q (q (q (q (q (q (w 0x141416f40998cd2 0x69c04c80170a06 0x2342c6844913b6 0xb7a04cc9e70076) (w 0x5e4f380170bd6 0x276c4b785e70149 0x163420b889517d6 0x25541bf87c0814b)) (q (w 0x163427f85b10bd2 0x15ac4ed40cb93fe 0x1e64065896f1846 0x296052881113fe) (w 0x11fc2a080731975 0x125c28285e5082a 0x273400b8a01014a 0x163401d808d0132))) (q (q (w 0x2a44fe802113ce 0x2a940a54017937a 0x163441689db0892 0x27f44de80171332) (w 0x73c6a840218152 0x2d045fb8da30986 0x122c50a86530cae 0x145429a8f6f003a)) (q (w 0xee24289ff0b82 0x279c5fb8f431ff1 0x87a046c0ff13b6 0x5f404287330d3e) (w 0x73c08181811272 0xc00b8999137a 0x145429a8f6f003a 0x279c24289ff0b82)))) (q (q (q (w 0x21605489fd0042 0x36c33a82eb0239 0x43c52386ab086a 0x2a8404289550732) (w 0xc364852d011a 0x3dbc00e80ff1332 0x25bc2e085150a6a 0xec24289ff03a6)) (q (w 0x5c01089e713b6 0x87a042c0a913fa 0x1b6434080050f46 0x11f444280230d96) (w 0x21443088d911ba 0x3dbc00e803b0c0e 0x170400b848b0a6a 0x12144ff802113ce))) (q (q (w 0x145405489fd0006 0x3fc7b7403b93b6 0xd444c280859f12 0x844f3852d0076) (w 0x27f44ed848513fe 0x161c0a540218152 0x26f401089cd154a 0x218c4de4021802e)) (q (w 0x5e01080171332 0xc82010c5c912a9 0xe6c6a28a6719ce 0x23600189cc8077) (w 0xc0c77485291205 0x3adc87b86b5001e 0x161c85940998afa 0x24e40e68331139a))))) (q (q (q (q (w 0x20545f28955107a 0x12144ff89e70fba 0x2964fe809913b6 0x3c11482350869) (w 0x145459e89550cde 0x32e04c89db0006 0x40e2c3818f11cd 0x3be418180cb139a)) (q (w 0x27f40528a011f3e 0x5c4d689bd0152 0x320400140a593ce 0xfd44e68985130e) (w 0x31345b687c90366 0x218c4ed8485102a 0x32e64282fb13fa 0x26f405480a51332))) (q (q (w 0x502052c017135a 0x279a087c5871d5e 0x273424289ff010a 0x27f404c89db021e) (w 0x19bc2cd8344810b 0x10d44aa8781046a 0x27340018085043a 0x12144cc89ff021e)) (q (w 0x2644ed80cb0682 0x25bc4d683cf13fa 0x71c27381c2810b 0x2a405280848197) (w 0x4212042c017137a 0x43c4e640a585e2 0x21404c89db00aa 0x27f44de8017135a)))) (q (q (q (w 0x1544e940178152 0x13c1a0409993c2 0x4761dd8afa821f 0x88209dc37f0745) (w 0x195c4e281b7034a 0x1e643088a11232a 0x5062e08b3b0516 0x6da0b6c76b1b09)) (q (w 0xe041bc817b138a 0x5ee2e487991486 0x290a0c0c1fb05b1 0x252a0c7ca11093a) (w 0x27620d2c5c10b92 0x22dc1de41b186ae 0x202439641b39116 0x1a6420f8712836f))) (q (q (w 0x1b7c33a875f08be 0x8d41a041d38406 0x1e4c2bd849683f7 0x1dcc5cf87b10f5a) (w 0x9cc13886750ebe 0x3ca20e9c98903a6 0x1d7c05b42178e26 0x87670d887c816f)) (q (w 0x3a10fc57f1539 0x124472d8b1d03a6 0x1b7c33a81b7182a 0x74e44c8809101e) (w 0x2fc40fdc1fb08a5 0x74c1188725059a 0x74e5ed8571177e 0x87e36f875f043d)))))) (q (q (q (q (q (w 0x14ac0058f0f0729 0x9cc3d8875b043e 0x6dc2488495042e 0x20244c4877308f2) (w 0x19d43c380b703a6 0x1d7c36f8899101e 0x124400485508017 0x117c58c829d0406)) (q (w 0x19d43af8773103e 0xa40a341b78dbe 0x12bc39640338066 0x6dc01983950922) (w 0x74c40489891e1e 0x203c33a8787016e 0xce3af86df1132 0x87416484e521f1))) (q (q (w 0x202405b800b0066 0x19d43b987871132 0x1192005c9ad0dbe 0x125439290810bf2) (w 0xb22019c02f0922 0x1dcc019856103f6 0x204c40786df0cea 0x67a019c8991012)) (q (w 0x8d458084531326 0x306c35f86bd1816 0xbc5e9894f0066 0x15fc4e681b713aa) (w 0x1e144df84571c26 0x266436f86750ee6 0x204c4078bdb1312 0xce44c8a4b1012)))) (q (q (q (w 0x2aea0dbc625144d 0x26b20e9c00f0606 0x26b405b800b0066 0xce3a28f008017) (w 0x2de37384a91f69 0x9120fdc22b0681 0x1b9c05b82cd182a 0x8ac119803303f6)) (q (w 0x202407940338dce 0xce01989ac816f 0x338448280ff0fd9 0x180c32b40f383c2) (w 0x85e5ff899883f7 0x87629088eb1b5d 0x87478281270cfd 0x2efc3b0800b125e))) (q (q (w 0x36ba10ec5210b12 0x1d84644421f994a 0x1d1435b42218b06 0x163c4098aab0e86) (w 0x3fc74d42319736 0x276c28a85390467 0x27c44de84050462 0x22ca118c9cd1e16)) (q (w 0x8c2120c6ed03c2 0x26b4019800b0442 0x3ac09280c08463 0x1dcc3b182fb18b6) (w 0x27345df80f08183 0x42cc4aa40f180d2 0x3e7c5008be5048b 0x91e22e896f0b12))))) (q (q (q (q (w 0x255440483d11801 0x14541988c411402 0x5c4f88247139a 0x17043fd424793ce) (w 0x273480790b2850b 0x91c0e58955050a 0x11747ab86db12de 0x26640f089e7002e)) (q (w 0x27fc4c289f10182 0xcc4d6823101e2 0x16240bc42478016 0x28041c1896e85bb) (w 0xb7e30086090c16 0x1d643a28123043d 0x73c16e8938843f 0x403c10f89551c2e))) (q (q (w 0x27fc2968bbf05be 0x1fea10fc75301e2 0x78400b82dd8db6 0x91c10f89cd0b82) (w 0x279c4f880f113fe 0x8c40608999130a 0x3c60058033135a 0x876078821d13b5)) (q (w 0x273474f828513fd 0x276c00b86db043a 0x26640f089e701e2 0x27c44d682310182) (w 0x2e01989850016 0x14e2019c80913dd 0x385a060c18d0e6a 0x169c0cb40f1839e)))) (q (q (q (w 0x30620280c0831b 0x16ea0bfc04902fd 0x3dbc4ff421d9026 0x6140cb421f80d2) (w 0x8c622b8016830b 0x223a10ec5770439 0x17cc21042478c06 0xda4531430b892e)) (q (w 0x2adc1738a910176 0x8b450a8c2f061a 0x1c8416f89cd008a 0x1d7c2dd8787055a) (w 0x202439f87410ec2 0x2c373832d016e 0x2de57c89cc808b 0x2da002c0050221))) (q (q (w 0x276a05bc6e70ee6 0xa844ed4045808a 0x2c05480451402 0xd7405b838513fe) (w 0xcdc0238524808b 0xa5205bc2ed0672 0xb2460a8f1b0d76 0x1d743b988871012)) (q (w 0x1d0c2b18bdb0f2a 0x1b9c13e87410afe 0x8744f340bb808a 0x302022c0450176) (w 0x2a402289850466 0x2ec77089988177 0x163c4f388130ee6 0x163c35140bb93ce))))))) (q (q (q (q (q (q (w 0x279c40980bb13e2 0x403c3b08efc8177 0x542088c9cd13ce 0x87628381290d62) (w 0x2ee3b980bb0221 0x19b2088c7211d09 0x2102119c5e70c2a 0x1340e1427d86fa)) (q (w 0x53c71b8e87001e 0x180450842958d6a 0x15fc1d686b51ba6 0xa543338938855b) (w 0x194c4cc84f70ec6 0x3fc26d85c10182 0x2614054857f0296 0x14844978cba8593))) (q (q (w 0x374c30082c9139a 0xab44b786b50296 0x2ec2bf8bdb008a 0x27c405d800b144a) (w 0x2c0a156c57f17b6 0x78414242c98c22 0x2a44c289f1139a 0x3b843ca89990d92)) (q (w 0x2804404871b050b 0x11405d8773055a 0x3a7c4ff857f17b6 0x1dcc70a89fe855b) (w 0x121c4ff42dfa01e 0x276a16fc2ad05be 0x17544f84331855a 0xb7c19880bb201e)))) (q (q (q (w 0x2804150900e86af 0xcc41ab88991012 0x2a416f80bb0016 0x280440482848663) (w 0x1dcc29689db0542 0xab405d80450016 0x91205dc0a917b6 0xbb447c81e1161e)) (q (w 0x27344c2821d1332 0xcc45ed80bb13e2 0x2e022800b05be 0x2dba022ceab1331) (w 0x2ee2e08ce506e6 0x2c4a10ec4f5091d 0x24e2122c7210c76 0x20c441a42859256))) (q (q (w 0xb7e4518882855b 0xcc61be83490f7d 0x1e543c7875f0de9 0x2f444ff43498016) (w 0x1dec510435780d2 0xd761cc899886b7 0xd221b4c493105d 0xde63b888130b1e)) (q (w 0xe0e0fe83970645 0xda21c2d0651331 0x1bf446e43698bbe 0x41c7a5881d2076) (w 0x1f14398879b0202 0xdfc7a487c1193a 0x172473f439985da 0x1f042618bc48737))))) (q (q (q (q (w 0x15221d4c37f0732 0x26620d6c1ad0356 0x50452143bd99b6 0xcac4cc41418b82) (w 0x284479388bc8657 0xf9430686528817 0x5f46d38b3a881b 0x18143cc85c10532)) (q (w 0x244442744118c1a 0x1056277864b114a 0x266220bc6071371 0x18d477141218242) (w 0xbfe17f89988833 0x28aa20dc7390661 0x135a210c585024e 0x266221ac5031016))) (q (q (w 0xc8c4cc41ef83de 0xc9e19389988647 0x2662192c3251331 0xe5c4cc438b8716) (w 0x4a60948998872f 0x4c2190c3211331 0x4544cc41318612 0x4960928998822b)) (q (w 0x2662220c7631331 0x1dbc4cc44438ed2 0x11263b68998888f 0x26620fac1f51331) (w 0xbf44cc42fb85f6 0x7de0fb899885fb 0x26620fec1fd1331 0xc2410142018402)))) (q (q (q (w 0x81e18482068407 0x266218ec31d1331 0x2bac4cc43a7874e 0x116e5af899888a7) (w 0x266222ecc851331 0x31b44cc445f9896 0x11b65ee899888cb 0x2662237cc611331)) (q (w 0x32dc4cc447599ca 0x11f66cd899888f3 0x266223fcac91331 0x337c4cc448194ce) (w 0x124673a89988917 0x266224ececf1331 0x29044cc44a59bda 0x12be77689988953))) (q (q (w 0x2662258cab91331 0x38dc4cc44b78d82 0x131e70f8998897b 0x3f3a26bcdc11331) (w 0x28344cc44d98612 0x139e85d899889b7 0x266227ac78b1331 0x36c4cc44ffa2fe)) (q (w 0x46608c899881b7 0x2662068c0d11331 0x5644cc45059bfe 0x7ae0f5899882b3) (w 0x2662097c12f1331 0x5544cc432f865e 0x141e3dc899882ab 0x2662187c30f1331)))))) (q (q (q (q (q (w 0x1f244cc43938726 0x3de18480f68a13 0x2662285c8a11331 0x1d744cc45018a02) (w 0x6560ca89988a4b 0x2662295c7c71331 0xc244c845399066 0x14f664589988613)) (q (w 0x26622a8c7f51331 0x1ca44cc45638b72 0x15ae3ed89988ad3 0x266216cc2d91331) (w 0x218c4cc456f8dc2 0xf4e1e989988ae3 0x26620c0c1811331 0x6244cc40eb81d6))) (q (q (w 0xee01d89988313 0x266214ac2951331 0x2ec4cc45779dd6 0xe0e1c189988177) (w 0x281220cc5790831 0x2eda1b2c9dd06ca 0x173c09d457b85da 0x160e24884ae8277)) (q (w 0x161e1f283bb08d1 0x50c1d783b51121 0x1676003882310aa 0xfc41a287450e9d) (w 0x19d43c082bd073a 0x16e62e783a28b53 0x18bc1e8880b0fed 0x204476284f88b77)))) (q (q (q (w 0x17241a7839889f3 0x181c1d486528733 0xe661a785c90732 0xea63d782fd0eb5) (w 0x19ac797861b06b5 0x16140a5435b8c56 0x177631f85648bab 0x41ba2efc1271739)) (q (w 0x12a40a545e18f32 0xdfc1a981ba8bd3 0x17ae7938e728377 0xdf412482812155) (w 0xcea140c35303b6 0x27fa2fac2ed069e 0x1d3419345f980d2 0x237c2ce46038e7a))) (q (q (w 0x1ce428c833b066e 0xe740c6819e8c2b 0x4e419d418d84e6 0x76c8c9433b8422) (w 0x140c2568a688c37 0xb404f46258c56 0x129e25387028c4f 0xe9e1d381210649)) (q (w 0xca30ac7350c29 0xae459640338eee 0xc9215cc34f056a 0x784253462985fe) (w 0x129e1358931219e 0x7fc34e82a3006d 0x40e7788102806f 0x7fe1bf85c91731))))) (q (q (q (q (w 0x125a151c01113b5 0xfc41345238a46 0x36cc0ee8cf8807f 0x24244868da51042) (w 0x7763dd8703125a 0x772317c6111a59 0x2cec4e283550516 0x1e64508817d0b82)) (q (w 0x2a9c288912083bb 0x199610082d88a23 0x199e6a082a921c9 0x19be3c185290ad9) (w 0x11e59680470a91 0x61233fc7331e91 0x6162fe802f0966 0x249a259c28b12f1))) (q (q (w 0x1a2c3448d470e5e 0x1cbc20a843e8d03 0x22941ef8685119e 0x242a1efc5bf1a8e) (w 0x1a1421887050b42 0x249c277872f08c6 0x1b5a1efc5bf07be 0x162a20ac46b0986)) (q (w 0xda424b44318dba 0x30b42f38103123e 0x121c4e688110b1a 0xda43b389cc86d3) (w 0xfca1b4c1a7090e 0x204449043f391ee 0x13860d384e08987 0x1ea427c44c38986)))) (q (q (q (w 0x20443b385850faa 0x69c24383db139a 0x45c44f44878986 0xa7c2918cf31926) (w 0x19b42ef8edd0a1a 0x326427085850466 0xf6c243838f0742 0x8ce1b488110986)) (q (w 0x261436481551995 0xc820aac9b50dba 0x1c1c24b41f583ea 0xda628e8c64853f) (w 0x2cb21edc3af1471 0x17e21c8c3b70722 0x231400a42a18542 0x134a243c8dd1a9e))) (q (q (w 0x130e1f287170c32 0x11ac2318013007d 0x1f945b085628027 0xfe37184530dc6) (w 0x134e0d28a2912b1 0x14ea270cb871345 0x67a27cc9550216 0x1544d24185830a)) (q (w 0x274a28ec9a71346 0x148e4d189651426 0x2f040e1456393a2 0x15cc0a540cb8196) (w 0x177e4ed858b8252 0x12922f3c4430075 0x99c4c244a59012 0x14d420a88c684cf)))))))) (q (q (q (q (q (q (q (w 0x105636e8cc713ea 0x4944f385790295 0x12f4007453593b6 0xc82336c5790c33) (w 0xd84192468386ba 0x19b44f346858886 0x1fe229ac9db0a6a 0x12e46a2466d8ef6)) (q (w 0x1a2622183610902 0x1a8e3a087570649 0x1d0c3ac81d90645 0x2614497835104a2) (w 0x1aae02d8071028a 0x25044a38a1312b5 0x1ac42dc85228d63 0x27f2291c37301fe))) (q (q (w 0x1aac4fd45b9842e 0x261402d8a110d5a 0xee44fd46b780e2 0x1aac35b86ad12da) (w 0x1aae038898500b6 0x1aac169818f1401 0x1ac42b185cf135a 0x18ac29185b91052)) (q (w 0x48403886010c5a 0x52c0a78f091fd6 0x69c2bc8eb713fe 0x177c29a89e7042e) (w 0x33449f421793b6 0x69432b8653031e 0x162c036814b0242 0x3a066c5e905a6)))) (q (q (q (w 0x3343008feb0d6a 0x3fa44ad40cd897a 0x290c291c9c3127e 0xdcc1ae81a50a6b) (w 0x352a2b1c45f00ee 0x256c3ef8d3d054e 0x27d422480db064a 0xbfc2e084e71ac2)) (q (w 0x139e00789d31386 0x290c1b9881507f5 0xb4c3d987850c92 0x3c1ae81188b73) (w 0x1ecc2e084d312ca 0x2fc2738a250b72 0x15cc2b181450112 0x1d6419240bf819a))) (q (q (w 0x18041f4856d0e86 0x466521818f06e6 0xd7427f83d307e1 0x16c42e084d312ca) (w 0x4663d98a250232 0x1804273c74d21f1 0x10544ad865301b6 0x24fc2e08fe909ee)) (q (w 0x14408c89d31386 0x51405f803900da 0x261402d80cd0ae6 0x1d0c51f40bf85a6) (w 0xc8419187f3028a 0x1f041b983f107f6 0xcdc0ec82eb0e66 0x16c15482ab049a))))) (q (q (q (q (w 0x3fa46a540cd85a6 0x4666b089551a7a 0x3361a889bd019a 0x3342d884b109a5) (w 0x342ed40cd8f66 0x3ec10486bf1326 0x93437c84ff031a 0x15cc0fe829b142e)) (q (w 0xf5c3f987f103b2 0xfc419085770796 0x4841ae80d70d46 0x192405f877b019a) (w 0xd4402d87b30f0a 0x276c2b882d3130a 0xe8c4e440bf842e 0xa1c1448d9d03c6))) (q (q (w 0x6943e087c50f3a 0xc9c1b9835d0892 0x45417f858b0642 0x3360ec835101ce) (w 0x131424f85111399 0x195c32e879d050e 0x69412a87c10f8a 0x1dc1b9835d08ca)) (q (w 0x3a073c45f0052 0x82c07380cd819a 0x16c1a88251049e 0x5142b540e7930a) (w 0x18043bf8feb0ada 0x1b432e865711de 0x48434140fb80a2 0x69412a80fa83c7)))) (q (q (q (w 0x15c4073858b00da 0x9440ec81e30d5a 0x39e02d898506a2 0x158c31f820d0911) (w 0xe5c3ef8465149e 0x117c01486030ad2 0x18fc29a4029824a 0x15ac190856d06e6)) (q (w 0x2bea07dc1e30c06 0x290c1f280d50702 0x148c3298dd52376 0x5142b285dd0c02) (w 0x162c02881a501f6 0x35601481e30112 0xa406a806d0199 0x764105857101ce))) (q (q (w 0x2fc128824f0d5a 0xd4402d821713b6 0x1b7400b4029930a 0xa64c28029017f) (w 0x117c04488151891 0x11f45fa83d1072e 0x1ecc3c28649135a 0x13c2a889ac819b)) (q (w 0x15f430c40cd819a 0xa4066807300fa 0x602014c21713b6 0x13bc16b4073872e) (w 0x3c4e589bb0072 0x14ec738831880fb 0x72c2058db6819b 0xa2c48680cd12fa)))))) (q (q (q (q (q (w 0x145c3de8de511b2 0x14dc6d187310e6a 0x194c32b80ff0746 0x194c03e89cd0c02) (w 0x49407f89db0cbe 0x4a40d28231022a 0x1f630082170242 0x72c6db83e510b1)) (q (w 0x13bc6d240cd92fa 0x145c06680d59ce2 0x2da424f828b0a6e 0x1804329865706a2) (w 0x352066c0ff0746 0x154206ac653093e 0x49400789a1046a 0xe400740e7822a))) (q (q (w 0x39c27780fb85ae 0x1f45528653019a 0x3fc4c289db0c02 0x6941188115024a) (w 0x1f610b81210252 0x15bc2b685130651 0xc62066c0ff0f06 0x146440b87bd1212)) (q (w 0x14dc73884070e62 0x251c1d183810a76 0x3fc4ed8039019a 0x85c0908129034a) (w 0x276c25480cd1342 0x103442c40cd842e 0x346c4dd40e78282 0x1dec2b6842d08a2)))) (q (q (q (w 0x9a445741459386 0x1c30788550286 0x51420380d505ae 0x1cd4289853b0072) (w 0xa2c29b85190a2e 0x128c4ed80e7001e 0x1cc43e0828b0a76 0x85c1a88b690a6e)) (q (w 0x49407f80cd1642 0x48409481a5022a 0xfb40e44007842e 0x2a92066c0ab01ba) (w 0x8c44c2807d000e 0x258c0a089c2800f 0xa4003814680fb 0x19cc2e18928800f))) (q (q (w 0x3f9a014c40508ea 0x252449980d58b86 0x254406a893481cf 0x261414280e70052) (w 0x85c00389ff06c2 0x117c87d80888053 0x65c2d381470c7a 0x13fc3ac8cb31b5a)) (q (w 0xc3c1d381eb0a0e 0x276c1c980290242 0x1c4ff83610886 0x67c383809e8053) (w 0x180432985b10fb2 0x3c0a380510ada 0x1d6410081fd050a 0x7ac283832b0a56))))) (q (q (q (q (w 0x110c090830f074e 0x170c4aa40d586c2 0x15b43008653028b 0x804007814700a2) (w 0xc841f4875905fe 0xa1406a83610d0a 0x73c496893e8303 0x25542e1865d05ae)) (q (w 0x3c01c828501ce 0x35407f8125022a 0x276c00389ff0052 0x27fc0148181042e) (w 0xa64ed8217000e 0x25544b782c91401 0x167c27585b101ab 0x25ba073c3610886))) (q (q (w 0x6066c089550592 0x1c4ff802901ce 0xbfc342419f842e 0x12b41e04201822a) (w 0x67c05580cd01be 0x1b429686490b62 0xd84332800f0856 0x27fc01480e70402)) (q (w 0x1f6206fc217000e 0xdbc1b683230d1a 0x70c2ac855f05fa 0x2ac06683ed19e6) (w 0x1b40a7844301ba 0x8041b08665001e 0x2ac0a2819e8157 0x85c32480e701be)))) (q (q (q (w 0xa44ed800713fe 0x32cc66b80ea8157 0x33617d845b077a 0x3741f380ad0141) (w 0x9da036c00900da 0xb6401680a199b2 0x1b4007845f00e6 0xe4c67983f1019a)) (q (w 0x85c32489db0156 0xa410083610886 0xfc2036c00713fe 0x117c039802d0142) (w 0x10ac17e800f19e6 0x1b409083a703d6 0x8041b084430052 0x2732014c00713fe))) (q (q (w 0x162c4e6406d825e 0x162c0aa89db0052 0x276c00389ff06c2 0xa2050c9db0ae2) (w 0x261405085711642 0x57c18b402993b6 0x1e9c34482970782 0x162c01488050902)) (q (w 0x1c4ff844306c2 0x1e10b864913b6 0x7bc1e582f907e1 0xa6090835d03c6) (w 0x15b4391872708a9 0x195a050c77b0ffe 0x2ae300863f04aa 0x16b40b884e9092d))))))) (q (q (w 0x1c3c25f80ab0142 0xe2c3ef83eb013a 0x14a4324850f072e 0x2762b8800f093a) (w 0x7bc12c83cb07e1 0x11e4214809d0642 0x1c403d8081001e 0xa40d285fd028e)) (w 0x15c4068816313fe 0x4ec649014e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,66527433515093),(2,400217923933899419159358254057230923112452),(3,92367097610292),(5,2040039),(8,139102516093015),(9,123616502338691271628070930),(10,802216581217963559589350285382),(11,72),(12,140748831056029),(16,85770296369245),(17,1787976884513071108),(20,140199075225652),(23,116561655931021),(25,1148554806459433117),(27,604183958513249633632395526277),(29,9408979022453316681780),(31,1040457419346477108),(32,140749770662045),(33,69827377356839),(34,1121499673254854708),(35,4464391319804625461255),(37,3468379729814993911815),(41,76775866388575340004229286),(42,123703179010133),(52,16979255381),(53,131404391702703),(54,139098757693492),(57,11610923060),(58,140204712976573),(62,76774168954795903526019144),(65,21104030009140120534236464362190987308),(66,1835080),(69,17281992426353354334483322461829537862),(70,116556353568855),(76,9371959417022582866041),(78,9408807844430421434420),(82,549493036447866899),(83,123159597883444),(84,2039880),(91,212951378718400715111855800341),(93,37782769240641387679481908),(95,8121032745),(96,3726625148993387438100),(97,10773348932546904498180),(98,172884213794311043373052668386732539232300),(99,711638568502280247),(100,9445881518899636953303),(101,855775749092884624),(103,140754602655916),(104,140754602500148),(105,104466222137468),(106,1144001177240477788),(107,140754602557597),(108,55313042188794999574552649),(109,125906028044340),(110,67707225388769673665978503),(116,3099179117818564100100),(118,468425493705203782),(120,563003286043729937),(121,35893476348955961030055419537405681705),(122,131407076188334),(123,340323245631276408314010312469946798882869),(124,140204712960191),(125,44130662770747324395757588),(129,15369674953),(132,633902378359595182179011248316),(135,104465886683271),(136,9445881510652964102334),(138,10000425012),(140,47152719087888711490609198),(142,314474553005986137548154847276),(144,10537312308),(146,10000310324),(148,14295408692),(149,9371846775896218968120),(152,7822122130718134927413),(154,14647138180724011819012),(157,562996686222499860),(160,572025878663045151),(162,85768417288277),(169,1040435980145189009),(171,36874525164759746403885085),(172,9335043386134324478004),(173,4686036011199792324653),(174,140754602500253),(175,9408979025751919280343),(180,302088200883787143912926838834),(182,8449599695888791928980),(188,14497259665),(189,38388006895683750425165853),(190,563017030140862524),(191,25692293347692855668432917),(192,9482338108398063329372),(193,4464530930843183751197),(194,5111721881338268821715183434104972),(195,436895898267099168),(196,136901815328820),(197,9371657643955940237345),(198,6383285104566225485964),(199,792703361794949212),(200,53198529038822694076924040),(201,7010614015760914325645),(202,5050896936657426440802229793488948),(206,31434137593042084462665764),(209,727940178971566247381821734952),(211,16980386007),(214,2454411751124856262146163608920095),(215,222855504012178968679329153063),(216,1139537163924217958),(217,2324550991755692310558),(218,1040434880297820305),(219,9445881510652964200638),(221,37783396389383304949039133),(222,7379346201161308053533),(233,1148522370866135172),(234,9371648620262064889941),(235,17114325022),(238,38388006909196199044751433),(241,11007139892),(244,3394583748519991353364),(246,9150593984538441482388),(247,95119098552372),(250,846769648611401780),(251,125905424130100),(253,436899747497435168),(254,125905692565556),(255,4612122898381125427220),(256,16979746868),(257,774711505958502453),(259,1026915284114505781),(267,6443155508),(270,15052948532648913477649),(271,53332153114644),(272,136904298897591),(274,792729753027379335),(279,15099961385),(280,201),(281,2072801),(283,609136625549358428175966994566),(287,50476379540007220054138888),(288,4381527874628265624190758072786985),(289,116004651442196),(290,77380661434359820211380431),(291,53332421566486),(293,76472675441731484377055377),(298,711654512695975969),(302,77077544414117043620905126),(307,1044931881580167208),(310,314454301432251563378183651334),(311,4575067281746162917404),(317,131406270963916),(318,309503447969474753250602401796),(319,14295834760),(320,314474553374930016325123514406),(322,109960827248721),(324,17531453724441157293981700),(326,309513120224685469469543284740),(327,837765749301084295),(329,1153061709185532094),(330,8043753298123166048308),(332,4686036001855420047430),(335,1139541013222342862),(336,4685909891720541708343),(337,139102583955577),(342,9408979022453518541006),(345,436900846203306001),(347,3099219652963989602310),(348,544996581498593327),(350,15503646892),(351,1040457422434017446),(355,999920074226901139),(356,572010485164269597),(357,118209782366367),(359,16040902799),(360,8781505959783715422247),(362,11342594185),(363,3394583758416736583686),(366,3726656680789190975524),(367,30226466282644251840389124),(377,69827377741871),(379,972894627299393670),(381,12282388532),(382,12550823988),(383,12013690932),(386,945858736420978835),(387,102816216842384),(388,623986465153303137287483596850),(389,65894427121817113412665477),(390,140750106206367),(398,103914923008052),(399,140200551833772),(400,103365100077108),(401,1098981675118133300),(402,1098981675118002228),(407,9002857880369061068852),(408,4612235488371809861677),(409,140754468282527),(413,2066283061725517570055),(414,2576175541247168623990706113273909),(415,17181302951),(416,12752183462),(417,123314270987379752888311884),(420,9445854497300933050536),(421,7010546461766302433417),(427,47834460299284),(428,9445872513899338244253),(429,9445881507353825304777),(430,12684861492),(431,454910297112125460),(432,16980090932),(433,4611938249146934599721),(434,76775940094459898951041109),(435,5152301558848911588035202345189511),(436,463918595274096659),(437,631424986976031819071848169606),(444,1148554809278267560),(449,1099004215106576436),(450,14497259572),(452,31435281412775142526058503),(453,12685107252),(454,5054876281347210813478),(456,4686022464666782310447),(458,5111771404985539376773186914418820),(459,12684992564),(460,309521583406448604964677025821),(461,563003285573984285),(466,15053106167432971141196),(468,77078097897519442973646900),(469,572013783364026447),(477,69827377619015),(479,9335097462319832662180),(482,105011816611870),(483,382851053202612229),(484,797224555756265614),(485,17114325164),(489,1031429328699818036),(492,38387232159433359519793199),(493,3209999211993493839903),(494,118757054881924),(495,95044010263270186369496879459540368856171323561705493),(500,135802303709236),(505,77380624248102508949774494),(513,139104664338552),(519,1153060607593390253),(520,2576175536109344584606522509172806),(523,436896997912944672),(524,1148553160010981591),(525,4612235503215418187821),(528,123709353992325),(533,9933299847),(536,36572699520205264292986887),(538,1148541614534877391),(541,1139528367697477686),(542,140202833830071),(543,807168341448901064183173947460),(544,16712114228),(545,16980549684),(547,16443416628),(548,16443547700),(551,468430990793498671),(553,1044930232648269876),(558,17114259508),(559,103363288014900),(566,140750240227380),(567,124807187562548),(569,74357535124984718876622985),(571,990895282651799685),(575,1098981675453546548),(576,140204712886324),(578,16979533911),(579,17281992423875962987930555386316767248),(580,77078245480481431733387423),(581,68916889132195394620653620),(583,224306412503116),(584,1153024869102944308),(589,314473343563621667754473857053),(592,68727664648261),(594,140204444409908),(595,110016861689816886983172137),(597,1153045214564909261),(599,120956816408628),(601,468429891147636781),(603,125905423982644),(606,14496718900),(609,4686036001306335371334),(611,118756987674676),(612,30528070422134867668312072),(613,4095645602710534299716),(614,463922444504834121),(616,972888030229610548),(617,1135023664799686749),(618,9003002018649968648388),(619,37783396429937145025208372),(620,954848892909838389),(621,135252212572212),(624,7822239228153448603702),(625,126457260597391),(627,122060220711091),(632,1004404982089474194),(634,1148541612655280180),(636,702612125109485621),(637,572013783632502857),(638,1148539963320819869),(639,1026941672595103796),(640,614087780099635286618829553716),(641,140202833797328),(642,139103321620532),(644,117110606282804),(645,959377234703384628),(647,123159329702032),(654,7896161326732369723446),(655,14647120165776485146642),(658,136904768675892),(668,117110606028852),(670,136904298651700),(672,990910679573102740),(676,544969643463712790),(678,140204712779959),(682,67625804152854),(686,77078245444445487419154622),(688,139654017433791),(690,122060287959238),(696,14430052404),(699,14496800820),(701,3136216739298283003933),(704,28715308972093318854197292),(705,9445723861021942251572),(707,4686036001855554265096),(709,14430150708),(715,1121531562515169449),(716,311979328084948014095212462102),(717,100617327526020),(718,212944729368084356829397696516),(720,1787975784867209222),(721,572025878663061551),(722,572004987136565279),(723,995397782834733202),(724,8523427194133372395677),(725,116010960257179),(727,4058752127207096115207),(731,50583239565331),(733,1148541614534811831),(739,436900845800628241),(742,1153058410315161769),(745,29017651170518961356374044),(746,15101239444),(747,1035945022283628572),(752,314474552710721133830688047135),(753,68725651234869),(755,1148557008502423604),(757,314474552969038610054706028588),(758,436899746759172127),(759,1040453574143418566),(761,121510330744989),(762,544965795038674966),(764,8322211925),(767,42374213577182033815137242368123060358),(777,127008492937417),(778,17282053246344461962967124557579993092),(781,32947065759496695808598024),(784,9408965514403348095145),(786,1148541614534877389),(787,918828893057712269),(788,1098981673104728116),(791,69825498406943),(792,15235268791),(796,17114259603),(801,5192923313018056930514795263197204),(802,1008928926440464542),(803,9371954918371362455710),(810,77380587534771541570199700),(818,125906698936372),(819,4685968447862754123823),(820,123709488152735),(822,9445881505704759189694),(823,999917328065290387),(825,3837359656632179826705),(829,1153058409174204585),(830,13490094215),(831,4612240011762847883309),(832,172884047539392097622905562392549977849892),(839,136904298897532),(840,122060220833975),(841,37782658519624205864443945),(842,140750106345637),(848,38388006931717495716503634),(849,124807187431476),(851,118211795378312),(852,307027567927806492995146186774),(857,1076488417469587590),(858,1769605),(860,619043772936270750636528255154),(865,36572035423906712019771398),(866,9408965508355497320620),(870,463904850171043881),(871,3800484173536549052457),(885,3800484189480675614761),(896,4464494902046164852741),(901,14496899207),(902,309514329740787404001386004512),(911,127008694263967),(923,436900846605951005),(966,3837386668883222863919),(971,614090199095238393812951285943),(978,138000991248478),(981,563009333156831302),(986,562996686424023069),(997,77380661434362020106969276),(1003,9371513490831961399325),(1007,12685000756),(1010,125906632122420),(1021,3837377681477190885412),(1022,6715317451105015078933),(1024,563003284903239712),(1027,140204444647649),(1030,1035953269896061033),(1035,213856219611140),(1036,436900846605959197),(1037,216055242866692),(1038,218254266122244),(1041,222652312633348),(1043,224851335888900),(1045,3800281511003427250198),(1048,139103053717710),(1050,1148557009576845532),(1051,932341889620869256),(1052,1783494178157273166),(1054,140749770563729),(1055,1108005919353659551),(1058,11074175109),(1059,3099179116718851145732),(1060,3252501),(1061,9372081032905025372348),(1062,14496727049),(1063,13503588686185123004494),(1065,3252503),(1067,48851238468251133071118254148711137285),(1068,21103238930786348293310426694174474270),(1069,999912929481711761),(1070,1108009218089877719),(1071,95117487751301),(1074,3350811),(1078,3318049),(1079,270248416993779732),(1080,8117526762517597233299),(1081,572010485164728352),(1082,3252517),(1083,1031444175731146949),(1085,59543433993684369912799273),(1088,3252519),(1092,1764713253186938012756388855562244),(1093,216057927548972),(1094,217707194990636),(1096,222105241501740),(1097,224854020571180),(1099,51682885427219),(1101,571987392802971689),(1102,609136323133165828765366542398),(1106,216060075294796),(1107,999917328870719671),(1108,3209985700644520271879),(1109,86869942132791),(1110,9039863975001919627396),(1117,4648863265240255922206),(1119,436891499951816733),(1120,127006345191596),(1124,3318085),(1126,544758907139085354416674603140),(1128,3252551),(1129,16980279383),(1131,3726512549656988655657),(1132,222657145061452),(1133,218259904036963),(1134,217709342736460),(1136,3726494533608875991045),(1137,3837359664329499680776),(1138,232759024621528827622867386372),(1142,2068961777548874065597864459100166),(1144,423386198426705951),(1145,3837377684225433083974),(1146,9408947465916823994534),(1148,92362802389045),(1150,1148557008570081487),(1151,3800484190580187258921),(1152,74355690216328037239808073),(1163,1144037465621373086),(1165,31435797858561011640344617),(1166,436895898602676297),(1169,126457259958377),(1170,77380587633871626778149068),(1171,38387896246746154290192452),(1174,572010485164662857),(1175,1040450275608510599),(1176,562982392772861988),(1185,118209782268051),(1186,9298194951023394496617),(1198,8154384221867863130260),(1199,38387232159454252388393015),(1210,990910679572619397),(1211,1040453574210543826),(1213,436892599463444511),(1215,314474552673895213422917165100),(1216,8560329705973458854023),(1217,8560329705974398378119),(1221,604186074244249553108496318605),(1222,140200350507184),(1223,860288146155643045),(1226,123315045737117300424278060),(1227,74357424381469331744686228),(1229,9335178527112722612397),(1230,8486403093895547002934),(1231,711638568502222903),(1239,631423173033954123608812273836),(1243,5172633493308279950223075567976615),(1250,563017030140936269),(1284,463922444504809545),(1285,572010483889201169),(1287,31435650361178962618818577),(1288,69827377741886),(1289,572025878461472799),(1290,51682885672982),(1291,779213455781740692),(1293,69825297276990),(1295,135252212596908),(1297,31435871654542306642804758),(1298,572025878662799391),(1301,8302007727800557142149),(1306,2066274051777483743252),(1308,3210012722792375951391),(1309,9445881522748330311893),(1310,50583374045204),(1313,69827377725500),(1319,12819202207),(1320,495453140528439366),(1329,140198404112526),(1333,1148541614803320991),(1334,119303454752840),(1336,3837377677628765970468),(1337,140200014921887),(1338,544965795038658580),(1343,1108009217821393055),(1352,12483698857),(1353,252231819058339855),(1363,3320765255823988736044),(1369,135252212596799),(1373,140200484724914),(1381,8560262140434176327816),(1382,105015844151461),(1389,14161469606),(1390,140200014921894),(1391,3136252768095167610900),(1392,140204444647640),(1399,118209782366374),(1401,563017030140600349),(1404,136905708339413),(1405,4095636594410358423596),(1406,12617900199),(1407,86321663099012),(1408,10537312390),(1410,118757793005701),(1420,76171329691790631067287748),(1423,270246767659229220),(1424,109959283810345),(1426,572010484829143110),(1427,1139531116677685405),(1429,9335097462319832735908),(1430,279253966913970214),(1435,31435797804513967284232230),(1437,69827377856604),(1438,436895898602479645),(1440,51682885673030),(1442,140204578291884),(1443,105016045330589),(1444,140749300818077),(1445,1153017173662490781),(1448,3394583746320766631956),(1454,4464503913093844607007),(1458,17249017982),(1463,563003285440069692),(1468,77078245480485829578571935),(1469,122602056810528),(1473,572010484829167686),(1478,86869941936183),(1479,9408965508355497320607),(1485,16712007905),(1492,936835043887792261),(1493,1212425),(1494,67707446857794294348103816),(1498,1769493),(1501,999886538451083406),(1510,9002984003701568995476),(1514,136904768676053),(1515,113260906135695),(1516,1026918033095172228),(1524,1040435979809603759),(1530,12819292332),(1534,136905574064343),(1539,972895730301067411),(1541,12685000861),(1547,38387490413869084560539692),(1548,3837386689776091471910),(1550,270246767659229204),(1553,572025877991710751),(1559,100066162040855),(1571,463922444504735766),(1574,17181368495),(1583,117661166788679),(1597,17180385341),(1607,792725353370058887),(1612,16980091054),(1613,562996688168853533),(1614,544968543952085012),(1619,12282282143),(1625,125355601207437),(1628,140200014921900),(1629,14295408774),(1632,14647106647829904506884),(1633,14647138180724011745284),(1635,9371972920119111884869),(1636,8412616117600708796470),(1639,42540427933790804668009347026909831378),(1642,17114833079),(1649,3136320334185749331972),(1657,12483698833),(1659,7822131125818600448055),(1660,69825498669118),(1666,53332421550148),(1668,572010485097603104),(1670,140204712845471),(1678,572017632325591071),(1681,122609976574111),(1684,1148557009710989502),(1685,103366375375007),(1687,7932996253789706584092),(1689,9298276029015122174128),(1690,4648863266889523363870),(1692,972895730905170079),(1695,9408965508355497582782),(1696,69827176046639),(1701,261235719509737488),(1719,9298163434072474353694),(1725,468429892825489444),(1728,17248010364),(1734,572024229395554336),(1735,3837174991453258162181),(1742,3837174995301750185989),(1744,69826370846779),(1746,4021840617514677665836),(1750,139103053660317),(1752,574473094970082794893888102536),(1753,1824027674583752780),(1754,1783495277937418316),(1763,1040453574210543817),(1764,574473094970082794893887996036),(1767,76473782561661418051313829),(1769,1040453574210543748),(1770,69827377872990),(1771,8117490733720443977873),(1773,3837359659931050475552),(1781,1148538315999994054),(1799,140204444524769),(1800,14610384289870383587374),(1803,563003286043754525),(1806,1148557009711120574),(1810,972895729294057607),(1812,9187514495383337762963),(1815,1076457629264707728),(1831,453124442385452955703035224137),(1834,10537279621),(1835,1108004270019092678),(1839,140748159950993),(1844,104466222629009),(1846,1148555360644874430),(1848,454914145604149268),(1849,69827377872958),(1851,136904298971356),(1865,9445881514501254660255),(1868,1108004270019068111),(1869,16711950484),(1871,16980582615),(1872,139104933036245),(1875,9002984002601856114836),(1880,1044931881915957383),(1882,139102651064477),(1884,103365905580191),(1885,4612230984222426505236),(1886,688320656035441644330211852306),(1896,16913375373),(1899,140750106206353),(1908,127008023060627),(1914,1114133),(1915,140754200207543),(1916,17114259622),(1921,123709353525384),(1922,14497128581),(1924,118761685704839),(1929,1837521980522930254),(1935,1040435979809603750),(1939,38386715538020300621275180),(1942,1842018980395655174),(1945,20771662123343139749479963945970319366),(1950,572025878662783005),(1951,563017029805056045),(1952,436900845800644625),(1956,4612100380382988746797),(1972,1130538761300148439),(1974,572025879535558743),(1988,9150593984538441228436),(1992,140754200363221),(1995,140204713033911),(1996,127008023134409),(1997,544758907139085352216846114964),(1999,17114259634),(2000,5192923292768438699446070352977961),(2004,4021840609816753848364),(2009,454914145738465353),(2013,3800281511003225923606),(2015,274752016621166630),(2016,92918531563652),(2017,4058752127208774099017),(2021,54432000286740),(2028,391843957598109715),(2036,563003284634443793),(2037,999917878961578119),(2038,900799096821612576),(2040,125357748330601),(2041,92918665855108),(2046,14497161256),(2049,123709689569425),(2056,563000536124137532),(2059,9298059812248247607377),(2060,27203967239144242988359686),(2070,140749300940957),(2072,999917878961954963),(2073,3726494533608876089364),(2076,14161526967),(2077,2028389530096798342708507990704134),(2082,572004986935435337),(2085,8560329705974398263431),(2087,1783478785128718412),(2095,9076870068535266394151),(2105,1153058410180911287),(2107,14497259667),(2109,123709353427077),(2115,10537205893),(2121,4685896367175817945126),(2132,1035941177416278183),(2133,69827377856572),(2135,4058752127208505663561),(2137,14497259677),(2138,127008492945623),(2139,3726512549656854413353),(2143,572024229798355023),(2151,68726724976693),(2155,30829748429675369062522886),(2166,468430991934283783),(2167,468430992672546863),(2229,4575067281746364317724),(2260,140750106321055),(2262,7305658338148032249991),(2269,69825297080375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dec1d486b90ced 0x162050c7af05fa 0x1d542ad904b059e 0x1ebc3bd87ff0142) (w 0x18fc31a816e80b3 0x94c12d80588143 0x1caa02cc2fd0646 0x1d0c2b6844d08a2)) (q (w 0xdc405087ff00b2 0xb6c3f282fd0f5e 0x1663bd83f11522 0x15b422487590705) (w 0x97c11680570de6 0x1fcc1f681ef08a6 0x15e3bd87850796 0x1f7c18e83ef0449))) (q (q (w 0x1c40a7805700b2 0x2740928115001e 0x276c014857101a2 0x2522014c217000e) (w 0x1f44da4057837a 0x4841ae858280b3 0x16c4324881509a6 0x276090815880fb)) (q (w 0x8041b081f51fe5 0x2ae0a289cc8143 0x2b64da85c31291 0x114c12f822d0de5) (w 0x3360388eb903de 0x1f42d8809d0155 0x2ae3c28649014e 0x34609082551fd9)))) (q (q (q (w 0x344173818107f5 0x34609083610f66 0xa9206ec2e701b9 0x7bc384846f1316) (w 0xd842218eb9019a 0xb5c4968cc6819b 0x3fb402b89cd0a76 0x3740668a910fca)) (q (w 0x484007803901a2 0x15c405080ff024a 0x1e1432480a70402 0x5044b540578156) (w 0x1644e684d713ea 0x2a441c587e5061a 0x27fc3c288150156 0x16632480a700ae))) (q (q (w 0xfec1b98a431401 0x192440a80ab00b2 0x15c402b89ff0f0a 0x85c4ed80070052) (w 0xa635a8fc0800f 0x149420286c90175 0x27f405489cd13e2 0x1924053800713b6)) (q (w 0x1dd42cb4057842e 0xcfc3ef40598afe 0x14041648971061a 0x205416a8957007e) (w 0x7dc0f18059140a 0x19243d98057096e 0x276c10b80070ae2 0x27fc74f89fc807f))))) (q (q (q (q (w 0xfe4ed8007007e 0x273c2e1809d12ad 0x16c432480a71d3e 0x134c2bf857680af) (w 0x276c01f805700fa 0x85c32480a7000e 0x15e00389fc807f 0xfec1fa82fd1599)) (q (w 0x18a202cc1e301b6 0x131c1ee407d822a 0x196204ec57f097a 0x28614284d304aa) (w 0x70c75c83070b55 0xe0c0508a4f052a 0x3fac3ac85270c02 0x3c0a7804d08e6))) (q (q (w 0x15dc2b884bd0dea 0x3a7c3ba857f0b16 0x27400584410a4a 0x274092814a813b) (w 0x276c01f80570afe 0x12944fe403f842e 0x1e00389db007e 0xfe1b0881508d9)) (q (w 0x255c0e785c910e5 0xd84501835d000e 0xfc49d4057940a 0x19241cb8a4f00ae) (w 0x52c33e8592807f 0x284202bc54b001e 0x1b1c4f2409d8c12 0x23fc38a820900a2)))) (q (q (q (w 0xd447398337028e 0x29b44d389e3001e 0x14b41c28a01013a 0xbac17f89fd00ae) (w 0x34ac00386a307d2 0xfc41d681fd00e6 0xc8475c81ef130a 0x15c284801113fe)) (q (w 0x146190800717b2 0x1c2a580a71f11 0x205400881ec80af 0x152c02883d307ea) (w 0x7b2028c057000e 0x19f400740a18a72 0x2744e9405180a2 0xeb44068003138e))) (q (q (w 0x11ec1f88d2b046e 0x51c0a58bd908e2 0x1f405089ff0892 0x14400685390402) (w 0xfa419080070a96 0x2052006c0570d46 0xfd4003850b11a6 0x164c008881480a3)) (q (w 0x293c0a883f500a2 0x34039845f006a 0x27f419080070a96 0x1cfc3a98324801b) (w 0xc1188ff0806b 0x11242848007139a 0x169c27f4051864a 0x1144fe4073832e)))))) (q (q (q (q (q (w 0x27f4404869480fb 0x1f6190807d05fa 0x279c4aa839b12dd 0x29e27a80070143) (w 0x65c50b8cf30c4d 0x1fcc32284f107e2 0xa6c0c640ab8d2a 0x152c05587ff0796)) (q (w 0x13d401a83e9000e 0x14417f82fd0642 0x3e470e40ab80fa 0x2ac050403b8076) (w 0x27fc27a800707ae 0x1f402887450076 0x2ac05340bb87d2 0x1443a2803b13fe))) (q (q (w 0x298a01dc3e900fa 0xfa45bc82ff02e6 0xa4417482c1006a 0x39a43c284f500ae) (w 0x1f402882fd0642 0x29e05d803b07e2 0x2ae102845f028d 0x164c2f988770a8d)) (q (w 0x1994007867d0296 0x190414880a70156 0xec02b83f116f2 0x1c2a580bb0ffe) (w 0xc8427a803507d2 0xbfc3ac87450f0a 0x38ba01ac07d00a2 0xf5c1f88e690522)))) (q (q (q (w 0x1e1419084f500ae 0xd403e805105fa 0x9dc16183f08077 0xd403e805105fa) (w 0x29c14883f0814f 0x2844ff40a78642 0x1fc40fe902d0bce 0x29c1e583d5159a)) (q (w 0x14417e80350076 0xc8400384f500fa 0xee2428006806b 0xec4fe8ea11399) (w 0xfa400389ff0bf2 0x25542e480d48077 0x16240ca405193ce 0x14243ac83e915f2))) (q (q (w 0xec01a805080fb 0x12ec76b809e8077 0x12bc0cb802d1966 0x16434a849104e6) (w 0x1e24758402d8642 0x2a440078afd0296 0x110401681f5065e 0x14602282fd0312)) (q (w 0x1661908cb300e5 0x124c0ba895d095d 0x16442c48789072a 0x14402c86650296) (w 0x1104022818905fa 0xb401a86a3102a 0x1a403640518076 0xee003803b00a2))))) (q (q (q (q (w 0x26428e8c2312c9 0x146324854b00aa 0x152c0288365139d 0xbec50f4051800e) (w 0x52c2c2805100b3 0x27fc01a83e903de 0xb440983210a0a 0xbec06d406d8076)) (q (w 0x19842c2848b00a2 0x204c28289ff006a 0xec036814b005a 0x5c424a80bc805b) (w 0x22407e866301c2 0xa44027800f0d2a 0x136c1a3802704e6 0x11246598147143e))) (q (q (w 0x14417d847f0e86 0x52c2c2858d0b1e 0x14144ff803507d2 0x9e016803b0642) (w 0xd4022850900a1 0x142016c50513fe 0x3c40980711e06 0xb417e82ff0d2a)) (q (w 0x9c0f781f500b2 0xfa401d850513fe 0x2732013c0350642 0xee4fe802d80aa) (w 0x11400680070a12 0x1a022c027006a 0xbf434a88130076 0xe12027c321008a)))) (q (q (q (w 0x1342027c04f0b0a 0x26b2028c67d0b22 0x279c04280598542 0x1f44e682fb1402) (w 0x3402282ff00a2 0x1c01a804f004e 0x3a6c2ea803a801b 0xf2c1fc4027800e)) (q (w 0x24e201ac00d072e 0x279c04289551fd2 0x9c1b089ff06ba 0xd41c58cf3001a) (w 0xfc4f44035801a 0xfe05f80028077 0x2a4500805913cd 0x2554304817a808b))) (q (q (w 0xd740038a0113ce 0x9c006836113fe 0xd740504035806a 0x1c013836113fe) (w 0x1e1440a404f801a 0x3401a802706c2 0x16240a540518fba 0x1c02289cc80b3)) (q (w 0x13c028803b00b2 0xee00680270fba 0xd45b2802700ad 0x1fbc168824e808b) (w 0x4640a381c900b6 0xd447f489390162 0xd7404289ad0dba 0x13c1f583ef004e))))))) (q (q (q (q (q (q (w 0x26143ef82a70b92 0x27fc01a803b008a 0x2052022c00d06c2 0x341b08035004e) (w 0x341ae8955008a 0xd401d8b6513fa 0x2802013c02713ce 0xdcc0108a4308ba)) (q (w 0x341b089ff06ba 0x27f2006c9e7004e 0x9e013800d0a7a 0x1544e685d50019) (w 0x36003800d004e 0x1c4e6835712a9 0x34094812101fe 0x360388984800f))) (q (q (w 0x27da013c4570151 0xa4c73640358016 0x1804504403b9012 0x14540eb803b008b) (w 0x3eea027c0a9006a 0x146176898511f2 0x15e2e6815d12a1 0xd4027860b0999)) (q (w 0x202402b404f8152 0x326c00340578ee2 0x3ecc4b5406d8a2a 0x3ecc02b805080e3) (w 0x15e0038071027a 0x253c09e815d00a1 0x15a038c00712d2 0x1c47078e770b62)))) (q (q (q (w 0xee404803b07ae 0x201c1bc873f0c41 0x11401d40578016 0x1b405480350a2a) (w 0x1040194035809e 0xce40489a7129e 0x35c1fc83d1128d 0x1b401a803300ae)) (q (w 0x20240548457009e 0x1d7c48089508067 0x251c3bb90730e8a 0xd600589531292) (w 0x26b43bb80410691 0x279c013858f006a 0x182450489f6806b 0x1454005803b9402))) (q (q (w 0xd605480350066 0x1454005803b0151 0x1064f3803b8066 0xd603680351026) (w 0xd2019c0331401 0xd5a022c033133e 0x11400c89550216 0xec4f38813000e)) (q (w 0x84c1c6814e8033 0x23e45cd86c90b1e 0xb4c4fb8985000e 0x104409800b1692) (w 0x28f201dc019006a 0x3a6c07f83ab1072 0x254c022c0510046 0x10464d80330016))))) (q (q (q (q (w 0x145401a8019078e 0x1144b6404f800e 0x2c1e3804f0076 0x1c00c85a50a2a) (w 0x2a402080350066 0x39426e80bc8033 0x1dc13882e510be 0x1c37589f68067)) (q (w 0xa201ac0a90016 0x15fc005814f1c52 0x2a422b8035130a 0x90a014c01913b6) (w 0x53c0a5847301fe 0x2ff43c889e70b82 0x15fc00589f10ebe 0xa400c89db0eea))) (q (q (w 0xa674f89fe8033 0x6600c85f913b6 0x15fc0058473029d 0x182460c40358eea) (w 0x27dc4f38a010426 0x26144ed800b0152 0x3a843b8868f0052 0x27fc4078f910d92)) (q (w 0x10666787d08077 0xfca022cf05084d 0x13e3e7871105c2 0xe3c64c8207051d) (w 0x32ec02787d3073e 0x17c40228545024e 0x1c199867b0082 0x162401487850806)))) (q (q (q (w 0x1d2c3a3880f1dee 0xa64ff8ea10ee2 0x3bdc014803b1359 0x273401389ff101e) (w 0x644e640278032 0x148401a8bd48033 0x642c490b28053 0xa60148018806b)) (q (w 0xd449c80f112a9 0x642c4802702f2 0xa601489db0c12 0x6201ac1230ba9) (w 0x8bc60e403b80b2 0x25541bf8221135a 0x9c01489e7006a 0x6401d80ff000e))) (q (q (w 0xec3858cba804f 0x9c4c280190b12 0x1d842c48ae11402 0x17243e240198032) (w 0x98c4c2402786fe 0xee774800e8053 0x10d2022c3551b41 0x133c57d404f8af2)) (q (w 0x15e00d80e880a3 0x10ea02cc7a70f95 0xb5a036c9a50022 0x322038c0b7008e) (w 0x4b418540738ef6 0x1f63bc824480ef 0x371a042c34d11ad 0x15d41ad40998c76)))))) (q (q (q (q (q (w 0x2862bc8624813f 0x1062053c7a702bd 0x2401940a98ef6 0x2e00587968013) (w 0x199a019cb470325 0xf2c33640ab855e 0x2f63bc89b68177 0x130a064c5b503f5)) (q (w 0x1d9c02040cd8872 0x3460ef88888083 0xd9a041c6d10105 0x12344bf40d58172) (w 0x376079824081b7 0x261206fc2e11309 0x7c44c240e785c6 0x3ae16d898481d3))) (q (q (w 0x2612078c2e71309 0x1bbc4c240f38dc6 0x4663748984822b 0x2612090c2571309) (w 0x21c4c240818102 0x1ee03d8984810f 0x261203cc0791309 0x88c4c2406f80de)) (q (w 0x49e1138984824b 0x2612096c22d1309 0x7cc4c2412f8456 0x5660fc898482ab) (w 0x261203fc07f1309 0x9844c2415d8452 0x58e12f898482bf 0x8e20b7c2651309)))) (q (q (q (w 0x8ec10141718476 0x5d611d86f682e7 0x1c32044c23b0111 0x6a41d781b9076a) (w 0xbb436685f506c6 0x42aa0bcc21306a2 0x5ca0bdc37d0c36 0x5ce34d8697053a)) (q (w 0x6062be80870905 0x62638c90ef0fcd 0x213a0c6c4f708d1 0xc4473841939b66) (w 0x10142e087fb16de 0x67e3b5869c832b 0x69603d8943001d 0xa478f80e917e9))) (q (q (w 0x39c03c80e48373 0x1d4c05e40798122 0x2f681c8ef91f3e 0x7243a884e30ad9) (w 0x1dec0dec63f0912 0x75e0978adc8387 0x3820f1c0f101c9 0x2802026c0e5009a)) (q (w 0x26b440589db1156 0x43e087800e83d7 0x53a0f6c07b20f5 0x7c600781ef801a) (w 0x2272087c10f029d 0xd041a383ad0eae 0x7c20f9c781025e 0x7b42c281f1a0ee))))) (q (q (q (q (w 0x4032885683eb 0xd02000c881026a 0x19d402986bf059a 0x3a40b14135825e) (w 0x7e60ae834083ef 0xc120f6c1ed03e1 0x57477c416b82d6 0x15044ba88ac83e3)) (q (w 0x7ee48b86470a86 0x7220fec63d10b5 0x6e2100c56509c6 0x3ac10382770602) (w 0x4bc0b7802901be 0x4bc56d41b98232 0x137c85442039f32 0x81e09781a4840b))) (q (q (w 0x250c1a282c502e1 0x263c0b7420d8606 0x9da0b7c341068e 0xc7c1808341024a) (w 0x24400442139972 0x37c03d81f68013 0x1d6418189af001e 0x7c409787450eae)) (q (w 0x7453a409183ae 0xddc068401d803e 0x21ba00fca75183a 0x4641b540d186ee) (w 0x1d4c3ab825d0d7e 0x4bc13882750e46 0x1de404881d703e2 0x1df447a409187a2)))) (q (q (q (w 0xa60b7802883af 0x29446ea90ef0b01 0x1e643388c170fce 0x1bfc0f3868682df) (w 0x42c32a894e83ef 0x190c1af421781fe 0x85e4f18405042e 0x2cdc126805d1a95)) (q (w 0xdd436181010512 0x784819819d06f6 0x17617688e1010a 0x2d420f4c35303d1) (w 0x7841a9810b0b86 0x88e1a78b1e8443 0x40c2112c1d914e9 0x3e82102cc07040a))) (q (q (w 0xfea113c1e114e2 0x1d405d822701be 0x27c400380730c6a 0x13e2114c4571fe2) (w 0x103c06f902d0b62 0x89c067800704e2 0x39c2113c405000e 0xe844aa85c30216)) (q (w 0x3fc41148497044e 0x89e003845713e2 0x20c431a829f1475 0x3da114c8fd014e) (w 0x28ec3ea84b5071e 0x1d9c3d38481124a 0x1d9c03e82ac81ef 0x1cc05084968457)))))))) (q (q (q (q (q (q (q (w 0x2ec1eb8008845b 0x374c24b850d036e 0x13c2bc85030142 0x13c11640bb8c56) (w 0x43c2108496845b 0xf442c286390b76 0x6dc24b422f887a 0x2a424b41118222)) (q (w 0x19aa027c0a1009e 0xee436640a18b0a 0x27e44d889730153 0x55434c41b7940e) (w 0x3a11bc7650e12 0x139a006c00d00f6 0x29cc5c781f90d66 0x269203dc63f07c6))) (q (q (w 0x4a11cc9a30006 0x197211dc1050a66 0x3fc0c241ad835a 0xbc5b7853b06e6) (w 0x17b2017c5c107fa 0x6b4329418589de 0x2540578496835b 0x33a026c04d01c6)) (q (w 0x201406b83a101be 0xf44035872a815f 0x26b4067c54d1f2e 0x3d0430085fe81af) (w 0x1ec4b98009127a 0x3a406f875304ce 0x3c00682131576 0xf440f886392072)))) (q (q (q (w 0x1dec06b89eb1362 0x270406789a08013 0x8240af40098012 0x1bcc59680df00f7) (w 0x34a405383ad0796 0x1c1a7877b0f0a 0x42407c8216819f 0x33c300863b0e6e)) (q (w 0x15ec53a837303b2 0xd3c3bd89550216 0x1e9c40280071246 0x5c686896f015e) (w 0x421a004c9ff0012 0x18e4067c00f001a 0x42c09d40d783e2 0x26b406b895481f3))) (q (q (w 0x288a06bc00701f2 0x42621b81390436 0x224448e82190c29 0x40ec411899506ee) (w 0xb5c082810d1e5a 0x17040ca81851e92 0xd3c08482ed13ce 0xf5c0e14109800e)) (q (w 0x25bc1eb81bc8277 0x248c3bd854b0212 0x2400b89f701ae 0x35e405822c8013) (w 0x264e6804f0011 0x24491800313b5 0x125a004c231139a 0x1e9c47e807306b2))))) (q (q (q (q (w 0x3c41f8404f900a 0x42602a89da80e7 0x260c09782070051 0xea014c0f30cea) (w 0x111408c8181083a 0x125a01dc2bf025a 0x15f46f580991596 0x2662228119010e)) (q (w 0x57e1e8812f0681 0x53a0c2c009135a 0x37c0908b450aba 0x1af40938c0b07e2) (w 0x89a090c7790d7e 0x1f746c089ff00fa 0x6f63008736824f 0x3434053895512de))) (q (q (w 0x244ff8127015e 0x18d46d685fa815f 0x1d94053883500b2 0x166402807d00ea) (w 0x25ba03ac0af1379 0x1fbc13b81ad09fa 0x1cc1fa80df050a 0x4843918c0b07e2)) (q (w 0x37c0aa807a80fb 0x1f41d683cb165a 0x3cc03dc675069e 0x25542e0819513e2) (w 0x3fc203ec34f0f6a 0x255403e86c900f6 0x6141a787b50012 0x279c4de80750b82)))) (q (q (q (w 0x87a03ac0090132 0x1e142c989db176a 0x1d603a823113ce 0x42440580990175) (w 0x39203ac00900ea 0x8e203dc09301ce 0x1d4003407d9992 0x4b403791ac80eb)) (q (w 0x1d44e6406f88a2 0xf8403586c480eb 0x3d4273406b84e2 0x2660358abb1a7e) (w 0x13c05381bd12a9 0x34344b786eb13e2 0x1a44ed89f7002e 0x15f47b4404f80ea))) (q (q (w 0xf5c3bd813b0912 0xc40cc40a78c7e 0x13c40b98ed10972 0x1a5c04c869b1632) (w 0x1d4c3a28301005e 0x18e47cf813b0c62 0x115c0ba89ad07a2 0x276c3da89550f0a)) (q (w 0xd4c0ca89f10006 0x27dc369804f13fe 0x25ba017c01700ea 0x276c0178179014e) (w 0x5c4ff86d30006 0x279c03a804f13ee 0xbc08480d7005f 0xc61e880bc805f)))))) (q (q (q (q (q (w 0x13e1bb879d02f9 0x16dc40e85e31119 0x5c02c81268133 0x16601789ff13ce) (w 0x13c404d8b01032d 0xc041ce8235092e 0xaf477c863b0c6a 0xbc01886391f3e)) (q (w 0xd4c02c87b512aa 0x2cb204dc1a100ea 0x16dc04c8289076a 0x1c040278f490676) (w 0xd4c04d89ad05da 0x279c02c85c100ea 0xc631f80308137 0x22ec2ce82ab0861))) (q (q (w 0x3d241448b2d0bea 0x26b41768701009e 0x184c4de85b70062 0x1f7404d896f0c7e) (w 0x152c017807506a6 0xc64f380590b82 0xbc405809f0175 0xfc4ed402f8062)) (q (w 0xbe0038075005e 0x1cea018c0610499 0x273201fc2f50a32 0x674361402f805e) (w 0x2742027c35105da 0x302c4c640598466 0x1d4c180806b19e6 0x1ad4087406b9f3e)))) (q (q (q (w 0x22a4423801e80eb 0x7a04dc35305da 0xdcc111409f9b3a 0xeb42fa83f7047a) (w 0x29e1698b5d027a 0x118403381d10cb9 0x2ee1768362815f 0x14843bd85730acd)) (q (w 0x56413340bd805e 0x8aa03fc07f022a 0x3d2455340d7900a 0x369486740e78ba6) (w 0x8a402040f584d6 0x4262b9802e8083 0x102087c1231bad 0x14843d385f1100a))) (q (q (w 0x20435382f68083 0x7bc7a0893d022b 0x42402089eb1ade 0x18ac300802f0fba) (w 0x2f431d8635092e 0x8a433b80f68083 0x1dec2f8880501ae 0x21dc0b640d78a42)) (q (w 0x4262b990b281ef 0x4562b9811504a9 0xbc08a80210cad 0x10405e863f0c02) (w 0x15cc0f7810913ce 0x8605e862b005e 0x14842b981291d4d 0x335406b4041888e))))) (q (q (q (q (w 0x18d424b802f13fe 0x27ca06bc0bd0c76 0x3dc2a0837310f6 0x27c2084c123021e) (w 0x3dc2a0837310f6 0x15cc091810f01ef 0x385c14285b112aa 0x1804017865b0cae)) (q (w 0x2f431d8635092e 0x8436e835308ae 0x3dc7cd40d781ae 0x18ec29085f30246) (w 0xd4c22b80bd0c6a 0xbc2b980210dba 0x3de0e5896e8043 0x35c07b802112a9))) (q (q (w 0xbc02080bd0c7e 0x2f431d8635092e 0x15cc08484968043 0x18ac01089e68083) (w 0x58a010c017017a 0x2f63a2800d1b9e 0x7040df80ef02c1 0x1cc5d683ad0146)) (q (w 0xa14432808101e2 0x25ec0c3865b091e 0x2c9c4b786110c5e 0x27344ff8a010742) (w 0x165424a86490042 0x397c14240a382ee 0x17040a0896f0cba 0x1ecc40a89cd1402)))) (q (q (q (w 0x192401087850146 0x35e0ea89d28147 0x115410d88a71359 0x180422c80390d5e) (w 0x24b429d82d71f96 0x170c08588190cba 0x273450089f712aa 0x3be0108527092a)) (q (w 0x1a6a07bc12f194d 0x19d43b289ad044a 0xff44f8802901e6 0x3e44ff853b1ce2) (w 0x27344aa85c30216 0x28e05180ef0efe 0x34234842d0cdd 0x6440e240ef80b6))) (q (q (w 0x35405c850f0792 0x340a3811f001e 0x139436340b9858e 0x2bbc56d87570ada) (w 0x356225877f025e 0x192432e85b10171 0x2804308896f0c02 0x1ec52740b98042)) (q (w 0x13b4142808110b6 0x1804308896f0172 0x5aa03dc0211402 0x3c05cc5290226) (w 0x2d40498277011e 0x3c402680e301ca 0x196c27682850102 0x101c061407b80f6))))))) (q (q (q (q (q (q (w 0x10fc53a8c9d06be 0x3a047c65d0476 0xa1403780b31752 0x144c294808f09da) (w 0x1804308896f0ada 0x236443c848f0a96 0x34240c388dd11a2 0x1a7c26080211402)) (q (w 0x3544d6844b0efe 0x3c05c827680df 0x39423b80b50126 0x3c41d0804d01c6) (w 0x13b414289ff0102 0x195c32d833d0b62 0x1ec06a89ad00de 0x844e68a011a12))) (q (q (w 0x84500404d8982 0x2cc07880e280df 0x13b4142896f0102 0x25542e1865d0592) (w 0x125c026806f139a 0x7e2026c9bd0146 0x1a9401f407b879e 0x1140a187a11f7e)) (q (w 0x32743548283070e 0x26b41a782ed14ea 0x51c580803900f6 0x8450081770a96) (w 0x26b201cc8b112de 0x101404789f10052 0x27dc21f877f0a5e 0x8ec163800d0072)))) (q (q (q (w 0x152c32e85b10b82 0x18342478db30c02 0x214c308896f1a12 0x28046da88d110ea) (w 0x78a01cc4990042 0x13b41428081012a 0x196a01cc039007f 0x1344e68039007e)) (q (w 0x326475c4039937a 0x39407180970162 0xa144b7808101e2 0x197416489ff09da) (w 0x27344aa85c301f2 0xe601c804d00de 0xfe53a826f1939 0x51a022c455114d))) (q (q (w 0x1360408e5515fe 0x7e41a28303019d 0x13449b408f8f06 0x3ea026c12f02ba) (w 0x25607f8113023e 0x13457789430179 0x37c1ce8c171a66 0x1e140e68bf504f2)) (q (w 0x16fc2d985b10c92 0x1fa43d087eb0f4a 0x25bc326808f075a 0x32026c039135a) (w 0x51c0cd80a382ca 0x26b41e7808e8167 0xfa026c06f009a 0x24e415c80811dea))))) (q (q (q (q (w 0x46ec4b781cd1a3a 0x23e0bb85c10c9a 0xfc1db82b90fd5 0xe8405980ff016b) (w 0x1348dd808f13fe 0x19342e085b102ee 0x51a026c03900de 0x1d342b6408f81de)) (q (w 0x14a40b2842d01fa 0x51c02d800d08d2 0x193c308808f12c2 0x2040a340b38c02) (w 0x2f632982850173 0x1bc49680950166 0x51c05181c68167 0x184403883ad12de))) (q (q (w 0x2541a7854b0c02 0x25405980bd125a 0x5a2038c06f125a 0x16bc1ff84050a62) (w 0x4e1768f2d0026 0xfc67c80472031 0x2561a781410772 0x5c01c804d00e1)) (q (w 0x14ec00e881a809b 0x11c75e80b710a2 0x1c62db82ed069e 0x19342e091bb0169) (w 0x13602689cc8147 0xd041f881251931 0x281c49f83c501e2 0x26cc07c81cb039e)))) (q (q (q (w 0x1152059c02112b6 0x3dc1e7893710b6 0x11a402f803d0d5e 0xb5c28988a7085a) (w 0x3fc26c8fcb0a6e 0x1834300896f011e 0x193432789ad0c22 0xf602680390166)) (q (w 0x24cc289885b0089 0x2cf407b83cf00f6 0xf44a48963039e 0x2cc3008611135a) (w 0x2aca01ec039009a 0x14dc0988a1b0606 0x51c07280ff0056 0x95407887830102))) (q (q (w 0x405a015c65309da 0x1e40c783f11932 0x494007827701be 0x1ec1a083030602) (w 0xac27683cf0596 0xf44d681450ca6 0xae01c804d0166 0x24fc1b983ad00e5)) (q (w 0x72c0e7857b00e2 0x842a5895b01ae 0x2eac235403d869e 0x194405180ff0a66) (w 0xac01e80ad0306 0x2162022c039009a 0x14ec1bd805f87fe 0x25540858b3d0af6)))))) (q (q (q (q (q (w 0x1844306834f0a96 0xac01e8045137a 0x2552022c039009a 0xac01e80450936) (w 0xae4e68039009a 0x1e0c49180291fe1 0x424a014c02b135a 0x34741dc871520be)) (q (w 0x59c06540398c22 0x3c4075805304ee 0xe8411b8eb9149e 0x31ec038403d8cea) (w 0x27fc40a85c11486 0x19d401c896f007a 0x1e144918ff10efe 0x1b2432480210a96))) (q (q (w 0xa4015806f069e 0xff40ec83be8073 0x1ed429d8a7513fe 0x255433a85c30216) (w 0xd3c36489231fe2 0x273401580290072 0x24c64781708053 0x287c1a383cd07da)) (q (w 0x2b7a015c7570c62 0x2cac6eb81d901fe 0x5cc1fe84250bee 0x20f472a802b0eca) (w 0x2112015c7830742 0xff40b9869b023e 0x1d9401589390ce6 0x24e4505896e8073)))) (q (q (q (w 0xe43ab802b0596 0xa40ba8353135a 0x27fc4de806f0f0a 0x26b48d4896e8057) (w 0x170452183730282 0xf63d988150073 0x19243c2806f0056 0x1bac4f8402b8042)) (q (w 0xa401589bd13ee 0xffc0c48aa68057 0x3f2c398851706ea 0x2cf449681e90a76) (w 0x27dc2e1810b146a 0x26f4500835312aa 0xae01080290056 0x2bec12882a90499))) (q (q (w 0x1fac49681d900b6 0x16c46d682a5106e 0x266c1728093075a 0x54c3d282790e12) (w 0x3d0449c83a1057a 0x1a7c1a986110c5e 0x24e41fe8672808b 0xe841e781b50b52)) (q (w 0x116014804512de 0x11440a803913fd 0x19240108785135a 0xe64de806f0056) (w 0x341448d828b0d01 0x101416e8d7b0d16 0xd4c4f8819503c2 0x26f401c806f0052))))) (q (q (q (q (w 0x19243c2803c8073 0x1a7438482bc807b 0x1d941fe81d90cea 0x27fc29d8b5113e2) (w 0xf42e182210216 0x8450089ad12aa 0xe4015802906a6 0xe60f087fa8057)) (q (w 0x3041ef84b31235 0xf62d985c1080a 0x25429984ef0995 0x170468e862f007e) (w 0x338c0b440458b7e 0xec46c686cd008e 0xbb401f80a30f42 0x16fc2d985c10e02))) (q (q (w 0x722026c3531136 0x2c46eb84970c7a 0xe84038cb270496 0x19cc4ff896f1272) (w 0x3fc05b8533075a 0x17042d8854b009a 0xd4c0bb889b008a 0xd4c2a5806f007a)) (q (w 0xc203cc02b0052 0x3c4c0ed88270422 0xc62df85b31e4e 0x74403085a110d5) (w 0xc42778ddb08d6 0x41405b85330ce6 0x1c0401e8045009a 0x252018c3531136)))) (q (q (q (w 0x24b431781ad09e6 0xb5c1088fbe807b 0xfe1a98c9d007e 0x1f8c3f08013091d) (w 0x4e49686530c0a 0x11603881fd1b59 0xa1449c8a0f0025 0x3fc05b83ad008a)) (q (w 0x16dc4ff83a1007e 0x226c01e896f125a 0x152c1a9817700de 0x9f402485f48027) (w 0x56c0ee84110132 0x16dc38080131486 0x1e4037889b0072 0x4e4de802b0052))) (q (q (w 0x152c06b85c30061 0x4c014802b0042 0xe6164803c8063 0x28d459e805f0a75) (w 0x255449683530216 0xc4500889b0072 0xa401580210a96 0x249a009c9bd0026)) (q (w 0x77c6d288c90826 0x129c49890b7121a 0x9ac17790cf06ee 0xae2da85c50f32) (w 0x59443880330331 0x1e0c09a40318236 0xddc708403381e6 0x52c08b800c8073))))))))) (q (q (q (q (q (q (q (q (w 0x37c5a5403d829e 0x3201fcb4901d6 0x1160a7814b0226 0x12609c81331039) (w 0x13610780ab049d 0x166a00cc01913f9 0xf340758be900fe 0x46433a898100a6)) (q (w 0x302a029c781025e 0x306202fd1a9189a 0xadc58f40618daa 0x22a038c2ed062a) (w 0x4c4e640798c96 0x6c44fc407b8032 0x20611989de80ff 0xb7c46e8cc108cd))) (q (q (w 0x202c1eb8e928117 0x28440288e72811f 0x6ac50840518366 0x4c4f040938352) (w 0x6401789d313da 0x269401089b2812b 0x281c01089de8147 0x6400989ca8157)) (q (w 0x1c7430285ea815b 0x1e644008d8d109e 0x3504021824e8163 0x435c19b40438f32) (w 0x844f640b39a6a 0x1b44d840b593aa 0xeec200819280db 0x13dc3cc818d08d6)))) (q (q (q (w 0x32741418a74816f 0x11c02b40bd8032 0xbb41d889310672 0x2652060c019069e) (w 0x56c00c40c38e2e 0x1e0c1818a1e8197 0x35e33881f6819f 0x3341a780830bd5)) (q (w 0x1b4427d84330532 0x133c50440838032 0x1cbc398828d1f86 0x3d2419881e501da) (w 0x43b405e8223026e 0x1b4421982ed069e 0x118a071c37d0032 0x39627985c52022))) (q (q (w 0x3ae3cc841b1649 0xbb407185550661 0x19c05b40e38866 0x21a448880b103a2) (w 0x226c512888b1122 0xd4c0f089311e7a 0x178a05bc0190dba 0x6436e83530056)) (q (w 0x19c04981d08057 0xeec47188690aae 0xac3868afb1116 0x168c79e86091eda) (w 0x24e00c86dd0006 0xc2d1802b1121 0x2a9a076c0190dba 0x121c07a8067009a))))) (q (q (q (q (w 0x6436e829906a6 0x784498816e809b 0xa6446c80ed009a 0xc1a984fb019a) (w 0x13621980190dba 0x3ea400a87ab0685 0x232c21980190006 0x182c05740ed9126)) (q (w 0x118c234865306fe 0x3b427985c501ca 0x6436e889110da 0x85460c40af8866) (w 0x17142e4807900ae 0xd4c06885e31262 0x10cc00c86dd0006 0x3ac033848680f3))) (q (q (w 0xa6402680d702f6 0xc1a984fb019a 0x13621980190dba 0x271a040c08113a9) (w 0x8cc4f6405980b2 0x20605580810042 0x3364fa802113ad 0x253206bc06f13b5)) (q (w 0xe92076c95b0042 0x19fc79f40ef8b8a 0x3de0d389fe81e7 0x81c0a740fb93ce) (w 0x180485a40fd9e12 0x25bc07e89ad1426 0x35c0d389ff0e3e 0x27dc4ed85790032)))) (q (q (q (w 0x15e40f640fd93ce 0x1144074800e820b 0x3406f800b02c6 0x250c15e87570ac2) (w 0x80c06a8aef0682 0x2e00c8021025e 0x273406ac1f513cd 0x6407e89e700aa)) (q (w 0xc4c02b831480ab 0x15cc290897680af 0x35e06b80188213 0x6406b801113fd) (w 0x212444080048217 0xd3c09f8056800b 0x2392087c2ed0032 0xc54189801b0096))) (q (q (w 0x44e00c834f05da 0x413c1e185c50bc5 0x17d415881130c16 0x1445c810f0a92) (w 0xd3c18983150036 0x15400c839905da 0x13dc031846a800b 0x28e447685f480c7)) (q (w 0x45600c834f027a 0x3415381650695 0xf5c0a380b300e6 0xd3c2cc896f027e) (w 0x28041b9801905da 0x12c08a40738246 0x154176834f0c16 0x1cc4aa404b8032)))))) (q (q (q (q (q (w 0xdf402a83990096 0x35c00c800506ee 0x16085869f0a5a 0x2802025c08704fd) (w 0x152c00289ad0122 0x2784019800a80e7 0x1403980a302be 0xdcc42540058032)) (q (w 0xe645088113075a 0x18243ee86490f0a 0x14b44ff800b8032 0x4434f8055000a) (w 0x7cc4d640338032 0x1a7c02a80050c12 0x15cc01e40058066 0xcc00289da8067))) (q (q (w 0x1f5c022895a800b 0x164c01789d313c2 0x15432480190f0a 0x2d02039c0050d3e) (w 0x3db400591bb023a 0x56c3d980550c12 0x641a787990722 0x154095800a8123)) (q (w 0xd3c002802f0d3e 0x259a051c7b30032 0x20540518309007e 0xbc3c287b3144a) (w 0x15432482ed069e 0x1cc00c80050d3e 0x27fc24289da807f 0xfe1188019007e)))) (q (q (q (w 0x4642228db102a1 0xa42be803b010e 0x1434f8055007e 0x14c0dc403f8032) (w 0x140178a0080a7 0x19e40ee40738032 0x7cc4d1807d1342 0x1cc3048019007e)) (q (w 0x144ff869f00aa 0x28e00289cc80fb 0x1a6051806900f9 0x64002802f00a5) (w 0x5fc50a402f810e 0x14e3048141043e 0x10ec4d18b8313fe 0x1a7c02a8069005e))) (q (q (w 0x276c039803f000a 0x13843fe853a805f 0x268c0c083fd160a 0x46410184451b92) (w 0xa42be803b010e 0x154002803f005e 0xaea002c0190d3e 0x2a4c3c682b9089e)) (q (w 0x64176834f0432 0xee00289f6805f 0x3c400e828508c5 0xe42cc83f10046) (w 0x64176834f06e6 0x43c1b48070807f 0x6436890ed069e 0xfc1eb8c2e80d3))))) (q (q (q (q (w 0xbb41a7832d0b32 0x182c478403f8032 0x1c401f8a0080e3 0x10cc01780e300d2) (w 0x14b401d834f0da2 0xbe4de80190732 0x171a01fc37301a5 0x40ec49e88f3209e)) (q (w 0x6c08080b9103a 0xc5458f806901fe 0x43b4176834f007e 0x1c44b983d70032) (w 0x52039ca070866 0x24f446581cf117e 0x40405c8827202e 0x2c7c034801b03ce))) (q (q (w 0x1cc05e80ff007e 0x10cc038897307ae 0x251450389c121da 0x14b4002803b005e) (w 0x35400c8011069e 0x564d6804b13b6 0x99c3798423006d 0x18c43a280df01d2)) (q (w 0x340078f9f0426 0x7c431c83d11976 0x280400280190f0a 0x229200ac04b002a) (w 0xa640d1887f09f6 0x26846ea84330e2e 0x182400589ab133a 0x14b406a80050032)))) (q (q (q (w 0x6e00c8011002a 0x270406a860912bd 0x6c4a2807f00da 0x640088015000a) (w 0x393c00b401b8462 0x279c00c803b005f 0x27fc00d801503ea 0x564ed80190022)) (q (w 0x1400a80091401 0x2444d540098032 0xa00dc009000a 0x1ecc00585150d42) (w 0x1a82005c6090032 0x2c4d182390a2a 0x5400c86090036 0xb44f3400b8012))) (q (q (w 0x5400c800b0037 0x2c2fc89cc8017 0x1b4406c400b802a 0x272c0298b82805b) (w 0xcb400a800500aa 0x2a01bc0090016 0xdc0048019005e 0x6e00a80190036)) (q (w 0x17e402c802d002d 0x2c004801b00fe 0x276c00c8005002a 0x2e40a805e8013) (w 0xa200ac6d1002d 0x8c400c80090066 0xb603780188037 0xbe4a781a712b1))))))) (q (q (q (q (q (q (w 0x22019c1a713cd 0x15e44f3403781f6 0x1284086853a8077 0x1784024851f0b96) (w 0x1cec79983770072 0x187c30b86a50266 0x39cc5968339008e 0xf642a583b91426)) (q (w 0x32c3cc834f05da 0x4c201fc0190012 0x53c27180251776 0x19a40a5803d0c5a) (w 0x240028941129e 0x2ed475d4025808a 0xfc01d8019004a 0x152c07e8231006e))) (q (q (w 0x3f400c80150012 0x3b200ac0090a96 0x41402289d30f6a 0x5404080b50af2) (w 0x842a5834f0036 0x564d680190012 0x389400682050349 0x540028ffd029e)) (q (w 0xa44f340058012 0x142bc85730afa 0x55a002c0090032 0x4cc13687a106ea) (w 0xee419d8339009e 0x64002835305da 0x269c05489688013 0x1400c80b513ca)))) (q (q (q (w 0x560048952801b 0x2b40098cf70d99 0x6e11880050032 0x125c59d84991f51) (w 0x224c31e863701de 0x42fc1d683b10402 0x2ec11886cd0d9e 0x1444d801906a6)) (q (w 0x19cc0e840258f32 0x24445e680b107fa 0x2244445873d10da 0x26ec2eb802b132e) (w 0x2ec1188f3d004a 0x1444d801906a6 0xa6290852d0342 0x14fc7d485b11675))) (q (q (w 0x278c43b84990ed6 0x18b431e86371a46 0x1b3c1d683b10402 0xd4c05d82310d9a) (w 0x1484002889b0032 0x126406140298052 0x18b46918dd5138e 0xec410088930c02)) (q (w 0x8c436686cf075a 0x226c00c83530176 0x2e34366402b800a 0x544b64037800a) (w 0x3400d8eb5006e 0x842a581b7034e 0x1352006c019000a 0x125c03d85f1083e))))) (q (q (q (q (w 0x69c31e863713ce 0x27c44ff82010eca 0x8c436686cf075a 0x27dc00c800506a6) (w 0xdc4fb400d801a 0x94014802a802b 0x36006801513ee 0x279c00ac23100f5)) (q (w 0x280400685730af2 0x364d680190042 0x3a6408481fb0291 0x14844978cbb0efe) (w 0x6401082310ae6 0x96324801b801a 0x21402e916b0991 0x1d9c3b589c113e6))) (q (q (w 0x180402d8ea72376 0x3a640848149092e 0x8c444d8025107e 0x1dfc00c800506a6) (w 0x34290892f1976 0x62c5bd40298ae6 0x20c42258d390bde 0x3ad43b385430b62)) (q (w 0x842a580290156 0x14844978cbb0032 0x222014c573001a 0x1dc2f9800f0062) (w 0x254405b8d2e8057 0x212018c0051e7a 0x3b4066803786fe 0x3a9c3b5802b0062)))) (q (q (q (w 0x3a6472b8149092e 0xa405d8025107e 0x141a982310a96 0x32ec3bf869f0032) (w 0x15cc0068521125e 0x224020802e804b 0x25cc51585e50012 0x188c0d384970292)) (q (w 0x8c474c81090036 0x32ec3bf800506a6 0x15cc0068521125e 0x942a580190102) (w 0x42430080c68013 0x260168009001a 0x1dac4f5803713c5 0xac753894f0ece))) (q (q (w 0x29fc74c8149092e 0x32ec0128009107e 0x8c42b98521125e 0x26006877f000a) (w 0x27fc0198015802a 0x187c02488388037 0xee450985490132 0x25bc500833b1136)) (q (w 0x1c041a980bb05da 0x6c4e68019000a 0x2600c80210012 0x3438f801513cd) (w 0x532004c9ad0012 0x191c65d88cd12ea 0x1a447848e99122e 0x1ec3c185730a42)))))) (q (q (q (q (q (w 0x8c400c80210c92 0x3dc006c9e70012 0x8c42b9807a802b 0xf3c165830300ea) (w 0x29fc4f38009002a 0x1e0c00a83cf2072 0x25c07040158012 0x112c1728bd7092e)) (q (w 0x301c10680cf1286 0x3c24044800f2006 0x15e442e86b5029e 0x1e0c1188005001a) (w 0x2c4a5400d8012 0x843c2801315e6 0x2543cc80190f66 0xb2c18180750ae6))) (q (q (w 0x341e7903914fe 0x152c11880090f06 0x2c4a7400f802a 0x15cc00789c701f2) (w 0x40e41818a7f00ea 0x1ecc00683cf0596 0x1e140048783002a 0x8c459080190042)) (q (w 0x27fa004c019000a 0x2e00c80090546 0xbc42048389108d 0x42dc48d831b0e72) (w 0x64002835303c2 0x3e00489da801b 0x141a980c101a1 0x11c02b40138032)))) (q (q (q (w 0x6400283530a92 0xeec19e401585da 0x363c19a82470aae 0x225c446801f103a) (w 0x3cf404e86090026 0xbb445480bb1136 0x6e00c800506a6 0x352c55381cd0565)) (q (w 0x1cc400f8d9d138a 0x91c2a988970512 0xf6c30583b50bea 0xd4c05d8a39027a) (w 0x352a010c019000a 0x7c00e8d9d00c6 0xe42cc81370046 0xd4c05d82ed06ee))) (q (q (w 0x3d2011c019000a 0x22ec30385e30b8a 0x43c00a8113048e 0x141a980bb0046) (w 0x56010801b0032 0x200420b80c9091d 0x219c127806703a2 0x77c41388170556)) (q (w 0x82c0ce8fd9165a 0xd4c17688a9002a 0x560108019000a 0x784042819d0045) (w 0xbb400c800506a6 0x3942a786528047 0x243c2fa8703093e 0x41c2f188270512))))) (q (q (q (q (w 0x17241bf80270202 0x5c01180151d76 0xd4c17688a90176 0x8400d8019000a) (w 0x352a00ac52d001e 0x36742c3846b043a 0x26c28d801d00ca 0x236c052873b003e)) (q (w 0xbb4009888d1126 0x2ec04187991136 0x4e00c800506a6 0x16f42e885870115) (w 0x4040838a43109a 0x4c75d837f01fe 0x10bc06240138032 0x24c406d86fd01ce))) (q (q (w 0x784042805d01ba 0x14b400b80830026 0x279c2c280bb05da 0x141a9889b002a) (w 0x330a009c019001e 0x223409e8897013e 0x2ec51c83b507b6 0x6e00c800506a6)) (q (w 0x12ac500811113ed 0x7ac053801b0c02 0x4c00a89e70b0a 0x20ac51c83ad0342) (w 0xd4c005800f027a 0x5c0048019000a 0x176413d80a08037 0x18cc047880b0bca)))) (q (q (q (w 0x16144b78a0114d6 0x4c00a89e70036 0x16d40d740138016 0x24c07582811e7e) (w 0x1e640028353009a 0x411200ac0190b46 0x223438e83630e72 0xbcc02680011226)) (q (w 0xd4c50883b31baa 0x2ba000c019000a 0xad403c873906c6 0x4c4d6401b80c2) (w 0x4c046800e8027 0x3d0449c40138032 0x5200ec00f0c16 0xcb43cc8609138a))) (q (q (w 0x27da00ac00f0026 0x11a41fe8c5f0b52 0xa141e2867300ce 0x4c19680091272) (w 0x5c00e8015000a 0x264f3800b0206 0x311c504801b215d 0x64007800506a6)) (q (w 0x4c1e881528037 0x7c1ce88c0803f 0x6c50089f707a2 0x6e33c8013002a) (w 0x1804304806b1401 0x2c00480170036 0x264f3800f0026 0x25bc033823f194d)))))))) (q (q (q (q (w 0x5c00e89f11272 0x1400c83530026 0x92410481d68037 0x34cc1698cf305ca) (w 0x28040f0800d06e6 0x5c005801513e2 0xc00987850036 0x3c00489e70022)) (q (w 0x2554002801906a6 0x1aba004c955006a 0x3c21980af041e 0x10ac0e9400d800a) (w 0x19d41e8819f0846 0x27dc4f889391402 0x3fa479e8013001a 0x3cc1bf8693002e))) (q (q (w 0x1bec0ff80ff0bc6 0xd4c579872f004e 0x279c2e481bb03b2 0x6400480050016) (w 0xcb430e8000801b 0x142000c00f0026 0x161c2de85d101ea 0x290c000817b0086)) (q (w 0x53c500805b009a 0x2c1bf8241045e 0x141a98013065a 0x5c00685850012) (w 0xc4e6800f0032 0x6405f800f0032 0x7000a 0x0)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h56 h58 h59 h64 h75 h76 h80 h92 h96 h120 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3291,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z929,(R (R Z4164 u56 56) u120 120),Z929,Z929⟩,Z1724,Z2382⟩,⟨⟨(R u76 Z184 76),Z3501,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1080 21),Z1867,Z2553⟩,⟨⟨Z465,Z3767,Z465,Z465⟩,(R u121 Z1274 121),Z2044,(R (R Z2774 u53 53) u56 56)⟩,⟨⟨Z683,Z4026,Z683,Z683⟩,Z1520,Z2260,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3323,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z962 u17 17),Z1756,Z2406⟩,⟨⟨(R Z298 u69 69),Z3553,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1111 85),(R u37 Z1910 37),Z2600⟩,⟨⟨(R u76 Z497 76),Z3868,(R u76 Z497 76),(R u76 Z497 76)⟩,(R Z1335 u92 92),(R u121 Z2093 121),Z2849⟩,⟨⟨Z724,Z4053,Z724,Z724⟩,(R u96 Z1542 96),(R u37 Z2296 37),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3385,(R u1 Z99 1),(R u1 Z99 1)⟩,Z993,Z1796,Z2428⟩,⟨⟨Z354,Z3613,Z354,Z354⟩,(R u85 Z1158 85),Z1958,Z2643⟩,⟨⟨(R Z533 u12 12),Z3940,(R Z533 u12 12),(R Z533 u12 12)⟩,(R (R Z1388 u75 75) u92 92),Z2165,(R u121 Z2932 121)⟩,⟨⟨(R Z749 u143 143),Z4112,(R Z749 u143 143),(R Z749 u143 143)⟩,(R Z1576 u32 32),Z2341,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z151,Z3446,Z151,Z151⟩,(R Z1037 u92 92),Z1831,Z2473⟩,⟨⟨(R Z403 u80 80),Z3668,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u96 Z1219 96),(R u101 Z1996 101),Z2676⟩,⟨⟨(R Z643 u5 5),Z3965,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1462 21),Z2204,(R u121 Z2975 121)⟩,⟨⟨Z898,Z4132,Z898,Z898⟩,Z1597,Z2362,Z3227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z3297 96),(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,Z1728,Z2388⟩,⟨⟨Z190,Z3517,Z190,Z190⟩,(R u21 Z1084 21),(R u37 Z1873 37),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z477,Z3810,Z477,Z477⟩,Z1288,Z2052,Z2797⟩,⟨⟨Z689,Z4033,Z689,Z689⟩,(R Z1526 u32 32),(R u76 Z2265 76),Z3095⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,(R u65 Z65 65),(R u65 Z65 65)⟩,Z970,(R Z1762 u97 97),Z2413⟩,⟨⟨(R Z326 u5 5),Z3598,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1130 21),(R u37 Z1914 37),Z2613⟩,⟨⟨(R u76 Z501 76),Z3896,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1339,(R u121 Z2106 121),(R (R Z2854 u117 117) u120 120)⟩,⟨⟨Z730,Z4057,Z730,Z730⟩,Z1546,(R u101 Z2317 101),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3415,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1011 u148 148),Z1801,Z2435⟩,⟨⟨Z370,Z3639,Z370,Z370⟩,(R u85 Z1168 85),(R u37 Z1969 37),Z2647⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u80 80),Z3949,(R (R u76 (R Z613 u75 75) 76) u80 80),(R (R u76 (R Z613 u75 75) 76) u80 80)⟩,(R (R Z1392 u75 75) u92 92),Z2169,(R u121 Z2936 121)⟩,⟨⟨(R (R Z775 u75 75) u80 80),Z4116,(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,(R u96 Z1582 96),Z2345,Z3198⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3470,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1044 21),(R (R Z1843 u44 44) u164 164),(R Z2485 u80 80)⟩,⟨⟨(R u1 Z408 1),Z3691,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1231 u120 120),(R u101 Z2000 101),Z2683⟩,⟨⟨Z648,Z3972,Z648,Z648⟩,(R u85 Z1481 85),(R Z2220 u75 75),(R u121 Z2979 121)⟩,⟨⟨Z903,Z4138,Z903,Z903⟩,(R u96 Z1634 96),Z2368,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u96 Z3306 96),Z35,Z35⟩,Z944,(R Z1735 u33 33),Z2392⟩,⟨⟨Z285,Z3524,Z285,Z285⟩,(R u85 Z1103 85),(R u101 Z1889 101),Z2580⟩,⟨⟨(R Z481 u12 12),Z3820,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1305,(R Z2063 u120 120),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z702,Z4040,Z702,Z702⟩,Z1532,(R u76 Z2269 76),(R Z3102 u92 92)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3359,(R u65 Z69 65),(R u65 Z69 65)⟩,Z980,Z1772,Z2417⟩,⟨⟨Z334,Z3603,Z334,Z334⟩,(R u21 Z1140 21),(R u101 Z1935 101),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z510,Z3902,Z510,Z510⟩,Z1353,Z2126,(R u57 Z2924 57)⟩,⟨⟨Z736,Z4063,Z736,Z736⟩,Z1566,Z2329,(R Z3155 u117 117)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3424,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1015 u148 148),Z1811,Z2450⟩,⟨⟨(R Z375 u136 136),Z3645,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1180,(R u37 Z1973 37),Z2655⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z3953,(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,Z1403,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨⟨(R (R Z798 u12 12) u32 32),Z4122,(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,(R u96 Z1586 96),Z2349,Z3205⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3488,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1060 85),Z1853,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z420 1),Z3745,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1245 57),Z2020,Z2693⟩,⟨⟨(R Z668 u69 69),Z3978,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1496,Z2252,(R u121 Z3026 121)⟩,⟨⟨Z921,(R (R Z4144 u56 56) u120 120),Z921,Z921⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2372,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3318,(R u1 Z42 1),(R u1 Z42 1)⟩,Z954,Z1752,Z2399⟩,⟨⟨Z291,Z3547,Z291,Z291⟩,(R u85 Z1107 85),Z1905,Z2589⟩,⟨⟨Z491,Z3825,Z491,Z491⟩,(R (R Z1313 u58 58) u154 154),(R u57 Z2074 57),Z2824⟩,⟨⟨(R Z719 u80 80),(R (R Z4046 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u96 Z1538 96),(R u37 Z2284 37),(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z88,Z3378,Z88,Z88⟩,(R Z985 u81 81),Z1782,Z2424⟩,⟨⟨Z344,Z3609,Z344,Z344⟩,(R u21 Z1144 21),(R u101 Z1939 101),Z2632⟩,⟨⟨Z529,(R (R Z3914 u56 56) u120 120),Z529,Z529⟩,(R (R Z1364 u59 59) u155 155),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨Z743,Z4106,Z743,Z743⟩,Z1572,Z2335,Z3168⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3430,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1027,Z1819,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z391,Z3661,Z391,Z391⟩,(R (R Z1206 u32 32) u56 56),(R u101 Z1986 101),Z2662⟩,⟨⟨Z634,Z3959,Z634,Z634⟩,(R u21 Z1455 21),Z2197,(R u121 Z2944 121)⟩,⟨⟨Z883,Z4126,Z883,Z883⟩,Z1591,Z2356,Z3209⟩⟩,⟨⟨⟨Z179,Z3495,Z179,Z179⟩,Z1076,Z1860,Z2541⟩,⟨⟨(R u65 Z449 65),Z3754,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1256 u17 17),(R Z2032 u56 56),(R Z2699 u120 120)⟩,⟨⟨Z672,Z4018,Z672,Z672⟩,Z1510,(R u76 Z2256 76),(R u121 Z3036 121)⟩,⟨⟨Z925,Z4152,Z925,Z925⟩,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2376,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3293,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z930 u81 81),Z4165,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1725,Z2383⟩,⟨⟨(R u76 Z185 76),Z3503,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u21 Z1081 21),Z1868,Z2560⟩,⟨⟨Z466,Z3769,Z466,Z466⟩,(R u121 Z1277 121),Z2046,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z684,Z4027,Z684,Z684⟩,(R Z1521 u32 32),Z2261,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3325,(R u65 Z62 65),(R u65 Z62 65)⟩,Z967,Z1758,Z2409⟩,⟨⟨Z300,Z3559,Z300,Z300⟩,(R u85 Z1112 85),(R u37 Z1911 37),Z2606⟩,⟨⟨(R u76 Z498 76),Z3870,(R u76 Z498 76),(R u76 Z498 76)⟩,(R Z1336 u92 92),(R u121 Z2096 121),Z2850⟩,⟨⟨Z725,Z4054,Z725,Z725⟩,Z1543,(R Z2299 u173 173),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3388,(R u1 Z100 1),(R u1 Z100 1)⟩,Z995,Z1797,Z2429⟩,⟨⟨Z359,Z3632,Z359,Z359⟩,(R u85 Z1159 85),(R u37 Z1959 37),Z2644⟩,⟨⟨(R Z534 u12 12),Z3943,(R Z534 u12 12),(R Z534 u12 12)⟩,(R Z1389 u92 92),Z2166,(R u121 Z2933 121)⟩,⟨⟨(R (R Z771 u75 75) u80 80),Z4113,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,(R Z1577 u32 32),Z2342,(R (R Z3183 u58 58) u190 190)⟩⟩,⟨⟨⟨Z154,Z3447,Z154,Z154⟩,(R Z1039 u92 92),(R (R Z1839 u44 44) u164 164),Z2478⟩,⟨⟨(R Z404 u80 80),Z3670,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1220,(R u101 Z1997 101),Z2677⟩,⟨⟨(R Z644 u5 5),Z3969,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1467 21),Z2217,(R u121 Z2976 121)⟩,⟨⟨Z899,Z4133,Z899,Z899⟩,Z1598,Z2365,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z3300 96),(R u65 Z21 65),(R u65 Z21 65)⟩,Z941,Z1729,Z2389⟩,⟨⟨Z247,Z3519,Z247,Z247⟩,(R u21 Z1085 21),(R u37 Z1875 37),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z478,Z3813,Z478,Z478⟩,Z1293,(R Z2058 u120 120),Z2798⟩,⟨⟨Z690,Z4034,Z690,Z690⟩,(R u96 Z1527 96),Z2266,Z3099⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3351,(R u65 Z66 65),(R u65 Z66 65)⟩,Z971,(R Z1763 u97 97),Z2414⟩,⟨⟨Z331,Z3599,Z331,Z331⟩,(R u21 Z1131 21),(R u101 Z1932 101),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z502,Z3897,Z502,Z502⟩,(R Z1340 u92 92),(R Z2112 u97 97),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z731,Z4058,Z731,Z731⟩,Z1551,(R u101 Z2320 101),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3417,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1012 u148 148),Z1808,Z2437⟩,⟨⟨Z372,Z3641,Z372,Z372⟩,(R u85 Z1169 85),(R u37 Z1970 37),Z2649⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92),Z3950,(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92),(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92)⟩,(R Z1393 u75 75),Z2170,(R u121 Z2937 121)⟩,⟨⟨Z781,Z4117,Z781,Z781⟩,(R u96 Z1583 96),Z2346,Z3199⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3471,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1046 21),(R (R Z1844 u44 44) u164 164),(R Z2486 u80 80)⟩,⟨⟨(R u1 Z411 1),Z3696,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1235,Z2009,Z2687⟩,⟨⟨Z650,Z3973,Z650,Z650⟩,(R u85 Z1487 85),(R Z2221 u75 75),(R u121 Z2980 121)⟩,⟨⟨(R Z906 u17 17),Z4139,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u96 Z1636 96),Z2369,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u96 Z3309 96),(R u1 Z37 1),(R u1 Z37 1)⟩,Z945,(R Z1737 u33 33),Z2394⟩,⟨⟨Z287,Z3525,Z287,Z287⟩,(R u85 Z1104 85),(R u101 Z1891 101),Z2583⟩,⟨⟨(R u76 Z486 76),Z3821,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R Z1310 u58 58) u154 154),Z2064,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z705,Z4041,Z705,Z705⟩,Z1533,Z2270,(R Z3103 u92 92)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3372,(R u65 Z70 65),(R u65 Z70 65)⟩,Z981,Z1773,Z2418⟩,⟨⟨Z335,Z3604,Z335,Z335⟩,(R u21 Z1141 21),(R u101 Z1936 101),Z2626⟩,⟨⟨Z524,Z3906,Z524,Z524⟩,Z1355,Z2135,(R u57 Z2925 57)⟩,⟨⟨Z740,Z4064,Z740,Z740⟩,Z1569,Z2330,Z3158⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3425,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1016,(R Z1813 u97 97),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z376 u136 136),Z3647,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1182,(R u37 Z1974 37),Z2656⟩,⟨⟨Z618,Z3954,Z618,Z618⟩,Z1409,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2941 121)⟩,⟨⟨(R (R Z800 u12 12) u32 32),Z4123,(R (R Z800 u12 12) u32 32),(R (R Z800 u12 12) u32 32)⟩,(R u96 Z1587 96),Z2351,Z3206⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3489,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1062 85),Z1854,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R Z429 u137 137),Z3746,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 Z1248 57),Z2022,(R Z2694 u120 120)⟩,⟨⟨(R Z669 u69 69),Z3979,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1500,(R u76 Z2253 76),(R u121 Z3027 121)⟩,⟨⟨Z922,Z4146,Z922,Z922⟩,(R u96 (R Z1654 u92 92) 96),Z2373,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3319,(R u1 Z43 1),(R u1 Z43 1)⟩,Z956,Z1753,Z2400⟩,⟨⟨Z293,Z3548,Z293,Z293⟩,(R u85 Z1108 85),(R u37 Z1906 37),Z2591⟩,⟨⟨Z492,Z3854,Z492,Z492⟩,(R (R Z1314 u58 58) u154 154),(R u57 Z2076 57),(R (R Z2827 u53 53) u56 56)⟩,⟨⟨(R Z720 u80 80),Z4047,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u96 Z1539 96),(R u37 Z2285 37),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3380,(R u1 Z90 1),(R u1 Z90 1)⟩,Z989,Z1785,Z2425⟩,⟨⟨(R Z349 u69 69),Z3610,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1154 u151 151),(R u101 Z1940 101),Z2639⟩,⟨⟨Z530,Z3915,Z530,Z530⟩,(R (R Z1365 u59 59) u155 155),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z744,Z4107,Z744,Z744⟩,Z1573,Z2336,Z3178⟩⟩,⟨⟨⟨Z141,Z3441,Z141,Z141⟩,Z1028,Z1821,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z398,Z3663,Z398,Z398⟩,(R u96 Z1213 96),(R u101 Z1987 101),Z2663⟩,⟨⟨(R Z639 u5 5),Z3960,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u21 Z1456 21),Z2198,(R u121 Z2945 121)⟩,⟨⟨Z894,(R (R Z4129 u56 56) u120 120),Z894,Z894⟩,Z1592,Z2358,Z3210⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3496,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1077 21),Z1864,Z2547⟩,⟨⟨(R u65 Z450 65),Z3756,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1265 121),(R Z2034 u56 56),Z2753⟩,⟨⟨Z674,Z4022,Z674,Z674⟩,Z1517,Z2257,(R u121 Z3037 121)⟩,⟨⟨Z926,Z4153,Z926,Z926⟩,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2377,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u96 Z3294 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z932 u81 81),Z4166,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1726,Z2385⟩,⟨⟨Z186,Z3505,Z186,Z186⟩,(R u21 Z1082 21),Z1869,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z469,Z3773,Z469,Z469⟩,(R u121 Z1280 121),Z2048,(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z687,(R (R Z4030 u56 56) u120 120),Z687,Z687⟩,(R Z1523 u32 32),(R u76 Z2262 76),Z3052⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3326,(R u65 Z63 65),(R u65 Z63 65)⟩,Z968,(R Z1760 u97 97),Z2411⟩,⟨⟨Z308,Z3560,Z308,Z308⟩,Z1128,(R u37 Z1912 37),Z2607⟩,⟨⟨(R u76 Z499 76),Z3871,(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1337 u92 92),(R u121 Z2100 121),Z2851⟩,⟨⟨Z727,Z4055,Z727,Z727⟩,Z1544,(R u101 Z2304 101),(R Z3129 u53 53)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3390,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1001,Z1799,Z2430⟩,⟨⟨Z363,Z3635,Z363,Z363⟩,(R u85 Z1166 85),(R u37 Z1960 37),Z2645⟩,⟨⟨(R u76 Z606 76),Z3944,(R u76 Z606 76),(R u76 Z606 76)⟩,(R (R Z1390 u75 75) u92 92),Z2167,(R u121 Z2934 121)⟩,⟨⟨(R (R Z772 u75 75) u80 80),Z4114,(R (R Z772 u75 75) u80 80),(R (R Z772 u75 75) u80 80)⟩,(R Z1578 u32 32),Z2343,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z157,Z3449,Z157,Z157⟩,(R Z1040 u92 92),(R Z1841 u164 164),(R Z2483 u80 80)⟩,⟨⟨(R Z405 u80 80),Z3689,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u96 Z1222 96),(R u101 Z1998 101),Z2681⟩,⟨⟨Z645,Z3970,Z645,Z645⟩,(R Z1470 u157 157),(R Z2218 u75 75),(R u121 Z2977 121)⟩,⟨⟨Z900,Z4134,Z900,Z900⟩,Z1599,Z2366,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3302,(R u65 Z25 65),(R u65 Z25 65)⟩,Z942,Z1732,Z2390⟩,⟨⟨(R Z272 u5 5),Z3521,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1086 21),(R u37 Z1879 37),Z2574⟩,⟨⟨Z479,Z3816,Z479,Z479⟩,Z1294,(R Z2060 u120 120),Z2799⟩,⟨⟨(R Z692 u142 142),Z4038,(R Z692 u142 142),(R Z692 u142 142)⟩,(R u96 Z1529 96),(R u76 Z2267 76),(R Z3100 u92 92)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3352,(R u65 Z67 65),(R u65 Z67 65)⟩,Z972,Z1765,Z2415⟩,⟨⟨Z332,Z3601,Z332,Z332⟩,(R u21 Z1132 21),(R u101 Z1933 101),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z503,Z3900,Z503,Z503⟩,Z1341,Z2117,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z734,(R (R Z4061 u56 56) u120 120),Z734,Z734⟩,Z1553,(R u101 Z2322 101),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3418,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1013 u148 148),Z1809,Z2439⟩,⟨⟨Z373,Z3642,Z373,Z373⟩,(R u85 Z1170 85),(R u37 Z1971 37),Z2650⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u92 92),Z3951,(R (R u76 (R Z615 u75 75) 76) u92 92),(R (R u76 (R Z615 u75 75) 76) u92 92)⟩,Z1396,Z2183,(R u121 Z2938 121)⟩,⟨⟨Z786,(R (R Z4120 u56 56) u120 120),Z786,Z786⟩,(R u96 Z1584 96),Z2347,Z3200⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3473,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1050 21),Z1845,(R Z2487 u80 80)⟩,⟨⟨(R u1 Z414 1),Z3701,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1239 57),Z2011,Z2688⟩,⟨⟨Z651,Z3974,Z651,Z651⟩,(R u85 Z1490 85),(R Z2222 u75 75),(R u121 Z2981 121)⟩,⟨⟨(R Z908 u17 17),Z4140,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u96 Z1641 96),Z2370,(R (R Z3237 u59 59) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3311 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,Z946,Z1749,Z2395⟩,⟨⟨Z288,Z3545,Z288,Z288⟩,(R u85 Z1105 85),(R u101 Z1895 101),Z2586⟩,⟨⟨(R u76 Z488 76),Z3823,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R Z1311 u58 58) u154 154),(R u57 Z2067 57),Z2806⟩,⟨⟨Z715,Z4042,Z715,Z715⟩,Z1536,Z2276,(R Z3104 u92 92)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3375,(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,Z1774,Z2420⟩,⟨⟨Z336,Z3606,Z336,Z336⟩,(R u21 Z1142 21),(R u101 Z1937 101),Z2627⟩,⟨⟨Z525,Z3910,Z525,Z525⟩,Z1358,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨⟨Z741,Z4103,Z741,Z741⟩,Z1570,Z2332,Z3166⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3427,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1018,(R Z1814 u97 97),(R (R Z2457 u44 44) u176 176)⟩,⟨⟨(R Z377 u136 136),Z3649,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1188,(R Z1983 u167 167),Z2657⟩,⟨⟨Z619,(R (R Z3957 u56 56) u120 120),Z619,Z619⟩,(R u21 Z1449 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨⟨(R (R Z802 u12 12) u32 32),Z4124,(R (R Z802 u12 12) u32 32),(R (R Z802 u12 12) u32 32)⟩,(R u96 Z1588 96),Z2353,Z3207⟩⟩,⟨⟨⟨Z177,Z3491,Z177,Z177⟩,(R u85 Z1066 85),Z1857,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z437 65),Z3749,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1251 57),Z2024,(R Z2696 u120 120)⟩,⟨⟨(R Z670 u69 69),Z3980,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1506,Z2254,(R u121 Z3028 121)⟩,⟨⟨Z923,Z4147,Z923,Z923⟩,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2374,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3321,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z957 u17 17),Z1754,Z2401⟩,⟨⟨(R Z294 u69 69),Z3550,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1109 85),(R u37 Z1907 37),Z2592⟩,⟨⟨Z495,Z3865,Z495,Z495⟩,Z1331,(R u57 Z2080 57),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R Z721 u80 80),Z4048,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u96 Z1540 96),(R u37 Z2287 37),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3382,(R u1 Z91 1),(R u1 Z91 1)⟩,Z990,(R Z1788 u33 33),Z2426⟩,⟨⟨(R Z352 u69 69),Z3611,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1156 85),(R u101 Z1941 101),Z2641⟩,⟨⟨Z531,Z3916,Z531,Z531⟩,(R (R Z1366 u59 59) u155 155),Z2161,(R u121 Z2930 121)⟩,⟨⟨(R Z745 u143 143),(R (R Z4110 u56 56) u120 120),(R Z745 u143 143),(R Z745 u143 143)⟩,(R Z1574 u32 32),Z2339,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z147,Z3443,Z147,Z147⟩,Z1031,Z1822,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z400 u80 80),Z3665,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1214,(R u101 Z1988 101),Z2667⟩,⟨⟨(R Z640 u5 5),Z3963,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u21 Z1458 21),Z2201,(R u121 Z2973 121)⟩,⟨⟨Z896,Z4130,Z896,Z896⟩,Z1595,Z2359,Z3211⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3498,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u21 Z1078 21),Z1865,Z2548⟩,⟨⟨(R Z455 u75 75),Z3757,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u121 Z1268 121),(R Z2035 u56 56),Z2770⟩,⟨⟨Z677,Z4024,Z677,Z677⟩,Z1518,(R u76 Z2258 76),(R u121 Z3038 121)⟩,⟨⟨Z927,(R (R Z4162 u56 56) u120 120),Z927,Z927⟩,Z1712,Z2378,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3296,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z934 u81 81),Z4167,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1727,Z2387⟩,⟨⟨(R u76 Z187 76),Z3506,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u21 Z1083 21),Z1870,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z476,Z3774,Z476,Z476⟩,(R Z1282 u81 81),Z2050,Z2796⟩,⟨⟨Z688,Z4032,Z688,Z688⟩,(R Z1524 u32 32),(R u76 Z2264 76),Z3090⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3327,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,(R Z1761 u97 97),Z2412⟩,⟨⟨(R Z323 u5 5),Z3561,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1129,(R u37 Z1913 37),Z2610⟩,⟨⟨(R u76 Z500 76),Z3872,(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1338 u92 92),(R u121 Z2102 121),Z2852⟩,⟨⟨Z729,Z4056,Z729,Z729⟩,Z1545,(R u101 Z2311 101),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3412,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1010 u148 148),Z1800,Z2432⟩,⟨⟨Z364,Z3637,Z364,Z364⟩,(R u85 Z1167 85),(R u37 Z1961 37),Z2646⟩,⟨⟨(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92),Z3945,(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92),(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92)⟩,(R (R Z1391 u75 75) u92 92),Z2168,(R u121 Z2935 121)⟩,⟨⟨(R (R Z773 u75 75) u80 80),Z4115,(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,(R u96 Z1580 96),Z2344,Z3188⟩⟩,⟨⟨⟨Z160,Z3469,Z160,Z160⟩,(R Z1041 u92 92),(R (R Z1842 u44 44) u164 164),(R Z2484 u80 80)⟩,⟨⟨Z406,Z3690,Z406,Z406⟩,(R u96 Z1225 96),(R u101 Z1999 101),Z2682⟩,⟨⟨Z647,Z3971,Z647,Z647⟩,(R u85 Z1475 85),(R Z2219 u75 75),(R u121 Z2978 121)⟩,⟨⟨Z901,(R (R Z4137 u56 56) u120 120),Z901,Z901⟩,Z1605,Z2367,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u96 Z3303 96),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z943,(R Z1734 u33 33),Z2391⟩,⟨⟨Z284,Z3522,Z284,Z284⟩,(R Z1102 u150 150),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2579⟩,⟨⟨(R Z480 u12 12),Z3817,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1296,(R Z2062 u120 120),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨(R Z695 u142 142),Z4039,(R Z695 u142 142),(R Z695 u142 142)⟩,(R u96 Z1530 96),(R u76 Z2268 76),(R Z3101 u92 92)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3353,(R u65 Z68 65),(R u65 Z68 65)⟩,Z979,Z1770,Z2416⟩,⟨⟨Z333,Z3602,Z333,Z333⟩,(R u21 Z1133 21),(R u101 Z1934 101),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z504,Z3901,Z504,Z504⟩,Z1352,Z2122,(R u57 Z2923 57)⟩,⟨⟨Z735,Z4062,Z735,Z735⟩,Z1565,Z2325,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3420,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1014 u148 148),Z1810,Z2444⟩,⟨⟨(R Z374 u136 136),Z3644,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u85 Z1171 85),(R u37 Z1972 37),Z2651⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92),Z3952,(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92),(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92)⟩,Z1398,Z2188,(R u121 Z2939 121)⟩,⟨⟨Z792,Z4121,Z792,Z792⟩,(R u96 Z1585 96),Z2348,Z3204⟩⟩,⟨⟨⟨Z173,Z3475,Z173,Z173⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1851,Z2488⟩,⟨⟨(R u1 Z417 1),Z3742,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1242 57),Z2016,Z2689⟩,⟨⟨(R Z666 u69 69),(R (R Z3977 u56 56) u120 120),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1493 85),Z2251,(R u121 Z2982 121)⟩,⟨⟨Z920,Z4141,Z920,Z920⟩,(R u96 Z1647 96),Z2371,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3317,(R u1 Z40 1),(R u1 Z40 1)⟩,Z953,Z1750,Z2398⟩,⟨⟨Z289,Z3546,Z289,Z289⟩,(R u85 Z1106 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2588⟩,⟨⟨(R u76 Z489 76),Z3824,(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R Z1312 u58 58) u154 154),(R u57 Z2070 57),Z2823⟩,⟨⟨(R Z718 u80 80),Z4043,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u96 Z1537 96),(R u37 Z2278 37),Z3105⟩⟩,⟨⟨⟨Z87,Z3376,Z87,Z87⟩,(R Z983 u81 81),Z1775,Z2421⟩,⟨⟨Z343,Z3608,Z343,Z343⟩,(R u21 Z1143 21),(R u101 Z1938 101),Z2630⟩,⟨⟨Z528,Z3911,Z528,Z528⟩,(R (R Z1363 u59 59) u155 155),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨Z742,Z4105,Z742,Z742⟩,Z1571,Z2333,Z3167⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3428,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1021,Z1818,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z379 u136 136),Z3651,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1194,(R u101 Z1985 101),Z2661⟩,⟨⟨Z621,Z3958,Z621,Z621⟩,(R u21 Z1452 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨⟨(R (R Z803 u12 12) u32 32),Z4125,(R (R Z803 u12 12) u32 32),(R (R Z803 u12 12) u32 32)⟩,(R u96 Z1589 96),Z2354,Z3208⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3493,(R u76 Z178 76),(R u76 Z178 76)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1859,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨(R u65 Z440 65),Z3752,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1254 57),Z2029,(R Z2698 u120 120)⟩,⟨⟨Z671,Z4017,Z671,Z671⟩,Z1507,Z2255,(R u121 Z3029 121)⟩,⟨⟨Z924,(R (R Z4150 u56 56) u120 120),Z924,Z924⟩,(R u96 (R Z1656 u80 80) 96),Z2375,Z3259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3322,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z959 u17 17),Z1755,Z2402⟩,⟨⟨(R Z296 u69 69),Z3551,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1110 85),(R u37 Z1908 37),Z2594⟩,⟨⟨(R u76 Z496 76),Z3866,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1333,(R Z2086 u33 33),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R Z723 u80 80),Z4049,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u96 Z1541 96),(R u37 Z2290 37),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3384,(R u1 Z92 1),(R u1 Z92 1)⟩,Z992,(R Z1791 u33 33),Z2427⟩,⟨⟨Z353,Z3612,Z353,Z353⟩,(R u85 Z1157 85),Z1957,Z2642⟩,⟨⟨Z532,Z3917,Z532,Z532⟩,(R (R Z1367 u59 59) u155 155),Z2164,(R u121 Z2931 121)⟩,⟨⟨(R Z748 u143 143),Z4111,(R Z748 u143 143),(R Z748 u143 143)⟩,(R Z1575 u32 32),Z2340,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z148,Z3445,Z148,Z148⟩,(R Z1036 u92 92),Z1825,Z2467⟩,⟨⟨(R Z401 u80 80),Z3666,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1216 96),(R u101 Z1995 101),Z2675⟩,⟨⟨(R Z642 u5 5),Z3964,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u21 Z1461 21),Z2202,(R u121 Z2974 121)⟩,⟨⟨Z897,Z4131,Z897,Z897⟩,Z1596,Z2361,Z3225⟩⟩,⟨⟨⟨Z183,Z3500,Z183,Z183⟩,(R u21 Z1079 21),Z1866,Z2551⟩,⟨⟨Z459,Z3765,Z459,Z459⟩,(R u121 Z1271 121),Z2042,Z2771⟩,⟨⟨Z681,Z4025,Z681,Z681⟩,Z1519,(R u76 Z2259 76),(R u121 Z3039 121)⟩,⟨⟨Z928,(R (R Z4163 u56 56) u120 120),Z928,Z928⟩,Z1723,Z2381,Z3263⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
