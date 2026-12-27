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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244399) (lf 57349) (lf 57349)) (lf 128104984289417) (lf 5436448837) (lf 9076870067985174806694)) (node (node (lf 95117487743109) (lf 126455917625396) (lf 95117487743109) (lf 95117487743109)) (lf 797232803100295312) (lf 14698586323) (lf 2023603)) (node (lf 99516339626117) (lf 68723570810925) (lf 68725718605853) (lf 9445872513899808129212)) (node (lf 53328528793629) (lf 55531042021381) (lf 140202699579599) (lf 3326245))) (node (node (node (lf 10000343173) (lf 117657408552976) (lf 10000343173) (lf 10000343173)) (lf 7315267629) (lf 14832738445) (lf 136904835915945)) (node (node (lf 113810124972175) (lf 117661166649416) (lf 113810124972175) (lf 113810124972175)) (lf 33538661834773) (lf 9003002017000365523092) (lf 16443547829)) (node (lf 14429905031) (lf 16980091037) (lf 123709890977949) (lf 9445881521099197104318)) (node (lf 99517413531813) (lf 1630279) (lf 141302345474257) (lf 3178813))) (node (node (node (lf 1122439) (lf 1277980) (lf 1122439) (lf 1122439)) (lf 15906218125) (lf 16040730831) (lf 130307497500845)) (node (node (lf 936845489248239752) (lf 123159664394326) (lf 936845489248239752) (lf 936845489248239752)) (lf 9002857884217955877012) (lf 14564384981) (lf 1121531563521933528)) (node (lf 981871590655615122) (lf 11732696719070564040734) (lf 9298167940976811344028) (lf 3195139)) (node (lf 30239321546759) (lf 1035941177416278150) (lf 59930162274341) (lf 3211591))) (node (node (node (lf 11342520455) (lf 139648580960286) (lf 11342520455) (lf 11342520455)) (lf 11745419407) (lf 123709085573321) (lf 139654017433774)) (node (node (lf 46732801187861) (lf 139653278580836) (lf 46732801187861) (lf 46732801187861)) (lf 1531963) (lf 1794139) (lf 1144052860663316666)) (node (lf 121508719730837) (lf 17248542909) (lf 52232641437727) (lf 3277077)) (node (lf 1035923583082487942) (lf 128106595131529) (lf 57731273252903) (lf 3277149)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 1044931881915957384) (lf 7315497029) (lf 57731273498665)) (node (node (lf 112710479093893) (lf 139650057355316) (lf 112710479093893) (lf 112710479093893)) (lf 3557187603) (lf 1744981) (lf 1859795)) (node (lf 7822230220957683957892) (lf 11658900734477227950108) (lf 68725987057741) (lf 69827243663455)) (node (lf 1297089471455674396) (lf 117111747322053) (lf 9371954918371161194654) (lf 3326247))) (node (node (node (lf 11074117765) (lf 138548129792016) (lf 11074117765) (lf 11074117765)) (lf 7315365933) (lf 5436465223) (lf 128108474212521)) (node (node (lf 927837191354310790) (lf 1638472) (lf 927837191354310790) (lf 927837191354310790)) (lf 270246767524986900) (lf 6308946002) (lf 16712130775)) (node (lf 14496727176) (lf 9298010295745849426076) (lf 123709890928845) (lf 141304359002337)) (node (lf 125906229469349) (lf 56629748359175) (lf 1153045214564942032) (lf 3326269))) (node (node (node (lf 13355835527) (lf 92369580261406) (lf 13355835527) (lf 13355835527)) (lf 3288719375) (lf 16040845519) (lf 138554371571884)) (node (node (lf 369322658980069395) (lf 136353804124246) (lf 369322658980069395) (lf 369322658980069395)) (lf 279253966913945638) (lf 14564384969) (lf 8523849851)) (node (lf 33537319477275) (lf 12819292335) (lf 1826911) (lf 3293443)) (node (lf 56628540137479) (lf 40136939708425) (lf 486445941139210276) (lf 3342663))) (node (node (node (lf 11342520453) (lf 117659019165736) (lf 11342520453) (lf 11342520453)) (lf 16040452239) (lf 114912724066449) (lf 811091)) (node (node (lf 10537312403) (lf 2031736) (lf 10537312403) (lf 10537312403)) (lf 4228341811) (lf 8255168603) (lf 68727731888189)) (node (lf 990895282651824268) (lf 17181425852) (lf 123710025195735) (lf 3277083)) (node (lf 22542605918217) (lf 8560262138234951729288) (lf 495453140528414758) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3309947) (lf 1089541) (lf 1089541)) (lf 483375) (lf 14027432133) (lf 66527500738633)) (node (node (lf 25840603766799) (lf 123157516910646) (lf 25840603766799) (lf 25840603766799)) (lf 11289668611578937106450) (lf 46734747664404) (lf 16980582645)) (node (lf 1302663) (lf 16980091067) (lf 51132995575837) (lf 69827176546366)) (node (lf 55528357437477) (lf 125907571875973) (lf 1843297) (lf 3260715))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 7449731143) (lf 1117020816129196200)) (node (node (lf 2951623176328392572936) (lf 117661971955796) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 103915996995749) (lf 122610110881991) (lf 17114783927)) (node (lf 10404224882845128286226) (lf 69823216705567) (lf 123709890863261) (lf 17249067233)) (node (lf 125906229436549) (lf 118211393167559) (lf 194620404039779) (lf 3326271))) (node (node (node (lf 1122313) (lf 116558836432926) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 53331750412361) (lf 1648378493358686254)) (node (node (lf 1466515) (lf 126458870415456) (lf 1466515) (lf 1466515)) (lf 34088551858214) (lf 15101272277) (lf 8523833403)) (node (lf 51129505521685) (lf 17114325167) (lf 69825498701911) (lf 3227913)) (node (lf 96218610196615) (lf 468414498119122952) (lf 130307497435301) (lf 3260747))) (node (node (node (lf 13490069641) (lf 138549740404776) (lf 13490069641) (lf 13490069641)) (lf 26941055115281) (lf 1008921229322190992) (lf 2023669)) (node (node (lf 117108525670547) (lf 139654620758136) (lf 117108525670547) (lf 117108525670547)) (lf 16845873339) (lf 14967070875) (lf 68727664771132)) (node (lf 52231030431771) (lf 1613893) (lf 140202833862871) (lf 3244321)) (node (lf 3837138962656239321096) (lf 745549) (lf 131407277777063) (lf 3228003)))) (node (node (node (node (lf 4630683653) (lf 92368640737296) (lf 4630683653) (lf 4630683653)) (lf 1532079) (lf 14832738501) (lf 136904835916005)) (node (node (lf 9961593105864873598982) (lf 136351656640566) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12550856883) (lf 9003002018649834406084) (lf 16980549861)) (node (lf 1761415) (lf 12685058205) (lf 105181121531399715726917660) (lf 141304358756543)) (node (lf 55528894341157) (lf 125908377182341) (lf 53332622934048) (lf 3326257))) (node (node (node (lf 4764803079) (lf 117658213859356) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 7449731087) (lf 1639370194458083372)) (node (node (lf 792713258540826760) (lf 1736788) (lf 792713258540826760) (lf 792713258540826760)) (lf 846776247694688404) (lf 9076798002144061571270) (lf 141303956185305)) (node (lf 102815008792731) (lf 69823216607263) (lf 139103053717661) (lf 17249018081)) (node (lf 1368103) (lf 118210990497927) (lf 59930162520133) (lf 3260741))) (node (node (node (lf 40134926016521) (lf 126454441230366) (lf 40134926016521) (lf 40134926016521)) (lf 12819243183) (lf 53331750363153) (lf 131407143362735)) (node (node (lf 46731190509587) (lf 139653010145376) (lf 46731190509587) (lf 46731190509587)) (lf 31339772813353) (lf 15101272265) (lf 16980599003)) (node (lf 3394471143134332141588) (lf 140200551833759) (lf 69825498701855) (lf 3244303)) (node (lf 127004935774343) (lf 128107132035271) (lf 9003056068993060733092) (lf 3211601))) (node (node (node (lf 1155085) (lf 116560312827956) (lf 1155085) (lf 1155085)) (lf 11879702673) (lf 5704933395) (lf 2007219)) (node (lf 14295474325) (lf 33539064504349) (lf 68725987057755) (lf 139104127525053)) (node (lf 423372451981025294) (lf 55531042054213) (lf 140202833862815) (lf 3195173)) (node (lf 92919941079177) (lf 1794253) (lf 9076870068535266394278) (lf 3244397))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (lf 792726454291169416) (lf 6241787981) (lf 1908841)) (node (node (lf 95118293082253) (lf 1474612) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 14295916691) (lf 2056419)) (node (lf 117108525670533) (lf 68723570810909) (lf 53332555767885) (lf 9335178535360133824700)) (node (lf 53328528793617) (lf 11953868503918762827780) (lf 140202699579551) (lf 3211559))) (node (node (node (lf 11074084997) (lf 125353990062096) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 15906480269) (lf 128108608430249)) (node (node (lf 113811198713999) (lf 123158724870216) (lf 113811198713999) (lf 113811198713999)) (lf 29140480991253) (lf 9003002018649834291348) (lf 16443416757)) (node (lf 963870386419810438) (lf 103915996946589) (lf 139103053766869) (lf 9445881518900173848766)) (node (lf 95119098552453) (lf 47834058006599) (lf 141302345441489) (lf 3195197))) (node (node (node (lf 11208302727) (lf 136349911810076) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 14027448463) (lf 139104127393965)) (node (node (lf 1204243) (lf 125358687682646) (lf 1204243) (lf 1204243)) (lf 1098981675319459988) (lf 123709622509769) (lf 1153058410315186392)) (node (lf 981886983952621714) (lf 12819325111) (lf 9298167940976811278492) (lf 3227907)) (node (lf 56628540153895) (lf 1035945575865442438) (lf 486445941139456068) (lf 3227975))) (node (node (node (lf 13490004103) (lf 98967321215016) (lf 13490004103) (lf 13490004103)) (lf 16040452263) (lf 114912858284177) (lf 1007715)) (node (node (lf 46732801122309) (lf 1884262) (lf 46732801122309) (lf 46732801122309)) (lf 4228358203) (lf 6376104027) (lf 2072701)) (node (lf 846763051944411276) (lf 17248526513) (lf 69825364418591) (lf 3293461)) (node (lf 1035927981531652230) (lf 128107132035209) (lf 56631493189671) (lf 3342685)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 1044931881915941000) (lf 5167947789) (lf 66527500755017)) (node (node (lf 918828891648401540) (lf 109963377180726) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959873587) (lf 51132995510293) (lf 1859763)) (node (lf 1302675) (lf 11658900734477227884572) (lf 53332555702301) (lf 69827243532351)) (node (lf 1297089471455658000) (lf 125907840344261) (lf 9371954918371161129118) (lf 3162411))) (node (node (node (lf 13221601413) (lf 139647641436176) (lf 13221601413) (lf 13221601413)) (lf 7315234829) (lf 6376005711) (lf 136904835670185)) (node (node (lf 44533509398543) (lf 136352864600136) (lf 44533509398543) (lf 44533509398543)) (lf 252230719546621972) (lf 5839142982) (lf 16712130743)) (node (lf 17044376608787) (lf 1564735) (lf 139103322218709) (lf 17249067261)) (node (lf 125905424130181) (lf 56630687948871) (lf 1153045214564909264) (lf 3211583))) (node (node (node (lf 1368199) (lf 98966650126366) (lf 1368199) (lf 1368199)) (lf 7449485359) (lf 16040714383) (lf 1957999)) (node (node (lf 1220755) (lf 138552827412566) (lf 1220755) (lf 1220755)) (lf 34088619008050) (lf 16711885015) (lf 8389615707)) (node (lf 33537051025429) (lf 12819292319) (lf 53332690034775) (lf 3326211)) (node (lf 10847144907794660253702) (lf 44535120453641) (lf 130307766132933) (lf 3162443))) (node (node (node (lf 13490004101) (lf 123156577386536) (lf 13490004101) (lf 13490004101)) (lf 8781505959783715618958) (lf 123709085556881) (lf 811059)) (node (node (lf 12147925139) (lf 2064508) (lf 12147925139) (lf 12147925139)) (lf 4228341787) (lf 4501428942933745877018) (lf 68726792364093)) (node (lf 1302559) (lf 140750240579760) (lf 140202833862875) (lf 3293467)) (node (lf 57727112241189) (lf 8560262142083443769480) (lf 468430992672604198) (lf 3342687)))) (node (node (node (node (lf 1409359877) (lf 3342715) (lf 1409359877) (lf 1409359877)) (lf 163831125229612) (lf 14832771277) (lf 66527500738601)) (node (node (lf 43432789811215) (lf 125356540198966) (lf 43432789811215) (lf 43432789811215)) (lf 12282405043) (lf 414377900465750036) (lf 16712114405)) (node (lf 1499295) (lf 103916399665309) (lf 68725718556701) (lf 69827176415294)) (node (lf 29139809902597) (lf 125908377247941) (lf 53332690051105) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 100066027552796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686285) (lf 5302181903) (lf 1941613)) (node (node (lf 2951695233922430500872) (lf 123159530176596) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 103915996881045) (lf 14967054551) (lf 16577781975)) (node (lf 10404368998033204142098) (lf 34638307647519) (lf 139103322218653) (lf 141304224751841)) (node (lf 810742502202318980) (lf 127007486189767) (lf 15504023779) (lf 3350935))) (node (node (node (lf 22541129293831) (lf 117658348077086) (lf 22541129293831) (lf 22541129293831)) (lf 4228243471) (lf 53331750412305) (lf 1648386740299874350)) (node (node (lf 1728659) (lf 1835104) (lf 1728659) (lf 1728659)) (lf 12282388647) (lf 14564368585) (lf 8255135803)) (node (lf 51131384602653) (lf 17114325151) (lf 53332690001951) (lf 3178765)) (node (lf 127005338443943) (lf 468418346611163144) (lf 9003074085041039229124) (lf 3293515))) (node (node (node (lf 110512261177481) (lf 139649252048936) (lf 110512261177481) (lf 110512261177481)) (lf 1369121227842879504) (lf 1728595) (lf 2056437)) (node (node (lf 117110136283283) (lf 139654889193596) (lf 117110136283283) (lf 117110136283283)) (lf 12819325083) (lf 9224371956933029675162) (lf 563017030879117372)) (node (lf 52231030431759) (lf 46734412161093) (lf 123710025162911) (lf 3293473)) (node (lf 3837174991453258285064) (lf 745551) (lf 128108608413863) (lf 3309923)))) (node (node (node (node (lf 4630814725) (lf 98965710602256) (lf 4630814725) (lf 4630814725)) (lf 12483674284) (lf 15906480325) (lf 128108608659657)) (node (node (lf 96216999387271) (lf 138550679928886) (lf 96216999387271) (lf 96216999387271)) (lf 12282388627) (lf 8117540287063797563540) (lf 16980549845)) (node (lf 1761463) (lf 16980091061) (lf 105181121517887267174711324) (lf 9445881521099734106334)) (node (lf 55528894275589) (lf 954875284611965060) (lf 53332622835744) (lf 3277107))) (node (node (node (lf 4764852231) (lf 123155772080156) (lf 4764852231) (lf 4764852231)) (lf 15906218149) (lf 4058707078566841466894) (lf 1639378441399271468)) (node (node (lf 936828446616682632) (lf 136353669906516) (lf 936828446616682632) (lf 936828446616682632)) (lf 1098981675319574692) (lf 123709622509781) (lf 9445854497302812360920)) (node (lf 120407194837147) (lf 11732412989545260630046) (lf 139103053652125) (lf 1157564759124410592)) (node (lf 30239724216359) (lf 127007083520135) (lf 59930162520101) (lf 3293509))) (node (node (node (lf 9740205138888510980100) (lf 1294366) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702671) (lf 12396644407632502292552) (lf 140203773255855)) (node (node (lf 46732801122323) (lf 1867876) (lf 46732801122323) (lf 46732801122323)) (lf 66524279136309) (lf 16711950553) (lf 16980598971)) (node (lf 3394471143134332141580) (lf 140200551768223) (lf 69825364451415) (lf 3326223)) (node (lf 127005875364007) (lf 114912455614601) (lf 9003074083391570215076) (lf 3342673))) (node (node (node (lf 24740957921293) (lf 117659824472116) (lf 24740957921293) (lf 24740957921293)) (lf 11879686313) (lf 6107619411) (lf 2056439)) (node (lf 12147925125) (lf 68723570860085) (lf 53332555816989) (lf 9445872513900345131228)) (node (lf 12819095707) (lf 46734143692805) (lf 140202699612375) (lf 3227941)) (node (lf 97318121808009) (lf 1794255) (lf 8781695141208057757862) (lf 3309933))))) (node (node (node (node (node (lf 155655) (lf 3309935) (lf 155655) (lf 155655)) (lf 1044931881915957412) (lf 7315529805) (lf 66527500755045)) (node (node (lf 112710479126669) (lf 136351522422836) (lf 112710479126669) (lf 112710479126669)) (lf 3691421747) (lf 14698602707) (lf 2056403)) (node (lf 117110136348821) (lf 68723570745373) (lf 68725987057749) (lf 9445872510601273245884)) (node (lf 53328528777233) (lf 11953940561512800755716) (lf 140202699514015) (lf 3227943))) (node (node (node (lf 13221568645) (lf 1179664) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 8707854109071898083468) (lf 136904835899593)) (node (node (lf 783713206245908614) (lf 125357748158536) (lf 783713206245908614) (lf 783713206245908614)) (lf 33538661720085) (lf 1761367) (lf 17114800375)) (node (lf 1777813) (lf 139100905971885) (lf 121510733455517) (lf 9408965512754617893054)) (node (lf 125905692598437) (lf 56630687899719) (lf 1013431976714764496) (lf 3244349))) (node (node (node (lf 13355786375) (lf 138548935098396) (lf 13355786375) (lf 13355786375)) (lf 3288719399) (lf 14966972615) (lf 138554371768492)) (node (node (lf 1812111379) (lf 126458199326806) (lf 1812111379) (lf 1812111379)) (lf 1499191) (lf 136904298930391) (lf 1153058410180968664)) (node (lf 1286173) (lf 12819325087) (lf 9298154428528259072156) (lf 3252619)) (node (lf 56627600613383) (lf 1646665) (lf 486445941139456036) (lf 3260743))) (node (node (node (lf 110512261111943) (lf 100066832859176) (lf 110512261111943) (lf 110512261111943)) (lf 12819226767) (lf 123709085573265) (lf 1007699)) (node (node (lf 10182836931262867980292) (lf 138553901154406) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4094124083) (lf 8255152219) (lf 68727732019293)) (node (lf 990878240020267148) (lf 12752224432) (lf 69825364353055) (lf 3326229)) (node (lf 1384489) (lf 8560262142083443769540) (lf 61029808136231) (lf 3211615)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 385069) (lf 7315628109) (lf 66527500754985)) (node (node (lf 918828892453707908) (lf 116560447045686) (lf 918828892453707908) (lf 918828892453707908)) (lf 3691405331) (lf 50583239802948) (lf 1728691)) (node (lf 1499283) (lf 12685107381) (lf 68725987057693) (lf 69826438225983)) (node (lf 1351717) (lf 125908377215173) (lf 9371954918370892693662) (lf 3195179))) (node (node (node (lf 11074183301) (lf 86871887822876) (lf 11074183301) (lf 11074183301)) (lf 3984766962290204639244) (lf 7449747535) (lf 1117020816129425608)) (node (node (lf 26940249612297) (lf 138551887888456) (lf 26940249612297) (lf 26940249612297)) (lf 270245118056103956) (lf 6308945990) (lf 17114783975)) (node (lf 32437673631771) (lf 34638576148511) (lf 123709890928797) (lf 141304358969569)) (node (lf 99517413499013) (lf 56630687883271) (lf 1153045214430691536) (lf 3244351))) (node (node (node (lf 1630343) (lf 100066161770526) (lf 1630343) (lf 1630343)) (lf 4228243495) (lf 8781650092566125265038) (lf 69826438291535)) (node (node (lf 12013707411) (lf 139652339056726) (lf 12013707411) (lf 12013707411)) (lf 30790016974886) (lf 123709622493385) (lf 8389615675)) (node (lf 51131384569883) (lf 17114325175) (lf 69825498701915) (lf 3350935)) (node (lf 10847144912193109417990) (lf 44535120437257) (lf 130307766132901) (lf 3195211))) (node (node (node (lf 110512261111941) (lf 126455112319016) (lf 110512261111941) (lf 110512261111941)) (lf 1450033) (lf 1008921229322191048) (lf 679987)) (node (node (lf 14295408787) (lf 2080894) (lf 14295408787) (lf 14295408787)) (lf 8254906427) (lf 14967087323) (lf 68727664902236)) (node (lf 34636831121435) (lf 17181425840) (lf 123710025195679) (lf 3326235)) (node (lf 26940786663433) (lf 8560262142083443753096) (lf 495453140528185382) (lf 3162467)))) (node (node (node (node (lf 4630585349) (lf 85771570872336) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 15906513101) (lf 57731139051561)) (node (node (lf 25840603750407) (lf 126456051843126) (lf 25840603750407) (lf 25840603750407)) (lf 12550840499) (lf 50583239688212) (lf 16712114389)) (node (lf 1761439) (lf 139100906021045) (lf 68725718491165) (lf 69826371108926)) (node (lf 55528894308389) (lf 117111747289221) (lf 53332622934096) (lf 3326251))) (node (node (node (lf 1105927) (lf 109961632350236) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 7449862223) (lf 68726792429645)) (node (node (lf 2951695242168969052172) (lf 125358553464916) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 134702859460773) (lf 14564384967) (lf 16577781943)) (node (lf 10404369013426501156891) (lf 69823216672815) (lf 139103053717709) (lf 17249050873)) (node (lf 1026915284316102788) (lf 113812943986823) (lf 15436906723) (lf 3178821))) (node (node (node (lf 40134925950983) (lf 123155906297886) (lf 40134925950983) (lf 40134925950983)) (lf 7449600047) (lf 53331750395977) (lf 140203773452495)) (node (node (lf 1220629) (lf 136354475212896) (lf 1220629) (lf 1220629)) (lf 12819292327) (lf 16711885013) (lf 13946306041455445753914)) (node (lf 33537050976269) (lf 140200551866551) (lf 69825498701903) (lf 3244301)) (node (lf 100616656707719) (lf 468418346611146760) (lf 9003074085041039229092) (lf 3342667))) (node (node (node (lf 13490266249) (lf 100067638165556) (lf 13490266249) (lf 13490266249)) (lf 11879702697) (lf 5839167571) (lf 2007267)) (node (lf 10537312389) (lf 9224227824150620029082) (lf 1810525) (lf 68726725247036)) (node (lf 279240771163602958) (lf 55530505183301) (lf 140202833862863) (lf 3326241)) (node (lf 3837174995301750325256) (lf 181425459019852) (lf 131407143297191) (lf 3342691)))) (node (node (node (node (lf 2508919334607006007301) (lf 109960827043856) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 3288703013) (lf 13758931085) (lf 128108608659625)) (node (node (lf 113809185431687) (lf 139650191573046) (lf 113809185431687) (lf 113809185431687)) (lf 837769598330101906) (lf 9003002018649834406036) (lf 16980549813)) (node (lf 12282224775) (lf 12684992669) (lf 123709890978005) (lf 9445881521099734106302)) (node (lf 10773348923201055662084) (lf 1026932878649892996) (lf 53332488618016) (lf 3309875))) (node (node (node (lf 4765048839) (lf 125354795368476) (lf 4765048839) (lf 4765048839)) (lf 12684992653) (lf 14027448519) (lf 139104127590605)) (node (node (lf 936845489248256140) (lf 138552693194836) (lf 936845489248256140) (lf 936845489248256140)) (lf 1098981675319574676) (lf 119311441764553) (lf 1153058410315284712)) (node (lf 120407060603027) (lf 11732696719070832541726) (lf 9298167940976811344076) (lf 3162371)) (node (lf 25841275035655) (lf 127008023109831) (lf 55531981545509) (lf 3342661))) (node (node (node (lf 9740205152082650513412) (lf 136350046027806) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 16040468655) (lf 12396576851988690042896) (lf 139654017630382)) (node (node (lf 29139004465157) (lf 136354743648356) (lf 29139004465157) (lf 29139004465157)) (lf 66524279136297) (lf 16711885001) (lf 17114816731)) (node (lf 3394471143134332092428) (lf 9371806279240076607646) (lf 52232909938719) (lf 3178773)) (node (lf 127005875298439) (lf 119310502125705) (lf 9003074085041038983332) (lf 3178845))) (node (node (node (lf 9887797121271134789636) (lf 123157382692916) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879686289) (lf 5839151123) (lf 2023651)) (node (lf 14295408773) (lf 68723570860061) (lf 68725718605909) (lf 9445872513900345131196)) (node (lf 999903581552459918) (lf 55530236715013) (lf 122610245099679) (lf 3260709)) (node (lf 128104984289445) (lf 14631420108) (lf 9076843046387410583718) (lf 3342701))))) (node (node (node (node (node (lf 141838207991812) (lf 3342703) (lf 141838207991812) (lf 141838207991812)) (lf 1044928033423917192) (lf 6241755205) (lf 57731273498697)) (node (node (lf 112711552868493) (lf 138550545711156) (lf 112711552868493) (lf 112711552868493)) (lf 3959857203) (lf 981902380739747986) (lf 2056371)) (node (lf 117110136283269) (lf 11658617006051033448476) (lf 53332555767837) (lf 2089087)) (node (lf 1297054836638056464) (lf 11953940565911115702276) (lf 8265145767599913156766) (lf 3309863))) (node (node (node (lf 10000375941) (lf 136349106503696) (lf 10000375941) (lf 10000375941)) (lf 4094009357) (lf 1695823) (lf 136904835899561)) (node (node (lf 927837190414786694) (lf 126457259802696) (lf 927837190414786694) (lf 927837190414786694)) (lf 270246767524986916) (lf 51682885648454) (lf 16712130791)) (node (lf 1777801) (lf 139100905971869) (lf 139103053766813) (lf 141304359002361)) (node (lf 99517145063557) (lf 47833655336967) (lf 1153045214564942040) (lf 3277117))) (node (node (node (lf 1171591) (lf 139648446742556) (lf 1171591) (lf 1171591)) (lf 4228259887) (lf 16040714439) (lf 130307430383788)) (node (node (lf 3422724115) (lf 1753174) (lf 3422724115) (lf 3422724115)) (lf 34638307680295) (lf 15101272279) (lf 2056315)) (node (lf 18143888236565) (lf 17114325179) (lf 9298167940976408625308) (lf 3260675)) (node (lf 56628540203047) (lf 44535120453701) (lf 468429893160960036) (lf 3293511))) (node (node (node (lf 9731907717) (lf 109962437656616) (lf 9731907717) (lf 9731907717)) (lf 16040583343) (lf 123709085556937) (lf 1007667)) (node (node (lf 10182981046450943836164) (lf 139653412798566) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8254890043) (lf 6376087635) (lf 68727732019261)) (node (lf 990895282651873428) (lf 140750240579760) (lf 105785658228184424664121374) (lf 3195163)) (node (lf 26940786663461) (lf 7969930299079227113608) (lf 495453140528414790) (lf 3277151)))) (node (node (node (node (lf 9798992004) (lf 3277179) (lf 9798992004) (lf 9798992004)) (lf 483373) (lf 6241755149) (lf 57731273269289)) (node (node (lf 1171471) (lf 117659958689846) (lf 1171471) (lf 1171471)) (lf 3959840787) (lf 50583239802900) (lf 9224480056518695862450)) (node (lf 1761427) (lf 12685107357) (lf 68725718556749) (lf 69827176546398)) (node (lf 29140078370853) (lf 117111478853765) (lf 9371950412022486253726) (lf 3244331))) (node (node (node (lf 13221666949) (lf 92369446043676) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 6375989319) (lf 1049465172316979368)) (node (node (lf 44533509529617) (lf 139651399532616) (lf 44533509529617) (lf 44533509529617)) (lf 270246767524872212) (lf 51682885648454) (lf 17114783959)) (node (lf 50029859676187) (lf 69823216705591) (lf 139103322218701) (lf 17249067257)) (node (lf 125906229502117) (lf 12027736546106405347334) (lf 6913040483) (lf 3277119))) (node (node (node (lf 13356032135) (lf 109961766567966) (lf 13356032135) (lf 13356032135)) (lf 3154436111) (lf 1712209) (lf 69826438291503)) (node (node (lf 1269907) (lf 125359358771296) (lf 1269907) (lf 1269907)) (lf 34088619008038) (lf 136904298930389) (lf 8523833435)) (node (lf 33537319477269) (lf 12819226783) (lf 53332690001999) (lf 3178761)) (node (lf 100617059377319) (lf 468418346611163204) (lf 128108474179749) (lf 3244363))) (node (node (node (lf 11342585993) (lf 1376296) (lf 11342585993) (lf 11342585993)) (lf 26941189333009) (lf 941365585509941392) (lf 67076786634802)) (node (node (lf 99516339626131) (lf 138555109113976) (lf 99516339626131) (lf 99516339626131)) (lf 4501284810151336230938) (lf 14832853147) (lf 68727664902204)) (node (lf 52231030448159) (lf 17181409456) (lf 123710025162959) (lf 3178785)) (node (lf 3837174995301750325284) (lf 647245) (lf 131407277777123) (lf 3195235)))) (node (node (node (node (lf 2483200005) (lf 86871082516496) (lf 2483200005) (lf 2483200005)) (lf 1532077) (lf 14027432077) (lf 66527500509225)) (node (node (lf 9961593105863934074886) (lf 1490998) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12148170899) (lf 121510330785941) (lf 16712114357)) (node (lf 1499271) (lf 12685058221) (lf 105180088500219139439820828) (lf 141304358887615)) (node (lf 55528088969221) (lf 125907840311429) (lf 436900847076114464) (lf 3178801))) (node (node (node (lf 2617319431) (lf 116558702215196) (lf 2617319431) (lf 2617319431)) (lf 12684992677) (lf 6375989263) (lf 68726792429613)) (node (node (lf 114910844559497) (lf 126458065109076) (lf 114910844559497) (lf 114910844559497)) (lf 134702859460757) (lf 14967038151) (lf 2039929)) (node (lf 10404369013426366930962) (lf 69823216672799) (lf 121510330736797) (lf 17249050849)) (node (lf 1026919682631049348) (lf 127008023060679) (lf 1876069) (lf 3227973))) (node (node (node (lf 40134925950981) (lf 125354929586206) (lf 40134925950981) (lf 40134925950981)) (lf 11879702695) (lf 44535388905489) (lf 140203773452463)) (node (node (lf 29139004465171) (lf 138553498501216) (lf 29139004465171) (lf 29139004465171)) (lf 1107989974220161190) (lf 136904298930377) (lf 17114833147)) (node (lf 51131384569877) (lf 140200551833775) (lf 53332689936415) (lf 3211535)) (node (lf 127005875314855) (lf 114912455614661) (lf 8707908163813707907236) (lf 3178833))) (node (node (node (lf 7379454313395251101828) (lf 109963242962996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318524493969) (lf 6107603027) (lf 2007251)) (node (lf 12147990677) (lf 1548349) (lf 53332555817045) (lf 141304224653533)) (node (lf 423372451981025306) (lf 42336097181701) (lf 123710025097375) (lf 3178789)) (node (lf 3837174995301750308872) (lf 1695949) (lf 9076870068535266394310) (lf 3178861)))) (node (node (node (node (lf 9463472261) (lf 116557896908816) (lf 9463472261) (lf 9463472261)) (lf 4094042157) (lf 15906611405) (lf 136904835915977)) (node (node (lf 96217938927759) (lf 116561655005256) (lf 96217938927759) (lf 96217938927759)) (lf 1482805) (lf 9002984002601856041108) (lf 16443547861)) (node (lf 14429905055) (lf 16980091053) (lf 139103322218715) (lf 9445881521099733975230)) (node (lf 10773348927599370608644) (lf 1026937276964839556) (lf 141302345474265) (lf 3326259))) (node (node (node (lf 9597689991) (lf 126454307012636) (lf 9597689991) (lf 9597689991)) (lf 15906349229) (lf 14966989007) (lf 139104127590573)) (node (node (lf 936845489248256136) (lf 139652204838996) (lf 936845489248256136) (lf 936845489248256136)) (lf 1098977826827436180) (lf 136903762043093) (lf 1153058410315284696)) (node (lf 837756402579759250) (lf 11732696719070832476190) (lf 8265136760400524181660) (lf 3187075)) (node (lf 56628003282983) (lf 963883583378350214) (lf 59930430971973) (lf 3162439))) (node (node (node (lf 9731907719) (lf 138549069316126) (lf 9731907719) (lf 9731907719)) (lf 12819226791) (lf 12396644407632502292496) (lf 131407076245678)) (node (node (lf 46731190509573) (lf 138553766936676) (lf 46731190509573) (lf 46731190509573)) (lf 66524279119913) (lf 9150593986187843240136) (lf 17114816699)) (node (lf 121506572181645) (lf 12819341489) (lf 69825364418639) (lf 3227925)) (node (lf 819750800968704134) (lf 128106595147913) (lf 1892455) (lf 3244381))) (node (node (node (lf 86321394720901) (lf 125356405981236) (lf 86321394720901) (lf 86321394720901)) (lf 11879653521) (lf 14430150867) (lf 2023635)) (node (lf 14295670933) (lf 33538661785629) (lf 51133398294557) (lf 9445872513900345000124)) (node (lf 18144022470673) (lf 55531042086981) (lf 140202699612319) (lf 3309861)) (node (lf 128104447385737) (lf 1679437) (lf 9076870068535266164902) (lf 3211631))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3a47ac3a5094d 0x19e416148f780ce 0x4040d382b98572 0x23ee364871291f3) (w 0x11d425448fd866e 0x8dc11c816291ff 0x1bb4332848c9203 0xd1c1a8821a9207)) (q (w 0x241e3328712920b 0x2426031806b001d 0x1c02485c7310b59 0xaf2380c7050ce6) (w 0x160425c47058632 0x19ac166490d8d5e 0x156447e490f8bd6 0x175c33a85dc9223))) (q (q (w 0xcd40dd82c88baf 0x1ddc3c7819d0426 0x1cf43a1873f0e8a 0x9a405345dd800e) (w 0x1a0434585f8814f 0x19fc342871a84d3 0x1c4c33382ca9227 0x245e33684a8922b)) (q (w 0x24662ba856b07f9 0x126e25186770935 0x1bea251c2850595 0x123a48dc69b0dae) (w 0x3ec007491d88ea 0x1b24378491f81d6 0x248e088800e9243 0x11d425549258216)))) (q (q (q (w 0x24a633882bc924f 0x41c495c38f093d 0x1cd439c88d6925b 0xd141a7821a925f) (w 0x24c62d785e6868b 0x24ce26a84dd113d 0x24cc45584d31175 0x137426d88a29267)) (q (w 0x235426c88aa926b 0x1cac37f48ab926a 0x3fc24e49358dae 0x1a9437e88f2926f) (w 0x23b249cc6bf0cf6 0x24f635f893b8d4a 0x1b1636286710d85 0x24d249fc80d0f99))) (q (q (w 0x169a4a0c31b0d3a 0x25162bc89438e62 0x22ce45184d31165 0x22cc26c84d1113d) (w 0x251e31586c49167 0x174a4a4c6690b8d 0xb6c155494b8c52 0x253e1db85fc929b)) (q (w 0x1c3a4a8c6910d7d 0x255625389538cca 0x23624abc3890931 0x1bf24acc8af09b2) (w 0x1a8c49b495b8dae 0x1d9e406876692bb 0x20da4afc1a10435 0x86a4b0c83101fe))))) (q (q (q (q (w 0xe2424d496384f6 0x259e211870292cb 0x221a4a6c2851299 0x22324b4c6970d22) (w 0x1b024b5c87501fe 0x25be315896d8d56 0x22ea4b8c6870df9 0x22e24b9c6910d36)) (q (w 0x1f4a4bac88301fe 0x84c1fa87930fd2 0x25e635486be92ef 0xaf24bdc6ab0d7d) (w 0x10e44aa497d852e 0x18ac36044338866 0x1a7418d86fe8873 0x25fe1a9836c92ab))) (q (q (w 0x1e56109874d0f29 0x171a4c0c47f0939 0x1b6c10d49838cd6 0x3dc07c8878930b) (w 0x1a6c24e496192c2 0xa4c15e49878a72 0xfa420883ea9313 0x2636117821a9317)) (q (w 0x86a4c7c3270579 0x18cc380435586aa 0x264e23a84909323 0x84a4cac6cf0e25) (w 0x1a9435f47938f26 0x1c7c133865e932f 0x1bea4ccc6dd0e36 0x684105499b8cf2)))) (q (q (q (w 0x241c254499d84f6 0x2686087800e933f 0x3dc09449a38232 0x268c4928852934b) (w 0xa4c34e898e934f 0x26a6086800e931f 0x26b644e89ab822e 0x1bc24d7c32106dd)) (q (w 0x14dc4b249b18a1a 0x26ce34a86c092cb 0x26d612f825706c9 0x26de07a80e9001d) (w 0x24244dcc0f50251 0x19224ddc10d1356 0xe342ec49bd8836 0x270618182a6937f))) (q (q (w 0x19441fa893f0ffd 0x270e36b871a927f 0x1e3c4e2c8090e85 0x8ec32449c7800e) (w 0x82a4e4c5d30bb2 0x272e32482350476 0x273618a83250435 0xfd400389c50f9d)) (q (w 0x273e4af82be938b 0x27224e8c1ad057d 0xa1415349d38732 0x275e40487ce93ab) (w 0x129a4ecc293057d 0x149c27949db8aa2 0x18f42e949dd8276 0x278614282c893bf)))))) (q (q (q (q (q (w 0x1d2a4f1c1950b8d 0x8d44de474b8e9a 0x6a42ea820b0bb2 0x123433485c28e9b) (w 0x279e14c868e93cb 0x7ba4bec0ef12f9 0x1b2437649e9832a 0x141c070848e93d7)) (q (w 0x27be19b871293db 0x27c60ca86150b8d 0x1b1433984b10e35 0x1b7c10d44b18d7a) (w 0xdb418e834493e7 0xc3c1b449f586de 0x12324fbc21b068a 0x1d0c00349f986f2))) (q (q (w 0x1a4c2e947458e8a 0x21dc1bc887e93f7 0x27fe3ca880693fb 0xaea500c4090dd9) (w 0x74c10d4a038526 0x22a44f8886e940b 0x281e13f80c093e3 0x84a504c27f06c9)) (q (w 0x1cbc47649c7938e 0x1e3e3c782129417 0x283624786650dd9 0xfd2507c6630b85) (w 0xc3410d4a118f9e 0xc8c189821a9427 0x1a1c17889ce8627 0xc8e33286f085e3)))) (q (q (q (w 0x4ec27949cf891a 0xaf250ac6dd0afe 0x8dc15e4a17805a 0x286631f85d4846f) (w 0x123250dc6670e25 0x1cf40034a1d8a06 0xd3438e473d8e7e 0x287e1b8848c8e7f)) (q (w 0x276a510c6d70e39 0x141c4194a2388ea 0x289e14282cc944b 0x12ac514c66d0599) (w 0x28b61cc85d89457 0x1bc2517c33710b5 0x28ce1548a318cce 0x21a6434855110e5))) (q (q (w 0x28d6241829b0d1d 0x2e405f808508d9 0x1af439a88ea946f 0x28ee39a86bc9473) (w 0x23aa51ec5071239 0x1a9c2f98a390d22 0x28f60708a3c9473 0x1b024d9c4d51365)) (q (w 0x105c2364a3f8996 0x1272236c0bf0172 0x4ec0b34a418a72 0x290e26e86c08277) (w 0xc0c522c0e10551 0x11d41d084aa948f 0x1a5445c88c71493 0x282c488885a9497))))) (q (q (q (q (w 0x225c51c8a4b022a 0x20343c682129473 0x292e4ff86508f1b 0xe8446385590959) (w 0x6042cc4a4d8236 0x216c5268a0a949f 0x292a51cca390226 0x26ca526c42d04aa)) (q (w 0x288c45c4a518d4e 0x17cc35389b30742 0x17cc3538a3f118e 0x4a251cc8ed1472) (w 0x13744dd4a3f80ea 0x295633284a694a7 0x1b0251cc72f1471 0x276c4764a578d2e))) (q (q (w 0x296e18b8a1294b3 0x132c1d08a23118d 0x111438d88b911da 0x19cc26584dd077e) (w 0x1a9c4d986bd0d86 0x28e42fa85f3009e 0x28e626d86c49447 0x11141df4a5d91b2)) (q (w 0x12c433984dd0e36 0x13c52e86bd0d86 0x288c2fa85f30d4e 0x17ce26d8a568963) (w 0x2362361c3710935 0x29762588a230e72 0x297252fc47f093d 0x1712258c4b10e5e)))) (q (q (q (w 0x29861558a5d8cd6 0x384531c5131239 0x299e19b82d094cb 0x284a534c2610151) (w 0x6d24e8c2bd13a2 0xdbc0808a13845e 0x29ae18c82bd0576 0xb40da822f06dd)) (q (w 0x19a42f34a6d857a 0x9e452d4a6f8956 0xaea538c36d06d2 0x1a04539c6fd0b9a) (w 0x1a5c36286bf0cf6 0xda431f890494eb 0xdbc13e890494ef 0x13144bc4a7986d2))) (q (q (w 0x1a1c11782ba92f3 0x2fa53dc2350dfa 0x144c2474a7d813e 0x4b4097897694ff) (w 0x1a5426786be825b 0x18642d985fc9503 0xd2410d4a838d4e 0x86a543c343150b)) (q (w 0x8c41404a898cae 0x2a3639c89789517 0x15bc25c4a8f8d2e 0x8c4187821a9523) (w 0x280a549c36d06d2 0x12e250bc293142e 0xae254ac4850ad2 0x86a54bc36f045e))))))) (q (q (q (q (q (q (w 0x1c7a54cc30f063a 0x14840a14a9b8af2 0xdbc119816302d2 0x1b2428986f0953b) (w 0xa540da82ba953f 0x29b415d4aa1842e 0x2a8e223866094db 0x2a96326864f12ed)) (q (w 0x17e2553c6690bd5 0x8c15f4aa98b66 0x23f2555c0fb0252 0x2aac4924aad8ac6) (w 0x28e639c8a38955f 0xdb41b783491531 0x2ace23385ac9563 0x4bc2754ab58a5e))) (q (q (w 0x124e1bf8492825f 0x2a9255bc6370de5 0xa2c1684ab9825e 0x158c2f48ab71572) (w 0x124c557885b066e 0x3544ba84750a26 0xbdc18b81b5057e 0x29ac53686c91082)) (q (w 0x189446d88eb0b5e 0x180c39c81e51152 0x19c43408aab0386 0x29d453642d189b6) (w 0x7941688a6b8636 0x1a0433884db0e72 0x231c1d282d19106 0x1ce416c893d0d52)))) (q (q (q (w 0x225c33884db1472 0x11ec097493d8d56 0x29b63558896825f 0x1a04338873914d5) (w 0x17ac3358a6694d7 0x70c352860311da 0x299c557885a94cf 0x299e26d86710d02)) (q (w 0xf1423a89fd0921 0xb6453388829573 0x24f651c893d14da 0x169a533c305156d) (w 0x2ade2b48a6d8a42 0x19ba55dc563095d 0x20243a180070512 0xff427083f50f9e))) (q (q (w 0xeb41f3846108ce 0x124c55d83a10756 0x16bc1a688ed0d92 0x124e070851308ea) (w 0xdb416b825703c1 0x44094802f0926 0x45c420885b1212 0x231c089810d1356)) (q (w 0xb6444b811b1376 0x220c47588db0c5e 0x1a4433c81e51172 0x1afc34b86950d26) (w 0x782249c4db0e72 0xb5c12b84e1822e 0x1f3e03589b88e87 0x124a4ddc303153d))))) (q (q (q (q (w 0xe72249ca39127a 0x127c29485cf07c2 0x3fc49b8129057e 0x225416c88811556) (w 0x1afc33f86810d56 0xf8626d86c50d2a 0x22045578aad10b1 0x239c462889505b2)) (q (w 0x1a0435286a90d56 0x20fa49bc4db0ce2 0xd3452988e71376 0x18bc44082d9112a) (w 0x24dc35f86930d2e 0x22dc26d86c503ca 0x22521f0c73907c2 0x1d0c49ec88105b2))) (q (q (w 0x24dc35f86790d2e 0x1ce40f283e106da 0x29ac49e43e189b6 0x239434886bf0d56) (w 0x1ce424984db07c2 0xb6444b449383ca 0x1ce435f86971106 0xb5a49bc6a709b6)) (q (w 0x17c61a6871d0be2 0x222454c8a9f1061 0x1a5c34a896910f2 0x23fc463487985ee) (w 0x158c42f493d9172 0x20b24b4c8cb11e6 0x231c2b1885114ca 0x4a40b0896911da)))) (q (q (q (w 0x15242d585a7016e 0x46c1408879127a 0x44c16b823103b6 0x1a440f2836d06d2) (w 0x19e449b85f10d2a 0x136c36286bf0ce6 0xab205bc6a70e72 0x210407089f10cd6)) (q (w 0x5860f2819506f2 0x58243cca651079 0x22e445488410606 0x86c54c8a9c82c3) (w 0x22d443c88c2927b 0x26dc49e416182c2 0xd2c086811702c2 0x23fa0b0c3490686))) (q (q (w 0x58445e88cb12d2 0x1a54348861f0c32 0x2dc1a586730be2 0x1afc33c89370236) (w 0x1a9c26d87390d8a 0x1ce435f86971106 0x1b0205bc4db0d4e 0x1a9c30c81618d26)) (q (w 0x230e07b82b890f3 0x124a49bc04d0c01 0x95c1b640b7816e 0xc5c52d83450927) (w 0xdbc13e8344927b 0x27c13549bb86d2 0x296c49e834504f2 0xdba49ec9bb062e)))))) (q (q (q (q (q (w 0xd444828a5b04fa 0x1a1c15e49f194e2 0x8d41b74a538dfe 0xde4289848c94d7) (w 0x2aee0ed82d6955f 0x12b255ecaa70955 0xd0c10d4abf874a 0x1ac41a682d69583)) (q (w 0x2b16026800e9587 0x8601080230571 0xaf427081dd123d 0x2172270c1e50526) (w 0xb7444b4ac7955a 0x2b2e02581de9593 0x13860f289b509c2 0x2b361b6825714b5))) (q (q (w 0x229a567c04b123d 0x2052568c6170c1a 0x22a402c881f0a26 0x2b4e476892103e2) (w 0x232c4728abf1159 0x2e45688ad312d2 0xa401184d109b2 0x9840ed89ab1556)) (q (w 0x63414981b904ae 0xbdc52d811b0226 0x2b32568c3190636 0xa4c15f8ad10e62) (w 0x2b3c47482dd112e 0xb5456544e189c2 0x158c47d42d584be 0x22dc23a88c4959b)))) (q (q (q (w 0x231c1d288a8959f 0x79416a84e095a3 0x2b4e1498ac289c3 0x22ec45f82dd111a) (w 0xb74569888e95ab 0x2b5423a88c9119a 0x26ac09289d095a7 0xa4c4e8c2d70692)) (q (w 0x2b5e26388c695ab 0x214456cc563157d 0x1ad45678adb8226 0x22cc16e888d15aa) (w 0x2b4c56b84751176 0x2b3e26384d10b22 0x20b2569c73711d5 0xe942554ad594fe))) (q (q (w 0x2b0c45788e715af 0x2a7c41a4add8526 0x22ca56fcad7115a 0x22da56dcadf15b6) (w 0x2b6c472883f153e 0x1c1417b831b15ba 0x13442c88125057a 0x13841498acf09b2)) (q (w 0x2b3c35a89d0959f 0x2632270c4e10526 0x1142fe498d84b2 0xb0c14a898c93a3) (w 0x23a2161c36f057a 0x131c46384e11592 0x23ec2b18ad489c3 0x2b344284acf88ea))))) (q (q (q (q (w 0xa4c55589aa959b 0x2b6e07f849e95ab 0x23a256ec36314f9 0xaea56fcac9016e) (w 0xafa570c6750d16 0x2b6a571c6750d16 0x1c72572c6a308fe 0x2b9e482836d04ba)) (q (w 0x1a574c4150b59 0x1ec096474b8e96 0xc140bf815902ba 0x5dc0498091025a) (w 0xf5203dc17f02f2 0xcac1b4409180b2 0xb5a096c2f70127 0x2b520acc3490926))) (q (q (w 0x26320aecadf0ce2 0xdbc15c81778686 0x5740ac8a5b06d2 0x2b7a0aecadf0526) (w 0x3ec4d5417f95aa 0x57656f815d15ab 0x1cfe33986710e7d 0x23b4575ca9f1081)) (q (w 0x2bbe30988da95db 0x2bb617b831915d9 0x22e457680211355 0x5743988ad50252) (w 0x2b7c0bfc17f0d46 0x23b456788c695e3 0x22c456688be959f 0xae406a80f7159e)))) (q (q (q (w 0xd341a58343131a 0x296c1b4836f0656 0x2b36338829302b2 0x2b3e17b831915d5) (w 0x2ec0a083fb14d1 0x26d410d828105ea 0x5a4543836505ae 0xa4c15c81ad0052)) (q (w 0x4344d58aed14d3 0x7940898117024e 0x167c2d188b9024a 0x19c43398acd0e62) (w 0x2bc426884c709c2 0x23aa566cadf016e 0x2b340ae84e10d3a 0x5765668ad3016e))) (q (q (w 0xdb418683171509 0x1ce447444e186de 0x2b3626d88e8950b 0x23aa569caeb1171) (w 0x9b4270873702fe 0x2b3c534417f82ba 0x43408b811303ca 0x49447686730ce2)) (q (w 0x76c45b4adf824e 0xd8452d8abf05ae 0x22fc4288a690ac6 0x19cc56f88b31162) (w 0x44c14981e50ce2 0x4340938125022e 0xd8613684e11356 0xaf447682f715a5)))))))) (q (q (q (q (q (q (q (w 0xa4c09283610e0a 0x168c2cf87310b22 0x9b426884c709c2 0x1cdc475817f02ba) (w 0x4960ae826d09c2 0x23a20bfc69711d1 0x2a7c45d436192f2 0x249a270c84311e2)) (q (w 0x22ce45c88c715a2 0xafc1f081b50c4a 0x1afc34086a71556 0x5fc1b084e10d8a) (w 0xdbc17b8319062e 0xd860ae81e504da 0xafc270c5cf0369 0x19fc340849f1556))) (q (q (w 0x79447486c50d7e 0x29a6136836f062e 0x5fc534890506c1 0x9b41b7831706da) (w 0x2484478417f82ba 0x210c45d89050a26 0x225c16888c686c3 0x23b414f88b3078a)) (q (w 0x1afc35286a707c2 0xadc1b086c512f2 0xbdc092817f01fe 0xdb41b783170632) (w 0xc6c475815d04da 0x2a140ae826d06de 0x4960928ac9159a 0xafa0aec35706a9)))) (q (q (q (w 0xb5a0bfc6a10362 0x16bc2f442b784c6 0xd5635a8aba85a3 0xafa1b0c3bb07d5) (w 0x240914237846e 0xa40b443e18016 0x22ce2d785ea87d7 0xafc24f838d0369)) (q (w 0x29a639c897a92f3 0xd141b64a858d2e 0x2a1626d8a849577 0x49609282df1105) (w 0x86a564c25d13e5 0x23a2566c31f0622 0x38453f4125824a 0x85410c832895a7))) (q (q (w 0x2b3412e8a2095bf 0x2bb6343871c95d7 0xd341b6815904ba 0xda4545836c95e3) (w 0x127a545c34d15e2 0x2bce0948af1804a 0x2bd633f867101fa 0x21d205bc0b70249)) (q (w 0x2262092c88505ba 0x49609282df05b2 0xe141fa89d70f6d 0x275e30b88a8910b) (w 0x2bde37d86830bb5 0xb0e18d82c306d1 0x1c86390867b0e45 0x1c8e456837911bd))))) (q (q (q (q (w 0x2be614982970245 0x2bee01482390369 0x2762053c44b014d 0x1304572444b8d2e) (w 0x1c1607b870493b3 0x26fa494c6811251 0x1a6450c49bf8d3e 0x28b634f8a2c9433)) (q (w 0x2bda56dc6a315b5 0xc9453d4ae58d32 0xbc633982f0864b 0x274a219c55f0865) (w 0x143452749d38d3e 0x2bae1b18aea94f7 0x17c2097c55d025d 0x1a5c3a645f18d62))) (q (q (w 0x2a7610b8a9c8e9b 0x1a3a4c749000d 0x1d1c00347418e82 0x1d1e3c58212800f) (w 0xa42109c7910425 0x1e74148478b8f36 0xa463cf82908f23 0xfd23cdc7cb07e9)) (q (w 0x1f441fa479d8f9a 0x1f2e3e983f48f3f 0x16c21fac7d507e9 0x1fd42d847cd8fe2) (w 0x1f4e3f785b08fa3 0x16c23eac7f30b61 0x203c36a45b18fda 0x1fbe40986d48fdb)))) (q (q (q (w 0x1efa36ac8110da9 0x202c3a347bf9016 0x1e6e405879a8e8f 0x1de22d8c80b0b61) (w 0x20343d14779901a 0x1d0640687408f47 0x1f4a3cec80d0f39 0x20243a847d3901a)) (q (w 0x1d7e404875e8ea3 0x1e123bdc8090ef5 0x20243db47859012 0x1f0e40487c28f6f) (w 0x1df23e6c8090f99 0x200c3dc477d9006 0x1f1640187c48f73 0x84a003c803000d))) (q (q (w 0x200c3cf42139006 0x1d8e3f487628f3f 0x1dca3b5c7e90ed5 0x1fa43dd47738fd2) (w 0x1f1e3f487c68f77 0x1f2a3a4c7e90e91 0x1ecc3d847cb8fd2 0x1d6e3d9875a8f63)) (q (w 0x1db23c0c7b30f01 0x1ecc3c4476d8f66 0x1d963d987648f13 0x1dd23d4c7b30f51) (w 0x1ecc3cc47758f66 0xa463d982908f33 0xc923d9c697142d 0xd7c57543258d3a)))))) (q (q (q (q (q (w 0x1d36313874c86bf 0x29823f4c31d1539 0x18cc2ed47f1832a 0x127c27a86890dea) (w 0x17223f9c69f0936 0x260c15347f5832a 0x8c0da4803832a 0x17f2404c2bf046e)) (q (w 0x20360eb880b8d6a 0x191c407c23f0dfd 0x204e16d84a29023 0xa141544a17866e) (w 0x3a54ec2db14c3 0x2bde0768aeb81fa 0x171c110840912ed 0xe944404afd8b8a))) (q (q (w 0xe9c3a24aff90ee 0x12a4256847d1603 0x15842ae87ca9607 0x23841bc88ae960b) (w 0x2c2608b800e960f 0x222a585c1a7057d 0x227a586c8930c22 0x238a45ac8b50c22)) (q (w 0x204437d4b0f8c0a 0x2c46241800e9023 0x106c4084b1392ba 0x8c45644b158932) (w 0xdb2564c7210463 0xd7e566835f06a2 0xda413c827d1581 0xd241b64ac186de)))) (q (q (q (w 0x2c661b884a0962f 0x2e258dc35f06d1 0xaea58ec25904ca 0x2a8414a8b1f805a) (w 0xc9412c821b1543 0x2c86161836f06d2 0x2c8e15c8afb02d1 0x2c962e286630dd9)) (q (w 0x2c9e23c84771389 0x19a415c818d0b8d 0x2ca624a848d01aa 0x2cae20f823b0c8d) (w 0x1a0437e86ff0576 0x8d44c24b2d8cf6 0x1afa4c2c7010dfe 0x2cbe3548695097e))) (q (q (w 0x2cc60df81c5138d 0x2c82599c6d70e3d 0x6d2590c31b0d3a 0xaec15e802d0476) (w 0x2cd638086ff0d0e 0x2a8614a8aa10579 0x2cde13e82790435 0xb424cac54d1329)) (q (w 0x12144ee4b398386 0xb2a2bec6d90afa 0x15342cc49dd851a 0x2cf60e681ee9677) (w 0x264259fc6af1665 0x8441a04b4189ea 0xd4c426433d867a 0xd344304341913a))))) (q (q (q (q (w 0xff21a0c3410696 0x288459f84490af6 0x2d1633682ca9687 0x2f25a3c5b90cdd) (w 0xd4c59f4b498142 0x2cea59fc72b0b06 0x10740464b3b89f6 0x106c018839c9697)) (q (w 0x2d3e0e185ea969b 0x2d4619b85590e29 0x1bfa5a9c3b507cd 0xec44864b55883e) (w 0x255e29a895696af 0x2cca5acc1c10599 0xd2c1b24b5b8e56 0x2d7e198871296bb))) (q (q (w 0x2d863a387a1060d 0xdbc1b2834d0e75 0xcfc10987ae96c7 0xe725b2c2e30f5f) (w 0x1bc25b3c41d0056 0x2dae17e8b698d9a 0x1c42496c6a31259 0x256a5b6c2470496)) (q (w 0x1fdc31d4b6f8e56 0x2c1c2464b718f36 0x9cc3a3879696e7 0x2dde00c85c896eb) (w 0x11745bcc79b0fad 0x2dee19782c888bb 0x2df635983b70971 0x2cca5bdc28b16f5)))) (q (q (q (w 0x9141674b7f86b2 0x91c1644b81848e 0x2e1610f86f49707 0x279631a837f13c9) (w 0x18d42008a0f0dd9 0x92c12282d0970f 0x2e2e2d785c49713 0x2e3618d83191089)) (q (w 0x2e3e34e831b1311 0xe0a5c8c58310bd 0x2e444794b938802 0x2e56176833e9723) (w 0x28425bbc19716ed 0xc6c5014b9788a2 0x10342e44b998d3a 0x1cac4764b9b880e))) (q (q (w 0x12825cfc8eb173b 0x18cc37d4ba188fe 0x2e9631b85c89747 0x166c5d3c42d0e1d) (w 0x16ec3374ba98aaa 0x283c37745bb8dca 0x2eae018800e941f 0x5d25d6c5af0cdd)) (q (w 0x7ca124c2470492 0x8845c24baf802e 0x2ec64008650970b 0x150a5d9c6d10e21) (w 0x240a5dac49f0832 0x18e2481c401080a 0x25e25dbc7cb0ff6 0x1a8c14b80f3046e))))))) (q (q (q (q (q (q (w 0x11dc2464979925a 0x14ec29383fc9773 0x12f423f8b7c9777 0x127c20c839c96fb) (w 0x2c0798bbd893a 0x15542a687ca81e7 0x2efe393895a8a9b 0x296a5e0c4470e49)) (q (w 0x26ec49e8a7104ce 0x2f0e34382be927b 0x2f163438b2b0df9 0x2f1e59482f7139d) (w 0xff25e4c3190571 0xe7c1f44bcb8762 0x98c0ef4bcd9316 0xaf20efc5fd0bee))) (q (q (w 0x2d545df4b1f963e 0x2f46364870e979f 0x170a5e9c08502d1 0x1fea5eac3750c6a) (w 0x2f5e31c83850f76 0x2f6624782290032 0x2f6e21684290bcd 0x12e20e7c1cf05ad)) (q (w 0x12c42fc4bdd8af6 0x12c635287070bee 0x50a5efc4470781 0x132c35f4be1819e) (w 0xfe42a04be38d52 0x3fc15e45418a8e 0x2f9622c859a8a8f 0x2f405f801f0119)))) (q (q (q (w 0x2f9e23085aa803f 0x1ccc4a84be98aee 0x1cb6396899692a3 0x9c210815f0119) (w 0x57e05d80bf0466 0x4a2119c695093d 0x2a5a5f5c06b01f6 0x2a5e3988905062e)) (q (w 0x1cdc161c69d0585 0xdb412e8a5a97db 0x136c355895097df 0xd343588b1a97e3) (w 0x172e2e588109637 0x27425f9c37907a1 0xc043c740438086 0x265e397899693a3))) (q (q (w 0x1afa5fac6ab1365 0x14342cc4bf78e6a 0x29ee2ac8a7a97f3 0x2c6a5fdc5050b31) (w 0x1cac5104b1b8e56 0x2ffe033812897fb 0x17c408b826303c1 0x19cc33c86c505ae)) (q (w 0x1aac4cb872f0e7e 0x1cfe3488bf68be3 0x2fde18e8ae71531 0x3a600c62502c1) (w 0x9741404c0381d6 0x301e2a988fe980b 0x1382604c4f50b31 0x10409444e18062))))) (q (q (q (q (w 0x4a2605c00f0083 0x1ed41c24c0d804a 0x8dc0da4c0f8e7a 0x1c4a609c2bf1823) (w 0x1a8c15e4c158da2 0x2a9e55388f4982f 0x17e260cc6a70d79 0x27ea511c5f71446)) (q (w 0xada4fdc6190b66 0x3bc00742b784ce 0x306e0ee8a8281df 0x2b0a60ec4490cbd) (w 0x2bb60ed865715da 0x27d20f0c04b03c1 0x24d260fc30f166e 0x1af2610c3210a72))) (q (q (w 0x10ea611c6a70c32 0x307c4dd44338866 0x1c8412e8a988877 0x26ee4fa835306d2) (w 0x171a11bc23709c1 0x2cdc1b244e186f2 0x30964a08870983f 0x1262613c72f0e3d)) (q (w 0x23fa614c4cd071a 0x5dc5014c2b8ac6 0x280e1bc849482ef 0x1c42077c10101dd) (w 0x139c24741018d92 0xbcc4c644e789c6 0x169a616c36f06d2 0xbc24e4c2f8e72)))) (q (q (q (w 0x1a44dc4c318932 0xaf414b8baa9867 0x30d62508bab8572 0x293a617c4db185d) (w 0x13444ae4c378aa6 0x40c1c7849a92bb 0x19541d985f69873 0x6a415c4c3b8d5a)) (q (w 0x30fe2ba8720987b 0x1fca620c23b0365 0xc8437f47f3871a 0x30b661682b89887) (w 0x1c82622c38d093d 0x14e43814c478af2 0xc7c37e4c498d36 0x312e31f86990dae))) (q (q (w 0x2f8a626c4650b55 0x314639a8c4f8d22 0x1aea629c4d50e7d 0x106424f4c558d4e) (w 0x2ed424e4419893a 0x315e0348128976b 0xaf262cc3bd1219 0x186462a4c5b8d2e)) (q (w 0x3176294849a98ab 0x191a62fc04d0971 0x19040d94c618836 0x10e626e84388c83) (w 0x3112631c0610411 0x1a6c4ab4c458d3e 0x1a6c07c8a4092af 0x31961a283649483)))))) (q (q (q (q (q (w 0xb0a633c3030551 0x134c51f4c6981fe 0x31b6574870098d7 0x319a637c7370b4d) (w 0x1692633c28505b6 0xc6461e4c7188ce 0x31d606a899298e7 0x31de07f838d0935)) (q (w 0x31e6102825f06d9 0x176263dc4831889 0x15dc2d24c7d8b66 0x31fe13f836e8aef) (w 0x1c82610c69b1841 0x1bea640c43f0882 0x104420a84990d0a 0x18ac51c4c838d36))) (q (q (w 0x321e05b886f190b 0x1afa644c6c90cdd 0x121462f4c8b8d2e 0x323e31086c0991b) (w 0x4a2648c3c10971 0x11fc5ab4c938982 0x325607b816696af 0x123263bc4d318ed)) (q (w 0x13044c04c978a0a 0x31042e9498181fe 0x310633b86890bb2 0x31ea64cc1d7040d) (w 0x6e42f54c7b81da 0x1a5426a86be9937 0x170c27a8ba2993b 0x327e39c86be9747)))) (q (q (q (w 0x328607f86a3057d 0x28e22c5c3f90b15 0xbc0944ca38c3e 0x1aac64e4ca5804a) (w 0x32a607f8b8e994f 0x300626e86ab1801 0x1a840d480eb057d 0x32b648b82cc9957)) (q (w 0x596298808502c9 0xaea657c25d0cc1 0x258a658c1a9052a 0x1ad416b496384ea) (w 0x137434886c09967 0x138c1fa4cb58d4e 0x1ad44f34cb7881a 0xcbc19a897693cf))) (q (q (w 0x32ee01881b29973 0x1d2a65ec5b31019 0x273a65fc0db01c6 0x119c1fe4cc18a0a) (w 0x182c4714cc388c2 0x14dc29283fc998b 0x1abc2428bdc8a6f 0x331e39a82c297bb)) (q (w 0x1b244d8c3031361 0x332e18086f09993 0x166a666c4d30251 0x32f2667c4590306) (w 0x2d640ce4cbd8c3a 0x1e4c3c787490ef6 0xa9c11286f499a3 0x1a1c0ac4cd38602))))) (q (q (q (q (w 0x1cc41b48a9917ee 0x12aa5fbc6b1069a 0xeba66ac2cd007a 0x11d456b4cd78852) (w 0x336e07d817e99b3 0x1cb20e7c349039d 0x135456d472d89b6 0x1a8c0838b0a99bb)) (q (w 0x2c2e3988368820f 0x337e39285490951 0xb5a554c1db1551 0x338635a81db0692) (w 0x1bf24a9c9530951 0x2862671c52f0c8e 0x12f46224ce5835e 0x10241e744bd88fe))) (q (q (w 0x33a634b8be299cf 0x33ae32585490e41 0x2412676c41b0735 0x15443874cef862e) (w 0x141448e4cf18d92 0x33d6356871e99e7 0x2f1e1bc8611178d 0x25e267bc0ff18d5)) (q (w 0xc3465849798906 0x1d41054cf98d42 0x17e422383be99f7 0x174a67fc80d19fb) (w 0xa6416b4d01882a 0x135e26b86c49a07 0x191a682c2f71321 0x28fa120c4230482)))) (q (q (q (w 0x14cc37f442389b2 0x342626a86c49a0f 0x1b0a685c6850941 0x9dc53e46c381aa) (w 0x29f621f85ac84ef 0x146a686c6cf0cdd 0x19944ed451b8806 0x2aa25d4cba90852)) (q (w 0xbdc5a04aa98d6a 0x24ae23f892a9683 0x2d9a636c52f18d9 0x12740b4849b0d3e) (w 0x344617b836e9a1f 0x312a5dfc691177d 0x134c63d4c4b8e56 0x2606351898098f7))) (q (q (w 0x288a459c6051165 0x1a7c6144a238d4e 0x320e2098c829853 0x2c7a613c6a5184d) (w 0xc6464a4d138d2e 0x32d630f8cb4992b 0x2e2a658c6a11961 0x1a8c0794b8b8c0a)) (q (w 0x2f3e36b8bce81e7 0x2cd2596c6711659 0x154447f4b358d3a 0x30d63518c349a2b) (w 0x2bb263cc27518f1 0xfec2c64aed8d6a 0x19f42ff45898b12 0xa5c655458d8bf6))))))))) (q (q (q (q (q (q (q (q (w 0x17fe3048b388bf7 0x2f3a079c48301e5 0x143c4f247278e4e 0x2bb61ab8aec93cb) (w 0x240a59cc403170d 0xbc5e649038a1e 0x6544a64b8787d2 0x13dc28183f4979f)) (q (w 0x278e2d789e289ef 0x200c4fc8b410fe9 0x5a2655c61105be 0x345e38082418482) (w 0x19c432a85750e35 0x70c5134d198ce6 0x211c3828888944f 0x18e268dc6810d4a))) (q (q (w 0x19ba68ec7470fee 0x66c1554d1f8fa2 0x348e23a89f89a43 0x1bec692c4f5091d) (w 0x34a60e182cc9a4f 0x1a0456d82371941 0x135407f86bf0cfe 0x2dfe3588b7e846f)) (q (w 0x34ae17182e50591 0x173e01885cf0739 0x179a696c061001d 0x33d2697c5af074a) (w 0x123a67ac6d70e56 0x44c42f4d318cd2 0x81a69ac89b1a67 0x4220eac06103aa)))) (q (q (q (w 0x159a69bc00d0012 0x34ee3ce8d398fca 0x303c1fa84fd0919 0xa341664d3d8e96) (w 0x143c500848c9a7f 0x1cf43ae80e49403 0x350e10e819e9a83 0x2ffa6a2c27108bd)) (q (w 0x30446504bff81f6 0x4a2608c0ff0d46 0x3fc62b4d4789a2 0x352e4b1836c9a93) (w 0x11646a6c1850b39 0x15fc1fe4d4f8a1a 0x1cec392857f8b0a 0x35461f0831b1a96))) (q (q (w 0x258c6a9c2630405 0xe546a84d5594b6 0x355434386810066 0xa4c1f08345052a) (w 0x69c15c8317020e 0x296c130817c8067 0x10842a184ed09de 0x80c019802b0942)) (q (w 0x1a343518d4b06c6 0xa4c1f08345052a 0xc5c18d8319020e 0x130426a81a70572) (w 0xce07f80691a92 0x134300862d040d 0xa5c6aa800f0096 0x1a8c15f8ae30d02))))) (q (q (q (q (w 0x23ec4764107861a 0x15642a988cc84c3 0x214c2a888609a93 0x9844754d499a92) (w 0xdb419582619a92 0xdb26a8c6ad0e76 0xbc413386570e76 0x18b46a8868f0c02)) (q (w 0xac418d86a303fa 0x3546186896285e3 0x9826aac50d1241 0x17bc135832b120a) (w 0x318c17885b514b6 0x12c023804d1aa2 0xc6c18b84c10222 0x134c26a8127020e))) (q (q (w 0x231a023c0ff0066 0x60428685990aa6 0x22a2083c85b1082 0x23aa130c8db0c22) (w 0x3c0858107820e 0xc6418d84c1008e 0x44408340478066 0xcc0238483001e)) (q (w 0x11e18c831b0982 0x3c02589630405 0x49c02385fb0352 0x2092023c30d0066) (w 0x41e454859d08b2 0xa5c135cc63001d 0x9d407f86a3057a 0x17be32b872485e3)))) (q (q (q (w 0xd940918267126d 0x26d4178862d18ca 0x1304269803304ea 0x1a044c48c3d09aa) (w 0x1a8c15e82970d16 0x3fc02382b90342 0x68415e82950436 0x1a8c07f80470572)) (q (w 0xbc619b899e808f 0x74410149378ac6 0x11e02388d2933f 0x3ca6a8c10b001d) (w 0x31ac1ce4d578bf6 0xaf43468419093e 0x356607f86a3187a 0x3fc6adc1ff0251))) (q (q (w 0xcc1354d5d808e 0x357e0fd812884d7 0x824135807501e5 0x3fc0238d5f0352) (w 0x3cc0fc812881e7 0x3ce02380ff1aba 0x1844b1899f0435 0x3cc15f8297001e)) (q (w 0x1a8c6ac8317061a 0xce023803301fe 0x11e40b81851059 0x11c0c081831029) (w 0x1ab45448600808f 0x7e622c88a881e7 0x2a6a135ca7d0b4d 0xedc54a481786a6)))))) (q (q (q (q (q (w 0xcdc167499f8d66 0x1b3c2ad870e94fb 0x2a6e3e483ae9513 0x35662ad855f12ed) (w 0x3576235846507f9 0x1bea6afc72916fd 0x16626b0c8110c7e 0x25b26b1c59b0806)) (q (w 0x135445c4d658c4e 0x146c3cf87e09acf 0x75c30e85f88a37 0x18ac67d4d698b66) (w 0x22b422c882899f7 0x35b639e874e9ad7 0x35be0ce87490efd 0x239a4a8c4c512a1))) (q (q (w 0xdba6b8c6a50d4e 0x19ac2f44d739532 0x6541554d75859a 0x82401182049aef) (w 0x266e343899a9af3 0x145a6bdc4c70b59 0x35ba28bc79b0fba 0x35be15382a9002e)) (q (w 0x19c59b80810171 0x124415285c89afb 0x129a6bfc3790c22 0x1f426c0c55f0746) (w 0x360e1d283a7197e 0x28426c2c199054d 0x19426c3c54f0a96 0x3845194d898496)))) (q (q (q (w 0xdcc4e24d8b8a26 0x363e652839a9b1b 0x3f46c8c4d30935 0x6e42fc4d93871e) (w 0x365e35a8d689b2b 0x7da022c045077d 0x1a3456d4d99832a 0x10415e8bab1b37)) (q (w 0xeba6cec6a301fe 0x7ba6cfca110f86 0x32c0944da185ba 0x369627a891c9b47) (w 0x135a6d3c1c313c1 0x1a9438e44d78c4a 0x70c0fa4da98e5e 0x78416b4dab85ba))) (q (q (w 0x36b607e8d4683c3 0x3f40944daf80d6 0x36ce3a58a9a9b63 0xe6a6dac3a10959) (w 0x136c39f4db7805e 0x175465d85d29b73 0x36ee23e866e9977 0x21ba6dec6ad17f9)) (q (w 0x187c5284dbf816e 0x13fc2888a1094a3 0xb226e0c7451a82 0xa9424a4a1b9436) (w 0x88c11485c49b87 0x371e33c82d69b8b 0x372630481c313d1 0x2a9a6e5c37913c5))))) (q (q (q (q (w 0x35b402d4aa7874a 0x2af61d68abc9adb 0x1bb26e6c77b0f1d 0xaea6e7c6cb09fa) (w 0x1bba6e8c6710d02 0x6341574dd38d92 0x375e0ca82a69bab 0x2afa6ecc505178d)) (q (w 0xa1c1534ddb8aa2 0xde427e8bb89bbb 0x2de65bc845e9bbf 0x37860cb83810b8d) (w 0x22ce0e283ad1165 0x378e3c781c10e89 0x1bb2656c1c31959 0x1bba6f2c6cb09c6))) (q (q (w 0x264a6f3c6cd05f6 0x4cc1774de986e2 0x37b61ba83ce9bd7 0x1e0a09ac2eb0269) (w 0x28026f7c1cb0f1a 0x9424d4a0188ea 0x37ce33185e89be3 0x2af26fac1c31a7d)) (q (w 0x9542f44df78392 0xde44a445e9849a 0x37e607187449293 0xebc01c803d03e9) (w 0x4c0cb81f69bf7 0x357e2bc8d5e832f 0x12326fec42f0955 0x138c5dc4dff981e)))) (q (q (q (w 0x38063de83f5070a 0x19ba701c3ad124d 0x10c45e84e0589ca 0x38262af84a71c0f) (w 0x1e7e3cf87e10a31 0x129a705c3f30a31 0x1b2c3784cd799ae 0xeba707c4fd1c1b)) (q (w 0x377e3e483f51bbe 0x1232708c6370ddd 0x34fc4e24e1386fe 0xba43c84e158386) (w 0x7dc12281cc85d3 0x2c2c4794e1783e6 0x7ca585c8d7171a 0x1cdc59a4e19807a))) (q (q (w 0xd4c67a4b358636 0x32e46e28e1099eb 0x83c3c84e118ab6 0x8340e64e1b833e) (w 0x385c6a1819f03ea 0xdbc39b88549c3b 0x19ba5aec31b16ba 0x1dfc70e46d58daa)) (q (w 0x387e3a087490f06 0x70c6d58d4303e5 0x36ae3a48db30efe 0x388644d89411139) (w 0x388e0f98d4303e9 0x303a712c255067d 0x2222713c0150792 0x212c443887d1abe))))))) (q (q (q (q (q (q (w 0x84c3d34d5f90ea 0x1e9e10f82138616 0xfd2714c7490f21 0x156c2af86c91402) (w 0x1e0c2f38e169c57 0x9144bb878d086a 0x2c8a2f3c1f303ee 0x20ec716c0f70632)) (q (w 0x263e07b898e9c5f 0x1f443bb87891c39 0x6c0f94e318b62 0x389c1d281c3181e) (w 0xdec1d189c49c4f 0xc6c39b836e9c67 0xdbc677836c9c6b 0xeac0df897699df))) (q (q (w 0x211c4c7889c9c6f 0x38e6089885a931f 0xb9c3374e3b912e 0x21144a088469c7b) (w 0x7742fe4e3f9c5a 0x390e716883c9c83 0x37c27f85111389 0x2ebe0098bae89ff)) (q (w 0x3916009801703ed 0x234a02dc0b500b5 0x2dc4694e478e6e 0x392e1b983f49c93) (w 0x39365c78bed1121 0x2d7a727c26f0f1d 0x8840fb4b5f8da2 0x38cc6c18d0c9ca3)))) (q (q (q (w 0x36c23a837906e6 0x641bc8e1e9a1b 0xabc114863a9c3f 0xda231dc1950fe2) (w 0x2d044014e538696 0x385a5a0c48d0fea 0x35b272ac3c9074a 0x395e0fb80b5816a)) (q (w 0x32aa113c21f044e 0x89c1534cab86f2 0xcbc3c78099031e 0x10046d98da7066a) (w 0x1ef4686838507de 0x38c3a28759197e 0x17723acc28501b6 0x34360ca8285031e))) (q (q (w 0x1e3c71b87851c2d 0xb8c3894e5983e6 0xe8c1c24e5b8da2 0x1f743f0879b0f72) (w 0x1f523dcc4070a32 0xe8c1d287dd8f96 0x1ed41d585b08fc3 0x19bc3f08385110a)) (q (w 0x397620387b90dd2 0xe8c3f087cb0da9 0x397e19088328dab 0x398628784fd1421) (w 0x20d2727c2711c9d 0x20f2731c8a30a66 0x399644988cf17ee 0x393c1228d6d03e5))))) (q (q (q (q (w 0x3772733c7450f1e 0x2eb40e64ddd85f6 0x387a5d6c21105ce 0x1bca70fc3a50792) (w 0x382a734c6cd05fa 0x2c41394e0b87de 0x7d2735c45b0163 0x399c0f740b5816a)) (q (w 0x1e240e64b319662 0x7361d183a507ea 0x101c71987d51c09 0x25342478491032a) (w 0x38161d28475050a 0x39b64f081e907a9 0x123c2488407181d 0xfbc7058dfe9cdf))) (q (q (w 0x39c617387ee9bff 0x6ec0f74e7389ca 0x38c0c9894c9ceb 0x100c1768e6c9cef) (w 0x122c27285190fde 0x7d2272c0e10fc6 0x33440dd89e1048e 0xf241b983f50da6)) (q (w 0x11d40c784e5091a 0x7da272c3a3050a 0xc2c246821f0792 0x139415382e71ce6) (w 0x1396070828508ea 0x1b2c369ce4b0919 0x360c33784e51cc2 0xe8c3d28475050a)))) (q (q (q (w 0x1d2c3f18dfe89cb 0x392e03e8e6a9bff 0x399a129c2530131 0x2c210fc21f1a56) (w 0x1bd2058ce5703da 0x91c3c74e6b8812 0x21f44a088d69cdb 0xbb43374e7391b2)) (q (w 0x56a73dc2c91cf3 0xa2c69582c905d6 0x70c6b680ad1c9e 0xfbc2058db31b56) (w 0x1d1416e848b181e 0x56e33386ec815b 0x38f415442eb8592 0x1f8471982890daa))) (q (q (w 0x25044c74d2b88ea 0x22245c7889c931f 0x38f65dd8d169b57 0x23ca73eca5b0571) (w 0x5745994dab9b56 0x1bec44b863f0d62 0x234a73fc6990dae 0xe9c69547298e52)) (q (w 0xdcc1d38e329a57 0x11d4741c4ab1d03 0x3862742c55d01b6 0x32fc70cc4ab0072) (w 0x11d42b0855d07ea 0x225c5bf885a9d0f 0x2d041bf8e871d13 0x6542a484750e52)))))) (q (q (q (q (q (w 0x2d062a98e3a8e53 0x384a394c2df0e52 0x23b2743c3f51736 0x13d447588db1cfe) (w 0x2e7c2a48475091e 0x225c5fb88409cff 0x384745c8ed11a6 0x23ac2a48e889d1b)) (q (w 0x39fc4768e8d0aa6 0x158c71d4e7f973e 0x1d143fc4e7f9cfe 0x2e6c1c082890c76) (w 0x65424784910556 0x23b439488ea8ff3 0x39fc0ca8e190ff2 0x1ca623a82df11fe))) (q (q (w 0x1ca42ad855f1d0d 0x65470c87f9197e 0xb7c47f84751cfe 0x1ac41a68b5a8e53) (w 0x1cac39b88d88ff3 0x3a1e1a68b329cff 0x2fdc4224e898d62 0x3a36479889b11ae)) (q (w 0xf4a732ce6511c1 0xa243a54e8f80aa 0x1fc41558381196e 0x37f40ca848f0922) (w 0xa1c5984e9188ea 0x1ee63dc84aa9d27 0x19bc21a85ed0fa9 0x1fb470283f50376)))) (q (q (q (w 0x39bc3a58d0d19a2 0x53406480070e92 0x139c66a8e7705f2 0x124420382850552) (w 0x25340c78475091e 0x34ac25547ed85be 0x1ee42a78551110a 0x124427384070fda)) (q (w 0xb7c23a8e77091e 0x1fb60e18db28f73 0x38162558d2b859a 0xa1423a85611d0a) (w 0x9543294e6f81b6 0x1f540e18da70bda 0x13a4700866f1b06 0x11d414283f307e2))) (q (q (w 0xbb43f74e95900e 0x27842f687d10cde 0x39c433742ed850a 0x70c0f487d1054e) (w 0x10d46ff83d305da 0xa142b3842f0856 0x32fc0708e950fd6 0x11d473780db0e92)) (q (w 0xcbc36882ee85db 0xa140c782a50bba 0x369c38685ec85df 0x26411345dd8386) (w 0x19bc173830b041a 0xbbc15385dd0fa2 0x4cc1fa83730802 0xbb43ac855b0abe))))) (q (q (q (q (w 0x11d41428e6f0312 0x1e843b78cbf01c2 0x1d5c00387690e7a 0x1fb2003c0db0e82) (w 0x11d425582cd09ca 0x36c3a28cbf050a 0x70c3858d1e8267 0x4cc173c2cd0596)) (q (w 0x384003848d1c16 0x23fc3dc8cbf0fc6 0x11d41428cd51cee 0x3812003c72905be) (w 0x361c27b848d06e6 0x32fc3a280070a9e 0x39dc47f87b901b6 0xb7c23a828519aa))) (q (q (w 0x7b472540078e52 0x116c113807d1cae 0x26439e87970ea6 0x1d043ab81950376) (w 0x1dbc0c4837906fe 0x87c4f441338e7a 0x1f6c099421f832a 0x2c2099c379043e)) (q (w 0x10ac21b822700fa 0x62410f81bb0266 0x6541bc837f1cde 0x1dbc3a98cbf01c2) (w 0x2c606d873d0f2e 0x4ce5cd84e30a31 0x11d409980b10919 0x32fc3f180e1032a)))) (q (q (q (w 0x361c27b8e128163 0x32fc3a280b10a9e 0x6544a682a701b6 0xa1473b8cd5000e) (w 0xb7c47f84750e52 0x303c71984aa800f 0x12aa058c4750512 0x87e15481339cba)) (q (w 0x143c2828ad30162 0xb7c24884e7091e 0x9bc22f40b188ea 0x1f640de83d303ea) (w 0x1e744bb83a700aa 0x18e43774227910a 0xa1c6fe822685db 0x87c16f8e19031e))) (q (q (w 0x143c2828ad30162 0xb7c24884e7091e 0x39642f340b188ea 0x19ac1438301048a) (w 0xaac15781f303ee 0x2c40008193002a 0x123c24884e70a1e 0x12aa058c47505be)) (q (w 0x1bcc2048c0f1caa 0x1e0c15086670916 0x11d41518e190e82 0x398210fc0db01c6) (w 0x11d470c87451bfa 0xa8606d80e3044f 0xb7c151821f091a 0x19ba10fc0b108ea)))))))) (q (q (q (q (q (q (q (w 0x12ac7408d8309d2 0x1c7a177c47501b6 0x1bd2185c6b1069a 0xebc255445f854a) (w 0xbec1808b3109cb 0x102416f845f054e 0x1f24177838507de 0x36c0718cbf0f7a)) (q (w 0x2c42458475043e 0x1e747428d3885df 0x1bd222fc0e3110a 0x37f422f45198c72) (w 0x24847078e6b08ea 0x122c1778e19054a 0xb7c00380b108ea 0x10245db445f91fe))) (q (q (w 0x117c2a7854b0dea 0xbbc70c818f054a 0x23fc00380b10916 0xfd2177c47505be) (w 0x117e23a8cbf1bfa 0x17761d3805507a1 0x9bc123818b02e9 0x19bc3668977026e)) (q (w 0xeb401d81f50f9a 0x1db42558039007a 0xbb209bc3f50eea 0x1f9409b85670d92) (w 0x39843e5879d0ff6 0x143c271850508ea 0xbb619e8dea826f 0x117c09b855f1d15)))) (q (q (q (w 0x143c150818f054a 0xbbc246850509c6 0x23fc05880db043e 0x11d416f800715a6) (w 0x19bc31b8e928163 0x12ac6d985af1716 0x117c4fc83f309d2 0x3a4407180db0542)) (q (w 0x2c40ca89e51c32 0x1c16f88ff08ea 0xaa428281328163 0x2b4c247849109ce) (w 0xb7c23a82851cee 0x4de0e185ec8267 0x6ec4f082470169 0xa140c7807d19a2))) (q (q (w 0xa9a10fc73d0ea6 0x19bc366821f0dd2 0xf3c0c481370fa2 0x10ac21b84350ac2) (w 0x122c2878e61085e 0x1d1465f8ad30a0a 0x4cc06d873d0ede 0x39dc23a828519aa)) (q (w 0x1d2474a421f85be 0x32fc7158e7701b6 0x11d41428cd50266 0x39d43c942a185be) (w 0x61c15282fb1c9e 0x10242ce8cd30dea 0xb7c1fa85670802 0x1462177c7eb050a))))) (q (q (q (q (w 0xa1416f82a7031e 0x91c0f7433d87de 0xc043c981bb13c2 0x19bc366833d054a) (w 0x10bc21a81370fa2 0x123473782a105de 0x1ff4715876f043e 0x32fc39e87490e8a)) (q (w 0x2b4c47f813301b6 0xa1466a8e77000e 0x4ce05882df08ea 0x6ec4f4824713c1) (w 0xbec18087490f26 0x6544a682a701b6 0xa1473b8cd50266 0x11d416f80070162))) (q (q (w 0x2b5c1e48e1c800f 0x4ce1c280b18956 0x26b45618e2110e9 0x7cc2f28bb2843f) (w 0x12ac3e587871c2e 0x7cc0dc84f5043e 0x6c00a879105d2 0x1ed409980110006)) (q (w 0x1f2c3cd877f0f0e 0x124420384e70506 0x11d46fe8475091e 0xa863bf8e1a8267) (w 0xe14217842b1d1d 0x386415087bb0f96 0x101c09980050002 0x11d4247849109ce)))) (q (q (q (w 0x22445cc887c8267 0x263c44142a191ae 0x154c2a885071a6a 0xba627a800711fe) (w 0x21f45c780eb1611 0x1c17488d71122 0x21f466d891d016e 0xbbe05b8007119e)) (q (w 0xbbc174c2e91239 0xa0c00388ff0266 0x4ae09580c88267 0x12aa19ec22503ed) (w 0x37f4442845f874e 0x3a1c43a45198002 0x1a0473f89551112 0xa4c44d45e58d0e))) (q (q (w 0x6e410f85e5110e 0x4400d801503e6 0x15242b3812b0e96 0xda40bb836e843f) (w 0x225c723869d0636 0x87c2b18d351106 0x1e741fa879f0fca 0x123c203851909ea)) (q (w 0x1c099849109ce 0x11d46fe847511fe 0xa4c43e413391fe 0x4cc05b82ef1122) (w 0x37ea099c2e9000e 0x17746a184ab075a 0x36406f84ff1c32 0x1e743cf877f0f82)))))) (q (q (q (q (q (w 0x5de24584750f96 0x226c149817f1355 0x271210fc88711be 0xba62ae85610a32) (w 0x2c63bf87870161 0x645828519110a 0x12aa177c55d0ac2 0x303c2f2c4751c3e)) (q (w 0x222474488748bcf 0x1ba673f8e4d0bdb 0x87e06a8549043e 0xdcc28c87cb0161) (w 0x2214058c4750032 0x36427f47298032 0x21d4089884a89ff 0x158c06a8e4d0ea7))) (q (q (w 0x87c2b18d35043e 0x22445c7887c843f 0x87c47f475991ae 0x2d6a10fc133000e) (w 0x21d442586b106b2 0x15442a985491112 0xc6c395836886b3 0xd645c7889d0682)) (q (w 0xd662a8855301aa 0x1da6444872b0bd9 0x87c2a983591a69 0x4ce00388ff0266) (w 0x4ae174828d0255 0x220457f864b026d 0x205c1a986ad0e42 0x19ba10fc7370dae)))) (q (q (q (w 0x389c1d743598e16 0x4ac3e0800306f6 0x12ac28c879f0f3a 0x124420384e70ac2) (w 0x4ae16e8475091e 0xd66146835913b9 0xd643a5837b09c9 0x1e462af84750faa)) (q (w 0x1d2c00d801503e5 0x38d446947979a7e 0x37f469d47a184da 0x1e460e187908f73) (w 0x1e741fa87c10f2e 0x14643dc855f0f96 0x124427384070256 0x4ae16e8475091e))) (q (q (w 0x1f6600c8e811b65 0x3a023edc01307a9 0x1364418887701b2 0x1fb637f8c6f0642) (w 0x13642d5846107f9 0x20c406c8e8110ee 0x1fb429785330a3e 0x255619088308fdb)) (q (w 0x13d40bb86ff0a22 0x1a6436b87ed091a 0x11d443e887f1112 0x39fc16141779cfe) (w 0x263e54b83688fdb 0x11d425587ed02ed 0x158c2b0855d05ba 0x23ac2a4812b01aa))))) (q (q (q (q (w 0x2bfe01c8e2282ef 0x2bfc2554b318382 0x2bfe3bc87410382 0xeba5ccc63f0365) (w 0x2cc43cb87bf0386 0x38041c287810f6a 0xdcc1d747bf87e2 0x347e3f688829767)) (q (w 0x347a3f6c7ed1111 0x87c4254d1f81aa 0x393c10e8b74843f 0x37ec145877b1702) (w 0x1dee66a8e191662 0x2bfc3e087d91d02 0x1f2a598c01908ea 0xd643ea87c71766))) (q (q (w 0x156c23a8b31000a 0xb740958d1f0abe 0x4cc68f812a9767 0x347e47f80070dc6) (w 0x39123edc4030fb5 0xa2c33747a18f42 0x1e7c3ed8d409a73 0x1e823edc5dd09fe)) (q (w 0x1f043bd47a185ba 0x1f6c3d08aff1b66 0x123468f855f0ab6 0x4ac493847505ba) (w 0x23fc00386e30266 0x7b40f4822c8ef7 0x1f1c18483af07aa 0x103420187a90f2a)))) (q (q (q (w 0x6ec19787d5081e 0x27741ac879f05ce 0x1406c80c71a7e 0x156c003812b0ef6) (w 0xb742468d1f0abe 0x249c23a86e30266 0x8b6003888311fe 0x35b40f68b7b1c9d)) (q (w 0x2ecc25541ed8e8a 0x1c0998475045a 0x4da116c8ff0dc6 0xa0c69582c90e1a) (w 0x7bc0c6831b0582 0x1a741fa837303da 0x347c2af855b01aa 0x1cf43bb8e230f2e))) (q (q (w 0x8b40e18d3f157a 0x23fc003812b0032 0x220c371813305ba 0x2ebc6e041ed800e) (w 0x34fc55e81ed091a 0x347c2af822d0386 0x1c47f84750256 0x7b6371813305ba)) (q (w 0x12aa116c28b1cf5 0xb7400384751662 0x152c2a786e30266 0x2202184c8ff03da) (w 0x103e425888919ea 0x1ec43bdcb950cdd 0x1e863e087c90fa6 0xdcc3f08e790da9))))))) (q (q (q (q (q (q (w 0x12ac0dd87a1075e 0x140638d3f13ba 0x4cc16e84750612 0x15442a785530dc6) (w 0xc2647f81ed0a96 0x194c33582550591 0x194e0e181370bd6 0x10041b98d4d1ad9)) (q (w 0x7b42a5854f07ea 0x1e5c6a0848b11fe 0x2af439e87771c46 0x640e180071a7e) (w 0xc24371813305ba 0x1b564a088ec8613 0x1e8669f8baf01c9 0x1b560e186d5081d))) (q (q (w 0x140c3cd875d0f42 0xc2424684f50a0e 0xb742a4800708ea 0x153c2a986e30266) (w 0x23fc0f6854b0aa2 0x13dc36a87968613 0x124427a85030a32 0x1c23a8309091e)) (q (w 0x1b8c09982dd0a92 0x152c2a8854f0aa6 0x27220f6c8ff03da 0xffc1b988ad0c36) (w 0xc262d986a106e2 0x6ec063877b13b9 0x1ec400c87970e96 0x361c3e685190dab)))) (q (q (q (w 0x15442a7855307ea 0xc24472477b8a96 0x12aa184c88711be 0x198c66a86d51536) (w 0xdcc1848a010cce 0x154c0f6800708ea 0x1dec47f85510a9e 0x2cf2184c8ff08ea)) (q (w 0xc1c1068b850446 0x1f043e487a30f12 0x67a106c4ab075e 0x39411187610efa) (w 0x53c10680051c32 0x280437a859d0d9a 0x2c439484010812 0x1c23a83090266))) (q (q (w 0x122c47f854b0a9e 0x44c6a440b18032 0x2d0447f4309913a 0x67a3bdc2dd0ec3) (w 0x1dec058419f844a 0x2c464b88ea8163 0x26aa058c1ed08ea 0x21f43d1c29319b6)) (q (w 0x2dc3e4c891119e 0x19bc172878a9537 0x67c3bb877d0b62 0x1ca42748de51c1e) (w 0x386400280190266 0x11d447f80071bfa 0x19bc1e48e30833f 0x11d42f280c70956))))) (q (q (q (q (w 0x19ba1e4c019000e 0xe1406387b50b62 0x1ca427483c91a7a 0x4cc00388ff08ea) (w 0x23fc6fe819f0032 0x37ec255419f88ea 0x13941c2ce191a86 0x1f943f387790f8a)) (q (w 0xdcc20489eb0ace 0x11d40cf83ef07e2 0x122c099800711fe 0x53c0ba419f8032) (w 0x91c37a814b8296 0x1d8c0728e690e8e 0x7d43bb877f043a 0xe401d803d1c46))) (q (q (w 0x2a6c0028e190956 0x1b3410686f48077 0x31c3e087d30cde 0x12ac3ec83af01b2) (w 0xbbc1b984090076 0x640cf85610aba 0x4cc47f84750916 0xee00380b11536)) (q (w 0x3943ae8dfd0f35 0x8360028001033f 0x367c3f08c891a75 0x350425580c7085e) (w 0x1e0c6fe879c843b 0x87400980171c2e 0x3a2a106ca9b041a 0x138c287820d0ac6)))) (q (q (q (w 0x4cc01d848d0a26 0x2c447f800708ea 0x12ac1d387be8077 0x1c47f84750a32) (w 0x8a431c420d85ba 0x23fc27486ed1c1e 0x8343a587fd07ea 0x23fc23a80d91bfa)) (q (w 0x87600c848b0076 0x1ec419f82e30de1 0x34ec274866f0fa2 0x27ac1148cb88793) (w 0x6ec1e4855b1242 0x35040638d3f13ba 0x874255842f041a 0x2c400388ff08ea))) (q (q (w 0x64245803b05ba 0xda432b8a5a841b 0x87639883530e42 0x28443a587cd06b1) (w 0x156c2af851907ea 0x217c46b821d11e6 0x11d4106888711ca 0x7b447f8549000e)) (q (w 0x6401d82dd0162 0x1f141c286d4841b 0x1f9c3f587790fa6 0xf2600c85670fca) (w 0x2fac2d8c0411aa1 0x235c45684d90bcb 0x1c1c4f58969110e 0xfc41b984090792)))))) (q (q (q (q (q (w 0x11d4252820d07de 0x3540f6800711fe 0x122c01d82dd0162 0x1cc45f7898e841b) (w 0x234c39883c98e42 0xfbe4ee832b11da 0x15842b185491662 0x12ac06a88ff0aba)) (q (w 0x11d401d82dd041a 0x1c44180070162 0x235c10e88f2841b 0x221c10ec8e510be) (w 0x138c2a48d3b0a1e 0x39146c487108ec7 0xd643378d41058e 0x1f2c3e681c1100a))) (q (q (w 0x143c73087650f42 0x11d471586c90a26 0x23fc27182dd000e 0x13fc3ed8384858f) (w 0x1e043e180d901be 0x1c1fa8a110f3e 0x23fc23a848d09c6 0x22c59b8c6486b3)) (q (w 0xae409c80290472 0x221c5c68c9502d2 0xd641ff8511108a 0x23fc3b182c710be) (w 0x2c406a81ed000e 0xb74106848d09ea 0x23fc6fe84750076 0x3541f742c788ea)))) (q (q (q (w 0xe163668d3886b3 0x4c7228d4507a9 0x3941ac888287df 0x367c1c2879307de) (w 0x1f5c3d081c10376 0x2c143cd875f0f9a 0x12ac289850f1cc2 0xb1c2b1856102ee)) (q (w 0x138c0588549000e 0xec16e820d091a 0x221201dc8ff08ea 0x53c37a40b195ae) (w 0x2c420084090b3a 0x141447f854b0a9e 0x2c623a8c970032 0x5de0038e031a81))) (q (q (w 0xd940c6826d03dd 0x37d471d420d8572 0x325c00c80b102ee 0x23fc2a9803b08ea) (w 0x2c60f688eb0ef6 0x1c05b82dd0f91 0xbdc70741778162 0x179a106c341041a)) (q (w 0x23fc69d820d038a 0x37c06c80d5000e 0x71623a8513091a 0x8363a083ad0955) (w 0x23fc2b383f10389 0x36406f820d0fca 0x37f4058803b08ea 0x1d4c23a88ff02ee))))) (q (q (q (q (w 0x5640f041c5800e 0x225c14986b1069a 0x26b20f0c8d30e62 0x7844ac88af17d6) (w 0x71417783731106 0x177c0f288ff000e 0x144c24680b10076 0x1ca20e2c47502ee)) (q (w 0x156c2af86c91402 0x11d4289848d038a 0x7160bb800711fe 0x211c0f0c3191311) (w 0x78441d420d913a 0x2a5c1e441e19122 0x8340f082c78e62 0x1d0a0f0ce650d42))) (q (q (w 0xd34185836d0d0e 0x21d444487310d62 0x2102106c1e110fa 0x1a8444b82930e0a) (w 0x13d43a982ef9c86 0x1b245008729091a 0x8342b1855b0abe 0x15240038475038a)) (q (w 0x177c06a81e511fe 0x7160bb80b10076 0x4de09b84350ca5 0x10bc1d287bf0acd) (w 0x1ffc3f280b1026e 0x23fc3a58e2b15fe 0x2ebc6a08513091a 0x70c69f8abd000e)))) (q (q (q (w 0x11d40bb81c50076 0x5cc05680b4826f 0x12ac200840b02de 0x11d417482cf15ae) (w 0x1c5d78d4111fe 0x4dc0e18d3f157a 0x2ebc6a08513091a 0x7140e18d3f157a)) (q (w 0x5dc01d800708ea 0x136456b88ac815b 0x1ddc71180510252 0x34fc5d78abd0e7a) (w 0x4cc46b82dd0386 0x35401d80b1015a 0xee0f6800708ea 0x2b63cb87c30f21))) (q (q (w 0xa4c53187051075 0x233c43e88910d42 0x2c601d8cf3000e 0x3ec0758b091065) (w 0x20c209bc1e101ee 0x4dc43a888917ee 0x152400380b114c6 0x2c601d8cf311fe)) (q (w 0x143c47f84e70f71 0xec23a848f19e6 0x3240b889dc826f 0x389c6cf4171851a) (w 0x23fc23a85191d02 0x1584255817105ba 0x23fc2738491026e 0x2c416e848f0a1e)))))))))) (q (w 0xda2058c03b08ea 0x141c5c68137973e 0x154c42f8353091e 0x4cc44388f30256) (w 0x1c47f84750162 0x58c03b03da 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,4464580488033418518569),(15,62871669684270893469147278),(16,103366240837765),(25,123159597981865),(29,36573843416517661319045141),(32,14496727175),(33,9076843046387410083975),(34,963883583378350217),(35,711654512695975969),(45,43866146631948389887044361614792900612),(61,2535533960991942489960983589715985),(72,3837283095438514528273),(73,17181409343),(83,131401304367238),(86,306087042213403126226598828224933203995659550530543622),(88,38085627898355999381823529),(90,9500652770469437436107568274426499716190048403460),(91,15099961385),(119,99516339626118),(121,77077544414117043620905126),(128,69827377872958),(131,900799096821612576),(146,1116992775226073129),(149,168800160675839940535767219498443256176660),(150,17180385341),(151,4501419935184466468893),(153,307045703586190825836301959209),(154,10404369016175280226331),(155,104466222137468),(157,8117553784115361456276),(165,2287671001761630560270),(172,1153056756819443887),(173,68726725247027),(174,140200551833772),(175,8154397711225463095432),(176,1121531562716602584),(178,8301958157414907936913),(191,1031423832416747653),(203,31435797804511218035236869),(207,15786408082236557260168433603021258756),(230,1825632288867770111421064421892102),(231,1107986125593895081),(234,1044935730206638215),(239,609136625549358428175966994566),(252,109957673000977),(265,4575067281746162974748),(270,623988881861109146880827981854),(271,2843689415957019011884019824468455913351880734),(275,170158465351473631129523599548624570302468),(278,3615931166055868063782),(280,1148555909729329329),(281,9187451443338951557268),(283,77380440032891391016607912),(288,8744783632612264747156),(292,220702222412144666),(297,9961593115210722435078),(304,125357748330601),(308,1071984270166614182),(309,1153045214430691535),(315,7674633757517367353480),(328,15089697890763104739346),(336,8264880003536931700788),(347,1108016912255041711),(348,103366241058964),(353,140754468380820),(355,1148541614937251988),(360,495453140528439334),(362,12819169447),(371,8275537585286510760625996546064425),(373,37782916774042337309810726),(374,3546202346014071508522379529556646764937969682),(375,8117382636330444832796),(376,572008835561480223),(388,9371909829040452395062),(389,1153061709118423223),(393,103915996954781),(401,68725651431484),(402,1153060604975915181),(414,32947065759493947029528584),(416,105011816611870),(418,12819202207),(426,1040435979809603759),(431,1153061709319946429),(432,70126220906302428157116551),(450,563003834994483255),(484,77380661308245833753731220),(496,117659959279749),(501,8117414159882394960005),(506,224306412503116),(519,76472749255711231345852446),(524,9002984002601856114836),(529,123708548391060),(537,38387453479846891496267846),(540,1121531563521679529),(541,140748159950993),(549,1121496924677243028),(558,3320778767723590647824),(559,47834259333127),(566,67707446857794294348103816),(585,140750240473255),(589,990910679573102740),(593,34088619008053),(600,9408961004756541432034),(606,1031442526463664276),(619,1153058409174278345),(624,3837377684775725768740),(626,98531217826241567280136198),(635,1837521980522930254),(639,3431477246561202905094),(651,29017651170518961356374044),(652,247616723166097693943102218247),(653,307037240588872628475169177628),(667,121510330744989),(672,1135030266232471708),(675,1098995419684708530),(678,1824027674583752780),(699,8302025743848535875743),(702,1139531116677685405),(703,140202699489439),(708,1144037465621446814),(709,9371954918370355814558),(710,1071984270166769830),(728,118757927321732),(733,37782953708079925550268453),(741,5192923331761572835453108523466949),(743,1049450876786745509),(747,1062977070777794724),(750,3837314620635906121735),(754,972888032578625684),(756,468430992672546863),(758,77380587507735645993222196),(759,77078245480481981489201327),(760,9408960992659094560936),(761,1121531562716569781),(765,125906229469331),(767,495452590638030889),(797,7383104136294748703212583885545492),(800,71637304344289428509073540),(865,990910679572062229),(866,140754200363224),(873,123313828206972439588618313),(874,4560673912694392409817726618483548367119097862),(884,76472749111596042867359796),(896,1153060608667254972),(898,134152566751389),(912,1153061708313116862),(913,9298185943824139460677),(915,9408979025203169960124),(918,140204444647649),(926,213856219611140),(927,139104933036248),(928,216055242866692),(930,218254266122244),(931,213858904293420),(932,222652312633348),(933,224851335888900),(934,76171514145718916993065096),(936,3252489),(937,98959670804510),(940,8264807945942893772852),(941,3350799),(943,3252501),(944,53332153114678),(946,3350805),(947,3219739),(948,9335052399378812026932),(949,3318043),(950,3350811),(953,3318049),(954,3350817),(956,3219749),(962,3252519),(964,3350823),(966,216057927548972),(967,217707194990636),(969,222105241501740),(970,224854020571180),(972,3350833),(973,213861052039244),(974,216060075294796),(975,37480242601799905253621788),(977,15369429173),(979,4575067281746364317724),(980,3350845),(983,4648863265240255922206),(984,3350847),(985,1121499673590669445),(987,3252549),(988,311989907624873326180309762078),(989,3318085),(993,3252551),(995,3318087),(997,222657145061452),(998,218259904036963),(999,118760745967749),(1000,224307217989731),(1002,222108194734179),(1005,92797316782069384865428099202231575655382545995046930),(1006,3763586205431351590988),(1012,77379554269379043970416786),(1014,9372085481522493915188),(1015,15053110685878018850874),(1016,32644834507256671550906388),(1017,567041827846181644974490099772),(1018,3984965149812410720297),(1020,140204712902839),(1025,31435797858561011640344617),(1028,73752887527039391577047177),(1029,8560329705973257527462),(1030,8560329705973257527465),(1031,77380587633871627382128813),(1032,77380587633871626778149068),(1033,66524614680629),(1035,9445881521099733999775),(1076,9371909852130196578344),(1084,136904701681880),(1090,30226466255621554296102916),(1109,119305065463880),(1113,4464575992130506661895),(1114,8412670170691841892436),(1121,103366241058973),(1146,463922444504809545),(1147,80274080735366),(1148,846776247090651269),(1149,69827377741886),(1150,572025878461472799),(1151,6308946005),(1152,779213455781740692),(1153,68725181653069),(1154,17114325164),(1155,69825297276990),(1156,13490077833),(1157,1148541614803321040),(1158,9408812373322977894598),(1159,3837386676579871416358),(1160,572025878662799391),(1161,1153061708313116883),(1162,572008833883766839),(1163,6308945971),(1164,140202833862860),(1165,9445881522748330311893),(1166,50583374045204),(1167,12147925126),(1168,69827377725500),(1169,10671505540),(1170,1302660),(1171,5839167558),(1172,135802303979668),(1173,73752444958323253546483845),(1174,7969952822025367494789),(1175,141303955292256),(1176,495453140528439366),(1177,119305065365576),(1178,1148557009576755388),(1179,69824827285535),(1180,633900564749459787656670986364),(1181,16712130686),(1182,140749636362385),(1183,4095636601008770613294),(1184,140204712886453),(1185,1148541614937571544),(1186,1148541614803320991),(1187,1153058408301666473),(1188,3837377677628765970468),(1189,73753182891143743537709225),(1190,544965795038658580),(1191,74357498236005668642955430),(1192,1139547611433017559),(1193,69826371108951),(1194,1139514621653581852),(1195,9335025395928628043977),(1197,9445881522748867313852),(1198,1013430876733325493),(1199,837769048171552933),(1200,81919253839900),(1201,12483698857),(1202,7969952819276588228756),(1203,76473782561661419192287373),(1204,9372081014208897974367),(1205,819737051435286580),(1206,1121530463204868279),(1207,9187577545777181286569),(1208,9445872510601272983731),(1209,139104663568468),(1210,9999908916),(1211,3320765255823988736044),(1212,7969952817076222886035),(1213,1153058410180837559),(1214,1098981675319402643),(1215,140754602557599),(1216,120960709206197),(1217,468429891147554852),(1218,77380587606836832189685934),(1219,9335025395928627650708),(1220,1098981675453816980),(1221,8560262140434176327816),(1222,105015844151461),(1223,9445881507351945978004),(1224,1153060607593250925),(1225,47834460618772),(1226,69825498669118),(1227,140204444647640),(1228,77380661402825826122817742),(1229,1153060608667254963),(1230,1044934630963486856),(1231,8523409192380991725769),(1232,14429503620),(1233,1761412),(1234,118759403790472),(1235,8859074590),(1236,12282019972),(1237,1499268),(1238,139646836129846),(1239,140754468339869),(1240,563017030140600349),(1241,136905708339413),(1242,12617900199),(1243,10537312390),(1244,118757793005701),(1245,1153061707238858909),(1246,138554371514540),(1247,8560320698775009566884),(1248,4611938249146934525981),(1249,9445881522749001547998),(1250,3320765255821304053764),(1251,2140029502323630850052),(1252,76171329691790631067287748),(1253,9298226493818341236872),(1254,139100905971886),(1255,563000536661000252),(1256,14610384289870383587374),(1257,76170886956420413016080517),(1258,270246767659229220),(1259,109959283810345),(1260,118211795779765),(1261,572010484829143110),(1262,34088619008019),(1263,76473561146694288360972484),(1264,279253966913970214),(1265,3837386693623106936873),(1266,563007134804648013),(1267,75566866777478066511241399),(1268,31435797804513967284232230),(1269,69827377856604),(1270,436895898602479645),(1271,572024229194031135),(1272,140754602598545),(1273,140204578291884),(1274,140749300818077),(1275,1153017173662490781),(1276,454914145604223049),(1277,1121526065091354820),(1278,8412616116498780954676),(1279,201764276387884),(1280,563017029469773901),(1281,454914145604149268),(1282,1040433780048076967),(1283,936841640957542536),(1284,104466222489745),(1285,17249017982),(1286,563009333223923732),(1287,4612172464368527114300),(1288,217709342736460),(1289,1026918033095172228),(1290,9408830389920510238877),(1291,572023676820955167),(1292,9335097462319832473764),(1293,4685896367175817945126),(1294,436895898602676292),(1295,108308070047826),(1296,9445881522749001547966),(1297,9187550532977523703905),(1298,6715317457704702353462),(1299,463901551636160553),(1300,45633491099686),(1301,391851654246752294),(1302,8560320698775009263749),(1303,86869941936183),(1304,68725651243059),(1305,4612100382582213353492),(1306,75566940623001156706558099),(1307,554659404659050865896937603208),(1308,16712007905),(1309,1139547611433173224),(1310,436896998315434013),(1311,118760746066068),(1312,1139529467276443805),(1313,1121531563521933513),(1314,3136216739298148761629),(1315,4612068855185597153309),(1316,13355376725),(1317,4095636594410358423596),(1318,4095636596059961507884),(1319,436900847075713053),(1320,136904701550793),(1321,77380587606836832189718676),(1322,67626274054214),(1323,1121531562716496053),(1324,1143967637505196102),(1325,12685058222),(1326,486445941139071012),(1327,9002984003701568995476),(1328,270246767659229204),(1329,562997787881611284),(1330,562997787881807901),(1331,4612235513113438691357),(1332,1121530462735106231),(1333,140753394696365),(1334,9445746397715938082973),(1335,495453140528324678),(1336,140750240522385),(1337,5192923331761572817436508843057330),(1338,77380587629359780008001717),(1339,9445881522748397494460),(1340,140754602655889),(1341,572025878662602781),(1342,571987942692929567),(1343,562996688168656916),(1344,1153058410315129045),(1345,1121523316177813670),(1346,136904298651829),(1347,12819292332),(1348,69826371084375),(1349,9445881518896482418832),(1350,136905574064343),(1351,136904298913973),(1352,74357239914028594649227462),(1353,140750240465053),(1354,9076811514592278274246),(1355,1148541612856877204),(1356,12685000861),(1358,544968543952085012),(1359,572025877857533981),(1360,9003038032051945513128),(1361,139654017376430),(1362,38387490413869084560539692),(1363,3837386689776091471910),(1364,8781695141208258961583),(1365,1098997068482363525),(1366,572025877991710751),(1367,4612140928724500029469),(1368,140749770719389),(1369,9445746396616225038537),(1370,9445872500154570481865),(1371,9445746396066469306525),(1372,68915412937760300121620500),(1373,140749300924575),(1375,56631157776457),(1376,140750106321041),(1377,140200014921894),(1378,13355860100),(1379,74959230559260181256658999),(1380,77380661425339424065429681),(1381,100067236446375),(1382,16980091054),(1383,851279843899187285),(1384,117661166788679),(1385,562996688168853533),(1386,12282405013),(1387,56630687973449),(1388,572013783363952671),(1389,972894631594852533),(1390,77681158607051135160295560),(1391,1135011022027219100),(1392,124807187701924),(1393,124806717800596),(1394,77380587570812985120686244),(1395,9445881521099733590188),(1396,9445800442560801079501),(1397,117107988775046),(1398,1153061707843035311),(1399,125352446599209),(1400,73752444949314401467441285),(1401,9002984002601855647877),(1402,135804183289989),(1403,14295408774),(1404,963869838073380998),(1405,125355601207437),(1406,2109620692289712716710386317246500),(1408,14647106647829904506884),(1409,1787980734951661572),(1410,1824010081726464031),(1411,9371972920119111884869),(1412,12282118276),(1413,76169337213690457744998428),(1414,8412616117600708796470),(1415,126451958227045),(1416,117112149426308),(1417,8117540287061850898564),(1418,42540427933790804668009347026909831378),(1419,140749770719407),(1420,9003002017000365129797),(1421,17114833079),(1422,860283745827127432),(1423,1098981675319574661),(1424,1153060608130064552),(1425,68916889132202542184505492),(1426,4612172464368527310884),(1427,3136320334185749331972),(1428,56826191711672146827321412),(1429,130307430523045),(1430,9445872512250003554485),(1431,140754200223957),(1433,9445881522749001416894),(1434,9335079445721897148584),(1435,12483698833),(1436,563007134804615245),(1437,572010485097168925),(1438,48851238468251133071095738901568192518),(1439,140204712845471),(1441,77380661434359819137548478),(1442,45633893761079),(1443,4501496501875354673202),(1444,7674777876553733906572),(1445,887303695062114436),(1446,1067478469435760805),(1447,3837386691973973729321),(1448,572017632325591071),(1449,65289669037080275546341511),(1450,77380587633871627382005948),(1451,9408812373323179221193),(1452,252231819058290695),(1453,1148557009710989502),(1454,9334876759546456178718),(1455,69825297080351),(1456,2250764014361342476316),(1457,9298276029015122174128),(1458,4648863266889523363870),(1459,125357748953229),(1460,68725651243067),(1461,68725651234845),(1462,69827176046639),(1463,1148557009576886460),(1464,4575283472122610548780),(1465,76775202161615765030740050),(1466,261235719509737488),(1467,3984965149810598518789),(1468,3542180230654153293840),(1470,1040453574143418569),(1471,9445881522747390484639),(1472,30790016966703),(1473,2066283061726054572070),(1474,68725651152941),(1475,574473094970082794893888102536),(1476,468430992873758767),(1477,544994935452770340),(1478,103915996545052),(1479,139100503318676),(1480,9298163434072474353694),(1481,11953868506667541897220),(1483,14610258205025279508553),(1484,76473302878739515617616004),(1485,468429892825489444),(1486,17249050750),(1487,17248010364),(1488,9003002018100078477460),(1489,5192923331761572236401782127566916),(1490,4612154448318535409700),(1491,572024229194244175),(1492,4685909891720273322016),(1493,9002898420463094104198),(1494,5963278512146756822074980332527622),(1495,3837174991453258162181),(1496,1783486482179801134),(1498,5111771402567281864138860839272596),(1499,4021840617514677665836),(1500,50583642480708),(1501,139103053660317),(1502,604183655912936430039030988932),(1503,1148557009912430780),(1504,77078245480477032680317118),(1505,1130537659036631188),(1506,633901773675243376237606232229),(1507,54708505568571483967103049),(1508,99516809453716),(1509,981902929958609095),(1510,574473094970082794893887996036),(1511,4464566959640202780692),(1512,69827377872990),(1513,8117490733720443977873),(1514,4612154448320548937801),(1515,32946918275626545650696196),(1516,2211030262614319319231187575676989),(1517,468430992672694351),(1518,1148538315999994054),(1519,1076486768202145926),(1520,119859250970779),(1521,140754200461527),(1522,436900845800652817),(1523,9445746397715736682697),(1524,9445746394416597770399),(1525,118760746164357),(1526,139103321890964),(1528,139104932864183),(1529,3837377677628094857224),(1530,136904768659639),(1531,140202833535133),(1532,563003286043754525),(1533,563003286044188704),(1534,1148557009711120574),(1535,118759403692165),(1536,136904567234743),(1537,99515802632324),(1538,1076457629264707728),(1539,53332153114655),(1540,121502545199136),(1541,118757189107844),(1542,118760477458565),(1543,30225949719762040749342724),(1544,8412674663849934520452),(1545,73752887527039391577047172),(1546,69825297104955),(1547,959370086871089300),(1548,1153058410180968679),(1549,9187519006128649724039),(1550,131407076384942),(1551,104466222629009),(1552,140204712829085),(1553,1153058410180960485),(1554,9408830369026970452008),(1555,1148555360644874430),(1556,8449622216635707965641),(1557,69824827531295),(1558,1153024870847832212),(1559,136904298971356),(1560,9003002018649834406021),(1561,118758598484101),(1562,66498779337639292866560134),(1563,436899747228540957),(1564,8117540287063193264261),(1565,9408884439714182586569),(1566,1031427680908943508),(1567,9445881514501254799550),(1568,70126147096801536703266948),(1569,9445872513900345000093),(1570,8449581680390569533588),(1571,9445881514501254660255),(1572,9335178530960543547549),(1573,140204712960173),(1574,9445746397715736682641),(1575,140754468937943),(1576,16980582615),(1577,139104933036245),(1578,9445854496202428293336),(1579,118758598410373),(1580,9408879927867479834831),(1581,1121499673456427156),(1582,8302007727800557535380),(1583,9076798002144061571207),(1584,130307430326444),(1585,1044931881915957383),(1586,103365905580191),(1587,4612230984222426505236),(1588,140754468642997),(1589,117111478624404),(1590,9445872500154570481852),(1591,1139534415682830552),(1592,8302034753247350726857),(1593,1031423831812841620),(1594,81919455436868),(1595,1031445275242733749),(1596,1153049059701104804),(1597,125908377215123),(1598,9003056070092773687460),(1599,140750106206353),(1600,1153061706366836926),(1601,9445872495206566863053),(1602,136904298799273),(1603,136904298799161),(1605,1153058410315055285),(1606,9076798003793396162695),(1607,9187586568371612352681),(1608,4990042282019735149658621567631494),(1609,118211795386504),(1610,120958427046042),(1611,563003285440184388),(1612,8560329682331811217544),(1613,752158319288533062),(1614,140754200477909),(1615,1121531563521876184),(1616,117110136520868),(1617,136904701649097),(1618,14497128581),(1619,140754200207543),(1620,139102516601013),(1621,5192923292768438699446070352977961),(1622,3800452665381654814761),(1623,139654017433777),(1624,1031427681311695017),(1625,1040435979809603750),(1626,139104932913353),(1627,1837528577726980174),(1628,38386715538020300621275180),(1629,604186074354943536044875022504),(1630,1040457421293019305),(1631,1842018980395655174),(1632,563003285440069692),(1633,123709689569481),(1634,126451958227017),(1635,139104932503700),(1636,572025878662783005),(1637,563017029805056045),(1638,117111478452360),(1639,436900845800644625),(1640,16616526465734369183046066279486210052),(1641,4612100380382988746797),(1642,3210102794784923336711),(1643,807167736690847856388574085126),(1644,56630687998025),(1646,1121513419298078901),(1647,77078245480485827631571026),(1648,127005875388591),(1649,5192923331761572794916313897599148),(1650,9335097462319832539309),(1651,4021858626415561875526),(1652,140754200223925),(1653,1153061705090981983),(1654,1067469673342738564),(1655,140754602598576),(1656,572025879535558743),(1657,563003285574426644),(1659,117111478722729),(1660,125906632220841),(1661,1121506819946389668),(1662,4990047236500344315685013342699654),(1663,40878466961410820634091620507504132230),(1664,73753035317191154398240964),(1665,1107989974488637606),(1666,1153060607592603709),(1667,77380587633871626576560285),(1668,140754200363221),(1669,9261364524271848161428),(1670,21102670951508460364754357702486966276),(1671,544758907139085352216846114964),(1672,17181311037),(1673,1121499673456427141),(1674,69825498636373),(1675,77380587534779238151594132),(1676,9445881518349948297423),(1677,9187591071964191948828),(1678,4021840609816753848364),(1680,3726494533608875917317),(1681,454914145738465353),(1682,121501739794452),(1683,633901773896676370955582980116),(1684,463901551636135977),(1686,92918531563652),(1687,4058752127208975425609),(1688,54432000286740),(1689,138550747037726),(1690,138546787041310),(1691,954862087519248519),(1693,38084705520614419095715870),(1695,30790016876563),(1696,1918587496001439842308),(1699,123709353525384),(1700,1144031963700273247),(1701,140750240563369),(1702,436899746758762513),(1703,563003284634443793),(1704,10671407236),(1705,8818336396986193051784),(1706,572025878662840349),(1707,7969952816526467080339),(1708,38386900045993434027507756),(1709,1049457471775875220),(1710,123709689569425),(1711,54406311020664021645164574),(1712,77380587633871626241147053),(1713,53332622811168),(1714,9187577552925013500073),(1715,16711884884),(1716,9076870067985376010409),(1717,9298059812248247607377),(1719,2028389530096798342708507990704134),(1720,136905774579814),(1721,140749300940957),(1722,4058752127205955264550),(1723,3726494533608876089364),(1724,1044931881915957381),(1725,1153045214430683344),(1726,837764648178663557),(1727,299614134230816775455837233205),(1728,572004986935435337),(1730,3726512549656854413357),(1731,1783478785128718412),(1733,4612068857384821760029),(1734,222854899623056136557652131844),(1735,972894081436418245),(1736,990909029500354708),(1737,120960574890117),(1738,9076870068535266394151),(1739,1071983720276615337),(1740,31435797804513967284232200),(1741,972894630655205555),(1742,118761551528117),(1743,30830929165428868883472390),(1744,36573843213834234657816612),(1745,14496718984),(1746,121501874036756),(1748,1148555360645005502),(1749,9371612591466857545780),(1750,123709353427077),(1751,123709353959557),(1752,118761551102085),(1753,30830486416546749686530052),(1754,13355434071),(1755,954875284611965077),(1756,139104933036257),(1757,549493036447842323),(1758,1148557009174192318),(1759,15100870713),(1761,3394583752918373408805),(1762,468429893160902701),(1763,1108020211259728038),(1764,31133566349611409837785129),(1765,31435871794169839217975337),(1766,161082346160172),(1767,68726725238869),(1768,135802303979684),(1769,69827377856572),(1770,743126927623495700),(1771,3726512549656854413353),(1772,54708505568571484302647369),(1773,572013784035156041),(1774,562982392772861988),(1775,8275532634131037903363990971015174),(1776,3837377684775725506565),(1777,143617668984422448746939432964),(1778,68726725271643),(1779,68726724976693),(1780,108307734503444),(1782,3837377674879584247878),(1783,30829748429675369062522886),(1784,8117540287059636330629),(1785,554003234286264358),(1787,468430991934283783),(1788,14647097629632178044934),(1789,6612323053149102333850735174090793),(1790,52232641462351),(1795,572025878461669447),(1796,572025877991931983),(1797,12839492374438441771036),(1798,68725651497020),(1799,68725584339004),(1800,1416267481562991595131506756624639025998192695),(1802,2089311041960051061932339937460228),(1803,5963285945831437142463892603076614),(1804,31435281412775142526058503),(1808,8117387147078643187766),(1810,11732696745459447185438),(1812,17531416866987303042596868),(1813,15053115190025522962517),(1814,1026941673467609245),(1815,68917036850270319936274460),(1818,139103321890992),(1819,2089311044680134223620899460161575),(1820,1499166),(1821,442398),(1822,77380587534771541570199700),(1823,68916889100670195148488732),(1824,74357498236005667501957255),(1826,3837174995301750185989),(1828,6442917929),(1830,1139510221459947574),(1832,32947065759492297493610504),(1833,140750106321055),(1837,69825297096763),(1839,1139514621787815964),(1840,1783494178157273166),(1841,9335047906772287815708),(1843,141569428867590886150781606559958345760772),(1844,563009333223710749),(1845,563000536124137532),(1846,1783460090947706924),(1849,8265132206217455468596),(1851,4464494902046164852741),(1854,99517480599700),(1855,141304223744096),(1857,27204041057649035095613458),(1858,235234904737074163655513464853),(1861,69275675443228),(1862,9297726534878826512412)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4c0f284f505dd 0x1f2c28c80ac82e3 0x156c23a8e2b1cc2 0xb7428788ff0abe) (w 0x5ce3508704815b 0x298c24880ad02e1 0xec0038475123a 0x2b647f80b10ac6)) (q (w 0x1544056812b0265 0xee47f803b0162 0x1d4a056c26f08b9 0xe40f8818d0572) (w 0x16740de80ad0956 0xbdc182814f12ee 0x296c1b240ad81aa 0x7c413688830682))) (q (q (w 0x90c0de84ab0072 0x1bd42e0863712ee 0x361c3a28b6b015a 0x2b62a9854f0a96) (w 0x52c25582471bf5 0x1f0c3a280951166 0x2565088d3b12ee 0x16e470c8e290cdd)) (q (w 0x2c62748de50b82 0x6442e080950de9 0x2dac50887451c32 0x2b472480b11bfa) (w 0x37c06c88ff000e 0x123401d89f913ca 0x2d1a04acb6b08ea 0x1b2471589eb0522)))) (q (q (q (w 0x11d42468b6b012a 0x36401d800711fe 0x2b66e28306812b 0x2c671b8b8903dd) (w 0x12ac2178d9f12ee 0x1b342e086371c32 0x23fc70786f10dea 0x11d424689f913ca)) (q (w 0x1b34056412b8076 0x31c6cf85af0cde 0x1ea425580e5000a 0x4ce50883f50ebe) (w 0x386433780c71a81 0x13a46f285c10b72 0x52c6fe81328297 0x23fc0038e490256))) (q (q (w 0x27e44f28761012a 0xec23a848d0702 0x38bc43e4095923a 0x93c12681748257) (w 0x2cf2099c24903de 0x62c099814b84e6 0x16bc70b8d9f00b2 0x31c062866f0b76)) (q (w 0x1e6425580e5000a 0xfd43af87850eea 0x36fc2718d3b1422 0x7942db84f50256) (w 0x4ce6fe86370dca 0x1e3458287ad05d9 0x1e0c3c387850ece 0x19ac2d782451c2e))))) (q (q (q (q (w 0x5c0cb8de1175e 0x4cc00180010026 0x11d450786e50c6e 0x36fc28788ff09c6) (w 0x13d428285130256 0x794003803b0b6e 0x5d2001c0950916 0x5d204bc18b012e)) (q (w 0x1640fa80ab015e 0xb8c5d680970122 0x1ea43ba83070422 0x367c69d875b0f12) (w 0x314255842f1bbe 0x23fc2718475000a 0x170c2d7866b0a1e 0x122c37585c90322))) (q (q (w 0x1414289812b1b7e 0x1c2db809509ea 0x2ddc0cf803b03ca 0x138c23a80030dd6) (w 0xec289850f11fe 0x402001c095000e 0x7bc04bc251049a 0x1640a586c916da)) (q (w 0x283c31b85bb1c2e 0xb8c32887108157 0x17240c883070422 0x16bc6cf80ab0dd6) (w 0x1406384ab0cde 0x2ae3e588050d92 0x5c6f085af1c2d 0x2ac07280010026)))) (q (q (q (w 0x1e243b287a90f32 0x11d4001855f1c56 0x36fc28788ff09c6 0x13d428285130256) (w 0x794003803b0b6e 0x1e4a001c0950916 0x18dc337828f0162 0x4e2d785c50dca)) (q (w 0x25428285131d15 0x1bbc2e080128157 0x19bc14780ad0956 0x367c25540138b5e) (w 0x1f2c36480050026 0x1bbc17282908027 0x38642de85c10cde 0x38ac3d480130e96))) (q (q (w 0xde4055855f0d92 0x36fc00184910702 0x138c289850f0256 0x11d404a84f50a0a) (w 0x16dc0f2800711fe 0xb8c37940038076 0x1ec436a833f0b72 0x377c2ae84e90ab6)) (q (w 0x27740dd81c31b3e 0x279416e80051a7e 0xc24689f9091e 0x23fc21784750076) (w 0x64473681f48027 0x386401c828b059e 0x35043af8cd50382 0xe04255801301ca)))))) (q (q (q (q (q (w 0x1c23a848f091a 0x4e01d800305ba 0x32e44bb832d1a75 0x2540c88ba4812b) (w 0x70c2178d9f06f2 0x34fc4ee84ab0376 0x279416e8475000a 0x138c282803b0006)) (q (w 0x89c47f40ab91fe 0x4c055800305ba 0x1bba057c03b0702 0x2d412382c90cce) (w 0x10dc2b081bb0312 0x1e3c03e80ad0856 0x1d543b887a51cc2 0x279416e88ff0e8a))) (q (q (w 0x4c05580070a0a 0x17040c883790702 0xec05785bd070a 0x34ea03ec4750006) (w 0x10bc70880950666 0x7042558667059e 0x6442de807d19aa 0x279416e8475015e)) (q (w 0x138c282803b0006 0xb2a03ec8ff0026 0x279416e88ff012a 0x6ec6fe803b0006) (w 0x18dc3358d41175e 0x1c2e485c71c32 0x23fc271850505ba 0x1f424880130156)))) (q (q (q (w 0x2b601d800308ea 0x12440568017033d 0x4c27180ab00fa 0x279400388ff08ea) (w 0x6ec6d040138076 0xe1403ece670f1e 0x1d1416e85b90c6e 0x1d1416e807c8157)) (q (w 0x198c18286f280fb 0x2ac73485c500fa 0x284203ec2dd1c32 0x23fc4f285c11bca) (w 0x36406f807d0e8a 0x144c4fc848d14fe 0xc01d84750026 0x2b628986f48157))) (q (q (w 0x55405a824705d5 0x10ac21b80ad029e 0x1d143c781bb0156 0xe140c882dd11fe) (w 0x37c03e85c10b7a 0x12344fc8a7f01b2 0xc009851308ea 0x56c66a40ab8076)) (q (w 0x37c03e85c10156 0x29fc4fc848d01b2 0xb7423a80130a26 0x2cb2001c03b0006) (w 0x2d6c3b4831b0e56 0x15446d583411a6a 0x3543ac80138aa6 0x23fc2a48007123a))))) (q (q (q (q (w 0x2dc001803b0b6e 0x4e2a4801280fb 0x7da055c6e91d19 0x2bf4115845b00b6) (w 0x38dc04c81911716 0x1c2436882d1037e 0x1f5c2d781890cde 0x367c3a8875b0eea)) (q (w 0x156c50883f50f36 0x10bc00980ab0ac6 0x35406c80c70956 0x11d4002807d091e) (w 0x16dc47f8549000e 0xdfc1bc83810006 0x35448e40138076 0x63418d82b880b7))) (q (q (w 0x34d43a287691c32 0x15242a985511b0e 0x34d47268d5e8133 0x226c57688e48157) (w 0x221a056ce4d1cfa 0x36ac39880ad0bda 0x3864459818d0542 0x15842ae8a110e8a)) (q (w 0x2ae04c85490156 0x393444d811312d1 0x2ac38385630ea6 0xe041bf80130132) (w 0xec00388ff094a 0x1f424780d50006 0x4e23a848d08ea 0x1f60028e1509c9)))) (q (q (q (w 0x6446fd82470f25 0x22cc255828b059e 0x1d1466a81c11c32 0x361c3e587c300fa) (w 0x26616e854f0a96 0x2e341b48e7f1615 0x2be2078886815b 0x367c2ae855b015a)) (q (w 0x12ac0e1832b085e 0x1469f89dd01b2 0x2b616e854908ea 0x70c1168e25059d) (w 0x2c616e85af0bfe 0x2bc10e8e7f1641 0x15240f284750162 0x157450840b58b6e))) (q (q (w 0xdfc3d680b50ac2 0x15743d580b4818b 0x37ec12380950f1a 0xa2c1678191085e) (w 0x70470c88b30956 0x3143e1874519aa 0xe0404c80ad05ba 0x123c4fc848d06fe)) (q (w 0xc009803b08ea 0x356205ac8ff000e 0xa2c1678191066a 0x31666a81c11c32) (w 0x156c2af8a110e8a 0xdfc04c80ad016a 0x123c4fc848d0702 0x23fc23a801305ba))))))) (q (q (q (q (q (q (w 0x4e001803b000e 0x141c69a8e3f0ed1 0x13d42a485530aa2 0x2b63b488868133) (w 0x2d600784d917d5 0x2cd408b810d0e46 0x37c05540c79c42 0x144424880d501b2)) (q (w 0x36fc0568e3f018e 0x13d42a484751ce6 0x16dc00180130132 0x79447f80070076) (w 0x2d740168a128157 0x393459a88910542 0x2ac2b187531a6a 0x79447f80070132))) (q (q (w 0x13d4001803b0b6e 0x38fc05740998026 0x141c27b87b10162 0x11d42a9854f0aa2) (w 0xc2db8549000e 0x79447f801309ea 0x1242055c03b0132 0x22b439183a709fe)) (q (w 0x15842d384ab09b2 0x2cd447987b90e62 0x152423a8e3f0a22 0xec47f84e30b6e) (w 0x4c27a80ab1ce6 0x2b60f280070006 0x13fc41883211a2d 0x177455c856101aa)))) (q (q (q (w 0x136443b821f13fa 0x221c4448e7f18de 0x16dc47f8549015a 0x2ac739803b0132) (w 0x1c001801309ea 0x42c08880b4815b 0x31427f40af8e46 0x211428880af0922)) (q (w 0x129446b89691c5a 0x13d400185b708ea 0xec04c82dd0026 0x23fc056855f0e0e) (w 0xaea057c1e50156 0x335470c8283031a 0xde403e87448163 0x2c427f84910702))) (q (q (w 0x4ac2888a110f86 0x13d42db800708ea 0x26416e801309c6 0x2b42af80ab0076) (w 0x1a7418d81e511fe 0x16dc0578b35015e 0x79400984f50076 0x1e7c0f48b9a80fb)) (q (w 0x2ae43ed84ff1a7e 0x21dc4fe85dd07aa 0x31bc2d484d9089e 0x1f443e88870e6e) (w 0xc2db8549000e 0xb7400984e309ea 0x157c055803b0132 0x234a001c8ff015a))))) (q (q (q (q (w 0xc43740078e62 0x18dc36687948027 0x296c37a86f10486 0x3c0d382b905ee) (w 0xfd442d810b0222 0x23ac23a8c9706fe 0x4c2a5854f01aa 0xb1c435403b923a)) (q (w 0x216c1a983c880fb 0xec02d800711a6 0xb6c66a403b8a92 0x44c44b8099850a) (w 0xdfc06d8d870e8a 0x325c441885b0702 0x2102055c475173e 0x220c42d80e11376))) (q (q (w 0xec2a480ab015b 0x1c05640ab923a 0x235c21188ac815f 0xec2a480ae8163) (w 0x32fa01dc91d0156 0xec47640ab8132 0x2be48283688077 0x33bc13a827b14b6)) (q (w 0xdbc18e8904816b 0x27e445440c586da 0x234c06a842308ea 0xca2063c553123a) (w 0x4a072c6df04f6 0x241201dc03b018e 0x31e1b4836f04f6 0x444095c069001d)))) (q (q (q (w 0x98c2a9820310b6 0x241438f8725000e 0xc5c52d86810d0e 0x1a8461e8963057e) (w 0x236c2fd8cf90352 0x337a099c0d50a92 0xbd40888681014e 0x258c4f9813902fa)) (q (w 0xd9413a827f04f6 0x3a0c44240a786a6 0x29c17b86f50812 0x153c2a58c9710b6) (w 0x23ac2a484750aa6 0x22a4742848c814f 0x1c46980ad0846 0x38c06d8841014e))) (q (q (w 0x152423a888301c2 0xec009813301aa 0x29e1a7836c8077 0xee48e803b11d9) (w 0x2b61a2896306c9 0xc44099c9051a95 0x52e39580c7063e 0x556395831b018d)) (q (w 0x5c601d814b0025 0xa5c08881a7001d 0xc6c02d82bd0572 0x16e00188730d3a) (w 0x361c18480990e89 0x11d4252848d06fe 0x82a0bac0db01c6 0x2ca0bbcc65034a)))))) (q (q (q (q (q (w 0x9fc165882b04a6 0x18a40bb840104da 0x102c02e88af00ea 0xfd43a7875706e6) (w 0x26465f873d0e82 0x123418482db050a 0x211c190817511c2 0x11d407080e301b6)) (q (w 0x153c2a9800310e6 0x352402d88890a96 0x258a02dc91d094a 0x26bc1b4816705e6) (w 0x38442383210a66 0x236473f80d50fda 0x33e436d8ce280bb 0x9d41928963130a))) (q (q (w 0x2ce34e831b1c6a 0xdbc1b4834312c5 0x2b344b18b1682eb 0x123a0bec1750622) (w 0x5c4439805b00ba 0xee01d800308ea 0xa9a02dc4750155 0x187463e405d8cce)) (q (w 0x5c62f181ca8157 0x191a02ec05d0de1 0x5a43818083010a 0x1ab41ad85ee8313) (w 0x64603781288317 0x444007831911f1 0x21c442281978216 0x13d4001894110be)))) (q (q (q (w 0xec28385050aa6 0x6f639880b4833f 0x234a058c0b110e1 0x3dc03e41c5833e) (w 0x144c2a48003105e 0x1a840d480aa80fb 0xec0de807c83c3 0x309203ec1c5033e)) (q (w 0x6f401d84f50006 0x4ca03ec1c500fa 0x31e063830f063a 0xc43181338e62) (w 0x141443e85131062 0x221a0cfc07d0076 0xc431819f0296 0xc0404a407d80fa))) (q (q (w 0x16c2518a9d0666 0x234a0cfc3f505b6 0x3220e2c03b0a0a 0x6c3a289dd026a) (w 0xa1402d82ab0922 0x1db423a82db0132 0x226c0a58864826b 0x2c6c69941e58006)) (q (w 0x4d40e281e483db 0x153c27b85031422 0xec27185530a0e 0x7142a981ed00fa) (w 0x1fac65f849083cb 0x138c69d8567080e 0x1f8c09a87de83db 0x26427181ed1c16))))) (q (q (q (q (w 0x52c46b413588ea 0xc0e281e510d6 0x21940998832838b 0x7b65fb882e83cb) (w 0x4ce00181e50266 0x5d418580e506d9 0x4cc072c731069a 0x152403e829f0dc6)) (q (w 0x71400181e503da 0x4cc3fc8e8c8267 0x16442a4800303ca 0x52c44d4133838a) (w 0x21c43fc886483cb 0x7943fc80e483db 0xa7c2a4800303da 0x144c03e8145038a))) (q (q (w 0x1ee2072c03b0266 0x143c23a859109c6 0x67a099c1c50076 0x4cc28784e30ac2) (w 0x3940e285910076 0x5c4337413380fa 0x1d043f7878302e3 0x124407180db00b6)) (q (w 0x12ac199832d080e 0x1584251879f059a 0x138c0018133026a 0xb6c0e285910076) (w 0x39414284750132 0x16f40ce405b80fa 0x1cf43f787770cde 0x53417f80c90e96)))) (q (q (q (w 0xaa4248801b05f2 0x16c0708513129a 0x39416d8099050a 0x138c001847500fa) (w 0x62201dc8ed0076 0xaf415c86870352 0x1c6a02dc69d064e 0x11242c3407d888e)) (q (w 0x23fa064cb331442 0x1b2c275403b8076 0x4ce29883fc81cb 0x277409ac24d0395) (w 0x1a1c4b3414d9a7e 0xaf402d81a10116 0x23e434e82b902d2 0x59c09c80ac80b7))) (q (q (w 0x2ca056c36504f6 0xcd40b840b38e6e 0x4e616582cd0e16 0x5c634e831b14a5) (w 0x24920c4c92510a9 0x216c0cfc2b9034e 0x71601d8563159e 0x6240e5c0b311d5)) (q (w 0x15442b182b9034e 0x1b4a0c4c1c50076 0x36422f84ff0e96 0xc6c5c680b101be) (w 0x11d406a81c50312 0x15442af855b0006 0x44441640b18076 0x3dc07580fb001e)))))))) (q (q (q (q (q (q (q (w 0xec2b18a63038a 0x258c10540b18162 0x37e0d48cf90c52 0x62601d855111a5) (w 0x4c0c480b10395 0x9ec1a240139106 0x2aea058c36906de 0xc7c188818992c6)) (q (w 0x72e39b81c58162 0x80a009c01311fd 0x7464b181d100c2 0xb020f2c37b1b19) (w 0x2a8c6b441ed8626 0xa9a0f8c6b5197a 0x158c42d420d844a 0x23fc44b81130076))) (q (q (w 0x35e40db82048423 0x1f446bf8d84843b 0xcbc3c68cb70cde 0x1e0c3c4824d0e16) (w 0xe9409c82cd0596 0x157c14282db08ea 0x89e20183ce843f 0x264001821f0955)) (q (w 0xec009821108ea 0x19bc2f183ae843f 0xb2c3c3870b0f8e 0x12ac2af8139059a) (w 0xb6c001821f0273 0xec23a8099050a 0x87e47f82110026 0x156c2af81e50271)))) (q (q (q (w 0xec14282db0006 0x123c06d8099091a 0x4c1088475043e 0x9d454c400391fe) (w 0xee0ba8ab10027 0x2663108cfd0bf9 0x26aa09ccaa30bf1 0x23a40bac44b034e)) (q (w 0x8a45b0421181aa 0x844441421f84aa 0x73e0e78a5a8423 0x26aa108c0030421) (w 0x23ba115c31911f2 0x210c56a8b8f14fe 0x73a116c4750006 0x1ecc00741cf8526))) (q (q (w 0x5d40658117039e 0x844115822d0d56 0x73e3998d0682eb 0x30620bac1751105) (w 0x69450c42118c42 0x8b600188e88457 0xf3a124c46b07f9 0xc9c461424f880a)) (q (w 0x9be50c821a84a7 0x9ce31183bb170d 0x27346588ae104dd 0x9be103820b04ae) (w 0xa3e26d8c331249 0xa3c15f804115f1 0xa3e26d869701ee 0x1ce417b8dd10d7d))))) (q (q (q (q (w 0x2f22148c5130de2 0xa5c09542a181ee 0xaae15f81290082 0xaac07580fb1245) (w 0x1b245568291105a 0x1cb447684db0d2e 0x24bc35f42918d2e 0x1c8c63a82bf0d02)) (q (w 0x16442db82a10522 0x238a148c4db0d2e 0x42c42742ab99b2 0x346c55682ab001e) (w 0x336447242c18d4e 0x1b0435382c1115a 0x3dc094804103fe 0x69c26d8697028a))) (q (q (w 0xb061a2836883ff 0x1bc442d82f70e72 0xb1e42086c90a26 0xb1a168c0d50b61) (w 0x3062163c8ed155a 0x33644728621125e 0x6840ff82c7115a 0x164439688970522)) (q (w 0x7fe116869702ea 0x234c148c50513f1 0x1cbc05a42c788ea 0x7fc16388a885d3) (w 0xb1e0348d2c83ff 0x1bd20ffc1ff11d5 0x22442ea85050c66 0x30f41478ae305ee)))) (q (q (q (w 0x129444986270352 0x215a147c0f70d2e 0x2ab4639800f0216 0x17ec00742eb81ee) (w 0x10461982eb11c2 0x3dc34b84db0e5a 0x3c034874c85d7 0x6a42fd811115c6)) (q (w 0x345407b88cf10aa 0x26f42ea42ed955a 0x6a417488e085df 0xa3c17582ed0542) (w 0xa3e0ff822d02ea 0x17642ea823f1379 0x189c34b8c3d15c6 0x35453f423f8352))) (q (q (w 0x11d44498833047e 0xba611f88da8543 0x2384556811110ad 0x33b42ea42eb801e) (w 0x17cc33e85d905db 0x122439682eb0c4e 0x29fc41d42eb8d2e 0x1414247430788ea)) (q (w 0x3ec17583070613 0x11d417480d501d6 0x8b40ff828f0542 0x6a446d428f82ea) (w 0xae2147c1ff051e 0x1d32150c0f70626 0xba631385f30cfa 0xba446b8507091d)))))) (q (q (q (q (q (w 0xa84422823f01aa 0xb1c105820704ae 0x237c31381a90bf6 0x8b423a81ff051e) (w 0x8fe1cf83ec83ff 0x95c5c3804f03c5 0x18ac67d8207057e 0x1a9c34084dd00ea)) (q (w 0x8fa027c6970872 0x8fe5e683f7087a 0x8fc12bc04d0785 0x13e02781a7179a) (w 0x137433e86a70e9a 0x7fc315843900ea 0x1a5c0ba84a50912 0x2ba437d41ff845a))) (q (q (w 0x19ec692823f9022 0x11d439984db1b72 0xa544b1836e851f 0x1a5c18d87350576) (w 0x1c9c3238bbe8543 0x8b466381fe8577 0x213c39a82c085d3 0x20d44518507186e)) (q (w 0xc1e1bc849085d7 0xa3c175831388ea 0xba406a80f70566 0x7fc15081a10d2e) (w 0x9ba147c8db045a 0x17ec163826f8352 0x7fc116828f0c4e 0x32d4137804e851f)))) (q (q (q (w 0xa3c315807509ba 0x5d4252848903fe 0xf46d9404f845a 0x7fe3538c8e82eb) (w 0x17642ea802f19d9 0xae414a895e84df 0x188451c428f857a 0x13e02788828543)) (q (w 0x309a099c5210265 0x2e8c24642b386a6 0x946128871085d3 0x14fa175c39b1391) (w 0x2b84137434189da 0x1cb4476426f987a 0x13744a3434f91a6 0xd6e1da83fc86b3))) (q (q (w 0xdee28f852f07f9 0x1bf41b4863f0689 0x124415185c686ff 0xe8425342a38cde) (w 0xfb421e83c28703 0x192c2c6438587d2 0xebe32a83be873f 0x18a40d583910bad)) (q (w 0x2660eb80988787 0xf26338867d0bb1 0x23fc166842f02e9 0x23d20bac4750956) (w 0x6e416643ef88ea 0x8b439c88d28807 0x2b40bd81668817 0x143c27e8976815b))))) (q (q (q (q (w 0x586313816082f7 0x103e166824d16c9 0x23b221bc29b001d 0x102c116872f1a2a) (w 0x10e666b85948817 0x262225cac71131 0x188436240998d56 0x189c34986bc88b7)) (q (w 0x2c400989f488bb 0xa8615088d28027 0x22a222fccd911c6 0x22ac116840b128e) (w 0xa44116800308be 0x1414691429188ea 0x122e1ac88a888bf 0x24146d48c1d184d))) (q (q (w 0x122a271c27b04ea 0xa46116840b0522 0x75c40683dd0411 0x139e1ac88a489cb) (w 0x234a274c62711b5 0x8b414884e91472 0x13de31386c489d3 0x13a2273c8ab09ce)) (q (w 0xa4446d44e99a2a 0x1a4c49d86bc8523 0x102c14884ff8c4e 0xa4647584e9045a) (w 0xeb61d683ab1389 0xe7a205c1c9138d 0x37340ce439f8742 0x140e22083fc89d3)))) (q (q (q (w 0x26120acc1591599 0x14464d7832104ea 0x82a109c2230425 0x1cd4116407380e6) (w 0x2fc446842918522 0x19ec11f4519912a 0x1afc4518e630b6e 0x22ac348835909ce)) (q (w 0xa8c36382e88abb 0xba6348834e8547 0x11d42d783790545 0x22ac35f42a38d22) (w 0x7146038856869f 0xa4468a84ff0546 0xa4410888e3009e 0xa8e148848b0d22))) (q (q (w 0x157411f80e11b49 0x251c2db867b1146 0x1a4445584e7069e 0xa441518cd90d6e) (w 0x30ac42c404f809e 0x84402788d10396 0xba415186910522 0x64c686404f8546)) (q (w 0xa462a884a88397 0xa8e43782d9144d 0x9644c242e9809e 0x13d41a7c36f06d2) (w 0x1a44154848f05ee 0x21ac3538db889cf 0x308c46744ff90da 0x11d4273455d91a2))))))) (q (q (q (q (q (q (w 0x139e27f82d9050a 0x1a9c41f8321039d 0x13fe3488db90cf6 0xc8468b84f50919) (w 0x157441d85b706f2 0x354348847509fe 0x20f2273c4e701c2 0x139a2b0c83f1846)) (q (w 0x139e174804f1a2a 0x135c40880e11a49 0x23444538ab509fe 0x22ac35f867b0d4e) (w 0x20fa26bc6910d6e 0x135a27fc835196a 0x11d417484e71a2a 0x187c26e86ba85d3))) (q (q (w 0x1aac44a44d78d4e 0x222a273c6bd1832 0x22a226bc89509ae 0x16a639f856789ba) (w 0x16c634884d70d56 0xc8468b84f51a45 0x16c406a85b71082 0x186447145b181c2)) (q (w 0x139c2d885b991b6 0x30222d8c2e90d22 0x20744c2884f0306 0xda456082590696) (w 0x20d22ddc321135e 0x1cfc26e85bb13da 0x1a4423a84d70d56 0x116404844d78aa2)))) (q (q (q (w 0xc4e18984d68123 0xc4c34885b909cd 0x135e6dc88d28627 0x16c418985190d4e) (w 0x1aac445431385d2 0x139e36286bd09ba 0x19742c4844d07f9 0x1c405285270a76)) (q (w 0x96449283df07c6 0x1f3c09480411a2e 0x222c4d784dd06d2 0x1a4427388331cbe) (w 0xf7e26e862e814b 0x139c05286ab0e7e 0x189445440a58d22 0x1a4425284e7014a))) (q (q (w 0x23d42c885df0e0e 0x13c17484750aa2 0x29607080d50626 0x22444198e5f039d) (w 0x73e348867b0d56 0xd2c42a856311e9 0x224441d832106d2 0x73c39f8db91156)) (q (w 0x1adc23a80e1014a 0xda2052c31305d2 0xc844d789850692 0x247427a88971082) (w 0x2941748691147a 0x225c5f888d2814b 0x1712052c2e9014a 0x24120e7c5af032a))))) (q (q (q (q (w 0xc4e38f82e99896 0x22bc482823512b5 0xc844d784dd06d2 0x1a446b884ff0e7e) (w 0x1cfc1ef86bc8697 0xd2e1a585df0d22 0x20d46258321015d 0x1cfc1a584dd115e)) (q (w 0x189429d86468697 0x24e436286ff046a 0x211c26e8321135e 0xd2c33d86a5115e) (w 0x1fd21a5c6910dc6 0xf7e1bc895b0c66 0x2b3448286570e39 0x1b5c18f8321107e))) (q (q (w 0x26bc11a82ba87c7 0x1a444ad882f0577 0xf7c15d8560889b 0x29dc348895b089a) (w 0xaee34883e312b6 0x1af43178c4b015d 0x2b9c56643df8d22 0xaec2ef83df063e)) (q (w 0xd2c1e288ed0dae 0x35c215dc04f01c2 0xd2c15d83df95ae 0xaee027847501c2) (w 0x11d439f89ed1155 0x73a1a5c34b0d6e 0x18944708d270c66 0x21cc45784dd0d8a)))) (q (q (q (w 0xd2c33d86a51ae2 0x24d20e7c69108ea 0xd7c34884751a4a 0x73c1ef82bb11da) (w 0x29402784750576 0x1c742248b32814b 0x29ac32341cf8dae 0xd2e18d88828577)) (q (w 0x1b121afcb2d1105 0x22a41efc4dd0c4a 0x2941a585a906be 0xae45e28c5a86bf) (w 0x5c6348888302e2 0xae462d85cd12e1 0x1af40b888830d22 0x220a0b8c34b0d22))) (q (q (w 0xd2c0b883e39252 0x1136590888282e3 0x86c36d829514e5 0x9642268883064a) (w 0x1a4435e836906de 0x348c43f444d8696 0x30dc42c44e7965a 0xdfc56b855d107e)) (q (w 0x220c07b8a7509b6 0x1bfc27a84e70b6e 0x1a9c33d869108ea 0xd7c0b8834b089a) (w 0x13e39a80a5009e 0x2961578d050fe1 0x256c1b482351209 0x28ea0b8c321135e)))))) (q (q (q (q (q (w 0x8d602786030d22 0x159a1afc6a711c5 0x180c39a86c50c1e 0x122c1d28a5886ff) (w 0x11d41af837f10de 0x1cd411a86a5009e 0x1b1426d88d2846b 0x1cd40278603046a)) (q (w 0x8d627683fc809f 0x8b21afc04f11d1 0x3dc161404f809e 0x174c5cc85d886ff) (w 0xb7c437444d8d32 0x139e577886e8917 0xff436c851f0dfd 0x136442d8ab517d2))) (q (q (w 0x219a27fc8d31856 0x1a6427f451993ae 0xd7c28c84e71a2a 0x37542ec44ff809e) (w 0x2104070899306e2 0x16cc27f82f70642 0x180c24584e70d32 0x32ca27fc35f009e)) (q (w 0x71442d45198532 0x13fe27f85279856 0x238a2aec9630411 0x73c11a44ff89fe) (w 0x256c20f82e91666 0x1a6447686ad126a 0x195c6de423589ce 0x23b41748acd0ac3)))) (q (q (q (w 0x23b211ac23509ce 0x13b406445898296 0x1ab417489351666 0x195c2fc44ed8d32) (w 0x238c2c482348b53 0x13fe1af804f09fe 0x33941608c2b10b5 0x220c27386030b66)) (q (w 0xd2c27f835f009e 0x141c52742c189fe 0x154442d88410b63 0x2cc0e2837f11a6) (w 0x238c16084ff1106 0x8d611a88e28583 0x23b21bfc14b1111 0xb0411a837f02aa))) (q (q (w 0x5561af804f09fe 0x8d643785270b11 0xd7c02781550c2e 0x55668a88d2809f) (w 0x1cac47682c18e6e 0x6ac055404f809e 0x28142ae40ab8722 0x149e03a88a889ff)) (q (w 0x13fa160c2c1173d 0x97432f44ff80ea 0x183416082348b73 0x13c371835f0006) (w 0x4e609c85fc809f 0x2b3418f89050ac1 0x9be0d4826e846b 0x1ab410d8a050b51))))) (q (q (q (q (w 0xd7e1c589de8583 0x166a032c06504e5 0x15fc5bf427388a6 0x114e0e582a68717) (w 0x158637d84151021 0x50a2bfc18f054d 0x1540fa45a989e2 0x16ee0158b4a80ab)) (q (w 0x25422dec4c3133d 0x1a4c62a45c98d52 0x177630489e28b9b 0x8da2f1c731102d) (w 0x18546e542378d2a 0x17b616c8dc88bcf 0x263a27fc62309fd 0x1cac0b845ef8e62))) (q (q (w 0x139631184e482e3 0x16a137c6a104dd 0x140a6405b864e 0x5361d381cc800b) (w 0x25f20e5c2d90395 0x31820e6c69d064e 0x1a3425085d10476 0x14e415e86870e06)) (q (w 0xc9c08282b90d3a 0x106c2e586c4820b 0x1bec267867f0932 0x1a44540867b0a56) (w 0x181c69745cb8e66 0x17ce1818d8a8ba3 0x8fa2ffc43d0bed 0x1bf211fc6d90a3e)))) (q (q (q (w 0x2d544ad42bb8576 0x183e2ba8be68c13 0x2a82315c6ab0e7d 0x12c218ac69d062a) (w 0x12c62d986190caa 0x21da31fc0e11065 0x20fa329c83501c2 0x20f232ec88101c2)) (q (w 0x21ba32fc87f01c2 0x275c437467d8c1a 0x118623085768d77 0x236a2bbc3bb001d) (w 0xa6416046bd961e 0x75c0ae8cb30d16 0x7c613381f08583 0xff2052c1950149))) (q (q (w 0x261a368c5230a6a 0x73a078c0f10906 0x8d449a46d3869a 0x113401683ea8dab) (w 0x14e430d838d137e 0x9e44c243eb8b66 0x203c48d46e586d6 0x166a374c69b0dae)) (q (w 0x15441fa86f39752 0x2e7c27d850b0e96 0x184c3f847059082 0x1c2e0c98e168e13) (w 0xe0e33583830b8d 0x188404c804d1019 0x75c35a8cfe8133 0x16cc0d58a2c8cd7))))))))) (q (q (q (q (q (q (q (q (w 0x192c6da858c8e37 0x154414886650e1e 0x7c60f88d968523 0x156c23d86cf09d5) (w 0xbe417f879289d7 0x34841be89828b1b 0xa1c15446cf8336 0x18043458cb28e47)) (q (w 0x241c1d0864b0656 0x1ad425484ad12a6 0xb3401e84ac8e4f 0x17e422383fc807b) (w 0x128450283930bfa 0x19ec34286db0db2 0x1b6e30e85b30d36 0x200a394c39307f9))) (q (q (w 0x75c148473386e2 0x2c0c2188bb08523 0xe1a3a0c4ad12a6 0x95448347438f6a) (w 0x1d063a089530952 0xa140ca818f19a1 0xfdc1fc85868e9b 0x1d3e23d84a88b0f)) (q (w 0x39a3a8c55b0e81 0xa423a9c73d0eba 0x11f425442918c46 0x166c59d8b968eab) (w 0x6ec4f047579ac6 0x30344d54759866a 0x2e604d80b88eb7 0x1e523aec27906d9)))) (q (q (q (w 0x27743aa82e7049a 0x2f3c0e5847d1a7e 0x253454e8223050a 0x375a173c28516b2) (w 0x2c623b0c19514ba 0x294401876381aa 0x38644e247658d36 0x641ba87511b02)) (q (w 0x200c157866d0512 0x1d4630b81951bae 0x1b0e40186c3055d 0x1d9e06b80dd0e91) (w 0x1da626a86a70e7d 0x22e23b3c7670b19 0xa146eb476d809e 0x1b4e35886d28ee3))) (q (q (w 0x348211bc2370d89 0xeb61d6877581ba 0x1a6c29184810931 0x1dee51388968eef) (w 0x216c3bec5530959 0x1dfe0e288e3074a 0x14423c0c3331bdd 0x204c44b45118a72)) (q (w 0x1d8c3fa47898656 0x1e2e22a8dec8ec7 0xca3c8c2dd1959 0x16dc59647978b22) (w 0x70c6ba47998636 0x33e4437867d05ba 0x1e6446d8c4b0436 0x1ab4325865b11c6))))) (q (q (q (q (w 0x16140e788970e42 0x148c29a83fd0716 0xe2e1a988831282 0x1e6610a821706b9) (w 0xa723cfc2d910dd 0x33634784a1019a 0x1e8634d85391885 0x8da201c4030bf9)) (q (w 0xdc43fa423789aa 0x25345ac87668f4b 0x255a3d4c2850eb2 0x33ac53747b189a6) (w 0x1ed6268890a8f67 0x1d86437876111b5 0x16b411f8c8307f9 0x8fe295869b09a2))) (q (q (w 0x2e6007805f0171 0x2b3423780ed166e 0x30c424e85bb0622 0x1bfc3d08d611852) (w 0xff436c84810eee 0x14ac2d68c830d36 0x134413547b989a2 0x22a23e0c52b0f7f)) (q (w 0x19fc25047c3998a 0x14ac3df823e8f8b 0x3b413c80b8847f 0x12746188acd0b76) (w 0x1ddc37f8d610f42 0x11bc1fe86d90902 0x13443df85ad1906 0x2dc205cc52b0d36)))) (q (q (q (w 0x375c5c583751b8a 0x16bc30881950bba 0x115422883f481db 0x5442ddc4eb0b2a) (w 0x1d2c3a28757028e 0x1d5454e82a7002e 0x39120a3c285007a 0x396c3aa87530f4e)) (q (w 0x2d642a887590f52 0x193407647a1850a 0x23d42e8866d08f6 0x1154285859c81db) (w 0x1e9e6c989248a17 0xcbc22947a98a72 0x114e1428b590eaa 0xa9c5ac8c150395))) (q (q (w 0x114e142875508a6 0x8f605e823d003d 0x1d823dfc0d50f89 0x220c31984e705ee) (w 0x21cc3b288888ec3 0x56444947c591c2 0x220c17b84530eca 0x1a143e2855110de)) (q (w 0x246c37d899b0cf6 0x139c17b869b0ec2 0x28c00f41598636 0x1d8640c844f166e) (w 0x16142cc81811091 0xd4432d87210a92 0x16540c287608ecb 0x2b343b288690b32)))))) (q (q (q (q (q (w 0x1b444178311063e 0x14d429c84f5094a 0x241432d87208ec3 0xff4476831f159a) (w 0x375a32dc5490aa2 0x220c46d8765922e 0x1d8418d82f70cb6 0x5660ac85230a6a)) (q (w 0xc6c32dc48b1105 0x1d8c052415982b2 0x2222052c69b0916 0x1a1434380a50a8e) (w 0x1c0437f88e10c66 0xaea052c69b126a 0x14d4476869b0dae 0x296273886f014a))) (q (q (w 0x225c3b0c93710b5 0x17140ca88828ec7 0x198c37e863311b6 0x24c2a887130d8e) (w 0x21bc273869b1642 0xf9a049c159014a 0x1dec47140a58702 0x8d4441848b1636)) (q (w 0x12620acc8ed0636 0xc6c4aa438189a6 0x5660ac886e8ef7 0x238a3e2c7550ea5) (w 0x1f4614287c99a52 0x1b4c0e788970d5a 0x21bc24583fd05d2 0x148c049895b0c7a)))) (q (q (q (w 0x56434d86d70dfe 0x154c3c888e28fa7 0x1b4c42d84ed112e 0x21bc25283fd0716) (w 0x148c049895b0c7a 0x56434d86d70dfe 0x29a0acc8ed0fa6 0x245c15340a784f2)) (q (w 0x2cec1218977031e 0xc8417b8841159a 0x2ea45af85511ac6 0x38ea1c5c5510b36) (w 0x13b62a882f708a6 0x213c63d8d931611 0xe2c27646d3909a 0x196c18d886f1106))) (q (q (w 0x60471c438b8636 0xc84276c841112e 0x1e46543875c8cb7 0xbdc2a884530cb5) (w 0x206c053884a8cb7 0x1dec0c28181159a 0xe2c18d886f0cb6 0x1d7440d40a782b2)) (q (w 0x1dec5438185159a 0xe2c053848b024a 0x21bc35b831f0636 0x11cc25440a782b2) (w 0x151c2698d9a8717 0xe061c683808cb7 0xcac372882503f2 0x1bfc34286c70e26))))) (q (q (q (q (w 0x1a6c2cc859b09ea 0x24c0ac80a70aa2 0x220c65488968dcb 0x122c43782dd0ebb) (w 0xb9c0e587a08ef7 0xa1401e87551cb6 0x11a0e5c55108a6 0xd3c5608e530a72)) (q (w 0xfac42047a18d36 0x1aec17388e3029e 0x114c0e58e5b0cfa 0x154402786e3053e) (w 0x31a444142e790de 0x24c3d0889705ce 0x24e37280a702b2 0x1e84092896b0585))) (q (q (w 0x24c245886f05ba 0x29c35b804f0dca 0x29e2698c448127 0x4a2049c09311a5) (w 0x134c5b3412582be 0x31243428a410942 0x1a6c07c824102d2 0x1d420acc3210a72)) (q (w 0x2e4a076c55101da 0xb0e31d880301ba 0x199c2028ba716e1 0xb9e17f8d770e12) (w 0x2d32076c0ed0585 0x1a3438184a10f4e 0x151c15c87630d0e 0x220c4ba831b1952)))) (q (q (q (w 0x3b2161c69b009e 0x1edc161863b02ae 0x2ea43e58a110ff6 0x13c37188db173e) (w 0x1272076c4fb09ea 0x24a0abc4d30716 0x358c437859101da 0x3b6273859b0b32)) (q (w 0x5242ca84eb05cd 0xb9e3b28153029e 0x2cdc57d844f1691 0xc5415c859507fa) (w 0xc6c27a85230a6a 0xb9c44189750586 0x236c5cf882510b6 0x1644049804f0dc6))) (q (q (w 0x3b40c0818510de 0xb0e2a88b9e81db 0x164404980ed0dc6 0xb9e0ac884081db) (w 0xb9a120c2411891 0x56442340ed81da 0x14e412043eb8e56 0x1d2c48b803c8483)) (q (w 0x364c22644538eaa 0x174c37b838d18ee 0x954328444d8b66 0x199448385238e1e) (w 0x2e7c55f84a90c77 0x18c05246e58dc6 0x31ec24c800f08e6 0x22a41c684d31b26))))))) (q (q (q (q (q (q (w 0x1bcc3ce87ff0dca 0x13d434d86e3173e 0x166c227859909f6 0xd6e1ad83e6814b) (w 0x29237bcdb1001d 0x146a052c6e30586 0x166c5ce86f30e9e 0x29402786e30b32)) (q (w 0xb0c2c8809301da 0x2962c880930dc6 0x358a28dc0f90935 0x24c37180a50586) (w 0xe3422640a58b22 0x180c34d86bb11c6 0x151c14a8c1e889b 0xaa419588830636))) (q (q (w 0x12a434d866d120e 0x1b8c5cf815302a2 0x1b922a3c185104a 0x114422a87cb100a) (w 0x151e2a385950e9e 0x1284372c3991355 0x72c44b84a908e6 0x14e407c81051106)) (q (w 0x1b8c5cf85471082 0x18c20e5c69b009e 0x12862ed85d70b66 0x21bc05281cb01d9) (w 0x1b8c16185910126 0x248a0e5c5910126 0x492161cc7b1b26 0x16541fe844f0142)))) (q (q (q (w 0x1c416184f50a6a 0x6140c0882510b6 0x1ddc3718b9f0aa2 0x55a038c4d3071a) (w 0x210429c812581f2 0x154434d88a900e2 0x164404986e3173e 0x1c60e580a501da)) (q (w 0x146a052c46307f9 0x211c1c684d30a72 0x19f422641cb915e 0x3b403885910126) (w 0x24e0c588e280e3 0x1c2076c38d1b21 0x71442c40718ef6 0x11360c088608317))) (q (q (w 0x1b522a3c77f00e1 0x1c0e2cc88ed09ea 0x7140a5844d108d 0x1a6c3818546889b) (w 0x2a743df80c88a8f 0x204417b83f90836 0x1ba4482891b126a 0x32634d84a50dae)) (q (w 0x239c27d83ad0959 0x71406488e1108e 0x166427a8d630eaa 0x1c42c88159089a) (w 0x13ec6cf46e9850a 0x177c25688470852 0xa1401e86e90192 0x7142cc84f51ac6))))) (q (q (q (q (w 0x564226859b0a8e 0xcc1bf80710b22 0x2a72064c0710b22 0x3220a8c15302a2) (w 0x1d8a064c6e3173e 0x324162837f838a 0x37436746e980e2 0x1c1446d88410d9f)) (q (w 0x5242dd47038b32 0x1dd40a3845302a6 0x1c0c14288db1082 0x3240ac87550dc6) (w 0x51e142803d0dd2 0x236c42087750e09 0x368c0888aea82a7 0x149c45484d318d6))) (q (q (w 0xb140a384538ec6 0xcc44180c900e2 0xe0a064c0710b22 0x66415782a701ba) (w 0x1f2c4bb87b70b1a 0x151a0a3cb3b1422 0x22721c1c6e3173e 0x26b20a5c17d0296)) (q (w 0x52c39588af1b26 0x1c42cc84f50706 0x60408988608297 0x113439583eb113a) (w 0x52e0ac80710296 0x51c32783390e29 0x216c1488b5f11c6 0x358c46d88971152)))) (q (q (q (w 0xdb41328acc828f 0x9fc03780bf06de 0xa4608e8af682fb 0x21043678b030ead) (w 0x44c0a3433991b6 0x1bcc19c8841112e 0x213407e8924828f 0x20cc445818118d6)) (q (w 0x13c27681468673 0x3240a5815900e2 0x1d4a064c0c90eba 0x4944164147802e) (w 0x44c4274125909e 0x55e0ab888b0297 0x238a1c1c2f10705 0x2b3455f81770c3a))) (q (q (w 0x9fc037827784ee 0x1164227882510b6 0x3241c180710b36 0x1bc22782768707) (w 0x209442d859504fe 0x9de0c2818102a2 0x5dc10481d31599 0xcc13b888287d7)) (q (w 0xe0c06480710b22 0x21045cf851084ef 0xe0e178869b0dc6 0x2b607c83210159) (w 0xe0c420885b0a72 0x19aa13bc07104ee 0x18741c1ccbd009a 0x225c55f88e30b66)))))) (q (q (q (q (q (w 0x144603883c5094a 0x48a13bc2770192 0xfb22a3c1d9019e 0xe34269858d8c52) (w 0x16322ddc5271152 0x16361c684d300ea 0x166c22782770b75 0x212a367c0710192)) (q (w 0x13d40a888770586 0x1bce22785ba8dd3 0x60401986e90b2a 0x32403885910d9e) (w 0x1bcc2cd46e984ee 0x1132381c0710de7 0xbc40e5872b1842 0x2b416188348397))) (q (q (w 0x1632056c69b024a 0x14e42ca8835089e 0x1ddc052412589ea 0xe34269858d08d2) (w 0x2b2052c835102a 0x1ba438181cb024a 0x72e13b80c900e2 0x1a6c369829102ad)) (q (w 0x113c2c6814a82af 0xce40ab84f50b2a 0x26aa0a5c1450302 0x5a4445881d00fe) (w 0x29407c832101da 0x52c09280ad0306 0x9dc0e586cf014b 0x220a056c0710192)))) (q (q (q (w 0x1c42c880c98066 0x129a092c0ad05b6 0x1e431d801d0796 0x2afc1be819b01ba) (w 0x1ffc58180c1173e 0x2844037827f02fa 0x236c44188250f3a 0x113c2c886e30066)) (q (w 0x1c427d845908a2 0x166c2cc8d6305ce 0x1e60ac84ec803b 0x4942888125003a) (w 0x52e1fd8a36803b 0x1874037827f07d5 0xce019887682af 0x225c4548d931355))) (q (q (w 0x166427a8125003a 0x604088884a824b 0x3fc07e8961001e 0x134c03a8c6b1b46) (w 0xce2c882db0066 0x49401980a500f1 0x1c402780ad003a 0x1b8c5cf81c4803b)) (q (w 0xce2a9855110b6 0xe1a00ec071003a 0x561e983cf002a 0x23b2019c03300e1) (w 0xe8420140798aa2 0x2b63418600814b 0x26fa092c68906bd 0x1bcc35e41598c52))))) (q (q (q (q (w 0x74038860b0bbe 0x302436a40338066 0x5f6019869b11c6 0x2d6c0e5c35310b5) (w 0x15242a9818b0d5a 0xcc038872b02fa 0x9840ab882482fb 0x54a0c5c3c508b2)) (q (w 0x62c45485bb0f52 0xf42cd8599089e 0xbc442d837f0eaa 0x225c476828505b6) (w 0x1c437188e31106 0xce019817d003a 0x31ec1c6857707d1 0x54e38d84d300ea))) (q (q (w 0xce0be80790065 0xce019879700e1 0x10f41fe81250f61 0x1d42c6877707d2) (w 0x1f0c1c6869b09a6 0x7430180710d7a 0x9841e2845280f3 0x49600e80710b12)) (q (w 0x614412815710b5 0x151c10441578302 0x22c037827f02ee 0x5a40b38c490c7a) (w 0x14e407c83210db6 0x1c6c11581571082 0x129403c81250b66 0xcc00e860300e2)))) (q (q (q (w 0x15741a185188067 0x75c3018075024b 0x1e4019807104c2 0x45c1df4157803a) (w 0x365c65e844702a6 0x180c019807902ae 0x762528071003a 0x234a019c4d30a35)) (q (w 0x3f4620401d803a 0x1e62408a1480e3 0x54e00e8737047d 0x54c39b87c10f71) (w 0x2d1456b401d803a 0x2ce059888282a7 0x23a20abc73511d1 0x18bc00e81571a12))) (q (q (w 0x5de00e88e882af 0x2bdc09480671aa1 0x1da40bb417d8222 0x1854270415782ae) (w 0x12ec25c4177832a 0x19dc25c418b88fe 0x8fe0dd8de28457 0x9de2b6851d0b49)) (q (w 0x1c624d80710931 0x2f6c2158669094d 0x13c22588ee8523 0x97e12f84928587) (w 0xb9e1fc83fb08dd 0x1b641738c290ac1 0x22ec4b984810a3e 0xbc628f8c6e85cf)))))))) (q (q (q (q (q (q (w 0x1c0219ccc5f0781 0x131c1784343863e 0x19c46e3437f8ad2 0x232402789728743) (w 0xc2e2b5830a8797 0x2b321bfc37f118d 0x25ec2d682e70f22 0x13c4b986ff063e)) (q (w 0x1b6428f873706fe 0x1cdc05c88ba85cf 0xb9c49983c517e2 0x22e205cc37f009e) (w 0xdfc02780b9003a 0x130c2b78be68173 0xdfe02788c685cf 0x46c2c743eb9172))) (q (q (w 0x1cdc2d3826b0226 0xfaa05ccb1b0172 0x2e2201c0b9098e 0xfaa05cc40309a2) (w 0x2e608d80b90a56 0x42608480770251 0x18021f5c25f1595 0x100e35984b90d12)) (q (w 0x27f2225c473091d 0x123c24a866d0552 0x19ec1e482bb05ee 0x18c422584b90ce2) (w 0xf2434484b88897 0x22e21e4c6990bb2 0x113606a802d0896 0x220c07085dd105d)))) (q (q (q (w 0x194c32f865d06f2 0x8c1e488b90896 0x100c318844d0252 0x16ac21e844107d6) (w 0x43c08483fd0ade 0x1cdc2e48d8f0232 0x13d42638dbf0172 0x42628f85330a5e)) (q (w 0x10542088ae50cbd 0x63441783fd1bae 0xa1454e82a701c2 0x11ba1e4c2f70642) (w 0x9ac6df83c918da 0x35ec62788e90e6e 0x1cdc26385a70ad2 0x220c05c88971172))) (q (q (w 0xff423583c98212 0x169c2b4826b1af6 0xfae2448737098e 0xdea208c46506f5) (w 0x422225c5ab0ade 0x112c1f584890822 0x426263873707d6 0xdec2b78c4d0791)) (q (w 0xf2626387370a56 0x92445c8c8308dd 0x35ec2d3826b0ad2 0x131c39b81090792) (w 0xdec2b78c4c8213 0xda41a782590502 0x1a7471a831b064a 0x42639b84c70212))))) (q (q (q (q (w 0x8aa124c56905e1 0x1e24474422b8ce2 0xda462780b90166 0x2ce56687370212) (w 0xb413a825f0405 0x3c059806918ae 0x131c0848119021e 0x9241fe40b38e6e)) (q (w 0x1cdc0598ab505ce 0x149403c40b3898e 0x2e631485d680f3 0x4265e8839f094d) (w 0x12e2124c3010afd 0x223212cc6810d1a 0x1762178c88f009e 0x2a640b443258c32))) (q (q (w 0x11ec2ad88f4869f 0xe7e3108c9886f7 0x75c10381d50255 0x33e4316412b821a) (w 0x756101820712c6 0x89a1e4c4c70b55 0x10641ce4227880e 0x101e2988c7087d7)) (q (w 0x37e2208c42f12ed 0x11e4247444b81b6 0x6145f2444d81b6 0x16540b7859c88a7) (w 0x11a62948ab282df 0x1652235c323091d 0x15c41e444938aae 0x130425c43c98e62)))) (q (q (q (w 0x13b6296849a89c3 0x19a427a89910b85 0x98c3304511892a 0xdba131c5fd0bee) (w 0x2cba28cc369131a 0x8c41b4451b8e5e 0x129a118c72106da 0x13b2253c47b1bca)) (q (w 0x15a462f44ed89a2 0x12ae33284aa8a3f 0xf961f28d011391 0xc14138833d0ddd) (w 0xcf607e849e84e3 0x8ca297c0ff182d 0x1a5c15c84190b9e 0x151e5188dd68a67))) (q (q (w 0x33722abc9490919 0xfae26a869507d6 0x158622a85090b39 0x2a622bbc38d1881) (w 0x15dc622457f84f2 0x17dc22484b88aef 0xef454844498d66 0x16cc40545898d66)) (q (w 0x32c06781628b1b 0x13be27781428197 0xb2a2c7c02d18ad 0x1cec1b4440f881e) (w 0x7a60f482cc8b5b 0xc9634985b30649 0xcf22ddc4cb14ad 0x3e4276433d871e)))))) (q (q (q (q (q (w 0xfb423389ca89db 0x23aa1e1c3910786 0x9458845c38b96 0x13b40208129093a) (w 0x240c2ce45c98a5a 0xfec2a145cb8a0a 0x15442cc45cf87ee 0x10fe21f84708baf)) (q (w 0x13d428689610939 0xe4c62e45dd8912 0x73e17481ce8c03 0xd9a0ffc4cb03fd) (w 0x8fa2dcc71d0b72 0x32042d5428b8516 0x288c33a86c08c63 0x85410e463b8d4e))) (q (q (w 0x194e3498c22843b 0x15fe558857f1581 0x19765ee8c8d0781 0x2432270c47f09c1) (w 0x197e220843d1226 0x2212341c22f0581 0x1abc0e746c18032 0x1cac3578312839f)) (q (w 0x73e39581ce8627 0x162a367c06307cd 0xdcc50e458b87ee 0x148e29187128da7) (w 0x11443878431079d 0x11442ca44318aaa 0x87c5e846d98aaa 0x23ec49082e30dda)))) (q (q (q (w 0x3f4578421f8d92 0x1ba607e8df08db7 0xe6a133c2670cc1 0xb5a1cdc02b083a) (w 0x1bce35887250d0e 0x27fa148c4290521 0x23ec2918e5b04aa 0x1c06364855b1512)) (q (w 0x11161df84451781 0xeee35a83bb1c81 0x1b8637083fb0cc1 0x174a381c34d06c9) (w 0x291c41c45d38e52 0x1c16458887b1196 0x23ac4208a65118d 0x1aec47447099172))) (q (q (w 0x174e34f85d28d77 0x1ca42e986410649 0x392320c6190b66 0x28aa072c47709fa) (w 0xd0a01bc039006e 0x4d416640398c86 0xddc12741358596 0x1e4c113874913d6)) (q (w 0x23d423d864f154a 0x54c197870d0eaa 0x339a0a9c3a51bee 0x89e11389eb080a) (w 0x2f42127cd590959 0xd0e47d825584aa 0x238a1bbc6910795 0x1aa42dd43cb8cfa))))) (q (q (q (q (w 0x190e10b8d7c8b77 0xd7a327c4d917d1 0x1a7c1c0435f8d32 0xc2e36e830a8703) (w 0x197a242c4850a3d 0xb643ac451f8b02 0x196e351865a8cbf 0x112233ec61117e5)) (q (w 0x46400743bd877a 0xfae07f83ea8893 0x1c22abc3790aad 0x1b41e140718d3e) (w 0x1a4616c874c8787 0x30405d825b0151 0x22b430588e48177 0x2ae055800e84b7))) (q (q (w 0x4ac386c2db112d 0x3c5f5858f1106 0x108c35e8da300ca 0x36fc301807509b2) (w 0xe0c44b458f84c2 0x1f0c2d9888305b6 0x1c4e2c78dbf0c06 0x296c10281d30f85)) (q (w 0x6a467c826f12c6 0x163c6df86030e26 0x26ac38688828e27 0x1d426c83c301be) (w 0x12946df858f0e26 0xc301804f0912 0x1346f483e88787 0x3540018603001e)))) (q (q (q (w 0x220c56988408b1f 0x4a42c780f511d6 0x11d402780751b46 0x29241f4458f89b2) (w 0x4a40018603005e 0x30ac476402f89b2 0x17f442d870d8d5a 0x3c025804d0222)) (q (w 0x13643018da3005e 0x163c1e584e70b66 0x1c340ef402f8006 0x180c085810d10b6) (w 0xc1e584e70b66 0x242c09988408e1b 0xf6c55688ed15a6 0x1c3442d88970766))) (q (q (w 0x18c007810b021a 0x136423a802f00d6 0x163c47588830796 0x216a017c003009e) (w 0x42c4768133955a 0x180c00681df0d5a 0x225c2d9804f11d6 0xc27383cb0f46)) (q (w 0x3c63a8040801b 0x29241f28371001a 0x139c1e585b30d42 0x13640018603009e) (w 0x1af4032800e801b 0x1d421180df1b46 0x13640178beb001a 0x6c0030912)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,10847144913293225033747),(3,17249067104),(6,1013420425197838421),(9,140748831056029),(10,802216581217963559589350285382),(14,139102516093015),(15,62871669684270893469147278),(16,103366240837765),(25,990909029500354717),(27,391843957597872135),(28,1153060607593390253),(29,140749770662045),(30,3468379729814993911815),(32,14496727175),(33,9076843046387410083975),(34,963883583378350217),(35,711654512695975969),(39,16979255381),(42,31434764786843090300485639),(45,9335043392732199624852),(46,4612100382582213353508),(56,574473397349129672136303476904),(57,8560194570494699405457),(60,1148538315798208669),(61,2535533960991942489960983589715985),(62,77380661420849020725223623),(72,3837359656632179826705),(73,9408965499556249985126),(74,1947346557761733558664032065798188),(75,69827377356839),(76,75264155684703896891482281),(82,609136625549358358348521988146),(83,1031441426750709908),(85,73752998423689260398952582),(86,9261373541367915528358),(87,140754602655916),(88,140750106206367),(89,16980386007),(90,140754602598569),(91,15099961385),(92,8707894637619649519780),(93,62871743390167550533894278),(98,140754602557597),(99,140754602500253),(100,123159597883444),(101,103364630306956),(102,340323245631276408314010312469946798882996),(111,1031434827734524040),(114,563001636575420442),(118,1031445275242733716),(119,99516339626118),(120,1139529467276009619),(121,77077544414117043620905126),(128,69827377872958),(130,139102516584605),(131,900799096821612576),(132,574473999819390250738065793106),(146,8560329682331811233928),(149,1044962119425269924),(150,17180385341),(151,4501419935184466468893),(153,711638568502222903),(154,88859811129698100147716102),(155,104466222137468),(156,76775866388575340004229286),(157,8117553784115361456276),(163,3099219652963989602310),(165,554663333667964613441755398280),(166,222855504012178968679329153063),(168,4464530930843183751197),(169,21104030009140120534236464362190987308),(170,123153825849429),(171,9335079439123485098071),(172,8449626716386238996644),(173,68726725247027),(174,140200551833772),(175,8154397711225463095432),(176,1121531562515169449),(178,8301958157414907936913),(183,436899746759041055),(184,140204713083037),(185,125906229543069),(186,2069021206831636289599755274829828),(187,3726683702386955296809),(189,37782363340203724858834988),(190,118761551290513),(191,1031423832416747653),(196,1153023770732339359),(197,9076811516241478590662),(200,118758598410385),(203,99517145014429),(207,846776247090667668),(222,140202833518761),(226,140754468282527),(229,17114325022),(230,139100368904339),(231,1148557008570081487),(232,837765749301084295),(234,614087780099689331463759888520),(240,1040457421158785193),(242,27203967239142594794635270),(244,2066283061725517619209),(246,73751153519583464705466516),(248,9371986446865275478185),(252,109957673000977),(255,1121530463137751209),(262,4021660454836207239213),(264,1153058410180960425),(265,4575067281746162917404),(270,70126110063690805383864486),(271,4686035996358868369436),(275,4686036001855420047430),(277,1103503968993730758),(278,136346421878869),(280,1153061709185532094),(281,9187451443338951557268),(282,140204712976573),(283,1153058408100176040),(286,62871669742819887648219278),(287,17531453724441157293981700),(288,76473782489599975722557588),(292,4611938249146934599721),(295,38386604848545360238723116),(296,572024227046481959),(297,139100368961693),(298,572025878461538351),(299,126458200178887),(300,999917878962077875),(301,9298194951023394496617),(303,17181302951),(304,125357748330601),(305,76775866388575340004491462),(307,139654017433791),(308,1071984270166614182),(309,1153045214430691535),(311,70126147101307335890870441),(312,2535603289260181983781620975542280),(313,436900846203306001),(315,8302021240249244057759),(325,16624611785777595736539140),(327,9002857884217687482516),(328,468430991934496847),(336,136904701190240),(337,92365889396789),(341,126449676361801),(345,1148555360644874399),(347,1108016912255041711),(348,103366241058964),(349,77380587633871626778017980),(352,9408884439711296618665),(353,74960116142588407275249749),(355,11342594185),(360,118757927190549),(362,12819169447),(371,1153045214095073481),(372,140204712960191),(373,5111771404985539376773186914418820),(374,4949482416688578056022604863799428),(375,623995532835148849702751273124),(376,1139528367697477686),(387,454910297112125460),(388,563003285440184340),(389,1153061707440677047),(393,9408979025751919280343),(394,1139536062601142440),(401,68725651431484),(402,1121523316177797284),(412,4990042282019735149658621567631559),(414,9002984002601856082053),(416,8265145769249046364316),(417,69827377741871),(418,12819202207),(421,16980090932),(423,990887586070429836),(426,1040435979809603759),(428,140754200109225),(429,539807146797449369332682391687),(431,9335097462319832735945),(432,70126220906302428157116551),(443,139104664338552),(445,572013783632502857),(447,16980295765),(448,1031445275242807497),(449,574474002144125909323960737961),(450,574473699433001609407595872390),(453,14160740439),(461,116561655931021),(463,9187518980837935972488),(464,134702926586022),(470,140213118500505720377502005716250228138002),(471,77077839584549018143350918),(477,8560329705973458854023),(478,70126220951342823417462991),(481,1013376442451009593),(484,140202833797328),(485,126455112474729),(495,140754200338633),(496,117659959279749),(497,135802303709236),(501,75264044945690460455084164),(503,463922444504834121),(506,224306412503116),(513,71939609662750368669941926),(515,8302034751047589240989),(517,255033179546521786635035754500),(519,38083414072869630626856990),(520,28715308972093318854197292),(524,9002984002601856114836),(536,38387896246746154290192452),(537,38387453479846891496267846),(539,100617327526020),(540,6612318099878378303702498200322054),(541,140748159950993),(543,1008928926104912016),(546,631424986976031819071848169606),(548,14429601924),(549,1787975784867209222),(550,50583239565331),(553,436900845800628241),(557,1153058409308422313),(558,1153058410315161769),(559,4612140935321905438793),(560,8302025743848468717727),(564,9445746394417000456393),(565,563000536660934676),(566,67707446857794294348103816),(578,9076811514592278274183),(581,92367097372725),(585,436899746759172127),(589,990910679573102740),(592,614092012668439745799516389540),(593,34088619008053),(595,563009333156831302),(597,8255103046),(600,1148554809681158351),(606,1031442526463664276),(619,139104933036128),(624,1108007568553976006),(625,9408965514403348095145),(626,69823804988457783896965289),(627,125355600846953),(628,30225285519868054475153412),(629,572007736318550042),(630,123709353918621),(631,995397782834733202),(635,1153058409174204585),(639,1040442027324833961),(641,131406270963916),(645,436891499951816733),(648,5192923313018056930514795263197204),(651,29017651170518961356374044),(652,140750106345637),(653,140204444410069),(655,9445881502405955821775),(657,13503588686185123004494),(659,11342520392),(663,117110606307506),(665,5050896936657426440802229793759380),(667,121510330744989),(672,1135030266232471708),(675,37782658519624205864443945),(678,1824027674583752780),(683,3837377681477190885412),(686,1044937379474096264),(688,563003284903239712),(691,16711884872),(699,4706086069875033720009534223843460),(702,1139531116677685405),(703,140749770563729),(707,1008928926440464542),(708,8523409190731657134287),(709,1144037465621373086),(710,8560329707622524969126),(724,1004404982089474194),(726,9372081032905025372348),(728,436900846605951005),(732,633902378359595182179011248316),(733,136904768676021),(734,1040455223679312073),(737,136904298897532),(740,9003024536647970824340),(741,563003285440143392),(742,1153058409308528856),(743,1135030266232430748),(744,495452590638293065),(745,71335183677961896652873934),(747,572010485164728352),(750,604180029024783564174210605108),(753,1148555360443572383),(754,972888032578625684),(755,3800484189480675614761),(756,468430992672546863),(758,3800484172986658979881),(759,1148541612655550612),(760,9408960992659094560936),(761,562996686424023069),(765,125906229469331),(767,74357719601440902302277839),(768,8449622214436684669076),(772,77380661434362020106969276),(775,9445881507353825239241),(789,139104932790455),(792,77380661308245835498774718),(797,9187550532977523621985),(799,6715317451105015078933),(800,41376907172466382389112919395623305348),(801,95117487751301),(807,1153045213558153375),(809,140754200355045),(813,959377234703384757),(814,5172623584951930333818784113606856),(815,571987392802971689),(821,574474002033391393988452622470),(830,4464566976134219612168),(833,77077581330114942235648165),(840,143617669242685872977993678852),(861,136352864993385),(862,126459139006569),(864,30226466255621554296102933),(865,36558151411953467799060793886410874916),(866,140754200363224),(871,7969930299079227113607),(872,139103053717710),(873,436895898602676297),(874,1148557009576845532),(876,572010485164662857),(877,9002984002601855557765),(880,9372081034555299414190),(882,125908377182391),(884,990910679572619397),(889,9408911456361728368806),(891,972894627299393670),(896,314474552673895213422917165100),(897,140200350507184),(898,623986465153411262163460751410),(900,1135024768069894197),(901,48851238468251133071118254148711137285),(912,1153061708313116862),(913,270248416993779732),(915,8523220012053610348631),(916,1031444175731146949),(918,140204444647649),(921,59543433993684369912799273),(926,213856219611140),(927,139104933036248),(928,4685932413567103475716),(929,14315123807345938309124),(930,218254266122244),(931,213858904293420),(932,222652312633348),(933,224851335888900),(935,6308978775),(937,3099179116718851145732),(938,6308945939),(941,118760477745300),(943,3252501),(944,86869942132791),(947,2250741493063529701382),(949,3318043),(950,16980279383),(952,3726512549656988655657),(953,3318049),(954,3726494533608875991045),(956,3219749),(958,53332152991775),(960,2068961777548874065597864459100166),(962,3252519),(964,105015575257141),(965,3837377684225433083974),(966,216057927548972),(967,217707194990636),(969,222105241501740),(970,224854020571180),(972,1144019320927789214),(973,213861052039244),(975,92362802389045),(977,15369429173),(978,7268503610982702424105),(979,120960574890143),(983,4648863265240255922206),(985,633902376145346312360340152390),(986,1148541614803296464),(987,3252549),(989,3318085),(993,126457259958377),(994,28412966872730374338822148),(995,3318087),(996,1035858704312188969),(997,222657145061452),(998,218259904036963),(999,118760745967749),(1000,1035858704312213545),(1002,222108194734179),(1006,3763586205431351590988),(1012,77379554269379043970416786),(1016,32644834507256671550906388),(1017,567041827846181644974490099772),(1025,31435797858561011640344617),(1028,73752887527039391577047177),(1030,8560329705973257527465),(1032,77380587633871626778149068),(1033,66524614680629),(1084,136904701681880),(1109,119305065463880),(1114,8412670170691841892436),(1146,463922444504809545),(1147,80274080735366),(1149,69827377741886),(1150,572025878461472799),(1151,6308946005),(1152,779213455781740692),(1154,17114325164),(1155,69825297276990),(1156,13490077833),(1158,9408812373322977894598),(1159,3837386676579871416358),(1160,572025878662799391),(1162,572008833883766839),(1163,6308945971),(1164,140202833862860),(1165,9445881522748330311893),(1167,12147925126),(1168,69827377725500),(1170,1302660),(1171,5839167558),(1172,135802303979668),(1173,73752444958323253546483845),(1174,7969952822025367494789),(1175,141303955292256),(1176,495453140528439366),(1179,69824827285535),(1182,140749636362385),(1183,4095636601008770613294),(1184,140204712886453),(1185,1148541614937571544),(1186,1148541614803320991),(1187,1153058408301666473),(1188,3837377677628765970468),(1189,73753182891143743537709225),(1190,544965795038658580),(1191,74357498236005668642955430),(1198,1013430876733325493),(1201,12483698857),(1202,7969952819276588228756),(1206,1121530463204868279),(1207,9187577545777181286569),(1210,9999908916),(1211,3320765255823988736044),(1212,7969952817076222886035),(1215,140754602557599),(1216,120960709206197),(1220,1098981675453816980),(1221,8560262140434176327816),(1222,105015844151461),(1226,69825498669118),(1227,140204444647640),(1228,77380661402825826122817742),(1230,1044934630963486856),(1232,14429503620),(1233,1761412),(1234,118759403790472),(1235,8859074590),(1236,12282019972),(1237,1499268),(1240,563017030140600349),(1241,136905708339413),(1242,12617900199),(1243,10537312390),(1244,118757793005701),(1248,4611938249146934525981),(1249,9445881522749001547998),(1252,76171329691790631067287748),(1255,563000536661000252),(1256,14610384289870383587374),(1257,76170886956420413016080517),(1258,270246767659229220),(1259,109959283810345),(1260,118211795779765),(1261,572010484829143110),(1264,279253966913970214),(1267,75566866777478066511241399),(1268,31435797804513967284232230),(1269,69827377856604),(1270,436895898602479645),(1271,572024229194031135),(1272,140754602598545),(1273,140204578291884),(1274,140749300818077),(1275,1153017173662490781),(1277,1121526065091354820),(1280,563017029469773901),(1281,454914145604149268),(1282,1040433780048076967),(1283,936841640957542536),(1284,104466222489745),(1285,17249017982),(1286,563009333223923732),(1288,217709342736460),(1289,1026918033095172228),(1291,572023676820955167),(1293,4685896367175817945126),(1295,108308070047826),(1297,9187550532977523703905),(1298,6715317457704702353462),(1299,463901551636160553),(1300,45633491099686),(1302,8560320698775009263749),(1303,86869941936183),(1305,4612100382582213353492),(1306,75566940623001156706558099),(1308,16712007905),(1311,118760746066068),(1312,1139529467276443805),(1313,1121531563521933513),(1314,3136216739298148761629),(1316,13355376725),(1317,4095636594410358423596),(1318,4095636596059961507884),(1319,436900847075713053),(1320,136904701550793),(1322,67626274054214),(1323,1121531562716496053),(1325,12685058222),(1327,9002984003701568995476),(1328,270246767659229204),(1329,562997787881611284),(1330,562997787881807901),(1331,4612235513113438691357),(1332,1121530462735106231),(1334,9445746397715938082973),(1335,495453140528324678),(1336,140750240522385),(1338,77380587629359780008001717),(1340,140754602655889),(1341,572025878662602781),(1342,571987942692929567),(1345,1121523316177813670),(1346,136904298651829),(1347,12819292332),(1349,9445881518896482418832),(1350,136905574064343),(1351,136904298913973),(1353,140750240465053),(1354,9076811514592278274246),(1355,1148541612856877204),(1356,12685000861),(1358,544968543952085012),(1359,572025877857533981),(1360,9003038032051945513128),(1361,139654017376430),(1362,38387490413869084560539692),(1363,3837386689776091471910),(1364,8781695141208258961583),(1365,1098997068482363525),(1366,572025877991710751),(1367,4612140928724500029469),(1368,140749770719389),(1371,9445746396066469306525),(1373,140749300924575),(1375,56631157776457),(1377,140200014921894),(1378,13355860100),(1380,77380661425339424065429681),(1382,16980091054),(1384,117661166788679),(1385,562996688168853533),(1387,56630687973449),(1388,572013783363952671),(1389,972894631594852533),(1390,77681158607051135160295560),(1391,1135011022027219100),(1393,124806717800596),(1399,125352446599209),(1401,9002984002601855647877),(1402,135804183289989),(1403,14295408774),(1404,963869838073380998),(1405,125355601207437),(1408,14647106647829904506884),(1409,1787980734951661572),(1410,1824010081726464031),(1411,9371972920119111884869),(1414,8412616117600708796470),(1417,8117540287061850898564),(1418,42540427933790804668009347026909831378),(1421,17114833079),(1422,860283745827127432),(1423,1098981675319574661),(1425,68916889132202542184505492),(1426,4612172464368527310884),(1427,3136320334185749331972),(1428,56826191711672146827321412),(1429,130307430523045),(1430,9445872512250003554485),(1435,12483698833),(1436,563007134804615245),(1439,140204712845471),(1441,77380661434359819137548478),(1447,3837386691973973729321),(1448,572017632325591071),(1449,65289669037080275546341511),(1451,9408812373323179221193),(1452,252231819058290695),(1453,1148557009710989502),(1457,9298276029015122174128),(1458,4648863266889523363870),(1460,68725651243067),(1461,68725651234845),(1462,69827176046639),(1463,1148557009576886460),(1465,76775202161615765030740050),(1466,261235719509737488),(1468,3542180230654153293840),(1470,1040453574143418569),(1472,30790016966703),(1473,2066283061726054572070),(1474,68725651152941),(1475,574473094970082794893888102536),(1480,9298163434072474353694),(1487,17248010364),(1488,9003002018100078477460),(1493,9002898420463094104198),(1498,5111771402567281864138860839272596),(1499,4021840617514677665836),(1500,50583642480708),(1501,139103053660317),(1502,604183655912936430039030988932),(1505,1130537659036631188),(1507,54708505568571483967103049),(1509,981902929958609095),(1510,574473094970082794893887996036),(1511,4464566959640202780692),(1512,69827377872990),(1513,8117490733720443977873),(1514,4612154448320548937801),(1515,32946918275626545650696196),(1516,2211030262614319319231187575676989),(1518,1148538315999994054),(1519,1076486768202145926),(1520,119859250970779),(1521,140754200461527),(1525,118760746164357),(1526,139103321890964),(1528,139104932864183),(1530,136904768659639),(1532,563003286043754525),(1533,563003286044188704),(1534,1148557009711120574),(1535,118759403692165),(1536,136904567234743),(1537,99515802632324),(1538,1076457629264707728),(1539,53332153114655),(1540,121502545199136),(1541,118757189107844),(1543,30225949719762040749342724),(1544,8412674663849934520452),(1545,73752887527039391577047172),(1549,9187519006128649724039),(1551,104466222629009),(1555,1148555360644874430),(1556,8449622216635707965641),(1557,69824827531295),(1558,1153024870847832212),(1559,136904298971356),(1561,118758598484101),(1562,66498779337639292866560134),(1563,436899747228540957),(1564,8117540287063193264261),(1565,9408884439714182586569),(1567,9445881514501254799550),(1570,8449581680390569533588),(1571,9445881514501254660255),(1576,16980582615),(1577,139104933036245),(1579,118758598410373),(1580,9408879927867479834831),(1581,1121499673456427156),(1583,9076798002144061571207),(1585,1044931881915957383),(1586,103365905580191),(1587,4612230984222426505236),(1589,117111478624404),(1591,1139534415682830552),(1595,1031445275242733749),(1596,1153049059701104804),(1597,125908377215123),(1599,140750106206353),(1602,136904298799273),(1603,136904298799161),(1605,1153058410315055285),(1608,4990042282019735149658621567631494),(1609,118211795386504),(1610,120958427046042),(1613,752158319288533062),(1614,140754200477909),(1615,1121531563521876184),(1616,117110136520868),(1617,136904701649097),(1618,14497128581),(1619,140754200207543),(1621,5192923292768438699446070352977961),(1622,3800452665381654814761),(1623,139654017433777),(1625,1040435979809603750),(1628,38386715538020300621275180),(1629,604186074354943536044875022504),(1630,1040457421293019305),(1631,1842018980395655174),(1632,563003285440069692),(1633,123709689569481),(1636,572025878662783005),(1637,563017029805056045),(1638,117111478452360),(1639,436900845800644625),(1640,16616526465734369183046066279486210052),(1641,4612100380382988746797),(1642,3210102794784923336711),(1647,77078245480485827631571026),(1648,127005875388591),(1652,140754200223925),(1656,572025879535558743),(1657,563003285574426644),(1659,117111478722729),(1660,125906632220841),(1665,1107989974488637606),(1668,140754200363221),(1669,9261364524271848161428),(1671,544758907139085352216846114964),(1672,17181311037),(1673,1121499673456427141),(1674,69825498636373),(1676,9445881518349948297423),(1678,4021840609816753848364),(1681,454914145738465353),(1684,463901551636135977),(1686,92918531563652),(1688,54432000286740),(1691,954862087519248519),(1695,30790016876563),(1699,123709353525384),(1702,436899746758762513),(1703,563003284634443793),(1704,10671407236),(1705,8818336396986193051784),(1706,572025878662840349),(1707,7969952816526467080339),(1709,1049457471775875220),(1710,123709689569425),(1713,53332622811168),(1714,9187577552925013500073),(1715,16711884884),(1717,9298059812248247607377),(1719,2028389530096798342708507990704134),(1721,140749300940957),(1723,3726494533608876089364),(1728,572004986935435337),(1731,1783478785128718412),(1737,120960574890117),(1738,9076870068535266394151),(1740,31435797804513967284232200),(1742,118761551528117),(1743,30830929165428868883472390),(1745,14496718984),(1750,123709353427077),(1751,123709353959557),(1752,118761551102085),(1755,954875284611965077),(1757,549493036447842323),(1759,15100870713),(1761,3394583752918373408805),(1767,68726725238869),(1768,135802303979684),(1769,69827377856572),(1771,3726512549656854413353),(1772,54708505568571484302647369),(1773,572013784035156041),(1774,562982392772861988),(1776,3837377684775725506565),(1779,68726724976693),(1785,554003234286264358),(1787,468430991934283783),(1795,572025878461669447),(1796,572025877991931983),(1798,68725651497020),(1799,68725584339004),(1804,31435281412775142526058503),(1814,1026941673467609245),(1820,1499166),(1821,442398),(1822,77380587534771541570199700),(1826,3837174995301750185989),(1832,32947065759492297493610504),(1837,69825297096763),(1840,1783494178157273166),(1845,563000536124137532),(1851,4464494902046164852741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123a017c29b0155 0x2ee2032c48d0d82 0x13f47078dcf17b2 0x340a055c47507e2) (w 0x16fc5dc415d82ba 0xc27e8dcf0156 0x77e2d983828157 0x17cc4418a1f03c1)) (q (w 0x1f0c13086b70d76 0x3bc0f643838a26 0xa1444186a10352 0x98435b86bb0506) (w 0x7640e982cd01df 0x225c52485fd0372 0x23ac1c1884103be 0x9843e185b30d5a))) (q (q (w 0x1adc02784a50d76 0xf0c001860308ea 0x4c427541df801a 0x1f343b587cb1cc2) (w 0xb24337832f0faa 0x6e40e98d3f01de 0x1b242ef85b708ea 0x19ac44b8aad1082)) (q (w 0x180c35b86bb094a 0x23ac3e182610b66 0x19ba098c003009e 0x6a417741ed8fba) (w 0x220c10a86a103c2 0x156c0f6828501de 0x19ac44b81310212 0x16dc35d8603094a)))) (q (q (q (w 0x1f0c2ef82610b66 0x280435b83831082 0x13c4758e090d92 0xbb2077c4750006) (w 0x16cc35081e10352 0xa1408e88968263 0x216c098888303da 0x76408485630ab6)) (q (w 0x280470480ef0012 0x23b42db85df0d92 0x1aec13087c311d6 0x11d435b804f0912) (w 0x77c077c0030c06 0x2752084c3c3001a 0x4761808dd3044a 0xb5a098c5050de1))) (q (q (w 0x2e0c0f741df950e 0x7b607d8c5683c3 0x2f442ca8aa51499 0xb8c16542d791f6) (w 0x186c4a742e585ca 0xae2176c6b30b66 0x15c462f42ef81f6 0x17840ba43838d5e)) (q (w 0x13c00e88b68787 0xfc62178e0687cb 0x108e216842b17a1 0x1ca08ec2db0239) (w 0xf2c35e81a904fe 0x9e41b240738c06 0xb2c09682a8885f 0x104c2d5412d850a))))) (q (q (q (q (w 0xce4115455b8b4e 0x163e30a8d988673 0x3a21ec43d07f9 0x220a2f0c88317d6) (w 0xefc131466b927a 0x120428e8c288d77 0x33e44b182048d83 0x12d4022470d8352)) (q (w 0x258c2ae844709ca 0xa64134896d101a 0x1160eb86790d16 0x9a6353861f1485) (w 0x157636d868d1555 0xb6c4ea87671299 0xfac3468c108e27 0x25721f5ca5110f2))) (q (q (w 0x157238ac4810a3a 0x2c0c3c7471b8d46 0x1d363398bc28e3b 0x7920f1c1e30405) (w 0x1254247847708f2 0x123e19b891483cb 0x13243a8cbeb1345 0x2f546f08b268eaf)) (q (w 0xb2a3acc6150cd2 0x1d7633684771972 0x4a2092c1d70249 0x52410f476381f2) (w 0x13e427585991242 0x15441a141498aa2 0x1f3c6d18ac4843f 0xdd459c83d489d7)))) (q (q (q (w 0xe561ca849a86eb 0x359219cc6770671 0x10840b147658d26 0xfdc1fd853c8ecf) (w 0xfd431c8dce8ed3 0x694095476b8ffa 0x4ae30e82c10c3a 0x279a160c7310615)) (q (w 0x166a185c21b13e6 0xa441fa477788a2 0x165420286ec8523 0x15fc545477b8a12) (w 0x1dfe21485948aff 0x32e23c8c3fb1331 0x241c38782ff085a 0x199423b8401153a))) (q (q (w 0x165407089ed092a 0x2b7452d44018a0e 0xa5c0758c5a885b 0x2fc20b808c88ef) (w 0x23610a8279163a 0xff20f0c1bb03c1 0x38463342798c1e 0x1c3e2b589428c1f)) (q (w 0x220a3cbca5b1105 0x1b7438f479d99f2 0x22f23d4c6ad0f43 0x149409d47b18a0e) (w 0x32cc09581f08277 0x14a41ca412b83ae 0x1a8c093855c83e3 0xa2e146828a8a4b)))))) (q (q (q (q (q (w 0x1dc2146c34d0be1 0x15762f6826d1a22 0x225c142879f1a51 0x21bc146888311c6) (w 0x1b141ac86970c3e 0x22a42b3872f132e 0x1e7c2ae88e28bdb 0xd6430f88db10de)) (q (w 0x216a1acc6c507be 0x15763e78911124a 0x23ac2ae8cc91081 0xd6439c873511a6) (w 0x23b445488970ace 0x70c53e43598bda 0x234c6438c8510de 0x1a5c13488e31aaa))) (q (q (w 0x26346e8455d9106 0x1afc1b783691542 0x234c642873907be 0x3c08c88c71a2a) (w 0x1a5c6ce84771172 0x157442043df97d6 0xf7c44182f70632 0x2cb21efc883112e)) (q (w 0x1cfc18d873514ea 0x24941ef885a8abb 0x23ac2f688ed17d6 0x159c1ac88830aba) (w 0x65415743599152 0x234c6438c8510de 0x4a418180d514f6 0x3c3e7806b1082)))) (q (q (q (w 0x236c089810d10b6 0x23b431588eb1802 0xd6445481170bda 0x300c60943df8ace) (w 0xa4c5f5896f0abb 0x45c1ef88830d2e 0x159c45483591802 0xf7e2bd879086b3)) (q (w 0x2fea2b3c5830565 0x1dec65c45ed8aa2 0x17c6364811d11f6 0x236a30fc01d0ed9) (w 0x12541b885c10172 0x2534506818d0c66 0x2da205cc8eb0a0a 0x934109462b85f6))) (q (q (w 0xb2c17289ed0427 0xa1425c8473059a 0xb2c17282128f73 0x13d42a34213859a) (w 0x364c46d886f0f7f 0x2bdc00784bd18ae 0x12f6264810f0232 0x1bd42e0840917ad)) (q (w 0x38c2468cd300ba 0x14140988a330cca 0x21ba3e0c28505b6 0x1fcc46d8dd718d6) (w 0x2754154818d01aa 0x22a43e088b909a6 0x23a4475828505b6 0x1e9424d47c186b2))))) (q (q (q (q (w 0x10e23d2c4f50dd6 0xff221cc7c7160a 0x216c291813b084e 0x1c9209dc9110a9a) (w 0x19542c283b3015a 0x1e416483fd0372 0x1ab442d8b6506a6 0x11ec21c407991da)) (q (w 0x2b614282db16b2 0x25dc0568b57118d 0x2b63c988a9084e 0x231c01a86690871) (w 0xdc45be800f0b8e 0x126c0b384f1027a 0x2b429b83fd1b26 0x18d409d88ed00f2))) (q (q (w 0x238c3d28b250dce 0x1e4c3ca8a27100e 0x16dc273819503c2 0xd64474828505b6) (w 0x259418082fb05ee 0x3e4635886f09a6 0x23ac3e083031082 0x186c3e440799152)) (q (w 0xe3462286891392 0x236a056c4d30d3e 0x31ac43780ad00f2 0x22a426980f912ca) (w 0xd64474828505b6 0x23ac3e083031082 0x38c11f82cc80f3 0xb6c1428bcf01b6)))) (q (q (q (w 0x70c17688e2815b 0xc46382cd0372 0x236c16d82851152 0x2b617d8301015a) (w 0x7ac3c7844b1299 0x204c166824d0382 0x22e4056828505b6 0x1f0417d830100f2)) (q (w 0x2b61ac88e911d6 0xb3449383c30459 0x36c07184c9118e 0x21bc29380b90252) (w 0x22e414288a9015a 0xd6447482db00f2 0x170401a8c0e815b 0x3c23c84090036))) (q (q (w 0x25341848a0d092a 0x141406a80e901ea 0x3a608a885a8173 0x1e445c80b90159) (w 0x23ac3e083031082 0x3a03cc35911d2 0x132408783b70d9e 0x22451f886f0fa2)) (q (w 0x14ec0b4841d082e 0x35407088410642 0x51410940898992 0x293c42d40ad8dc6) (w 0xedc3dc81150a92 0x2e628384c90d66 0x204c166824d0815 0x238c07ac28505b6))))))) (q (q (q (q (q (q (w 0x125423c801b0172 0x210428382f913da 0x253454e8223015a 0x231c37182850112) (w 0x204a044c2db0c3e 0x2e608a80ad945e 0x2d0a09dc61f118e 0x2e7c35788130656)) (q (w 0x1b8c044813b11da 0x3a044c61f118e 0x4640878af71256 0x22e434d813b8992) (w 0x1e430f88c70112 0x1e6454835911d2 0x1c23383df07f9 0x22646983c90d5e))) (q (q (w 0x148445c860f1081 0x2bdc24d413d8a3a 0x13ac420860f1172 0x4f42d283db07ae) (w 0x23ac1dc84d90ad2 0x12f445c41c18166 0x7ae16d83030c1e 0x15242b988fd10b5)) (q (w 0x2f2c0f58841080e 0x23ac04488ed0382 0x136405983b70762 0x9dc1fe408991a6) (w 0x13b44b2846107ae 0x70626c80f90a5a 0x84e24d80d51539 0x136409e827707ae)))) (q (q (q (w 0x4f60e088410606 0x136423084f50de1 0x14a41c48212845b 0xc0c09e822d07fa) (w 0x2ab442d81c11082 0x22e426c88ed0d92 0x4f630f88eb001a 0x246413c851d1285)) (q (w 0x22e409e800708d2 0x136404488c7001a 0x8ac09d408991a6 0x216c55688c70277) (w 0x23b463788eb0f4e 0x4f626c851d0e1e 0x2b20e0caad11d5 0x1c3c476813d0ada))) (q (q (w 0x2102056c4d90a3a 0x43c0f5800f0f9e 0x231c05988eb0232 0x136405688b9001a) (w 0x2ce05c88ec815b 0x1c1e4846704f1 0x136400688c70166 0x2ce4698089015a)) (q (w 0x234c003846904f1 0x216c29581c0800f 0xb9c327826b118e 0xc0c378413d89b2) (w 0x118427a852d1082 0x4ea0e0c8eb09b2 0x216c55688c70ade 0x1cdc47586c90382))))) (q (q (q (q (w 0x2bda09dc4d9027a 0xe241f3849b00c6 0x4ec1fe84670a52 0x2cc45c800711da) (w 0x234c26c8089015a 0x22a41ac88e900f2 0x33dc4bc8c0a800f 0x231c00688b912ea)) (q (w 0x220c26c8beb0ea2 0xd6447488a9000e 0x199c2ef8174801b 0x53c412813100e6) (w 0x220c454818501b2 0x33cc00c8003000e 0x23ac2828475091a 0x23a400688d30c3e))) (q (q (w 0xa0c052407386b2 0x139c1e581730b66 0x210418c81971252 0xc301892700e6) (w 0x216c67980d51106 0x231c30f88eb180e 0x23a4003800d11a6 0x56c0ba407386b2)) (q (w 0x181430985bf000a 0x172c3e580650f0e 0x6447f854f00e6 0x1414055848d19e6) (w 0x187c475800d11a6 0x11d41ac88e90006 0x28244124065918e 0x16644768183120a)))) (q (q (q (w 0x141442d8553155a 0x33ca039c61f11d6 0xc34039819f01aa 0x37c4ce86bd09fe) (w 0x19416e886f0a4e 0x234c00388831152 0x180c30f88eb001a 0xd6447488c70006)) (q (w 0x17743bf8d9e80cb 0x1994239847b0ef6 0x12b448b8cad007a 0x1a8c42d85530952) (w 0xb7445484d31106 0x21bc2f2861f11d6 0x22e44ba8cf709a6 0xd6447488c700ca))) (q (q (w 0x234c00388831152 0x1d5c454400d801a 0x1e00680071106 0x363518bab14bd) (w 0xae2032c50d1081 0xc6c5b789411656 0x1e600188b880e7 0x2bdc0c08bfb1171)) (q (w 0x1ac3e781291082 0x22647f88b880d7 0x434007806b09a6 0x187c2a988eb022e) (w 0xd64474811b118e 0x234c00388971152 0x36ea035c0071c76 0x36bc4d440a58512)))))) (q (q (q (q (q (w 0x46c46381091172 0x1c44b806b022e 0x1e1ac88e91152 0x2ae4668109117d) (w 0x11aa056c4cd08d1 0x5b407240b38606 0x396c2cc877b05ae 0x8a4364855911f6)) (q (w 0x2e8206cc50513d6 0x1dec16b40df8d3e 0x248418282fd0292 0xbba072c50d0d92) (w 0x143441b413b835a 0xf94462413d8a0a 0x1e343d5833a8293 0x56e3978660829f))) (q (q (w 0xc942ea83930c91 0x6cc30c85b30d26 0x5d60268c1a82db 0x1b74258864107f9) (w 0x1a4c3538a350dc2 0x5b410b82150b66 0x192465d416d8f46 0x32f425a8098832f)) (q (w 0x25b20d6c5b30eca 0x5b400741c18996 0x2a8c1fb8c1b13a6 0x1cd430c85b302b6) (w 0xefa0b6c6530e5e 0x1964541817582ea 0x12fc528816d03b6 0x114095416d90f2)))) (q (q (q (w 0x1a4c0e040458c32 0x300417541c18c32 0x1a3c0e084870016 0xfec0cb82170dc2) (w 0x1a9c15b815b07ee 0x1140b6872f0f46 0x194c39a85b31446 0x1aea0adc6930c32)) (q (w 0x8ec0d983f70012 0x1a9c4fd83251392 0x5b630c85b30d26 0x2a8c0d9c2d30bf9) (w 0x1a9c1cb8197042a 0x16cc51187a30d26 0x194c39787350c32 0x30040b689ab008a))) (q (q (w 0x1cd4022872f0f46 0x6ca022c15b0ca6 0x21e40ad8045096a 0x225c30c85b30d4e) (w 0x36dc29e834e808b 0xe6c1fb83fb0cb2 0x56c0ba826282b7 0x1cd430c85b30d4e)) (q (w 0x56e329872f0e72 0x26dc1df876902d1 0x17e42fb8a9903ba 0x299441d815b1552) (w 0x22e40b688c10736 0x22ac1e28bf50996 0x18642d986a70d6e 0x1cd443c87a31106))))) (q (q (q (q (w 0x194c497872f0e72 0x5b62b587a882b7 0x116022815b112d 0x6b409583bb005d) (w 0x16cc30c8897008a 0x1a0c1cf402f8d26 0x139422383dd195e 0x1884353880d0bf2)) (q (w 0x1c5c133404583ae 0x17e40228447128e 0x9a433a83a1101a 0x1160eb86210d4e) (w 0x99c25a87170d89 0x20342fc84470132 0x188435386750742 0x49c092409983ae))) (q (q (w 0x11404c862112da 0x2663978210808b 0x1e92022c045112d 0x65459287f101aa) (w 0x4ae2a58598824b 0x2ef20adca8f1105 0x1fa4140417595e6 0x19e41aa41979562)) (q (w 0x1fa435f8197150e 0x29a20cbc6a70e72 0x65a0d6c4cf0d2a 0x4a4086800f00ce) (w 0x210406a81130082 0x231c23a8aaf0922 0x22a41bc84db0236 0x328c5f888eb11b6)))) (q (q (q (w 0x65436141979172 0x6b40cb41b38f7e 0x65e44b8045005e 0x3ec4048d670251) (w 0x1a5c14981170aba 0x46c463855311fe 0x706089885b11a6 0x55a0eec35706a9)) (q (w 0x55e02788b914a2 0x4a40078c090dd1 0x154c26a8af7021a 0x2a4a0f5c11310b6) (w 0x23b4420872f069a 0x22e423a85ed155e 0x234c00388db03d6 0x846282855683d7))) (q (q (w 0x26dc094810d11ed 0x210441282111ace 0x216c0f581810306 0x1c0898ce10c2a) (w 0x704441819511a6 0x55c475886f11b6 0x11444b8197022e 0x13540be41eb805e)) (q (w 0x23b4159885a8427 0x8b62a485510aa6 0x1a3433c80f902e9 0x61410988248477) (w 0x210453d8bf910b6 0x359c14688ed0476 0x23ac2448a51045a 0x155a109c68702ae)))))))) (q (q (q (q (q (q (q (w 0x14140ca80070c2a 0x23ac0f582131172 0x21bc46988db02ae 0x225c0cb81c11106) (w 0x225a017c02f008a 0x55e46380458236 0x1cbc2bf402f805e 0x5dc3348490832f)) (q (w 0x7060c28bf882ef 0xaba0f5c4ef02c5 0x84e0ca830301c2 0x116a0bbc37902ed) (w 0x33cc475423b8e72 0xf140034267809e 0x8ee262823a84d3 0xe5213bc54b0e9d))) (q (q (w 0x22213cc3fd0a6e 0x2643398695045a 0x2664d988b88113 0x39a116c3a70959) (w 0x1a9c04c40e7800a 0x22446340998c42 0x23b468a88c68113 0x22615080990112)) (q (w 0x2a8c65785f50439 0x1a9c31d872f04c6 0xef443c86c50b76 0x7fc33a84cb0cee) (w 0x234a04cc0890c42 0x22604480990476 0x15c447683370945 0x2adc1fe8531185e)))) (q (q (q (w 0x1ce4109884110b6 0xbc5478883022a 0x236c54686770b12 0x234c6df886f10f2) (w 0x163a04cc4cb0112 0x7fe02889f504da 0x246468c8a6d07f9 0x33c615816511da)) (q (w 0xf84091885b00ee 0x354020812903fe 0x231c43781770e12 0xbc16286a70d7e) (w 0x36fc39c84890dc6 0x5961ac83c50112 0x5940bbcc8b1105 0x234c39c80990d4e))) (q (q (w 0x173204cc8d309b6 0x1ce404c88db09b6 0x1a5464f409991a6 0x59645c88d31ace) (w 0xfac07f871b0251 0x1a9c04c816483ff 0x26426b88ea8133 0xa2c16740998d4e)) (q (w 0x195461f42138596 0x360068882843b 0x264017891101d1 0x43c0108c0a8477) (w 0x98e4d280f70632 0x842145c559149d 0x21bc46d88b9032a 0x1b14441860306b2))))) (q (q (q (q (w 0x1cbc28d82119916 0x264353823b11da 0x23ac26588790112 0x1cfc475423b98a2) (w 0x23aa146cd670d4e 0xa3611d828d06fe 0x236a150c23b118d 0xa8404c8d6708be)) (q (w 0x34546b342b3851a 0xacc329872f11da 0xa861ac80990542 0x3454476872f0421) (w 0x2243538489118e 0x84643c823b0132 0x1a9c3978c9d1171 0xace14682a10422))) (q (q (w 0x4a403b80110e81 0x21040be80f90222 0x65449b89c110b6 0x7fc44182850f3e) (w 0x236c45c886f0aa2 0x84415988ed118e 0xa8443c8359078a 0xbc2ef823b051a)) (q (w 0xd82017c0990112 0x316c44140438086 0x4445ff8d508113 0x2ca417b8cc08133) (w 0x1a3460941ff8a0a 0x115c1fa4211977a 0x19542c089c28477 0x7e60fc8824851b)))) (q (q (q (w 0xa862a584fb0b31 0x1d0a159c6d10da9 0x83437742c98f36 0x1f419c420d8602) (w 0x15c403ec6730456 0x1afc349862e8457 0x15da167c02f0d8a 0x242452b83850012)) (q (w 0x137401782330cfe 0x8ce63d838d0c4a 0xb4e0278a6311d5 0x30e216bc6a91529) (w 0x1abc3c842e78a72 0xc1618c888285fb 0x1a9439c84db059d 0xc663978a788613))) (q (q (w 0x220a11bc2371105 0x111c4e1431b9b3a 0xc963578581121a 0x1d146b786351421) (w 0x1b2c06b80dd19aa 0x1bc454e86f50cca 0xcee142830319a6 0x29521a7c50d186d)) (q (w 0xc0c19d86f10852 0xd8607c896486af 0x220a0b7c16f1025 0x27c4441437f963e) (w 0xe263398d0a870b 0x36628280d91241 0x1c6269838d00e1 0x220a1c9c54f0eed)))))) (q (q (q (q (q (w 0x15ec32e40f781ee 0xa5c441439587f6 0xe5e336820c852f 0x7c626880fd03e1) (w 0xe6e1e487310a3d 0xa720d0c1a11105 0xafc441429d853e 0xaf615e8882857f)) (q (w 0x220a186c30d1105 0x3fc4414317862e 0xae615c888281ff 0x220a075c0eb1105) (w 0x1a5c44140fb81f6 0xe8634e8882873f 0x220a1d3c6a31105 0x69c44143b18d42))) (q (q (w 0xa4e1498882834f 0x220a194c29f0651 0xa5444142b18562 0x6a60d48882852b) (w 0x220a0d7c1af1105 0xa7c0db41b18362 0xad615a8882836f 0x220a193c3271105)) (q (w 0x267444143b3934a 0x8601088828773 0x220a1decadb1105 0x2aac44143c393b2) (w 0x5fe0bf88828797 0x220a1ebca711105 0xa7c56f43db95c6 0xf96594888287bb)))) (q (q (q (w 0x220a1f5cb131105 0x2624441440795f2 0x102e49688828813 0x220a20bc9411105) (w 0x2c8c441441d952e 0x10e65f58882884f 0x220a225cc771105 0x344c4414457986a)) (q (w 0x117e5d5888288b7 0x220a230cc2d1105 0x247c441446799d2 0x11ae650888288d3) (w 0x220a239cc951105 0x17ec44144799302 0x12465ff8882890f 0x220a258cbc71105))) (q (q (w 0xa7c69b44b59aae 0x12fe6ec8882897b 0x220a267c5ef1105 0x5cc44144d79c5a) (w 0x6f60de888282e7 0x220a05ac0b51105 0x16c44144d997da 0x94e129888280b7)) (q (w 0x220a082c1051105 0x9bc441428f851e 0x7360e6888284df 0x220a18ac3151105) (w 0xa7c06644e58a5e 0x139e32d8882819b 0x220a0eac1d51105 0x14cc44144eb8b76))))) (q (q (q (q (w 0x13ee14f870489e3 0x220a27fca851105 0x7b4441451b8e2a 0x147e386888283db) (w 0x220a290c74d1105 0x1c6c44142ef85de 0x67e0cf88828a47 0x220a293c7571105)) (q (w 0x4ec441442d885a 0x149629288828277 0x220a295c55d1105 0x1cc441447788ee) (w 0x98e131888280e7 0x220a04cc0991105 0x84444141ff83fe 0x1c614f80708423))) (q (q (w 0x281a14fc4c70729 0xb0c478452d80de 0xa1452242c39192 0x12f625e80408a5f) (w 0x11ca059c5130165 0xfc41e9453388c2 0x1cc4318453b8846 0xcea29ec575069a)) (q (w 0x165219dc50d05b6 0x143419d854f06ae 0x16f417e433b85b6 0xbf62b885ab1986) (w 0x1c921abc4d10b91 0x1954311840305aa 0x12e434486851876 0x1d2216ac3b70d66)))) (q (q (q (w 0x249202ac23f00aa 0xb7c02e44038872 0x32e4080405d8606 0x7bc1108dd28973) (w 0x88616f818f0602 0xb3614282db0599 0xafa2a5c04f11d5 0x5a215fc6710d02)) (q (w 0x7ae10b831d03d6 0x9aa0c7c18f1ca1 0x15161fb83fb0a8a 0x15c41e484131285) (w 0x15a6014808a8abb 0x5da206c40d0c71 0x3dc15e4177857e 0x1aac0cb4327864e))) (q (q (w 0x379c0ca840c832f 0x29a206c20f1bba 0x2bdc66640a781f2 0x242426983e7076a) (w 0x186c12b838d18f6 0x134c1c683ed07ce 0x95e63d890908fe 0x23a21f6c4130a85)) (q (w 0xfb403885438c4a 0x1c624082571986 0x6942b5c4150c91 0xe3434f81591296) (w 0x1c20acc2570d12 0x31ec48484d30ec6 0x2424666407182b2 0x28ca0accc7b092e))))))) (q (q (q (q (q (q (w 0x210424bc3030a1a 0x23ac24588d30adb 0x3b401980d50adf 0x95c661838d02b2) (w 0x10f2019c0710902 0x18a44a583e9082a 0x1a24269838d0d3e 0x95c63d89090902)) (q (w 0xfa41af843c80e3 0x7446340ed8d12 0x189423f88e902b3 0x134c1c6803301da) (w 0x31ec24082571212 0x5cc1f6403380e2 0x8cc47488c7003a 0x1c4019844b01fe))) (q (q (w 0x120423f82571986 0x5642e740338d1a 0x232a038c41308e2 0x3b64608839092e) (w 0xf9c1da86d10add 0x330c1ad407180e2 0xe041c686c10a52 0xcf463d800f00c6)) (q (w 0x8ce34f84d30066 0x57a12bc46316a5 0x217a024c3e70092 0x16542a9856d0222) (w 0x3b44698049089e 0x134c03882570da2 0x122c03184f501aa 0x1341f440498232)))) (q (q (q (w 0x31141de80490c52 0x31ec007823300c6 0xe0434f84d3067a 0x1261c68033014e) (w 0x134c19e8c7b1589 0xfa2038c0330d3e 0x12403180710a86 0x134c19e8c7b001e)) (q (w 0xce1c680330d3e 0x2652024c48107f9 0x2edc3a3854d04aa 0x18e436c87f70ff6) (w 0x1dec17182290dd6 0x23ec098850513d6 0x5ec70640638d92 0x24fc080407192ee))) (q (q (w 0xbba053c565066e 0x12141e040ed8362 0x57e35484c505ae 0x5ee5b682451be5) (w 0x8ce1ec84251795 0x57e01783fb02bd 0x155a122c66719a5 0x10a433e42559b86)) (q (w 0x1e641b3425787aa 0x180c13788b485af 0x9be44f861710de 0xae2171c4410bfd) (w 0x28c10d433d834e 0xff200fc3f7003e 0x1543c940a38c7a 0xd6e23e8ad680ab))))) (q (q (q (q (w 0x27821afc32d0945 0x52128c33504a2 0xcd65088b790f6e 0x108c326855f0865) (w 0x1e74502851e86cf 0xe0630e83b90c3a 0xe3609e87b11089 0x17f21daca251119)) (q (w 0x12521d7c5f9075e 0x223a1dcc84101c2 0xef6448888d0212 0x268a1ecc4c718ad) (w 0xfb623f84c10816 0x130407f83a702e9 0x5d646383ed08fe 0xfb626080ff0081))) (q (q (w 0xfb44d0839902e9 0x1ca0bac8c70786 0x1cbc233440b8742 0x1056105886e8827) (w 0x15c4398841d0e3d 0x19b40bf8b72883b 0x95c3ac44238506 0x185c58388e1091a)) (q (w 0x95c1d885da84af 0x1bd4319842316b2 0x95e1ed8921113a 0x29f447e81c3014d) (w 0x144c4168833108e 0x29e12b850f09fa 0xa0c533817f11b9 0x144c00882cb0426)))) (q (q (q (w 0x210c44c86c9066e 0x56c05388f110ba 0x94028886f1b7e 0x1e5c121830505ee) (w 0x148415f841d0042 0x2a7c45740a78046 0xc1417b80a7106a 0x148415f841d0042)) (q (w 0x9c410940a78046 0x20dc36483370c2e 0x214445d889f111a 0x107405388bf103e) (w 0x8429082bf060a 0x23ac08a80510046 0x1244437811b0252 0x136426384391b7e))) (q (q (w 0x3ec469815b07b2 0x29e0ba88c70022 0xaf20adc3050571 0x26820bac3a10696) (w 0x1e82053c8c7014e 0x107c5b7417f8d5e 0x84e1d0834b082e 0x95e33a868b0579)) (q (w 0x29e4638119014d 0x21045b58d4f16e9 0xb744548b81170a 0x13d423c838c84e3) (w 0x98a138c6e304e2 0x149c4378271024e 0x22e2138c0a7118e 0x894215840500e2)))))) (q (q (q (q (q (w 0x1bd42cc859d0d9a 0xf0c09e80470de2 0x9403382f7060a 0x7d40dd89a10042) (w 0x21bc02882dd03ee 0x1c607b815a804b 0x9c408a81190049 0x1a012c0a7118e)) (q (w 0x21bc012813d8c2e 0x4ea012c8c7008a 0x3ec224413b862e 0x7de463815b81d6) (w 0x1282112cc931171 0x273c37a83710c66 0xec40d882b905ee 0x12fc28286b711b6))) (q (q (w 0x43c08c806b001e 0x22ba112c2250b22 0x892138c84f01b2 0x231c012826903ee) (w 0x141c40a4025814e 0x2461bc83e50122 0x20740fbc5071a99 0x7dc4114225906a)) (q (w 0x7e41128091107a 0x94475834b10de 0x4542774091814e 0x94c26b8afb02c6) (w 0xc5404880f7039a 0x94475834b118e 0x6c60d884488123 0x21020e6c1cd04a6)))) (q (q (q (w 0xa5c0d841f78a0e 0x6c61a581750572 0x7940c286d91055 0x89442085070b3a) (w 0x3ac007803503f2 0x2440e680d501f6 0x29c463802511d6 0x9447580910362)) (q (w 0xa2c4764035918e 0x216a048c84110b6 0x2e7c42081b18516 0x3ac14b8174839b) (w 0xd2c076844881d7 0x231c01288eb01d6 0xdfc090852a82eb 0x26c04641218526))) (q (q (w 0x2402f811106ba 0x26e58e821a811b 0x8409d82ef0052 0xd94090808d001e) (w 0x231c0ba8315166e 0xd4075834b0742 0xd92046c02511d6 0x8409d80290136)) (q (w 0x46414a800f166e 0xd4046832704a6 0x3ac1a583a1118e 0x22e201ac02511d6) (w 0xfb445c408d820a 0x22e204dc8c7006a 0x26c234845f0786 0x23ac1a583a1118e))))) (q (q (q (q (w 0x3204dc035004a 0x3607f84c107da 0xd2c006826f0135 0x149c463802511d6) (w 0x275c01a409b918e 0x231c437809b0a4e 0xd0418982ba806b 0x105c36b821302e2)) (q (w 0xd2c00680350e56 0x231c01288eb0742 0x1c92006c0a70b22 0x12cc3cb83631aa6) (w 0x315c19e89050a42 0x3c09d81a700d2 0x2d4357810f0232 0x9600688c702b6))) (q (q (w 0x14ca01ac271113d 0x1cec1c680f7060a 0x16a04dc4f50b22 0xcf4224405b81ee) (w 0x22e205ac0eb0696 0x26c27a805b03ee 0x41635b85910192 0x41e07b8047020d)) (q (w 0x41c13f81cd06dd 0x44407b834b0dc6 0x149c05a80fb001e 0x215a05ac10501d6) (w 0x22e425888e101b2 0xc343ce80b1006a 0x1adc39d810512c6 0x164406480b511d6)))) (q (q (q (w 0xbdc49088ec806b 0x1cec082803506de 0x2d447586b70b22 0x231c00680250a4e) (w 0x180c0ff400d814e 0x22e446d84eb06f2 0x3446388e906b2 0x9605385910192)) (q (w 0xd626586a902c1 0x2174058825f0f2d 0x210c1c081d50516 0xd4478873b058e) (w 0x9424381a900e2 0x3429385910dc6 0x23a2012c8c7014e 0x3401288eb18a2))) (q (q (w 0x16c4214025918e 0x32462888bb0a0e 0x98a01ac4f50b22 0xd404d838d0996) (w 0x32400688c7004a 0x23a2012c0a70b22 0xa544c64035801a 0x1c40b9836f06d2)) (q (w 0x43c248844880b7 0x10fc1f340718996 0x8ca04dc4b70b16 0x4fc04d825909e6) (w 0xa54317864515f6 0xbbc01086870d1a 0xbc275845b01da 0x45409d800b00e2))))))))) (q (q (q (q (q (q (q (q (w 0x314465283c30a82 0x962005c4cb04c6 0x19241fb858b0782 0x18bc34582b10bb6) (w 0x45400585270796 0x268c004813b194a 0x132c62884eb073e 0x231c0128035005e)) (q (w 0x1c92005c0a70b22 0x104c474402597be 0x2e00688c70016 0x361a5873b07ad) (w 0x210c0c2850d0bad 0xd2c47783050016 0x34413403591e2 0x164418b8345006a))) (q (q (w 0x139c3b6873a801b 0x1cea01ac3690016 0xda401a84df003a 0x8401883450252) (w 0x2c25289250276 0xaf2010c8e90572 0x982018c6730d0e 0x2c45c800304d2)) (q (w 0xd615e83b109ca 0x1c60b184ef09ad 0x146204dc08911d1 0x26c14a88e90e5e) (w 0xd3c42d409b8572 0x2c053c8d31082 0x2cdc2b440b1899e 0x16a41b281631202)))) (q (q (q (w 0x2d628c87190b0e 0x1c94482823903d5 0xf8c00584a5016a 0xa5415c84cf0062) (w 0x2d604d8035052e 0x1ce03982e917f9 0x2c1a980b5014d 0x19e403988eb099e)) (q (w 0x3261f1809b006a 0x1cc47580b50161 0xf8c04d80350cf2 0xb7417280548163) (w 0x1bb411488971152 0x199423e84f50de2 0x22e466f845709ce 0x440768aef0006))) (q (q (w 0x2c088845f001e 0x23ac14b82930d1a 0xc41f1867900e6 0xa04121826d10de) (w 0xae460f819f045e 0xd9404d8035052a 0x3012008c0c90162 0xd4c1b28c1f045e)) (q (w 0xd414a82b9033e 0xd9202ac0110136 0xd414a821b04ba 0xd92039c0110136) (w 0x1ce15c8073045e 0x35cc20580a711d5 0xd444c68717035e 0x4402a8073120a))))) (q (q (q (q (w 0x133c04d8035052a 0x2a008c2b90016 0x314c45c40358c3e 0x23ac2a5803511d2) (w 0x24201ac3e30016 0x15646988410a1a 0xf8c4d984d509e1 0x152039c4e50d1a)) (q (w 0x22a01ac0350022 0xa457d842118fe 0x118410b847302c6 0xa615c805b0a32) (w 0x26d402086b918c5 0xcf41478963001e 0xa5423b839f0052 0x2bec03840558112))) (q (q (w 0x1d9c239405b8572 0x1ae417583f90286 0x3c02084dd09aa 0xa5402a805b01da) (w 0x1cec1cf808908ee 0xd4014801104ae 0x154027808c80ab 0x22a01ac00b006a)) (q (w 0x33c06584730a62 0x6840208191001e 0x214202ac33d0572 0x42405583bd155a) (w 0x22ea02dc591094a 0x2c252805b0586 0x15426889ab00b7 0x13644758011067a)))) (q (q (q (w 0x15601a80290e72 0x109c02d829302e5 0x23ac008859f09a2 0xa6014873909b2) (w 0x101c065817315f5 0xecc0208023001e 0x2c25280550052 0xd92014c0350572)) (q (w 0xec450981b50f32 0x101c00782bd021a 0x129402081290046 0x8e00882b90016) (w 0xbd405d83fb0281 0x26d42d1821b0502 0x2a1c0ef836906ca 0x49c086800f0276))) (q (q (w 0xec457d8293022e 0x134426d805b0812 0x4401883e30046 0xd415c84d911d6) (w 0x139402d40238052 0x136447580110112 0x1846a3805a8053 0xa5c28c800f0e72)) (q (w 0xcf44d58029052a 0xd426c88eb0046 0x22e2011c0110572 0xc647480298212) (w 0x224010800b09ca 0x2a01ac0230022 0xa5428c87390062 0xc6a02ac2b9006a)))))) (q (q (q (q (q (w 0x178202ac05509a2 0x23b202dc11109ba 0x1cc038c8b902aa 0x8401a829700b6) (w 0x2c00880550046 0x214449b888c8023 0x22e401782aa8043 0x2c4548739046e)) (q (w 0x119411e402384d2 0x6d424f84190e52 0x124428d846b056a 0x15601088ec806b) (w 0x424161405b8016 0x99401a805b00e7 0x1e5c1c28b3707ae 0x1294091840701a6))) (q (q (w 0xc3418b83050016 0x26402080230022 0x4241c282c2806b 0x2aa02dc00b094a) (w 0x16c45d8021070a 0x129401a84d10cd6 0x1da010c0230016 0x351c26885230082)) (q (w 0x9a401080358062 0x2a010c00b0046 0xd61348023006a 0x2642d181270859) (w 0x1294039405b8022 0x168400f83fc80e7 0x17c10883eb0c02 0x351c268851b00ce)))) (q (q (q (w 0x16c0398055074e 0x843988363006a 0xc5c182800b0046 0x7e1348011061a) (w 0x134425a85231a59 0x1cc45c40219a8e 0x1ce401080308047 0x8600f82690016)) (q (w 0xc3418b818900e5 0x356c0bb40318016 0x22e201aca3909b6 0x7ec55d8123096a) (w 0x1e5a02ac317094a 0x12d4011405b98f2 0xd1400584a50246 0x15402d820106da))) (q (q (w 0xc5c00580410252 0x7c01080350062 0x8a018c01104d2 0xc426889631576) (w 0x4418683170016 0x6f400f8021006a 0x24141b6401f803e 0x2092010c011062e)) (q (w 0x234c03588411a9e 0x7c1a588eb060a 0x841868b370022 0x3446a40218022) (w 0x8e09e8002801b 0x234c420855101c9 0x23ac182800b11da 0x8400f80110696))))) (q (q (q (q (w 0x23ac18280a68043 0x44005801f0696 0xd2c35b873a8063 0x1c1c0088021003e) (w 0x4a42918076806b 0x135420180990082 0x1c400540558062 0xc401a800d00aa)) (q (w 0x156008801f0e0e 0xc408881ed1aa1 0x3c0d3820a80b7 0x16c35c810b024e) (w 0xd400680550222 0x841b1801f0e0e 0x24a006c0310022 0x1b1c2548ad70a92))) (q (q (w 0x7c03583230de2 0x23ac3cb850d0062 0x2c00882f70696 0x8400f873a8063) (w 0x210401880110696 0x345058011060a 0x3600f88d30042 0x1b1c35882b719bd)) (q (w 0x248419186f111da 0xc1417b80650526 0x23ac0058317150e 0x3400887970696) (w 0x13fc474401191a6 0x351a00fc00d0022 0x43408b800f0a4a 0x42445c8011001a)))) (q (q (q (w 0x360058011003e 0x2c45c82d31081 0x3407f80f701aa 0x36030886e8017) (w 0x238a008c3c506b1 0x8c4613401f805e 0x152447a40218e5e 0x11d40e580210063)) (q (w 0x20f2010c359003e 0xfba01ac45d018e 0xd6400f80210aa6 0x1a9439780348043) (w 0x11d4569800a806b 0x348c01a82a280ab 0x31c15140358016 0xd202dc00b1076))) (q (q (w 0x1cbc02d8c2f09ea 0x16e0638840806b 0x1cb4184867309c5 0xc401a405f805e) (w 0x1541ac801f08ea 0xec0cb40318042 0xd639788911076 0x3141b6834d1065)) (q (w 0x154018803500be 0x1cbc1ac83c50042 0x44c56c882c8043 0x20fc41a8833108e) (w 0xec1674031805e 0x8401888970d56 0xc6469801109b6 0x23b42a888f511c5))))))) (q (q (q (q (q (q (w 0x8423a802f006b 0xd62018c3590062 0x8423a802f006a 0xc439c88d3006b) (w 0x84476403180aa 0x8409980308043 0x210407082d28043 0x1ce400580210026)) (q (w 0x2a009c03511a6 0xc401788e30546 0x60c2cb40138026 0x1f42b3854910b6) (w 0x23b439789970ce6 0x1aa4265802f08b2 0xd641e28013118e 0xb3a010c8250a0a))) (q (q (w 0x1aa4265872f00b6 0xd641e28013118e 0x138c0f1403191da 0xc64167867307ba) (w 0xb4476872f132e 0x43c00780670252 0x1aa4371802f0236 0x51425e8359078a)) (q (w 0x132c01084890062 0x860058013118e 0x190c06084430151 0xb6033821504fa) (w 0xc639c872f11b1 0xbc476822b11a5 0xd641e286a90996 0x231c010803117c6)))) (q (q (q (w 0x179c47140218026 0xc61ac802f0016 0x181c12a85051241 0xbc005850511c6) (w 0xd61ac83790042 0x209201dcd5d0a59 0x15241ff803b00f6 0x9c289833907fa)) (q (w 0x315c420854501aa 0x57c08c800f1866 0xbc4698a8d0e72 0x1aa426586e30912) (w 0xd442d8337021e 0xf14018886f022a 0x8400988c706b2 0x9e00988c7008a))) (q (q (w 0x156408d89ef112d 0x2a3446980210d92 0x231c01388db0d26 0x4c46380e90026) (w 0x8662888ea8027 0x4e009854b118e 0x23b40e18551154d 0xbc1ac88e311a6)) (q (w 0x170c010886f118e 0x34243018c530d4a 0x1bea013c8eb0e6a 0xf841ce402f962a) (w 0x191c13d82d68063 0x6dc0e840358df2 0x1bf418f8311159a 0x127c07e8af7006a))))) (q (q (q (q (w 0x13dc01785350062 0x1adc1bb800b038a 0x1cd465384d50042 0x314c352867f0cf6) (w 0x9c44b402191d6 0x23ac39a8ca70042 0x4600988b90022 0x12b2010c0131171)) (q (w 0xf1408d88c715a2 0x9c4888896804f 0x7c1ac885b0ab2 0x315c15140278022) (w 0x42c0888897001e 0x135400580f90226 0xc6013801f0042 0xc441281c11081))) (q (q (w 0x8426a801102fa 0x9c08a88c70aa2 0xc607c8356804f 0x158c2578669169d) (w 0x13dc085886f10b6 0x1ce40208bbd001e 0x2a3456888c70cfe 0xd641e2801f0d2a)) (q (w 0x4c0b284d515ea 0x6b444b8a390c06 0x4e010802711a6 0x6b444b80b714c1) (w 0x234c01888410606 0x2c0088695004e 0xd6010801301aa 0xb845528501025d)))) (q (q (q (w 0x6340cc820312c6 0x1b245ea85d1055a 0x225c142860306b2 0x4401888410606) (w 0x18402580d50016 0x2bdc088885b035a 0x1a5454688c70026 0x189c46d85af0042)) (q (w 0x234c51c803510de 0x265c476801f004e 0x46010869509aa 0x4e181850d0de9) (w 0xe6a00fc20710dd 0x10d45254021898e 0xc636b8608804f 0xd6447801d05e1))) (q (q (w 0x9e201dc6af07bd 0x1ab414640418206 0x15635783948097 0xb5202dc2d90ee1) (w 0x130c17e405f8b02 0x19e263855c80c3 0xa7a035c6d70625 0x2401640718d5e)) (q (w 0xb6125817a8013 0x5fa039c6ad075d 0x13e40954077920a 0x1f61d5836680f7) (w 0x1a42017c69b005d 0x182c0a940898326 0x23630883748117 0x6ca048c3f30e01)))))) (q (q (q (q (q (w 0x9ec4374093824a 0x26e0d1886e8133 0x21ba053c27510dd 0x187443740a984fe) (w 0x2c6314886e8157 0x21ba05ac62310dd 0x1bc43740b783fa 0x1d603a886e80df)) (q (w 0x21ba034c06910dd 0x76443740bb83a6 0x3260eb886e818f 0x21ba065c1a510dd) (w 0x1b443740cf8356 0x34e102886e80db 0x21ba072c20310dd 0x70c16640eb8412))) (q (q (w 0xc040c78dd281db 0x3ee06485fc81ef 0x40e264807507d1 0x155c66082a51405) (w 0x3ea082c3790a0a 0x1a7c2ed40fb8d6a 0x32cc04d8a86820f 0x3245614113803e)) (q (w 0x48e05480c08243 0x3ee07d804d077d 0xfe060803f0179 0x1cc4463876111d9) (w 0x1a46d640bd912e 0x13b407c875a824b 0x324393412789a2 0x4be09289aa8257)))) (q (q (q (w 0x2c0c00080570e15 0x5c0ce41338f0a 0xbec1438ddd0552 0x39209dc7790f1a) (w 0x33c516409b8136 0x297a09fc0ab0b66 0xa6408941418732 0x26405381b70436)) (q (w 0x2d406480eb003e 0x3ae6d889aa803f 0x26a004c0810011 0xc2c007809900d2) (w 0x19e4345868d0536 0x20609081170192 0x6600d80191299 0x253453082fb0111))) (q (q (w 0x22617d87228037 0x3cc2fc80b50889 0x86432b86870d16 0x48408b80c9042a) (w 0x2061a686ad0102 0x104204dc6b102b9 0x1c444988bd10bd2 0x44e36485af154a)) (q (w 0x48631b81990b89 0x3540708e3d1075 0x50c28883068287 0x2dd20a1c8cf06f2) (w 0x8fc4f481f300a6 0xbfc17c871301ae 0x16c0ca8d7703c2 0x237a029c2850eea))))) (q (q (q (q (w 0xb6c4ea41458066 0x5560c6894c82a7 0x56e16f861300a5 0x5760ca89491955) (w 0x1dc0ae809906dd 0x2c01d857b046a 0xee1e2826111b6 0x2646b984f50771)) (q (w 0x2bc00582150072 0xe61bc800b02ba 0x210428380e11405 0xec1fe80390642) (w 0x2c1e288db04c2 0x15ec051891a8073 0xee0e7806b0da2 0x1bfc20d83110199))) (q (q (w 0x1b5c20b88111236 0x12c15940a38d36 0xe0c64840cd8d36 0x86a0aec6af0ae2) (w 0xdac36f86570132 0x220afc71f0e42 0x11bc0b6807706a6 0xf2403389a307fa)) (q (w 0x572004c5710042 0x12ec0c58721088e 0xff203bc57108fe 0x134429e89ab03e2) (w 0x5b41fe415d8582 0x1c41fe4161843a 0x16aa010c0670042 0x6e4166406789a2)))) (q (q (q (w 0x169c28e8cc280e3 0x2b448c84cd00ce 0x34034800e815b 0x2234001888e801b) (w 0x58e228849280d3 0x2fc042809d07f9 0x264057403f807e 0x27639580c50642)) (q (w 0x264057c1b901a5 0xcac482862d13c2 0x1abc35b8b5b00d6 0x50a069c00b05b6) (w 0x16042d885b905d2 0xbdc0c680d30a92 0x2104070852f129a 0x2c3e182db0d5e))) (q (q (w 0x216c04e86d70e56 0x23ac0228007167e 0x2ce07080b281a7 0x50e1d481c9121d) (w 0x1e4c36981c71451 0x35bc3a4876b05f6 0x79406d80e3197e 0x1414082816319a6)) (q (w 0xb6c0a1828511a6 0x1143e180e90016 0x84069800711c6 0xc46340219172) (w 0x8645c80210f86 0x26405389051525 0x82062c731018a 0x2a41b2402184d2)))))))) (q (q (q (q (q (q (w 0x36e08488c681a7 0x38e1b680a71525 0x2534044830109d1 0x26820a1c2db153a) (w 0xedc05a81030722 0xff20b1c2ed018e 0x13245ee805f1316 0x17e1db80b500ea)) (q (w 0x2644f984b70e49 0x17dc05d8a9906ca 0xe205dc6ad0bf2 0x1c1c5cf88eb0096) (w 0x216c2a485b08073 0x27459f806b1082 0x27601088eb0072 0xc42bd8bbb0a7d))) (q (q (w 0x8d434c806b0daa 0x22a2018c72b0096 0x5bc074404b813a 0x195c54c80d303f2) (w 0x32c057406b8176 0xcac48289e10132 0x1ae2d982db00d6 0x141408288db0156)) (q (w 0x27616d85f31082 0x274301806b04c1 0xb6c2f980211082 0x22a40258505008a) (w 0x12e010805f11a6 0x4a4035c10b0019 0x99c42d809d81aa 0x1adc26f88c7180e)))) (q (q (q (w 0x12e025826911a6 0x36c398805f0011 0x1a2025c0210096 0x12c005405f961a) (w 0x1a608d80808097 0x2be3c280050e89 0x1ca025c04b1171 0x16cc055858d009a)) (q (w 0x2b240af40738192 0x15e41a985e312fe 0x55a05dc7310d5a 0x12c471860d0006) (w 0x32e02588e301da 0x36e17d86cd0261 0x11343a2862b0f1d 0x1c018803881db))) (q (q (w 0xc606588eb11a6 0x3b411f833313c1 0x36c6698b59089a 0x46c44b82851cee) (w 0xc4282804b05be 0x22018c0e911a6 0x32c004c73100c2 0x8c46340318062)) (q (w 0x22e4005804b0062 0xa140f087128047 0x1d4c00d403185ba 0xe616f828516b2) (w 0x54a025ce450035 0xb341b581e705ee 0x18613688130656 0xf3402c81870b39))))) (q (q (q (q (w 0x36e14282488197 0x1abc2708c5f0049 0xc92012c4c108fe 0x11fc44d84c10e56) (w 0x43c006812881db 0x8c260811915ee 0x1a3c068829c820b 0x1a6c5ad85b5068e)) (q (w 0x11fc35786d7039e 0x2c4067841481a3 0x1cac066406d80da 0x145c66989768163) (w 0x83c5db8de6819b 0x3b451388e4819f 0xf0408282df01a2 0x1abc2608c5f09c2))) (q (q (w 0x2ed2068c02308fe 0x9433986db1372 0x154087800f01fa 0x1abc23f84c118be) (w 0x34437180230f12 0x1a7c0a0402584d2 0x210429b8d0e80ab 0x236c02d815b05ee)) (q (w 0x15423f8c59112e 0x41426089a301fa 0x46c011802516fa 0x2403b40258016) (w 0x225c409832b0e62 0x8c01282690d5e 0xba004c11b0016 0x130401140258076)))) (q (q (q (w 0x15607c8bd2805f 0x1b5c29a872b0049 0x43c37b402588fe 0x333c414807780de) (w 0x9446b8b910232 0x15240118707005e 0x16042bd83fd0ae2 0x16d405140258012)) (q (w 0x14d439580b10076 0x37a017c47f0d5e 0x1044d0403b8e52 0x1dc02340418982) (w 0x1942cc40478982 0x160c2a48023008e 0x10446980250012 0x15ec2b880230232))) (q (q (w 0x1062012c0090b02 0xe9c23f84c101fe 0x23ac58d802e8083 0x16042bd83fd0046) (w 0x1ccc46d402f8012 0xee01d849b05ee 0x210426080f900aa 0x16645fc81f909ea)) (q (w 0xff42a480230b36 0xf1400485810af6 0xbc012861705be 0x3e401d8d0e805f) (w 0x15ec2c0847f0a6e 0x185c16f83c50012 0x9601184c1004a 0x210201dc18110b5)))))) (q (q (q (q (q (w 0x160c017803b004a 0xff401180410012 0x234c00485810af6 0x2600380090ae2) (w 0x11b4195808f02f1 0x7e403780a901a6 0x15f442d85590b36 0x2447588ed0642)) (q (w 0x7e2012c3fb0b22 0x36442d859d0876 0x1cec45c88ed0a0a 0x2435b80250dc6) (w 0x47c44b40258b22 0x216c1e385eb0392 0x1b6424a81e51a62 0x141c070828b0b3a))) (q (q (w 0x22e447688e31082 0x5542ec402f8012 0x2ac2d98699112e 0x280c1b888db0236) (w 0x38405988eb092a 0xbc45c88410a0e 0x15640744025804a 0xee00488ed005f)) (q (w 0x304020c07f1341 0x7e403780a9007e 0xfe01d859b089e 0x2fa023c00911d9) (w 0x216c03780a10152 0x1674145844f03f2 0x11c45c88410a0e 0x22a401283fd007e)))) (q (q (q (w 0x1bc0428122804b 0xec2cd844f03f2 0x2b34632403b804a 0x30405f8087013e) (w 0x7e442d806f0152 0x167414588eb089e 0x22e442085070166 0x9601d8025008e)) (q (w 0x164c16d848f10b5 0x940238045022a 0xfe16d848e8077 0x2a406081190081) (w 0x165422781f900de 0xbe01d8047005e 0x20ac17b832b01a5 0x211c0c2852f1026))) (q (q (w 0x20b201dc2db0012 0x164c01f8041822a 0xbc022803b02a2 0xdcc3ae403f804a) (w 0x27b4297849505fe 0x155416d884101c2 0x11401d803f1152 0x210201fc025005e)) (q (w 0x11401d803f0802 0x9645c8025005e 0xcdc3258d951435 0x16cc074855916a2) (w 0x180c3e182610d66 0x114012804705b6 0xbe1978812804b 0xee02280b9008d))))) (q (q (q (q (w 0x2edc3dd83870861 0x37746eb87fb0326 0xa1c6f382fb081a 0x13e428486c9041e) (w 0x15617d89d0807f 0x27d4053809913ed 0x268c00689b880cb 0xb40fa4077821e)) (q (w 0x44474402d837e 0x17e432c80fa8023 0x2ac35a80c90272 0x1b421b407f8b66) (w 0x4e41a480a706aa 0x32405a85b30776 0x66c38e406d8d6a 0x134c3b140858332))) (q (q (w 0xac1c48240810f 0x52a015c169027e 0xbcc10d8be104ca 0x1bc05480d30106) (w 0x23e57b81288107 0x174a04fc1251249 0x12643448107016e 0x1cc405640a18d3e)) (q (w 0x15ac39480a08147 0x2643da870f04d6 0x29e086800c8143 0xa14154814713a9) (w 0x217c49b889a815b 0xee01d80108163 0x20e2059c14911c9 0x2afa05bc845003a)))) (q (q (w 0xf4205cc3a50f66 0x2fe1648a111602 0x3063988353188d 0x53c47d80270201) (w 0x60008134804f 0x1e1416d82850286 0x1560088a9d00aa 0x2644780091139)) (w 0x1b245b6809703e9 0x12f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,88859811129698100147716101),(1,66527433515093),(2,10847144913293225033747),(3,72),(4,819724409534857270),(5,52),(6,9799016488),(8,120),(9,563009333559205917),(10,802216581217963559589350285382),(12,544973491754409989),(13,2535600798872956720188920265080850),(14,139102516093015),(15,69823878703366585937469480),(16,1148544363044741160),(17,17114497145),(18,64987585124560023427915816),(19,314474552673746576491124457502),(20,123709286195287),(21,5132021624520801701488714390216744),(22,38387232159433358982848520),(23,572023677089407029),(24,299612923607752568314836262918),(25,15369674953),(26,1139528365683712054),(27,391843957597872135),(28,20771641813691903651768930206430150660),(29,1761333),(30,3468379729814993911815),(31,172884213692881666007928198264223361835049),(32,118207969214492),(33,609136625549358438073316745351),(34,1761334),(35,14429438073),(36,117112150016204),(37,170161290143414743273124251250011679113221),(39,16979255381),(41,299612925304866541592719466525),(42,309515841119341783630297235476),(45,454896551404675113),(46,37783396389383304949039133),(47,68916667879370495026470966),(48,9445277931534329192489),(49,38388006909196199044751433),(50,140748159950888),(51,1153045214564884688),(52,140203236188200),(53,10671431720),(54,9371986446865946566696),(55,9731907624),(56,91817341542453),(57,77077544427636639535652904),(58,13490004008),(59,118761685491752),(60,116556353568855),(61,563003285842878496),(62,572025879065714767),(63,76775312972732982241976360),(64,1148544912935280680),(65,4543754984059031727239370747519016),(66,250092300902470022802883067941),(67,117111478526088),(68,562982392772861972),(69,21104030033901036940128395461229207596),(70,4612231009512804917256),(71,118761551102086),(72,38388006918200099294650412),(73,4381527874628413211676686619680809),(74,1947346557761733558664032065798188),(75,38388006927188054411386888),(76,11879686184),(77,1148520721599004838),(78,118757926436885),(79,123709353615400),(80,42540468503557238213910272396330672168),(81,140202833780937),(82,549493036447866899),(83,12282044456),(84,11879456808),(85,128108608659496),(86,207992062553521168994585952262),(87,119989650984774800725032964),(88,9297978755151737880663),(89,1035945570361876582),(90,128108608430120),(91,7896165816038547464220),(92,77380661150554969770483785),(93,1148544913673281576),(94,1157548813655130270),(95,141574081814690003534981374899370565107716),(96,140203706294431),(98,140202833322024),(99,127004801294376),(101,5841574154027289832412287703678985),(102,1393927258292580454844580497539761498816364572),(103,37782621617138756137476149),(109,4611938250246647554089),(113,140750240325672),(114,792724804889280552),(115,48854727042711423712964458425834708996),(117,118761551487112),(119,9371846775896218968120),(120,1139529467276009619),(121,77077544414117043620905126),(122,299612621486987142896661184516),(123,314474552747524545036884975624),(129,8560257634635324358696),(131,8707894651364685938852),(132,123703179010133),(137,2576175536109455283082613892792364),(142,4686036011199792324653),(144,4612154448320548741165),(146,123709353402408),(147,123709353812125),(149,8523219990610918957096),(150,1152952294623846420),(151,123709353812008),(153,65965048913993410947616298133782700073),(155,104466222137468),(157,973058653499772898693609783336),(158,8121032745),(159,1040457422299242536),(162,1135024217575620708),(166,222855504012178968679329153063),(172,139102583955577),(174,140202833780919),(176,9445881510652964077758),(177,1040457422434017320),(216,711638566623215645),(217,4381527874628265624190758072786985),(238,1148544910854865071),(240,31434137593042084462665764),(244,2066283061725517619209),(262,4612235488371809861677),(271,572025878663061551),(272,314474553374930016325123514406),(275,4686036001855420047430),(278,51682885574663),(285,15052948532648913477649),(287,17531453724441157293981700),(290,4612240011762847883309),(292,4611938249146934599721),(295,38386604848545360238723116),(296,4686022464666782310447),(301,9298194951023394496617),(307,53332153114644),(308,201),(313,436900846203306001),(315,6510305367),(328,123314270987379752888311884),(336,436899197472735261),(358,66524144902182),(360,118757927190549),(369,9076843046387410673871),(371,9335025395928023670917),(389,631423173033954123608812273836),(404,9298010295745312423989),(410,17281992423875962987930555386316767248),(413,309521583406448604964677025821),(417,69827377741871),(423,563003285573984285),(429,56630687899667),(431,265743168031858719),(432,972894631259349149),(445,572013783632502857),(453,14160740439),(457,436896997912944672),(459,4612235503215418187821),(470,140213118500505720377502005716250228138002),(474,7822239228153448603702),(504,69827377619015),(506,224306412503116),(519,38083414072869630626856990),(535,104466222538897),(546,631424986976031819071848169606),(553,436900845800628241),(593,34088619008053),(595,563009333156831302),(597,8255103046),(604,314474552969038610054706028588),(637,623986465153303137287483596850),(641,131406270963916),(645,436891499951816733),(669,4686036001855554265096),(675,37782658519624205864443945),(685,1153045214564909261),(688,563003284903239712),(726,9372081032905025372348),(760,2576175541247168623990706113273909),(768,8449622214436684669076),(783,16979533911),(789,68725651234869),(799,6715317451105015078933),(815,571987392802971689),(882,125908377182391),(889,9408911456361728368806),(897,140200350507184),(926,213856219611140),(930,218254266122244),(933,224851335888900),(937,3099179116718851145732),(938,6308945939),(943,3252501),(953,3318049),(957,563017030140936269),(958,53332152991775),(960,2068961777548874065597864459100166),(962,3252519),(965,3837377684225433083974),(967,217707194990636),(969,222105241501740),(970,224854020571180),(983,4648863265240255922206),(993,126457259958377),(994,28412966872730374338822148),(997,222657145061452),(998,218259904036963),(1025,31435797858561011640344617),(1033,66524614680629),(1149,69827377741886),(1160,572025878662799391),(1168,69827377725500),(1170,1302660),(1186,1148541614803320991),(1190,544965795038658580),(1211,3320765255823988736044),(1232,14429503620),(1235,8859074590),(1240,563017030140600349),(1244,118757793005701),(1258,270246767659229220),(1261,572010484829143110),(1264,279253966913970214),(1291,572023676820955167),(1299,463901551636160553),(1312,1139529467276443805),(1317,4095636594410358423596),(1328,270246767659229204),(1335,495453140528324678),(1356,12685000861),(1358,544968543952085012),(1366,572025877991710751),(1375,56631157776457),(1387,56630687973449),(1388,572013783363952671),(1403,14295408774),(1409,1787980734951661572),(1410,1824010081726464031),(1435,12483698833),(1452,252231819058290695),(1457,9298276029015122174128),(1466,261235719509737488),(1475,574473094970082794893888102536),(1510,574473094970082794893887996036),(1512,69827377872990),(1539,53332153114655),(1587,4612230984222426505236),(1613,752158319288533062),(1637,563017029805056045),(1639,436900845800644625),(1640,16616526465734369183046066279486210052),(1641,4612100380382988746797),(1656,572025879535558743),(1674,69825498636373),(1678,4021840609816753848364),(1695,30790016876563),(1699,123709353525384),(1713,53332622811168),(1717,9298059812248247607377),(1719,2028389530096798342708507990704134),(1728,572004986935435337),(1731,1783478785128718412),(1771,3726512549656854413353),(1773,572013784035156041),(1774,562982392772861988),(1787,468430991934283783),(1804,31435281412775142526058503),(1820,1499166),(1826,3837174995301750185989),(1845,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x253201ac0351135 0x3260088a9d0446 0x2342af85510129 0x2bc01b822d1026) (w 0x1540cd878f0122 0x9444a6808914c2 0x334201bc0110d92 0xa144a680890002)) (q (w 0x94409d8783000a 0x600882db0d92 0x42002c02f0021 0x16bc090402f823a) (w 0xb6c04584b880ab 0xdec1d2822700fa 0xf3a044c0110c16 0x22e22a85091cd6))) (q (q (w 0x236364839713b5 0xe9414284ab0419 0xb7c01f862a812b 0x12b201fc0110c2e) (w 0x33c401f8a4b07e2 0x185c001821f0aa2 0xfc3c940af8022 0x4430b8003043e)) (q (w 0x1640168976807f 0x89c16f8335019e 0x44a016c0110c2e 0xfc01681951bba) (w 0xdec03e82270f96 0x4430b800305be 0x129c148402d874a 0x440018d1d002a)))) (q (q (q (w 0xfe3ca87bd074a 0x165418185530195 0x142404583cf07a6 0x1e4c3b9803f08aa) (w 0xfe1d280110c2e 0x3dc04680590669 0x1f4113802d00aa 0x185c00182df06f6)) (q (w 0x231a016c3a50022 0x8c45f4047808e 0x1f61228cca80ab 0x216c08d8a17112d) (w 0x231c0088047022a 0x32e09788968117 0x234c08488b911a6 0x351a068c0110116))) (q (q (w 0xbc01b80d500d6 0x23ac556885b000e 0xb6c04588d3003a 0x42445c801101a2) (w 0xbe008808b11a6 0xde097809f1099 0x42401780cb00a9 0x1ae04588d30022)) (q (w 0x1e4c04283ff1609 0xcac199819902c2 0xc0c1af84a313aa 0x1cc405d884110b6) (w 0x1c46d88eb018a 0x1ac476801105b6 0x4240178055003a 0xbe008808b11a6))))) (q (q (q (q (w 0x47442d82d10001 0x22c00888eb155a 0x1294383807f112e 0xcc008801d0b6e) (w 0x234c268802f027e 0x1cc03f40018116 0x31c02685fc80ab 0x13435688ec809b)) (q (w 0xb8c033404d95ee 0xff447686ad0aea 0x34241849d0a3a 0x2f402686011a8e) (w 0x13440008055124a 0x1294019869f027e 0x16cc055808b11a6 0x234c08488b9005e))) (q (q (w 0x647180110116 0x464081838f1341 0x10a017c0b5076e 0x1a24024800f05c6) (w 0x290407882e70cfe 0x4446580b706c2 0x11c008400f89a6 0x11e26080768087)) (q (w 0x1bc054807101c9 0x7447540498022 0x39a026c0110086 0x1f1202ac75f0f0a) (w 0xaa41538017007a 0x1ae00882db050a 0x361c19f85090c55 0xb34126806b0aa6)))) (q (q (q (w 0x5c02a87ad1026 0xa1416d82a70552 0x15600080110676 0xb6c25187810599) (w 0xb6c207406f8022 0x1ba038c011050a 0xa1416d8553007a 0xc0403880110002)) (q (w 0x10c01ec05505f6 0x10e02685df0912 0x23b201ec4890079 0x129402188970102) (w 0x1a408d88cc809b 0x44021804d0012 0xcac17b85ac8013 0x1adc19d88fb00d6))) (q (q (w 0x442a887070b22 0x136088808e8087 0x24244804311d5 0x4400e85df0002) (w 0x1544095889680ab 0x1542ef80010012 0x106020883880ab 0x104032804710a5)) (q (w 0x4435b873b1222 0x1c1c2ef80010b22 0x26c437180550012 0x2436485df0002) (w 0x333c04188208083 0x59c4d3816b0ab2 0x14e4190802b02d2 0x42c888a11196)))))) (q (q (q (q (q (w 0x10402a80090bbe 0xae420804701f2 0xac01780b5001d 0x231a007c04100aa) (w 0x13d40d8402b80aa 0x2bdc475869b093a 0x130423f8119022a 0x242ef80010056)) (q (w 0x132004c00f0082 0x114015400f89a6 0x27443040098012 0x22fc4668c0704ce) (w 0x4435b84df0046 0x242ef80010b22 0x407780428057 0xb6c00480230bbe))) (q (q (w 0x214a017c6e30022 0x1cec01784fb00ca 0x8c35b86e31222 0x42c8828505b6) (w 0xac00880090bbe 0x23ac30f88c68057 0xae13480110056 0x2d41db8b870251)) (q (w 0x94264816300ea 0x242ef80010056 0x1b400f402b8022 0x2401188ec803f) (w 0x16dc031402f8022 0x4ac446805f1116 0xbc2a880110056 0x2447585df0002)))) (q (q (q (w 0x11600488b88083 0x106022804f0081 0x440048023003d 0x3454446401f80ea) (w 0x177c0008041003e 0x231c017802b0012 0xed431f8494803f 0x223408183711372)) (q (w 0x2d408d83b7179a 0x94264816300ea 0x4004802b003e 0x238c004c0110bbe) (w 0xb6c1ad80ac803f 0x8e008860b1bee 0x254011877d00e1 0x122400f82db074a))) (q (q (w 0x9645480110676 0x114a015c2f7026d 0x35bc414878b1b0e 0x5c06b80490e8a) (w 0xaa44ea8023031a 0x37dc14282db0056 0x1df442f83530022 0x52017c8f3074a)) (q (w 0x20a43de81850a16 0x35c024874b1ad6 0x8c0c680170332 0xbc064802b13aa) (w 0xe943be885f06a6 0x96c47988ad1bee 0x1224004801f004a 0x56008801d05b6))))) (q (q (q (q (w 0x13d445780a11149 0x3d466980950332 0x275417080c3002e 0x26417b8329001a) (w 0x38c1b683691a8e 0x204c096832b01aa 0x4400e828505b6 0x1f0c008400d89a2)) (q (w 0xcac05c40178012 0x3447988ad1026 0x49449280bd002e 0x7400a800111a6) (w 0x364638011058a 0x74004803d11c9 0x1dec4bb40158022 0xcb41d581210cca))) (q (q (w 0x1df419984a904ee 0x18142d785531026 0x4419d883d105a 0x234c05188ec802f) (w 0x358c1d64023801a 0x1df40c087550542 0x51442f88450aa6 0x21c00a8023002e)) (q (w 0x4416d801d001e 0x3403a8033050a 0x29c075400d918e 0x5e0068896802b) (w 0x19a43258c9b0de5 0x2afc56b8a6f0a92 0x7c1a688a9074a 0x443e1801711da)))) (q (q (q (w 0xd3c46940178012 0x227442688330146 0x8c26980148047 0x5c03a800f010e) (w 0x5401a400f801a 0x4400b84d3001e 0x222006c8c7001a 0x2afc445400f812a)) (q (w 0x242a88043112a 0x2ab4007884e802b 0xda007c01105b6 0x2494007888b15b2) (w 0x5400088d3024a 0x4400e800d0912 0x376c04f88d2801f 0x3c05988ad0162))) (q (q (w 0x4400e800d0012 0x376c003400f84d2 0x4bc469801f002b 0x36463800f001a) (w 0x24006802111d9 0xa4469400f8022 0x468a88b6802f 0x6007800d0012)) (q (w 0x5c0008015001d 0xec463800d0022 0xec0ac88ea8003 0x38643a940098022) (w 0xabc336828906fa 0xb7c0ca8dd71006 0x42006c0110002 0xfc42f8400f9026))))))) (q (q (q (q (q (w 0x442a88277095a 0x25dc0c18272802b 0x6c722877b16ea 0x12a43aa823f0cca) (w 0x154c19982cd04ee 0xb7c06d84a306be 0x103a00bc0110002 0x416f80db050a)) (q (w 0x1424067401f8022 0x9dc3d7854f0c56 0x36c00f800f00d6 0x54008800105be) (w 0x1ec1fa400f802e 0x1640c385610726 0x1cf4123876f03ea 0x34fc4f081930e96))) (q (q (w 0x2d6400781bb03c2 0x4400082df050a 0x7c02d400f802e 0x8fc166401f8002) (w 0x143406b80dd0c56 0x1c00f800f18ce 0x4400082df01b6 0x12240458017002a)) (q (w 0xf5411d8b74801f 0x6402b8e450a76 0x19bc00d803908f6 0x1e3c3ca87cd014a) (w 0x1b2432f8285000a 0x416f80db0112 0x14ec05f40058022 0x24840f485010a2a)))) (q (q (q (w 0xc0c01880d701ba 0xa145ac800518ce 0x16008800105be 0x18d406683a3049d) (w 0x14c0498ddd0122 0x224002819500b6 0x36c1428489000e 0x197c00788d309a2)) (q (w 0x44045800105be 0x1d540258b02800b 0x128c199835f0f1e 0x4400082df01b6) (w 0x23b40b088e2802b 0x18400a85490ab6 0x3c46984d1017a 0x128c195816b000a))) (q (q (w 0xb7c004808b144e 0x1c01d80110002 0x14742818066802b 0x15e406087310a52) (w 0x134442d88ed128a 0x1400788d3002a 0x13e40a640058012 0x2bc04682211996)) (q (w 0x1b2400082df005a 0x3602007c011043e 0x1e3c32882490cda 0xd0c01681331002) (w 0xb7c47d833117a2 0x225a00ac0110002 0x1e40454005800a 0x2092002c011000a))))) (q (q (q (q (w 0x5e0458553199e 0x1b242a8877b001d 0x3e0458005058a 0x1c00b8e390009) (w 0x22a00cc8d3002f 0xe2c185401b957e 0x22c381842f04fa 0x3ca00fc005069a)) (q (w 0x76c08b8687088a 0xc7454c830f03ba 0x1ac41a685b3003e 0x3c00d88ed11c6) (w 0x38e200dc0050076 0x64003801b0aa6 0x234c04580050012 0x26a00cc69f0066))) (q (q (w 0x2cdc13e81ef0372 0x3417b8b6304da 0x3c46d88ed032a 0x1adc00b80070012) (w 0x234c00e8003000a 0x4416f808b0032 0x12006c8410002 0x36420800d024e)) (q (w 0xe9401f81bf0bd5 0x41a007c0010116 0x238c46d85b30dca 0x151c0038005001e) (w 0x18cc315807d0606 0xb7c4d886630026 0x234c286805d031a 0x4400680010012)))) (q (q (w 0xb142b18014801f 0x9a009c08b000a 0x14ec2808515019e 0x248400980f7012e) (w 0x3ac4768051005a 0x2418181b302ba 0x416f8005058a 0x1c00784d1001a)) (q (w 0xc45c808b0022 0x4409e808b0022 0xb0002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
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
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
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
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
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
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3821,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1034,(R u37 Z1906 37),Z2646⟩,⟨⟨Z285,Z4043,Z285,Z285⟩,(R Z1231 u120 120),(R u121 Z2096 121),(R u121 Z2938 121)⟩,⟨Z502,Z1518,Z2339,Z3208⟩,⟨Z781,Z1732,Z2425,Z3496⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3908,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1080 21),(R u101 Z1940 101),Z2682⟩,⟨⟨Z335,Z4104,Z335,Z335⟩,Z1294,Z2168,(R u121 Z2981 121)⟩,⟨(R u75 Z558 75),(R u96 Z1542 96),Z2359,Z3261⟩,⟨Z920,Z1765,Z2475,Z3598⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),(R (R Z3957 u56 56) u120 120),(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1112 85),(R u101 Z1987 101),Z2798⟩,⟨⟨(R Z405 u80 80),Z4124,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1339,(R u76 Z2253 76),(R Z3102 u92 92)⟩,⟨(R Z666 u69 69),(R Z1578 u32 32),Z2378,Z3319⟩,⟨Z944,(R Z1814 u97 97),Z2560,Z3644⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3980,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1167 85),Z2042,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z478,Z4147,Z478,Z478⟩,Z1447,Z2276,(R Z3155 u117 117)⟩,⟨Z716,(R u96 Z1636 96),Z2400,Z3417⟩,⟨(R Z985 u81 81),Z1860,Z2604,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1040 u92 92),(R u37 Z1911 37),Z2651⟩,⟨⟨Z291,Z4049,Z291,Z291⟩,(R u57 Z1245 57),Z2117,(R u121 Z2942 121)⟩,⟨Z510,(R Z1523 u32 32),Z2343,Z3225⟩,⟨(R (R Z800 u12 12) u32 32),Z1749,Z2431,Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3916,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1085 21),(R u37 Z1959 37),Z2689⟩,⟨⟨(R Z352 u69 69),(R (R Z4110 u56 56) u120 120),(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1311 u58 58) u154 154),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),(R u121 Z3028 121)⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z1551,Z2366,Z3293⟩,⟨Z924,Z1775,(R Z2485 u80 80),Z3604⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3963,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1132 21),(R u101 Z1998 101),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R (R Z429 u11 11) u137 137),Z4130,(R (R Z429 u11 11) u137 137),(R (R Z429 u11 11) u137 137)⟩,(R (R Z1363 u59 59) u155 155),(R u76 Z2258 76),(R u57 Z3106 57)⟩,⟨Z674,(R u96 Z1584 96),Z2382,Z3325⟩,⟨Z956,Z1822,(R (R Z2567 u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4024,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1171 85),Z2050,(R u57 Z2926 57)⟩,⟨⟨(R u76 Z486 76),(R (R Z4162 u56 56) u120 120),(R u76 Z486 76),(R u76 Z486 76)⟩,(R u21 Z1458 21),(R u37 Z2290 37),Z3168⟩,⟨(R Z723 u80 80),(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2409,Z3446⟩,⟨Z992,Z1868,(R (R Z2616 u59 59) u179 179),Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3871,Z35,Z35⟩,(R u21 Z1050 21),(R u101 Z1932 101),Z2661⟩,⟨⟨Z308,Z4056,Z308,Z308⟩,(R Z1256 u17 17),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2973 121)⟩,⟨(R u76 (R u75 Z543 75) 76),(R u96 Z1530 96),Z2347,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z896,Z1754,Z2435,Z3522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3944,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),(R u37 Z1970 37),(R Z2698 u120 120)⟩,⟨⟨(R Z375 u136 136),Z4114,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1319,Z2201,(R u121 Z3038 121)⟩,⟨(R Z639 u5 5),Z1569,Z2370,(R u96 Z3300 96)⟩,⟨Z929,Z1796,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3612⟩⟩,⟨⟨⟨Z141,Z3970,Z141,Z141⟩,(R u21 Z1142 21),Z2016,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4134,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R (R (R Z1367 u11 11) u59 59) u155 155),(R u76 Z2262 76),(R u57 Z3118 57)⟩,⟨Z684,(R u96 Z1588 96),Z2388,Z3353⟩,⟨Z968,(R (R Z1842 u44 44) u164 164),Z2586,Z3666⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4032,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1194,(R Z2061 u120 120),(R u121 Z2930 121)⟩,⟨⟨Z492,Z4166,Z492,Z492⟩,(R u85 Z1482 85),(R u101 Z2317 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z740,Z1712,Z2414,Z3471⟩,⟨(R Z1012 u148 148),(R u37 Z1875 37),Z2627,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3900,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1066 85),(R u101 Z1936 101),Z2675⟩,⟨⟨(R Z326 u5 5),Z4062,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u121 Z1274 121),Z2164,(R u121 Z2977 121)⟩,⟨(R u76 (R u75 Z547 75) 76),(R u96 Z1538 96),Z2353,Z3247⟩,⟨Z901,Z1758,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3551⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3951,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),(R u37 Z1974 37),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R Z400 u80 80),(R (R Z4120 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1335 u92 92),Z2217,Z3095⟩,⟨Z647,Z1573,Z2374,(R u96 Z3309 96)⟩,⟨Z936,Z1800,Z2547,Z3637⟩⟩,⟨⟨⟨Z160,Z3974,Z160,Z160⟩,(R u85 Z1157 85),Z2029,Z2851⟩,⟨⟨Z466,Z4140,Z466,Z466⟩,Z1396,(R u76 Z2267 76),(R u121 Z3137 121)⟩,⟨(R Z694 u142 142),Z1598,Z2392,Z3385⟩,⟨Z972,Z1850,Z2591,Z3690⟩⟩,⟨⟨⟨Z247,Z4039,Z247,Z247⟩,(R u96 Z1216 96),(R u57 Z2074 57),(R u121 Z2934 121)⟩,⟨(R u76 Z498 76),Z1506,Z2332,Z3204⟩,⟨(R (R Z749 u11 11) u143 143),Z1726,Z2418,Z3489⟩,⟨Z1018,(R u101 Z1891 101),Z2642,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1036 u92 92),(R u37 Z1907 37),Z2647⟩,⟨⟨Z287,(R (R Z4046 u56 56) u120 120),Z287,Z287⟩,Z1235,(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨Z503,Z1519,Z2340,Z3209⟩,⟨Z786,(R Z1734 u33 33),Z2427,Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3910,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),(R u101 Z1941 101),Z2683⟩,⟨⟨Z336,Z4105,Z336,Z336⟩,Z1296,Z2169,(R u121 Z2982 121)⟩,⟨(R u75 Z564 75),Z1543,Z2361,Z3262⟩,⟨Z921,Z1770,Z2478,Z3599⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3958,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,(R u101 Z1988 101),Z2799⟩,⟨⟨Z406,Z4125,Z406,Z406⟩,(R Z1340 u92 92),Z2254,(R Z3103 u92 92)⟩,⟨(R Z670 u69 69),(R u96 Z1580 96),Z2379,Z3321⟩,⟨Z945,(R Z1817 u97 97),(R (R Z2562 u58 58) u178 178),Z3645⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4017,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1168 85),Z2044,(R u57 Z2923 57)⟩,⟨⟨Z479,(R (R Z4150 u56 56) u120 120),Z479,Z479⟩,(R u21 Z1449 21),(R u37 Z2278 37),Z3158⟩,⟨(R Z718 u80 80),(R u96 Z1647 96),Z2401,Z3418⟩,⟨(R Z988 u81 81),Z1863,Z2610,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1041 u92 92),(R u37 Z1912 37),Z2655⟩,⟨⟨(R Z296 u69 69),Z4053,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1248 57),Z2135,(R u121 Z2943 121)⟩,⟨(R u76 (R u75 Z539 75) 76),(R Z1524 u32 32),Z2344,Z3227⟩,⟨(R (R Z803 u12 12) u32 32),Z1750,Z2432,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3917,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1086 21),(R u37 Z1960 37),Z2693⟩,⟨⟨Z363,Z4111,Z363,Z363⟩,(R (R Z1312 u58 58) u154 154),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),(R u121 Z3029 121)⟩,⟨Z619,Z1553,Z2367,(R u96 Z3294 96)⟩,⟨Z925,Z1782,(R Z2486 u80 80),Z3608⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3964,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u21 Z1133 21),(R u101 Z2000 101),Z2806⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4131,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R (R (R Z1364 u11 11) u59 59) u155 155),(R u76 Z2259 76),(R u57 Z3111 57)⟩,⟨Z677,(R u96 Z1585 96),Z2383,Z3327⟩,⟨(R Z959 u17 17),Z1825,Z2579,Z3661⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4025,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1180,Z2052,(R u57 Z2927 57)⟩,⟨⟨(R u76 Z488 76),(R (R Z4163 u56 56) u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,(R u21 Z1461 21),(R Z2299 u173 173),Z3178⟩,⟨Z724,(R u96 (R Z1656 u80 80) 96),Z2411,Z3447⟩,⟨Z993,Z1869,(R (R Z2618 u59 59) u179 179),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3872,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1933 101),Z2662⟩,⟨⟨Z309,Z4057,Z309,Z309⟩,(R u121 Z1265 121),(R (R Z2142 u58 58) u170 170),(R u121 Z2974 121)⟩,⟨(R u76 (R u75 Z544 75) 76),Z1532,Z2348,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z897,Z1755,Z2439,Z3524⟩⟩,⟨⟨⟨Z87,Z3945,Z87,Z87⟩,(R u85 Z1105 85),(R u37 Z1971 37),Z2753⟩,⟨⟨(R Z376 u136 136),Z4115,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1331,(R u75 Z2203 75),(R u121 Z3039 121)⟩,⟨(R Z640 u5 5),Z1570,Z2371,Z3302⟩,⟨(R Z930 u81 81),Z1797,(R u121 Z2516 121),Z3613⟩⟩,⟨⟨⟨Z147,Z3971,Z147,Z147⟩,(R u21 Z1143 21),Z2020,(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R (R Z4137 u56 56) u120 120),(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u75 Z1381 75),(R u76 Z2264 76),(R u57 Z3124 57)⟩,⟨Z687,(R u96 Z1589 96),Z2389,Z3372⟩,⟨Z969,(R (R Z1843 u44 44) u164 164),Z2588,Z3668⟩⟩,⟨⟨⟨Z186,Z4033,Z186,Z186⟩,(R (R Z1206 u32 32) u56 56),Z2064,(R u121 Z2931 121)⟩,⟨⟨Z495,Z4167,Z495,Z495⟩,(R u85 Z1487 85),Z2325,(R (R Z3183 u58 58) u190 190)⟩,⟨Z744,Z1723,Z2415,Z3473⟩,⟨(R Z1013 u148 148),(R u37 Z1879 37),Z2630,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3901,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1937 101),Z2676⟩,⟨⟨Z332,Z4063,Z332,Z332⟩,(R u121 Z1277 121),Z2165,(R u121 Z2978 121)⟩,⟨(R u76 (R u75 Z548 75) 76),(R u96 Z1539 96),Z2354,Z3258⟩,⟨Z903,(R Z1760 u97 97),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3559⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3952,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1109 85),(R Z1983 u167 167),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R Z401 u80 80),Z4121,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1336 u92 92),Z2250,Z3099⟩,⟨Z648,(R Z1574 u32 32),Z2375,(R Z3311 u120 120)⟩,⟨Z941,Z1801,Z2548,Z3639⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z3977 u56 56) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1158 85),(R Z2032 u56 56),Z2852⟩,⟨⟨Z469,(R (R Z4144 u56 56) u120 120),Z469,Z469⟩,Z1398,(R u76 Z2268 76),(R u121 Z3138 121)⟩,⟨(R Z695 u142 142),Z1599,Z2394,Z3390⟩,⟨Z980,Z1851,Z2592,Z3696⟩⟩,⟨⟨⟨Z261,Z4040,Z261,Z261⟩,(R u96 Z1219 96),(R u57 Z2076 57),(R u121 Z2935 121)⟩,⟨(R u76 Z499 76),Z1507,Z2333,Z3205⟩,⟨(R u75 Z762 75),Z1727,Z2420,Z3491⟩,⟨Z1027,(R u101 Z1895 101),Z2643,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3824,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1037 u92 92),(R u37 Z1908 37),Z2649⟩,⟨⟨Z288,Z4047,Z288,Z288⟩,(R u57 Z1239 57),(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨Z504,Z1520,Z2341,Z3210⟩,⟨Z792,(R Z1735 u33 33),Z2428,Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3914 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),Z1957,Z2687⟩,⟨⟨(R Z347 u69 69),Z4106,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1305,Z2170,(R u121 Z3026 121)⟩,⟨(R u76 (R u75 Z595 75) 76),Z1544,Z2362,Z3263⟩,⟨Z922,Z1773,(R Z2483 u80 80),Z3601⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3959,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1130 21),(R u101 Z1995 101),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨(R u1 Z411 1),Z4126,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1341,Z2255,(R Z3104 u92 92)⟩,⟨Z671,(R u96 Z1582 96),Z2380,Z3322⟩,⟨Z946,Z1818,(R (R Z2563 u58 58) u178 178),Z3647⟩⟩,⟨⟨⟨Z177,Z4018,Z177,Z177⟩,(R u85 Z1169 85),Z2046,(R u57 Z2924 57)⟩,⟨⟨(R Z480 u12 12),Z4152,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u21 Z1452 21),(R u37 Z2284 37),Z3166⟩,⟨(R Z719 u80 80),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2402,Z3420⟩,⟨Z989,Z1865,Z2613,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1044 21),(R u37 Z1913 37),Z2656⟩,⟨⟨(R Z298 u69 69),Z4054,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1251 57),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨(R u76 (R u75 Z541 75) 76),(R u96 Z1527 96),Z2345,Z3231⟩,⟨Z883,Z1752,Z2433,Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3940,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1102 u150 150),(R u37 Z1961 37),(R Z2694 u120 120)⟩,⟨⟨Z370,Z4112,Z370,Z370⟩,(R (R Z1313 u58 58) u154 154),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),(R u121 Z3036 121)⟩,⟨Z621,Z1565,Z2368,Z3296⟩,⟨Z926,Z1785,(R Z2487 u80 80),Z3609⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3965,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u21 Z1140 21),Z2009,Z2823⟩,⟨⟨(R u65 Z440 65),Z4132,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1365 u11 11) u59 59) u155 155),Z2260,(R u57 Z3112 57)⟩,⟨Z681,(R u96 Z1586 96),Z2385,Z3328⟩,⟨(R Z962 u17 17),Z1831,Z2580,Z3663⟩⟩,⟨⟨⟨Z183,Z4027,Z183,Z183⟩,Z1182,(R Z2058 u120 120),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z489 76),(R (R Z4164 u56 56) u120 120),(R u76 Z489 76),(R u76 Z489 76)⟩,(R u21 Z1462 21),(R u101 Z2304 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z727,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2412,Z3449⟩,⟨Z995,Z1870,(R (R Z2619 u59 59) u179 179),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3896,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),(R u101 Z1934 101),Z2663⟩,⟨⟨Z317,Z4058,Z317,Z317⟩,(R u121 Z1268 121),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2975 121)⟩,⟨(R u76 (R u75 Z545 75) 76),Z1533,Z2349,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z898,Z1756,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3525⟩⟩,⟨⟨⟨Z88,Z3949,Z88,Z88⟩,(R u85 Z1106 85),(R u37 Z1972 37),Z2770⟩,⟨⟨(R Z377 u136 136),Z4116,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1332,(R u75 Z2205 75),(R u121 Z3040 121)⟩,⟨(R Z642 u5 5),Z1571,Z2372,(R u96 Z3303 96)⟩,⟨(R Z932 u81 81),Z1798,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3632⟩⟩,⟨⟨⟨Z151,Z3972,Z151,Z151⟩,(R u21 Z1144 21),Z2022,Z2849⟩,⟨⟨Z459,Z4138,Z459,Z459⟩,(R u75 Z1384 75),(R u76 Z2265 76),(R Z3129 u53 53)⟩,⟨Z688,Z1592,Z2390,Z3375⟩,⟨Z970,(R (R Z1844 u44 44) u164 164),Z2589,Z3670⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4034,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u96 Z1213 96),(R u57 Z2067 57),(R u121 Z2932 121)⟩,⟨(R u76 Z496 76),Z1496,Z2329,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z745 u11 11) u143 143),Z1724,Z2416,Z3475⟩,⟨(R Z1014 u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2639,Z3774⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3906,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1077 21),(R u101 Z1938 101),Z2677⟩,⟨⟨Z333,Z4064,Z333,Z333⟩,(R Z1282 u81 81),Z2166,(R u121 Z2979 121)⟩,⟨(R u75 Z555 75),(R u96 Z1540 96),Z2356,Z3259⟩,⟨(R Z906 u17 17),(R Z1761 u97 97),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3560⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3953,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1110 85),(R u101 Z1985 101),Z2796⟩,⟨⟨(R Z403 u80 80),Z4122,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1337 u92 92),Z2251,(R Z3100 u92 92)⟩,⟨Z651,(R Z1576 u32 32),Z2376,Z3317⟩,⟨Z942,Z1808,Z2551,Z3641⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3978,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u85 Z1159 85),(R Z2034 u56 56),(R (R Z2854 u117 117) u120 120)⟩,⟨⟨Z476,Z4145,Z476,Z476⟩,Z1403,(R u76 Z2269 76),(R u121 Z3143 121)⟩,⟨(R Z697 u142 142),Z1605,Z2395,Z3412⟩,⟨Z982,Z1853,Z2593,Z3742⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4041,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u96 Z1222 96),(R u57 Z2080 57),(R u121 Z2936 121)⟩,⟨(R u76 Z500 76),Z1510,Z2335,Z3206⟩,⟨(R Z774 u80 80),Z1728,Z2421,Z3493⟩,⟨Z1028,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2644,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3825,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z1039 u92 92),(R u37 Z1910 37),Z2650⟩,⟨⟨Z289,Z4048,Z289,Z289⟩,(R u57 Z1242 57),(R Z2112 u97 97),(R u121 Z2941 121)⟩,⟨Z505,(R Z1521 u32 32),Z2342,Z3211⟩,⟨(R (R Z798 u12 12) u32 32),(R Z1737 u33 33),Z2430,Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3915,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1084 21),Z1958,Z2688⟩,⟨⟨(R Z349 u69 69),Z4107,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1310 u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3027 121)⟩,⟨(R u76 (R u75 Z600 75) 76),Z1545,Z2365,Z3291⟩,⟨Z923,Z1774,(R Z2484 u80 80),Z3602⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3960,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u1 Z414 1),(R (R Z4129 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1352,(R u76 Z2256 76),Z3105⟩,⟨Z672,(R u96 Z1583 96),Z2381,Z3323⟩,⟨Z954,Z1819,(R (R Z2565 u58 58) u178 178),Z3649⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4022,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1170 85),Z2048,(R u57 Z2925 57)⟩,⟨⟨(R Z481 u12 12),Z4153,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u21 Z1456 21),(R u37 Z2287 37),Z3167⟩,⟨(R Z720 u80 80),(R u96 (R Z1654 u92 92) 96),Z2406,Z3443⟩,⟨Z990,Z1866,(R (R Z2615 u59 59) u179 179),Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3870,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1046 21),(R u37 Z1914 37),Z2657⟩,⟨⟨Z300,Z4055,Z300,Z300⟩,(R u57 Z1254 57),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2945 121)⟩,⟨(R u76 (R u75 Z542 75) 76),(R u96 Z1529 96),Z2346,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z894,Z1753,Z2434,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3943,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),(R u37 Z1969 37),(R Z2696 u120 120)⟩,⟨⟨Z373,Z4113,Z373,Z373⟩,(R (R Z1314 u58 58) u154 154),(R (R (R Z2196 u11 11) u59 59) u171 171),(R u121 Z3037 121)⟩,⟨Z622,Z1566,Z2369,(R u96 Z3297 96)⟩,⟨Z927,(R Z1788 u33 33),(R u57 Z2490 57),Z3610⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3969,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1141 21),Z2011,Z2824⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4133,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R (R (R Z1366 u11 11) u59 59) u155 155),Z2261,(R u57 Z3117 57)⟩,⟨Z683,(R u96 Z1587 96),Z2387,Z3351⟩,⟨Z967,(R (R Z1839 u44 44) u164 164),Z2583,Z3665⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4030 u56 56) u120 120),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1188,(R Z2060 u120 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z491,Z4165,Z491,Z491⟩,(R Z1470 u157 157),(R u101 Z2311 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z734,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2413,Z3469⟩,⟨(R Z1011 u148 148),(R u37 Z1873 37),Z2621,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3897,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1062 85),(R u101 Z1935 101),Z2667⟩,⟨⟨(R Z323 u5 5),(R (R Z4061 u56 56) u120 120),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u121 Z1271 121),Z2150,(R u121 Z2976 121)⟩,⟨(R u76 (R u75 Z546 75) 76),(R u96 Z1537 96),Z2351,Z3246⟩,⟨Z899,Z1757,(R (R Z2457 u44 44) u176 176),Z3545⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3950,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1107 85),(R u37 Z1973 37),Z2771⟩,⟨⟨Z398,Z4117,Z398,Z398⟩,Z1333,(R u75 Z2214 75),Z3052⟩,⟨(R Z643 u5 5),Z1572,Z2373,(R u96 Z3306 96)⟩,⟨(R Z934 u81 81),Z1799,Z2541,Z3635⟩⟩,⟨⟨⟨Z157,Z3973,Z157,Z157⟩,(R u85 Z1156 85),Z2024,Z2850⟩,⟨⟨Z465,Z4139,Z465,Z465⟩,(R Z1389 u92 92),Z2266,(R u121 Z3132 121)⟩,⟨Z690,Z1597,Z2391,Z3384⟩,⟨Z971,Z1845,Z2590,Z3689⟩⟩,⟨⟨⟨Z190,Z4038,Z190,Z190⟩,Z1214,(R u57 Z2070 57),(R u121 Z2933 121)⟩,⟨(R u76 Z497 76),Z1500,Z2330,Z3198⟩,⟨(R (R Z747 u11 11) u143 143),Z1725,Z2417,Z3488⟩,⟨(R Z1015 u148 148),(R u101 Z1889 101),Z2641,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3907,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1078 21),(R u101 Z1939 101),Z2681⟩,⟨⟨Z334,Z4103,Z334,Z334⟩,Z1288,Z2167,(R u121 Z2980 121)⟩,⟨(R u75 Z557 75),(R u96 Z1541 96),Z2358,Z3260⟩,⟨(R Z908 u17 17),(R Z1763 u97 97),Z2473,Z3561⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3954,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1111 85),(R u101 Z1986 101),Z2797⟩,⟨⟨(R Z404 u80 80),Z4123,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1338 u92 92),Z2252,(R Z3101 u92 92)⟩,⟨(R Z665 u69 69),(R Z1577 u32 32),Z2377,Z3318⟩,⟨Z943,(R Z1813 u97 97),Z2553,Z3642⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3979,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1166 85),(R Z2035 u56 56),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z477,Z4146,Z477,Z477⟩,Z1409,Z2270,(R u121 Z3144 121)⟩,⟨Z715,(R u96 Z1634 96),Z2399,Z3415⟩,⟨(R Z983 u81 81),Z1854,Z2594,Z3745⟩⟩,⟨⟨⟨Z284,Z4042,Z284,Z284⟩,(R u96 Z1225 96),(R u121 Z2093 121),(R u121 Z2937 121)⟩,⟨(R u76 Z501 76),Z1517,Z2336,Z3207⟩,⟨Z779,Z1729,Z2424,Z3495⟩,⟨Z1031,Z1905,Z2645,Z3820⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
