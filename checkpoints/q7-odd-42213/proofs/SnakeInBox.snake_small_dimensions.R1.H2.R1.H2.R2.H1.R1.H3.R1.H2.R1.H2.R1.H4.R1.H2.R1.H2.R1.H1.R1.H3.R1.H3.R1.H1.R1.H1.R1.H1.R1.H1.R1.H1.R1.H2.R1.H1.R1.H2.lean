import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424567) (lf 155653) (lf 155653)) (node (lf 125906229469349) (lf 126458199326806) (lf 125906229469349) (lf 125906229469349)) (lf 125908377215173) (lf 9371954918370892693662)) (node (node (lf 7379454313395251101828) (lf 3457381) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611185293) (lf 14832738501) (lf 893035)) (node (node (lf 46732801187861) (lf 100066027552796) (lf 46732801187861) (lf 46732801187861)) (lf 103915996995749) (lf 12544200348022960848916) (lf 16980582645)) (node (node (lf 120407194820755) (lf 116560312827956) (lf 120407194820755) (lf 120407194820755)) (lf 139100906021021) (lf 53332555767885) (lf 9408965512754617893054))) (node (node (node (lf 4630683653) (lf 3227973) (lf 4630683653) (lf 4630683653)) (node (lf 100617059377319) (lf 16644866148) (lf 100617059377319) (lf 100617059377319)) (lf 98531217785703672605851654) (lf 106993846205060452603936802)) (node (node (lf 918828891648401540) (lf 3342703) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 14966989007) (lf 16980484301)) (node (node (lf 99516339626117) (lf 98966650126366) (lf 99516339626117) (lf 99516339626117)) (lf 30239992635415) (lf 1540278906820018198) (lf 17114783927)) (node (node (lf 990895282651873428) (lf 125356540198966) (lf 990895282651873428) (lf 990895282651873428)) (lf 69823216672799) (lf 123709890928845) (lf 3383707))) (node (node (node (lf 2617434119) (lf 3342667) (lf 2617434119) (lf 2617434119)) (node (lf 31338833158153) (lf 139654889193596) (lf 31338833158153) (lf 31338833158153)) (lf 12101424440460528091144) (lf 1892455)) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (lf 11879686313) (lf 12396576851988690042896) (lf 140203773452495)) (node (node (lf 14429642899) (lf 12080021539) (lf 14429642899) (lf 14429642899)) (lf 31339772813353) (lf 14564384981) (lf 16980599003)) (node (node (lf 122606218076311) (lf 15302418532) (lf 122606218076311) (lf 122606218076311)) (lf 140200551833759) (lf 53332690034719) (lf 3522845))) (node (node (node (lf 40134925950983) (lf 3391835) (lf 40134925950983) (lf 40134925950983)) (lf 1925295) (lf 1925327) (lf 2040039)) (node (node (lf 10134659219) (lf 9664225296) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 5839167571) (lf 679987)) (node (node (lf 14563860617) (lf 13087604776) (lf 14563860617) (lf 14563860617)) (lf 16845856923) (lf 1794139) (lf 1139548161054572732)) (node (node (lf 319523) (lf 13422649416) (lf 319523) (lf 319523)) (lf 1630403) (lf 123710025162959) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3211577) (lf 1597573) (lf 1597573)) (node (lf 810742502202318980) (lf 138552827412566) (lf 810742502202318980) (lf 810742502202318980)) (lf 125908377182341) (lf 1585320401457348688)) (node (node (lf 42333143965709) (lf 3408231) (lf 42333143965709) (lf 42333143965709)) (lf 15906218125) (lf 14832738445) (lf 1941739)) (node (node (lf 10537312403) (lf 116558702215196) (lf 10537312403) (lf 10537312403)) (lf 846776247694688404) (lf 1531274456545656852) (lf 16980549861)) (node (node (lf 981886983952621714) (lf 126455917625396) (lf 981886983952621714) (lf 981886983952621714)) (lf 12684992669) (lf 53332555702301) (lf 3227907))) (node (node (node (lf 10000343173) (lf 3227975) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360903) (lf 15772467302) (lf 100617059360903) (lf 100617059360903)) (lf 127008023060679) (lf 59930162520101)) (node (node (lf 43432789811215) (lf 3424627) (lf 43432789811215) (lf 43432789811215)) (lf 12819226767) (lf 16040714439) (lf 9298226494919463764140)) (node (node (lf 1237015) (lf 109961766567966) (lf 1237015) (lf 1237015)) (lf 11437233557518980268054) (lf 135804653084887) (lf 9372063017957162926262)) (node (node (lf 18144022454295) (lf 16644489270) (lf 18144022454295) (lf 18144022454295)) (lf 12819325087) (lf 123709890863261) (lf 3326223))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9597689991) (lf 9597689991)) (lf 10920724715757726105608) (lf 14027399367) (lf 1612349146651181126)) (node (node (lf 97316511015049) (lf 3383707) (lf 97316511015049) (lf 97316511015049)) (lf 1450153) (lf 123709085573265) (lf 16040960177)) (node (node (lf 12282159239) (lf 14227767331) (lf 12282159239) (lf 12282159239)) (lf 4094124083) (lf 14564384969) (lf 9372081034554964132026)) (node (node (lf 122608365592727) (lf 1925315) (lf 122608365592727) (lf 122608365592727)) (lf 12752224432) (lf 69825498701903) (lf 3490079))) (node (node (node (lf 40134926016521) (lf 3375457) (lf 40134926016521) (lf 40134926016521)) (lf 3288703013) (lf 1679437) (lf 16711999657)) (node (node (lf 10403111059) (lf 117657408552976) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 5839151123) (lf 2007267)) (node (node (lf 14496743572) (lf 123156577386536) (lf 14496743572) (lf 14496743572)) (lf 68723570860085) (lf 14832853147) (lf 2089087)) (node (node (lf 29140078370853) (lf 139651399532616) (lf 29140078370853) (lf 29140078370853)) (lf 46734412161093) (lf 123710025097375) (lf 3309867)))) (node (node (node (node (lf 106662426886276) (lf 3506491) (lf 106662426886276) (lf 106662426886276)) (node (lf 1368103) (lf 15033262176) (lf 1368103) (lf 1368103)) (lf 1630279) (lf 1585320401457250336)) (node (node (lf 95117487743109) (lf 3539303) (lf 95117487743109) (lf 95117487743109)) (lf 4228259887) (lf 6376005711) (lf 1941613)) (node (node (lf 117108525670547) (lf 126454307012636) (lf 117108525670547) (lf 117108525670547)) (lf 1098981675319459988) (lf 9003002018649834406036) (lf 16443547829)) (node (node (lf 33537319477269) (lf 138550545711156) (lf 33537319477269) (lf 33537319477269)) (lf 139100905906333) (lf 68725718556701) (lf 3326211))) (node (node (node (lf 13221601413) (lf 3424585) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583082487942) (lf 2031723) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 127008023044231) (lf 1603340847750348836)) (node (node (lf 113810124972175) (lf 3252619) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 16040714383) (lf 13503516619794991923246)) (node (node (lf 30238650327047) (lf 125354929586206) (lf 30238650327047) (lf 30238650327047)) (lf 105015642742935) (lf 8191327264458147414166) (lf 2056315)) (node (node (lf 34636696870935) (lf 13423370312) (lf 34636696870935) (lf 34636696870935)) (lf 17114325175) (lf 139103053717661) (lf 3358995))) (node (node (node (lf 10134610055) (lf 3539285) (lf 10134610055) (lf 10134610055)) (lf 11342749833) (lf 7969930299079227113608) (lf 16040911047)) (node (node (lf 7674638247921714299016) (lf 3506559) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691421747) (lf 15101206733) (lf 1941681)) (node (node (lf 118208171532435) (lf 15435874339) (lf 118208171532435) (lf 118208171532435)) (lf 94905178124558541550665754) (lf 15101272277) (lf 68726792364093)) (node (node (lf 999903581552459918) (lf 16913031292) (lf 999903581552459918) (lf 999903581552459918)) (lf 1556656) (lf 52232909938719) (lf 3178789))) (node (node (node (lf 13490004103) (lf 3514795) (lf 13490004103) (lf 13490004103)) (lf 3020201997) (lf 5436448781) (lf 16711983305)) (node (node (lf 14161240211) (lf 15771762704) (lf 14161240211) (lf 14161240211)) (lf 33538930286629) (lf 14295916691) (lf 2023635)) (node (node (lf 1269787) (lf 15771959336) (lf 1269787) (lf 1269787)) (lf 68723570810909) (lf 9224371956933029675162) (lf 1720444884831944766)) (node (node (lf 55528088969221) (lf 126458065109076) (lf 55528088969221) (lf 55528088969221)) (lf 55530236715013) (lf 140202699579599) (lf 3375413)))) (node (node (node (node (lf 4630585349) (lf 3277119) (lf 4630585349) (lf 4630585349)) (node (lf 56628540153895) (lf 139653010145376) (lf 56628540153895) (lf 56628540153895)) (lf 47833655336967) (lf 123709958095056)) (node (node (lf 112711552868493) (lf 3211631) (lf 112711552868493) (lf 112711552868493)) (lf 7449468943) (lf 5302181903) (lf 13429788191944845393964)) (node (node (lf 14295474325) (lf 138548935098396) (lf 14295474325) (lf 14295474325)) (lf 34638441930791) (lf 1761367) (lf 16712130775)) (node (node (lf 85837127663781805736230924) (lf 109963377180726) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823216705591) (lf 123709890977949) (lf 3449251))) (node (node (node (lf 1105927) (lf 3162443) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 17046683755) (lf 22542605918217) (lf 22542605918217)) (lf 40136939708425) (lf 15906676901)) (node (node (lf 113811198828687) (lf 3375485) (lf 113811198828687) (lf 113811198828687)) (lf 11879702697) (lf 53331750412305) (lf 16040911023)) (node (node (lf 10256632915856606773254) (lf 16644292638) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1107989974220161174) (lf 9076798001593970114710) (lf 8523833435)) (node (node (lf 52231030431767) (lf 14362894422) (lf 52231030431767) (lf 52231030431767)) (lf 105015911309471) (lf 9298154428528259072156) (lf 3277079))) (node (node (node (lf 13355901063) (lf 3473751) (lf 13355901063) (lf 13355901063)) (lf 1433773) (lf 1794253) (lf 9076870067985174806694)) (node (node (lf 1204243) (lf 9663963152) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 123709085524113) (lf 1007699)) (node (node (lf 118209782145159) (lf 17046683683) (lf 118209782145159) (lf 118209782145159)) (lf 16845873339) (lf 15101272265) (lf 14020088513050138345532)) (node (node (lf 53328528793617) (lf 117661166649416) (lf 53328528793617) (lf 53328528793617)) (lf 581699) (lf 69825364353055) (lf 3424553))) (node (node (node (lf 13490004101) (lf 3342691) (lf 13490004101) (lf 13490004101)) (lf 12685025453) (lf 7315496973) (lf 1646761)) (node (node (lf 46731190509587) (lf 86871887822876) (lf 46731190509587) (lf 46731190509587)) (lf 11363464596172608782356) (lf 8043744303020015894674) (lf 2056371)) (node (node (lf 87421711769747) (lf 100067638165556) (lf 87421711769747) (lf 87421711769747)) (lf 12685107381) (lf 53332555816989) (lf 1148555360443678910)) (node (node (lf 88255274378863047984037892) (lf 138552693194836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 97926681079912863791333380) (lf 9371954918371161194702) (lf 3506485))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473719) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499013) (lf 14362173526) (lf 99517413499013) (lf 99517413499013)) (lf 117111478853765) (lf 9371950412022486253726)) (node (node (lf 1155085) (lf 3506533) (lf 1155085) (lf 1155085)) (lf 15906218149) (lf 15906480325) (lf 909419)) (node (node (lf 46732801122309) (lf 10469531676) (lf 46732801122309) (lf 46732801122309)) (lf 103915996995733) (lf 1531274456545771540) (lf 16712114405)) (node (node (lf 981871590655615122) (lf 117659824472116) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685058221) (lf 68725987057749) (lf 3162371))) (node (node (node (lf 4630814725) (lf 3293509) (lf 4630814725) (lf 4630814725)) (node (lf 96218610196615) (lf 138553766936676) (lf 96218610196615) (lf 96218610196615)) (lf 98531217821735768159698950) (lf 1053968771944571074)) (node (node (lf 918828892453707908) (lf 3482023) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 16040730831) (lf 16980484269)) (node (node (lf 117108525670533) (lf 100066161770526) (lf 117108525670533) (lf 117108525670533)) (lf 34638307581975) (lf 1540282755446259734) (lf 16577781975)) (node (node (lf 990895282651873420) (lf 126456051843126) (lf 990895282651873420) (lf 990895282651873420)) (lf 69823216607263) (lf 139103322218709) (lf 3522823))) (node (node (node (lf 4764917767) (lf 3457359) (lf 4764917767) (lf 4764917767)) (lf 31339370061833) (lf 1477220814650114056) (lf 61029808365639)) (node (node (lf 82209907356971112272592904) (lf 3506557) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879686289) (lf 123709085573321) (lf 140203773452463)) (node (node (lf 10671546503) (lf 12214255651) (lf 10671546503) (lf 10671546503)) (lf 171527639580712) (lf 123709622509769) (lf 16980598971)) (node (node (lf 122606218076303) (lf 15435874371) (lf 122606218076303) (lf 122606218076303)) (lf 140200551768223) (lf 53332690001999) (lf 3359007))) (node (node (node (lf 22541129293829) (lf 3440987) (lf 22541129293829) (lf 22541129293829)) (lf 1925307) (lf 1794243) (lf 1892553)) (node (node (lf 10403094675) (lf 13087408144) (lf 10403094675) (lf 10403094675)) (lf 12550856883) (lf 6107603027) (lf 1666398938913718322)) (node (node (lf 14563844233) (lf 109962437656616) (lf 14563844233) (lf 14563844233)) (lf 9224227824150620029082) (lf 104576584825608357357961242) (lf 1139548160517701820)) (node (node (lf 417827) (lf 15772221512) (lf 417827) (lf 417827)) (lf 1728707) (lf 140202833862871) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3326265) (lf 1204359) (lf 1204359)) (node (lf 1026915284316102788) (lf 139652339056726) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 7822338331541218279556) (lf 12986944728738600452128)) (node (node (lf 24740957888517) (lf 3424615) (lf 24740957888517) (lf 24740957888517)) (lf 8707709976289488437388) (lf 15906480269) (lf 1958123)) (node (node (lf 12147925139) (lf 117658213859356) (lf 12147925139) (lf 12147925139)) (lf 1098981675319574692) (lf 121510330671253) (lf 16980549845)) (node (node (lf 1286173) (lf 12080472116) (lf 1286173) (lf 1286173)) (lf 16980091053) (lf 68725987057693) (lf 3252619))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 16644882534) (lf 127005875364007) (lf 127005875364007)) (lf 118210990497927) (lf 1603340847750594628)) (node (node (lf 9961593105863934074886) (lf 3473779) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040583343) (lf 13893165199) (lf 1957999)) (node (node (lf 30238650327059) (lf 116558836432926) (lf 30238650327059) (lf 30238650327059)) (lf 11437260579666835849238) (lf 122610110881943) (lf 16712130777)) (node (node (lf 34636831121435) (lf 138550679928886) (lf 34636831121435) (lf 34636831121435)) (lf 17114325179) (lf 139103322218653) (lf 3375377))) (node (node (node (lf 10134560903) (lf 3424597) (lf 10134560903) (lf 10134560903)) (lf 10920724719606218145800) (lf 13490512009) (lf 1612349146651181094)) (node (node (lf 114908697059465) (lf 3408255) (lf 114908697059465) (lf 114908697059465)) (lf 11879653521) (lf 14027448465) (lf 1958097)) (node (node (lf 14429642887) (lf 14362001443) (lf 14429642887) (lf 14429642887)) (lf 8254890043) (lf 16711885015) (lf 2072701)) (node (node (lf 855771350710796430) (lf 2031683) (lf 855771350710796430) (lf 855771350710796430)) (lf 12752224432) (lf 53332689936415) (lf 3522847))) (node (node (node (lf 9731907719) (lf 3408225) (lf 9731907719) (lf 9731907719)) (lf 4094042157) (lf 5436448837) (lf 2040037)) (node (node (lf 12013723795) (lf 123154966773776) (lf 12013723795) (lf 12013723795)) (lf 31339638579221) (lf 6107586579) (lf 2007251)) (node (node (lf 118757323341960) (lf 125355600674856) (lf 118757323341960) (lf 118757323341960)) (lf 68723570860061) (lf 14967070875) (lf 69826438225983)) (node (node (lf 55528357437477) (lf 117661971955796) (lf 55528357437477) (lf 55528357437477)) (lf 55530505183301) (lf 140202833862815) (lf 3326251)))) (node (node (node (node (lf 1089541) (lf 3178813) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 15772418144) (lf 30239724216359) (lf 30239724216359)) (lf 47834058006599) (lf 1585320401323032608)) (node (node (lf 112709673787525) (lf 3178861) (lf 112709673787525) (lf 112709673787525)) (lf 7449485359) (lf 7449747535) (lf 68726792429645)) (node (node (lf 117110136283283) (lf 10469859356) (lf 117110136283283) (lf 117110136283283)) (lf 1499191) (lf 9002984002601856041108) (lf 16443416757)) (node (node (lf 85837127663781805736280084) (lf 139650057355316) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9298010295745849426076) (lf 68725718491165) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3457353) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981531652230) (lf 2031851) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 8486430125394151096454) (lf 15369789605)) (node (node (lf 96217938911367) (lf 3449251) (lf 96217938911367) (lf 96217938911367)) (lf 26941189333009) (lf 8781650092566125265038) (lf 13503584176538449985582)) (node (node (lf 47830836371463) (lf 126454441230366) (lf 47830836371463) (lf 47830836371463)) (lf 135802505322647) (lf 9076798002144061571222) (lf 8523849851)) (node (node (lf 52228882915351) (lf 14227767363) (lf 52228882915351) (lf 52228882915351)) (lf 12819226783) (lf 139103053652125) (lf 3178773))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (lf 11879653513) (lf 12175328519692063703106) (lf 16040911015)) (node (node (lf 936845489248256140) (lf 3539327) (lf 936845489248256140) (lf 936845489248256140)) (lf 3959857203) (lf 123709085556881) (lf 1712305)) (node (node (lf 118209782145171) (lf 1925155) (lf 118209782145171) (lf 118209782145171)) (lf 12819341499) (lf 14564368585) (lf 1711436586065690716)) (node (node (lf 999903581552427150) (lf 17046683715) (lf 999903581552427150) (lf 999903581552427150)) (lf 1540272) (lf 69825364451359) (lf 3227941))) (node (node (node (lf 9731907717) (lf 3539297) (lf 9731907717) (lf 9731907717)) (lf 7315365933) (lf 6241755205) (lf 16711983273)) (node (node (lf 7748434236364146507923) (lf 16644177936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538930286613) (lf 14698602707) (lf 2023603)) (node (node (lf 17044376608787) (lf 16644374568) (lf 17044376608787) (lf 17044376608787)) (lf 68723570745373) (lf 1810525) (lf 1720444884026638398)) (node (node (lf 29140078338053) (lf 14227955796) (lf 29140078338053) (lf 29140078338053)) (lf 55531042086981) (lf 122609976598687) (lf 3391797)))) (node (node (node (node (lf 2483134469) (lf 3350935) (lf 2483134469) (lf 2483134469)) (node (lf 56627600613383) (lf 126459138850916) (lf 56627600613383) (lf 56627600613383)) (lf 56629748359175) (lf 123709958062288)) (node (node (lf 95118293049477) (lf 3244399) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 7449731087) (lf 16980484325)) (node (node (lf 12147925125) (lf 139648446742556) (lf 12147925125) (lf 12147925125)) (lf 34638441930775) (lf 47834326425623) (lf 16712130743)) (node (node (lf 121508719730837) (lf 116560447045686) (lf 121508719730837) (lf 121508719730837)) (lf 69823216705567) (lf 139103053766869) (lf 3482023))) (node (node (node (lf 1543577607) (lf 3195211) (lf 1543577607) (lf 1543577607)) (node (lf 31339370061863) (lf 17047576702) (lf 31339370061863) (lf 31339370061863)) (lf 44535120437257) (lf 15369543845)) (node (node (lf 927828394321764486) (lf 3391869) (lf 927828394321764486) (lf 927828394321764486)) (lf 11879702673) (lf 53331750395977) (lf 17114718415)) (node (node (lf 10256777031044682629126) (lf 138549069316126) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1107986125593821334) (lf 123709622509781) (lf 8523833403)) (node (node (lf 86441664369572614550798358) (lf 15033172035) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551866551) (lf 1826911) (lf 3375389))) (node (node (node (lf 13356032135) (lf 3490135) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 1925325) (lf 1892581)) (node (node (lf 1543675923) (lf 92368640737296) (lf 1543675923) (lf 1543675923)) (lf 92484965266054652776169490) (lf 14027399313) (lf 1007667)) (node (node (lf 7896026205551422750854) (lf 98967321215016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12819325083) (lf 16711950553) (lf 139104127525053)) (node (node (lf 53328528777233) (lf 123158724870216) (lf 53328528777233) (lf 53328528777233)) (lf 680003) (lf 123710025195735) (lf 3457321))) (node (node (node (lf 11342585993) (lf 3375461) (lf 11342585993) (lf 11342585993)) (lf 11879686285) (lf 14027432133) (lf 16711753897)) (node (node (lf 46732801122323) (lf 10469269532) (lf 46732801122323) (lf 46732801122323)) (lf 11363446580124630417428) (lf 1744981) (lf 1859763)) (node (node (lf 102815008792731) (lf 12080144436) (lf 102815008792731) (lf 102815008792731)) (lf 12685107357) (lf 68725718605909) (lf 1148555360443547838)) (node (node (lf 99517413531813) (lf 139652204838996) (lf 99517413531813) (lf 99517413531813)) (lf 97926681115943859833552900) (lf 8265145767599913156766) (lf 3522869))))) (node (node (node (node (node (lf 1106053) (lf 3506487) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 15772336214) (lf 125906229502117) (lf 125906229502117)) (lf 125908377247941) (lf 1843297)) (node (node (lf 15944059559941) (lf 3539301) (lf 15944059559941) (lf 15944059559941)) (lf 12684992653) (lf 13758931085) (lf 876643)) (node (node (lf 10182836931262867980292) (lf 13087506460) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 134702859460773) (lf 1531270608053633044) (lf 16712114389)) (node (node (lf 981886983952629915) (lf 123157382692916) (lf 981886983952629915) (lf 981886983952629915)) (lf 12685058205) (lf 53332555767837) (lf 3187075))) (node (node (node (lf 78582687194285503361908741) (lf 3342661) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 100616656707719) (lf 139653278580836) (lf 100616656707719) (lf 100616656707719)) (lf 118211393167559) (lf 1876069)) (node (node (lf 17043571204103) (lf 3359091) (lf 17043571204103) (lf 17043571204103)) (lf 11745419407) (lf 14027448463) (lf 15906480301)) (node (node (lf 117110136283269) (lf 10603749406) (lf 117110136283269) (lf 117110136283269)) (lf 11437260579666835947558) (lf 12617996332616565440534) (lf 16577781943)) (node (node (lf 990895282651824268) (lf 12214689846) (lf 990895282651824268) (lf 990895282651824268)) (lf 11732696719070832476190) (lf 123709890928797) (lf 3178765))) (node (node (node (lf 4765048839) (lf 3178833) (lf 4765048839) (lf 4765048839)) (lf 10920724719606218145828) (lf 1477224663142154248) (lf 61029808365607)) (node (node (lf 82209907429036952849072136) (lf 3539325) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1450157) (lf 14027448521) (lf 9372022478413690945710)) (node (node (lf 12282224791) (lf 1597475) (lf 12282224791) (lf 12282224791)) (lf 1531963) (lf 136904298930391) (lf 17114816731)) (node (node (lf 105014031999119) (lf 15436636262) (lf 105014031999119) (lf 105014031999119)) (lf 9371806279240076607646) (lf 69825498701911) (lf 3408159))) (node (node (node (lf 40133315338245) (lf 3490139) (lf 40133315338245) (lf 40133315338245)) (lf 128655344124076) (lf 1925339) (lf 1892521)) (node (node (lf 12013707411) (lf 109960827043856) (lf 12013707411) (lf 12013707411)) (lf 12282388627) (lf 5704933395) (lf 2023669)) (node (node (lf 10067542152) (lf 116559507521576) (lf 10067542152) (lf 10067542152)) (lf 1548349) (lf 14967087323) (lf 9335178535360133824700)) (node (node (lf 811043) (lf 16644636744) (lf 811043) (lf 811043)) (lf 1859779) (lf 123710025162911) (lf 3244331)))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 1026919682362613892) (lf 125359358771296) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 8412634141899923931268) (lf 1585320401457348640)) (node (node (lf 9887797121270329483268) (lf 3457383) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433647) (lf 1695823) (lf 1925347)) (node (node (lf 14295408787) (lf 123155772080156) (lf 14295408787) (lf 14295408787)) (lf 1098981675319574676) (lf 9003002018649834406084) (lf 16980549813)) (node (node (lf 33537051025429) (lf 15772057652) (lf 33537051025429) (lf 33537051025429)) (lf 16980091037) (lf 68725718556749) (lf 3260675))) (node (node (node (lf 13221568645) (lf 3375433) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298439) (lf 138553901154406) (lf 127005875298439) (lf 127005875298439)) (lf 127008023109831) (lf 1603340847750594596)) (node (node (lf 87420906365063) (lf 3506547) (lf 87420906365063) (lf 87420906365063)) (lf 16040452239) (lf 16040845519) (lf 69826438291535)) (node (node (lf 47830836371475) (lf 117658348077086) (lf 47830836371475) (lf 47830836371475)) (lf 11437260579116744491030) (lf 122609976533143) (lf 16712114393)) (node (node (lf 34636831121431) (lf 139650191573046) (lf 34636831121431) (lf 34636831121431)) (lf 12819292335) (lf 139103053717709) (lf 3440913))) (node (node (node (lf 11208302727) (lf 3473749) (lf 11208302727) (lf 11208302727)) (lf 10920724719606218129416) (lf 114912455598217) (lf 1612345298024710182)) (node (node (lf 792713258540826760) (lf 3441023) (lf 792713258540826760) (lf 792713258540826760)) (lf 1450129) (lf 123709085556937) (lf 1958065)) (node (node (lf 14429905047) (lf 15033172003) (lf 14429905047) (lf 14429905047)) (lf 4228341787) (lf 123709622493385) (lf 68727732019293)) (node (node (lf 999886538786652302) (lf 2031811) (lf 999886538786652302) (lf 999886538786652302)) (lf 1556668) (lf 69825498701855) (lf 3211553))) (node (node (node (lf 110510650499207) (lf 3440993) (lf 110510650499207) (lf 110510650499207)) (lf 7315267629) (lf 6241787981) (lf 1876169)) (node (node (lf 14161207443) (lf 125353990062096) (lf 14161207443) (lf 14161207443)) (lf 33538661834773) (lf 14430150867) (lf 2007219)) (node (node (lf 14496743560) (lf 126455112319016) (lf 14496743560) (lf 14496743560)) (lf 33538661785629) (lf 14698569883) (lf 1720444884832075870)) (node (node (lf 29139809902597) (lf 123159530176596) (lf 29139809902597) (lf 29139809902597)) (lf 55531042054213) (lf 140202699612375) (lf 3178801)))) (node (node (node (node (lf 1409359877) (lf 3277117) (lf 1409359877) (lf 1409359877)) (node (lf 56628003282983) (lf 16644833376) (lf 56628003282983) (lf 56628003282983)) (lf 56630151028807) (lf 123710025212113)) (node (node (lf 95118293082253) (lf 3309933) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 6375989319) (lf 68726792429613)) (node (node (lf 10537312389) (lf 15771861020) (lf 10537312389) (lf 10537312389)) (lf 34638441930803) (lf 9003002017000365523092) (lf 17114800375)) (node (node (lf 85837127663781805736280076) (lf 12214362166) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1564735) (lf 123709890978005) (lf 3375365))) (node (node (node (lf 13221666949) (lf 3490121) (lf 13221666949) (lf 13221666949)) (node (lf 1384489) (lf 16912449643) (lf 1384489) (lf 1384489)) (lf 8486466157489704943750) (lf 125909316706469)) (node (node (lf 113810124955783) (lf 3187075) (lf 113810124955783) (lf 113810124955783)) (lf 26941055115281) (lf 1712209) (lf 17114718439)) (node (node (lf 47832447049751) (lf 10604077086) (lf 47832447049751) (lf 47832447049751)) (lf 855784546461073558) (lf 9076770979996205891734) (lf 8389615707)) (node (node (lf 52231030431771) (lf 14228676692) (lf 52231030431771) (lf 52231030431771)) (lf 17114325167) (lf 8265136760400524181660) (lf 3227925))) (node (node (node (lf 13355835527) (lf 3408215) (lf 13355835527) (lf 13355835527)) (lf 792726454291169416) (lf 1695949) (lf 15503777959)) (node (node (lf 936845489248256136) (lf 85771570872336) (lf 936845489248256136) (lf 936845489248256136)) (lf 3557187603) (lf 14027432081) (lf 130857723101360)) (node (node (lf 118208171532423) (lf 2031651) (lf 118208171532423) (lf 118208171532423)) (lf 12685107379) (lf 16711885013) (lf 1711436586065690684)) (node (node (lf 18144022470673) (lf 17047249022) (lf 18144022470673) (lf 18144022470673)) (lf 1597507) (lf 69825364418639) (lf 3375401))) (node (node (node (lf 92918464454789) (lf 3228003) (lf 92918464454789) (lf 92918464454789)) (lf 7315234829) (lf 7315497029) (lf 2040009)) (node (node (lf 1220629) (lf 138548129792016) (lf 1220629) (lf 1220629)) (lf 33538661720085) (lf 14430134419) (lf 2056419)) (node (node (lf 32437673631771) (lf 138549740404776) (lf 32437673631771) (lf 32437673631771)) (lf 11658617006051033448476) (lf 53332555817045) (lf 14093884496544365527102)) (node (node (lf 55528894341157) (lf 15772319828) (lf 55528894341157) (lf 55528894341157)) (lf 55531042021381) (lf 140202699579551) (lf 3424565)))) (node (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 15301697636) (lf 56628540203047) (lf 56628540203047)) (lf 56630687948871) (lf 123709823844560)) (node (node (lf 112710479093893) (lf 3285391) (lf 112710479093893) (lf 112710479093893)) (lf 12819243183) (lf 100949364644900102929432590) (lf 15906676941)) (node (node (lf 14295408773) (lf 10603487262) (lf 14295408773) (lf 14295408773)) (lf 31339772698647) (lf 1540282755446358086) (lf 17114783975)) (node (node (lf 846763051944411276) (lf 117659958689846) (lf 846763051944411276) (lf 846763051944411276)) (lf 34638307647519) (lf 121510733455517) (lf 3514795))) (node (node (node (lf 4764803079) (lf 3244363) (lf 4764803079) (lf 4764803079)) (node (lf 31338833174537) (lf 16913465468) (lf 31338833174537) (lf 31338833174537)) (lf 1477224663142154308) (lf 130307497435301)) (node (node (lf 927837190414786694) (lf 3416479) (lf 927837190414786694) (lf 927837190414786694)) (lf 1450159) (lf 53331750395921) (lf 17114718383)) (node (node (lf 10671546515) (lf 139648580960286) (lf 10671546515) (lf 10671546515)) (lf 1107989974220062870) (lf 119311441764553) (lf 8255135803)) (node (node (lf 86441664369572614550765582) (lf 15033983072) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 105015642808479) (lf 53332690034775) (lf 3440925))) (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (lf 1925293) (lf 1695939) (lf 16711999717)) (node (node (lf 1812111379) (lf 98965710602256) (lf 1812111379) (lf 1812111379)) (lf 12282405043) (lf 15101206673) (lf 811091)) (node (node (lf 10134659209) (lf 100066832859176) (lf 10134659209) (lf 10134659209)) (lf 16845889723) (lf 16711885001) (lf 1139548161054703836)) (node (node (lf 1297054836638056464) (lf 125357748158536) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 811075) (lf 140202833862875) (lf 3506473))) (node (node (node (lf 13490069641) (lf 3391845) (lf 13490069641) (lf 13490069641)) (lf 15906250925) (lf 14832771277) (lf 1117019166727536808)) (node (node (lf 29139004465157) (lf 92369446043676) (lf 29139004465157) (lf 29139004465157)) (lf 11363464594523139899412) (lf 51132995510293) (lf 1728691)) (node (node (lf 120407194837147) (lf 13087703092) (lf 120407194837147) (lf 120407194837147)) (lf 16980091067) (lf 51133398294557) (lf 1148555359906676926)) (node (node (lf 95119098552453) (lf 123159664394326) (lf 95119098552453) (lf 95119098552453)) (lf 117111747322053) (lf 9371954918371161194654) (lf 3359031))))) (node (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 16644751446) (lf 125906229436549) (lf 125906229436549)) (lf 117111747289221) (lf 53332690051153)) (node (node (lf 24740957921293) (lf 3359079) (lf 24740957921293) (lf 24740957921293)) (lf 15906349229) (lf 15906611405) (lf 1007723)) (node (node (lf 10182981046450943836164) (lf 109961632350236) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 134702859460757) (lf 12544200348022960848916) (lf 16712114357)) (node (node (lf 981886983818403986) (lf 125356405981236) (lf 981886983818403986) (lf 981886983818403986)) (lf 16980091061) (lf 68725987057741) (lf 3195139))) (node (node (node (lf 9463472261) (lf 3211591) (lf 9463472261) (lf 9463472261)) (node (lf 127005875314855) (lf 15435915366) (lf 127005875314855) (lf 127005875314855)) (lf 113812943986823) (lf 59930162520133)) (node (node (lf 25840603766799) (lf 3391859) (lf 25840603766799) (lf 25840603766799)) (lf 16040452263) (lf 14966972615) (lf 139104127590573)) (node (node (lf 7822230220957683957892) (lf 13087522846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11437260579666835947542) (lf 119311441748119) (lf 16577650871)) (node (node (lf 1302559) (lf 15772074038) (lf 1302559) (lf 1302559)) (lf 12819325111) (lf 139103322218701) (lf 3244301))) (node (node (node (lf 79187223900077411688054791) (lf 3375445) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 10920688686960707141640) (lf 1477224663142137864) (lf 61029808136231)) (node (node (lf 82209907429036952849055752) (lf 3359103) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879653521) (lf 15101206735) (lf 1958125)) (node (node (lf 14429708439) (lf 13422362659) (lf 14429708439) (lf 14429708439)) (lf 4228358203) (lf 15101272279) (lf 17114816699)) (node (node (lf 122606218043535) (lf 1925187) (lf 122606218043535) (lf 122606218043535)) (lf 12819341489) (lf 53332690001951) (lf 3440927))) (node (node (node (lf 40134925950981) (lf 3318163) (lf 40134925950981) (lf 40134925950981)) (lf 1417261) (lf 1053962173398220994) (lf 16711999689)) (node (node (lf 14161191059) (lf 116557896908816) (lf 14161191059) (lf 14161191059)) (lf 837769598330101906) (lf 6107619411) (lf 2056437)) (node (node (lf 118757323341960) (lf 117659019165736) (lf 118757323341960) (lf 118757323341960)) (lf 33539064504349) (lf 16846135515) (lf 1139544861982818492)) (node (node (lf 1351717) (lf 138551887888456) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 140202833862863) (lf 3260715)))) (node (node (node (node (lf 1597587) (lf 3440955) (lf 1597587) (lf 1597587)) (node (lf 1026919682631049348) (lf 126458870415456) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 8412670172895966150788) (lf 12986944728738600452128)) (node (node (lf 86321394720901) (lf 3506535) (lf 86321394720901) (lf 86321394720901)) (lf 3288719399) (lf 5436465223) (lf 2056427)) (node (node (lf 99516339626131) (lf 125354795368476) (lf 99516339626131) (lf 99516339626131)) (lf 1098977826827436180) (lf 8117540287063797563540) (lf 16443547861)) (node (node (lf 51129237069837) (lf 16644472884) (lf 51129237069837) (lf 51129237069837)) (lf 139100905971885) (lf 51132995575837) (lf 3293443))) (node (node (node (lf 11074117765) (lf 3408201) (lf 11074117765) (lf 11074117765)) (node (lf 819750800968704134) (lf 139653412798566) (lf 819750800968704134) (lf 819750800968704134)) (lf 118211393151111) (lf 1603336999258325028)) (node (node (lf 96217938927759) (lf 3539315) (lf 96217938927759) (lf 96217938927759)) (lf 8781505959783715618958) (lf 14966972559) (lf 69826438291503)) (node (node (lf 47832446984211) (lf 123155906297886) (lf 47832446984211) (lf 47832446984211)) (lf 105015642841255) (lf 9076798002144061571270) (lf 136905708437720)) (node (node (lf 17044242358287) (lf 13422362691) (lf 17044242358287) (lf 17044242358287)) (lf 12819292319) (lf 121510330736797) (lf 3522833))) (node (node (node (lf 13355786375) (lf 3490133) (lf 13355786375) (lf 13355786375)) (lf 11879653541) (lf 13490495625) (lf 1612349146650951718)) (node (node (lf 936828446616682632) (lf 3473791) (lf 936828446616682632) (lf 936828446616682632)) (lf 1466419) (lf 14027432137) (lf 1941713)) (node (node (lf 100615985488019) (lf 15301640227) (lf 100615985488019) (lf 100615985488019)) (lf 8254906427) (lf 136904298930389) (lf 68727732019261)) (node (node (lf 999903581552459926) (lf 16912449603) (lf 999903581552459926) (lf 999903581552459926)) (lf 12752224432) (lf 69825364451415) (lf 3293473))) (node (node (node (lf 11342520455) (lf 3490145) (lf 11342520455) (lf 11342520455)) (lf 4094009381) (lf 7315529805) (lf 1876137)) (node (node (lf 12013756563) (lf 126453501706256) (lf 12013756563) (lf 12013756563)) (lf 29140480991253) (lf 14698586323) (lf 2056439)) (node (node (lf 14496727176) (lf 11275165736) (lf 14496727176) (lf 14496727176)) (lf 68723570810925) (lf 16846119067) (lf 1720444884832075838)) (node (node (lf 55528894308389) (lf 125358553464916) (lf 55528894308389) (lf 55528894308389)) (lf 46734143692805) (lf 122610245099679) (lf 3309875)))) (node (node (node (node (lf 2483101701) (lf 3326269) (lf 2483101701) (lf 2483101701)) (node (lf 30239321546759) (lf 138553498501216) (lf 30239321546759) (lf 30239321546759)) (lf 56630687899719) (lf 123709958095064)) (node (node (lf 112710479126669) (lf 3342701) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 7449731143) (lf 13429720636300764741676)) (node (node (lf 12147990677) (lf 16644276252) (lf 12147990677) (lf 12147990677)) (lf 31339772796951) (lf 9003002018649834291348) (lf 16712130791)) (node (node (lf 85837127663780156267462668) (lf 13087719478) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 34638576148511) (lf 139103322218715) (lf 3416479))) (node (node (node (lf 13221798021) (lf 3539273) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174565) (lf 16913358972) (lf 31338833174565) (lf 31338833174565)) (lf 1646665) (lf 15906676933)) (node (node (lf 113811198697607) (lf 3219847) (lf 113811198697607) (lf 113811198697607)) (lf 1369121227842879504) (lf 53331750412361) (lf 16040911055)) (node (node (lf 47832446984199) (lf 15771877406) (lf 47832446984199) (lf 47832446984199)) (lf 1107989974220161190) (lf 9076798002144061472918) (lf 8389615675)) (node (node (lf 34636696838159) (lf 14362001475) (lf 34636696838159) (lf 34636696838159)) (lf 17114325151) (lf 9298167940976811278492) (lf 3211543))) (node (node (node (lf 11208417415) (lf 3424599) (lf 11208417415) (lf 11208417415)) (lf 10994736881380318609442) (lf 1679555) (lf 131407143297191)) (node (node (lf 936845489248239752) (lf 86871082516496) (lf 936845489248239752) (lf 936845489248239752)) (lf 3959873587) (lf 15101206729) (lf 1007715)) (node (node (lf 118209782210711) (lf 16912449571) (lf 118209782210711) (lf 118209782210711)) (lf 12685107355) (lf 136904298930377) (lf 1711436586065559612)) (node (node (lf 53328528793629) (lf 116561655005256) (lf 53328528793629) (lf 53328528793629)) (lf 565315) (lf 69825364418591) (lf 3408169))) (node (node (node (lf 11342520453) (lf 3309923) (lf 11342520453) (lf 11342520453)) (lf 11879686309) (lf 5167947789) (lf 2039977)) (node (node (lf 29139004465171) (lf 139647641436176) (lf 29139004465171) (lf 29139004465171)) (lf 11363464596172608782372) (lf 14698569875) (lf 2056403)) (node (node (lf 50029859676187) (lf 139649252048936) (lf 50029859676187) (lf 50029859676187)) (lf 11658900734477227884572) (lf 68725987057755) (lf 1148555360443678942)) (node (node (lf 55528894275589) (lf 16644735060) (lf 55528894275589) (lf 55528894275589)) (lf 97926090784102505085681668) (lf 140202699514015) (lf 3473717)))) (node (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (node (lf 56628540137479) (lf 15772450916) (lf 56628540137479) (lf 56628540137479)) (lf 56630687883271) (lf 6913040483)) (node (node (lf 112711552966797) (lf 3309935) (lf 112711552966797) (lf 112711552966797)) (lf 11879702671) (lf 14027448519) (lf 15906676909)) (node (node (lf 14295670933) (lf 92369580261406) (lf 14295670933) (lf 14295670933)) (lf 34638307680279) (lf 1540282755446358038) (lf 17114783959)) (node (node (lf 990878240020267148) (lf 123157516910646) (lf 990878240020267148) (lf 990878240020267148)) (lf 69823216672815) (lf 139103053766813) (lf 3547567))) (node (node (node (lf 4764852231) (lf 3293515) (lf 4764852231) (lf 4764852231)) (node (lf 31339370061861) (lf 17047683198) (lf 31339370061861) (lf 31339370061861)) (lf 12101424440460528091144) (lf 9003074083391570215076)) (node (node (lf 927837191354310790) (lf 3441021) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702673) (lf 53331750363153) (lf 16040714415)) (node (node (lf 12282159251) (lf 11274616867) (lf 12282159251) (lf 12282159251)) (lf 9076653868811560468630) (lf 136903762043093) (lf 17114833147)) (node (node (lf 105014032031895) (lf 15301640259) (lf 105014032031895) (lf 105014032031895)) (lf 140200551833775) (lf 69825498701915) (lf 3490077))) (node (node (node (lf 40133315338247) (lf 3359067) (lf 40133315338247) (lf 40133315338247)) (lf 1532079) (lf 1794255) (lf 15504023721)) (node (node (lf 82814444134824463330082835) (lf 100065222246416) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550840499) (lf 1728595) (lf 811059)) (node (node (lf 14563860629) (lf 11274838056) (lf 14563860629) (lf 14563860629)) (lf 12550824091) (lf 9150593986187843240136) (lf 1139548161054703804)) (node (node (lf 303139) (lf 126457259802696) (lf 303139) (lf 303139)) (lf 1614019) (lf 123710025195679) (lf 3522857))) (node (node (node (lf 13490266249) (lf 3424613) (lf 13490266249) (lf 13490266249)) (lf 12684992677) (lf 14027432077) (lf 1925227)) (node (node (lf 46731190509573) (lf 98966515908636) (lf 46731190509573) (lf 46731190509573)) (lf 11363464596172608667668) (lf 1531274456545771588) (lf 9224480056518695862450)) (node (node (lf 120407060603027) (lf 109963242962996) (lf 120407060603027) (lf 120407060603027)) (lf 139100906021045) (lf 68725718605853) (lf 1148553160883421374)) (node (node (lf 99517145063557) (lf 125358687682646) (lf 99517145063557) (lf 99517145063557)) (lf 112713432342661) (lf 9371954918371161129118) (lf 3408183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1472521c4170a39 0x42522c41d0b86 0xcf2523c06b00e6 0x21b219ac3350de6) (w 0x1bb4188433d9166 0xb7419c43098612 0x4840ff83089493 0x293639987709497)) (q (w 0x138428f4a4f8742 0x9fc140819c94a3 0x1d4c36c84fe94a7 0xeac1da826494ab) (w 0x295e36c87708757 0x296603880790021 0x28252dc8bd10f9 0x1b9c3b14a5d890a))) (q (q (w 0xe1418647638ece 0x1c7c2f8852e8ecf 0x2986464885294bf 0x110c2918a63905a) (w 0x1b7c1944a65882e 0x1e7444688050c9a 0x148c42c885b0f36 0x1ff23cdc4170432)) (q (w 0x17345274a679192 0x29ae45e88ba94d3 0x29be3a98a6d90d6 0x1a4c2c38a718c1a) (w 0xe7c109832494e7 0x1f443f281f904ae 0x1e0c3c487850f16 0x1bdc3bb47d18006)))) (q (q (q (w 0xd42064a758de2 0x1434288869b14ef 0x13bc38587410eba 0x6941ab818894f3) (w 0x1b6c1934a7b833e 0x23344028a7d8ee2 0x215c42d87990f3a 0x17a42ef846694ff)) (q (w 0x2a0e370851e9503 0x143e28b86eb0a1d 0x1d7428bc6f70a21 0xb441934a858e16) (w 0x1cfc3ae4a87826a 0x13842814a898e16 0x51c38f85329517 0x42c08d8010951b))) (q (q (w 0x2a4646488c6951f 0x1d5c3b88a939172 0x2a5e39985d7152b 0x2a6609e81430021) (w 0x138454dc1350a41 0x175c53f851e953b 0x14da54fc4e1026a 0x1094298c5310de2)) (q (w 0x1b941864aa18bc2 0x2a9620185129547 0x1a6c4c34aa7824a 0x1c3451e4aa99322) (w 0x1bbc3ae4aab8e0e 0x992557c72f155b 0x1dd2558c3a90766 0x187c3244ab38e62))))) (q (q (q (q (w 0x15542ae89d6956b 0x27942a989f6956f 0x156c4ed4ab9956e 0x15644f24abb8aba) (w 0x1d8255dcabb142a 0x47c2884abd8e7e 0x2b064648846957f 0x14742808ac390a6)) (q (w 0x1c543af8a408a03 0x1402562c72f0dde 0x19d44f4450189c2 0x2b263978715158f) (w 0x9941d586bd055d 0x2b3645b883a9597 0x72a557c701155d 0x15444b44acf876e))) (q (q (w 0x23244344ad192ca 0x141256ac8c715a7 0x22943714ad79586 0xf0c1324ad98f42) (w 0x2b7645987f495b7 0x216256fc3b70ef5 0x1fc2570c88d1146 0xf0419a4ae394ce)) (q (w 0x2b9e36e862e95cb 0x2ba639083c10671 0x21ac575c8bd1091 0x2b4e569885295db) (w 0x2b4c28e4aef8c16 0x2bce3d087f095e3 0x183c437c87110dd 0x2bde393833895eb)))) (q (q (q (w 0x1cba57cc4290a69 0x22cc4254afb8e02 0x2bfe2f2853295fb 0x1432580c6d90ed9) (w 0x1cfc3af4b0387fa 0x2c1e3898abe960b 0x242209cc7b70271 0x9923dbc8ff023e)) (q (w 0x15744c74b098582 0xff42874b0b92fe 0x2c3e16483d2961b 0x1872588c7fd0649) (w 0x1c645054b1389ae 0x47c4ad4b158e2a 0x47c4bf4b1792ca 0x1c044c84b1993ae))) (q (q (w 0x47c4cd4b1b8e0e 0x47c4fb4b1d92f2 0x1a6c3b14b1f931e 0x2c8e37c875e9643) (w 0x27da3dfc79d0f7d 0x2642592c7010e16 0x27ea593c9f9023e 0x20fa594c993023e)) (q (w 0x114c595c7e910ce 0x1c643974b2d84ae 0x2cc64f289d9165f 0x1cba599c2250675) (w 0x1c1c4bf4b358e36 0xb241e54b3793ca 0x2cee21580109673 0xce259ec1fb0611)))))) (q (q (q (q (q (w 0xe1c3b04b3f872a 0xf425a1c70d1683 0x1e4c3f54b45876e 0x1bac29a47eb84ae) (w 0x2d262768510968f 0x18ba5a5c7210671 0x1d0c1324b4d8dbe 0x2a362fa8a8c969f)) (q (w 0x1edc08b81191301 0x16c438585108f6f 0x2d4e16e830c96a3 0x1fca5aac27704c9) (w 0x27340084b57917a 0x2d6e375876096b3 0x2d762d986a10ec5 0x2d7e42788710ff1))) (q (q (w 0x2d8e2828b6185f6 0x2d962a4855d140d 0x2d944f2854b13b1 0x2d9e451884c96cb) (w 0x18bc2828b699102 0x2db6576861296d7 0x9925b7c2210669 0x1b842834b718776)) (q (w 0x2db42844b7385fa 0x2dd6438884e96db 0x1d8a59dc3e11675 0x16542334b778d22) (w 0x9f41324b798b42 0x2df61d983a916f7 0x221a5bfc5e50a61 0x2e0e43d8b819192)))) (q (q (q (w 0xcea5c2c7390ee1 0x19325c3c6f10dfa 0x38c0e54b899706 0x2e363f482569717) (w 0x18725c7c7150e5d 0x17ac30d4b918ae6 0x13dc0bf85709727 0x2e5616483d089ef)) (q (w 0x147a5cbc6e70ef5 0x214c4638b9994ae 0x5040084b9b8f42 0x45c0b74b9d8296) (w 0x249e4938010973f 0x2e860a3814b0282 0x24aa5d1c58b0331 0x425d2c9b51532))) (q (q (w 0xf4a5d3c149027e 0x2b7445f4ba9871a 0x2eb645988be9757 0x1d5a5d7cbab0ead) (w 0x16bc5864bb18b16 0x2ed60ed860e9767 0x1d5a5dbc07d02d9 0x2a4c3aa4bb98ae6)) (q (w 0x2eee53388b89527 0x2ef63d088c71499 0xf2254ac7331529 0x1f5a5dfc2a30536) (w 0x5aa3f9c7f3117a 0x4540b74bc181ea 0x162c5d782f69787 0x1b8417c4bc586e2))))) (q (q (q (q (w 0x114c5668898978f 0x22cc42b4acd8d62 0x20c25e5c8cd1793 0x2f3e4368bcd9166) (w 0x1dda5e8c611088a 0x22cc4004bd38e7e 0xc945eac8cd1003 0xe8c12b4bd78ee2)) (q (w 0x22c43c44bd98736 0x2f7600187e517b7 0x1f625efc38f04c9 0xdfc5ef4be19166) (w 0xc5ed883c86ff 0x29bc3044bdb88a6 0x1e5c45d875694df 0x2f8e536875697bf))) (q (q (w 0xb4417b4be58c26 0x2fa6458883c97cf 0xc3a5f5c6d70c59 0x171428e4bed85ba) (w 0x212445e882e97df 0x5f42cf857097e3 0x2fd6168832497e7 0xe061c0839104c9)) (q (w 0x1dc21c8c1ef0c5d 0x1e4c3c84bf795aa 0x1e4e17080f28f23 0x114c3d288b51071) (w 0x13fc36e862a97f3 0x2fee3cb884910fa 0x2ff6468886f0c11 0x216a5ffca690b9a)))) (q (q (q (w 0x300e4028c0190e2 0x992602c1ef0489 0x4042814c0785c6 0x1ccc3ab4c098b0a) (w 0x17341d08bd69817 0xe9c1e64c0d8e66 0x2bc6578860c981f 0xf3a608caed0c19)) (q (w 0x138428e4c1386ca 0x305e5f1860c982b 0x148a60ccad30c19 0x1d1c1324c1b9806) (w 0x307660183288e8f 0x2ac260fc8711069 0x30861e983d10712 0x994558837b0799))) (q (q (w 0x13fa611cc210582 0x2bf445f4c2587da 0x1d5c36c8502984f 0x1e643ce88bf109e) (w 0xa3ccc7f50ff2 0x1e2e3c5879d8f12 0x10fa3d0c7a11621 0x2fba3fac50917e2)) (q (w 0x2c4627085031586 0x261a614c4b50fe9 0x2662615c97f07da 0x1d4a616c9a107da) (w 0x301c19c4c2f88ea 0xb741854c078456 0xcf619e87d89863 0x201a3efc79f0fbd))))))) (q (q (q (q (q (q (w 0xb8400848078f3e 0x30d60bd81a29867 0x27723cfc79f0ff5 0x95a3fdc3f507de) (w 0x8146184bdd97ba 0x30e65e78612986f 0x95a61dc79905f1 0x309c2814c3d8fca)) (q (w 0x114a620c753187f 0xde41324c43907a 0x13fc36c8756988b 0x1e5e3cb88491176) (w 0xc3245dca5b0fad 0x9fc1864c478066 0x3126451883284ff 0x1412077c0ef05cd))) (q (q (w 0x23c0d242e797e2 0x313636d87709897 0x1e0e3c287830005 0x1c0c58d81ef1445) (w 0x313e53087f08f0b 0x14823edc8a30fb5 0xec43bc4c51983a 0x1d1e347874698a7)) (q (w 0x30662e28c1917dd 0x2fba62ac73f0ef1 0xb441944c5789c2 0x316e016801098b3) (w 0x92262ec3a1152d 0x16ec2994c5f83de 0x5e40d04c618252 0x319604a80d298c7)))) (q (q (q (w 0x1842633c2c301a5 0xce2634c52315a6 0x17144bb4c6b859e 0x5e40794c6d92ce) (w 0x2c42638c11118df 0x1cc0674c738b0a 0x31ce0808c7298eb 0x1ff463bc8c90fa9)) (q (w 0x31ee2d8851098f3 0x68254fc3a1153d 0x3d40b44c7d82fa 0xdc40808c3a98ff) (w 0x5b402e84449877 0x320e07a85029903 0x32161b881d7182d 0x1bfa643c4ed0a65))) (q (q (w 0x3032644c36106be 0x12ec3044c8b85a2 0x323e5698608991b 0x2f2648c05d02c9) (w 0x1fc0b74c93854a 0x148264bc55d192b 0x10f2601c32d1806 0xe0c6224c99905a)) (q (w 0x13e264dc30d188b 0x76c60b44f981da 0x327e57182f8993b 0x144a650c3e70a1d) (w 0x164461d4ca389da 0x3296464887a9877 0x1d5a653c1450671 0x4042c88a8b184e))))) (q (q (q (q (w 0x4d46014ca986e2 0xa9405f4cab8742 0x32be13b820a995b 0xc3418583d30242) (w 0x9dc1e94cb1870a 0xc34019820b1967 0x18bc11b864c996b 0x20d44388883111e)) (q (w 0x30ac4c384430c3e 0x1b5c3ba423792fe 0x13e437f4cb78c92 0x1a3c232868d1392) (w 0xf3415d8c4489f3 0x16445454cb987a2 0x1d7c31c830a9977 0x1c1c39786ef0de6))) (q (q (w 0xf3435383aa997b 0x32fe39f83870ebe 0xf341e982c30755 0x2cbe2a28b2e9983) (w 0x1d7c37c82770615 0x8145584cc384fa 0x331618583cd196a 0x2cb2663c5910a05)) (q (w 0x1142664c17502ee 0x2cac5ec4ccb89ae 0x2cae044808708a6 0x2332665c5431995) (w 0x153c3974ccd9166 0xcdc4bc4ccf8e0a 0x111a668c6ed0e0e 0xebc4bc4bf197e2)))) (q (q (q (w 0x33563838b2e99a7 0x260a5d6cbad10fd 0x1f7c1234cd7965e 0xb746238c3099b3) (w 0x336e2ed852e988f 0x13d429a4cdd89e6 0xc2266fc72702a6 0x28fa670c3d304ee)) (q (w 0x2b0c2814ce38bae 0x28dc6224ce594a2 0xe241324ce7870e 0x17ac3bd4ce986f6) (w 0x33b61f3863e99d7 0x164461fcc3f0ead 0x82c1854cef8e66 0xc2a678c25b05be))) (q (q (w 0x22f44444cb5996a 0x16402d833a99e7 0x1ab43578b2c99eb 0x33e636e864c99ef) (w 0x110a67dc0370415 0xa8c1184cfd94c6 0x3406026816c99ff 0xcec19c8cf519fd)) (q (w 0x8c267fc14d0a6a 0xcec19c82a31a02 0x2a2c56185209a03 0xc3a681c4e1082e) (w 0x341608d816f0056 0x2a62683c5d7149d 0x1b842924d099a0a 0x342e4018859065a)))))) (q (q (q (q (q (w 0x200c3ba86db0659 0x223445988a3119a 0xaf41e84d0d9116 0x3114688cab11a1f) (w 0x34566628d138706 0x1b7c438888f0c99 0x8f43264d1790b6 0x22f441788890886)) (q (w 0x187c1f6839110fa 0xdc42c88b729a33 0xeb46744b738202 0x303a68dc3d107a6) (w 0xb1415e826519d2 0x345c6014c0f9a36 0xe0c6624c038a42 0x175c6854d179562))) (q (q (w 0x61a685c3a1026a 0xa7c0e981cb0bbe 0x187268ec3d10216 0x34862d38d1f899a) (w 0x33da686cd0d0c95 0x7542b0819302ea 0x131c26888e508ce 0x1a4c34a86d509ba)) (q (w 0x22e43dd87590d22 0x1ccc4f089471362 0x34960bb85629a47 0x141c693cc270eb1) (w 0x34ae1f986931a53 0x18b2696c8b310fd 0x1a540f58759175a 0x34946958cf703d7)))) (q (q (q (w 0x1ff442f832d05ae 0x16446868d231192 0x3d458c82ab09c2 0x82c15e830f07a2) (w 0x31141d081350bae 0x187c48383650706 0x27746588cb51252 0x279c3358d150e66)) (q (w 0x86411a894713c2 0x156c37286f31a0a 0x740ea808c9633 0x211c0cb81930a0e) (w 0x22d446487a50f76 0x5dc69287e110be 0x2c623d2ccf704ae 0x19d44f14b198cea))) (q (q (w 0xe1c65e8cb49a47 0x156c11a8b191a5f 0x2c6669186f30dca 0x2c64698c67512fd) (w 0x34ce1ec84171633 0x75436a84dd11d1 0x1eec3ac81930d22 0xd4440688c91172)) (q (w 0x33da69ac2d702ea 0x1d64283869309c6 0x34de39988b9108e 0x1a4c31688bb048d) (w 0xc67b805d03e2 0x4a409584e302da 0x187c10c832d0dc6 0x1e9269cc7330742))))) (q (q (q (q (w 0x1b846958cf70ba6 0x23243fe88a51a72 0x1f9445887891a6e 0x1ccc2c881eb04ae) (w 0x138c22945d38c3e 0x211c3ac85070d26 0x192c44388c91172 0x1fa4433883f0ba6)) (q (w 0xfb40f58d3504ae 0x47c15589eb0b22 0x1ccc18783d101ea 0x2824105828d057a) (w 0x3114485861f0742 0x106c1b283870706 0x32c44ff892d082a 0x19ac68a8b31196a))) (q (q (w 0x8641ec82350cea 0x1c64501894b140a 0x156c37286f31a0a 0x144c31d830e8f4b) (w 0x34cc3d289828fcb 0x2da431547a58e32 0x282c20b8ac89a67 0x1b942ad83410f4a)) (q (w 0x32d23d2c7190e2a 0x1a443af4d37870e 0x34ee33a89989a73 0x1c643d2899d082e) (w 0x175c28047a58e36 0x34542c88c2d1246 0xc3c07a8b1d0cea 0xe0c48089ab0416)))) (q (q (q (w 0x341465a8cb11a6e 0x26b42ad823512f2 0x33da58ec625134e 0x1a4c37082d31a4a) (w 0x1fdc324875905fa 0x228c44488bf10c6 0x21fc44088bd1166 0x21fe399861f10fa)) (q (w 0x64c42f88c90f75 0x34f627381771a4a 0x1fa44668bd90ee9 0x20fc44588671166) (w 0x34f467b84530c92 0xe4c46f834503aa 0x12b436a82c5059a 0x119c24684c70c36))) (q (q (w 0xf9c28685a10b2a 0x18b431786910d26 0x269c4cb81eb10fe 0x187c4d289951286) (w 0x1ccc3a581ef05d2 0x2f662eb818b06ca 0x143428884d114ed 0x29de37886e50c3a)) (q (w 0x5bc289802d0819 0x240269fc6f10dca 0x248c2b9819b17b2 0x119c263861b1502) (w 0x16844d389970b2a 0x3334445419b81ea 0x33dc324877517b3 0x21fc69e862d0d26)))))))) (q (q (q (q (q (q (q (w 0x237c0f5834503aa 0xa741668371078a 0xf341e98901072a 0x34fc07a819b0b4a) (w 0x186c2dd8a811246 0x16842ca8467098e 0x34644cd8a770ae6 0x156c39986751332)) (q (w 0x269c4cb89ad0de2 0x18944d289951286 0x267458e81ef0c3e 0x1bcc38a871b0e32) (w 0x168c53b487f8dca 0x19d44cc8d191336 0x3336312871b132e 0x156c58e887f1356))) (q (q (w 0x1c543d286f30dca 0x21fe38d8719133a 0x147425a85bb0c35 0x1744178855088a) (w 0x4a4424816d117a 0x13840808d031516 0x231e56088c6963b 0x21fc560c66b1341)) (q (w 0x342c490487f8e36 0x263454089209a7f 0x34bc5204d4192fa 0x1b946974d439326) (w 0xb145584d2f8de6 0x9926a2c3cd07a6 0xe2c1be8ab11a1e 0x228c68589211a8a)))) (q (q (q (w 0x261c30f864d111a 0x34bc4c68cd70cd6 0x228c4464d478dca 0x187c685864d1a93) (w 0x19ac68a8a231276 0x351c5048991146e 0x1bcc372855b1a86 0x32aa6a1c7190e2a)) (q (w 0x223432686df0dba 0x32ae10c8d0b1146 0x1a4c27185d908a5 0x20fc3ac85070eea) (w 0x219c45c8847119a 0x222c3f488c91166 0x193412b85d3110e 0x187c01c8d3503d6))) (q (q (w 0x27fc547859107da 0x26e44f5890b1662 0x32ac4a589b71406 0x19d410c87190e66) (w 0x47c07a83651962 0x32d41c1820b061e 0x156c682866b046a 0xe5414686f30dca)) (q (w 0x174e15e83d10556 0x4d42ecc5911a05 0x282c564891b1652 0x28146224b2981ea) (w 0xc3c5948cab0ba6 0x32d465883830416 0x1c6438a82350cd6 0x156c37286f31a0a))))) (q (q (q (q (w 0xde468e8c448ba7 0x331468b8169070a 0x33cc4244cc59a12 0x187c545864d19e7) (w 0x23e449589310b22 0x16ec2804d1d925a 0x16e42c883ed0c2e 0x278c4fa8915143e)) (q (w 0x345422d8465140a 0xc3c07a811f1a3a 0x32d465883830416 0x8d42e986750cd6) (w 0x34143a582190e32 0x14062ad86e50de6 0x10dc2708c2b0a09 0x3456263861a8ba7))) (q (q (w 0x16842ca84671502 0xc5c2904a8194ee 0x2a044c084e10dc6 0x21644558d0b1242) (w 0x187c326888d1146 0x2c6421b866b130e 0x25ec66b89930e66 0x350c280897d131a)) (q (w 0x1e9443f82190682 0x156c11a86e50e2a 0x14062f2861a862f 0x21ec3178241046d) (w 0x19343d2c8871192 0x261c30f84371856 0x260c2f2852e90ff 0x33426a1c411082e)))) (q (q (q (w 0x1c1c108821919a6 0x1c0c3758d4310fe 0x1e9243fc72f0e0e 0x261c30f84371856) (w 0x193411e82368f4b 0x261c30f84370f4a 0x7ae1b981ea8f4b 0x6ec43088bd0f89)) (q (w 0x33dc27181771a4a 0x23741a281d503d6 0xaf416282cd04ca 0x16a424386d511fe) (w 0x343430e86ab0ae6 0x1ccc1d0846909a2 0x4a410c899308ce 0x16ec2f185db0bc2))) (q (q (w 0x33fc297853512f2 0x1e9420884171306 0x262c30f887f1242 0x25f44c6894112f6) (w 0x1bac11a8b1b130e 0x1cbc38387030dda 0x105c68c47a58ab6 0x240467f890a8f8b)) (q (w 0x131c2f0861a90ff 0x265c4d3846719a3 0x303c4ce4cd399fe 0x16a430e4d19940a) (w 0x185a6a3c4d11a87 0x35362ed8d4b8b32 0x21fc68c8d4719a6 0x21343fb8b730f8a)))))) (q (q (q (q (q (w 0x7bc1c888811146 0x21fe1a0823507da 0x111454584b51721 0x1934371823d05d6) (w 0x20b4423888f115a 0x214c42d88c910e2 0x138420b87330a42 0x334e36683d0847b)) (q (w 0x351e1d88d198ef2 0x27fc094823d144a 0x21fc4d08cff1a02 0x282211ec341046a) (w 0x26ac5118cff0f8a 0xcda43fc341046a 0xb141188265074e 0x164458e4d4f857a))) (q (q (w 0x105c6a78d1b121e 0x33fc68089ff0292 0x8f430f89a1143e 0x1b9c3d2834110fe) (w 0x1c0c38086ed0dd6 0x8f611a855b0e5e 0x1f1c063818f0375 0x215c46488b30f56)) (q (w 0x1eaa0c7c1d510a6 0x6ec06287c31192 0x95c22981750152 0x219c45887e9107a) (w 0x86c001878f0f12 0x221a3d2c1d5042a 0x193412387ab98ee 0x63c29284e90f4a)))) (q (q (q (w 0x12d426e88e700d2 0x15cc2c9857f0c3a 0x105c4a489b313e6 0x149462782fc831f) (w 0x1e9627482d501ee 0x1b8c34982d319ed 0x22b43ac8d25196e 0x22e443188cd111e)) (q (w 0x216c46488b310e2 0x187c292885310ae 0x1b123f4c5d70e66 0x216e30d86d5095a) (w 0x994133818f152d 0xe9c1d683651212 0xf441e98d1b072a 0x24ac0098d4f0bae))) (q (q (w 0x5145d3814913f6 0x34046a389eb0252 0x187c0f7899b19fe 0x26044fc89ef0682) (w 0x8d411e89b513ea 0x1c0437686eb0dce 0x1cbc38387050e06 0x275a0c7c55b062e)) (q (w 0x2bcc4524b1d8cea 0xc16a86e305fa 0x114c41e88b10f12 0x131c26884670ac2) (w 0x1fa442d841d083e 0x40413382871a56 0xd9448382650b22 0x346c1ca83a7075a))))) (q (q (q (q (w 0x353c39983d107a6 0x27a427089290026 0x4a40a28ba70292 0x33fc6808d4713b2) (w 0xd0430f81ef1332 0x26c44a389e113ba 0x19d459b89e7135e 0x1bb437586e7046a)) (q (w 0x2c7469187030e02 0x1e262ad872f0e0a 0xce414d81490461 0x1e45e147e9866e) (w 0x26b41a08992914b 0x2c6c1a089aa95e7 0xd044c34c4f8e02 0x215c28f4c779342))) (q (q (w 0x164454b48579166 0x2940538bdc9aa3 0x6ec0de817502e6 0x63c3c44d5383aa) (w 0x113c206418f862e 0xc3c28985a10c76 0x341408f8abf02de 0x1c6c4d183411312)) (q (w 0x1c1439786f10de6 0x233218bc55b138a 0x4d4683885790ae 0x262466289330bae) (w 0x28044d184e10682 0x1c5438c871b145e 0x28a411a86e50de6 0xc5c4f8855b138a)))) (q (q (q (w 0x164442384fe9aab 0x346c42989111192 0x13842eb82c514a2 0x28bc49982650252) (w 0xe9c1d68d011402 0x268c67f8d47075e 0x1bb438389890682 0x8d439786e70dd6)) (q (w 0x19d44ef83ed1452 0x19ac50d831713e2 0x2b0c27f4d578ab6 0x4d42c88a511ab3) (w 0x32c449989110bae 0x13841a08989198a 0x1c6c5178a011346 0x1b9437987150e32))) (q (q (w 0x277c50d83ed1aae 0x28a411a86750cd6 0xc5c4f8855b138a 0x26241a089a2862f) (w 0x1bb438387e91963 0xc5c1e88d550e5e 0x32c218bc55b046a 0x1c04397871b1a5e)) (q (w 0x63c2ad8317145a 0x104432c418f846a 0x194c19b4cb18d56 0x3562329c3b10ef2) (w 0x175c49d4cc58b22 0x1d62697ca091482 0x2dca6aac631175a 0x141a6abc84d0fee))))))) (q (q (q (q (q (q (w 0x195419d4d5b96be 0x357e0a68d5d8a6a 0x358610881290675 0xcec02680290101) (w 0x22026b1c16d02d2 0xa40b44d659146 0x42c5234d6782da 0x63a6b4c16d02d2)) (q (w 0xa6c1e8418f8cc2 0xe0c6228ab11ad7 0xf4c1618ab09adb 0x2bc1574d6f879a) (w 0x31146b68ab10576 0xc326b8cd6f0706 0x15cc07a87610df2 0x18c26b9c4ff0a0a))) (q (q (w 0xc340f386f91a72 0xb141324d758622 0xf4c1d383ad1aef 0x1fe417e4d79879a) (w 0x213c1c888710dbe 0x40445184ff1102 0x7bc1f68d570b22 0x346c15e8ce8909f)) (q (w 0x35ee1d382649103 0x5ec1b14205840a 0x2f2e5e58a509afb 0x35fe39083b1066d) (w 0x14dc0738cf50021 0xf9c31745378a66 0xa401583089b03 0x36160bd81a09b07)))) (q (q (q (w 0x138468388c70a05 0x26a450389390b22 0x28f451f8b1f122e 0x28cc62248c781ea) (w 0x361e1e683d10536 0x1bf41708c5b0a25 0xb74026822e98b7 0xf4a6c4c30d02ca)) (q (w 0xb7c1328d8b858a 0x28f26c6ca33188a 0x2a2c2b985910ec2 0x294442988c9108e) (w 0x28fc1ae81350bae 0x2ac41d582651272 0xc2c51983d304ee 0x28cc62289a91b1a))) (q (q (w 0x245c1748b1f01ea 0x5b42a38a07022e 0xe9c65982649b1f 0x2a3c0268d8f1862) (w 0x31144e682351b12 0x8ba6c4c2a31466 0xcc6151833100ae 0x36226c7c69b0ebd)) (q (w 0x361e11a8d870662 0x9946228cb31861 0x36462a38a069b13 0x15446c884e113ed) (w 0xe9c5198d889b23 0x32944294d89875a 0x105c1f685210c5e 0x81c5108ca58c3e))))) (q (q (q (q (w 0x2aec4fb8a2b16b2 0x57c09f830f03ce 0x362419a81290292 0xb746c885510c0a) (w 0x13e464d4d939b0e 0xcdc19d83ad02be 0x361c16e8d930e4a 0x288227cc5470aa2)) (q (w 0x354451e4c9b8cb6 0x27dc51f8939122e 0x361e1ca83ab1562 0xb7c1ae8d8f1969) (w 0xa746618265196b 0xa745aa4d9387a6 0x175c5e58d0696ab 0x331c48b4bcb826a))) (q (q (w 0x363a6cac0f5022e 0xc2c5aa8d9786ba 0x28f41c38d3707a6 0x214c46488471b2a) (w 0x24e409a85d714a2 0x26a42a889f71a2e 0xa746bb4d37947e 0x34dc16f830307a6)) (q (w 0x36341854d37846a 0xed41c183d304ee 0xc4269bcd370756 0x9de1c183d304ee) (w 0xc3418882df16a9 0xe146c3431187a6 0x9dc1888365070e 0x34de51985511a6e)))) (q (q (q (w 0xf446bbc2bd1889 0x16ec0e94d8d879a 0x34dc5198d8c9b33 0x111227ccd9109f2) (w 0x281a69bc871106a 0x144a27cc54709f2 0x364c1e64d8d823e 0x28cc11a8a3d070e)) (q (w 0x360c6194d91831e 0x2e7c0258c33861a 0x29426c9c385022e 0x1bd43bc4d9b9586) (w 0x16e26cec71d0cb2 0x187422885650902 0x36726cfc4d70c36 0xe0c62283ab0d86))) (q (q (w 0x1643a58d9e9b43 0x5b408f89cd151e 0xeaa6cfcb9f02de 0x368e1e683d3058a) (w 0x231c6818a2b1b42 0x3d43a58d9f13ca 0x2e7450389170b22 0x2a3c02b80591532)) (q (w 0x46c1748b1f139a 0x2e7c0b7816d0252 0x2ac46698658918f 0x2ac2669c3831ada) (w 0x80e1e683090406 0x28ac51f86c30eed 0x294420b85bb0bae 0x212445e8855153a)))))) (q (q (q (q (q (w 0x311448b859109fe 0xc226b6c4e1070a 0x35b41e98caf995e 0xfb44e68a991272) (w 0x80a54cc1291442 0x1c002815b1a26 0x26a411a815f1532 0x15444fb8547140e)) (q (w 0x1dda101c6051576 0x16ec2eb8a3f0d6a 0x4d46818a511456 0x2a646a289389533) (w 0x21242c888bd10aa 0x45c1838d95122e 0x1384101816501ea 0x281c37286e70e22))) (q (q (w 0x151c27c8abb13ee 0x28cc30288c70aa2 0x1e72101c18f1352 0x20f40c988b101f2) (w 0x2a405284531992 0x1d6406286950d26 0x22cc45f87ad0f7a 0x16e422085611062)) (q (w 0x186c30b84b509a2 0x7543a584110a5a 0x2961f6859109f6 0x14b637486fb061d) (w 0x19f405287230cb1 0xeac1558a3f0e66 0x28c415e83d10662 0x245c51089551396)))) (q (q (q (w 0x3632052c9e5051a 0x27da3cec71309da 0x51c49c879d014a 0xe0c1c2836500ba) (w 0x34440ad40a5988a 0x1e4479852d014a 0x4c0158073005a 0x12c0ae8235000e)) (q (w 0x1aa2052cc450706 0x20f636a861d090e 0x20f426e84d70101 0x231e15e83d10556) (w 0x2a661e882a10ef1 0x2944634d118756 0x1d2c11a8383188a 0x360c65740a58096))) (q (q (w 0x8d40528caf87a6 0x15942dc40a582ba 0x1a74367861b0c3a 0x3414296863f18b6) (w 0x316e388802b005a 0x34c36a848b0145 0xaac336808109ba 0x122e15e83d10552)) (q (w 0x33223c8c7910005 0x7540c98199010e 0x311462d848a9a27 0x1c446c98c3304ee) (w 0x8d40ae804b014a 0x63c4e6874b1466 0x176c29840a58406 0x281c5f88a8a84ef))))) (q (q (q (q (w 0x131c268846704ee 0x1b52619c9cd096a 0x364e15e83d10556 0x33c430186e5168d) (w 0x351416282650756 0x364c62283cd07a6 0x15942dc8455090e 0xfb4619861b0c3a)) (q (w 0x1d2c11a8c339442 0x367e4f289170b22 0x1a76268869d1b25 0x14c413b85e108cd) (w 0x175c09a8d9a9b43 0x36846cdca071516 0x2ac451f89390d3a 0x311415e83d11596))) (q (q (w 0x1a764e683790706 0x29c66483731a25 0x1f1c0de81bb0152 0x3492565c1d50f7a) (w 0x344c1b98cf709c6 0x23343ba86ad0d5e 0x1ccc2c887bd10c6 0xdcc5f0824686e7)) (q (w 0x11a432d8a2b0432 0x28c42988da10b76 0x366c4aa89cb139a 0xb7c51f830b03ce) (w 0x24e413283ab068a 0x35141ca829d058a 0x164434e83cd07a6 0x33bc51f43738e22)))) (q (q (q (w 0x1241b98d9e90c7 0x245c52c804d009e 0x47c58f8a8f11e6 0x35a407a81170216) (w 0xba405281691ace 0x63c4d489cd1466 0x35b2052c20300ba 0xfb46698939026a)) (q (w 0x105c51584111442 0x20cc5b384fe86e7 0xdcc48b84430b22 0x28841f684e1070a) (w 0x1b9c3748711195e 0x58c4fb8a070dca 0x15442a384f91576 0x26a4101805d014a))) (q (q (w 0x63c51982350c0a 0x80e0348446814b 0xf321b9c3ab1a1d 0x2aac6c84833872a) (w 0x35ac19b40a5814a 0x31143728b67875a 0x5bc5d38d831a0a 0x36225f0c2dd02d2)) (q (w 0x1346b183350dca 0x2e9c0b68d6914b2 0x8d408d810b151e 0x28cc5f089cd05ba) (w 0x31146bc4a8f939a 0x1b9451982dd16ce 0x2940c78a8f09f2 0x13e61d38b54814b))))))))) (q (q (q (q (q (q (q (q (w 0x2a3e37386e518a5 0x2cd25f0c22d0675 0x9945198c538e0e 0xf441bc8383075a) (w 0x3112657c2b107a6 0x334e1e983d1075a 0xac4657855b1466 0x2d341964caf814a)) (q (w 0x20d443888051106 0x19641f684110882 0x1e433e84b513ca 0x311415588c7107a) (w 0x28cc4d48a2113ee 0x1ba438387110e26 0xf4c1c183870dca 0xf441988129072a))) (q (q (w 0x20b42204d638096 0x19643fe84111192 0x12d44fb83ed065a 0x1bcc1678a210cfa) (w 0x20f4296879d13ca 0xb403c8d0518b6 0x27344d482ab0056 0x2cbc1e28b591466)) (q (w 0x4a41ca81470282 0xcc60b7804b0662 0x56c003848b118d 0xe141c38c451562) (w 0x3422245c04b0706 0x28cc1e2872f0de6 0xcc424582611392 0xde41c2838707a2)))) (q (q (q (w 0xcc60b783d30706 0xcc41d58b8f1465 0xf4c1c183d11ac6 0x2a5c49c433182de) (w 0x14b620b8c028917 0x27ec50589e909c2 0x8d419847fd935a 0x32bc11d823f0486)) (q (w 0x281a198c0a50562 0x164451f8939152e 0x27dc1d58ab1173a 0xe5451989cd122e) (w 0x22f4444864a973b 0x18bc349887d19ee 0x187c15a8d351aaa 0x27fc474859107da))) (q (q (w 0x252c4db8a0313b2 0xac44ce892d1216 0x17644cc487d8e66 0x26bc58c4c039202) (w 0x1384601852d1633 0xe541e9836510fa 0x19ac33a82b107a2 0x316e20b8caa9807)) (q (w 0x266c4f58ba5163a 0x119c2b08c02974b 0x3426884c709ba 0x2ac4155815b107a) (w 0xe1c1e882e9188a 0xac41e98383070a 0xf12655c66b0252 0x342613089c91a12))))) (q (q (q (q (w 0x19d43fe8cab1749 0x4a415883d1072a 0x342438b83170e2a 0x2e74597872f0e2a) (w 0x42c08f8303060e 0x8fc19880f50236 0xe141b28caf0476 0xf441e9838306f2)) (q (w 0x30ca181c0a50562 0x13402489e50d3a 0x2d6452c8591009e 0x27344d4891713ee) (w 0x5b41c283871466 0x47c08580f51ace 0x105c3fa433182d2 0x240461689990b22))) (q (q (w 0x4d420b8d1c8d3b 0x300c43e869d1632 0xf441ca83d306ca 0x1a7633586750562) (w 0x27ac58e8c5b1255 0x24f234ec69d1336 0x158434e89ad1652 0x12d426884c708ce)) (q (w 0x231c41e800d00d6 0x8d46228ab10556 0xe141c383d105d2 0x2cbc08f80f50706) (w 0xc1c39787150cd6 0x30a234ec2b107a6 0x1b542c8841707da 0x28144fa8d23143e)))) (q (q (q (w 0x1a743458689122a 0x2cbc330866b062e 0x8fc12182350662 0x5b41c28caf0476) (w 0xc1c08f80f51ace 0xac41e9830302d2 0x316c58c4303814a 0x24ec51682e90cea)) (q (w 0x2ac450487171482 0x28dc597872f0756 0xc0c4d58a3d1556 0xf4c1e883870706) (w 0xc0e65780a50562 0x361a183cbcb1271 0xd941c383850706 0xcc651983d307a2))) (q (q (w 0x281a34ec0ad01a9 0x156c2a885470662 0x29605282b10606 0xcdc35e86b50461) (w 0xd64181c7210ef2 0x6cc0c943318776 0x22cc42a87bd0a3a 0xd66424884b117a)) (q (w 0x1d5a1ddc3bf16e1 0x81c18747f58b22 0xa8c19d47fd8e22 0x192a41ec2dd1492) (w 0x9fc18748498c3e 0x1c002815a84ff 0xb9e17384429097 0xef419a82a503a5)))))) (q (q (q (q (q (w 0x231e14d833490fb 0x2c6620b861f0c99 0x2ca61d887211491 0x82a5b8c7470ef1) (w 0x2e7618785130802 0x2e9602680530199 0xf42601c0e70dfd 0x15c19b4c299562)) (q (w 0x222e459888a9867 0x343a62dc55b18a5 0xe2c1be8265075a 0xcc40a483389957) (w 0xec415e826505c6 0xa843a3433184f2 0x34262dd8616995f 0xf4268ec04d0021))) (q (q (w 0xdf413243318662 0x13c0084d358716 0x1c9c37e82e50a6a 0x5b46b38d1c9aab) (w 0x2642698c669a3b 0x119c65684290102 0x17841328cdf0462 0xeb468e804d0bb6)) (q (w 0xcec29b83af074e 0x5b46b38d550672 0x1c9c2a3814d02d2 0x28cc6558a3c8853) (w 0x319e0808cc68a6f 0x97e12c825f0725 0x13845288ac318cd 0x4a45198881122e)))) (q (q (q (w 0x22060a289390bae 0x14de0528537131e 0x1f0c46488470a05 0x16ac48b81011aa6) (w 0x272c51887630ae6 0x2932656c4e112aa 0x23cc6568a3d10ae 0x99413382c304fa)) (q (w 0xf341ca83a7075a 0x28cc2eb853707a6 0x24e409480a5131e 0x27345d38013028a) (w 0xa8462a453789c2 0x1be43bc48579a6a 0xec419883cc995b 0x8d429b8331947e))) (q (q (w 0xa1c13245379466 0x35561e886d5074e 0x1f5412381ef1935 0x2cac2738d249ac7) (w 0x354c1d18cc9032a 0x1ef43ac86950d26 0x91c3ec88b3117e 0x23240f787c310be)) (q (w 0x84432d8d631442 0xe4c1718d4f066e 0x35541588279078e 0x8d4263861b095a) (w 0x25544e58a331462 0x245c0ea898f06e2 0x28f439985d7091a 0x28cc6bc80a504be))))) (q (q (q (q (w 0x16842ca84670662 0x143c2b985a30b4a 0x174039802d11e6 0x27dc2a8811d02de) (w 0x2e9c49c80130a6e 0x8d409481450292 0xf420cac9cd1466 0x122a198c3ad118e)) (q (w 0xce4245c395075e 0x13ec2c8812705ca 0x28f4674891706ca 0x5a451983311a6a) (w 0x7b417e45379ace 0x21c43e387f91aa6 0x1ef641888351166 0x105c3e1c65b1455))) (q (q (w 0x13441f3840d0882 0x273430e850d096a 0x12b46aa47c793ca 0x33da3ecc4c70c36) (w 0x31404481af06a2 0x1dd417e823f018e 0x1eb440788cd0ff2 0x20d43de88b310e2)) (q (w 0x196c3e38a2b1062 0x12d42688561081a 0x185c30e850d0c06 0x273451887d916f2) (w 0x1da428c89551396 0x34d451e873306ca 0x245c49c81d50bae 0x2944c78a3319d2)))) (q (q (q (w 0x1bb41328267035f 0xebc1d383c7059e 0xcec5c388f3072a 0x34745238a59066a) (w 0x17429b89f7021a 0x5a40b68d6701ea 0x28cc0ca8331139a 0xb8c1c9423f814a)) (q (w 0x32a44fb453784f2 0x28f4399823f0aa2 0x28cc6748d35122e 0x2944c781950662) (w 0x1ef62708ce4847f 0x8fe519823f1af1 0xce46748d350a6d 0x28fc1d883cd07a2))) (q (q (w 0x2945198331047e 0x1aac32c4195832a 0x14de5318444847f 0x28cc51e82bd1a69) (w 0xf443908a3f1102 0x263c0ca8333079a 0xb4289480f814a 0x474463c16f1103)) (q (w 0x27da531c6f10dca 0x27345d38a63101e 0x122c19a480f832a 0x28f400585910462) (w 0x33a469a8917024e 0xcc451f8a3306ca 0x28cc6bc448b89f6 0x8ec04480c69657))))))) (q (q (q (q (q (q (w 0x223c3ba864d19ee 0x22cc43887ad119a 0x1f1c2b08831106a 0x2de423386df05a6) (w 0x1f640d784b509a2 0x272c4e68a3110b6 0x34d451e873312aa 0x175c51589e5082e)) (q (w 0x245c49c81d5147e 0x2944c78a3319d2 0xf1c1328267050e 0x23cc1ca83af074e) (w 0x34745238a59066a 0x2cac24589f7021a 0x273451982350662 0x1c9439086f10dca))) (q (q (w 0x5a407a8d67032a 0x294407816d00ba 0x245c6338a3c818f 0x211c15e8ce91a6a) (w 0xf341e888531192 0x28cc09483330a42 0x13843928a2b082e 0x122e3998ca8835f)) (q (w 0x33a469a8917147a 0x6bc1988d791466 0x27dc3908a3f1466 0x65406385511576) (w 0x31e052898f0c0a 0x27340638429140d 0x8da063c2351466 0x23fa0cac97f082e)))) (q (q (q (w 0x264c4908d1b1aa2 0x2944c689911302 0x1c6c39787050e02 0xebc1d883950ab6) (w 0xac41e9836507a2 0x28b20d7c0c7031e 0x1e2211bc9e710fe 0x19d411b8317047a)) (q (w 0x1bac11bc55b0cc2 0x1cbc38187010dda 0x6bc063855b0e36 0xc5e40e87ca835f) (w 0x239c44880131aa6 0x137458c8129174e 0x216c58e8d0113e2 0x27d44da86ed0cc2))) (q (q (w 0x27bc4a489b313e6 0x1c144fd85d70e06 0x10a62ad871b0e5e 0x10a23c4ca931499) (w 0x9944848267050e 0x6bc4fa892b1a36 0xe541d883af074e 0xac411d83d107a6)) (q (w 0x1bb43828b67031e 0x1c6c2ad82350e5e 0x5140b441af818e 0x1bb46af8cfe8853) (w 0x1c6c2ad8b2f0dd6 0x260c11b89ea8f5b 0x1bb438087030e0a 0x6bc39787ad0dd6))))) (q (q (q (q (w 0x8d4063855b0e36 0xd044d440c7814a 0x264a11bc98f035f 0x1cbc38a8a811a7e) (w 0x260444687051146 0x31dc0ca84171632 0x19d4335898912fe 0x8dc4c6897d0cc2)) (q (w 0x90c2ad80a512f2 0x31c11b818f0476 0x8f44bf4195814a 0x29433086751312) (w 0x335c38c87051302 0x31c11b81951306 0x66c2894195814a 0x29dc1f389ad1356))) (q (q (w 0xe443788715199a 0x2324382887b0e5e 0x2c643e288871336 0x19d44cc8997082e) (w 0x31dc33089a30c3e 0x29411b83410cd6 0x8f4382899a8337 0x66c4ce8719165e)) (q (w 0x198433a89a31332 0x63c15883d30476 0x29411b855b0682 0x63e2b98d08814b) (w 0x6520cdc7330edd 0x1d1a052c0c7014a 0x31e3bf877b0d7a 0xfe42298be91041)))) (q (q (q (w 0x1a6c67d830e832b 0x143c54286fd0d46 0x47c2a885a3157e 0xb740a28ae88477) (w 0x90e56d80c6847b 0x1eb649d81351355 0x1f166698d771af1 0x1d7a3e3c3831b15)) (q (w 0xc3418886f90d12 0x1dfa188c387079a 0x268a3bec77d0dde 0x288a3bfc933026a) (w 0x56a3e5c9e707da 0x29323ecc2dd05c2 0xa04105480f8bae 0xc452e4281805e))) (q (q (w 0x20d60298c929063 0x1b123a4c68f0e91 0xf8421a46c58d16 0x10ce1f08432886b) (w 0x103a1f2c3e50c45 0xf7c205440f87be 0x10361ef840c8817 0x1aa2311c5431541)) (q (w 0x1c1c61846a98d12 0x21fe38d8a4890a7 0x2fb23c2c7010f09 0xd7c07748878e0e) (w 0x1e762a0879c81df 0x1a62446c1170ecd 0x1a0434b46998d02 0x27363798aa28d2f)))))) (q (q (q (q (q (w 0xfea16dc1e305b5 0xf5c1fc43fb87ae 0x108e1ec842287f3 0x1aca210c3d90841) (w 0xf5c1fb46b38d06 0x1ac634186b087ef 0x7e2310c6850c41 0x1c6c65341f983be)) (q (w 0x29663898d8c948f 0x301a1c7c38f1985 0x16346954a5d8e4a 0x29e62318a7894ef) (w 0x357a540c58b1909 0x174469e4a938e46 0x2a863908d468ba3 0x33da329c7210ca5))) (q (q (w 0x1c2465f4aa38d06 0x2b6e3868d72957f 0x1f4258ec70d1ae9 0x1e3c00147d183be) (w 0x1e1e3c380028f1f 0x92001c78d0005 0x1e8c02340258f2a 0x37e3d880de808f)) (q (w 0x95a3c6c7e104ad 0x1f9c12b47958fc6 0xb6e3f782da84af 0xd423d1c80d06a1) (w 0x20e422943519022 0x1f8641d84528f63 0x114a3f1c83f08a5 0x210c24e44539082)))) (q (q (q (w 0x1f9e42f8562893b 0x158a3f7c8610ac5 0x21d4310456390ca 0x204643c8620901b) (w 0x1b8a310c8770c41 0x22a43714839914e 0x20fe45786e29077 0x1b8a420c8ad0dc5)) (q (w 0x232406f46e39156 0x1e8e46487a281bf 0x1fba3f3c8c90fcd 0x22f441c47ef917a) (w 0x1276451849c9073 0x1f2241dc8b31075 0x21c42b147c990e2 0x1f0640e87c08ac7))) (q (q (w 0x11a3d7c81d0f5d 0x22d43c64047903a 0x1ec645a87b08f1b 0x1e523c3c8b70f0d) (w 0x22dc3f04795916e 0x1ed645887b48fc3 0x20823e9c8b10fa5 0x22c4414481d9162)) (q (w 0x2036458880c9043 0x95a001c89d0005 0x219c3e74257913a 0x208e43388228f9f) (w 0x1f8a3c7c8670f1d 0x206c3d447e390ce 0x205e40d88168f53 0x42405c81b1015))))) (q (q (q (q (w 0x1174008481b9392 0xf8e1f1801088bb 0x421efc3df0021 0xf540084829928a) (w 0xf861f0801087ab 0x4222bc4570021 0x2584008446388c6 0x217e4e080109087)) (q (w 0x42430c9b10021 0x27440084865936a 0x21c64ea801090cf 0x4243ac9b90021) (w 0x27140084877932e 0x22764de801090f3 0x42451c97d0021 0x241400848a791c6))) (q (q (w 0x3e00784668023 0x119a004c00908cd 0x1c1c623400d801a 0x20460f2881088cf) (w 0x2032310c1e50c41 0x1c341c7480d83ca 0x22a652e8334871f 0x215a455c45914f1)) (q (w 0xdc44274857878e 0x22b63938cfe909f 0xbda457c1ef0c61 0x82a458c1ef169a) (w 0x22ce187827f0056 0x22c65ab8a5b1161 0x24006800f16b1 0x4fc5ac48b59466)))) (q (q (q (w 0x201c19348b78292 0x340a464c8d3117b 0x4041b88c6706b2 0xd662c8841709c2) (w 0x2d2a471c3bb1695 0x1b9c37683030292 0x43408e88428607 0x9b423a8b2c920b)) (q (w 0x2516316862f0d02 0x25864bf84171311 0x148c27484190f15 0xfb44f4497d8a3e) (w 0x7fc1874997944a 0x26d627883de9363 0x37e16a817301bd 0x26e61688c9f150d))) (q (q (w 0x26f60a4813f1085 0x228a4e0ca7f14a1 0x32ba4e2c149027e 0xed41e849c984f2) (w 0x35ea42bcd3510ae 0xf4c1e682bb0586 0x27561d683d093a3 0x33252ec8570799)) (q (w 0xc2a53cc29d0552 0x33c416f8b2b8066 0xe3c14e8265169b 0x2d9e18883d3079a) (w 0x6925bcc81f07ed 0x2f6a140c3090502 0x28fa5d3c4e509c6 0x30e42234bdb94d2)))))))) (q (q (q (q (q (q (q (w 0xc240f3862e97d3 0x142427f80f50dba 0x301e5758a5b17db 0x1d8c3b0827d169d) (w 0x1c1429f872e969f 0x86c5ee453f8e32 0x1cfc3bd4c39842a 0xe1c3868b66988f)) (q (w 0xcc141820a96cf 0x1d8437c830b061a 0x2d341864c858ec6 0xaec1324b4d85be) (w 0xe844954c938586 0x2e162df8b84993f 0x1dda653c2191091 0x912657c6ab0b76))) (q (q (w 0x2fca65fc1e103be 0x2fce3a085ef09e6 0x330e27a815101e5 0x23ca666c57508a5) (w 0x1832669ca331926 0xebc19c4cd795aa 0x26b41db892299cb 0xebc1d8893c99e3)) (q (w 0x295c2814cf199e2 0x21ac4348aeb1522 0x17b445a4cf78c1a 0x342610c864c99ff) (w 0x297a68ec4870ec1 0x166c45a4d25884a 0x1cfc5828761090e 0x34f62d68b029a57)))) (q (q (q (w 0x22d269fc1250a21 0xca26a3c5f30bde 0x344384d4f842e 0x1a726a8ca3b0012) (w 0xedc1e7406d80da 0x357e04a80cc9aab 0x6ea6b1c39b0ee1 0xdd26b4c8d3062e)) (q (w 0x95c40c43759026 0x14421d2c347074a 0xc4206481981ea 0x1a1c3a94485890a) (w 0x35ce2f985309adb 0xdac6bac7370ead 0x2a9e3898aa69aef 0x2d626bdc5af1169))) (q (q (w 0x13fa0a8c15102aa 0x2c126c3c3db07ae 0x224c34c4d898d46 0x1fb26c5c6810f62) (w 0x21126c6c2b70f1a 0x1a62260c4c10f62 0x1e44412484584da 0x20961eb802107ee)) (q (w 0x19326c8c6850c59 0xa441924d9b8dbe 0x35b63408d6c9b3f 0x36860f081df0491) (w 0x21226d2c0430c99 0x2d4a149c293051e 0x36926d3c70d070e 0xe541924da58082))))) (q (q (q (q (w 0x36ae30f862a9b53 0x36b634386830ed9 0x36926d7c6b50ef9 0x1a443ae4db18c3e) (w 0x36463408d909b67 0x36d634a826b0ea9 0xf7a6dbc4b70889 0x2fac6da4db9806e)) (q (w 0x1a8c1054beb8d2a 0x36ee00f82489b6b 0x24007800d10bd 0x13b429e8af89b7b) (w 0x36fe3938a4895f3 0x11ae235846f17f5 0x1ac25fdc2cd11bd 0xb3447b4dc19136))) (q (q (w 0x1a04342862a9b87 0x144c24085b69b8b 0x37265a682649b8f 0x372e05884cb01a5) (w 0x132c35b842d0965 0xf826e6c5f30162 0xb141e74dcf801e 0x374e1db80c71ba3)) (q (w 0x22563f188950d2d 0x21d26eac8a10d61 0x28140078009001a 0x37665e784469baf) (w 0xb84089827f1739 0x14d25cecaa70e26 0x376e393842b02b2 0x22d426783fd08a1)))) (q (q (q (w 0x14bc29a85ed0096 0x10ac276871f1a4a 0x377e27184fe9bbb 0x22d26e4c37f1b91) (w 0x14c22cfc5b30b3e 0x31a0a8c1511a8e 0xeac5b845b38756 0x9225b8c2c5057a)) (q (w 0x187c10c862f1176 0x329c24b864c9177 0x2e326f0c2190c3e 0x133c45a4de3873e) (w 0x120420644c5898a 0x44c267c5110a26 0x1d0c3af4de5800e 0x335e66b8a4c9bcf))) (q (q (w 0x17346f4c733182d 0x1204004840c9bd7 0x22426f6c5110a26 0x37c61928def900e) (w 0x16fe2e485bf0fc5 0x35423d0c7a10fa9 0x2ba26a8ca3b001e 0xaac6224df382ae)) (q (w 0x35c66b78d711972 0x37d616282bd04c9 0x1a2c34787771475 0x37e637c830e9bef) (w 0x18226fdc4110a71 0xd943cb4dd99bb2 0x35c44724dfd980e 0x239a6ffc9e31252)))))) (q (q (q (q (q (w 0x239e4fa892b1ae2 0x373a700c2cd07a5 0x6726e7c4250856 0x1a341f24e0382fa) (w 0x1834576850287cb 0x2cae595830c8d1b 0x114268ecd1d1609 0xd9469c4e058096)) (q (w 0x381e27a83e29a73 0x38263068ad50ed9 0x2a22705c7330ed9 0x34a350c6a10b5a) (w 0xc2a15fc2bf015e 0x1bcc3af8b2b1b6a 0x12543084a898dde 0x18aa6dac4b7087a))) (q (q (w 0x26ca706c3eb0d26 0x120c2064e0f9b0e 0x1a4c1f98a549c23 0xca252aca6b15d6) (w 0x123c3244e13843e 0x2264359448f8926 0xf5c21e89ae8d67 0x11ec45a4e1587b2)) (q (w 0x386611083369c2f 0x10ca70dc5ed0a5d 0x622328c6510952 0x152c3974e1d81d2) (w 0x210a710c7191c3f 0x388e09e81431a0a 0xfb4712c66b12d5 0x294442a8aeb09fe)))) (q (q (q (w 0x171c48f4e2789c2 0x1e3444986969c53 0x35401380a29c57 0x130c30d4e2d81a6) (w 0x2fa717c5e90987 0x10d2718c4af00a2 0x1c142894e33894e 0x5b442581269c6b)) (q (w 0x365c1324e3782de 0xe1c1e9829d071e 0x5ba6cbc70912e2 0x338271cc0790236) (w 0xc42670c3ab0706 0x19d44b943118e1a 0x38f602688429c77 0x2bea71fc5bb0a39))) (q (q (w 0x390e2ad8e418e36 0x3916384869b0eb9 0x391e093800b0101 0x39266b3816902da) (w 0x1c8452e4e4b8252 0x13c4824a5d8762 0x13b40b4816d0a6a 0x35e2726c727029a)) (q (w 0x393e4b88cab9956 0xe1c5b38d970799 0x2c647124d9792e2 0x340c423831d1702) (w 0x1c5c4b3896d1516 0x156c3808afb165e 0x365c4ad810112e6 0x258c2b985ab11fa))))) (q (q (q (q (w 0x365e727895d1c76 0x156c55786cf0c39 0x2aba6cbcd9712e6 0x168c30e89730d9e) (w 0x18146cb896515a2 0x2abe459816e8d9f 0x256c4b28b170e26 0x2f863928be09b2f)) (q (w 0x259a728c573152d 0x42466f88fd1952 0x2414421865512ca 0xcec02682a30462) (w 0x34a266fc9bd0672 0x141a694c6d70dba 0x1b644418e5396ea 0x34a669487590c56))) (q (q (w 0x2dc272ac14d02d1 0x2dc272bc71d0d6a 0x25ca72cc9710d9a 0x396672c8e5b8e2a) (w 0x178c29786510eed 0x3840938e37000a 0x5bc0b686e70dd6 0x156c5c78715199e)) (q (w 0xed46228ce912e6 0x2d141e883d30762 0x38de71d89711cb2 0x176647e85d912cd) (w 0x25c41e28ce9028e 0x259a72ec12906a6 0x454421814b1796 0x39741d9825f123e)))) (q (q (q (w 0x25d471d896312ba 0xf4471b89770d9e 0x5b407080f507a6 0x346c2ec4e5d82de) (w 0x25b43838e5d029a 0x1cbc4b280f50252 0x333c0b7816d0cc2 0x38ec4b189710ab6)) (q (w 0xf122ecc6cf12ea 0x241408c814304be 0x23f272fc353023e 0x340c72e8591070a) (w 0x25b44b38e5f12ca 0x1c6c38c80f50252 0x17640b7816d0cc2 0xf441e989730ab6))) (q (q (w 0x1b3c4ba8e3b12c6 0x87c5ee45d99c6e 0xcb427281f5043a 0x2b74400883b16e6) (w 0x11a4565880195fa 0x241d082d111fa 0x247c4ad8013022a 0x17844ae87071086)) (q (w 0x534597814b028e 0x15cc2b28d0312ce 0x187430f83ed0b76 0x1b4c4b6896b0c36) (w 0x257c49f86610cd6 0xb3446d873312de 0x3d44b88df5068a 0x258c4b9812901c2))))))) (q (q (q (q (q (w 0x25dc36789751c76 0x5b40b785d91c6e 0x38340fa8aa296e7 0x2b74696864905fa) (w 0x1d6272ec61f1116 0x397445f8acb0d26 0x187420b85730ba2 0x19ac369896d12d6)) (q (w 0xe842eb89730cc2 0x259c1b881d505a2 0x52c47e895d123e 0x241408c89bd0286) (w 0x2dcc4b28b17023a 0x5bc0b680f50252 0x258c4b7895f127e 0x38dc4bb87331c76))) (q (q (w 0xb3446d86cf12ea 0x25c42ec8df5068a 0x2dce2ad89728bb3 0x1bb439745d98bb2) (w 0x1d6271bc71b148e 0x111c31484b51722 0x2b6462488c305fa 0x211c4268b750f3e)) (q (w 0x38941f6850510a2 0xd9471b895d05a2 0x2e462708733079a 0xd941c48cef11f9) (w 0x2e445588d4509c2 0x2e464b1805d12e2 0xf342ef8357030d 0x12468b81d30396)))) (q (q (q (w 0x42c39780810de6 0x256c38381171ae2 0x359c07a89731722 0x25d471d897102d2) (w 0x2e465b985d90d9e 0x1c1c71186f30e5d 0x20e430f8e2499df 0x345e20b852110aa)) (q (w 0x345c711c66112d9 0x1ccc677895b05a2 0x38ec4b186cf12ea 0x25740948b7309c2) (w 0x2dce4b98b91028a 0x110c07d84190f0d 0x21645758c490a0a 0x359c0948a5110aa))) (q (q (w 0x5a25c8c4e10026 0xfb45c889bd19be 0x256c376870312d6 0x1c6c62988090e5e) (w 0x257c49f895d0686 0x156c2eb873300ba 0x17645b9891f12e6 0x38ec4b186cf12ea)) (q (w 0x25d45b9891f1796 0x13c21948098d9e 0x14cc29a85e116e7 0x2b2c1a288009723) (w 0x364c42d81011bea 0x15cc2d4848711fa 0x25c423484d10c3a 0x1da44b7895f127e))))) (q (q (q (w 0x25b430f82d10e66 0x336c00448018742 0x200448f485b8866 0x236c668814710b6) (w 0x504421801300e6 0x25c45c881290096 0x258c4b583ed0a8e 0x151c0a38afe9003)) (q (w 0x22b4400895c90b7 0x1b3c4ba8e3b0cc2 0x1bac38c85470bb2 0x1c1c4ad87030dda) (w 0x20064048967165e 0x16424f86610865 0x151c297861b0a66 0x2bfe59786eb0e32))) (q (q (w 0x38ec57f85bb1001 0x38f2400c80912ce 0x359c19c833505ca 0x20044b94809829a) (w 0x3400480809003 0x2e3a66dc4dd09a2 0x25cc66fc55b0e06 0x2a72677c80112ee)) (q (w 0x257420b891f19fa 0x3964550896d168a 0x156c5c786e70cc2 0x33bc4b583ed12e6) (w 0x176402e8e3b12c6 0x54ec80112ee 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(18,124521868339641412000743429),(35,130868802688602808906743815),(54,7674750854955969683591),(82,15099961385),(99,1148553159809417388),(111,1022563257384520706310814203923),(119,100067639189659),(156,14462490564662384541702),(168,74961370777932934717628548),(199,123709554417757),(202,2150183033198643116711202311913476),(205,1720444885033402430),(215,1116992766971650089),(245,309521885785527021147976441885),(252,10773348923201055662084),(257,12101424440460393652241),(258,70730609916529711984787621),(283,1116992775226073129),(285,9335151503315465314472),(286,140200014946463),(287,9076838540037124833391),(289,77078097852481246065950879),(299,14794766160564486242338),(303,1135011022027219100),(315,8302021240249378193558),(319,1098977826827509908),(320,68916889132202542184505492),(329,1612345298225864751),(351,936844940431990924),(365,14905230450026009223186),(371,25692699261640218597556232),(385,1148552607906062504),(387,74959230559260179042050103),(388,103366241058964),(392,16980025492),(395,3547423),(408,12282355862),(410,104465886920854),(414,2892073),(424,129359563983575473029791770),(428,2535556242401824443232662807896093),(441,140203437449388),(442,14314948152665208881180),(447,1139539361270243502),(448,1139539361270186141),(455,139100369068205),(456,13134536697924198768681),(466,311992928758700115104102629406),(469,140203437580460),(477,1148546560659218604),(490,80273342496835),(495,108311694327940),(496,109411205955716),(497,116008275722372),(498,15436906723),(507,11953868503918762827780),(508,11953940561512800755716),(509,11953940565911115702276),(517,954875284611965060),(518,1026932878649892996),(519,1026937276964839556),(528,12027736546106405347334),(529,12027736550504854511622),(532,118759538024596),(537,1035941177416278150),(538,1035945575865442438),(553,15053020595190753755202),(555,112709740839044),(558,113809252466820),(561,120406322233476),(563,1121499673590669445),(565,15385039471619370262605),(578,125357748953229),(581,4686035992510107918365),(583,1612345298024800335),(590,128452427041132916653998094),(608,262470492148165809933201719312),(609,1013431976446255305),(610,136354073288905),(615,604183655912936430039030988932),(635,9224371956933029240979),(636,1053947328447520933),(640,1013428677844271263),(647,990910679573102740),(651,9261364524272049627284),(662,255041945254959779763485720598),(664,999917878962077846),(667,1544778657552711688),(671,16711868629),(689,129661795582611912733114394),(719,1139547059999326365),(729,1148553160614985900),(735,122408425186410819356295234),(744,2474681780119004701627357191184404),(745,841868142126996347231526092820),(748,1013402284262367272),(784,1819510331262394434),(785,1013428127551529110),(808,131405062922374),(809,1148555359436595378),(838,29319919527918515347783700),(843,1639370194458083372),(844,1639378441399271468),(846,7674638255618496987271),(848,140204712829133),(852,1135037413527748780),(856,1648378493358686254),(857,1765480330611507246),(866,1144045712428351662),(871,1139534412057616424),(881,1909593318791725106),(931,140204578291884),(932,1144052860663316666),(945,139104060407996),(947,1098977826827378836),(958,140203706269886),(959,8486322015906839584791),(961,14351864145614343290884),(962,1121531005711491109),(963,14499438098204019703812),(964,38388007008281438160666684),(965,14647012050793696116740),(966,14352044302795457003554),(967,14942159955973048942596),(968,15089733908562725355524),(969,7748447747163028619411),(970,14499618255385133416482),(971,15385147558010427047996),(972,11400650838089163833364),(973,255044061059611542803102113814),(974,118211795779765),(975,3547445),(976,10957645233750387605542),(977,124826092160020613624643610),(978,1906761925468508367274303178326035),(980,3350799),(981,2941225),(982,9297978755151536250903),(983,3547409),(984,14352044320389790793794),(986,3252501),(987,81919253839900),(990,3468402264857574031380),(991,3514653),(992,3547421),(993,16644874342),(994,15704973493),(995,1482925),(996,3514655),(997,9298185943824139460677),(999,3318049),(1000,231981141728482844655400983932343267865469223761395716),(1001,3252517),(1004,7896021713497137275014),(1005,3481897),(1007,3547433),(1008,14499618272979467206722),(1009,14942340130748496445506),(1010,604183958144391333695049842836),(1011,124826092304153396034289690),(1012,74357424264358147099336872),(1013,15089914065743839068194),(1015,126035018123768025208995866),(1017,2531625),(1018,14020088513048594579485),(1021,1026930671908069381),(1022,1031423832416747653),(1024,8301791507731389554728),(1027,3547447),(1028,609131789255622021466700193832),(1029,3350841),(1030,1787985133870800962),(1031,14093884498192089202719),(1032,1837524729771876418),(1035,3350845),(1036,9003002018649834405909),(1037,129202415255684),(1038,3252549),(1040,3252551),(1041,3318085),(1042,207996898847158477818943389702),(1044,80273342496803),(1048,108313439240333),(1049,1540159),(1050,113260906021007),(1052,1878068121400131634),(1053,1896082519909613618),(1054,1107986125795221654),(1055,1945622115810689074),(1056,1927607717301207090),(1057,756685010740740136),(1058,1639378441399271473),(1060,1612349146651205670),(1061,963870386419851397),(1063,309515538334606165947242061853),(1065,1121499673590669476),(1067,1148557009711087805),(1069,1108009217821393055),(1071,1026900988382969956),(1072,900800198816596040),(1073,628948497969858156137304793108),(1074,954843394345042004),(1075,1134987379439861884),(1079,3514721),(1080,1143994578694602878),(1082,963850593599782998),(1083,819735405523927094),(1084,1035908187637710950),(1086,999899734335545494),(1087,1121500773102297238),(1088,73752444949314401467441285),(1091,1121496924677243028),(1093,3449191),(1094,134152566751389),(1098,269902968788186869195566759980),(1102,1008886589873487968),(1105,810728206269186100),(1106,118760745967749),(1107,657604719426961424),(1108,8634116662475879710870),(1109,9335043413626075128008),(1110,69521204589670400959856808),(1111,13134568224770857803817),(1112,126034243243405744561102889),(1113,73752887527039391577047177),(1114,136354073264332),(1115,136351724003460),(1117,255046175978743031858834210824),(1118,15975159621799385645078),(1123,9002984002601855647877),(1124,14130485214428430483478),(1137,9408893420521936748694),(1139,954862632442249232),(1154,959359089606967336),(1171,711649014467035166),(1186,484578873986762150476164635482004518109218),(1200,8486403092793753395252),(1214,8052963392049551181626759792738308),(1227,9371972920119111884869),(1240,9002826357370692731013),(1242,959382732328190084),(1244,215420307399721715249061290004),(1246,824251100920053800),(1248,314465182945363842492390629398),(1250,824257697989820468),(1252,1148555909729329329),(1254,135802303979668),(1256,128655478415505),(1258,12282364079),(1313,12618036868861838114889),(1314,12618036870511105556559),(1315,1121500773102272671),(1316,1107989974220185750),(1317,846776247090651269),(1318,1720444885033271358),(1319,14093884498192558907423),(1320,1540282755446382614),(1321,779213455781740692),(1322,15385147562958699274317),(1323,1720444882952806462),(1324,972894631594852533),(1325,3416421),(1326,140204713001143),(1327,9408812373322977894598),(1328,3383639),(1329,135804183289989),(1330,31133308234815862963617800),(1331,3383607),(1332,14093884498192760234015),(1333,3416445),(1334,3121505),(1335,37783433354953239219109968),(1336,37783433354953239219109920),(1337,37783433323428041827393568),(1338,140203706269907),(1339,309521885785468468857410125844),(1340,860283745827127432),(1341,66498963570875804693971084),(1342,945879886450947030959788580886),(1343,103670074928321627548999702),(1344,37783433305411991298629661),(1345,1540282755446104086),(1346,9335115471769868869780),(1347,93694961032856553415680031),(1348,76473671881201373840580776),(1349,1531274456680013844),(1350,1148536666665402527),(1351,140204176162999),(1352,3383679),(1353,8523368657784919220402),(1354,4686035996358868451388),(1355,38388006873161902319960095),(1356,1148555360443285679),(1357,12617964804669589348383),(1358,8301791485741156999208),(1359,4685864854622810071071),(1361,2576140873485644109582156943425570),(1362,73752444949314405024301189),(1363,7969952822025367494789),(1364,1067452076055625780),(1365,16443154556),(1366,1139546511787262172),(1367,73752887684667028473708692),(1368,128655679651999),(1369,14094442945646938538046),(1370,1612349146651205702),(1371,136903760969800),(1372,14563311688),(1373,14563409992),(1374,1148557009576755388),(1375,1148557008905740469),(1376,136901412290614),(1377,2810197),(1378,75264635345086908319383676),(1379,139654687866952),(1380,1121530462130389064),(1381,314292731255246468189317730161955249549109068986220561),(1382,274854729019115366590001463342),(1383,1148505326489878670),(1384,977373484559269928),(1385,2892119),(1386,3137889),(1387,1544781406935744532),(1388,1860053722890649650),(1389,102768029566521018336034884),(1390,3449141),(1391,1148555360443547807),(1392,2941271),(1393,2548021),(1394,1148518521434792086),(1395,1603336998251692068),(1396,1148518522240098454),(1397,3416405),(1398,2892117),(1399,12654903335411828523040),(1400,29319919527919614859722784),(1401,9371765743541136334889),(1402,15827743316089871400992),(1403,968378385771675798),(1404,9076838533990817800342),(1405,139104933036248),(1406,3449173),(1407,1121520017173307592),(1408,1720444884026638419),(1409,73752592536779443454714057),(1410,1148557009576886460),(1411,990910679573217461),(1412,1053944579265773737),(1413,119309091799092),(1414,8117540287063462060180),(1415,1540265),(1416,38386973855493776128655380),(1417,123709823844553),(1418,136905774579798),(1419,756686656652083240),(1420,13208332683068834390054),(1421,136905640345652),(1422,107603732844979539262873668),(1423,136349441753140),(1424,139103590645948),(1425,1139544861982556339),(1426,16980549716),(1427,1134989028035821620),(1428,140200014946454),(1429,1098981675319574661),(1430,2150158270771006118241827568320546),(1431,136905574064343),(1432,1098997069756678216),(1433,9076622340864785694855),(1434,136905573990583),(1435,134703596765236),(1436,12752224425),(1437,968384434159108228),(1438,846776247359185044),(1439,1107986125593690175),(1440,1139548161054572725),(1441,139104999932085),(1442,17114202271),(1443,9076901584935490994326),(1444,9003002018649968648340),(1445,1148522370866495638),(1446,9003038032051945513128),(1447,76473561155696537263022254),(1448,9335025395928627650708),(1449,1098981675453816980),(1450,1053947328648847525),(1451,3416373),(1452,136349240836228),(1453,1139548159443886268),(1454,139101979771037),(1455,2793781),(1456,12580931688989460824084),(1457,210474592166826171374978236436),(1458,14563328072),(1459,1139539363887489192),(1460,2924885),(1461,30528992889958886600376340),(1462,29319845709414273399390228),(1463,855784546259771542),(1464,1148553160883519665),(1465,1035941177416278153),(1466,3514709),(1467,139102986403949),(1468,14315051745353585434628),(1469,1067481767030956206),(1470,1067481767366500511),(1471,8302007728899599098006),(1472,3383655),(1473,2941285),(1474,1720444883154198590),(1475,116010759012502),(1476,1607841698397339686),(1477,7010478902823754031246),(1478,14905446625006743552034),(1479,140204444647640),(1480,4990042282926429514369593045598345),(1481,1148541614534819999),(1482,1556649),(1483,1148553161353183422),(1484,115465033918152339079282710),(1485,15237582613719651172374),(1486,65289853518031810517598355),(1487,118759403790472),(1488,118207634505758),(1489,703187724824897537175839735820),(1490,792725353370058887),(1491,2150145892881844370974053398265860),(1492,16979984541),(1493,3121461),(1494,3121509),(1495,1391681012522254396),(1496,14020088513049399885853),(1497,7969952819276588228756),(1498,106389051217826614903808017),(1499,118760745910417),(1500,1711489362825265212),(1501,3121463),(1502,1860056473481756734),(1503,12617900199),(1504,118757323243541),(1505,118757793005701),(1506,309521885637763895933809229853),(1507,11363568181163262910484),(1508,3449175),(1509,4686035992510107934751),(1510,3449161),(1511,2892105),(1512,29319919473868721944264712),(1513,1148557009711120606),(1514,3137847),(1515,314473645684251975838515740710),(1516,3137895),(1517,115461787836147964211290143),(1518,2150098843603384418178676142686212),(1519,1878069772278267964),(1520,1040432131183132807),(1521,1589839396126556220),(1522,37783433305410893599178784),(1523,11363464596172743024676),(1524,29319845686892426971840520),(1525,114861087508175734845055012),(1526,881516073602648977986883854404),(1527,12618144956902162448454),(1528,1535771458297954312),(1529,1139531116677685405),(1530,11437260579666835972134),(1531,1589840495638200382),(1532,9924825742699498405954),(1533,100067436838928),(1534,1724931989905834064),(1535,38388006895682650443800607),(1536,3514711),(1537,75566940623001154357469331),(1538,89464237146016167670128678),(1539,126037453485803870320500804),(1540,12544222866021097578525),(1541,1711437685778513980),(1542,314474552489270129104798400543),(1543,15704973469),(1544,1535780805556273184),(1545,12752126013),(1546,1540282755446382662),(1547,37783433305411993916112928),(1548,38386973855493775927328800),(1549,1400671166997774358),(1550,12654718666383810674710),(1551,3514697),(1552,128654672912541),(1553,1053937981659013277),(1554,12544240884268099321929),(1555,3121493),(1556,128654673019039),(1557,8412616116498780954676),(1558,8412616117598292582454),(1559,14020088513049064480837),(1560,1098981675453816996),(1561,9076653868811560345735),(1562,8117414171977157157004),(1563,9003042535651304448173),(1564,17614360195764927671581866039235985412),(1565,4612068855185597153309),(1566,14610298719827390726178),(1567,37783433282889047305846804),(1568,37783433354950489835978772),(1569,14610298737421724516418),(1570,128655545508014),(1571,1148557009710989502),(1572,3481929),(1573,8117414155483744444549),(1574,1720444882952634419),(1575,9187582030679942570025),(1576,215426352397754669868924583958),(1577,136903694672053),(1578,1148557009711120574),(1579,12618144956902162473030),(1580,11437233557519181594646),(1581,136904298651829),(1582,38388006873161902185701407),(1583,89464237146016167200342024),(1584,9076770979996205047831),(1585,8117414156583860076691),(1586,7674638263315883761806),(1587,12544348966810663952413),(1588,29319919505397767626555414),(1589,1107989974219931699),(1590,9371909852130196578344),(1591,63475173286816934754680979),(1592,64383048328718116948459667),(1593,38386973832974677473402909),(1594,936828446616682629),(1595,8412535051706494820393),(1596,2548009),(1597,76473561074627897155887252),(1598,8117553784115361456276),(1599,14496743445),(1600,12102036972341719277638),(1601,1531305793096949842),(1602,76473561128674939498832040),(1603,9076798002144061595798),(1604,9076897086833086128283),(1605,314474552489270129104999727135),(1606,12986944728738600427593),(1607,1544788004811014224),(1608,10067542025),(1609,128655344148625),(1610,118760746066068),(1611,136902687924372),(1612,1855527031841275972),(1613,16644890724),(1614,309521885637935054160797081617),(1615,7822131125818600448055),(1616,990910679572709445),(1617,9002984003701568995476),(1618,255046176679849925894545375254),(1619,13208364209366676987945),(1620,4612235505416387600413),(1621,16980459703),(1622,1148553160883159219),(1623,1148555360442638431),(1624,9076838540034976899143),(1625,12617883813),(1626,76473560962024161032970408),(1627,945894393560854486646461612094),(1628,128655612616849),(1629,12544348967910376710164),(1630,9335174023512826806453),(1631,1333096279248805923),(1632,140203437555857),(1633,7932901679850289528979),(1634,12655029431252921384989),(1635,12544348966810663755796),(1636,17613853160286055090968586459025743899),(1637,8302003217603390636168),(1638,1010191112170177323790292844610),(1639,136905708282069),(1640,123709555400911),(1641,136351925542928),(1642,136904298913973),(1643,38388006895683750760792096),(1644,15975096563157124284424),(1645,579423948506633073266473107593),(1646,9076811514592278274246),(1647,140204444524769),(1648,1148546560659202196),(1649,1144050651170005023),(1650,1107986125593763990),(1651,103915996954748),(1652,128655545450653),(1653,9408965512753745215647),(1654,9003074083391569952837),(1656,105011816611870),(1657,2941269),(1658,1107994922022486151),(1659,314466089898014508338383159316),(1660,1612345297018077222),(1661,1026929028479910053),(1662,1544774809060671496),(1663,9408956492909435797708),(1664,74357424381451737410896022),(1665,31133234447846165530722324),(1666,1098997068482363525),(1667,14093884498192089145375),(1668,13208332681418425950249),(1669,128150822743997068924469279),(1670,2576138397605860767789380566040598),(1671,1556655),(1672,9408965512754349072556),(1673,25942836127355921462632720756362311845709443399697),(1674,123709958062287),(1676,140204511772862),(1677,128655142813853),(1678,9408979025752925774012),(1679,1013430876934611145),(1680,1139534415280054473),(1681,16712032328),(1682,9408812373322977894601),(1683,12581242475300793319484),(1684,7707625167042179892444456842395668),(1685,77078356169960769222983868),(1686,3449189),(1687,9372081014208897974367),(1688,136901277843508),(1689,1535786853340037188),(1690,139103925936302),(1691,1932088225506574344),(1692,1139548161053663293),(1693,136901412061238),(1694,76473561074627897156280521),(1695,73752592536779443454517381),(1696,8302039248048467902494),(1697,1013428677374484637),(1698,15705014431),(1699,1117015317564457119),(1700,3481959),(1701,1013431976647655581),(1702,1013430327178879133),(1703,93693817303195486557224967),(1704,1144034165945630846),(1705,3189150858733221330172583010611119795462086660),(1706,140200350449823),(1707,128150748948012475185659933),(1708,1544785255427883076),(1709,11400502215452968648724),(1710,609136322764451669308622651542),(1711,6494033123002691993736),(1712,1107986125592780823),(1713,14093884496543291498527),(1714,3481957),(1715,14496743557),(1716,115758115495227372037423126),(1717,12752117927),(1718,208915598762076),(1719,128655478218897),(1720,128655008456849),(1721,7969961827575153287318),(1722,1711436584052031547),(1723,1711436584052023325),(1724,15705014455),(1725,9150580475938649784477),(1726,75564874335441879278280861),(1727,140200014921894),(1728,1603389776018030628),(1729,103366240837765),(1730,8117414171977157157012),(1731,186923151433795),(1732,1148557009576493229),(1733,37480722203628425615786028),(1734,32038674262801896899362832),(1735,1139548161054646460),(1736,195720251220004),(1737,15839396015),(1738,102767845067537494347259986),(1739,68916741513206803770802216),(1740,855771350442295391),(1741,1612345296145506342),(1742,9408911461310067622054),(1743,93693817303195487094300710),(1744,1333096278778994696),(1745,17114677436),(1746,1612345298024325127),(1747,139100503318676),(1748,11437841544018766741542),(1749,1603340847884836932),(1750,210015244607582),(1751,140203236507838),(1752,1612345298225651719),(1753,1139548161054572653),(1754,106397573627092320303743008),(1755,12101501004952929615880),(1756,108312969494662),(1757,89462576871487291250507781),(1758,8634103167071704154212),(1759,968378385771700374),(1760,1783486482179801134),(1761,139649856028688),(1762,195720251220036),(1763,41875631329832079799190747713813840020),(1764,626471412987502058207205228712),(1765,932341890560434316),(1766,1040449725315408017),(1767,70730204196258027646017668),(1768,12752224429),(1769,1148553159809400991),(1770,1837529677708247086),(1771,981902380337037398),(1772,29319919527915765965029384),(1773,7969961829224622252167),(1774,77078171558388901132968071),(1775,1531274456948449348),(1776,13208332683068297371689),(1777,1000293939048353528887267131426),(1778,604183655912936430039031259283),(1779,1139544861982556347),(1780,38388006895683750760775712),(1781,38388006895682649101434911),(1782,40546200519853740955700543665076764820),(1783,2941239),(1784,13245041498890372005926),(1785,1148536114761842847),(1786,15704998065),(1787,135255702618238),(1788,1130537659036631188),(1789,9076798001593969721415),(1790,126037194979185259254030404),(1791,900819436108496912),(1792,1540241),(1793,8080520668436440973452),(1794,65289669010057028514799751),(1795,118211661054084),(1796,38387896273767753061204000),(1797,1720444885033402462),(1798,13134644785966536564809),(1799,186931204554819),(1800,1067478469435760772),(1801,93695551301644764265496583),(1802,180333329383491),(1803,1117012568382750917),(1804,9076653868811560542377),(1805,77078097784923955066978502),(1806,981886983952621719),(1807,136905708437719),(1808,16712106199),(1809,136900472782888),(1810,136900472766504),(1811,5050735967575617177048481563738134),(1812,6198817630840223883304),(1813,269902968788123807803653849122),(1814,62871669684270893469147278),(1815,1013428677307343007),(1816,1004398385019674767),(1817,1035950524204638342),(1818,9187451443338951557268),(1820,118760746164357),(1821,13490257960),(1823,1540353673946349638),(1824,139104932790455),(1825,139104932864183),(1826,139105000005852),(1827,4300366066397728973297321344311428),(1828,534854177419232223888875372688),(1829,534854177419232223888875323415),(1830,7969961830872681611304),(1831,139100503212072),(1832,66797837569700770466988063),(1833,15827720793143261036564),(1834,118761685704852),(1835,140203437908145),(1837,140204309807144),(1838,2580817534919752809621244577482712218223326857437454286868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x259c2f18aff12e5 0x38ec4008977153a 0x2c5c3f28d969003 0x247a3f2c96512b6) (w 0x23f409e837118ba 0x12c2b985a51086 0x2a7638281690a22 0x11ec550c66b0819)) (q (w 0x1bc454e850b0c3a 0x25dc29f896714c6 0x333c38d895d0e2a 0x39740ba81ba953b) (w 0xdc446288bf062e 0x37d41a28e5c95ff 0x1a4434986d51596 0x7542e88aff0eb2))) (q (q (w 0x17a448f83a1026a 0x25ac30d85bb095a 0xdc446d866b098e 0x241400688fd00d6) (w 0x16542d085a501ea 0x2a7428685130ae6 0x1ccc20b87e505a2 0x259c4bb895d12da)) (q (w 0x1bcc38a871b0e2e 0x333c29f87050de2 0x20044b28ad112e6 0x258c36789750bb2) (w 0x24fc4b886051c76 0x7322e8c96f12be 0x64c30781710b76 0x258c46d81db097e)))) (q (q (q (w 0x5b4038804900d6 0x21bc534891f0286 0x22e446187c11522 0x162c3998757118a) (w 0xc7432645d986e2 0x2e0428e85230dba 0x12fc46d46cf94c2 0x1f9602e806b088a)) (q (w 0x5dc13884bb1545 0x64c0cc860b02ea 0x7cc3c8427183ae 0x15e40b984531992) (w 0x9c40dd849b0b12 0x23440de8cb70532 0xe840eb83171a92 0x247c42e88591802))) (q (q (w 0x5b409481430a46 0x20b443482fd0fca 0x105c36787bb0fe2 0x25a44b7895f127e) (w 0x7ce16880390ba2 0xf4c138c6d10ebd 0x258c0f983650937 0x1bbc38b896d0cea)) (q (w 0x14fc397896718da 0x2e3c4bb85d912ea 0x3d42e8896912e6 0x7ce08c88fd120a) (w 0x25b42c4c41717a1 0x1c940ed84bf18da 0x258c19d88db0e42 0x174038804d00d6))))) (q (q (q (q (w 0x39344de896702da 0x46447e8905023a 0x25b411f87728bb3 0x2f4443484171522) (w 0x25da11fc5c50c22 0x76c25f823f0762 0x258c19a88db072a 0x1c4026806b009e)) (q (w 0x5b437986fb00ba 0x39344de85d912ce 0x17444b481f312ba 0x46447e8905023a) (w 0x7cc382897283e7 0x1c14531872e83e7 0x113c2408aa0847f 0x210c2788e350a22))) (q (q (w 0x12c4b98705047e 0x7ce0f9816f02d2 0x147a11fca6d0c1d 0x2bc22ecc60d15a6) (w 0x1b24582460f882e 0x315435e8d350796 0x17343998a808d93 0x1eee5ef88ca8d9f)) (q (w 0x1f962c583711529 0xdc4400c6d9182d 0x18344358aeb18ce 0x20240b649058b06) (w 0x259a404c727029a 0x32ac4ba4a6d9c52 0xdc46058976953b 0x2dd447e8b4b1186)))) (q (q (q (w 0x210c281810901ca 0x359c19a804d01ea 0x259c270816d02d2 0x1cc0b748099012) (w 0x23f446d81151543 0x51448f81d703b2 0x2bc0e549bd937a 0x1c9448f88db0462)) (q (w 0x23f419c81d703b6 0x210c08480e301ca 0x5a46b38335009a 0x8c2568c9bd02da) (w 0xcdc3298149054e 0x2a3c37386ed0672 0x1762547c71b171e 0x5344b38c6d09c2))) (q (q (w 0x2a3c2c188090252 0x2bec4ba480995a2 0x25a44b9871b1012 0x20260f989650ba2) (w 0x160c60b82f319ed 0x4244214ad18e66 0x359c46d806b15a7 0x26f40ec816d02d2)) (q (w 0x25943678ad111fa 0x247c2e6839503e6 0x25dc2e88969075e 0x25d2404c8090762) (w 0x14d2404c8091c9e 0x2e5a4dec14d170e 0x31b438a8b8f076e 0x1b9c68c4ad18b76)))))) (q (q (q (q (q (w 0x2bfe38a8b8f076e 0x2a4428f831b0ee1 0xbcc2814b1794c2 0x2c5c45c88470eae) (w 0xbce27085830e66 0xe341e68b7d0ebd 0x19d44b14b7d9842 0x23f46398417172f)) (q (w 0x1bbc38b896d16fa 0xbcc4ba870115f6 0x25c45688aff12ee 0x25942e8896912e6) (w 0x20244ae896703e6 0x2ea4377827095a3 0x9c63808afb071a 0x25d42c18e27172d))) (q (q (w 0x2bac60488fd04e2 0x4d42e3851f10aa 0x259c2708ad1123e 0x7cc4b285d112d2) (w 0x9c6404895d12e6 0x368c1c48d1119d1 0x2b4a568c6e712e2 0x359c0b48535009e)) (q (w 0x1822569c14702da 0xb344b188db097e 0x1d5c1b283d30cea 0x232c4688a6b10de) (w 0x2b4c48f85cd14d2 0x160c56889770e66 0x1bac4b28afb12ea 0xcb2568c7190e5e)))) (q (q (q (w 0x6cc0da8b2d043a 0x201c16889051b6a 0x2bac435884d1892 0x1f040c9817702ea) (w 0x75c2c1850910a2 0x38340fa83710202 0x21343cf8d6505fa 0xfb430f850910a2)) (q (w 0x19d4330896312da 0xb444b7895f127e 0xdc44b281010b06 0xf420d9c70312d6) (w 0x38c72481cb0192 0x5b46b38169024e 0x112c2dd87e5072a 0x5b429a853312ee))) (q (q (w 0x6cc48f8147151a 0x1cbc3758ad111fa 0x1c6457d897505d2 0x20244ae897304e2) (w 0x3262e8896903e6 0x223452987110415 0xc2442182e101d2 0xe140b4804b1b06)) (q (w 0x256c0d9c117173e 0x129c21941b58192 0x210a138c53303e7 0x5bc09e814300e6) (w 0x50c0b6480982d2 0x210a568c06b120b 0x2b44404811b0216 0x1f1c1d583cc9013))))) (q (q (q (q (w 0x247c40488da95a7 0x5b2404c1d703b6 0x171c5284aff8296 0x33be09a8a5096fb) (w 0x29b2688c10b02d1 0x25d2536c13d0282 0x302e1b283871816 0x14c468bc04f02d9)) (q (w 0x258c270860e9a33 0x19d44b38c6d12da 0x20242c28e210cc2 0x183e4b28707171e) (w 0x2bec1c38cbd1511 0x23f430789729b2f 0x256c2e88969036a 0xe1c4ad41b58192))) (q (q (w 0x18f467d460f8192 0x1bf43af8a590506 0x183c18683090df2 0x256c0da8713023e) (w 0x18ec10542838192 0x52c0b5460f806e 0x5bc02588428c7b 0x1bf427881691a0a)) (q (w 0x82a67dc713023e 0xc3c13f86ff0c6a 0x5a4025816e8c6b 0x18d417088431b47) (w 0x16dc2b38713023e 0xa0c0d98a590902 0x6d467d8b070ba2 0x5ba31ac0c912b6)))) (q (q (q (w 0x33ec52c8635005a 0x3244ad81b5023e 0x305c36c85d88c6b 0x504536896719f7) (w 0x2024094804b1086 0x6cc47e816902de 0xc3c2b9803706ca 0x1bcc52c8b07061a)) (q (w 0x17444b486350de2 0x256c0da8713023e 0x32614189750192 0x105c5218caf0c91) (w 0x6d60a381688367 0xa0e3c1881f07f1 0xc3c1fcc27f0415 0x3242ae89728c6b))) (q (q (w 0x207e39d87709013 0xfb44b6865d12d5 0x2bac53084ff1486 0x160c304886b10d2) (w 0xb145a24a6d89c2 0x171c2d9891f195f 0x259c4b885bb18da 0xfb46ac8a429b6b)) (q (w 0x160c4b5896d1ab3 0x1b244ba866b0cc2 0x1c6c4b883b10606 0xe543f2430389c2) (w 0x346c1e8895b11fa 0x12fc46d82cd0f8a 0xc0c4bb897114da 0x259c4b28db5153a))))))) (q (q (q (q (q (q (w 0x25c42a5871b0aaa 0x324404896312e6 0xc32181c5d112d2 0x33e45214a9d8e26) (w 0x38de2a589729c53 0x396c6da4e3b8192 0x36d62e889691c76 0x25a46da8e3718d9)) (q (w 0x34a6dac0c90ba2 0x115425080070146 0x72c2b585f9030e 0xaec55880af03a6) (w 0x2c5c45c8c0a9c6f 0x15544b3896509c2 0xc0c4ae80c90a96 0xe1447e858b1b6a))) (q (q (w 0x25d439985d112d2 0x29b258bc973070e 0x259465c88db097e 0x25c42a5855512ce) (w 0x2c5c4bb83ab12e6 0x25c41c3838312ea 0x258c06485d112d2 0x389a58bcdb51012)) (q (w 0xb345a2891f026a 0x302e2c184bf11b6 0x29b2713c1350f79 0x215c4ba4c0b9816) (w 0x215e4b887151816 0x38dc46d84bf1769 0x4a409a886b123e 0x40460487bd15d6)))) (q (q (q (w 0xdf41c688fd0b0a 0xbcc4ba838b1a6a 0x2594270885712ee 0x25cc2a5855512ce) (w 0x25a44b88b1712b6 0x20244b180c90ba2 0x215e6da830312ba 0x259258bc1010f79)) (q (w 0x152c2aa896714da 0x12fc70088da94db 0x17444b48a6d176b 0x215c6da880912c6) (w 0x1dc2536c0c912e6 0x1d7c4bb873117fa 0x15cc132827d160a 0x302e4b88701169e))) (q (q (w 0x247c09a8c8f0a3d 0x2d3c2b98c0b0752 0xf341e98395053a 0x29b44ba8701176a) (w 0x15544b3896509c2 0x36d442b89730a96 0x25a44b8830312ba 0x20244b180c90ba2)) (q (w 0xea61e1877a8607 0xf0e08a807302c9 0x21fa404c4ed0a69 0x215e16e871b1866) (w 0x148a536c4b50da9 0x32b46bf4bb5882e 0x8c2605c22b0d86 0x16c455e4c3380ae))))) (q (q (q (q (w 0x2fdc3064c8f871a 0x32b636883ca97ef 0x19326dac27d0795 0x9fc3074e3795c2) (w 0x38ee1f68b6a8c1f 0x30c271ecc930791 0x20b422244f989f2 0x393e5ec876e9c9b)) (q (w 0x142272ccd330a09 0x139c2ec4e5b87da 0x397e26b861a9cbb 0x39860f081e30649) (w 0xf4c1e6835b16a9 0x143401a85109cc7 0x185a733c7051ccb 0x6ea734c5690ad6))) (q (q (w 0x173446983170742 0x19d43284e6b94d2 0x25ea736c7190eee 0x240c1688073173e) (w 0x7640eb883911c2 0x29a43998e6b1196 0x2bec4e78e6d13a6 0x51c4928e691376)) (q (w 0x14bc09480e907aa 0xf741ed854b0a66 0x15b42b78171132a 0x2f0a5cfc7190ad6) (w 0x185c4dd4e6b80ee 0x19ec33484329cdb 0x39c62c18d869cdf 0xc2418682e11b71)))) (q (q (q (w 0x175c53f85249b73 0x39d607183d49ce7 0x19dc4e18d0912bd 0x35241ee83d90cc2) (w 0x249273cc8591cef 0x2fbc09a89d30752 0xd5c1328e790a42 0x1c043ae8761050e)) (q (w 0x15bc1ed89c707b2 0x39c21d4c5690ad6 0x155473b89b3109a 0xea473dc9cf0e5e) (w 0x39f64ca8b9f136e 0x4d44e98adf1249 0x211c530852117de 0x39f438289b31ce2))) (q (q (w 0xf6c1ec83a9139e 0x2e7c4db856b0ade 0x399c73a43a9932a 0x15b42aa87050a22) (w 0xea44dd4adf8ad2 0xea47364e7d8ab6 0xea62b4856b1cfa 0x185a736c5911b0d)) (q (w 0x31cc4814e7d8ab6 0x1d845a0838d12f6 0x21545758e71139e 0x26cc73e89bb17de) (w 0x1b9438a89d315be 0xf645cf89b70752 0x15a42b5856f07b6 0x15be5af82f88753)))))) (q (q (q (q (q (w 0x176256fc11d1ce9 0x4d45a0c5c703ae 0x39d60748168973f 0x272a583c551160d) (w 0x100c28743a98752 0xf6454d4e7f8246 0x8041844a9b87b6 0x13b42a08a8c9d03)) (q (w 0x60c0188a7a9d07 0x27453d4e8587aa 0xf540c1800914f7 0xf647394e87938e) (w 0xf52739c13507b6 0x131c744c00f0012 0x3a364e3847d1d17 0x2fa2747c10105f1))) (q (q (w 0x1c8c29a4be9897e 0x3a4e1c687629d23 0x342274ac2c91751 0x1d8274bc3dd07b2) (w 0x13447454e99871a 0x398e73183089d17 0x1df2200c4010a25 0x1d7a2fbc6bb0bee)) (q (w 0x3a6e384873f0716 0x3a6a74ec395064d 0x48c1ea4e9b8d4e 0x22f442e4e9f81c6) (w 0x3a8673b884c917b 0x3a8e1ee83d70721 0x3594751866b137d 0xf5c1ed84ff109a)))) (q (q (q (w 0x69401381669d4b 0x4847314ea7822a 0x257a077c38d01de 0xa740c48c231d4a) (w 0x26cc1e983cd06b6 0xe344e385730b62 0xf3414e8b4e8243 0x1d843a181891842)) (q (w 0xe3438089c70242 0xe340778b2b12f6 0xf5438083a9138e 0x132430d40ef9396) (w 0x308e3cf88848243 0xf32731c6f10a25 0x61c1ab8ea986b6 0x14d2077c3a901de))) (q (q (w 0x5a2755c533094e 0xa745bd4ead8ab6 0x2dee4e383cd07a6 0x3abe1ed83d90a41) (w 0x1c043af8ea916f5 0x2b643f882f896f7 0xf6473c8bee9d53 0x3ab44dd4eb187b6)) (q (w 0x3ac639f89d31d62 0x26dc2a586ef15f5 0x3ac607180e91d62 0x2bea759c7011c41) (w 0x3ac45bd4eb58aaa 0x324c15c808096f7 0x5a41e881650aba 0xe2c69a81851562))))) (q (q (q (q (w 0x3ac61ab89c7071a 0xbe275bc07b02c9 0xf5c1ed81011ab6 0x38c0038eb09ab7) (w 0x26540778b7b01d2 0x144a077c9cb0752 0x14425bdc5110902 0x1dc0b74dc79b8e)) (q (w 0x3261a080c91d63 0x26bc47081db17d1 0x5bc02e807900e6 0x3c41f1855507ae) (w 0x162c56f85551b8e 0x1c144dd89cf1206 0xb4473b86e297d3 0x22344e9897b0e66))) (q (q (w 0x1c141ee83db171e 0x273c4ca86fd0aaa 0x155446389cb01de 0xf5474f89cb0e0a) (w 0x3ae62168a5e8dc7 0x272c07786e317d1 0x155473a46e38752 0xea45f48e9f0dc6)) (q (w 0x1dea371c0ef1396 0x312470a4be986b6 0xd845f44e75909a 0x90e4e3824286c3) (w 0x2fa64dd8ea11ce1 0xc3274fc9b3139e 0x3a7c4ca4ea18e0e 0x1b8e07786e31396)))) (q (q (q (w 0x3a2a74fc443135d 0x38c0b44e8b938e 0x38762ad81891c3a 0x247178e7509fd) (w 0x5e42d283d51366 0x15cc1eb83db138e 0x39d466785b89ceb 0x2e4c30b84b508fa)) (q (w 0x38762ad83611c3a 0x3c4d9870516f5 0x60c73680e301e2 0x144275dc9c71206) (w 0x2b7c2d28e8701e2 0x385275ec55b0e0a 0x3a1c25a800f099a 0x13fc07a85730c3a))) (q (q (w 0x3aec75e89b30a0a 0x215442c8aeb1892 0x178c49289b71536 0x271c70e85eb0bce) (w 0x156c4e783d707b6 0x38c0748eac9c3b 0x15cc0948ea69d0f 0x211c3ff84ff064e)) (q (w 0xb440648ad91072 0xd7c1ab8ea112f6 0x3a1c1ea8189022a 0x156c1ee83d707b6) (w 0x32649283a10e66 0x144428780f11d09 0x26cc3828adf0b4a 0x60a064c55b0192)))))))) (q (q (q (q (q (q (q (w 0xf52064c0c91d0e 0x70475680e31ace 0x16e20e0c55b0192 0x186c25a847d1cea) (w 0x3242ad8617199e 0x273c70e89d30382 0x39f4746861a8193 0x1c544e981c10ab6)) (q (w 0xf42064c9cf0192 0x26520e0c2b1072a 0x3bc4e583a90192 0x16429940c98dc6) (w 0x52c68c40ef8a5e 0x336c30e435f8a96 0x16a40b6806f00e2 0x17942f08183001a))) (q (q (w 0x152c0a5800b138e 0xd7c4d98be90ad6 0x19ac1f2435f939e 0x2dec08c81871912) (w 0x15ac218842f001a 0x1c1427680ef0a6a 0x271c0a5854b06be 0x1c64064800b132a)) (q (w 0xea6217853086bf 0x20121afceb306bd 0x55429c442f8f92 0x1b8e2ad89ba82ab) (w 0x15ac25084d10019 0x5b256fc6170c3a 0x3a5c094895f00de 0x211c5308b811d5e)))) (q (q (q (w 0x2fa637184fb1c1e 0x2d41ad814303a5 0x340c181870bd2 0x2fa44d985a10b4a) (w 0x2c4e385730ad2 0x26ec4e38adf1376 0x19844db89c30dc6 0x60e4ca80c906be)) (q (w 0x324371c0711209 0x21646a48e96920b 0xf641ed85c70a4a 0x19ec4af4adf826a) (w 0x26dc482892515be 0x19844e1899506be 0x90a482c55d0306 0x33c06a836104f6))) (q (q (w 0x274c4708715015a 0x12fc02e85bb124a 0x290c54d8bef096a 0x307c600843d0886) (w 0xf6c1ec8e97111e 0xb2c34e424387ae 0x1bc25a84bf11c2 0x1b9c39f8e7a84f7)) (q (w 0x10f44168b810366 0x24944e9871504f6 0xf6c1ec8a9b17de 0x257c73c83dd07ae) (w 0x32448289af0486 0x270c4ca835f136e 0x1002064c1830cc2 0x1c2c69e41838e1e))))) (q (q (q (q (w 0x1c2c08c8c7a8487 0xb2e276854104f7 0xd7e2a4807102d9 0xbe21b0cab10791) (w 0x4640b5440186e2 0x238637b8b5a8d3b 0x592064c0c91395 0x1bc0b24905823e)) (q (w 0x2b7e08f83109537 0x185a5adc5531929 0x10bc1934be99c7e 0xb4441c442f8376) (w 0x322616882f898f7 0x3a2a68cc387161d 0x13d40794d3d801a 0x383e0a0810b05c2))) (q (q (w 0x379a70ec00d1d11 0x271c69e4de78d36 0x38fe23e8d3d898e 0x26dc49281350a49) (w 0xf6c1ec8cd10bd2 0x271c70e4e758b76 0x387473a861a9c3b 0xa7436a4e3f9c7e)) (q (w 0xea60a583a89ceb 0x363a73cc05d02cd 0x15bc2824d8f8e12 0x176c2f08e1c9cf7) (w 0x323e3858c8e9d0b 0x356a743c8390ffd 0x3a264818d5b86e2 0x356c05286770ba1)))) (q (q (q (w 0x39b22e8c9cf05a2 0x2cbc4db851d1586 0x240c2e8897b0e0e 0x169c2d489b3139e) (w 0xf6c1ec85730b42 0x174630e861b0b76 0x356e3308e971385 0x17464e585d11329)) (q (w 0x3a262b985991d11 0x38fa745c7070e5d 0x249430d861d0bbe 0x2e3c4db89d31a16) (w 0xe444bd8707165e 0x223c6a48a5b1802 0x257c74b82191112 0x270c3358677137e))) (q (q (w 0xf741eb83d90cc2 0x17462e889cb132a 0xf5271fc4f301dd 0x1cbc4e54e8d821a) (w 0x22245758e6c9d4f 0x16644d989031d2e 0x1c5c2b889c30b2a 0x3244ca86ef0de2)) (q (w 0xb447444e6d9396 0x1c142b8897b1366 0x3a9c37386eb0e0e 0x3244ca8d3d1cda) (w 0x39b605285d11396 0x272c7368afb139d 0x3242b88d3c9d13 0x3242cb8d3c8193)))))) (q (q (q (q (q (w 0x273c74486ef0de2 0x39ca064c5d11cda 0x177c4e989250742 0x12844db8e1d0bba) (w 0x265405280c91d0a 0x19dc4af40c98ba2 0x13444e580c91a7b 0x3264e5855b0ba2)) (q (w 0x290a2e8c11d1d19 0x2e3c4db89d30b8a 0xe444bd87071c42 0x22244478a5b1802) (w 0x257c4e189bf1ab6 0xf6c33b86610cd6 0x26ec4ca83dd07ae 0x387633a89af0192))) (q (q (w 0x309460f86071c29 0x213442c888f1486 0x39dc6ad89c3137e 0x26ec1ed86610cd6) (w 0x26cc33a89af0192 0x38742a589b70aaa 0x35a064cd3d132a 0x272a303c4d5012e)) (q (w 0x1c40b340c98192 0x356e219852e932b 0x2d2270ac2cd01ad 0x14ca5a4c11f0a82) (w 0x3d40b24e1d89e6 0x39ce393833e9cdb 0xf0457486f90ef5 0x39de33589ca95d3)))) (q (q (q (w 0x4a41088ae51249 0x1cba492c9d30b8e 0x36ca742c7050aaa 0x361c6d9c62b0ae6) (w 0x39c44e787010e7e 0xf741eb8e851366 0x21ec42380c90e36 0x3a3617788389d13)) (q (w 0x1c043ae897b0e62 0x273c34881e7110e 0x18ac317857301ea 0x26cc6c385051ce2) (w 0xf741eb83db1d0a 0x2fbc42a80c90e36 0x211c43d8e8913a6 0x1932315c3db07b2))) (q (q (w 0x2fbc28e8521124a 0xf643158a611702 0x18ae06483dd07b6 0x272c31586611385) (w 0x322315ce77137e 0x18ac4db85411caa 0x249468b85d0924b 0x1c9c2a084ed0a6a)) (q (w 0x18ac4db80c9029a 0x24961d883348ba3 0x3a9408a85851205 0xf54225895f02d6) (w 0x195402d84331cde 0x25ec2998535094e 0xce443f86fd05ca 0x3240a68727066a))))) (q (q (q (q (w 0x160c4e749c38a96 0x274e4af8ea515f6 0x1954219867b0461 0x14cc29a84a719ea) (w 0x152c0a687270dd6 0x270c15180c9065e 0x1cbc31589b71396 0x26cc2a580c90e4e)) (q (w 0xcbe31589b71396 0xb744bd867713a5 0x1c9c4d9832f0676 0x272c2a580c9029a) (w 0x5b2197c62b136e 0x174419744a780fe 0x17462ad8b34865f 0x18ae064832f1376))) (q (q (w 0x19561eb83db0a09 0x26fe4df8ea31a79 0x19562ad8c7f0ca9 0x5bc452805d1d3d) (w 0x141a4e1c3d707b2 0xf5c1ed81010b22 0x240c08a89c293a7 0x52409f83d513a6)) (q (w 0x220c60f8b750caa 0x390c4e7855b137e 0x39dc064832f1376 0x1c144d9870712f6) (w 0xce2197c9cb0c56 0x1c2c28643d58dfa 0x89c19d462b8b46 0x47c389830e8cab)))) (q (q (q (w 0x13402789bc9207 0x11642ff49bb8e4e 0x26ee4dd816c937f 0x3a124e1c727190d) (w 0x36d458249d38e36 0x804085830e990f 0x5fc0794cf58e22 0x345e541832882ff)) (q (w 0x34004800f10c9 0x10c47034d3d93ea 0x361e39185310a66 0xcda584c2b91611) (w 0x142c2074db58e4a 0x75c6084035806a 0x110a207c5851812 0x8e658c84170472))) (q (q (w 0x2cb257cc72315f1 0x29c2608c399073e 0x3822737c5830e66 0x1e42738c5830e66) (w 0x1e5a73bc0fb0206 0x44c3c94e898b06 0xd6c0c3411389e2 0xa1c1a982648f27)) (q (w 0x2ea74bc7610eba 0x20d419a8051028a 0xcc014825480a3 0x1c7c2798e1a8177) (w 0x1e4e3c981cc9c37 0x1b942aa810d0a25 0xdc45d84e9f8de2 0x1fac6ea4bb18e66))))))) (q (q (q (q (q (q (w 0x3a961b787569d47 0x3a9e25f81d90c21 0x1ba437a838d0ebd 0x2c0e2d08b028dd3) (w 0x1f4c09b8d4f03f1 0x7e65c68c3d0f1e 0x4d44028c0114a1 0x138465247d3950e)) (q (w 0x2c645708522994b 0x5244144eaf882e 0x1c1c16e830d01c2 0x254c1d6837f08ce) (w 0xf941ae8c029d77 0x89411382651052 0x1c1c16e895303f6 0x32cc6e4435d8e36))) (q (q (w 0x1c6c75d833b06ba 0xdfc185830d08ce 0xb743838953075a 0xeb41bf830b040a) (w 0x81638382dd12a6 0x21fc397815f1b4d 0x81638d8707040a 0x18321aec3ad1c31)) (q (w 0x37f442a437f8b9a 0x25444a78a4307da 0x13842c186610cd6 0x25244a589470b8e) (w 0x1cbc7428e210aba 0x8144ab871b0e0e 0x193211ec23d123a 0x21fe0f281e1082e)))) (q (q (q (w 0x2534601c55b171d 0x296211ec707047a 0xf9c1f689490aaa 0x296c41c862f09be) (w 0x32ce0f281df03c6 0x222443f8e211295 0x19d44a789471966 0x255c39987070cd6)) (q (w 0x8f44ac8951040a 0x53429a42058cc2 0x2a4e54988ac847b 0x26c638981251361) (w 0x18ba0acc1591665 0x7940ef8b3387da 0x52409f88289bfb 0x42c08d88289d77))) (q (q (w 0x3afe2a98aa69d7b 0x33da102c20512a9 0x147a760c58503ae 0x1bc65a4b019602) (w 0xa740a5816d04ca 0xf4c1e68ebd071e 0x1c344a983870622 0x21fc33a8946996b)) (q (w 0x251c6fe89489d7b 0x19ac33a823b129e 0x222452d870d0cee 0x2bec38b89511d7a) (w 0xc3a11dccb51296 0x8ec4aa4cb58dfa 0x39840e08cbe8477 0x3b0e40387df0383))))) (q (q (q (q (w 0x8ee11d855b12a9 0xf4c1e6838f1561 0x3722762c38712a6 0x1c543bc8abf0542) (w 0xf2c4ac838f0e7e 0x1c344a983950742 0x250c762891d070e 0x1cba150c677040a)) (q (w 0x1c342ae86711512 0x254e38b8e84871f 0x21fc52889511292 0x3524600838f128e) (w 0xa841968803100a 0x3b1448e81350b8e 0x250c0f181e1070e 0x19dc11d894d040a))) (q (q (w 0x252c3868e20840b 0x1c7462a4205840a 0x2552150c6b50477 0x1c1c7104205840a) (w 0x2afe5ea876e871f 0x387a62acb810c95 0x1c547424dc98e0e 0x2524762c9591c3f)) (q (w 0x296c6598dfd0e66 0x25444a7887f1112 0x8144ab86610cd6 0x19d44a3838f1296) (w 0x32ce33b893e840b 0x352443f865d12a1 0x17143b64ec79006 0x160c5454ec98e66)))) (q (q (q (w 0x3b3608f8b5a9d97 0x31125cec4f11739 0xdce56987c706e6 0x23ea102c20512a9) (w 0x3d408c82fd06e2 0x8144a081df03c6 0x25546c08e3495a7 0x251c2a98183129e)) (q (w 0x2b4c52d81e503be 0x14420c1c94916ae 0x29ac38285551772 0x2e526c0cb5715a6) (w 0x36044aa4ecf8762 0x79441c84df1292 0x52454d4d8183c6 0x1ec25f88d89da3))) (q (q (w 0xd0448e893f17fe 0x3aec4148943027a 0x15cc2d2802d129a 0x14440b789590096) (w 0x155471a8b8f02d2 0xdc447d89550e0a 0x25245ab8ad31b02 0x250441c84df0306)) (q (w 0x20a60f181e5040a 0xb41948ec70819 0x5a40b78b7b0252 0x78438285551c6a) (w 0x23664aa843703c6 0x23644a189d312a9 0x252456981831052 0x79441c84df16ae)))))) (q (q (q (q (q (w 0x1ccc762418383c6 0x60e4a4818312aa 0x22244a98ebd12a1 0x60e4a489550306) (w 0x254458c8b831bf9 0x19ac3308947129e 0x60c414c1e10cea 0x1564589418392aa)) (q (w 0x23ee1b28b7691b3 0x325248ec38d0799 0x2da4612494d8ab2 0x20a6414895492a7) (w 0xbdc1ca82b11825 0x1f7c3cf8e61197e 0xd040ef81e3100e 0x1d824acc2051282))) (q (q (w 0x3d46504ad38b56 0x2dde3cf88909627 0x255c4148eb51291 0x32ca609c71b0306) (w 0x325610289410682 0x3d41f38e631d09 0x1e7c52d82fb0c5e 0x2c642aa88911112)) (q (w 0x19a44a3894f12a2 0x78c0f0867b0ce6 0x8144a081e503be 0x304c4a18c950e16) (w 0x60c4ab88291292 0x4a402e8bc08307 0x1e7c1948da105f6 0x78c0f088070fbe)))) (q (q (q (w 0x3254102894103be 0x60c49f8c131286 0x78641489490aaa 0x25244abc6f11d09) (w 0x1f6c0e04bc19052 0xbec3f887f714ce 0xf9c5e08e3501ea 0x15540f088850c5e)) (q (w 0x32540f281df03c6 0x60c49f88291292 0x8144a08c131286 0x21fc76188908383) (w 0x19743388951128e 0x60c49f81c1129e 0x60e6098943192a 0x20e20e0c4a10c39))) (q (q (w 0x60c4aa41df8e72 0x1bac37688ac8307 0x250c2a58e2103c3 0x251c6fe888512b2) (w 0x19ac33a8661129e 0x19dc49f81831296 0x78c29f894883c7 0x2ea20c1c1831296)) (q (w 0xd9417b41e38562 0x81626e861a83cb 0x1872414c38d16b9 0x60c4aa487f89a2) (w 0x143c38784848307 0x371a242c511034a 0xd941e9493f823a 0x250e1d88b4a9283))))) (q (q (q (q (w 0x2032310c3dd0c41 0xf74408480d87ba 0x71e0e38e309023 0x2c1201ac4810069) (w 0x1c5457d49478e02 0x252e3898b489293 0x1dea4a7c2cd1aa9 0x1c246f349518e2a)) (q (w 0x25663898d3e92ab 0x22aa0acc72702b1 0x3dc06f48ab8b36 0x2d263898de481bf) (w 0x26f252ac58d14a9 0x1cfc68e49bd8e4e 0x2d763858d2a9697 0x336a5e0c53d1bb9))) (q (q (w 0x1b945444c13898e 0x32163868c849513 0x302a179c5c505e5 0x1c946ae4c0b8e4a) (w 0x2fae1348bea992b 0x17f62fe845f0c01 0x2d22300c2e119e9 0x11b42354b4989e2)) (q (w 0x11b626b8c1288d7 0x13fa605c3bf1815 0x1845d38e77199a 0x10f422184bb096e) (w 0x114a609c1830206 0xe42650c5750b02 0x3a342824cb38c3e 0x1b9c37281b2997f)))) (q (q (q (w 0x2f72666c88910aa 0xa441a380db1b4a 0xca412282fb05ee 0x201c3ef879f17ea) (w 0x2f760c1821905a2 0x2f74122826b05ed 0x86416887df0f3e 0xa5c3d0824497bb)) (q (w 0xa4e65382190526 0x846d280db0f1d 0x299c17d862f0652 0x1f5c3ea8b5714b6) (w 0x187c18980c905a2 0x1e860c1821903de 0x1e7c5ee801505f5 0x336e18980c905a2))) (q (q (w 0xfdc39a84e5107d 0x10e423a88450f1e 0x18bc31689450032 0x91401e8cdb110a) (w 0x208c44987a10492 0xc4c0648b8d0f1a 0x187c10c864d1bc2 0x1a0c0f782d10526)) (q (w 0x20fa149c183194e 0x20fa275c73d09d6 0x207439b83f7174e 0x60c23a8c431b16) (w 0x1e0c2718b7887ef 0xfdc39e84eb107e 0x10e423a826d0526 0x336c442862f0c5a))))))))) (q (q (q (q (q (q (q (q (w 0x1a0c6f083130192 0x92401e8245194e 0x60c30f82190c9a 0x30f4551880c87ef) (w 0x1db41398297068e 0x23446b68753149a 0x300453588390fde 0x4bc06e8a5110aa)) (q (w 0x138418980c905b2 0xd1c61e40dd8306 0x29343b68273052e 0x29ac4688d6d0ea6) (w 0x4dc29088551802 0x1ecc3da87830832 0x13ae0c183130192 0x293413983471bc5))) (q (q (w 0x29ac4688d6d0ea6 0x1cde0c188551802 0x36b43a982731879 0x20e456c88cb1172) (w 0x60c18f8347073e 0x4140c685628e7b 0x20e46b682ed08a6 0x1dc446588d114d6)) (q (w 0x104c20b88110e7a 0x1e3c3c887370a3a 0xc4c06481370f16 0x38aa275c18309d6) (w 0x29341398347073e 0x29ac4688d6d0ea6 0x13ac52888551802 0xfbc1f684e101ba)))) (q (q (q (w 0x2b6206ec18307d2 0x4bc18f87911022 0x147c5268419082e 0x3245308a910a3a) (w 0x140a18fc1830626 0x22e4423875701ba 0x13841f683ef063e 0xe7c1398ea281bb)) (q (w 0x1d5c2098417068e 0x29343b68dad0ea6 0x298454888c30a3a 0x37427f884716ea) (w 0xbea06ec18309c2 0x2fc427f431f83ee 0x1cde27083ed09d7 0xbfa141c1830505))) (q (q (w 0x15cc1b2850316be 0x1bfa39ec75d0ebe 0x33cc58c47a187ca 0x8e611c862e8f6b) (w 0x21345c08c491aca 0x187c2708c25108e 0x29643078902901b 0x47c39786f10de6)) (q (w 0x298468b460f8aaa 0x39dc650482394ce 0x21160c18c250a0a 0x251617d8c230c5d) (w 0x1b843ab8c27198d 0xd241924b798db6 0x18ec2064bf1868e 0xf8a679cb7b006e))))) (q (q (q (q (w 0x1bf401588b300de 0x33d620b86489167 0x287c6de4d178c3e 0x15342d2861c9a3b) (w 0x5044384d2b89ae 0x1409348718296 0x105c2904d3f8016 0x2c646f783289abb)) (q (w 0x4bc16c83289adb 0x163461784fe9b03 0x412617ca6b15d6 0x4160c187830f66) (w 0x104c60a84910889 0x2a8608d8aa08923 0x240a688c1411a21 0xfe608f871307f2))) (q (q (w 0x3ac26c5c55102dd 0x28cc5584da1823e 0x26c416e884b172a 0x5940ff83090706) (w 0x1dc6d085410aaa 0x16dc28a49b1823e 0x118e22b846307be 0x118c02b82c904a9)) (q (w 0x1c4c18786fd05c2 0x14526d0c385070e 0x11642b38dbd881a 0x1c4c34783730e92) (w 0xdca2b3c379070e 0x159c37f87291466 0x282a6eec7130cca 0x24f26f0c5cd0b8e)))) (q (q (q (w 0x37866f0892d0b8a 0x31726eec3011bb9 0x19941f24de38b16 0x36842a081491bba) (w 0x26c42a9855502c2 0x1ca43d043e5823e 0xe1c51b83730cca 0x162c6f58a3e8e53)) (q (w 0x1e8648b837303ae 0x159c39489391466 0xf94231813f027a 0xe1c1b285410e26) (w 0x5846d08301070a 0x47c4d885530aaa 0x28cc3d08a3c8603 0xe141c383651272))) (q (q (w 0xc0427883e30286 0x2c22180c5551362 0x118c02b82551466 0x1804100830f0dfa) (w 0x47c38981610602 0xde41c385551362 0x2a6c2314057870a 0x80418786fd02c3)) (q (w 0x26c408f87130c02 0x80602b8385070e 0xc3c37e82e102c1 0xe1c4d8811f0e26) (w 0x22cc0b24161870a 0x10342db851509e2 0x47c389845b08ca 0xc061c283870aa6)))))) (q (q (q (q (q (w 0x36f21f2c4bf17fd 0x44c0c284590ad2 0x15c482411389e2 0x44e38981128acf) (w 0x47c38988b308c5 0x1ca461481128e53 0xc04584856700de 0xe1402b820102c2)) (q (w 0x47c1c1838706f2 0x15e58785531362 0x2852089c22304a9 0x2d2202bc55500ae) (w 0x2d6c20641618c02 0xc3437e8b7b0a26 0x80608f87131d02 0x47c111c25102dd))) (q (q (w 0x44c132425180ae 0x118c232806f1612 0xc3c37e82e11b8e 0xe1c1bc838504a2) (w 0x47c38982010706 0x23e202bc0571362 0x2352089c8d703b6 0x44e08981d703b2)) (q (w 0x34004800f114d 0x70430b420191e2 0x13442d486188383 0xc061db8cea84a3) (w 0x118e025804f0a61 0x159e1d081350655 0x60c2e785d51659 0x18660c18d528c03)))) (q (q (q (w 0x2b2a394c1831991 0x60c68947a18306 0x22ce0c18aa2914f 0x1e0a46bc1831871) (w 0x60c00147838306 0x1e1e0c187868007 0x1e42482c183174d 0x60c3c547918306)) (q (w 0x1e3e0c1878e8f17 0x1faa4d8c1831719 0x60c61e47eb8306 0x1e360c1878c9537) (w 0x95a3cac1830f29 0x60c4be42578306 0x2a8e0c18b2c92fb 0x2092565c1831b19))) (q (q (w 0x60c1d248258306 0x2cb60c18c10874b 0x7e25a4c1831ced 0x150450341838306) (w 0x152c4f541f98aaa 0x42408a8b5896b7 0x2e9e2b285fe971b 0x2d6a608c78f1361)) (q (w 0x7bc4b34b5b83f2 0x2d242294c3993fe 0x33262a28afa987b 0x28ba675c61f1c75) (w 0x2272689c7150e2e 0x284c0078009001a 0x36363c884529aa7 0x2fd26d0cce907a5))))) (q (q (q (q (w 0x874357839f157e 0x1d8c3a085b4957f 0x7bc17d4dbd8ebe 0x21346b28cb29bbb) (w 0x18726f2ce5b07da 0x1b6c61d4de78a8e 0x15b40c34ca99952 0x53419c40f181e2)) (q (w 0x270a2b6c6fd0de2 0x10cc29849c3829a 0x2440664deb9b0e 0x20426fec0731926) (w 0x38ae20b84191692 0x310a09cc7870271 0x1e02718c5c30b7a 0xfa46c64e3b8776))) (q (q (w 0x195639286549cc3 0x100c08e85530a1d 0x8be11786589cc7 0x1a2434787090ebd) (w 0x160c3b18a369cef 0x28ca746c6890ae6 0x7bc1264ea38cc2 0x310c41084209d77)) (q (w 0x55621881548843 0x15744fa8ca513c5 0x3af651988218aaa 0x3b0e37286f31655) (w 0x81c68e81e71d79 0xc24230845b08ca 0x1ddc1e242078236 0x375c0a3814d0a56)))) (q (q (q (w 0x5bc0948ec3040e 0x1a3c6c1811b02ca 0x116c13182610d16 0x1d7a103c46508c2) (w 0x14ae344868f0e1a 0x28ca75ec54b1465 0x171406e4ec38e56 0xedc2fd4ec58e66)) (q (w 0x11942308a3b1bee 0x30044688a4c9bef 0x105c6fb85c518ae 0x156c4fa89e31aa6) (w 0x3b0c51985550aba 0xe54232846108b6 0x28141e3852b146e 0x14ae7518a291d7a))) (q (q (w 0x93c6fbc66b0415 0x1c1c39786f30616 0x3a8c514820704ba 0x81e519852b078e) (w 0x93e0b680e102dd 0x8645fa8c790495 0x17412989710682 0x15cc681452b8562)) (q (w 0x19ec05089e30346 0xf1c22d825d058e 0xbea12ecea31452 0x7bc75ec32715c6) (w 0x347412e89710682 0x3a1438189f5024e 0x6245028715171e 0x206c0a1814b078a))))))) (q (q (q (q (q (q (w 0x5bc127812901ea 0xc4c168852b02da 0x118422d826304c2 0x3a8c514839508ca) (w 0x9765198207131a 0x98e09f81491035 0x206e02682530461 0x1bb4131816d0676)) (q (w 0x9744d3871b0e5e 0x97675182611466 0x34740f78ca51a45 0x1cbc742870313ea) (w 0x28cc232846108b6 0x278a131cd670252 0x2bec33d8a3706b2 0x75408e89f51466))) (q (q (w 0x1dc100891502de 0x98c4b882c71cd6 0x5341998937140a 0x1194230845b075e) (w 0x81c4c68ea31452 0x1d7a131c25d1ace 0x100451b43338e02 0x45450f89151cee)) (q (w 0x9140b781ef01ea 0x2d5c10c82b10a56 0xc9c40187db0ffe 0x359c09482d10682) (w 0x98c4d382c912e2 0x28a41e3839504ba 0x81e103898d1d46 0x1dba12ec21917e9)))) (q (q (q (w 0x12fc39b42639166 0x28140348d1d1d1a 0x348c33589f51aa6 0x28cc2aa855b0a96) (w 0xb34164820112e2 0xf1c232846108b6 0x1a3c1994207840e 0x19ac51943338d12)) (q (w 0x1c0c7104359943e 0x14ae2ad872e8803 0x81c51987150ef1 0xcda49bc68f0d16) (w 0x9cc1494e778462 0xb4412e82f70732 0x1f545c08a6716ae 0x7bc3eb8a5b0c5a))) (q (q (w 0xd941e64e8d8c3e 0x30cc19c4ec3840e 0xbdc1678c33866e 0x2d5c74689a71d86) (w 0x190410382610fae 0x375c38c89371476 0x28cc22d846108ca 0x3b0e1ac897103de)) (q (w 0x269c763c14d0669 0x3b0c12282110432 0xd6410382b103de 0x11842328dd712e2) (w 0xe3c6eb4ec388b6 0x3b4e22d846108ca 0x28cc7698ec31319 0x14d402d82309d87))))) (q (q (q (q (w 0x152c0a6856d066a 0x25c41308341134e 0xb7473b4ed38e32 0x37244c6485790ae) (w 0x28cc38c8ec31da6 0x1194230845b1bae 0x215a6e4c641040e 0x37469148578e36)) (q (w 0x16143ae8a370e66 0x1a3c6a985b50b8a 0x1a24232846108b6 0x187248ac91513ea) (w 0xf341c385b90da6 0x116c307888d122a 0x1cbc3798dc908ca 0x190442b89a70e0e))) (q (q (w 0x24dc51d8261040e 0x28dc67383328da7 0x160c06e491584c2 0x354c4fa89e30b8a) (w 0x1b4c2ad85550aba 0x215c4d389150e66 0x1194230845b04c2 0x24dc51d8641040e)) (q (w 0xfe206eca331b92 0x4746c543f99d7e 0x7bc09488208da7 0x22440348cd89043) (w 0x348c1668b190402 0x1194230845b0562 0x8446e4897106b2 0x1bb43978821066a)))) (q (q (q (w 0x984519871b1866 0x7bc6e48641040e 0xd644b880dd131a 0x81e74682448403) (w 0x8044d382190682 0xac406e898d03de 0x24dc51d897106b2 0x4740b740dd8592)) (q (w 0x98638e87788403 0x5ba1acc7eb1ba9 0x1c043ae446181ea 0x2bea410c6890d1e) (w 0x3a8c51448578ab6 0x4bc28f40dd81ba 0x33660528302926f 0x5b2673c10d02d1))) (q (q (w 0x51419a4d53828a 0x37560a381649b93 0x81a410c821146d 0x235a103c21903de) (w 0x32ca73bc2d305aa 0x105c7144ea387da 0x15cc2c188209c53 0x3afe09a879a9043)) (q (w 0x2e046cdcd9b0649 0x1bcc1854ec3900e 0x2dcc0b34ed38dca 0x2e047144ed58a6a) (w 0x160c3064ed794c2 0x30143d588489db3 0x1fe45ba8a8a9db7 0x28ea76ec10105f2)))))) (q (q (q (q (q (w 0x29845c081b318ae 0x20842708c25108e 0x28144fa89e3082e 0x1a3c7108e850aba) (w 0x28a40d9c72f0c3e 0x22b44d349e38cc2 0x28140818b8117ba 0x20346f2888510f6)) (q (w 0xfb44b88cb303de 0x271c33f8d230cee 0x20843308a290c3e 0x1c14396898d13ea) (w 0x278c37586ed0e0e 0x19fc2958a128cff 0x269c4de8a048a57 0x22ec20884170422))) (q (q (w 0x1f7c60f844118be 0x23c4442888300d2 0x12d426e8cb303de 0x19dc36a83ed12e2) (w 0x374344868b1a46 0x1cb44c686611452 0x333c4fa852b0e0e 0x3202220c67f1426)) (q (w 0x1e6c76b8129105a 0x105c4b884b50432 0x1a2c69186770daa 0x28a439580dd0d12) (w 0x171438d89a70e2e 0x1c5451d8719140a 0x34dc447452b8882 0x864478864d00d2)))) (q (q (q (w 0x105c4b884b509ba 0x1a2c69186770daa 0x284c30f80dd0d12 0x28a44d38a050a56) (w 0x110438b871b0e32 0x11043358a1e8883 0x290c36e8cf48883 0x3b244668bc91116)) (q (w 0x16fc5eb452b8b8a 0xda41e489b1072a 0x274c4d3467f86ca 0xe344c685b50682) (w 0x245438083330eba 0x119422d868f146e 0x19dc66c89710d12 0xd044c643338882))) (q (q (w 0xec40d989a70e0e 0x25c43308a290e2a 0xf44509866b143e 0x374220867719b2) (w 0x3a8c5d6875688b7 0x1c1c4fa898d1042 0x198451481b31d0a 0x19ac50f89711a46)) (q (w 0x1ccc06e83d306ca 0x3364509845b1476 0x6ce19984410cee 0x17145268bd91631) (w 0x1c644d38a050432 0x116c51d81b30e36 0x198451483d1072a 0x19ac50f89711a46))))) (q (q (q (q (w 0x19dc66c80dd1426 0x182206ec3330882 0x4640b441b38b8a 0x110654188c88667) (w 0x309c612445b94fe 0xbda344c75308cb 0x7bc17b468b95c6 0x208602a84328d1f)) (q (w 0xbda06ec0dd1465 0x1ab43b642d385a6 0x15ec6ef48ad8b92 0x1e3444948c987da) (w 0xb940a78c7091e3 0xfd4317414f89e2 0x85c3c5491583e2 0x13a43c549719536))) (q (q (w 0x269e1f5843c931b 0x143a4dec3af07a1 0x1bac42d49c7805a 0x278e26e86d490b7) (w 0x3b5a4fac0690889 0x4dc3c54a058432 0x287e08e816a9427 0x304c27e843b0c11)) (q (w 0x187c66d82488877 0xfb457344fd83de 0x28ce081878a9453 0xa0a51bc1370f21) (w 0x205221cc0190872 0xb6a12bc37704ae 0xe2406342db8f1e 0xe1414048159ba6)))) (q (q (q (w 0x8c1244281822e 0x10e420b82190506 0xfbc2098d8c8873 0x2b8e1c383d29477) (w 0x24621a5c34b15b1 0xec419c4ae78502 0xe9c1d6826497b3 0x36325eec0dd0672)) (q (w 0x163e07f857d0b1e 0x2b62609c0151b75 0x114a613c6870d0a 0xacc54d4c7187d2) (w 0x320639d8d628567 0x28ec715873915b1 0x3ec27083ed07d2 0x348e1d783cc99b7))) (q (q (w 0x34de06e8cab1341 0x1f4240fc399103d 0x358e0f782d103d2 0x18826ddc7391885) (w 0x188620984170fc6 0x310a6e9c38d1201 0xaca2bdc58d0af6 0xda416942b3856a)) (q (w 0x14142398282856b 0x31c427f42d38a06 0xc941a78ad898e3 0x246c60789ac869f) (w 0x106451d4ddf81ba 0x156472f4a3b87d2 0x397e2d588d89c57 0x3b2639083b1188d)))))))) (q (q (q (q (q (q (q (w 0x2f6276fc8d70c95 0x1c840a283010df2 0x3b8e02e824a9dc3 0x3b960f4836d05fd) (w 0x86412e876b0c9d 0x98635a82608c9f 0x3b9e39083b10ef5 0xeaa2c7c0f90b1d)) (q (w 0x37413243ab81ba 0x2ac606e8ab084cb 0x3082454c0dd1151 0x3741c04c2181ba) (w 0x311606e8c448703 0x346a674c0dd19d1 0x3746a24d1b81ba 0x1f1606e87c49a8b))) (q (q (w 0xeea5aac0dd16a9 0x3746bc43bb81ba 0x35be06e8d6e9af3 0x34d2614c0dd1851) (w 0x37465c4d3581ba 0x238e06e88e29973 0x2d9a004c0dd0011 0x3744e84b6781ba)) (q (w 0x330606e8cc093a3 0x324a5a7c0dd169d 0x3740064c9381ba 0x3e06e800e801b) (w 0x37b25b8c0dd16e1 0x3742d94ded81ba 0x338606e8ce08b67 0x1b22236c0dd08d9)))) (q (q (q (w 0x3746b846c981ba 0x37d606e8df49ae3 0x395a1b9c0dd06e5 0x3746554e5781ba) (w 0x297606e8a5c9957 0x373a607c0dd181d 0x37471e4dcf81ba 0x13e606e84f89c7b)) (q (w 0x2c2274bc0dd1d2d 0x3741b04b0981ba 0x368606e8da086c3 0x37f271dc0dd1c75) (w 0xb5c1a740dd81ba 0x37f60ed8612869f 0x4e21a5c2d70695 0xc2209cc32f01b6))) (q (q (w 0x244514ee9988a 0x3bb6388888c9dd7 0x21da1bac78d06e9 0x219a777c009001e) (w 0x3443c4ef1801e 0x3ba2779c009001e 0x1f1c6144ee983fe 0xe0c1d54ef58592)) (q (w 0x3be61e883d31def 0x311477dc3ab0799 0x3be677c82b90582 0xf441e983890755) (w 0x357277fc2c91dfb 0x347754ac39586 0xeaa780c00f1dd7 0x3c0e1e683d30582))))) (q (q (q (q (w 0x2ba201dc03b0889 0xf22574c721028a 0x210a782cab11612 0xf42783c009001e) (w 0xdf41d58f099612 0xf2a781cf030716 0xe9c5844f0b8756 0x2752786c3d3079a)) (q (w 0x3c341be8d351612 0x3c3e30f862c93ab 0x50c05a879303a5 0x240068ef0816b) (w 0x3bc630f862e8f27 0x2f72788c0af0199 0x3c4e18489cd03f6 0xee61de83b904c9))) (q (q (w 0x4e21dec3651a89 0x5dc22941398206 0x3c5e25487769e2b 0x24007800d0021) (w 0x1fbe39a87ee9e33 0x3bba783c00d1e0d 0xe9c1324eef801a 0x3c341988d349e37)) (q (w 0x3c160bd8f049e3b 0xb1c0504f1f8342 0x3c7c0ce83c90912 0x31c2050cf051562) (w 0x3fc07c858f0f22 0x884113881a81f3 0x5146e483c902ca 0xb04558458f875e)))) (q (q (q (w 0x30a2638c3cd07a6 0xe2c1be8b099612 0xeb478d4c7198e2 0x954337820e9b93) (w 0x26562ac8994841f 0x77a730c3ef1cc1 0x17a478041df9022 0xb246104f058bbe)) (q (w 0x3ec0818c109e37 0x105c67e851c9e3f 0x39843c881de99fb 0xf3a0efc3ef07da) (w 0xae46744f219bea 0x3c967868d1b1e47 0x319c2c883711a4d 0x35745708b189a4f))) (q (q (w 0x156c73589c495c3 0x13341ff84509cd7 0xb74383876687ff 0xf447918f0c8ecf) (w 0x3c362eb8921075e 0x346a735ce6b1d59 0x21a475388dd058e 0x514528892114c2)) (q (w 0xb0468d4f238252 0x1dc45182e517ba 0x39ac4c28f2302ca 0x1c6c7688c9712fe) (w 0x9cc1ba4c979e1a 0x325e07a8c9686eb 0x261449081451d59 0x2712735c5c50bae)))))) (q (q (q (q (q (w 0x3c36756855b1d62 0x5142ec81d71241 0xd9464e4f238252 0x163e75b858f11ba) (w 0x104c57587ef01f1 0x1764435818d0086 0x75c3068c1715e2 0x3d4399858f1242)) (q (w 0x13842c28f2312f6 0x3e478e899081f3 0x1614791867b12fe 0x23fc7358f0d130a) (w 0x13843e2898f192e 0x88477440f981ea 0x28fc5948d7f116e 0x31122c7c2dd01ea))) (q (q (w 0x1c1c186835d86ba 0x3d416e858f0e36 0x171c5748920861b 0x3c8c5ec458f8b76) (w 0x18341718f088c1b 0x3c344c285850b1e 0x1c6c1d88f2511fe 0x3e4186898f1326)) (q (w 0x218207cc4e101ea 0x219c33d85911a06 0x22da186c01110f2 0x3c4a2c7c3851496) (w 0x7ec6e4460d85ba 0x89419d83351da6 0x163c306810f16b2 0x43e16e83851496)))) (q (q (q (w 0x43e08781170ecd 0x8843998d7f147d 0xb741b28c450eae 0xd8c074860c8b1f) (w 0x884112826516b2 0x7ec0ff8dc9066e 0x2d4c18489cd0dce 0x331c5ba88c30b1e)) (q (w 0xb746d38a3d0b22 0x52408d8b5883ff 0x138448b81ff01c2 0x31146e48b6e8b1f) (w 0x2a44407460d8706 0xe541d788471272 0x1b945558a49198e 0x19ee5948a3f09c2))) (q (q (w 0x8941b180e316b1 0x1bbc5b7833504ca 0x30c40fd8bdd1b92 0x163c306867b1656) (w 0xb74270891703fe 0x31146e48e1881c7 0x1c6c16e8ea104fe 0xb741ae41ff8e0e)) (q (w 0x2bec334830c84ff 0x52413f846702be 0x38c38d81ff01c2 0x7ec42940e18252) (w 0x1c6c070827f17ba 0x3e416e810f01c6 0x261c3da85d281c3 0x3e62ae84a681c7))))) (q (q (q (q (w 0x384087c677131d 0x4f40a18b5881c3 0x292c59e80a082bf 0x3bd449c40a1870a) (w 0x38607089a91796 0x22d20ffc05d0885 0x9fe2f385dd0b52 0x28fa186c13516f9)) (q (w 0x1872070c0e106e6 0x17a445a435d89ba 0x119e35f86d486c7 0x3092253c06f16b1) (w 0x28f22c7c4e11586 0x1d5a070c0e11a32 0x2ac41e6446588ca 0x38633b80e08ba7))) (q (q (w 0x219a306c5831d89 0x38c233dc07700de 0x2da456d47678f16 0x201c74e47b5963a) (w 0x98e59682628fdf 0x3a070c0e1021d 0x13fa407c5990b52 0xedc4a848539a66)) (q (w 0x29266d984fe90c3 0x22d23b7c2950edd 0x234465b4a4b82fa 0x147442c8c011a92) (w 0x175620e85d50d5a 0x2aae2ee85e71169 0x3baa429c3ed10a5 0x2ac22ccc599101e)))) (q (q (q (w 0x203e3af83cd0d4e 0x329442a8aeb197d 0x187c1f684e11aba 0x1414177862e9587) (w 0x2b6e5758a5b1072 0x363258ec0f51cb1 0x366428e4b298832 0x2cf62708d589657)) (q (w 0x13841f68ad71485 0x2da665084fe96a7 0x1a5a0dfc1bf0341 0xc1c4d448f191e2) (w 0x2dbe3378a20860f 0x2b643cf82fd0c52 0x349c1688851108e 0x245c4d4810118ce))) (q (q (w 0xf4c1b28f1b137a 0x199451549bd8592 0x298428e841716fb 0x303c48b8c67108e) (w 0x19145be4bd989c2 0x20e4468832d0eea 0x217442a8c01100e 0x26a4168813514a2)) (q (w 0x26f449c85d717b2 0xe542708a3f0e66 0x28aa322c2c907a2 0x4042c886651a06) (w 0x24e44d48917026a 0x19145a28ecf1dfe 0x3c9448b46458592 0x2df633c89e4937b))))))) (q (q (q (q (w 0x2bb430446458c8a 0xaa41e84aed8a06 0x28f432280e097b3 0x30c62ee88b48c8b) (w 0xb9a64bc1451351 0x3ab40b680f500ba 0x19dc32242e78ab6 0x107c20e8d8c8c8b)) (q (w 0x5e00b8442993b 0xbec16980230a09 0x28ea65fcb5715d6 0x22f45284d338aea) (w 0x292e52581ce917b 0x35665b586df05f9 0x35fe2cb85a71169 0x186c2cb84a31169))) (q (q (w 0x279455d8d210c2e 0x338c49c4d8d942a 0x3562671cc711e06 0x10f25afc50516be) (w 0x165c45a4d59896a 0x2aec69086171c5e 0x338c3224d9993ca 0x87c20f8c5099c7)) (q (w 0x279455d8d209b4f 0x3a5448b4db3942a 0xfb45be4e198202 0x21545758e190a0a) (w 0x191407084e114a2 0x177c45a4ce399c6 0x4d44d44e199c5e 0x31c478e8e2f9272)))) (q (q (w 0x19163228ce30252 0x3862671cd991429 0x279455d8ce31b66 0x19145b74ce3942a) (w 0x36662e38e268c8b 0x186a70cc26f04ad 0x1e444084e278ab6 0x3aa41f783ed1c63)) (w 0x296c5244e6b9cf6 0x2b0c42a873115d6 0x187c1f684e11aba 0x1587))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(11,12101392913613734584325),(18,124521868339641412000743429),(26,125359158239381),(29,12101424440460527722503),(35,130868802688602808906743815),(40,927845989125062799),(43,123159597981865),(54,7674750854955969683591),(80,815244451958202516),(82,15099961385),(90,67103426701360601070977159),(93,792726454291046533),(99,1148553159809417388),(100,1491011),(110,837764648178663557),(111,124824616379946375282081811),(112,761166616981053492),(113,4624835079179773564950567679475732),(119,9076798002144061571207),(120,116010960257179),(124,136902687924374),(130,19949194611137382822494212),(135,12080980020),(137,711654512695975969),(144,1013431976446255249),(156,25691666153878105062809606),(167,959367336615452819),(168,74961370777932934717628548),(170,74357461301979076927676551),(172,968374537145360519),(175,136350113390724),(176,7969952816526467080339),(191,66196437058138960729112723),(193,231979223440663917566649083371293077455485437705601028),(199,123709554417757),(202,2150183033198643116711202311913476),(205,1720444885033402430),(215,1116992766971650089),(217,12987079838376689066064),(218,118761685508244),(223,66497967581804913314947220),(224,123709823844559),(227,122607224676495),(239,38091802664553436955885051710210602767118512570374),(240,9039940542793661210792),(241,16979828785),(242,11364045560524539576356),(245,309521885785527021147976441885),(249,1035950523265114246),(252,14564368470),(255,1477255999223545924),(256,118761551102085),(257,12101424440460393652241),(258,123709958062225),(259,314467903544836201234215338025),(263,54408155911284314405404804),(273,118758598549652),(279,4990062091780815668180820811907206),(283,1116992775226073129),(284,59490174161313684644864531690544463913),(285,1148557009174192318),(286,9076770979996205891767),(287,14056855885013754445856),(289,9335025395928628043977),(295,14496718984),(296,123709957972125),(299,37480611392548597035008028),(302,93695551328666912121331753),(303,1135011022027219100),(304,140204511649982),(305,4259615216634621982953567524988459607602421804),(306,12483674284),(312,4990042280206309504225034221305990),(315,8302021240249378193558),(317,1139529467276443805),(319,9408956494009484419229),(320,1026941673467609245),(321,247610980104290664207699984388),(329,7261357684282907819923501408944169),(336,140204712976574),(345,14610298719827592028177),(346,11363757331797856657444),(351,936844940431990924),(357,139102651064477),(361,56494218272293882079899336603882012676),(365,163425616602537183589726994436),(371,616562147175878772956909322308),(377,314474552489409757186391203893),(384,1148555360443572383),(385,11274756136),(387,74960116142588407610794069),(388,103366241058964),(390,12618009843415648755743),(392,16980025492),(395,3547423),(399,93091014604860055328292869),(407,67),(408,12282355862),(409,118761551274134),(410,104465886920854),(414,2892073),(421,15237452002731642806327),(423,1022632167816675406883584401446),(424,129359563983575473029791770),(428,33551602663459632861003820),(430,123709823844497),(431,118210990096519),(432,103365905580191),(433,9150598493086273863839),(441,2089141),(442,32947139568993738032529436),(447,12987079838376688615455),(448,139100905914525),(455,16711868597),(456,13134536697924198768681),(466,38085074311364760144543774),(468,999917878962151559),(469,17114325164),(476,105015642783903),(477,140200551833772),(478,1302589),(481,86321730297989),(490,1108001519562055830),(495,108311694327940),(496,109411205955716),(497,116008275722372),(498,314474552489432268587323875345),(507,487333532955966191557898434356806246760452),(508,68916630976875698041798824),(509,11953940565911115702276),(511,68010047270111171421732997),(512,16711983319),(517,954875284611965060),(518,1026932878649892996),(519,29319919496391666742583325),(528,2150187984958800258232302042628102),(529,12027736550504854511622),(532,118759538024596),(535,1906700024235119248655621244010518),(537,1035941177416278150),(538,1035945575865442438),(540,27038928915126831978328443059721036149668295360518),(541,263428731653584437618745602581241253039083229257310217),(544,948365436718558074480762478614),(553,15053020595190753755202),(555,112709740839044),(557,948300456955753788162622021654),(558,113809252466820),(560,14496628757),(561,999917878961578119),(562,309521885785499995704404811836),(563,1062963875161702575),(565,1878056575655616589),(566,1013429776952918153),(578,544758907139085352216846114964),(581,4686035992510107918365),(583,1612345298024800335),(584,103375259033023050030850056),(589,139105000128700),(590,128452427041132916653998094),(595,1116985626119446660),(608,262470492148165809933201719312),(609,1013431976446255305),(610,136354073288905),(615,604183655912936430039030988932),(629,27808430166968156451012616),(635,9224371956933029240979),(636,9002871398865464369329),(638,589428548463732510806666561155844920385574),(640,1013428677844271263),(647,990910679573102740),(651,9261364524272049627284),(661,38388006954235494054682697),(662,255041945254959779763485720598),(664,999917878962077846),(667,1544778657552711688),(671,16711868629),(689,129661795582611912733114394),(691,93696436884972440863948831),(694,118211661512887),(695,12580949705037439189012),(701,119688268305299409180672066),(708,255044968012293734397047472136),(711,31133566511758590756855830),(716,68010231742057156204273716),(719,1139547059999326365),(729,140204243140780),(735,122408425186410819356295234),(744,136905574064311),(745,12617875615),(746,4685936913318104653886),(748,29319919527919614859411478),(763,140201625632927),(766,1144037465621446814),(768,2576128491667288936085707345477676),(771,923334691171475592),(774,38388006895679902000422967),(775,1121530461929513128),(780,389300641935207681905832873525591345864708),(784,2150183035919168982243682177048642),(785,1013428127551529110),(789,9335065929974743187652),(794,73752887527039391577047172),(798,972895726945239175),(802,1116985623434682453),(807,59489240672820020653815112889818062889),(808,131405062922374),(809,1148555359436595378),(810,1040432131183288470),(829,1135000024628928636),(831,8838937844706456308254810157446419722999414005042991549743142),(836,309521886043794948981476966473),(837,11474145060614866092068),(838,29319919527918515347783700),(839,93091014622876103306788905),(843,1639370194458083372),(844,1639378441399271468),(846,972894628037705864),(848,140204712829133),(852,1135037413527748780),(856,1648378493358686254),(857,1765480330611507246),(866,1144045712428351662),(868,1148557009711169726),(871,4686035998005518393373),(873,123709353427077),(881,118760745984135),(884,139104060465309),(916,2150128559605231334346751075393563),(923,30528771538038851413549064),(926,42041906573284946329127540856218484756),(931,140204578291884),(932,1144052860663316666),(945,139104060407996),(947,2150175607069896720337864199553028),(951,14093884496541143916583),(958,140203706269886),(959,8486322015906839584791),(961,1751936540138848260),(962,1121531005711491109),(963,1769950938648330244),(964,38388007008281438160666684),(965,1787965337157812228),(966,1751958533056086060),(967,1823994134176776196),(968,1842008532686258180),(969,1135026966690889852),(970,1769972931565568044),(971,15385147558010427047996),(972,11400650838089163833364),(973,255044061059611542803102113814),(974,118211795779765),(975,3547445),(976,38365811920806453636391324482660539411576364630033),(977,124826092160020613624643610),(978,1906761925468508367274303178326035),(980,3350799),(981,2941225),(982,9297978755151536250903),(983,3547409),(984,14352044320389790793794),(986,626454486070312249628918693956),(987,81919253839900),(989,1724947384947671100),(990,3468402264857574031380),(991,3514653),(992,3547421),(993,16644874342),(994,1499317),(995,1482925),(996,3514655),(997,9298185943824139460677),(999,3318049),(1000,231981141728482844655400983932343267865469223761395716),(1001,232759024658453856363122958367),(1004,7896021713497137275014),(1005,3481897),(1007,3547433),(1008,14499618272979467206722),(1009,14942340130748496445506),(1010,38388006895683748747452445),(1011,124826092304153396034289690),(1012,74357424264358147099336872),(1013,1842030525603495980),(1015,15975740586151316439062),(1017,2531625),(1018,14020088513048594579485),(1021,1026930671908069381),(1022,1031423832416747653),(1024,37782510954696409440813088),(1027,3547447),(1028,9076770979996407218326),(1029,3350841),(1030,255046176864326375480163336233),(1031,9335178535359663800479),(1032,224307217989731),(1034,9408947485158747136157),(1035,3350845),(1036,9003002018649834405909),(1037,1035925232752582793),(1038,3252549),(1039,1720444882952609847),(1040,1035941177416278159),(1041,124825059254940277282226198),(1042,25390246441303524251942918),(1044,16980222109),(1048,108313439240333),(1049,1540159),(1050,113260906021007),(1052,1878068121400131634),(1053,1896082519909613618),(1054,1107986125795221654),(1055,1945622115810689074),(1056,1927607717301207090),(1057,756685010740740136),(1058,3791270980257251462960290220463081835398078470),(1060,1612349146651205670),(1061,963870386419851397),(1063,309515538334606165947242061853),(1065,32644723813301223768604745),(1067,139104933036257),(1069,1108020213608800415),(1071,1026900988382969956),(1072,1148555360644874399),(1073,628948497969858156137304793108),(1074,954843394345042004),(1075,1134987379439861884),(1079,3514721),(1080,1144032512986611838),(1082,963850593599782998),(1083,819735405523927094),(1084,1035908187637710950),(1086,999899734335545494),(1087,123709823844557),(1088,73752444949314401467441285),(1091,1121496924677243028),(1093,3449191),(1094,134152566751389),(1098,269902968788186869195566759980),(1102,1008886589873487968),(1105,810728206269186100),(1106,118760745967749),(1107,3166850113202627131669033295454382120826470417),(1108,1040435979809554582),(1109,1139531116745236680),(1110,14093884496543895789647),(1111,13134568224770857803817),(1112,126034243243405744561102889),(1113,314470321470415540720478142508),(1114,136354073264332),(1115,136351724003460),(1117,255046175978743031858834210824),(1118,232759024658453856363122933782),(1123,9002984002601855647877),(1124,12544348975607361216585),(1131,2150190453584585897409895756611588),(1132,15101296841),(1136,139102986592444),(1137,1148518522240204950),(1139,954862632442249232),(1144,32947139744644019507281964),(1149,139102985756733),(1153,117110136520868),(1154,262468981064678267941168398340),(1162,13134536697925339521029),(1166,16980099229),(1170,140200014823574),(1171,711649014467035166),(1179,12617996332616565317651),(1183,5111771402567281864138860839272581),(1184,1441853),(1185,140200014921878),(1186,250093509127236798688449036308),(1187,1148557009912430780),(1188,140204713124056),(1189,120960709206197),(1190,123708548391060),(1191,140200350310545),(1192,1148555360644874430),(1193,13171430182774224076873),(1194,139103590383803),(1195,16711852243),(1196,8117540287063797440645),(1200,8486403092793753395252),(1208,17613609726801645310645872814238875652),(1214,983027757818548728225922727940),(1222,14647106653327127003140),(1226,1013420427144495239),(1227,9371972920119111884869),(1235,12101519019901463371846),(1240,1819512527466643500),(1242,959382732328190084),(1244,215420307399721715249061290004),(1245,972895729294164103),(1246,136351724150812),(1247,9371954918370355814558),(1248,314465182945363842492390629398),(1249,999917878962200759),(1250,824257697989820468),(1251,8117540287059636330629),(1252,1148555909729329329),(1254,135802303979668),(1256,12617965713),(1257,16711852215),(1258,16980041897),(1265,1071986468787191953),(1274,12101424440460527869969),(1282,124825391327875845084078121),(1289,119989097627488584571437060),(1295,972894627567829125),(1300,13134536690778379984932),(1305,119989023840511190087385094),(1307,123615875086332472095555588),(1309,2150158273491421285300415744196626),(1313,12618036868861838114889),(1314,12618036870511105556559),(1315,1121500773102272671),(1316,59157542458167224656757915084688867396),(1317,614085362469514625425756889238),(1318,1720444885033271358),(1319,14093884498192558907423),(1320,1540282755446382614),(1321,779213455781740692),(1322,1878069770868924493),(1323,1720444882952806462),(1324,972894631594852533),(1325,3416421),(1326,17114833079),(1327,9408812373322977894598),(1328,3383639),(1329,135804183289989),(1330,31133308234815862963617800),(1331,3383607),(1332,14093884498192760234015),(1333,3416445),(1334,130857722839121),(1335,37783433354953239219109968),(1336,37783433354953239219109920),(1337,37783433323428041827393568),(1338,140203706269907),(1339,309521885785468468857410125844),(1340,860283745827127432),(1341,544759511306613043529272934533),(1342,945879886450947030959788580886),(1343,103670074928321627548999702),(1344,37783433305411991298629661),(1345,1540282755446104086),(1346,9335115471769868869780),(1347,93694961032856553415680031),(1348,9335165015761937146024),(1349,1531274456680013844),(1350,1148536666665402527),(1351,9408960992659094560936),(1352,3383679),(1353,7969961829223414251688),(1354,4686035996358868451388),(1355,38388006873161902319960095),(1356,1148555360443285679),(1357,1783483730447679532),(1358,959370086871089300),(1359,4685864854622810071071),(1360,118759403692165),(1361,262470492037476332793191841836),(1362,73752444949314405024301189),(1363,7969952822025367494789),(1364,1067452076055625780),(1365,1148554259522642124),(1366,1139546511787262172),(1367,73752887684667028473708692),(1368,12819202207),(1369,14094442945646938538046),(1370,1612349146651205702),(1371,136903760969800),(1372,14563311688),(1373,14563409992),(1374,1148557009576755388),(1375,38387896242220013063675951),(1376,136901412290614),(1377,5132053775596610372072297650888726),(1378,75264635345086908319383676),(1379,139654687866952),(1380,1121530462130389064),(1381,3910970979345934680080),(1382,274854729019115366590001463342),(1383,1148505326489878670),(1384,118757927297159),(1385,9335178535359395365021),(1386,3137889),(1387,1544781406935744532),(1388,1860053722890649650),(1389,1032478868728189097843257540661),(1390,3449141),(1391,16980287669),(1392,31133566489237843035340822),(1393,16980025520),(1394,1148518521434792086),(1395,76170739341910684661153820),(1396,140202632208543),(1397,3416405),(1398,29319919527918515348176916),(1399,12654903335411828523040),(1400,29319919527919614859722784),(1401,9371765743541136334889),(1402,15827743316089871400992),(1403,968378385771675798),(1404,1040449725718405270),(1405,139104933036248),(1406,3449173),(1407,118761685319815),(1408,115465033918161135642271766),(1409,73752777004220180550230217),(1410,1148557009576886460),(1411,1013430876733325493),(1412,102266125492383),(1413,119309091799092),(1414,8117540287063462060180),(1415,1540265),(1416,38386973855493776128655380),(1417,990910679572062229),(1418,136905774579798),(1419,28413151353713248545513494),(1420,13208332683068834390054),(1421,136905640345652),(1422,45036471732282302160060484),(1423,136349441753140),(1424,139103590645948),(1425,1139544861982556339),(1426,16980549716),(1427,1134989028035821620),(1428,17614096576439607659686152916426702852),(1429,846808416714372036371707215942),(1430,2576128490155799620174094440783916),(1431,136905574064343),(1432,1098997069756678216),(1433,13134536697925339783204),(1434,136905573990583),(1435,134703596765236),(1436,12752224425),(1437,968384434159108228),(1438,31133566520768538924982345),(1439,1107986125593690175),(1440,29319845718422569682706454),(1441,139104999932085),(1442,17114202271),(1443,9076901584935490994326),(1444,15089819494550180372486),(1445,1148557009576632508),(1446,9003038032051945513128),(1447,9335151500565008490670),(1448,9335025395928627650708),(1449,31133566520765790011596820),(1450,105015844151461),(1451,3416373),(1452,136349240836228),(1453,136903760986196),(1454,9408979024651333779644),(1455,250089580634885932251519156244),(1456,12580931688989460824084),(1457,210474592166826171374978236436),(1458,14563328072),(1459,139103523217576),(1460,8276064949556708862546436250173506),(1461,30528992889958886600376340),(1462,29319845709414273399390228),(1463,16644382820),(1464,140204243271857),(1465,1035941177416278153),(1466,3514709),(1467,2941237),(1468,37782326446705681365180436),(1469,9002984002601856114836),(1470,16644382792),(1471,8302007728899599098006),(1472,3383655),(1473,2941285),(1474,1720444883154198590),(1475,116010759012502),(1476,1607841698397339686),(1477,7010478902823754031246),(1478,136349979156614),(1479,140204444647640),(1480,4990042282926429514369593045598345),(1481,1148541614534819999),(1482,1556649),(1483,136900472537128),(1484,115465033918152339079282710),(1485,15237582613719651172374),(1486,7969952817076222886035),(1487,29319845718422571293335581),(1488,118207634505758),(1489,703187724824897537175839735820),(1490,792725353370058887),(1491,9371954918371362455710),(1492,16979984541),(1493,3121461),(1494,3121509),(1495,1391681012522254396),(1496,14020097521897922011165),(1497,7969952819276588228756),(1498,12618036868861838041110),(1499,118760745910417),(1500,1711489362825265212),(1501,3121463),(1502,1860056473481756734),(1503,12617900199),(1504,9408956488511255027847),(1505,118757793005701),(1506,309521885637763895933809229853),(1507,11363568181163262910484),(1508,3449175),(1509,4686035992510107934751),(1510,3449161),(1511,2892105),(1512,29319919473868721944264712),(1513,1148557009711120606),(1514,3137847),(1515,314473645684251975838515740710),(1516,11812593807),(1517,115461787836147964211290143),(1518,1107986125593870486),(1519,1878069772278267964),(1520,1040432131183132807),(1521,1589839396126556220),(1522,37783433305410893599178784),(1523,11363464596172743024676),(1524,103371459602794634852057158),(1525,14021128846212858257453),(1526,881516073602648977986883854404),(1527,12618144956902162448454),(1528,11437256077716543168550),(1529,1139531116677685405),(1530,11437260579666835972134),(1531,38387896215219308503482400),(1532,9924825742699498405954),(1533,100067436838928),(1534,1724931989905834064),(1535,38388006895682650443800607),(1536,3514711),(1537,140204444647649),(1538,89464237146016167670128678),(1539,126037453485803870320500804),(1540,12544222866021097578525),(1541,140203236188335),(1542,314474552489270129104798400543),(1543,1499293),(1544,262463237744553761983627837444),(1545,10920724715757725982725),(1546,1540282755446382662),(1547,37783433305411993916112928),(1548,38386973855493775927328800),(1549,1400671166997774358),(1550,12654718666383810674710),(1551,3514697),(1552,11812462749),(1553,2924853),(1554,12544240884268099321929),(1555,227056332455986),(1556,11812569247),(1557,8412616116498780954676),(1558,8412616117598292582454),(1559,15385147574503101579341),(1560,9408956494009484296396),(1561,74357424264358147099312296),(1562,8117414171977157157004),(1563,9003042535651304448173),(1564,8412679160296561352741),(1565,4612068855185597153309),(1566,2150158272886700134584118252052486),(1567,37783433282889047305846804),(1568,37783433354950489835978772),(1569,14610298737421724516418),(1570,12685058222),(1571,1148557009710989502),(1572,3481929),(1573,8117414155483744444549),(1574,1720444882952634419),(1575,9187582030679942570025),(1576,215426352397754669868924583958),(1577,136903694672053),(1578,1860047126156558374),(1579,12618144956902162473030),(1580,11437233557519181594646),(1581,136904298651829),(1582,38388006873161902185701407),(1583,89464237146016167200342024),(1584,9076770979996205047831),(1585,8117414156583860076691),(1586,7674638263315883761806),(1587,12544348966810663952413),(1588,29319919505397767626555414),(1589,1107989974219931699),(1590,9371909852130196578344),(1591,63475173286816934754680979),(1592,16979927199),(1593,38386973832974677473402909),(1594,936828446616682629),(1595,8412535051706494820393),(1596,2548009),(1597,15385134050509878386741),(1598,8117553784115361456276),(1599,14496743445),(1600,1720444882952609823),(1601,1531305793096949842),(1602,9335079442970970595496),(1603,9408979022450766872749),(1604,11363464596172743024660),(1605,314474552489270129104999727135),(1606,12986944728738600427593),(1607,140204712829085),(1608,10067542025),(1609,12483698833),(1610,69823436044574058253533334),(1611,136350113390646),(1612,1855527031841275972),(1613,16644890724),(1614,2150190460839210870385628521054212),(1615,7822131125818600448055),(1616,123314344747336099095494722),(1617,9002984003701568995476),(1618,31133566489239492302766102),(1619,13208364209366676987945),(1620,4612077878327971848221),(1621,2072759),(1622,15906357436),(1623,17114177695),(1624,9076838540034976899143),(1625,13134545706772720951337),(1626,1098994319703179412),(1627,945894393560854486646461612094),(1628,12752167057),(1629,12544348967910376710164),(1630,9335174023512826806453),(1631,4649841500965114091481128195660325263075590150),(1632,17114300561),(1633,7932901679850289528979),(1634,12655029431252921384989),(1635,12544348966810663755796),(1636,1139547611433017559),(1637,8302003217603390636168),(1638,1030043190745805342087167230025),(1639,136905708282069),(1640,123709555400911),(1641,136351925542928),(1642,136904298913973),(1643,38388006895683750760792096),(1644,15100870713),(1645,37726427255218218923819748748294928732881879736326),(1646,9076811514592278274246),(1647,140204444524769),(1648,140200551817364),(1649,1139547055837675592),(1650,1107986125593763990),(1651,118761551216787),(1652,12685000861),(1653,31133566480230643780583444),(1654,9003074083391569952837),(1655,12617996332616766644255),(1656,105011816611870),(1657,604180029024783605412608123028),(1658,13208364209366475923529),(1659,314466089898014508338383159316),(1660,1612345297018077222),(1661,309514329740872988338164072470),(1662,31133308234820811101863944),(1663,9408956492909435797708),(1664,74357424381451737410896022),(1665,31133234447846165530722324),(1666,1098997068482363525),(1667,14093884498192089145375),(1668,13208332681418425950249),(1669,128150822743997068924469279),(1670,2576138397605860767789380566040598),(1671,1556655),(1672,118761685688467),(1673,136905774579814),(1674,123709958062287),(1675,13208364209366677250121),(1676,16980025513),(1677,12282364061),(1678,1026940575633997924),(1679,1013430876934611145),(1680,1139534415280054473),(1681,12617965727),(1682,9408812373322977894601),(1683,37783433354946641343717405),(1684,7707625167042179892444456842395668),(1685,123709353959581),(1686,3449189),(1687,9372081014208897974367),(1688,136901277843508),(1689,17614238568164834107939210088591933458),(1690,16980091054),(1691,139103522553910),(1692,1139548161053663293),(1693,136901412061238),(1694,981901280825409620),(1695,954862087519248519),(1696,8302039248048467902494),(1697,1013428677374484637),(1698,1540255),(1699,1117015317564457119),(1700,3481959),(1701,1013431976647655581),(1702,1013430327178879133),(1703,93693817303195486557224967),(1704,1144034165945630846),(1705,118759538024584),(1706,140200350449823),(1707,128150748948012475185659933),(1708,1477295581642145860),(1709,4990042282019735149658621567631494),(1710,12618036865013211799574),(1711,6494033123002691993736),(1712,1107986125592780823),(1713,28318010464897041616727438137292993056726893772804),(1714,3481957),(1715,14496743557),(1716,115758115495227372037423126),(1717,12752117927),(1718,2089338279360887753966861708214294),(1719,12617769105),(1720,12148007057),(1721,7969961827575153287318),(1722,1711436584052031547),(1723,1711436584052023325),(1724,1540279),(1725,9150580475938649784477),(1726,75564874335441879278280861),(1727,1139547060267884750),(1728,11437373169657520111635),(1729,103366240837765),(1730,8117414171977157157012),(1731,8523395679932774531204),(1732,1148557009576493229),(1733,123709353525384),(1734,9335169525411159474248),(1735,139105000005820),(1736,195720251220004),(1737,15839396015),(1738,102767845067537494347259986),(1739,9335174031759163957416),(1740,29319845718424220560777236),(1741,886458763679696975835515248678),(1742,9408911461310067622054),(1743,93693817303195487094300710),(1744,11812585629),(1745,14496727175),(1746,1612345298024325127),(1747,255041945254883214721194049543),(1748,11437841544018766741542),(1749,1603340847884836932),(1750,210015244607582),(1751,140203236507838),(1752,1612345298225651719),(1753,1139547058924683336),(1754,1040435979809603750),(1755,12101501004952929615880),(1756,9002898420463094104198),(1757,119688342168844044039979074),(1758,626471413061271037147977580700),(1759,968378385771700374),(1760,1783486482179801134),(1761,139649856028688),(1762,195720251220036),(1763,5111771402567281864138860839272596),(1764,12819292332),(1765,932341890560434316),(1766,1040449725315408017),(1767,8043748802220925706372),(1768,12752224429),(1769,1139514621787815964),(1770,118208171507848),(1771,981902380337037398),(1772,29319919527915765965029384),(1773,7969961829224622252167),(1774,93091014604860055328464916),(1775,139646432886812),(1776,1144031963700273247),(1777,314474552489409743442361442333),(1778,255046176864317361682496430100),(1779,123709823836368),(1780,38388006895683750760775712),(1781,549710667369995835210221011076),(1782,4949472509843348838667799039115412),(1783,2941239),(1784,13245041498890372005926),(1785,1148536114761842847),(1786,1523889),(1787,1121490876490883204),(1788,1130537659036631188),(1789,9076798001593969721415),(1790,12986944727638283100177),(1791,900819436108496912),(1792,1540241),(1793,8080520668436440973452),(1794,65289669010057028514799751),(1795,118211661054084),(1796,38387896273767753061204000),(1797,1720444885033402462),(1798,13134644785966536564809),(1799,118209647952019),(1800,1067478469435760772),(1801,93695551301644764265496583),(1802,114358941221000),(1803,1117012568382750917),(1804,37480611392548597034950684),(1805,1148538315999994054),(1806,9076798003793396162710),(1807,17114800341),(1808,16712106199),(1809,136900472782888),(1810,136900472766504),(1811,136904298971344),(1812,108211478892378172974243878),(1813,15101313225),(1814,62871669684270893469147278),(1815,1116992773749923863),(1816,30831298194880434066735108),(1817,1035950524204638342),(1818,9187451443338951557268),(1819,1544791303614152742),(1820,118760746164357),(1821,77078245480485829779841196),(1822,104466222629009),(1823,9076798003793396162695),(1824,139104932790455),(1825,139104932864183),(1826,139105000005852),(1827,4300366066397728973297321344311428),(1828,534854177419232223888875372688),(1829,534854177419232223888875323415),(1830,1855527031841275912),(1831,1616862093402554430),(1832,66797837569700770466988063),(1833,15827720793143261036564),(1834,118761685704852),(1835,17114652849),(1836,32644723813297375276466196),(1837,12544240884268099248148),(1838,29319919527921814218211350),(1839,139103322054813),(1840,2150158272886700121074969509773318),(1841,120960574890117),(1842,9003002018649834406021),(1843,9187469459386929922181),(1844,123709756735643),(1845,11145087438362890633938515424049373058880858374150),(1846,10067443733),(1847,38388006945224996063715360),(1848,38388006954232195318456352),(1849,7932955736241568268438),(1850,1071986467646464175),(1851,2150190453584401461496005454520324),(1852,118757323341833),(1853,210474592166844187422956601364),(1854,136904298971356),(1855,8117540287063193264261),(1856,1031427680908943508),(1857,140202162692255),(1858,16712122581),(1859,1400686560898859058),(1860,15385147560759206117436),(1861,136905708208309),(1862,735374770530772821302925762601),(1863,93090424327065744601137181),(1864,8523368657784919343254),(1865,139104060407965),(1867,9335178535359059845294),(1868,1139548161054572701),(1869,140204712960173),(1871,1121532111197077651),(1872,1121499673456427156),(1873,107598198429891477224464425),(1874,14020088513049064284205),(1875,12986944728737324982289),(1876,302086991293749620346058063892),(1877,9076770979996205965462),(1878,136904298381460),(1879,31133566520765789206003734),(1880,118758598410373),(1881,16980582615),(1882,139104933036245),(1883,92918800089233),(1884,9408879927867479834831),(1885,89464237146016167670128648),(1886,153521491862242325274445398036),(1887,255044061059611542803102113823),(1888,314466089897982970494527447060),(1889,1072180899412359093771632566310),(1891,118210252169382),(1892,140204712902839),(1893,12544348973408069525524),(1894,117111478722729),(1895,17114259625),(1896,100616656552071),(1897,135802303979684),(1898,4990042280206309504228332823298196),(1899,15237474527328594370598),(1900,12987070831177568526368),(1901,272377942209133270787797884966),(1902,227807264501303328064137478173),(1903,487302628465916385529092530473523625476100),(1904,140202833535135),(1905,10921089515574551453734),(1906,93089354384378223936118804),(1907,140204511576247),(1910,125906229543069),(1911,981897982156128310),(1912,1603338098971279396),(1913,1035947774888738918),(1915,140200551882933),(1916,17114243241),(1917,17114300588),(1918,17114202269),(1919,17114144925),(1920,981897982156111924),(1922,8302039248048468779060),(1923,981897982156013608),(1925,140200350449836),(1927,1603340847884836900),(1928,6494042131301458346120),(1930,1010191111469124477347149619227),(1931,9408965512753544028359),(1932,981897982155915292),(1933,11342700701),(1935,2150145887743171664255145149112326),(1936,12752224442),(1938,12282306717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x296c56d87311491 0x1aac5e9473195d6 0x222460a8d170b76 0x187c1f6873110aa) (w 0x105c38a870109c2 0x20bc0ff81649493 0xfb456187310252 0x7fe20b84e10c3e)) (q (w 0x1cc630f83ed0e61 0xfd456dcb8107ed 0x3a3417d89450fe2 0xd0416881ef0c3e) (w 0x2dd42c08502982b 0xbe473d87f90872 0x10e61a082d109c2 0x9146b1c1ed1ac5))) (q (q (w 0x10e41b283cb0562 0x9745f783950732 0x32fc3ff87d710aa 0xb44270812f026e) (w 0x10e660a83410432 0x5a260ecc1d0a3d 0x3a5607a89070aba 0xe541258c7904b9)) (q (w 0xac41e6805d18f3 0x3a541c68ba902ca 0x4a421c80f50202 0x2e5c10c8341183a) (w 0xb4419784e10b8a 0x9a40f687d09d2b 0x97412582490732 0x5b43ff87d700ba)))) (q (q (q (w 0x4a40978137197e 0xd0410c82d109c2 0x11cc0ca4269982a 0x32fc28185050002) (w 0x1ffc20e85cf15d6 0x369c1948c51183a 0xcbc2708c1504d2 0xd0410c8abb05a2)) (q (w 0x9a609b8da68003 0xf4c47c838b1851 0x1f6c12582b11752 0xca460e88030bae) (w 0x5a40b7812900ba 0xd0400080f50202 0x3a5455d8b970432 0x6168867709c2))) (q (q (w 0x358c17d843b0491 0x9746c082690732 0x21a471282190682 0x1e7c57587311892) (w 0x216453088070fbe 0x17145f7885d10aa 0x105c168870109c2 0xfb409482e6883b)) (q (w 0x105c38084e11586 0x30a46498e4685cf 0x10ee1c5837d071a 0xb9e4b482e71c49) (w 0x29845c0864f0a39 0x2d3a327c34114ce 0x15cc1e983cd053a 0x1c0417c850306ca))))) (q (q (q (q (w 0x24340f1824a9587 0x3d47368ead00ba 0x1fc44238ac30202 0x3144094864f0faa) (w 0x107417382190682 0x19dc2708001082e 0x215a000c2d1065e 0x25b44b481e38e2e)) (q (w 0x2b4c6b78e4685cf 0x5b46b3877f0876 0x156c75686ef0e2e 0x1076094870110ae) (w 0x10ee0f783ed16c5 0x193e507865d1419 0x2dd428f818f0a05 0x13843f887f914c2))) (q (q (w 0x21443f783cc831f 0x63c17c8ac306ca 0x138427d855b083a 0xd04168831305d2) (w 0x138421d864f05ce 0xb9c1a0843705a2 0x10761c68ad285cf 0x215c37787171222)) (q (w 0x1984507464f8e02 0xb9e17381010c9e 0x1ce45308a3b17dd 0xbe473d8e6b0fe2) (w 0x34cc282464f89c2 0x29845ba8bef0a06 0x1dfe27087f10ff2 0x211c403834b1ac5)))) (q (q (q (w 0x14721a5c34110a2 0x1cec51d88411802 0x140c28283770aea 0x2044409834b1812) (w 0x9bc0f687910f06 0x4dc327877f05f6 0xd0421d85c5025e 0xbea137c4e105a2)) (q (w 0x21743cf82f91c32 0x29442c28399073e 0xb4413787bd117a 0x2da2137c3410b8a) (w 0x2dd45f7849119b6 0x1fdc3fc8a611892 0x2d2416884e10fe2 0x114c25d84468c9f))) (q (q (w 0x2fbc248873919b6 0x21345308ad91892 0x2d2416884e1108e 0x244432e890e8e77) (w 0x39844658b848cbb 0x77e65084ff03be 0x104c25b85370a39 0x1cec1e6839503be)) (q (w 0xb44270816500ba 0x4a407d80f50b8a 0x19741c681371692 0x4dc5a481011022) (w 0x124442241df865e 0x1f745758a61183e 0xac412687d70faa 0x193c17b836507a6)))))) (q (q (q (q (q (w 0xb44270816500ba 0xfb40f780f50682 0xcbc094813703be 0xf346b181e483bf) (w 0x217410b88070f3e 0x294460e83950732 0x9bc07d81df117a 0xb9c2e28e230682)) (q (w 0xcbc33b874b09c2 0x277a0efc00105a2 0x2aec39787170cea 0x199c4b141e58e02) (w 0x2dd4604426f92da 0xbe432e87f905cf 0xd2a248c365071a 0xbe417d81ed1c62))) (q (q (w 0xd0416888510f3e 0xf4c158824c8697 0xb4c28280190046 0x32fc3eb84910696) (w 0x2442011c34105a2 0x2aca169c9070cce 0xe341e68761072a 0x1604210849705a6)) (q (w 0x302428185730aea 0x29845488b7517de 0x7bc17d87f10ff2 0xb4438084e10046) (w 0x4dc09783410b8a 0xe5448e82d28047 0x8c3de88bd0b0a 0x8e1a085c505a2)))) (q (q (q (w 0x24a21a5c33d0499 0x4d40b4855d1a8a 0xf341ca88bd0252 0x3d408082d3071a) (w 0x171413783410046 0x19dc00081df03ca 0x3142000c2d1065e 0x33aa011c2170832)) (q (w 0x19844d141df83de 0x80a0f2c0011956 0x19ac50d426f897e 0xe346bc42d38cc2) (w 0x1c6c57d855d120e 0x1cc442a44219a76 0x1c0427084211486 0x19ac69b44218202))) (q (q (w 0x42e284210923 0x374c569442183ca 0x1bbc38d899f1202 0x33b467e45378e02) (w 0x1a9c03485d70dd2 0x37244758b55125e 0xf344e883a7075e 0x7fc1c68ba9141a)) (q (w 0x2aec4cf8969121a 0x108429b8afb10ae 0x1c0427080f50202 0x10860f286770002) (w 0x327439c81770fcd 0x32ac69d4537825a 0x15d45a984908aeb 0x10840f280010b8a))))) (q (q (q (q (w 0x2bec38d8d3a8923 0x77c56045759576 0x16062ba84e112ba 0x25a40ef866b1419) (w 0x12442ba85811c86 0x19dc27081e50842 0x1f7c56d40018002 0x7bc316888510f6)) (q (w 0xeaa0f2c2d10c3e 0x1b345b844219d36 0x27a44838ba90923 0x2b122bacafb0aba) (w 0x15741c68ba90da2 0x15d438a89e91236 0x28922bac7010e96 0x28bc0ff85818cd6))) (q (q (w 0x4042ba80f50cc2 0x254c45741ff8e02 0x2c1455e86910ae6 0x1b0c3bc464f87da) (w 0xe344888d350756 0xb4a32ec73f0716 0x19743808e230c9e 0x1b363688ba88cbb)) (q (w 0x3a6c77d46d1921e 0x1c0458286d10dd3 0x1cc61d58a988da3 0x1cee1c587399a6a) (w 0x1cfc32e8a490da2 0x4042ba84e103fe 0x4d449e41ff8cee 0x9f41e68c511562)))) (q (q (q (w 0x2ea416882190ebe 0x26b45798417071a 0x1c6c68989771236 0x15d40ff86ef0e2a) (w 0x19dc38084e10202 0x1b1c3bb41ff85d2 0x2d2c55e85b50aca 0x1b1e39f8701160a)) (q (w 0x15744f4873f0e76 0x62c27d8afb10ae 0x1a440f245758aea 0x7bc5b5873d07ea) (w 0x2bcc3388a250c3e 0x344c4bb89e9135a 0x15d437787150e36 0x15d6174870109c2))) (q (q (w 0x198451781df0b01 0x1b462ba84e112ee 0x2d7a39ec4fb0d8d 0x1ce23bfc3ed03de) (w 0x1cf439cc38b0e7e 0x215c270865d0316 0x2c1436686c68cbb 0x1b22363c8570e02)) (q (w 0x1b1c1c587010756 0x19dc0ff86d109f6 0x298414f8b2a8d9b 0xbe455887f107a2) (w 0x203c1b2838b1a6a 0x31440948135127a 0x77c1688219144a 0x25dc4d68af3082e))))))) (q (q (q (q (q (q (w 0x1bbc38a871b1a26 0x13840ff85750d9a 0x417486770e02 0x77e533834e8003) (w 0x1cfc3bc84ad188d 0xd3e1c38d3083ff 0x2bec585866b16cd 0x363c5448d308aeb)) (q (w 0x19dc1a785750dde 0xfb43da434f8002 0x198416989890aeb 0x31246a482388d9b) (w 0x187c42a885914b6 0x26144c38c2b17de 0x105c21b84e112b6 0x13843668b670473))) (q (q (w 0x18e459146cd90ae 0x18e638083091d42 0x2892366c66b0d99 0x1b344c985750c72) (w 0x19844c4463989c2 0x19ac368c2390d9b 0x215c31c83871326 0x261c615880c8c73)) (q (w 0x4a4756473d886e 0x1cf43128aa88f6b 0x1d844ad89890ae6 0x1c043a589cd0ebe) (w 0x1cf631c87170dde 0x261c11c87b515c1 0x25e410c866b09c2 0xe1c4ad89931312)))) (q (q (q (w 0x18e438b871b0e7a 0x2d9c36889928473 0x262231cc8570cd6 0x261c615895b101a) (w 0x15cc6c784371512 0x1c5c37787010ec2 0x19ac07146d18c72 0x256c4c489790432)) (q (w 0x1c5c38d86d1070e 0xd3c11c80f50c72 0x1b1a000c0010cee 0x1cec071c4fb0e2a) (w 0x6000873f0e2a 0x8e60808b611811 0x10ec1a7c6df16d5 0x18e60f783ed0877))) (q (q (w 0x22f2363c3d71cc1 0x30ca368c5d70742 0xcd239dc337177e 0x1c0420e42a7854e) (w 0x30044688dac883b 0xeaa39ec5c514a2 0x2ea458283cd04fa 0x19a432e427d871a)) (q (w 0x27840808d03144e 0x9f44898afb0aba 0x38a334c0010e02 0x19a4071c98b070e) (w 0x28e413e89130b0a 0x19a600087010e7a 0x1f7c41c82ef0499 0x1dd44b788d31196))))) (q (q (q (q (w 0xac41ca805d04a6 0xe345d483cd02ca 0x1a1c07a81011226 0x396239ec6850d06) (w 0x19ac50e87b587da 0x2bec2ae89e10e7a 0x1714342868109c2 0x19a633481290002)) (q (w 0x28742ba83ed1639 0x1a1434084e10cd6 0x15d42ae89e08aeb 0x15d64c5838715f6) (w 0x1972334c0010cd2 0x1ed450e867319ea 0x40460488471702 0x157413e89e11226))) (q (q (w 0x1a0438084e115f6 0x38c00086850d06 0x38e00086691472 0x407188571421) (w 0xbac613887a81c7 0x28741f687b51b8a 0x13842ae89e10cd6 0x38c57d86850d02)) (q (w 0x38e00085750002 0x147c32583230ee9 0x9f642a88891196 0x2bac3798c831d41) (w 0x262c5a18573070e 0x1a1438d89a518f6 0x9f437784e10d0e 0x1a0c34384e10b8a)))) (q (q (q (w 0x289c38a8a390d0a 0xbae38d89a50e2e 0x27842b985570c2d 0x211c67a85bb0a06) (w 0x404613888904fa 0x1a1c27082d118f6 0x2d9a13ec6850d06 0xe1c2ad8d19197a)) (q (w 0x244c13e898b0647 0x26941758a11083a 0x1c5c38d8a39144e 0x407186ef0e2a) (w 0x38e35183aa8003 0x2c1213ec55d12c5 0x37d2071c2a101c6 0xbea150c3cf1afa))) (q (q (w 0x2cc132418f831e 0x107609a86d085d7 0x155e09b82171839 0xe3420e8d451271) (w 0x7bc1688239122e 0x15d600084e10682 0x2ea42ba8e57147d 0xb441a08239122e)) (q (w 0x7bc0008a2b09c2 0x103e20789168473 0x8e42baccab1351 0x8e6000864512e6) (w 0x8e4325cb67131d 0x8e631280010c8a 0x245a32ec585122d 0x4d40c781011cbe)))))) (q (q (q (q (q (w 0x338c49c857505a2 0x285405289e51576 0xd6c6fa418f83de 0x2ea42d583cd0342) (w 0x3d40808917071a 0x2d9c4c7818f0c72 0x189411c8a15014a 0x4322897309c2)) (q (w 0x12fc5778a50831f 0x63c64d4239826a 0x10720c7c0011456 0x1c40b2435b85a2) (w 0x19a609a89388c73 0x32ac66c835b1351 0x2854671893916fa 0x1cf60388b588da3))) (q (q (w 0x8ea3dacb0f12e5 0x28c40c7423b8d86 0x8dc103418f8002 0x2ea465582b11352) (w 0x14dc49c46c385d2 0x26a41fa83f31a46 0x30545b588470f7a 0x4046048c730b0a)) (q (w 0x1b442e286c3122e 0x25cc19784e103de 0x14de30f8a310c8a 0x1f6c6a4891507ed) (w 0x187c3ff880314b6 0x972361c2d103de 0x1f761a086c31066 0x1c8439d86ed0d91)))) (q (q (q (w 0x1f7451f89a90762 0x19144b986410a6e 0x27943368a211462 0x19144f2866d0c96) (w 0x36343be45379462 0x4d460e85bb0b8e 0x429b818e8c97 0x1ef421c85748a6f)) (q (w 0xcbc36885c50b0a 0x28c432289730202 0x1b460a283308873 0x24e43fc82e719c5) (w 0xd04168864b05f2 0x192e08084e10432 0xeac3258a5d1351 0x19144b98439147e))) (q (q (w 0x28c41c58365031e 0xe1c4c7838d122e 0x229a21cc0010a6e 0x24e229bc1990112) (w 0x35144d4823706b6 0x1f4a325c2e91af2 0x372449c89a90bae 0x33323eec3951562)) (q (w 0x187c751864f14b6 0x1084510464f89c2 0x192c51f864f079a 0x421c818f0f6a) (w 0x32142b9880c8c97 0x193e11a862507da 0x28844aa8df515c5 0x3844b9464f8c9e))))) (q (q (q (q (w 0x63c325898f0c9e 0x192e0008a310872 0x285466c87dd1a1d 0x193e11a841718e6) (w 0x1a412587f305f1 0xac4669821905a2 0x29741e889a9046e 0x28843278a3f0842)) (q (w 0x263c08084e10efe 0x108432289728843 0xe341c38d35122e 0x192c1b2838b06fa) (w 0x45188439031e 0xe2c1d5823a8003 0x1c24510418f9a6a 0x10865588f208477))) (q (q (w 0x37d221ccc7b1315 0x1a8c132464592aa 0x198433189e48c97 0x5f404f88b48c9f) (w 0x1cf204fc1a1034a 0x1b0c12e417d80f2 0x1dfe1dc88a88e7b 0x291a3eec55b0c39)) (q (w 0xee61dc826505c6 0xbda3f3cc310c2d 0x45462547ef83d2 0x204e2b581889023) (w 0x8a419c0610495 0xa6c40d4023826e 0x206e3808b4a8537 0x270a420c7191991)))) (q (q (q (w 0xf6c48248458a82 0x13e61e384f890af 0xa0a082c32f0209 0x1c14307428387ae) (w 0x22be3908e3a8c1f 0xa4a103c341040d 0x16445bc42938682 0x6561eb8194917b)) (q (w 0x28ea1ebc3411d19 0xf74310490587b2 0x2d600580b487bb 0x1b0a310c3d91939) (w 0xedc40a46c38682 0xfde0f783f6902b 0x358a407c709101d 0x19d4206491d8682))) (q (q (w 0x143424186371cce 0x168c3ae854f0de2 0x18de3808ccf0dde 0x203212ec34104b9) (w 0x1a141ee480d87da 0x2d622f80b487bb 0x14121fbc34107ed 0x1d0c325495387da)) (q (w 0xe04325c7610ec6 0x25564a489ac8703 0x270e5c087db07ed 0x2a1a4e6c3a1150d) (w 0x177c1b14a1197aa 0x2144761884686c7 0x29266f7864c9477 0xd60b7803508a1)))))))) (q (q (q (q (q (q (q (w 0x130a3f3c1c10fcd 0x36cc3f38d7f0bce 0x59a3f3ca1513ca 0x8642964a8980e6) (w 0x241c080897e8a5b 0x185c26883629553 0x35246cd4ab38c3a 0x2af642e8859100e)) (q (w 0x2d42561c1790339 0x7fa562c11109e2 0x16c47494ad38762 0x2b86019850e95b7) (w 0xe04577c2bd079d 0x324c0694b1d871a 0x23c09181a49647 0x165c2d38d3c9657))) (q (q (w 0x166c2d688b49687 0xa7614e82649697 0x1bdc3a082431169 0xd9c1b689b08487) (w 0x2d4623d840c969f 0x36d219fc2e3067d 0x1aac1ca86590df6 0x148c5808a570822)) (q (w 0x1c945308a910a3e 0x2d4e0888c628cb3 0xf7a088c11116b1 0x1024202800d001e) (w 0x11141f58b2896bf 0xf6c28e43eb888e 0x125c6e043d987b2 0x25f62918b0112fa)))) (q (q (q (w 0x2c0428f829714ad 0x7a40c1497d92fa 0x2a444be418383de 0xb440c141e994c2) (w 0x17ea0c1c3130192 0x147a2fdc45508b2 0x2ca62e7897d89ce 0xcbc3c187b3020d)) (q (w 0x1e0e2748936820f 0x1ece1cf821317e9 0x295c3b98cb10a39 0x129e03b84a68ee7) (w 0x18aa49bc1371a9d 0x2400783e307be 0x70445584d1001a 0x15442d188d90c3a))) (q (q (w 0x22c458982fe8c57 0x22a66e488a89627 0x1d8c3a186a30841 0x3f43c744218ec2) (w 0x18ac50a474381ee 0x9343f982fe96c3 0x5b40b4805d01ea 0x155438b8afa8fe7)) (q (w 0x2d3a5b0cb6116d3 0x2d844fb47438e86 0x2d844f681e30002 0xb4434741e38002) (w 0x6345ab8ddc969f 0x2a1c5b0c42f0ffe 0x4d416882e9046e 0xf4c1518d3496f3))))) (q (q (q (q (w 0x1c845694b7d87a2 0x1a4452d8f0e972f 0x1bc437983f897df 0x2a1c5bc868a87f3) (w 0xb442dd893903ae 0x8dc5e98395076e 0x2b4c36081ff1352 0xba438e818f16ba)) (q (w 0x7fe0f78c8f122e 0xb5617f82d51049 0x208a345c4ef0a19 0x3f41fb46c18432) (w 0x2d5c3ed8d491bba 0xd0416887ff1006 0x38e0c780e2904b 0x182a0c7c4a10da9))) (q (q (w 0x29b62b9875b14da 0x147c26f88191371 0x4d454388051802 0x1b5425081d29033) (w 0x2d2c3ad86bf0172 0x72c2b5818695a7 0x4341ef80b303a6 0x2de62868e650a22)) (q (w 0xac432282071441 0x109c26284b2983b 0xf7c70886bf016e 0x1d042868e65116a) (w 0xe043b08b210dee 0x16c44148e93158a 0x21bc53640b78e16 0xd045438819100a)))) (q (q (q (w 0xd942e2870b0742 0x75c33289730aea 0xe3448b8a3f1272 0x34d435c837d1bea) (w 0x12840c381d08703 0x2b4c05c86d5027a 0x2e62cd8b4b0eb6 0xfc4209857907d5)) (q (w 0x12fc13784450c16 0x3c40e541d180d2 0x844194812916f2 0x76c0e840f1855e) (w 0x1e0c07880af11e6 0x299c5308c4910de 0x1a3c3f887f70ff2 0x198c4f2865b1442))) (q (q (w 0x26a411b82d10172 0x2ac463889731956 0x245c6fa86b90702 0xe341c5837d1a6a) (w 0x272c174870b06ca 0x2e651f85c51462 0x3f477240f1961e 0x1ac444c87870f2a)) (q (w 0xfc36c87750532 0x6f4291851f0932 0x2d5c3e48c0111a6 0x2014403817302ea) (w 0xd04543842f0ffe 0xfe16883a1026a 0x3c40e8c9730aea 0x24e405b891703ae)))))) (q (q (q (q (q (w 0x272c30285190bfa 0x190451f85c51462 0x16c421040b78172 0x2d411740f18e16) (w 0x1bbc37a84a1093e 0xecc351875f0daa 0x1adc65583cf1562 0x93419e860a845f)) (q (w 0xabe09a86c08533 0xcf64d482371d7d 0x258a1c0cdf507a1 0x4d429182af082e) (w 0x12fc4ef43eb94c2 0x32ac19e442791de 0xba44b980011572 0x306c543433d8b8a))) (q (q (w 0x9224cc3a1026a 0x2ac07e83f100ca 0x1ea43c8808b03ea 0x5dc0b984530e52) (w 0x9425d89a6804b 0x272c65b86ad16de 0x3124530828d1462 0x300446888591a92)) (q (w 0x217418b81bd0376 0x75c2e284170a46 0x87c1648ba9122e 0x148c42e8807065a) (w 0x26a416883a1026a 0x105c2e28d3513aa 0xb241e980011572 0x742012c939067a)))) (q (q (q (w 0xe3448b81d70cca 0x28ac2e28a311396 0x17140eb803e80cb 0x6940188e10807f) (w 0x3a4c08c8b210a2a 0x137c01f89170b62 0x2a1c4028c010a3e 0x1c2c1d08341026a)) (q (w 0x15d42e28a311396 0x24e401280650aa6 0x9449c80650f6a 0x2ac41c04025947e) (w 0x1961c5837d0063 0x3524714408b804a 0xe5412e8abd1006 0x105c60e8219079e))) (q (q (w 0x7bc14c40ab8b8a 0x28840ed84bf00d2 0xac4166864511e6 0x2d2c0558a2b045e) (w 0x3c421089170ae6 0x25cc4d482370116 0x46388ab91956 0x28fc2e282e90e16)) (q (w 0x3b5c3f84025804a 0x22e16882190d1e 0xf12055c4e708a5 0x251a0e8c25904b6) (w 0x1c5439c83ab0d46 0xcf609a852c8533 0x14321e2c3410605 0x1c2c3ae8e671c22))))) (q (q (q (q (w 0x131620b84988967 0xf144bb891f12c6 0x1fc41f5892889bf 0xf14168868f0116) (w 0x289c01f896c8117 0xfe68989331222 0x289449884c513b9 0x1316656875e87d7)) (q (w 0xfc26f808b07d5 0x22e28c8de1078a 0x1bbc262837d0701 0x1d7c5f787fe8703) (w 0xfac1b2825d03de 0xf1401f808b09be 0xfe28c8de10dde 0x21cc07a87c10a6d))) (q (q (w 0x132c5368e3511be 0x364c14682ab081a 0x1d6c1e38d3514c6 0x26942b9832f06ca) (w 0x16b44558eef091a 0x75c33a86ef0966 0x9ec3858b351202 0x126c2aa8eb50de2)) (q (w 0xe041ca803f1246 0x198419785191bc2 0x1bc413d870b166a 0x155433a8eb50dde) (w 0xfc032849a807f 0x1c2c75a86ef0cd6 0x1e7c6098ddc807f 0x79478788850fbe)))) (q (q (q (w 0x19610c82d103de 0x2a6c56580630f15 0x24dc3d9826d0732 0x1945fa82491b02) (w 0x8641eb8207104a 0x7bc18980c905a2 0x22e1478aca80c7 0xb440328d390d1d)) (q (w 0x2c643d58c5e83cb 0x1c2c2d88e9884f7 0xca436e8a48851f 0x6346ee438198a2) (w 0xf1e61182fe831b 0xdf469a8df508cd 0xfae10c8b1886fb 0x7c60f883f10c5d))) (q (q (w 0x2c62233cd350c95 0x29845c085231ac2 0x34d4587449b882e 0x132e1db85f6898b) (w 0x70224cc5d70931 0x1bbc75a44df8aa2 0x17f61588ee28bef 0x8641f58d491a15)) (q (w 0x258c032897e8c97 0x22443cf81e48d6f 0x131c2f4861a8d73 0x1f7c10c84fc8d7f) (w 0x1b0615e8d3489fb 0x2e62078c38d01e1 0xe8409a8a7f0882 0x34c1428e2c8883))))))) (q (q (q (q (q (q (w 0xe1c1be8f008deb 0x8de655823686fb 0x31aa3aec07d08a1 0x22c23afc3af028a) (w 0xb560f7868f05aa 0x28da3c3c06b02c9 0x1ac21ecc3d90f06 0x290a3d4c76d052e)) (q (w 0x1eae5308a9114ae 0x289a3dac12f1425 0x1aca40cc6831a2e 0x345c58c87e1052a) (w 0x641fd42959032 0x241a1fdc445087a 0xfac4bf46b395b6 0x256c4bc8989130e))) (q (q (w 0x269e037889c928f 0x25a44b9803f12b5 0x1ae635c83ea93ab 0x1d0e6ee87430d1d) (w 0x1ade4ef86b713b9 0x19f42aa8949007d 0x28342fb86b89427 0x25244ea8a13141e)) (q (w 0x17de385867d0aaa 0x1adc03186910d65 0x27744f0896313d2 0x15544a485f713be) (w 0x12d41be40638cfa 0x16b46a286090eb6 0x342c25989210ae6 0x171437786f110de)))) (q (q (q (w 0x86475a888f1a92 0x256c4b089471326 0x25240318989130a 0x1c2c2aa8b351156) (w 0x1da401f40638cfa 0x2cd44cf897912aa 0x295a01fc70b0aaa 0x233c7578a430636)) (q (w 0x223c6a485c51802 0x25fc4a389930432 0xf144a486cd130a 0xfc031830318ee) (w 0x19f43858555166a 0x18e14c86c8807f 0xfe56f862b007d 0x76c034834b0c21))) (q (q (w 0xac416688f3097e 0x108448b8b4b045e 0x2dc05c85c501e2 0x1c2c0ff8025147e) (w 0x27944b9898f03de 0x25cc11b8a21007e 0xfc5b48a1515be 0xfe2eb8440804b)) (q (w 0x14ba012c62b0049 0x2daa05bc5e30a86 0x7bc1f689450dc2 0x7fe03c8a1e8173) (w 0x14ca117c527170d 0xfb46e2423787aa 0xd2e375852e8533 0x36421becbc70a05))))) (q (q (q (q (w 0x1a0c0f78ab51706 0x10861b88c1687ab 0x232220c21312e1 0x11d434b447988f2) (w 0x14d42f984328967 0x1bcc6be45278a66 0x2eac3ac45f38dde 0xdc4080859105f2)) (q (w 0x1ace2eb8cee8bef 0x30a435bc3791be9 0x28f235cc7c71a8a 0x319a183c001060e) (w 0x2d8a364c1010ade 0x35aa3adc1ed07de 0x165c30b49478546 0x2586077843292ab))) (q (q (w 0x1a8e351838b0ec5 0x1d8e4c080011305 0x36aa4b8c4250a5d 0x12a436a49d587da) (w 0x17842a189709427 0x150c2f084c292e3 0x287e3318ef28987 0x5ba11ec7270479)) (q (w 0x2251bc1270102 0x52c0a08a3719a2 0x16ac2d385471c92 0x40460a45978b2e) (w 0x4443c887110be 0x52c42188771146 0x134469e40118282 0x185c2ed81c11bce)))) (q (q (q (w 0x134445a45ab8a8e 0x176c0e08de71d66 0x165c421c5470c2e 0x29262648d7e946f) (w 0x151c30d85e11afd 0x29242cb4a6d9d66 0x29b442184fb1d66 0x48451b45979086)) (q (w 0x151c2d18b430bc2 0x18ac2d545a38b2e 0x4822cbc5970b46 0xe1c32241218bc2) (w 0x165e2cb8ae316ce 0x5742198277001d 0x83c3328d3f024e 0x96468c85470c56))) (q (q (w 0x165c15c8ba9128e 0x168e3728aac841f 0x169c2d5c4d11bcd 0x5045ac420f841e) (w 0x151c10781691b46 0x2ec758420f9d66 0x151c15c8947041e 0x176c4aa40bb8b2e)) (q (w 0x165c05d84c4841f 0xd2e372834a8177 0x2ee2a38cd10175 0x2fd205bc71f016d) (w 0x249c78088250742 0x17945b38d1d0432 0x287c78c8cd91e0e 0x397c33c8e2b0cda)))))) (q (q (q (q (q (w 0xf8c6e780b71aa2 0x24007800d1dde 0x83c05d8d210986 0x2ac205bccab0a8e) (w 0xebc57b40bb8716 0x130e1b787ee841f 0x194a262c71b19c9 0x9e4132874706aa)) (q (w 0xec460583d1079a 0x1ab439487a286ab 0x2ad4706821511ae 0x1fdc5c08d650c9a) (w 0xdc4399868f0fe2 0x38dc29245978c3e 0x99c2cb86e11cee 0x30cc3d283951b92))) (q (q (w 0x27bc12f861f03de 0x25946bc86ed06e2 0x336459a89090cd6 0x26cc2ad8c0f0cee) (w 0x4c094871b13e6 0x105c09f814910ca 0x19844f8867513ae 0x175c3e289810e96)) (q (w 0x514495814d13d6 0x165c54089ec8b2f 0x1f144c085d70e66 0x514495814d13d6) (w 0x37d22cbcc0f1212 0x30cc1e885a785c6 0xec46bc825f1d9e 0x1d2c2cb865393f6)))) (q (q (q (w 0x303c33087c50e36 0x1d1e65589f88b2f 0xb141e845978b2e 0xee636883af0772) (w 0x303c48486cf0ca5 0x1d2c3e289810e36 0xee449586610e8e 0x2cd43768d008773)) (q (w 0x194e38d855b0cee 0x165c32983b913d9 0x33a41e643b98cc2 0x139c2e78a428b2f) (w 0x1b4603b89a68b9f 0x1d1e2f885ed1e01 0x9743d2cdef07d5 0x210e2a3861a8fdf))) (q (q (w 0x53442281f30a69 0x7ce2a084ed0e4e 0x123e24784150879 0x2f4a432c0fb1465) (w 0x168468f48d78e3e 0x172e2e58608924f 0x210a4a3c2cd07a1 0x150429748438bc6)) (q (w 0x1fc44e187f692ab 0xf5c12449a785a2 0x270e2d2850e9367 0x185a50fc47d0c2d) (w 0x28de2ed8a338b2a 0x29262a3814716fd 0x29b61e68b5507a5 0xec477386f90671))))) (q (q (q (q (w 0x27241e64a7f8e2a 0x2a063be83d11393 0x2d24e1c5511385 0x178407740b58bd2) (w 0x2ad62ed80ee955b 0x1d4c36c86d710a5 0x42c08d887490a7 0x2a7608f8a9c958b)) (q (w 0x21d6039806b10e9 0x110c235841b10ad 0x30fa235c3ed088e 0x1e6417e86db0dc2) (w 0x1b261b886c88db7 0x2bac52d8a2909fd 0x28a667985128f33 0x2b82569c21918b1))) (q (q (w 0x12940664037806e 0xaec6744adb81ae 0x474015816e95bf 0x2bde2f78e1c95c3) (w 0x2c3e10c84170701 0x2d0e2e184b718d1 0x2d565ee82e304c9 0x12a625484ad0a61)) (q (w 0x2d9e2d7859d0011 0x21fa5b4c61f1289 0x15a40c44b6b8b42 0x2dbe1b484408313) (w 0x2da25bccb4d1be9 0x176c70e4b6983de 0x2e0e2ce851096ff 0x187c65982191711)))) (q (q (q (w 0x2e1c1f889a6970f 0x270a5c4c2d10d1e 0x1c0411d49c38232 0x2e662f28dea8477) (w 0x27ea104ca530411 0x2902529c9ed1806 0x15545c78a190c6e 0x33e42924a5394a6)) (q (w 0x8646858abd1a92 0x4d42eb8cd912ea 0x19ac5114abd882e 0x28b410c827b178f) (w 0x25d44f3872f0e2e 0x219c33d807119b2 0x359c02e810d164e 0x18dc2ad816d02d2))) (q (q (w 0x19c4511467b89f6 0x2af419389e7104a 0xe841688cd912ea 0x50c49d8677157b) (w 0x1c5c33d8a2d0252 0x156c710872f1412 0x13ec593860514a6 0x246408e810d10ce)) (q (w 0x26d2593c6370232 0x368c0b78511005a 0x240a4dac5a51386 0xf7c22780eb1452) (w 0x29640b48da302de 0x13c46d183e281d7 0x32d446340eb81d6 0x2642075c0eb15c2))))))))) (q (q (q (q (q (q (q (q (w 0x19cc187893b157a 0xf7c2678a29027a 0x368c0948919089e 0x144c51689b51b16) (w 0x1bcc38b8b270cf6 0x28244d58a630de2 0x294c7108b350e5e 0x156c30284fb0c6e)) (q (w 0x19ee38a8cce889f 0x16de22a845f0b6d 0x3c02514c5c51bd1 0x294e2b284a108fa) (w 0x3c0252cc6f1199d 0x389c30b84c70b2a 0x2af62ad8b6b1e0a 0x216e38c885b1c41))) (q (q (w 0x185c30e84d11a81 0x261c39b898295c3 0x2af44c0866b10b6 0x156c0d38ae10ae6) (w 0x137446e8069096a 0x19dc4ad84d712fe 0x261c406898890b7 0x19ac6988b278cc2)) (q (w 0x216c2808bef9306 0x2b844ad89810ae6 0x69c2ad8677157a 0x3acc227876290b7) (w 0x16a453d4abd9322 0x4540b3445988b2 0xab615680be94f7 0x2af2570ce4f194d)))) (q (q (q (w 0x11642cc4abd9636 0x260a22cc007022a 0x1ddc40686510696 0x300c66786e71302) (w 0x19ac4c3855b0e2a 0x19dc4ad897f000a 0x260a2ccc6611312 0x333c2f18981101a)) (q (w 0x19ac4c387150b32 0x262433b895b12fe 0x186446e45998cc2 0x201405f87c918ea) (w 0x121c19581eb1b26 0x8641d088ff0912 0x17844bc84591e02 0x262c4bd8e2103c2))) (q (q (w 0x359c0948013000a 0x256c42d89210ab6 0x262430f867719b2 0x1ccc33589870cc2) (w 0x2af42b985991326 0x11662b28a530b76 0x203438d8ccf1301 0x216c4c389831096)) (q (w 0x1bac6ad45998cd6 0x1c647108cd108b2 0x19844ad89890b32 0x25fc2b980050cee) (w 0x116633a855b1ace 0x399a2ccc87f1e01 0x294e22c855b14b2 0x164402e8bc311fd))))) (q (q (q (q (w 0x156c270880d19fa 0x256c4bf8abd130e 0x30ac33089890cee 0x19d42dd8a531302) (w 0x176c2cc4a538cd6 0x156c52989830bc2 0x116622c8e7d08b2 0x25fa2ccc55b10fd)) (q (w 0x198433a8989101a 0x2fbc070895a90ff 0x16642b985a11302 0x178c2f38f011306) (w 0x16664c589930bba 0x2604070887f12b5 0x1e946984a539316 0x1e9605282190ace))) (q (q (w 0x1e9452cc67712b5 0x25e439787171312 0x1c142d08b351a82 0x19ac4c3855b14a6) (w 0x5b2529c5730b32 0x19d40088abd9722 0x1c642ad86770cc2 0x26043b484590626)) (q (w 0x19ac39786eb0b42 0x178478085a90b32 0x260c38c855b0aca 0x3e455e401194a6) (w 0x25e40a68a93192a 0x1cbc37586ed0022 0x156c52989830e32 0x19843d289888023)))) (q (q (q (w 0x134478085db1306 0x19ac4c3861d0382 0x248433b895b0b32 0x462ad801110b6) (w 0x271407cc6610ca5 0x4622c801112f2 0x185a2ccc7050d15 0x228a345c55b0022)) (q (w 0x1bac29980ef0282 0x11642ad87191c42 0x1e944c940118022 0x1c1459a8c0312f2) (w 0x444c1880d1302 0x19844c4868b0ae6 0x19ac4c3855b1a62 0x216c490867712b6))) (q (q (w 0x36042748e868023 0x2c6c710445985b2 0x1e9600889848d17 0x216e33b866b0049) (w 0x14643b18d31086e 0x1a2c4c147639322 0x152c4c1468b8ec6 0x2fa3b1c98101c2)) (q (w 0x34c06b86bb0092 0xed414382850daa 0x2d141e983d10756 0x12fc46e88a3859a) (w 0x27160088985096a 0x223c46e8c1f0405 0x1aac3658ca71146 0x182c5e7820294a7)))))) (q (q (q (q (q (w 0x23fc26a81d711ba 0xed43528da10daa 0x1de42dd87470756 0x24842488a530eee) (w 0x1bac0f08a8d12f2 0x260c2a58e210dce 0x26042c18c2b101a 0x261c4c489c51d0a)) (q (w 0x10dc345866b0cc2 0x1c544ad8011130a 0x904456846a938b 0x20e460f88cf122a) (w 0x352418a8a5b0f32 0x329c5708889111e 0x13c29343158c3e 0x149e0a3816d0a6a))) (q (q (w 0x309448a824108d5 0x2bac52d8799179a 0x248453488cb119a 0x25e418a86ad0a4e) (w 0x152c71086eb03c2 0x27144c987331316 0x444c285830e32 0x2604615895b0d16)) (q (w 0x261c30f84370a7e 0x90633084011312 0x260218ac5831679 0x19ac4c383151d0a) (w 0x27144c985c50d16 0x19844c482411306 0x293218ac011130a 0x3abc6a4831b119e)))) (q (q (q (w 0x864335898707d6 0x262418a871b12f2 0x1714345895b0cc2 0x9044c18011130a) (w 0x263c08789c51326 0xc562e287bc8483 0x10062c184e10d19 0x9064c782411a61)) (q (w 0xf42235c3b51531 0x1822293c7150922 0x24862c1868d97c6 0x20524e2c2d70881) (w 0x169c1e54a8d8bea 0x1c542488efc9533 0x1dda570c98f157b 0x228c26a86cb0e8e))) (q (q (w 0x1b844038da88e8f 0x294c27588370ef2 0x237425f806904de 0x1b9c4bc82190e8e) (w 0x30ac2a58e2103c2 0x19843358989130e 0x23fc2c587150482 0x43c4ad868b15c2)) (q (w 0x261429f8981086e 0x263c698898f0022 0x3864c580e08023 0x3844ad866b164d) (w 0x263c345859112fe 0x260c4c08ae111fe 0x387c4c7855d0022 0x21fc4c040e1931e))))) (q (q (q (q (w 0x19dc4c3870512b6 0x1a2c2c5866b171e 0x263c0708ae111fe 0x263c3d280111306) (w 0x38634a8b2c8023 0x1a543498bf104c5 0x29ac46787530eae 0x22444448d49100e)) (q (w 0x2324456810f8e66 0x260457588cf0b06 0x212429f88891a92 0x19ac29589871306) (w 0x262c4bd867512fe 0x263c34587330482 0x98e10c80111326 0x22240878aeb1191))) (q (q (w 0xb640f88c10821f 0x2b640ef8d650d2a 0x138c423884d0d12 0x3844ea41df9192) (w 0x201c6b2832b1c1a 0x38630f8851109a 0x296c52a81f110ad 0x309437083290ffe)) (q (w 0x14d409481df01c2 0x43c32684110836 0x1cbc4c086eb0b06 0x262c4bd87190a7e) (w 0x1a2c4bf82190e66 0xf6405540e18c3e 0x30040f88e0d1486 0x3b5c757888f10f6)))) (q (q (q (w 0x3844c185c507d6 0x25fc33589870c3e 0x98c35686af0cea 0x1a2c4c5897b0432) (w 0x444c98241131e 0x8da008c98f0d9a 0x260a055c3af02ae 0x26042c1880d03c2)) (q (w 0x25fc4c48705130e 0x19d43308b350cd6 0x263c345801112f2 0x464c78a59046a) (w 0x1d8c070c98f0aaa 0x43e4c780111316 0x29320efc3651451 0xaf4674423788b6))) (q (q (w 0x1b32120cc211a8a 0x261c2a58983101a 0x3844c085830cd6 0x256c008898f0d16) (w 0x460088b0b021e 0x38668d8adf13a1 0x464c780110f49 0x43e39383a7067d)) (q (w 0x98e15e8d350c89 0xcfe70d8e3f0865 0xe9e0ab87270a71 0x1032156c4b10559) (w 0x11ec22683d98e1e 0x2552226c50f0a22 0x1104194445b89da 0x116a258c6e109ca))))))) (q (q (q (q (q (q (w 0x29d452f445b8e46 0x3872251c4a3093e 0x191638c854b028e 0x5b2344cda51c25) (w 0x11544df46cd828e 0x1aec2f888d68e8f 0x1e963d487708ec7 0x12dc3b684970879)) (q (w 0xf4211476d8b92 0x182201ec43d088e 0x16ca223c5c9096e 0x1ce46c445c98e3e) (w 0x3a423d4c71f0b92 0x54c19d48378862 0x278a43fc72705ca 0x263462148a3859a))) (q (q (w 0x235e2e286ad1486 0x271a440c11d1101 0x33a41e448dd823a 0x324c6748c3491ff) (w 0xaac5e949558576 0x1c2c39f877b1d2e 0x1cfe15480be8e17 0x1086399858b0841)) (q (w 0xa724adc1f90a21 0x2dca14ec35304f2 0x112e75585350896 0x235a14ac6410529) (w 0x148c1f884e71b62 0x222c706862f1486 0x232c4668a5b1792 0x14ac20b861f0b8a)))) (q (q (q (w 0x235c1f8801692f3 0x148c706804109ce 0x25e458c8a431a2e 0x232c52d85c5082e) (w 0x23344458bcd1792 0x315c55c40178c3e 0xb6a020cbc90c8e 0x7c06d83490642)) (q (w 0x140c41d875705ea 0x13845288583083e 0x1ccc1978ab90c92 0x232c5358aeb0b8a) (w 0x2334020888b1792 0xc8417682da803f 0x1d5c1fa80db0692 0x107c31785031076))) (q (q (w 0x7c2708a510b06 0xcbc0208ab90c92 0x296c57585c50e66 0x222c5e488cb14d6) (w 0x41200fc61f119a 0x36c17683f50322 0x140c41d84ff0eae 0x3b645288583083e)) (q (w 0x2bac55c864d09c2 0x222c5e488cb14d6 0x187c468886f119a 0x7e2e28733003e) (w 0x190400f8819002d 0x7e466888b065e 0x141428184730505 0x37246228c368083))))) (q (q (q (q (w 0x44b341058e22 0xec41e4419192ca 0x30ec08088bc8507 0xbb65358bb885b7) (w 0x275c4f38c3b120d 0xd2627086c88643 0x11ce4fb8001140d 0x18be086811d08b9)) (q (w 0x191e2ca85a11e0d 0x2d620ffc55303fd 0xdd2324c10d023a 0x50c3c34375868e) (w 0x195421985348f0f 0x10f20acc1590e4e 0x1f8c249869707e2 0xec3c543f18d06))) (q (q (w 0x13a455183f10926 0x382c291851d09ce 0x1fac54d8601112e 0xee5488a611362) (w 0xfc652682971c15 0x124e2ca85a11169 0x191223cc27508f1 0x96c06e44e98bde)) (q (w 0x1961a0806481bb 0x83a300c54d1605 0x1c14227420f82ae 0x19162798ab4889f) (w 0x1a72251c5f10945 0xeb408246558aa2 0x1a763808d96820b 0x26ea3d9c3410f65)))) (q (q (q (w 0xdc416d48198292 0xdd6340837485b7 0xfda1acc68306b1 0x2aec3f343f785a2) (w 0x18e38080628fcf 0x2d0a41dc3411711 0xfb43cc488b8826 0x22f67558ed48f33)) (q (w 0x1d6a0f2c34103c9 0x75429b475b8206 0x60e1a081828a6f 0x12c216acb5705a9) (w 0xa7c05f43db87b6 0x2692067c0d7019e 0xa7e34386850872 0x10e6715856511b1))) (q (q (w 0x21da258c4550b71 0x8f61f083e3047a 0x1a1626884c71a39 0x912262c6ed0989) (w 0x52c44e42459b3e 0x544a246878282 0x2f9c12489a70032 0x187c168821907ae)) (q (w 0x514329401583de 0xd944ee80151332 0x19846a2866b13be 0x25fa46bc96319b2) (w 0x241a46bc8d70d72 0x22344d8857b03d6 0x193420f878f0f16 0x20e46a4891505ae)))))) (q (q (q (q (q (w 0x200c35686af14b6 0x175c2b38d0d0ffe 0x116449483a1026a 0x13844f3873311ae) (w 0x275c379861f0002 0x1cbc59889dd0432 0x19ac66c89630c1e 0x156c4d789e10cee)) (q (w 0x277c3838c0313d2 0x314c39789990e2e 0x107e4bf87070ab6 0x11662f28a1f0a01) (w 0x359c0b6804f1731 0x159e0a38a490a8e 0x2fa238bcb1b0e5d 0x14142b9857d120a))) (q (q (w 0x138451a89e71516 0x177c519450593f2 0x1ddc22486508afb 0x1e4c66e8e3f0e8a) (w 0x185c713847d0946 0x11262a285e30e2a 0x19462708ad71ab9 0xd2a46bc67712e9)) (q (w 0x13844a9490592c2 0x258622789f8922b 0x15cc2d48b171231 0x4a42248a090c3a) (w 0x1e4c2dd87150e2e 0x27e42ad85e70bba 0x179c2ee879309a2 0x1ddc3658e2692f3)))) (q (q (q (w 0x1c542ad8b8f0dce 0x258427d89790d97 0x2dd433a850492c3 0xbec3f887f914c2) (w 0x3644a189ab05a2 0x28240528919024e 0x1c5c33d82e90892 0x1e143768d670e2a)) (q (w 0x5a407a88d7171e 0x1f7206cc9610ab6 0x1e4c06c85a908da 0x5b436585e70bba) (w 0x25842ad88d7046a 0x140424f879281b3 0x156c52484e908b2 0x51426285d08893))) (q (q (w 0x1344263879288b3 0x19ac39b8a22898b 0x12d446b88f500d2 0xb4476e44e993ce) (w 0x35c46b7899106ca 0x282446b80a509d2 0x27e46a589190892 0x177c30b85730afa)) (q (w 0x13a626b855b098a 0x73469f80cb0179 0x314c2148d5310fa 0x15f427489ab028a) (w 0x117c2ef8d4b1cd2 0x28b2065c55b098a 0x19c43338a23182a 0x10a606c8a4111ae))))) (q (q (q (q (w 0x4042148e4b0f79 0x282446b82351322 0x27e42b985bb0892 0x1e4c2d489190b42) (w 0x187471385df0bd2 0x11644d5855b0196 0x198451644298d72 0x211c5308a43098b)) (q (w 0x15cc2dd81011516 0x27e427085a91232 0x168422489e71412 0x389c2ef85e90f26) (w 0x13a62ad80cb0c3a 0x10a42748d710d15 0x1f4719803489d3 0x2b4427486710cce))) (q (q (w 0x32c713861d0852 0x180a01ac55b0892 0x389c30e85650962 0x1f2c21d40cb8ab6) (w 0x174438187851446 0x2824270835b1356 0x36452088d7014a 0x113c4fc80351276)) (q (w 0x394a1adc67513ce 0x15cc3fc84298dba 0xb4430e8ddd128a 0x26ac51187cb09a6) (w 0x2a4c38187850f26 0x1c64597812116fe 0x394073899106b6 0x2040b480f50216)))) (q (q (q (w 0x29411a80070016 0x156c22789f911ae 0x359c43340e78cea 0x1bac22585350862) (w 0x39c2ad8719165e 0x1eb41d089c081cf 0xd6a090c93b1356 0x48438d871718fe)) (q (w 0x2940738a091a5e 0xd406c8a4111ae 0x39e2ad844f13f2 0x1e145118ca50989) (w 0x34bc09085d10e06 0x290446b80a51412 0x113c4fc803501b2 0x39c094867513ce))) (q (q (w 0x1f2c45d84c48863 0x1c0c3c289ab1446 0x39c2188b2f029a 0x27e446b80a500ba) (w 0x3af2073c675089e 0x5b40b7812901ea 0x2a4c4d583a105a2 0x1c5c37586ed0f0a)) (q (w 0x29411a8719165e 0x24ec06c8a4111ae 0x10c6073855b006a 0x1c6c38b846106b5) (w 0x10c45048d2f0242 0x29422789f901ce 0x364520855b11ae 0x1e453d4035806a)))))))) (q (q (q (q (q (q (w 0x39e1a78b6281b3 0x279a090c2191db5 0xd451e434f8cea 0x4fc172894286b7) (w 0xfd61fa89a68863 0x360412480190081 0x1fe453387db16ea 0x2d8c17d87f10fee)) (q (w 0x138416882690432 0x28f40f78bc68083 0x2f1a21dc99112ea 0x26444ba8a3d0d86) (w 0x1f6c64882488893 0x3d41de8be70fee 0xfa43b38ed6889f 0x641fb446187de))) (q (q (w 0x1f6c23082490082 0xbec3f887f71702 0x4a43d6844f16c6 0x273c51a84490652) (w 0x9a44ba82190626 0x285c4c882d1078a 0x6621d84e106b6 0x3ec58786c30081)) (q (w 0x10ec00c812f1b02 0xb441e289750432 0x6651e84c51322 0x10651686611479) (w 0x9a62b9858515cd 0x288c134880d069d 0x25d4020835b142e 0x28f200cc019147a)))) (q (q (q (w 0x291a00cc0190cd6 0x20342624041875e 0x303c4f389190b0a 0x25d41ad8a170cea) (w 0x644d5866b1446 0x28f433b8019947a 0x27e401a805684d3 0x10d21a7ca3d04d2)) (q (w 0x1bf4682435b8cc6 0x183c51e44359102 0xd3e1a7826913f2 0x10ee0a5814110cd) (w 0x11262778595160d 0x10d421d834f1411 0x1c4c08f816902de 0x10d63898434869f))) (q (q (w 0xd3e1a785551479 0x32d221dc6e71bf1 0x1394363444f8dd6 0x1186284850309c6) (w 0x29f21afc14b06bd 0xe3c51e44b18742 0xd3c4fc82691412 0x13161c58c86869f)) (q (w 0x40416883c516d1 0x141636e8c2489d3 0x2e4a2c6ce0d0b1a 0x17141f845df89ae) (w 0x19c636e81f08ccf 0x143a33dc4131b6d 0x1bac482468b880e 0x1b2e34988b28d8f))))) (q (q (q (q (w 0x1c5e2de84e715e1 0x195e29c86570f01 0x2a2239bc4bf13e9 0x11bc3a94767822a) (w 0x1b2237c5870c12 0x143a036c2cd09b6 0x12ac410447b88f6 0x35423f80a28957)) (q (w 0xa7415480a394f2 0x28a14ecc450706 0x3802051c2590576 0x21d408d8117053a) (w 0xf4214eccb90216 0x2de215dc3cd0d6e 0xe1c5718d1904c6 0x19dc503447f8e1a))) (q (q (w 0x1c363998bc48d6f 0x84c40387df0489 0x1e062f38d14848b 0x1fa23c2c3730021) (w 0x185a2d3c3d10b4e 0x311400847938bba 0x11fe23f80108f7b 0x141a1c3c3870021)) (q (w 0x2ab400647dd95d6 0x14ec51b47e98c8a 0x219e2c289f89043 0x21d667489551e21) (w 0x118243ec59d18f9 0xecc67448d7888e 0x17c62f88cfe8767 0x271241bc14b106d)))) (q (q (q (w 0x1b645f242d985b2 0x21ac57583711812 0x24a2309c5830c26 0xec454748f58cea) (w 0x31c6578928920b 0x2aa2063c5bb0b8e 0x15746078ab70f8a 0x19dc0f783029277)) (q (w 0x250c16782fd0d92 0xec40638a510252 0x441b88bb1158e 0x1e7c53088c30f8a) (w 0x140c428884716ea 0x19ac48389dd1276 0x1574270871b181e 0x2d9400082690b06))) (q (q (w 0x482063cab71576 0x277c1588b710d56 0x19ac4ee86611dfa 0x107412089289277) (w 0x1b24483893b158e 0x4134827d078a 0x157455b8b6509c2 0x3c6c494427d85a2)) (q (w 0x9a41798321153e 0x23d2179c2d10002 0x3bf45a28aa91b32 0x9f416482f3158e) (w 0x160c2ae85550022 0x2adc55d800104d2 0x7c526427d96ca 0xdcc1ca8ac70b8a)))))) (q (q (q (q (q (w 0x9f433089df0576 0x9a455d866b13ba 0x157455b8b650002 0x31c4cc427d8e56) (w 0x2392063c55d04fa 0x2b741ca84dd0f42 0xbfc2d380cb0252 0x1b3c4ed80a50ca6)) (q (w 0x23d427085d714ee 0xdc402089d903de 0x78459b87330b22 0x241c55489e70dda) (w 0x390459a8c53158e 0xee438d8905181e 0x19844f0832f13a6 0x19ac4ee867712c6))) (q (q (w 0x250400a427d818e 0xc8610382f38562 0xbca1b9c0a5083e 0xbce4b18207078a) (w 0x37fc0ed81df1a89 0x276c2c18bcb1252 0x1bcc44689071662 0x1a7439789d713ce)) (q (w 0xbcc0088b370c1e 0x258c33089df06e6 0x77e33589dd0cee 0x13a417e87fb134d) (w 0x7bc4838aa906e2 0x3bf44f389d705a2 0x25243838705166e 0x2b1c56487150922)))) (q (q (q (w 0x277413e899903be 0x277c33b866b12c6 0x19fa063c0c70cc2 0x2afc158826d0d26) (w 0x81c10c8065002a 0x77e1a0873305a2 0x27e2063c675018d 0x2da213eca0904d2)) (q (w 0xbce1688ddd07ea 0xa821b9c7330f11 0x2182150c6ed0dce 0x19ac4f743f58bea) (w 0x130c5d58ea4883f 0x1d3c122883e8abb 0x269c09a868f074a 0x1cf434a81030652))) (q (q (w 0x187c03282f30d86 0xb4427081ef0432 0x169e2e28400874b 0xda414b80431821) (w 0x3ec0818bf706de 0x1ccc5148e710bb2 0x13842e285a71832 0x1b645fb46538b06)) (q (w 0x2cea33fc5c50bb2 0x13de3a285ed09ee 0x1a761b88591175d 0x328a395c5a11619) (w 0x72a3a7c7131b72 0x1cea3c4c1cf095e 0xd6c1ff473b9532 0x1154002855900f2))))) (q (q (q (w 0x134025833486b7 0x1cae2a6872a87ff 0x1dfa2a6c54d124d 0x1dfe1d781451ba2) (w 0x5fa3d0c3b107a1 0x33a46c2417f85ca 0x2a8a3fdc2bd1bea 0x1f14008483f8746)) (q (w 0x160c2c589088f8b 0x2d040eb880091cb 0x23d6014845c9003 0x42493c035142d) (w 0x231c267492999aa 0x26b44308922918f 0x21862dd85c50b8e 0x2cd249dc117155d))) (q (w 0x2c4a4a0c54f0e0a 0x2cca4aac1ef16ae 0x1fdc6b285830a0a 0x1312282c7f916ea) (w 0x1b7407344c58762 0x76c21040b98172 0x6260c4819c81cf 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,1474612),(10,314467903544854216182614892585),(11,63639366473739561333462656788430659650),(12,1134999473396310101),(15,948327659004351385512732008535),(17,215426352508435134311181918215),(18,9335079439123485098071),(24,12483657887),(26,138555177050236),(27,990910679572848773),(29,309073252423276170384538187657179788771233073170071596),(30,812187196989031197201966637124),(31,572004985190408223),(32,136901480038559),(35,130868802688602808906743815),(40,927845989125062799),(43,123159597981865),(49,140204713124086),(50,3984960646211910934569),(54,110511590088839),(69,3910970979345800421392),(79,614084758006532751171282772116),(80,815244451958202516),(81,57732664949665607428669572),(82,15099961385),(85,9076798002144061350047),(90,1013423726283423879),(91,16980386007),(92,2048733841840902444857131111055380),(93,139101040255135),(99,2039880),(100,1491011),(101,5152356036371258389071868858712220),(103,62871743390167550533894278),(108,972888030967939205),(110,95117487751301),(111,124824616379946375282081811),(112,12282208401),(113,140204713083111),(115,38388006895683748143276049),(117,1098997070629871764),(119,9076798002144061571207),(120,139102516404381),(124,136904298651798),(130,125906900672693),(131,3099179116718851145732),(135,968376736504135830),(136,9150544413602230616196),(137,711654512695975969),(144,272377942209133271887645114409),(156,25691666153878105062809606),(167,959367336615452819),(168,74961370777932934717628548),(170,74357461301979076927676551),(172,4381532852081860014237755643338902),(175,136350113390724),(176,7969952816526467080339),(190,136352931922057),(191,66196437080656958865965203),(193,421967749017621098016838501415330152333316),(196,547226323740560419559297925260),(198,6247232240250835160568904196268059),(199,1071986468653228208),(200,1139528367697362984),(202,262473514794756239832910438404),(205,1720444885033402430),(215,1116992766971650089),(217,12987079838376689066064),(218,118761685508244),(223,66497967581804913314947220),(224,123709823844559),(227,122607224676495),(232,1144019320927789214),(239,21104029996760417836185813808983744553),(240,9039940542793661210792),(241,139103723847767),(242,6247608631151459093943436681060393),(244,8376949633909195151592244694401028),(245,309521885785527021147976441885),(248,13134536697924534214661),(249,8486470664937690030214),(252,14564368470),(255,117111478468741),(256,118761551102085),(257,12101424440460393652241),(258,123709958062225),(259,38387195256937462955900969),(260,54407860731847339786010756),(263,118209782366367),(273,118758598549652),(279,977399330800853158),(283,314474552378729280099683065878),(284,16118796223202112717340385955648102417),(285,16980549732),(286,7969961794035753451574),(287,14056855885013754445856),(288,1302685),(289,76473819473161766634635465),(290,130868286256345334082248740),(295,14496718984),(296,123709957972125),(299,37480611392548597035008028),(302,11437445230550093045801),(303,1135011022027219100),(304,140204511649982),(305,16980418737),(306,12483674284),(308,138546787311701),(311,12101501001654058950673),(312,4990042280206309504225034221305990),(315,8302021240249378193558),(317,2089338279360887753965761592606728),(318,138552828133500),(319,9408956494009484419229),(320,1026941673467609245),(321,140200350507184),(327,139104999874717),(329,886396201694690895436865437737),(330,59485508650031222213458178638443257922),(332,1603340297994674249),(333,126455716831369),(334,963869836060008534),(335,1878101112252096594),(336,1103486374928179357),(339,1076464776828543126),(342,131402243891334),(343,1022569605757958913582919131167),(345,14610298719827592028177),(346,11363757331797856657444),(349,1556661),(351,936844940431990924),(357,139102651064477),(361,16710942820),(362,69288058011655607540941719208565481478),(364,262463237633895815541051154436),(365,562996686424023069),(371,15827743311141397766173),(373,837764099362381959),(374,1878122549037973564),(377,255046176605932330365764313108),(384,1148555360443572383),(385,11274756136),(387,9150404802562061164629),(388,103366241058964),(390,12618009843415648755743),(392,16980025492),(394,38386973855493776128262164),(395,3547423),(399,93091014604860055328292869),(400,38387195256938012845973545),(401,139104932864181),(407,67),(408,12282355862),(409,118761551274134),(410,104465886920854),(414,255041945254959779763485745183),(415,5172623584951930333818784113606856),(420,37782141979262745380798493),(421,1103503968993730758),(423,16912916604),(424,129359563983575473029791770),(426,17114652855),(428,4095636594410358423596),(429,1013427577661497477),(430,123709823844497),(431,14430052487),(432,103365905580191),(433,1117016417612955807),(441,4686036004055584063548),(442,4021673968383801278492),(446,841892317396752661897848201236),(447,12987079838376688615455),(448,255041944812161356952164941846),(451,16980090932),(455,16711868597),(456,13134536697924198768681),(466,171523084265777589059811838980936381669417),(467,8191322758108935544991),(468,999917878962151559),(469,17114325164),(473,105016045330589),(476,136903426236500),(477,140200551833772),(478,1302589),(481,86321730297989),(482,92362802389045),(483,13171245515396144726036),(490,3948067158065498464297),(491,89767428043307229095829545),(492,9039863975001919627396),(493,421967748977118176718304515290640926556164),(494,30226798351064124178899015),(495,108311694327940),(496,109411205955716),(497,116008275722372),(498,314474552489432268587323875345),(501,108202661339699891323461673),(504,1720444885033271343),(506,1148555360644817055),(507,886454532439467932373360123908),(508,9113718510239037694120),(509,812186592452325406393152118854),(511,104465886683271),(512,37782510954693660795731988),(517,954875284611965060),(518,1026932878649892996),(519,614065411171605322287152537631),(526,38386604889070060102369311),(527,136903425556564),(529,12027736550504854511622),(531,8486403073003550941265),(532,15827752322189144653844),(535,1906700024235119248655621244010518),(536,17114259603),(537,1035941177416278150),(538,972894629648212101),(540,15101288649),(541,138000857333908),(544,2150098843603716459575852614696964),(547,12987079838376689000521),(548,123709756711093),(549,74357424381469331744276617),(550,544758907139085357161963921540),(551,116010624778388),(553,15053020595190753755202),(555,112709740839044),(556,136904298651807),(557,1040453574143418566),(558,113809252466820),(560,841831266642862133021270769670),(561,999917878961578119),(562,309521885785499995704404811836),(563,139104597278894),(565,140204511772847),(566,1013429776952918153),(567,114860939934234693262360653),(569,139104865665236),(572,1207024624592855044),(573,8117540287063730528404),(575,2072628),(578,544758907139085352216846114964),(581,4686035992510107918365),(583,108210962383546307593183300),(584,17114775729),(585,1117016417478811854),(588,38386604821516065691836447),(589,8377244288122392044371283758735433),(590,128452427041132916653998094),(593,1148536666665394383),(595,136350784438409),(596,1076479072627450006),(597,126457260597391),(600,945879886450947027661186392086),(601,1639370194458026028),(608,262470492148165809933201719312),(609,93091900048575593386975273),(610,1148557009576452269),(613,17114456223),(615,604183655912936430039030988932),(623,123709823819983),(628,3407699859590086617596699508809757),(629,27808430166968156451012616),(635,631415919036265033522105000068),(636,1098983324721258673),(638,8783169755489636329807197258555433),(640,1013428677844271263),(642,93394131706165425517174820),(647,990910679573102740),(651,9261364524272049627284),(659,17114800318),(661,38388006954235494054682697),(662,255041945254959779763485745174),(664,999917878962077846),(667,386578382959305066761281567924922548912145),(671,16711868629),(678,123709353992393),(683,232759024547746369773009969159),(686,309521885453296455196713787433),(689,129661795582611912733114394),(691,1013428127484412063),(694,118211661512887),(695,12580949705037439189012),(698,16980574262),(701,119688268305299409180672066),(702,1013430327178862751),(704,139654687866980),(708,255044968012293734397047472136),(710,107606942294677603507347529),(711,31133566511758590756855830),(715,12752109725),(716,9187469461036398715076),(719,1139547059999326365),(721,139104798736604),(723,38388006895679902000087060),(725,123709823836365),(729,140204243140780),(731,1135030266232430748),(735,122408425186410819356295234),(740,140202632470700),(741,12986944727638283509791),(743,12618144960200965808201),(744,136905574064311),(745,12617875615),(746,4685936913318104653886),(748,29319919527919614859411478),(751,1148541614534762655),(760,1148554259388358860),(761,9113547359708362563741),(763,309521886043722871594081992733),(765,1008928926440464542),(766,10921269704090404069414),(768,9003024534998502449353),(771,923334691171475592),(774,38388006895679902000422967),(775,136903493329064),(777,37782510914157413711216669),(780,389300641935207681905832873525591345864708),(784,262474421489161483201370275844),(785,1013428127551529110),(789,16980386005),(791,117111881113734),(794,73752887527039391577047172),(795,139104932864213),(796,110510986133639),(798,972895726945239175),(802,9076811514592278274183),(803,8302030245798761267240),(804,136353737252998),(805,2576121065840441939717401652568095),(807,1892424),(808,31133049971391631775154196),(809,2576175536713696768907899732140064),(810,1013427024684040328),(811,42374213577181429352227435052864430230),(812,1022608294668062850242652594198),(814,1116978476005171285),(819,14093884498192760496175),(820,1116979574845399063),(824,13134536689678197006341),(829,12101501009351378804744),(831,38386973855493774584840214),(834,1026944424730042468),(835,1008924524165496928),(836,886458763679823073326479589383),(837,8117540287063461625989),(838,37783433305411993916276796),(839,93091014622876103306788905),(843,1639370194458083372),(844,1639378441399271468),(846,11400650854581838192669),(848,140204712829133),(849,16980345005),(852,1135037413527748780),(856,1648378493358686254),(857,12618144951404469870623),(859,14362681430),(860,1482911),(863,123709555335327),(864,16980091057),(865,93997782959226897801060393),(866,1144045712428351662),(867,609140554521360683072675758280),(868,37782068178775651660480541),(869,21104030009141631691574042389962506284),(870,118761685508232),(871,4686035998005518393373),(872,1008899235062554720),(873,123709353427077),(877,37782326446705681499455508),(881,118760745984135),(884,140204712960188),(890,62871669742819887648219278),(901,9408979023552426246357),(902,314474552489270128005286756381),(907,3579082731498989207584),(916,2150128559605231334346751075393563),(917,1013427027905683604),(920,1148555360443162796),(923,12101501001654193168401),(924,140204713099453),(925,9076834016645617213608),(926,255046176605959352513418666025),(927,927846537203146886),(929,419245490366227132103114929496340761387014),(931,1144037465621373086),(932,1144052860663316666),(935,65289927318511757412171910),(941,210474592351293612112073793541),(942,7969930299079227113617),(943,135252212441139),(945,140204712845519),(947,972863841242325125),(950,945885326617261416823638270020),(951,14093884496541143916583),(953,63477573991950504935607605853692813374),(958,140203706269886),(959,127006210973855),(960,140202833805519),(961,1540282755446136851),(962,2089012),(963,87421107708039),(964,932349587141902486),(965,1787965337157812228),(966,1751958533056086060),(967,1823994134176776196),(968,1842008532686258180),(969,1148541614803345624),(970,1769972931565568044),(971,15385147558010427047996),(972,15385039471619370197028),(973,255044061059611542803102113814),(974,118211795779765),(975,3547445),(976,17114259632),(977,124826092160020613624643610),(978,115465919361883271307444302),(980,1148557009576771799),(981,124826276812127629019258942),(982,9297978755151536250903),(983,3547409),(984,14352044320389790793794),(985,11437553313092724973609),(986,14647106643980540108804),(987,81919253839900),(989,1724947384947671100),(990,12685000756),(991,3514653),(992,3547421),(993,16644874342),(994,1499188),(995,1482925),(996,3514655),(997,9298185943824139460677),(999,3318049),(1000,231981141728482844655400983932343267865469223761395716),(1001,232759024658453856363122958367),(1004,7896021713497137275014),(1005,3481897),(1006,15384998935374231797780),(1007,3547433),(1008,14499618272979467206722),(1009,14942340130748496445506),(1010,38388006895683748747452445),(1011,1148557009844174920),(1012,74357239914028594649202823),(1013,1842030525603495980),(1015,255046176679795871702692831273),(1017,534835433903381346915031785508),(1018,14020088513048594579485),(1021,990889235472162964),(1022,1031423832416747653),(1024,2535541389237231520466240014622742),(1027,3547447),(1028,9076770979996407218326),(1029,3350841),(1030,31133566511758590756855849),(1031,1139548160047677599),(1032,990895282651799685),(1033,1004404982089474194),(1034,1148553159809163421),(1035,3350845),(1036,118761685704839),(1037,1148557009912176828),(1038,3252549),(1039,1720444882952609847),(1040,123709756727509),(1041,124825059254940277282226198),(1042,93997782959210404992327709),(1044,16980222109),(1048,108313439240333),(1049,89463204128345290686382087),(1050,113260906021007),(1051,1040450275608510599),(1052,1878068121400131634),(1053,255046176163273525740431646761),(1054,1107986125795221654),(1055,21103644591356310488466181659103166495),(1056,139104932864215),(1057,140202833797328),(1058,122060220833975),(1060,1612349146651205670),(1061,963870386419851397),(1063,309515538334606165947242061853),(1065,114852565035852490252918857),(1067,32039670540121858879045636),(1069,1139547609218220119),(1071,1026900988382969956),(1072,75567051024171495647273014),(1073,628948497969858156137304793108),(1074,14647097636781151133702),(1075,9298113844446847803421),(1079,3514721),(1080,1144032512986611838),(1082,66497893664223128965972104),(1083,819735405523927094),(1084,1035908187637710950),(1086,8080633274370178130068),(1087,118209782268051),(1088,9002984002601855557765),(1091,1121496924677243028),(1093,3579060206902842753046),(1094,134152566751389),(1098,269902968788186869195566759980),(1102,1008886589873487968),(1105,130857723240593),(1106,118760745967749),(1107,3166850113202627131669033295454382120826470417),(1108,127005875339414),(1109,1139531116745236680),(1110,14093884496543895789647),(1111,9408965508355497320620),(1112,126034243243405744561102889),(1113,314470321470415540720478142508),(1114,136354073264332),(1115,136351724003460),(1117,255046175978743031858834210824),(1118,609136020532996765652469596308),(1123,73752887684684622807498900),(1124,12544348975607361216585),(1131,58492928148270350067500758414794063878),(1132,15101296841),(1134,990910679572619397),(1136,139102986592444),(1137,1148518522240204950),(1138,954848891298914397),(1139,954862632442249232),(1144,32947139744644019507281964),(1146,932327046280978566),(1149,139102985756733),(1151,104465417224349),(1153,117110136520868),(1154,1148554808674148520),(1162,12544240881519320178708),(1166,421971238626495623837783361260723659489286),(1168,37783433305411993446514748),(1170,140200014823574),(1171,138555176222816),(1172,136904298913844),(1179,93694961005834405560000519),(1181,73752887684667028473708701),(1183,5111771402567281864138860839272581),(1184,136904298897591),(1185,140200014921878),(1186,250093509127236798688449036308),(1187,1556625),(1188,140204713124056),(1189,120960709206197),(1190,123708548391060),(1191,140200350310545),(1192,1148555360644874430),(1193,12544240880419607224340),(1194,8458309563629885161168886575833129),(1195,16711852243),(1196,8117540287063797440645),(1197,9003002017000365129814),(1208,9076811512392852299977),(1214,1540282755714834454),(1226,1013420427144495239),(1227,9371972920119111884869),(1235,93393320049403090404974596),(1240,1819512527466643500),(1241,21103583771355530530903585417742024712),(1242,9003024536647970824340),(1244,215420307399721715249061290004),(1246,136351724150812),(1249,123709353918621),(1252,1148555909729337521),(1254,93696436884972440864071711),(1256,12617965713),(1257,16711852215),(1258,13134568225872584286281),(1282,124825391327875845084078121),(1288,115757857240823535854067743),(1289,1062963875161890992),(1295,1013431976446271693),(1300,38388006895682650913603616),(1309,103064726466712383846277158),(1313,12618036868861838114889),(1314,12618036870511105556559),(1317,614085362469514625425756889238),(1318,1720444885033271358),(1319,14093884498192558907423),(1320,1540282755446382614),(1323,1720444882952806462),(1325,3416421),(1326,17114833079),(1328,3383639),(1329,135804183289989),(1330,31133308234815862963617800),(1331,3383607),(1332,14093884498192760234015),(1333,3416445),(1334,12617990309),(1335,37783433354953239219109968),(1336,37783433354953239219109920),(1337,37783433323428041827393568),(1340,860283745827127432),(1343,1148554809076801686),(1344,140204578685118),(1345,1540282755446104086),(1346,9335115471769868869780),(1347,93694961032856553415680031),(1349,1531274456680013844),(1350,1148553159339401373),(1352,3383679),(1354,4686035996358868451388),(1355,38388006873161902319960095),(1357,1783483730447679532),(1358,117110606307506),(1360,118759403692165),(1361,262470492037476332793191841836),(1362,73752444949314405024301189),(1363,7969952822025367494789),(1365,1148554259522642124),(1368,12819202207),(1369,1117016417411727519),(1372,14563311688),(1374,17114800285),(1375,38387896242220013063675951),(1376,136901412290614),(1377,6936691930377139413132),(1378,963869836059918422),(1381,3910970979345934680080),(1382,274854729019115366590001463342),(1383,1148505326489878670),(1385,93695551301644764466978838),(1386,3137889),(1388,1860053722890649650),(1389,932341889620869256),(1394,1148518521434792086),(1396,140202632208543),(1397,3416405),(1398,29319919527918515348176916),(1399,12752224431),(1401,9371765743541136334889),(1402,15827743316089871400992),(1403,9076784491345179041942),(1404,1040449725718405270),(1405,139104933036248),(1406,3449173),(1407,118761685319815),(1408,115465033918161135642271766),(1410,1148557009576886460),(1412,102266125492383),(1415,255041944922841821394422276118),(1416,38386973855493776128655380),(1418,136905774579798),(1420,13208332683068834390054),(1422,1139544860908830877),(1423,136349441753140),(1424,139103590645948),(1425,936850986806395020),(1426,16980549716),(1428,1540300897656692758),(1429,8117526762517462917253),(1430,2576128490155799620174094440783916),(1431,136905574064343),(1434,136905573990583),(1436,12752224425),(1437,968384434159108228),(1438,31133566520768538924982345),(1439,1107986125593690175),(1442,17114202271),(1443,9076901584935490994326),(1444,15089819494550180372486),(1445,1139547059999383758),(1446,9003038032051945513128),(1447,93091014622876103441031209),(1448,1026935627428962436),(1449,8117526762517597233299),(1450,1107986125325435030),(1451,3416373),(1452,136349240836228),(1453,136903760986196),(1454,9408979024651333779644),(1455,1031444175731146949),(1456,232727055492779409290515403421915832835597604177027094),(1458,14563328072),(1459,995412629462950021),(1461,123709555384525),(1462,29319845709414273399390228),(1463,170158797070203461017491916287379673071620),(1465,1035941177416278153),(1466,3514709),(1467,2941237),(1469,9002984002601856114836),(1470,16979984551),(1471,9076811514592278274198),(1472,3383655),(1473,73752555643291296035217556),(1474,1720444883154198590),(1475,31133566412668951580811305),(1477,7010478902823754031246),(1478,136349979156614),(1479,140204444647640),(1482,1556649),(1483,140204712779959),(1485,15237582613719651172374),(1486,7969952817076222886035),(1487,29319845718422571293335581),(1488,118207634505758),(1489,703187724824897537175839735820),(1490,792725353370058887),(1491,9371954918371362455710),(1492,16979984541),(1494,3121509),(1496,14020097521897922011165),(1497,7969952819276588228756),(1498,12618036868861838041110),(1499,118760745910417),(1501,3121463),(1502,1860056473481756734),(1503,12617900199),(1504,9408956488511255027847),(1505,118757793005701),(1506,309521885637763895933809229853),(1508,3449175),(1510,3449161),(1512,29319919473868721944264712),(1514,3137847),(1515,314473645684251975838515740710),(1516,11812593807),(1517,115461787836147964211290143),(1518,1107986125593870486),(1519,1878069772278267964),(1520,1040432131183132807),(1522,37783433305410893599178784),(1523,11363464596172743024676),(1525,14021128846212858257453),(1526,881516073602648977986883854404),(1529,1139531116677685405),(1530,11437260579666835972134),(1531,38387896215219308503482400),(1532,9924825742699498405954),(1533,100067436838928),(1534,1724931989905834064),(1535,38388006895682650443800607),(1536,3514711),(1537,140204444647649),(1538,89464237146016167670128678),(1539,126037453485803870320500804),(1540,12544222866021097578525),(1542,314474552489270129104798400543),(1543,1499293),(1546,314467903544966805623409025044),(1547,37783433305411993916112928),(1548,38386973855493775927328800),(1551,3514697),(1552,11812462749),(1558,8412616117598292582454),(1559,15385147574503101579341),(1564,8412679160296561352741),(1565,4612068855185597153309),(1566,2150158272886700134584118252052486),(1568,37783433354950489835978772),(1569,14610298737421724516418),(1571,1148557009710989502),(1572,3481929),(1574,1720444882952634419),(1575,9187582030679942570025),(1577,136903694672053),(1578,1860047126156558374),(1579,12618144956902162473030),(1581,136904298651829),(1582,38388006873161902185701407),(1583,89464237146016167200342024),(1584,9076770979996205047831),(1586,7674638263315883761806),(1587,12544348966810663952413),(1588,29319919505397767626555414),(1590,9371909852130196578344),(1591,63475173286816934754680979),(1595,8412535051706494820393),(1596,3874195266872552694480641993261064),(1597,15385134050509878386741),(1600,1720444882952609823),(1604,11363464596172743024660),(1605,314474552489270129104999727135),(1606,12986944728738600427593),(1607,140204712829085),(1609,12483698833),(1611,136350113390646),(1612,1855527031841275972),(1613,16644890724),(1615,7822131125818600448055),(1616,123314344747336099095494722),(1617,9002984003701568995476),(1618,31133566489239492302766102),(1619,13208364209366676987945),(1620,4612077878327971848221),(1621,2072759),(1625,13134545706772720951337),(1626,1098994319703179412),(1628,12752167057),(1629,12544348967910376710164),(1632,17114300561),(1633,7932901679850289528979),(1634,12655029431252921384989),(1635,12544348966810663755796),(1637,8302003217603390636168),(1639,136905708282069),(1640,123709555400911),(1641,136351925542928),(1642,136904298913973),(1643,38388006895683750760792096),(1644,15100870713),(1646,9076811514592278274246),(1647,140204444524769),(1648,140200551817364),(1651,118761551216787),(1652,12685000861),(1656,105011816611870),(1659,314466089898014508338383159316),(1661,309514329740872988338164072470),(1665,31133234447846165530722324),(1667,14093884498192089145375),(1668,13208332681418425950249),(1671,1556655),(1672,118761685688467),(1678,1026940575633997924),(1682,9408812373322977894601),(1683,37783433354946641343717405),(1684,7707625167042179892444456842395668),(1685,123709353959581),(1686,3449189),(1690,16980091054),(1695,954862087519248519),(1697,1013428677374484637),(1698,1540255),(1699,1117015317564457119),(1700,3481959),(1702,1013430327178879133),(1706,140200350449823),(1707,128150748948012475185659933),(1708,1477295581642145860),(1711,6494033123002691993736),(1714,3481957),(1715,14496743557),(1716,115758115495227372037423126),(1718,2089338279360887753966861708214294),(1720,12148007057),(1721,7969961827575153287318),(1722,1711436584052031547),(1723,1711436584052023325),(1724,1540279),(1725,9150580475938649784477),(1729,103366240837765),(1731,8523395679932774531204),(1733,123709353525384),(1735,139105000005820),(1737,15839396015),(1738,102767845067537494347259986),(1742,9408911461310067622054),(1745,14496727175),(1749,1603340847884836932),(1751,140203236507838),(1756,9002898420463094104198),(1757,119688342168844044039979074),(1758,626471413061271037147977580700),(1759,968378385771700374),(1761,139649856028688),(1763,5111771402567281864138860839272596),(1764,12819292332),(1765,932341890560434316),(1766,1040449725315408017),(1770,118208171507848),(1771,981902380337037398),(1772,29319919527915765965029384),(1773,7969961829224622252167),(1774,93091014604860055328464916),(1775,139646432886812),(1776,1144031963700273247),(1777,314474552489409743442361442333),(1778,255046176864317361682496430100),(1782,4949472509843348838667799039115412),(1783,2941239),(1784,13245041498890372005926),(1785,1148536114761842847),(1786,1523889),(1787,1121490876490883204),(1789,9076798001593969721415),(1790,12986944727638283100177),(1792,1540241),(1793,8080520668436440973452),(1794,65289669010057028514799751),(1795,118211661054084),(1796,38387896273767753061204000),(1797,1720444885033402462),(1798,13134644785966536564809),(1799,118209647952019),(1802,114358941221000),(1803,1117012568382750917),(1805,1148538315999994054),(1806,9076798003793396162710),(1808,16712106199),(1810,136900472766504),(1811,136904298971344),(1813,15101313225),(1814,62871669684270893469147278),(1815,1116992773749923863),(1818,9187451443338951557268),(1820,118760746164357),(1822,104466222629009),(1824,139104932790455),(1826,139105000005852),(1830,1855527031841275912),(1832,66797837569700770466988063),(1834,118761685704852),(1835,17114652849),(1837,12544240884268099248148),(1838,29319919527921814218211350),(1839,139103322054813),(1841,120960574890117),(1842,9003002018649834406021),(1843,9187469459386929922181),(1847,38388006945224996063715360),(1848,38388006954232195318456352),(1849,7932955736241568268438),(1850,1071986467646464175),(1852,118757323341833),(1854,136904298971356),(1855,8117540287063193264261),(1856,1031427680908943508),(1857,140202162692255),(1858,16712122581),(1860,15385147560759206117436),(1861,136905708208309),(1863,93090424327065744601137181),(1865,139104060407965),(1871,1121532111197077651),(1872,1121499673456427156),(1873,107598198429891477224464425),(1874,14020088513049064284205),(1875,12986944728737324982289),(1876,302086991293749620346058063892),(1877,9076770979996205965462),(1878,136904298381460),(1880,118758598410373),(1881,16980582615),(1883,92918800089233),(1884,9408879927867479834831),(1885,89464237146016167670128648),(1888,314466089897982970494527447060),(1891,118210252169382),(1892,140204712902839),(1893,12544348973408069525524),(1894,117111478722729),(1895,17114259625),(1896,100616656552071),(1897,135802303979684),(1899,15237474527328594370598),(1903,487302628465916385529092530473523625476100),(1904,140202833535135),(1907,140204511576247),(1910,125906229543069),(1911,981897982156128310),(1912,1603338098971279396),(1913,1035947774888738918),(1915,140200551882933),(1916,17114243241),(1918,17114202269),(1919,17114144925),(1923,981897982156013608),(1925,140200350449836),(1927,1603340847884836900),(1930,1010191111469124477347149619227),(1931,9408965512753544028359),(1935,2150145887743171664255145149112326),(1938,12282306717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe42210cbdf10a9 0xbfc6b287f90852 0x7bc1b881011aae 0x7bc05c43918b22) (w 0xa5c1ac40b987da 0x4e602181388853 0x25860008ecb04d1 0x2512354c2870d51)) (q (w 0x25f24a2c2d103de 0x2d9c34549798b7a 0x1064291468b8012 0x1cd43464419826e) (w 0x12fc30947358aee 0xcb46308a4e8c27 0x25ee1d087ff1196 0x25f64868241125d))) (q (q (w 0xcaa4bfce8b0021 0xc4c064832705b2 0x91449b874285b3 0xc4c06488070f3e) (w 0x42195c1ef05a2 0xdbc5b747438e9e 0xbdc3a7c3130192 0x9bc3cc882e926f)) (q (w 0x260e0a38d729303 0x2fda4c2cbed0021 0x261e2e683a103ae 0x32e24c4c3c50655) (w 0x30124c5ccc11dee 0x1d3c3d9826f1596 0xad43ff87d7105e 0x14142ae8799169e)))) (q (q (q (w 0x7bc16887330b06 0x2e408180fb07da 0x3ec081874e931b 0x26462778b82931f) (w 0x3a224c9cea10021 0x26be2c18c0706ca 0x26ee000802513dd 0x258e4b183ed12c9)) (q (w 0x32d21f1c00907c5 0xde4ac8125006e 0xf8a092c4111b39 0x15e472e43e3801a) (w 0x24dc19445798b7a 0x24de16888070f3e 0x1b9c1a58f170d8d 0x16624dfc5e312b3))) (q (q (w 0x160c27f45998b2a 0x40448a44ff89c2 0x465d8268922b 0x271638c8cdc9383) (w 0x25dc24c8241123d 0x25b420b8303157a 0x1d344ea44998cc2 0x21541778a5b1072)) (q (w 0x1944290858f194a 0x3e430f89630252 0x25742e8870312d6 0x249c27084fb0932) (w 0x105c21b86050002 0x24ea177c66112da 0x1c1c74586f31dda 0xbbe2ad82ef0022))))) (q (q (q (q (w 0x257407cc12901f1 0x1b2408082d11a06 0x3a2c47e80110b22 0x25b4181855b05de) (w 0x449384e10cc2 0xe1400844998c0a 0x206c2f68f06870b 0x1c043b187390f52)) (q (w 0x15bc28446518e2a 0x23f4168810106e2 0x160c4828efd12ba 0x124439689bf12d2) (w 0x1c5421b86610606 0x1c1c008865112ea 0x25ac382896507da 0xa522b7c0c70e06))) (q (q (w 0x35942e185bd1c1a 0x211c4268b3d1702 0x258c4b484ff0b06 0x25944b584990c3e) (w 0x18c742866b12ea 0x19844b6895f12ce 0x1c543b480c7086e 0x18c2b78e2080c7)) (q (w 0x1266710896680c7 0x13fe0ed894711b5 0x1c5c34a836b1165 0x13fc5388c1714e6) (w 0x14ac00b8a4d072a 0x257c4b38c6d082e 0x18c4bb873312de 0x31c330896d0b16)))) (q (q (q (w 0xdae29f8e25002f 0x19ac4b58e21002d 0x259416d80110e0e 0x23f44b4830306d6) (w 0x10dc0128498802f 0x31c31289750e02 0x947108190804b 0x9671289750e02)) (q (w 0x247c01f89d312b9 0xc0c29f824112ce 0x9400b806312ee 0x236c1b28e008323) (w 0x2ffc46584bf0f2e 0x247c607895d14d2 0x5c03189770482 0x31c21b8e2512c6))) (q (q (w 0x940c889650b06 0x1afc783401792d2 0x9648f857d16d6 0x133c1b880f51371) (w 0x23f43078a630022 0x10dc18181c10b4a 0xe8466786f10e0a 0x259c0318977018e)) (q (w 0x944a0895d0a7e 0x18dc4ba854f0cd6 0x2d442864025802e 0x191c30e8e670323) (w 0x1c140638437004a 0x153c3358ccf0de2 0x33145214025802e 0xbbc2eb84e111fa)))))) (q (q (q (q (q (w 0x19844b680010032 0x22cc3ba401987da 0x1fc41a28a9105df 0xbe434a8df509c6) (w 0xdc42fb86d51d52 0x364c47e86c50202 0x134430e84870b52 0xe841688f0708d2)) (q (w 0x1ccc4ae85bb0bb6 0x444ba81e10d8e 0x33544208b2f19a2 0x257c00c89670e32) (w 0x18c4bb84370606 0x25ac330896d0c3e 0x944b280170cd6 0x33442b34063818e))) (q (q (w 0x1fe45ba891512ce 0x11644ae82d105f2 0x35141b284370606 0x4412088fd0202) (w 0x25ac031891f0d72 0x944b280170cd6 0x33443634025818e 0x198438c8b2f0bca)) (q (w 0x5c2ad802480c7 0xedc4e48b44802f 0xc0e3078010804b 0x118200bc01712e5) (w 0x37d46aa436b987a 0x13fe4c580108933 0xf322a7c4251305 0x1e8a2b7c3d10d82)))) (q (q (q (w 0x39d43bc45c382ea 0x45c008460f8d7a 0x117c2f6833e822f 0xb861708010867f) (w 0xdc227863b0c69 0x1c1428886fd0a1e 0x128e2518842806f 0x420fdc1fb0021)) (q (w 0xc2c0084637911a 0xc3e18780108617 0x421bcc3790021 0x47c00843838706) (w 0xc261848010823f 0x42093c2e9024d 0x46c008410b8216 0x18ee38380108237))) (q (q (w 0x42323c7130021 0xb7400846518e22 0xe4e174839285bb 0x83216fc2df0021) (w 0xc14008420d85d2 0x1af64438010860b 0x4235fcc530021 0xba457946c18f8e)) (q (w 0x1c061748c768d8f 0x42383cd830021 0x365400847118f3a 0x1c5e3fe80108e27) (w 0x97a396ccb90021 0x2d34008425f85d2 0x1e7660380108e9b 0x423d1c7d90021))))) (q (q (q (q (w 0x2e7400847a99b7e 0x1f6655380108f8f 0x423fec8e70021 0x35c4008481b99c2) (w 0x221e71c80109083 0x42446ce810021 0x13e400848db9b72 0x239e707801089f3)) (q (w 0x421c7c38f0021 0x252c00848fd9206 0x15e02b80109207 0x4248acd110021) (w 0x584008491f9542 0x249e1748d3e82c3 0x4249dcecd0021 0x20f4008494b9da6))) (q (q (w 0xa061408010907b 0x424aeceed0021 0xc44008495f9df2 0x28605080108623) (w 0x42191c3230021 0xfe40084963953a 0x1ae635c801087f3 0x82231ac6350021)) (q (w 0x3ac008420985d2 0x416082801081d7 0x4214fc2e9053d 0x112400842e998b6) (w 0xd3e1a780108893 0x4221dc43b0021 0x10d4008444f889e 0xaee15d8010886b)))) (q (q (q (w 0x424b4cac50021 0x26bc008429d853a 0x4601b801092d7 0xde4fb866113e1) (w 0x1cfa4b6c547067d 0xc1c51f41c5838a 0x3a3a39fca07060f 0x249c6d1496f85a2)) (q (w 0xf442fe816492eb 0xe5c1ce89b08bfb 0xc3c787b90276 0x4ee19885968007) (w 0x242a198c3991239 0x31c60783ed0722 0x27fc33b896719b2 0x174435f83b90e06))) (q (q (w 0x2824503855b1282 0x1afe4fe85979956 0x1ee610c8df1194d 0x250601b80011401) (w 0x26e20c2c5690309 0x26d22b4c10106e2 0x20cc3c749778aa2 0x11f445a48338882)) (q (w 0x2ec22b2c5651317 0x44211fc58b047e 0x2eb469441119cfe 0x14f469249af9b56) (w 0x381440449b589da 0x4341f049c78856 0x43422b43e19cc6 0x180437289c71cc6))))))) (q (q (q (q (q (q (w 0x150c26683fd0e56 0x9dc00643fd89da 0x9de21585430c46 0xf7c404815d1995) (w 0x13b42a187e907c2 0x5760868e6307fa 0x14341ef814b04ed 0x398c086815d0dca)) (q (w 0x5761fe84ed0a86 0x1fa4287840307bd 0x13b40ae85110dca 0x15c213bc54307fa) (w 0x3c2ed8e1d01d2 0x1b94373897104ee 0x150c1fe815d0a22 0x2eec3ab40e989da))) (q (q (w 0x3c0a0862282bb 0x9de07485a10b2a 0x142c228846311e9 0xf84552845c87c3) (w 0xea4212834b09da 0x9dc07485430bc2 0x3a433a849309ae 0x150c26b850081d3)) (q (w 0xfac5bb81e484ef 0x19ac4eb89bb0dde 0x156c4b2867515f6 0x7964fb8b250cee) (w 0x11fc0f280b713d5 0x1d142f6877683cb 0x19dc4fb434b8e3e 0x269c6b281f087c3)))) (q (q (q (w 0x24241b88b4f0fee 0xf144fc84911dfa 0x31c1c7854b15f6 0x19844f8861f0e32) (w 0xc844fd41f1846a 0x8d41c781f1078a 0x259420f866113e2 0x413441f18cee)) (q (w 0x1b94379830e84d3 0x100e1b887f487fb 0xdc4270810110c5 0x290c515835504d2) (w 0x1384633884714c2 0x10961348c0f122e 0x28fc1d88a811dcd 0x1f1421285bb0bae))) (q (q (w 0xa061408916884b 0xdfa212c4251351 0x1f144d4437f83ae 0x134c04c8b2288a3) (w 0x2fc0ac88b50102 0x151c5bf816d1d56 0x2f7412d825909ea 0x5343938b5905ca)) (q (w 0x2e3476089168133 0xce41ca816901ea 0x26450a85cd0e4e 0xb944a18a3f034e) (w 0x3b020acc14d16b2 0x319222bc5cd0202 0x117612c80bf1316 0x14e425084af18c9))))) (q (q (q (q (w 0x2540d2845d085a 0x1c9c0b1808102fe 0x5fe5ac84f5029a 0xe240bf8b8d02c9) (w 0x250c51f8457122e 0x26450a8339072a 0x21fc1188159034e 0x2d641728bdd04b2)) (q (w 0x103a0acc14d0e4e 0x5945488b8d14ae 0xb0c753808110d2 0x2f7412d815919a6) (w 0x17343938339072a 0x10dc0d38099142a 0x2d641728943147e 0x115c4de4159829a))) (q (q (w 0x1c9c19c839502b2 0x10dc0d38099142a 0x2d641728943147e 0xd9c2e14099829a) (w 0x1e2c06282b30736 0x1b6427283ef0152 0x302428484610dc2 0x21ac43487af15d6)) (q (w 0x12fc2e6860b10e6 0x28fc03485850202 0x134035892511e6 0x49c768816512e6) (w 0x272c27d818b03ae 0x1e62062c0390016 0x2884435815983de 0x15cc144863f0c16)))) (q (q (q (w 0x8240d0819d0816 0x12fc0ec88130e8e 0x1ac02788f30a72 0x69c21b84fb02c6) (w 0x17343b489730016 0x28820bfc547142a 0x295c3b289530d4e 0x160c5758a91147a)) (q (w 0x33dc43588690ae6 0x8262e681d91d4e 0x14e440985650345 0x33406b8adb00aa) (w 0x8244798cd3012a 0xe240bf816501ea 0x372437c86ed0df6 0x8bc19a833b072a))) (q (q (w 0x5340d38727021e 0x20642a38a150016 0x334c6af40558132 0x28f2066c25b11e6) (w 0x11842c1810f9956 0x2f444358aeb082a 0x12fc0ec80691d4e 0x5945aa80f5019a)) (q (w 0x8b402682291456 0x1c9c2e6805500a6 0x285406289170072 0x53404c88190a8e) (w 0xec409d404d92e6 0x31448b804d147e 0x26440c8547142a 0x31448b8f25029a)))))) (q (q (q (q (q (w 0x26440c8547142a 0x6240d2404d829a 0x4ea02ac25b0712 0x59401380551b92) (w 0x1400381a7171a 0x2efc655825e804f 0x2666e48b55066a 0x1b3c062c7a1147d)) (q (w 0x3361c58279147a 0xa0c51e861319a5 0x1b3c087413b94ba 0x96c066813b147e) (w 0x9c48b81d70132 0x1c9c6b38547142a 0xdf2013c04d029a 0x281a026cb5715d6))) (q (q (w 0x28c421289a9004e 0xf6c0d88bf4804f 0x9d400e81750882 0x1efc08081990326) (w 0x266272896f0ff2 0x3360d481ab064d 0x4ee10b81310651 0x9d4046878b0f4d)) (q (w 0x75406681970276 0x142404c83ef07d2 0x1b2436c84e50eb2 0x1644080804d0ffe) (w 0x1fe45ba87bf05a2 0x2364b7879f118a 0x115422f85b90381 0x178c50f88428133)))) (q (q (q (w 0x52c08d8b58819b 0x2454253816d02de 0x1c42a4863c82ff 0xddc40b889680e3) (w 0x2ec6a241898d32 0x255c71a40bb8ade 0x68e1fe897e832f 0xd941b8880f1411)) (q (w 0xca43ff8b5705f2 0x1cbc4b386ef0432 0x198450087030ce6 0x19dc4b341a985a2) (w 0x28040d489ff05e6 0x1afc4ce855b0cc2 0x19dc1e241a98c0a 0x242c4f581a90357))) (q (q (w 0x3d408a811d12d2 0x26740b781291096 0x156c30286bf1ace 0xfb445d4115800a) (w 0x65c0d189eb1872 0x19845008597133a 0xac014805d0ab6 0x1dc66c8967005a)) (q (w 0x19ac4ff807913b2 0x47c0754029822a 0x1f72016c63b0ab6 0x329c3dc88890dc2) (w 0xb5c3df835081d7 0x1ab445987290a6e 0xa34349856101d6 0x1ef44d781eb1bae))))) (q (q (q (q (w 0x164426888e906ca 0x3d414e830b07da 0xe544f580990196 0xb431a892d0416) (w 0x1b0415d896719b2 0x31c48586b70d72 0x282437987330c6e 0x280c31d832312fe)) (q (w 0x187c014855b136e 0x26743308a0113fe 0xa63b486050d7e 0x19dc4b38cd90641) (w 0x27fc3308a010052 0x281c30286bf133a 0xe5c1ce8f1e8053 0x1cf409d82f30d2a))) (q (q (w 0x259c66c80650d86 0x27ac180892d0cee 0x333c3738a0905a2 0x2c545c7894912fe) (w 0x1afc4ce80291416 0x28044db8a0313fe 0x281c2ad86050cc2 0x3bc2014ca070cd6)) (q (w 0x19ac4ff402d9aca 0x280423f825d104a 0x281c35b89670cc2 0x27ac5ad801081d7) (w 0x15cc2c585830f6e 0x281c35b802913fa 0x282c1f2892c8023 0x26743c28d45018e)))) (q (q (q (w 0x27f41e683d309f2 0x2824008863b0052 0x281c14e88e908fe 0x65e16f8a6c822b) (w 0x281c08a89930612 0x1ccc3dd8a68822b 0xeb4505892d133a 0xd9450483b51562)) (q (w 0x4401489fd0576 0xe0c3de847f1412 0x77c4ff4011822a 0x280c59a899d0cd6) (w 0x27f43308a01136e 0x4435b89670052 0x1c145ad8b8f1416 0x15ba08aca0713d6))) (q (q (w 0x267407581a9872a 0x4545048e4101d7 0x30e208aca0716b6 0x16141b886db0cd6) (w 0x32ac07541b18202 0x4408a81b11412 0x281c35b802913fa 0xb7c6fa83d28023)) (q (w 0x3ae31d8637070a 0xdec0348c790799 0xac41668df511d2 0x322c50541158432) (w 0x4545d48efd1412 0x24b410c80eb078a 0x31c6078241133a 0xa44fe86611402)))))))) (q (q (q (q (q (q (q (w 0x242c50386b712ce 0x2ce439d40118022 0x24041b889aa81d7 0x13c427783e2822b) (w 0x29842e28b008363 0x173464042099522 0x14e401c8e068453 0x190428c84110846)) (q (w 0x1914219422d8e46 0x8be38c8545138a 0x8ba13ccca904d1 0x1182117c66108be) (w 0x219423042838072 0x600080288513 0x431581e5006d 0x2ed45034001816e))) (q (q (w 0x1984779402993ca 0x18ac23941e5916a 0x278414c8a1c853b 0xace5ab896e8533) (w 0xc4c06488331361 0xfb4016884c8193 0x1dbc5fa402d9cb6 0xb5e1cf8a671522)) (q (w 0x330a180c60d04d1 0x219c48c432182f2 0x151c758435191ca 0x1e2441a81ca86ef) (w 0x115422f85b486f7 0x116022844286fb 0x20221c5cd690ee1 0x3a41ef86870856)))) (q (q (q (w 0x19b41fc87c70fb2 0x13b42a087111276 0x47c32388c68737 0x441cd84ed0a82) (w 0xde40c288e68737 0x191c46d83df070a 0x15040da87111206 0x47c6d14185823e)) (q (w 0x10241cd439d8a82 0x44388839d030a 0xeb608d816e8737 0x1d5c1678a6b12f5) (w 0x283c187899f0432 0x2854330863b0d7a 0xf6e1fe844f0e66 0x16441ed87311431))) (q (q (w 0xe0c3de834f121a 0xff41b28387070a 0xac38380170876 0x6d449783ad0da2) (w 0x1e4f6811b000e 0x44003854b1429 0x206c3bd40078736 0x1c5c51043ad8bc6)) (q (w 0xb6416786df03d6 0x5745188013064e 0x26a439983a10b22 0x24a451f8939122e) (w 0xe141b2801719b2 0x10ec1fe83ad0e0e 0x6d409489f70056 0x39540b4816f069e))))) (q (q (q (q (w 0x24a41bb83110a8e 0xe6c008811b000e 0x57648a8b58800f 0xc2216cc9290a8e) (w 0x1e1450c4311870a 0x28542a5891486ef 0x4400382d9113a 0xb661648016800f)) (q (w 0xeb6008838f1429 0x11b430e84871b25 0xaf41e943db8f7a 0xc94370871287bf) (w 0x1f5c3ea8aeb14ce 0x28ac0f38219049a 0xf8e328865b0616 0x82c3a6894b168d))) (q (q (w 0x99415882df07c6 0xe841ef86c107a6 0x27dc4d48939147e 0x13c02e8929000a) (w 0x341ed8cd9002e 0x17942ed85e30bc2 0x5b440c806f08c6 0x151c1a78da30296)) (q (w 0xe6c00383ad016e 0x45c18840078022 0xe6e6e487a88623 0x1ea21d6c47f069d) (w 0xe743a14105820a 0x2821edc11f0a82 0x25ac46540a1822e 0xf7e2288a6907da)))) (q (q (q (w 0x11fc49c8a21069e 0x45c1c280a1111a 0x19e433b89e513ee 0x1142050c60500ae) (w 0x1b2a1f1c585130e 0x21245c289d51aee 0x2a446b288c31456 0x2dd433282111702)) (q (w 0x396c12a8847109a 0x7ec18480f502c6 0xf241b0839504ce 0xf8c49c8585065e) (w 0x181402b89f70e66 0x23cc25f8dfc83f7 0x2bf472d80f51d6e 0x1e5c3ab886b117e))) (q (q (w 0x16141f681fb06ca 0x181402b89f70e66 0xf8c49c814702fe 0x181402b89f70e66) (w 0x245c3378a21075a 0x19dc51f89e50142 0x1c00882c90cf2 0x5fe6f78d088143)) (q (w 0x65e188819712b9 0x24e2082c14d0209 0x65c48b8d4507c6 0x65e39983db13ee) (w 0x5762a4835f02b9 0x4423f8197069d 0x65e5108a3f000e 0x1bfa0c2c39d0309)))))) (q (q (q (q (q (w 0x2bc0e985290c66 0xc3c0b287490102 0x13d447389150302 0x19445ac810b05c2) (w 0x5741c387bd06f2 0x61a0c0c3831562 0x2cc0e981cb0bde 0x2e8455881810016)) (q (w 0x6144fb83e31272 0x1ccc3de83790706 0xe1c1a78385122e 0x12fc5f240b3947e) (w 0x375403988f303b6 0x261c49c41818b16 0x46c399858b0302 0x27945b28886830f))) (q (q (w 0x245c05981870397 0xd941c38385069e 0x288408289a9032e 0x28fc05080070022) (w 0x53453489a88167 0x1e40da816b1272 0x53441e41058a92 0x24e453489a90e4e)) (q (w 0x2a4408289e50302 0x245c2c587571172 0x46c1b283850f7a 0xf7c0e541058e66) (w 0x1c1c4fb8dd51272 0x1c008810507b6 0x37bc19641058236 0x41608283ac8303)))) (q (q (q (w 0x27945b28b3b0a69 0x2db20c3cb590296 0xc2a0cbc3ed097e 0x65c0c386eb0dfa) (w 0x3d4085858503b6 0xc444a58309122e 0x440c289f7000e 0x5040a58b58830f)) (q (w 0x15cc2c282808297 0x72e1f68980832f 0x79c0e5815d13c9 0x27dc0cb8017030e) (w 0x4451f8105030a 0x1c05080b30c4a 0xfb4137418791e6 0x22fc5e6815d13ca))) (q (q (w 0xe1c1a787330eae 0x5c479818706ca 0x4140c289f7032e 0x2cc3128011147e) (w 0x207a0c3c0070142 0x38340e98aa30b76 0x2ac4057876d03d6 0x232c36e84e31a5a)) (q (w 0x26a445f8939105e 0x1d5c1ef8e8908ca 0x245c1cd828d0e66 0xe141c187bd069e) (w 0x28c41978365070e 0xb341b040af87da 0x2bf4696898483d7 0x42c0568b5883f7))))) (q (q (q (q (w 0x110c02e8dd501aa 0x28ac01e822d096a 0x440ae89e50296 0x2b4320867c815b) (w 0x214c34987e1104e 0xcbc1a78a4d0b76 0x21ac223882f1462 0x2e1416181fb117e)) (q (w 0x7ac12d8e3d072a 0x52c057879d1196 0xfb43128197002e 0x1c0c3815d13ca) (w 0x2cc082818513ee 0x11fc00880a1147e 0x24e41ef83ac8143 0x27dc0ae89e50142))) (q (q (w 0x28fc0598105030a 0x441c780070022 0x50c31c40078f0a 0x2b639f89f68143) (w 0x264c4b180070a32 0xc044d040af8f0a 0x2ce5068a2513ba 0x24e448b858b130d)) (q (w 0x2fda082c7331352 0x50e3998de106a2 0x10c54d80ff0f15 0x9cc14b834706ea) (w 0x30642ec80db0d02 0x169c7378e711452 0x10e2c184e119ae 0x1ae453682df015d)))) (q (q (q (w 0x180a057c3090f8a 0x56c3e387850132 0xe141c380070a32 0x1ae421c8e2b0ab2) (w 0x25346d180af02d2 0xac6fb40db8ab2 0xe0c2ad816f0346 0x132437a402b815e)) (q (w 0x82c2898b7b16be 0x247c22488fd060a 0x324c39682a9015a 0x1e8c07687bd09fe) (w 0xe14003851902b6 0xac05783790706 0xf42056c1691b46 0x2b410282cd0392))) (q (q (w 0x13fc39f40ad82d2 0x21044fb80070a32 0x2b601580ad0aa2 0x27da076c78513f5) (w 0x368c04040ff8056 0x5766c58551086a 0xac07f87850e7d 0x2b40ae80070a32)) (q (w 0xc1a015c6b901b6 0x1c1bc83831612 0x156c11181a2815b 0x56c0b089f681ff) (w 0xf4455880070a32 0x368c0b7816904a6 0xac07f80ad0706 0x27da06dc0af01b6))))))) (q (q (q (q (q (q (w 0x2bc05680db0aa2 0xac4af802b01fe 0x1ef41d58d0e8057 0x23aa056c0af0706) (w 0x44c497890d03aa 0x246c5cf893c81b7 0x160c6f08a95135a 0x317207fc4e10a32)) (q (w 0x267c486892f0b22 0x285207fc0ff1432 0x56e4f680570606 0x27ec3fe81d70285) (w 0x157c0b7415d9212 0x19e402b807b0cee 0x5720b0c0070a32 0x41451f415d8a32))) (q (q (w 0xe540b0815d0606 0x1c420872d02b6 0x2bc1c3834f070a 0x41606080ad0056) (w 0xb341e8839501fd 0xe1c1a7838506ca 0x414056802b015e 0xc207fc841000e)) (q (w 0xc605783790706 0x26a448b8de3147d 0xd940038939142a 0x2bc1c3834f070a) (w 0x41601880ad0056 0x266a02bc0570605 0x37840218143193e 0x8e449e40438a32)))) (q (q (q (w 0x10c4d689fb11ee 0x10e28c8de111ca 0x14b40598673002d 0x13841d081350b1e) (w 0x27b44978a0f0b22 0x10c50c899f121a 0x1984063867500ae 0x3fc01880db020a)) (q (w 0xe14003832f015a 0xac0578387069e 0xc62c588008057 0xac1c18dc90575) (w 0x18ec5c7402b815e 0x47c58f89fb0ab6 0x5c4068a248087 0x19dc33580c70b22))) (q (q (w 0x9a408b8a3f1236 0x1e14003802b0086 0x2b0409a89308087 0x23e202bc80d1a06) (w 0x15c2c88901067a 0x192c4f7405789c2 0x5c02b899b1256 0xaec33b866b072a)) (q (w 0xd406384170d72 0x3d4003832305d2 0x10c015811f022e 0x1ae43e28306806b) (w 0x1c01a8b1f00af 0xd602187690056 0x23cc51f81db0b4d 0xc3449c806d0f0a))))) (q (q (q (q (w 0x2d644b0884714c2 0x3d450a89171352 0xac08581170236 0xd421b87c5018e) (w 0x31c58f800704d2 0xaa021c4370056 0xe5466b406d963e 0x261c3fe81db0576)) (q (w 0x11fc1a783510e66 0x27b43db81170b8a 0xee44cd8007006a 0x3b4015811f00da) (w 0x2c42036c02b023e 0x24ba056c26911ca 0x298452185d70d72 0x2b448689c1108e))) (q (q (w 0xac08f811701ea 0x105c01a806d09c2 0xdda057c007018e 0x1ae449e40b3806a) (w 0x298452185c70f0a 0x2bc0598961108e 0x1b4270802b01ea 0x2792057c0c7000e)) (q (w 0x28fa056c0ad082e 0x45c07a80ad0f0a 0x10c036802b023e 0x2bc50a80af000e) (w 0x1bc00b4035806a 0x1e1402b80068087 0xd4015811f006e 0x24ca036c67500af)))) (q (q (q (w 0x268c51786b30d72 0x298431d82e91806 0x27c407a89c1108e 0x15c3308911023e) (w 0x1c01a802b022e 0x24cc16e804080df 0x1644306837f1346 0x277c4e08aeb10d6)) (q (w 0xd3c4f880f500da 0x244428c811f1282 0x283c003802b022e 0x15c330803500de) (w 0x109c6fe88ee8083 0x283c0208a2f09fe 0x2704575886b00de 0x24441a7859100da))) (q (q (w 0x15c330894113e2 0x3d408b811f006a 0x1e00385190056 0x24cc1868ecf1345) (w 0x213c00b82c9168a 0x2984330866b1436 0x4042708cc7108e 0x19dc00b402b800e)) (q (w 0x337c50d884f006b 0x1984003802b141e 0x1c54248402b89c2 0xac55e89108083) (w 0x1df2015c0c70cc2 0x21844918cf1004a 0x15e5408950804b 0x19ac498880d0069)))))) (q (q (q (q (q (w 0x160c063802b076e 0x290c2dd805680db 0x404663884714c2 0x1c063802b09c2) (w 0x17f40948b0e80df 0x2e5400b83c50432 0x1f7c575896101ea 0x16ec521885d10aa)) (q (w 0xac270806d00ae 0x1b600382d1018e 0xb4400b83c5161d 0x19cc77f890e815b) (w 0x340c08080af815a 0x1b42e38135167a 0x160c063802b000e 0x2684607890e80db))) (q (q (w 0x3bfc53f89008167 0x163c00b85bb0252 0x19ac059880d167a 0x171c53f80248167) (w 0x4a45308a430b76 0x4046638d03108e 0x1c2c1806d0166 0x31c015876909c2)) (q (w 0x389c6168d58804b 0x1b621b899f19be 0xedc3398b191261 0x25bc03783c5063a) (w 0x16ec53f806d026a 0x29845c08c491486 0x211c42681290f3e 0x16446638d0310a2)))) (q (q (q (w 0x138400383710202 0x94063802b082e 0x3bfc406801680db 0x2ba037c8f91262) (w 0x1c03781350b1e 0x4d477f80ac80df 0x2be003892f121a 0x337c73e857300dd)) (q (w 0x15e02b83b7015e 0x1c1ca825d0069 0x16ec521885d100e 0xac012806d00ae) (w 0x9629380c709c2 0xae4cf8c0f1219 0x3bf41e883b11201 0x9603680250082))) (q (q (w 0x243c1f6849b1931 0x1bb438184b50bae 0x1c6c2e880cb11f2 0x240448d841708b2) (w 0x13ec3308911120e 0x3a8c00c40358a32 0x215452d8ac10cee 0x268c27085d71486)) (q (w 0x90449140198cc2 0x1c4cc89ad0032 0x1d2c01a8c0f004a 0x660158675004a) (w 0x1d4c752866711e1 0x29ac61788d10452 0x90442a8c011246 0x268c4d28b3d1486))))) (q (q (q (q (w 0x1714399858309c2 0x19840038ddf181e 0xae0638019004a 0x171459e866b121d) (w 0x198448889071236 0x642c180250056 0x3e468140198cea 0x198450c8a2f135a)) (q (w 0x40401280c70916 0xae00c8591000e 0x289414a869313a9 0x31c521866b0b7a) (w 0x21346b28b81065e 0x230c5d88a2f148a 0x2984012866116ea 0x1c00c8c09108e))) (q (q (w 0x160200cc02b09c2 0x28bc28c8de1167a 0x1b22015c6610602 0x90448d80358356) (w 0x160c06383010056 0x64168802509c2 0x138401a402b800e 0xd6003801905a2)) (q (w 0x24f409a86770159 0x31c01a891b0482 0x943308007145e 0xac4be40258032) (w 0xf143648025083a 0x6416884e10cee 0xcc412e402b800e 0x2d5c14f8a6705f6)))) (q (q (q (w 0x17412587d70faa 0x4bc756816d01ea 0xcbc10c80ad0252 0x1384011855b0626) (w 0x5c00382d1078a 0x28ec2bd8a8a806b 0xf4407a83950baa 0x4a43da82b11d5a)) (q (w 0x8640568417006a 0xcbc4888913006b 0xac36480250cc2 0xf1416880170eb6) (w 0x1c27080190cee 0x24cc49a80348083 0xcbc3ad80410482 0x107400b84e10cc2))) (q (q (w 0x1c1688677078a 0x31c0158019004a 0x504225824e8033 0xae0f781ca804b) (w 0x19dc3358017144a 0xd62c180c7000e 0x243c38083710119 0x80c1f68c2d1262)) (q (w 0x21b452d8bcd0532 0x241406d860b10d6 0x124433b8efd002e 0x160c3028007065e) (w 0x1b9c1fa8703097e 0x19845c789590b76 0x64008854b0e32 0xd601a80c7086e))))))))) (q (q (q (q (q (q (q (q (w 0x237c77e84e911a9 0x5c482849107da 0x23dc335867711da 0x1984003803511de) (w 0x6400887190a96 0x1b0c12e4035818e 0x243c02bc3950083 0x3bf41e889011222)) (q (w 0x19dc1668017120a 0x2e3c3818661000e 0x1b600c80110a96 0x377c00b80571449) (w 0x370c33b866b07a2 0x1984003806d145e 0x1b601a80578182 0x1be42f8de510f1))) (q (q (w 0x37470a84a50389 0x1bc046cd6700e6 0xd4c0128265050a 0xf4c1e886eb04be) (w 0x19ac1668e21002e 0x62c08089750cee 0x1c2c1803500da 0x152c3a584fb0cc2)) (q (w 0x31c00c80110e32 0x21e41e282f2806b 0xa14046885f047a 0xd4c4ba802504ca) (w 0x62c08086eb04be 0x388400b83d307a2 0x19dc33582cd00ae 0x1d2c27d8661000e)))) (q (q (q (w 0x6400887190a96 0x35c25280be804b 0x1cc12c82c301ba 0xfb41c8890c80af) (w 0x267c5068efd078a 0x1c6400389bf0922 0x5c38180c7086e 0x3884330867703c2)) (q (w 0x64008854b006a 0x7bc03488ba806b 0x265c36388f7135a 0x78401a8a2f144a) (w 0x1c0c33b8025002e 0x152c00386611c42 0x31c21b80190022 0x40c5c083f6804b))) (q (q (w 0x3a8c60a83d710f6 0x1b62d485aa806b 0x24441178cd103ca 0xf141c88035141e) (w 0x9421b80070cc2 0x442a58677002e 0x1be06383ed0032 0xe44777806d1201)) (q (w 0x267c66c822f19a2 0x10dc00383ed00de 0x19dc0f08017018e 0x442a58e210cc2) (w 0xdc4159406f8032 0x16a412e890f0ffe 0x1a14498861d0742 0x8bc0318cd11a3a))))) (q (q (q (q (w 0xb4c5068ac10e02 0x31c21b800700de 0x78400b866b004a 0x152c71086610cee) (w 0x24c2031c0190022 0x30ec645890f0482 0x2b04380821905a2 0x289c4c6406f85a6)) (q (w 0x23600b83c5006a 0x35941b288c10ead 0x268c5fd8ea307a6 0x1bc0f781cb011a) (w 0x5c0f080630b06 0x198433b866b1c42 0x64008854b000e 0x660128733018e))) (q (q (w 0x221443d8b8109f9 0x288c6598c4f1356 0x1f2c710801703c2 0x31c21b86770cd6) (w 0x152c7598a2d146a 0x1c00c82690022 0x112c36640198cc2 0x1c642a58661028e)) (q (w 0x3acc29f89f8804b 0xef43d640638032 0x5c0568a231076 0x279c20b86770cd6) (w 0x28b44e989ab0cea 0x44330800704fa 0x216c008406f80c6 0x1be33a806f00c6)))) (q (q (q (w 0x9cc23a832b0311 0x1945c38891068e 0xf141f5883b0fde 0x27bc33b8417002e) (w 0xee44cd80c70cd6 0x4403789f3006e 0x18e00c800700c6 0x322037c01907c1)) (q (w 0xda43ef82451596 0x2244097806700d2 0xfac6b6827b1076 0x7bc10c82d1082e) (w 0x42046c0650d2a 0x641dc899b03e2 0x2be1e2808c815b 0x18c003806f002e))) (q (q (w 0xee44cd803713e6 0x107c00c80ad018e 0x13b401240198032 0x24cc53389cc804b) (w 0x21e46ee80b50fe2 0x166474f80f51de6 0x298c20684cf1386 0xd04063843716d6)) (q (w 0x14fc0088677002e 0xb4c3358e850de2 0x1c1459a89a305a2 0x1c33080190aaa) (w 0xfc1208932806f 0xdc5078bc51222 0x4416982d103de 0x5c29f89a30682)))))) (q (q (q (q (q (w 0x19840038677166a 0x1ccc00c85550e0a 0x298c267403780c6 0x1bc42aa87050232) (w 0x1be00c866b1d0a 0xcbc49181df1261 0x5c3828b35000e 0x1a0c33585550cee)) (q (w 0x6429f80110a56 0x2b60318037018e 0x1b3c48081df121d 0x2cd4003832f015a) (w 0x155433b80170e0a 0x4429586830cd6 0x18c01b80190a7e 0x2b6063843700de))) (q (q (w 0x62059c81903e5 0x20ec4874025804a 0x262447640bf9202 0xe544a3801711be) (w 0x2ec43f280e7118a 0x14ac341866b017e 0xd9400b85c5082e 0x2cd433b806f1a8a)) (q (w 0x1c05680250022 0x642aa870500c6 0x9601b80c7086e 0x2b643b883b10bd) (w 0x32646f883b11d9 0x2dac2be80b50019 0x267c41d8a0c816b 0x24c41d089b88197)))) (q (q (q (w 0x228c06440db9582 0x383410a8691114e 0x35943df8b191e1e 0x1fc43fb87f91702) (w 0x7bc1ea892305fe 0x12b406d861f002a 0x3424684c71c4e 0x3d40568573016a)) (q (w 0x133c2cc8e9f0a1a 0x2dac66c8a63081a 0x18c19780bf0196 0x1c1459a8025000e) (w 0x19dc00b843700de 0x19ac74286f10aaa 0x6429f8011082e 0x2ba012c0c7006e))) (q (q (w 0xdc408a890f1226 0x5c008866b004a 0x2cd433b806f0a7e 0x1c14031874b000e) (w 0x31c21b80190aaa 0x4644bb4025806e 0x19ac0468a24806f 0x19dc4d68017078a)) (q (w 0x18c00380c7166a 0x19840128a2f1472 0x643828555171e 0x112c440887080c7) (w 0x21c40b6406f89da 0x2c540378200811b 0x2e3c01280630022 0x198400c87050aaa))))) (q (q (q (q (w 0x4458a806f011a 0x15545c7802500c6 0x4633080190e0a 0x3200cc69f0da9) (w 0x5a012c5ad0b36 0x11f423d4063972a 0x128a037c6a50daa 0x235c4f2408d8a8e)) (q (w 0x258401c8a0706be 0x245c575886f171a 0x29a43f288cb11a2 0x17340088a310742) (w 0xe62c1800701ea 0xc540d68bbd108d 0x160c2e6840112c2 0x441af8b8c815b))) (q (q (w 0x6540f78342815f 0xbe417e85071016 0x5dc6268a5708a6 0x2e8c0c983a3010a) (w 0x1f045488afd114e 0x22fc25e84b90f3e 0xdc411f88c51172 0x76405789171762)) (q (w 0x2d940a68bb711e6 0x9c4f280ad140e 0xcbc2c180391352 0x3d42e680111462) (w 0x90c3b04039800e 0x15f40e840ad9696 0x2d62ca85510f26 0x5a05fc4db0eb9)))) (q (q (q (w 0x15242a740c78cf2 0x32e25085648193 0x1a2a06dc5590bbd 0x1c7c19f40dd8246) (w 0x3e61a08b4e81db 0x2bba066c5470199 0xd0409040ff876a 0x4161a082f28207)) (q (w 0x23c2085c71f12d9 0x1402b41158d02 0x45e3418acc80af 0x251208dc6811129) (w 0xaa4051411f8682 0x48637289588147 0x195a091c56904d1 0x194c13441438e3a))) (q (q (w 0x5760f6818282b7 0xe92001c32f0005 0xd0449b41618682 0x230c27082e68307) (w 0x61613487330806 0x5a0c3c2c1002d 0xae400b418983fa 0x65e1638016832b)) (q (w 0x5a0d1c66f002d 0x199400b41ab8cbe 0x1ee03d8016838b 0x5a03fc07f002d) (w 0x1d400b407780ee 0x726110801680eb 0x5a0e5c227002d 0x95400b41df844a))))))) (q (q (q (q (q (q (w 0x78611a8230802f 0x2020f2c2350419 0x2ac41504081846a 0x3ae1d880ea83d7) (w 0xe4a0f8c2d91df9 0x445ac41f386a6 0x9245f5808a83f7 0x3aec16c408b849a)) (q (w 0x11412441fd8562 0x11641787d700c2 0x12606b804901a5 0x5b2101c0770da5) (w 0x7ec0a4820b8086 0x5b40a481fa841b 0x4fc6734149849e 0x5241ff81fa827f))) (q (q (w 0xe5437d8772842b 0x196409483350676 0x2a4453087250396 0x154409f820c8397) (w 0x4240fd420d8406 0x53472a8d671032 0x88e0218afe8443 0x39fa112c10d03f5)) (q (w 0x167427b422796ce 0x89e4da82271c36 0xcda02ac09b00a9 0xfb41c8409b83c2) (w 0x8b613888088453 0x74a117c4091945 0x168a118c5310956 0x13b407783a9004a)))) (q (q (q (w 0x3be256818e804b 0x1a6c13180250bfe 0x5fe0bf825c804b 0x21220a4c2010291) (w 0x13b411641818302 0x12c0278808831f 0xce415181e08097 0x13e172815310fe)) (q (w 0xb8c19a81c904c9 0x7ea0a9c8e30776 0x74c0bc817b05d6 0x4fc0fd4201839e) (w 0x8d603d8164845b 0x147a02bc09100ad 0x18b2048c521092a 0x284a11cc69503ea))) (q (q (w 0xb645d4423d893e 0x91638f87388487 0x3e2125c71f1519 0xedc6d7424d8f3e) (w 0x1de435a81e0849f 0x5344a186f908d6 0x94e38f83b11d8e 0x7ea07fc25f01fd)) (q (w 0x26004800d001e 0x5dc00d8bf908f1 0x22006c1930332 0x3e066808d0216) (w 0xe4c05a87810011 0xf4c1e88b6b06a6 0xb642a880071dfa 0x2362a8861a8037))))) (q (q (q (q (w 0x2205ac37112dd 0x165400440cd96d6 0x2345b58617098e 0xb8c04d410b8aa2) (w 0xb646fa800514c6 0x26e09f83d1042a 0x14ec66888210199 0x35340368008819b)) (q (w 0x135c046406d99a2 0x179c2ee8008811b 0x7ea046c54d011a 0x8d2021c04300ee) (w 0x12dc2e5407781ea 0x2c60588008846b 0x9641df82a7115d 0x96e2e0836a84ab))) (q (q (w 0x50a138c2a503c1 0x55c37c8ae50dfa 0x9640f041439be6 0x324c5d281fa84b3) (w 0x852139c0970786 0x14c138427b9ace 0x9c616884c280a7 0x67213ec3691ae9)) (q (w 0x15b46ed419d8386 0x8ba0e1c3b104a6 0x50c0f0422f8e1e 0x2b9437c805b04aa) (w 0xf040ab83a71be6 0x50e08e81fa80b7 0x120c373860f19d1 0x4642878b7b090a)))) (q (q (q (w 0x55e2d7811908f6 0x65c30380b101a9 0x72469a40b180f6 0x5ec1bd41978792) (w 0x18410d824884ab 0x130c347811480c3 0x12fc05888f28437 0x1a842f840b1896a)) (q (w 0x7ea140c71f0e16 0xa36276810d106e 0x89c0888bb31169 0x13b429e8bc11a4a) (w 0x1bb419081fa8223 0x14447558af701ba 0x7e408c8147106e 0x37639184ed0a32))) (q (q (w 0x32ca02dc5f500b5 0x221214bc1ef078e 0x2ac458e424d849a 0x23ec00a42998d46) (w 0x8f429c429f80ca 0xe340f582988543 0x17c42e441eb8d46 0x21d214cc6a31052)) (q (w 0x1d6595808f00ea 0x15d20aac72302a9 0x88c11240018002 0x13b40fc895b1cca) (w 0x89628c89f7164a 0xa8e2b982430cba 0x14345af814b1d55 0x16144fb81f91cca)))))) (q (q (q (q (q (w 0x168c37b8741122e 0x2c8434d8e45071a 0xa962b985190e12 0x206430f811f1351) (w 0xa340fd83e71456 0x399428680f5021a 0x2c9427681f912b6 0x47e2b9851913ee)) (q (w 0x13cc153c56b1bf5 0x123425b88b5087a 0xc9c5a481291942 0x6844038c1f008a) (w 0x3d4442888314b6 0x2d941f680b90c62 0x28c419785730a32 0xb442c2891703de))) (q (q (w 0xaa60328a2b0e46 0x3aac299856b1169 0x20440ec88f28567 0xacc094814b085e) (w 0x20dc5c681a102e2 0x28ac39182a911c2 0xe842e682d100ca 0x28fc49c89a9035e)) (q (w 0xa640f58c0f0d22 0x245c1c688291d26 0xa94510811f0b0a 0x28542b98a3d0546) (w 0x5a40a08042823f 0x1d4412641eb82de 0x2be2126c0651966 0x2f6a151ce630296)))) (q (q (q (w 0x33a44aa846b1196 0x24e4151848506ca 0x6bc1268a2b01ba 0x1c3c1f38a2103d6) (w 0x143c4d486e50dce 0x7e408c822112b6 0x162c4fb891709da 0x146450a811f0b06)) (q (w 0x3344fb411f8ae6 0x47c05b8a3d0b22 0x1b62a3806c83d7 0x4408f81eb122e) (w 0x65e0cb8334823f 0x71c26a809301a1 0x14dc26040938be2 0x664456817708e2))) (q (q (w 0x1f0454883a30326 0x231445c823f0fca 0xdc45d887330b9a 0x16bc2ce800881a3) (w 0xda41b78a9a838f 0x89c2d7800883d7 0x44629e8111136a 0x89e3b18b4b0501)) (q (w 0x1d4c27183e90235 0x2bac53585030a12 0x8f4077852e847f 0x363c2cf86ef0dee) (w 0xe3434d82631642 0x93636e8c5481df 0xe9c37e80531ce5 0x179405540538956))))) (q (q (q (q (w 0xab445140ab8e4e 0xa14143804901a6 0x27441e883af1b92 0x7476f404989ba) (w 0x76659861f1166 0xa066f68e650519 0x10a029c05303a5 0x51c0b681b5021a)) (q (w 0x3b449f814a83a7 0x14640fc84ed031e 0x1c3c0d580ed8e3e 0x8be08e822e8357) (w 0x7ea146cbb711e5 0x15240a386e31ace 0xb441a08ddc83f7 0x2d2c31788c68547))) (q (q (w 0x13b411182250346 0x2c9428c89f703f2 0x14342028a20844b 0x1b52152c5ad053e) (w 0x2a1425485310196 0x1a6c317814b047a 0x2884012822f04c6 0x24e41d0825d104a)) (q (w 0x6bc15288b50176 0x245c59288ab044a 0x13b43b48a2b1352 0x9628c89f703f2) (w 0x32e28c81f903a5 0x59c0a885b716e5 0x8bc3878b7b12b6 0x546448a2101ea)))) (q (q (q (w 0x24e40a380cb035e 0x22e43cf8a9114d2 0x28f41b88bb1118a 0x27dc27681f9004a) (w 0x26a450a89170a32 0x1b6417740259456 0x5dc0ba8477010e 0x64c0cc85091812)) (q (w 0x21a43e08aeb1522 0x12fc305887310d6 0x32e2e681d70202 0x5c69a80330145) (w 0x2df42b783d302ca 0x2882019c2d900f6 0xbc401680a38346 0x29e20a8c9170202))) (q (q (w 0x52c00b8d35005e 0xcc5be856f07a6 0x1f42017c2d900f6 0x396c10f812b07de) (w 0xc9419382fb0a12 0x21ac403879f15d6 0xdb41b3815110e6 0x23cc25f80cb0c16)) (q (w 0x75c2e683a1005e 0x28c408f80bb1272 0x245c08082d11396 0x396c051402f942a) (w 0x28f45d888bf15fa 0x245c080811f005e 0x105442b402f942a 0xfa436e86890c9a)))))))) (q (q (q (q (q (w 0x2dd42848c0907de 0x25bc3ff88890ff2 0x13608082d1009a 0x1b5436282ab0795) (w 0x2c846de837d08fa 0x32e11d82630d36 0xd9406583711479 0xd410c8a21009a)) (q (w 0x9427d802f035e 0x245c518811f0ed2 0x28ac4d48a1513ca 0xbe57a87f8804b) (w 0x6f40dd80a91e29 0x26c411c8885062e 0x87c10e878f0f22 0x32e30f82d10302))) (q (q (w 0xc644248af5111d 0xbf45f380f70196 0x1b541a286ab005e 0x12fc23e848704ca) (w 0x23cc28781e70312 0x24c2348407002e 0x17c40218013023a 0x4a40a0814b0b76)) (q (w 0x63c51082330242 0x88c0d580ff01da 0x272c518811f05b2 0x26a451582d113ca) (w 0xdc428c81f90e3e 0x24e40eb8227147a 0x28540128a3f1d06 0x12c57f4017922e)))) (q (q (q (w 0x7e438f870f01da 0x2022017c2270a32 0x20942088ad30252 0x6bc0178a211076) (w 0x89c51e8371002e 0x279448b851903f2 0x28fc38f89a91456 0x9141e94017804a)) (q (w 0x17c023402f85b2 0x29c10e81310836 0x114c394800d0f22 0x64c247817702e6) (w 0x1f045c08c490d26 0x2144423884d135e 0x396c1f681f703ea 0x68c510802d0c3e))) (q (q (w 0x75c0178a3d06e2 0x47c16c8b451272 0x26a451589cb1462 0x28f2006c9170202) (w 0x1341b283710dd2 0x6bc08282191442 0x5c4fb8101001a 0x47c5158025147e)) (q (w 0x28544f289171462 0x2d2c140400d9352 0x5e28c81f909da 0x1ffc5ab818d1161) (w 0x75c1d0842f064e 0x328c2dd893907ce 0x18bc22d89830252 0x288400b842d1d56))))) (q (q (q (q (w 0x22ac32d8837147e 0x2c9427681f9044e 0xb4448b851913ee 0x2e451040178e46) (w 0x245c00b81010cb6 0x214220401793ca 0x1a462f8025810e 0x1b5414383aa805b)) (q (w 0x23cc26a83d107a6 0x64c0b98175005a 0x1f6c4e58a311746 0x3e43fc87bf0fee) (w 0x7bc3868a3f06e2 0xeaa016c1d705a2 0x371c373826100de 0x24e4004802d01ea))) (q (q (w 0x395c7418eb90696 0x7bc3868a3f0d6a 0x13b40fc865b1442 0x285448b811f0a32) (w 0x27da004ca3d05a2 0x5c51e800905b6 0x26a400681c5035e 0x2650a89e5122e)) (q (w 0x3628c81f90165 0x9c49c83af00c5 0x2e92016c313002f 0xe4c47981e1050a) (w 0x28fc1e480e704be 0x16c6fa8a3d0b76 0xb8c0168cab00a6 0xebc107856d1d8e)))) (q (q (q (w 0x344fb80271272 0x53418989e5122e 0xb65a586a2801b 0xbe1678b3f1899) (w 0x6d40b58ba711b9 0xbc17e80f5045a 0x231445c879f1522 0x206450a8a3f1762)) (q (w 0x13b428c81f91d56 0x21142dd814d0e4e 0xb451e825306e2 0x196c7558a2103de) (w 0x146427681f91032 0x22a40e28727122e 0xb60a68a15001a 0x196c51081ef0db5))) (q (q (w 0x32ac3bf8a3d06ca 0x27dc08080271272 0xc4c00681c5005a 0x245c08f8a150012) (w 0x7440f9400993ca 0xb641e8856707a6 0x362a38cd1016e 0x34052869d12dd)) (w 0x27dc48b83711352 0x3c51f8733019a 0x3600480b7147a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16980574433),(1,2150148362716445149295238034014212),(3,52),(4,9150593985087391629365),(6,74961887286764798488051765),(8,249),(10,314467903544854216182614892585),(11,74960152707284090652893224),(12,1071982619355644077),(13,9408974508407322492968),(14,2194800016948243749528542301667804039878089432747946950669),(15,948327659004351385512732008535),(17,215426352508435134311181918215),(18,17613609726801645126155907480527446029),(19,9149967906664062820383),(20,103372308125991632708026390),(21,250093207781356225953725227025),(24,309514329740850455494674063382),(25,1139496477699219496),(26,314467903544966815519147991081),(27,134155519828125),(28,5497701759844109426719),(29,309073252423276170384538187657179788771233073170071596),(30,812187196989031197201966637124),(31,572004985190408223),(32,31133566480219647456485417),(33,9799016488),(34,125730978770831759502508039),(36,123707340488849),(39,74357424376948135702872105),(40,927845989125062799),(41,4665503919204469264050270153916457),(42,6383285104566225485957),(43,95118360191109),(48,89464311009555304971272199),(50,3984960646211910934569),(54,15101255837),(56,118210990080135),(58,66498779107938667024392232),(59,82473103196181),(61,9731907624),(63,13490004008),(64,7379346223155702169641),(69,4237626198995285220979917919008450497973714952),(70,140202833780937),(72,1540278906820091926),(76,9298172441827256950940),(77,8486475168536646312110),(79,614084758006532751171282772116),(80,110511590113415),(81,16643817512),(82,15099961385),(85,1013428677844066463),(86,626472622282202528709376286908),(87,118210990153877),(88,614084151809489347552872046632),(90,93091900179181632183771165),(91,16980386007),(92,30528513220555479965835284),(93,2072735),(95,972888033719779473),(98,136351724208254),(99,1646632),(100,118211393167519),(102,15101255893),(103,62871743390167550533894278),(104,11602063187185789429733267926952510140978055847956),(108,972888030967939205),(109,140202833682591),(110,8523386672183629832349),(111,124824616379946375282081811),(112,12282208401),(113,140204713083111),(115,38388006895683748143276049),(116,123709488275657),(117,1148553160346271927),(119,9335169519913199657117),(120,139102516404381),(124,11363649245956488470569),(127,1148556455189905461),(129,33249260523575288963399721),(130,31133566480215799031472148),(131,3099179116718851145732),(133,15101313237),(135,16644497532),(136,9408956488511255027869),(137,711654512695975969),(138,4021840609816753848364),(139,33551455035463848864268334),(141,32946918338680239438708780),(143,14429167669),(145,215427258796971475661654056989),(146,9408911461309530554439),(147,7822122130718134927413),(156,25692293347692855668432917),(157,93693817303195486557298695),(159,118761551487123),(161,117107988775046),(164,118761551487112),(165,136353871487108),(167,959367336615452819),(169,1148518521837371432),(170,8523395679382683246727),(171,631423776943403061918433869981),(172,126034243351505880654192681),(173,314468810091766587698415312928),(174,51509734987502575441508606129801043986),(175,136350113390724),(176,20937876497287303352027812375535460393),(190,136352931922057),(191,31133455732201210788618281),(193,71947000835518941093781409164471451652),(194,4685909891720541544477),(195,11879686184),(200,4949472510447811748475113827795076),(202,11879702568),(203,9334908285843359842344),(205,1720444885033402430),(206,67404551135445953629249676),(209,1876008),(212,2072639),(215,1116992766971650089),(216,117112150016204),(217,12987079838376689066064),(218,118761685508244),(223,66497967581804913314947220),(224,123709823844559),(225,9408812373322373718057),(226,1892392),(227,121510330744989),(228,100617059360808),(229,124830114095201073207369768),(232,1144019320927789214),(239,100616522227752),(241,139103723847767),(242,1026911433608568873),(244,8376949633909195151592244694401028),(245,14610384314609596538926),(248,17114046504),(253,118210990170258),(254,10921269684299194867720),(255,117111478468741),(256,67102393526066486445260932),(257,123709353402408),(258,123709958062225),(259,38387195256937462955900969),(260,15237582622516415488022),(261,118757323235368),(262,123709353812008),(263,118209782366367),(266,972881985398784132),(269,419248647445001158117422461115997849239593),(272,118761685704861),(275,1148557009845149909),(276,309515538334565624204746891293),(280,569519521424225362099119054998),(282,12986944727638216351775),(283,314474552378729280099683065878),(287,567611759686261083829213983907959919706132),(288,1302685),(289,16979828776),(293,140202162249885),(294,1860047126156435494),(295,140203236507807),(296,123709957972125),(298,57430876266167012653449360),(299,37480611392548597035008028),(300,1035923033259294761),(301,31058091864822553948821030707559454956628245471238),(302,11437445230550093045801),(303,1135011021691519029),(304,140204511649982),(305,16980418737),(308,8322211925),(311,12101501001654058950673),(312,93091900048576693099929641),(313,61964311196232624658071697),(315,123709488177311),(316,391859900583944221),(317,972881985398816914),(318,1711436584052023349),(319,9408956494009484419229),(321,841840031871594702192673103892),(324,65969835572562788519445135619644628998),(326,1117011468333793296),(327,139104999874717),(329,886396201694690895436865437737),(330,59485508650031222213458178638443257922),(331,255046175978761046807904854036),(332,9408979024651803615389),(333,126455716831369),(334,139104865755350),(335,5131994361728353441517623035994153),(336,609137834143087116481216250006),(337,11363649243207575085076),(339,74357018548593358036713543),(343,1022569605757958913582919131167),(346,11363757331797856657444),(351,936844940431990924),(357,139102651064477),(362,69288058011655607540941719208565481478),(363,124826276897675129070723119),(364,1450024),(374,1878122549037973564),(384,4685909891720541708343),(387,9372062982218202144853),(394,38386973855493776128262164),(399,93091014604860055328292869),(405,8782545832198088725157469804109853),(409,118761551274134),(410,104465886920854),(420,37782141979262745380798493),(421,140203706245335),(426,17114652855),(428,4095636594410358423596),(429,1013427577661497477),(430,123709823844497),(432,103365905580191),(433,1117016417612955807),(441,4686036004055584063548),(445,7010514936568910889104),(448,255041944812161356952164941846),(453,314473645684251962642765398038),(457,9298010295745312423989),(469,17114325164),(473,105016045330589),(481,86321730297989),(492,9039863975001919627396),(494,30226798351064124178899015),(504,1720444885033271343),(509,812186592452325406393152118854),(511,104465886683271),(524,12617996332615961337863),(528,1544803399852851260),(532,4095636594410694066220),(536,17114259603),(540,15101288649),(547,12987079838376689000521),(549,74357424381469331744276617),(550,544758907139085357161963921540),(560,841831266642862133021270769670),(563,139104597278894),(567,114860939934234693262360653),(569,139104865665236),(585,1117016417478811854),(588,140200350531743),(590,128452427041132916653998094),(597,126457260597391),(600,945879886450947027661186392086),(601,1639370194458026028),(610,1148557009576452269),(613,17114456223),(623,123709823819983),(629,27808430166968156451012616),(642,93394131706165425517174820),(651,9261364524272049627284),(661,38388006954235494054682697),(683,232759024547746369773009969159),(686,309521885453296455196713787433),(689,129661795582611912733114394),(698,16980574262),(700,3579078225696647258134),(702,1013430327178862751),(708,255044968012293734397047472136),(710,107606942294677603507347529),(711,31133566511758590756855830),(719,1139547059999326365),(729,140204243140780),(735,122408425186410819356295234),(743,12618144960200965808201),(745,12617875615),(760,1148554259388358860),(761,9113547359708362563741),(763,309521886043722871594081992733),(765,1008928926440464542),(771,923334691171475592),(780,389300641935207681905832873525591345864708),(784,262474421489161483201370275844),(789,16980386005),(804,136353737252998),(807,1892424),(810,1013427024684040328),(819,14093884498192760496175),(820,1116979574845399063),(824,13134536689678197006341),(829,12101501009351378804744),(831,38386973855493774584840214),(838,37783433305411993916276796),(839,93091014622876103306788905),(843,1639370194458083372),(852,1135037413527748797),(856,1648378493358686254),(865,93997782959226897801060393),(871,4686035998005518393373),(881,118760745984135),(922,4612122919274396909628),(923,12101501001654193168401),(924,140204713099453),(935,2535563662182935433296210846433284),(941,210474592351293612112073793541),(943,135252212441139),(945,140204712845519),(947,972863841242325125),(958,140203706269886),(959,127006210973855),(961,1540282755446136851),(963,87421107708039),(965,1787965337157812228),(966,1751958533056086060),(970,1769972931565568044),(973,255044061059611542803102113814),(975,3547445),(976,17114259632),(978,115465919361883271307444302),(981,124826276812127629019258942),(983,3547409),(984,14352044320389790793794),(985,11437553313092724973609),(986,14647106643980540108804),(991,3514653),(992,3547421),(993,16644874342),(996,3514655),(999,3318049),(1001,232759024658453856363122958367),(1005,3481897),(1007,3547433),(1009,14942340130748496445506),(1011,1148557009844174920),(1013,1842030525603495980),(1017,534835433903381346915031785508),(1021,990889235472162964),(1027,3547447),(1034,1148553159809163421),(1036,118761685704839),(1038,3252549),(1039,1720444882952609847),(1041,124825059254940277282226198),(1042,93997782959210404992327709),(1044,16980222109),(1048,108313439240333),(1052,1878068121400131634),(1055,21103644591356310488466181659103166495),(1057,140202833797328),(1061,963870386419851397),(1074,14647097636781151133702),(1079,3514721),(1086,8080633274370178130068),(1093,3579060206902842753046),(1106,118760745967749),(1108,127005875339414),(1110,14093884496543895789647),(1113,314470321470415540720478142508),(1114,136354073264332),(1115,136351724003460),(1118,609136020532996765652469596308),(1124,12544348975607361216585),(1132,15101296841),(1134,990910679572619397),(1136,139102986592444),(1151,104465417224349),(1166,421971238626495623837783361260723659489286),(1168,37783433305411993446514748),(1170,140200014823574),(1171,954848892909838389),(1185,140200014921878),(1191,140200350310545),(1194,8458309563629885161168886575833129),(1200,1531277205459083284),(1212,1540284404982276118),(1223,2535563669436711720926666868187157),(1224,9002997515050206601364),(1226,1013420427144495239),(1240,1819512527466643500),(1241,21103583771355530530903585417742024712),(1244,215420307399721715249061290004),(1249,123709353918621),(1282,124825391327875845084078121),(1288,115757857240823535854067743),(1300,38388006895682650913603616),(1317,614085362469514625425756889238),(1318,1720444885033271358),(1320,1540282755446382614),(1325,3416421),(1328,3383639),(1330,31133308234815862963617800),(1331,3383607),(1332,14093884498192760234015),(1333,3416445),(1335,37783433354953239219109968),(1345,1540282755446104086),(1347,93694961032856553415680031),(1352,3383679),(1355,38388006873161902319960095),(1357,1783483730447679532),(1361,262470492037476332793191841836),(1365,1148554259522642124),(1368,12819202207),(1369,1117016417411727519),(1372,14563311688),(1375,38387896242220013063675951),(1377,6936691930377139413132),(1383,1148505326489878670),(1385,93695551301644764466978838),(1386,3137889),(1388,1860053722890649650),(1389,932341889620869256),(1396,140202632208543),(1397,3416405),(1398,29319919527918515348176916),(1403,9076784491345179041942),(1406,3449173),(1410,1148557009576886460),(1415,255041944922841821394422276118),(1426,16980549716),(1428,1540300897656692758),(1430,2576128490155799620174094440783916),(1442,17114202271),(1444,15089819494550180372486),(1445,1139547059999383758),(1449,8117526762517597233299),(1451,3416373),(1452,136349240836228),(1454,9408979024651333779644),(1456,232727055492779409290515403421915832835597604177027094),(1461,123709555384525),(1466,3514709),(1472,3383655),(1474,1720444883154198590),(1477,7010478902823754031246),(1478,136349979156614),(1483,140204712779959),(1485,15237582613719651172374),(1496,14020097521897922011165),(1499,118760745910417),(1505,118757793005701),(1508,3449175),(1510,3449161),(1512,29319919473868721944264712),(1514,3137847),(1515,314473645684251975838515740710),(1516,11812593807),(1518,1107986125593870486),(1520,1040432131183132807),(1522,37783433305410893599178784),(1523,11363464596172743024676),(1529,1139531116677685405),(1534,1724931989905834064),(1535,38388006895682650443800607),(1536,3514711),(1540,12544222866021097578525),(1542,314474552489270129104798400543),(1543,1499293),(1546,314467903544966805623409025044),(1547,37783433305411993916112928),(1552,11812462749),(1568,37783433354950489835978772),(1569,14610298737421724516418),(1571,1148557009710989502),(1572,3481929),(1579,12618144956902162473030),(1583,89464237146016167200342024),(1587,12544348966810663952413),(1588,29319919505397767626555414),(1591,63475173286816934754680979),(1597,15385134050509878386741),(1606,12986944728738600427593),(1607,140204712829085),(1611,136350113390646),(1613,16644890724),(1621,2072759),(1632,17114300561),(1643,38388006895683750760792096),(1651,118761551216787),(1652,12685000861),(1661,309514329740872988338164072470),(1667,14093884498192089145375),(1683,37783433354946641343717405),(1685,123709353959581),(1690,16980091054),(1697,1013428677374484637),(1698,1540255),(1699,1117015317564457119),(1700,3481959),(1706,140200350449823),(1714,3481957),(1724,1540279),(1725,9150580475938649784477),(1731,8523395679932774531204),(1733,123709353525384),(1735,139105000005820),(1757,119688342168844044039979074),(1764,12819292332),(1765,932341890560434316),(1766,1040449725315408017),(1770,118208171507848),(1772,29319919527915765965029384),(1783,2941239),(1786,1523889),(1793,8080520668436440973452),(1796,38387896273767753061204000),(1797,1720444885033402462),(1802,114358941221000),(1803,1117012568382750917),(1813,15101313225),(1814,62871669684270893469147278),(1815,1116992773749923863),(1830,1855527031841275912),(1832,66797837569700770466988063),(1835,17114652849),(1839,139103322054813),(1847,38388006945224996063715360),(1852,118757323341833),(1857,140202162692255),(1874,14020088513049064284205),(1875,12986944728737324982289),(1876,302086991293749620346058063892),(1877,9076770979996205965462),(1884,9408879927867479834831),(1891,118210252169382),(1892,140204712902839),(1899,15237474527328594370598),(1904,140202833535135),(1918,17114202269),(1925,140200350449836),(1927,1603340847884836900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2ac007c0271271 0x326a016c5470626 0x340e280a50452 0x28f406689f7005a) (w 0x279448b8009016e 0x24e2006c0c70013 0x9745a583a10192 0x19b45108825053e)) (q (w 0x6bc4d48009122e 0xbe3368a20805b 0x27dc0808047982a 0x28fc0048917005a) (w 0xb600689a91456 0x28f41b88015005d 0x245c4d481af005a 0x28fc0068a2b0012))) (q (q (w 0x7fc0278b58805b 0x1c9c0a685491032 0x5d40b9801c8097 0x64c0cc827502ee) (w 0x2e046b287bf1e1e 0x1fc43fb87f907e6 0x7bc08082ff052e 0x136655802c803b)) (q (w 0x83c0fd80e50369 0x13451e80d11272 0x76c02589f70202 0xb40a68bb711e6) (w 0x28c44e5811f147e 0x242a48437122e 0xb650a800d1456 0xb541cb88890525)))) (q (q (q (w 0x1a4c34a825d0276 0x28f4032882506e2 0x3a0c1138a211272 0x10dc48b84fb0cda) (w 0xba025c2d10012 0x12c4fb8101020a 0xb40e189a9035e 0x242a48917001a)) (q (w 0x3600486631456 0x26a40ea814d0519 0xdc45108105003a 0x31c51e866d014a) (w 0x47c13b80b71272 0x4042a48a311396 0x2400680e913ee 0x210c51f8a2b122e))) (q (q (w 0x198c004800d09ae 0x12ac0e640098012 0x51c27a81790a72 0x37546378042801b) (w 0x7637986f1028e 0x6540c38ce90ba5 0x3c4fb402d9842 0x3d41418b8c801f)) (q (w 0x424021404b9462 0x2f0a026c16d02d2 0x1340a0814b0086 0x22cc34980a2809f) (w 0x2e1413e87531d4a 0x2dd454888c30336 0x16e39989cb108e 0x17e4568ad5088d))))) (q (q (q (q (w 0x16ec25f8bfd1499 0x10c03d800d11e6 0x16c0258dd5003a 0x1ccc02f854113ee) (w 0x27940048243147a 0x248202dc11f1456 0x23cc2dd8063897e 0x74021807b001a)) (q (w 0x22fc57e804b1baa 0xe541e483650eae 0x15044fb82d900b6 0x90c51e873300be) (w 0x47c51589e50012 0x594047814a801b 0x12fc479807b01ae 0x9c01c8bff096a))) (q (q (w 0x15044fb800d1272 0x28f416c89e5023e 0x22006c0090486 0x3bf451f401d809e) (w 0x2416c801d001a 0x1bbc37b82a0801b 0x1a6c6c78d47116a 0xe344148bf304c6)) (q (w 0x7ac03082888073 0x8fc3ed875705ea 0x1ffc4018aeb14d6 0x13ac126882c8097) (w 0x1dac2df83e904de 0x29ba027c4bf00d2 0x12fc0278dd90966 0x292a027c73300d2)))) (q (q (q (w 0x16ec100405b9a8e 0xf241b28389182e 0x23cc0ee82cd0786 0x1e343e68893009e) (w 0xe541cc87951362 0x157455f804b04ba 0x8641688341006a 0x69c0c58a311396)) (q (w 0x2ec51e873300be 0x23cc1b2806280c3 0x351c6fa82730792 0x14c17182e50b76) (w 0x26a41d7820f1d8e 0x2ec51e873300c2 0x2794515811f028e 0x15044fb800d0012))) (q (q (w 0xe3413183d280a7 0xd46068a21147a 0x9c10c82d10682 0x15044fb80531272) (w 0x3400489e51456 0x30340da893880a7 0x8641658119147a 0x18651582211352)) (q (w 0x351c73784690d2d 0x13c0ee82310b76 0x26c43c687cd1126 0x9741ca83990f2a) (w 0x157455f805f0096 0x51c01c8a3d0e66 0x28c44e5811f034e 0xd451082190316)))))) (q (q (q (q (q (w 0x6bc168806113ee 0x8844d4800d1456 0xe64f2800900a6 0x24e460680ef1479) (w 0x27dc01a8a210072 0x6bc10c82d100c2 0x2402982211352 0xd600689e51456)) (q (w 0xe63b1859f0531 0xfa420d841504b5 0x21bc13784450c16 0x200c4028aeb1892) (w 0x76425f80690ffe 0x9c40f680028097 0x21cc3ef879f0492 0x4ec0dc812b0c16))) (q (q (w 0x764025825d15a6 0xb4410c8069097e 0x23cc1668efc8007 0x1504001c9f70006) (w 0x28c44e5811f0a32 0x6bc4d4824b1272 0x2401c8a3d181e 0x52c02a85b28097)) (q (w 0x55c45e85f10282 0x92c38f811909da 0xe451e804b0006 0x24e460789a9035e) (w 0x3401a8a3f0496 0x28c44e5811f0a32 0xe4f28a2b0012 0x363c383c316b1)))) (q (q (q (w 0x22001c0031429 0xe6412b4035815e 0x10400a829104d6 0x27dc0778a21040e) (w 0x62c5188a3d0596 0x2411081af1352 0x11c4fb4015803a 0x26a451f80f50232)) (q (w 0x24515801d0442 0x26ca020c0030a92 0x1743368a2103de 0x24e40a3804102ce) (w 0x285451f8015181a 0x26a410c82d1035e 0x152400e80090442 0x112a00aca2b0006))) (q (q (w 0x1c40b38b5909ea 0x1c7c2a480d9006a 0xd60018009002a 0x4a456986c3005d) (w 0x5408889f7006a 0x7411089a9035e 0xc2a48a2b0012 0x714001c00900da)) (q (w 0x760a3805a802b 0x2794001802b1935 0x47c00a89f7142a 0x2545c68e02806b) (w 0x13cc1d98ab102aa 0x766a388b5003a 0xafc0068ce91585 0x181c26a809702c6))))) (q (q (q (q (w 0x51c6e682cd003a 0xd601a88f28083 0x2400185410082 0x3747558d7a8083) (w 0x11e3918af709da 0x34c5c68ce90339 0x135404b806b057e 0x1d9c00e8d870c0e)) (q (w 0xd40a38dcd059a 0xc0048041008e 0x36ec3ba401d828e 0x226c01e86b10976) (w 0x68447082a6806b 0x12dc2cf88b5087a 0x20ac0948035091a 0x21945a487b3064e))) (q (q (w 0x1ffc41788cb01ea 0xfb40ac80b9008a 0xb441d085cd03de 0x26a40d78a3f1442) (w 0x20a401c89f70cb6 0x14641658cab071a 0x190451889cb023e 0xd600480030e46)) (q (w 0xad40948e790115 0x1e7c52d8a6b064e 0x234c46588070fbe 0x2ffc53483a1097e) (w 0x22d201cc2d103de 0x1ad475c81570696 0x10627685410e46 0x6bc0208039147d)))) (q (q (q (w 0x196c1108a211352 0x28c408f81190a82 0xd451e80090006 0x285400a801d1272) (w 0x263c3ab403993ca 0x232c5758a6b08c2 0x29a43998217096e 0xd041688c0d17fe)) (q (w 0x17425a8e148083 0x3c2c62f803d012a 0xd944c782351056 0x21ac0228b4911e6) (w 0x14145f387d7105e 0xfb40ac80b90056 0x395c32d8a2103de 0x47c28c8041147e))) (q (q (w 0xc3208a311396 0xd0401a8a3d0012 0x24e401c89f7004e 0x279450a8015003a) (w 0xc331800900da 0x96419d40038022 0x1b5c5eb400997ba 0x1b9c28b401582fe)) (q (w 0xae0448620803b 0x292a01ac2d9032d 0x12bc249403984a2 0x65469a83cc807b) (w 0x28aa020cb45076e 0xb446238b0f0e3a 0x3b2449c89a9076e 0x281c4f285bb0b8e))))))) (q (q (q (q (q (q (w 0x10449c40458006 0x11e2e285c7147e 0xfa025c8b702c9 0x4740af403f8682) (w 0x352027c16d02de 0x23cc25a807b17b2 0x15cc753861108ce 0xb645cd867f10d2)) (q (w 0x90c48b81d7008e 0x6a44f280bb1272 0x14e0018a07018e 0x31a46a484bb0529) (w 0x222c20b857910b2 0x281c4e589e50052 0x28fc0718a2b018e 0x288448b81d700a6))) (q (q (w 0x68c12180471272 0x14e0018a070176 0x22140f486710a3d 0x3e419587f110ba) (w 0x3c448b865b1442 0x1e6c01f8a2b1272 0x11cc51889cb0682 0x15d44f28003140e)) (q (w 0x1560018a070b8a 0x2a4425880bb1271 0xd0407c87f114ce 0x1542ba866d1442) (w 0x1560018a070b8a 0xb441a082190701 0x1c8439c80ea80b7 0x19b4022802880bf)))) (q (q (q (w 0x20144128c011442 0x17c4d481af15a6 0x323c07189171456 0x2c940298055147e) (w 0x281c51e826908e6 0x2b5475340458006 0x18603a815e80ab 0xfc424b8c8d022d)) (q (w 0x21bc01485231652 0x230c5308a910412 0x272c2c58bb11172 0x281c51f85c513ca) (w 0x20741fd40638006 0x22b45968c430d2a 0x31244688755149a 0x215442c8c0114d6))) (q (q (w 0x28c44e584170052 0xc50385c513ca 0x714515406d8e66 0x23cc25f806d00df) (w 0x15cc2bb858700c2 0x26a427d8a3f13ca 0x245c08c8165028a 0x18616c8b4500c6)) (q (w 0x22e4530802903d1 0x57c00980610eae 0x17144f289cb02ca 0x28fc3998003140e) (w 0x2d1403189170232 0xe24418406185b2 0x13c45a98515033e 0x15cc346406d82f2))))) (q (q (q (q (w 0x3cc25f86ed00da 0x13c409e817911e6 0x464030804300f6 0xc50385c513ca) (w 0x18c48b8a3f0e66 0x132030c2d9168a 0x27dc2af8301192e 0x28fc031891700c2)) (q (w 0x18140018a07168a 0xeaa026c9e505b2 0x330470a83d1050a 0x182c25a84bf11e6) (w 0x28ac0148a6110d2 0x1864f282d9038a 0x2984037c02900dd 0x23cc25f860b10d2))) (q (q (w 0x75c031806100f6 0x24e42e389e50b16 0x1860018a07009a 0x29a447980e11351) (w 0x300443488d11d4e 0x171c4f2806f14c2 0x45a038ca071272 0x105c548820907e2)) (q (w 0x222c63488690b0e 0x764753873517ca 0x1d639985c7097e 0x245c0f88071147d) (w 0x136001804d00c2 0x1864fb8ab9009d 0x132038c42114a1 0x26a2026c045018e)))) (q (q (q (w 0x1ccc038408580b6 0x1c62c18a3f0b8a 0x27dc55c8333122d 0x1c42e280e7010f) (w 0x2260018a07147e 0x16ec2e2824f147d 0x1d54237821a8117 0x23e45c87f110d2)) (q (w 0x45c1ac85870ab9 0x8244bc8523092e 0xe7c1cc808f14c2 0x24e1688733046e) (w 0x148c10883950249 0x299c5308823150e 0x1ad4510868f0fe2 0xb445878a2b0cb6))) (q (q (w 0x25e4f28003140e 0x28ac20b8ae90109 0x16ec2e2808b147e 0x24a042c003140e) (w 0x5144d481af0f36 0x245c4fb811902ca 0x272c51f806300e2 0x29e0018a0713ca)) (q (w 0x23cc2c581db19f5 0x2d1412082cd122e 0x281c04280a70157 0x26a2053c9e50006) (w 0xfc48b80af981e 0x29c49c8a3f00c6 0x1e82059c003140e 0x3a9c47980b7859a)))))) (q (q (q (q (q (w 0x16c53089a910d2 0x171c4f284170052 0x245a064c003140e 0x28ac72b8efd0062) (w 0x24e42e380b30192 0xc60018a07014e 0x312405b873711e5 0xa402d88591352)) (q (w 0xc50389e5082e 0x25e1a0809680b7 0xb441a08b0f0125 0x105c76b8e4c8127) (w 0x23fc1158a2b014f 0x23cc0bd84bf1bea 0xcd4006821106f6 0x26a40a283af029e))) (q (q (w 0x245c4fb81190126 0x272c51f806300e2 0x281c042803100ba 0x28aa049c9e50006) (w 0x24c5a2805b1cae 0x1452042c9e5010a 0x1b9442a83e705da 0x28ac004802914ca)) (q (w 0x692004c9e5140e 0xe2404a83951ca2 0x2439288a90672 0x22dc5ac84f105ca) (w 0x23cc08c806b00e6 0x1d448b89f71352 0x18c0388733007e 0x1744f289cb147e)))) (q (q (q (w 0x260018a070b8e 0x25c51583551351 0x24e42e380090192 0xc40018a07010a) (w 0xac4081802e8013 0x245748b451352 0x1df4355808b1456 0x16ec2e38939076e)) (q (w 0xc50385c5147e 0x23cc0af80888053 0x1c4030807d00f2 0x2ac21b8003140e) (w 0xa40048003140e 0x229445b83328063 0x27dc55c89a9122e 0x28fc038803f0d9e))) (q (q (w 0x18621b8003140e 0xabc3f880f9005d 0x18e1a08003140e 0x245a035c4370c9d) (w 0x76467d858b181e 0x18c4d480b711e6 0x24e4030806b1456 0x240018a070062)) (q (w 0x2ae404d40098052 0x3fc1d8843713ee 0x57c6738b588053 0xc602786e300f2) (w 0x2602280090099 0x4d44d484c502a5 0x2c9409480411272 0x592020c269147a))))) (q (q (q (q (w 0x1eac51540458c92 0xd443483950396 0x4d447989a91d4e 0x2ec12189390066) (w 0x28f40238041147e 0x281c4f280090252 0x1bb403640338006 0x1ec278817901e6)) (q (w 0x245c08c81650086 0x15cc2c1858b13ee 0xbe403b88f2806b 0x2934304831b097e) (w 0x230c3cf8a9110de 0x1ccc3ab88c51172 0xb645a28a3f0b8a 0xc50389e505a2))) (q (q (w 0x240948033006a 0x23cc03d80448083 0x17140c280e713ee 0x2d1447f8a3f122e) (w 0xcd40ef81c905b2 0x4a402089a9075e 0xcc0018a070012 0x12fc0ec8bd08083)) (q (w 0x59402e807b11e6 0x4a436789170232 0x4d401389f70b8e 0xc5038a2b082e) (w 0x281c09a89a9018a 0x24e40e282d90006 0x244f280330082 0x9a455c816c8067)))) (q (q (q (w 0x10dc0948003140e 0x31c019404180fe 0x105c10c80148067 0x2814726401585a2) (w 0x10e25f8069082e 0x20e444f88cb0f49 0x104c28d83dd0fc6 0x1fc454887a4808b)) (q (w 0x1143f180f9113e 0xea022c2d10826 0x231440f87550d2a 0x1e7c54882d71892) (w 0x288407c87f10fee 0x28c44e580450f86 0x281c2e289e51352 0xee51f87330006))) (q (q (w 0x5455f8399011d 0x1ccc2e282d1140a 0x2f9c40f891c802b 0x22e4403879f1522) (w 0xea022c757118a 0x15dc1a080150626 0x28fc05d8a3d0b0e 0x281c09a893913ca)) (q (w 0x171439980450006 0xd0451889cb147e 0x2ec51e8137025e 0xc50381351272) (w 0x73c2dd8042802b 0x395c47983571456 0xedc6a282cd1bea 0x4d449c8015168a)))))))) (q (q (q (q (q (q (q (w 0xc50389e50252 0xee25f80a6802b 0x84411588f31456 0x1fec19a88ff001a) (w 0x59402e83af029e 0x9b415b40458232 0x22e43ea8755048e 0x8440408ed70182)) (q (w 0x11e02e833507fe 0xdcc133801f0235 0x11c1ca8dc9149a 0x1e2c3f6801303da) (w 0x1ab43578c430f62 0x4e39985c50a56 0x254526805511e5 0xe241e481a5072a))) (q (q (w 0x4c51588a9058a 0x11449c812d0266 0x245c08c833302ca 0x161c2c1858b13ee) (w 0x28c44e585730aee 0x26a40878a3f0b8a 0x4a401989e5002a 0x4e0018a070012)) (q (w 0x2264133834d0f29 0x1ac445484e70ac6 0x84476b8a2b022e 0x111c1ca84bb066a) (w 0x293470583f10366 0x22e44618a9110de 0x43c39980130eae 0x28c44e58a3f0b8a)))) (q (q (q (w 0xc50389e50252 0x2401980151352 0x28ac034803a8027 0x1dec13088f30b76) (w 0xec405b86f90422 0x4c4a189250e42 0x281c4f280151352 0xcc00481290006)) (q (w 0x160c2c580868027 0x24e409a8574802b 0x9a42398ab90062 0xc5038437147a) (w 0x207c0ae82f6803f 0xee1688341025e 0xccc01881131451 0x10dc00a8553176e))) (q (q (w 0xc5038a3f0252 0x315c0d68138808f 0x11c4fb815b12c2 0x2bf452683f10076) (w 0x201c3cf8a611522 0x1d5c46288b9117e 0x171400f8733002a 0x281c51889cb147e)) (q (w 0xcc00481290006 0x38ba00fc013086e 0x38c55c805f0062 0x28f41348473164a) (w 0x49a01dc437140e 0x1437180a10aa6 0xd5c56780bd0016 0x35141668df5057a))))) (q (q (q (q (w 0x165a284cb0482 0x66428e81ed0055 0x1e7c3e08a6105fa 0x30240808851108e) (w 0x245c014856109c2 0x28ac0ec8efd116a 0x23cc6fa85fb0d76 0xb8c3bd877904c2)) (q (w 0xec405b82cf0df2 0x4d44d489430e42 0x1449c85c7025a 0x7c01d874b002a) (w 0x4a40198013086e 0xc5038a310012 0x57c10040058c0a 0x17e404f88b5013a))) (q (q (w 0x272c1ca8b2d091a 0x260d28a3f1462 0x104c25b8021087d 0x2a8c03381ed05f6) (w 0x84c3a7879f179a 0x2f5c09788d3119a 0x161c0048237149a 0x28c44e585730aee)) (q (w 0xda439982d10b8a 0x245c08c887d06de 0xc044fb836506e2 0x181401f893913ca) (w 0x260018a07147e 0x2a445e6867b0f49 0x12fc0d9886910da 0x2e2e2879b00d2)))) (q (q (q (w 0x77444583591c11 0x26c445087cf0016 0x1e6c11b839f0fd6 0x1ccc2e289e51462) (w 0x2b543d2400b947e 0x171425f80430366 0x199c5ea87b28027 0x2ec3348052802b)) (q (w 0x7e0018a07164a 0x6cc2b981bf0069 0x245c08c887d0162 0x234443789f706e2) (w 0xb641e48395149a 0x28f42e2800506ca 0x28fc4f28301003e 0x1ba010c003140e))) (q (q (w 0x2f240108939026a 0xf241ca8a4d119a 0xc0416c801f147a 0x17144f2800506ca) (w 0x860018a07147e 0x23cc03d80570095 0x21bc4fb8ea70232 0x293449c88d1004e)) (q (w 0xf241ca83af1b92 0xb640878371122e 0x141b280211352 0x281c51f85c513ca) (w 0x123400940218006 0x341b088f3013e 0x28f43998b530ff6 0xc044fb81190176)))))) (q (q (q (q (q (w 0x2541b0400d93ca 0x4c47982cd1b96 0x228400681c7091a 0x245c00587eb0252) (w 0xda41b78009002a 0x2ec51e873306e2 0xfc180893913ee 0x141b28a310682)) (q (w 0xc5038a3f13ca 0x51402240098042 0x37241e4400b93ca 0xe2a006c2cd012a) (w 0x4e2e2888b107e 0x2a4406181b71499 0x21cc43480130f5e 0x1a425f81d91d4e))) (q (q (w 0x2c49c800d11e6 0x6840d281710106 0x15dc2c389f70232 0x28c44e585730b06) (w 0x4e39985c513ca 0xf242af829b02d9 0x5143bf800b066a 0x2e3028a07075e)) (q (w 0x171444584290715 0x1ebc0db80c28053 0x3824439802919ae 0x12fc0ec8ea70b12) (w 0x20c00688f300d2 0x4640d081a502e2 0x2c49c802713ee 0x4c39985c513ca)))) (q (q (q (w 0xda41b78371122e 0x8400489a9021e 0x281c0028365147e 0x9546fa400b8006) (w 0x51419a83c9059a 0x10a466b4029875e 0x12fc0ec85891c12 0xae39985c500d2)) (q (w 0x196c08d85cf1455 0x1a4414581e50c4a 0x2f24437846f0ea6 0x232c46688d114d6) (w 0xe546e48073149a 0xb3400683c915b6 0x71c246802b11e6 0xa449c802713ee))) (q (q (w 0xdbc48b80130016 0x43c399837106d2 0x171401080091352 0x141b289cb147e) (w 0x260018a0713ca 0x24e451581350191 0x26a426580e3003e 0x11cc5928b5d172e)) (q (w 0xc5038a3d04d2 0x2e004800506ca 0xedc24c85f31029 0x4e2dd85c71272) (w 0x395c47980431455 0x41a00fcd55129e 0x1e0c20c851f0ce2 0x2d5c52d8c010546))))) (q (q (q (q (w 0xc9c3e987ff100a 0x196c1e78a21072a 0x4d402d8a2b1cae 0xb44009801f1272) (w 0x7c460789a9035e 0x240058371122e 0xd940018a0713ca 0x1040294009800a)) (q (w 0x9a451e8b250012 0xc9a005c003140e 0x4d41d081d716c2 0x19b45108d451272) (w 0x171400283650012 0xb440018a07147e 0xa3a009c00b0682 0x762d88119003a))) (q (q (w 0x7448b80130ae9 0x10dc50382691572 0x28f400184730012 0x28ac03289a88027) (w 0x2c140718b970d22 0x2b4510800b0026 0x11cc592866d1572 0xc5038a3d04d2)) (q (w 0x2421b800506ca 0x4e06380088017 0xd041498def15a5 0x7e2a98030803b) (w 0x12f408a879f063d 0x2bb462087b510a2 0x774432831512c2 0x13842c1815b0aae)))) (q (q (q (w 0x272c0d3801f13ee 0x1ccc2e283710012 0x1f3c54d834105a2 0x28fc00980151362) (w 0x28c41b78003140e 0x56002800b06d2 0x24e41d08a1114d1 0x281c0098341002a)) (q (w 0x4e51f800b0006 0x154c09f817d0291 0xb3400680d6802b 0x764479807d09b6) (w 0x24e400a89f702b6 0x28fc00989a90052 0xc5038a311396 0xdc448b800906ca))) (q (q (w 0x1fea006c0050016 0x4e6aa84cb038e 0x4d400e864f1455 0x46451080131272) (w 0x7c421b8a070cda 0x4e0018c0f1352 0x198c5158161005d 0x1da40018a071462)) (q (w 0x27dc60789a903e2 0xdbc48b800d0026 0x24005837106d2 0x50a002c00506ca) (w 0x57c1058169021a 0x2650a82030aa2 0x362c375844d0c39 0x16941018119006e))))))) (q (q (q (q (q (q (w 0xc1a005ca150aa2 0x18a4051400d83e2 0x211c3cf8ad905fa 0x4046938c6710a2) (w 0x1ccc00489f709c2 0xc5038a3f03a2 0xd9451e89a905a2 0xf441a98393122e)) (q (w 0x285416c83d30002 0x163c5104009800a 0x24e40d18591026a 0x6c5a28a2b13ee) (w 0x281c48b8009038a 0x451e89a90006 0x285416c80c713ca 0x344fb4009800a))) (q (q (w 0x281c004800b005a 0x385a004c0050006 0x2e2be861d0382 0x2854106801713ed) (w 0x27940048313000a 0xf47164009818e 0xb3426e835d0032 0x1dd451088f30d56)) (q (w 0x234c07c82710c32 0x201c07e8b570f92 0x2a1c4dc87ff100a 0xd8c49c81350742) (w 0x42c39983710b76 0x272c0008b6b147a 0x2940018a071462 0x1450a85510012)))) (q (q (q (w 0x4e4d4800d922e 0x137c30e81b10899 0x169408c88dd16d6 0x28542a880130caa) (w 0xf644c84017800a 0x137c00588b51096 0x270c2d2855116d6 0xc00b800d0232)) (q (w 0x2e0028a151352 0x15445b58aab0215 0x28fc0028a15002f 0x904183400b8016) (w 0x240528349122e 0x26a41688005142a 0x281c00589f704d2 0x132c01c40198006))) (q (q (w 0x310a00dc5eb076e 0x221446480910b1a 0x21940c1885110ba 0x28840f780b901f6) (w 0x272c5878a2b0cb6 0x8c3ad82691462 0x2944d482d113ca 0x27dc2708005142a)) (q (w 0x240018a070016 0x4d400d8938803b 0xd2448b801d0252 0x26a41688009014a) (w 0x281c00589f704d2 0x640028a150006 0xc4c01389e48017 0x9e44fb40198016))))) (q (q (q (q (w 0x2940018a070aa2 0x6e0028a150012 0x46c05486ad0939 0x255430e8755096a) (w 0x15cc2bf859314d6 0x2a5c13388cb119e 0x26c1ca8dc9149a 0x16ec1b1825f1272)) (q (w 0x272c0858b6b1af2 0xdc420b801b0016 0x27dc3158a3d0e66 0x281c00480a504f2) (w 0x279448b8a2b0006 0x23cc51f8005142a 0x7e1668048803b 0x2c0028a15003a))) (q (q (w 0x1bb432d8190803b 0x6c445b808117c2 0x2dac0e0861d11ba 0x24559800f0292) (w 0x2854005831313ca 0x2a0c3474021800a 0x1f540948b5714c2 0xac40fe87f30fae)) (q (w 0x288435481ef0daa 0x16ec30a84ad0cb6 0x281c0858b6b0926 0x35e400480a50006) (w 0x8e0028a150016 0x641a4875f1271 0x294010802313ee 0x2c392801b142a)))) (q (q (q (w 0x140f18a3d06e2 0x23cc0348003140e 0x7400f89e50012 0x245c0058005142a) (w 0x5c770800e8033 0x2854005831313ca 0x812007c019000a 0x5e2a88b6b1556)) (q (w 0x2e0058c0f001d 0x5a40288b8b04f5 0x3e2f48145075e 0x2dd42838627005d) (w 0x2d42fb8ea90ff2 0x27dc2b984e10202 0x294168800d11b2 0xdc4503800b0012))) (q (q (w 0xa7451e8733122e 0x28fc0018005142a 0x26a40078e2a8033 0x285400585590032) (w 0x450a400f800a 0x540094019800a 0x6421c86030132 0x2c2ac800f1c56)) (q (w 0xc51f8005142a 0x147158a14801f 0x350c1b140138016 0x3c26b85590026) (w 0x4e0058005142a 0x1dd432186631455 0x31ec60088d30a4a 0x13843ff8805100e)))))) (q (q (q (q (w 0x27dc09a83a1150e 0x175c6078d2b1352 0x28f439980131272 0x24052800f1cbe) (w 0x28fc0058005142a 0xd8a007c003140e 0x38ac1ae8e150912 0x2c03e84d90ab2)) (q (w 0x4e0028a15001e 0xe84006812313ed 0x2944d480131272 0x28fc0028a150012) (w 0x7c48b8003140e 0x360028a15001e 0x2a1c40388d31a0d 0x28f400480a50742))) (q (q (w 0x24e40028a15053a 0xc5038a3f0026 0x662006c00d015e 0x37c3df8329004a) (w 0x1fc43fc839714ce 0x4042c880b50246 0x2341b889f709c2 0xb4409a8001147a)) (q (w 0x281c51889cb1352 0x285400480a50006 0x754006800b000a 0x2c00680db1272) (w 0x852000c005142a 0xd6c00084310762 0x15640018e2b1556 0x1450a800b001a)))) (q (q (w 0x1644ca4001922e 0x120406780bf124e 0x1f9c04c8aab0912 0x1f400b88d9040a) (w 0x156421b800111e6 0x3400580db09ae 0x38aa000c005142a 0x3400088d904fe)) (q (w 0x440028a150016 0xe 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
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
  intro h44 h58 h59 h64 h76 h80 h81 h92 h96 h116 h120 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,Z4126,Z924,Z924⟩,Z1752,Z2433⟩,⟨⟨Z190,Z3780,Z190,Z190⟩,(R u85 Z1108 85),(R u101 Z1936 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z478,Z3945,Z478,Z478⟩,Z1319,(R Z2139 u44 44),(R u121 Z2973 121)⟩,⟨⟨Z657,Z4039,Z657,Z657⟩,Z1536,Z2340,Z3263⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z967,(R Z4145 u60 60),Z967,Z967⟩,Z1788,Z2511⟩,⟨⟨(R Z296 u69 69),Z3825,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1159 85),(R u101 Z1986 101),(R u120 Z2793 120)⟩,⟨⟨Z502,Z3964,Z502,Z502⟩,Z1355,(R (R Z2194 u44 44) u59 59),(R u121 Z3038 121)⟩,⟨⟨(R Z720 u80 80),Z4057,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1572,Z2366,Z3341⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3670,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1003,Z4167,Z1003,Z1003⟩,(R Z1841 u52 52),Z2594⟩,⟨⟨Z353,Z3877,Z353,Z353⟩,(R u96 Z1219 96),(R Z2034 u56 56),Z2849⟩,⟨⟨(R u76 Z542 76),Z3983,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1396,(R u76 Z2253 76),(R u121 Z3137 121)⟩,⟨⟨Z763,Z4088,Z763,Z763⟩,Z1598,Z2386,Z3458⟩⟩,⟨⟨⟨Z151,Z3735,Z151,Z151⟩,(R u85 Z1068 85),(R u101 Z1896 101),(R u120 (R u116 Z2678 116) 120)⟩,⟨⟨(R u65 Z434 65),Z3904,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1271 121),(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z600 76),Z4021,(R u76 Z600 76),(R u76 Z600 76)⟩,(R u85 Z1493 85),Z2276,(R Z3207 u128 128)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4108,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u101 (R u65 Z1698 65) 101),Z2413,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3582,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z930 u81 81),Z4131,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1758,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z262,Z3786,Z262,Z262⟩,(R u85 Z1112 85),(R u101 Z1940 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u76 Z486 76),Z3950,(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1335 u92 92),(R (R Z2143 u44 44) u58 58),(R u121 Z2977 121)⟩,⟨⟨(R Z670 u69 69),Z4043,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 Z1540 96),Z2344,Z3321⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z979,Z4149,Z979,Z979⟩,Z1799,Z2548⟩,⟨⟨Z309,Z3837,Z309,Z309⟩,(R u85 Z1169 85),(R u101 Z1996 101),Z2804⟩,⟨⟨Z512,Z3969,Z512,Z512⟩,(R Z1365 u59 59),Z2202,Z3050⟩,⟨⟨Z725,(R Z4062 u60 60),Z725,Z725⟩,(R u96 Z1582 96),Z2370,Z3390⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1013 u52 52),(R u116 Z1850 116),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z385,Z3881,Z385,Z385⟩,(R u120 (R u96 Z1226 96) 120),Z2046,(R u120 Z2889 120)⟩,⟨⟨(R u76 Z546 76),Z3995,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u21 Z1452 21),(R u76 Z2258 76),Z3155⟩,⟨⟨Z769,Z4094,Z769,Z769⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2390,Z3465⟩⟩,⟨⟨⟨Z160,Z3758,Z160,Z160⟩,(R u21 Z1077 21),Z1905,(R u116 Z2682 116)⟩,⟨⟨(R u65 Z443 65),Z3908,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,(R u57 Z2080 57),(R u121 Z2932 121)⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z4025,(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,Z1507,(R u101 Z2311 101),Z3211⟩,⟨⟨Z894,Z4113,Z894,Z894⟩,Z1723,Z2417,Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3595,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z936,Z4135,Z936,Z936⟩,Z1765,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z285,Z3792,Z285,Z285⟩,(R u21 Z1131 21),(R u37 Z1960 37),Z2753⟩,⟨⟨Z492,Z3954,Z492,Z492⟩,(R Z1340 u92 92),Z2166,(R u121 Z2981 121)⟩,⟨⟨Z683,Z4048,Z683,Z683⟩,Z1546,Z2348,Z3327⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z985 u81 81),(R Z4156 u60 60),(R Z985 u81 81),(R Z985 u81 81)⟩,Z1811,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z335,Z3854,Z335,Z335⟩,Z1182,(R u101 Z2000 101),(R Z2829 u56 56)⟩,⟨⟨Z529,Z3973,Z529,Z529⟩,Z1384,Z2218,Z3105⟩,⟨⟨Z736,Z4080,Z736,Z736⟩,(R u96 Z1586 96),Z2374,Z3401⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3715,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u116 Z1031 116),Z1866,(R u116 Z2626 116)⟩,⟨⟨Z402,Z3885,Z402,Z402⟩,(R u57 Z1239 57),(R u120 Z2051 120),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨Z551,Z4003,Z551,Z551⟩,Z1470,(R u76 Z2262 76),Z3178⟩,⟨⟨(R Z774 u80 80),Z4100,(R Z774 u80 80),(R Z774 u80 80)⟩,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z2395,Z3488⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3763,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 Z1082 21),(R u37 Z1909 37),(R u116 Z2687 116)⟩,⟨⟨(R u65 Z450 65),Z3913,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1299,(R u121 Z2100 121),(R u121 Z2937 121)⟩,⟨⟨Z618,Z4029,Z618,Z618⟩,Z1519,Z2325,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z899,Z4117,Z899,Z899⟩,Z1728,Z2425,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3610,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z945,Z4140,Z945,Z945⟩,Z1774,(R (R Z2485 u80 80) u128 128)⟩,⟨⟨Z289,Z3820,Z289,Z289⟩,(R u21 Z1145 21),(R u37 Z1971 37),(R Z2777 u56 56)⟩,⟨⟨(R u76 Z498 76),Z3959,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1346,Z2170,(R u121 Z3028 121)⟩,⟨⟨Z697,Z4053,Z697,Z697⟩,Z1566,Z2359,Z3333⟩⟩,⟨⟨⟨Z88,Z3661,Z88,Z88⟩,⟨Z992,Z4160,Z992,Z992⟩,Z1822,(R u116 Z2580 116)⟩,⟨⟨Z346,Z3873,Z346,Z346⟩,(R u96 Z1213 96),Z2020,(R u120 Z2839 120)⟩,⟨⟨(R Z533 u12 12),(R Z3978 u60 60),(R Z533 u12 12),(R Z533 u12 12)⟩,(R Z1390 u92 92),Z2222,(R u57 Z3117 57)⟩,⟨⟨Z743,Z4084,Z743,Z743⟩,Z1591,Z2380,Z3427⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3721,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1060 85),(R u101 Z1891 101),Z2646⟩,⟨⟨Z406,Z3898,Z406,Z406⟩,(R u57 Z1251 57),Z2055,(R u57 Z2924 57)⟩,⟨⟨Z558,Z4015,Z558,Z558⟩,(R u85 Z1482 85),(R u76 Z2267 76),(R Z3183 u58 58)⟩,⟨⟨Z786,Z4104,Z786,Z786⟩,(R u37 (R u1 Z1672 1) 37),Z2402,Z3510⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3774,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1104 85),(R u37 Z1915 37),(R u120 (R u116 Z2692 116) 120)⟩,⟨⟨Z466,Z3940,Z466,Z466⟩,(R Z1311 u58 58),Z2112,(R u121 Z2941 121)⟩,⟨⟨Z645,Z4034,Z645,Z645⟩,(R u96 Z1527 96),Z2333,(R Z3259 u128 128)⟩,⟨⟨Z906,Z4122,Z906,Z906⟩,Z1735,Z2429,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3577,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z926,Z4127,Z926,Z926⟩,Z1753,Z2434⟩,⟨⟨Z247,Z3782,Z247,Z247⟩,(R u85 Z1109 85),(R u101 Z1937 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z479,Z3947,Z479,Z479⟩,Z1320,(R (R Z2140 u44 44) u58 58),(R u121 Z2974 121)⟩,⟨⟨(R Z666 u69 69),Z4040,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u96 Z1537 96),Z2341,Z3317⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z968,Z4146,Z968,Z968⟩,Z1791,(R Z2537 u81 81)⟩,⟨⟨(R Z298 u69 69),Z3830,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1166 85),(R u101 Z1987 101),(R u120 Z2794 120)⟩,⟨⟨Z503,Z3965,Z503,Z503⟩,Z1358,(R (R Z2195 u44 44) u59 59),(R u121 Z3039 121)⟩,⟨⟨(R Z721 u80 80),Z4058,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1573,Z2367,Z3349⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3684,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1006,(R (R Z1842 u44 44) u52 52),Z2606⟩,⟨⟨Z375,Z3878,Z375,Z375⟩,(R u96 Z1222 96),Z2042,Z2850⟩,⟨⟨(R u76 Z543 76),Z3985,(R u76 Z543 76),(R u76 Z543 76)⟩,(R (R (R Z1419 u12 12) u32 32) u60 60),Z2254,(R u121 Z3138 121)⟩,⟨⟨Z765,Z4089,Z765,Z765⟩,Z1599,Z2387,Z3460⟩⟩,⟨⟨⟨Z153,Z3737,Z153,Z153⟩,(R u85 Z1073 85),(R u101 Z1898 101),(R u120 (R u116 Z2679 116) 120)⟩,⟨⟨(R u65 Z437 65),Z3905,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1274 121),(R u57 Z2070 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u76 Z606 76),Z4022,(R u76 Z606 76),(R u76 Z606 76)⟩,Z1496,Z2299,(R Z3208 u128 128)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4109,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u101 (R u65 Z1703 65) 101),Z2414,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3587,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z932 u81 81),Z4132,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1760,(R Z2457 u44 44)⟩,⟨⟨Z264,Z3787,Z264,Z264⟩,Z1128,(R u101 Z1941 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u76 Z488 76),Z3951,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1336 u92 92),Z2161,(R u121 Z2978 121)⟩,⟨⟨Z671,Z4044,Z671,Z671⟩,(R u96 Z1541 96),Z2345,Z3322⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,(R Z4151 u60 60),Z980,Z980⟩,Z1800,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z323 u5 5),Z3839,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1170 85),(R u101 Z1997 101),Z2806⟩,⟨⟨Z524,Z3970,Z524,Z524⟩,(R Z1366 u59 59),Z2203,(R u116 Z3086 116)⟩,⟨⟨Z727,Z4063,Z727,Z727⟩,(R u96 Z1583 96),Z2371,Z3392⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1014 u52 52),(R u116 Z1854 116),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z386,Z3882,Z386,Z386⟩,(R u120 Z1227 120),(R u120 Z2047 120),(R u120 (R u116 Z2891 116) 120)⟩,⟨⟨(R u76 Z547 76),Z3997,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u21 Z1456 21),(R u76 Z2259 76),Z3158⟩,⟨⟨(R Z771 u80 80),(R Z4097 u60 60),(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2391,Z3467⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3759,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1078 21),(R u37 Z1906 37),(R u120 (R u116 Z2684 116) 120)⟩,⟨⟨(R u65 Z446 65),Z3909,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1291,(R u57 Z2083 57),(R u121 Z2933 121)⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4026,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,Z1510,(R u101 Z2317 101),Z3231⟩,⟨⟨Z896,Z4114,Z896,Z896⟩,Z1724,Z2418,Z3525⟩⟩⟩,⟨⟨⟨⟨Z35,Z3598,Z35,Z35⟩,⟨Z941,Z4136,Z941,Z941⟩,Z1770,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z286,Z3810,Z286,Z286⟩,(R u21 Z1133 21),(R u37 Z1961 37),Z2770⟩,⟨⟨Z495,Z3955,Z495,Z495⟩,Z1341,Z2167,(R u121 Z2982 121)⟩,⟨⟨Z694,Z4049,Z694,Z694⟩,Z1551,Z2349,Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z988 u81 81),(R Z4157 u60 60),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1814,(R u116 Z2571 116)⟩,⟨⟨Z343,Z3861,Z343,Z343⟩,Z1188,Z2009,(R Z2830 u56 56)⟩,⟨⟨Z530,Z3974,Z530,Z530⟩,Z1386,Z2219,(R u57 Z3106 57)⟩,⟨⟨Z737,Z4081,Z737,Z737⟩,(R u96 Z1587 96),Z2375,Z3412⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u116 Z1034 116),(R u37 (R Z1888 u5 5) 37),(R u116 Z2627 116)⟩,⟨⟨(R Z403 u80 80),Z3886,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u57 Z1242 57),Z2052,(R u120 (R u116 Z2904 116) 120)⟩,⟨⟨Z554,Z4006,Z554,Z554⟩,(R u85 Z1475 85),(R u76 Z2264 76),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z775 u80 80),Z4101,(R Z775 u80 80),(R Z775 u80 80)⟩,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z2398,Z3491⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3764,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1085 21),(R u37 Z1910 37),(R u116 Z2688 116)⟩,⟨⟨Z455,(R Z3915 u60 60),Z455,Z455⟩,Z1300,(R u121 Z2102 121),(R u121 Z2938 121)⟩,⟨⟨Z619,(R Z4031 u60 60),Z619,Z619⟩,Z1520,Z2329,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z900,Z4118,Z900,Z900⟩,Z1729,Z2426,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3613,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z946,Z4141,Z946,Z946⟩,Z1775,(R (R Z2486 u80 80) u128 128)⟩,⟨⟨Z290,Z3821,Z290,Z290⟩,(R u85 Z1156 85),(R u37 Z1974 37),(R u120 Z2790 120)⟩,⟨⟨(R u76 Z499 76),Z3960,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1347,Z2185,(R u121 Z3029 121)⟩,⟨⟨Z716,Z4054,Z716,Z716⟩,Z1569,Z2361,Z3335⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3663,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z994,Z4161,Z994,Z994⟩,Z1831,(R u116 Z2583 116)⟩,⟨⟨(R Z348 u69 69),Z3874,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u96 Z1216 96),Z2022,(R u120 Z2840 120)⟩,⟨⟨(R Z534 u12 12),Z3979,(R Z534 u12 12),(R Z534 u12 12)⟩,(R Z1391 u92 92),Z2250,(R u57 Z3118 57)⟩,⟨⟨Z747,Z4085,Z747,Z747⟩,Z1592,Z2382,Z3451⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),(R u101 Z1892 101),(R u120 (R u116 Z2674 116) 120)⟩,⟨⟨(R u1 Z408 1),Z3900,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1256,(R u120 Z2056 120),(R u57 Z2925 57)⟩,⟨⟨Z564,Z4017,Z564,Z564⟩,(R u85 Z1487 85),(R u76 Z2268 76),Z3204⟩,⟨⟨Z792,Z4105,Z792,Z792⟩,(R u37 (R u1 Z1677 1) 37),Z2409,Z3512⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3775,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1105 85),(R u101 Z1932 101),(R u116 Z2693 116)⟩,⟨⟨Z469,Z3941,Z469,Z469⟩,(R Z1312 u58 58),Z2117,(R u121 Z2943 121)⟩,⟨⟨Z647,Z4036,Z647,Z647⟩,(R u96 Z1529 96),Z2335,(R Z3260 u128 128)⟩,⟨⟨Z920,Z4123,Z920,Z920⟩,Z1737,Z2430,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z927,Z4128,Z927,Z927⟩,Z1755,Z2435⟩,⟨⟨Z258,Z3783,Z258,Z258⟩,(R u85 Z1110 85),(R u101 Z1938 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z480 u12 12),Z3948,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1332,(R (R Z2141 u44 44) u58 58),(R u121 Z2975 121)⟩,⟨⟨(R Z668 u69 69),Z4041,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u96 Z1538 96),Z2342,Z3318⟩⟩,⟨⟨⟨Z61,Z3641,Z61,Z61⟩,⟨Z970,Z4147,Z970,Z970⟩,Z1796,Z2541⟩,⟨⟨Z305,Z3833,Z305,Z305⟩,(R u85 Z1167 85),(R u101 Z1988 101),(R u120 Z2795 120)⟩,⟨⟨Z505,Z3967,Z505,Z505⟩,(R Z1363 u59 59),(R Z2196 u59 59),(R u121 Z3040 121)⟩,⟨⟨(R Z723 u80 80),Z4059,(R Z723 u80 80),(R Z723 u80 80)⟩,(R Z1577 u32 32),Z2368,Z3372⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1011 u52 52),(R (R Z1843 u44 44) u52 52),Z2607⟩,⟨⟨Z378,Z3879,Z378,Z378⟩,(R u120 (R u96 Z1223 96) 120),(R u120 Z2043 120),Z2858⟩,⟨⟨(R u76 Z544 76),Z3990,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1447,Z2255,(R u121 Z3143 121)⟩,⟨⟨Z767,Z4090,Z767,Z767⟩,Z1605,Z2388,Z3462⟩⟩,⟨⟨⟨Z154,Z3739,Z154,Z154⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1901 101),(R u120 (R u116 Z2680 116) 120)⟩,⟨⟨(R u65 Z440 65),Z3906,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1277 121),(R u57 Z2074 57),(R u121 Z2930 121)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4023,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1500,(R u101 Z2304 101),Z3209⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4111 u60 60),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u101 (R u65 Z1704 65) 101),Z2415,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z933 u81 81),Z4133,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1761,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z270 u5 5),Z3789,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1129,Z1958,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u76 Z489 76),Z3952,(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1337 u92 92),Z2164,(R u121 Z2979 121)⟩,⟨⟨Z677,Z4045,Z677,Z677⟩,(R u96 Z1542 96),Z2346,Z3323⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z982,Z4152,Z982,Z982⟩,Z1808,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z331,Z3840,Z331,Z331⟩,(R u85 Z1171 85),(R u101 Z1998 101),Z2823⟩,⟨⟨Z525,Z3971,Z525,Z525⟩,(R Z1367 u59 59),Z2214,(R u116 Z3092 116)⟩,⟨⟨Z730,Z4064,Z730,Z730⟩,(R u96 Z1584 96),Z2372,Z3394⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1015 u52 52),Z1857,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z400 u80 80),Z3883,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u120 (R u96 Z1228 96) 120),Z2048,(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨(R u76 Z548 76),Z3999,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u21 Z1461 21),Z2260,Z3166⟩,⟨⟨(R Z772 u80 80),(R Z4098 u60 60),(R Z772 u80 80),(R Z772 u80 80)⟩,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z2392,Z3470⟩⟩,⟨⟨⟨Z174,Z3760,Z174,Z174⟩,(R u21 Z1080 21),(R u37 Z1907 37),(R u120 (R u116 Z2685 116) 120)⟩,⟨⟨(R u65 Z447 65),Z3910,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1294,(R u121 Z2093 121),(R u121 Z2934 121)⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z4027,(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,Z1517,(R u101 Z2320 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z897,Z4115,Z897,Z897⟩,Z1726,Z2420,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3602,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,(R Z4138 u60 60),Z943,Z943⟩,Z1771,Z2463⟩,⟨⟨Z287,Z3816,Z287,Z287⟩,(R u21 Z1142 21),(R u37 Z1969 37),Z2771⟩,⟨⟨(R u76 Z496 76),Z3956,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1342,Z2168,(R u121 Z3026 121)⟩,⟨⟨Z695,Z4051,Z695,Z695⟩,Z1553,Z2356,Z3329⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3658,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z989,Z4158,Z989,Z989⟩,Z1817,Z2577⟩,⟨⟨Z344,Z3866,Z344,Z344⟩,Z1194,Z2011,(R u120 Z2837 120)⟩,⟨⟨Z531,Z3975,Z531,Z531⟩,(R Z1388 u92 92),Z2220,(R u57 Z3111 57)⟩,⟨⟨Z740,Z4082,Z740,Z740⟩,(R u96 Z1588 96),Z2377,Z3415⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1036 u92 92),(R u101 Z1889 101),(R u116 Z2630 116)⟩,⟨⟨(R Z404 u80 80),Z3896,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u57 Z1245 57),(R u120 Z2053 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z556,(R Z4011 u60 60),Z556,Z556⟩,(R u85 Z1478 85),(R u76 Z2265 76),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z779,Z4102,Z779,Z779⟩,Z1659,Z2399,Z3508⟩⟩,⟨⟨⟨Z179,Z3769,Z179,Z179⟩,(R u21 Z1086 21),(R u37 Z1911 37),(R u120 (R u116 Z2690 116) 120)⟩,⟨⟨Z459,Z3916,Z459,Z459⟩,Z1305,(R u121 Z2106 121),(R u121 Z2939 121)⟩,⟨⟨Z621,Z4032,Z621,Z621⟩,(R Z1521 u32 32),Z2330,(R Z3237 u59 59)⟩,⟨⟨Z901,Z4119,Z901,Z901⟩,Z1732,Z2427,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z954,Z4142,Z954,Z954⟩,Z1782,(R (R Z2487 u80 80) u128 128)⟩,⟨⟨Z291,Z3823,Z291,Z291⟩,(R u85 Z1157 85),Z1983,(R u120 Z2791 120)⟩,⟨⟨(R u76 Z500 76),Z3961,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1349,(R (R Z2191 u44 44) u59 59),(R u121 Z3036 121)⟩,⟨⟨(R Z718 u80 80),Z4055,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1570,Z2362,Z3337⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3665,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z997,(R Z4165 u60 60),Z997,Z997⟩,(R (R Z1839 u44 44) u52 52),Z2586⟩,⟨⟨(R Z349 u69 69),Z3875,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 (R u96 Z1217 96) 120),Z2026,(R u120 Z2841 120)⟩,⟨⟨(R u76 Z539 76),Z3980,(R u76 Z539 76),(R u76 Z539 76)⟩,(R Z1392 u92 92),Z2251,(R u57 Z3124 57)⟩,⟨⟨Z749,Z4086,Z749,Z749⟩,Z1596,Z2383,Z3454⟩⟩,⟨⟨⟨Z141,Z3724,Z141,Z141⟩,(R u85 Z1064 85),(R u101 Z1894 101),(R u116 Z2675 116)⟩,⟨⟨(R u1 Z411 1),Z3901,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1265 121),(R u120 Z2057 120),(R u57 Z2926 57)⟩,⟨⟨(R u76 Z593 76),Z4018,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u85 Z1488 85),(R u76 Z2269 76),(R Z3205 u128 128)⟩,⟨⟨(R (R Z798 u12 12) u32 32),Z4106,(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,(R u37 (R u1 Z1678 1) 37),Z2411,Z3514⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3776,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1106 85),(R u101 Z1933 101),(R u116 Z2697 116)⟩,⟨⟨Z476,Z3943,Z476,Z476⟩,(R Z1313 u58 58),Z2135,(R u121 Z2944 121)⟩,⟨⟨Z648,Z4037,Z648,Z648⟩,(R u96 Z1530 96),Z2336,(R Z3261 u128 128)⟩,⟨⟨Z921,Z4124,Z921,Z921⟩,Z1749,Z2431,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,(R Z4130 u60 60),Z929,Z929⟩,Z1756,Z2437⟩,⟨⟨Z261,Z3784,Z261,Z261⟩,(R u85 Z1111 85),(R u101 Z1939 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z481 u12 12),Z3949,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1333,(R Z2142 u58 58),(R u121 Z2976 121)⟩,⟨⟨(R Z669 u69 69),Z4042,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1539 96),Z2343,Z3319⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,Z4148,Z971,Z971⟩,Z1798,Z2547⟩,⟨⟨Z308,Z3835,Z308,Z308⟩,(R u85 Z1168 85),(R u101 Z1995 101),Z2797⟩,⟨⟨Z510,Z3968,Z510,Z510⟩,(R Z1364 u59 59),Z2200,(R u121 Z3041 121)⟩,⟨⟨Z724,Z4060,Z724,Z724⟩,(R u96 Z1580 96),Z2369,Z3375⟩⟩,⟨⟨⟨Z113,Z3707,Z113,Z113⟩,(R Z1012 u52 52),(R (R Z1844 u44 44) u52 52),Z2613⟩,⟨⟨Z379,Z3880,Z379,Z379⟩,(R u96 Z1225 96),(R u120 Z2045 120),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨(R u76 Z545 76),Z3993,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u21 Z1449 21),(R u76 Z2256 76),(R u121 Z3144 121)⟩,⟨⟨Z768,Z4092,Z768,Z768⟩,(R u96 Z1634 96),Z2389,Z3463⟩⟩,⟨⟨⟨Z157,Z3756,Z157,Z157⟩,Z1076,(R u101 (R Z1904 u69 69) 101),(R u116 Z2681 116)⟩,⟨⟨(R u65 Z441 65),Z3907,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1282 u81 81),(R u57 Z2076 57),(R u121 Z2931 121)⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4024,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,Z1506,(R u101 Z2310 101),(R Z3210 u128 128)⟩,⟨⟨Z883,Z4112,Z883,Z883⟩,Z1712,Z2416,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3593,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z934 u81 81),Z4134,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1763,(R Z2459 u64 64)⟩,⟨⟨Z284,Z3791,Z284,Z284⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z491,Z3953,Z491,Z491⟩,(R Z1338 u92 92),Z2165,(R u121 Z2980 121)⟩,⟨⟨Z680,(R Z4047 u60 60),Z680,Z680⟩,Z1544,Z2347,Z3325⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3653,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z983 u81 81),Z4153,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1809,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z334,Z3841,Z334,Z334⟩,Z1180,(R u101 Z1999 101),Z2824⟩,⟨⟨Z528,Z3972,Z528,Z528⟩,Z1378,Z2217,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z735,Z4079,Z735,Z735⟩,(R u96 Z1585 96),Z2373,Z3399⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u116 Z1028 116),(R u116 Z1860 116),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z401 u80 80),Z3884,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1235,(R u120 Z2049 120),(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨Z550,Z4001,Z550,Z550⟩,(R u21 Z1462 21),Z2261,Z3167⟩,⟨⟨(R Z773 u80 80),Z4099,(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2394,Z3473⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3762,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1081 21),(R u37 Z1908 37),(R u120 (R u116 Z2686 116) 120)⟩,⟨⟨(R u65 Z449 65),Z3911,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1296,(R u121 Z2096 121),(R u121 Z2935 121)⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z4028,(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,Z1518,(R u101 Z2322 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z898,Z4116,Z898,Z898⟩,Z1727,Z2421,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3604,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z944,Z4139,Z944,Z944⟩,Z1773,(R (R Z2484 u80 80) u128 128)⟩,⟨⟨Z288,Z3817,Z288,Z288⟩,(R u21 Z1144 21),(R u37 Z1970 37),(R Z2776 u56 56)⟩,⟨⟨(R u76 Z497 76),(R Z3958 u60 60),(R u76 Z497 76),(R u76 Z497 76)⟩,Z1344,Z2169,(R u121 Z3027 121)⟩,⟨⟨Z696,Z4052,Z696,Z696⟩,Z1565,Z2358,Z3331⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3660,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z991,Z4159,Z991,Z991⟩,Z1818,(R u116 Z2579 116)⟩,⟨⟨Z345,Z3868,Z345,Z345⟩,(R (R Z1206 u32 32) u56 56),Z2016,(R u120 Z2838 120)⟩,⟨⟨Z532,Z3976,Z532,Z532⟩,(R Z1389 u92 92),Z2221,(R u57 Z3112 57)⟩,⟨⟨Z741,Z4083,Z741,Z741⟩,(R u96 Z1589 96),Z2379,Z3424⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),Z2639⟩,⟨⟨(R Z405 u80 80),Z3897,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u57 Z1248 57),(R u120 Z2054 120),(R u57 Z2923 57)⟩,⟨⟨Z557,Z4013,Z557,Z557⟩,(R u85 Z1481 85),Z2266,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z781,Z4103,Z781,Z781⟩,(R u37 (R u1 Z1666 1) 37),Z2401,Z3509⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3773,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1103 85),(R u37 Z1912 37),(R u120 (R u116 Z2691 116) 120)⟩,⟨⟨Z465,Z3917,Z465,Z465⟩,(R Z1310 u58 58),(R u121 Z2109 121),(R u121 Z2940 121)⟩,⟨⟨Z622,Z4033,Z622,Z622⟩,(R Z1524 u32 32),Z2332,(R Z3258 u128 128)⟩,⟨⟨Z903,(R Z4121 u60 60),Z903,Z903⟩,Z1734,Z2428,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z956,Z4143,Z956,Z956⟩,Z1785,(R u57 Z2490 57)⟩,⟨⟨Z293,Z3824,Z293,Z293⟩,(R u85 Z1158 85),(R u101 Z1985 101),(R u120 Z2792 120)⟩,⟨⟨(R u76 Z501 76),Z3963,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1353,(R (R Z2193 u44 44) u59 59),(R u121 Z3037 121)⟩,⟨⟨(R Z719 u80 80),Z4056,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1571,Z2365,Z3339⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3668,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1000,(R Z4166 u60 60),Z1000,Z1000⟩,(R Z1840 u44 44),Z2592⟩,⟨⟨(R Z352 u69 69),Z3876,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u120 Z1218 120),Z2029,(R u120 Z2842 120)⟩,⟨⟨(R u76 Z541 76),Z3981,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1393,Z2252,(R u121 Z3132 121)⟩,⟨⟨Z762,Z4087,Z762,Z762⟩,Z1597,Z2385,Z3456⟩⟩,⟨⟨⟨Z148,Z3733,Z148,Z148⟩,(R u85 Z1066 85),(R u101 Z1895 101),(R u116 Z2677 116)⟩,⟨⟨Z429,Z3902,Z429,Z429⟩,(R u121 Z1268 121),Z2064,(R u57 Z2927 57)⟩,⟨⟨(R u76 Z595 76),Z4020,(R u76 Z595 76),(R u76 Z595 76)⟩,(R u85 Z1490 85),Z2270,(R Z3206 u128 128)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4107,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 (R u65 Z1692 65) 101),Z2412,Z3515⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3778,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1107 85),(R u101 Z1935 101),Z2700⟩,⟨⟨Z477,Z3944,Z477,Z477⟩,(R Z1314 u58 58),(R (R Z2138 u44 44) u58 58),(R u121 Z2945 121)⟩,⟨⟨Z651,Z4038,Z651,Z651⟩,Z1533,Z2339,(R Z3262 u128 128)⟩,⟨⟨Z923,Z4125,Z923,Z923⟩,Z1751,Z2432,Z3574⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
