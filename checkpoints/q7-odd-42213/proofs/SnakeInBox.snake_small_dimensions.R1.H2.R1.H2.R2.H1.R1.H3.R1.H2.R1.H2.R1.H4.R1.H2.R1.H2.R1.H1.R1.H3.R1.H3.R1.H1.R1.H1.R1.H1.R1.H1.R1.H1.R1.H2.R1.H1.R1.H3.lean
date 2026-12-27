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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13087604776) (lf 286725) (lf 286725)) (lf 127005875298439) (lf 12175328519692063703106) (lf 2007267)) (node (node (lf 24740152582149) (lf 13422649416) (lf 24740152582149) (lf 24740152582149)) (lf 26941189333009) (lf 14698602707) (lf 3326229)) (node (lf 117108525670533) (lf 66524279136297) (lf 121510666338508) (lf 3424597)) (node (lf 990895282651873428) (lf 55530505183301) (lf 57731273498697) (lf 86871082516496))) (node (node (node (lf 78582687194285503361908741) (lf 116560312827956) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 128104984289445) (lf 14027432133) (lf 16577781943)) (node (node (lf 96217938927759) (lf 14362173526) (lf 96217938927759) (lf 96217938927759)) (lf 1466419) (lf 9003002018649834406036) (lf 3162411)) (node (lf 12282224791) (lf 9224227824150620029082) (lf 122610245099679) (lf 3490145)) (node (lf 8191210140077751713934) (lf 125908377182341) (lf 15638241449) (lf 92369446043676))) (node (node (node (lf 11208302727) (lf 125356540198966) (lf 11208302727) (lf 11208302727)) (lf 128655344124076) (lf 16040730831) (lf 68726792364093)) (node (node (lf 1812111379) (lf 15435915366) (lf 1812111379) (lf 1812111379)) (lf 33538661720085) (lf 8191327264458147414166) (lf 3473719)) (node (lf 14563844233) (lf 851282596235411612) (lf 1876069) (lf 3178861)) (node (lf 88255274378863047984037892) (lf 127008023060679) (lf 68726792233005) (lf 92369580261406))) (node (node (node (lf 11342520455) (lf 15435874371) (lf 11342520455) (lf 11342520455)) (lf 1433647) (lf 14027448521) (lf 3260675)) (node (lf 10182836931262867980292) (lf 34638441930775) (lf 16846151899) (lf 3293509)) (node (lf 102815008776339) (lf 12819341489) (lf 61029942616135) (lf 3449251)) (node (lf 30239724216359) (lf 12101532526851584983048) (lf 1958097) (lf 12080021539)))) (node (node (node (node (lf 1204357) (lf 11275075624) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 1925325) (lf 2023651)) (node (node (lf 86321394720901) (lf 13422805064) (lf 86321394720901) (lf 86321394720901)) (lf 11879702697) (lf 1744981) (lf 3522845)) (node (lf 1237015) (lf 1531963) (lf 1826911) (lf 3359063)) (node (lf 34636831121431) (lf 55531042021381) (lf 57731273269289) (lf 100065222246416))) (node (node (node (lf 13221568645) (lf 126455917625396) (lf 13221568645) (lf 13221568645)) (lf 8560081976655523119240) (lf 15906480325) (lf 8121024568)) (node (node (lf 927837190414786694) (lf 14362329174) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959873587) (lf 1761367) (lf 3326251)) (node (lf 14429905047) (lf 68723570860061) (lf 122610177917086) (lf 3309923)) (node (lf 53328528777233) (lf 1630279) (lf 1925227) (lf 13087506460))) (node (node (node (lf 13355835527) (lf 12214829110) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 13893165199) (lf 14020088513050138345532)) (node (node (lf 12013707411) (lf 15436071014) (lf 12013707411) (lf 12013707411)) (lf 11363464594523139899412) (lf 9076798001593970114710) (lf 3227961)) (node (lf 118757323341960) (lf 69823216672815) (lf 13134550210374361710628) (lf 3211631)) (node (lf 99517145063557) (lf 127008023044231) (lf 15906676909) (lf 13087522846))) (node (node (node (lf 92918464454789) (lf 1925315) (lf 92918464454789) (lf 92918464454789)) (lf 7449468967) (lf 14027399313) (lf 3375365)) (node (lf 12147925139) (lf 11437260579666835947542) (lf 9224371956933029675162) (lf 3408201)) (node (lf 981886983818403986) (lf 12752224432) (lf 13208364209916567371846) (lf 3391869)) (node (lf 56628540203047) (lf 119310502125765) (lf 1908913) (lf 14227767331)))) (node (node (node (node (lf 1597587) (lf 15771959336) (lf 1597587) (lf 1597587)) (lf 89464347790445215167578120) (lf 1794243) (lf 1859795)) (node (node (lf 112710479093893) (lf 126458065109076) (lf 112710479093893) (lf 112710479093893)) (lf 11879686313) (lf 12544200348022960848916) (lf 3326241)) (node (lf 47832447049751) (lf 94905178124558541550665754) (lf 69825498701911) (lf 3490135)) (node (lf 105014032031895) (lf 125907840344261) (lf 66527500509225) (lf 117657408552976))) (node (node (node (lf 13221666949) (lf 12080611380) (lf 13221666949) (lf 13221666949)) (lf 368675) (lf 15906480269) (lf 8523849851)) (node (node (lf 82209907429036952849072136) (lf 983136) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12550840499) (lf 1540278906820018198) (lf 3391797)) (node (lf 100615985488007) (lf 11658617006051033448476) (lf 1585320401457348640) (lf 3424613)) (node (lf 417827) (lf 47833655336967) (lf 1007723) (lf 10469769244))) (node (node (node (lf 7305658333200028598407) (lf 14227767363) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686309) (lf 8781650092566125265038) (lf 1720444884832075838)) (node (node (lf 14161207443) (lf 1032299) (lf 14161207443) (lf 14161207443)) (lf 846776247694688404) (lf 14564368585) (lf 3178813)) (node (lf 32437673631771) (lf 12819325111) (lf 9003074085041039229124) (lf 3342703)) (node (lf 125906229502117) (lf 1646665) (lf 69826438291503) (lf 10603986974))) (node (node (node (lf 110512261111941) (lf 1597564) (lf 110512261111941) (lf 110512261111941)) (lf 12819226791) (lf 6107603027) (lf 3514795)) (node (lf 117110136283283) (lf 855784546461073558) (lf 68725987057749) (lf 3162443)) (node (lf 33537319477269) (lf 680003) (lf 9076870068535266394310) (lf 3539325)) (node (lf 96218610196615) (lf 128107668906121) (lf 1007699) (lf 15435874339)))) (node (node (node (node (lf 2483101701) (lf 100067638165556) (lf 2483101701) (lf 2483101701)) (lf 92919941079177) (lf 7315529805) (lf 16443547861)) (node (node (lf 25840603766799) (lf 14228111444) (lf 25840603766799) (lf 25840603766799)) (lf 11879653521) (lf 121510330671253) (lf 3375401)) (node (lf 10671546515) (lf 12819325083) (lf 69825364451415) (lf 3318163)) (node (lf 999886538786652302) (lf 125907571875973) (lf 15638257865) (lf 9664692240))) (node (node (node (lf 4764803079) (lf 109963377180726) (lf 4764803079) (lf 4764803079)) (lf 1532077) (lf 7449747535) (lf 8523833403)) (node (node (lf 936845489248256136) (lf 15772450916) (lf 936845489248256136) (lf 936845489248256136)) (lf 12550824083) (lf 122610110881991) (lf 3522869)) (node (lf 7896026205551422750854) (lf 12685058221) (lf 6913040483) (lf 3408231)) (node (lf 55528357437477) (lf 98531217821735768159698950) (lf 2056427) (lf 10469965852))) (node (node (node (lf 40134926016521) (lf 786499) (lf 40134926016521) (lf 40134926016521)) (lf 12684992653) (lf 53331750395977) (lf 3187075)) (node (node (lf 46732801122323) (lf 1032316) (lf 46732801122323) (lf 46732801122323)) (lf 9002857884217955877012) (lf 14832853203) (lf 3547567)) (node (lf 102815008792731) (lf 12819226783) (lf 9003074083391570215076) (lf 3424627)) (node (lf 1026915284316102788) (lf 57729259986953) (lf 1076488969238724782) (lf 10604183582))) (node (node (node (lf 13490266249) (lf 117661166649416) (lf 13490266249) (lf 13490266249)) (lf 16040583343) (lf 6107586579) (lf 3522833)) (node (lf 12147925125) (lf 1107989974220062870) (lf 68725718556749) (lf 3342667)) (node (lf 103914386186381) (lf 1728707) (lf 9076870068535266164902) (lf 3441023)) (node (lf 127004935774343) (lf 8560262138234951729288) (lf 679987) (lf 1032227))))) (node (node (node (node (node (lf 286739) (lf 109962437656616) (lf 286739) (lf 286739)) (lf 819750800968704134) (lf 1695949) (lf 2007251)) (node (node (lf 24740957921293) (lf 15772221512) (lf 24740957921293) (lf 24740957921293)) (lf 26941055115281) (lf 14430134419) (lf 3211543)) (node (lf 117110136348821) (lf 66524279119913) (lf 121510666338460) (lf 3473749)) (node (lf 990895282651873420) (lf 55531042054213) (lf 57731273498665) (lf 9663963152))) (node (node (node (lf 9463472261) (lf 117659824472116) (lf 9463472261) (lf 9463472261)) (lf 128104447385737) (lf 14832771277) (lf 16577650871)) (node (node (lf 113810124972175) (lf 15772336214) (lf 113810124972175) (lf 113810124972175)) (lf 3691421747) (lf 9002984002601856041108) (lf 3195179)) (node (lf 14429708439) (lf 1548349) (lf 122609976598687) (lf 3514795)) (node (lf 18144022470673) (lf 7822338331541218279556) (lf 128108474212521) (lf 98966515908636))) (node (node (node (lf 13355786375) (lf 126456051843126) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 14027448463) (lf 1711436586065690716)) (node (node (lf 1812127763) (lf 15772467302) (lf 1812127763) (lf 1812127763)) (lf 11363464596172608782372) (lf 9076798002144061571222) (lf 3506487)) (node (lf 10067542152) (lf 1564735) (lf 59930430971973) (lf 3260781)) (node (lf 99517413531813) (lf 118210990497927) (lf 13429720636300764741676) (lf 98966650126366))) (node (node (node (lf 13490004103) (lf 15436636262) (lf 13490004103) (lf 13490004103)) (lf 3288719399) (lf 14027448465) (lf 3293443)) (node (lf 10182981046450943836164) (lf 34638307680279) (lf 14967070875) (lf 3211591)) (node (lf 120407194820755) (lf 1564861) (lf 61029942616103) (lf 3187075)) (node (lf 30239321546759) (lf 12101532530700077023240) (lf 1958065) (lf 12214255651)))) (node (node (node (node (lf 1597573) (lf 125355600674856) (lf 1597573) (lf 1597573)) (lf 22542605918217) (lf 1695939) (lf 2023635)) (node (node (lf 95117487743109) (lf 117661971955796) (lf 95117487743109) (lf 95117487743109)) (lf 11879702673) (lf 1531274456545771588) (lf 3522847)) (node (lf 47830836371475) (lf 4228358203) (lf 53332690034775) (lf 3408215)) (node (lf 34636696838159) (lf 97926090784102505085681668) (lf 66527500738633) (lf 13087408144))) (node (node (node (lf 11074117765) (lf 12080472116) (lf 11074117765) (lf 11074117765)) (lf 1044928033423917192) (lf 13758931085) (lf 991288)) (node (node (lf 927837191354310790) (lf 15301640288) (lf 927837191354310790) (lf 927837191354310790)) (lf 3691405331) (lf 47834326425623) (lf 3178801)) (node (lf 100615985488019) (lf 68723570810925) (lf 122609909481630) (lf 3342691)) (node (lf 1297054836638056464) (lf 47834058006599) (lf 893035) (lf 109961632350236))) (node (node (node (lf 11208417415) (lf 12214845494) (lf 11208417415) (lf 11208417415)) (lf 7315234853) (lf 16040845519) (lf 1711436585126035516)) (node (node (lf 14161191059) (lf 983147) (lf 14161191059) (lf 14161191059)) (lf 11363464596172608667668) (lf 119311441764553) (lf 3326265)) (node (lf 14496743560) (lf 69823216672799) (lf 128108474425509) (lf 3244399)) (node (lf 125906229469349) (lf 7896134315035445444742) (lf 1067481769849749676) (lf 109961766567966))) (node (node (node (lf 110510650499205) (lf 983107) (lf 110510650499205) (lf 110510650499205)) (lf 7449600047) (lf 941365585509941392) (lf 3416479)) (node (lf 14295408787) (lf 11437233557518980268054) (lf 1810525) (lf 3424585)) (node (lf 981886983952621714) (lf 1597507) (lf 13208364209916567371814) (lf 3416479)) (node (lf 56628540137479) (lf 110514274869385) (lf 1712305) (lf 14362001443)))) (node (node (node (node (lf 106662426886276) (lf 11275272232) (lf 106662426886276) (lf 106662426886276)) (lf 89464347826474012186542088) (lf 1925339) (lf 1859763)) (node (node (lf 112711552966797) (lf 15772319828) (lf 112711552966797) (lf 112711552966797)) (lf 97318390276241) (lf 1531274456545656852) (lf 3178789)) (node (lf 47832446984199) (lf 12819341499) (lf 53332690001951) (lf 3539287)) (node (lf 122606218076303) (lf 112713432342661) (lf 15638257893) (lf 125353990062096))) (node (node (node (lf 13221798021) (lf 12080627764) (lf 13221798021) (lf 13221798021)) (lf 483373) (lf 1695823) (lf 8389615707)) (node (node (lf 792713258540826760) (lf 1015904) (lf 792713258540826760) (lf 792713258540826760)) (lf 12148170899) (lf 1540282755446259734) (lf 3424565)) (node (lf 118208171532423) (lf 12685107381) (lf 12986944728738600452128) (lf 3457381)) (node (lf 811043) (lf 56629748359175) (lf 1941739) (lf 125354795368476))) (node (node (node (lf 1122313) (lf 14228676692) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 1712209) (lf 1720444884831944766)) (node (node (lf 7748434236364146507923) (lf 1925246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1098981675319574692) (lf 119311374647496) (lf 3326269)) (node (lf 50029859676187) (lf 12819325087) (lf 9003074085041039229092) (lf 3482023)) (node (lf 125905692565637) (lf 57729259987013) (lf 13503516619794991923246) (lf 125354929586206))) (node (node (node (lf 11342585993) (lf 1032259) (lf 11342585993) (lf 11342585993)) (lf 11745419407) (lf 5704933395) (lf 3547567)) (node (lf 10537312389) (lf 1107989974220161190) (lf 53332555767837) (lf 3195211)) (node (lf 85837127663781805736280084) (lf 811075) (lf 9076870068535266394278) (lf 3359103)) (node (lf 127005338443943) (lf 8560262142083443769540) (lf 1007667) (lf 1925155)))) (node (node (node (node (lf 4630585349) (lf 12080144436) (lf 4630585349) (lf 4630585349)) (lf 128104447402149) (lf 5436448781) (lf 16443547829)) (node (node (lf 43432789811215) (lf 14362083414) (lf 43432789811215) (lf 43432789811215)) (lf 1450153) (lf 134705007206549) (lf 3408169)) (node (lf 12282159251) (lf 16845889723) (lf 69825364418639) (lf 3375457)) (node (lf 999903581552459926) (lf 125908377247941) (lf 15638257833) (lf 9664708624))) (node (node (node (lf 2617434119) (lf 116560447045686) (lf 2617434119) (lf 2617434119)) (lf 1532079) (lf 7449731143) (lf 8255135803)) (node (node (lf 936845489248239752) (lf 15301804132) (lf 936845489248239752) (lf 936845489248239752)) (lf 1482805) (lf 135804653084887) (lf 3359031)) (node (lf 10134659209) (lf 12685058205) (lf 106993846205060452603936802) (lf 3424615)) (node (lf 29139809902597) (lf 118211393167559) (lf 1941613) (lf 10469998620))) (node (node (node (lf 9731907719) (lf 1597536) (lf 9731907719) (lf 9731907719)) (lf 15906349229) (lf 53331750395921) (lf 3195139)) (node (lf 46731190509573) (lf 1098981675319459988) (lf 16846135515) (lf 3178821)) (node (lf 120407194837147) (lf 105015911309471) (lf 9003074085041038983332) (lf 3506547)) (node (lf 1026919682362613892) (lf 57729796874309) (lf 1958125) (lf 10604216350))) (node (node (node (lf 7379454313395251101828) (lf 13422559304) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452239) (lf 14430150867) (lf 3178773)) (node (lf 14295408773) (lf 9076653868811560468630) (lf 68725718556701) (lf 3178833)) (node (lf 121508719730829) (lf 1859779) (lf 9076870067985174806694) (lf 3506559)) (node (lf 100617059360903) (lf 8560262142083443769480) (lf 1666398938913718322) (lf 98967321215016))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116559507521576) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1035923583082487942) (lf 1679555) (lf 2007219)) (node (node (lf 42333143965709) (lf 13422755912) (lf 42333143965709) (lf 42333143965709)) (lf 1369121227842879504) (lf 14698569875) (lf 3277079)) (node (lf 117110136283269) (lf 1405154423445291048) (lf 121510666272924) (lf 3490133)) (node (lf 990895282651824268) (lf 46734143692805) (lf 66527500755017) (lf 92368640737296))) (node (node (node (lf 10000343173) (lf 12080382004) (lf 10000343173) (lf 10000343173)) (lf 792726454291169416) (lf 15906513101) (lf 135805122822326)) (node (node (lf 96217938911367) (lf 14362280022) (lf 96217938911367) (lf 96217938911367)) (lf 3959857203) (lf 9003002017000365523092) (lf 3244331)) (node (lf 12282159239) (lf 33539064504349) (lf 122610177982670) (lf 3539297)) (node (lf 53328528793629) (lf 8412634141899923931268) (lf 15638012073) (lf 100066027552796))) (node (node (node (lf 10134610055) (lf 15772074038) (lf 10134610055) (lf 10134610055)) (lf 3288703013) (lf 14966972615) (lf 1711436586065690684)) (node (node (lf 10134659219) (lf 15436021862) (lf 10134659219) (lf 10134659219)) (lf 11363464596172608782356) (lf 9076770979996205891734) (lf 3522871)) (node (lf 118757323341960) (lf 69823216705591) (lf 13134568226422340206660) (lf 3309933)) (node (lf 95119098552453) (lf 127007083520135) (lf 13429788191944845393964) (lf 100066161770526))) (node (node (node (lf 110512261111943) (lf 1925187) (lf 110512261111943) (lf 110512261111943)) (lf 4228259887) (lf 14027432137) (lf 3326211)) (node (lf 10182981059645553156114) (lf 30239992635415) (lf 14698569883) (lf 3227975)) (node (lf 120409073868947) (lf 1564849) (lf 57731273252903) (lf 3219847)) (node (lf 56628540153895) (lf 12101532530700077006856) (lf 1941681) (lf 1597475)))) (node (node (node (node (lf 1204359) (lf 126455112319016) (lf 1204359) (lf 1204359)) (lf 89462576903014139050622984) (lf 1794255) (lf 2023603)) (node (node (lf 95118293082253) (lf 14227865684) (lf 95118293082253) (lf 95118293082253)) (lf 1450159) (lf 1531274456545771540) (lf 3211553)) (node (lf 47832446984211) (lf 4094124083) (lf 69825498701915) (lf 3424599)) (node (lf 86441664369572614550798358) (lf 97926681079912863791333380) (lf 66527500738601) (lf 109960827043856))) (node (node (node (lf 13221601413) (lf 15772057652) (lf 13221601413) (lf 13221601413)) (lf 1044931881915957384) (lf 15906611405) (lf 8121024568)) (node (node (lf 1187857) (lf 15435874400) (lf 1187857) (lf 1187857)) (lf 92484965266054652776169490) (lf 1540282755446358086) (lf 3309875)) (node (lf 118208171532435) (lf 68723570810909) (lf 1585320401457348688) (lf 3375461)) (node (lf 303139) (lf 56630151028807) (lf 909419) (lf 116558702215196))) (node (node (node (lf 13355901063) (lf 13422362691) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 14966972559) (lf 69826438225983)) (node (node (lf 10403111059) (lf 1925240) (lf 10403111059) (lf 10403111059)) (lf 103915996995749) (lf 14564384981) (lf 3359035)) (node (lf 14496727176) (lf 69823216607263) (lf 125909316706469) (lf 3285391)) (node (lf 125905424130181) (lf 8486430125394151096454) (lf 1957999) (lf 116558836432926))) (node (node (node (lf 11342520453) (lf 1597560) (lf 11342520453) (lf 11342520453)) (lf 11879702695) (lf 1728595) (lf 3449251)) (node (lf 99516339626131) (lf 11437260579116744491030) (lf 68725987057755) (lf 3457353)) (node (lf 1286173) (lf 565315) (lf 13208337187768711561254) (lf 3441021)) (node (lf 88859811084653856798556166) (lf 119310502125705) (lf 1071986469257216176) (lf 786467)))) (node (node (node (node (lf 1089541) (lf 11275305000) (lf 1089541) (lf 1089541)) (lf 89464347826477860678565896) (lf 1053962173398220994) (lf 1728691)) (node (node (lf 918828891648401540) (lf 14228062292) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686289) (lf 121510330785941) (lf 3227941)) (node (lf 10256632915856606773254) (lf 12685107355) (lf 69825498701903) (lf 3391835)) (node (lf 105014031999119) (lf 125908377215173) (lf 128108608659657) (lf 126453501706256))) (node (node (node (lf 1105927) (lf 12214362166) (lf 1105927) (lf 1105927)) (lf 10994736881380318609442) (lf 5436465223) (lf 8389615675)) (node (node (lf 936828446616682632) (lf 1032288) (lf 936828446616682632) (lf 936828446616682632)) (lf 12550856883) (lf 119311441748167) (lf 3473717)) (node (lf 118209782210711) (lf 12685107357) (lf 1585320401457250336) (lf 3539301)) (node (lf 1351717) (lf 56630687883271) (lf 1958123) (lf 126454307012636))) (node (node (node (lf 40134925950983) (lf 14362001475) (lf 40134925950983) (lf 40134925950983)) (lf 11611185293) (lf 53331750412361) (lf 1720444884026638398)) (node (node (lf 1220629) (lf 1015928) (lf 1220629) (lf 1220629)) (lf 1098981675319574676) (lf 104576584825608357357961242) (lf 3211583)) (node (lf 10404368998033204142098) (lf 12819292335) (lf 8707908163813707907236) (lf 3359091)) (node (lf 125906229436549) (lf 40136939708425) (lf 16040911055) (lf 126454441230366))) (node (node (node (lf 13490069641) (lf 1597566) (lf 13490069641) (lf 13490069641)) (lf 16040452263) (lf 6107619411) (lf 3383707)) (node (lf 12147990677) (lf 1107989974220161174) (lf 68725987057741) (lf 3244363)) (node (lf 85837127663781805736280076) (lf 1614019) (lf 8781695141208057757862) (lf 3383707)) (node (lf 100616656707719) (lf 7969930299079227113608) (lf 811091) (lf 983075)))) (node (node (node (node (lf 2483200005) (lf 13087703092) (lf 2483200005) (lf 2483200005)) (lf 97318121824393) (lf 7315497029) (lf 16443416757)) (node (node (lf 87420906365063) (lf 125358687682646) (lf 87420906365063) (lf 87420906365063)) (lf 11879653521) (lf 9003002018649834406084) (lf 3457321)) (node (lf 14429642899) (lf 12550824091) (lf 69825364418591) (lf 3408225)) (node (lf 999903581552459918) (lf 117111747289221) (lf 128108608430249) (lf 86871887822876))) (node (node (node (lf 4764917767) (lf 117659958689846) (lf 4764917767) (lf 4764917767)) (lf 1925295) (lf 14027448519) (lf 16846119099)) (node (node (lf 1204243) (lf 15301836900) (lf 1204243) (lf 1204243)) (lf 33538661834773) (lf 119311441649815) (lf 3408183)) (node (lf 14563860629) (lf 12684992669) (lf 15504023779) (lf 3457383)) (node (lf 55528894308389) (lf 127007486189767) (lf 68726792429645) (lf 10470015004))) (node (node (node (lf 92918464454791) (lf 15301640259) (lf 92918464454791) (lf 92918464454791)) (lf 15906218125) (lf 53331750363153) (lf 3227907)) (node (lf 46732801187861) (lf 1499191) (lf 14832853147) (lf 3227973)) (node (lf 102814874558611) (lf 105015642808479) (lf 1892455) (lf 3539315)) (node (lf 1026919682631049348) (lf 12101532530700077023300) (lf 16040960209) (lf 10604232734))) (node (node (node (lf 1155085) (lf 125357748158536) (lf 1155085) (lf 1155085)) (lf 8781505959783715618958) (lf 14698586323) (lf 3227925)) (node (lf 14295670933) (lf 31339772813353) (lf 121510733455517) (lf 3375445)) (node (lf 846763051944411276) (lf 1613893) (lf 1908841) (lf 3539327)) (node (lf 127005875364007) (lf 8560262142083443753096) (lf 2023669) (lf 100066832859176))))) (node (node (node (node (node (lf 1106053) (lf 117659019165736) (lf 1106053) (lf 1106053)) (lf 1035927981531652230) (lf 1794253) (lf 2056439)) (node (node (lf 9887797121270329483268) (lf 13422788680) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702697) (lf 8043744303020015894674) (lf 3326235)) (node (lf 7822230220957683957892) (lf 1405189058262908968) (lf 121510263619740) (lf 3539285)) (node (lf 1302559) (lf 55530236715013) (lf 66527500754985) (lf 98965710602256))) (node (node (node (lf 11074084997) (lf 125356405981236) (lf 11074084997) (lf 11074084997)) (lf 1044931881915957412) (lf 14832738501) (lf 991336)) (node (node (lf 927828394321764486) (lf 14362312790) (lf 927828394321764486) (lf 927828394321764486)) (lf 3557187603) (lf 9003002018649834291348) (lf 3309867)) (node (lf 14429642887) (lf 68723570860085) (lf 122610177982622) (lf 3228003)) (node (lf 53328528793617) (lf 8412670172895966150788) (lf 1049465172316979368) (lf 10469531676))) (node (node (node (lf 11208351879) (lf 12214796342) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 16040714439) (lf 1711436586065559612)) (node (node (lf 10403094675) (lf 15436054630) (lf 10403094675) (lf 10403094675)) (lf 11363446580124630417428) (lf 9076798002144061472918) (lf 3211577)) (node (lf 14496743572) (lf 69823216705567) (lf 13134568226422340206628) (lf 3342701)) (node (lf 125905692598437) (lf 127008023109831) (lf 15906676941) (lf 10603749406))) (node (node (node (lf 9731907717) (lf 1597547) (lf 9731907717) (lf 9731907717)) (lf 7449485359) (lf 14027432081) (lf 3350935)) (node (lf 10537312403) (lf 11437260579666835947558) (lf 16846119067) (lf 3375433)) (node (lf 981886983952629915) (lf 1548465) (lf 61029808136231) (lf 3375485)) (node (lf 56627600613383) (lf 114912455614661) (lf 1908945) (lf 13422362659)))) (node (node (node (node (lf 1597575) (lf 11275165736) (lf 1597575) (lf 1597575)) (lf 89464347826477860678582308) (lf 1925327) (lf 2056419)) (node (node (lf 112710479126669) (lf 125358553464916) (lf 112710479126669) (lf 112710479126669)) (lf 11879702673) (lf 1531270608053633044) (lf 3293473)) (node (lf 47830836371463) (lf 4228341787) (lf 53332690001999) (lf 3473751)) (node (lf 86441664369572614550798350) (lf 97926681115943859833552900) (lf 57731139051561) (lf 116557896908816))) (node (node (node (lf 11074183301) (lf 12080578612) (lf 11074183301) (lf 11074183301)) (lf 1044931881915941000) (lf 14832738445) (lf 8121024568)) (node (node (lf 82209907356971112272592904) (lf 1925216) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12282405043) (lf 1540282755446358038) (lf 3375413)) (node (lf 118209782145171) (lf 68723570745373) (lf 12986944728738600452128) (lf 3391845)) (node (lf 319523) (lf 56630687899719) (lf 876643) (lf 117658213859356))) (node (node (node (lf 13356032135) (lf 13423370312) (lf 13356032135) (lf 13356032135)) (lf 7315234829) (lf 16040714383) (lf 1720444884832075870)) (node (node (lf 12013723795) (lf 1925244) (lf 12013723795) (lf 12013723795)) (lf 103915996881045) (lf 14564384969) (lf 3391803)) (node (lf 1269787) (lf 11732412989545260630046) (lf 128108474179749) (lf 3309935)) (node (lf 99517413499013) (lf 8486466157489704943750) (lf 69826438291535) (lf 117658348077086))) (node (node (node (lf 13490004101) (lf 1015875) (lf 13490004101) (lf 13490004101)) (lf 12819243183) (lf 5839167571) (lf 3482023)) (node (lf 117108525670547) (lf 105015642742935) (lf 68725718605909) (lf 3539273)) (node (lf 33537051025429) (lf 581699) (lf 131407143297191) (lf 3506557)) (node (lf 100617059377319) (lf 119310502109321) (lf 1007715) (lf 15301640227)))) (node (node (node (node (lf 1409359877) (lf 11275321384) (lf 1409359877) (lf 1409359877)) (lf 97318121824421) (lf 1679437) (lf 9224480056518695862450)) (node (node (lf 918828892453707908) (lf 14228095060) (lf 918828892453707908) (lf 918828892453707908)) (lf 1450157) (lf 121510599237829) (lf 3309863)) (node (lf 10256777031044682629126) (lf 16845873339) (lf 69825498701855) (lf 3490139)) (node (lf 855771350710796430) (lf 117111478853765) (lf 128108608659625) (lf 9664659472))) (node (node (node (lf 1543577607) (lf 13087719478) (lf 1543577607) (lf 1543577607)) (lf 1433773) (lf 6376005711) (lf 8523833435)) (node (node (lf 936845489248256140) (lf 126459138850916) (lf 936845489248256140) (lf 936845489248256140)) (lf 12282388627) (lf 119311441748119) (lf 3506485)) (node (lf 118209782145159) (lf 103916399665309) (lf 1585320401323032608) (lf 3359079)) (node (lf 29140078370853) (lf 98531217785703672605851654) (lf 1925347) (lf 15771861020))) (node (node (node (lf 40134925950981) (lf 14362894422) (lf 40134925950981) (lf 40134925950981)) (lf 15906218149) (lf 53331750412305) (lf 3162371)) (node (node (lf 46731190509587) (lf 1032312) (lf 46731190509587) (lf 46731190509587)) (lf 1098977826827436180) (lf 14967087323) (lf 3350935)) (node (lf 87421711769747) (lf 12819292319) (lf 9003056068993060733092) (lf 3391859)) (node (lf 810742502202318980) (lf 57729796874311) (lf 16040911023) (lf 15771877406))) (node (node (node (lf 110512261177481) (lf 116561655005256) (lf 110512261177481) (lf 110512261177481)) (lf 12819226767) (lf 5839151123) (lf 3178765)) (node (lf 14295474325) (lf 1107986125593821334) (lf 68725987057693) (lf 3293515)) (node (lf 85837127663781805736230924) (lf 1630403) (lf 9076843046387410583718) (lf 3408255)) (node (lf 127005875314855) (lf 8560226109437932765320) (lf 811059) (lf 1015843)))) (node (node (node (node (lf 4630683653) (lf 109963242962996) (lf 4630683653) (lf 4630683653)) (lf 97318121808009) (lf 7315628109) (lf 16577781975)) (node (node (lf 96216999387271) (lf 126458199326806) (lf 96216999387271) (lf 96216999387271)) (lf 1450129) (lf 8117540287063797563540) (lf 3522857)) (node (lf 10671546503) (lf 16845856923) (lf 69825364353055) (lf 3440993)) (node (lf 999903581552427150) (lf 125907840311429) (lf 15638241481) (lf 10469269532))) (node (node (node (lf 10134560903) (lf 12214599734) (lf 10134560903) (lf 10134560903)) (lf 1925307) (lf 14966989007) (lf 138004414546106)) (node (node (lf 1543675923) (lf 15301853284) (lf 1543675923) (lf 1543675923)) (lf 33538930286613) (lf 9076798002144061571270) (lf 3424567)) (node (lf 14563860617) (lf 103915996946589) (lf 1053968771944571074) (lf 3539303)) (node (lf 55528894275589) (lf 113812943986823) (lf 68726792429613) (lf 10603487262))) (node (node (node (lf 110510650499207) (lf 15302418532) (lf 110510650499207) (lf 110510650499207)) (lf 8707709976289488437388) (lf 12396576851988690042896) (lf 3252619)) (node (lf 46732801122309) (lf 31339772796951) (lf 14967070931) (lf 3260741)) (node (lf 120407060603027) (lf 860289795624386718) (lf 61029942616163) (lf 3252619)) (node (lf 1368103) (lf 12101424440460528091144) (lf 1958121) (lf 11274616867))) (node (node (node (lf 15944059559941) (lf 126457259802696) (lf 15944059559941) (lf 15944059559941)) (lf 1450033) (lf 14295916691) (lf 3277077)) (node (lf 99516339626117) (lf 66524279136309) (lf 121510330736797) (lf 3391829)) (node (lf 990878240020267148) (lf 46734412161093) (lf 66527500755045) (lf 85771570872336)) (node (lf 127005338427527) (lf 647245) (lf 2056437) (lf 11274838056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe246dc3af0959 0xb6a178c2f10c1a 0xbd2168c2d10c0a 0x72416842db855e) (w 0x18c432940ff81fe 0x12ba46ec34b05f3 0x9540be48df88de 0x17c424548e184a6)) (q (w 0x17c432948e38c86 0x1cbe3b5872e91cb 0xe9a473c42b0129 0xb52474c61b0c3a) (w 0x1dd438448eb8676 0x12cc477c6e711db 0x23c61d7858907c2 0x1b0c2b685f705d5))) (q (q (w 0x1c4433786710e7a 0x16240f284b30e1e 0x1dd435d466f875e 0x23d628b88dc91e7) (w 0x1c7447bc76b0ed1 0x14c447dc64311f3 0x23fe2de84f511fb 0x15562aa86010ab5)) (q (w 0x8d41a481e105cd 0x197c34986a50382 0x1432b865d0cb2 0x183430985728ab7) (w 0x61418a816a8d27 0x17cc174490182fe 0x19c43bc86c30ca6 0x240e38687110cda)))) (q (q (q (w 0x127a482c5f9095d 0xba224fc4a70c06 0x1232253c1110546 0x1dd43b9490788de) (w 0x194c485c7671213 0x18c428e890d8c8e 0x244608884b0921f 0x1306260860b098d)) (q (w 0x128a263c5fd05a9 0x902489c105072e 0x225248ac35306b2 0x208248bc88509a2) (w 0x128248cc81f09a2 0x1dd437e491b81fa 0x1d94379491d8e12 0x1d0e3a68742923f))) (q (q (w 0x1dcc490c7750e35 0x123a492c5351247 0x249e23784ad123a 0x1d5633a87550bf5) (w 0x24a643d84d11119 0x226a495c7610d65 0x1c3a496c87b099e 0x152239ec73d0ea6)) (q (w 0x1dac37f492f8bea 0x1542499c71d1263 0x248438449358b46 0xb1a49bc52f1243) (w 0x2484256493985fe 0x24f61e085769277 0xbd2390c7230e41 0xf04262493f8c46))))) (q (q (q (q (w 0x250e3b087009283 0x14ba4a2c5f10c9d 0x246a4a3c4931266 0x22e4120491b8c3a) (w 0x13024a4c1c30396 0x15fc455494b8786 0x4563418114929b 0x1a0e3d180fd0f59)) (q (w 0xb9a4a7c2910481 0xa8c49c46bb8d76 0x201407e87fa9273 0x21dc07e881e92a3) (w 0x206407e883a92a7 0x20bc07e889492ab 0x1a9c38c86f692af 0xbda4acc2350802))) (q (q (w 0xacc16a495b83ea 0xf0c009495d81e2 0x25860e182d092bf 0x41a4b1c34305e9) (w 0x199c3544965818e 0x11ec25046a9846a 0x25a60fa82f092cf 0xbfc315496b86ae)) (q (w 0x25be073814292db 0x20822fbc5f70a91 0x1a0e34180f501ee 0x18744b8c2af05a9) (w 0xfe421083fa92e7 0x25de128824092eb 0x4a4bcc76b0d61 0x133c452486d90da)))) (q (q (q (w 0x1d4c381497b910a 0x24cc29b497d8e66 0x26060f782f092ff 0x1c124bfc97f0925) (w 0xddc4af49838e46 0x261614d822e92bf 0x194a39bc7750e6d 0x185417b46378c6e)) (q (w 0x1a9c11a49878c16 0x26260fc822c8d4f 0x57c274498b8b3a 0x70c1174485890a) (w 0x239425744e98522 0x19d43848773131b 0x5324c7c5350e36 0x1f24009499181ea))) (q (q (w 0x48c093811d0f93 0x265627b81769327 0x4a4cbc62305ed 0x263a4ccc1250236) (w 0xa6c116498f8a22 0x2664425499b8b4a 0x24ac3b6499990ea 0x26763b0876c9257)) (q (w 0x191a4cfc92b0c8d 0x1d40a249a189ee 0x269603a814a9347 0x19124d3c4eb0c8d) (w 0x1dcc17c490b9216 0x18c448647738cea 0x9c41368368921b 0x1ac43b5869a9353)))))) (q (q (q (q (q (w 0x26ae079814c8d63 0x11144d6c4e30a49 0x155a4d7c19f032e 0x18f430b49b1872a) (w 0x13dc4cf82c28c7b 0x17e4162499f865a 0x100448f87489367 0x1d84386491f8ba6)) (q (w 0x1baa4dbc779136b 0x26e638f86eb8ec2 0x1afa4ddc53507c6 0xb9c35fc7790ec2) (w 0x1d7c32e49bd8ca6 0x270600286a5137f 0x100400289bf0de9 0x23ee47d852c937f))) (q (q (w 0x270e33587690c8d 0x14dc4e2c8f90c8d 0x272615182c2938f 0x151a4e5c75f0de9) (w 0x144425649cd8bde 0x1bfc3b586e8939f 0x274e034822e93a3 0x15224eac2a305cd)) (q (w 0x248c32949d7837a 0x1996333866493b3 0x14b2333c2b301a5 0x145c4edc77b0e42) (w 0x1c8c38849dd91ea 0x9024f0c6c313bf 0x18c432149e3856a 0x13cc06e848c93cb)))) (q (q (q (w 0x27a6318864693cf 0x18c428b834b1379 0x27b647c853693d7 0x14c249dc93b0a61) (w 0x271429849ef9266 0x27ce490853093e3 0x122a4f0c9e105d5 0x114c29b49f58706)) (q (w 0x27e64a1876c93ef 0x1c1432385f10919 0x1adc33686710eda 0x197400246718d66) (w 0x19d435d465d8cbe 0x19b4380848c8cbf 0x191c162876d0bf2 0x24744e7466d8ce2))) (q (q (w 0x18f233ac46f091a 0x1aa43a8463d8902 0x1aee20e86428d67 0xbd2380c4530bd9) (w 0xb4a382c1fd13c6 0x19cc34f49e3855e 0x1b1633986c48d3f 0x60a4fdc1f30481)) (q (w 0x19cc35c49fd82b2 0x1ae614c83688ce7 0x190a4e0c9c10469 0x7444f149ff8b76) (w 0x280e33882c49403 0x1232352c6a50469 0x281e3218a0593f2 0x90237ac6f50801))))) (q (q (q (q (w 0xcdc1204a098666 0x17c43234337867e 0x1bfc3b4848b067f 0x94c16a466b8cd6) (w 0x1bb63a986ec8dff 0x123b4c5f30ca5 0x123232bc6590cae 0x1d4c34e465989e6)) (q (w 0x282e19183688d3b 0x12c2506c4f30a61 0x4242594a0f93c2 0x14444f989ce9423) (w 0x284e23789ce93e7 0x155a50ac4f30f49 0xd2c4874a178742 0x286e0ab81809433))) (q (q (w 0x14d250ec08d016d 0x205a50fc4b31242 0x185a510c8070a22 0x34a511c47f056e) (w 0x289e0778a2582ae 0x602514c0730171 0x3745014a2b82b6 0x19c41644a2d865a)) (q (w 0x28c60d289f0945f 0x6cc3594a33865a 0x10e413585fb0ba6 0x16ac1268327057a) (w 0x191c296864f05f2 0x1c6c3bc875b0c86 0x1dd43b087230ece 0x19d4384870d0e22)))) (q (q (q (w 0x13c4318846f1426 0x1c3623d84c28d67 0xc7618f831d0c2d 0x14b218fc5110d65) (w 0x14c0a146b388b2 0x9cc05447118212 0x28d603c814c8eb7 0x28a2504c3391411)) (q (w 0x344243429d853a 0x28de0d489f09453 0x127a51cc63109ee 0x11ec2514a3b86fa) (w 0x28b627d8a2c947b 0x2aa51fc7750e59 0x9440ec4a4184e6 0x21a451486169487))) (q (q (w 0x28a62dc84130b6e 0x2e2522c4fb120d 0x13ec2464a478142 0x5440a989589493) (w 0x27464e883e49497 0x8424cec99d0e61 0x24742464a4d8d3e 0x233c5044a4f91be)) (q (w 0xcd419e824094a3 0x2816502864694a7 0x8e415881d905a5 0x13402782f694ab) (w 0x296612a818494af 0x296e2e785d112b1 0x15ca52ec5f50ad9 0x9c41024a5f8a7a))))))) (q (q (q (q (q (q (w 0x298e020814a94c3 0xbdc17a8a5714c1 0xb5a530c129098a 0x299607c814d004e) (w 0x1cc246ec51d11b9 0x26742a347318ec2 0x6e62df81b90c92 0x6e2324c97d0a89)) (q (w 0x1bc4d541b9865e 0x17341d4857a92fb 0x1cce3a98732933b 0x1d4e0a58025028d) (w 0x744533c3510481 0x29ae0ac832094d3 0xb424dbc9b711bd 0x602012c025004e))) (q (q (w 0x161c3134a6d82b2 0x16442c3887e94df 0x29ce2c8862694e3 0x29d6448846f113d) (w 0x1c262a48a3f0e11 0x28fe46683011089 0x2372137c26f12ed 0x2376088851d136e)) (q (w 0x35407a8a490f71 0x26de021857692ef 0x291a53bc0fd0945 0x184c1694a4786ce) (w 0x184c16b4a798c02 0x11ec53b4a7b8c02 0x10c404b4a7d8c3a 0x199633280048863)))) (q (q (q (w 0x5cc0bb80831495 0x187c2bb4a4b8346 0xf9253fc53d0b26 0x16343134a8180b2) (w 0x2a161a8826e9507 0x1f62543c20105ed 0x27405c4a8991ba 0x2a3627d86469517)) (q (w 0x2a3e30d81d505ad 0xbda548c27505e5 0x2a4e15782db04e2 0xb6a54ac5390ad5) (w 0x1bfc16b4a978c42 0x2400381388dff 0x2a6e18b86169533 0x15b254ec02b0309))) (q (q (w 0x76254fc3af0a72 0x2a8616b84a3072a 0x2a8e02080470165 0x209a39dc7610e75) (w 0x3745244aa59506 0x8dc11d8340954f 0x2aae29e85709553 0x15ea527c46f149d)) (q (w 0xa42514aad8b9a 0xbc2558c14d155f 0x1b643454ab386ae 0x242e48582f88d17) (w 0x2ad641783011031 0x2ade18182fd108d 0x18c43284ab5956a 0x10044e586dc9573))))) (q (q (q (q (w 0x44442449cb871a 0x4444214abb8fb6 0xacc09c4abd8faa 0x147417c4abf855e) (w 0xac12a81d89583 0x239e01688e69587 0x1d6a520c0471481 0x16e431f475b808e)) (q (w 0x17662da85d88b73 0xf321e7c377079d 0xdec29f43cd86ee 0xf2e1bb83ca8a7f) (w 0xe9a243c379090d 0xdd447443a786ea 0xe8e1ba83a28c7f 0x172a1d2c3750749))) (q (q (w 0x133453e45cb8b66 0x23ae07a88ea91d3 0x170a2e2c5ab0b89 0x183426345c38b56) (w 0x6be0d781ec898f 0xe3a0f6c1b10559 0xdb41c642ad86da 0xe3e1b783b8871b)) (q (w 0xe2a1dbc36f076d 0x16b42e9438b86da 0x14ee2d7853a8773 0x25aa0e0c1ad0381) (w 0x1944c541318262 0x25ae30c89b08ba7 0x29da4c5c619142d 0x160454f49b18c3a)))) (q (q (q (w 0x1c163108704942f 0x296a519c4f71465 0x6b42ad4a5b8b5a 0x198e33180048ab7) (w 0x1232dc65b0009 0x19a401040058cc2 0x198635082348043 0x7b211ac6a30469)) (q (w 0x1b3418841ed8d5a 0xc4636783108cd3 0x1002350c6f10801 0x1bdc20046a38de6) (w 0x100637c84008d5b 0x1352366c71509a9 0x1c9c29d44d58e2e 0x1bc6395853a8d9f))) (q (q (w 0x17ea29dc7290a75 0x1d642fd46f38eae 0x17ee3ae85fa8def 0xc42334c7750cd1) (w 0x1dac36643118ed6 0x1bce3b586f28d9b 0x135237bc7610ded 0x1b6434444d58e46)) (q (w 0x19e636c86788d13 0x1a82330c7630cc1 0x1d9432d46a18ec6 0x8d63b282348cb7) (w 0x19f2351c7650d45 0x1d7c34a467d8ebe 0x1b263af86c88d2b 0x1b9236cc75f0db9)))))) (q (q (q (q (q (w 0x1d7c36746dd8ebe 0x1b7e3a686de8d9f 0x1a3a002c74d0009 0x1c64370468f8e32) (w 0x198e38c86628dc3 0x1a1a356c7190d59 0x1b5c34046878dae 0x1b4e36b86d28d03)) (q (w 0x1b2a348c6d70d21 0x21a400946cb8dae 0x102e20580128daf 0x4a1bcc3790025) (w 0x1f94009437586ea 0x1be643380128dcb 0x4a1b5c36b0025 0xdec009437786ee))) (q (q (w 0x1016202801286f7 0x4a208c4110025 0x217c00947159002 0x1c6642780128e2f) (w 0x4a391c8530025 0x21d4009472790e2 0x1cae42b80128e53 0x4a3a6c8370025)) (q (w 0x216c009475790c6 0x1d7640e80128eb3 0x4a3afc78b0025 0x4420a40138f52) (w 0x2e00584148023 0x1bc2007c00f0829 0x6cc29d44158366 0x1b3e0d986ce8a77)))) (q (q (q (w 0x189a378c70505e1 0x188c53047058b0a 0x6f42fb82c28ec3 0x16442c6887c8bef) (w 0x1bfc01381d88ec7 0x1cbc2fb476585ae 0x4443645f792f2 0x1dae466800b001e)) (q (w 0x1dd6092811b06e9 0x1e2e092811b10d9 0x7dc3d4c6210aed 0x1df436282e88fcb) (w 0x8ac12881dc9003 0x20760fc859d0ba6 0x20de1a582ff094d 0xb5a427c2ff0c51))) (q (q (w 0x1c52429c1cb0566 0x256242bc0eb01f6 0x15242d58249083a 0xec432e485b8a8e) (w 0x217e25784b308ee 0xabc431c1c905ad 0x22242c588be90cf 0x1f4c2c587ca90d3)) (q (w 0x21042c5883890e3 0x223c2c5887690eb 0x207c2c5882694c3 0x22f42c5888694ef) (w 0x49408d871494fb 0x49408d875c953f 0x2b1e0fb8572958b 0xac4564c02f05a5))))) (q (q (q (q (w 0x1b6c1c54a5594aa 0xb4456181849597 0x11cc23889be959b 0x2b3e47a88d6937f) (w 0x17d416881b50a91 0x2b46249848b01aa 0x280a569c9310e5e 0xb52336c66d0be6)) (q (w 0x902501c2b114aa 0xda252ac2950516 0x143431b4ad58686 0x30e06181548c6f) (w 0x34a0aac1e51529 0x1e5a56bc483025a 0x14c256cc8cd14aa 0xd5c17a4adb9246))) (q (q (w 0x2b7631182af026a 0x24c448488e50919 0x2b7e298871d0e36 0x2b862158295012d) (w 0x15b2571c42b012d 0x14843b54ae583ca 0x22405d4ae78a46 0x2bae0f182ea95d3)) (q (w 0x1ae044806b0175 0x2ca02fc05f1515 0xd5c1b44a8b811a 0x252e099894a95db) (w 0x6363be868b0319 0xe92368c6d10661 0x190a577c42b005a 0x148c2604af18b62)))) (q (q (q (w 0x2bd631a864695e7 0x18744894af78652 0x2be627f876a9227 0x4b6096813310d9) (w 0x2bee1b8836d0915 0x2bf635087410b89 0x2bf257fc6ad0e89 0x19843554afd8b56)) (q (w 0x1a8437d4b01850a 0xf0425f445f88be 0x1712581c61f0df7 0x16ac57845c58492) (w 0x2c1601e856c95e3 0x2c1e13382631529 0x2c12584c33b0f75 0x14e42a24b058076))) (q (q (w 0x16c42d6864e9617 0x2c3630e88968b63 0x2c12587c3c10ae1 0x11a41fb4b118a72) (w 0x16fc12386449627 0x2c5e22a83e2962b 0x2c5258cc03306e9 0x84a4e6c5bf139a)) (q (w 0x132c4a04b15803a 0x188c16d4b1b88f6 0x2c7e14f8788963b 0x1e6a590c74b0771) (w 0x18e43284b23853e 0x128c2138504964b 0x28c23180b6964f 0x17541e384509653)))))))) (q (q (q (q (q (q (q (w 0x114629180a308c6 0x170a595c01106ed 0xee23a2c6ad0e8a 0x7f42b94b2d8ea2) (w 0x3c3954b2f8bae 0x2cc645180110016 0x6124dcc9b907c9 0x1bfc5504b33884e)) (q (w 0x244c30e82b301e2 0x2cd6238848a9543 0x4b60968ae70981 0x187419d810312e1) (w 0x55421d856c966f 0x2ce60f285390b06 0x2c0e265847b1605 0xfea59dc3490d4d))) (q (q (w 0x1daa59ec5990782 0x280a59fc46108ca 0x109c1d24a03862e 0x3c45a0c4a10946) (w 0x150c3214b438012 0x24c447b8b458916 0x2b6e56d82f8968f 0x145c5a4c63113e1)) (q (w 0x1cfe362873e9697 0x2d3628a850d0d59 0x90232fc65f0d31 0x21225a7c297051a) (w 0x26e42964b5189e2 0xeec1e18b2a9373 0xe4e1c983fc9657 0xfe25a9c15b02f9)))) (q (q (q (w 0x80a5aac975074e 0x2d5e2bb857104ea 0x123229fc5b70a7d 0xb525acc5311266) (w 0x4dc2604ac99592 0x120c1bc4b5b8786 0x14c4491864e96bb 0x2d86318864e96bf)) (q (w 0x2d8e14780a1016d 0xe061c085bd0a89 0xbaa2a2cafb10a1 0x8c05b4b6583d6) (w 0x7bc1794b678172 0x2dae2dd864a96d3 0x140a5b6c31b0b71 0x1f02281c507080e))) (q (q (w 0x15fc31445078a26 0x19843a085c296df 0x1e8427b881496e3 0x2dce2fe860d11d6) (w 0x2dc05c8023012d 0x66413b80a896eb 0x18c38a4b778336 0x51c0a580e916f3)) (q (w 0x52c0738b7896f7 0x2de64be8a9f028e 0x2df603780f90299 0x10438a4b7b96f6) (w 0x1314021885696ff 0x4a423d81470296 0x18845434b818c46 0x2e0e275890e950f))))) (q (q (q (q (w 0x1ff25c2c129028d 0x204a5c3c81305fe 0x10c1e64b898c4e 0xbc415b8b7e9717) (w 0x2dfe094875305ea 0x262a4dbc041136d 0xbfc4094b8d804e 0x2e461d789ba971f)) (q (w 0x6a422e8a21101a 0x200c17b87850c42 0x14c031804100b6 0x2e0454f88070296) (w 0x3dc3d0885701f6 0x203455686549727 0x26ec38d83af1212 0x117440b85110a6a))) (q (q (w 0xbc43c283430352 0x10402d80431006 0x1834309805300c6 0x2a7c5c988070296) (w 0x20245c787fd1702 0x3dc3d0885701f6 0x26da5c9c57d155b 0x2034405853d0c42)) (q (w 0x2ab440985850b16 0x2a7c0a580631006 0x215c5c98b8f0ffa 0x23fc405485781f6) (w 0x128c37a8619102a 0xeac2f8846d08ea 0x23b4259885f095e 0x69c275852f0e36)))) (q (q (q (w 0x1e1424f851308ba 0x19c01487c11006 0x484403801500de 0xbfc3fe8b81153e) (w 0x202440787ff0fbe 0x215c0a38109029a 0x23e429948579026 0x14c449084ae8a67)) (q (w 0x23fe09484c291f3 0x28ce28b86311465 0x243627b832d1219 0x2a9c19685f113e1) (w 0x13c4298871d1262 0x4a45bf814a955b 0xf4c3134b7f8c46 0x201c23784ad0916))) (q (q (w 0x1e845bc880316fe 0x1c6c49888ed155a 0x2ab627885310e3a 0x2ab2283c507100d) (w 0x20245bf88151442 0x532556c857100a 0x1e843c280f300ce 0x4843e081a5034e)) (q (w 0x2840cb4b79953e 0x1f043c2820516ff 0xbd40d281a90c42 0x39c06380c90f42) (w 0x1d4c17880410e2a 0x2ab45bc814b028e 0x11bc47c4aad9012 0x204a5c0c8071442)))))) (q (q (q (q (q (w 0xafc56f4aad955a 0x2e4e31884f113e2 0x1e1402d80e70e29 0x69c0a581470ea6) (w 0x28cc5c987a116f2 0x145c1a18857100a 0x205c40483570f82 0x131242bc815155a)) (q (w 0x194a556c129130e 0x23b448484af05c2 0x191c15f848c9727 0x18c45c987670dfa) (w 0xde25cac46f09e2 0x215c5c34b9780c6 0x238430d81d890af 0x1c5415980cd11d6))) (q (q (w 0x51c01f802505a2 0x2e1e07a89910676 0x1f04237851311f1 0x4a40908b79100e) (w 0x2e1c3fd4b798212 0x11141e64b9990ae 0x2e7603387149737 0x51c0a68119023e)) (q (w 0x2e8608f814a973f 0x3a438a4ba380b6 0x1e145d18b9f01f2 0x2e7e0d281a90f82) (w 0x237a5d1c1270295 0x1f044038ba58a26 0x42408c811d174f 0x154c1918b6a9753)))) (q (q (q (w 0x2a3c0ea861305a2 0x49c5d34b6b8c36 0x20325d3c109023e 0x51a5d5c8030b0a) (w 0x1d4c38a4bad81d2 0x3e45b54baf975a 0x46408e850696d7 0xc8c4f488148a0f)) (q (w 0x161430f880c93d3 0x2dec0218803098a 0x11b423788070296 0x1c74498848d0c4e) (w 0x2ebc0a380d5141a 0x52a5bdc4f3173e 0x142451084c10086 0x20525bdcbaf16f6))) (q (q (w 0x283438d890911ea 0x2e0409187c10a2e 0x2dec0848b790ffa 0x2e7c40284f3102e) (w 0x215c3fd8b990f42 0x7625bcc8131012 0x5222a7c0330a9e 0xfc38a4b7b824e)) (q (w 0x11fc0a38a65029a 0x2e0630e80fd0c2a 0x1bfc30b854d03b1 0x1c14406454d85ae) (w 0x13402585771733 0x51c01f814c975f 0x153415987151763 0x141426d861d01fa))))) (q (q (q (q (w 0x246c5c389b1084e 0x215c3fd8b791702 0x1534014814c8a9b 0x2de407e8b811362) (w 0x23e22a6c8570ff6 0x201c5c0c9f10be2 0xfc38a811d0a0e 0x51c0a68b9f0212)) (q (w 0xcc1918b870f42 0x246c16a82d709d6 0x1534305860d1362 0x2de430e80fd1012) (w 0x141e40a88570ff6 0x20222a6c123028d 0x141c42bc4cf1442 0x2e1e3188b4696f3))) (q (q (w 0x1c2c40b8627102a 0x2e7e405846f095e 0x186c0ea8a7b0aad 0xdf4313857d173e) (w 0x12bc38589310916 0x50c0848b7908de 0x201c40984d1100a 0x2de60378507099e)) (q (w 0x2de45cfc4f11029 0x141c26888051012 0x13445cf880496f3 0xfda5d9c8090a0e) (w 0x14b42be837d08a6 0x24c438d86270916 0x1f0438588ed0a26 0x50c08f804d174e)))) (q (q (q (w 0x205a5d3c46f00c6 0x12bc38588f713d2 0x1b6c1c64bb588de 0x36c20e838d8cae) (w 0x23dc335848d0c96 0x6a4298871d1262 0x44c0a180750f0a 0x1ffc3ef8bb50212)) (q (w 0x2054191846f07a2 0x192e4f6864a8db7 0x23ac3d08a210db5 0x2f42a0861b05aa) (w 0x201c5d387150566 0x13444028813099e 0x15fc31346db9012 0xfc41f68b5693db))) (q (q (w 0x1c2c5c38816976b 0x2ed40a18ba90c4e 0x180440a89ed101a 0x1b6c405846f0bfa) (w 0x2e9c5bc87150ffa 0x201440988071766 0x202428384cf09a2 0x2ea637f81d8970f)) (q (w 0x1b6c5c38bb585ae 0x2e9c38a82b30ffa 0x204c26788071766 0x202428384d1100a) (w 0x28dc3d046db96f2 0x20544b888eb0646 0x189c5a38776946f 0xb6c405834305f2))))))) (q (q (q (q (q (q (w 0x1e1451b85fd0c36 0x205c51080750c62 0x1b6c08d8143102a 0x11bc5d387150566) (w 0x133c40384d1100a 0x2de440485071026 0x2b8405a46db9766 0x1f041fb809d0172)) (q (w 0x6a40d284530f0a 0x12b4298852d0752 0x1c745108a378f42 0x15f437e893111da) (w 0x1c542798627091a 0x3e407a80e90f42 0x202436d80d50282 0x201c268880508de))) (q (q (w 0x1b6e2838813099e 0x2b8613986210409 0xd5c178819705ea 0x3243d081a50f82) (w 0x2d1e38a80e7018e 0x294c0ac8b4f06d1 0xbc402381fb032e 0x2e25bcc81106ae)) (q (w 0x23405d4b87853e 0xbc41a8824114aa 0x1e145c38047013e 0x28dc5bc87c1034e) (w 0x114c1fb8031168e 0x12b4298852d0752 0x1bf449888ed0e3a 0x504313848d0afa)))) (q (q (q (w 0x11bc40880d5027a 0x133c40384d1100a 0x10ec1db409f9026 0x242432d86550dc6) (w 0x2b7c01e871b01be 0x69c4f988f90a62 0xd0c1ab87c1102e 0x1f7c2ae862105ea)) (q (w 0x202a09ec46f0ffe 0x17f4304855713da 0x8dc1aa81d705ea 0x203438a82b7040a) (w 0x19542b08626946f 0x14c449d871b1212 0xd5c40b87c1034e 0x203451b82f10686))) (q (q (w 0xfbc03a8785027a 0x50c05e82b707e2 0x11bc1e88a9f0e2a 0x201c04f8ba70ff6) (w 0x13444028813099e 0xa2c22480aa827b 0x114c05a80bb07ee 0x122c296808906fa)) (q (w 0x24c438d87a10f0a 0x23b406e857d034e 0x23e431387c10e16 0x42409084af149e) (w 0x2e9c09e806f0286 0x1344402846f013e 0x1fec40984cf100e 0x2e7c3fe880910ae))))) (q (q (q (q (w 0x204c36d87fb05fe 0x141c40484d1100a 0x2d631c8652813f 0x25ca09ec61d05a9) (w 0xd8c48687fb12a2 0x17b236dc4890686 0x193c37885cd04b6 0x1f04484880d0242)) (q (w 0x6943b3857d0b0a 0xc8c4f886470c4e 0x204427b86db06d2 0x114c40a88170c62) (w 0x1b6e22e8785053e 0x215e09f8ae9153d 0xbd40fd82b70e29 0x20441b48a5305e2))) (q (q (w 0x186429e8a2292e7 0x57c405880d16da 0xadc069858b0b0a 0x16c38a862708fe) (w 0x215c0a1806712e6 0xa7c36d87a101ee 0x204c229845d0f0a 0x154c2758a588db7)) (q (w 0x186429e85c90a5a 0x1dec405880d0e42 0x9042be858b0b0a 0xd441b1862705f2) (w 0x2054408834306aa 0xcf41b44973902e 0x2c843274a23852e 0xd34476890910be)))) (q (q (q (w 0x287c4c7871b0756 0x1a4c179498f8a6a 0x294c2f385e104e6 0x2241b488570166) (w 0x263c0d38785053e 0x2a7c09080150f82 0x15743788109027e 0x18c43ff87df1022)) (q (w 0x2e645118815102e 0x204c36d80f712e6 0x1fec4a8897090af 0x202c191832d0c32) (w 0x189c47b858b0c8e 0x1e8427b852d0e3a 0x205c31886db10ae 0x12244098807102a))) (q (q (w 0x141c04f880309a6 0x297446d46db9012 0x1b6c3108b9890af 0x1b6e04f88031026) (w 0xf6c2e18b3515fd 0x190c296841908aa 0x90c49888f70e42 0x9042c587770ef6)) (q (w 0xd541a8862705f2 0x25ce31884f10686 0x172438a81d30aa5 0x202c40686f10402) (w 0x20442be858b0b0a 0x184c15b862705e2 0x25cc0e9c2f50c0a 0x203c3ff8811102a)))))) (q (q (q (q (q (w 0x133440281290c46 0x200c36d88171026 0x1b6e4048507013e 0x188c094835703a5) (w 0x204c28b8a210f82 0x200c40486db102e 0x12d42b841d3813e 0x66c5a785e3063a)) (q (w 0x154a25ac61f06d2 0x245436dc5c903a2 0x203430d853d096a 0x15f42c585851016) (w 0x142440186271022 0x204c28b87c10246 0x203430f8a5e896b 0x1614139827b1016))) (q (q (w 0x189c0cf857d0b16 0x12d419c8a09122a 0x204c09182ff0ff6 0x205c51085170f82) (w 0x141c40488110a12 0x74c3fe809f1006 0x28425c819e896b 0x1f043c28571122a)) (q (w 0x6a430f853d0bae 0x27c4405880d034a 0x2044409858b0b0a 0x12e6318857d09ee) (w 0x10fc0048097016d 0x138c29281690806 0x2454050819f032e 0x28c43e049738516)))) (q (q (q (w 0x12e451c878512e6 0x141c40888170c62 0x13dc25a809f1006 0x2e225cc8090f42) (w 0x1e1429680a108a6 0x6a414687210f82 0x27a44f8876f034a 0x205c25c8631027e)) (q (w 0xce419184b50a0e 0x13dc19988111412 0x202419d87a1102a 0x2e3c3fd44b99712) (w 0x74c3fe84b912e7 0x263e47688de8973 0x1d442e183ff0771 0x162c2c286a90e8e))) (q (q (w 0x189c12683450692 0x242432382f90c9e 0x23ec38e871b11ee 0xcc21ffc6310a5a) (w 0x1b4c18487c1034a 0x175c3a38241122a 0x154c2f685c303a2 0x186c29e85bb049a)) (q (w 0x203432186470a62 0x161447b87211016 0x1ddc3bd857d0b16 0xda41a182f90c4e) (w 0x117422c8785053e 0x204440983ff08a6 0xaec404880f0fbe 0x200c40b88150c62))))) (q (q (q (q (w 0x74c3fe84b5013e 0x2ebc0a143098972 0x1c542a788e700b6 0x184c30a82b3094a) (w 0xb4412a802b05aa 0x20144a881850c3a 0x13dc27887a11026 0x20545b984eb0576)) (q (w 0x27c40483091006 0x74c3fe89730972 0x74e29e8552813f 0xc2607980670285) (w 0x1312198c2791521 0xebc25943ff88f6 0x12e60258204896b 0x12722a7c9d90a61))) (q (q (w 0x29541b446d388f6 0x203e54289e28e2b 0x124a4a8c6e707c5 0x1b44d549738706) (w 0x27a62788afa93b3 0xb4416a82b31631 0x40c19d84a51443 0x288e063836a8207)) (q (w 0x288a51bc27b033d 0x3e41b54a2381f6 0x29664b6881a9473 0x218442a84cf0df5) (w 0x162c2bf8a13109a 0x1bf4476862710e6 0x186c428885d13d2 0xdbc4b6881b0c3a)))) (q (q (q (w 0x162c31346fb8bfa 0x9040b2836a94bb 0x8bc27481f30392 0x213443080791336) (w 0x189c2be858b0afe 0x18ac180809f0536 0x25b440d886510ba 0xdac063885282cb)) (q (w 0x1dbc313857d16d6 0x18ac4c18301013e 0x23e2542c9e909e2 0x444548c513034a) (w 0xdac0b187c7153f 0x1e9c1d0885509ee 0x246c08184a5099a 0x59454288511446))) (q (q (w 0x137443786fb06e2 0x25b440d84e509c6 0x40e41a886b10b2 0x24420b2c58b1099) (w 0x21a272c37106de 0xef42b840878cee 0x1bee0e582d08cef 0x15ca488c61f161d)) (q (w 0x247457d4217842e 0x37416244e589ca 0x247630d88529237 0x288e18a833b02d1) (w 0x2d5a542c61f0989 0x2bee30f83c10a7a 0x52257fc25703ad 0x13cc2a24b3580f2))))))))) (q (q (q (q (q (q (q (q (w 0x250630f89408a8b 0x28e25a3c0d5124d 0x214c5114a39818e 0x5925b5c6fb0c36) (w 0x3340a1862700f2 0x2dac42e8a2302cb 0x7240b2836a9447 0x2dac42e8a2305a2)) (q (w 0x27c17f881b1472 0x40c41a862b0602 0x5961ca84a28207 0x1312511c6730e69) (w 0x12c251cc4c3088a 0x50a5b5c37106de 0x109c2514b6d80e6 0x2c9c2504b738942))) (q (q (w 0x2de6036814c964f 0x1322081c10310d5 0x1840a541338266 0x2e261ca8550970f) (w 0x8b25c7c0631741 0x18640b24b9980c2 0x2e7e031814a82cb 0x24541b44ba1899e)) (q (w 0x21842bf885c974f 0x8b411781f90396 0x1ffc40d80610536 0x189c18082ff0afa) (w 0x21ac0818baf8c56 0x2e1c2834103906a 0x141e08f862b0602 0x18b25c3c0fd0285)))) (q (q (q (w 0x2ede4268bb38b22 0x28d25dcc0610285 0x114c2964a3589a2 0x2ef615182c49777) (w 0x127a5d9c3011765 0x34a5dfc0fd072a 0x47407482b30906 0x2f0e180862c9783)) (q (w 0x1ffc5e2c3010c55 0x2f262be8626978f 0x5125e5c47f02c9 0x120c4a04bcd80a6) (w 0x2f4607a8146979f 0x2ea5e9c10905d1 0xfca5eac467011e 0xeec230859f072a))) (q (q (w 0x2f66315886a97af 0x7c45edcbc90459 0x49c08e836a97bb 0x2f8623f866697bf) (w 0x2f8e030806d06d5 0x20d417f8b871035 0x2f8a5f2c10910d6 0x40c0848be517c2)) (q (w 0x206c07e83010ffe 0x2f86435883505fe 0x1c6c0d285130a61 0x4643d388ed0f8e) (w 0x215433388eb16d6 0x40c5e0847f0566 0x2f9630e80fd10b2 0x8b45b5857d0e11))))) (q (q (q (q (w 0x217414381f110aa 0x72c5048bdf06d6 0xb5c16a81b50392 0x2f8c1b9836d10ca) (w 0x1bcc31888728e13 0xdcc1b88b6b0e16 0x13340a64b6b8542 0x21bc3848b6b10aa)) (q (w 0x2f945f1861d01fa 0x13ac17f881b17c2 0x21ac5ec83010ffe 0x2f945f18143106a) (w 0x1ffc40d80fd17c2 0x21ac5ec830105fe 0xdaa384c4eb106a 0x2ac14e4b6b975e))) (q (q (w 0x11a40f9891517bf 0x21845d7899b06d2 0x103414f8073109a 0x140404a858b0afe) (w 0x1bec217825510ba 0x3fc07a817d05a2 0x1ffc40d85030676 0x18ac313830105fe)) (q (w 0x21ac08188650e12 0x3d40c04709906a 0x21442728854975f 0x245426884cf0f8e) (w 0xa6c03c8369029a 0x70c42e858b109a 0x20d443282d10df6 0x3e45b544e590d6)))) (q (q (q (w 0x1f1e435883501d2 0x2ebc3d384f709ca 0x21bc38488590206 0x8bc4298be28207) (w 0x266a272c1cb0c36 0x2134430807903e6 0x139442e858b0afe 0x40c50482870f8e)) (q (w 0x40e2be886b10ca 0x2f1a272c4d1177d 0x40e41a886b0206 0x40c384c62710d5) (w 0x1f1e14f80ba8207 0x21ac41a810314b1 0x15162a288508207 0x20d607e84cd12cd))) (q (q (w 0x52a369c3950da5 0x296608189678252 0xadc24189410ec1 0x296403c806306d6) (w 0x130a3b0c1030252 0x1bc0a54b6b8902 0x1d8608181290ec2 0xbdc17882b504dd)) (q (w 0x1ffc0fb822b045a 0x21942c2859110c2 0x71c3ff4baf8206 0x172431385550b22) (w 0x21941aa83510482 0x9c1b54bbf8206 0x184c15b80410aae 0x2efc17a82f10c0a)))))) (q (q (q (q (q (w 0x2efe08186230252 0x2f8c5e3c2b705ed 0x164443087ff03ee 0x29625f0c1030b0a) (w 0x21ac3b0884d177e 0x155c57f85508ec3 0x21ca52cc6030c22 0x10b42824aff8a22)) (q (w 0x184423e849f0aa2 0xabc47589b101fa 0x1c2c49885450c36 0x23ac57f87a7095a) (w 0xdc41b782af0c36 0x21643b088550206 0x1d8457f88548a8b 0x27a64f4886e8f4f))) (q (q (w 0x1e9c256870b1262 0x1d8442a885906de 0x18445c6476186e2 0xfc08d84a306d6) (w 0x4ee30c81030276 0x1ffc0318303176d 0x3ac07d8be306d6 0x151440d813b028e)) (q (w 0xdaa09dc76110a2 0x52c07580fb024a 0x1d84428813b029a 0x1884430413b8206) (w 0x1d860fb822a8a8b 0x16143ff8861039a 0x2f2a3d3c1030b22 0x4945cf4aff81d6)))) (q (q (q (w 0x2f2409d886a971b 0xc0c314413b90d6 0x21644f488508c53 0x4fc3d3884d09a2) (w 0xdc4258870b1262 0x4241b7812910aa 0x40c092811b06d6 0x21ac4f4cbc90c4e)) (q (w 0xbe44374b9f8276 0x273c28889df0ef6 0x189a5dbc37106de 0x133c4268bbf175e) (w 0x4ec5db8855177f 0x21cc0818621173e 0x3540a14bb790d6 0x2eba247c931091e))) (q (q (w 0x2edc42c4baf97c2 0x2e7c43286f10686 0x15442ab82570206 0x2efc09d4bb78a7a) (w 0x21ac0818621173e 0x215418f8858977f 0x21bc428881b177e 0xdbc5db86190c36)) (q (w 0x21be2c988730aba 0x21ca5dbc62305f5 0x2efe1b8836f139e 0x1e45df848f0e15) (w 0x214431385870ffe 0x133c268885910aa 0xdb41b88705109a 0x21bc4308b9f0276))))) (q (q (q (q (w 0x1e44cd413b90d6 0x21343ff81f7091f 0x2184313858b0b1a 0x21be43589ed0206) (w 0x4ee09d8b9f90ba 0xbda5dfc0790295 0x187416b4bcb83ee 0x10c5564be181fa)) (q (w 0x14a2556c6230082 0x2ab40a54be5880e 0xa4018814c97cf 0x1c36311870c97d3) (w 0x15f42c28545175d 0x213443587090206 0x21bc42e83950a8b 0x297442e47098276))) (q (q (w 0x1dd41cb884d0742 0x21ac09d81030e12 0xad413c82408e13 0x7dc0e382f705e2) (w 0xb6a42ec10310ca 0xc0c40d85d714d2 0x40c31088650c56 0x14445a3486f90d6)) (q (w 0xf041f588550292 0xdb41b7854507d2 0x21cc38488510276 0x14f4310886f0ae2) (w 0x216409d81030eea 0x278c5498a0887d3 0x2f64181881b0c36 0x1884435886507d2)))) (q (q (q (w 0xfa609d81030eea 0x217415b8be30455 0x1ffc0fb857305ee 0x188409d877507d2) (w 0x15121f4c53d0206 0xfae09d83e90732 0xc41f589e90299 0x21ac09d83e90052)) (q (w 0xabc30d82d687d3 0x1c141f7884c87d7 0x21ac09d81470286 0x29bc43543ef81aa) (w 0x189c3d3884c90bb 0x46c3ba8be30732 0x21743ff813b0206 0x4ee43583e910c2))) (q (q (w 0x186c0e580e905ad 0x14441f789268eeb 0x21441b6836f10e6 0xfa4430813b0e12) (w 0x2154267814a87df 0x4ec2a2807907de 0xfa4430885d0ffe 0xfa62d0813b90b2)) (q (w 0x1ffc42e859310c1 0x4ee5cf813b07d2 0xfaa0afc15f01a5 0x241417543e98396) (w 0x3a407c872287df 0x130c1e48b5c8a8b 0xb4a384c61f0982 0x253a3d3c1cb0562))))))) (q (q (q (q (q (q (w 0xa2411647ff850e 0x1884179428983e6 0x279c0d289ee90a3 0x82c1f0485589e6) (w 0x2c6a105ca17075e 0xd244ac48598c3e 0x18c447e485d868a 0x9b4115486189e2)) (q (w 0x14f43f2486f845e 0x13c43188b5e90e7 0x27a6278866a929f 0x3c623f80f10ccd) (w 0xbc40228121014d 0x186436940458eb6 0x18c419689a0814f 0x26863548b2c8da7))) (q (q (w 0x5324f7c32b0c8d 0x69c29a4a6989a2 0x1134264453588ba 0x134a58dc0a9078e) (w 0x2d1e0a1814700ea 0x702439c59710e5 0x198c34a811315d6 0xeda0e0c6a70d4a)) (q (w 0x39c37243b7886a 0x1b9221ac1470ea6 0x1a56030806d10a6 0x15fc3ef83e90fdd) (w 0x1cf425948538b0e 0x2a3a39ec3af142e 0x46c3728aeb81f2 0x2da25cfc2af024a)))) (q (q (q (w 0x145c3294b6986aa 0x2f6628b8530975f 0x1fd25f1c1290989 0x2fb62be8beb8c4e) (w 0x2fbe30e810510c5 0x1b924adc13712b5 0x203a5f8c1250236 0xbc4116822b059e)) (q (w 0x3e437281f500c2 0x17f45f687f301d2 0x214e4298626901f 0x18843f887f5101e) (w 0x2fc407c8862901f 0x203e15785fd101e 0xb4411581ef1411 0x2fc407c81c900da))) (q (q (w 0xb42431cbed0fe6 0x218c54987f31412 0x180c0694bed901e 0x2fb40e18a6697e7) (w 0x218c16d8a930fe6 0x3e43724a67901e 0x7d45338bed81d2 0xabc407886305ee)) (q (w 0x188442987f0901f 0x134448948538fea 0x2e7c54187ee90c7 0x1fd440787df1526) (w 0x7f452f485390a6 0x7f41aa82f294bf 0x2fc41784a678c42 0x2fd642980f906aa))))) (q (q (q (q (w 0x214c5fa81fb17d9 0x1b7636e874a90a7 0x25c417b820117d9 0x188430d8b9f1412) (w 0x161c2c687f10fde 0x1f7c3fa82af0fe6 0x1fd43138853101e 0x203e0d28ade8e97)) (q (w 0x145c407485389e6 0x25164a284ae901f 0x1f9c3f88afb0fdd 0x1f7c2c885870b1a) (w 0x2ecc3f14afb8afa 0x144439e4b9f8e96 0x11ec26581648e7b 0x90415882d497eb))) (q (q (w 0x174c14484e917da 0x166c14d87f300f2 0x2fe631587f497ef 0x89a587c53d161d) (w 0x2e4c38d4bfb8386 0x2ffe35f865097fb 0x15aa600c4290745 0x1444327456b8e6e)) (q (w 0x13c44834c038c62 0x8ac0f98a08920f 0x165c37d81cb0d2a 0x1fcc52e87ef0c36) (w 0x2fb41e087e70fea 0x2bec5e14c058792 0x1f8c1e48c050fbe 0x1f8a57dc7f50e96)))) (q (q (q (w 0x1fd2602c74b1786 0x171c1d14b9f973e 0x1a52603c5530aae 0x8bc0fc869597da) (w 0xa6c53f861b0396 0x2fac2be858b0fde 0x2bec3fa8b9f0fbe 0x4745be86e494ff)) (q (w 0x1f9c2678941024e 0x112c0074a7f94fe 0x49c03184c112ea 0x9d450482d517da) (w 0x187c3f985710aee 0x120430886150c06 0x16641e084cf14fe 0xb5c0fc8bec8897))) (q (q (w 0x1f7c14d81cb044e 0x1fbc5f5857d0b22 0x185422587e714ba 0x112e3fa8a7f0c06) (w 0x172450487a70481 0x72c113855303e6 0x1f7c14d861b0a7a 0x15f42c585910fde)) (q (w 0x28d253fc7f50fe6 0xa245044afb81fa 0x166c3f9807917ee 0x2a8623f8aa0973f) (w 0x29fe3fa8a7f0c4d 0x1fe446e8ba70f7d 0xa2430e8a090fd2 0x1fdc3f98b9f0536)))))) (q (q (q (q (q (w 0x1e4274844b0fd6 0x1f7c53f87e70b3a 0x1d2c3f18bf90602 0xccc3d3444b8fea) (w 0x18434a474b8c36 0x1ffc2d0822f0c36 0x1a563f981cb0e96 0x1a543ef85871809)) (q (w 0x1a563fa844b0fe2 0x1fc434a89ed0fdd 0x1e7a225c7f50896 0x35407b82c9065a) (w 0x112c3f081ad0362 0x1f7c17e87e28d2b 0x25f40a38a3517e2 0x1e9e268844b0fc2))) (q (q (w 0x15242a385bd0715 0x29fe0d981ad0002 0x1f7a5cfc58d0fe9 0x1b7c53f8b9f146a) (w 0x1e9c16380e30cfe 0x40d8832d0f3e 0x112c3f081ad0006 0x1fa44bc86950e5e)) (q (w 0xbfc3f146df8fce 0x127c1cb8bf10fea 0x269c268844b0fc2 0x1a5447b80790292) (w 0x112c3f082c309a2 0x29fe0d88979035a 0x29fc3ef83030fe9 0x5943f786df0586)))) (q (q (q (w 0x6b40d887e709a2 0x25e434a844b0fc2 0x162c2e146df8fd2 0x38c33f87430c4e) (w 0x191c20f87ed09ee 0x416487f50c8a 0x25e411881ad0006 0x1bcc23686df11ee)) (q (w 0x6c40d9844b0fc2 0x15cc22383ca8003 0x188429e829b1732 0x16143f8887303ee) (w 0x2ee2001c3d10afa 0xadc3724231824a 0x8c40a182f700da 0x8b220fc62103ee))) (q (q (w 0x7dc33fc29b0b36 0x2fc403687050fe2 0x1f7c38287f1083e 0x6b449c83030fc6) (w 0x25e434a844b0fc2 0x1fa400082bf0fea 0x1f84379846d0dbe 0x2fe40d881b30896)) (q (w 0x431887f88003 0x1fe456087be8003 0x77220fc34306ae 0x8b4113800300da) (w 0xcf43d381ef0fce 0x15f43f980f714a6 0xbfc3f183030fbe 0x1e0a001c44b0fc2))))) (q (q (q (q (w 0x6a4090869516da 0x1dc44f887bf0ce6 0x1e7c36984f71466 0xc8c3f685110006) (w 0x1f8c254863106d2 0xc0c3ef829b05fe 0x107c3fc844b0fc2 0x1f8431582ff0fc6)) (q (w 0x43bb87e90896 0x1fd2000c7f50c4e 0xe22587e112da 0x7bc529829b06d1) (w 0x14743df46958fe6 0xbc4084812111be 0x107c553879f0d2a 0x1d5438587770dfa))) (q (q (w 0x6c43fc86310de6 0x1f7c000846f0366 0x1f8c22587e10606 0x28ba000c62b0006) (w 0x6c419680dd09f6 0xe22587e1035a 0x134a000c0010fe9 0x6b60a3814300f2)) (q (w 0x28ea0d8c3030c55 0x188452f41b381aa 0x600087f6883f 0x250234ac11d179d) (w 0x186457746df899e 0x1d0e2508185093e 0x89c15b80270dc9 0xf2425e82f7045a)))) (q (q (q (w 0x1fac30f887303ee 0x173438044bd8002 0x1fbc25e87f08e03 0xa6c52e857d0b0a) (w 0x1f8c26787e717d6 0x2fe418182ff0fbe 0x43f5844b0fc2 0xc3f444bd8fea)) (q (w 0x10d4372879f01d6 0x51c3a9814b155a 0x43f58129097a 0x25b43f140018fee) (w 0x112c3f087f50002 0xe1b9853a8003 0x105221ac3730d9d 0x3f42a2441586e6))) (q (q (w 0x29e26580a68897 0x20d225ec4d115fd 0x133c34a453b8c3a 0x1a56311895a8a8b) (w 0x2f5a144c59b0511 0x18745a146cf8996 0x1e0e003881c8dcb 0x2c6a3cfc5111729)) (q (w 0x9144e647a78c3e 0x149c206852a848b 0x15d430485788a4f 0x15d615987748a57) (w 0x1b920aac58302a9 0x1943c1457988fe 0x161c2c688b68dcb 0x1e0e29c89d68eeb)))))))) (q (q (q (q (q (q (q (w 0x27023dfca711755 0x99418580bf160a 0xbac10782c70586 0x1b1434f867313aa) (w 0x99600081e50546 0x99410782470585 0x794151869f0ce6 0x9ac32f820e848f)) (q (w 0x5540f28583160e 0x2c1405f866284cb 0xb1c2a482eb003e 0x1a644bc872f11e6) (w 0xb7408182a30d36 0x7942c181bd0a72 0x5c163465f8002 0x40c1518673048e))) (q (q (w 0x11cc2fd424785ba 0x1714331838b0c66 0x216c00d83d5083a 0x91c39a85490a8e) (w 0x197c109820f0072 0x1a9c33086e10e82 0x15b459c82dd0206 0x99429c81e50b06)) (q (w 0x5542d681bd0546 0x11e42fd42658002 0x26fc2fd44798c76 0x2bf436c86350716) (w 0xe2e000841d0dea 0x17ec32b84711595 0x9941c5863b08f2 0x151c1ea841d0492)))) (q (q (q (w 0x40c12387350a92 0x5542d68b3905ba 0x15b41098039041e 0x429c81e50b06) (w 0x1a9452d843482ab 0x193c126826b0616 0x1dec578864305f2 0x277c47b86f30d9a)) (q (w 0x43406088df0e16 0x11bc16e81030556 0xc2c35240c18002 0xbe4327824d04d6) (w 0x23dc3bd8af10c86 0x44c258870b13be 0x19ec33e86570762 0x83e00082dd0206))) (q (q (w 0xbe4126830b1675 0x23dc3bd8af10c86 0x91e000870b13be 0x16c4321824d0d49) (w 0x1bcc3aa87770ece 0x4171830b0692 0x3840b784d48557 0x1bcc57882bd0802)) (q (w 0x194c3bb877b11ee 0xeac1d784150556 0x198c3328247095a 0xb7408181130cba) (w 0x2dc20b7c001041e 0xbe4126830b0692 0x23dc3bd8af10c86 0x5bc46f870b13be))))) (q (q (q (q (w 0xe141c1846f0182 0x1d52060c00106fe 0x4341718665082a 0x12bc17c83b1075e) (w 0x40c4768909095a 0x12320b7c00105ba 0x1d9c37e86470182 0x11bc1c1838502de)) (q (w 0xd2412689a08183 0x191c1d583af0616 0xbe432785b10c86 0x23b4484876f095a) (w 0x30424586fd1306 0xb1a060c00108de 0x2744245416f837e 0x83e000838c837f))) (q (q (w 0x1522123c53f0c2d 0x1cdc37687330416 0x11bc4fa86fd0e06 0x23b41f7420b8a72) (w 0x288c2a442ab91e6 0x27e452442e3858e 0xe2e2f985f90c8e 0x9c3b2806106f1)) (q (w 0xebc2b4438d8c2a 0x8aa1f7c53907ab 0x205a20ac06103ea 0x1845ee44358b1a) (w 0x7240e187290482 0x11e615882b311a6 0x1ca40308bc9045d 0xacc23c82d101f2)))) (q (q (q (w 0x1004277848a88f3 0x83e0008665041e 0x24c427c86bb0915 0x19ec07044b191ee) (w 0x2eb2070c0010cae 0x2ea45f044ef823a 0x22c227cc0fd0c3a 0x8bc2be85b18c4e)) (q (w 0xac403688af0ffe 0x2de22e2cbef0392 0x13dc5a545fb81fa 0x221c3d588890f96) (w 0x27c428888a48c77 0x1ed232bc6310c4e 0x197e3d587af0e7a 0x231a32bc4f70cad))) (q (q (w 0x19f646a88870e0a 0x22da32bc6570cbd 0x1aee43e88bb0e0a 0x195c0d486270f2d) (w 0x195e33e86bb0cbe 0x2d8c32b862711ad 0x77c2cd85e7040e 0xd9c112822f0afa)) (q (w 0xcec19181c9000e 0x233232bca990212 0xd8448a822f1792 0x1ffc13a82248cbf) (w 0x195a13ac5b51412 0x7241688bef055e 0x2824139819c8caf 0x141420984d709ba)))))) (q (q (q (q (q (w 0x195c01684a5085e 0x185430e8367044a 0x2fbc1578a990cbe 0x72416883390676) (w 0x197e2d0898a8caf 0x197c2e286570285 0x185443185fb099a 0x1b40e48bef14f6)) (q (w 0x141425245c581fa 0x101420883750bf7 0x12c14d82248caf 0xb5c30a82b30cae) (w 0x129232fc33b0c3a 0x101c26d867d874a 0x1aee199861d0b72 0x220c46687051185))) (q (q (w 0x1aec31286168d9b 0x22a2370c61d0b36 0x1f7239ec5170a26 0x1cf639e87cf0a22) (w 0x2862370c2cd0dc1 0xa24504475589ee 0x2e6437085b70a7e 0x1334092804b0536)) (q (w 0x1714268813f0cbe 0x7cc45b453f81fa 0x1b862c585851292 0x1b843d581a50c75) (w 0xc8c2be8871045a 0x91a31dc33b0666 0x91e52882890c4a 0x235a312c63b0c4d)))) (q (q (q (w 0x69427b863b9696 0x18943ec86e18f72 0x46414d86bb048e 0x187429f86570236) (w 0xb3419d8323099a 0x1714268813f0cbe 0x1b8446a424781fa 0x189419d83230fb2)) (q (w 0x11fc1bc811f0536 0x171407e865f048e 0x1ffa123c13f09a2 0x134112857b0d9a) (w 0x185413a86570096 0x72c16b8a7b0c1a 0x187409f82470aea 0xccc26885c501fa))) (q (q (w 0x2ee432b42478676 0x72c16b861504eb 0x171407e861d0aea 0x9d2166c2470676) (w 0x187416b86150566 0x9d619d85c501fa 0x129423f838d0285 0x102420983a50a0a)) (q (w 0xcec26880fd0c3a 0x189622e89dc8a7f 0x59c20384dd0cf9 0x2e1a32fc47f01e2) (w 0x187432f467d848e 0x18741c686568cbf 0xe942fd438d81fa 0x17b42928a368bf7))))) (q (q (q (q (w 0x100c21684230d77 0x10a421086ba885b 0x17ec201842d094a 0x3c432f8163122a) (w 0x88c030838d08fe 0x14fc50487ff0cfa 0xcec12382cd04ea 0x3f430e83390666)) (q (w 0x3c626684d10b8a 0x22e44418a5d1199 0x3f407886fb09a2 0xa742f3822c848f) (w 0x189446b427580e6 0x245c423879711aa 0x114c4ee42cd8fb2 0x15f443a88710bda))) (q (q (w 0x29f4313442d8c4e 0x13ac1668479085a 0x12241d285cb094a 0xb5430a86fb09a2) (w 0x3f44b882d10386 0x287a166c29b0c3a 0x1e5c1d7845d034e 0x1f6448b88a5118a)) (q (w 0x50c2be81090c4e 0x10140308b990512 0x9e413b8275059a 0xacc24483691352) (w 0xa6c30e80fd05aa 0x9042e284cd0e7a 0x91c5d382d50562 0x3f416881c30536)))) (q (q (q (w 0x21ea078c0f10c3a 0x1bec45888ab14ba 0x91e07884d101fa 0x197a13ac1f10449) (w 0x4fc03087590aea 0x22b2166c4d101fa 0x2f6c0f984058e0a 0x134443d85c5059a)) (q (w 0xccc3ff8a090676 0x3c44588247115e 0xb3652e88aa848f 0x21ec03087590aea) (w 0x171407888b109a2 0x11e608c8758885b 0x91c2168143023e 0x3c62e280fd01e2))) (q (q (w 0x2dcc2518a350749 0x187437d82d50c2a 0x88c0a6424781fa 0xe321d2c0f101fa) (w 0xcec2e2822d1732 0x87c0a6438d8396 0xe3403c8578843f 0x3c410f81cb045a)) (q (w 0x8640a6421f81fa 0x91c07e83a5043e 0x90210fc5c501e2 0x104c03087ff04ea) (w 0x18541598b270cae 0xccc19d821f05ae 0x3f430e82470672 0x1e72078c0f10b8a))))))) (q (q (q (q (q (q (w 0x1dfa10fc7810352 0x87e10f81a5034e 0x91e30285fd1795 0x13c4296892111bd) (w 0xb9c01d811684eb 0x146c4ac411785d2 0x12921c6c0010a32 0x292a1d2c6010c22)) (q (w 0x452d442d8002 0x1600080048a7f 0x26fa2bcc0010cb5 0x433245c58002) (w 0x17ee000865c8b97 0x1a9a32bc0010cc5 0x4354465b8002 0x197e00086a48cbb))) (q (q (w 0x8d2330c0010cc1 0x442f42358002 0x199600089588cc7 0x217233ec0011601) (w 0x40e046a58002 0x70626688a48003 0x1a9e03081f50459 0x1aa607380f310d9)) (q (w 0x1aee420857f1085 0x2c3a366c4d70a51 0x195c32d46e18b2a 0x1e7607d83768eff) (w 0x15ca3efc69305ed 0x1f8629e81f70b2e 0x1f8e443845d0f31 0x17b23f3c5d90bd9)))) (q (q (q (w 0x1002128c25704a2 0x2ffc4ea47e98b96 0x7a60f485d10692 0x120c311812f0985) (w 0x1fb60de82c68fd7 0x1fbe1168027044d 0x1c323f8c9fb0a55 0x22c059470d8252)) (q (w 0x4523f9c06714aa 0xf242bb41158af2 0x3822bcc61f03f2 0xdfc3f447f5817e) (w 0x1fde5f483a28fd3 0x127a3fcc6211795 0xe5c07d881d89a2 0x216e14d8810906b))) (q (q (w 0x189c466485d8b1a 0x24862c8885a90bf 0x2e223f0c6210fc1 0x16dc2d986190b2a) (w 0x256602183ca9273 0x2b1a4adc5551171 0x18544d849a18c42 0x3f45d882d51442)) (q (w 0x88410b49bf8c3a 0x52a10bc5b70b6a 0x21743134221809a 0x4ce1e4813290bb) (w 0x27062fe860d1591 0x3024e6c12905ed 0x5324e8c6310a22 0x1b5a4ebc14b018a))))) (q (q (q (q (w 0x275250cc11b024a 0x161c42d4a2383ca 0x154242dc8cd0c4e 0x16dc2d983950c32) (w 0xd141268264945f 0x25e41518a230586 0x151c34c873711e6 0x14e40de869b0e5e)) (q (w 0x4a417842658b06 0xb6c25c82f28d37 0x218c27c44b9855e 0x28d607d814c90c7) (w 0xa8c10a86b10585 0x197459646b1837a 0xbec1d48a10946f 0x20b417f88449423))) (q (q (w 0x8f410b89490c42 0xbfc4164217847e 0x1d842a988450c36 0x16dc2d98079042e) (w 0x28a416d42179172 0x1884416861b055e 0x85c4088a3f0606 0x248444189390c56)) (q (w 0x217445c86270afa 0x12a442d88c306ca 0x1b844414217919a 0x217431388b91242) (w 0x104c598861f0b6a 0x216c4618409081e 0x220a10bc217119a 0x11dc37944139222)))) (q (q (q (w 0x1d8607981428dc3 0x216e07480f90dad 0x2a3242ec0eb028d 0x24861918a510c62) (w 0x522514c04b14c5 0x13e251dc11d01d6 0x144446944f9855e 0x22e44a48552947f)) (q (w 0x16dc2d9823f047a 0x16dc2da89a0847f 0x268609082f09293 0x8fa525c2af05e5) (w 0x50a11fc8b90c36 0x28bc4414a5b8246 0x28be2bf85851172 0x297e03681c90455))) (q (q (w 0x1e0a531c60505e5 0xebc42b4a7b8706 0x29fe07386d690af 0x2a9e2fe860d05a5) (w 0x876020821d0409 0x215e476873710ad 0x82a556c4f10a61 0x17d41ea420b8b12)) (q (w 0x1de44da873b11b6 0x14b21eac5111806 0x3dc0a34ac78a22 0x200648288009597) (w 0x27e44fa4aef9206 0xb0a57ec64315e3 0x1241e64aff837a 0x2c0611f8810879b)))))) (q (q (q (q (w 0x193a152c2a50585 0x1d02583c5150b9e 0x4ac5134b0f8cc2 0x22e2513c47f056e) (w 0x78c2fd49399272 0x11dc2fd4b1b8cbe 0x18d41938644964f 0xf2a596c6650c6b)) (q (w 0x24e44414b31809a 0x12c623784b09273 0x2c0259cc029093d 0x15f446685910b16) (w 0x2cee07a81ac9603 0x1d825a1c1e510ad 0x1d405c4b7180da 0x2e2608985fa970f))) (q (q (w 0x1a125cac0fb0291 0x2cd2002c117000a 0x133c5df4117899e 0x1edc19688ce8d0b) (w 0x24be1c1892e973f 0x220a53fc0f314fd 0x217c58080f5022e 0x2eae06f85fa9753)) (q (w 0x7c01e843b041d 0x12344e78c03017e 0x12c447689090916 0x9d438e871b1262) (w 0x18c427885110a5a 0x17b422988cf11a6 0x16a42da858d0b22 0x15f410b88650b66)))) (q (q (w 0x11bc46688af10be 0x1a9c4b68844841f 0x15f4466821714fe 0x20b40d684b190be) (w 0x83c40884891676 0x216c0d645a99146 0x220c2bf88c30ba6 0x233410b8b01047e)) (w 0x2044244885f0afa 0x11fc8a3041e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,231979223440663917566649083371293077455485437705601028),(1,222108194734179),(2,421964425521710937873090705925288419704836),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(16,124521868339641412000743429),(18,103366240837765),(34,927845989125062799),(47,7674750854955969683591),(53,7674750854955835465861),(67,14315015698960621871108),(79,11274756136),(83,1031445275377049801),(90,1720444882952634427),(96,2576175541549289389421073097367607),(97,10404368998033204142103),(112,19949194611137382822494212),(120,14295670953),(127,846776247090651269),(129,1491011),(138,19949268407121976427069444),(139,968384432145875092),(150,65289927277984856847450232),(152,100616656642183),(153,74357461301979076927676551),(157,67),(158,959370086871089300),(170,487333532955966191557898434356806246760452),(175,66196437058138960729112723),(178,8449581680390569533588),(183,93091014604860055328292869),(198,115758115495227372037423126),(214,963886879832457364),(215,10847144907794660253702),(216,8120606761),(217,990910679572062229),(220,2535603289261842429467073706270749),(223,257519336601526065335468851208),(224,119311306784854),(233,9003074085041173471396),(244,38387896242220013063675951),(246,14905230450026009223186),(261,255046176864326375480163336233),(263,129198455431209),(267,1925297),(270,1035925232752582793),(271,711654512695975969),(272,118760611577991),(280,100616656552071),(282,1769972931565568044),(287,1058463572324171861),(290,114861087508177387602190381),(291,1103508914581086358),(296,1071984268623061157),(306,735374770530772821302925762601),(311,1053947328648847525),(314,37782510954693660796125206),(324,127005338443912),(334,114360551874702),(338,11363464597822077575204),(341,124825059254940277282226198),(342,11953940565911115702276),(358,125352446525513),(360,103366241058964),(365,1107989974220185750),(369,2109620692288900960889202582781972),(376,104465886920854),(380,1720444885033271358),(388,86321730297989),(392,126035017979635242799349786),(398,9076897086833086128283),(399,314474552673922235021151223861),(408,1108016912255041711),(411,1053946228801650845),(415,1711436584052219964),(437,80273342496835),(442,108311694327940),(443,109411205955716),(444,116008275722372),(445,124804368744580),(448,107599010100150317097787465),(453,37782326446705681365180436),(454,2576128491667288936085707345477676),(455,12027736550504854511622),(457,70125667467949770584162437),(465,954875284611965060),(466,1022438075987951764),(467,1026937276964839556),(475,12027736547755672788998),(476,1648378493358686254),(485,963883583378350214),(486,1035941177416278159),(487,1035945575865442438),(490,314474552969101674194794111049),(500,1031424932129874068),(501,1031424932129833108),(503,108202919607636520111628361),(511,9076770979996407218326),(512,15053020595190753755202),(514,126451958153289),(517,113809252466820),(520,120406322233476),(521,71939757281747201695604808),(522,1044935730206638215),(527,8781695141208258961583),(534,3166850113202627131669033295454382120826470417),(536,1067447680156934276),(538,756674014751826021),(549,99515802632276),(552,1040449725315408017),(559,262470492148165809933201719312),(572,716155362873475168),(578,9224371956933029240979),(579,981902380739747986),(583,13490266278),(591,990910679573102740),(595,93694961032856553415680031),(600,1058438831701925941),(602,12618036868861838041110),(604,74357424264358147300638888),(606,125908377215123),(608,999917878962077846),(611,135802303979668),(618,129661795582611912733114394),(626,1031445275242733749),(628,1044934630963486856),(631,118761685688467),(636,8412674664949647474820),(641,14832795804),(643,972864939747123255),(659,14967029918),(661,1071984270166769830),(665,14056855885013754445856),(666,12986944728737324982289),(669,120960709206197),(671,314470321470415540720478142508),(674,127008023060627),(678,118761685508244),(679,38387896215219308503482400),(682,1062977070777794724),(685,231981141728482844655400983932343267865469223761395716),(693,15237506058024618049574),(698,125906229469331),(700,8560329705974398263431),(724,1058463570713559125),(728,852064),(732,16846110906),(737,1639370194458083372),(738,262468981064678267941168398340),(741,1842008532686258180),(745,1040442026653720711),(748,131407076245678),(763,1032473428561865710277509947433),(765,1787965337157812228),(786,314474552489432268587323875345),(788,66527433236521),(794,1711436585125765173),(795,1720444883154198590),(797,37783359518434597418565663),(798,74357940935341591244529842),(799,1103494072113733764),(804,12581165904211053658180),(805,37782916796576829731733536),(811,1823994134176776196),(812,12544222866021097381908),(813,1819512527466643500),(814,1842030525603495980),(815,1783483730447679532),(816,1751958533056086060),(817,983027757818548728225922727940),(818,262470492037476332793191841836),(819,7748447747163028619411),(820,124826092160020613624643610),(821,15385147558010427047996),(822,37782326446705681700921364),(823,255044061059611542803102113814),(824,11400650838089163833364),(825,3547445),(826,38386973855493776128655380),(827,74357719601440902302261449),(828,3547409),(830,3910970979345934680080),(831,127004935766152),(832,3350805),(833,81919253839900),(834,118210990252182),(835,3350811),(836,3547421),(837,3547423),(839,3318049),(840,3350817),(841,1071984270166614182),(842,968374537145360519),(845,118210252169382),(846,3481897),(847,3547433),(848,14352044320389790793794),(849,14499618272979467206722),(850,2576128490155799620174094440783916),(851,1044935730676441223),(852,86321663099000),(854,14942340130748496445506),(856,2109620680803662948188856632287240),(857,12986944728738600427593),(860,104466222489745),(861,8486529194685113376822),(863,3137847),(866,3547447),(868,3252537),(869,3350841),(870,122610379243678),(871,1031442526463713481),(872,14314948152665208881180),(873,14020097521897922011165),(875,129202415255684),(876,3252549),(877,9003056068993060610221),(878,3006791),(879,1040449725517078678),(880,15385134050510213890067),(882,8523422693281852891271),(885,3449161),(886,3481929),(888,8634116662475879710870),(889,1878068121400131634),(890,14610298737421724516418),(891,1896082519909613618),(892,80273342496875),(893,1031427680908943508),(895,1098977826827509908),(896,1062977067220328529),(898,8121016393),(900,8523395679932774531204),(902,999917878962200759),(904,9932300297),(906,1053946779027325073),(907,1026900988382969956),(908,900800198816596040),(912,3514721),(913,954843394345042004),(915,80273342496892),(916,80273342496894),(917,963850593599782998),(919,3416421),(920,3449189),(921,3481957),(923,3383655),(925,3449191),(926,117658348167263),(927,2941239),(929,544758907139085352216846114964),(930,269902968788186869195566759980),(933,125906632220841),(934,819735405523927094),(937,14496743557),(938,314474552489409743442361442333),(939,1035908187637710950),(940,80273342496864),(941,113260906021007),(942,810728206269186100),(943,657604719426961424),(944,86321730224261),(945,1026930674324283433),(946,73752887527039391577047177),(948,1720444882952634419),(949,119860593524856),(953,1860056473481756734),(954,1035953266741813289),(959,262463237744553761983627837444),(961,107598235332395619655786537),(965,100615448461432),(974,959376132037296262),(975,314474552489409757186391203893),(979,571993285661066193087746924678),(980,8560329705973257527462),(991,1035937876733272169),(995,114358941221000),(996,711649014467035166),(1007,74357719601440899416244374),(1008,1071983720276615337),(1009,900799098633592913),(1010,8560329705973257527465),(1011,71335183682455599869984942),(1012,17614096571487847391846150224063021060),(1013,999917878961954963),(1014,93091014604860055328464916),(1015,1044931881915957381),(1016,589330189420618157237992784041),(1017,8633913991144248819845),(1018,19949194611138482535448580),(1019,972894081436418245),(1020,1040432131183288470),(1023,128655344148649),(1024,948365436718558074480762478614),(1031,314466089824195994199689240596),(1038,990909029500354708),(1050,120960574890117),(1051,93696437038111870624899103),(1063,66527433252917),(1064,1040435979809603750),(1065,314466089897982970494527447060),(1066,29319919496391666742583325),(1067,124825428261900238379884582),(1068,1040449725718405270),(1070,118761551216787),(1071,1925224),(1072,38388006945224996063715360),(1073,68916630976875698041798824),(1075,9002835366219214913669),(1076,1026930674659958889),(1078,80273342496888),(1079,1044931332160127112),(1080,8412616104406569263134),(1081,1040457421293019305),(1082,8412616117600708796470),(1133,12618036868861838114889),(1134,4686035992510107934751),(1135,1540282755446382614),(1136,779213455781740692),(1137,114860497212369227316109380),(1138,1720444882952806462),(1139,108313439240333),(1140,118211795779765),(1141,134152566751389),(1142,3383639),(1143,2810185),(1144,255044061059611549399232200712),(1145,3383607),(1146,14093884498192760234015),(1147,3416445),(1148,29319919527919614859411478),(1149,37783433354953239219109968),(1150,37783433354953239219109920),(1151,9076798002144061571255),(1152,66498963570875804693971084),(1153,103670074928321627548999702),(1154,1540282755446104086),(1155,12544348973408069525524),(1156,3383679),(1157,38388007008281438160666684),(1158,38388006895683748747452445),(1159,38388006873161902319960095),(1160,8781695141208057897161),(1161,7969952822025367494789),(1162,128655679651999),(1163,119305065365576),(1164,977380080823631924),(1165,93090424327065744601137181),(1166,1031423831812767891),(1167,274854729019115366590001463342),(1168,114854926547896832396795933),(1169,3137889),(1170,1724931989905735712),(1171,3468379745758919294996),(1172,119303454752840),(1173,3121461),(1174,119303454769224),(1175,107598235323379625314820132),(1176,3416405),(1177,2892117),(1178,73753182891143743537709225),(1179,12654903335411828523040),(1180,1058472920320081992),(1181,29319919527919614859722784),(1182,74357498236005668642955430),(1183,968378385771675798),(1184,8523368657784919367830),(1185,3449173),(1186,115465033918161135642271766),(1187,240188780772708476631948460052),(1188,1058473471284535465),(1189,8191327264457543114887),(1190,1026887242541228128),(1191,38388006954232195318456352),(1192,15200585535083281694728),(1193,900801844728102964),(1194,819737051435286580),(1195,81921670021172),(1196,963883583378350217),(1197,8707921676259843932260),(1198,1098995419684708499),(1199,968384434159108228),(1200,846776247359185044),(1201,1107986125593690175),(1202,7822230220958086635652),(1203,118761685704840),(1204,855784545856962695),(1205,8560320698775009566884),(1206,8120623157),(1207,86321730314376),(1208,1098981675453816980),(1209,12544240884268099248148),(1210,8560262140434176327816),(1211,102765373059703234716409938),(1212,3416373),(1213,119305065381960),(1214,118760745967749),(1215,29319845709414273399390228),(1216,855784546259771542),(1217,3514709),(1218,127554691563656),(1219,116010759012502),(1220,8560329678483520290951),(1221,8560320698775009263749),(1222,115465033918152339079282710),(1223,1860038328989687830),(1224,118759403790472),(1225,118207634505758),(1226,703187724824897537175839735820),(1227,968374537145335958),(1228,83021987299382),(1229,110512261349512),(1230,9076838540034976899143),(1231,309521885637763895933809229853),(1232,104465886920863),(1233,972888030498160785),(1234,118760745910417),(1235,1711489362825265212),(1236,12617900199),(1237,118757793005701),(1238,122609909481627),(1239,7896102784337810997390),(1240,972894631594852533),(1241,11363568181163262910484),(1242,3449175),(1243,9076843046387410083975),(1244,257520848090887012944982867976),(1245,257520848090832965900962103304),(1246,314473645684251975838515740710),(1247,118761551528117),(1248,135802303979653),(1249,1878069772278267964),(1250,1589839396126556220),(1251,37783433305410893599178784),(1252,11363464596172743024676),(1253,2150183033198643116711202311913476),(1254,1108003718115508390),(1255,12618144956902162448454),(1256,314474552489432276285918879799),(1257,8560081976655388745861),(1258,11437260579666835972134),(1259,14496718984),(1260,118758598484101),(1261,1724931989905834064),(1262,38388006895682650443800607),(1263,3514711),(1264,12654718666383810674710),(1265,1098981675453816996),(1266,1711437685778645084),(1267,12544222866021097578525),(1268,15385147560759206117436),(1269,314474552489270129104798400543),(1270,8121016421),(1271,14020088513049064284205),(1272,37783433305411993916112928),(1273,38386973855493775927328800),(1274,12544240884268099321929),(1275,1585381974309830688),(1276,3121493),(1277,8634116660276118233255),(1278,8117414171977157157004),(1279,1711498158918287452),(1280,9003042535651304448173),(1281,9261364528668149719208),(1282,37783433282889047305846804),(1283,37783433354950489835978772),(1284,128655545508014),(1285,12752126013),(1286,12986944728738130296861),(1287,215426352397754669868924583958),(1288,6937193211099269804917620864696407),(1289,12618144956902162473030),(1290,6715317457704702353462),(1291,13208332683068834390054),(1292,129204898422916),(1293,8117414156583860076691),(1294,7674638263315883761806),(1295,29319919505397767626555414),(1296,9002898420463094104198),(1297,93695551328666912121331753),(1298,63475173286816934754680979),(1299,959367336615452819),(1300,14496882823),(1301,8117553784115361456276),(1302,4612068855185597153309),(1303,8671014666863148605543),(1304,309521885637935054160797098013),(1305,4686035998005518393373),(1306,118761551102085),(1307,33551602663459632861003820),(1308,9076770979996205965462),(1309,972895731307405448),(1310,9002984003701568995476),(1311,129199126601815),(1312,113260906135695),(1313,1026918033095172228),(1314,12544348967910376710164),(1315,7674696811210685423752),(1316,12544348966810663755796),(1317,1107989974220185766),(1318,130870057112246264401264648),(1319,3468402264857574031380),(1320,103915996954748),(1321,128655545450653),(1322,128655344148625),(1323,1107994922022486151),(1324,70126147096801536703266948),(1325,118208171507848),(1326,8121000009),(1327,1044934630695026821),(1328,8412670170691841892436),(1329,1108020211259728038),(1330,1098997068482363525),(1331,127005875388591),(1332,117111478452360),(1333,75564874335441879278280861),(1334,8117414171977157157012),(1335,8121016361),(1336,1035937873579024425),(1337,8120770601),(1338,1035945576267300947),(1339,8412616116501197168692),(1340,124807187701924),(1341,881444743842984925567394422825),(1342,1026930674525741161),(1344,99135754491495030840434705),(1345,8120999977),(1346,8523368657784919343254),(1347,1040432131183132807),(1348,47757255910788504585150519),(1349,6494033123002691993736),(1350,14020088513048594579485),(1351,1031423832416747653),(1352,29319845718422569682706454),(1353,1107986125795221654),(1354,13208364209916567396390),(1355,1040435979809628310),(1356,963870386419851397),(1357,74357940935336641697374386),(1358,8117414159882394960005),(1359,29319845718422571293335581),(1360,7969952817076222886035),(1361,792725353370058887),(1362,1026919679207571497),(1363,135802303979684),(1364,103915929854108),(1365,9076870068535266418886),(1366,12987070831177568526368),(1367,73752444949314401467441285),(1368,9002984002601855647877),(1369,100616455315606),(1370,100067638190121),(1371,100059383767081),(1372,1720444885033402430),(1373,819742001922236439),(1374,8486322015906839584791),(1375,7896021713497137275014),(1376,14093884498192089202719),(1377,125355601207437),(1378,824257697989820468),(1379,12987079838376689066064),(1380,1098981675319574661),(1381,118761551274134),(1382,68916889132202542184505492),(1383,14093875488244726423583),(1384,7221379674952900441184299689615428),(1385,1032498818955718821412696924228),(1386,12617908287),(1387,7932901679850289528979),(1388,102266460635152),(1389,38388006895683750760792096),(1390,118209782390943),(1391,314466089898014508338383159316),(1392,9113515823514512384134),(1393,887303695062114436),(1394,108202698242201285109932073),(1395,1004420928095117432),(1396,7674638254518985359493),(1397,125906229543045),(1398,103366375375007),(1399,948300456955753788162622021654),(1400,14056873898312282554441),(1401,7969961827575153287318),(1402,1711436584052031547),(1403,1711436584052023325),(1404,8154442782410202652792),(1405,117111478722729),(1406,309521886043794948981476966473),(1407,93091014622876103306788905),(1408,129204763828297),(1409,1040453574143418569),(1410,13208337187768711176199),(1411,14093884496543895789647),(1412,103915996545052),(1413,13134568226422474448964),(1414,134702322122836),(1415,1643872141999194156),(1416,13208337187768912502791),(1417,8560194582591139094664),(1418,732891937394475107831146151941),(1419,99135754568059523376398344),(1420,108312969494662),(1421,17613609726801645310645872814238875652),(1422,968378385771700374),(1423,100067436838928),(1424,1783486482179801134),(1425,11879301136),(1426,1720444884026376251),(1427,14647106653327127003140),(1428,932341890560434316),(1429,70730204196258027646017668),(1430,517249969098023311461261407400700556984364),(1431,9076843046387410460847),(1432,963883583378350231),(1433,7564052382712138465420),(1434,972888031773245588),(1435,117110270763165),(1436,8117540287059636330629),(1438,8523368657784785150088),(1439,119860794826872),(1440,604183655912936430039030988932),(1441,1022569908321486752808014635049),(1442,7708157486397782161131526119137362),(1443,963886878557372561),(1444,38388006895683750760775712),(1445,38388006895682649101434911),(1446,122408425186410819356295234),(1447,15704998065),(1448,819708464737198134),(1449,8080520668436440973452),(1450,574473094970082794893887996036),(1451,609136625549358428175966994566),(1452,29319919527918515347783700),(1453,8191327264457543311495),(1454,118211661054084),(1455,38387896273767753061204000),(1456,1720444885033402462),(1457,936844940431990924),(1458,93695551301644764265496583),(1459,936845489248256133),(1460,1107986125593895081),(1461,9076798003793396162710),(1462,92918800089233),(1463,66527366520888),(1464,92919269867653),(1465,9002984002601856114836),(1466,62871669684270893469147278),(1467,67102983763327300746215558),(1468,118758598410373),(1469,972895726945239175),(1470,118760746164357),(1471,7010550965365929853073),(1472,309514329740872988338164072470),(1473,66797837569700770466988063),(1474,118761685704852),(1475,936859235224002702),(1476,119989097627488584571437060),(1477,1035941177416278153),(1478,118760746180743),(1479,118760745984135),(1480,2109625643747786017824911181217800),(1481,1022576860345925811727336153143),(1482,972894627567829125),(1483,950370032092782724),(1484,1044931881915957383),(1485,1035950523265114246),(1486,6198763614035793461288),(1487,129203085746229),(1488,118210990096519),(1489,118761685319815),(1490,12618009843415648559126),(1491,1053945678710276255),(1492,8670938088080518914198),(1493,119989023840511190087385094),(1495,14093884496543492849695),(1496,14496727175),(1497,66525352878121),(1498,73752887527039391577047172),(1499,7932955736241568268438),(1501,1585381974309847132),(1502,11363464596172743024660),(1504,118209647952019),(1505,66527433252905),(1506,8120623145),(1507,1107986124788383891),(1508,1908857),(1510,118757323341833),(1512,118759403790486),(1513,11437661403332273954866),(1514,923334691171475592),(1516,12987079838376688615455),(1519,62871743462238339919388806),(1520,117110136520868),(1521,9076770979996205891767),(1522,122609372602526),(1523,972895729294164103),(1529,9039706321523815121043),(1530,1031442526463664276),(1533,8560104498502420471974),(1534,874024055631680178739441246263),(1536,1067469673342738564),(1537,14093884498193632993367),(1539,604184865318429938479321612420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e7c164838b119d 0x19cc06e84f3036a 0x1edc41689e70e0e 0x256a42dc8af08de) (w 0x1e444187f70b16 0x102442d822f0282 0x15f446682170b66 0x83c408848910be)) (q (w 0x228c2d4823f0286 0x16a623585ec847f 0x8fc3fbc07300f2 0x16d4451820f1022) (w 0x85c2d9840f0812 0x230a11fc85f0afa 0x16d42c385910826 0x217c2be88cd0b6e))) (q (q (w 0x50c03985a88827 0x2ea4342882d0962 0x16cc20784090b6a 0x204442f857d042e) (w 0x1a1440844b18826 0x19b446745a98826 0x2e7c06e884505fe 0x2c04461882d1292)) (q (w 0x13cc2d488830b0a 0x104c40884b10f6e 0x233442f857d047e 0x83c408423f915e) (w 0x144c13a88ce841f 0x4642f687d708a6 0x16cc2da81c90dae 0x12c1178109115e)))) (q (q (q (w 0x15f410b820f045a 0x22e213ac23f10be 0x286446181cd0afe 0x217c2be88cd1292) (w 0x277c51f84ae8963 0xbfc15182eb0d86 0x9d441684b1108a 0x85c116822f03be)) (q (w 0x424457885f0afa 0x83c23788cd047e 0x10242da820f0fee 0x15f410b85b3081e) (w 0x162c441420f90be 0x81c0e689111172 0x1b5c03687ef045e 0x4a4093811d1022))) (q (q (w 0x8fc10788a30826 0x85c2db823d0b6a 0x83e42f857d119a 0x230c2c685911271) (w 0x23341078893145e 0x20b210bc85f0afa 0x252442280f112da 0x28bc46182171022)) (q (w 0x15f4466820f1126 0x10ec5b0420f90be 0x7b210bc51b095a 0x18c39341ed8cae) (w 0x3d419d8acc847b 0x9d615788ea847f 0x2122204c2010aed 0xd54120427584ea))))) (q (q (q (q (w 0x103e10782f506a2 0x197a209c0171629 0xd1405a44b18502 0xa8c0db855a816b) (w 0x1ab4001451b837a 0x12c2001c3ab075e 0xc9c15244b18506 0x156e0238ae0854b)) (q (w 0x15422d4c1250e4d 0x9022d9c53d0b26 0x83c48a4241841e 0x16de10786f08b6b) (w 0x282219bc20f066d 0x83c529466d841e 0x9be107826e8d87 0x2952005c20f0015))) (q (q (w 0x83c00746d7841e 0x461078010801f 0x2caa378c20f169d 0x83c38a47b7841e) (w 0x1f5e10787fe8e2b 0x1fc23fbc20f174d 0x83c3f947f1841e 0x83e10789fa8fe7)) (q (w 0x4523ffc1a90a6d 0xb4208ac13b017e 0x46439348118cda 0x2116005875c905b) (w 0xbc417a855b033d 0x156e157812106ae 0x1b4242dc61b11d5 0x4439346d18cc2)))) (q (q (q (w 0x21960f7866c90bf 0x2116008800f1089 0x220e0e385c90aa5 0x17242aa48938b42) (w 0xf8a451c5a1038e 0x1b41174037806e 0x1f5c1b448af8746 0x71c11748b98b6a)) (q (w 0x14e42a348c38fee 0x233e23480ba919b 0x217e005800f10bd 0x2ca469c0cd0301) (w 0x4944b449118142 0x39c0798758922b 0x186c0e589e29273 0x131c0e1840e9293))) (q (q (w 0xd6c120495b85a2 0x37c08a435b86ba 0xd762d283f8822b 0x1460f880a500a1) (w 0x1b43c985750ebd 0x21224b4c06100e6 0xadc3fc45a98b52 0x28261a8824093f7)) (q (w 0x1fe4309859b0fc9 0x28be15787f89433 0x60445cc1591171 0x294e062875c947f) (w 0xda421782990129 0x22e42da8a3f02fa 0xc840f782409173 0x8b251fc5b51566)))))) (q (q (q (q (q (w 0x46c3e44a558fae 0x70c0e4840f0242 0x29fe15782d1098e 0x1d2c2d187d7045d) (w 0x47c0a14ae18396 0xd545044b0180c2 0x8b42d081dc9413 0xe143f44b15844a)) (q (w 0x2cae03687188fd3 0x29fa59dc15d01a5 0xd5c09889a110ca 0x268628e80d50fb2) (w 0x70c53fc78b081d 0xcec16884c701fe 0x6943ec4b4f855e 0x6b4084812111f2))) (q (q (w 0x2d3c3dc84fb1162 0x11bc254848911aa 0x2d2a4d0c9a101aa 0x1bfc2074b4f834a) (w 0x93436846ff855e 0x190c185826b0da3 0x13c417c8b610c8e 0x26844174b9f8c62)) (q (w 0x1e2a4d0c62711ae 0x2e9e313833b01fe 0x28224adc2af12b5 0xbdc1788aa70386) (w 0x256c076886d03ea 0x189c19d80ff174e 0x18c446b4ba7855e 0x2eb619186471753)))) (q (q (q (w 0x21b419080cd12b5 0xbcc0f781f50482 0x17fc0e181c91412 0x2eb44b882d1098e) (w 0x13ec52489830ede 0x21b24adc2af11aa 0x256c062812501f2 0x2eb623786270f72)) (q (w 0xce43368a091301 0x1f644848ac09773 0x29241a183570dfa 0x11bc2fe88d505b6) (w 0x31c4364a4991ae 0xbc412081f50642 0x103c50486071302 0x292456489e30386))) (q (q (w 0x1ee44ad8bad1772 0x2e9c157862708de 0x256411640c79342 0x189c063882e8643) (w 0x46408f886c818f 0x191c0b88b9e92b7 0x1c2c4ef88f70ef6 0x13c452788df11f2)) (q (w 0x2686318846f0a22 0xcec07f89611171 0x4244d088b081ff 0x175c2b948b98c4e) (w 0x1f6407a80fe92c3 0x189c063884711ba 0x248414d8ad49343 0x24243b7805105f2))))) (q (q (q (q (w 0x21b437e89830752 0x3a407c89770cea 0x221403c81ad01aa 0x13ec458851113a2) (w 0x1f6445c89a10f72 0x211c237848911ba 0x14606384a90c4e 0xb52063c1111749)) (q (w 0xacc076815717e6 0x189c02888d681db 0x22e6030886c80a3 0x146313805111a9) (w 0x2742490caf10c8d 0x184394497789e2 0x1b403087269343 0x292611083ce93a3))) (q (q (w 0x27d2564c5cd0ae5 0xc46004af19266 0x9025cfc5570aa6 0xb5416882b10386) (w 0x4643ae4337866e 0x189c028882e974b 0x1926324848a80a3 0x1d725d3c627105d)) (q (w 0x19425d6c97d13ae 0x56c3b5426984d2 0x2efe29588c49773 0x2f2e2e383910aa9) (w 0x2f3e37d8a79173d 0x2582324c3830c91 0xc825ebc241041e 0xad434984470fae)))) (q (q (q (w 0xc860fb87f91432 0xf3a416c11f1059 0x2f6e1fc83fd087a 0x1ca25eec5cd0a55) (w 0xf725f4c11f0232 0x6440c048ef91de 0x2fae1918ad48323 0x211a587cb0f0b85)) (q (w 0x24cc2964a899512 0x4844234933891a 0x46c092871897db 0x2fc60ad817e97df) (w 0x2f725f9c10911bd 0x641f04bdd8752 0x24541b286a68033 0x2ee65dc819a8d4f))) (q (q (w 0x5525fbc0dd0f79 0x1abc1c48bf98e6e 0x14e413282c705c6 0x2ffe17e82a3037a) (w 0x12ba28dc1bb0a35 0x260c4f349e193c2 0x301602483ca9803 0x2a02578caf10a59)) (q (w 0x1a7c5fc4a8188ba 0x6f42a387350e5a 0x1fa22a3c2a30a72 0x175429547e986da) (w 0x3026052824097f3 0x278608981e313c1 0x1d82605c8550f71 0x18c0a14c0d80de))))))) (q (q (q (q (q (q (w 0x304603c84e8981f 0x21b2609cb470f2d 0x7542ab4c1580c6 0x12c2bb4c178732) (w 0x20242c688aa9833 0x3076181809e9837 0xad44284c1f8c56 0x10d621a88be9843)) (q (w 0x308e413858d0ff5 0x30963eb820f044d 0x2952613c121152d 0x10b2614c079041e) (w 0x2f3a042c177010a 0xef45fc4bcf8396 0x1f7e31087de877b 0x6140ad80930ed5))) (q (q (w 0x1bc60a4bf98302 0x19de2ea8676982b 0x2f72466c5831199 0x2cbc1204bdd83be) (w 0x74e2c981d29857 0x16da5ffc58317fd 0x6dc161435b86b6 0x304e0848c12985b)) (q (w 0x51a271c4e302d5 0xb45714c2f89a6 0x876136821c95c7 0x2baa386c4cd0e19) (w 0x167c5e54aeb855e 0xef62cc83bc9797 0x28ea3c1c5830f05 0x186c60b4a3b899a)))) (q (q (q (w 0x2cbe3108b2e982f 0x171233bc5990ced 0x4ec07045c586e2 0x29ee2c78a7a81c3) (w 0x30a23fac13b0fe9 0x13ec1c54c298b3a 0xdb61b689ca8717 0xa132c2fd04c9)) (q (w 0x186c5e7400386e6 0x30631880c086e7 0xc822a3c5830a8d 0x6f40aa43218b36) (w 0x146e17e851a82ab 0x288a1f7c58107dd 0xe0c10549cb85fa 0xe2d780028417))) (q (q (w 0x1a740aac2fd02a9 0x1afc25345af8e6e 0xc842238b30894f 0xee2190c7e110e6) (w 0x15b2439c3b70dba 0x56c0cd4a238e7e 0x2f3e03381449663 0x5f2618c0dd0f49)) (q (w 0x1d8c4014c3382ae 0x1f042c687d29007 0x202c2bf880c8f83 0x161c45647758eea) (w 0x162c405480d9012 0x2322401c7631006 0xe8a405c8170b0e 0xbd21f3c3e70842))))) (q (q (q (q (w 0xdda304c6090c26 0x15fc4644c35878a 0x15fc41448bf917e 0x25344564c37904e) (w 0xbec1a18654929b 0x15dc29586130b9a 0x273c25783a90212 0x144431088ed1212)) (q (w 0x30ee2b084ac9873 0x30f62c5857f10fd 0x30f443e8585116d 0xa244ac87f090fb) (w 0xdea144c23b0bae 0x30fe00780110016 0x6125d2c11f1749 0x25aa620c0890202))) (q (q (w 0x262a4b5c53d0b2a 0x2842621c53d039a 0xd0c2e6852b0d26 0x30e42f888e50c9e) (w 0x242447686210a22 0xdec1bb87e49423 0x30e615a82fa8fcb 0xd0c2bd861310a1)) (q (w 0x251447283a90b9a 0x23b448484af0966 0x2f744a24c458c42 0x286e0778a1a97bb) (w 0xe6c007801106e9 0x7dc508439b8742 0xdbc1b884ac9423 0x198c21d8b2086df)))) (q (q (q (w 0x23921b8c4b3128a 0xdc44a284af04d6 0x6f40db800086e3 0x23b448483708003) (w 0x40c1518000836f 0x1214008400185ba 0x121623a84ae86e3 0x43c33144af8a32)) (q (w 0x7844ea4b218bf6 0x26742564c478692 0x27ee08d89fa933b 0x1956472899d0ca9) (w 0xb2a45cc06d1171 0x16da0d9c5f70366 0x18ac45842cb9412 0x26764b6883a8bef))) (q (q (w 0x218a624c2a315fd 0x2c52431c60b0c1a 0x26b40cf4b1583e2 0x8e41af49ad832e) (w 0x104c3f64c4b846e 0x233439a869f0ce6 0xa8c2c181bd0a8e 0x17e44e7441383ca)) (q (w 0x98e131867c8a8f 0x283c17585f51445 0x19f660e862c85d7 0x2dd23f6c60b0949) (w 0x2e5a147c237051e 0x2336250814508fe 0x23324e7c09f0c55 0xdd2466c4d1106a)))))) (q (q (q (q (q (w 0x233424f811f0232 0x13e2466c83509a2 0x20044c644f9906a 0x20061a581111206) (w 0x2332481cc1b0c4d 0x9645ba48cd8d06 0x134424e498d816e 0x288e0908ab2941f)) (q (w 0x2142507c395141d 0x13440b24ab38402 0x306e07e84a496eb 0x313607e81210dfd) (w 0x198e331810b1641 0x50a590c2390e29 0x9ac1dc4c4f80b6 0x16541fe4c518c9e))) (q (q (w 0x315607b87b498a7 0x2c861ab8b210b6d 0x1c6262bc8e511b5 0xe5440e4c5980ce) (w 0x1ef40d287dc903b 0x1f2c0908b6c98b7 0xff262ec8390f1a 0xe5426880790b46)) (q (w 0x23b44848c5698bf 0x2cd62688b3498af 0x23025c4c10d1711 0xab2460c5ad07de) (w 0xab61f183dd0036 0xfe2630c96d1095 0x1e425e8395186a 0x1eca61acc4309a2)))) (q (q (q (w 0x16144444c638b16 0x161440f4c659192 0xd446104c679052 0x3ec52c4c2194aa) (w 0x196c1da865694b3 0x52c07589a08caf 0x188452549a18ea6 0x1843ac4a4b83ee)) (q (w 0x147628e880098d3 0x108c400c4dd0a01 0x31ae05d818502fa 0x2e5236fc1290dbd) (w 0x12dc4c34b9580de 0x4160828a8e896f 0x1232555c5d51555 0xcb44f849b39366))) (q (q (w 0x11942ec825098db 0x2c6a128c2370806 0x296424e4b1b83c2 0x10742e1449d893e) (w 0x15c40278202883b 0x183453542038ae6 0x2a2446a4a598c0e 0x31be02782fa9513)) (q (w 0x2c2a531c5fd14c5 0x163444e4b0b8706 0x2f8a638c807114a 0xa1c1124be38c46) (w 0x131426f852898e7 0x297c5f744df8982 0x1c62294ca2f03ee 0x15d40e58aeb082a))))) (q (q (q (q (w 0x14a62be852910fa 0x20ac41180510d05 0xbdc15a87d6945f 0x31d6313891694bf) (w 0x31de3c38075103d 0x1bc3c081190ebd 0x46462c4c7980ea 0x2ec463c87cb0f1a)) (q (w 0x24fa62cc14d028e 0xcac616493f86ae 0xddc1bc84be985b 0x31ee03d8142897f) (w 0x7f42db82790fbd 0x146446d4279846e 0x10843f3451988ea 0x1b43f244218806))) (q (q (w 0x27ec0fb822b082a 0x16de0368c68882b 0xe5461a8b8d17b5 0x13123efc0790b46) (w 0x188c094870d1736 0x123f3c4cd08f6 0x1615180d901be 0x6625c6c0d91755)) (q (w 0x2e6e2608b770892 0x2c92316c5850c59 0x16bc35a4b25868a 0x84a2d7c2a30d5e) (w 0x187460d4bab84ca 0x17c42f786489837 0x31a607d84a28c93 0x1caa324c6490c85)))) (q (q (q (w 0x4f263ec11b024a 0x1b4395413d81fa 0x17e45024c7f80c2 0x17ce33882c90be6) (w 0x122a338c4f111b1 0x24be498872f125e 0x2aaa02ec05d1311 0x110c0594989878e)) (q (w 0x171c2a84a058176 0x320e2908b6a9903 0xbae0f283af05d5 0x143e2878455143d) (w 0x321620782b50481 0xe6a643c62b11ad 0x1c2426284d7088a 0x2d5a222c61f08f6))) (q (q (w 0x28140054c199832 0x2a644c4ff09fa 0x189a645c4ff09fa 0x26840a34c8d90d2) (w 0x323e29e87a89343 0xb2a648c4dd02d5 0x324e405843503a2 0x2b8a58dc3271635)) (q (w 0x31943134ae384aa 0x32340e382cb192b 0x323264bc84b1332 0x32362688c97039a) (w 0x26645bcc02f16f1 0x20cc17f8c8d1342 0x321c46b889901e2 0x212c64986269343)))))))) (q (q (q (q (q (q (q (w 0x205c60e83011066 0x323646b89a10c56 0x266457584350c4d 0x307418088331096) (w 0x268440b8c8d190e 0xa6c113481791ae 0x26861cb8c689333 0x1c0378c53079d)) (q (w 0x238647081d6879f 0x314e201840d0a09 0x2a5a4c5111691 0x21123dbc7b70776) (w 0x31a626b843f0846 0x512643c23703b9 0x9ec0554c8d81e6 0x49c08e875c9927))) (q (q (w 0x32666338626992f 0x293a4e9c29913a5 0x11bc5ac4a4f8a22 0x27142964c9b89e2) (w 0x2d2264ec4f1138b 0x2bbc17c4c9f8646 0x185c27385b895df 0xd4461c431d863a)) (q (w 0xae406944e78c46 0x130c27086169873 0x185a270c0c50192 0x128c26d8445019e) (w 0x186423d84e10942 0x2622067c53d0c3e 0x171c2d944458c3e 0x2114270c39b09b7)))) (q (q (q (w 0x310c3ae80cf088a 0x164429e87fb0af2 0x18642be881f18ce 0xf0463483f28af3) (w 0x294c26049899606 0xfe4634807100ca 0x3ec2084a5387e6 0x1b3c2328845097a)) (q (w 0x2fd40538a530786 0x161c3fd8c5f072a 0xe5405389891052 0x2cf2053c57d0af2) (w 0x20d464b457980f2 0x2c0c4a0857918d2 0x29c53b8c371846 0x33a053c4cd08f6))) (q (q (w 0xbc25240cf8012 0x17244f281d709d6 0x16cc2ab88310b76 0x15e62c9853d0c32) (w 0x1b3e09a86230991 0x23fa4c4c44f1925 0x1fd247fc4cf0c46 0x12b446f801f007a)) (q (w 0x24c4476848d0916 0x1444296871d0e36 0x27ec3f247f588de 0xf242c887fb16e2) (w 0x23fc264881f18ce 0x1fd441186230252 0x31a427584531066 0x1f960b688250afa))))) (q (q (q (q (w 0x39c06982b90481 0x2dc41d1875d1146 0x29dc2c8809d0ff6 0x66413b881f08d6) (w 0x48c63484dd0336 0x1f0c0b687f51046 0x13ac418845313ba 0x13643f28819104a)) (q (w 0x20842118501081a 0x11a45cd48ff8a06 0x48c47f84cf1296 0x1fd44ee88230f86) (w 0x20c463484eb08a6 0x20640b684dd104a 0x108c28084d90fca 0x136641988210a06))) (q (q (w 0x1f0c0ab83530339 0x20cc0fc89dd0eba 0x1f8429587f11032 0x1414220843d0886) (w 0x31a42758453108a 0x220c41288310846 0x1fec621853d0c32 0x319c26c881f0b22)) (q (w 0x1ae20cec57d14ee 0x191c32983230686 0x1c7438d88f71212 0x20cc31885110a5a) (w 0x1fec0ce840d08d6 0x13ac229881f0b22 0x208c41288310846 0x1e720cec4d9014e)))) (q (q (q (w 0x1e4251835d01d6 0x11f41e884891232 0x11ae50888328883 0x2464220849b0299) (w 0x126e03c848907a2 0x4643e189dd1065 0x126c24c8b19166a 0x206414d8079045e)) (q (w 0x6a429b871b08d6 0x13ac27e87a30f0e 0x11a461a86e5104a 0x13640538823033a) (w 0x11ae22988310afa 0x308c1ca85791065 0x14dc38e88f708d6 0x114c23487870352))) (q (q (w 0x11f40ce882509d6 0x11ae26c84fd0f46 0x1104247804f06b9 0xf44244891900f2) (w 0x161c3fd8619072a 0x13642358829186e 0x1184422435d833a 0x189c211819d06ba)) (q (w 0xd762e485b2833b 0x2d920cec19d105d 0x148c4224441960a 0x2844c6446b8a42) (w 0x48c0a544998516 0x13660378b968937 0x2f92291c0eb0eb9 0x164c22245798806)))))) (q (q (q (q (q (w 0x1ae66288652888b 0x1154327843b07b9 0xe41c7464f8a2a 0x14b201cc3dd07ca) (w 0x2ba2372c51508aa 0xcf458a479d80d2 0x184003829b0d86 0x41c2688c988fc3)) (q (w 0x7e4003800d02da 0x12c0308143105e 0x23743e147e59452 0x30dc14d88c31066) (w 0x20c44118a2f0afa 0x3264341882f099e 0x1e8c3618a290286 0x7e402581f100c2))) (q (q (w 0x1f9441781f51032 0x266c64c882e83e3 0x18433f81f100c2 0x179c05d41f183e2) (w 0x1fd61e48a848fcb 0x188c15b812f05ed 0x236c59386f49107 0x2aba47fc5110b9e)) (q (w 0x3ec59c494b81f6 0x20bc0538626931b 0x28462d085ec814f 0x2fc2514c16115ad) (w 0x1b0c1b44a2f89fa 0x1b5c36189fc94a7 0x9dc05549fd8516 0x18c427b8c6c84ef)))) (q (q (q (w 0x2abe0e084a0950b 0xb6016842b0745 0x2ba640f80f50f55 0x2c0e092811b0e45) (w 0x23fa564c1df1591 0x12cc1c384751622 0x1cec1c0854911b6 0x1ddc3bc872f136a)) (q (w 0xf541d785390a22 0xe1c00c4b058b02 0xe0401d847511fe 0x285c46d83ef0966) (w 0x14441d78b050b02 0x1bac4da87770e5e 0x6629c87790e76 0x159c2b18a1318e9))) (q (q (w 0xb940f643ef936a 0xb0400e80bf061a 0xed424686f70c8e 0x15a423788df09e2) (w 0x1444318813b18ea 0x26d43bb88f71262 0x763bc83ef0e76 0x15fc2b28a13122d)) (q (w 0xb9415e81ec8ac7 0x191c1c480bf061a 0xed42a4848d0dee 0x7423788df09e2) (w 0xfbc2b18c750ad2 0x24c428886310276 0x26d43bb88f70e5e 0x7629c87790e76))))) (q (q (q (q (w 0xaf41c4817101c1 0x1bdc2458647017e 0x237c27883b5091a 0x31d42b6846f155a) (w 0x26d43bb88f71262 0x1dec39087790e76 0x13c45a241ed8a72 0x7b42bf891708de)) (q (w 0x24c42888631003a 0x6200ec77711ee 0x4ec2ae801d1182 0x102200cc7790e76) (w 0x278a00ec621078a 0x7b60e8855304b6 0x301c2ca861b0a7a 0xaf630d853d03a2))) (q (q (w 0x2a5a172c31312e1 0x186c06582e501a2 0x25c40628a968197 0x32c30b83170636) (w 0x186c157853d0c42 0x7f40f682408197 0x346065861b0a7a 0x34415780c505ed)) (q (w 0x96c16c40c58c42 0x7b630d81d10aa6 0x3140f683310481 0x188406580d10ae6) (w 0x2a3a062c2af0a7a 0x186c0ea8c17173e 0x9042438a9a8197 0x2e7c2e4840d05b2)))) (q (q (q (w 0x75460b85530796 0x2aca068c61b000e 0x31415e87271412 0x32e29e82af0196) (w 0x107c10080d106ed 0x14f431085730ae2 0xdd2068c0c5055e 0x155c0188b9f003a)) (q (w 0xabc29e81d103da 0x1ea2018c0c50c36 0x14f4310820114ae 0x176c2a841ed855e) (w 0x14f40f68375057b 0x2bac06880c50c36 0x7b630d86da81a3 0x11f41cd8c81001d))) (q (q (w 0x13417d831b0c2e 0x186c157856f0796 0x14f459781ed0482 0xb662ea862101a2) (w 0xb962ab898b06e9 0x8041728b190579 0x186c29e82d90aee 0xb6631080d1018a)) (q (w 0x8041bb81d505c9 0x186c29e85730ae2 0xbee31080d1018a 0x15442ee84d107e5) (w 0x7460b839506ee 0x14f406882fb05b2 0x23a2068c0c50c36 0x34406282e51632))))))) (q (q (q (q (q (q (w 0x102216cc61b0a7a 0x2a172c6210792 0xaf41ba839f0baa 0x7f401882410c7a) (w 0xabc31085770ae2 0xb9416c80c50c36 0x30aa15ec53d01a2 0x155c1cf800b0c7a)) (q (w 0x1884018837703aa 0xb64062861b055e 0xaf41e3853d05ca 0x2802018c59301a2) (w 0x31630d8a090cda 0x1562068c125150d 0x3741c542bd805a 0x23dc4d342d9945a))) (q (q (w 0x3ac07d840a85f7 0x9be15a826e861b 0x1e43fc82f1045a 0x3132189c59d082a) (w 0x13445ca43178c3a 0x3ac07d886c8637 0x18641ca835c8663 0xfcc1e781d686bb)) (q (w 0x25ac1ca835d0cee 0xfe21c4c4d10a7a 0xe2e1bb83750b32 0xc4a1cfc46507f9) (w 0xc2c368431383ee 0x100c2038524876b 0xfbe08f8c4e879f 0x10e42e1838707b9)))) (q (q (q (w 0x17ea1c3c5ad0d5a 0x19941c38439006e 0x12cc256847508ee 0x197c1c6874716c2) (w 0x2424476865b0cba 0xbe41358b60806f 0xe362cb8c42870f 0x25721eec12918f9)) (q (w 0xae451444098c3a 0x102e1aa89808573 0x104a20ac2390fe5 0x1864507441385fa) (w 0x10e601f8c78883f 0x2aaa23bc135127d 0x17fc50144878b26 0x3161aa80c4895b))) (q (q (w 0x13e22a4c2fd188d 0x4945f344f989ca 0xb6619682d88aa7 0x28da1dac5ab0769) (w 0xa8c0aa45638b5a 0x159617e86b082ab 0x10822b3c1211641 0xeac28744218852)) (q (w 0x143e1c1892e8853 0x198a144c2370511 0x186424e436f86de 0x15a626887de893b) (w 0x212175c58905d5 0xbf400040858346 0x1609d80048003 0x231a0d1c529103d))))) (q (q (q (q (w 0x1f4a294c8870b0a 0x22f22b7c7d50afe 0x2fea2edc8c70afe 0x292c1a88a090fae) (w 0x31445f435183ee 0x228a2eec57d06a2 0x210a2ffc1c7115e 0x309231ec8390b0a)) (q (w 0x14f40f681cb0e96 0x136e1c884da83db 0x17b42b9826d0405 0x9b62c388c68407) (w 0x2052331cc3b16c1 0x1ed2358c8bd0b1a 0x2052368c7ab0b0a 0x207a36dc8870b22))) (q (q (w 0x1fea37bc8390062 0x1bdc2c887fd0062 0x1ea631388848e8f 0x1f4e44885871009) (w 0xddc1bc8be30e99 0xbce50482f28fbf 0xb623f9c1a90f19 0x49c3ac48af983a)) (q (w 0x165449e48c1823a 0xb4247fc61f0a7a 0x5c171492f81f2 0x272410985af0036) (w 0x14e415181e504ca 0xf9c1014017837a 0x187c2b881d50396 0x164c2d981d30a7a)))) (q (q (q (w 0x188c421401b8c36 0xe841d2855685c7 0x9021d2c619039a 0x18244c083e79126) (w 0x184c15a83e68a73 0xbd415a853887cf 0x1d407e8a688b5f 0x24f627b8a308b67)) (q (w 0x2cdc09e87b50646 0xc2c2b1493f855e 0x9ac21d824d12bb 0x253c47e8b4b0a9e) (w 0x260627886310a22 0x1ed43ca80f5168d 0x269e45681a5034e 0x269c4c08a751275))) (q (q (w 0x18c449f889109e2 0x232428884a9118e 0x1bc646493f915a 0x1d2c3eb8226934f) (w 0x18142d7474b8396 0x32c60f88308b5f 0x161c463857d0912 0x235431386b1102a)) (q (w 0x1f5e5e288488197 0x32e46a88150196 0x8bc4438ae307ed 0x1cc22983d70f8e) (w 0x6a438e8799158e 0x35432c8b591262 0x237c1d48109035a 0x11bc24484a91426)))))) (q (q (q (q (q (w 0x236428886270afa 0x13cc065829b11aa 0x274a4f1c8b30f76 0x1f6c3cc882d0392) (w 0x3540d281a9035a 0x279c32c8a0d1062 0x1c2c47689310e36 0x122425487bb13c6)) (q (w 0x1444313857d08de 0x32c45988d511b2 0x212417f88308cb3 0x176a4e9c12101fe) (w 0x1fbc11781f7039a 0x1a9c08d872713a2 0x123c53e47ef8afa 0xcec17686fb03be))) (q (q (w 0x20dc1a588310ed2 0x274c3ed87ef1092 0x122425481ad0212 0x32c14d85110c4e) (w 0x1dec38986c50cb2 0x235446c862b13be 0xbfc42447ef9166 0x1c9c418822d03ea)) (q (w 0x3cc07380f513a2 0x189c2be862b0fde 0x1964065829b11aa 0x2aec46185da8fdf) (w 0x8b40fa81f90fc2 0x39c07a89d10e4e 0x237c0848b71035a 0x32c14d86590fde)))) (q (q (q (w 0x122425488d90a22 0x2354313857d1166 0x19660e6822e8197 0x8f23f0c3cb16ad) (w 0xf5c297423d80de 0x24c4476871d1426 0x284a3f7c5110dfa 0x122c1e983db126e)) (q (w 0x1fbe288846f0fde 0x225a2d4c11b0b51 0x1d9241bc0cb01e2 0x231a461c031055e) (w 0x236446185111722 0x6a431783011092 0x32c58687990fc6 0x14c36d8887102a))) (q (q (w 0xa3c21780b68f33 0xf8c1be84531836 0x9cc42b86e707c2 0x231c17883af03be) (w 0x236446180c50a22 0x14c36d88871092 0x2c34159876508fe 0x1c9c2048a510516)) (q (w 0x50c3cc805b00ce 0x32c44b814709a2 0x2f0c3dd88371166 0x225c0a384d10db6) (w 0x235441b88150196 0x252c30a8a648517 0xc0436d862e851f 0x10be1578849102a))))) (q (q (q (q (w 0x10bc0828a5d1179 0x221c41b80cb112e 0x10be2d48848820b 0x10bc180851d11b1) (w 0x2054082882d0fb6 0x1c9a082c28b106e 0x13445508b7d1762 0xa2c08288d48517)) (q (w 0x41641b80cb112e 0x1c9c23e802f02c9 0xfe423083c510be 0x134425e823d07fa) (w 0x186426d839512d6 0x161c46380cb112e 0x15f435886db102a 0x8f63eb881482cb))) (q (q (w 0xe4423284cf07e5 0x217c24086de8517 0xf04222823d0516 0x161c4638165114e) (w 0x20542be86b10db6 0x49c08e872682cb 0x2afc4758104847b 0xa3c11e882d114e)) (q (w 0x3f40a38bb1029a 0x2ecc40a428f8c3a 0x2354268888701e2 0x41430e8275051e) (w 0x3f414784cd114e 0x29f40f68528820b 0x8f434242758afa 0x41444b80cb114e)))) (q (q (q (w 0x133c03c814d01f2 0x41444b80cb114e 0x41413a8626820b 0x11cc3f4410591aa) (w 0x8f6249848d08e2 0x41608281650c4d 0x265a0b2c1271741 0x41446a4275855e)) (q (w 0x208c018889e820b 0x824181858718e2 0x10be0fb8c20851f 0xe1a2d4c0f70299) (w 0x5945d6462f8a22 0x6943d18c77099e 0xeac58b4685903e 0xe761ce849e8d63))) (q (q (w 0xe4a36dc5bd0a7d 0xf0c3db875d08ca 0x13045b5848309b2 0x103428043938986) (w 0x18640e9440d8806 0x1d963a386268987 0x137a3cccaa5105d 0xf041c9828b08d6)) (q (w 0x19dc2ca8129099e 0xa2e31087990a7a 0x13c40d3898113e5 0xd5c4d6439388de) (w 0x2a41c987c30242 0xe4e41188330f0e 0x4841ad82590acd 0x1d43e380b90156))))))))) (q (q (q (q (q (q (q (q (w 0xa2c1c98469053e 0x18842ae8677165e 0x14f400e8821104a 0x1d9441887990b2a) (w 0x20bc10482dd0f32 0x20bc1ae8746803b 0x7410482dd0c4e 0x20bc1658aa5105e)) (q (w 0xe240ce881c8517 0x29c5d3857d0e8e 0x2b143cc80fb105e 0x82431082dd0516) (w 0x1b4217401d803a 0x1fec5d3857d158a 0xf9c53b419d803a 0xc4c12387f904f2))) (q (q (w 0x1fec5d3857d033a 0x2f3a00ec82f003a 0x1724508419d81e6 0x14b420c8642848f) (w 0xc6c291427989ea 0x2b14565428b966a 0x207a189c4d1106a 0x20843d183130e0a)) (q (w 0x20a427584f109ee 0xc4e4178831003a 0x20bc00e87051051 0x2b144b7875c86bb) (w 0x1fec14d81f10f3a 0xd7463b86270b0e 0x69c0d287870f46 0xc4c296853108a6)))) (q (q (q (w 0x144c417801d1052 0x11bc33188328627 0x12a441885691042 0x20a42c387fb186e) (w 0x207c1aec82f003a 0x23b448487050c4e 0x20a428983130e36 0x153a189c82f003a)) (q (w 0x18c428b8b4b17d6 0x20c414d84f11066 0x7441485870ff6 0xc4c41180a71042) (w 0x69c3138389905e 0x1a141c44393905e 0x7441487050c4e 0xe4c41783131046))) (q (q (w 0xa7c234805e8627 0x4d42d7847680bf 0x19621c4c3570c46 0x24241ae439380e2) (w 0x13dc323876711da 0x28fc19186c30f46 0x181c29c889302c2 0x182420582f50bfa)) (q (w 0xe4c3ae82b70256 0xa6c1c488230a22 0x1c1440f83570c62 0x1fec0988c370afa) (w 0x20a441886270b0e 0xc4c3e1882f003a 0x18aa00ec8251066 0x20bc00e87fb156a))))) (q (q (q (q (w 0x4c65bc8ba48257 0x1b144da890505d9 0xd2c189c77d0ef2 0x42409887c311ea) (w 0x123c145822f03be 0xa6c2e9891900f2 0x20c41e8801d1032 0x29c41185110912)) (q (w 0x4c609585a5104a 0x81c1cb8395190d 0x7c4247822f17b6 0x24642d2801d0536) (w 0x4c403c848907a2 0x2e92098c0a70256 0x6b4413829b0726 0x123424580d50a86))) (q (q (w 0x13c43b386fd13ca 0x189c2be846f0952 0x4c441088dd0f86 0x206441288310256) (w 0x18aa103c82f003a 0x11bc28882071726 0x18c4417801d1032 0x20c441281311042)) (q (w 0x153c0d38684840f 0x126c3e1834b0a2e 0x7440c8079099e 0x13c431883d10256) (w 0x20c441281311042 0xd02098c2071046 0x21142ff83151662 0x2d3428484170336)))) (q (q (q (w 0x20ac2b1865b16c2 0xda409888251036 0x81e09588310536 0x119c2e685c70bd9) (w 0x2a4284846b16c2 0x8ec18a81970336 0x1b94103824317ae 0x1d9c3b789090e42)) (q (w 0xc8c41886310c8e 0x187c222853d06d2 0x29dc63385850536 0x4c440f88250afa) (w 0xd0c09581f1014e 0x1f0c0918349068a 0x7441788190696 0xd8c12f4207974e))) (q (q (w 0x17240e388a3005a 0xa743c3428b8536 0x2774055845308ba 0x16d45eb87c30476) (w 0x209400e88190516 0x4ac0f88131103e 0x282c4f4429d8a7a 0x23d44ee877707b6)) (q (w 0x8bc017896486bb 0x7cc0398b6d0d86 0x67c0cd85730eb6 0xbe432885090b9a) (w 0xc8c32387671212 0xd743e1812306d2 0x207c4128631053a 0x15f410380a71042)))))) (q (q (q (q (q (w 0x4ac00e88190536 0x319c29e84450c3e 0x20bc0988ba714ee 0x13c4418402f9062) (w 0x29c412802f1042 0x18ac17084b2805f 0x13b44ff40a7936a 0x300c2e6891f0bda)) (q (w 0xd24053876d0ef2 0x50a103c6310a22 0x12cc3ae810901d6 0x1de44da805d00e6) (w 0xf5c3c3820705f2 0x114c22e845908aa 0xa6c288881b1056 0x29dc1c685850afa))) (q (q (w 0x208c41889771042 0x209400e8819005e 0x2e9c633812b103e 0x12ca02ec131105e) (w 0x1bca103c3df0e22 0x90214ec2df0956 0x98409f860d1676 0x77c0d7867f0aee)) (q (w 0x1a5c14e890505da 0xeac1d880030d5a 0x12841be82070752 0x3ac23f84a50f46) (w 0x1d7427584ed09ee 0x1c840f88279158e 0x1b1447b89b50dd6 0x1df43bb87790ef6)))) (q (q (q (w 0x206c41582f90c56 0x15f431885110412 0x224c1c685850b16 0x18640958c670a7a) (w 0x25dc4108ba714ee 0x20c440f801d1032 0x4c40178823105e 0x820d7c05d104a)) (q (w 0x93c33d85cb01ca 0x1a8420084f70496 0x9e432386450d4a 0x1dec48488f70e42) (w 0x206440d882b0eee 0x23ea010c631003a 0x247c2b184f50b82 0x206c41580211806))) (q (q (w 0xd241a286310a22 0x14b2010c01d1032 0x84276847517fa 0x7c4191875d017a) (w 0xa6c31885110fee 0x14f4449838d0b0a 0x29dc30c812b18ce 0x20bc41889771042)) (q (w 0xd2c3e1805d104a 0xeac00e8819035e 0xf4c01788230762 0x4c440f8ba707b2) (w 0x1b0a010c82f0c56 0x10cc14d87f70512 0x13b427b891f0f46 0x1de456382791806))))) (q (q (q (q (w 0x84053876d0e3e 0x6bc1a583490f86 0x186429e889300ba 0x15f453b8c670b0a) (w 0x18c44bb8821174e 0xbc41185111062 0x206c4158131103e 0x20bc412801d1032)) (q (w 0x10c200ec8330256 0x1a0c0a3402184ba 0x17622483cc805f 0xda4053ca470cd9) (w 0x22a439e8ada81cb 0x30a42bf889e8257 0xc12098c3330c4e 0x9ac1a582350d8e))) (q (q (w 0x27c42a7824d0652 0x694430894f0c56 0x13c445486311142 0x1e420d7c73d0f9e) (w 0x69c33b845317be 0x20f4095860113ba 0xbbc0258343066e 0x6b41b489a9113e)) (q (w 0x189c07a857f098e 0x1fdc3e781af0f5e 0x266c2d284e90262 0xaec52e887900f2) (w 0x2294454829b0412 0x414078888b09e2 0x31fc117404b9136 0x22742ba81cb0b42)))) (q (q (q (w 0xb6a025c29b0096 0x267a095caeb07ba 0x19b400e41318c62 0x19b40e882d0835f) (w 0xc420f8c3590b6a 0x81e31c82a9068a 0x93e3d684f11611 0x13dc144c4f3112d)) (q (w 0x27f4488424f849e 0x13f4515429d8d86 0x5e45bf86c28553 0xb7e372823c82f3) (w 0x1fd2188c3590d85 0xabc5f04329824e 0x279c2f889c6866f 0x14dc38e8931065a))) (q (q (w 0x32c44b435989e2 0x18bc1da435d914e 0xe4e278848c8713 0x27ba1cbc6311215) (w 0x326a1d8cc2d1256 0xf43bf43cd8a22 0x153c195832704d6 0x253c47c80d901be)) (q (w 0xf344f986311692 0xf4e278846f0a22 0xc8c19d824f1691 0x28f2127c4a906ba) (w 0x2cca1ecc61d1442 0xcc510863f0856 0x47408b441985a2 0x1e4570442b81d2))))))) (q (q (q (q (q (q (w 0x11ae432874a8863 0x148e0cd844d032d 0xfd2153c2a70dc1 0xbc22a1c04f0082) (w 0x2a4201fc041007e 0x21e43e5856788de 0x13cc08481290242 0x16be40186268ad3)) (q (w 0x170616e88af0dee 0x2864353806d06ed 0x17044fd859b085e 0x189a2e0c7ab110e) (w 0xa2e14585cb90fa 0x102c642848905ea 0xf9c2e545d38c46 0x170420585d30c0a))) (q (q (w 0x174e3df86268b97 0x1b4a2e5c5c10b96 0x1efc0d189e713f2 0x172c43c862708de) (w 0x15a42e088871112 0x39c0d641a38f56 0x1a9c4ec8bef0e32 0x134c313857d0f7e)) (q (w 0xa2c1b445698912 0xa6c20586c3190a 0xa2c3df87a88517 0x12242b486230252) (w 0xda20d1c87b0346 0xd5c090835b052e 0x200c60f87468517 0xd6e3d481a305ba)))) (q (q (q (w 0x1a9c4fd8b2b085d 0x68c3d4857d06b6 0x10bc3538b2a8347 0xd6e60f89fb0b36) (w 0xc8c2b4c4f7169d 0xc5c09e87ab0f96 0xd6c00e82af166e 0x18840d1887710f6)) (q (w 0x174a18bc889110e 0xd6e43b801d01e2 0xc5c0d187bf0cfa 0xe945f785388b83) (w 0x13dc3d580f7066a 0x25a19ac61909d6 0x317403987c701f6 0x148c0cb81a9008a))) (q (q (w 0x1f2c36183150f56 0x6242e3840b0a72 0x12cc2f682470212 0x2b1c2e6856108a6) (w 0x24243908c0305f2 0x2d243b3876f11da 0x21f430c83350c8e 0x21e428886270afa)) (q (w 0xda448a83230fce 0x18c414d887f05ba 0x2cb2022c8871112 0x13b404cc0990e8a) (w 0xdc4298818f0866 0x34c24b81a7029e 0x23438c8acb0f1a 0x8bc014842105de))))) (q (q (q (q (w 0x183c308899904be 0x224c0e388a30b92 0x30f4293861907ce 0x189c3f3857d10fa) (w 0x23dc390823104f2 0x1dec07b833d0d16 0x194c3d5877d0eee 0x90c3e58517121a)) (q (w 0xd0c504835706aa 0xa6c4448631008a 0xc5c443835b0b82 0x220442681a310ee) (w 0xadc0af404590f6 0x1bc43618a6c82bf 0x11ac4a441a3851a 0xc5e19d8aec848f))) (q (q (w 0xa343788a590971 0xc5e1ab833b062e 0xc5c3da8a6f0f41 0x199218bc01d0062) (w 0x15141024335869a 0x112c3ef811706b7 0x15e41d34117899e 0xb7408b8b5b0a86)) (q (w 0x4a417b8a93099e 0x24ba1b8c2af0c46 0x118426f43a5839e 0xb7408b83710786) (w 0x4a417b8a93099e 0x87a08bc2af0c46 0x2d6c25f437197a2 0xdc42a785090fd6)))) (q (q (q (w 0x4f41d2811709e2 0x32143368343018a 0x2b744d28a9305b6 0xabc3118129099e) (w 0x161c49f41178c62 0x1b54182834f051e 0x8d4313862b0d92 0x9ac1268a970cbe)) (q (w 0x27c41a1830b0b5a 0xb742a78b5f11fa 0x45c147c631003a 0x13dc0174305803a) (w 0x26941b8830509e2 0xbe00e81170e7a 0x216c19d81ad1599 0x13c427b86830f5a))) (q (q (w 0x1e12182c01d09d6 0x1f040d387931506 0x2d1c10f885b0c4e 0x1eca1a7c2af035a) (w 0xdc63e0858d034a 0x26242278a870bb1 0x189c2be85ed04f6 0x11a43e380b90042)) (q (w 0x3d40a0821f053e 0xc14147834f01f2 0xabc39e802f09a2 0x392010c01d022e) (w 0xbe14f846900ea 0x161c18b81a90f29 0x18ac205809f0eea 0x1e52072c01d0cda)))))) (q (q (q (q (q (w 0xc5c0d487850b0e 0x270414b829b03b2 0xb6c0728369154e 0x396313801d06ae) (w 0x13c427b88cd0609 0x394147427b89d6 0x17f413d802f184e 0x45c010835705b6)) (q (w 0xbe022801d055e 0x1424288804b0ab5 0x7408b8021005e 0x19b41b44021808a) (w 0xa6c24781ef05de 0x4c2788566805f 0x4241ee8b030f92 0x39608d81250242))) (q (q (w 0x11bc4478a831009 0x13dc3d6427b91f2 0x31c4313428f89e2 0x186c147827b05df) (w 0x1cf4157813d12e2 0x93c27584f884f7 0x1eba127c3231692 0xcec19187cf127a)) (q (w 0x2bac1b8809e860b 0x16cc07286270c56 0xcec182824f043e 0x27e090873d0c62) (w 0x9ec1b4829f043d 0x3e449781cf1412 0x4f4090810901ca 0xe2417c40e5855e)))) (q (q (q (w 0x23dc3bd89e50c8e 0x18c4259870b13be 0x16641fb83a905de 0x764102846500de) (w 0x8e411d850105e6 0x2b0c0be8c9109ba 0x10642fe82d109d6 0x216c47580f5047e)) (q (w 0x27c09e80e502da 0x49408d873d005e 0x45c01081090242 0x741578045020a) (w 0xc440686268043 0x2534313402f9206 0xbc2d283510862 0x27e2d28c10805f))) (q (q (w 0xba072c35b0fbd 0x8600e80450042 0xbe06285dd0869 0x15f445f82471015) (w 0x292c0188434808b 0x189c017c02f008a 0xb0a010c01d0042 0x1de433989b50a8e)) (q (w 0x2d02022cc030efa 0x25e40d941179562 0x2d2c08241b3837a 0x6a454241cf8646) (w 0x93e648817c8477 0x2bc213dc9c30e15 0x14aa177c46f0a22 0x158a179c5d5078e))))) (q (q (q (q (w 0x2574323430584d6 0x1dbc17c8c03070e 0x16fc37e89831212 0x11bc22a8afd13ea) (w 0x13c4318851105de 0x45601e811485df 0x5f218bc9070195 0x7cc4b0434f9002)) (q (w 0xdc6285848486b7 0xe260058c8b0739 0xe7627686331389 0xba4173803b0009) (w 0xf6400e40058546 0x40c1958b1a8077 0x143c374410385ba 0x48c57942e79502))) (q (q (w 0xf66568801c874f 0x145c1a581a50a9d 0x36406f810287cf 0x2b4c19189e881b3) (w 0x2c1bc441989e2 0xe343f04421801e 0x198a1c6c53d000e 0x122a21ac8ed1212)) (q (w 0x32a232c46f09e2 0x1b5c5b3446b948a 0x122e19d801c890b 0xcec158835314d5) (w 0xd4e4df801c8677 0xe9a24bc9cf1025 0x1bc41b443a78776 0x28bc19e80948777)))) (q (q (q (w 0x1272203c4070552 0x19a224ec4d1072a 0x3d400e415182a2 0xace159801c81eb) (w 0xdca25cc61909c1 0x70c00e44bf8b2e 0xb4e169801c8387 0x7216bc2d70039)) (q (w 0xb5400e42db85b6 0xcce199801c85ab 0x7219cc3390039 0xb4400e40fd81fa) (w 0x41e15d810685a3 0x72074c0e90039 0x187400e40f981f2 0x13e630d801c89c3))) (q (q (w 0x720e4c1c90039 0xaec1a042af855e 0xac6158801c8683 0x720e5c1cb0039) (w 0x75400e41d183a2 0x75e15d81d683ab 0x7720edc2bb03b5 0xb3c00e41dd8576)) (q (w 0x14064c8801c859f 0x72274c4e90039 0x26c400e4025804a 0x149e474801c8a17) (w 0x2aa2298ca790039 0x2b4c00e45398576 0x151e55f801c8a87 0x722adc91d0039)))))))) (q (q (q (q (q (q (q (w 0x25c400e4567963a 0x16ce550801c8b33 0x722e0cadd0039 0x2df400e45cb9226) (w 0x1396272801c8ba7 0x722ecc6fb0039 0x2f0400e45dd9442 0x112e225801c8bff)) (q (w 0x72303c6670039 0xfac00e43e987d2 0x14ee29d801c87d7 0x722bac5750039) (w 0x13bc00e40f181e2 0x183e57d801c89df 0x7230dcaa70039 0x8fc00e461d9526))) (q (q (w 0x18ce37f801c847f 0x7231cc85b0039 0x204400e463f95c2 0x3b6076801c8cb3) (w 0x72331c9690039 0x3fc00e44c7898e 0xdce1b9801c81ff 0x7209ec13d0039)) (q (w 0x2ed400e466790c6 0x1026204801c8cd3 0x72336c2bb11c1 0x31400e44ad895a) (w 0x7b60f6801c818b 0x721a8c3510039 0x6c00e40318062 0x9d613a801c8037)))) (q (q (q (w 0x72082c1050039 0x219c00e467b925e 0x4ae095801c8cfb 0x7219bc3370039) (w 0x12c00e4247848e 0xbe017801c8097 0x72053c0a70039 0xe9400e41f183e2)) (q (w 0x10ae215801c874b 0x7204fc09f0039 0x73c00e44318862 0x106620c801c839f) (w 0x127219dc33b0039 0x12fc00e42bb8576 0x6560ca8276803b 0x9de4528a8911ad))) (q (q (w 0x59a24ec2a31235 0x12640d7416789ba 0xa345948c7a8933 0x58c12080970ed6) (w 0x256c303831502ae 0x108c3b5428d90da 0x1b4a25fc4d7062b 0x12ca26bc4f70a66)) (q (w 0x242447682ab17ba 0x13761968a8c8557 0x2ec408d80731739 0x249a299cb47029a) (w 0x11bc49983db07ae 0x181e06584f10c4e 0x69c3af89d90f09 0x14cc084811b11f2))))) (q (q (q (q (w 0x144c25481471762 0x1e8419087b28a67 0x1fbc01746838da2 0x189c2378855034a) (w 0xbe06584f10a26 0x12a426985330d05 0x13c430380d5005e 0x1224065846f0a26)) (q (w 0x189c2c5859107a2 0x22ac19088ac805f 0x12a41e8802f1012 0x189c2c2858b0b22) (w 0xf5c15f8c9c805f 0x181c18f86310c56 0x1ff428981ed1096 0xbc43a863d107e))) (q (q (w 0x189c2be85910b0a 0x51a017c0cb07a2 0x1aa42f08b670f16 0x1e5c1008a41053e) (w 0x69c2438c8f0ae2 0x28cc1e983a90f72 0x164c01888d7063e 0x232c06581870a7a)) (q (w 0xc86462862110d6 0x22ec06582ef11ad 0x122425484d30642 0x6940e7432187a2) (w 0x18e42cc88d70f72 0x1e5a243c2af09f2 0x5343c5853500ce 0x1c6c48380d5028e)))) (q (q (q (w 0x236c38588ed1262 0x122428984d30642 0x32c23784a907a2 0x8fc3dc43219162) (w 0x15c627584fb0a67 0xbe0178321108d 0x229431180c50255 0x203a095c847005e)) (q (w 0xd0c46a88b109f6 0x4a446b862305b6 0x1ddc5d788b08643 0x41427586310a86) (w 0xe0c19087b9047e 0xb6c1a1861d035e 0x82409488d70c46 0x287216dc8bb0b1e))) (q (q (w 0xf9420684530156 0x50c029804100f6 0x9d430e83d1047e 0xabc3118129081e) (w 0xc860d28bd8847f 0x1c7411f87b91162 0x290c2b885430dd2 0xb6c06a8659020a)) (q (w 0x61c24482090b1e 0xe9409588bb0706 0x188c30e81af081e 0xbc452812911ae) (w 0x1962095c847055e 0x1a540e1886d01d2 0x6bc1d2812b1026 0x188c094861d081e)))))) (q (q (q (q (q (w 0x211c157802f114a 0x1aa442987b88257 0xbd41a1814701aa 0x235c45885170c46) (w 0x8fe094886d056e 0xb6e28b80dd10a5 0x8dc05583151439 0x10fc2268a1c862b)) (q (w 0x61418a83c70992 0x50403d815f011a 0x21b424181290c46 0xc56354814282bf) (w 0xb6c3dc833d02be 0x22c417a834311ae 0x220c102823f030e 0x21b415b840f046e))) (q (q (w 0x302a0afc1290c46 0x50c48486a911ca 0xa5429a807b0e36 0x103c11c815f15b2) (w 0x145c31182f50686 0xadc46b83d11162 0x23520afc12910da 0x14d438d890905f2)) (q (w 0x1aa40a180730f2e 0xd0c0af82db0f72 0x22c428b862305ea 0x4a443682b711ae) (w 0xd1c192815082bf 0x26c2fd80b10962 0x17e42f88473070a 0x24c44f38493047a)))) (q (q (q (w 0x1c9438e871b0cf2 0x37422e85170a5e 0x1e5c46b805909e6 0x8c40a1881300b6) (w 0x12240b681a5020e 0x2c601a800d10d6 0x1c740de858f0a1d 0x9742ac852f1176)) (q (w 0x6040be83a309d6 0x69c27185790cda 0x10c3cb84c908ba 0xf44244814100b6) (w 0x145c409800d030e 0x13c446a41079162 0x145c0d38adf02a3 0x138c25f8182847f))) (q (q (w 0x2ec50280490992 0x1e5c56c808d0166 0x41c0a180d5047e 0x28243028613067a) (w 0x12dc17882f70686 0x4a40c3862309ce 0x57c2a988b1001a 0x1e5c56c8a8a8093)) (q (w 0x54411e41078472 0x26ec38e8931075a 0x11740d380590a6a 0x32142c480d5020e) (w 0x1040fd88c50286 0x145c02480470402 0x2c43dc80350c46 0x204c094815f1162))))) (q (q (q (q (w 0x1f943cb404991ae 0xd0c112823f04aa 0x297c52a88d701aa 0x8c448a82b5190a) (w 0x1a5420581f51172 0x57c00688b10092 0x612024c1290c46 0x2c611c833d049e)) (q (w 0xc8c46a84f10c75 0x282464282f11352 0x1e5c01181a70162 0x61c35483090286) (w 0x235a011c0070012 0x8c3dc88d51466 0x12409486231162 0x25e449889b28047))) (q (q (w 0x211c01188a48093 0x21b2011c8cb005e 0x52c0a6812701f2 0x1542017c4ef1172) (w 0x2c61c885c70b3e 0x41e03184cf16f5 0xd620a8c4f11135 0x15f4117415f8352)) (q (w 0x7ee15982d48307 0x18ac180804b100d 0x82118c83d114a 0x2294018889f0e0a) (w 0x3dc5ba42318462 0xefc1868a68847f 0x12f426c84d107ea 0xfd42ca8a49072a)))) (q (q (q (w 0x11ec268839507fa 0xaea127c4bd09b2 0x136453442558b3e 0x95612a84bd092a) (w 0xfe4212843d0841 0xe5430c85a3126a 0x136423e861109a2 0x95612a824f097a)) (q (w 0x139421184610841 0x12f423e824f04aa 0xfcc0318376849f 0x12f4436425587fa) (w 0x1864268824f1342 0x18c11083f884bb 0xe54268859f04ba 0xfe4027848e8443))) (q (q (w 0xe5426880630b3e 0x93c2858221183e 0x1412027c39509a2 0x954211804f0822) (w 0x8fc20f89a10b3e 0x186425e84d1049e 0x134637404f872a 0x77c0f28bbe8443)) (q (w 0x23b42888944847f 0xac41dd424f9212 0x132401a8b5c84ab 0x157425483a9071e) (w 0x49c0a1425d8c3e 0x75433d42bb80b6 0xc3601a823c85b7 0x140c0168427069d))))))) (q (q (q (q (w 0xd1e5c6823c864b 0xd3e44284b51149 0x125c2be837314c1 0x27521acc8770b22) (w 0xd24479890904d2 0xdce4bb80ca84d3 0x2b5a1c7c5811615 0x2d4441d439582ae)) (q (w 0xa3c14487ba8777 0xefe50a883a8513 0xf1e42489e51095 0x6121f2c1a90c95) (w 0x23dc4714325864a 0x1d6c0cb43f39262 0x26c0c743f58a46 0x634329409b8a3e))) (q (q (w 0x8c40258c70831b 0xffa025c8a50c4e 0x172c1ba88c10786 0x183c02786670b66) (w 0x8c623d84cd0a4e 0x133407e84e1022d 0x45e025823108f6 0x122c19981670bfd)) (q (w 0x14ec27085dd06ea 0x3f4266854d0a4e 0x133407e8bb082cf 0x59c1d081168463) (w 0x45e02585270462 0x5321fec22f092d 0x29cc45843ff81f2 0x1bc206c49710f6)))) (q (q (q (w 0xffe00483ff0b6e 0x3e416881d50599 0x754036886e859b 0x189c45584970afa) (w 0xb340d78a5d14e6 0x7561ff892d1162 0x1d5c24b81ed0e2d 0x15f42c285910b16)) (q (w 0x22aa166c62703db 0x16442c584970ab6 0x122c16843ff8c4e 0x24b407483fe883f) (w 0x12c0ea875909de 0x7445541d59162 0x16442c588ad092e 0x184c16a401d8b0a))) (q (q (w 0x2ecc24b43ff8c02 0x22c443d814300c2 0x21ec00e86268843 0x31ca00ec1651162) (w 0xb3c0ff840d00c2 0x594210801d035e 0x7fe0938567107e 0x1012206c29b092d)) (w 0x22c40b2887b03fe 0x10160fc867e83ff 0x752210c1cb092d 0x760258117003a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,30226798351064124178899015),(2,6287759928510736232138759754465301),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,2576123542325499870564838168502313),(12,948327659004351385512732008535),(13,589330793846625478553500041268),(14,103360536166452),(16,100613434703924),(17,4427601423794417606687),(18,103363288014900),(22,116561655931021),(23,972895728354394164),(24,127008962437172),(27,2531928083851478387790137178115815679361680102771778764844),(28,6653437518339196800118881595760708),(29,65289927318511755197464628),(31,104465886683271),(34,21104030006662124245108999512140455972),(36,126033911278573611454472212),(37,14362001460),(39,15369674953),(40,6235476935654773530676),(46,126457260597391),(47,110511590088839),(53,7674750854955835465861),(66,386578382959305066761281567924922548912145),(67,14315015698960621871108),(76,34712057827480193221319086663090532467538193948687),(77,708140088780875086135868735505),(79,110512529809460),(83,7674696802413652803636),(88,1099004218328064201),(90,1720444882952609847),(96,314474552378751811843661570103),(97,10404368998033204142103),(98,125906900672564),(99,12618009843415648755743),(101,8322211925),(103,69823915677937673894011027),(104,127005875388551),(108,2535563669436711720926666868187157),(112,1918587496001439842308),(114,4381532849360596184360135466975286),(116,10000425012),(118,6936691930377273630772),(120,14295572532),(122,10537312308),(124,10000310324),(126,14295408692),(127,761195758737326132),(129,2535563662182935433296210846433284),(130,1015860),(131,118210990080135),(138,25692293347692855668432917),(139,117104431513652),(149,4427601423794417598495),(150,65289927277984856847450232),(152,314474552489270128005286756381),(153,74357461301979076927676551),(157,67),(158,117110606282804),(168,963839045975851093),(170,886454532439467932373360123908),(175,37782510914157413711192081),(178,14430052487),(179,968391026866683956),(183,93091014604860055328292869),(188,57430950017113410491261069),(193,792726454156722281),(198,314473645684251962642765398038),(200,66497967581804913314947220),(202,927846536733384838),(206,972863841242325125),(209,990889235472162964),(214,963886879832457364),(215,12685000756),(216,8120606761),(217,69290471945256019351160633055429173289),(219,8376949633909195151592244694401028),(220,2535603289261842429467073706270749),(223,257519336601526065335468851208),(224,119311306784854),(225,95119098552372),(228,92919806599220),(229,125905424130100),(231,57126430886685695610716191),(232,125905692565556),(233,1099008066954502308),(234,73673722216500),(235,774711505958502453),(237,1026913085091250229),(238,1026915284114505781),(244,38387896242220013063675951),(246,44130736737887397350023220),(248,1031429328699818036),(253,1098981673104728116),(255,7933054819278774861876),(257,4990062093292194452270971035762856),(259,15385156547615750807578),(261,31133566511758590756855849),(263,1040433780048076967),(267,115465033918169381509677135),(270,126455716831369),(271,711654512695975969),(272,9076694405056833142919),(280,118211795279924),(282,1769972931565568044),(285,38388006895683748143276049),(286,841831266642862133021270769670),(287,71939646448099337735315495),(288,12483674284),(290,114861087508177387602190381),(291,1044961019913642036),(295,15237582622516415488022),(296,8560325190828959309989),(298,104466222571572),(302,807206729271473409188224942151),(305,3910970979345800421392),(306,89767428043307229095829545),(308,124826276897675129070723119),(310,1035896092137168937),(311,860288146155643045),(314,968374536339898420),(315,963870386419597397),(316,114860939934234693262360653),(317,1544803399852851260),(324,116558702321757),(325,127006210973855),(326,2341855949491656611587577785938895669753217076),(327,954848891298914397),(334,66497893664223128965972104),(338,11363757331797856657444),(339,15385134050510213914643),(340,8080633274370178130068),(341,8377209640306520280663522527338518),(342,6653432566578965862614287772098630),(343,12282388532),(344,12550823988),(345,12013690932),(348,968376734893375635),(349,118207433285767),(350,604186074244249553108496318605),(357,127005875339414),(358,5387052824449144922164),(359,103914923008052),(360,103365100077108),(361,1098981675118133300),(362,1098981675118002228),(363,1098976176620339252),(364,562996686424023069),(365,125906698936372),(367,58492928148270350067500758414794063878),(369,1112515566226948150),(370,8560329705974398378119),(371,17282012708762051217952512947041632273),(373,255041944922841821394422276118),(375,314474552673940254917353185353),(376,104465886920854),(377,1044962121573064870),(380,1720444885033271358),(381,1878122549037973564),(386,4095636594410694066220),(388,86321730297989),(390,841840031871594702192673103892),(392,105016045330589),(393,115758115607833857006813206),(394,707147613997154424),(395,1531277205459083284),(397,117111478468741),(398,9076897086833086054555),(399,314474552673922235021151223861),(400,12987079838376688607261),(402,64080448024517321302376588),(404,1040450275608510599),(408,117107988676728),(409,12685107252),(410,21103644591356310488466181659103166495),(411,117110270623796),(412,12684992564),(413,1126002721851416628),(415,1711436584052219964),(416,851282595698409525),(419,65969835572562788519445135619644628998),(423,103371053684300245210218518),(424,1044962119425269812),(425,118761551527988),(428,64080447983948087526326324),(429,9076843046387410395305),(430,14363033724),(437,80273342496835),(438,262473514794756239832910438404),(439,119998505593084561550729220),(440,1540284404982276118),(441,4685909891720541708343),(442,108311694327940),(443,109411205955716),(444,116008275722372),(445,124804368744580),(448,107599010100150317097787465),(451,1720444885033271343),(452,65894427121817113412665477),(453,69823435981488475943780484),(454,40878466961411727328514890921005203589),(455,13134568225872584286281),(457,12544348973407935283220),(458,7932901679850490855571),(459,4686036004055584063548),(461,1031444175731146949),(462,4612122919274396909628),(463,8560262140434176311432),(465,954875284611965060),(466,103365703934004),(467,972895730905194655),(472,309521885453296455196713787433),(474,4021673968383801278492),(475,12027736547755672788998),(476,1648378493358686254),(477,954863183070994486),(478,127007486189734),(479,7822239228153448603702),(483,1711467921207427126),(485,963883583378350214),(486,38388006895679902000087060),(487,14967029965),(489,2576175536713696768907899732140064),(490,314474552969101674194794111049),(492,7221379674950059629081201264328756),(494,100615448461398),(498,309517654397557389162361102353),(499,38387896215218206508572701),(500,1031424931324395572),(501,1031424930988851252),(503,87421107708039),(505,15385147566806989971524),(506,7010514936568910889104),(510,1044931881580167208),(511,124807187431476),(512,15053020595190753755202),(514,127004935520391),(515,66196547653035009932132484),(516,117110606028852),(517,100617059377302),(518,1450024),(519,1107986125593870486),(520,120406322233476),(521,3984960646211910934569),(522,95117487751301),(524,1032479775533247790653549084724),(526,1639370194458026028),(527,90170490781748),(528,125905154768936),(532,3579060206902842753046),(533,968384432145850420),(534,3166850113202627131669033295454382120826470417),(535,1044962119425269896),(536,125907571646516),(538,1022576860456655824562393112658),(540,905306547423526928),(544,7261870192367526728186649626689543),(546,127008962699471),(549,81922609545268),(552,1040449725315408017),(559,262470492148165809933201719312),(562,12544348973408069525572),(565,1531271707766267924),(571,118209782366367),(572,716155362873475168),(578,936850986806395013),(579,567031851809728266294341828639),(581,12684861492),(583,13490266278),(587,1376296),(588,62871669742810541799383092),(589,118761685508232),(590,93090424327065744735379485),(591,990910679573102740),(595,115757857240823535854067743),(598,1130528863346294836),(599,1540300897656692758),(604,8523427206229543993549),(608,999917878962077846),(609,1062976521022120100),(611,135802303709236),(618,129661795582611912733114394),(619,314474552489441279634735104029),(620,116011966808201),(621,1099005318041018569),(622,14020088513048594522141),(623,74356907868126719641895062),(624,16443416628),(628,1044930232648269876),(631,118761685409844),(636,16443547700),(640,118757793005620),(643,972864939747123255),(652,12618144960200965808201),(653,421971238626495623837783361260723659489286),(654,572004985190408223),(660,1035937873780482153),(661,1071984270166769830),(664,124807187562548),(665,8412706181896607268892),(666,12986944728737324982289),(668,103915594154037),(671,314470321470415540720478142508),(673,1032498816114906718314271637556),(674,127008023060627),(675,7896012694752540540980),(676,11437553313092724973609),(678,118761685508244),(679,38387896215219308503482400),(681,118761685704839),(682,1062977070777794724),(685,1031417233333706804),(689,4095636594410358423596),(690,257522055762161382530610438152),(691,968378385771446324),(692,4686035998005988155421),(693,15237506058024618049574),(695,8486529181490973843486),(698,125905423982644),(716,1098981675453546548),(724,118761551274120),(727,125357748715641),(728,852064),(729,7969952817075350298676),(730,12819202207),(731,92918531563616),(732,16846110906),(736,118209782210612),(737,1639370194458083372),(738,32039670540121858879045636),(745,118760745771060),(748,1031427680103465012),(749,1035953266943271017),(761,37782326446705681499455508),(763,786488),(765,1787965337157812228),(767,118207835955252),(772,124807321936022),(781,135802303840308),(782,1107986125392363572),(786,314474552489432268587323875345),(788,66527433236521),(790,66527366291512),(791,14093884498192760496175),(793,9076897063189559279668),(794,1711436585125765173),(795,1720444883154198590),(796,125906028044340),(798,8486403093895547002934),(799,1031434826928947252),(804,940872212773717115899065573449),(805,37782916796576829731733536),(807,7748692595648605558154338106941508),(810,63477573991950504935607605853692813374),(811,17614360247762339142214889415664353284),(813,1819512527466643500),(814,1842030525603495980),(815,1783483730447679532),(816,1751958533056086060),(817,761183660283428880),(818,262470492037476332793191841836),(820,73752887513523093794488372),(821,15385147558010427047996),(823,255044061059611542803102113814),(824,69275742871637),(825,3547445),(826,38386973855493776128655380),(827,1108012517094449353),(828,3547409),(830,9002835359620735737908),(832,3350805),(835,3350811),(836,3547421),(837,3547423),(839,3318049),(840,3350817),(841,1071984270166614182),(845,118210252169382),(846,3481897),(847,3547433),(848,14352044320389790793794),(849,14499618272979467206722),(850,2576128490155799620174094440783916),(852,86321663099000),(854,14942340130748496445506),(856,99135754568063921825587208),(857,12986944728738600427593),(860,115465919361883271307444302),(861,8486529194685113376822),(863,3137847),(865,12685000861),(866,3547447),(869,3350841),(870,122610379243678),(871,8191322758108935544991),(872,8486403079601895841820),(873,14020097521897922011165),(875,12483698833),(876,3252549),(877,21104030009141631691574042389962506284),(878,3006791),(879,1040449725517078711),(882,12987079838376689000521),(885,3449161),(886,3481929),(888,1523889),(889,1878068121400131634),(890,14610298737421724516418),(892,80273342496875),(896,1062977067220328529),(898,8121016393),(900,8523395679932774531204),(902,122060220833975),(906,104466222629009),(907,1026900988382969956),(908,900800198816596040),(912,3514721),(913,954843394345042004),(915,80273342496892),(916,80273342496894),(917,963850593599782998),(919,3416421),(920,3449189),(921,3481957),(923,3383655),(925,3449191),(926,117658348167263),(927,2941239),(929,544758907139085352216846114964),(930,269902968788186869195566759980),(934,819735405523927094),(937,14496743557),(938,314474552489409743442361442333),(939,1035908187637710950),(940,80273342496864),(943,657604719426961424),(944,86321730224261),(945,1026930674324283433),(948,1720444882952634419),(949,119860593524856),(953,1860056473481756734),(954,1035953269896061033),(961,13134545706772720951337),(965,100615448461432),(975,314474552489409757186391203893),(979,571993285661066193087746924678),(980,13422624840),(991,1035937876733272169),(995,114358941221000),(996,711649014467035166),(1001,8486457129394494054484),(1007,7969961794035753451574),(1011,8486470664937690030214),(1012,262470492295739760873408970758),(1014,9113790571682171748500),(1016,71939646596761015184359593),(1017,7379346201161308053533),(1018,8523368657784918950023),(1019,103365905580191),(1023,12986944727638283100177),(1030,1035920281392980064),(1035,11073994836),(1050,120960574890117),(1063,66527433252917),(1064,1040435979809603750),(1067,124825428261900238379884582),(1068,1040449725718405270),(1070,118761551216787),(1072,38388006945224996063715360),(1076,1026930674659958889),(1078,80273342496888),(1080,8412616104406569263134),(1081,274853519318478454370626551814),(1082,8412616117600708796470),(1086,1035953272043544681),(1089,118209782268051),(1116,92918531563640),(1119,1035953267077488745),(1127,905320291856646280),(1129,8117414155483945795731),(1133,12618036868861838114889),(1134,4686035992510107934751),(1135,1540282755446382614),(1138,1720444882952806462),(1139,108313439240333),(1142,3383639),(1143,12654934852911363571780),(1144,255044061059611549399232200712),(1146,14093884498192760234015),(1147,3416445),(1148,29319919527919614859411478),(1149,37783433354953239219109968),(1151,1040457422434017446),(1152,66498963570875804693971084),(1156,3383679),(1158,38388006895683748747452445),(1159,38388006873161902319960095),(1163,119305065365576),(1167,274854729019115366590001463342),(1168,309521885785499995704404811836),(1169,3137889),(1170,1724931989905735712),(1172,119303454752840),(1176,3416405),(1177,29319919527918515348176916),(1180,86321663098976),(1181,29319919527919614859722784),(1184,8523368657784919367830),(1185,3449173),(1187,240188780772708476631948460052),(1190,1035953266741813344),(1191,38388006954232195318456352),(1192,15200585535083281694728),(1193,900801844728102964),(1194,819737051435286580),(1195,81921670021172),(1196,963883583378350217),(1197,87421308928120),(1199,968384434159108228),(1200,9076843046387410395302),(1201,1107986125593690175),(1203,118761685704840),(1206,8120623157),(1209,12544240884268099248148),(1210,8560262140434176327816),(1212,3416373),(1213,119305065381960),(1214,118760745967749),(1215,29319845709414273399390228),(1217,3514709),(1218,127554691563656),(1219,116010759012502),(1220,131402243891334),(1221,8560320698775009263749),(1222,990910679572619397),(1223,1860038328989687830),(1225,118207634505758),(1226,703187724824897537175839735820),(1230,954863184681533493),(1233,972888030498160785),(1234,118760745910417),(1235,972888030967939205),(1236,12617900199),(1237,118757793005701),(1239,7896102784337810997390),(1242,3449175),(1243,9076843046387410083975),(1244,257520848090887012944982867976),(1245,257520848090832965900962103304),(1246,314473645684251975838515740710),(1250,37783433305411993916276796),(1251,37783433305410893599178784),(1252,11363464596172743024676),(1253,11437445230550093045801),(1254,1108003718115508390),(1258,11437260579666835972134),(1259,14496718984),(1261,1724931989905834064),(1262,38388006895682650443800607),(1263,3514711),(1264,232759024547746369773009969159),(1267,12544222866021097578525),(1268,15385147560759206117436),(1269,314474552489270129104798400543),(1270,8121016421),(1271,14020088513049064284205),(1272,37783433305411993916112928),(1273,38386973855493775927328800),(1275,1585381974309830688),(1282,932341889620869256),(1283,37783433354950489835978772),(1284,12819292332),(1289,12618144956902162473030),(1293,8117526762517597233299),(1295,29319919505397767626555414),(1297,12282282143),(1298,63475173286816934754680979),(1299,959367336615452819),(1305,4686035998005518393373),(1306,118761551102085),(1308,9076770979996205965462),(1309,118211795378312),(1310,9002984003701568995476),(1312,113260906135695),(1313,1026918033095172228),(1318,130870057112246264401264648),(1319,38386973855493776128262164),(1321,104465417224349),(1325,118208171507848),(1326,8121000009),(1328,8412670170691841892436),(1329,134702926586022),(1331,127005875388591),(1335,8121016361),(1336,1035937873579024425),(1337,8120770601),(1338,1035945576267300947),(1341,107598198429891477224464425),(1342,1026930674525741161),(1343,9076622340864986873976),(1344,99135754568056224505733137),(1345,8120999977),(1346,38388006895683748143300637),(1352,29319845718422569682706454),(1354,13208364209916567396390),(1356,963870386419851397),(1358,8117414159882394960005),(1359,29319845718422571293335581),(1361,792725353370058887),(1367,73752592523266991143714902),(1371,100059383767081),(1372,1720444885033402430),(1374,8486322015906839584791),(1376,14093884498192089202719),(1379,12987079838376689066064),(1380,9076843046387409870887),(1381,118761551274134),(1383,14093875488244726423583),(1386,12617908287),(1387,7932901679850289528979),(1389,38388006895683750760792096),(1394,108202698242201285109932073),(1395,1004420928095117432),(1396,900801843922632732),(1398,103366375375007),(1399,314474552378729280099683065878),(1402,1711436584052031547),(1403,1711436584052023325),(1404,8154442782410202652792),(1407,93091014622876103306788905),(1408,92919404068999),(1409,954863736451006548),(1411,14093884496543895789647),(1415,32947139744644019507281964),(1417,8560194582591139094664),(1423,100067436838928),(1425,11879301136),(1426,1720444884026351671),(1428,932341890560434316),(1431,1044962122311065775),(1438,8523368657784785150088),(1439,119860794826872),(1441,1022569908321486752808014635049),(1443,963886878557372561),(1444,38388006895682650913603616),(1446,122408425186410819356295234),(1449,8080520668436440973452),(1450,574473094970082794893887996036),(1451,609136625549358428175966994566),(1452,29319919527918515347783700),(1455,38387896273767753061204000),(1456,1720444885033402462),(1457,936844940431990924),(1460,1107986125593895081),(1462,92918800089233),(1463,66527366520888),(1465,9002984002601856114836),(1467,67102983763327300746215558),(1472,309514329740872988338164072470),(1473,66797837569700770466988063),(1474,118761685704852),(1475,936859235224002702),(1476,14647106643980540108804),(1477,1035941177416278153),(1478,14647097636781151133702),(1479,118760745984135),(1484,1044931881915957383),(1489,118761685319815),(1492,8389615736),(1493,172880724449120213336790605715457687453704),(1496,14496727175),(1497,66525352878121),(1499,7932955736241568268438),(1500,549707644649546348882117705848),(1501,1585381974309847132),(1502,11363464596172743024660),(1505,66527433252905),(1506,8120623145),(1507,1107986124788383891),(1508,1908857),(1509,125907840344228),(1510,118757323341833),(1513,11437661403332273954866),(1514,923334691171475592),(1515,74357498236005666696560809),(1524,87421308928126),(1526,87421308829750),(1527,900820540922560584),(1529,1540314091997552725),(1531,702630816807034901),(1532,544755883902032456230150242424),(1535,314467903544966805623409025044),(1536,15827743311141397766173),(1537,14093884498193632993367),(1538,963883583378350223),(1540,837764099362381959),(1542,110511455912069),(1543,110510986133639),(1545,7896161308040604344336),(1546,110510717608056),(1548,609136625549358428175966994583),(1558,93091900048575593386975273),(1559,963886881912832148),(1560,6715317451105015078933),(1561,6936691930377139413132),(1564,7748474768760792842387),(1566,1035937873579024485),(1567,124809201172684),(1568,8117526762517462917253),(1570,1022608294668062850242652594198),(1572,93091014622876103441031209),(1573,105015575683230),(1577,14832754844),(1578,1035945022283628572),(1579,124826276812127629019258942),(1580,972858888204566544),(1581,711654511488016417),(1584,100064014835765),(1585,8412417925680925843484),(1586,1035937873914699881),(1589,524943402664484184589291585672),(1601,9076784491345179041942),(1602,1107986125325435030),(1604,547233879157993619320214716549),(1607,8560329707622524969126),(1610,126457259999353),(1613,37782510954693660795731988),(1614,37783433305411993446514748),(1615,57126431012789236640964640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29cc2be8b99092d 0x6bc1b082710c4e 0x59443d81ff003a 0x75408b804b1162) (w 0x1e6c47a8780803b 0x75607a841e822f 0xe8a0ffcbc3092d 0x155c2e3802902ce)) (q (w 0x14f430f89b703a6 0x15f43b18a7109f2 0xf041bd8b568053 0xb5a1b0c61f0a8a) (w 0x1d5c27c80e90566 0x1bc03183610eea 0x125c2c3857d0052 0xd8427787568053))) (q (q (w 0x161c2be84cf00c6 0xd860148027092e 0xacc241831d0bfd 0x14f430f89b70e32) (w 0xd843b18a7109f2 0x15f42c88029004e 0x125c02582dd03fe 0x164401088388053)) (q (w 0xc7624b862703ff 0x1bc26784ef0e99 0xd54072436180c6 0xd8409482750ace) (w 0xc7403784cf00c6 0x82014c04b0052 0x161c42140e587a2 0x2d6423686270fea)))) (q (q (q (w 0x1f7c1e184c10a12 0x35407c80e912aa 0xe9213ac4cf0292 0x174c3ef431d8672) (w 0x69413a811d024e 0x125c3d287c509ee 0x2f14267849b0a02 0x125c00e802901ca)) (q (w 0x2f1424b40298096 0x18ac18081fe84eb 0xa601484970c4e 0x159a0ffc1290285) (w 0xa408243559412 0x31606285668053 0x3f426682310075 0x7244af8b548077))) (q (q (w 0x1e42d289850c7e 0x1c621b0c42b099e 0x2f244c242cd859a 0x318c3d543a38392) (w 0xccc3fb887107ce 0x10bc107863110ea 0x8b40e5887d10d2 0x189c2be84e9045e)) (q (w 0x12c1b0829b051e 0xe9600e802901e2 0x1c6420fca5d0e2d 0x17640a1811d024e) (w 0xe8c1d280f50916 0x12c01480f106c2 0x2f5c43e43a3820a 0x88c18c83a58c4e))))) (q (q (q (q (w 0xb441ff83690386 0x3c41b0829b098e 0x108e074855b0bfe 0x189c43881cf10d1) (w 0x156c07883610846 0x88c1d241cf81d2 0x73c16642238386 0x1b403080f106c2)) (q (w 0x7402580290746 0x3fe07a80fe839f 0xe962c5845d0cc5 0x5d459280830cb9) (w 0x1eac3c6891f0802 0x1a2448483a51102 0x1dc43b384370a1a 0x191c4e389f1082e))) (q (q (w 0xd6c1798631187e 0x21a42ae861f041e 0x9842be887510fa 0xc8c19c81af0c4e) (w 0xae4211814f02c6 0xd8409d85ff0ab6 0x1704082807301e2 0x73c16680e901fe)) (q (w 0x12c00e80f106c2 0xa41d1806d00c2 0x1ecc0d486628107 0x29743f987aa82eb) (w 0xb34074855b02ea 0x184078836101fe 0x88a0bac07300da 0x7540ae84c707fe)))) (q (q (q (w 0x3a42ff855b0916 0x20c0ba82cd043e 0x1b403080f106c2 0x7401483a300e6) (w 0xd6431340838096 0x41414484f10916 0x3c402583610106 0x1eaa014c01d0052)) (q (w 0x97a041c87709e6 0x2e20bac531057a 0x17b403982bb1312 0x114c22e857d0f2e) (w 0xfcc4ee84190b76 0x23d41c184f10eee 0x1f6445d81050256 0x3d424580ff0bb2))) (q (q (w 0xd8444288950536 0xf9c09540ff81e2 0x2bdc36d41cf89e6 0x231454a8637071e) (w 0x1cdc48487330ede 0x260c202857d03be 0x13a411286fd0e06 0x3a40a0897310da)) (q (w 0x70c18e82d101aa 0xda43fb83430486 0x73c3ec84f30276 0x83e07888950c62) (w 0x2db43cb845d0ffd 0x1db44a1897301aa 0xc8c33586470e3a 0x18c42798383041e)))))) (q (q (q (q (q (w 0x8ba107c0f1112a 0x15d40e585a11172 0x48c107802e8447 0x225431881cf0fb2) (w 0x88c45d810501e2 0x235c44280ff0f72 0xa4025829b06c2 0x2b92017c01d01e2)) (q (w 0x4a406240ff8e7e 0x594277886c818b 0x3a40fd420f899e 0x1e5c31287d883f7) (w 0x31442382bb03e2 0x7442e4817483e3 0x1ee40e787d90b6a 0x83c44281f101ea))) (q (q (w 0xec44a84f106ca 0x13e40fd886d0c62 0x2934392417585b6 0x14dc0da858903ca) (w 0x11740d482d3118a 0x1e5c158801b00b2 0xa7c37885e30bca 0x83c1b4888504fe)) (q (w 0xb6c062884709f2 0x13c407a87b90076 0x6e0ba803b112a 0x5d400d825505a9) (w 0x125c00e804b020a 0x22ec27c88d7005e 0x8c40b3401b8052 0x17342a585ec82cf)))) (q (q (q (w 0x119c2e38b610c2e 0x67c14685090976 0x16e403d80a10dae 0x13bc0b182d70286) (w 0x3a415984830bfe 0xccc46b84f910da 0x16d41078105035e 0x14840b441638672)) (q (w 0x34052819f032e 0x1d9c2da890902c6 0x73c32387d91326 0x83c4428167112a) (w 0x18c40d783330672 0x41424587b909ee 0x271a052c8d70646 0x19c3cb81a908ba))) (q (q (w 0x1f620b1c4f714b6 0x18c427b816307ce 0x25ec2e9416981f2 0x2940b48175910a) (w 0xc8c24581050f72 0x22ec06288470036 0x235c017801d0096 0x23d4423401b8052)) (q (w 0x15340a487d90252 0x1872052c4cf00de 0x23d442386230252 0x29444281630fb2) (w 0x13dc32387671212 0xc8c24581af0f72 0x23d2052c63101f2 0xe0c09584190eee))))) (q (q (q (q (w 0x1f640ba812b8b1e 0xec012889514b6 0xa400e804b014a 0xee24b810501f2) (w 0x22144bd895f0989 0x25fa052c86d024e 0xb4a0b1c38308ba 0x58c05286030c2a)) (q (w 0x35407484f30352 0x75430d82d10f72 0x12c0b38895003a 0x49c43640a58052) (w 0x13cc2994163823a 0xe0c173416989d6 0x83c44241758b1e 0x125c05281b502ea))) (q (q (w 0xec0b3889502d2 0x6c2a0804b11ae 0xa43cb801d005e 0x163c1c18a80814b) (w 0x1db4375820f110a 0xc8c08286310c8e 0x5a424b8797014a 0x235c01d8167112a)) (q (w 0xbc00d85410096 0x2d2052c01d0052 0xe040cf86650a12 0x16d4050864f0372) (w 0x1ddc2fa84710e62 0x211c3b687d90dd2 0x191c09589e91242 0x1ee41aa82610c62)))) (q (q (q (w 0x122c19c81af020a 0x163c465813b0646 0xa7c3fb41b98706 0x250c39883d8839f) (w 0x3a404e886c83ab 0xf840298a5b0172 0x231401c825d08a6 0x12c107888502c6)) (q (w 0x6ac4fb40398052 0x14fc2d38af70bda 0x1a4437180390aba 0x16ec2de84010d46) (w 0x194428485cd0c92 0x4ec082863105f2 0x1b9437480ad1196 0x90c0ea876d0e3a))) (q (q (w 0x1c541a18637052a 0x1ddc0c381cf0472 0x163c0b181b90a86 0xe0c2a08169092e) (w 0x74052820f110a 0x6c01d8167112a 0xa4025802f11ae 0x1f6409581048073)) (q (w 0x225410788850072 0x235c00d803b02ce 0x125c014801d0096 0x6a4609401b805e) (w 0x13c424483cd149e 0x195c2b1401d8952 0x934185843b04d6 0x153c5af893b1692))))))) (q (q (q (q (q (q (w 0x18c423784f110c2 0x10e405340298a22 0x114c44281cf168e 0x1f643cb8c9d1242) (w 0xa40d281a902e2 0x13c4244886b1196 0x1444318846f0952 0x235c00e80d701b6)) (q (w 0xf3c4ad819e805f 0x6c2548499090a 0x6bc05083330916 0x6a427b8c9e8073) (w 0x2354245801b0f72 0x114c4e2403b91ae 0x13dc01d87970072 0x23543dc85b50c62))) (q (q (w 0x1444191848b0672 0x21b201cc8d70036 0x256c1f78b470812 0x35418b89568077) (w 0x194c3bb89310076 0xda4318831d0686 0x12a414f88d50fee 0xe446b801b0a22)) (q (w 0x15ec2ef85768077 0x640218041118a 0x21b445d86530286 0xc740e8834312b6) (w 0xac437887f706d2 0xb44204813d06a6 0x6c28883ff098e 0x12e46b88d50c62)))) (q (q (q (w 0x50c0a3806309a5 0x22c44ad886d0096 0x303a031c01b0952 0x2a0c38b40a1823e) (w 0x2ec405084d2814b 0x16ba052c4a9014a 0x18c052835309a2 0x74418e801b0566)) (q (w 0xb443fb81c3092e 0x125c52180a5027a 0x1fda052c2d10036 0x29e16881c30536) (w 0xb543fb82b10de1 0xb4405284f903a2 0x46461740a5814e 0x1dd431340d78812))) (q (q (w 0xfc45768b570257 0x50c0a38a4307da 0x7ec08c80d709f2 0x6c25480a5001a) (w 0x29c1ff84c705a2 0x1794101812a801b 0x4842f585e90bc6 0xb6c01287f70286)) (q (w 0xffc263800d063a 0x12b419d400d814e 0x22ec01787b90de2 0x29c18e82db0fee) (w 0x12c44a81050036 0xa2012c00d1162 0x1ee40d4801d01b6 0x18c4ad80bd01da))))) (q (q (q (q (w 0x1e5c0828895004a 0x235c458803b0096 0x6c09d800d1196 0x7613b8894801b) (w 0x444012c30115dd 0xa641c88850f96 0xebc42180251189 0x2b9442340258966)) (q (w 0x236c2c485f50c4e 0xa40128abd075e 0xbe43bc89b50e76 0x1472012c4a90e7a) (w 0x20fc45880298602 0x164c4b0402f8fa2 0x7644d4802f004a 0xda41a18c4b06be))) (q (q (w 0x205c24b82b10de2 0x1384078813d0c66 0x12a4269813f0912 0x3408283ff098e) (w 0x12e00d82d1004e 0x21d2031c2cd10d9 0x189c434887111ba 0x2945308626814b)) (q (w 0x7ec08d84f9003a 0xd4c5d8814700c6 0x41400d84a90096 0x761688027001a) (w 0x940ec85931831 0x1341b483431896 0x151c54c802f0de2 0x205c2cc84970562)))) (q (q (q (w 0x122427080f1027a 0x740a1814d09a6 0x6c2548105001a 0x7616883ff098e) (w 0x1f643dc84f707cd 0x2232012c631108e 0xbc46e849701e2 0x6c45a87d1107e)) (q (w 0xd2c0888312805f 0x12e3e6883b11ea 0x1de44da8bf30359 0x2b5431884a90ca6) (w 0xa6c07881df0096 0x6c254873d091e 0x18e00e800d005e 0xf432f80db0bf5))) (q (q (w 0x934135830b076a 0x27cc47c80bf0b56 0xf34430894f1692 0x296278846f15b6) (w 0x18e45218a991819 0x1bc414f82b1043e 0x382053c01b0952 0x2fc00f8171007a)) (q (w 0x119432388df1426 0x24c447b89b5062e 0xd0c32987770ef2 0x13c405280a706d2) (w 0x29e318801b0276 0x22543e680291075 0xa426883528053 0xb440318497014e)))))) (q (q (q (q (q (w 0x74006802f0e7a 0x652014c01b0952 0xfdc5c3804d0892 0x114c5a3807506d2) (w 0x14b408b8b2306fa 0x1c6c3bd81a708ca 0x23b44ef88f91262 0x1224237857d0e16)) (q (w 0x19c43138111018e 0x235c42588170fba 0x12a4017873d0052 0x74006801b05a2) (w 0x11a4035878a8053 0x1ee43cb829f168e 0x1cf405281a5034e 0x22c43ec88d7112a))) (q (q (w 0xa41578021027a 0x6c1e884a90276 0x36082801d001a 0x53200ec1ed0e31) (w 0x123c078807309a6 0x22c2014c01b0952 0xbc08240398072 0x211c3aa87b8805f)) (q (w 0xc8c00d88d70fb2 0xbc00681050916 0x1e942b487c4809b 0x2f144254063978a) (w 0x263c025406380c6 0xa432381df0ece 0x2e0462d821f0c62 0x3c40d6828f0212)))) (q (q (q (w 0x1cf40268063092e 0xc8c00d84a9005e 0xa600681050916 0xea42b087f11121) (w 0x93c46f84b30b9a 0x191c2be876711da 0x6b414781090c4e 0x122c19184a901e2)) (q (w 0x144431883330672 0xbe00d800d020a 0x136c3c484530931 0x1c8427c81a9158e) (w 0x20e442087a51086 0x161c2c683010ede 0x189c31586470b22 0x18c424583231692))) (q (q (w 0x13dc5e287a48097 0x122c01784970096 0x6c014800d020a 0x12e0e4822e805f) (w 0xa4006802f0071 0x189c4658050805f 0x1b40e48182809b 0x234444c8be900a2)) (q (w 0x6c25480f1035a 0x146014800d06ce 0x125c4258bc50071 0xbc0288029001a) (w 0x16cc2e98758805f 0x122443d89290142 0xa407884971766 0x14601788b1107e))))) (q (q (q (q (w 0x2413a85b70095 0x6b2004c57d06ce 0x2413a8b0108f2 0x20fc45880510c4e) (w 0x6c2548029005e 0x91c4a64009801a 0x22c4313857d101a 0xabc00681af14ce)) (q (w 0x2a443ec40298012 0x11bc0a181090242 0x122c3dc801b0012 0x82c442806f001a) (w 0xa3c00d88c51176 0x299c24581050052 0x24157800d035e 0x17f453f402f892e))) (q (q (w 0x3419c802f0cd2 0x1f62017c009055e 0xa3c00484870072 0x3424581050052) (w 0x19f43c54029805e 0xa45b4840b0bfa 0xabc00681af112a 0x39443e40298012)) (q (w 0xfa4313857d06a2 0x1f4c313402f8012 0x189c2c880208097 0xa4017c02f092e) (w 0xbc00440298012 0x14627b87b8805f 0x1f62031cba90209 0x1c8440b80390642)))) (q (q (q (w 0x1ee403186470ede 0x2419b84890646 0x414014802f00a2 0xbc458800d0916) (w 0x1e5c01d87d88013 0x235c1e681a9034a 0x22c43dc8957020a 0x3d406a801b0042)) (q (w 0x6a41e6400d8012 0x17c3cb88d70043 0x23b406380298fb2 0x211c43683170dfa) (w 0x3e406a88b10f72 0x3400480e901ea 0xbe00d80cb07a2 0x255a01cc49714de))) (q (q (w 0x2407e80390096 0x27b444740398aba 0x2421880fd12ae 0x237445f403b8072) (w 0xbc02686bb0ade 0xb3c3fb803b0196 0x27c14d85a5130a 0x1574004801b001a)) (q (w 0xe4218807907a2 0x254c3828956805f 0x19d201cc009005e 0x235a01dc0cb051e) (w 0x10d43d4404b992a 0x32c01d8511075e 0x13618b86fd08de 0x1efc03081cb1309)))))))) (q (q (q (q (q (q (q (w 0x1c64313857d10fa 0x2407480f9110a 0x12a028c02f0aba 0x3f407a80d5009a) (w 0xbc01c855d0012 0x1c14458402f8036 0x22da017c051005e 0x261411681cb03f2)) (q (w 0x125c030802f0536 0x3e42c5859103da 0xe62be800901d2 0x17c3ca80211191) (w 0x210c1478a9f0faa 0x35445687b510fe 0xbc00480fd01ea 0x6c006846f0196))) (q (q (w 0x1360fc848e8043 0x2b1c2dd8b1f0e01 0xf1c1e681a91806 0x18ac18087a51096) (w 0x260c484871d0ede 0xc5c14786fd1262 0x14624b857d0196 0x125c0288bc5107d)) (q (w 0x3f407a80d5009a 0x8400d800d0012 0x18424b40218072 0x2a7c28387ca80a3) (w 0x2ba443d80831072 0x3d4254802109a6 0x34237800901fa 0x1fda010c01b0072)))) (q (q (q (w 0x27c03c822f059e 0x18ac18084970536 0x1d341478a9f0f92 0x843ac8013003a) (w 0x3d407c8039001a 0x11bc00480e901fa 0x762be801b0196 0x344238a9f0051)) (q (w 0x3e4436846f01aa 0x743dc84fb01d2 0xf44065800901ea 0x3600e88b10036) (w 0xec28883d70a59 0x24c438e88b111ae 0x13ec006888508d6 0x3d406a801d0f72))) (q (q (w 0x6c065800901fa 0x2bdc1978b0e801b 0xbbc503864704f2 0x235c31885110c5e) (w 0x13ec465846f005e 0x24c438e86fd1212 0x221423589830ede 0x189c3dc80cb01aa)) (q (w 0x6c00480f5001a 0x8615780d0803b 0x34313801d1161 0x6a402f8796803b) (w 0x35445883cd004a 0x8407a87b90196 0x3e4436802f118a 0x235c00e800901d2))))) (q (q (q (q (w 0x3600d800d0c4e 0x254c44a80390c4d 0x6e00480fd001a 0x20ec00d804d04e9) (w 0x112c44a88910042 0xbc00480fd001a 0x360de81748013 0x105405d84430155)) (q (w 0x6e0338237052a 0x1cb406f873702a9 0x7653d8bff04ca 0x125a010c5530fcd) (w 0x15141c540258456 0xa5c12f4029899e 0x59416f8884805f 0x1aa418b8035114a))) (q (q (w 0x1dec3dc89310e42 0xd2c47a890d0eee 0x2406a85171196 0x1dcc37e403989e2) (w 0x326c18b8a4f0312 0x1aa201dc4f10a2e 0x6f4183404d82ca 0xb2424886cb06da)) (q (w 0x1da44728401058a 0x5cc1a6807f02a6 0x24244a1842d132a 0x116c22b86730d12) (w 0x135c3b887670eda 0x1343dc86d3065a 0x4a44d28797034e 0x221401d88a512f6)))) (q (q (q (w 0x13c401c88470046 0x35428b88cb0276 0x169424b40398012 0x13626783a68077) (w 0x12e202fc1010711 0xbf462440618806 0x1ae18f80ca80c7 0x2c3a03fc79f0195)) (q (w 0x1c00d40838b56 0x6e06080ca800f 0x247a04fc5891685 0x16ac3a240a18b5a) (w 0x29e0448c88814b 0x5a055c31102f1 0xf4c06540178b06 0x60dd8000817b))) (q (q (w 0x13743b7846f1801 0x125a05fc0cb0c62 0xa4c24b40c18522 0x35e0e28496818f) (w 0x125a06dc287092d 0x168424b40df8532 0x3962cb849681c3 0x125a074c5a3092d)) (q (w 0x167424b40ed8b36 0x1ce039849681e3 0x125a03bc077092d 0x1b424b407980f2) (w 0x1a6034849680db 0x125a032c065092d 0x7cc24b40f583de 0x3f60fc849681f3)))))) (q (q (q (q (q (w 0x125a080c1f7092d 0x73424b4117838e 0x1c603884968257 0x125a09ec219092d) (w 0x7d424b41558436 0x59e113849682cb 0x125a0b4c22d092d 0x82410241718452)) (q (w 0x5e610481d682eb 0x1ea0c1c20903b5 0x18ac436407b8412 0x65418180c4832b) (w 0x1d32062c86d01c2 0x38443680c51786 0x10842ab40c58afa 0x95c0bc41a589f2))) (q (q (w 0x5a20d6c5570aa2 0x4042bb41af881a 0x70e38287568373 0x188c26787190372) (w 0x69417f874d0fbe 0x3141bb837506f6 0xc0c00440c590da 0x3160ca886d018a)) (q (w 0x656267807907f1 0x71601d80771625 0xdd438c803b0329 0xec1fc41c786ee) (w 0x18642ab41c980f2 0x282452941cb81c2 0x25b43a680f5039b 0x1d7c08b815f0026)))) (q (q (q (w 0xff40b484530eb2 0x69403c83f7038a 0x15fc2c287170e32 0xdec1ba87270afa) (w 0x1c620d2c72306ee 0x25b400441cf94ba 0x75626883f883a3 0x7443a681010385)) (q (w 0x4f40aa81d50e32 0x4f6436837506ee 0x55619684f707c9 0x25b42da82f10e99) (w 0x1c9c32581a70f92 0x5f418c816a8387 0x70c19187f706d2 0x128c252813f09d6))) (q (q (w 0x11740aa801301ee 0x1cc3af80950eb2 0xde4208840d02d2 0x4f408b85bb0b8e) (w 0x3840e587190aa2 0xdec1ba804f0c32 0x13ac56340958e4e 0x73c26881c8827b)) (q (w 0xdd404a871706ee 0x1c620aac629012b 0x16342c88717009e 0x256004809502aa) (w 0x107a0aac1b10011 0x18aa062c1c7018a 0x3274499816b857e 0x1ca422986310a22))))) (q (q (q (q (w 0x162c38c807907ee 0x1c9c278837706ea 0x1cac313857d08de 0x1c8c0048155018a) (w 0x1b0c3fb41c3812a 0x69c08b80f90f92 0x1e43af83fd02d2 0x10341bb8375038a)) (q (w 0x1d3431081b8838b 0x4c0e287190036 0x1ca405f8511017a 0x1c5c20681a50eae) (w 0x1cac313857d0386 0x1be41b584f1018a 0x254391837b0e4e 0x1d640aa83770012))) (q (q (w 0x404178401390da 0x84c12282628037 0x323c2944095842a 0x1940d7415594fa) (w 0x69664788c70b0e 0xf142bb861301a1 0x176c2c686210202 0x80413640d1917a)) (q (w 0xf0c1ae41b982ca 0x6e4068804f034a 0x30408b817081a3 0xad45048220834b) (w 0x10c4b081a50482 0x5542c886210a7a 0x3444438a7d0a52 0x45c0b340438372)))) (q (q (q (w 0x4a068c40d0596 0x6e601381a59106 0x3420d2c06d0349 0x15cc22383cb0252) (w 0x5542c886210a7a 0x3464438a7d0a52 0x161c0aac079035d 0x13c1ae88ff118e)) (q (w 0x77408241c381a2 0x9e01381ae820b 0x414060807902d1 0x22f42c680d1004e) (w 0x1e40b840278386 0x70c45e858d01a2 0x22f42c6840d004e 0x35c50440278386))) (q (q (w 0x2732068c02510a2 0x1a405d41058c46 0x9a063c08b018e 0x25ec26040278086) (w 0x36c12040438246 0xbfc00441718182 0x716028814a8387 0x275c0a581250025)) (q (w 0x72608d885c838f 0xbdc1a186130ca9 0x404622810905e2 0x72e48488ed0c42) (w 0x1d4c2a980e70025 0x2e8a0e7c129170a 0x75e3f381d580a2 0x4de0b2813705e1))))))) (q (q (q (q (q (q (w 0x47e08f81190025 0xff20aec15d1871 0x4ac4c541d981be 0x28f20edc0e50a7a) (w 0x1740cf41ed8742 0x3fc4e541ef8982 0x5e6128817881ff 0x25340f8c101035d)) (q (w 0x7ce455857d0b1a 0x77412082b501a1 0x5a401280c101b6 0x261a068c0f10202) (w 0x77609486df0202 0x4140b482b502e1 0xe442cf839e820b 0x71e51a81c682e3))) (q (q (w 0x5d20fac1010349 0x4bc44182f504e2 0x9bc0b4412f856e 0x4a0fbc2f105ee) (w 0x67c0ab81591812 0x724009419b8336 0x22c40e185f683f3 0x1dbc26e80088387)) (q (w 0x22cc318846b1306 0x37421083ea83f7 0x13c44681fb01aa 0x15744a6858510f6) (w 0x16c42c381c3107e 0x5940d741fb9162 0x4a101c9390403 0xff40b2811b0256)))) (q (q (q (w 0x1034102c1af0286 0x20fc0fd87b10406 0x161c43d80790386 0x16c42be8585129a) (w 0x920e1c8b10aba 0x189c2be81f30256 0x22c4092811b0eb2 0x4960e188ad0202)) (q (w 0xb2c0608bc902d1 0x70c4568101024a 0x46c5e340c19162 0x304028806d0026) (w 0x70c45686210202 0x22ac18180308183 0x22b40608a830c56 0x20fa018c8b10386))) (q (q (w 0xc6458803103a2 0x5a2060c0730285 0x70e080812581da 0x1a018c0311169) (w 0x39464740078116 0x7dc012408b8202 0x76603481d883a3 0x18a0f9c0311135)) (q (w 0xec10041f78ce6 0x13c294406580ca 0x1440fa41fb8bb6 0x3e44b042018386) (w 0x44009420381da 0x130a005c00b001e 0x4a007c1170b92 0xadc008c05100da))))) (q (q (q (q (w 0x82e06a80c08413 0x124c19180d50649 0x24c41be802d13d2 0x28c005420f89e2) (w 0x4c00887608147 0x161443d42158252 0x86e15f83168433 0x24c447b833f0725)) (q (w 0x1dc1fe422189e2 0xf244c4407781be 0x88e52085730aee 0x40409481f503a1) (w 0x896072853d05ca 0x1e40ca83990051 0x23fc07e83c101e2 0x36c07c81688053))) (q (q (w 0x9cc0ba40db81da 0x8a611b8174844f 0xc2436b8aa30025 0x11c113422b811e) (w 0x89e1518c2c808f 0x5f2116c32715e9 0x28ec4af41938326 0x4a403c831b098a)) (q (w 0xff2117c4cb08f6 0x8c603880e90256 0x8ce11980a50c69 0x4a0f6c61903d9) (w 0x18f4313423781f6 0x9161ab81368473 0x40408288830021 0x3cc062410581da)))) (q (q (q (w 0x2f5405180b881e7 0x312051c07301be 0x1cc18481ff01ce 0xbd415b8214818b) (w 0x1e5206fc623026e 0x3160808165018a 0xff2079c0e701e5 0x187c1124137822e)) (q (w 0x31944258869042b 0x21c410a87d4848f 0x59407942158f8a 0x3ce31181d103fe) (w 0x7fe3e585850429 0x3cc02881f50a51 0x15f427883bb0252 0xb42aa42158c4e))) (q (q (w 0xb62e48117005e 0x145c0ff802f8fee 0x1b0c1b4834315b6 0x187c29e88490406) (w 0x15f443a863d081a 0x145c56d8528822f 0xd5c02881ff03ea 0x4a406f80f30686)) (q (w 0x189c2be8215022e 0x6e60dc8166822f 0x45e3138117048d 0x1cc05c87211775) (w 0x69c17c87890ef6 0x15f40ff82230a2e 0x18f429e84450c3e 0xda41a1802f10ea)))))) (q (q (q (q (q (w 0x14f442482030d86 0x21d431e840d0c3e 0x16143c6402f8afa 0xd5c0ff81a7018a) (w 0x37c0288073034a 0x854017812901e6 0x45c31382470afa 0x1cc0af8788805f)) (q (w 0x250c24983fd07b6 0xcb42f9876d036a 0xefc20688490da6 0x15f441c87a51862) (w 0x11dc10483fc8173 0xcb42f981ff036a 0x13cc06e85291466 0x804206857d0da2))) (q (q (w 0xbc12380b9081a 0x5641fa402f8c4e 0xbe4b6802e8173 0xb9420681b9035d) (w 0x22444ce853d0202 0xbc43b8a610b0a 0x84a017c6270afa 0x20a02ac05503ce)) (q (w 0x1e5a062cc2d15fe 0x28e229845d0146 0x4a06fc2670ac5 0x320c02f8605072a) (w 0x48c19484a11472 0x11ec25481c101ee 0x1843b5405f8c3e 0x7dc39a4061888a)))) (q (q (q (w 0x231c278889081e7 0x6963388898822f 0x6e622a8925160d 0x310404480690539) (w 0x286c055817e83cf 0x6ba055c0ef02ae 0x1b0c05d80f50bce 0x1034620808900d2)) (q (w 0x3be30f813280d3 0x5340a3811d0021 0x1e0c32080f28267 0x58c42c40f38826) (w 0x1ddc56741f7906a 0x1d0c2c783230366 0x17c3ec81f7110a 0x4cc55b80f3118a))) (q (q (w 0x211c30c837d1176 0x3dc0e78aaf093e 0x22543dc847b0382 0x22c446a84f109ee) (w 0xff2079c4eb0952 0x2ac009407180e2 0x1a8404381768267 0x1454344845908ba)) (q (w 0x2a143b889c70a1a 0x235c19686d30c62 0x21ac46580f3110a 0x21c01d8070810f) (w 0x90400a80d70486 0xadc15a80f50026 0x9141ab847705e2 0x117a038c40d026a))))) (q (q (q (q (w 0x2c1c0a9841b010a 0x24241a6817302ee 0x1d9c26b890d0d12 0x1b4c31885170ee2) (w 0x13f40054085865a 0xcac32f408789fe 0xdfc0524135864e 0x1234249864308e2)) (q (w 0x2a0a9c93111ee 0x17d42b5400b9906 0x18540238bb682e7 0x4a023c05d0d9e) (w 0x11c0cf40cf819e 0x15340758010808f 0x7b20bbc1230296 0x10c3ec419f81f6))) (q (q (w 0x10e25485090a2e 0x48c5c787530025 0x3a409b41b3899e 0x12a40e0817681d3) (w 0x4b46298b8a826f 0x18645b98aaf028a 0x2ef445d80d5033e 0x48c09b8ab7002e)) (q (w 0x19cc48488f50fb2 0xcb436987710ece 0x225423d81c111aa 0x211c45887b90952) (w 0x57c3cb41ed918a 0x15b41fe83db00e6 0x22ec0f583b301c2 0x279c4b9823d0bea)))) (q (q (q (w 0x6d44a186e50926 0x17cc3b6871d0e72 0x235419686d30442 0x37446580f3081a) (w 0x17120afc8b10f72 0x17d4220856d075a 0x124c4f3838506fe 0x1af439c86b71306)) (q (w 0x3741518049093a 0x12419688d48093 0x57c55b81e50b12 0x1ee446580f303da) (w 0x231442388b1110a 0x2b9c0d0404991ae 0x2a412081610b6a 0x1cc00885c90b8e))) (q (q (w 0x11142aa803501f2 0xdf43f4816707fa 0x6d423984711176 0xe4c4b984930dca) (w 0x4dc44a80dd0be6 0x1c8447a87d90246 0x1db43b789091286 0x235419686d30ece)) (q (w 0x3cc20680ed11ae 0xd645887b91196 0xca4030819f019d 0x18623d84a90382) (w 0x22ec0de813111ad 0xa8c45887b900c2 0xb6444a40a991aa 0xd455b88d50152))))))))) (q (q (q (q (q (q (q (q (w 0x22143dc88470092 0x12a40e08020806b 0x31c2f381d88043 0x4c1a0879701ae) (w 0x91403883690352 0x1ee406e840d11aa 0x11dc15a82b706ae 0x12616e80230fb2)) (q (w 0x1e5c0ba82591545 0xda411d85390682 0x1bc446a850911ae 0x1a6c15a8049008e) (w 0x8c3ec835708ee 0x22143dc8021112a 0x1da2010c12905ba 0x2632024c2a112c6))) (q (q (w 0x7e42a681490d9a 0x242402482c901aa 0x1b4c3b887670ce6 0x28e42a988b111ae) (w 0x188c23d84a90382 0xcb438685090252 0x18445d81bd11aa 0x22c401081050f72)) (q (w 0x22ec0de85f28093 0x96c129860503a6 0xa2c23b88d50646 0x225406e80230fb2) (w 0x8408282cb0092 0x22c401a82dd0252 0x8644287b901e6 0x211c1a5890d11a9)))) (q (q (q (w 0x235c28b80358f72 0x133c03c849b0fb2 0xe446a40498042 0x188c1178149112a) (w 0x1f6446b80490252 0x8426780790936 0x13c24e88948093 0x5c3b888bb0ce6)) (q (w 0x2adc46a832d0da6 0x231401087b9108e 0x5e46b88b10092 0x154c18d812f10d9) (w 0x1c63118129099e 0x11dc0d980c90a99 0x37446a80850fb2 0x1e5c0d48071112a))) (q (q (w 0x235c00b8129134a 0x1ee4465886b01e6 0x231401084cf07a2 0x5e200bc8b10092) (w 0x167c0b88bcb00de 0x2cfc26c8b3c8093 0x133c0918c831282 0x1f62038c5450c3e)) (q (w 0x235c0218071006a 0x5c45883d10782 0x184433b40358042 0x133c09486df09be) (w 0xd4021c3c10c3e 0x5e010801700e2 0x55c264805d0331 0x42010c1230906))))) (q (q (q (q (w 0x182c0918a5b144a 0xc3435440358c1a 0x4202ec8cb01aa 0x2160a5814701ce) (w 0x4740b180111355 0x38401640a9810a 0xc8c2de87f71176 0x8b432189ef0a7e)) (q (w 0x1dbc55c86370c8e 0x21ac37e89831212 0x1b92016c631081a 0xbe2063cb071246) (w 0x1e5c284845d13b6 0xd400880730042 0x2254016805d14b6 0x235431880c7099a))) (q (q (w 0x3cc4628885002e 0x32622e8c9c805b 0x1cc01087970a12 0x17452d80350022) (w 0xc8c323876d1286 0x1034016834306d2 0x18c406384cd112a 0x2314442801711aa)) (q (w 0x2240b1402181e6 0x1e5c03980bb0286 0xe44ee845308ba 0x225401087d90046) (w 0x103444280f3099a 0x5a010c01711aa 0x8446b402d8152 0x1541a34021805a)))) (q (q (q (w 0x1a7432382c1026a 0x1b0449888f702a6 0x1b9a01ac5890d7a 0xdfc54081bf02e6) (w 0x1642c4864d169a 0x107447d403988ba 0x16422e80391372 0x2ee201cc6310b12)) (q (w 0x14240cd405595ce 0xda4191833d13e2 0x1e5c0d5829f0612 0x198434687410072) (w 0xd0c1a282350cb6 0xec40f480351396 0x79415182fd003a 0x61c0b688cb10d6))) (q (q (w 0x17646a8631018e 0xda43cb83230191 0x142457386f10456 0x1a6c02382b5056e) (w 0x174423835708ee 0x3cc09188d50c62 0x8400b8885118a 0x2352023c4cd112a)) (q (w 0xa8c17e805d93d6 0x11c3ec802303ca 0x221446284cd112a 0x15343ec40478042) (w 0x79407b88d513d6 0x2a646281cf108e 0x2b9c43084170b85 0xe40d581ef0a12)))))) (q (q (q (q (q (w 0x196c330868d0e82 0x272c1a18345046a 0xec40f480c7006a 0x61c09188d50c62) (w 0x5b4465886b01e6 0x2a444a801d03ca 0x844628ab70546 0x5c02381cf108e)) (q (w 0x1743ec401d910a 0x2adc0f282a3003a 0x5c02381cf108e 0x7646b8021118a) (w 0x861f7830910d9 0xb200ec01d1161 0x12445d4035899e 0x22544af8bff025a))) (q (q (w 0x269c06a80f701ce 0x23544f587d90246 0xa8c46b88b1156e 0xb40e7884703ca) (w 0x742678017118a 0x6f42c18baa8073 0x184c57380b11176 0x55c56b8b770c0a)) (q (w 0x41c0a2886d00a6 0x1344d380391346 0x23544f587d90246 0xa8c55b88b111ae) (w 0x5c0e7884703ca 0x231400e84cf005a 0x1aa407e8168803b 0x24c57340398282)))) (q (q (q (w 0x9043d3817d0332 0x2b5c30982030d86 0x11744ee87d902ae 0x1cc241815d0f2e) (w 0x3cc0a1801100a2 0x235408288470c3e 0xb4206803911ae 0x11e00b801d01da)) (q (w 0xac22e8c6b0f2d 0x36c1fe89dd0d86 0x48c0b1813f0fb2 0x235446b8039008e) (w 0x3cc016840d099a 0x41442380ed002e 0xae4588885003a 0x1df410680df1571))) (q (q (w 0x1b0436285150d3a 0xb1c06c8005137a 0x190c2dd8555036a 0x23dc1078647045a) (w 0x18c415183b112f2 0x27545648ab8800b 0x14f400286bd0eee 0x152002c55d0b26)) (q (w 0x2d3447d402d8246 0x196c01684170106 0x141a18349068a 0x117400688bb088a) (w 0x232c43584a900b2 0x22c4442801d0c3e 0xec444a8017030e 0x2354318802b0546))))) (q (q (q (q (w 0x1aa45a9400581e6 0xc442da80ef011a 0x2b9c3b5802d0902 0x843618c32805b) (w 0x119c047814116c6 0x114414f802d17aa 0x2cbc36140398246 0x11e29e85930516)) (q (w 0x11c4238ab70009 0xe43cb800d1176 0x7407984cd112a 0x235c01588b1110a) (w 0x28e457c400d802e 0x187c641847b00be 0x1aa436181928073 0x23c02d8b63016e))) (q (q (w 0xb43848bd508ce 0x48c228829f033a 0xb40028796805b 0x73c4238ab70072) (w 0x7400b88d7001a 0x252002c1230056 0xba41528109179a 0x1a7c339872f11ee)) (q (w 0x11743be87770d8a 0x6f44ee88f50696 0x2adc46b82a30b1e 0x1840e788bb108e) (w 0x232c07980f7099a 0x1f6446a8017003a 0x2214458802b000a 0x8f406c8646801b)))) (q (q (q (w 0x11543bb893111ee 0x277447a863103c6 0x235c17e82a313d6 0x8c46a88cb01e6) (w 0x143ec800d112a 0x1644288b10056 0x2f4c26f400d806a 0x77c3be83bd0d8a)) (q (w 0xf0430f89eb11ea 0x2adc15188d50696 0x133c46b8043108e 0x1400e80710fb2) (w 0xbda002c00d1162 0x26f2006c40f0452 0x15ca00bc0ff0bde 0x7629e810101ca))) (q (q (w 0x175c0fe869314cd 0x1e2c0a1402b8d86 0x26bc2248c04805b 0xe617e851c806b) (w 0x52c0a680fb12b5 0x11e49185348087 0x282024c1e712b5 0x12bc1c3843b0d66)) (q (w 0x93c390834f0966 0x1d9c3b788ed1212 0x221443584f70da6 0x1445288d70a22) (w 0xab42af82a680a3 0x1a0436c82c901c6 0x100437a85bf0496 0xbe45b08b070d4a))))))) (q (q (q (q (q (q (w 0x23dc376877b0c8a 0x1c2c38789df0ce6 0x21ac1d7834f0e26 0x229428888851196) (w 0x1561518631000a 0x36c1fe86c31539 0x117402a88c501da 0x13b427a80490f2e)) (q (w 0x122446b888509d6 0x484423895b002a 0x1443dc80f70286 0xd3c0db4049881a) (w 0x124323876711da 0x21ac0a1895b002a 0x144528511110a 0x1ee407b88d70c62))) (q (q (w 0xcf4473404980a2 0x11fc50d84a502fe 0x13ac4e2405582ae 0x34c22e860500aa) (w 0x11fc08c81570f2e 0x3dc024801100e6 0x144528511110a 0x1443dc88d70c62)) (q (w 0xdcc5f680848093 0x1ee4024889509a6 0x1445288d700a2 0x1a43c54049910a) (w 0x14d447a8797108e 0x23b44ef871b0ef6 0x3f4469886c80bb 0x36c0b48a990d86)))) (q (q (q (w 0xd3c46280ed0386 0x144c442840d00ba 0x229407b81430fb2 0xda40bd8a0480bb) (w 0x243c0d383430f2e 0x17427580871692 0x1763ec88a5081a 0x242412783870141)) (q (w 0x287c38d84f5075e 0x14d41ce89c70852 0x18c4289845d034e 0x22541b9802280bf) (w 0x17c3cb807300ba 0x1f6402887b911ae 0x229443588850092 0x245c0214049800a))) (q (q (w 0x9ec46f405d912a 0x174034c4f100c3 0x1c646b85110c62 0x23e46b8a330f71) (w 0x2252049c4d10b51 0x18c4047809300d2 0x1c43ec851311ae 0x229402483d100f2)) (q (w 0x182024c8d5000a 0x13c446b85110c62 0x245c56587b880c3 0x144411d8069912a) (w 0x1445288d700c2 0x25628888d680e3 0x1c6c32282790189 0xec2054c7670d5e))))) (q (q (q (q (w 0x10ec050856309ea 0x23b412783710966 0x2bbc1a483450152 0x2292062c2a30c62) (w 0x31204ac005012a 0x4844238ab70cde 0x1ee444a80f70286 0x21ac46b805100c2)) (q (w 0x25400288a5110a 0xd3c1be88ee818f 0x231425283af0b12 0x11f4520802b14c6) (w 0x281450484530bce 0x1f1c48081850166 0x46c0448007014e 0x3dc14f81430f16))) (q (q (w 0x1ee444a88470f2e 0x144030803900be 0x144c442886b11ae 0x1445280c70fb2) (w 0xbf417580c48057 0x215c4a840898546 0x2314053c3af0b12 0x11743788a5303fa)) (q (w 0x77c1fa879702b2 0xd5c51382f10042 0x3dc04488470242 0x14403087b9112a) (w 0xac029886b11ae 0x221400288a5012a 0xdf417d84a48113 0xd3c47885fd0e16)))) (q (q (q (w 0x221445288c5001a 0xd0c5c18184801b 0xb2c17a833d011a 0x11fc15b800d0c42) (w 0x16c033878b10da 0x2254423879701ee 0x18c401c805f0f72 0x21ac46b805100c2)) (q (w 0x22942898053110a 0xac04487d9000a 0x1e5c4ad8070801b 0x18402e807500de) (w 0x341e88005114a 0x25f43c58aca8057 0x225448b88470f72 0x235c03080391466))) (q (q (w 0x1f641e88005114a 0x21b2006c00d0056 0x2e3c037895b10ba 0x34024402b8086) (w 0xcc40a1400d91aa 0x12600881428087 0x55c069860500a9 0x50c008807308fe)) (q (w 0x13dc44a87b901ee 0x1e5a028c4eb09e2 0xb8422e82c50416 0x242439082f90a5a) (w 0x1dc43b3876f0ce6 0x235c28886310c8e 0x1445288850546 0x3408488d500a2)))))) (q (q (q (q (q (w 0x1e5c039804280ab 0x144405f823b112a 0x103452988d70f72 0xd5c178816501ea) (w 0x340848055108e 0x10e46a8005114a 0x62c3328081015d 0x315c119836f070e)) (q (w 0x19e447b88ed1212 0x1c6c27a86f50b02 0x6e44dd87250e3a 0x69c29a839d1692) (w 0x14c039879708ba 0x28cc3dc80f70286 0x424465886b0c62 0x44401188950a26))) (q (q (w 0x1445288c5075e 0x2f1c008405591ae 0x1540e181010c42 0x1f640888847081a) (w 0x229444288d50086 0x10e0068109000a 0x229406589170295 0x1e41e88109000a)) (q (w 0x50c06a85f280ab 0x23a02dc05d00a2 0x4444238065062a 0xff40da805b0fb2) (w 0x1e402a840d0076 0x14452804307a2 0x5a021c00d0212 0xa8c1d7858903ca)))) (q (q (q (w 0x30c1038776802f 0x1a94332868705f2 0x254202ac1110802 0x1641d78589013e) (w 0x1ddc35c405b88ba 0xc35686f30e9e 0x20a001c3ab0956 0x9a41138645016a)) (q (w 0x1b9c33988f71212 0xc1f186ef0dd2 0x15202ec6310546 0xa0c14086ed0d62) (w 0x17403185650d6a 0x11741ce823b00b2 0x11202ec51100b6 0x26f40dd83490142))) (q (q (w 0x175437a823f1712 0xa8c465886b0866 0x18c400288a50a22 0x1fb41c64045918a) (w 0xe6a02fc6190742 0x186402f81ad080e 0x242435c40618a7a 0x1ab4031874f0d5e)) (q (w 0xe15183ab0006 0xe6c04e815b032d 0x11402f81ad0026 0x4443ec8109006a) (w 0x1444318800301ee 0x225430c886b1196 0x229444288d706e6 0x164c29e8847000a))))) (q (q (q (q (w 0x16fc01b4065918a 0x1bb43b880b50c8a 0x1ad4339890904d2 0x19445d80630d5e) (w 0x211c465886b0006 0x144528511110a 0x2a201bc8d70c62 0x27c00b81e9068a)) (q (w 0x5e31885110546 0x24244e480b50a35 0x1dc43b386c50ce6 0x4cc03040638c8e) (w 0x14ac45d804100be 0x4242be858f008a 0x231408887d905ba 0xbf400b86310006))) (q (q (w 0x3dc43588cb0a22 0x22944428373112a 0x2ac01b4003800a 0x175c001805d0f2e) (w 0x232c435803514a6 0xbf400b88c505ba 0x13ac0d184f509da 0x13dc3dc80f70286)) (q (w 0x235c1b9889511aa 0x4443ec8109110a 0x152001c005114a 0x90c5fc81e10866) (w 0xd0c2da8311137a 0x13dc3dc80f70006 0x21ac27584ed09ea 0x144417e82a31196)))) (q (q (q (w 0x4443ec88d50c62 0x221446b8373112a 0x18c40318005114a 0x232c43588d70a22) (w 0x2354089810d05fa 0x26ea001c005114a 0x29a00bc3af0b12 0x7f43cb88c508ba)) (q (w 0xbc4529802103be 0x14c1ab8a270346 0xa1201ac0f70286 0x1a6432282110492) (w 0x1ec42b80ad0ece 0x14c178803f03be 0x6405240378b12 0x282417c83970486))) (q (q (w 0x540dd80370686 0x1bd435085fb0d56 0x16241ea85cf0ba2 0x1e5a00ac6310a22) (w 0xd0c04682f9008e 0xa5c19e8369030a 0x43c00a88c50596 0x50c01a87d90216)) (q (w 0x22543dc80f71596 0x13b427a84f109ee 0x1444465886b09d6 0xc42388d511ae) (w 0x340848043110a 0x215a00ac005114a 0xc3c11a40198b12 0x11d426a87490486)))))))) (q (q (q (q (w 0x231405083b90596 0x116417881df0032 0xe1c56386e50686 0x242439082f916c2) (w 0x5432387670ede 0x235c28888d50c62 0x221408488cb10d6 0xc4238005114a)) (q (w 0x1a2001c00d0086 0xb0a00ac4f109ee 0xbf408680b50002 0x87c5a440018546) (w 0x13444d28acb0056 0x235c08483d1002a 0x45200cc005114a 0x2f418b8a130312))) (q (q (w 0xe1c0008019112a 0x23b4484894305f2 0x1d9c3b686c50ce6 0x18c400a86470ee2) (w 0x21ac46b851111aa 0x42400288a51196 0xc1e88043001a 0x2444ad819a8003)) (q (w 0x10cc2928bf90ed6 0x232c43583430d4a 0xf7a001c18511ae 0xb1c1d58455003e) (w 0x1bac33280570376 0x1de40f081030ce6 0xbe44de810d0efa 0x13b427a800315de)))) (q (q (w 0x1444465886b09d6 0xcac19386310546 0xcb43dc80f70552 0x22141b988950646) (w 0x229446b80390fb2 0x15f43584003800a 0x242415586eb0d72 0x1174563871b0e3e)) (q (w 0x36288866f00b2 0x6ac214856316bd 0x196c3a8868f001a 0x2bbc46283490cba) (w 0x144444288cb0cde 0x6c8d70c62 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,65977207717941),(1,33233235492958282592384238723959005225),(2,14429388853),(3,95118360191109),(4,52),(5,74356907868126720044556438),(6,149669186982402863261195170553891644519854105285591062),(7,1040457422299570216),(8,9799016488),(9,9798992004),(11,2089328377956710272180613495914504),(13,1040435979809374248),(14,9076870067985376010280),(16,48060594282941972258889848),(17,4427601423794417606687),(18,1044926384022028328),(19,8560113500200828346473),(20,1040457422434017320),(21,972894630990569592),(22,824240104797143160),(23,64987585124560023427915816),(24,786519),(26,2453371922824300880605242494929279198450753577),(28,4685864838129934213151),(29,15638011944),(36,82473305391144),(37,15436677246),(38,118211393167519),(39,15369674953),(40,48060335915919553189355560),(45,255044968012293730547548889105),(53,38387158345452511361024053),(54,9195003944),(57,9731907624),(59,1044945625475588136),(60,13490004008),(63,38386973832974676601004085),(65,4021840609816753848364),(66,118757793120296),(67,121510330744989),(69,1040457421293019176),(73,117111478526088),(76,34712057827480193221319086663090532467538193948687),(77,708140088780875086135868735505),(81,539789917722573605797546762280),(82,32946918338680239438708780),(88,1099004218328064201),(92,57430876266167012653449360),(94,314468810091766587698415312928),(96,82473305382952),(101,8322211925),(104,69823878703366585937469480),(109,127005338173480),(116,8449514106052710301736),(118,15638257704),(120,128108608430120),(122,100617059360808),(124,127005338427432),(126,127004801294376),(128,127005875298344),(130,127008022913064),(139,1035944469373657181),(143,10671546500),(146,1040428282087014440),(149,125905155432488),(157,67),(158,12987503193234671853648),(168,963839045975851093),(170,127556839063592),(178,100616522227752),(180,1044931881714384936),(181,66524547555349),(183,93091014604860055328292869),(187,972895731307503656),(193,1026911433608568873),(198,314473645684251962642765398038),(200,66497967581804913314947220),(202,8560257634635324358696),(209,990889235472162964),(210,116556689055837),(215,127554490007592),(216,8120606761),(225,1040432131048800296),(226,118757323235368),(227,118761551487112),(228,118761551487123),(229,124830114095201073207369768),(230,824255500510396573),(232,74357498019799896817729576),(234,118761685311528),(235,69521204589672051368189992),(237,1040457422299242536),(238,1040449724912951336),(248,1044962119424999464),(249,1753184),(250,8523364136588206456872),(253,1035945020606062697),(258,70126146970689749872869416),(260,100617327550504),(267,115465033918169381509677135),(268,900786452974854240),(269,102762273727453680422559797),(270,126455716831369),(271,711654512695975969),(274,9076838541687533264936),(280,1031434827398684712),(283,117107988775046),(284,1035937877672796214),(285,38388006895683748143276049),(316,114860939934234693262360653),(325,127006210973855),(340,8080633274370178130068),(369,1112515566226948150),(376,104465886920854),(380,1720444885033271358),(386,4095636594410694066220),(395,1531277205459083284),(410,21103644591356310488466181659103166495),(423,103371053684300245210218518),(430,14363033724),(441,4685909891720541708343),(451,1720444885033271343),(475,12027736547755672788998),(477,954863183070994486),(479,7822239228153448603702),(494,100615448461398),(510,1044931881580167208),(518,1450024),(532,3579060206902842753046),(538,1022576860456655824562393112658),(589,118761685508232),(595,115757857240823535854067743),(652,12618144960200965808201),(661,1071984270166769830),(666,12986944728737324982289),(676,11437553313092724973609),(730,12819202207),(761,37782326446705681499455508),(772,124807321936022),(790,66527366291512),(791,14093884498192760496175),(798,8486403093895547002934),(813,1819512527466643500),(814,1842030525603495980),(815,1783483730447679532),(825,3547445),(828,3547409),(837,3547423),(839,3318049),(860,115465919361883271307444302),(861,8486529194685113376822),(863,3137847),(865,12685000861),(866,3547447),(872,8486403079601895841820),(873,14020097521897922011165),(878,3006791),(888,1523889),(898,8121016393),(912,3514721),(1019,103365905580191),(1035,11073994836),(1063,66527433252917),(1076,1026930674659958889),(1081,274853519318478454370626551814),(1082,8412616117600708796470),(1086,1035953272043544681),(1119,1035953267077488745),(1127,905320291856646280),(1135,1540282755446382614),(1146,14093884498192760234015),(1147,3416445),(1156,3383679),(1169,3137889),(1176,3416405),(1177,29319919527918515348176916),(1187,240188780772708476631948460052),(1196,963883583378350217),(1203,118761685704840),(1206,8120623157),(1210,8560262140434176327816),(1237,118757793005701),(1242,3449175),(1246,314473645684251975838515740710),(1264,232759024547746369773009969159),(1282,932341889620869256),(1283,37783433354950489835978772),(1284,12819292332),(1293,8117526762517597233299),(1297,12282282143),(1299,959367336615452819),(1305,4686035998005518393373),(1319,38386973855493776128262164),(1338,1035945576267300947),(1376,14093884498192089202719),(1379,12987079838376689066064),(1389,38388006895683750760792096),(1409,954863736451006548),(1428,932341890560434316),(1450,574473094970082794893887996036),(1455,38387896273767753061204000),(1463,66527366520888),(1476,14647106643980540108804),(1478,14647097636781151133702),(1479,118760745984135),(1527,900820540922560584),(1531,702630816807034901),(1532,544755883902032456230150242424),(1537,14093884498193632993367),(1546,110510717608056),(1560,6715317451105015078933),(1566,1035937873579024485),(1578,1035945022283628572),(1580,972858888204566544),(1584,100064014835765),(1586,1035937873914699881),(1602,1107986125325435030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x16c56389230d71 0x152200ac51108ba 0x14200cc62f0d7e 0x28c56384eb0322) (w 0xcb43dc80f70552 0xbe43bd8721112a 0xc8c20683690686 0xdcc46a85110002)) (q (w 0x1445288d7110a 0x23140398124803f 0xbb41a7879703be 0x7c3ec81110a6a) (w 0x1dec36289b50e42 0xd0c17c877d0ef2 0xa8c20688d506d2 0x144444280010646))) (q (q (w 0x7e00288a511ae 0x1e5c03980070059 0x1c8444a853501ee 0xbe43ec877b0046) (w 0xda41a183571412 0x103446a832d0f72 0x4191801f108e 0x229446b8511110a)) (q (w 0x10cc00a4007800a 0x843fb879717f2 0x23543188a1b0346 0x22141b9889501ee) (w 0x2ca404687f6803f 0x10cc00a8797053e 0x4243a8801f010e 0x643dc800d0cba)))) (q (q (q (w 0xcb4193832b0006 0x1f6444a88d50c62 0x232c17e803906e6 0x235c44280010646) (w 0xe0038005114a 0x3644281210069 0xa7c0468a0906d1 0x10a419a818c802b)) (q (w 0x62c17c401f8a22 0x7c33c8909015e 0x69c29a87250e36 0x543cb805908ba) (w 0x53c03e800d0fb2 0x225407b8181030a 0x13ac27884ed09ea 0x144444288cb10d6))) (q (q (w 0x8740a5401f8c62 0x34178836909a6 0x22941ab81210516 0x10a4182818c801b) (w 0x62c05740218a22 0x1c940108adb0cf2 0x69c29a801716be 0x543cb805908ba)) (q (w 0x6040c2814f00fa 0x1f64011889501ee 0x18c42888885001a 0xcac19687b9003e) (w 0xc42388d5064e 0x419188d7000e 0x1bc2006c005114a 0xbc41b4829f0172))))) (q (q (q (q (w 0x2b6a010c3570242 0x69c00b8b5f060a 0x18c4288805908ba 0x29428c88c4802f) (w 0x17b40c185410b26 0x9e432185bb04be 0x1dec47b89b50e42 0x113c17c87770ef2)) (q (w 0x2dc1a18a0900ce 0x542318369140a 0x10cc00b8797053e 0x1f640118895010e) (w 0x1ee400f800d0042 0x18c419683270656 0x1c001884711aa 0xc8c43588d70a22))) (q (q (w 0x1445288850002 0x77c03f89bc8007 0x24c0b48343112a 0x103403c803b06d2) (w 0xcb43dc80030646 0x1445285110002 0x1e15188d50c62 0x5ba006c4d10055)) (q (w 0x1c1c22d80830ce6 0xc5c4998a071712 0x27840d58b8d149e 0x225423784f1017a) (w 0xc4358187001a 0xa8c3188511065a 0x196c347865f05fa 0x229446b80070032)))) (q (q (q (w 0xc9c465832b000a 0x23d2006c00111aa 0x343ec834b094e 0x14452800705fa) (w 0x71a003c8d711aa 0x3626881c9182a 0x11a414f80150175 0x2f40d3879700ea)) (q (w 0x843ec800d112a 0x21ac46b8007108e 0xc8c00288a51196 0x235419687b90006) (w 0x8240e840018002 0x1884076810105ee 0x1607582368007 0x3dc0908a270091))) (q (q (w 0x36002814c800f 0x560e28005028d 0x4200bc06d1355 0x445840198236) (w 0x76310801c8003 0x227a00fc61f05c5 0x8600088ad005e 0x2272011c62b0001)) (q (w 0x408288790b16 0xac0ee81f28057 0x8940f9402b915a 0xae01588ad0c42) (w 0x401182ff107d 0x25b4000402b8056 0x444d58012805b 0x4e042811d024e)))))) (q (q (q (q (q (w 0xac01ac6270001 0x21400b83dc8057 0xde00987a4802f 0x205c08d80110049) (w 0x9607681010006 0x522015c0310055 0x212a018c12903ea 0x960168489004a)) (q (w 0x602006cb8f0019 0x12cc06683d7027a 0x50c07e81090272 0x14d43c4807302d2) (w 0x1c8400785b50f8a 0x1de43bd8875136a 0xda41a182f90c4e 0x9428880010952))) (q (q (w 0x1034076855d0056 0x3e07b802d1072 0x2564224836304f9 0x36c2eb80f90a56) (w 0x12a43d2800f0d86 0x3e20680ed005a 0x3c00180190385 0x3f4002400f881a)) (q (w 0x47c03981690286 0x1f143c481db081a 0x189c0e5857d10ea 0x28cc369823b0ece) (w 0x942888001001e 0x3e016855d0056 0x1f145c7800518b1 0x24c3d28a330476)))) (q (q (q (w 0x1344027807901a2 0x94288800f07a2 0x3e016855d0056 0x404313857d004d) (w 0x4016800f1092 0x36268800c801f 0x3b4001813f035d 0x28cc3d780170202)) (q (w 0x20f40808a230f9e 0xb4012855d0056 0x28cc01b4027801e 0x5dc00280310f8a) (w 0xac01384cd03aa 0x9601680250aba 0xc0d7806d07b9 0x20f4080800f01da))) (q (q (w 0x2122007c00f005a 0x13340ea80050062 0x3e0168025001e 0x2562012c21b0c8d) (w 0x22c00e81af0baa 0x5542be810110d2 0x212c31381010afa 0x2c0a00ec02d0002)) (q (w 0x3b400181af00da 0xb4007883b0202 0x24c447b80248007 0x6c41c402589e2) (w 0xbe408483d70686 0x1c743bb88df158e 0x8c27880250e16 0x3c016835d0c62))))) (q (q (q (q (w 0xac00e806b0a22 0x400186270aba 0x3c403c81f08007 0x85c01e88728037) (w 0x237c5638c03070e 0x94385871d0eee 0xd7431883bb0046 0x20ec035846f0a22)) (q (w 0xac00183d10036 0x74016800f0aba 0x1ebc519835c8007 0x6c3e784d3002e) (w 0xc41e81011446 0x3c2ae802b003a 0x1340054003805a 0x251a005c4cf0246))) (q (q (w 0x26ac10f83bf1862 0x2c3e2851700ee 0xfec1be803308a6 0x20ec425819512ea) (w 0x3c40ee83c116aa 0xbc267802900f2 0x3c0168003003e 0xe000855d0056)) (q (w 0x2e0e380190029 0x401680030471 0x46328034801f 0x1aec01a40158006) (w 0x2a00bc04f0002 0x5400b801989a2 0x1e9200ac003005a 0x7cc01687c51466)))) (q (q (q (w 0x1e400a800d0126 0x213c424400d801e 0x4001800d03f6 0x140608794801b) (w 0x288c3da81650476 0x3e0018121000e 0xda417880f50d85 0x24245608343002f)) (q (w 0x4fc3ca85350e36 0x814288800300e6 0x28cc3688c550016 0x21f4206800f0faa) (w 0xc43f80350afa 0x1e32007c5110002 0x59411d80050182 0x4840038a230f56))) (q (q (w 0x63c04d8098800b 0x13d4276868b11ee 0x2b6c121877d0eee 0x5c1a18a091582) (w 0x34c3c6814f034e 0x1cc09f847f056e 0x1034440813b0022 0x3dc0018035187a)) (q (w 0x1f2c51987ab0016 0x3c3828511000a 0x4ac5f740078002 0x3dc003814307fa) (w 0x143e58a330f56 0x103401a857d10fa 0x4001800f0e0a 0x540f980190a22))))))) (q (q (q (q (w 0x7ec3134005801a 0x160008003000a 0xc44f862d10f1 0x1e00082ff000a) (w 0x1c0278b6f1139 0xc44f800105fe 0x1c1443c4007800a 0xc44f80010017)) (q (w 0x1c41e8019000a 0x31840004005800a 0xc0168842800f 0x191c0b58316801b) (w 0x3e21a87670dfa 0x20ec31383bb08de 0x4288800d005a 0x7cc0038631000a))) (q (q (w 0x17ca003c00506ba 0x2fdc3de800d865a 0x3a41fe81cd036a 0x6940d7840d01ea) (w 0x7cc03c857d117e 0x226402586270196 0x1c0008003000a 0xedc36e86b88023)) (q (w 0x2b1c10b803d07ae 0x1c2c38e877711be 0x14443138023004a 0x224453a811700d6) (w 0x1400080030056 0x1e3a00ac0110c62 0x2c411d8097119e 0x321430487ad0bfa)))) (q (q (q (w 0x3a45818a09039a 0xd42bf888f0462 0x1e401d81af01ea 0x1444206800510ee) (w 0x4400080070e0a 0x13c40074007802a 0x1444003846f0c4e 0x5400886310002)) (q (w 0x1e002835d03e6 0x1c001800b113d 0x374006400b8002 0x3d40da81cd0f5e) (w 0x10340d783fd01d2 0xd42be857f113a 0x20f40a8800b00f2 0x144458001005a))) (q (q (w 0xd740018007113e 0x1e0098005800a 0x1e943e28a331091 0x133c03c80070936) (w 0x1442580350c7a 0x20fc001802d0002 0x1e44b34007805a 0x2e0028007099e)) (q (w 0x862006c4cd03ad 0x2c0068021005e 0x1425480030002 0x40d88035000e) (w 0x12 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h64 h76 h80 h81 h92 h96 h120 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4021,(R u1 Z6 1),(R u1 Z6 1)⟩,Z982,(R u37 (R Z1888 u5 5) 37),(R u121 Z2932 121)⟩,⟨⟨Z259,Z4108,Z259,Z259⟩,Z1188,(R u121 Z2102 121),Z3420⟩,⟨Z503,Z1403,(R (R Z2376 u112 112) u126 126),Z3710⟩,⟨(R Z720 u80 80),Z1724,Z2650,Z3897⟩⟩,⟨⟨⟨Z61,Z4039,Z61,Z61⟩,Z1028,(R u101 Z1932 101),(R u121 Z3040 121)⟩,⟨⟨Z334,Z4127,Z334,Z334⟩,Z1235,Z2166,Z3517⟩,⟨(R u76 Z544 76),Z1496,Z2421,Z3762⟩,⟨Z776,Z1758,(R u120 Z2686 120),Z3943⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4057,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1987 101),Z3178⟩,⟨⟨(R u1 Z411 1),Z4148,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1305,Z2218,Z3577⟩,⟨(R u76 Z606 76),(R Z1551 u126 126),Z2541,Z3810⟩,⟨Z906,Z1799,Z2773,Z3963⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4089,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1129,(R u120 Z2043 120),Z3323⟩,⟨(R Z480 u12 12),Z1347,(R u101 Z2316 101),Z3639⟩,⟨Z656,(R u96 Z1634 96),Z2600,Z3861⟩,⟨Z941,(R Z1842 u44 44),(R u128 (R u120 Z2893 120) 128),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4025 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,Z989,(R u101 Z1892 101),(R u121 Z2936 121)⟩,⟨⟨Z284,(R Z4113 u127 127),Z284,Z284⟩,(R u120 Z1215 120),Z2117,Z3458⟩,⟨Z512,Z1447,Z2382,Z3716⟩,⟨Z730,Z1732,Z2657,Z3902⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4043,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1038,(R u101 Z1937 101),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R Z349 u69 69),(R Z4132 u127 127),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1248 57),Z2170,Z3525⟩,⟨(R u76 Z548 76),Z1510,(R (R Z2432 u112 112) u127 127),Z3773⟩,⟨Z792,Z1765,Z2700,Z3948⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4063 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1080 21),(R u101 Z1997 101),(R Z3183 u58 58)⟩,⟨⟨(R u65 Z440 65),(R Z4153 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1313 u58 58),Z2222,Z3583⟩,⟨(R (R u76 Z615 76) u92 92),Z1571,(R Z2565 u58 58),Z3820⟩,⟨Z923,Z1811,(R u120 Z2792 120),Z3968⟩⟩,⟨⟨⟨Z179,Z4094,Z179,Z179⟩,(R u21 Z1142 21),(R u120 Z2056 120),Z3329⟩,⟨(R u76 Z488 76),(R Z1364 u59 59),Z2325,Z3653⟩,⟨(R Z669 u69 69),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R Z2615 u59 59),Z3874⟩,⟨Z954,Z1846,(R u128 (R u120 Z2903 120) 128),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4029,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1012,(R u101 Z1898 101),(R u121 Z2942 121)⟩,⟨⟨Z291,Z4117,Z291,Z291⟩,(R u96 Z1219 96),(R Z2142 u58 58),Z3475⟩,⟨Z531,Z1470,Z2388,Z3722⟩,⟨Z762,Z1750,Z2667,Z3908⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4048 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1045 21),(R u101 Z1941 101),(R u57 Z3106 57)⟩,⟨⟨Z378,(R (R Z4138 u112 112) u124 124),Z378,Z378⟩,(R u121 Z1268 121),(R (R Z2194 u44 44) u59 59),Z3564⟩,⟨Z555,(R Z1521 u32 32),(R (R Z2458 u44 44) u64 64),Z3778⟩,⟨(R u21 (R u1 Z847 1) 21),Z1774,(R u37 (R u21 Z2720 21) 37),(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z139,Z4081,Z139,Z139⟩,(R u85 Z1103 85),Z2009,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z4160 u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1335 u92 92),(R u76 Z2264 76),Z3598⟩,⟨Z621,(R u96 Z1580 96),Z2588,Z3825⟩,⟨Z927,Z1818,Z2824,(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z183,(R Z4100 u126 126),Z183,Z183⟩,(R u85 Z1166 85),(R u57 Z2070 57),Z3337⟩,⟨Z495,(R Z1388 u92 92),Z2341,Z3661⟩,⟨Z683,(R u37 (R u1 Z1677 1) 37),Z2641,Z3879⟩,⟨Z968,Z1864,(R u57 Z2924 57),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4034,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1018,(R u37 Z1908 37),(R u121 Z2980 121)⟩,⟨⟨Z308,(R Z4123 u127 127),Z308,Z308⟩,(R u96 Z1225 96),Z2161,Z3508⟩,⟨(R u76 Z539 76),(R u85 Z1487 85),Z2394,Z3756⟩,⟨(R Z772 u80 80),Z1754,(R u120 Z2679 120),(R Z3916 u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4053,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1062 85),(R u37 Z1961 37),(R u57 Z3118 57)⟩,⟨⟨(R Z404 u80 80),Z4143,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u121 Z1280 121),Z2201,Z3570⟩,⟨Z564,(R u96 Z1537 96),(R u57 Z2490 57),Z3786⟩,⟨Z896,Z1791,(R u101 (R u85 Z2746 85) 101),(R Z3958 u124 124)⟩⟩,⟨⟨⟨Z160,(R Z4085 u112 112),Z160,Z160⟩,(R u85 Z1110 85),Z2022,Z3318⟩,⟨⟨Z469,(R (R Z4167 u126 126) u127 127),Z469,Z469⟩,Z1339,(R u101 Z2307 101),Z3620⟩,⟨Z647,(R u96 Z1587 96),Z2592,Z3837⟩,⟨(R Z932 u81 81),Z1828,(R Z2858 u127 127),(R Z3978 u124 124)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4104,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1170 85),(R u57 Z2083 57),Z3399⟩,⟨(R u76 Z499 76),(R Z1392 u92 92),Z2346,Z3670⟩,⟨Z705,(R u101 (R u65 Z1703 65) 101),Z2645,Z3883⟩,⟨Z972,Z1868,(R u57 Z2928 57),(R Z4015 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4022,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z983 u81 81),(R u101 Z1889 101),(R u121 Z2933 121)⟩,⟨⟨Z261,Z4109,Z261,Z261⟩,Z1194,(R u121 Z2106 121),Z3424⟩,⟨Z504,Z1409,(R (R Z2378 u112 112) u126 126),Z3712⟩,⟨(R Z721 u80 80),Z1726,Z2651,Z3898⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4040,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1031,(R u101 Z1933 101),(R u121 Z3041 121)⟩,⟨⟨Z335,Z4128,Z335,Z335⟩,(R u57 Z1239 57),Z2167,Z3519⟩,⟨(R u76 Z545 76),Z1500,Z2426,Z3763⟩,⟨Z779,Z1760,Z2689,Z3944⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4058,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R u101 Z1988 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4149,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1310 u58 58),Z2219,Z3578⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z1553,Z2553,Z3814⟩,⟨Z920,Z1800,(R Z2776 u56 56),Z3964⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4090,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 Z1130 21),(R u120 Z2047 120),Z3325⟩,⟨(R Z481 u12 12),Z1353,(R u101 Z2317 101),Z3644⟩,⟨Z657,(R u128 (R u96 Z1636 96) 128),Z2601,Z3866⟩,⟨Z944,(R Z1843 u44 44),(R u128 (R u120 Z2894 120) 128),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4026,(R u65 Z23 65),(R u65 Z23 65)⟩,Z992,(R u101 Z1894 101),(R u121 Z2937 121)⟩,⟨⟨Z285,Z4114,Z285,Z285⟩,(R u96 Z1216 96),(R (R Z2138 u44 44) u58 58),Z3467⟩,⟨Z525,(R u21 Z1449 21),Z2383,Z3718⟩,⟨Z741,Z1734,Z2661,Z3905⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4044,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1039 u92 92),(R u101 Z1938 101),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R Z352 u69 69),(R Z4133 u112 112),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1251 57),Z2185,Z3545⟩,⟨Z550,Z1518,(R (R Z2433 u112 112) u127 127),Z3774⟩,⟨(R (R Z798 u12 12) u32 32),Z1770,(R u37 (R u21 Z2710 21) 37),Z3949⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4064 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1083 21),(R u101 Z1998 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z441 65),(R Z4156 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1314 u58 58),Z2251,Z3587⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z1572,Z2571,Z3821⟩,⟨Z924,Z1813,(R Z2804 u126 126),Z3969⟩⟩,⟨⟨⟨Z180,(R Z4097 u124 124),Z180,Z180⟩,(R u21 Z1144 21),(R Z2059 u112 112),Z3331⟩,⟨(R u76 Z489 76),(R Z1365 u59 59),Z2329,Z3654⟩,⟨(R Z670 u69 69),Z1659,(R Z2616 u59 59),Z3875⟩,⟨Z956,Z1848,(R u128 (R u120 Z2905 120) 128),Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4031 u124 124),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1013,(R u101 Z1901 101),(R u121 Z2943 121)⟩,⟨⟨Z293,Z4119,Z293,Z293⟩,Z1220,(R (R Z2143 u44 44) u58 58),Z3488⟩,⟨Z532,(R u85 Z1475 85),Z2389,Z3724⟩,⟨Z765,Z1751,(R u120 Z2674 120),Z3910⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4049 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1046 21),Z1958,(R u57 Z3111 57)⟩,⟨⟨(R Z400 u80 80),(R (R Z4139 u112 112) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u121 Z1271 121),(R (R Z2195 u44 44) u59 59),Z3566⟩,⟨Z556,(R u96 Z1527 96),(R Z2459 u64 64),Z3780⟩,⟨(R u21 (R u1 Z849 1) 21),Z1775,(R u101 (R u85 Z2736 85) 101),Z3953⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,(R u85 Z1107 85),Z2011,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z455,(R Z4161 u127 127),Z455,Z455⟩,(R Z1336 u92 92),(R (R Z2270 u112 112) u124 124),Z3604⟩,⟨Z622,(R u96 Z1582 96),Z2589,Z3830⟩,⟨Z928,Z1821,(R Z2829 u56 56),Z3973⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4101 u127 127),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1167 85),(R u57 Z2074 57),Z3339⟩,⟨(R u76 Z496 76),(R Z1389 u92 92),Z2342,Z3663⟩,⟨Z694,(R u37 (R u1 Z1678 1) 37),Z2642,Z3880⟩,⟨Z969,Z1865,(R u57 Z2925 57),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4036,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1019,(R u37 Z1909 37),(R u121 Z2981 121)⟩,⟨⟨Z309,(R Z4124 u112 112),Z309,Z309⟩,(R u120 (R u96 Z1226 96) 120),Z2162,Z3509⟩,⟨(R u76 Z541 76),(R u85 Z1488 85),Z2399,Z3758⟩,⟨(R Z773 u80 80),Z1755,(R u120 Z2680 120),(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4054,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1066 85),(R u37 Z1970 37),(R u57 Z3124 57)⟩,⟨⟨(R Z405 u80 80),(R Z4145 u124 124),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1288,Z2202,Z3572⟩,⟨(R u76 Z593 76),(R u96 Z1538 96),Z2511,Z3787⟩,⟨Z897,Z1796,Z2753,(R Z3959 u126 126)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4086 u112 112),(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1111 85),Z2026,Z3319⟩,⟨Z477,(R Z1340 u92 92),(R u101 Z2310 101),Z3632⟩,⟨Z648,Z1591,Z2593,Z3840⟩,⟨(R Z933 u81 81),Z1830,(R u128 (R u120 Z2887 120) 128),(R Z3979 u126 126)⟩⟩,⟨⟨⟨Z190,(R Z4105 u112 112),Z190,Z190⟩,(R u85 Z1171 85),(R u121 Z2093 121),Z3412⟩,⟨(R u76 Z500 76),Z1393,Z2348,Z3689⟩,⟨Z717,(R u101 (R u65 Z1704 65) 101),Z2646,Z3885⟩,⟨Z979,Z1869,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4023,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z985 u81 81),(R u101 Z1890 101),(R u121 Z2934 121)⟩,⟨⟨Z262,(R Z4111 u124 124),Z262,Z262⟩,(R (R Z1206 u32 32) u56 56),(R u121 Z2109 121),Z3427⟩,⟨Z505,(R (R Z1415 u12 12) u32 32),(R (R Z2379 u112 112) u126 126),Z3713⟩,⟨(R Z723 u80 80),Z1727,Z2655,Z3900⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4041 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1036 u92 92),(R u101 Z1934 101),(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z343,(R Z4130 u124 124),Z343,Z343⟩,(R u57 Z1242 57),Z2168,Z3521⟩,⟨(R u76 Z546 76),Z1506,(R (R Z2429 u112 112) u127 127),Z3764⟩,⟨Z781,Z1761,(R u120 Z2692 120),Z3945⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4060,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1077 21),(R u101 Z1995 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4151 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1311 u58 58),Z2220,Z3579⟩,⟨(R (R u76 Z613 76) u80 80),Z1566,(R Z2562 u58 58),Z3816⟩,⟨Z921,Z1801,(R Z2777 u56 56),Z3965⟩⟩,⟨⟨⟨Z177,Z4092,Z177,Z177⟩,(R u21 Z1131 21),(R u120 Z2049 120),Z3327⟩,⟨(R Z482 u12 12),Z1355,(R u101 Z2320 101),Z3645⟩,⟨Z663,(R u128 (R u96 Z1641 96) 128),Z2604,Z3868⟩,⟨Z945,(R Z1844 u44 44),(R u128 (R u120 Z2900 120) 128),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1010,(R u101 Z1895 101),(R u121 Z2938 121)⟩,⟨⟨Z287,(R Z4115 u112 112),Z287,Z287⟩,(R u120 (R u96 Z1217 96) 120),(R (R Z2140 u44 44) u58 58),Z3470⟩,⟨Z528,(R u21 Z1452 21),Z2385,Z3719⟩,⟨Z747,Z1735,Z2662,Z3906⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4045,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1040 u92 92),(R u101 Z1939 101),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨Z353,(R Z4134 u112 112),Z353,Z353⟩,Z1256,(R (R Z2191 u44 44) u59 59),Z3560⟩,⟨Z551,Z1519,(R (R Z2456 u44 44) u64 64),Z3775⟩,⟨(R u21 (R u1 Z836 1) 21),Z1771,(R u37 (R u21 Z2716 21) 37),Z3950⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4079,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1085 21),(R u101 Z1999 101),Z3231⟩,⟨⟨(R u65 Z443 65),(R Z4157 u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1319,(R u76 Z2253 76),Z3589⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z1573,Z2577,Z3823⟩,⟨Z925,Z1814,Z2806,Z3970⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4098 u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1156 85),Z2064,Z3333⟩,⟨Z491,(R Z1367 u59 59),Z2332,Z3656⟩,⟨Z671,(R u37 (R u1 Z1666 1) 37),(R Z2618 u59 59),Z3876⟩,⟨Z959,Z1853,(R u120 Z2908 120),(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4032 u126 126),Z35,Z35⟩,Z1015,(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121)⟩,⟨⟨(R Z296 u69 69),(R Z4121 u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1222 96),Z2150,Z3491⟩,⟨(R Z533 u12 12),(R u85 Z1481 85),Z2390,Z3735⟩,⟨Z767,Z1752,Z2676,Z3911⟩⟩,⟨⟨⟨Z88,Z4051,Z88,Z88⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),(R u57 Z3112 57)⟩,⟨⟨(R Z401 u80 80),(R (R Z4140 u112 112) u127 127),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u121 Z1274 121),Z2198,Z3568⟩,⟨Z557,(R u96 Z1529 96),(R (R Z2460 u44 44) u64 64),Z3783⟩,⟨Z883,Z1785,(R u101 (R u85 Z2742 85) 101),Z3954⟩⟩,⟨⟨⟨Z151,Z4083,Z151,Z151⟩,(R u85 Z1108 85),Z2016,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z459,(R (R Z4165 u124 124) u126 126),Z459,Z459⟩,(R Z1337 u92 92),Z2299,Z3608⟩,⟨(R Z640 u5 5),(R u96 Z1584 96),Z2590,Z3833⟩,⟨Z929,Z1822,(R u120 Z2838 120),Z3974⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4102 u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1168 85),(R u57 Z2076 57),Z3341⟩,⟨(R u76 Z497 76),(R Z1390 u92 92),Z2343,Z3665⟩,⟨Z695,(R u101 (R u65 Z1692 65) 101),Z2643,Z3881⟩,⟨Z970,Z1866,(R u57 Z2926 57),(R Z4011 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4037,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1021,(R u37 Z1911 37),(R u121 Z2982 121)⟩,⟨⟨Z331,Z4125,Z331,Z331⟩,(R u120 Z1227 120),Z2164,Z3512⟩,⟨(R u76 Z542 76),(R u85 Z1490 85),Z2401,Z3759⟩,⟨(R Z774 u80 80),Z1756,Z2683,Z3940⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4055,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1068 85),(R u101 Z1985 101),(R u121 Z3150 121)⟩,⟨⟨Z406,(R Z4146 u126 126),Z406,Z406⟩,Z1294,Z2205,Z3574⟩,⟨(R u76 Z595 76),(R u96 Z1540 96),(R u121 Z2516 121),Z3789⟩,⟨Z898,Z1797,Z2770,(R Z3960 u127 127)⟩⟩,⟨⟨⟨Z173,Z4087,Z173,Z173⟩,(R u85 Z1112 85),Z2029,Z3321⟩,⟨Z478,Z1341,(R u101 Z2311 101),Z3635⟩,⟨Z650,Z1596,Z2594,Z3841⟩,⟨(R Z934 u81 81),(R Z1839 u44 44),(R u120 Z2888 120),(R Z3980 u127 127)⟩⟩,⟨⟨⟨Z247,Z4106,Z247,Z247⟩,Z1180,(R u121 Z2096 121),Z3415⟩,⟨(R u76 Z501 76),Z1396,Z2362,Z3707⟩,⟨(R Z718 u80 80),Z1712,Z2647,Z3886⟩,⟨Z980,Z1870,(R u121 Z2930 121),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4024,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z988 u81 81),(R u101 Z1891 101),(R u121 Z2935 121)⟩,⟨⟨(R Z270 u5 5),(R Z4112 u126 126),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u96 Z1213 96),Z2112,Z3449⟩,⟨Z510,(R (R Z1419 u12 12) u32 32),(R (R Z2381 u112 112) u126 126),Z3715⟩,⟨Z724,Z1728,Z2656,Z3901⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4042,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1037 u92 92),(R u101 Z1936 101),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R Z348 u69 69),(R Z4131 u126 126),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u57 Z1245 57),Z2169,Z3524⟩,⟨(R u76 Z547 76),Z1507,(R (R Z2431 u112 112) u127 127),Z3769⟩,⟨Z786,Z1763,(R Z2697 u124 124),Z3947⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4062 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1078 21),(R u101 Z1996 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z437 65),(R Z4152 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1312 u58 58),Z2221,Z3582⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z1569,(R Z2563 u58 58),Z3817⟩,⟨Z922,Z1808,(R u120 Z2791 120),Z3967⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4093,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1133 21),(R u120 Z2053 120),Z3328⟩,⟨(R u76 Z486 76),(R Z1363 u59 59),(R u101 Z2322 101),Z3652⟩,⟨(R Z668 u69 69),(R u128 (R u96 Z1647 96) 128),Z2613,Z3873⟩,⟨Z946,Z1845,(R u128 (R u120 Z2902 120) 128),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4028,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1011,(R u101 Z1896 101),(R u121 Z2939 121)⟩,⟨⟨Z288,Z4116,Z288,Z288⟩,(R u120 Z1218 120),(R (R Z2141 u44 44) u58 58),Z3473⟩,⟨Z530,(R u21 Z1461 21),Z2387,Z3721⟩,⟨Z748,Z1737,Z2663,Z3907⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4047 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1041 u92 92),(R u101 Z1940 101),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z375,(R Z4136 u112 112),Z375,Z375⟩,(R u121 Z1265 121),(R (R Z2193 u44 44) u59 59),Z3563⟩,⟨Z554,Z1520,(R Z2457 u44 44),Z3776⟩,⟨(R u21 (R u1 Z842 1) 21),Z1773,(R u37 (R u21 Z2719 21) 37),Z3951⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4080,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1086 21),(R u101 Z2000 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z4159 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1331,(R u76 Z2258 76),Z3591⟩,⟨Z618,(R Z1574 u32 32),Z2583,Z3824⟩,⟨Z926,Z1817,Z2823,Z3971⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4099 u126 126),(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1157 85),(R u57 Z2067 57),Z3335⟩,⟨Z492,Z1384,Z2335,Z3660⟩,⟨Z677,(R u37 (R u1 Z1672 1) 37),Z2639,Z3878⟩,⟨Z967,Z1859,(R u57 Z2923 57),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4033 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1016,Z1905,(R u121 Z2945 121)⟩,⟨⟨(R Z298 u69 69),(R Z4122 u126 126),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 (R u96 Z1223 96) 120),Z2154,Z3505⟩,⟨(R Z534 u12 12),(R u85 Z1482 85),Z2392,Z3739⟩,⟨(R Z771 u80 80),Z1753,Z2677,(R Z3915 u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4052,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1060 85),(R u37 Z1960 37),(R u57 Z3117 57)⟩,⟨⟨(R Z403 u80 80),Z4141,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u121 Z1277 121),Z2200,Z3569⟩,⟨Z558,Z1532,(R (R Z2461 u44 44) u64 64),Z3784⟩,⟨Z894,Z1788,(R u101 (R u85 Z2745 85) 101),Z3956⟩⟩,⟨⟨⟨Z157,Z4084,Z157,Z157⟩,(R u85 Z1109 85),Z2020,Z3317⟩,⟨⟨Z466,(R (R Z4166 u124 124) u127 127),Z466,Z466⟩,(R Z1338 u92 92),(R u101 Z2304 101),Z3613⟩,⟨Z645,(R u96 Z1585 96),Z2591,Z3835⟩,⟨(R Z930 u81 81),Z1824,(R u120 Z2839 120),Z3976⟩⟩,⟨⟨⟨Z186,Z4103,Z186,Z186⟩,(R u85 Z1169 85),(R u57 Z2080 57),Z3372⟩,⟨(R u76 Z498 76),(R Z1391 u92 92),Z2345,Z3668⟩,⟨Z697,(R u101 (R u65 Z1698 65) 101),Z2644,Z3882⟩,⟨Z971,Z1867,(R u57 Z2927 57),(R Z4013 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4038,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1027,(R u37 Z1913 37),(R u121 Z3039 121)⟩,⟨⟨Z332,Z4126,Z332,Z332⟩,(R u120 (R u96 Z1228 96) 120),Z2165,Z3515⟩,⟨(R u76 Z543 76),(R u85 Z1493 85),Z2402,Z3760⟩,⟨(R Z775 u80 80),Z1757,(R u120 Z2685 120),Z3941⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4056 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1073 85),(R u101 Z1986 101),(R (R Z3155 u126 126) u127 127)⟩,⟨⟨(R u1 Z408 1),(R Z4147 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1300,Z2217,Z3575⟩,⟨(R u76 Z600 76),Z1543,(R Z2537 u81 81),Z3792⟩,⟨Z903,Z1798,Z2771,Z3961⟩⟩,⟨⟨⟨Z174,Z4088,Z174,Z174⟩,Z1128,(R Z2034 u56 56),Z3322⟩,⟨Z479,Z1344,(R u101 Z2313 101),Z3637⟩,⟨Z651,(R Z1605 u127 127),Z2595,Z3854⟩,⟨Z936,(R Z1840 u44 44),(R u128 (R u120 Z2890 120) 128),Z3981⟩⟩,⟨⟨⟨Z258,Z4107,Z258,Z258⟩,Z1182,(R u121 Z2100 121),Z3417⟩,⟨Z502,Z1398,Z2373,Z3708⟩,⟨(R Z719 u80 80),Z1723,Z2649,Z3896⟩,⟨Z981,(R u37 Z1873 37),(R u121 Z2931 121),Z4020⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
