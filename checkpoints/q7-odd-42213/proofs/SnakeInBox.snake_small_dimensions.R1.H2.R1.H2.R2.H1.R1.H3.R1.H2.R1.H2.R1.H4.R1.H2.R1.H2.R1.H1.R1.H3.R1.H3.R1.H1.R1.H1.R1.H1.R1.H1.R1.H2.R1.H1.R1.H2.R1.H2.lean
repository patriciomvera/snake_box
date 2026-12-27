import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136350717116456) (lf 57349) (lf 57349)) (lf 16040452239) (lf 1540278906820018198) (lf 3522845)) (node (node (lf 24740957921293) (lf 14227955796) (lf 24740957921293) (lf 24740957921293)) (lf 12819341499) (lf 127558718357668) (lf 3162443)) (node (lf 50029859676187) (lf 125907840344261) (lf 9298226494919463764140) (lf 3391859)) (node (lf 100617059360903) (lf 7315628109) (lf 8523833435) (lf 16912449564))) (node (node (node (lf 1089541) (lf 139650057355316) (lf 1089541) (lf 1089541)) (lf 16174686381) (lf 122060556427418) (lf 3162411)) (node (node (lf 10134659219) (lf 15772450916) (lf 10134659219) (lf 10134659219)) (lf 139100906021045) (lf 136905372803303) (lf 3424599)) (node (lf 1288063580369010702) (lf 56630687948871) (lf 140203907735727) (lf 3416479)) (node (lf 128104447385737) (lf 16040730831) (lf 139104060407996) (lf 16107044894))) (node (node (node (lf 1543577607) (lf 14227767363) (lf 1543577607) (lf 1543577607)) (lf 11363446580124630417428) (lf 68725718491165) (lf 3359031)) (node (node (lf 117110136283283) (lf 16913358972) (lf 117110136283283) (lf 117110136283283)) (lf 17114325179) (lf 9150666052579048063176) (lf 3539297)) (node (lf 55528894275589) (lf 44535120437257) (lf 9445818464107209818288) (lf 11274616848)) (node (lf 1532079) (lf 62127843385361) (lf 17249050873) (lf 14227767331))) (node (node (node (lf 1122313) (lf 16913031292) (lf 1122313) (lf 1122313)) (lf 34638307581975) (lf 2883664) (lf 3350935)) (node (lf 12282159251) (lf 680003) (lf 68727060930637) (lf 3539303)) (node (lf 30239724216359) (lf 1695949) (lf 2089143) (lf 286748)) (node (lf 15906349229) (lf 1531274456545771540) (lf 3514795) (lf 16912449571)))) (node (node (node (node (lf 286739) (lf 12080144436) (lf 286739) (lf 286739)) (lf 62125695688745) (lf 14564384981) (lf 3178789)) (node (node (lf 17043571204103) (lf 138552693194836) (lf 17043571204103) (lf 17043571204103)) (lf 1548349) (lf 61029808365607) (lf 3293515)) (node (lf 12483518610) (lf 125908377182341) (lf 62129856897071) (lf 3375481)) (node (lf 8486322024707295297670) (lf 14832738501) (lf 2072701) (lf 11274616862))) (node (node (node (lf 1409392645) (lf 116560447045686) (lf 1409392645) (lf 1409392645)) (lf 3959857203) (lf 6241869853) (lf 3309867)) (node (node (lf 1220629) (lf 139653278580836) (lf 1220629) (lf 1220629)) (lf 139100905971885) (lf 136904835915945) (lf 3359067)) (node (lf 319523) (lf 118211393167559) (lf 62129856946257) (lf 3539325)) (node (lf 1044931881915957384) (lf 14966972559) (lf 1720444884832075838) (lf 11274616867))) (node (node (node (lf 2617434119) (lf 15301640259) (lf 2617434119) (lf 2617434119)) (lf 12617949348) (lf 121510666338508) (lf 3506487)) (node (node (lf 117110136283269) (lf 138554572243056) (lf 117110136283269) (lf 117110136283269)) (lf 1144019321196298414) (lf 9150666052579047833768) (lf 3342691)) (node (lf 99517413531813) (lf 1477224663142154248) (lf 1007699) (lf 1597456)) (node (lf 1417261) (lf 132505178579145) (lf 3187075) (lf 15301640227))) (node (node (node (lf 40133315338245) (lf 117661166649416) (lf 40133315338245) (lf 40133315338245)) (lf 11437260579666835849238) (lf 1876069) (lf 3260741)) (node (lf 14429905047) (lf 1613893) (lf 68726792429613) (lf 3342701)) (node (lf 56627600613383) (lf 1695939) (lf 2039929) (lf 12214255644)) (node (lf 7449485359) (lf 121510330671253) (lf 3326223) (lf 98967321215016)))) (node (node (node (node (lf 1335429) (lf 117659824472116) (lf 1335429) (lf 1335429)) (lf 62125695639569) (lf 14564368585) (lf 3211559)) (node (node (lf 113811198697607) (lf 14362173526) (lf 113811198697607) (lf 113811198697607)) (lf 33538661785629) (lf 1612349146651181094) (lf 3375445)) (node (lf 15944730714125) (lf 8412670172895966150788) (lf 69826438291503) (lf 3473785)) (node (lf 10920724719606218145828) (lf 5436465223) (lf 1711436586065559612) (lf 1597470))) (node (node (node (lf 78582687194285503361908741) (lf 12214689846) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1482805) (lf 6241820749) (lf 3457327)) (node (node (lf 29139004465157) (lf 136354877866086) (lf 29139004465157) (lf 29139004465157)) (lf 69823216705567) (lf 132506789388457) (lf 3277149)) (node (lf 1368227) (lf 118210990497927) (lf 1657386792661942320) (lf 3441023)) (node (lf 385059) (lf 7583965263) (lf 1153061708313116862) (lf 12214255651))) (node (node (node (lf 10134560903) (lf 1925187) (lf 10134560903) (lf 10134560903)) (lf 103366241058964) (lf 122610177982670) (lf 3326265)) (node (node (lf 47830836371475) (lf 139654889193596) (lf 47830836371475) (lf 47830836371475)) (lf 1548465) (lf 876643) (lf 3457381)) (node (lf 125905424130181) (lf 128107668971721) (lf 679987) (lf 15301640208)) (node (lf 4094009381) (lf 6107603027) (lf 3260675) (lf 876579))) (node (node (node (lf 11342520455) (lf 15772221512) (lf 11342520455) (lf 11342520455)) (lf 66524279136309) (lf 1603336999258325028) (lf 3227975)) (node (lf 1777815) (lf 46734143692805) (lf 110016824881924623630434348) (lf 3309935)) (node (lf 88859811084653856798556166) (lf 1925339) (lf 25233924152) (lf 14227767324)) (node (lf 4228243471) (lf 120960574849172) (lf 3211543) (lf 109962437656616)))) (node (node (node (node (lf 1597575) (lf 15772057652) (lf 1597575) (lf 1597575)) (lf 132503030849705) (lf 12765696388745191374874) (lf 3375401)) (node (node (lf 1543675923) (lf 138552827412566) (lf 1543675923) (lf 1543675923)) (lf 11658617006051033448476) (lf 132506789404901) (lf 3490133)) (node (lf 10478164998020038606868) (lf 43435608825863) (lf 110621361574202983892762670) (lf 3219847)) (node (lf 10920724719606218129416) (lf 7449731087) (lf 139104127525053) (lf 15301640222))) (node (node (node (lf 11074183301) (lf 138550679928886) (lf 11074183301) (lf 11074183301)) (lf 31339638464533) (lf 6241755165) (lf 3424565)) (node (node (lf 10182836931262867980292) (lf 16108052592) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 69823216607263) (lf 136905372803273) (lf 3440993)) (node (lf 29139809902597) (lf 8486466157489704943750) (lf 141303419347121) (lf 229392)) (node (lf 1417379) (lf 7583965261) (lf 141304358969585) (lf 1335363))) (node (node (node (lf 11208417415) (lf 16107724912) (lf 11208417415) (lf 11208417415)) (lf 34638441930775) (lf 23623073872) (lf 3277117)) (node (lf 47832447049751) (lf 140750240579760) (lf 1941613) (lf 3408231)) (node (lf 8412490009117514285188) (lf 8560262138234951729288) (lf 2040023) (lf 16643981328)) (node (lf 11879686309) (lf 6107586579) (lf 3375365) (lf 16107044899))) (node (node (node (lf 13490004101) (lf 139651399532616) (lf 13490004101) (lf 13490004101)) (lf 1405189058262892584) (lf 128108474179749) (lf 3424585)) (node (lf 118757323341960) (lf 97926090784102505085681668) (lf 139104127590605) (lf 3441009)) (node (lf 127005338443943) (lf 7315529805) (lf 140754200363224) (lf 876572)) (node (lf 11879702695) (lf 188022327492678) (lf 3326235) (lf 126455112319016))))) (node (node (node (node (node (lf 155653) (lf 138549740404776) (lf 155653) (lf 155653)) (lf 8781505959783715618958) (lf 14967038151) (lf 3359007)) (node (node (lf 42333143965709) (lf 15772319828) (lf 42333143965709) (lf 42333143965709)) (lf 12685107355) (lf 129757741613220) (lf 3195211)) (node (lf 50029725442067) (lf 125908377215173) (lf 1957999) (lf 3506547)) (node (lf 127005338427527) (lf 14027432133) (lf 8523833403) (lf 17046683676))) (node (node (node (lf 1409359877) (lf 12214362166) (lf 1409359877) (lf 1409359877)) (lf 16174686377) (lf 1810525) (lf 3195179)) (node (node (lf 10403094675) (lf 131956697071716) (lf 10403094675) (lf 10403094675)) (lf 12685058221) (lf 132506789404873) (lf 3473751)) (node (lf 1288063580368977934) (lf 56630687883271) (lf 132507191861423) (lf 3441021)) (node (lf 792726454291169416) (lf 14027448463) (lf 1153060608667254972) (lf 16643981342))) (node (node (node (lf 2617319431) (lf 14228676692) (lf 2617319431) (lf 2617319431)) (lf 11363464594523139899412) (lf 105181121517887267174711324) (lf 3408183)) (node (node (lf 12147925125) (lf 17046683755) (lf 12147925125) (lf 12147925125)) (lf 12819292335) (lf 9150666052579048063144) (lf 3162467)) (node (lf 88253503491431971867082756) (lf 1477224663142154308) (lf 9445818464106941382832) (lf 12080021520)) (node (lf 1925295) (lf 7583965201) (lf 17249050865) (lf 14228414548))) (node (node (node (lf 22541129293831) (lf 17046683715) (lf 22541129293831) (lf 22541129293831)) (lf 11437260579666835947558) (lf 23623073872) (lf 3547567)) (node (lf 14429642899) (lf 811075) (lf 68727060930605) (lf 3178861)) (node (lf 56628003282983) (lf 1679555) (lf 1892567) (lf 1335324)) (node (lf 1433647) (lf 1531270608053633044) (lf 3547567) (lf 16912769148)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087703092) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26941055115281) (lf 14564384969) (lf 3227941)) (node (node (lf 25840603766799) (lf 139652204838996) (lf 25840603766799) (lf 25840603766799)) (lf 33539064504349) (lf 56631493189671) (lf 3342667)) (node (lf 14631002258) (lf 7822338331541218279556) (lf 69826572574799) (lf 3408249)) (node (lf 1384489) (lf 15906480325) (lf 68726792364093) (lf 12080021534))) (node (node (node (lf 2483200005) (lf 117659958689846) (lf 2483200005) (lf 2483200005)) (lf 3557187603) (lf 68725718605909) (lf 3326251)) (node (node (lf 29139004465171) (lf 15435915366) (lf 29139004465171) (lf 29139004465171)) (lf 1564735) (lf 128108608430249) (lf 3391835)) (node (lf 417827) (lf 127007486189767) (lf 62129856946225) (lf 3359103)) (node (lf 1044931881915941000) (lf 1712209) (lf 210015244730430) (lf 11275624488))) (node (node (node (lf 4764917767) (lf 15302418532) (lf 4764917767) (lf 4764917767)) (lf 12617949332) (lf 138553297944788) (lf 3522871)) (node (node (lf 954862087049461892) (lf 139654083887216) (lf 954862087049461892) (lf 954862087049461892)) (lf 1564861) (lf 1925227) (lf 3375461)) (node (lf 125905692598437) (lf 1477224663142137864) (lf 1007667) (lf 13422362640)) (node (lf 3288703013) (lf 114912791199944) (lf 3195139) (lf 15302156388))) (node (node (node (lf 40134925950981) (lf 125357748158536) (lf 40134925950981) (lf 40134925950981)) (lf 11437260579116744491030) (lf 59930162274341) (lf 3293509)) (node (lf 963870385950048390) (lf 46734412161093) (lf 68726792233005) (lf 3211631)) (node (lf 56628540203047) (lf 1794255) (lf 3080313) (lf 548892)) (node (lf 4228243495) (lf 120960776315076) (lf 3522833) (lf 100066832859176)))) (node (node (node (node (lf 1597573) (lf 125356405981236) (lf 1597573) (lf 1597573)) (lf 11215841098488869093392) (lf 16711885013) (lf 3227943)) (node (node (lf 13825597574) (lf 15772336214) (lf 13825597574) (lf 13825597574)) (lf 68723570810925) (lf 1612345298024710182) (lf 3391829)) (node (lf 33537051025429) (lf 1630279) (lf 69826438094895) (lf 3506553)) (node (lf 10920688686960707141640) (lf 7449747535) (lf 1711436585126035516) (lf 13422362654))) (node (node (node (lf 10000343173) (lf 15772074038) (lf 10000343173) (lf 10000343173)) (lf 33538661834773) (lf 8389369941) (lf 3178801)) (node (node (lf 46731190509573) (lf 138553901154406) (lf 46731190509573) (lf 46731190509573)) (lf 34638307647519) (lf 136904835899593) (lf 3318163)) (node (lf 1351717) (lf 127007083520135) (lf 1657386792527724592) (lf 3473791)) (node (lf 483363) (lf 5436465169) (lf 141304359002361) (lf 12215148598))) (node (node (node (lf 11208302727) (lf 1597547) (lf 11208302727) (lf 11208302727)) (lf 1499191) (lf 139652943790294) (lf 3391803)) (node (lf 47832446984211) (lf 17248526513) (lf 1007723) (lf 3506533)) (node (lf 125906229502117) (lf 8560262142083443769540) (lf 1666398938913718322) (lf 15435874320)) (node (lf 7315234853) (lf 5704933395) (lf 3293443) (lf 1925155))) (node (node (node (lf 13490004103) (lf 131954818023496) (lf 13490004103) (lf 13490004103)) (lf 66524279136297) (lf 1603340847750348836) (lf 3342663)) (node (lf 1220745) (lf 55530236715013) (lf 139104396091621) (lf 3342703)) (node (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 25233924152) (lf 14362001436)) (node (lf 7449600047) (lf 990910679573102740) (lf 3277079) (lf 116559507521576)))) (node (node (node (node (lf 1335443) (lf 131953475846196) (lf 1335443) (lf 1335443)) (lf 16174686383) (lf 14967087323) (lf 3408169)) (node (node (lf 1812111379) (lf 139652339056726) (lf 1812111379) (lf 1812111379)) (lf 11658900734477227884572) (lf 136904835916005) (lf 3539285)) (node (lf 10478164998020038557708) (lf 56630687899719) (lf 132507192058063) (lf 3309947)) (node (lf 92919941079177) (lf 12322920481182758518798) (lf 140754468831452) (lf 15435874334))) (node (node (node (lf 13221666949) (lf 139650191573046) (lf 13221666949) (lf 13221666949)) (lf 33538661720085) (lf 8389369885) (lf 3473717)) (node (node (lf 10182981046450943836164) (lf 16643981419) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11732412989545260630046) (lf 136905372803241) (lf 3473761)) (node (lf 55528894308389) (lf 1646665) (lf 9445818464107210014928) (lf 245776)) (node (lf 1532077) (lf 5436448785) (lf 17249067257) (lf 1597603))) (node (node (node (lf 13355901063) (lf 16643981379) (lf 13355901063) (lf 13355901063)) (lf 31339772698647) (lf 23623073872) (lf 3326269)) (node (lf 47832446984199) (lf 1597507) (lf 68727060930661) (lf 3424615)) (node (lf 8412526037914533249156) (lf 8560262142083443769480) (lf 2039991) (lf 16912449552)) (node (lf 15906250925) (lf 1744981) (lf 3416479) (lf 16107462768))) (node (node (node (lf 13490266249) (lf 117661971955796) (lf 13490266249) (lf 13490266249)) (lf 4228358203) (lf 130307497435301) (lf 3457353)) (node (lf 1269787) (lf 97926681079912863791333380) (lf 139104127590573) (lf 3457393)) (node (lf 100616656707719) (lf 6241755205) (lf 8523849851) (lf 1925148)) (node (lf 16040468655) (lf 188022327492630) (lf 3391773) (lf 11275165736))))) (node (node (node (node (node (lf 286725) (lf 139649252048936) (lf 286725) (lf 286725)) (lf 1450033) (lf 999917878962077846) (lf 3490079)) (node (node (lf 24740957888517) (lf 131955623329876) (lf 24740957888517) (lf 24740957888517)) (lf 12819325083) (lf 1062977070777794724) (lf 3244363)) (node (lf 10404224882845128286226) (lf 117111478853765) (lf 69826572574823) (lf 3539315)) (node (lf 8486322024707362447522) (lf 14832771277) (lf 8255135803) (lf 286750))) (node (node (node (lf 2483101701) (lf 13087719478) (lf 2483101701) (lf 2483101701)) (lf 1080961229026328744) (lf 6241869909) (lf 3244331)) (node (node (lf 10403111059) (lf 136354743648356) (lf 10403111059) (lf 10403111059)) (lf 16980091061) (lf 132506789404841) (lf 3490135)) (node (lf 1335331) (lf 98530627489893313900199942) (lf 9372022478413690945710) (lf 3473789)) (node (lf 1044931881915957412) (lf 16040714439) (lf 2089087) (lf 16912449566))) (node (node (node (lf 4764803079) (lf 14362001475) (lf 4764803079) (lf 4764803079)) (lf 11363464596172608667668) (lf 139103053766869) (lf 3424567)) (node (node (lf 14295408773) (lf 17047576702) (lf 14295408773) (lf 14295408773)) (lf 17114325175) (lf 8855486620552901755048) (lf 3228003)) (node (lf 88255274378863047984037892) (lf 12101424440460528091144) (lf 9445818463007429755056) (lf 12214255632)) (node (lf 1532067) (lf 101553901283135817486237712) (lf 17249018097) (lf 14362001443))) (node (node (node (lf 40134925950983) (lf 17047249022) (lf 40134925950983) (lf 40134925950983)) (lf 11437260579666835947542) (lf 6913040483) (lf 3178821)) (node (lf 12282159239) (lf 1614019) (lf 62129722466349) (lf 3244397)) (node (lf 30239321546759) (lf 1794253) (lf 1892535) (lf 11274616860)) (node (lf 3288719399) (lf 1531274456545656852) (lf 3383707) (lf 17046683683)))) (node (node (node (node (lf 1106053) (lf 109963242962996) (lf 1106053) (lf 1106053)) (lf 62125695672361) (lf 16711885015) (lf 3309861)) (node (node (lf 43432789811215) (lf 125358687682646) (lf 43432789811215) (lf 43432789811215)) (lf 68723570860085) (lf 61029808136231) (lf 3359055)) (node (lf 14631256219) (lf 8412634141899923931268) (lf 69826572574767) (lf 3424633)) (node (lf 26940786663461) (lf 15906611405) (lf 1711436586065690716) (lf 12214255646))) (node (node (node (lf 4630683653) (lf 125356540198966) (lf 4630683653) (lf 4630683653)) (lf 3959873587) (lf 51133398294557) (lf 3440941)) (node (node (lf 46731190509587) (lf 15772467302) (lf 46731190509587) (lf 46731190509587)) (lf 34638576148511) (lf 136905372803301) (lf 3440987)) (node (lf 811043) (lf 113812943986823) (lf 1657386792662171728) (lf 3383707)) (node (lf 385069) (lf 5436465225) (lf 210015244632126) (lf 12080021539))) (node (node (node (lf 4765048839) (lf 15435874371) (lf 4765048839) (lf 4765048839)) (lf 12148048020) (lf 138553297944780) (lf 3211577)) (node (node (lf 1237015) (lf 138555109113976) (lf 1237015) (lf 1237015)) (lf 1564849) (lf 893035) (lf 3391845)) (node (lf 99517145063557) (lf 119311039013061) (lf 811091) (lf 14227767312)) (node (lf 4094042157) (lf 131955422773452) (lf 3227907) (lf 15435874339))) (node (node (node (lf 40134926016521) (lf 126457259802696) (lf 40134926016521) (lf 40134926016521)) (lf 104465886920854) (lf 1603340847750594628) (lf 3342661)) (node (lf 1237141) (lf 55530505183301) (lf 110016824881924623630630988) (lf 3244399)) (node (lf 56628540137479) (lf 1925327) (lf 25233924152) (lf 1597468)) (node (lf 3154436111) (lf 120960776315028) (lf 3178773) (lf 11274838056)))) (node (node (node (node (lf 1204359) (lf 126455917625396) (lf 1204359) (lf 1204359)) (lf 11216124826914795126800) (lf 16711885001) (lf 3260711)) (node (node (lf 13825851535) (lf 131955757547606) (lf 13825851535) (lf 13825851535)) (lf 68723570810909) (lf 1612349146650951718) (lf 3424597)) (node (lf 51131384569883) (lf 47834058006599) (lf 110620845065368920025317422) (lf 3539321)) (node (lf 10920724715757726105608) (lf 7449731143) (lf 141304224653533) (lf 14227767326))) (node (node (node (lf 11074084997) (lf 131953610063926) (lf 11074084997) (lf 11074084997)) (lf 33538930286629) (lf 6241820701) (lf 3375413)) (node (node (lf 46732801187861) (lf 139653412798566) (lf 46732801187861) (lf 46732801187861)) (lf 69823216672815) (lf 136904835899561) (lf 3375457)) (node (lf 29140078370853) (lf 118211393151111) (lf 132507192107241) (lf 3506559)) (node (lf 10994736881380318609442) (lf 5436448841) (lf 141304359002353) (lf 548899))) (node (node (node (lf 13355786375) (lf 1925315) (lf 13355786375) (lf 13355786375)) (lf 34638441930803) (lf 139652943790286) (lf 3178813)) (node (lf 30238650327047) (lf 2105533) (lf 1941739) (lf 3539301)) (node (lf 125906229436549) (lf 7969930299079227113608) (lf 2089209) (lf 1925136)) (node (lf 7315365933) (lf 6107619411) (lf 3326211) (lf 1335403))) (node (node (node (lf 110512261111943) (lf 136352864600136) (lf 110512261111943) (lf 110512261111943)) (lf 66524279119913) (lf 130307766132933) (lf 3375433)) (node (lf 1777813) (lf 55531042086981) (lf 139104396091597) (lf 3375473)) (node (lf 100617059377319) (lf 5436448837) (lf 17249018089) (lf 15301640220)) (node (lf 7449468943) (lf 1761367) (lf 3326231) (lf 117659019165736)))) (node (node (node (node (lf 1597587) (lf 136351522422836) (lf 1597587) (lf 1597587)) (lf 11879686313) (lf 14832853147) (lf 3457321)) (node (node (lf 5570207763) (lf 126459138850916) (lf 5570207763) (lf 5570207763)) (lf 12685107381) (lf 128108608659657) (lf 3359063)) (node (lf 34636696838159) (lf 47833655336967) (lf 132507192058031) (lf 3375485)) (node (lf 128104447402149) (lf 14027448519) (lf 140754468831420) (lf 876574))) (node (node (node (lf 13221798021) (lf 13422362691) (lf 13221798021) (lf 13221798021)) (lf 11363464596172608782372) (lf 68725718556749) (lf 3506485)) (node (node (lf 12147925139) (lf 16644923512) (lf 12147925139) (lf 12147925139)) (lf 11732696719070832476190) (lf 132506789159081) (lf 3490145)) (node (lf 55528088969221) (lf 44535120453701) (lf 9445818464107210014896) (lf 286736)) (node (lf 1925293) (lf 7583965257) (lf 17249067249) (lf 13422362659))) (node (node (node (lf 13356032135) (lf 16644595832) (lf 13356032135) (lf 13356032135)) (lf 34638307680279) (lf 2883676) (lf 3277119)) (node (lf 10256632915856606773254) (lf 565315) (lf 62129722662989) (lf 3457383)) (node (lf 8412526040113556504708) (lf 8560262142083443753096) (lf 2089191) (lf 17046683664)) (node (lf 12684992677) (lf 51132995510293) (lf 3449251) (lf 16643981347))) (node (node (node (lf 900812293645844612) (lf 125358553464916) (lf 900812293645844612) (lf 900812293645844612)) (lf 8254890043) (lf 129757943210180) (lf 3490121)) (node (lf 17044376608787) (lf 97926681115943859833552900) (lf 8855504637150434525356) (lf 3482023)) (node (lf 127005875314855) (lf 7315497029) (lf 8389615707) (lf 16107044892)) (node (lf 12819226791) (lf 1540278906820018198) (lf 3440925) (lf 15771959336))))) (node (node (node (node (node (lf 286727) (lf 100067638165556) (lf 286727) (lf 286727)) (lf 26941189333009) (lf 119311441764553) (lf 3522847)) (node (node (lf 1171471) (lf 136353669906516) (lf 1171471) (lf 1171471)) (lf 104466222637210) (lf 1892455) (lf 3260747)) (node (lf 10404369013426366930962) (lf 125908377247941) (lf 62129856897103) (lf 3252619)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 114248139091603012690067514) (lf 1335326))) (node (node (node (lf 4630585349) (lf 109963377180726) (lf 4630585349) (lf 4630585349)) (lf 3691421747) (lf 8389369947) (lf 3260715)) (node (node (lf 84672462880915) (lf 138553766936676) (lf 84672462880915) (lf 84672462880915)) (lf 16980091053) (lf 136904835915977) (lf 3539287)) (node (lf 303139) (lf 98531217785703672605851654) (lf 1974385) (lf 3506557)) (node (lf 1044928033423917192) (lf 16040845519) (lf 210015244730478) (lf 17046683678))) (node (node (node (lf 4764852231) (lf 14362894422) (lf 4764852231) (lf 4764852231)) (lf 103915996881045) (lf 139103053717709) (lf 3473719)) (node (node (lf 14295670933) (lf 136355548954736) (lf 14295670933) (lf 14295670933)) (lf 17114325167) (lf 9150634525732254580904) (lf 3309923)) (node (lf 88255274414894044026257412) (lf 1477220814650114056) (lf 1007715) (lf 548880)) (node (lf 1053944579064430754) (lf 132505178595529) (lf 3162371) (lf 14362632278))) (node (node (node (lf 22541129293829) (lf 116561655005256) (lf 22541129293829) (lf 22541129293829)) (lf 11437233557518980268054) (lf 106993846205060452603936802) (lf 3227973)) (node (lf 14429642887) (lf 1630403) (lf 68726792429645) (lf 3309933)) (node (lf 56628540153895) (lf 1925325) (lf 1761463) (lf 12080021532)) (node (lf 4228259887) (lf 121510599237781) (lf 3178761) (lf 17046986878)))) (node (node (node (node (lf 1204357) (lf 116560312827956) (lf 1204357) (lf 1204357)) (lf 62125695672337) (lf 136903762026697) (lf 3326245)) (node (node (lf 9961593105863934074886) (lf 126458199326806) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 68723570860061) (lf 1612349146651181126) (lf 3178833)) (node (lf 119859250946194) (lf 8412670170696942895236) (lf 69826438291535) (lf 3449251)) (node (lf 22542605918217) (lf 1695823) (lf 1711436586065690684) (lf 548894))) (node (node (node (lf 4630814725) (lf 126456051843126) (lf 4630814725) (lf 4630814725)) (lf 3691405331) (lf 68725718605853) (lf 3522861)) (node (node (lf 46732801122323) (lf 131956831289446) (lf 46732801122323) (lf 46732801122323)) (lf 69823216705591) (lf 132506789388489) (lf 3490139)) (node (lf 1351843) (lf 127008023060679) (lf 1657386792662171696) (lf 3408255)) (node (lf 368675) (lf 62127843434569) (lf 1720444884832075838) (lf 12080930868))) (node (node (node (lf 9597689991) (lf 15436636262) (lf 9597689991) (lf 9597689991)) (lf 103366241058964) (lf 140202699612375) (lf 3227961)) (node (node (lf 30238650327059) (lf 139654620758136) (lf 30238650327059) (lf 30238650327059)) (lf 2105535) (lf 909419) (lf 3424613)) (node (lf 125906229469349) (lf 128106595131529) (lf 811059) (lf 14362001424)) (node (lf 7315267629) (lf 5839167571) (lf 3252619) (lf 15436374118))) (node (node (node (lf 9740205138888510980100) (lf 13422649416) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 31339772813353) (lf 1603340847750594596) (lf 3211591)) (node (lf 1237129) (lf 55531042054213) (lf 110016382146554406048989228) (lf 3285391)) (node (lf 88858040197222780681601030) (lf 1794243) (lf 25233924152) (lf 13422362652)) (node (lf 7449468967) (lf 118761551593620) (lf 3227925) (lf 13087604776)))) (node (node (node (node (lf 1335431) (lf 12080472116) (lf 1335431) (lf 1335431)) (lf 11879702697) (lf 8255152219) (lf 3326247)) (node (node (lf 10035244958226898321416) (lf 136353804124246) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 68723570745373) (lf 1071984270166769830) (lf 3473749)) (node (lf 51131384569877) (lf 56630151028807) (lf 110621361578709332567638062) (lf 3187075)) (node (lf 10920724719606218145800) (lf 5302181903) (lf 141304224653501) (lf 14362001438))) (node (node (node (lf 13221568645) (lf 136351656640566) (lf 13221568645) (lf 13221568645)) (lf 33538930286613) (lf 8389369933) (lf 3391797)) (node (node (lf 46732801122309) (lf 16107044971) (lf 46732801122309) (lf 46732801122309)) (lf 69823216672799) (lf 128108474212521) (lf 3408225)) (node (lf 55528357437477) (lf 8486466157489772093634) (lf 132507057856689) (lf 3539327)) (node (lf 1433773) (lf 62127843418185) (lf 17249067261) (lf 1597475))) (node (node (node (lf 13355835527) (lf 16107044931) (lf 13355835527) (lf 13355835527)) (lf 34638441930791) (lf 139652943757518) (lf 3244349)) (node (lf 47830836371463) (lf 2105521) (lf 1958123) (lf 3359079)) (node (lf 6641602578041397330052) (lf 8560226109437932765320) (lf 2040039) (lf 16107044880)) (node (lf 90673421238059478307602444) (lf 5839151123) (lf 3350935) (lf 1925283))) (node (node (node (lf 11342520453) (lf 138551887888456) (lf 11342520453) (lf 11342520453)) (lf 1405154423445291048) (lf 130307766132901) (lf 3408201)) (node (lf 1777801) (lf 55531042021381) (lf 139104396091565) (lf 3408241)) (node (lf 96218610196615) (lf 6241787981) (lf 16712016089) (lf 15435874332)) (node (lf 91277957943850287122137102) (lf 47834326425623) (lf 3293467) (lf 125355600674856)))) (node (node (node (node (lf 873787397950718084) (lf 138550545711156) (lf 873787397950718084) (lf 873787397950718084)) (lf 132503030833321) (lf 14967070875) (lf 3522857)) (node (node (lf 3422740499) (lf 15301697636) (lf 3422740499) (lf 3422740499)) (lf 16980091067) (lf 128108608659625) (lf 3408215)) (node (lf 1288063580369010710) (lf 56629748359175) (lf 140203907735759) (lf 3391869)) (node (lf 128104984289445) (lf 14966989007) (lf 140754468700348) (lf 1925150))) (node (node (node (lf 1105927) (lf 13423370312) (lf 1105927) (lf 1105927)) (lf 11363464596172608782356) (lf 68725718556701) (lf 3522869)) (node (node (lf 14295408787) (lf 16912449643) (lf 14295408787) (lf 14295408787)) (lf 12819325111) (lf 136904835670185) (lf 3514795)) (node (lf 55528894341157) (lf 40136939708425) (lf 8892402629997261095088) (lf 1335312)) (node (lf 1433763) (lf 5436416017) (lf 141304224751857) (lf 13423108168))) (node (node (node (lf 7305658333200028598407) (lf 16912449603) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 30239992635415) (lf 23623073872) (lf 3326271)) (node (lf 10256777031044682629126) (lf 581699) (lf 62129722662957) (lf 3506535)) (node (lf 1368103) (lf 12175328519692063703106) (lf 2089175) (lf 245788)) (node (lf 15906218149) (lf 1531274456545771588) (lf 3482023) (lf 16644333688))) (node (node (node (lf 15944059559941) (lf 126458065109076) (lf 15944059559941) (lf 15944059559941)) (lf 94905178124558541550665754) (lf 129757943210148) (lf 3539273)) (node (lf 32437673631771) (lf 117111747322053) (lf 9298240007368015970476) (lf 3359091)) (node (lf 127004935774343) (lf 5167947789) (lf 8389615675) (lf 16643981340)) (node (lf 16040452263) (lf 188022327394326) (lf 3490077) (lf 131952670539816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfe22c3c4d30b0d 0xc841fc48d38636 0x235e2bd85aa91ab 0xf3c1fd48d9856e) (w 0x16342a483de91b7 0xb0416381c691bb 0xb1e2a485aa8583 0x1a72366c7210d99)) (q (w 0x238633a88df8e5a 0x1924249854f04cd 0x1a942ef85e10dba 0xc6c0b383ff0d46) (w 0x238e39686408bbf 0x1adc472c7210e3d 0x1174474c58d11cf 0x23b6273843711d7))) (q (q (w 0x6d415a816104c5 0x173c3048625028a 0x2c2e385cd0b92 0x13cc01d830c91df) (w 0x23c62cd83eb07da 0x992084c0a30211 0x1924479c5ab0a96 0x1a942ee85e10e62)) (q (w 0x15441fd48f58d42 0x23e6113826491ef 0xf3c1f048fb81b2 0x23fe396872a91fb) (w 0x15ec2c885ab0e3a 0x240e06c83fc9203 0xc141f74905879e 0x1bda484c0c9120f)))) (q (q (q (w 0x242e296858d11ca 0x204a30ac6ef0c29 0x243640d881f09e6 0x221444484f310f9) (w 0x2446232848e921f 0x2074406840f101d 0x104c20a88669227 0x21d42088886922b)) (q (w 0x1c842fd4917922a 0x2034208880e8bf7 0x1cac39687089233 0x167a48ec56f1237) (w 0x31c1f6491f8b6e 0x1a7439686909243 0x18e438785fc9247 0x21e425c88ca8bfb))) (q (q (w 0x2342492c5790aaa 0x1a0a493c5bb0b82 0xa9448f49298e32 0x24b639686b49257) (w 0x24c6230892f8e56 0x1bfe2f286ff0aa5 0x17a499c70f0c71 0x16dc46749358662)) (q (w 0x1a8a493c927119a 0x18d249bc6dd0dfa 0x24ee131893991c6 0x11c249ec4bf0af1) (w 0x1c84349493f8a9a 0x116a4a1c6b71283 0x24b434e49458d6a 0x9024a3c45b125b))))) (q (q (q (q (w 0x17f4121494984e2 0x24b41fc45fd8236 0x253635f86bc9297 0x254639a894f88be) (w 0x1a524a9c6b708bd 0x15242d349558e1e 0x116a4acc3f912af 0x25761f2895b9286)) (q (w 0x101217fc2ff07d5 0x1044414495f8662 0x17c406e4961904e 0x259625c857892c7) (w 0x259e3b380c70ee1 0x20724b4c21d038d 0x222a4b5c80d082a 0x25b63e188830582))) (q (q (w 0x7b60f881ed04c5 0x25220f8c64104c5 0x13642d04949844e 0x226a4b8c42312df) (w 0x1fa24b9c5550ab2 0x20324bac7f3018e 0x1bd24bbc867018e 0x31c41449798e5a)) (q (w 0x31c443497b900e 0x13cc2d1497d903a 0x260606380f892ff 0x222a2ffc5e10bfd) (w 0x22124c1c821018e 0x1c4a4c2c81b018e 0x1af635e856f0bc2 0xd7c31486b30d11)))) (q (q (q (w 0x15644344987836a 0x304125498990ea 0xe5c1cc89589317 0x256611182d88733) (w 0x167a4c6c331003d 0x175c315498f854a 0x24ec4a4462b836a 0x3643b4493b84e2)) (q (w 0x18dc390870a9323 0x25244cac56f1327 0x24ee113893a932f 0x265a4ccc17b04d9) (w 0x153c238499784e2 0xd641c1835a9337 0x17d62eb85f48707 0x7a4cec7210c6d))) (q (q (w 0x18f242ec7df10ba 0x225a4cfc6990d7e 0x21a24d0c40b082a 0x26864d08875081a) (w 0xf8c36886fd0d2d 0x5d413649a388e2 0x269e35f8698934b 0x6aa4c6c2e71319)) (q (w 0x4c40d349a98446 0x13642d149ab825e 0x26be387870c935b 0x1b5a4d8c9410e15) (w 0x26d636589b38e5a 0x124a4dbc5810b55 0x57c02f49b9936a 0x18a40da49bb8662)))))) (q (q (q (q (q (w 0x25e64bc872a8c53 0x26fe2d689bd8a62 0x5fc0d449c18a0a 0x26c42b549c38956) (w 0x8740a481aa938b 0x272616383fa938f 0x272e2f2869d0e56 0x1e463c38791003d)) (q (w 0x6a24e6c5670f65 0x1c8a4e7c4bd0446 0x1c3c39149339266 0x24ce499859093a3) (w 0x16424e9c43b0b21 0x2a407c49d58846 0xe2c27f49d7819a 0x276e181848093b3))) (q (q (w 0xa5421d89330479 0x27762a8823e9267 0x24a61af89290dd5 0x1c3c35049df8a2a) (w 0xfe44f0c7310d43 0x2796387867893c7 0x27a61a489e78d72 0x1c3c32249eb88c2)) (q (w 0x19e41a446458e62 0x19e635c806d0bba 0x18944f6c7070b99 0x77c27f49ef8016) (w 0x6aa4f8c47d0902 0x27ce27f81db03be 0xa8615082a9038d 0xd7c00589ed0d09)))) (q (q (q (w 0x23a6474845893db 0x27d62ed871f0b21 0x118c4fbc8e70b21 0x27ee113823c93f3) (w 0x11ba4fec7070d09 0x13e423f49ff8a8e 0x2806113826289f3 0x16aa501c13b08e1)) (q (w 0x175c2ea4a05925e 0x76c29c89d88bab 0x53c23f81ab0902 0x175e4a888d88a73) (w 0x19244ecc6bf0d49 0x282609d8190940f 0xf82505c57b0b19 0x1642506c435016a))) (q (q (w 0x239c2314a0f8af6 0x252e4a5845c9423 0xfe2509c94308b9 0xef42314a15879e) (w 0x27de4fb845c942f 0xffa50cc92d08b9 0x281c1334a1b940e 0x287e35f867c943b)) (q (w 0xf7a510c3c308c1 0x25543914a2385de 0xba42c683e5144b 0x289e23f848109b2) (w 0x28a62c8854907c1 0x17742f087230d32 0x2a2f0c6390c7a 0x7c22e6c5cf0b9a))))) (q (q (q (q (w 0x1a541f041f18bca 0x8fc39185510bba 0xfe22e7c5e10b22 0xf3c1f085dd9246) (w 0x7f40fc82d88c73 0x1a661e5853a8d2b 0x28ae120855107c1 0x14f42a183870a01)) (q (w 0x20341778812945b 0x20b41778826945f 0x28ce1be858c9463 0x192a30fc5e30c3d) (w 0x5e40e34a358bc6 0x28e61de8348946f 0x6d22f1c5e30c7d 0x279c231463f93de))) (q (q (w 0x28ee2f0823e93df 0x6d251ec3bd0685 0x153c13146258c4a 0x290651283e0947f) (w 0x15242c64a438b1a 0x151c2364a4587c2 0x1a16342835e948f 0x1642524c29d038d)) (q (w 0x1a4c38f83df0a92 0x1bf437d4a4b8bb6 0x14cc526c6bb0df7 0xbbc1a14a4f88c6) (w 0x16cc2dc88c894a3 0x23442df88ca8b67 0x1b3433b45b38b66 0x294e01c824a8b73)))) (q (q (q (w 0x19ea52ac1dd0495 0xf0c3a5467b8dfa 0x13ec23f4a57877a 0x296e2a585aa94b3) (w 0x171e2e485c70015 0x18722e4c43507c1 0x10d422e461d8dfa 0x297e50e83fc94bb)) (q (w 0x1dca530c4350ed1 0x89c1334a63886a 0x299e08b845c94cb 0x1e82534c3090901) (w 0xadc4804a6b856e 0x29be09d819494db 0x17962f2864104cd 0x8fc320c54b0b21))) (q (q (w 0x176e2ed86370e3e 0x18de1ff892d08c1 0x8fa38fc0a907e1 0x10d43b24a718a96) (w 0x29d621a863894e7 0x29d253bc4351295 0x28343c04a79816a 0x285434e872d0d22)) (q (w 0x29f6396861894f7 0x15e253dc3cf14f5 0x3643d34a7f882a 0xa5405a8a3a9503) (w 0x1cb435a845c9507 0x2a41f0472b8e56 0x10cc21d8770950b 0x2a2614a89f6950f))))))) (q (q (q (q (q (q (w 0xff2545c4db0b19 0xfe2503c26b140e 0x1a7450a4a8d8a92 0xa8c5244a8f8e5a) (w 0x2a4606c87949493 0x2a4e2d389790a5d 0xfca49cc939047d 0x187c0c84a9585d2)) (q (w 0x2a0e21f8a82952f 0x11ba54cc72d0d95 0x2a761208a9b8a9e 0x2a7e15b80d9140d) (w 0xe1e2a183870a79 0x2a8624785470b5d 0xff4551c54d091d 0x2a9e21f88fc954b))) (q (q (w 0x15e42ce84770491 0x2aae28285a69553 0x261a556c43f07c1 0x169a557c0ff0202) (w 0x1c3c39849bd937a 0x2ace4e886ce9563 0xf82529ca530491 0x292255ac8db1246)) (q (w 0x120a55bc2a51182 0x29042c84ab985d2 0x2aee49b83fc9483 0x2af60dd81590491) (w 0x94255fc7210db1 0x14444c34ac18266 0x15342494ac38a1e 0x23864708346958b)))) (q (q (q (w 0x14bc37cc70f0df1 0x10740874ac78db6 0x2b1e56384909593 0xc6c47e892307f9) (w 0x136c5634acb879e 0x1002563c4650a0a 0x191c351826b0aa2 0x16bc2a5826a959b)) (q (w 0x1c3c37e87310c8e 0x11ba567c6db0dba 0x1b7c24949b5936a 0x1a96352854f0d7e) (w 0x281a568c547091d 0x2b32352c3fd0d4a 0x9aa503c2b701b2 0x1244331854f0c96))) (q (q (w 0x36446c8acf0e6e 0x1c3c367464b856e 0x21c425c88b88d9f 0x2b3e26c859c959b) (w 0x26f2558cab10db5 0x1bf436e49bd8af6 0x1a4e55f86928dbb 0xcec1e78a2f07c5)) (q (w 0x1b5e53e86d6957f 0x29f641d826f1041 0x18fa569c08b155d 0x3fc07e80890116) (w 0x163a044c11f0246 0x1bf43684ad589b6 0x2b5e21183f28da3 0x167a56cc4a10af1))))) (q (q (q (q (w 0x27443864adb8846 0x15ac56ec59113a3 0xff2570c57b15bf 0x237c3844ae3958a) (w 0x15ac573c3ff15cb 0x246c2b54ae98636 0x15ac57283fa9237 0xd52576c3cf15d7)) (q (w 0x278446d4aef85d2 0x246e48d88d695e3 0x942579c2e908e1 0xf82019c033006a) (w 0x15aa57ac56b1362 0x13cc2ce4af78e16 0x2214282887e95f3 0x225418d887295f7))) (q (q (w 0x11c454c869c95fb 0xc6c17783fd0d3b 0x9cc4194a9988ca 0x2bc446c4aff917a) (w 0x1c4c2b54af181b2 0x2ab233ec67d0d7e 0x2b942b54b01938a 0x2c1606383ee9607)) (q (w 0x2a583c2e90695 0x20455745d58baa 0xd2a584c1190236 0x14143254b0b80da) (w 0x1a9618d86a48c97 0x2c3641a80d90f41 0x932587c43f0b21 0x11942484b1182aa)))) (q (q (q (w 0x2c061e78b009627 0x1c3252aca550499 0x3407546f98df2 0xaac136470d801e) (w 0xa245604b1582be 0x2c5e23284929583 0x27841fd4b198636 0xfbc18181589637)) (q (w 0x2ac42d64b1d849a 0x1b6e38786da9563 0x2b82387c2531399 0xa7c0e34b1f8846) (w 0x2d45564b21854e 0x2ad61e78ab49647 0x181a592c03707dd 0x9cc40346078cc6))) (q (q (w 0x9bc41b4b27903a 0x2c9e5938b2984ea 0xbec1af89fd0ccd 0x1e9406c883893fb) (w 0x1e6c06c882e9657 0x6160988184965b 0xce2292c4d70a49 0xb9c19b433985ce)) (q (w 0xc461728310866f 0xc32185c2e50615 0xb94187430d85ca 0x6260988188861f) (w 0x13f20c3c131030d 0x135427f44fd89aa 0x140626a850089ff 0x55a0acc12f02b1)))))) (q (q (q (q (q (w 0x4bc0ad4157825e 0x576097815c82b7 0x13b2597c4091609 0x133427844ed899a) (w 0x13be26684ee89e3 0x5ca0b7c12902dd 0x4a40b841738252 0xbf616e82fc82e3)) (q (w 0xc9217dc2dd05f5 0xb7c193432585be 0x50e0938142864f 0xbe228bc4cf0a2d) (w 0x133c28c42f985ba 0x145626785148a33 0x512233c4d108cd 0x49c0a34145824e))) (q (q (w 0x270e03a89c2828f 0x2af24f9c4d513e5 0xdbc4784abd838a 0x2a2621d8a8891e3) (w 0x23ba561c4cf1585 0x174c00548ef824e 0x172e2e5800a8ba7 0xc2005c5d10015)) (q (w 0x18840da40318bb2 0x176631181b48ba3 0x75a0dac6270369 0x18bc0eb46218c5a) (w 0x7de31881f683af 0xd7a13fc65304fd 0x1a0c1af46238d02 0x18b6343835e8c4f)))) (q (q (q (w 0xd7a317c68906bd 0x1a341cd435f8d16 0x18c635484188737 0x1062329c6ab0831) (w 0x1ab420c46818d5e 0x1a0e36284668833 0x119a343c6c908cd 0x1b0c23346898d8e)) (q (w 0x1a2e380855288cf 0x154a346c7050aa5 0x1c6c2c345538e06 0x180e39686028b0f) (w 0x18c21cdc72d0735 0x1c8413f46318e5a 0x194e390865284ff 0x7da345c7210d15))) (q (q (w 0x1afc30241f78dfa 0x1a0635f86808c0b 0x17aa300c6630c01 0x198c0eb45eb8cc6) (w 0x174638b85d083af 0x119a311c7170c45 0x1c642e544678e2e 0x176638c85d88b97)) (q (w 0x17ba313c7190c4d 0x1c1c30545ef8e0e 0x184e38386128c17 0x199a327c7070c9d) (w 0x1c1c33846638e0e 0x19c638386828ccf 0x2a334c6ef0cd1 0x1bbc0da400b8dde))))) (q (q (q (q (w 0x18b6377862c836b 0x19aa2fbc6b30bed 0x1acc2e9466b8d66 0x18be359862e8ba7) (w 0x17a232fc6610cbd 0x198430745e98cc2 0x17e633085f88c1f 0x196a30bc6610c2d)) (q (w 0x1984328465b8cc2 0x198642a801e8ca3 0x7a1b4c369003d 0x1edc00f42e585ca) (w 0x1aa6429801e8d07 0x7a16dc2db003d 0xd8c00f42e785ce 0xdbe1b7801e86c7))) (q (q (w 0x7a355c7ef003d 0x20fc00f46ad9096 0x1ace421801e8d5f 0x7a35fc861003d) (w 0x216400f46c390ca 0x1b1e423801e8d8b 0x7a364c825003d 0x202c00f46ef909e)) (q (w 0x1c063a4801e8dfb 0xdca00fc76d003d 0x1eec1b9401d803a 0x4e00983728e07) (w 0x1c0a00cc01906e5 0x1f5c33043738fae 0x1a0e09286828cc3 0xb6a354c7d50d51)))) (q (q (q (w 0x4b434342db8f72 0x1a2609686888d0f 0x19c2233c12d08cd 0x1eac3554671825a) (w 0x1ab63e586ac8d57 0x1aca357c7bf0d5d 0x1f8c35f46b38f86 0x1b0e3f386c28d7f)) (q (w 0x1b1a362c7db0d89 0x1ecc36446c78f8e 0x1bbe3e786ee8d93 0x1c0237ec7af0df9) (w 0x1d8c00f47018e7e 0x1c0e1b288f0803f 0x2a7229cc4b50a71 0x4ec23947058276))) (q (q (w 0x4ec4cd823c8e0f 0x8ac114863e8e2f 0x91411f81390e33 0x295401a81588e37) (w 0x1b3438b4721849a 0x7442e4717933a 0x1cb645e80130032 0x1cfe07280e105c9)) (q (w 0x1d2607280e110b9 0x178c3678a9b0479 0x136c2c787290e46 0x28d4132476d8276) (w 0x3e23dcc7370f6f 0x2c8a3ddc0370e1a 0x177618d83cf0bba 0x1f5627e81e10b3d)))))))) (q (q (q (q (q (q (q (w 0x1f5e0d381d902b9 0x1fbe15b827111f5 0x89c2b68993047d 0x53c126480b84e2) (w 0x73c1be8986904b 0x20fe2378471099a 0x210e406831b1029 0xffc1eb831d0b99)) (q (w 0x141440a484787f6 0xb9c1ac484b9036 0x213e07080e50e7e 0x166a429c14d0499) (w 0xfac1c587d58faa 0x47c569812290ab 0x23ea42cc123011a 0x1aaa430c2271272))) (q (q (w 0x14ca432c0e501c2 0x1b4423746f98df2 0x8f42a3863b11e3 0x24e626d813b0eda) (w 0x24e24c9c42308bd 0x9223b6c76d0a96 0xbe249ccabd0072 0x151c2c64a9d8cca)) (q (w 0x2af636688e508de 0x27b61e983d113d9 0xd2a569c3bd0695 0x4cc23849ef93de) (w 0xf7c054854d04a2 0x77c27e4b3187ca 0x25043668b309667 0x9241c68b329663)))) (q (q (q (w 0x28ea599c59d0b3e 0x18fa2e7c5cf0a96 0x92a51dc16302d2 0xadc3ca49399272) (w 0x14140b38490966b 0xee41af4b3788ca 0x13742964b398762 0x2cf60b38b129677)) (q (w 0x25c623189710a65 0x64259fc42908b9 0xd7a5a0c129024e 0x2ce42304b43884a) (w 0x2d1e30e8710968b 0x11725a4c42507bd 0x108c4d64b4b884a 0x2d3e1c684fc969b))) (q (q (w 0x250447f82c707c1 0x2d4622e86b70d6a 0x124a5a2cb4b1689 0xadc2d64b4b82ce) (w 0x2d56196835496a7 0x167c1c684450e59 0x111c17f4b578b3a 0x2d662a5826285ff)) (q (w 0x1b0a5adc16504cd 0x2d7646280130032 0x123a5afc4d90a59 0x16aa5b0c4650a0a) (w 0x11bc3e442b18562 0x47a5b1c127025a 0x23fc4794b658c0e 0x2d9e36086b5146a))))) (q (q (q (q (w 0x217c5b4c4db08d9 0x2dae16e82e31092 0x1334269858f117d 0xa6632a829896db) (w 0x9ec15e81b50cb9 0x197605483ec857b 0xfb25b7c4d30b19 0x15fc2c84b71880e)) (q (w 0x16a25bac28f16e7 0xf7a5bbc1e703d2 0x16b25bcc2e105ba 0x16725bdc1e703d2) (w 0x1b8c2784b7d8b6e 0x73c5bfc4cd0c46 0x7945ac8b769703 0x17443194b5983ce))) (q (q (w 0x188c3474215842a 0x73c27843c5878a 0xbe42ea866c8d1f 0x20ea5c1c2dd005a) (w 0x13442374b858abe 0x2e260f38262970f 0x6525b7c4cd16dd 0x124a5c5c129024e)) (q (w 0x7945894b8d8096 0x1b443884b8f83d2 0x11942b8846f1723 0x2e5615287809727) (w 0x2e325cbc2a50495 0xdd417c4b8d8092 0x2e6e232846c9733 0x16725cec3ad0d09)))) (q (q (q (w 0xa941244b9f854a 0x20e42e188349743 0xdec1c084729747 0x217c2e1885688e7) (w 0x2e061c08b80974b 0x1334347862b0dd1 0x134c26785a6974f 0x16dc2e188ca9753)) (q (w 0x23242de88d09757 0xe042364bab9756 0x2ebe26c859a975b 0x2ec623083930b4d) (w 0xb925c3c4cd170d 0x13dc0ac4bb3807a 0x2ede0158194976b 0x4c00e80190d59))) (q (q (w 0xd2c50f87129773 0xa943f18ab69777 0x2ece0978bb2956f 0x1132376c6ed0a29) (w 0x1c425dec3ef0712 0x13dc2ce4bbf8dba 0x1452154c2a91783 0x15f42c84bc38de6)) (q (w 0x4c00c86c6978b 0xb625e3c893003a 0x295458e4bc98586 0x118a58ec9090182) (w 0x181409149e993d2 0x2cf41ca84929797 0x18a25e6c16708ca 0xe241864bcf856a)))))) (q (q (q (q (q (w 0x3045e8c3ed07de 0x1cac46b4bd3801e 0x71c1508bc08e57 0x2f5e2bd89f697ab) (w 0x2d225ecca350dc1 0x7c430c4b4987a2 0x231400e8b5c83e3 0x2f6e211845c96bb)) (q (w 0x71a5eec3bb08c5 0x922110c2210436 0xefc3a64bdf825e 0xaa615482c097c3) (w 0x292a5f1c4331071 0x7a5f2cb310512 0x1b342364be78192 0x7400c86c497d3))) (q (q (w 0xdd42364beb9172 0x2fbe526845e97db 0x2fc61c1831106b1 0xf325f3c0c117cd) (w 0xf821c1c35b0706 0x2b3a5f9c45d1286 0x6342974acf8512 0x2fd637d846f1626)) (q (w 0x169a5fbc28913ed 0x169a497c45d125e 0x111c2cd4bf98af6 0x2ed412444f589ea) (w 0x11825dac59d14a6 0x139c2364bfb875a 0x2de44204bfd85da 0x30061c5830c97ff)))) (q (q (q (w 0x13bc17d866b0dcd 0x30160b682669807 0x301e1c98391091d 0x1bac28b4c0988c2) (w 0x303626c85929817 0x15aa56fc54915bd 0x1174607c6b9135e 0x304e4a687129823)) (q (w 0x31c1254c1588ba 0x30662e28578982f 0x103c4b24c1b8972 0x30761df846092cb) (w 0x307e0af80cd04d9 0x2a4e282857b1525 0x166a57ac3cf15e9 0x1bec2964c2189e6))) (q (q (w 0x30963668af69847 0x1d02242c4d90909 0xc6c4f54c27877e 0x30a62aa880493d7) (w 0x3e40308c270689 0x279418d83ff019a 0x1ad435c87f911be 0x108c174845d0aae)) (q (w 0x11321a2c3ef07da 0x15e4053841d0b82 0x3bc039834f0d56 0x30ae1f783ed0712) (w 0x200c544c57b1511 0x155440285790b82 0xf0c4a885ac985b 0x1fe43ff8c2f8a0a))))) (q (q (q (q (w 0xadc61684a70972 0x20143b287410f12 0x3e443287eb0aaa 0x108c1a287f11856) (w 0xf0c4fc434587da 0x1ffc2bd82951857 0x20143b287411006 0x30b62aa85c10b8a)) (q (w 0x30c63b2843b1005 0xd14619c5590fe9 0xfbc2ad87ba868b 0xfea1a2c3f5068a) (w 0x252a3ddc45d125a 0xd146194c358636 0xf0c4a88b52868b 0xefc31b4c378a0a))) (q (q (w 0x1ffc25c87f10636 0x1d043c480d9186e 0x15543f587f9100a 0x15e43fa855b0aae) (w 0xc32616cc2d0ab2 0x11d41c584fd0972 0x167c2cd83eb054e 0x10ec40185c10af2)) (q (w 0x1d940628c2d0846 0x13642364345868a 0x170c3fb859b08ca 0x1fc43ff82e90606) (w 0xefc1e183eb1006 0x117423084230876 0x1c2c38986cd129a 0x30b62b287f90ad6)))) (q (q (q (w 0xefc61bcc0f08c1 0x30ee1e18c369873 0x30b63b28c2d0e81 0x200c61ec43b1821) (w 0x31066098460987f 0x3042621c18104d9 0x27d43974c458846 0x10ec14a890093eb)) (q (w 0x9c461687ea9203 0x27da1a2c3451002 0x250459182950a92 0x30b6219845d0d6e) (w 0x1d94623cc0f14b9 0xd14625c7f31893 0x313e1de8c36989b 0x2002628c3cf0f75))) (q (q (w 0x16aa626cc4d0ab6 0x237c47f83fb04b2 0x164411b83e098a7 0x15ec629871d0d22) (w 0x1d9211bc3cf0866 0x1a7c629c941141a 0xf3c3c480d907f6 0x1fac1a287f30fea)) (q (w 0xf0c2994345989a 0x20042ac834498ab 0xd1662687eb04e2 0x16b2626c31b0c6d) (w 0x2fbc2984c578a0a 0x308e61186ba97df 0x118a62cc0d911b5 0x316e1df8c0f981e))))))) (q (q (q (q (q (q (w 0xa5c312850d125d 0x1adc4728b750b22 0x1ea42bd8435168a 0x30d25a2c7fb0fda) (w 0x1fe43f88c35879e 0x156425084b90fea 0x2d143ff85c50af2 0x1fcc2aa8805086a)) (q (w 0x2ed65da8b32968b 0x170462ec2a51552 0x19443278b451006 0x1d94625880104f2) (w 0x2e5a13cc3450fd2 0x11e40ac464f818e 0x2acc2c94b45807a 0x312e16a824a9567))) (q (q (w 0x317e01e82d504a1 0x31864fb85490f75 0x1fa413c80c71895 0x30444004c4b868a) (w 0x29542118b450af2 0x31c5828921049a 0x312c1a287e904f2 0xd1621d876484f3)) (q (w 0x1fca625c0cd0f75 0x318e13c841114e6 0x31962e3866505f5 0x562633ca110b25) (w 0x31ae1268c6994aa 0xf7c1f0802d0b95 0x1adc13b89410c9a 0x117406c80d101ae)))) (q (q (q (w 0x1fb43d487890f76 0x1fd420887f3079e 0x318c13c82310816 0x1adc4a08a0c98c7) (w 0x1fd41e7845d0eca 0x1fa420887f30816 0x10443f98c6314e6 0x160c2d54c6384f2)) (q (w 0x31be627880098db 0x1d02638cc0f1001 0x1fc42ad88011872 0x2b144694c7398c6) (w 0x237c4d9815f158b 0xaac066870904da 0xc6c48d8ae90ad6 0x31de2198c1098eb))) (q (q (w 0x36421a80b51569 0x103420987f50fe6 0x1fac13c82711002 0x31e63c4876518e6) (w 0x104c3fa8c590fe5 0x31ee6088801081a 0x31ea63ec40d0fe9 0x10ec22d86b511be)) (q (w 0x31e43f482a51006 0x1d943a08789077e 0x31cc3f58c630fe2 0x237c46d4c7b84f2) (w 0x116c3c486b501b2 0x103420987f50fe6 0x309c13c8c730fd6 0x309c6388c630fe2))))) (q (q (q (q (w 0x92a13ccc630fe2 0x9e4539823112ea 0x31e43f4427998f6 0xc4c50a427984f2) (w 0x32406086aa92eb 0x309e1d5854094e7 0xc6c1ff4c6389b2 0x31ce502845c98e3)) (q (w 0xb6263cc50b0b4d 0x74c5bf45378a6e 0xc541cc839a98f7 0xe6647f88df0a16) (w 0xffc1cdc937091d 0x2da62328b6898ff 0x141455589790a59 0x295652a8b4492f3))) (q (q (w 0xfaa5a2c2ef1345 0x26cc5524c818606 0x7ec2d84aa591be 0x9b40fc818683f7) (w 0x321617783e49907 0x1eea643c46508dd 0x4ac1314c8987aa 0x2b942b74c8b8252)) (q (w 0x2dae6128b6a95cb 0x1c224d8c9b10add 0xec1f64c2591c6 0x10cc5bc4c8d87d6) (w 0x324605182da991f 0xb7c1fe80d90f1d 0x237c1fc4c9385c2 0xfb46468c90992b)))) (q (q (q (w 0x217a64bc41d0826 0x17044c74c998b82 0x202453c876a9937 0x2504647885f1936) (w 0x325c42083f90d3e 0xb8416f8559108a 0x267c11f4c97883a 0x327605a8a0d1937)) (q (w 0x324264fc5210b61 0x32543844ca1818a 0xfb4204856f108a 0x325617082df1942) (w 0x1c2c4a08a0d0ed5 0x9c464a88410ade 0xb6a64ac41d05c2 0x92c05e8ca38186))) (q (q (w 0x217c64a8809054a 0x329e4d88c8e994b 0x1eea654c9c5191d 0x10ec3c78cab81b2) (w 0x2484204876b108a 0x32941708ca91082 0x325664a8809083a 0x1bfc652c7090add)) (q (w 0xb7416f8342995b 0x325c64a885a995f 0xb7c51e4c959046 0x11b44244a3d85ba) (w 0xb8c16e84d909e6 0x15b45c8846c992f 0xb8416f89029963 0x32ce23888489207)))))) (q (q (q (q (q (w 0x1a9a65ac14f04a1 0xb8416f840116ca 0x240c4918b7896cb 0x32e605a823e996f) (w 0x32bc3a3c3bf0e8d 0x43414f824a995f 0x15ba225c0a30896 0x25043858cbb84e2)) (q (w 0x32f6420842316f2 0x1c2c2258cbb1011 0x21042118b791282 0x43e141810e8897) (w 0x94409981551965 0x32f440480c3021e 0x1a5c368844b05b6 0xb8c16e884116f2))) (q (q (w 0x2e44238410f8846 0x2de6141810c8897 0x15ba659cca10496 0x252c4224c15982a) (w 0x32fe2118c14997b 0x32cc4048cc184e2 0x43e4118c95021e 0x330e17182dd1405)) (q (w 0x1b34662c70b0ad9 0x33260ef8156998f 0x2112665c30307dd 0x1c2446f84091926) (w 0x333e21a876a999b 0x33345ffc84117fe 0x324a666c70b1282 0x42a668c70911be)))) (q (q (q (w 0x184669c0f9014a 0x287c16e82df068e 0x3e266acca10e26 0x2943f68cd780f6) (w 0xc1442482db1986 0x202466a883d0606 0x1b3465083f31966 0x334a659cccd0e16)) (q (w 0xb7c5a54cc380f6 0x32cc5ff4cd385c6 0x3254411870b1282 0x328a087c56f021e) (w 0x10cc65b4ca38146 0x112c2b54cb38f1e 0xb745bc82510266 0x328c412884905c6))) (q (q (w 0x9cc13c82711012 0x43e64a8823021e 0x112e27d82a70b39 0x2d923dbc7b70d4d) (w 0x12d427e4b6581b2 0x328e16c85790446 0x42a66ac5e30da9 0xd3c03e4cd9992a)) (q (w 0x15e407c8ca307de 0x11241c685c10826 0x28c00781bb050a 0xff2052c38d014a) (w 0x432142c2e105be 0x17042cf859d014a 0x216c64a8cd916f2 0xe241f740a5821e))))) (q (q (q (q (w 0x2ef41f64b7987da 0x3284651c413177b 0x294087885b192a 0x92c5298c90821f) (w 0x89c2c888090512 0x1a444d386ff0e4e 0x10cc17182e1191e 0x32462af88630af6)) (q (w 0x208a64ac8d90f1d 0x217c08788411922 0x218a648c845014a 0x32cc6484ca18abe) (w 0x217c411810f1082 0x107c08540a5814a 0xcd619a8404821f 0x120220fc6050c91))) (q (q (w 0x11f227cc4f90616 0x1b746694c918606 0xb7c17084010d46 0x24f43f64cb381b2) (w 0x1564422878f1966 0x10542ab884d1046 0x1d1e3a383429967 0x324c351867b195d)) (q (w 0x15644228cb3107a 0x15ec64c4c939046 0x218c1fc89e11556 0xb7c2e288570b76) (w 0x155c4268c9305c2 0x28f24f0c559108a 0x16f442b467d8cfa 0x6a2649c83d0cfa)))) (q (q (q (w 0x9543454c9980e2 0x2e942bd88d70ade 0x19ec3848735147a 0x1a7c35188df13b2) (w 0x20f4649886307f2 0x95617182e105be 0x28f63c782b716c9 0x9225b2ccd10add)) (q (w 0x53c25b81ab05a6 0x9cc13887ed1012 0x215c5b5807316ca 0x28f443185bd0b6e) (w 0x216c052825501f6 0xbfa07dc82313c2 0x30942b74255880e 0x101251ec26505a7))) (q (q (w 0xcc4205810f821e 0x39c00a867d107a 0x54198810e96cb 0x16245b28ba4821f) (w 0x89c1388cac96d7 0x42a649c2e305c2 0x32b62048921083a 0x323c34888ff1929)) (q (w 0x324c4048cad1082 0x545b5885f0af6 0x2dae431884510b6 0x8fa087c0e7021d) (w 0x2d9442b4c8f852a 0x3ec4228b6b0b7a 0x208c4f0885b014a 0x1c2c4a08bfe81f7))))))))) (q (q (q (q (q (q (q (q (w 0x166c1418ac896cb 0x19f442b8c970b3a 0x217c366810f107a 0x324c2b7857b0e16) (w 0x1024656880904e2 0x43e2af8863002a 0x43c33ecb650ad5 0x208c4f0885b014a)) (q (w 0x333c65b40a581f6 0xfb207dc8450f1e 0x43e2088cc3083a 0x43c564ccaf1079) (w 0x9c413c8809018e 0x19ec384856f04e6 0x1e3c48186a311be 0x29442280fb1082))) (q (q (w 0x29641189e110b6 0x123a07dc33306b1 0x992087c56d177e 0x1a2a20fc11f083e) (w 0x89c11f4903844e 0x2dae14a876a96cb 0x2ffe1138271191d 0xfca649c2230a89)) (q (w 0x29a64ac0c70606 0x15c264bc0e3017a 0x1ec1ae4cad84e6 0x39c19a4caf897a) (w 0x32ce64d83e2866b 0x32de1cf83a10b61 0x13fa661c6dd16c1 0x24c42d64ccf83c2)))) (q (q (q (w 0x334e03d872099a3 0x12e453fc5c514fd 0x336e1e3854299b3 0x33762a283a10a79) (w 0x242266fc5ef0cad 0xe7c1aa49098822 0x3386073840500e6 0x338e07380e305b5)) (q (w 0x33964f08cbf10b5 0xb6a564c4111591 0x2112673c07100ee 0x3e4204878f01b2) (w 0x208c1388809018e 0x1e3e06689e110b6 0x3343c780a719cd 0x31c13987ed014a))) (q (q (w 0x216c41182711012 0x2864142478f93c2 0x2960528c97108a 0x2124422869d0509) (w 0x4cc0a6814f19c6 0x31c17182dd049a 0x1fb413888090f1e 0x278442d8ce504e6)) (q (w 0x102465e42859046 0x294673828501f2 0x1fb440480c70f1e 0xb7c672827304e2) (w 0x208c4f0885b05c2 0x32dc2a040a58846 0x108c4e283de850b 0x29442082dd05c2))))) (q (q (q (q (w 0x3252052c9e110b6 0x287c3a3469d8822 0x1a7441e856b0e26 0x216c05282dd05be) (w 0x32a442d474793c2 0x31c126478f93c2 0x1b342388133107b 0x212416e82e30e16)) (q (w 0x278442d856b0e8e 0x1d1e42f878f1082 0x202a3c7c0a507d9 0x1d1c40480a916d6) (w 0x278442d885f1046 0x9c465388410f1e 0x217c41187471012 0x287c56489e110b6))) (q (q (w 0x329c420856d0e26 0x208c3a3880904e2 0x1d1e4f0885b10be 0xb7c3c7cb0307f1) (w 0x28664f0885b05c2 0x136417182dd17d1 0x216c65d88229593 0x2b26564870b13c2)) (q (w 0x2a464e83ed1081 0xb84144880b0ed6 0x15b40528ccd044e 0x208c4f0885b04e2) (w 0x2b243a380a50b42 0x31c20483ec8ed7 0x1dac404867d1047 0x2944f0885b1092)))) (q (q (q (w 0x166a33eca19108a 0x13cc2c480a5174a 0x2963a3867d10ae 0x26cc24785051941) (w 0x158c426856b0e12 0x216c05282e305be 0x29650c884513c2 0x332423e467d8ace)) (q (w 0x2fc66547478902 0x2136167826c8ed7 0x166a42bc55b0149 0xfe22dac4f30b6a) (w 0x1a8a4f0c2e105be 0x1e3c42d4a199986 0x1e3e17082df10ae 0x2eba42bc07b139d))) (q (q (w 0x3062564c46d0846 0x10241f74b038942 0x1e3c33e884496d7 0x1e3e162826c8cfb) (w 0x331a5d2cbbf0ad5 0xec07c4baf84ea 0xd9422a4be9806e 0x53c05e824c992b)) (q (w 0x328666980f8993b 0x99a653c61302e5 0x743594ca991ee 0x32f644180190026) (w 0x330e05e80c30d65 0x25a2663c14f0491 0x8640d44969842e 0xfa41884cc982f2)))))) (q (q (q (q (q (w 0x284c5064ccd8076 0x63c1a34a13886a 0x261a0c7cb190636 0x23aa669c2af056a) (w 0x55a671c4330af6 0x7bc0b74ce5807a 0x24ba673c48f0926 0x1752674c4330af6)) (q (w 0x292a675c0af016e 0x3040534a4b8866 0x33b647b82648183 0x166c0f08281038d) (w 0x4c5f541e18b3e 0x1c6411f42819172 0x104c05f83ee8e33 0x15ec14a89d297d7))) (q (q (w 0x33c6149859099df 0x182c06d8b5b0289 0x33ce31486250ba6 0xa4c11e81d30b25) (w 0xff267ac8e5133a 0x28d446f8267009a 0x33de06d87150e12 0x2a6267cc391064d)) (q (w 0x24dc1ff4a99879e 0x1f3467dc31b1632 0x2aee55d849299fb 0x4a467fc31b0925) (w 0x136c2374d01825a 0x1f042098b049a07 0x1b3423882e905de 0x1242682c12d024e)))) (q (q (q (w 0x2c7c1f84d078a0a 0x2c7e063824b0512 0x214a684c40b0f79 0xbbc23848538192) (w 0x2d02685c12d024e 0x1c442b64d0d8422 0x2efc2484d0f8c3a 0x1a0a688c56d177f)) (q (w 0x15aa341c0bd0186 0x2b825dfc505177e 0x1f843b08d138876 0xa242b087e5172e) (w 0x34562ad87dd0496 0x1d843e0843515e9 0x34543e280a9018e 0x34562ad87dd0ace))) (q (q (w 0x1f624abc95707f5 0x340428287bd0972 0x345e09681290922 0x4a42b88c2504cd) (w 0x1a0c1254c258256 0x4a42ab8cfc9a33 0x184209898099fb 0x287c52883490f82)) (q (w 0xc6c1de80cd0dbe 0x1f343ec8cfd1632 0x12a425d87bd0f92 0x1f1409484bf096a) (w 0x1b7468049818ab2 0x1ef418d8a150d46 0x104c20a87cd0f82 0x33f62bc855714a3))))) (q (q (q (q (w 0x26062ac87c51302 0x15642ab8a510f89 0x15543f24a518af2 0x1ec43c282b71a37) (w 0x12cc5da4d1d9a2a 0x34862ab87cc9a3f 0x1b7468f87bd1a02 0x36468e826b0c8e)) (q (w 0x4ac09482a50f0a 0x29444c08d150f62 0x34762ac87c49303 0x101c66549819302) (w 0x88c4e18d189a3f 0x348e2b787dc9387 0xa9416c4d259302 0xaac30f8b41040a))) (q (q (w 0x349438a8a351916 0x1e125a0cd150f62 0x13645cf4d27856e 0x1b34096812708de) (w 0x331a5cfcd250e16 0x2e7c3e48d25854a 0x2d8a5a0cb410f52 0x1b342ce84d9198e)) (q (w 0x1ea4152856b0e16 0x26043ee8b4104e6 0x16824c0cd150f62 0x26025a0c4d90512) (w 0x2efc3ee4b9f8b6e 0x4a42e185c10fb2 0x17044c04bbf825a 0x34660bf8d189a53)))) (q (q (q (w 0x1f246858c170f81 0x34ae255849f0f7a 0x125c3e289750f81 0x34ac1258563018e) (w 0x1ec413987a91a32 0x349c64549759a2a 0x1b3428189751917 0xa9438488df0e16)) (q (w 0x1f742b58715146a 0x1f945df87cd1a52 0x260468a87b1173e 0x25d45a9878492eb) (w 0x1f742b5870911fe 0x1ec45cf87e51a52 0x2ac424849759a2a 0x2ac61c5830a9303))) (q (q (w 0x4b409583cf0d15 0x26cc68b8d1a973f 0x1f2426d846f0d96 0x12e425987cd0fb2) (w 0x1f840968127094e 0x2efe2ac87c512ea 0x99c3c2c0d90f09 0x346e2bd8d1a9a33)) (q (w 0x1f246808d050db1 0x1f1425084ad0f9a 0x34165df87bd0ab2 0xc6c36f8a1f1471) (w 0x84439e4d279a02 0x11bc36686f70a66 0x1f84096812709b6 0x34143ec83bd12ea))))))) (q (q (q (q (q (q (w 0x1cf237bcbbf0f7a 0x1f346938d2980da 0x1f6437b87c90936 0x1ef42ac87c51a0a) (w 0x26d468046f7977e 0x1f643e487cd09b6 0x1ea425d84b50952 0x49c5df87bd0dee)) (q (w 0x1f144ba87e1025a 0x15ec55546f78ab2 0x155c3f287cd136b 0x4a46834bbf8aaa) (w 0x1f946908d05825a 0x1b6c52885bb1a0f 0x1f845df86f70e62 0x1bdc53f4a5192ea))) (q (q (w 0x285253fca510fb2 0x104c3e08b9f0d3e 0x1f943e6857b0636 0x17142bc85550aae) (w 0x1f6437b89750fc2 0x1f1453f87bd14a2 0x10ec23146f78ab2 0x29fe21988fc94a3)) (q (w 0x2efe1778be515ed 0x9cc30f8d291715 0x1bdc3ee8d150f62 0x1a0e34188249a43) (w 0x6940bc8a49198d 0x53c3e981250446 0x2e445b14d27893e 0x270c6648a489723)))) (q (q (q (w 0x12943e9812500f6 0x34a651a8d189387 0x4ac094856f0e2a 0x1bdc3ee8d150f62) (w 0x1d82695c5630f8a 0x2a406387c1154e 0x27ca553c9750fc2 0x27ce23f84810716)) (q (w 0x34ac13988250f51 0x1bdc3ee8d150f62 0x1f2426d8b629a5b 0x25043668aa71a5a) (w 0x1f843ec856b0e16 0x1f742b187c512ea 0x29241254d2d8dee 0x1f92697c7d3024a))) (q (q (w 0x147429e85bd163e 0x13643e082e91a5e 0x49c5b18d0b08e2 0x88c4ba87e1025a) (w 0x34b469387c9094a 0x1ec469582730f52 0x2a9c37b87dd1a2a 0x15ac38589410d9a)) (q (w 0x1bdc3ee85630f8a 0x2a9c4e187bc954f 0x1ec469582730f52 0x270e37b87dd1a2a) (w 0x1f2426d8b910ad5 0x25d43f089c30fb2 0x27ca58fc6f70fba 0x1ec4e18b1f029e))))) (q (q (q (q (w 0x1ea455387bd0956 0x34543d88d2b04e6 0x270e37b87dd12ea 0x6aa4f9c29d198d) (w 0x53c25b8aa780f6 0x1f4c09289f312d2 0x25341de8a50963f 0x15ac4ba87e10e26)) (q (w 0x1ef437b87dd0ec2 0x1c43414a51963e 0xcf619e84588d07 0x1f6425886830355) (w 0x53c4f9896914a2 0x1ec2092c7d3024a 0x3422341cd150f0a 0x2e2c03080f91a42))) (q (q (w 0x34543d882730c3e 0x11723c2c6f70fba 0x31c3e08761087e 0x253434187c50f0a) (w 0x15c406687150e26 0x9cc4ba87e1184a 0x4943d48d150f62 0x1f72092c6f70fba)) (q (w 0x1a2a341c6f70ad6 0x19bc313857d07a2 0x2cbc3e082ef064a 0x1ed4003812b07ea) (w 0xba45b184e70fa2 0x49c38586cd08e2 0x12441ca89750fc2 0x1a0c38489b30926)))) (q (q (q (w 0x1f3409287c9025a 0x145a003c1291386 0x15ec2be83259252 0x139c3e887b50362) (w 0x1c2c3668b6309b6 0x12441ca89750fc2 0x1a0c38489b30926 0x1f3409287c9025a)) (q (w 0x2c120d8c1291386 0x6c45cf87c10822 0x1c3e2831b0f7a 0x26cc238849305d2) (w 0x1a0c38587090d9a 0x270c3e681250f92 0x1e09681270252 0x90c092c2950ec1))) (q (q (w 0x1eb4093812b0152 0x2bcc1f741b1800e 0x1ef42088ccb0f92 0x6c4366812d024e) (w 0xfb2341c7c1133a 0x6c4472841313aa 0xeb461b41b1933a 0x10ec05d85ed0c46)) (q (w 0x1f742c785910702 0x2400282430362 0x1f043e887b5024e 0x1a0c1ea88e5133a) (w 0x4b400387ad0d16 0x2e9468041b18256 0x1eb409281b08d07 0x49411e41b1800e)))))) (q (q (q (q (q (w 0x1bde18183f0824b 0x49228fc51f19b5 0x1c3d6812b024e 0x15843d84125933a) (w 0x1c3d6812504e2 0x346c3ee857b0fca 0x6c657b81258362 0x1b643c2c5551a0d)) (q (w 0x1f460d887dd024a 0x155c3e68d171831 0x1f443ec85550fca 0x1f7409286d90826) (w 0x1d82092c7c10362 0x49400387ad185a 0x6c61448242824b 0x1d823e8c2891359))) (q (q (w 0x1c3d683cf141a 0xbec33486589253 0x29743b046698536 0x24a649489410d6e) (w 0x33f24bac4130af1 0x26b609287e10b82 0x6c24e1c0a91529 0x13641f7859d0152)) (q (w 0x1b34238846f05d2 0x1e1437086d90bc6 0x12d425d87c90fb2 0x9bc3d485c10826) (w 0x1eb409681270256 0xba41f741b1800e 0x1b3412084710152 0x104c37086d90bc6)))) (q (q (q (w 0x1ef43e487cd1632 0x4a425f84b50952 0x1eb409681270256 0x156c3d881b1000e) (w 0x1f8449487c1135a 0x4a46944785824a 0x156c3d881b10256 0x1f0409287e1135a)) (q (w 0x238c68c49d59252 0xfbc05482410c6a 0x275436a847105d2 0x49c09581290826) (w 0x24a43e081b1025a 0x4943f0855b0f62 0x4a600387ad135a 0x1b8430f8d0d0e79))) (q (q (w 0x1f643e687bd1a02 0x1f24256849b0966 0x6c43c287a90252 0x1f844d6855b0f62) (w 0x4a649487c1024a 0x337c05d41b19a46 0x6bc00480050536 0x4944948a670366)) (q (w 0x178c4a6823d0482 0x4ac0d887150e26 0x1600387ad024e 0xfaa004c5810d15) (w 0xce400c812b888a 0x12dc1ac835d073a 0x1ef4208807b0606 0xfd43e984870d06))))) (q (q (q (q (w 0x4943f089290f82 0x1f7400282750f52 0x6c600387ad0252 0x1ef40d9c41105fd) (w 0x15943e681b10d06 0x4943f089290f82 0x1f7400282710f62 0x6c600387ad0252)) (q (w 0x1a0e68285610fc9 0x26cc34185650f99 0x9c43d8856b0e12 0x1f7400387ad000a) (w 0x10a45bf46838252 0x11c4604845d06fa 0x1b344d9894d16c6 0x15ac38587090e26))) (q (q (w 0x6c43e485650f9a 0x9c43d886830ec2 0x49409487dd000a 0x1ed40d7812d024e) (w 0x3474002c0070f5a 0x142b387c4824b 0x15141d08524824f 0xb4c50041298a7a)) (q (w 0x6be01e830a825b 0x1f120d8c4f70b45 0x163f280050abe 0x322a169c38d09fd) (w 0x49c3d8827111c6 0x1c3d681250fba 0x49c3d88271194a 0x4943ee80070f5a)))) (q (q (q (w 0x9c44ca4005800a 0x4962f28634800f 0x19c2093c2e30d11 0xb8c343452585c6) (w 0xb8e17184668bcb 0x112a233c3891999 0x31c661444b8b6e 0x101e2038c808ce3)) (q (w 0x3082341c4110ed5 0x129466446878b7e 0x1c0e22287028d13 0x317a39ec01b1639) (w 0x16f415447618076 0x114c1b584568553 0xe661d7839888a7 0x115e1ac803b17e1))) (q (q (w 0x2e823b5c13b132d 0x2d0c1ef47858292 0xeb403289ed19d6 0x2dc1a18347076a) (w 0x10c41af47a9800a 0x119450147ad884a 0x18fa3dacbaf0f63 0x79c13d8099171a)) (q (w 0x99c0c88241047a 0x28d430f85e31402 0x18fe0028167044e 0x18fc0c881cd0479) (w 0x59c113861f0bc6 0x7cc0f881908c7f 0x7c659e8167171e 0xb45c680990ba5)))))))) (q (q (q (q (q (q (q (w 0x238c120847104ce 0x186c30c899d0d9a 0x119412980a5044e 0x1ef600281670276) (w 0x178c31f80230481 0x18fe12980a5044e 0xbe42be83d30d19 0xdf4295868f0ba6)) (q (w 0x11bc41f8027067e 0x11431f86d508e2 0x1b8c3de81950322 0x29431485d10cd6) (w 0x59c2498bcd04a6 0x4ec11381f108ca 0x7c60028b3d099e 0xf662c283d90d19))) (q (q (w 0x15fc17c89ed0d19 0xdf43428b7f0cc6 0xf4454e47bd800a 0x16141ec868d0b8e) (w 0x14ac0e781f10f7a 0x11c4237833f06fa 0x94c052863f0daa 0x64459e84cf179a)) (q (w 0x59c2498195008a 0x14921ecc00508ca 0x7cc13d86251586 0x163446b85a703aa) (w 0x1a2c329873516de 0x236c34f89d911ca 0x29411780d30136 0x26e00283cf04a6)))) (q (q (q (w 0x7540f9827b0c49 0x2dbc2c688d70b4e 0x1a7c4ec88e50e6a 0x171c18e80db07fa) (w 0x94c05285ed0bde 0x9ec5e74525800a 0x2dbc2c688d703aa 0x1a7c4ec88e50e6a)) (q (w 0x7543124585800a 0x1cbc38e8ba90b1a 0x9ec15a868b0dfe 0x1a022f7c00504ba) (w 0x8cc1af80b90226 0x1cd4472868b16de 0x17942f785ab0e5e 0x16141fc83150636))) (q (q (w 0x36c2e685d30baa 0x142928253014a 0x106408981048a4b 0x1b8c277850b0c5e) (w 0x75413d82b50ba2 0x2dbc2c688d70b4e 0x161447287350bee 0x236c34f89d90d42)) (q (w 0x94c052809b0a4a 0xbc41778af1079e 0x1bfa04dc00505d6 0x34c12e85d50bca) (w 0xfec46b831d0636 0x29446f88ff07f2 0xf82082c00504a6 0x1c7434885910136))))) (q (q (q (q (w 0xf3c17782f1020a 0x179426d85148137 0x7542a9862b0de6 0xc6c12e827b056a) (w 0x2ea42c68591062a 0xfe41fd88d70b4e 0x269c46f88ff0e4e 0xf3c04d83df0d22)) (q (w 0x504120409b800a 0x44e0028c64820b 0xa241f0899f0489 0x9762cd859d0846) (w 0x11c220cc6931631 0x19ec368818f831e 0x288c34886971366 0x20f2292c465079e))) (q (q (w 0x104c0638b0514aa 0x238c46f8ca88aa7 0x11fc1c481ae8b0b 0x6be279868708fa) (w 0x17be1208cd508e1 0x15442c88a251559 0x28fc24845f78a96 0x1a060f481e70ca7)) (q (w 0x1a3601e84790619 0x1a4e0638b0516f2 0x11943dec31b091d 0x1f164508bb88f83) (w 0x1f2607380e30d85 0x32a3e6c2c905b1 0xff23e9c015001a 0x137423647d98636)))) (q (q (q (w 0x99a3eec54d05da 0xf7a3f0cb1917b2 0x44c3f2c35f0856 0x99a494c0050baa) (w 0xf7a4cfc0d3045e 0x23944a0843d1466 0x171c2f680b8935b 0x72c0a340b9800a)) (q (w 0x280e2c2870893ab 0x20f251fcae511b5 0x2f5a528c0c718d2 0x226444d8a558876) (w 0x295443c4a958ee6 0x316a52ac8770ede 0x11341f84a9d8876 0xd8c1b782e515cb))) (q (q (w 0x2c7e18683f0963b 0x2d0e4648c4f10ed 0x319a536c43b14d9 0xef426d8b638876) (w 0x23343bf88a5122e 0x15341fd4b8b918e 0x1c2436688df08de 0x1df426d856b0e16)) (q (w 0x2d0c61e87750ee6 0x1a243bb4b439716 0x1dec3b98a4915d2 0x2e460638824971f) (w 0xd9c1b8830d15c9 0x2b961528411018e 0x1d7c3b480d9171d 0x22ca5c7cc110876)))))) (q (q (q (q (q (w 0xa945c78b2b15d2 0x2e7e1df85d6971f 0x20dc3ac88cf0876 0x2e3c3d188cd0efe) (w 0x148c19b805e971f 0x106c58f42018402 0x295219bc45106ca 0xcdc2d88a95171e)) (q (w 0x130410082030122 0x5dc13682a50512 0x29546278b0c8123 0x2e2c5a1855d152a) (w 0x9b464c80910d12 0x10441ed8b1d02ee 0xa9414484130812 0x2b944b48a490266))) (q (q (w 0x20f4097829d10a6 0x3c416a82cb1722 0x107458f4091818e 0x244060810d06ca) (w 0xa742088853018e 0x2c72048cb9101e2 0x1d5a060c12f018e 0x10ec3ad4337877e)) (q (w 0x2eec2b54a558e72 0x24607b8090952b 0xffa572c43b0efd 0x2441254b1d925a) (w 0xadc4e44091818e 0x3c41364b1f81b2 0x2e2e16181751687 0x2f4a4ffc9ff15a9)))) (q (q (q (w 0x24f43494b8f993a 0xb4416a81a90346 0x136c5598c869723 0x12f425588c71162) (w 0x23343bf843b0d26 0x6740d08b91114a 0x305c09982a50512 0x3020cec14f0122)) (q (w 0x30615288531932 0x6a4060807b17a5 0x30604882d1029e 0x28b41b583390705) (w 0x38c0ff8179177a 0x22f442e81c717a6 0x3e416a80590af2 0x67416880c10336))) (q (q (w 0xa8c063812f029e 0x24460b829d054a 0x306063824d10a6 0x30460884231241) (w 0xefc43940918122 0x7438040c18786 0x5e63aa80190026 0x66e22c892d11b5)) (q (w 0x6760f281ef0a61 0x2aaa0d0c6cd0e09 0x2b742b743839262 0x16402e84048d27) (w 0x14402a840490a7 0x9c448e88d880a3 0xdf426f8986925b 0x24c6002847108de))))) (q (q (q (q (w 0xc9a559c5810b4d 0xddc22e4add8ce6 0x14044437788c2 0x2abe0028aae8113) (w 0x2b0a584c0051611 0x1438d4ac3800a 0x28ee0028a3a8e37 0x171a41fc005107d)) (q (w 0x1400545c7800a 0x172e00285ca8017 0x17524f6c00513d9 0x142e645d5800a) (w 0x174e00285d28b9b 0x2162314c0050c51 0x143154859800a 0x189600286248c57))) (q (q (w 0x17622e8c0050ba1 0x140da45d9800a 0x211e0028846836b 0x8524c3c005130d) (w 0x145c14215800a 0x2e460028ba69707 0x334a15ec0050579 0x1438c4ba5800a)) (q (w 0x2e9e0028cea8e33 0x1142002c00519e5 0xeb44c34baf8836 0x104c20488969773) (w 0x2f3e2ab882e9777 0x103443d4bd38ab6 0x18b631686b0984b 0x18a2358c41b08a9)))) (q (q (q (w 0x23c0904c2d8ba6 0x30de06b83fa8243 0x30962b48bbb1849 0x317e446813b0fe9) (w 0x68a553c4bf154d 0xefc3ad4c6582be 0x14144c04c6990ee 0x171c2f34c8b88ca)) (q (w 0x5142e9860c8bcf 0x1894309816e828b 0x2d162328b449987 0x33262aa85571169) (w 0xd0a666c5d506bd 0x15c2669c3ad062a 0x4ec1204cdb84ea 0x15f4273898699bf))) (q (q (w 0x6a401a81a499d7 0x28de0988a36806b 0x14449a4cf3892e 0x51267ec0e710a6) (w 0x51611e823f0056 0x31e638488ff18f1 0x1792680c31507f1 0x341618d831d174e)) (q (w 0x2e24b1c5cb12c5 0x7a428a4d078132 0x34261758ccc83d3 0xc14062841107e5) (w 0x178c4a08a2a9a17 0x15c4515c7150e16 0x345626a859c9a1b 0x1dea68bc8fb0f3d))))))) (q (q (q (q (q (q (w 0x199c1934b019602 0x2a45804d198d0a 0x9cc54b87149603 0x2c044414a97995a) (w 0x15ec04d4b01818e 0x15c45a381969a37 0x347668a88c0968f 0x20cc13882271479)) (q (w 0x34860b38a00947b 0x1a62691cac30b51 0x13541b6836709ae 0x324626a8c908d33) (w 0x14ec2bc834d0d31 0x135c2e284ad08fa 0x10d4607434d89aa 0x34a6441877b1a4f))) (q (q (w 0x14ec1d586991922 0xd3445e84d509ae 0x1a661df8d288a77 0x6641a581331571) (w 0x1c54389861f143e 0x2ae626a827519b6 0x2adc3bd843b181d 0x2ae440c81c3182e)) (q (w 0x1a6445e806d077e 0x14ec2578871117a 0xdb40bc87fd040a 0xb5c1a6836706e2) (w 0x14ee6878198869b 0x11fc24183030991 0x6f411244c989aa 0xd36450834d0386)))) (q (q (q (w 0x2ada34cc4e3130d 0x2064124824d1602 0x81454b81330276 0x2fc3304a978386) (w 0x20cc0b38a969573 0x1ff42af85611126 0x2a5e1a68555117a 0x1dec22e843b1a39)) (q (w 0x1c4c4a682d705a2 0x7540f84d0f8ad6 0x89c690823d055e 0x18644d988e3133a) (w 0x4ec30d86cd08de 0xa543bd4d1d88ca 0x2302696c8c11a57 0x17142e088b9158e))) (q (q (w 0x343c2ac88bc9a5f 0xdc41b68367178e 0x2b1c04d8acc9a1f 0x10d42cd88c10af6) (w 0x13541b883670892 0x343c2a9877b1106 0x20cc0b38d2f0af2 0x2a5c46287fd0ab6)) (q (w 0x3452563c205069a 0x34c60e188c1156e 0x220c43884330135 0x15ec5638413082a) (w 0x20cc0b38d2f1a62 0xd343fe82050ab6 0x26e6878a97118a 0x2e841268b011181))))) (q (q (q (q (w 0x34be4848a50958f 0x2b1c0ac82d114a5 0x11a404d88bd037a 0x2e0a04dcd0f069a) (w 0xfec18d824107ae 0x33451f83ff11ee 0x6440af816904da 0x1c2430f85e311be)) (q (w 0x15c45c9837d0e2a 0x343c16682050f6a 0x1ff413a834d0276 0x22f2563c09b1032) (w 0x642563cac70ab6 0x59c1378d0f9a3a 0x206409d8ac71066 0x1ff41a682050136))) (q (q (w 0x167204dca97118a 0x13542db834d85a2 0x1c4437d8c54952f 0x2a5c46084db0ada) (w 0xdc41b68179040a 0x26c11188b906ce 0x20ca54bc555117a 0x22f454b82710ac2)) (q (w 0xf0c6944a978aaa 0xdc41b681790122 0x26c11188b906ce 0x2a5c40c8555117a) (w 0x21c425b8c90952f 0x2b1e5768ae91106 0x2b1c62ac0d90f3d 0x157c2b088931066)))) (q (q (q (w 0x26c2aa88bd1142 0x13541a64a97952e 0x26f21a6c2d71182 0x24f44388ac78782) (w 0x14145634c918a0a 0x103c6748882958f 0x14146488ac710e2 0x1bec1e18530958f)) (q (w 0x22f42b585050e22 0x22e454b88c5158e 0xdc41b681790446 0xd34102809b06ce) (w 0x175456e409b85ae 0x21c41df875482f3 0x2a5e26a859a869b 0x22b42b585571179))) (q (q (w 0x15ac45e4ac78136 0x11fc672847c95bb 0x231458f879e9923 0x237c2b2855d1066) (w 0x158c449870911fe 0x26e04d88ad158e 0x2c3a563c0d307f5 0x2c3e1448ab70af6)) (q (w 0xd9c46084490b41 0x3e2672c4d506e2 0x98a694c0e3017e 0x1c2451a88ff14b6) (w 0x31455c4d338e2a 0x2bce57983f09573 0x34d60e881d508dd 0x343a54bca971181)))))) (q (q (q (q (q (w 0x28ea687c1670276 0x66251dc2290456 0xc6c5624d378272 0x1be2f3806e958b) (w 0x179e19180db15c5 0x2a5e2118433152d 0x182e0a1860b0c49 0x612571c0d90bbd)) (q (w 0x26cc5624d398ace 0x14244c34ac591be 0x34f6219845c9a77 0x30d269fc57b0b1d) (w 0x220c4498871152e 0x104c2068415115a 0x328a54bc5790aae 0x14146744c35818e))) (q (q (w 0x171445c8557115a 0x170446085bb118a 0x33bc3bd4ca3952e 0x220c4728c351032) (w 0xdc45fc8ca30e5e 0x22b428285c11182 0x23142e288b90aae 0x1d5254bca970b76)) (q (w 0x26cc3de4c358786 0x11841c186b50a8e 0xd62651c505077a 0x253c36f4d4180f6) (w 0xc6c5b08d43877a 0x24f425d88711172 0x2cdc5664d45952e 0x8f431a89b3158a)))) (q (q (q (w 0x35143fe813b02ce 0x22b42118227152e 0x13542cd82890aae 0x15544628a970aee) (w 0x156c41985591126 0x170468a82a51032 0xc6c6a18494959b 0x22e443881670a0a)) (q (w 0x12d425684b30ffa 0x13542cd8423152e 0x350c56688a09a87 0x156446288331126) (w 0x155c45685550ab6 0x10ec3bd4acd8b82 0xef426d88e91a87 0x1242474c57b10e2))) (q (q (w 0x1b3436d8c87031a 0x26cc3678bf4831b 0x119438e87230e4a 0x351e25f87fc97eb) (w 0x22e42a084b90795 0x13541b6836709ae 0xd9e54b85750136 0x1b6c4388b3d1a8d)) (q (w 0x2aac4bc8731077a 0x2a5c1b384db0a0a 0x156c4198557115a 0x23042aa88c50af6) (w 0x192c3cf4b3d959a 0x2314419889302ce 0x351e2aa855b0ab2 0x12d43fe8acd1182))))) (q (q (q (q (w 0x126c45684ad1172 0x126e54b8b3d1142 0x1b6c469854d0f79 0x1a865fc87310d42) (w 0x15dc4498d451189 0x166c2ac84230aaa 0x22842ab88ad09aa 0x23122bbca97096a)) (q (w 0x15dc460855511d2 0x12fc25a88a106ce 0x156c4194577952e 0x1ff4698881904de) (w 0x22b224dc49b0aee 0x1ff41b385571a8e 0x2a5a1b3c49b0aee 0xd0a1b3c3670aea))) (q (q (w 0x261a24dc46d0b72 0x2cda2bac4df09ba 0x23dc3dc45779366 0x1ee65128a228b73) (w 0x1ef2474c9e31555 0x23a4398854d0db6 0x278e18d85051556 0x340a512c13b0479)) (q (w 0x2b8254bc4650276 0xd9c45e82891a86 0x109c56185a6959b 0x8a411e4b3d8af6) (w 0x34c628785a69a07 0x11c26a1c5d10dc5 0x2c5a6a2c13d05ee 0x173258bc1690646)))) (q (q (q (w 0x32a26a3c62502ca 0xa342c74ca982ce 0x1434312458f8afe 0x247648e88d69a93) (w 0x18426a5c2ed0685 0x353e0b88d4d8bb2 0x22f24d6c3cf1359 0x22b2580c3671602)) (q (w 0x33fa6a8c3490636 0xaac68b4cff82be 0x345e1b388bd04e2 0x1624152864f19c9) (w 0x354e2a3849099cb 0x2b126aac5051556 0x28843aa4d5782ce 0x356e2e188c09ab3))) (q (q (w 0xeac2304d5d8a82 0x92a6b0c5411abf 0x33944608b01159a 0x25346ac4acd918a) (w 0xd9c45e856b0e26 0xeac6778d5c9603 0x2c0445c84610ef6 0x239404d84d509ae)) (q (w 0x15ac389894d0e16 0x22f44628acd1032 0x12f429e4acd86ce 0x33962b08acc9603) (w 0x22b25eec43717b9 0x3642c281670aba 0x2bfc6acc79f0e12 0x2b342b58ce51066)))))))))) (q (q (q (q (w 0x2bb26aec367117a 0x244441879f01b2 0x22f440c8d5d0ffa 0x1e7e672883306ce) (w 0x1ff26aec0db0b99 0x1e7c65d82711ab2 0x33944198367117a 0x31542c24d59959a)) (q (w 0x15741e18d5098ab 0x18403d875510e2 0x26c62a815f0346 0x1c4c50f8709159a) (w 0x9c411e81331ab2 0x89c65d87150bc6 0x22f43cf8ce51066 0x11442d84c5586ce))) (q (q (w 0x35461b8836d09ae 0x22e44608d2b18a9 0x345c6a885bd0b6e 0x1c5451a8acd07ea) (w 0x1e7c67288331976 0x179a3cfc367117a 0x7cc24845e782da 0x31407c4acd83d6)) (q (w 0x1e7c2b3889298ab 0x15042198d5a99cb 0xf0c41188b91106 0x117423084230756) (w 0x1d5404d84d509ae 0x15cc3aac713129a 0x1e7c4498367117a 0x23141578b3c9a2f)))) (w 0x22b42e185bd1182 0x135c29f84990a82 0xeac04d885109aa 0x9af)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,231979223440663917566649083371293077455485437705601028),(3,169882667114549),(4,15385156568508619440178),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,80273342496796),(24,124521868339641412000743429),(25,103366240837765),(26,1044931881915957381),(40,999917878961578119),(55,21763099804354644795244548),(68,47522050948155554692703369871835144196),(72,14295670953),(77,1925297),(82,1491011),(92,19949194611137382822494212),(96,131954817769489),(125,70126220906298579530875015),(130,93091014604860055328292869),(132,12483518613),(135,4464607518428148318264),(137,247610980104290664207699984388),(144,5801437657841932932530395320287238),(146,11400340069371561164822),(147,222108194734179),(148,633902075796053850299794063534),(149,1139531116745236676),(150,4464391319804625461286),(161,10773132750418941878276),(162,419244492735331102007930362238493387800582),(163,10773348927599370608644),(171,810742502202318980),(172,1026915284316102788),(173,1026919682362613892),(174,1026919682631049348),(183,10846928735012546469894),(184,10847144907794660253702),(185,10847144912193109417990),(188,252563344724350999821138575364),(194,1035927981531660455),(195,1035923583082487942),(196,1035927981531652230),(198,8539926918379562255679575762018345),(199,59490174161313684644864531690544463913),(205,414379000178802710),(206,1657386790648406055),(208,1032535084037069089985832230932),(215,76473745654669071571648712),(216,9445872508950931800237),(217,139102516781257),(218,1806001728584532012),(235,130870204740245898366582796),(240,77380587561800836117282978),(244,13503521126143398363185),(246,11437233557518980341775),(248,7261357684282907819923501408944169),(251,128452426897000134244352014),(253,9445881505702812721327),(256,40047841438432966402568670886589694087),(266,33853833920188962826453008),(272,1085496165540438178),(283,38388006850642804335894581),(298,1139528917520589001),(302,5192923327524465704031206544539668),(316,11274756136),(319,126035017979635242799349786),(320,1080983771162443888),(322,633902378027517763353822347440),(332,14314948152665208881180),(336,9335106447525834768546),(340,77078356138430072796651682),(344,1720444884831658015),(350,38085074311364760144543774),(352,1148546560659128482),(355,210015244410942),(361,1135039063399309484),(365,80273342496835),(369,213861857525859),(370,887298196832829572),(371,896305396087570564),(380,11953868503918762827780),(381,11953940561512800755716),(382,11953940565911115702276),(383,1139529467276402889),(389,954875284611965060),(390,1026932878649892996),(391,1026937276696404100),(392,1026937276964839556),(402,2555860942180513008015369606545454),(403,12027736546106405347334),(410,999917878962151559),(411,131948912189513),(412,1035945575865442438),(414,1585317651268821061),(418,92367366103080),(422,15772221521),(431,15053020595190753755202),(433,923326993851793540),(435,2040043),(436,932334193106534532),(439,986377388634980484),(441,119860593524899),(443,2883661),(449,572024230469492816),(451,9445818464106941358256),(460,15237582624165011775561),(461,1544795152240623686),(482,2271892346101135253292025345753104),(492,487333532955966191557898434356806246760452),(515,1031445275377049801),(524,12581143384562709635110),(527,18740416487088477054386198),(549,140204712960173),(553,17047478486),(555,574473094970082794893888102536),(563,125359158239381),(569,1603336998922854436),(578,1044961020786016365),(589,32644723813294625893433412),(612,614090803705731162566609404068),(619,63475525441345245882489856204250472492),(630,13429788193594314358860),(631,13429734148748914294828),(632,13429788193594314162220),(634,1153060609002741965),(636,76473118411316372855619716),(638,1080994217999302828),(639,1135039063399170220),(640,1135037413527748780),(650,13503521126143398363182),(651,13503584177088541343790),(652,13503584176538181550126),(655,77380661380308926490812592),(658,255046176864326375480163336233),(667,9445818463557252530364),(668,636377351706853699862547210376),(669,4464364293807875063816),(681,1121524414615560360),(698,2292182188181463838263381710028846),(699,124826276857168574034665513),(706,15237402448841687744534),(707,14905536733288342437946),(711,1711436585125765173),(729,1157562001888608368),(730,1148557009375502556),(732,115767265192894417011662870),(739,1751936540138848260),(740,1531270608053313556),(741,1769950938648330244),(742,1787965337157812228),(743,37782326446705681700921364),(744,1751958533056086060),(745,1823994134176776196),(746,1842008532686258180),(747,4686035995258551459871),(748,1769972931565568044),(749,126035128795207673676472340),(750,37782732284096247601995805),(751,31133049917339089525612566),(752,11400650838089163833364),(753,3547445),(754,224307217989731),(755,13209409044479287418887),(756,3350799),(757,3547409),(759,250093509127236798688449036308),(762,3350807),(763,37782326446705681365180436),(764,3350811),(765,3416349),(766,227799103071384261606796066828),(767,3514653),(768,3547421),(769,3383583),(770,3514655),(771,3547423),(773,262460819671553603842240454660),(775,3350821),(777,3252519),(778,3285287),(779,3350823),(782,3481897),(783,3547433),(784,126941195826498353548787724),(785,14352044320389790793794),(786,1783483730447679532),(787,14499618272979467206722),(788,1819512527466643500),(789,1842030525603495980),(790,12876304794493026664514),(791,14942340130748496445506),(792,15237560094622271291418),(795,47834125090838),(796,414379000178720788),(799,589428544610067256959795982334597508923401),(800,1711436584052031539),(802,3137847),(805,314474553079777626238512054303),(807,16980287669),(808,3350841),(809,886458763938100011655152197670),(813,3350845),(814,120960776314901),(815,3350847),(816,129202415255684),(817,3252549),(819,3252551),(820,20605062363815210379107702907263483908),(821,3318085),(824,99515802632276),(828,13023761644146005450769),(829,3481929),(830,67),(832,886458763679633921591971536934),(833,125908377215123),(834,14610298737421724516418),(835,1139547611097506012),(836,1085494515534733448),(837,1878068121400131634),(838,1049450876786745509),(839,13429788193594314162225),(841,4612235524108555092024),(842,140750106255527),(844,20771479616327491572077834781940203566),(846,1031445275242733749),(848,4686036005155699875913),(850,255041945254959779763485720598),(852,80273342496875),(853,756685010740740136),(854,1026900988382969956),(855,900800198816596040),(856,139652943814862),(857,954843394345042004),(862,23690420280),(863,1134987379439861884),(865,1143994578694602878),(866,1080944183911415920),(867,963850593599782998),(868,819735405523927094),(870,3416421),(871,3449189),(872,3481957),(875,2941225),(877,3449191),(878,3481959),(886,14610325770565971460142),(887,1035908187637710950),(891,1031445275242733716),(892,1697919189174059056),(893,3481969),(894,810728206269186100),(895,1860053722890649650),(896,80273342496784),(897,77380587593325485431103688),(898,881506399244252696448139075604),(899,13134568224770857803817),(902,117659959222405),(903,14429905059),(907,126034243243405744561102889),(908,419245489656327940694835022079388746301444),(909,419245489656327940694835022079390155702278),(911,120960574849045),(912,1026920232118288521),(917,69827377725502),(918,1117012568181407864),(926,7969952817076222886035),(927,887309742778802308),(931,8560320682280120287364),(932,1116993323036344440),(938,207273714180277),(944,141300466098309),(949,4464566959640202780692),(950,37783101282014371540017193),(962,139100369035433),(967,140200014823574),(968,80273342496798),(975,1925207),(980,462838519510449381720213160200181626773525),(982,15053020596840490975298),(984,13134545706772720951337),(986,4464575992129231691817),(987,12654745688531666354198),(988,14056873898312282554441),(989,50583374020630),(990,13208364209366475923529),(992,13208364209366677250121),(994,1026940575633997924),(996,1144032512986611838),(998,77380624248104708375707822),(1000,1153060607592603709),(1001,116560313360519),(1002,9445872508401713119436),(1003,574473093641759578005508784260),(1004,12618036865013211799574),(1006,13134590742770001485897),(1008,2089338279360887753966861708214294),(1010,67797524113813000577918989123768057922),(1015,93696437038111870624899103),(1029,544968543952085012),(1041,120960709206197),(1042,125906229469332),(1054,14295670948),(1055,59152694578462176571797440854736879652),(1057,8486403092793753395252),(1059,119998505561551667107905540),(1061,8855473082259450224692),(1062,141299526451350),(1063,574469467639091002962252726404),(1065,999917878961823879),(1066,633901773527709959895014637781),(1067,132504641413286),(1068,47522050972915565068371924547673440273),(1070,1116972980930379896),(1072,215420307399721715249061290004),(1074,824251100920053800),(1129,1540287703248683081),(1130,1540287703248683087),(1131,210015244755006),(1132,1720444885032951839),(1133,188022327517206),(1134,114860497212369227316109380),(1135,3383639),(1136,1544774809060671496),(1137,3383607),(1138,3416445),(1139,3121505),(1140,38387896287281850008354886),(1141,68727664902236),(1142,68727664844877),(1143,231981141728482844655400983932343267865469223761395716),(1144,1914089222039158820),(1145,115463853326514027401502742),(1146,12655038425806047469590),(1147,188022327238678),(1148,11437260579666835972118),(1149,93694961032856553415680031),(1150,1531274456680013844),(1151,3383679),(1152,572025876313972765),(1153,15385134050509878386741),(1154,12617964806318856790047),(1155,972894630990479493),(1156,117111478722693),(1157,37783433377478385121067088),(1158,8744567407048492089396),(1159,8744711522236567945300),(1160,1612349146651205702),(1161,8006697641899207491636),(1162,136903760969800),(1163,119305065365576),(1164,977380080823631924),(1165,69827377963070),(1166,572025880273469496),(1167,140204712886460),(1168,120960776315061),(1169,2810197),(1170,9445854480802218115144),(1171,141295700902008),(1172,31058303734152935824407730688187686110136752979972),(1173,140204712886453),(1174,4686036011199792324639),(1175,69827176546396),(1176,484580867991042345405566264820243863289892),(1177,37783433120741866386784285),(1178,64987179143083960426365063),(1179,2941271),(1180,1026924081684324520),(1181,36572293687334791633207316),(1182,1153058408301666473),(1183,1603336998251692068),(1184,3416405),(1185,2892117),(1186,27649605712),(1187,23019094096),(1188,11363739315200122454036),(1189,50583374020678),(1190,3514721),(1191,28790456400),(1192,25703448656),(1193,27918041168),(1194,3449173),(1195,14094852773213029195798),(1196,1153054008510218409),(1197,22884876368),(1198,414377900331532308),(1199,8191327264457543041159),(1200,977381180335259702),(1201,19949268407121976427069444),(1202,1153058409979486409),(1203,81919253839900),(1204,1053944579265732770),(1205,977380083239551028),(1206,954868135906754644),(1207,139102986403949),(1208,111234163051887842999009328),(1209,16711139414),(1210,140754200363221),(1211,900801844728102964),(1212,4686022496006420881488),(1213,819737051435286580),(1214,1116974629257904180),(1215,9445872508951536042172),(1216,4685968447312662872102),(1217,1143996227424780340),(1218,1080945831702069300),(1219,262470492037476332793191841836),(1220,109959216545864),(1221,117110606307475),(1222,7933005284632488460420),(1223,140754468700341),(1224,819702963017842711),(1225,23624130640),(1226,20737630264),(1227,544965795038658580),(1228,855784545856962695),(1229,1603336997244919844),(1230,3416373),(1231,11437373169657520111635),(1232,119305065381960),(1233,30528992889958886600376340),(1234,855784546259771542),(1235,3514709),(1236,1085495064887853192),(1237,127554691555464),(1238,15385147574503235821645),(1239,3449209),(1240,22885113912),(1241,3383655),(1242,1720444885033427047),(1243,210015244476478),(1244,1607841698397339686),(1245,64987179071021967939264551),(1246,4686036006805437022256),(1247,4685981961958627721264),(1248,4685981958110337024048),(1249,990910679572062229),(1250,2793593),(1251,1044934630963486856),(1252,14094852773211485487126),(1253,1860056470931357718),(1254,14429741110),(1255,1085478022457639048),(1256,3121529),(1257,1711436586065297437),(1258,10773348927599706152964),(1259,118756382793749),(1260,3514711),(1261,1044961021927170212),(1262,11363568181163262910484),(1263,2271904730338006202848682145497134),(1264,22951944259),(1265,4686022496006085206089),(1266,3449161),(1267,2892105),(1268,414375151082717192),(1269,463918595744276488),(1270,262468981064678267941168398340),(1271,414375151082700808),(1272,76171182126846890114384068),(1273,125906632220841),(1274,1724947384947671100),(1275,68727664771132),(1276,563017029805277244),(1277,11363464596172743024676),(1278,2150183033198643116711202311913476),(1279,940942028867029695485570416676),(1280,11437260579666835972134),(1281,13909236875534600028182),(1282,194072326127678),(1283,128150822743997068924469279),(1284,89464237146016167670128678),(1285,1711437685778645084),(1286,1531270608053510173),(1287,1711437685778513980),(1288,25569230928),(1289,46734747541533),(1290,188022327517254),(1291,193521630543945),(1292,12655038453846748471366),(1293,170979897163798),(1294,12654718666383810674710),(1295,3514697),(1296,23623245841),(1297,12544240884268099321929),(1298,93091014622876103306788905),(1299,574473395282684458279983816724),(1300,114860497212360430753120276),(1301,113944653082425120482689044),(1302,5192920853161189796119410466226348),(1303,8412616116498780954676),(1304,8412616117598292582454),(1305,14020088513049064480837),(1306,3547447),(1307,8634116660276118233255),(1308,1477242805084012552),(1309,2150190453584401461496005454520324),(1310,8670789436300285354006),(1311,544983389372350486),(1312,37783433282889047305846804),(1313,37783433354950489835978772),(1314,114860497212369227316109332),(1315,1603349094557589572),(1316,1053946228801650850),(1317,1878069769795043388),(1318,3023201),(1319,508966137695436848),(1320,1026937825176912004),(1321,12617949317),(1322,16912195600),(1323,13422698577),(1324,1139538264442904740),(1325,210015244238899),(1326,23623016477),(1327,215426352397754669868924583958),(1328,100061799948342),(1329,117653986000981),(1330,11437233557519181594646),(1331,193518140366869),(1332,1044961021926867077),(1333,1080933737073991735),(1334,4686035977664687497245),(1335,89464237146016167200342024),(1336,11363748325148357730324),(1337,7859128219301800099880),(1338,391859901523271700),(1339,391859902328913949),(1340,391859901523468317),(1341,9297717507337868591157),(1342,9371765743541136334889),(1343,1531292598621872148),(1344,1143983580423577623),(1345,4612068855185597153309),(1346,1531305793096949842),(1347,14228103261),(1348,69827377405981),(1349,14020088513050473963612),(1350,188024743452742),(1351,227054990303302),(1352,954810955395948567),(1353,4686036006805302992944),(1354,544979540276445192),(1355,107599010140683813456879657),(1356,31133566489239492302766102),(1357,1603340847750209572),(1358,563016478773977105),(1359,314463067140644518311135330335),(1360,115465624213971494951764030),(1361,1612349146651058246),(1362,15237506057473788264470),(1363,1121506819946389668),(1364,77380587629359780008001717),(1365,1720444884832100455),(1366,12544348966810663755796),(1367,2150128559605231334346751075393563),(1368,1067469673342738564),(1369,210015244632155),(1370,414379000178327572),(1371,103915996954748),(1372,129206911672454),(1373,31133455808773400576704534),(1374,15385147566807594008612),(1375,841868142126996347231526092820),(1376,99515734925349),(1377,314470321470415540720478142508),(1378,1860043276791914534),(1379,1540278906819895315),(1380,107603843818133973478645828),(1381,31133234447846165530722324),(1382,1612345298024652847),(1383,140754467790909),(1384,1612356293946564678),(1385,1477242805083996168),(1386,14020088513050473963580),(1387,972894630654935133),(1388,1153058409979633880),(1389,140754468438109),(1390,25234964715),(1391,563016480049487932),(1392,572025880273715260),(1393,31133049917339089525612575),(1394,136347831435357),(1395,207263780880406),(1396,544992185599729686),(1397,66526292623382),(1398,66526292647958),(1399,7969930299079226622021),(1400,4686035992510107934751),(1401,107602515472442520020729892),(1402,544986138285875220),(1403,3407993),(1404,1153060609002873020),(1405,8855473099851636269140),(1406,8855401035659521876039),(1407,1117021912418426921),(1408,77380144857966262361653417),(1409,136905372786904),(1410,118761551593653),(1411,1477288985042165768),(1412,3166850113202627131669033295454382120826470417),(1413,12101424440460393652241),(1414,1080963973643952151),(1415,114854926547896832396795933),(1416,125906229297285),(1417,1612349146651205670),(1418,100615380787239),(1419,13208332683068834127879),(1420,13208332683068834390054),(1421,210562315862038),(1422,194069641347094),(1423,14094852773211485429791),(1424,1139539361270186146),(1425,12544348966810663952413),(1426,972894627433619589),(1427,1116992775226073129),(1428,1116992766971650089),(1429,1135007169977704471),(1430,1035927976699158551),(1431,118211795779765),(1432,126037453485803870320500804),(1433,9445872508401712857269),(1434,954832945628569655),(1435,108203546837467422882455593),(1436,15053052129185043718210),(1437,13577312605488041033805),(1439,23623065629),(1440,139102985756733),(1441,119309763797158),(1442,31133566480230643780583444),(1443,4464364293807875080200),(1444,186923084324932),(1445,13208332681418425950249),(1446,1153060605445120093),(1447,1080994217999442092),(1448,572007735915692052),(1449,1720444884026318879),(1450,65289669037080275546341511),(1451,77380587624847383616520312),(1452,115463853326510728799461423),(1453,93693817303195486557224967),(1454,1144034165945630846),(1455,1657454962584436816),(1456,13208440776058035019846),(1457,563009332418412573),(1458,11363464596172743024660),(1459,13023973307280238501910),(1460,13134644792563942072388),(1461,118211795779732),(1462,208924121587772),(1463,208915598762076),(1464,990910129817329812),(1465,1711436584052031547),(1466,1711436584052023325),(1467,1720444884831576111),(1468,118761551667348),(1469,210015244132399),(1470,140204713017532),(1471,307042983687519092713074475052),(1472,307042983687532610109160570929),(1473,25390246441303524251942918),(1474,118209714831414),(1475,195720251220004),(1476,93693817303195487094300710),(1477,119309293969577),(1478,1612345298024325127),(1479,7969952816526467080339),(1480,307042983687456031321362907180),(1481,4464598511229094789156),(1482,103915996545052),(1483,16980025492),(1484,11953868506667541897220),(1485,1603340847884836932),(1486,119687567256960416505995330),(1487,38388006873154205268566033),(1488,16980025508),(1489,1157525168114761782),(1490,2576128490155799620174094440783916),(1491,15089819494550180372486),(1492,25636626539),(1493,141295700902000),(1494,13134536697925876686916),(1495,122610379309262),(1496,1720568580225843279),(1497,108312969494662),(1498,9445872501801958678696),(1499,89462576871487291250507781),(1500,2150158271677700514482395692777516),(1501,119311306784854),(1502,1135026967362052244),(1503,54708505568571483967103049),(1504,1153060609002537133),(1505,15053047628335000698926),(1506,1711436584052285500),(1507,981902380337037398),(1508,1153024870982221999),(1509,1932078327082958862),(1510,13208332683068297371689),(1511,136901412306998),(1512,8412688192242478907524),(1513,16710942774),(1514,633901773564589914151189856418),(1515,69827377725500),(1516,2941239),(1517,2883805),(1518,193522435727377),(1519,12617949347),(1520,116553870352457),(1521,1135007167897313334),(1522,126037194979185259254030404),(1523,959366236432547868),(1524,118760477474949),(1525,136903493451923),(1526,13134568224772871299149),(1527,508967237207064624),(1528,574473094970082794893887996036),(1529,50583239802900),(1530,115154353777909426801123369),(1531,103912238432348),(1532,210015244755054),(1533,23622967369),(1534,13134644785966536564809),(1535,93091900341310668878880788),(1536,1067478469435760772),(1537,277331515718200808123054522372),(1538,93695551301644764265496583),(1539,1612345298024800335),(1540,1612482187558142031),(1541,14462814868921438027822),(1542,1711498158918041660),(1543,8120926288),(1544,991324),(1545,3088737),(1546,8120926264),(1547,14295728309),(1548,136905372795096),(1549,136905372664009),(1550,23622918161),(1551,104465885880343),(1552,1153060609002873052),(1553,1589832798251614288),(1554,136903760986196),(1555,9445818464107209556049),(1556,136900472979496),(1557,4612235519710508580881),(1558,262463237744553761983627837444),(1559,4685981958111142330385),(1560,138549740150824),(1561,136900472651816),(1562,15771508817),(1563,1540278906819698695),(1564,8120770577),(1565,8121098257),(1566,8389599261),(1567,1134999473194598429),(1568,3088464),(1569,855784546259615879),(1570,1810553),(1571,8120868893),(1572,92367097602088),(1573,83019302625362),(1574,463918595744276502),(1575,8121098313),(1576,50583374045206),(1577,15385341208945911832616),(1578,972894627567829125),(1579,1720444884228038718),(1580,1540278907021221919),(1581,66526628093969),(1582,9445872513348709818536),(1583,8412679160296561352741),(1584,563000536795152406),(1585,9445818464103182475345),(1586,792726454156722215),(1587,563009333223882812),(1588,138551887888465),(1589,1026920232118288516),(1590,210015244238907),(1591,1116985074148515880),(1592,1540287703248609302),(1593,69827176398910),(1594,55313042283380487756636233),(1595,8389599317),(1596,1697926886695247951),(1597,307042983687519092713074475045),(1598,1121515615501860904),(1599,4058747620859629322262),(1600,1031445275444158665),(1601,69520245214845237038596230),(1602,12544240884268099248148),(1603,1603340847884836900),(1604,50583642497046),(1605,4685981958111746310182),(1606,120960776315013),(1607,93091900048575593386844180),(1608,8707908163810620702888),(1609,9445818463007429755049),(1610,139652943691981),(1611,118209647952019),(1612,1044931881915957383),(1613,12580949705037439189012),(1614,125906229469331),(1615,9445881516150320775343),(1616,8412688185644134088852),(1617,572019281995948105),(1618,27649843256),(1619,14647174191377277050886),(1620,846844682422641364933806465046),(1621,414378999977271327),(1622,206716306645033),(1623,8892303535410215682217),(1624,4464598510129381933112),(1625,210474592166844187422956601364),(1626,1031427680908943508),(1627,1153061706366836926),(1628,93090424327065744601137181),(1629,206716306645045),(1630,981901280825409620),(1631,14832050232),(1632,121504155492405),(1633,262460819745340580137078677510),(1634,27918278712),(1635,125906699329705),(1636,16711139430),(1637,1031443076219478164),(1638,262470492037476332790507159556),(1639,1135039063399170237),(1640,69826370994238),(1641,1477228511835529284),(1642,2924853),(1643,972888031773245588),(1644,16712081609),(1645,206716306628649),(1646,9445818463007429746864),(1647,93091014604860055328464916),(1648,65289927291497307614773383),(1649,69827377856597),(1650,1925303),(1651,886453927976544622506294968326),(1652,69827377872981),(1653,20771682440423528494610438377968091180),(1654,103374594950223750559621142),(1655,1711437685778194461),(1656,14020088513049064284205),(1657,589330189420618157237992784041),(1658,126035128795205474451865645),(1659,113944468601473584639393799),(1660,12027736547755672788998),(1661,3800484190580187119638),(1662,8191327264457542975623),(1663,13208620914545236041801),(1664,1540278906820091977),(1665,11363464597822077575204),(1666,2028486098790218399601680219283477),(1667,19949194611138482535448580),(1668,17614096571487847391846150224063021060),(1669,120960574890117),(1670,36573400627088853301493780),(1671,314467903544836201234215338025),(1672,4464607518428148203558),(1673,572025880273453085),(1674,140754468823228),(1675,15772065848),(1676,2150187984958800258232302042628102),(1677,38388006873161903863570487),(1678,735374770530772821302925762601),(1679,1031442526463664276),(1680,93695551328666912121331753),(1681,63473212966837899439544735333379162156),(1682,139103590326441),(1683,66526158389277),(1684,972895731307405448),(1686,138554236182581),(1687,1026937826519195816),(1688,1720444884832018511),(1689,13909417022818296979494),(1690,1603336999258267693),(1691,89462576925535985679269893),(1692,1035946123473518759),(1693,18777597050402363529304283675741339692),(1694,23623344213),(1695,1711437685778645052),(1696,8560262138234951729321),(1697,1643872141999194156),(1698,13134536697925339521029),(1699,17613609726801645310645872814238875652),(1700,119688342123810798424244268),(1701,12101519019901463371846),(1702,1328620168083259436),(1703,262474118076930293647676858374),(1705,1612356293946564646),(1706,14094924830807268581414),(1707,15237474523479364001833),(1710,119989097627488584571437060),(1711,2883793),(1712,12987660881903256174768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xddc26b8c351171 0x1c2447f845d08c2 0x22f465d8713129a 0x228468b881906ce) (w 0x178c11e813b026a 0x2064113856d0e2a 0x22f467288331a2e 0x2bfa26bc7fd06ce)) (q (w 0xd9c3fe84d70ace 0x15aa26bc79f1126 0x224c1b388bd0eaa 0x102c66b453f8f3e) (w 0x2a4230834d0eab 0x57c03b81a2869b 0x39c07182670cc2 0x4cc1a6809b019a))) (q (q (w 0x28d42f1894d047a 0x202c2b687150e26 0x224c6728833044e 0x14fc40c84d70f3e) (w 0x20ca04dc367117a 0x26c13884d799ca 0xd9c45e853f1032 0x253452e877a8137)) (q (w 0x158c45648518e26 0x1c5451a8d21118b 0x9d43cf88930ada 0x26c26b8367117a) (w 0x135e29f88190ffa 0x159c419834d1015 0x1e7c4498713129a 0xd9c45e853f1032)))) (q (q (q (w 0xd9c56e434d89ae 0x28f21a6c34d09af 0x224c1a680cd01d2 0x14fc40c809b0f3e) (w 0x231204dc367117a 0x21442b9434d82ce 0x22f429f881904ea 0x75429948c586ce)) (q (w 0xd061a08458947b 0x13223d4c7a907ba 0x55c45089db095e 0x6f405480c50ed6) (w 0x1ff440c8367117a 0x119431f8194837b 0x332c45084c98276 0x159c419834d037a))) (q (q (w 0x10242658563115a 0x1e7c44988c51106 0x1c244d987150c3e 0x20643fe82750ae6) (w 0x6f61b388bd0a7e 0x168445c8423142d 0xd3626a8d150b86 0x25340de88711a5a)) (q (w 0x26c14485730e26 0x22f429f881904ea 0x135a0dec7fd06ce 0x157c22a44cb90a2) (w 0x1d5455c809519fa 0x10241b8836d0386 0x25341a688c08387 0x32ec3bd8713052a))))) (q (q (q (q (w 0x159c41981c310e2 0x1e7c44984cb1106 0x14fc40c809b0512 0x6f60de8367117a) (w 0xfbc627830510e1 0x230468a85c31172 0x102455c877b052a 0x38c33084cb1106)) (q (w 0x14fc40c81bd01ce 0xd9c45e809b0512 0x2cc204dc79f1126 0xbbc49f41bd85de) (w 0xd360258d068387 0x237c1e78a3f07f2 0xd9e33e85710e12 0xf7a1b6c0db0ba9))) (q (q (w 0x1f921b8c2f5175a 0x2b0a265c66d05f6 0x13565898191026e 0x1da226bc39517f1) (w 0x18fe3c1853f8ac2 0x6540cc81e502e5 0x1dee02681948cc3 0x51c0cb81ad02e5)) (q (w 0x22da0a3c66113aa 0x161c37f41ad8a5a 0x184430681468b0f 0x65a3cfc5cb0ba6) (w 0x44a3f2c19513aa 0x19623fec027067e 0x7340dac29b036a 0x206603986be8cb3)))) (q (q (q (w 0x1a143048613028d 0x97c3f248338c46 0x185c0a3425f8dfe 0x51e17185e50c12) (w 0x51c37f84171065 0x97a0a3c79f013e 0x97e2f2860d082e 0x59c089802f0329)) (q (w 0x3332171c7fd0636 0x97a20bc2f1062a 0xbc420b85d50ba6 0x34c17187fd079e) (w 0x261a12fc37b0096 0x1892304c32102c6 0x9f437f460d994e 0xcfc12f81468f3f))) (q (q (w 0xf3c46982f1062a 0x51e025837b11be 0xe540ca82610b59 0x1ff40898d19005e) (w 0x97e02580d305c6 0x2b0c26a8137107d 0xcfe232848d0a22 0x2c4c2d681630575)) (q (w 0x34437f8583067e 0x197c2ea8465013e 0x26cc1e787ad1a32 0x27e212804b11fe) (w 0x27c15dc39108c1 0x27e1e788df07f2 0x175419fc2bb0f59 0xfe4025809f01a6)))))) (q (q (q (q (q (w 0x1d9a04fc3cf11be 0x19f404f44d5886a 0x1c2c36687150c3e 0x15c43848713129a) (w 0x24ac3c1409f947e 0x1f963b3865f8f02 0x108c17b82ef013e 0x27e21a843306f6)) (q (w 0x19f41fc82bb13f9 0x20fe13687689067 0x16b41ca848d1a31 0x6540af883f0556) (w 0x3344198027005e 0xfe4025867d04be 0x197a12fc8df11fe 0x1d9c21a84330846))) (q (q (w 0x19f404f814704be 0x253438a861f147e 0x1c2446f83f90e26 0x10941bd83cf0ae2) (w 0xf8c21a8779086a 0x15c4385894107c2 0x2c5462b409f879e 0x77c2d041479aaa)) (q (w 0x1e045d08a5302b2 0x10cc2118469172a 0x2bd421a8767086a 0xe542828d1884bf) (w 0x1cc1ab83ab0a5a 0x1dda419c3130ede 0x20cc469883f8aca 0x170c26c84770efa)))) (q (q (q (w 0x2f400f898f0b42 0x1da45cb8ba114a6 0xba402587750f02 0x1bec1f183f91752) (w 0x1c444a088df11fe 0x15ac576870b0e12 0x1094211867d079e 0x10cc21a8b950862)) (q (w 0x10cc211825f0cbe 0x1d9c04f8273086a 0x2eda04fcaf5086a 0xac0cc425f8046) (w 0x134437f465f8046 0xe54296483389a6 0x81c31248518722 0x4d40e68244840f))) (q (q (w 0xac62c182b090e3 0x220e4388b7b0c49 0x16ac1ca858106bd 0x34d43fe48938b5a) (w 0x90412281990a9e 0x224c15c8625026a 0x26da441c2b11106 0x44c4778417055e)) (q (w 0x34c4a4813b026a 0x1c542f18a35044e 0x237c1fc804b11fe 0xf8c1bd8a3f0e12) (w 0x1c2c4a083cf07c2 0x160437f48a18ae2 0xbbc17584171a0a 0x13c2456c0af079e))))) (q (q (q (q (w 0x4ec382824503aa 0x252409c88a09173 0x178c30f88829143 0xdec47f86cd0e2a) (w 0x1c2c4a083e107c6 0xfe402585d50b9a 0xf3c2b8870911be 0x12c33e8963147e)) (q (w 0x15c438488df07f2 0x31b2441ca3f079e 0x4d447748bd855e 0x8ac44148c1844e) (w 0x178c09d82f70482 0x25041e783e30e2a 0x2302462c5710e16 0x10b414d48c18276))) (q (q (w 0x1984246860917f2 0x18942e886130caa 0x66411481e510e2 0x9c1208245032a) (w 0x1c542f1861f0272 0x237c1fc804b11fe 0xf8c1bd8a3f0e12 0x1c2c4a083cf07c2)) (q (w 0x178c450442d8ae2 0x189232ac5710e2a 0x228648d8293056a 0x189c30a88d50cc1) (w 0x19822f8c5f10be6 0x65431286090c26 0x234c1e284608c2b 0xaec31343c591aa)))) (q (q (q (w 0x82c1e286610c22 0x3741588615041a 0x2d245bd84310be2 0xb4015865f07be) (w 0x19f452e83670046 0x1c2c4a087150c3e 0x23fc5d48713129a 0x1c2446f83f90096)) (q (w 0x2bb404c83cf0ad6 0x19f452e8d0686cf 0xfe40258713129a 0xf3c2b5870911be) (w 0x1bc40f443c595da 0x160c315862f041a 0x16b42d58893072a 0x2dec13081670862))) (q (q (w 0x197c0ca83df1692 0xf14011802d0056 0x2bb433e809f06ce 0x1c2c4a087150c3e) (w 0x2ea41e788df07f2 0x7a62b5870911fe 0xd9e46a88d313f9 0xf162c1827b0b55)) (q (w 0x2ea43d6865b0535 0x19a22f8c3c50866 0x8fc1e285f1062a 0x4e409a88830456) (w 0xfe438a85e30cfa 0x10c41f18a0d11be 0xf3c1f08433118a 0x23fc5d4870b1282))))))) (q (q (q (q (q (q (w 0x220a2f8c56b0e12 0x17c4120822b085a 0x2ea438a85e30cfa 0x10b62b5870911fe) (w 0x11742f8cba9067d 0x253433e842d174e 0xfe402588ff0e26 0xf3c2b5870911be)) (q (w 0x7340c8442d95da 0x19a6130829b0c23 0x14542188a1702f1 0x16b44498161072a) (w 0x22843348d211402 0x195c45e88c1047a 0x2dc5d385cd0de6 0x10b411380d30caa))) (q (q (w 0x28d433e81e9141a 0x250438a85e30c3e 0x2ea4389894d0e16 0x237c1fc804b11fe) (w 0x2bb41e7856b0e12 0xe542fa87ac83d3 0x160c15885a701ba 0x10b60258ba90cfa)) (q (w 0x19565d4867d067d 0x19a65bd81ef0325 0x82c193848d0325 0x19a43148121183a) (w 0x25a090cba90b5a 0xae408e86290416 0x18bc313866f0242 0xaec0258ba90cfa)))) (q (q (q (w 0x17d408380dd0e72 0x10b432a85e90bf2 0xac1ef8b490862 0x2e4011802d0052) (w 0x9cc04f8a5d0132 0xfe402581e904ea 0x250446f88ff129a 0x1c4c30f86070bd6)) (q (w 0x2bb438a870b0e12 0xa633e83cf0ad6 0xc6c04bc62f024d 0x18bc2c340b9862a) (w 0x189206ec3150172 0x1a12083c20d0412 0x81a08ec43d0856 0xa3468141218416))) (q (q (w 0xf8c1bd81128327 0x4e44a441e987c2 0x152c2c64207816e 0xcf619e83de8857) (w 0x8ac06e879f047d 0x2e61e780b9082e 0x230c06ec55d1155 0x2e9c05c83e2885b)) (q (w 0xf3c21284310f5a 0x19f4216833d062a 0x1c4c4a687150bc6 0xfe4025870b1282) (w 0x1c2446f88d3147e 0x2e61e782750ae2 0x250405c84330679 0xfe4389894d0e16))))) (q (q (q (q (w 0x9d42b8870911be 0x1ff469b40b9879e 0xd9c093433d8226 0xa6c13e88330dfe) (w 0x19b433581350cb6 0x8ac17d823f0482 0x20c2001c8df0006 0x79430a88c30ac2)) (q (w 0x21c412081950452 0x1ff419e8139040e 0x19f41ee80030226 0x283438a85e30c3e) (w 0xfe4025870b1282 0xf3c2b8870911be 0x109405c8275147e 0xaec1fc40038862))) (q (q (w 0x2e9c3bc87ad11be 0x253433e800307c6 0x1c2c4a08a0d0e26 0x1c2446f83f90096) (w 0x9d451f83cf0ae2 0x49e1ba84588007 0xf7c04c80b70226 0x253433e800307c2)) (q (w 0x12c38589410e26 0x15c438488df07f2 0x2e413a8a3f079e 0xdd426540038052) (w 0x116405b8ba70722 0x10cc1f083df16de 0xfe402580b90006 0x250447288df129a)))) (q (q (q (w 0x28fc38587090e26 0x19f41e782750ae2 0x16d440d40038052 0x2e64108813103e) (w 0x10cc089c4350fc9 0x79600180290846 0xf7c1fc802d0699 0x1c2c384894111be)) (q (w 0x19f41e7856b15da 0x9f65cb8820840f 0x81a15dc94d14b9 0x27c0f28207988e) (w 0x195c14d40038006 0x75411582290b9a 0x904122843305ee 0x19f41f083e30e0a))) (q (q (w 0x79609d8a0d04ea 0x2e9c389894d067d 0x28fc02581e50cfa 0x250438488df07f2) (w 0x2e1c1e787150bc6 0x9d42b8870b0d9a 0x33e422d433d8276 0xa431f822707b2)) (q (w 0x2834389894d1366 0x2dc33e8ba70ce6 0xfe451f804b03ca 0x187c2f1870911be) (w 0x288c09d86cd0e2a 0x15c43858941067a 0xe00183cf04ea 0x44a0f2cab704a1)))))) (q (q (q (q (q (w 0x9f446841138846 0xa4089820684fb 0x81a014c003013e 0xc04f80290866) (w 0xbac18e84168007 0x27e022877a8053 0xff402480410329 0x2d43af409f813e)) (q (w 0xbae2e686e48227 0xcf609a82910489 0x12521a6c43307bd 0x13ec0ab436782ce) (w 0xb0604d82c087bb 0x14e20e3c09b038d 0x26c51643fd8136 0x10b604d89f0882f))) (q (q (w 0x2c8221ec09b1491 0x26c15044958136 0x4e04d80128543 0x7200cc09b0031) (w 0x26c5ea401d8136 0x88604d82208997 0x782154c09b0551 0x26c4b441e18136)) (q (w 0x14e604d8cf289f7 0x1e7a04dc09b146d 0x2644b14587845a 0x15743e745eb8cfa) (w 0x4c37e45f58fce 0x18562b086c88bf3 0x195655e8ac10b25 0xa14cc5d10531)))) (q (q (q (w 0x7436440038316 0x6437746578026 0xd4a334c013003a 0x239432a466b8956) (w 0x195626d856b0e16 0x19be113827119ed 0x642fc46e5974e 0x28d447d45f9803a)) (q (w 0x5c30a46f18e2a 0x256230ac01b0022 0x7435546ff8552 0x16dc37f477b8026) (w 0x68a37fc2a517be 0xf3c372479f80f6 0x1f965c68ce68dcb 0x1ff62c8854b0479))) (q (q (w 0x16c2438c46508e1 0x3944cc48838a06 0x81e1038af49143 0x14fe60884350a7d) (w 0x10d457680d90ebd 0x1d1229fc53f1822 0x6400f48c58786 0xf3246ac013003a)) (q (w 0x24fe1ac8355097a 0x195a3bdc0190ef5 0xafc0e346578032 0x1e0c21a820692d3) (w 0x284c3c142078a7e 0x81e103853f079e 0x1d9229fc5090a61 0xc624499994ba))))) (q (q (q (q (w 0x27c65cb878093ab 0x27cc25b84fb0355 0x10d44f849fd829e 0x273a516cc1118ee) (w 0x1da43b7877d02f6 0x253406c8c1d1442 0x1c4c3af8739003e 0x30442b58aed086a)) (q (w 0x25a61618968946f 0x2f406180f3146d 0x68a4eac9d5145a 0x13ec516c17700e2) (w 0x29266238766946f 0x68c0d484b102b9 0x2b06258853c9573 0x34224eac9d51491))) (q (q (w 0x127c0d34a4985e2 0x11941b84add82fe 0x14ba57ac6cd1282 0x23841fc4aff8a1a) (w 0x17542f84b218636 0xfe405780b70096 0x237c47f894d07c6 0x1c2c38487131282)) (q (w 0x81c1e7856b15da 0x6922f8c67d13aa 0x1d7a59ec03502ba 0x109421a802901a2) (w 0x237c1fc85f105ba 0x2bb41e7856b0e12 0x12f46af83568053 0xba43b7877d00f6)))) (q (q (q (w 0xd5e1e78a0d0626 0xd5c0a38a0d107d 0x23fc4a683f90052 0x3344a088df1366) (w 0x2bb438587090e26 0x275410383cf0ad6 0x1a12014ca610be2 0xa460843578c26)) (q (w 0x109605a87688053 0x9e42b88c530e15 0xc01489d5079e 0x189415a88928007) (w 0xbc0e885d50b9a 0x90411f837b078a 0x94c052822707c6 0x94c052833e8053))) (q (q (w 0x34c01486e5142a 0x19bc1388a15147e 0x178c12980a5079e 0x23fc46f870b1282) (w 0x1c54389894d0e12 0xc4ea82071976 0xd7c23280088053 0xe441ba8cf905f6)) (q (w 0x19cc50a88ad08b2 0xf8405b86e50cda 0x19bc113802907be 0x250412980a5079e) (w 0x253438488df0e16 0x27541038cbb0e26 0x158446140038006 0x1c2447f84cf0b4e)))))))) (q (q (q (q (q (q (q (w 0x1c2c34582271062 0x13441e784d30ad6 0x2c62001c00313aa 0x1f62004c7d9126e) (w 0x20544218911126e 0x293429840298676 0x10fc5fb824a840f 0x2e5c466857b0efe)) (q (w 0xa6219fc55b0152 0x328c40a429983aa 0x19be2ad881c8be3 0x1584467433f867e) (w 0xc19f855b0ce7 0x1b962bd8672867f 0x1c9c12582890b22 0x233421f8aad134e))) (q (q (w 0x30c42e4893972e 0x1dfc44980a101ca 0x2692050c3cf0006 0x22b6151843d12d2) (w 0x5ec14380a310b9 0x25a44d2826d038e 0x22b452982490292 0x1f7c3bf88930142)) (q (w 0xcfc2ad8003079e 0x1b7439a8d548143 0x2afa051c6a313b2 0x289a19fc8130832) (w 0x224e24984198a8e 0x28600180a10cdd 0x2aac337c5571029 0x24de0a58a58915b)))) (q (q (q (w 0x86625e82190355 0x15024eaccab0f45 0x1c442e4a278a46 0x296621a877e947f) (w 0x3643d14abf98a2 0x2afe41b8abf15db 0x2dee0508b498006 0x11fa568c50515a1)) (q (w 0xc2a5d6c4f30962 0xa84663430b8712 0xa860d381ab03f2 0x2a2a3dcc7b90b21) (w 0x1adc69e4a47948e 0x20e4518843317ca 0x346a518c4690142 0x2bc43c98bb78866))) (q (q (w 0x1ee4144824897ab 0xd1c18d8cc88f73 0x13a43078143004a 0x11b45fe847106be) (w 0x62c3dc85470afa 0x1b445bd80a1014a 0x334c1e78a230d2e 0xbbc2198be50cee)) (q (w 0x11c42328cc88287 0x1a5c36881430266 0xf3c17784331446 0x155443c414396f6) (w 0x28c45bd8bd50286 0x1dc03886be8287 0x234c2ab88b28c1f 0x288c34888df079e))))) (q (q (q (q (w 0x50c43b8781086a 0x224a0a1cb7b079e 0x69c417815f0636 0x1a4403889b315ba) (w 0x2a40618aad0d92 0x53c64e843f104a 0x209c4168769096a 0x155445447b9879e)) (q (w 0x22d2449c86b176e 0x1c456e81a719fe 0x10642aa88790d86 0x10cc1f086911366) (w 0x30c44984b517aa 0xf3c12680a9017a 0x2845bd81430f72 0x10640a788928833))) (q (q (w 0x50c5bd80a10f72 0x22cc18d8a748833 0x2a406186bf15ba 0x32743078781104a) (w 0x106443b88a7029e 0xc441ae41438286 0x115c02e81888833 0x2a9c0d3824d03f2)) (q (w 0x155c20a807b097e 0xd841ce841883f3 0xb5c0d4441997e2 0x106419c805d0f73) (w 0xff40fc814d17e2 0x1ec20a85570af2 0xfd41ed8143097e 0x234a0a1cb7b0142)))) (q (q (q (w 0x2a3c36543fd879e 0xbbc232831b08e2 0x224e6558792904b 0x50a4a1c9431445) (w 0x10d44494a31972e 0x32ac3cd48938ede 0x2d144178777086a 0x209a53ac557079e)) (q (w 0x2a453a88939126 0x2e8409983cf1462 0x28c60508b7b0286 0xf3c21a8cab0f31) (w 0x29dc3ba4a758eea 0x28c453a882c94ef 0x26ac1504a318142 0x1dc27c42a1829e))) (q (q (w 0x28c425a814f0542 0x13e60a18b7b07b6 0x1b743be8b610eed 0xfe44a586a3086a) (w 0xeac4b84a31879e 0x25041ae86fb0d6e 0x268c1f082e90d2e 0x16cc3c18465086a)) (q (w 0x16241e78a31116a 0x2a41238a770b7e 0x16c0d48ca1040a 0x1064189833900ba) (w 0x7e4099814d17e2 0x155c2aa82a10af2 0x13e425f807b082a 0xf3c1fa83db0286)))))) (q (q (q (q (q (w 0x126a0a1cb7b0142 0x2ddc57f41f98636 0x12ec2df85788833 0x13e60e5852e8937) (w 0x120423f803b1561 0xec419086368077 0x14240b584908a5f 0x1a6627086988b67)) (q (w 0x1f624b8c5551041 0x203440a884311c2 0x2386578878a8fb3 0x25c23ebc7d70351) (w 0x201c001881d11c2 0x23860a1881f0142 0x14a40d384bb1035 0x11b4099815f00c2))) (q (q (w 0xa400487d90686 0x204c51784651532 0x2034001881d079e 0x19ec2ab8843102a) (w 0x236c34f86a30d9a 0x260a18003103a 0x19ec5118cd30f59 0x1a7c35185d51282)) (q (w 0x20944698b21004a 0x151c4984029879e 0x36c014866e8fb3 0x201c052800901a6) (w 0x204c001881d0142 0x260a18a2f101a 0xa620a85c10af1 0xc40e8009097e)))) (q (q (q (w 0xc2a004c14311c2 0x1a1c5d6847d02a2 0x11a42c4881b121a 0x155c42140a1896a) (w 0xc2e001881d142a 0x155c40a884b0f79 0x1b7439a88ad0a8e 0x208418586a313b2)) (q (w 0xc40e80a10a4e 0x1554014880d07b6 0xc40e8009096a 0xf7a004c14311c2) (w 0x7bc28a40299592 0x50e1e187588143 0x276436e87351541 0xc8428783f90d46))) (q (q (w 0x209607a824a8617 0x2fa2470c14f1759 0x106c22449718e1a 0xee01d8cb49447) (w 0xce2518c4151279 0x29d61ac835d073a 0x333253bc503092d 0x248c4694a8f863a)) (q (w 0x115c18986389247 0x1a4446f83fc88af 0x18e6285898687fb 0x7ae13381eb0579) (w 0xaf61e78a130efd 0x234a54cc0030012 0x31424a3c3bd128e 0x14a45214aad8866))))) (q (q (q (q (w 0x10cc1e7857b17f2 0x2b262ad8a989563 0x20d44658af10f41 0x1adc558845895bb) (w 0xf84348894111fe 0x1d7a558c433079e 0x2ab455880b51322 0x2644540883a9323)) (q (w 0x2a642dd8009155a 0x17142dd8ac915ba 0x151c1cd45bb9532 0x14144f1831b11a6) (w 0x16ec50987808737 0x256a2ddc009079e 0x1dfc3ac8a0d077e 0x278e544877e92b7))) (q (q (w 0x318a509c0b50efd 0x2fe42c684590a06 0x12a44574aad8af6 0x32ac3d044a98976) (w 0x2bfe544876e9593 0x2c8609781310349 0x239435a87351559 0x2ab634f88df13b2)) (q (w 0xf3c5db88d3105d 0x2bc65788792968b 0x2ab45a28a31104e 0x88c2ad84330aae) (w 0x1e0c1fe8a0c955b 0x241e78555116a 0x28c443c43fd9532 0x155c1fe8b458aaa)))) (q (q (q (w 0xff654c85bb155a 0x2b72556c4b50af1 0x242d2855b1322 0x232a4c8c3fd1532) (w 0xf3c2aa8cc9128e 0x264421983fd1532 0x2a642dd8991168a 0x22cc18d8a7a87fb)) (q (w 0x2451888770aae 0xff42ddca990b76 0xc8c1908ccc87fb 0x29de1898a769323) (w 0xf8a53dc06101f1 0x250412081e9005e 0x23fc0a341e9933a 0x1edc46d43e39366))) (q (q (w 0x5b41918a5e8f6f 0x2d160e881b495bb 0x25a416c4b7784f6 0x29225eac22309ee) (w 0x1bd42964be98b02 0xff42e08a9897ef 0x30d62ad882e87fb 0x209a2f2c5d50bc9)) (q (w 0x1b340144c519462 0x2d43c140299282 0x14b4526846098a7 0x11941778028949b) (w 0x318e2ad87688053 0x30d4650c31b14f2 0x314261ac0090aae 0x30d61fe8c350ab6))))))) (q (q (q (q (q (q (w 0x1eb43458be907bd 0x2a841858ba70912 0x89c54f82b702da 0x1a8c36e869f1282) (w 0xf3c1fc89d90e6a 0x4cc12180af0636 0x2be45d6875f0512 0xa43ba839b0efa)) (q (w 0xfe4353869f0bc6 0x19f41fe83cf14f2 0xc6c0048c35044e 0x250450687828053) (w 0x15543d389050d3e 0x2418d8029079e 0x28343bb4029986a 0x2cb41fd869f1282))) (q (q (w 0x155c00483cf0052 0x1dba014cc3504a6 0xfec34f8941141a 0xf3c518879301b2) (w 0x36458d8b528617 0x24014830a8913 0x1e22014cc3507fa 0x12e43ff85050912)) (q (w 0xf3c3f884150af2 0x1eb64d983d88617 0x9042f7863505ee 0x89c09d84651a3a) (w 0x10c41f0490584de 0x32cc31e82e3134e 0x9bc11383cf047e 0x10c609c88c085c7)))) (q (q (q (w 0xa2416c82050322 0xfe415582af05c6 0x190c30d869f1a42 0xf3c06980db03d2) (w 0x24141378167044e 0xb8e50e83fa83d3 0xb8c06c811303d1 0xf3c185816704de)) (q (w 0x2b72089c2270cfa 0xa408941e981b6 0x9043d481948227 0x267c0f482af0862) (w 0x1d940b3826f1a42 0x178c4a0867b0d6a 0x1a8c46f8a350c3e 0x29e41fc86a70d3e))) (q (q (w 0x44c18d8227079e 0x1fe2089c67d0052 0x161c21841e98aae 0x9bc34d8691146a) (w 0x161e2ab87768617 0xc2a30dc2b70ebd 0x8fc12081390bca 0x9bc113869b0bc6)) (q (w 0x1796506875e8617 0x269c2f2430b8616 0xc2c09d82410c7a 0x34c1378227079e) (w 0x186a185c0db01b2 0xc2c55a87b7086a 0x161a185c26f044e 0x44c0f4830b016a))))) (q (q (q (q (w 0x1c1a089c67d0052 0x51a0f4c5a309b2 0x26cc47f83fb019a 0x250c22c430b91be) (w 0x17961df8b0a8b0f 0x118230dc2890b39 0x12b444e469b877a 0x44c5e944a18942)) (q (w 0x1ede2ad88268f53 0x1822460c579082a 0x355455985a70b06 0xbd441a84df0a0a) (w 0x4ec3d884b908de 0x250e23287eb104e 0x160450ec1010c61 0x250a54fc0d11322))) (q (q (w 0x26cc47f86d10ab6 0x283453c86910d2e 0x230401483cf18c6 0x209c259882c9287) (w 0x328446089430ab6 0x44e3d481130cfa 0x1b54365861f0f59 0x89c232813b08de)) (q (w 0x1eb622582c08f53 0x230605a85550f05 0x97417b84d90f51 0x22a4232813b1346) (w 0x29f420a85790966 0x332440288791076 0x8c41e785550ab6 0x59c5408a5e84bb)))) (q (q (q (w 0x20ec53e831b044e 0x15542ad8cc9100a 0xa41e788c104ba 0x1f32089c1130462) (w 0x13f40db81bb03b6 0xe342bc84b30972 0x167c2ce880d12d6 0x264212ec5690496)) (q (w 0x276439983f91566 0x1b6436f86dd15ea 0x204c40d83cf166e 0x12e43f488211096) (w 0x2b405985790966 0x201c40a880d12d6 0x156c12e82a50ece 0xa42b480a90aae))) (q (q (w 0x206a056c1130cfa 0xf8425c86910aee 0x2054406896b0af2 0x2ed440987e9100e) (w 0x108c2ad85570ad2 0x105455445778b3e 0x105425985788f9b 0x250e07a8aa89183)) (q (w 0xf3c2bb88c1101a 0x21e43e68bb48aef 0x156c12e85771042 0x1b644a085c884bb) (w 0x12e4232884b0922 0x59c46085791026 0x2054406882112d6 0xa943b387e9100e)))))) (q (q (q (q (q (w 0x2b42ab855b04ba 0x44c0148569079e 0x19ec36e818e815b 0x119434f86a30d9a) (w 0x1fa44098a2f07f2 0x63e18d833b079e 0x205412ec39b1035 0x204c51785248973)) (q (w 0xe6c48645778676 0x2054211857708d2 0x16742cf87e91042 0x155c2c483cf0496) (w 0xe6c4868c908aef 0x12b412e47cd88d2 0x208440a818f0f9a 0x155c2bb82a7054a))) (q (q (w 0x20520c7c589079e 0x204c51787e90a4a 0x208212ec33b176a 0x9744a18af90972) (w 0x155c1e7859f0846 0x1f3425684b884bb 0x20544038167067e 0xa9c15287e91042)) (q (w 0x2a42ab855b04ba 0x16241e780ad031e 0x17042aa81130052 0x5c409f8d4c8053) (w 0x44e16e8a48815b 0x1c120b8c33d0e35 0x16ba0c7c2450fa2 0x1cbc1fd849104c2)))) (q (q (q (w 0x92a12ec69f0db2 0x108c1528941150a 0x20c44818817131e 0xf3c26984d10ab6) (w 0x134c1e7825d0b82 0x155446184d1099e 0x156c41885571156 0x146c24b40298052)) (q (w 0xb7627b82c084bb 0x150a19fc4150fe1 0x29644ad44b98a36 0x159441b4577879e) (w 0x1dfc21a89d50e37 0xc01488b1079e 0x3641df819a8f9b 0x240e28689868337))) (q (q (w 0x16ac286850b0fb1 0xaf23ecc2b10b5a 0xf74240490d8052 0x3cc22b43dd88fa) (w 0x115e5cb80a901ea 0x116a4a1c07b138d 0x9d413c495b877e 0x26ac27d81a8938f)) (q (w 0x1efc03d89aa93ab 0x13ec04d81a49357 0x24de4f9814f126e 0x2752524cc590f4d) (w 0x1e8a4eac07b0136 0x2ad417b82f5153e 0x29e421a89a30d22 0x4ec3bf80b5141a))))) (q (q (q (q (w 0x2a64400867d079e 0x115a17ac4651176 0xbd440e859f0846 0x21d457c88a507b6) (w 0x1b746a283d888af 0x190c32386cd0c3a 0x268e113813b08ca 0x59c4d18aed04cd)) (q (w 0x207253cc22704de 0x158441b8a79176a 0x2be44528457119e 0x115e45d8a991002) (w 0x233c542c561106d 0x2a6440082f514f2 0x115c25788a51176 0xf3c65542f590ea))) (q (q (w 0x20dc5e484ca94f3 0x88421187a314f2 0xbd440e89390b3e 0x21d43ef8457095e) (w 0x89217ac8bb1532 0x25a416c826d0d2a 0x30c3a48b3302a6 0x54e3ef8b971742)) (q (w 0x1124112841b03f5 0x54c55f41fb85b2 0x2a6417a82bd103a 0x54e01487cd1176) (w 0x8964d988ff1aa9 0x14141e784890f45 0x1dfc34885c885eb 0x20dc5cb830b0152)))) (q (q (q (w 0xf3c15e881d05ea 0x54c49385c3118e 0xc3e680290b12 0xa9415e881c82a7) (w 0x2c220a9c02902a6 0x54a15ec11b0106 0x108c29241538006 0x231a17ac2ef0b3e)) (q (w 0xf3c57c839b8736 0x7ea22bc2f5114a 0x112c3d68af9071a 0x115c467859d123e) (w 0xf6c0c582f5114a 0x2440041fb8fbe 0x54c3e6890d03f6 0x20720fdc0291176))) (q (q (w 0x54c0fd82a50aee 0xe6c49341fb8052 0x16241e781fb0b86 0xc0a987cd0052) (w 0x54e3c289688053 0x7400980190d5d 0x20b40ba8b3c83f7 0x14f428e849485eb)) (q (w 0xee0a7803a8737 0x2d9212ec32b04b9 0xf1c25c432b84e2 0x32440ee847e8897) (w 0x12b42df84f315f2 0x12e624c847e88af 0x18e2265c3b308c1 0x191462b45778a1a))))))))) (q (q (q (q (q (q (q (q (w 0x10c411e46399a42 0x17ae02585ea8c8b 0x34ea3c2c505179d 0x4d411e47cd8a0e) (w 0x65e0328196921b 0x34a212ec4a304b9 0xb844f64a9f8812 0x27b60e78b9085c3)) (q (w 0x258a037c67d00dd 0x9bc68749638cfa 0x5e616f8178956b 0x7c24eac4ab13a9) (w 0x10fc2fb41f184de 0x2b761378d1c8bef 0x1a6257ac2df1a31 0x13342ba4699899a))) (q (q (w 0x264616f89908aeb 0x6ba58dc5c317a9 0x127c49b41af895a 0x24de13789a2893f) (w 0x8023e6c4cf0f99 0x5ac34042018a3a 0xbd60db82f48d03 0x18221ecc13b07b1)) (q (w 0x9bc21842df85be 0x18265c389308863 0x3482170c2e11251 0xbbc292492984de) (w 0x8060ff82008a4b 0xf6217ac21705e9 0x9bc31c43d984de 0x24c60af8ac48c73)))) (q (q (q (w 0xedc4d1c06b1999 0xf1c2918542967b 0x2f262ad883a9723 0x2f3e43c84b31151) (w 0xf625eac5551075 0x5e25f4c9b30c3a 0x124a0bcc50b0a0a 0x2cf41a34c3597b2)) (q (w 0x59c3524b3d8686 0x314621288068d4b 0x324256cc5bf15b1 0xb9a650c4b903ba) (w 0x15743f343338666 0x32ce03d8872994f 0x63a65ac07105c9 0x63e09d899d0d9a))) (q (q (w 0x5ca0d0c99d0341 0x111c3bd41738086 0x81c2304cc7888a 0x334e2ae87a6840f) (w 0x2ec61c88a8d1761 0x25bc0d04ce588c2 0x198609c866099cf 0x33ce2a782f908e1)) (q (w 0x57267cc49d13b5 0xd60d2803503be 0x33f622284470e59 0x18a20a8c15114d1) (w 0x266a534c28b0522 0x5060a0810505e6 0x211c1ea87dd0d09 0x1f7646f839907f6))))) (q (q (q (q (w 0xffa4cdc229047d 0x33fe06d8267009a 0xdcc00c801d05c9 0x2a3a1b9c309060e) (w 0x2a3e1a5834905da 0x255c42383950dd9 0x33458a46ed87fe 0x15cc1de8c40962b)) (q (w 0xfec0f982c69a07 0x12376c6ed12ae 0x341609d8005826a 0x1bb646f88ff0dd9) (w 0x94c05282271a09 0xd841b284509a0b 0x111422385f89a0f 0x343e1ea83fa9a13))) (q (q (w 0xf5437685eb07f1 0x2ea2f5c8df0cfa 0x2ee33e85c70bda 0x14cc29884e51a91) (w 0x41e3428107076e 0x13962e680d7108d 0x17b605d802b0479 0x2e7268ac3d7158d)) (q (w 0x2e761bb8461167e 0xf542c084291439 0xad40b08a00943b 0x178c5128a691a2f) (w 0x174c2e68b9d0d82 0x89c47186ed01b6 0x261a68cc0ab0162 0x1dc51f4d1b8872)))) (q (q (q (w 0x28d468a8430947f 0x15bc38a870911be 0x36c5ad4d1d932e 0x28d41138d1d16b7) (w 0x23fc1e2856f0e2a 0x1c5a68ec56f0e12 0x2a6c5124d218512 0x27c6664a9b8276)) (q (w 0xb417685eb1a02 0x1c5c12285510456 0x1c2c33e813b144a 0x237c38a85e30c3e) (w 0x11ba2f5c56f0e12 0x270c1224ccd8276 0x18ac5e149c38e2e 0x2ac05885d29787))) (q (q (w 0x89c5124d0194d2 0x34ae24a859e9a53 0x1ec225868919fa 0x112e3ef88010446) (w 0x200403d84ab0355 0x6245c88cfc8d13 0x2e4607c805907da 0xb6416481bb02b9)) (q (w 0x2174144817715f2 0x2a405f80c5057a 0x48c045808d1722 0x190c32485fb0c0a) (w 0x89c15b80d904d6 0x169445d8231106e 0x1dfc0af87a30356 0x1ec25e81a90eb2)))))) (q (q (q (q (q (w 0x2c6c2ce45fb8446 0x17ec0ba84951637 0x12f4111807b0352 0x17ee3ef867d1002) (w 0x21745c8c0bf07d9 0x12541658c429a5b 0x1d24696859f1887 0x289a69bc7df1a16)) (q (w 0x34ee24a859905a2 0x54070818704d9 0x88416682870216 0x2040eb4d498436) (w 0x13643668c869a9b 0x93e0ac824e9aa3 0x4122a9c5530af1 0x26464c881058162))) (q (q (w 0x3566122822b1705 0x32a641a8b0d1951 0x2c34573cae71975 0x357e2b08d5b906a) (w 0x32ea6b1c8af0636 0x2fc3624d65935e 0x35a60b385849acf 0x1b7466f80b107b1)) (q (w 0x190c323899d0c3a 0x15021ecc26f044e 0xacc6a74d6b873e 0x59c50185709a9f) (w 0xea451680929407 0x148410181330b62 0xb641448495047a 0x161447d815f0556)))) (q (q (q (w 0x89c38a8709146a 0xb62049c22301b2 0x32ea16ecb7d05ba 0x261a6b6c2710126) (w 0xf543fd87f717da 0x5ac22d83210916 0x25341ff83fb02ce 0x1c4c36688df0b0a)) (q (w 0x13642b8870b0e12 0x247c57c8b7d0846 0x9c414482910516 0x1fda245c253014a) (w 0x18a43f8813f1996 0xab42e9831b0ff6 0x179c1ff816702d6 0x237c4d9858511f6))) (q (q (w 0x15c438a8709146a 0x36412980a504e2 0x8f405480ab0162 0x1c6b6848b0656) (w 0x122e138822701b2 0x25c42cc8b010619 0x4cc1f783ed175a 0x94c195823d0152)) (q (w 0x1c1448271044e 0x88c16e84950a42 0x7c43cc45e789ea 0xa24148828b15f2) (w 0x2eb656287929603 0xcac3cc80a91996 0x178c4d98b01144a 0x59c2b887150e12))))) (q (q (q (q (w 0xfd424585e70f12 0x35b2245c271044e 0x337c44e45e7800e 0x22ac1448d0115f2) (w 0x8f405880049603 0xab45808a250656 0x23ec5ad8d1502c2 0x28d42f188df0b0a)) (q (w 0x1fe42b887150e12 0x22ac596879b0bce 0x29413882270916 0x280c3b2400584a6) (w 0x1ddc3af80d90bce 0xffa002c271000a 0x1efc384831b11be 0x88c0d284bd0ae2))) (q (q (w 0x122e3e78131025e 0x3642458a030f55 0x9c400287cf0f0e 0xa24054832a800b) (w 0x1664613845a8bcf 0xba45cd4a038846 0xfac41684d91603 0x253450185b50b36)) (q (w 0x15c438587130d9a 0x1664142845097db 0x862142c5b1088a 0xfb4600815d01e6) (w 0x16d42cd83eb191a 0xa9c24a8521050a 0x114611182dd0596 0x1254110852117d9)))) (q (q (q (w 0x4ec5c94bed853e 0x2be45be882d09b2 0x11444e387eb17da 0x8c41fa86150ac2) (w 0x2fb42b0882e97db 0xc6c58e4005800a 0x17ec29188751406 0x17ee458842319fa)) (q (w 0x16ba430c65d10c1 0x31fc4ec85470e6a 0x215c43a831b07fe 0xfb258ec50303fe) (w 0x32d25f6c4210212 0x32341f68ab9017e 0xf41f94ab987d6 0x3b43a485fb0346))) (q (q (w 0x5d44d280cd01de 0xa9c4b484950316 0x17ee3ef829f0442 0x1ad4101893110e9) (w 0x34ec50183a3078e 0x88424a8cfd0a46 0xffa1d1c7df053e 0x19d43518ac5183e)) (q (w 0x1b41df83490cf6 0xe8c69b88750636 0x25a42fd88010eb2 0xe8e45887df054e) (w 0x167a2fdc7df1635 0x2512498cd49088a 0x25a24a2c3bf158a 0x24c416c8c279782))))))) (q (q (q (q (q (q (w 0x233c3ef83a30bf6 0xe745f6872c8747 0x150c29c83870b32 0x280a29cc4a50a7a) (w 0x23ec4308649129a 0x1c6c14482b704de 0x114c3d185391002 0x88415388cf07ea)) (q (w 0x1f7c24a851d053e 0x13cc24c8ca088a7 0xc542148a8e8a73 0x17941a4845b05e6) (w 0xd2430c06d077e 0x28d4279826b02be 0x116c28d86c10a7a 0x167c252842319fa))) (q (q (w 0x1d6411380d9077e 0x21d428dc565106e 0x12944ac844b0556 0x114c118818b0446) (w 0x2c419e444b8f46 0x145437585cb0bb2 0x11c2a485af03ea 0x48c1ff83fb072e)) (q (w 0x267430289d90e6e 0x192451a80fd01fe 0x9bc47d841f0c86 0x11e11382b701b2) (w 0x22ec24381f58e36 0x20041cbc52710b6 0x233c3d1877f0896 0x280c6b286b88897)))) (q (q (q (w 0x11142238b5d0a46 0x1c11f80a907da 0x114e144822704e2 0x3b40d18bb307dd) (w 0x22844d280e101de 0x114c41d896902ea 0x88c3f382a7092a 0x9c43788cba88a7)) (q (w 0x16bc58d883a8b5f 0x1e9c3f389590556 0x35a2229c4530b97 0x148c5ae46f181b2) (w 0x24c622284471406 0x269647b865d047d 0x269406b865d02e1 0x1e0c11081e31262))) (q (q (w 0x1f9c144829f092a 0x1c542f188631186 0x1c24389894d11be 0x114c40289c70ae2) (w 0x13cc01a40d78f4e 0x26e252809b0a7a 0x114e41b8b2715c5 0x16140498bad1659)) (q (w 0x32ec38a87090bc6 0xefc0fc409384e2 0x20b43a2896108ca 0x68c0af8093105e) (w 0x13641748c01007a 0xa142cd85b507e2 0x104401483f50a42 0xa7c27d82c1092a))))) (q (q (q (q (w 0xa9c2b080f701ea 0x22bc57e8d5a8127 0x10441fa85610126 0x364138848a8127) (w 0x24c3ed87870c2a 0x7e611182dc8127 0xfd44578afd1abd 0x1e1c2d786148917)) (q (w 0x122c4ac81f90556 0xf2a049c0930822 0x16d42638543196e 0xb041108521050a) (w 0xfd4153829f092a 0x1fc20fcc4f50822 0x3641ff86f10636 0xefc436448b91be))) (q (q (w 0xefc3c944f58ea6 0xefc4b045b58e76 0x13d42da848b0e8a 0x7e448f842308b6) (w 0x253438480290ac2 0x271c20885710e26 0xffc1628c1e83f3 0x2bf43ff8ca9158a)) (q (w 0x237c1fa88af10e6 0x1e1c2458614858b 0x28d416281f90f9e 0x10442b887150e12) (w 0x24e2ae8093138e 0x2d0a0fcc0d915cd 0x7e441d817512d2 0xc6c2e582a7092a)))) (q (q (q (w 0x1e9c3f3841110f2 0x25a416581b0858b 0x57c22d826d0846 0x19d433d8ac50d76) (w 0x1d641df806d0692 0x245c18d845301e2 0x8c440087df0052 0x36450d88fa8363)) (q (w 0x1a40184453856e 0x4fc04780b105e6 0x2abc2f485d5010a 0xc608080fd06be) (w 0x21601883b51a95 0x21445284f31581 0x216c58e8aa10a1e 0x19ec46f81e31176))) (q (q (w 0x276439a86a30dba 0x1a9c3038123023e 0x88c3bf831b07fe 0x1a9c51a826b02da) (w 0x89c15b80d907fe 0x1f7c24a8b8b106e 0x21601489170636 0x10e44bf80311149)) (q (w 0x5ac0b6808d0846 0x9ac08f812308b6 0x237c51a86070d6a 0x1d641ff83bf0d4e) (w 0xaac41b822701b2 0x1dfc04289590bf6 0x216c01489170636 0xc63d181b11176)))))) (q (q (q (q (q (w 0x147404d81f51001 0xa7c24a877f0442 0x216c2938231054e 0x21645887df1176) (w 0xc445883970efd 0xaac28d408d8f46 0x234400822312b2 0x8c40148917010a)) (q (w 0x233c01888b10f46 0x2162a68af28063 0x59c5128ac50c69 0x95c091408d844e) (w 0x181c38480870ae2 0x57c35388df0406 0x36418d8cfb07fe 0xa1440380b91232))) (q (q (w 0x8840e385210ac2 0x1ebc3c588150582 0x162415282a7053e 0x21e1fa855d0052) (w 0x1fa406c82730bbd 0x3c0ac81e50f16 0x86c11082870216 0x162416e82c10446)) (q (w 0x3e5be84f715f2 0x4bc0df81e50f5d 0x3c1258814811f 0x3e2ae8589011e) (w 0x93a047c24b1231 0x1ebc5be84f70dfe 0x3c047409b8022 0x92c403400f8052)))) (q (q (q (w 0x11141f38561001e 0x1fa2007c087123e 0x1c2c656808788a2 0x1364174846d0d9a) (w 0x2e42cd83eb08ca 0x14842b08285100e 0x205411081c70582 0xa94153829f0f5e)) (q (w 0x1c22047c55d0b12 0x2e61398cad0de2 0x21e1fa878b010e 0x21c07ec6ff1769) (w 0x21e1fa808f15f2 0x26c37f80b914e5 0x21c00b87af0f0e 0x21e1fa808f15f2))) (q (q (w 0x157404380fd1029 0x21e1fa808f15f2 0x2be42b080fd100d 0xfd4007808f010e) (w 0x2e40488804801f 0x21e4430875c810f 0x11142238b5d04ba 0x253468a815f131e)) (q (w 0x1c4c46f8585143e 0x230c1398cad0e12 0x23e410878310c6 0x20140478af91151) (w 0x36404388b50122 0x33b2043c821054a 0x1c543848a3511be 0x26e139808f8ae2))))) (q (q (q (q (w 0xb2207ec3d506bd 0x9e2091c1b70376 0x335464341b184de 0x323460083ea838f) (w 0xc6c22941e58b36 0x20143c487f103eb 0x122c3c9424f8362 0x89c512808d0c6a)) (q (w 0x11c3fc408d8362 0x33243cd87771156 0x1e640fa886a808f 0x14dc2ce41f59152) (w 0x93c04681f484af 0x19e2046c1b1008e 0x34ec50187450756 0x88424a831b0a46))) (q (q (w 0x1ecc41787eb104e 0xa2414f808d0cae 0x95e33e852704ae 0x4ec2ce8d510c85) (w 0x93c0fa82891252 0x11e0d88047011a 0x1b4c4a6895b0e89 0xb2c2ce84d9190e)) (q (w 0x20bc3f588270276 0x95c1558047105a 0x156c56c867d0a4e 0x111c21187030af2) (w 0x11e209896503ca 0x11a046c3d91251 0x97c66f404788ae 0x321c36a861f0bc6)))) (q (q (q (w 0x59c113813b0f52 0x7945678a2483cb 0x1b5c53741f5844e 0x104c24d424f9632) (w 0x99c2a68c3484af 0x103c49e425d94be 0xb762098552850b 0x34021cbc2e90e0d)) (q (w 0x345c4a483e796b6 0x8845134451844e 0x3532229c29f092a 0x59c58c448b8416) (w 0x36415b808e8a37 0x4f41798470811f 0x148e15b85ae827b 0xfc229bc12f1741))) (q (q (w 0x228a2a9c12b01ea 0x2dfa2f4c7ff1536 0x28945c982ed1a6a 0xbb6232813b0f62) (w 0x132630f81670991 0x15a4002c0930009 0x3c2ae80938a4e 0xb1a2fdc5a50a4e)) (q (w 0x2b1457488d304c2 0x237c3f888050caf 0x271c2b7870911fe 0x4ec5c384c88cbb) (w 0x1b3438a865d0993 0x15bc38489b30e16 0x148c3c4465d938e 0x34043c14675900a)))))))) (q (q (q (q (q (q (w 0x19f429185af0566 0x34643af4523970e 0x2e1c29187a70f26 0x19d409d876b144a) (w 0x1c542f18a3519fe 0x1c2446f870b0d9a 0x19f411389c70ade 0xac2e68b9c8a47)) (q (w 0x25342f1832b047a 0x33fc68a867d0e26 0x28d438488df044e 0x197a33ac56f0e2a) (w 0x345432cc0bb0cb2 0x187c68b8451078a 0x1c2447f88df0bc6 0x1c5451a8b5b0cfa))) (q (q (w 0x148a1e2c2270ade 0x1d02228c65d0a4e 0x2534291c7f1183a 0x30743ae465d8e26) (w 0x143c176467990f2 0x234c3e0855107aa 0x63c32f82f885db 0x188c2118b810cca)) (q (w 0x1dbc59f845d1812 0x187c014858905da 0x25344d987150bc6 0x237c4f084650e26) (w 0x1c2c3668b870e12 0x4ec5c9837d0ade 0x149c32e86790f6a 0x271c2b78713129a)))) (q (q (q (w 0x2ac05884e48cbb 0x11745ce8423031e 0x118236acc1d0e72 0x278436a85b58b6a) (w 0x4ec5c3870911be 0x1c4c4a6870b0d9a 0x159441346d58ade 0x253429186d510da)) (q (w 0x19744e3856f0e26 0x1d42228c5fb08a2 0x2534228886b183a 0x11464e3856f0e26) (w 0x2082043c0870f4d 0x2f6c4c745238c9e 0x253432ec78b0bf7 0x17ec40646d58e26))) (q (q (w 0x1bfe60e87428daf 0x253437f894d0bf5 0x1b5c228856b0e26 0x11442b58713129a) (w 0x23fc58f879888a3 0x1b5e2b9870911be 0x3a37fc64f1025 0x2014002c55d000a)) (q (w 0x1e223d4c5270ad2 0x2e4435547b3963e 0x342c16c88651886 0x34ac161821b0822) (w 0x117421187eb0f56 0x1c4c4a687a90f66 0x15bc38488df11fe 0x108c0f447a984f2))))) (q (q (q (q (w 0xa41bb845d1706 0x7a45c18d2083d3 0x214575809f0132 0x1174211818f0152) (w 0x1c5430f802906ee 0x1c2446f870b0d9a 0x4ec2b58713129a 0x148a042c9c70676)) (q (w 0x1ea42938085001e 0x3e293800e831f 0x1b520c7c18f08a1 0x1c2447f88df163e) (w 0x7a63d480850ad6 0x261c26c81370915 0xecc144859b167e 0xb0c3a182d90ece))) (q (q (w 0xac469581e30436 0x17ec32e87af100e 0x108c23083771752 0x278447f871508ba) (w 0x1c4c4a6870911be 0x7a43d480850ad6 0x7a66858a50810b 0x2162288085031d)) (q (w 0x149c2b480051151 0x1b8c2768620800b 0x188c09a820b0102 0xecc1448b3f130e) (w 0x1d4416c87750562 0x227c29385890f32 0xb0c23083771092 0x78c10d86d7105a)))) (q (q (q (w 0x1f2c22e84231a56 0x253438488ff135e 0x1fdc4e3856f0e26 0x16e44e44005800a) (w 0x63e15b80d911ea 0x1604280050dfd 0x2160028cbf1841 0x2d6c68a82af0c89)) (q (w 0x31b4218420b844e 0x3454105823d16b6 0x17e2105cba9044e 0x114615287af08a6) (w 0x2034421806d13d1 0x14e42fc83c70e86 0x13cc22882a50756 0x2812228c279138e))) (q (q (w 0x122e16c845d0556 0x1114211845115f1 0x140428c21088e 0x1ffc5108740800b) (w 0x2162b98713129a 0x17a454d8a210ea1 0x1b3438a85e30512 0x15cc389894d0e16)) (q (w 0x5ce0b9819088a3 0x206c276ca210e85 0x1c4c4a6808508a2 0xa942cd857309b2) (w 0xf0c3a14451800a 0x2f6c22845239036 0x11462b98713129a 0x13b6389894d09d9)))))) (q (q (q (q (q (w 0x271c40d85398ad6 0x11460028451054a 0x1e822dcc2790109 0x167a2f4c835163e) (w 0x202a228cc4508a2 0x15843f585fb8e3e 0x9e468187f10606 0x15bc389894d17b6)) (q (w 0x1ffc40282a50fd2 0x99a310c28904f2 0x20d41138167161a 0x15bc38a8a35115e) (w 0x157440d89c70ac2 0x191600288cb054a 0x202c5ad80b10ba9 0x1c5451a8d15044e))) (q (q (w 0x19762b9870911be 0x1b56181841107d5 0x2a459c86f710dd 0x197633e880b0cba) (w 0xa2432e85610e89 0x10a423083c31a06 0x15cc389894d08ba 0x253423083c30e86)) (q (w 0x2ea32ec5730e26 0x202c11e8b5b0272 0x178c51a8d15044e 0x15cc38488df0e2a) (w 0x1da43b382890052 0x1d74152865d0ac2 0x1c4c4a684610786 0x1584593465d8ae6)))) (q (q (q (w 0x260c13e46d7854a 0x1b5e4e386d704fb 0x15a401485890cba 0x1422886210c8a) (w 0x108c36b8c148c8b 0xa42c486210c8a 0x188622880050ad2 0x1d02322cd150175)) (q (w 0x247c2118c0f0786 0x22ba32ec7ff100a 0x1e842ae88350172 0x1884002865d0ac2) (w 0x1b5e65f859e8173 0x158446246e38c42 0x1eb416c8205149e 0x136437182730c2a))) (q (q (w 0x2e42cf84230b3a 0x1422886210cba 0x253456d845c8173 0x271c36b465d8e26) (w 0x2e4014858904fa 0x30dc2e640b98c42 0x8f405880ab0aa2 0x1a144c38135067a)) (q (w 0x1df424a8b3f03c6 0xddc4f082890fb6 0x2ac021806e84fb 0xcf40cc81910162) (w 0x2cfc4c38135041a 0x278438a85e30c3e 0x11845d883771752 0x1c2447f82b111be))))) (w 0x1c4c4a68a211a06 0x78c39c80438ade 0x1c4c4a68a21092a 0x6218ade)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,77380587593322183674241111),(3,169882667114549),(4,761166616981053492),(5,1805979735667294212),(7,5192928284428313553075516169969716),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(20,16979255381),(24,42540448223629257628736076391771725877),(25,103366240837765),(26,71637415128336662732808358),(29,70126147101307335890870441),(33,21103948884448326415815847338347585565),(35,42540448223629559860172947511835287605),(40,999917878961578119),(55,2656412220204165152772),(66,1080956277666283560),(67,42540448223627140975124204517140652084),(68,47522050948155554692703369871835144196),(70,31133566376633007601950749),(71,4686017978109652295711),(72,14295670953),(73,5192928284428313629684538591076405),(75,262474119626695511910847709250),(77,4464503913093844508694),(79,846840450591954385373912924167),(80,13503521126143398363175),(81,1544804498760589350),(82,1491011),(86,17614340000011127101951973209923690502),(92,77380587467196652277669975),(93,3099179116718851145732),(96,131954817769489),(107,348491351847953539778121887850433132290101),(110,17113636966),(125,70126220906298579530875015),(126,123314344702294604793872450),(130,93091014604860055328366597),(131,539068416266718458408634578121970246172713),(132,12483518613),(135,4464607518428148318264),(137,262470492295739760873408970758),(142,119688268305299409180672066),(144,14610298719827592028177),(145,139650796011693),(146,11400340069371561164822),(147,193520221134917),(148,633902075796053850299794063534),(149,1139531116745236676),(150,4464391319804625461286),(158,13134536697924534214661),(160,881506398985872178626638807045),(161,136347495833681),(162,419244492735331102007930362238493387800582),(163,115465624466195065928032359),(168,1044961021926908037),(169,9334912789443322912930),(171,810742502202318980),(172,1026915284316102788),(173,1026919682362613892),(174,1026919682631049348),(183,10846928735012546469894),(184,419245489656327940694835022077740082954246),(185,49187399125022055856702240644382621705),(188,314470926228392185669124931588),(194,1035927981531660455),(195,1035923583082487942),(196,1035927981531652230),(198,8539926918379562255679575762018345),(199,572004985190408223),(201,11363757331797856657444),(203,89463204128345290686382087),(205,27808503967451400672370705),(206,1657386790648406055),(208,126034501646439364973371412),(214,13577884562641187070032),(215,9335174030110769184968),(216,92362802389045),(217,139102516781257),(218,37480611392548597035008028),(222,126037453485803870320500809),(225,13134536690778379984932),(227,1391671665398423588),(235,130870204740245898366582796),(240,9445872497404113436834),(242,32644797613768524266119209),(244,8412706206641055768744),(245,421971072472988723989794803214458556760086),(246,11437233557518980341775),(248,886396201694690895436865437737),(250,6247616059693187180075333596913705),(251,128452426897000134244352014),(252,4464503917491891118111),(253,981897982156275784),(256,596759340149382546285063635079),(259,62129789599792),(261,4259907890711128997137821426355575552062431273),(266,33853833920188962826453008),(268,8892235963271715520648),(272,132503634845858),(274,1860056472676524070),(283,38388006850642804335894581),(295,2089338279360887753965761592606728),(298,1139528917520589001),(299,1139547611097374889),(302,255041944812161356952164941846),(303,10920724715757725982725),(316,11274756136),(318,2158009664458602592583114578898609337374090272472599699487),(319,126035017979635242799349786),(320,1080983771162443888),(322,1153058408100339881),(332,32947139568993738032529436),(336,9335097462316812542088),(340,9408979020801566482594),(344,210015244214303),(349,28790399005),(350,386578382959305066761281567924922548912145),(352,140200551743650),(354,2854841154338435400338253845971745822210711605),(355,210015244410942),(361,1135039063399309484),(365,80273342496835),(366,1153058408100176040),(367,17614360255194815450199064448174727207),(368,3791296842547965798876687812898302277837701124),(369,26297162094878091974590486),(370,887298196832829572),(371,896305396087570564),(373,1643850149081956356),(374,17979801899740564759335167932079544671010618071310666331234345),(378,70126110063690255224832054),(380,11953868503918762827780),(381,11953940561512800755716),(382,11953940565911115702276),(383,1139529467276402889),(389,124828342955560721980252242),(390,1026932878649892996),(391,1026937276696404100),(392,1026937276964839556),(402,2555860942180513008015369606545454),(403,12027736546106405347334),(405,11363739317949035880468),(409,8523301094991194112132),(410,999917878962151559),(411,131948912189513),(412,1035945575865442438),(414,93089354384378223936118804),(415,1121515615501746216),(416,1585317651268804617),(418,92367366103080),(422,1531292598487629892),(427,10884056434532395089986),(431,15053020595190753755202),(433,923326993851793540),(435,13208364209364596613161),(436,932334193106534532),(438,123615875086332472095555588),(439,986377388634980484),(440,107606942186589563183054925),(441,1031444175731146949),(443,2883661),(449,572024230469492816),(451,9445818464106941358256),(459,13134969048988199067689),(460,15237582624165011775561),(461,5192923329041194570895913798467746),(465,2854841154338577436631740962482119004400574517),(482,11602052057230630437332517908287989063520478330901),(492,93997782959210404992327709),(494,76473118411307575420452996),(497,15237834846087794270311),(499,28317776281210997220040357599989711893304443117589),(510,1157518020081016917),(515,1031445275377049801),(523,633901471333153050184327233708),(524,115465993148859566883962927),(527,18740416487088477054386198),(530,819701865049923605),(533,1711436585126035507),(534,9298240004618901356740),(536,421971238626495623837783361260723659489286),(542,103915996954786),(549,348491351847970878495122460197386233503797),(552,77380587534775388518424663),(553,633901773564598933446817456290),(555,9335174030110768922792),(563,125359158239381),(569,1603336998922854436),(578,1044961020786016365),(580,4685968438515496050719),(581,9445579739234783150172),(586,139100905914530),(589,1139547611097399465),(591,9335092958717185171618),(592,1121528814003601508),(596,1121524411662205030),(604,1085497268072390820),(612,8783169831047500055721520677691433),(613,23622967313),(618,98962288320564),(619,1720444885033148487),(626,983027757560231256948566278148),(630,207270022357044),(631,13429734148748914294828),(632,13429788193594314162220),(634,126457259802705),(636,13577312605488510509093),(637,102266461036706),(638,1080994217999302828),(639,1135039063399170220),(640,1135037413527748780),(650,13503521126143398363182),(651,13503584177088541343790),(652,13503584176538181550126),(653,108202661339699891323461673),(655,77380661380308926490812592),(657,131953475592244),(658,31133566511758590756855849),(663,508963388580814870),(667,16980025507),(668,98964167598132),(669,4464364293807875063816),(671,13577312601638340788271),(681,1139531666702377156),(698,279807395833728110513388732462),(699,2576145827664243249198766473297964),(706,15237402448841687744534),(707,3726656680789795274825),(711,1711436585125765173),(727,4464503913093844607007),(729,13208377720165357772847),(730,23623958558),(732,131952670613544),(733,9297920189663474802773),(739,1751936540138848260),(740,1531270608053313556),(741,42540448223627140052980658366701035573),(742,1787965337157812228),(743,37782326446705681700921364),(744,1751958533056086060),(745,1823994134176776196),(746,1842008532686258180),(747,4686035995258551459871),(748,1769972931565568044),(749,126035128795207673676472340),(750,37782732284096247601995805),(751,31133049917339089525612566),(752,11400650838089163833364),(753,3547445),(754,1477220814515675153),(755,11364045611656393711669),(756,115465034427107478168535127),(757,95043736320922974097590376814877842024316440211169310),(758,51176981708695699478412488375395303430),(759,250093509127236798688449036308),(760,69519876027726993906278452),(762,10939777126),(763,4612068857384486019092),(764,981897982156111924),(765,66498779274552056322908213),(766,227799103071384261606796066828),(767,3514653),(768,3547421),(769,3383583),(770,3514655),(771,3547423),(772,59152937974807478921969944492704645156),(773,262460819671553603842240454660),(774,262474118076966323544475885574),(775,1135000024628928636),(776,89462761406485872389701668),(777,3252519),(778,17114095670),(779,3350823),(781,140754468831293),(782,3481897),(783,3547433),(784,344397161621454972798156949779175996465183),(785,14352044320389790793794),(786,1783483730447679532),(787,14499618272979467206722),(788,1819512527466643500),(789,1842030525603495980),(790,12876304794493026664514),(791,14942340130748496445506),(792,15237560094622271291418),(795,47834125090838),(796,38387564200829984826630185),(799,8456159260),(800,1711436584052031539),(802,846777284107077443972833001476),(805,314474553079777626238512054303),(807,16980287669),(808,3350841),(809,886458763938100011655152197670),(810,54709354136824269641654364),(811,8377581055865997510657939975249975),(812,27039163081117694591207198538888223282490434011142),(813,3350845),(814,207275123777724),(815,10920724719606218006533),(816,49187399125022055856724755891525566469),(817,3252549),(819,3252551),(820,1035947774888738918),(821,69823436013043914066395305),(823,136901278089268),(824,99515802632276),(825,136351723798648),(826,2454434031627010693415609823567901),(828,193531093778558),(829,3481929),(830,67),(832,108210298300736562694332463),(833,125908377215123),(834,14610298737421724516418),(835,1139547611097506012),(836,74961924117189355776180264),(837,1878068121400131634),(838,1049450876786745509),(839,13429788193594314162225),(841,4612235524108555092024),(842,140750106255527),(844,309519165997544756919495245870),(845,23623245897),(846,1031445275242733749),(848,4686036005155699875913),(850,255041945254959779763485745174),(852,80273342496875),(853,756685010740740136),(854,1026900988382969956),(855,900800198816596040),(856,139652943814862),(857,954843394345042004),(862,23690420280),(863,1134987379439861884),(865,1143994578694602878),(866,1080944183911415920),(867,963850593599782998),(868,819735405523927094),(870,3416421),(871,3449189),(872,3481957),(874,125908847075529),(875,1153060605445218360),(877,3449191),(878,3481959),(882,1116993321291440248),(886,8376949636931804848533996983992324),(887,1035908187637710950),(888,124825391296333604054179871),(892,1697919189174059056),(893,3481969),(894,810728206269186100),(896,80273342496784),(897,77380587593325485431103688),(898,881506399244252696448139075604),(899,13134568224770857803817),(902,117659959222405),(903,14429905059),(907,126034243243405744561102889),(908,419245489656327940694835022079388746301444),(909,136354944974902),(912,1026920232118288521),(917,69827377725502),(918,1117012568181407864),(926,7969952817076222886035),(927,887309742778802308),(931,8560320682280120287364),(932,1116993323036344440),(938,968384432145875092),(944,141300466098309),(949,4464566959640202780692),(950,37783101282014371540017193),(957,981897982156013608),(962,9187298273666110709814),(967,140200014823574),(968,80273342496798),(975,905320293467472036),(982,1148557008569884834),(984,13134545706772720951337),(987,136902620020790),(988,1157552658925797512),(989,50583374020630),(990,13208364209366475923529),(992,13208364209366677250121),(994,1026940575633997924),(996,1144032512986611838),(998,279808000370424893023302664236),(1000,1153060607592603709),(1001,116560313360519),(1002,9445872508401713119436),(1003,70126110063686956488917124),(1004,520010609877152227081282126804169385082911),(1006,562205623375348596550740564618758320209924),(1008,2089338279360887753966861708214294),(1010,886453927976544622506294968343),(1015,93696437038111870624899103),(1022,940927521757099717952000139300),(1029,544968543952085012),(1036,9298064316948259307644),(1041,120960709206197),(1042,14564163765),(1049,227056332455986),(1054,14295670948),(1055,12281757724),(1057,8486403092793753395252),(1059,119998505561551667107905540),(1061,8855473082259450224692),(1062,141299526451350),(1063,574469467639091002962252726404),(1064,1657386792527716423),(1065,999917878961823879),(1066,633901773527709959895014637781),(1067,132504641413286),(1068,47522050972915565068371924547673440273),(1070,1116972980930379896),(1080,1603338098971279396),(1089,1153061707239112815),(1097,7379517332450462810184),(1104,104465886945415),(1110,115461603062463553644404788),(1116,495510283129988032467124446535633154154516),(1118,210015244214327),(1120,140754200338633),(1122,100063142092854),(1129,1540287703248683081),(1130,119860593524764),(1131,210015244755006),(1132,1720444885032951839),(1133,188022327517206),(1134,114860497212369227316109380),(1135,3383639),(1136,1139543212245295273),(1137,3383607),(1138,3416445),(1139,3121505),(1140,38387896287281850008354886),(1141,68727664902236),(1142,68727664844877),(1143,231981141728482844655400983932343267865469223761395716),(1144,1914089222039158820),(1145,115463853326514027401502742),(1147,188022327238678),(1148,11437260579666835972118),(1149,93694961032856553415680031),(1150,1531274456680013844),(1151,3383679),(1152,572025876313972765),(1153,21103786620225480697445307646606786604),(1154,314467903544966805623409025044),(1155,972894630990479493),(1156,117111478722693),(1157,37783433377478385121067088),(1158,93089501971846011145265193),(1159,8744711522236567945300),(1160,1612349146651205702),(1161,8006697641899207491636),(1162,136903760969800),(1163,119305065365576),(1165,69827377963070),(1166,572025880273469496),(1167,140204712886460),(1168,120960776315061),(1169,1535784103621312585),(1170,9445854480802218115144),(1171,141295700902008),(1172,11437445230550093045801),(1173,140204712886453),(1174,4686036011199792324639),(1175,69827176546396),(1177,37783433120741866386784285),(1178,64987179143083960426365063),(1179,93997782959226897801060393),(1180,1026924081684324520),(1181,36572293687334791633207316),(1182,1153058408301666473),(1183,534852364178171346622323433608),(1184,3416405),(1185,1044945626616668329),(1186,3800443658183540785169),(1187,4169428082003351846985),(1188,11363739315200122454036),(1189,50583374020678),(1190,3514721),(1191,28790456400),(1192,25703448656),(1193,27918041168),(1194,3449173),(1195,14094852773213029195798),(1196,1153054008510218409),(1198,414377900331532308),(1199,8191327264457543041159),(1201,1992383480595044417540),(1202,1153058409979486409),(1203,81919253839900),(1204,105015642783906),(1205,977380083239551028),(1206,954868135906754644),(1207,139102986403949),(1208,972895180478136453),(1209,16711139414),(1210,140754200363221),(1211,900801844728102964),(1212,4686022496006420881488),(1213,819737051435286580),(1214,1116974629257904180),(1216,4685968447312662872102),(1217,1143996227424780340),(1218,1080945831702069300),(1219,262470492037476332793191841836),(1220,109959216545864),(1221,117110606307475),(1222,7933005284632488460420),(1223,140754468700341),(1224,28135088598328521798953154800358904207786746552338),(1225,23624130640),(1226,20737630264),(1227,544965795038658580),(1228,193525321474088),(1229,11363464597822077575188),(1230,3416373),(1231,11437373169657520111635),(1232,119305065381960),(1233,17614096554156082378927494518110494726),(1235,3514709),(1236,1085495064887853192),(1237,127554691555400),(1238,15385147574503235821645),(1239,3449209),(1240,22885113912),(1241,3383655),(1242,1720444885033427047),(1243,210015244476478),(1244,1607841698397339686),(1245,64987179071021967939264551),(1246,4686036006805437022256),(1247,4685981961958627721264),(1248,4685981958110337024048),(1249,567642167764628043597380826343822282006564),(1250,2793593),(1251,92367097372725),(1252,14094852773211485487126),(1253,1860056470931357718),(1254,14429741110),(1255,1085478022457639048),(1256,3121529),(1257,1711436586065297437),(1258,1040442027324833961),(1259,118756382793749),(1260,3514711),(1261,1044961021927170212),(1262,11363568181163262910484),(1263,2271904730338006202848682145497134),(1264,22951944259),(1265,1116962534965837877),(1266,3449161),(1267,2892105),(1269,463918595744276488),(1270,37480832969660160073408558),(1271,414375151082700808),(1272,99515735441436),(1273,125906632220841),(1274,1724947384947671100),(1275,68727664771132),(1276,563017029805277244),(1277,11363464596172743024676),(1278,8449514108801221148808),(1279,940942028867029695485570416676),(1280,11437260579666835972134),(1283,128150822743997068924469279),(1284,89464237146016167670128678),(1285,1711437685778645084),(1286,1531270608053510173),(1287,1711437685778513980),(1288,25569230928),(1289,1116958683990237205),(1290,188022327517254),(1291,193521630543945),(1292,12655038453846748471366),(1294,15237582612070383476765),(1295,3514697),(1296,23623245841),(1297,122610379292876),(1298,93091014622876103306788905),(1300,114860497212360430753120276),(1301,113944653082425120482689044),(1302,792729753027379335),(1303,8412616116498780954676),(1304,140754200109225),(1305,14020088513049064480837),(1306,3547447),(1307,6862977018274482765959),(1308,1477242805084012552),(1309,2150190453584401461496005454520324),(1310,13577312588992682000429),(1311,1116985626119446648),(1312,37783433282889047305846804),(1313,37783433354950489835978772),(1314,114860497212369227316109332),(1315,940942028867029695485570678852),(1316,12618716929997757128759),(1317,1878069769795043388),(1318,62129789829200),(1319,508966137695436848),(1320,1026937825176912004),(1321,12617949317),(1322,16912195600),(1323,13422698577),(1324,136347495669845),(1325,210015244238899),(1326,23623016477),(1327,215426352397754669868924583958),(1328,100061799948342),(1329,117653986000981),(1330,11437233557519181594646),(1331,193518140366869),(1332,14905446626656480772125),(1333,1080933737073991735),(1334,4686035977664687497245),(1336,11363748325148357730324),(1338,574473699433001609407595872390),(1339,1044962118283944007),(1340,414379000178597919),(1341,118757323341833),(1342,9371765743541136334889),(1343,1531292598621872148),(1344,1143983580423577623),(1345,4612068855185597153309),(1346,140204376522806),(1347,14228103261),(1348,69827377405981),(1349,14020088513050473963612),(1350,188024743452742),(1352,954810955395948567),(1353,4686036006805302992944),(1354,544979540276445192),(1355,107599010140683813456879657),(1356,1116985623434682453),(1358,563016478773977105),(1359,118211795378312),(1361,1612349146651058246),(1362,15237506057473788264470),(1363,1121506819946389668),(1364,77380587629359780008001717),(1365,1720444884832100455),(1366,1153058409174204585),(1367,2150128559605231334346751075393563),(1368,4686036006803893559316),(1369,210015244632155),(1370,38387195256937462955900969),(1371,103915996954748),(1372,40047456037987872951519808485401608354),(1373,31133455808773400576704534),(1374,15385147566807594008612),(1375,1116992771199787093),(1377,314470321470415540720478142508),(1378,1860043276791914534),(1379,1540278906819895315),(1380,8854941609122224291895),(1381,31133234447846165530722324),(1382,1612345298024652847),(1384,13208440781556264263750),(1385,1477242805083996168),(1386,14020088513050473963580),(1387,972894630654935133),(1390,89767428043307229095829545),(1391,563016480049487932),(1392,572025880273715260),(1393,31133049917339089525612575),(1394,136347831435357),(1396,544992185599729686),(1397,66526292623382),(1398,1116958684124471319),(1399,7969930299079226622021),(1400,60450977016723968843382839),(1402,262474119257666047147497807878),(1403,3407993),(1404,1153060609002873020),(1405,8855473099851636269140),(1407,900789752851660853),(1408,1603389776487833701),(1409,136905372786904),(1410,118761551593653),(1411,1477288985042165768),(1412,3166850113202627131669033295454382120826470417),(1413,12101424440460393652241),(1414,1080963973643952151),(1415,114854926547896832396795933),(1416,125906229297285),(1417,1612349146651205670),(1418,100609542119447),(1419,13208332683068834127879),(1420,13208332683068834390054),(1423,14094852773211485429791),(1424,127555161366691),(1425,12544348966810663952413),(1426,972894627433619589),(1427,1116992775226073129),(1428,1116992766971650089),(1429,1135007169977704471),(1431,118211795779765),(1432,126037453485803870320500804),(1433,9445872508401712857269),(1434,954832945628569655),(1435,108203546837467422882455593),(1436,15053052129185043718210),(1437,13577312605488041033805),(1438,3657476037802967013552518815928230494878187526),(1439,23623065629),(1440,139102985756733),(1442,37480611392548597034950684),(1443,4464364293807875080200),(1444,136351656370261),(1445,13208332681418425950249),(1446,1153060605445120093),(1447,1080994217999442092),(1448,572007735915692052),(1449,1720444884026318879),(1450,65289669037080275546341511),(1451,77380587624847383616520312),(1452,115463853326510728799461423),(1453,93694961005834405560000519),(1455,1657454962584436816),(1456,13208440776058035019846),(1457,563009332418412573),(1458,11363464596172743024660),(1459,13023973307280238501910),(1460,13134644792563942072388),(1461,118211795779732),(1462,208924121587772),(1463,208915598762076),(1464,990910129817329812),(1465,1711436584052031547),(1466,1711436584052023325),(1467,37480611401557445557133340),(1468,118761551667348),(1469,1116985622159597620),(1470,140204713017532),(1471,307042983687519092713074475052),(1474,118209714831414),(1475,195720251220004),(1476,93693817303195487094300710),(1477,119309293969577),(1478,1612345298024325127),(1479,7969952816526467080339),(1481,4464598511229094789156),(1482,103915996545052),(1483,16980025492),(1484,11953868506667541897220),(1485,1603340847884836932),(1486,14611406631725815054365),(1487,38388006873154205268566033),(1488,16980025508),(1489,1157525168114761782),(1490,2576128490155799620174094440783916),(1491,15089819494550180372486),(1492,25636626539),(1493,141295700902000),(1495,122610379309262),(1496,115465403821325875096985679),(1497,108312969494662),(1498,9445872501801958678696),(1499,4686035992510108082231),(1500,2150158271677700514482395692777516),(1501,119311306784854),(1502,1135026967362052244),(1503,54708505568571483967103049),(1504,1153060609002537133),(1505,277332120402588641210264829996),(1506,1711436584052285500),(1507,981902380337037398),(1508,139654687866934),(1509,1932078327082958862),(1510,13208332683068297371689),(1511,9372067513853228646472),(1512,8412688192242478907524),(1513,16710942774),(1514,136901412503606),(1515,69827377725500),(1516,2941239),(1517,2883805),(1518,193522435727377),(1519,12617949347),(1520,116553870352457),(1521,1135007167897313334),(1522,126037194979185259254030404),(1523,959366236432547868),(1524,8621046651157975999391358970568708),(1525,136903493451923),(1527,508967237207064624),(1528,574473094970082794893887996036),(1529,50583239802900),(1530,115154353777909426801123369),(1531,1855545176266473552),(1532,210015244755054),(1533,23622967369),(1534,13134644785966536564809),(1535,93091900341310668878880788),(1536,1067478469435760772),(1537,277331515718200808123054522372),(1538,93695551301644764265496583),(1539,1612345298024800335),(1541,14462814868921438027822),(1542,1711498158918041660),(1543,8120926288),(1544,991324),(1545,3088737),(1546,8120926264),(1547,14295728309),(1548,136905372795096),(1549,136905372664009),(1550,23622918161),(1552,1153060609002873052),(1553,1589832798251614288),(1554,136903760986196),(1555,77380587593310090389020834),(1556,136900472979496),(1557,4612235519710508580881),(1558,262463237744553761983627837444),(1559,4685981958111142330385),(1560,138549740150824),(1561,136900472651816),(1564,8120770577),(1565,8121098257),(1566,8389599261),(1567,1134999473194598429),(1568,3088464),(1569,9334903782242792947847),(1570,1810553),(1571,8120868893),(1572,92367097602088),(1573,83019302625362),(1574,463918595744276502),(1575,8121098313),(1576,819754093932625941),(1577,1143983580289343509),(1578,972894627567829125),(1579,1720444884228038718),(1580,1540278907021221919),(1581,66526628093969),(1582,9445872513348709818536),(1583,8412679160296561352741),(1584,563000536795152406),(1585,16710549532),(1586,792726454156722215),(1587,563009333223882812),(1588,138551887888465),(1589,1026920232118288516),(1591,1116985074148515880),(1592,1540287703248609302),(1593,69827176398910),(1594,55313042283380487756636233),(1595,8389599317),(1596,1697926886695247951),(1597,307042983687519092713074475045),(1598,1121515615501860904),(1599,4058747620859629322262),(1600,1031445275444158665),(1601,69520245214845237038596230),(1602,12544240884268099248148),(1603,1603340847884836900),(1604,50583642497046),(1605,4685981958111746310182),(1606,120960776315013),(1607,93091900048575593386844180),(1608,8707908163810620702888),(1609,9445818463007429755049),(1610,139652943691981),(1611,118209647952019),(1612,1044931881915957383),(1613,12580949705037439189012),(1614,125906229469331),(1615,9445881516150320775343),(1617,572019281995948105),(1618,27649843256),(1619,15503483006),(1621,414378999977271327),(1622,206716306645033),(1623,8892303535410215682217),(1624,4464598510129381933112),(1625,1080956828496298056),(1627,1153061706366836926),(1628,93090424327065744601137181),(1629,206716306645045),(1630,981901280825409620),(1632,121504155492405),(1633,262460819745340580137078677510),(1634,27918278712),(1635,9335047913926496157736),(1637,1031443076219478164),(1638,13134568224772871069737),(1639,1135039063399170237),(1640,69826370994238),(1641,15503179806),(1643,972888031773245588),(1644,16712081609),(1645,206716306628649),(1646,9445818463007429746864),(1647,93091014604860055328464916),(1648,65289927291497307614773383),(1649,69827377856597),(1650,14094897927407943737423),(1651,8458391268880481478675774390476820),(1652,69827377872981),(1653,20771682440423528494610438377968091180),(1655,1711437685778194461),(1656,14020088513049064284205),(1657,7221340034573927937930283477925892),(1658,126035128795205474451865645),(1659,113944468601473584639393799),(1660,1040457422299799716),(1661,3800484190580187119638),(1662,9335169515514951745656),(1663,103374594950220451957587975),(1664,262463237855265752723526688774),(1665,66528037380152),(1666,3456759799952352037430425803351889702669139972),(1667,14967029965),(1668,9335047913926496256052),(1669,120960574890117),(1670,36573400627088853301493780),(1671,188022595969046),(1672,4464607518428148203558),(1673,572025880273453085),(1674,188022327271443),(1675,93696436745360302525505577),(1677,2150165702038093076343659325390877),(1678,172883549119423825795411470413559283130388),(1679,1031442526463664276),(1681,63473212966837899439544735333379162156),(1682,139103590326441),(1683,66526158389277),(1684,93091014622876103441031209),(1685,1153060607593136290),(1686,74961518356394067528548472),(1687,1026937826519195816),(1688,1720444884832018511),(1689,13909417022818296979494),(1690,1603336999258267693),(1692,1035946123473518759),(1694,23623344213),(1695,1711437685778645052),(1696,8560262138234951729321),(1697,1643872141999194156),(1698,13134536697925339521029),(1699,17613609726801645310645872814238875652),(1703,17614339905927684190041041413173665798),(1705,1612356293946564646),(1706,14094924830807268581414),(1707,15237474523479364001833),(1708,419241834482193342702911303181565975363590),(1710,119989097627488584571437060),(1712,12987660881903256174768),(1713,631421964070768088988831522869),(1715,8855396504023824629872),(1717,77380144857966263838302384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c3e782b918ad 0x4bc3b187bf19f2 0xac413e8d030c42 0x2ec45d487150bc6) (w 0x23fc389894d08c2 0x10e2b7870911be 0x1c4c4a68a210e75 0x10e02187a10ade)) (q (w 0x10c40d84ed0ae5 0x212a021c2a50b72 0xf0c10882070aca 0x271c593881b0e86) (w 0xa942dc85690086 0x10e00284510172 0x9f655585490615 0xf12276c0430dad))) (q (q (w 0x28d41058d1d0476 0x237c4f087150bc6 0x15cc38488ff1752 0xf1636a874a8417) (w 0x11f22dcc64f1035 0x212c299849d09b2 0x84435d82070df6 0xc0c3a18a210786)) (q (w 0x305c2dc8c4f101a 0x1427689c704f2 0x1602180b908a2 0x1eba021c1670449) (w 0x57c11240b997be 0xc2c1fb895688a3 0x26cc46f850516c2 0x170c042430b91fe)))) (q (q (q (w 0x13942f54085800a 0x19d417680ab0162 0x1b3438a85e31172 0x1b9c34289b30e16) (w 0x23fc2308bb10c5e 0x2cfc1bb870911be 0xbb62b78713129a 0x34642380d109c9)) (q (w 0x1c5c272c0b11731 0x110a276c6cd1172 0x170c00244438c5a 0x1c2c17684ec8bd7) (w 0x19f42b987150bc6 0x198c2dc88b9022e 0x2ec431786850dce 0x162445b88a31756))) (q (q (w 0x1b3438a85e30052 0x1c2447f88df0e16 0x19f42b98713129a 0x139412242ed8852) (w 0x1d0a272c13b0e2e 0x339a276c2d5182e 0x13b42728289022e 0x1d745d486850cc6)) (q (w 0x1c542f1870b0052 0x19f42b9870911fe 0xf0c3a885b70846 0x141768d030762) (w 0x11742148377010a 0x15cc389894d08c2 0x356438b42ed8bd6 0x20fa272c13b144a))))) (q (q (q (q (w 0x162410587690616 0x1e0c2b987090052 0x259c4f8420b8b6e 0x16243be820b0ece) (w 0xbcc569420b8052 0x82c00244ed80d6 0x1617685eb010a 0x1dd2042c5b70f05)) (q (w 0xdb2002c2ed000a 0x33fa105c9e11a2a 0x28d42ea820b11ee 0x237c68a89e10e2a) (w 0x82c3ee42ed8e12 0x13b421c842906be 0x237c4f08a170732 0x24421b6c8ff1752))) (q (q (w 0x3392310c5070642 0x253438488ff11be 0x2ea4461462d8e26 0x169c0f985148ceb) (w 0xcdc36a88728a2b 0x2534230845d0846 0x2bd236bc5730e26 0x1b8e1fc83fb0096)) (q (w 0x1b5c68183c30789 0x253422e84610846 0x230a1e2c5730e26 0x17ac1e246d78b6e) (w 0x4cc2414005800a 0x14cc0cc82e909b2 0xf16108806d1616 0x41e15880d1020d)))) (q (q (q (w 0xffa373c5c30ffd 0x234c18d854d0fca 0x1bfe16388d28def 0x16e238fc64f1029) (w 0x17ac00289c70a72 0x133c19240058c9e 0x5ac2a683d50f7a 0x26cc46f8ac511a6)) (q (w 0x170c04988b4864b 0x150c28e8d2a8a73 0x170c2528ca70bd7 0x14e440a47a98446) (w 0xeb421183250f52 0x118422e83770756 0x1c4c4a68709000a 0x15cc048867d0a4e))) (q (q (w 0x237c32b4325800a 0x108c2f5465791fe 0x170c230845d0756 0x1e6c2528b210bd7) (w 0x1c24192818f0cae 0x88c2b98713129a 0x170c0494325800a 0x172c16280d68127)) (q (w 0x24e00285c30126 0x3e2e1800f010d 0x17aa043c0930a71 0x21e04384a5194e) (w 0x24e0028223001e 0x12f442b81ff0a85 0x88c2e18d2b0f26 0x4c442b87be81af)))))) (q (q (q (q (q (w 0x265c533823c858b 0x1ec25e81ab0266 0x1e2c3c9875f044e 0x88c1928093031e) (w 0x1c4c4a687150bc6 0x24e00280910ae6 0x232a192cd631195 0x206a29ccd030aba)) (q (w 0x2446818539064a 0xe2c2fd4325800a 0x166c48f87d50512 0x10a44c881f88a73) (w 0x19d43c188b50f4e 0x1c542f185391152 0x1c2446f8d1511fe 0x24c22e842306ee))) (q (q (w 0x89c2b98713129a 0x1f6c1e187008b97 0x17ae00d8011002e 0x1e0c1c8842915e9) (w 0x14e424381f90cea 0x89c67f85cb19a6 0x23fc46f8715146a 0x117421183770e12)) (q (w 0x1c4c4a68461064a 0x118429180930ae6 0x24c2b98713129a 0x2ce2192c0050122) (w 0x148e230845d0852 0x2084113810505da 0x2eac36b80851152 0x19f42c483250b6e)))) (q (q (q (w 0x1c4c4a687150bc6 0x21600280910ae6 0xc9647f88df0bd1 0x148c17681050f31) (w 0x253438a85e30cfa 0x23fc5d482270e26 0x15cc3848253064a 0x24c042818f0ebe)) (q (w 0x63c00280910f16 0x2c40a04085810a 0x1411180868127 0x1e342b2879a810f) (w 0x20b42b2889c8283 0x24c068814085db 0x2e7430986f705da 0x26cc46f867d0316))) (q (q (w 0xefc39c88ff1752 0x2c4679409388c2 0x50609f8245047a 0xbb643584bd05e9) (w 0x261c3318a690281 0x50659f86850c5e 0x1da417ac17510ad 0xac417681410ede)) (q (w 0xb1469580d703c6 0xddc1d584230126 0xa4316846108ba 0x1b3438a85e30cfa) (w 0x170c389894d0e16 0x15cc38488ff1752 0x15cc389894d010e 0x21e00280850122))))) (q (q (q (q (w 0x108c40682f51a55 0x1ebc3a1845d183a 0x25342e18087100e 0x1404885730e26) (w 0x15844654087810a 0x15843ae4093906a 0x24e04983c30e8a 0x340c19b40d788c2)) (q (w 0xc9615c85ac85db 0xac445781410a22 0x228c41a87a10aca 0x5061bb88ff1752) (w 0x1d442b2830b0ea5 0x25343848a210e8a 0x5043be43378e26 0x18b423082ed066e))) (q (q (w 0x178c384867d0052 0x253438586cd0e2a 0x21c06b85730e26 0x15cc389894d010a) (w 0xbb60628d668283 0x201c18585650e3d 0x35c0a085b91026 0x140488085010e)) (q (w 0x15cc389894d0e12 0x21e2f6880a810b 0xf543098d310d09 0x237c46986f70a92) (w 0x35e47f8ba91366 0x24820a0c4bd0355 0xc2e439881b0822 0x14e61f9873f01f1)))) (q (q (q (w 0x13cc2dcc5c31925 0x11841d585cb8962 0xefc3ab8713129a 0x2140028d0308c2) (w 0x17a62b98713129a 0xd722f6c0c10e95 0xc0c208807b096e 0x17ec2e585ec8bf7)) (q (w 0x1423085cb8756 0x2142b98713129a 0x3c40d40858bd2 0x1c2447f8b1f0122) (w 0x21413880050ad6 0x17a6048878a801f 0x313c38488df001e 0x21400282710ad6))) (q (q (w 0x1d7406b84f48bdb 0x62c3a285610aca 0xddc1df833b0cfa 0x1c24389894d08c2) (w 0x35e2f680050ad6 0x1bfa27ac0910ecd 0x1d0a2f6c8df11fe 0x1400783c30122)) (q (w 0x11842f4808504e2 0x1c2438988df129a 0x3e0428271000a 0x15aa2f4c0911019) (w 0x5d455c400f801e 0x34ac0db82231716 0x57410c462d8b86 0x18b4413807b1a16))))))) (q (q (q (q (q (q (w 0xb142e18d2b036e 0xb3c16181e08433 0x14e405f86c51142 0x21cc65984111a16) (w 0xcdc04941e1906a 0x1410c85eb03c2 0x1184118800f01ae 0x1c4c4a6845d0846)) (q (w 0x148c27a40938ad6 0x24410c88170616 0x253422e84230cfa 0x194406b856b0e26) (w 0x214002818b04ee 0x6cc2fc400f801e 0x4ac1ac82a1073a 0x3c2fd8303096e))) (q (q (w 0x142f4841100f6 0x11842e5809301ae 0x142b58713129a 0x104466b400581ae) (w 0x2160698d5c801f 0x24e26787c11155 0x35e26684cf0359 0x2c6431381ef1815)) (q (w 0xbf2049c0930f82 0x6b61a48343004e 0xa82043c227010d 0x23fc13e41e1896e) (w 0x54c2e189588433 0x8643844153854a 0xc0c19983588433 0x544208807b0d06)))) (q (q (q (w 0x620a8ccf9025e 0xd641ce83390366 0x104403d85fb0256 0xdcc23e41b38606) (w 0x16e429e87030742 0x9f627982230b86 0x2054409851b1019 0x15b2150c7e9100e)) (q (w 0x1541a942cf9a66 0x14dc3d7405586ba 0xcce24681f88617 0xa1a10cc2190ad5) (w 0x26405d4287857e 0x22c40f2881c866f 0x25d443a4339914a 0xce619c8800891b))) (q (q (w 0x1419c85c112e9 0x28940f38d008673 0x1944948a0919be 0x1dfc51a861f0bc6) (w 0x59c11386e1049e 0x2004458881d0a36 0x12344ba8005114a 0x231a27ac67d000a)) (q (w 0x249c43a88b11946 0x148e2e085c30b12 0x148c19c84cd09e9 0x34045124339800a) (w 0xc41d144f599be 0x19ca1d1c0050ac2 0x20dc1d188c71946 0xe8e4ba88b1103a))))) (q (q (q (q (w 0x14291848d0672 0x94c4ba8b268673 0x123419c83a304f2 0x11a19cc0050a46) (w 0x131426385bf0aaa 0x281c3c543a38672 0xa8441081670dba 0xe8c40a87e91086)) (q (w 0xce4263855b0aaa 0x2f542d280468543 0xa842df855b100e 0x11e19c84c7098a) (w 0x11a150c5d10c65 0xc422540478c9e 0x11c002881d0aba 0x287408340318c9e))) (q (q (w 0xe644f286fb09da 0x1ae435d88df11fe 0x216c3d184610d6a 0x233c00283bd1176) (w 0x2294023877f0aba 0x21d401888c71002 0xc744b14031800a 0x18c44a581010206)) (q (w 0x40e1ea85810852 0x216c08181070f45 0xe6447f88df1176 0x279437d84ed0fba) (w 0x1ad435c86bb0d9a 0x94c45d885b0d6e 0xdb2081c3bd08c2 0x18f433d86d1129a)))) (q (q (q (w 0xf9a083c6350c76 0x337c3608a351a2e 0x89c083869b144a 0x1dfc0818837164e) (w 0x207446388bb10b6 0x193c4938005114a 0x1443a88010b12 0xc601885c30062)) (q (w 0xc2081c9b70fb1 0x227a018c0470aae 0x159c4484047999a 0xef406b41079062) (w 0x1e462a431d916e 0xdb64e8856c8673 0x3442064c0c91621 0xf821d1c4d1099e))) (q (q (w 0x5846a343e793ba 0x47421780ba8897 0x47633e85cd0d0a 0xfe213fc0ff04fd) (w 0x2c8a246cc070a9a 0x168a262c0b51936 0x2042263c4f7054e 0x1aca276c80f0052)) (q (w 0x1f1c27bc0050052 0x148e00d8011002e 0x32f229cc3a50a81 0x2522d1cbc70052) (w 0x63439845b98752 0x26d42828a930e5e 0x24320c6c4db08ca 0xa441445bf8526)))))) (q (q (q (q (q (w 0xf041e245cb9056 0xf161dc8b3a8783 0x1a622e8c4bb1831 0x10ec5ba85910afa) (w 0x239467787708bd3 0x2bec5fc872f0bd7 0x164421186d48bf3 0x13ec4f984c08c5b)) (q (w 0x13060d181a70446 0x13b227dc5630f8d 0x1d1a318c811000a 0x88c5904633895a) (w 0x321c0e781908ca3 0x1b3438a861f026e 0x141437746578e16 0x6e416289d50fb6))) (q (q (w 0x71400b80110036 0xc0427f46b98676 0x2f6428d44ff88fe 0xef431b46d79252) (w 0x13cc25c46f78636 0x1c7e00187c28dff 0x120a39fc12f1079 0xf823a3c12f09e6)) (q (w 0x276a3a5c0af07a6 0x7a3d4c12f095e 0xa5400f47b3991e 0x6c05487b28f6b) (w 0x12023d9c0170022 0x230425985c509fe 0x24dc18d87cb0f7e 0x4bc0dc826714be)))) (q (q (q (w 0x59c1e78029044e 0xcec25f89aa89ff 0x1aac0d884fe8f83 0x13fe00b80110036) (w 0x1f0435785dd003d 0x36401487e309fe 0x13fe00b80110036 0x13fc2eec5590d8d)) (q (w 0x5c00d80110f0e 0x276439b8b1e89ff 0x15643248a350f8e 0x4400d86ab1252) (w 0x15543f382b7002e 0x1f8c54487628fb3 0x1f762aa87e70b82 0x1ab43ed8a1907fd))) (q (q (w 0x12d425d80d90636 0x1f742ac89750f8e 0x1f9c3ec87c10d5e 0x6c27f86b30aaa) (w 0x13fe3c380170022 0x2a9418d800f0f7d 0x59c19987b30f56 0x36400282670fc6)) (q (w 0x89c12987c701d6 0x1c542f18a350e12 0x6c00886b30ae2 0x1c02075c271002e) (w 0x4400d8333983a 0x157c07547b3802e 0x1efc35c8b5281d7 0xadc49487ab0f66))))) (q (q (q (q (w 0x1c5451a80eb0fce 0x1c4c4a6870911fe 0x21743c382710ae2 0x5c00d801109fe) (w 0x1ae62af86c281d7 0xc3638787056e 0x4427f885d01d6 0x1d523d9c0170036)) (q (w 0x9943d580cd0196 0x1c5451a87b31252 0x9c411382310ae2 0x3ac00186c707b6) (w 0x6c00884ff10ba 0x253419940cb802e 0x1abc075c5710e26 0x13fc42e82710196))) (q (q (w 0x32e00b801b0022 0x44199c55b0d91 0x1e7a27fc01b002e 0x63454987ab040a) (w 0x1e7e098812f09b6 0x2c5c1be87b509c9 0x1b344d987b108de 0x1c5438587090bc6)) (q (w 0x1aac4e3813b0ada 0x6c00884f70fc6 0x1f6a3d9c465002e 0x1f8c3d982c50f3e) (w 0x1f1c001833b09ee 0x13fc42e86c90e1e 0x1f9c00b801b0022 0xb4c241479f8c2a)))) (q (q (q (w 0x1f2c3d483030daa 0x13dc09781b90f3e 0x1c3c3e380030d66 0x4427f885d0d92) (w 0x235a169c0170036 0x334574479f8556 0x1c2447f879f04da 0x1f8c16986af0ad6)) (q (w 0x1f1c27f885d09ee 0x1b2430a87e70e1e 0x5c008801b0196 0xa2456f40cb8262) (w 0x2b7c1f042d387c2 0x2e405482d289ff 0x25043d7812f049a 0x1f8c219856b0e16))) (q (q (w 0x32c3d7883d0f86 0x23f42ee42d3825e 0x6c587872312aa 0x10fc0df80170022) (w 0x17763e180a90fc6 0x1f1c56580d90f0d 0x177436186150ab2 0x2e400b80110036)) (q (w 0x20f43e18763087e 0x1f7c12680a90fc6 0x32c3d7830b05a6 0x23fc5fc45dd825e) (w 0x1414587871d0c2b 0x33642aa87db0fce 0x1d8c05c85dd0f7e 0xc2c3f182d30fbe)))))))) (q (q (q (q (q (q (q (w 0x32c3d7883d0f86 0x1b1a05cc1bf025e 0x1bba065c4f70e1e 0x155c3e741bf8172) (w 0x313c42e42d38172 0x5c008801b05a6 0x84e15082128617 0x5c008801b037d)) (q (w 0x177613888f88543 0x1d8a3c3cc0f10b9 0x158c0df4763852a 0x6c00884f70d8e) (w 0x6c008885d002e 0x13ec3e741bf802e 0x1c7c27d479f8172 0x1bf238fc12f19f2))) (q (q (w 0x4bc14482510ec6 0x6c05481bf0fc6 0x1db23b1c0170022 0x10cc32a47b3938e) (w 0x1ecc3d7883d0f86 0x1aac38f86ad0ec6 0x6e405c87cf13aa 0xc2c3df81c5025e)) (q (w 0x5c00d801110ba 0x195605481bf0fc6 0x1c2c4a088e51489 0x1c7c3e747638ade) (w 0xc2c3df87cb0172 0x5c00d801110ba 0x271c0d08cc48e3f 0x1b1c13989cc8f67)))) (q (q (q (w 0x1f0c21980030ec6 0x1aac3d987af107a 0x6e405c87cf13aa 0x4bc00b80110036) (w 0x195438f84db038a 0x6c42e81bf0fc6 0xc2c3df80170022 0x6fe2a388f08373)) (q (w 0x89c31a8be90c75 0x6e616981b8838b 0x1e42185c2b70c71 0x19562b386c9056e) (w 0x28d436e87371aa9 0x158c377471f8c8e 0x195632a8c570ec7 0x26bc2ac856b10b9))) (q (q (w 0x315a32ac6550e62 0x15b438487b391fe 0x1f062b386c88f7f 0x195435c47cb84e2) (w 0x1ae61e683528cab 0x7c14a8a710c59 0x18b63598ccb0152 0x68455e80a915ad)) (q (w 0x18b435684db0276 0x1c2c35985e311ca 0xb942b680030e2a 0xd8c1b48655178e) (w 0x10b2316c1b906de 0x6fc34b442d8966 0x23520dfc3e11486 0x136c09d81bf016a))))) (q (q (q (q (w 0x1afc21684330d5a 0x149c35985a3079e 0xda432a8bc705ca 0x6fe0dc836f06c6) (w 0xd8c1b785890899 0x6fc0dc82e507d6 0x9bc19947cf882a 0x337c11383328fb3)) (q (w 0x2cdc36447d98fb2 0x155c2ad86c30dde 0x1f6431a89b30aaa 0x1f1425983dc8fb3) (w 0x2a43e786bf0fb2 0xb9420a81bf07de 0xd8c1b4818b0462 0x18b20dfc1b906de))) (q (q (w 0x13dc35f82750822 0x6fc42e80030d66 0xd8c1b48655178e 0xdbc0fd81b906de) (w 0x6fe0dc836306d2 0xda41b7841103f5 0xfac316c1b906c6 0x11323e2c1b905ca)) (q (w 0x1ae425f885d09ee 0x2f1c17382e50a4e 0xda41b781fb0caa 0x6fc35581b906c6) (w 0x2a6235cc62d0f8a 0x19543598bc70d52 0x6e41b4836306de 0x6fc35581fb082a)))) (q (q (q (w 0xda41b1836f0d72 0xc5e347c58372 0xd8c1b4836f0caa 0x1ae635c86b30372) (w 0x1ae439684bf1a81 0xb940df86ab0f8a 0xda41b781fb05ce 0xfc20dfc1b906c6)) (q (w 0x1ae6211843b17ce 0x1aa400484110d65 0x7ec32a8bc7037e 0x6e41b1836906de) (w 0x1aa400486b3160a 0xdbc32a8bc705ca 0x1bf40dc836306d2 0x18b458247c5837e))) (q (q (w 0x1acc0df86fd05ca 0xda432a8bc70006 0x18b60dc836f06c6 0xdbc31685550e59) (w 0x1f3e0dc836306d2 0x26cc59b85570ddd 0x1b0c2bd8a8b0e3a 0x1ab43e286ab0f9e)) (q (w 0x1624316872d085a 0xd8c1b4836f03f6 0xccc29381b905ca 0xda41b7862d0e5a) (w 0xfaa199c1b906c6 0x10cc359442d881e 0xdbc0fd82e5085a 0x108c0dc836306d2)))))) (q (q (q (q (q (w 0x1ae4359442d8666 0xccc216885d0006 0xdbc32a8bc705ca 0x1bf40dc836306d2) (w 0x103c5824333837e 0x1afc27b85a30e5a 0x19545e382e50666 0xd8c1b4836f03f6)) (q (w 0x6fe0df86fd0372 0x21740fdc0030d65 0x328c2aa86c28667 0x19545e385570dde) (w 0x6e41b7836306d2 0x10644c3440f837e 0x1104217828f052e 0x10b61ea83f88833))) (q (q (w 0x6fc1de840f0f0d 0x6fc21d88d4837f 0x19545e384f70d7e 0x6e41b7836306d2) (w 0xfba0dfc40f10ba 0x106456a440f818a 0x136c2bd8a0b18f2 0x1c2447f870b11ca)) (q (w 0x1b1a20cc7110df6 0xfba072c0e101ca 0x2902217cb790d1a 0x1784121854b0aa2) (w 0x20ec11385ee8883 0x23943208a248bc3 0x23943fe462d933a 0xa542624641933a)))) (q (q (q (w 0x131601483cf11a2 0x250436681c307bd 0x305c16a82dc8387 0x1a3606685de8cab) (w 0x208444580910ca9 0x1ae618a862e8d57 0x1bf61da843708c5 0x6dc0ec81df0251)) (q (w 0x76635588ce8253 0x1aae01e847902b5 0x16723c3c16714c9 0x56c0ab847703ba) (w 0x25d435583ef018a 0x972355c4130b82 0x89c0b3831b1502 0x25d44b9883b179e))) (q (q (w 0x22d423488050ab6 0x159c44d47c58aae 0x59c16f883b0f9f 0x13843e6848f0922) (w 0x164c5ba85470afa 0x1b642f187290b22 0x10ec14a8641048a 0x3140ab87830392)) (q (w 0x4cc43188c30152 0x6520e4c8050462 0x59c346861f14f6 0x156c1a1883b0cfe) (w 0x21e4174831b077a 0x22d40998ccb07de 0x104c2ac889b0aae 0x171446581c9100a))))) (q (q (q (q (w 0x23442ab88b50f8a 0x29f20e4c2310d56 0x20140ad81c90ab6 0xf41f741c98462) (w 0x72620981c9018a 0x97216fc3850799 0x233a12ec1670636 0xa543c141c98392)) (q (w 0x10ba247c0a90486 0x19fe20984bf01da 0x57437b868310f1 0x1643618189036e) (w 0x15644b9870d0f72 0x22d4066867f12ea 0x166465855b0aae 0x123c21d894f0c79))) (q (q (w 0x19fe4678975124e 0x249c24784db038d 0x6ec0ee82c905b2 0x67c454815d036e) (w 0x1d741e1867f096a 0x16407c8783018a 0x4cc2ad883b044e 0x104c2ab88b50462)) (q (w 0x16646588cf0392 0x12ec0cfc5c512e9 0x1660e488cf00b2 0x25cc1df80d91899) (w 0x156c3ae88791076 0x22d43d3805900f6 0x16646781c90aae 0x7620e3c3ad0c6d)))) (q (q (q (w 0x15bc02cc88b00b2 0x7662b3883a8393 0x4cc4c181dd9292 0x222c68f80a900b2) (w 0x77605481dc8593 0x72438a85e30591 0x123e13881d88593 0xb244458d1f1306)) (q (w 0x12c413e42c980b2 0x267438581c884fb 0x159c41d82711292 0x16409980a91306) (w 0x1844f788788393 0x3e443c875d077e 0x1f241f6842305d2 0x72420483ef007a))) (q (q (w 0x10120e4c88b0592 0x56a164c3a5074e 0x56e44581c914a2 0x56c01c803d16d5) (w 0x1d545e840399116 0x102401e87c9007a 0x72401c898302b7 0x11942f043a59116)) (q (w 0x22a409988b50ace 0xe40ad80a905d2 0x158c1d2888b0392 0x16424783a48073) (w 0x11942f740398072 0x178c0ee898282b7 0x4cc1f7856d0e2a 0x102444580590072))))))) (q (q (q (q (q (q (w 0x2cbc41041c99116 0x30f43c141dd84e2 0x762247c8d1074b 0x222c01c81c903ba) (w 0xa34225403980b2 0xa5c27185928393 0x222c002848e83bb 0xe601c889b00b2)) (q (w 0x2f1202cc1eb04c9 0xbf208ec685023a 0x4ec0ad41eb86ea 0xbf6182840e82b7) (w 0x11943d881671371 0x103c17981c4881f 0x118a179c227144a 0xdac226448f8d7a))) (q (q (w 0x259c1f644b586c2 0x17861ed84230876 0x182233fcb6708bd 0x15642764609826e) (w 0x2e92346c81f07b6 0xf143998ab30c12 0x1b7415a82af071e 0x322c68486cb0dea)) (q (w 0x1f540218465166e 0x212c17f81671026 0x259440384b31036 0x20242e0855b0af2) (w 0x244c2aa8821102e 0x205440f87e90ad2 0x2034346880f0aae 0x207c2e082848c13)))) (q (q (q (w 0x20343468609101e 0x17c62f8881a8c13 0x205465182571035 0x155441086090aae) (w 0x1a3640f83f509da 0xc42ab84570be1 0xcec2aa88210d1a 0x207c1fa84ed0c12)) (q (w 0x115c2ac881088af 0x28d436d865288af 0x17c62ad880689db 0x22b2206c40d1021) (w 0x182622c86b511fe 0x194e22d89e71615 0x1d0c21d83c30c11 0x182622b857b0ece))) (q (q (w 0x1a364068cd91036 0x2fca355c5c512c9 0x205236dc433079e 0xcbe189832f16c2) (w 0x20723dcc43313f1 0x13b439847c58aaa 0x1a32276c5a90e6e 0x115c2ac88110d42)) (q (w 0x16a63e28821103a 0x2ff4469820b01f9 0x1b7c36589d9027a 0x204428d8ac519f6) (w 0x12b440984650ab2 0x171460d8579101a 0x59c2d4884b0a1e 0x115c40b8809090e))))) (q (q (q (q (w 0x3f63e28821103a 0x4f63e286091041 0x17c440e80fd0cdd 0x4f440e40fd903a) (w 0x4f42e8881a827b 0x3f640e80fd0fd2 0x103209ec81d0826 0x1f144108457176e)) (q (w 0x4f4407881d01fa 0x3f44b5881d0be2 0x4f6106853281fb 0x82e10d849515f1) (w 0x303a106c5c30e05 0xe14226440d8756 0x3f4211840c8b53 0x13fe4e284fe8be3))) (q (q (w 0xb3a304c3c308bd 0x31ea167cb2702ce 0xba423684710a52 0xddc1c9842307d6) (w 0x2024204846108ba 0x19be40f86311026 0x2dfc27885131a85 0x49e1bd81268a27)) (q (w 0x19aa17cc3bd05f1 0xbe4517832f0816 0x72c3f485330756 0x188c4c38665026e) (w 0x11b4174802f024e 0x1434285884b0aea 0x205c40485270206 0x16042a385ad117a)))) (q (q (q (w 0x207c31882b70b56 0x1c244d9870b0d9a 0x1c4437d8713129a 0x236422b881d0ad6) (w 0x28469942f988d2 0x32bc3f48b27059e 0xeac1c986270dd6 0x207412988171012)) (q (w 0x16b420584611036 0x18c415b85ab0b02 0x15ac389894d103e 0x28bc46c8457103a) (w 0x28617482f908d2 0x16042a3866f0b59 0x115c40e82b70b56 0x253438586cd11b2))) (q (q (w 0x284407432f8e26 0x115c40e856b065e 0x144a050c46911b2 0x284236847103a6) (w 0x16b445e88171012 0xadc2d585810a8e 0x20742b5870b0d9a 0x28617c88d908ae)) (q (w 0x11b41bc838108b1 0x16ac2a380a1024e 0x253438586cd056e 0x115c40e856b0e26) (w 0x2e3460240a191b2 0x82e2e1820a824f 0x17c42cd42f98f5e 0x12bc17c85c30a8a)))))) (q (q (q (q (q (w 0xb542cd42f989e6 0x1354607432f8b42 0x101c40787430786 0x162422b881d0c62) (w 0x207462282f91036 0x1e2a17cc58908ae 0x15ac38488ff0142 0x157c41082f91026)) (q (w 0x162422b881d0c62 0x2842b388068143 0x162422b881d0c62 0xbe61b08c948143) (w 0x189c37585150b55 0x169c1ca8342880f 0xeb422c4457875a 0x28461c880c88db))) (q (q (w 0x30f440f40a181fa 0x1d9c07e87430142 0x3f615b8cd08143 0x123a26ac0c51649) (w 0x31141f64513877e 0x15d65dd83ec8a2b 0x24a246c3910919 0x15343f24093890e)) (q (w 0x26cc46f83ff07f2 0x6e437f87da8be3 0x18c63f18623825e 0x1f6a335c1bf0d89) (w 0xa43fa41b98372 0x2d42fb466f8fe6 0xa444b45f79506 0x3141b4468d910e)))) (q (q (q (w 0x104419c46c5817e 0x19ac25183588673 0xa62251c2e705ca 0x2e42fa429984f6) (w 0x1d0e16085a50dff 0x117423084271771 0x7cc5fc476786ee 0x1d1c0dc478b91ae)) (q (w 0x1ea63d481b88e8f 0x6e2162c2c50371 0x3a407246518ca2 0x127e311849e81cb) (w 0x154a0f2c26f03c9 0x14dc0a94553888a 0x54625b815082a7 0x34aa29bc5c315f1))) (q (q (w 0x9bc68b46238b86 0x7a634e81e88f5f 0xa622fbc2950bed 0x133c5e14299899a) (w 0x114e2e184528d3b 0x6ca3e2c0171885 0x9bc179415182a2 0x71e18a81c68367)) (q (w 0x3420e1c2ef0385 0x9bc0fa40d193c2 0xbce1378d0483eb 0x40a18ac99d09c9) (w 0x26c41ef4103970e 0x4e009866a89cb 0x25e41980970d15 0xa4c69f81d313f5))))) (q (q (q (q (w 0x1c2c47287150bc6 0x1f2621986928d17 0x22d440287b11151 0x1f66014887c8f9b) (w 0x2a2a0e5c1cb08dd 0x2e240c847db8af6 0x14a41c9869c8fbb 0x2fe422c8ac303e6)) (q (w 0x2a743a745299236 0x1d5c258803a8d3b 0x2efc54e83bd0ea2 0x316c39c403b981e) (w 0xaec389403b8076 0x1f96623876e8fc7 0x256201dc0c70076 0x9423f4c5bd0e86))) (q (q (w 0x8c2f747fd8186 0x27ec0ca81c5004e 0x1194113816715ba 0x1443f40278276) (w 0x159c41748078052 0x9c4345856e9013 0x200c00287f28d17 0x203e00188cc901b)) (q (w 0x1ba17bc2f70389 0x20460ca81910422 0x203a409c2531655 0x1e0240ac8b30aae) (w 0x20443474817886a 0x18a409b846f0322 0x1b742e98269159a 0x1a8c117822d146a)))) (q (q (q (w 0x177c46d82e30d4e 0x18640b3885f117e 0x35141e7869106e2 0x205423288030d96) (w 0x64603c8818826f 0xb8c09b822f05d5 0x59c1e7885f1026 0x119440186cb1a8a)) (q (w 0x2aea09bc815114e 0x161206dc32301b6 0x36c12981371656 0x200c0b388a708ca) (w 0x236a06dc3cf102a 0x23440518c8b04b2 0x21dc66c85551192 0x229c06d88170a4a))) (q (q (w 0x203c401881502ce 0xadc2aa88d08147 0xf3c43b86a50f4a 0x2054409880f1006) (w 0x249c6aa88c881b7 0x36c2b488c119b2 0x28c407880302ce 0x276439a86a30dba)) (q (w 0x28e40a881311b6 0x28c06dc55b1071 0xf0c3ad40a3901e 0x22fc2dd80a2826f) (w 0x28c04888888147 0x22cc28e88c8845b 0x2cac13985df1a06 0x9b443b82031072))))))))) (q (q (q (q (q (q (q (q (w 0x13e0298073009e 0x13c35f868300f9 0x32455b82d10596 0x28c44487210496) (w 0x123a027c0f91006 0x15c10140c984e6 0x80424c8183092e 0x20e41398d031192)) (q (w 0xb2c4f588b30aca 0x92c6358ab705a2 0x31a407b83f50d7e 0x21dc401875b00da) (w 0x28c444804f0822 0x664068812080af 0x1c24156861f11be 0x9cc656809b0e2a))) (q (q (w 0x4cc2b288391656 0x8403687a5117e 0x21dc401875b049a 0x2224116804f0822) (w 0x1514464409b8146 0x9cc23c847b1a06 0x107441c83cb07e2 0xb442b2836b06ca)) (q (w 0x31ac141810d05aa 0x15c053898b049a 0x1b44f588b30136 0x21dc401875b18d2) (w 0x28c444804f0822 0x1954466404f845a 0x8b40518889009e 0x8b46658d2e809f)))) (q (q (q (w 0x13c07880a31112 0xba4211865280af 0x21dc6348b051242 0x2224078875b00ae) (w 0x13c11688030146 0x27ec680894880af 0x38c35f409b84e2 0x1cf40c8412181ce)) (q (w 0x60e06380f9001e 0x2ef403e841b00a1 0x22644118b2f006e 0x60c06380f9009e) (w 0x2e3c30780f8806f 0xde0c18037018e 0x3a4027c0571131 0x1f601b80c71072))) (q (q (w 0x31a416e80c91199 0x48421183050ec2 0x15c44c8823165e 0x1f401b80c71006) (w 0x2c541ff40378122 0xc6c46f85ed158a 0xdc204804e80af 0x311c4444037818e)) (q (w 0x303a027c781006e 0x233203ec8c9026e 0x28c44c8559009e 0x254a01bc0371112) (w 0x156444c404f8386 0x44a064c8890146 0xf941f083d107a6 0x48615b88f28227))))) (q (q (q (q (w 0x307209bc4651961 0x30e443441839826 0x64625d84bd112e 0x11720ccca8b05f5) (w 0x806389894d084e 0x80e28481630921 0xd7a116c3d51295 0xde42c6422f891a)) (q (w 0x4f212cc43708b2 0xadc639413d89c6 0xb2e1c8845884d3 0x6940d580530311) (w 0x87c258814b034b 0x14c40e782128297 0xe4c5d242138a5a 0xcac16385a70522))) (q (q (w 0x1c5438485e311fe 0x15241e8856f06ea 0x2d4506827107ca 0x10d44a68459134e) (w 0xaee15d8772843f 0x882171c0bd0495 0x88c152820b1272 0x2d44054824a85d7)) (q (w 0xb64154889b0556 0x1f1c2e182a505d6 0xbee60888968553 0x170c154887b05ba) (w 0xa942e1859f0846 0xdc6412849a8553 0x24443d843505f6 0xaa615287730552)))) (q (q (q (w 0xea17dc72b1135 0x52412880f30282 0x88c3e382fb0582 0xaa401b843b0556) (w 0xee048887b0ee6 0x20ac4348b9f12e5 0xec44b855b19b2 0x1e5c3b9874f0876)) (q (w 0xee154803712b2 0xaec29e87271819 0x2f5c44d85210322 0x2443a7843b10f6) (w 0x10f43b982890446 0xaa401b803b0f8e 0x176432682768077 0x75414781f3056e))) (q (q (w 0x33a435e89f718e6 0x15ec4488a5d19c6 0x1dcc3cb84331136 0x225c2de818b0462) (w 0xdc048887b0b8a 0x1f7201dc03b0552 0x5060b08a350c3e 0x2820c8c4530b39)) (q (w 0xaa40504277887a 0xbee15280a08553 0x2e521bdc37b1465 0x22221c9c7710866) (w 0xe4e1c9843b086a 0x21a21e8c0050fb1 0x2aaa1f0c875000a 0x336443c43f195a2)))))) (q (q (q (q (q (w 0x33643c944539196 0x2bc4229448d8f42 0xa405184150aaa 0x1edc48a85691342) (w 0xf643b74497882a 0xa2416c82ab1402 0x2ad40d88205004e 0x2622284c7f102ce)) (q (w 0x3174433887715e2 0x15a428480a105ba 0x21ac25d8b0310da 0x24942e28579095a) (w 0x21cc2e2855b104e 0xf645004509892e 0x81416c82ab0efa 0x59c0138ab50512))) (q (q (w 0x228c3ff81b1115e 0x15e44608a31094e 0xadc48044a799b2 0x2324246851d8efa) (w 0x155422984a70b82 0x20d42848cd9092e 0x2cca253c50919b2 0x149615285c11552)) (q (w 0x19f442c82970b21 0x175c1dd82b70af6 0x239439b86070876 0x22522ddc8d90e5e) (w 0x1df42dd8b0d0ab2 0x14944648757091a 0x125c41a84a70142 0x114c2848cd9116e)))) (q (q (q (w 0x2222229c55b0aaa 0x56a246c8990146 0xbde1138cdf05ee 0x62224bc2e90f61) (w 0x12c61641fd83fa 0x31cc149828d03e6 0x33a43dd80af016e 0x1b6c4a5857b17ae)) (q (w 0x2f5a253c433079e 0xfd424682890726 0x1eec2a48c728727 0x247412c8ba48a13) (w 0x1c2c472857b0d16 0x9c42b78713129a 0x5ac34081f68b77 0x177e15a81ed0a22))) (q (q (w 0x14440b58b5903ed 0x2212307c2b503da 0x1e8230cc0050052 0x1ffa28ec8c90a3a) (w 0xdf4601464d801e 0x33d4320859308d6 0x1c2c05b84e511ca 0x1f242b785cf0a92)) (q (w 0x11ae11382710866 0x18b43ff8c4b001d 0x15bc38586930a92 0x10ec3be400f9192) (w 0x2a466588a3001e 0x15bc38a85e3047e 0x2214208855f112a 0x21cc28e88cb08d6))))) (q (q (q (q (w 0x231c464822704e2 0xe5c1f9400f88a6 0x1df21cbc4230b16 0x3e464800f052a) (w 0x1c4c4a68a5d0ef9 0x15ba1f9c2710ade 0x241c335446b8fc6 0x102c07380e305da)) (q (w 0x1b343d8864c89cb 0x228c174856d0e16 0x22bc2058d1f07de 0x202a28ec4e50ac6) (w 0xfa445181371682 0x22bc13882e90606 0xe7c14041378152 0x101409b812b06aa))) (q (q (w 0x147417680730662 0x221412a84e50ac6 0x2254205827107e6 0x114c463800f0c32) (w 0xcb41a9400f90e6 0x23242198ac8826f 0x231c44a83cf0c32 0xb2c57a425588a6)) (q (w 0x15241ea82590bc2 0xffc47b86f119fe 0x22dc3d08b0d07f6 0x28d4439841104a6) (w 0x237c38588e50e2a 0x15bc389894d0e12 0x1ffc30c88c904e6 0x225412a88850122)))) (q (q (q (w 0x3c0508453118e 0x2f4071875484ab 0x1df462388848503 0x114c05088c70122) (w 0x158c457400f801e 0xadc52d826302ce 0x28d447f855f1196 0x9cc2b687150e12)) (q (w 0x9543d0800f0ffe 0x2322007c453118e 0x159c44a8619187a 0x27f212ac77d118e) (w 0x114c12a42cb80f6 0xd52007c00f106a 0x34fa029c05d00a6 0xdb4505425586da))) (q (q (w 0xb361668c8285db 0x21a21f9c56110f1 0x13fa272c0030ace 0x2a2443b44ff852a) (w 0x173e61e88768a3b 0x1dbc2b383e10a39 0x193c2e743e187e6 0x219c3b783e10142)) (q (w 0x9121f0c45309ca 0x74e1498d3f03a6 0x253450582590a51 0x1c4c10088e511fe) (w 0xa5c147870b0e12 0x10ec2bd8ae10ad6 0x1ec0f487708403 0x10cc21d896701f2))))))) (q (q (q (q (q (q (w 0xfce0508c110846 0x1044272ca871821 0x213a1f9c3e107e6 0x1ec0d5814d01e2) (w 0x147611184bd058a 0x1dca294cc1709c9 0x108c0f445cf9a26 0x173c1448bd70726)) (q (w 0x14742b385290512 0xf84007803707e6 0x12f44a143938142 0x189c27585d887e7) (w 0x124c1ca85170dd6 0x2dd42a3857d0922 0x23944d985930b22 0x15ac21d870b0e12))) (q (q (w 0x218c4688783116a 0x78c2b285611186 0xa240af8131087a 0x334630889a8263) (w 0x25a421d826d0ace 0x15843f388d10f06 0x4c614482a30262 0x1f3a1cac0390491)) (q (w 0x158409883950006 0x562098c0a10726 0x2e8452985371782 0x4c42e18153054a) (w 0x309a098c00f0142 0x32a0a9c00f0b86 0x32e00d8011002e 0xb0c065849502a5)))) (q (q (q (w 0xb0e403888e82a7 0x42c00a80e10599 0x8841438623083a 0x170c0a9895905b2) (w 0xb6200ac565001e 0x3c2e180150436 0x317c643401582a6 0x4ec33740e1911a)) (q (w 0x38400283d11726 0xb0c2b6870b0d9a 0x3862b28567138e 0x2892085c3d11119) (w 0x226c3fa85a70a96 0xa44ab888a850f 0x42c0668287000a 0x358428181ff04da))) (q (q (w 0x178c46f88ff129a 0x15b438a87090e26 0x170c07084d90ace 0x125410d828902a6) (w 0x4c44e3800f002a 0x12bc2798c9081c3 0x4c411883e101c2 0xbd40078015054e)) (q (w 0x3c1f08015092a 0x2a41cb40158196 0x4ec3668abd0342 0x3862be88ea8197) (w 0x54e3b880290ee5 0x7fe09d899d1385 0x7fe0ff84230c59 0xa241528bd7006d))))) (q (q (q (q (w 0x236c02581788437 0x27fa0bcca1517f2 0xa1e26d86cd11ca 0x28a152ca890ee5) (w 0x1e0a166c02914fe 0x17ba17ac89b098a 0x291a1c9c2270276 0xe5626d86cd11ca)) (q (w 0xe5e213857d13f1 0x34541ef802d02f1 0x1c8c46f88ff12aa 0x2ac41e784330e3a) (w 0x39c3354179976e 0x5045ad84f487a3 0x94c0528a350bc6 0x2821efc13b044e))) (q (q (w 0xa4c0e4424b8496 0x8f40e4c253014a 0x17940e1867687c3 0x131614a875e887b) (w 0xf7a275c8171111 0x63c3ca44f58362 0x2bc05b81c88a2f 0x14a62198be48a3b)) (q (w 0x4a2e7c2df06a5 0x3342009c01d0032 0x3043ab401d8a16 0x17662148c888183) (w 0x4a285c50b0d31 0x1dca2f7c445088e 0xdd429946198876 0xf8413343758e0e)))) (q (q (q (w 0xf861138a350bc6 0xc042cb8c1b199d 0x53c240847f0492 0x2ac2180c93d097e) (w 0x2842ad823718a2 0xf0c2eb423788a6 0x10cc3cb874f0b2f 0x15642ad82371056)) (q (w 0x171424685f908a6 0x156418080a10b82 0xff211bc557127a 0x189e219817916de) (w 0xb5c4998133154d 0x156411386270ee6 0xb82313c57b155a 0x2dc0578941135a))) (q (q (w 0x2ac439783230642 0x1e141e78bf911d2 0x189c5e988311056 0x114c2ad80a508d2) (w 0x12342fc857b0ab2 0x306c55685590b82 0xc0405082370aae 0x170467488a6846f)) (q (w 0x155c44e8505127a 0x2394677877485c3 0x26d444743018e5e 0x1c7447f85570ab2) (w 0x15ec22984db0b1a 0x17e45d483fc8bf3 0x10cc2c6871d11fe 0x24f4229857b09b6)))))) (q (q (q (q (q (w 0x114c11b82e10192 0xd72064c93d0b82 0x1cbc1d586cd1602 0x136c2bd89b512f2) (w 0x21f4444807b05c3 0x24f42e080c910fe 0x12fc2ab823708a6 0x8de1e7834c8193)) (q (w 0x2bba182c30514e9 0x4a423f434d8626 0xff62ab84ad1922 0x11fe2e284ad12e9) (w 0x8b4274828f1585 0x1a8447589f711da 0x15ec3f687f50636 0x1fe421d8555100a))) (q (q (w 0x8b629384530aae 0x1564116847f0fed 0x15645db87f4845b 0x149c229855b0fd6) (w 0x8b43f98555100a 0xc4619422d8eca 0x114c23488030676 0x1564337428f8a4e)) (q (w 0x6ba147c803051e 0x151429e83a1198e 0x12b434384f30416 0x1eac401828f0fee) (w 0x149c229833b0b8a 0xd943ea422d845a 0xe864a889b4851f 0xcfa23fc4130fe5)))) (q (q (q (w 0xf3c4018433128e 0x1ffc2ab87f90052 0xcfe63e847f045a 0x24ba16ec2dd0141) (w 0x1fe428287650876 0x1554402857b0aae 0xa3a23fc22d0ffe 0x141407e4545888a)) (q (w 0x1554651880481fb 0x4ac14783030fe2 0x4ae3ff85570ff2 0x201465182ff0fe1) (w 0x17bc095877b0aaa 0x8b43ff85570ff2 0x19bc3fa833f0b82 0x4ae23f88030ab2))) (q (q (w 0x1fc44018c810fa9 0x1ffc2ab87f91946 0xadc5b38608851f 0x3e406687890e82) (w 0x1fc413c83e9069e 0xa3c21185791946 0x1ffc337812b06c2 0x1fe42ac87f5045a)) (q (w 0xcfc2ad87eb0aae 0xfa623f88030b82 0x16b455983c51749 0x23fc37d823f1a6a) (w 0x1ad435d85e30d9a 0x1d0430486c10d6e 0x1fec13c87ed0152 0x11941f7838f044e))))) (q (q (q (q (w 0x108c1f488c10fee 0x141465187f1051e 0x3174050822d0ffe 0xcfc2ad87eb0b82) (w 0x1fd433785570ff2 0xd8423f88030ab2 0x1fd2095cc290256 0x4ac40080050abe)) (q (w 0x4ac61f8800845b 0x1a12116c805045a 0x33dc2e6814509ce 0x15242be80ab0162) (w 0x33d4349832b0b26 0x1c542f18227052a 0x11620a2c70b11ca 0x10ec60a428f8762))) (q (q (w 0x1a4c1c88a8c867f 0x1c2446f8295028a 0x8b423587f2828b 0x8b6095880104f2) (w 0x1d921c8c2790add 0xd1422e422d845a 0x20041c88713129a 0x312440043458256)) (q (w 0x179c05043b18256 0x263c3f5859f16e2 0x203437380150fea 0xcec2d288d71006) (w 0x8b409588010a4e 0x23fc38a85e30fe6 0x5461843c58e12 0x108c1e282b70fd6)))) (q (q (q (w 0xcec2d2812b1002 0x253422e822d0a4e 0x200413c85730e26 0xec63c483b10256) (w 0x158c38487b30ff1 0x1fac3c482b70ada 0xec43ff82790ace 0x200440687f5045a)) (q (w 0xd161a283db0256 0x11ba194c32919c1 0x31ba1d8c4df09f2 0xf161a287f10256) (w 0x20021d6c3ad080d 0x1444043e98256 0x2c7c3ca4407917e 0x139e60e874c88ff))) (q (q (w 0x15ac389894d000a 0x170c26344f98006 0x27245488828898f 0x237c3e182ab12d2) (w 0x23fc23f457991fe 0xa42b5870911be 0xdec1db834a88ff 0x7b60f681f6876f)) (q (w 0x2820a4c1490141 0x93405041f78492 0x93614e80a08493 0x28214ec2a30141) (w 0x94405040c7818e 0x2f605e80a084a3 0x282061c0c30141 0x53c050414d829a)))))))) (q (q (q (q (q (q (w 0x5560aa80a0829f 0x5720abc23102ad 0x91c050415d8462 0xa8e49080a0848f) (w 0x282019c0330141 0x2cbc050458d960a 0x17e649c80a08bcf 0x282313cb330141)) (q (w 0x2e5c050464d9662 0x194e49580a08c9f 0x28232acbb50141 0x325c050466f931e) (w 0x19c633880a08cef 0x282340c9090141 0x327405046879046 0x24604880a08d17))) (q (q (w 0x282347c2310fa5 0x2384050469993fa 0x127e24f80a08d43 0x2821eec23107b9) (w 0x349405046a5982e 0xd611880348d4f 0x2820f4c1e90141 0x130405041e183c2)) (q (w 0x18ce11886328983 0xb3a35ec73f0141 0x8c43eb42cf8462 0xde01b80a08dd7) (w 0x282378c7fd0141 0xec0504707907a 0xbae17580a08077 0x282171c2e30141)))) (q (q (q (w 0xa04050437186e2 0xfce1f980a08503 0x282165c2cb0141 0x1494050421b8436) (w 0x6f60de80a08a4b 0xff2050c5290141 0x155c43f42318462 0x15ec34943fd910e)) (q (w 0x1c861138cb88a53 0x13fa39ec2110a75 0x14740ca44ff887e 0xacc3144195932e) (w 0x174c2f980df055a 0x4e44cb400b8016 0x51422c40df816e 0x1a4c38984d3129a))) (q (q (w 0x94c052843b0ade 0x1e5a0a2c29504e2 0x223a269c7950052 0x4322f9c3fd0052) (w 0x65c2e9473f883a 0xe1439647618896 0x2844677477b8836 0x131440547858876)) (q (w 0x176c38544c5925a 0x185438447898ada 0x234c43346158ade 0x2da403d834c8f43) (w 0x26cc36787f31222 0x1c743918bf50756 0x121c57d87db1216 0xd3644284db0af6))))) (q (q (q (q (w 0x26cc131854f1695 0x1b3e38a8709146a 0xb620e5c1cf0395 0x73e445896d0b6e) (w 0x1e5444280d90ded 0x20a4518886706e2 0x155c2ad85c110fe 0x30ec442437185f6)) (q (w 0x1c242bc81ce8f57 0x170c2b583f305b2 0x1d3461c88670f56 0x73e1b8888705f6) (w 0x189a1b8c7ab0e99 0xfce17d85c10d4e 0xfce1f98371110d 0x21ec1f98223039d))) (q (q (w 0x170c32e856a87e7 0x245c292457985f6 0xcec23f8627910e 0x11fc2b1887a88ff) (w 0x322c12d856c88ff 0xb2c1c0887d10b2 0x25343f9852d0c12 0x84430389af0df6)) (q (w 0x1cc43998735041e 0x2bec62b89c10e6e 0x1d341e1847f10fe 0x189c3ca82b70ee2) (w 0xcec42088810f86 0xbc305420f910a 0x239455e839516ea 0x1904385425b89b6)))) (q (q (q (w 0xe0614a82750ada 0x9cc1caca871829 0x182e2af888a88ff 0x57c28180350a79) (w 0x1554443462798fe 0x36467d465d9116 0x89c13882668d4f 0x28e01480a28e63)) (q (w 0x2a3d5c2b71915 0xf4c1338263024e 0x59c36747b38aa2 0xaac44183668d9f) (w 0xd9e38486cf1366 0x1d3a10fc21f02a5 0x1c4c4a686cf983a 0x22c23e4c56b0f6f))) (q (q (w 0x86c46747d38aca 0x284c3eac5610496 0x1a7c4a08a7f0152 0xf3c21987d311a6) (w 0x1a7e00188370146 0x20dc34f8567112d 0x26744a083e68d3f 0x59406a826687cf)) (q (w 0x8a451d860c82cb 0x178c5048cdf1292 0x1c5403380630c3e 0x18e09d856d0a76) (w 0x13c414d865b0dd1 0x8a60638cca80cf 0x1d3c1148a9d10d1 0x22643b98555112e)))))) (q (q (q (q (q (w 0x1a74434422985f6 0x22641148bbb0822 0x31c12582fb0ee6 0x1b4139873c8453) (w 0x13c654e87728537 0xb72306cae11135 0x10ec306889705aa 0x1dcc14482290122)) (q (w 0x8a635282fb1132 0x1d3a0c1c1830add 0x354a306c463077e 0x13b632384ed0dba) (w 0x21c2220c1330881 0x264c2cd46478da2 0x1bec4a6852d09b2 0xef462b87330e6a))) (q (q (w 0x21a42ab888f0a0a 0x17043cb82b71462 0x225c4b9855b1056 0xec1e188948cb7) (w 0xadc21d89010bae 0x298c099804e8d3b 0x309407b81ab111a 0x88c25d81af077e)) (q (w 0x2254229849b04ae 0x22642e0865b1462 0x1dcc3a787970d3a 0x225c2ad89731056) (w 0x22342798230809f 0x223c154892907b2 0x170402787f50aae 0x8444df40f7912e)))) (q (q (q (w 0x1dca118c5050786 0x1694118889501ee 0x155c447804f0fea 0x13e15b874f112e) (w 0x225c027855b1055 0x13e44b889912e6 0x114a07bc555112d 0x156c44b449b877e)) (q (w 0x182424d845e8cb7 0x225c3b9874f0876 0x20ac46c8735129a 0x3dc44d804f0cb6) (w 0x27d446c404f8f2e 0x59c276892881ef 0x13b62a687b28937 0x9c40f781f30259))) (q (q (w 0x1a7610485310cb7 0x21ec2b582bb0e25 0x8a602782290577 0x8f412f81350015) (w 0x1cce13882271016 0x10ac26c840d0a81 0x226416c82ab04c6 0x239438a8a350552)) (q (w 0x1036027856d0e16 0x1f1c20685f90441 0x13c3fa82730b7a 0x78c675440d8452) (w 0xa2413b85910b26 0x2c4c5e68503081a 0x1c2447289b316ea 0x10ec2b686570e16))))) (q (q (q (w 0xaa41148899111a 0x9cc42287c71122 0x8a63fa8167009e 0x26c09a81390015) (w 0x1cc40b282b3019e 0x1c5451a85e31252 0x59c11482270ada 0x2114448855d111e)) (q (w 0x1fd413987730f2e 0x2d8a114c04f1056 0x2a206c899052a 0x2804398842b819e) (w 0xd4237815f027e 0xd6138853d09b2 0xd425e8c1d10d1 0x26cc4a68105024e))) (q (w 0x1c4c51a85e30d9a 0x15b438a870b0e12 0x2114448888d08ca 0x88c3a787970b7a) (w 0x13c01d8271044e 0xd63b9855d111e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,139102516093015),(3,169882667114549),(4,761166616981053492),(5,17614015394803177156301048845757890564),(7,16107044936),(9,131956026753228),(10,9372085500763611988040),(12,119860593524871),(14,572019280452378686),(15,80273342496796),(19,314467903544854216182614892585),(20,16979255381),(24,9335079439123485098071),(25,103363288014900),(26,631422266597852839066202718263),(27,16912449588),(28,139649050722388),(29,1085485169282564148),(33,15237582624166085320745),(35,107602810147447198309589033),(39,14362280022),(40,999917878961578119),(41,7969930299079092658311),(42,8560262142083443753095),(43,15237834833441799725129),(44,51510140682737276699028744038772883478),(49,1349339381017519402455127770154427071707906065),(51,307042983687456032971234312220),(55,2656412220204165152772),(62,1135039055815188572),(66,14647106643980540108804),(67,51177732217273365512439038432784826374),(68,47522050948155554692703369871835144196),(70,31133566376633007601950749),(71,4686017978109652295711),(72,14295572532),(73,487305287043602413890328299680920874065986),(75,567659611894114294978831787170373013356594),(77,51177732271744540592822693277680771078),(79,846840450591954385373912924167),(80,15385147562958229372980),(81,8322211925),(82,1491011),(86,17614340000011127101951973209923690502),(92,1335399),(93,3099179116718851145732),(94,10000425012),(96,131954818023505),(97,10000310324),(99,14295408692),(100,75263602219324141915332680),(101,69290390808163368288309086914617974825),(104,14648255073431599702020),(107,202326246514768),(109,138555176222774),(110,17113636966),(111,4464494902046164852741),(112,68726725247067),(114,100615448461398),(117,5387052824449144922168),(123,38388007008272639785885727),(125,70126220906298579530875015),(126,4685981958110336966687),(129,7748761920290473484528563232473119),(130,93091014604860055328366597),(131,7181353014),(132,12483518613),(133,1139536064412590180),(135,4464607518428148318264),(137,841831266642862133021270769670),(142,4416064799278120771187452292907041683348176900),(144,115463853326510728799313942),(145,139650796011693),(146,11400340069371561164822),(147,886458763679823073326479589383),(148,77380624486820780614983845),(149,16711483432),(150,4464391319804625461286),(152,824225259779063860),(155,70125667467950870096281735),(158,13577366650331427348521),(160,130868286256345334082248740),(161,136347495833681),(162,37783396366866407129153565),(163,115465624466195065928032359),(164,95119098552372),(165,72846267165479696074121385),(166,92919806599220),(167,125905424130100),(168,76473118411317473239965865),(169,139102583947292),(170,125905155432500),(171,774711505958502453),(172,1026915284316102788),(173,255046175978743030759926603796),(174,1026915284114505781),(178,93693817303195486557298695),(183,10846928735012546469894),(184,419245489656327940694835022077740082954246),(185,49187399125022055856702240644382621705),(188,115154870354300232784322615),(193,66525352886289),(194,1035927981531660455),(195,1035923583082487942),(196,1035927981531652230),(198,4686036006804967432233),(199,572004985190408223),(200,77380587593334830743019682),(201,11363757331797856657444),(202,3300680450672716276312102509937526784917798920),(203,89463204128345290686382087),(204,63144901610016973332370042797693640708),(205,27808503967451400672370705),(206,1657386790648406055),(207,136905372795093),(208,126034501646439364973371412),(210,70126183859674299409703076),(214,812186592452325406393152118854),(215,9335174030110769184968),(216,92362802389045),(217,255046176163273525740431646761),(218,37480611392548597035008028),(220,1966243),(222,126037453125510951858675764),(223,80273342496881),(225,15385039471619370197028),(226,93393320049403090404974596),(227,47834058006550),(228,2535563662182935433296210846433284),(229,1603336999258169389),(231,76472380302838997138964532),(233,940927521831035310835316924436),(235,130870204740245898366582796),(236,139652406165558),(238,14020088508101261893661),(240,9335083936123962064948),(242,3984960646211910934569),(244,990909029500125236),(245,11953940565911451246596),(246,70621525095416336825116922681294708774),(248,886396201694690895436865437737),(250,762648444786766013192722620457),(251,12617809972),(252,4464503917491891118111),(253,7822077086474584399959),(254,1035932929870848134),(255,8458299659199629886458742620725289),(256,572025880273502237),(257,13208377720165357707305),(259,62129789599792),(261,1139543212245262498),(262,9335137989218249908424),(263,626470203249904077452016541748),(265,7464206541842064321420503518871568),(266,33853833920188962826453008),(268,6752080354658409570391),(269,103912372404276),(271,583966582812657681413605243471072804134965),(272,132503634845858),(274,1860056472676524070),(276,9408924962762026975318),(278,11275321384),(279,67797889734451844021960479879211876418),(280,4685981958109128892433),(283,1531292598621872196),(291,103914923008052),(292,11007066164),(293,12617678900),(294,12685107252),(295,2089338279360887753965761592606728),(296,103365100077108),(298,4686036011203349151800),(299,1139547611097374889),(300,1711561380836884557),(301,567611759503734255397161606097245829398557),(302,255041944922841821394422276118),(303,10920724715757725982725),(308,572024229059813407),(315,103915527094324),(316,11274756136),(318,76473450452711899523514537),(319,1032478867289171909012273487901),(320,968384432145850420),(322,1153058408100339881),(323,15385147569556372815908),(327,193521630543951),(332,4021673968383801278492),(333,36574175336296203013095441),(334,12684992564),(336,1884323),(337,120960776314932),(338,963840147634962485),(340,1139543211237883956),(344,210015244214303),(349,117661972242518),(350,386578382959305066761281567924922548912145),(352,140200551743650),(353,1139537163924217958),(354,11342733384),(355,210015244410942),(356,1076479072627450006),(357,1031434826929160244),(358,186922815889428),(359,5030488230267773492294145779605545),(361,2039971),(365,80273342496835),(366,1153058408100069428),(367,131956228104398),(368,4706053878897699344683563483979877),(369,12617670708),(370,887298196832829572),(371,896305396087570564),(373,1139543208755478580),(374,4686036011203349413944),(377,421967749017621098016838501415330152333316),(378,76774685319492786333327410),(379,255046176605932330365764313108),(380,17047478477),(381,16980090932),(382,118761551634565),(383,1139529467276402889),(384,14131232851003934801973),(386,4706088545755149238312969694134405),(389,38387564200826136401616927),(390,1026932878649892996),(391,1026937276696404100),(392,1026937276964839556),(394,69288058011655607540941719208565481478),(398,202326246514761),(402,1720444884026253343),(403,12027736546106405347334),(404,7969961827575354916999),(405,11363739317949035880468),(407,16980476124),(409,9150539903954282643543),(410,999917878962151559),(411,3099179117818564100100),(412,117111478468741),(414,93089354384378223936118804),(415,68727597367325),(416,1585317651268804617),(418,117111478616104),(422,39881221398969194813398657395220774996),(427,10884056434532395089986),(431,15053020595190753755202),(433,923326993851793540),(435,7647102322954005683239447299547177),(436,932334193106534532),(438,25569468472),(439,986377388634980484),(440,131955623403604),(441,1031444175731146949),(442,7464808181607925262507409217552425),(443,2883661),(445,1711436586065436741),(448,37783396389383304949039133),(449,572024230469492816),(451,9445818464106941358256),(456,206719461302312),(457,250093509127236799788162031636),(458,116556622143544),(459,68725584298044),(460,15237582624165011775561),(461,5192923329041194570895913798467746),(464,4686036006804967358544),(465,544994385696587814),(466,139646433468537),(470,519972560624358359966120225943177501679682),(472,111234309995293603084910637),(475,940933566386332928225162371080),(480,7464738912278545694688134027354129),(482,117109263573032),(488,1080982118203539588),(492,93997782959210404992327709),(494,76473118411307574614851637),(495,8782545832198088725157469804109853),(496,589389830844573641925241528826678533570564),(497,15237834846087794270311),(499,126033911278573611454472212),(500,11275272232),(504,14094924830807268581446),(505,9335016388176865034292),(510,116556286443604),(515,558512881428783188),(518,76170222328621229819731997),(519,31133566412668951580811305),(523,633901471333153050184327233708),(524,933445177628144475216412164125),(527,18740416487088477054386198),(530,819701865049923605),(533,17614015394803177156301053244139945988),(534,188022595969094),(535,8597155632979574562964),(536,421971238626495623837783361260723659489286),(542,250091696365773244690210258961),(544,49872802159499779833765908),(545,2515281262251981731506388558430236),(549,2150098843603716459575852614696964),(552,1860078463848685671),(553,16711024712),(555,115464517409333667837845572),(563,125359158239381),(565,66526158192669),(566,193520221151305),(569,1603336998922854436),(575,954831848599904297),(578,1044961020786016365),(580,4685968438515496050719),(581,9445579739234783150172),(582,138552828133500),(583,66526628151352),(586,139100905914530),(587,13134969046239419998249),(589,314470019238834525277763575849),(591,1139537714687057972),(592,1121528814003601508),(593,571993587560425658023180025988),(595,38388006936212298646700085),(596,1121524411662205030),(602,16913244367),(604,1085497268072390820),(608,5030607094576212267981453449560116),(610,4686036011199792324628),(611,139104395952301),(612,8783169831047500055721520677691433),(613,23622967313),(617,139102583947294),(618,118761551110277),(619,1720444885033148487),(626,14228103289),(627,193528274255945),(629,138552693194845),(630,32704555895081564170815726277061713687105902002180),(631,13429734148748914294828),(632,7895769480027334844433),(634,8782699338274634035275496079826973),(635,9334710100518767632471),(636,139096341798985),(637,15503482966),(638,1080994217999302828),(639,4612231000715100921876),(640,1135037413527748780),(644,572007736049909782),(645,2576175538829833561149505236582446),(649,544986137346113553),(650,118761551200377),(651,7821991492239919349815),(652,13503584176538181550126),(653,108202661339699891323461673),(654,2535563669436711720926666868187157),(655,77380661380308926490812592),(657,139102583545977),(658,1139547611030290484),(660,4686036011202275409976),(663,508963388580814870),(667,139104396026044),(668,77380144848943670346965168),(669,4464364293807875063816),(671,13577312601638340788271),(674,9445872508401713111253),(681,139102919499972),(698,990909025942962262),(699,2576145827664243249198766473297964),(700,139104395141172),(706,15237402448841687744534),(707,3726656680789795274825),(710,118761551593524),(711,1711436585125765173),(715,38388006967740242803810321),(721,9335034403677772824780),(724,138553297944785),(727,4464503913093844607007),(729,13208377720165357772847),(730,23623958558),(732,14966702223),(733,2576175541247500647363036500647989),(735,93091900048575593386975273),(739,1751936540138848260),(740,1531270608053313556),(741,1139528367697477686),(742,1787965337157812228),(743,594281344708953951806034591940),(744,136905372663977),(745,1823994134176776196),(746,1842008532686258180),(747,4686035995258551459871),(748,50033617772566),(749,126035128795207673676472340),(750,11437526295343385714710),(751,8620910540316525219484444471476271),(752,972894625889755188),(753,3547445),(754,1477220814515675153),(755,118211795779636),(756,7707625168553632251807081982967837),(757,15385539390422146252853),(758,15237582618667453587518),(759,1139542661952872654),(760,124832438024644398577795112),(761,9335088446873300566118),(762,10939777126),(763,562996686424023069),(765,1031441426616492201),(766,227799103071384261606796066828),(767,3514653),(768,3547421),(769,3383583),(770,3514655),(771,3547423),(772,193521630543889),(773,118211728097364),(774,1585384722753306697),(775,8620969961438410917737639629439023),(776,89462761406485872389701668),(777,3252519),(778,572025880273862712),(779,3350823),(780,117656133541974),(781,140754468831293),(782,3481897),(783,3547433),(784,13208377720165559361615),(785,1139543211641258146),(786,1783483730447679532),(787,23386713752910792701980821683330038554389777801238),(788,1819512527466643500),(789,1842030525603495980),(790,1032479775422526773471734046761),(791,14942340130748496445506),(792,127008962273404),(793,75264524633086272212074549),(795,47834125090838),(796,38387564200829984826630185),(799,8456159260),(800,126035128795207673676472356),(802,846777284107077443972833001476),(803,1914086473259843620),(805,314474553079777626238512054303),(806,126037453125510951858634804),(807,16979755060),(808,15570641059),(809,140204712886324),(810,9445872501801958572084),(812,27039163081117694591207198538888223282490434011142),(813,544996581498593327),(814,116556689244244),(815,10920724719606218006533),(816,49187399125022055856724755891525566469),(817,3252549),(819,3252551),(820,1035947774888738918),(821,131951194325124),(823,140754468700212),(824,81922609545268),(825,136351723798648),(826,25637666923),(827,118207835955252),(828,193531093778558),(829,3481929),(830,67),(831,38386789333996097663066134),(832,117111478329396),(833,125908377215123),(834,14610298737421724516418),(835,120960709206068),(836,74961924117189355776180264),(837,125905423982644),(838,1139547059529613432),(839,116558232870965),(841,4612235524108555092024),(842,140750106255527),(844,8449514102203681407028),(845,23623245897),(846,911160443089407703726965514281),(847,1116958683990401078),(848,1139543212245196852),(850,14295728180),(851,31133566489232894025056287),(852,80273342496875),(853,136905372639433),(854,1026900988382969956),(855,900800198816596040),(856,139652943814862),(857,954843394345042004),(860,1002763471676183598563062243394),(862,14295523380),(863,1134987379439861884),(865,1143994578694602878),(866,959380530956247174),(867,963850593599782998),(868,819735405523927094),(870,3416421),(871,193528408490057),(872,3481957),(874,125908847075529),(875,255046176679795871702692831273),(877,68725315903508),(878,3481959),(881,6936846558568128991572803021537352),(882,1116993321291440248),(883,1157564203730337832),(885,70126110014145709307101237),(886,8376949636931804848533996983992324),(887,1035908187637710950),(888,103365099954228),(891,508963388580765718),(892,1697919189174059056),(893,3481969),(894,193522435727433),(895,1335422),(896,80273342496784),(897,77380587593325485431103688),(898,881506399244252696448139075604),(899,14295531572),(902,117659959222405),(903,14429905059),(907,126034243243405744561102889),(908,419245489656327940694835022079388746301444),(909,136354944974902),(911,1400689310684733478),(912,93090424327065744735379485),(917,69827377725502),(918,1117012568181407864),(920,11437526291494960676886),(921,1888256010896704035375120213943248119635185141608412758022),(927,14832582811),(929,17114325164),(931,139103590449315),(932,1116993323036344440),(933,1531274456545533971),(938,968384432145875092),(944,36997560849519716767977817292804531425335958454276),(945,968354193227153510),(947,871547570499809213377692418092),(949,4464566959640202780692),(950,37783101282014371540017193),(957,9150589484786903531640),(962,572025877521932317),(963,93695551301644764466978838),(964,37783396389387154246508564),(965,210015244754991),(967,140200014823574),(968,80273342496798),(975,1335382),(976,103370979897314603449352274),(980,125908377215139),(981,38387564200851425303248927),(982,1148557008569884834),(983,11437553313092724973609),(984,13134545706772720951337),(986,5387052824449413259317),(987,207272303837257),(988,563017029335515196),(989,50583374020630),(990,13208364209366475923529),(991,4686017992406457630776),(992,968354193227153462),(994,1139514621855711367),(996,117655865049161),(997,64985149857110767285248053),(998,881490083247265471669637513269),(999,139650258681942),(1000,1153060607592603709),(1001,136351723749478),(1002,9150409300663660675124),(1005,14020097521898996146268),(1008,2089338279360887753966861708214294),(1010,109959283646536),(1012,1148550408748499113),(1015,93696437038111870624899103),(1028,126458266435638),(1029,544968543952085012),(1030,6198664521646495924264),(1062,141299526451350),(1063,574469467639091002962252726404),(1064,1657386792527716423),(1065,999917878961823879),(1066,633901773527709959895014637781),(1067,132504641413286),(1068,47522050972915565068371924547673440273),(1070,1116972980930379896),(1080,1603338098971279396),(1097,7379517332450462810184),(1118,210015244214327),(1120,140754200338633),(1122,100063142092854),(1129,1540287703248683081),(1132,1720444885032951839),(1134,114860497212369227316109380),(1135,3383639),(1137,3383607),(1138,3416445),(1139,3121505),(1140,38387896287281850008354886),(1143,231981141728482844655400983932343267865469223761395716),(1147,188022327238678),(1149,93694961032856553415680031),(1151,3383679),(1152,572025876313972765),(1153,21103786620225480697445307646606786604),(1154,314467903544966805623409025044),(1159,8744711522236567945300),(1162,136903760969800),(1163,119305065365576),(1165,69827377963070),(1167,140204712886460),(1169,1535784103621312585),(1171,141295700902008),(1172,11437445230550093045801),(1177,37783433120741866386784285),(1178,64987179143083960426365063),(1181,36572293687334791633207316),(1183,534852364178171346622323433608),(1184,3416405),(1186,3800443658183540785169),(1188,11363739315200122454036),(1189,50583374020678),(1190,3514721),(1193,27918041168),(1194,3449173),(1195,14094852773213029195798),(1196,1153054008510218409),(1198,414377900331532308),(1199,8191327264457543041159),(1203,81919253839900),(1204,105015642783906),(1207,139102986403949),(1208,972895180478136453),(1209,16711139414),(1210,140754200363221),(1211,900801844728102964),(1213,819737051435286580),(1214,1116974629257904180),(1216,4685968447312662872102),(1218,1080945831702069300),(1219,262470492037476332793191841836),(1222,7933005284632488460420),(1224,28135088598328521798953154800358904207786746552338),(1225,23624130640),(1226,20737630264),(1227,544965795038658580),(1228,193525321474088),(1229,11363464597822077575188),(1231,11437373169657520111635),(1232,119305065381960),(1233,17614096554156082378927494518110494726),(1235,3514709),(1236,1085495064887853192),(1239,3449209),(1241,3383655),(1243,210015244476478),(1245,64987179071021967939264551),(1246,4686036006805437022256),(1247,4685981961958627721264),(1251,92367097372725),(1253,1860056470931357718),(1255,1085478022457639048),(1257,1711436586065297437),(1259,118756382793749),(1260,3514711),(1263,2271904730338006202848682145497134),(1265,1116962534965837877),(1269,463918595744276488),(1270,37480832969660160073408558),(1275,68727664771132),(1276,563017029805277244),(1277,11363464596172743024676),(1280,11437260579666835972134),(1284,89464237146016167670128678),(1285,1711437685778645084),(1286,1531270608053510173),(1287,1711437685778513980),(1291,193521630543945),(1295,3514697),(1296,23623245841),(1297,122610379292876),(1298,93091014622876103306788905),(1300,114860497212360430753120276),(1301,113944653082425120482689044),(1302,792729753027379335),(1306,3547447),(1307,6862977018274482765959),(1308,1477242805084012552),(1310,13577312588992682000429),(1311,1116985626119446648),(1316,12618716929997757128759),(1317,1878069769795043388),(1318,62129789829200),(1319,508966137695436848),(1322,16912195600),(1323,13422698577),(1324,136347495669845),(1326,23623016477),(1328,100061799948342),(1329,117653986000981),(1332,14905446626656480772125),(1333,1080933737073991735),(1334,4686035977664687497245),(1339,1044962118283944007),(1340,414379000178597919),(1344,1143983580423577623),(1346,140204376522806),(1347,14228103261),(1348,69827377405981),(1352,954810955395948567),(1354,544979540276445192),(1355,107599010140683813456879657),(1358,563016478773977105),(1359,118211795378312),(1361,1612349146651058246),(1363,1121506819946389668),(1365,1720444884832100455),(1366,1153058409174204585),(1367,2150128559605231334346751075393563),(1368,4686036006803893559316),(1374,15385147566807594008612),(1375,1116992771199787093),(1377,314470321470415540720478142508),(1378,1860043276791914534),(1379,1540278906819895315),(1381,31133234447846165530722324),(1385,1477242805083996168),(1391,563016480049487932),(1392,572025880273715260),(1393,31133049917339089525612575),(1394,136347831435357),(1397,66526292623382),(1398,1116958684124471319),(1403,3407993),(1404,1153060609002873020),(1407,900789752851660853),(1411,1477288985042165768),(1412,3166850113202627131669033295454382120826470417),(1414,1080963973643952151),(1417,1612349146651205670),(1420,13208332683068834390054),(1423,14094852773211485429791),(1428,1116992766971650089),(1429,1135007169977704471),(1434,954832945628569655),(1436,15053052129185043718210),(1438,3657476037802967013552518815928230494878187526),(1442,37480611392548597034950684),(1443,4464364293807875080200),(1444,136351656370261),(1446,1153060605445120093),(1447,1080994217999442092),(1449,1720444884026318879),(1450,65289669037080275546341511),(1451,77380587624847383616520312),(1453,93694961005834405560000519),(1455,1657454962584436816),(1458,11363464596172743024660),(1462,208924121587772),(1465,1711436584052031547),(1466,1711436584052023325),(1467,37480611401557445557133340),(1469,1116985622159597620),(1470,140204713017532),(1471,307042983687519092713074475052),(1474,118209714831414),(1485,1603340847884836932),(1486,14611406631725815054365),(1489,1157525168114761782),(1491,15089819494550180372486),(1495,122610379309262),(1497,108312969494662),(1499,4686035992510108082231),(1501,119311306784854),(1502,1135026967362052244),(1504,1153060609002537133),(1508,139654687866934),(1509,1932078327082958862),(1511,9372067513853228646472),(1512,8412688192242478907524),(1515,69827377725500),(1517,2883805),(1518,193522435727377),(1520,116553870352457),(1521,1135007167897313334),(1525,136903493451923),(1527,508967237207064624),(1528,574473094970082794893887996036),(1531,1855545176266473552),(1532,210015244755054),(1533,23622967369),(1535,93091900341310668878880788),(1536,1067478469435760772),(1543,8120926288),(1544,991324),(1546,8120926264),(1550,23622918161),(1552,1153060609002873052),(1553,1589832798251614288),(1557,4612235519710508580881),(1558,262463237744553761983627837444),(1559,4685981958111142330385),(1564,8120770577),(1565,8121098257),(1566,8389599261),(1568,3088464),(1571,8120868893),(1575,8121098313),(1577,1143983580289343509),(1578,972894627567829125),(1579,1720444884228038718),(1580,1540278907021221919),(1583,8412679160296561352741),(1584,563000536795152406),(1585,16710549532),(1586,792726454156722215),(1587,563009333223882812),(1588,138551887888465),(1592,1540287703248609302),(1593,69827176398910),(1594,55313042283380487756636233),(1595,8389599317),(1602,12544240884268099248148),(1603,1603340847884836900),(1605,4685981958111746310182),(1606,120960776315013),(1612,1044931881915957383),(1615,9445881516150320775343),(1617,572019281995948105),(1618,27649843256),(1621,414378999977271327),(1627,1153061706366836926),(1629,206716306645045),(1632,121504155492405),(1633,262460819745340580137078677510),(1637,1031443076219478164),(1640,69826370994238),(1644,16712081609),(1645,206716306628649),(1646,9445818463007429746864),(1647,93091014604860055328464916),(1649,69827377856597),(1652,69827377872981),(1655,1711437685778194461),(1656,14020088513049064284205),(1658,126035128795205474451865645),(1662,9335169515514951745656),(1663,103374594950220451957587975),(1664,262463237855265752723526688774),(1665,66528037380152),(1667,14967029965),(1669,120960574890117),(1670,36573400627088853301493780),(1671,188022595969046),(1674,188022327271443),(1677,2150165702038093076343659325390877),(1681,63473212966837899439544735333379162156),(1683,66526158389277),(1684,93091014622876103441031209),(1686,74961518356394067528548472),(1688,1720444884832018511),(1689,13909417022818296979494),(1690,1603336999258267693),(1692,1035946123473518759),(1694,23623344213),(1695,1711437685778645052),(1703,17614339905927684190041041413173665798),(1705,1612356293946564646),(1706,14094924830807268581414),(1707,15237474523479364001833),(1717,77380144857966263838302384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136427983ab0819 0xd4258853d0a86 0xec11187730b7a 0x1e00389fa806b) (w 0x1d0c09989590512 0x16f4258814b034a 0x13c01d82710446 0x166a0a5c55d1056)) (q (w 0x69444c84230a6a 0x21a409984f10c1a 0x57c0b588570136 0x26cc4a68b13024e) (w 0x1c243898a350bc6 0x2234232856d0e2a 0xd428185210296 0x89c138855d111e))) (q (q (w 0x1d3c114803b0446 0x13c2b0882b0ee6 0x22542de88451122 0xee21d8692806b) (w 0x52e3b482951071 0x6964648c3b0eb5 0x4e42a782030e31 0x8a6122823f026a)) (q (w 0x1162206c2090a7d 0x10ec2ed44f18b16 0x10a468d4535852a 0x8442828bee8a7b) (w 0x231c45887590a7f 0x84437c454f9002 0x1fd444a874f0ada 0x226a2dec005138e)))) (q (q (q (w 0xa242988b7d0a0a 0x1d3c26c82290422 0xb0c2de87f5112a 0x35c1e684b5000a) (w 0x1c542f183ab070a 0x1c4437d87091366 0x14ca06bc9c70ada 0x1ce41e1821109e2)) (q (w 0x176c29a87650efa 0x1c4c4a6870b00fa 0x271c2b687110df6 0x35c1aa832d0bde) (w 0x19f4208803f0846 0x3ea03ec0730152 0x106c2d440d7893a 0xca420283550bde))) (q (q (w 0x1cc20880e70662 0xb7a03ec07d01f7 0x12dc0a885fb096a 0x332c2c6807d02a3) (w 0x19ac07d807301ae 0x1b5420882fd0d06 0x3ec0a8407d8606 0x104417e86830cd6)) (q (w 0x254a07dc3030daa 0x5463bf88cd0a6a 0x1b541c2839d0799 0xaf41448b7c8453) (w 0x136430086fb081a 0x117c52786c10d76 0x233c3d182111176 0xe3c25a87590a9e))))) (q (q (q (q (w 0x22c43bf880105be 0x8a41ac84b3118e 0x332c054867d0756 0x1f403980d70846) (w 0x104417e86830cd6 0x8a607d83030daa 0x1e14594878f119d 0x50c3bf88cd02a2)) (q (w 0x16c46388010bde 0xd5402984b3065a 0x1f407d822906ba 0x1634341866b00e6) (w 0x332c05482fd0606 0x14e36a84230822 0xd741a9807305cd 0xd6403d863280fb))) (q (q (w 0x1a0c3d482e710ba 0x104417e83030b1a 0x14a07dc053095e 0x4945b2415199b2) (w 0x2ca4113816701b2 0x1e14467878f106e 0x20043bf82950f46 0x233402788b10152)) (q (w 0x16c02e815110ae 0x35c1ac84450662 0x163407d80730032 0x1b541c283ab1996) (w 0xbf4257807d078e 0x1ea418186830822 0x17442b405b80a6 0x1cc02984af06b2)))) (q (q (q (w 0x123a02ec3030822 0xeac211805d138e 0xbf4257807d0daa 0x16c02987a90d06) (w 0x16e18184110b1a 0xd64226807b07b9 0xe1402d82e706de 0xbf402984af00fa)) (q (w 0x1a0c208858d0daa 0x4da029c3030f52 0x15202dc019078e 0x255a02ac05b0792) (w 0xfe202dc8df11fe 0xc8446f89b31546 0x141402d405d8a0e 0x1f6051880c80b7))) (q (q (w 0x1d92022c0450ba9 0xa24116857b13a6 0x1c2c472807d0d4a 0x33bc11640d78722) (w 0x239406b80fb8eca 0x1f603e83910e16 0xd143f885130e81 0x1fd413c84090bc2)) (q (w 0xe4206bc0fb00fa 0x35e06b8723135e 0x32342cd8c211801 0x1ffc20486e707d6) (w 0x200c03e87f5078a 0x1c4c4a68bdb01ae 0xfa41a282790ae6 0x35e0268cc280fb)))))) (q (q (q (q (q (w 0x253403e89990fe5 0x4ac400856b0e26 0x3ee0aa86f080fb 0x12650080490bb9) (w 0x432092c54b19e9 0xb62086c0a7053e 0x31c444b41238246 0x534128412b90ea)) (q (w 0x2943b08628826f 0xab447d40a584a6 0xf0c611860882a3 0xbbc323869682ab) (w 0x26844af4229990a 0x8b607383f510ea 0x9462ce8b4f0b3d 0x155c254819f115d))) (q (q (w 0x9e65db80a2833f 0x11216fc6630359 0x1161a583430046 0x13aa181cbe31051) (w 0x29844144345950e 0x222c014889a8697 0x250447288dc86a7 0x1d34014874e86bb)) (q (w 0x7160e289fa870b 0xd861b0836b0891 0x1ccc1b5c1650f2d 0x59c49482670156) (w 0x158441582270656 0x28d413a88451122 0xa2438a85e30c3e 0xcae2ae82c30ee6)))) (q (q (q (w 0x15b21c8c5611055 0x21a2195c2750656 0x247c21180530c1a 0x5041b5809a878b) (w 0x211444883c518be 0x20ac11387730316 0x253438a85e3146a 0xcac2b0856d0e26)) (q (w 0x112c248436b84ea 0x1574281882b0586 0xe3451185b10ac2 0xa2c3d68b7d123e) (w 0x15341e9813918be 0x172419e8a2b07ce 0x21144488773086a 0xcac2db818b0f8e))) (q (q (w 0x250438a85e310f6 0x15cc38489b30e16 0x1dca195c27506d6 0xdac43d832b016a) (w 0x13c30c8c108657 0x2254510874e86d7 0x25341b588990552 0xaa6027856b0e26)) (q (w 0xb94126873f0ced 0x179c34386bd0496 0xbec226436b818e 0x3e4028841b0496) (w 0xe2420480c701ce 0x1f2028c6870bce 0x9cc03e43898356 0xd6c23c8310878b))))) (q (q (q (q (w 0x1014006839f0652 0x24fa1e4c07301ce 0x340f083110652 0x2df20f0c0730662) (w 0xc4617d8653071a 0xdaa194c14f00f9 0x2a743c1438d89aa 0x1e4a1e6c8790eba)) (q (w 0x23643af873b153a 0x15b438488ff079a 0xf4e2af807d04e6 0x102c1c6847f00f9) (w 0xe3615483d300e6 0xf4e36188d90f21 0x1da21eec8d90f35 0x159c4138745153a))) (q (q (w 0xfe6623876887d3 0x1cc03c836b1052 0xaa41c683e90ace 0xfa62b382a8871b) (w 0x102c07c8c4712f5 0x1a046238828881b 0x103407180e70f82 0x1a041ca440d8ed2)) (q (w 0xe341f4840d04e6 0x123a224c07d0552 0xb9454383550756 0xa84224836b05ce) (w 0xfa420682730816 0x39c071807d071a 0x13ec25144498552 0xaa42b1844888ff)))) (q (q (q (w 0x12461398c148893 0x112407c80c70729 0x102c1f4840d04e6 0xe361c6807d0552) (w 0x259c1caca9d0e99 0xe3463b80c710ce 0x11262b38828881b 0xf4124449d80a2)) (q (w 0x11242f3849d06d6 0xf344728a0e8893 0xa242b6855f0e16 0x9cc204824b0bc2) (w 0x2f84607449d80fa 0x127443383450947 0x302224c5890892 0x118e23180c194ae))) (q (q (w 0xe342068c770891 0x10d439c438d8552 0x1c2c177864d0bca 0x1dd2206c713143e) (w 0x29743b7444994ba 0x1c4c4a68449081a 0xfa41fc82730ae2 0xe3401b82fb00fa)) (q (w 0x9cc21a848e87d3 0x1da21fcc8270ede 0x349c39c877d0536 0x304099856707f2) (w 0xdc17d807d03ee 0xfa429b82a9071a 0xa6e1c6803705f6 0x22121f4c0bd0c9d))))))) (q (q (q (q (q (q (w 0x158c43f43f9989e 0x9cc2b68d3302ce 0x159c3ca8829056e 0xbec352888b00fa) (w 0x10361c680370552 0x1ce2224c4350c11 0x1c4c4a68a5d1442 0xcec2bc800f0ad6)) (q (w 0xe3401b840d0536 0x2fc214dc2a90abe 0x26a434c814d131a 0x102c03d84bd058a) (w 0xaa20a6c33b0502 0x24427242818abe 0x70c3a642c58536 0x15ac607870b077e))) (q (q (w 0x21f46238774871b 0x12763f28866881b 0x1a840a6840d071a 0x7dc09980370122) (w 0xbec2e1866f0846 0xa6c15482c5006e 0x86e10d848a858b 0xe3643384350edd)) (q (w 0xfe421a8c4f0ef9 0x1d521c6c091071a 0x101209bc13707a2 0x19ac4c681e105f2) (w 0x102c09b80c301da 0xbec1f4838d026f 0x7860dc8091068a 0xbec0dc8091026d)))) (q (q (q (w 0x784608413787d2 0xaa414d8281058a 0x1f6c473860883c3 0x229401b83450eb2) (w 0x1a6409b800f119e 0x24419d855900f6 0x9a43d141378372 0x233c2b3857b106e)) (q (w 0xa6e15481e10ab2 0x127c45880fd0f45 0xb164638875077a 0x22940dec1bd12a5) (w 0x159c1de8837058a 0x221c46788c710ea 0xa6c01b82fb0ab2 0xaa40f081370122))) (q (q (w 0x156452c8886826f 0x78415481370122 0x10d4134869e826f 0x12c451f81aa8537) (w 0x1e8a0a7c68b029e 0x244443857b0536 0x15241df85868357 0xdc2e1821b0eb2)) (q (w 0x221c111814f114a 0x1dfc21a81ab0122 0x156444388cf10ea 0x7841548137029a) (w 0xefc0de41378122 0x8c42b188b0829b 0x159c3ac8837056e 0x233c29b88c70f46))))) (q (q (q (q (w 0xaa4452813700fa 0x165c3ac414f83c2 0x20dc46788c70f46 0x221c01b84330ace) (w 0x26341ad41ab8d4a 0x175c43a83ab095e 0x3cc07a87a30536 0x10cc3ef8567106e)) (q (w 0x221c07d877f0af6 0x3e20dec2e30d4a 0xa6c43a89a100e6 0x39c0de87a30efe) (w 0x15ec0d582e310ba 0x3ec443814f006e 0x229446782a90d4a 0x3dc3d140fb83c2))) (q (q (w 0x1441b540f78af6 0x1dfc21d80f680a3 0x3ec14482fb006e 0x233c1548567106e) (w 0x236441b40f783c2 0x1e407c87a301d2 0x159c41b40fb8816 0x23fc3d188d9029f)) (q (w 0x1dfc21d85910e3a 0x23620d5c57b0512 0xbbc34f80a10e5e 0xadc14b88588143) (w 0x1d6441b85910776 0x181c472894d08be 0x1cd43bf80cd01d2 0x3ec07c87370e5e)))) (q (q (q (w 0x1e8c05088751342 0x1a9401988870866 0xaa433e857b0356 0xce06181e11176) (w 0x30c019864f006d 0xbbc1df895c8067 0x24d42b18d388143 0x263417c83c9012a)) (q (w 0x28443a89a1045a 0x1dfc42e843501ce 0x221c3ef80a9017a 0x6dc3ac82a900a2) (w 0x784467803302b2 0x25609b80f708d2 0x28607180e710b9 0x26843bf84350299))) (q (q (w 0x144443809501f2 0x1d640fb82a90142 0x3dc0f088cf0066 0x2f6177843c812b) (w 0x217433b81090495 0x25405e887500e6 0x7dc09981590376 0x1444438a5900fa)) (q (w 0x11a415488cf0066 0x7843ac813701ee 0x23fc46c87a2812b 0x164441b80bd8e3a) (w 0xbec01b85670af6 0x221c52c80950512 0xaa4467803300a2 0xaa42ac81e101ee)))))) (q (q (q (q (q (w 0x28b2019c2a90abe 0xd146084051842e 0x30e3048758812b 0x20d4071c273067d) (w 0xd1424840e98efa 0x1d1207bc5891052 0x59c32540fb8c12 0x3de07b8886826f)) (q (w 0x1e8c3bf843b04d1 0x31ca0a6c57b106e 0x17320acc57b068a 0xa6402586250166) (w 0x13340ea81f304f6 0x2f5c4a587bb0132 0x1cac36d8ce319d2 0xca025c433079e))) (q (q (w 0x2ce0198abf0006 0x2ca0d5c3cf1125 0x3dc03e40b38aaa 0xf2c165805301ef) (w 0x105c1c38543196e 0xa7413b82c10a42 0x2cc12582fb006e 0x93437f82210aaa)) (q (w 0x3da0ddc5a50496 0xf2c25e83510546 0x3de6838cb7175e 0x150428084770491) (w 0x327c2aa8d0701ee 0xfd413b82c10a42 0xbec01b829d0066 0x3de0dd80b30496)))) (q (q (q (w 0x3da0ddc6bd0f85 0x6ec125824d0442 0x36463040f78166 0x20a43ca8a87037b) (w 0xbec01b82890066 0x304461d8a5483c3 0x1f417d803701d2 0x2cc07b81e10122)) (q (w 0x71c28c40e98496 0x21d43798bef0256 0x229415680530c56 0x77427084db10b2) (w 0x181c47288df0b26 0x182436086b70d6a 0x10ec06c83c30422 0x1dfc3d18759118e))) (q (q (w 0x1f407488bb106e 0x19f40f0809105ba 0xdc144803307ea 0x78c07b85a505f6) (w 0x92c05981bb04ee 0x164c14785e88167 0x15ec61540e98876 0x3de445874d150e)) (q (w 0x20dc46785d70f45 0xdc21d83c3181e 0x9cc29441e185f6 0x7843ac875d0e8a) (w 0xbec01b82890876 0xe5c285825483c3 0x84413989bd055e 0x1ce43b4891b0786))))) (q (q (q (q (w 0x1f40f087830efe 0x19f407b809105ba 0x78c17d80370512 0x3de29381b904ee) (w 0x16443dc81791189 0x1eea0bcc4330af6 0xb340168625010a 0x2504525857f09c6)) (q (w 0xf0c35b89f918ce 0x230c41d875d0c12 0x3dc1e7843302f2 0xdc14480330cfa) (w 0x9dc0f180b305f6 0x3de12585270372 0x5e641d8cab0f4d 0x1da404883c5031d))) (q (q (w 0x2f5c21d8a870ebe 0xcc17d80370512 0x1e9c21d81bc8373 0xcc0dc883b0f06) (w 0x2cc17d80370512 0x29b446741b98496 0x6e43d188370efe 0x92c17d80370512)) (q (w 0x24416e41b98166 0x56459a8828837b 0x66c3d3404b8096 0x12c41d888b0eba) (w 0x114c0de804b950e 0x19f405980f70372 0x92c17d80370066 0xfb2059c24b05aa)))) (q (q (q (w 0x3de2118a870826 0x1c4c472894d01d1 0x2ca0acc56b0e16 0x1f54059419b8ab6) (w 0x92c17d8037150e 0x4c20dcc0b30ab6 0x9dc0f181590946 0xa2433e81bb0ee2)) (q (w 0xbec01b8a870166 0xcc0dc80030496 0x2b842b0803882b3 0xc6c16f86848373) (w 0x1dbc143805d077a 0x109c0f487770efa 0x6e4211843b086e 0x1c4c4728a1f16da))) (q (q (w 0x19f42b5870b0e12 0x1c1c09983db0512 0x24417d80370066 0x2cc12581590aca) (w 0x1ddc02b863e8123 0x6e42b5843b0e12 0xcc04885270262 0x94c17d80370512)) (q (w 0x5642b2870707b6 0x1dfa048c0b30496 0xda07bc43b01ee 0x2cc12582fb0dca) (w 0x24407b828913ee 0x66c12582fb006e 0x4dc36d897a8123 0x2ac43ca40b38152)))))))) (q (q (q (q (q (q (q (w 0x2ce06380a90166 0x20ec3d38a8714f1 0xdc2ad80b31116 0xcc2aa84150a4a) (w 0x2ce0488527018e 0x25f44b380e31051 0x222a071c0c71692 0x4de46780f78006)) (q (w 0x158405980e30065 0x3d42e740e38122 0xd9c23d84770626 0x9cc2b9865503ee) (w 0x1a342e583611446 0x16dc3298b7d0622 0x1584071803705f6 0x149c063803307ea))) (q (q (w 0x38e03e80b30122 0x83c1398615006d 0x244063897d1052 0x2ac405140f58a4e) (w 0x25f410c80f482b3 0x38c09b850502b2 0x24406380a90166 0xda059c07d0066)) (q (w 0x4c4346897d0db6 0x31c054803307ea 0x1e8a071c4530122 0xb3434888df18b2) (w 0x114c04880a9106e 0xc019833b01c6 0xda07ac0b30066 0x4c61398579067e)))) (q (q (q (w 0x3d44be89671052 0x2cc229800f01c6 0xcec04880c700fa 0x25f41f980948167) (w 0x114c063803307ea 0x2dec059833b0122 0x2cc19d803308a6 0x105406488c2812b)) (q (w 0xcc5bd80090aaa 0x2cc19d8091018e 0x10541a6888a8013 0xd1404a85270aaa) (w 0xdc05c82cb10fa 0xcc1fa800907e6 0x38e0598091018e 0x158412d85b31051))) (q (q (w 0x23944d9888b03ba 0x15ac38587090832 0xdc23280e312fa 0x22041f9887d068a) (w 0xb2c04a800912ce 0xfd433e80b30316 0xcc05c8091018e 0x2df426d80368013)) (q (w 0x11bc3f484d9110a 0x130409982470292 0x2c6403e815f00e2 0x1c2436689b30a36) (w 0x121c232856b0e16 0x25dc4be80330172 0x19c42b088290012 0x293a04ac091018e))))) (q (q (q (q (w 0x13644878205077a 0x2df43d682d90846 0xdc17d85b70ca6 0x21f400489770172) (w 0x2541ca8091018e 0x25dc4be80c712ce 0x1ad204ac0910012 0x1d341558c1d0bda)) (q (w 0xbec2e182eb05b2 0x328c4c28201006e 0x19f44be80951116 0x244bb89670172) (w 0x2560198091018e 0x6bc17581cf0ca9 0xcc00480b905f6 0x2542e28091018e))) (q (q (w 0x15ec13487948167 0x26140598037068a 0xcc00489771946 0x31c04a855b1052) (w 0x155444540b38122 0x31c04a80b301c7 0x12c0d540958122 0x31c33e855b0aaa)) (q (w 0xa405180090122 0x21d2025c033012a 0x25400480330006 0x248c16640098096) (w 0x2541e780910152 0x215a004c0090066 0x1c403e404b82fe 0x28c05486da80e3)))) (q (q (q (w 0xff204ac0330122 0x31c04a800906e2 0xda059c5270122 0x259c4bb84f9072a) (w 0x31c004803307fa 0x1f2019c0950122 0x2614019804b0262 0x21fc2b288290166)) (q (w 0x2544b3867107fa 0x260048091018e 0xce62c85f70ebd 0x89c03e81b104b9) (w 0x19b40cc8236806f 0xee45d3894111ca 0x2aac1d083230e5e 0x10cc1e78ca311d2))) (q (q (w 0x12e55880b70af6 0x269c3938cef1791 0xf3c0048c63141a 0xf3c0bc40918aaa) (w 0x2433e804b04a6 0x12e21980910aaa 0x12c45584a71169 0x15542ab80090cfa)) (q (w 0x3646298aca8097 0x9e445a80090f4e 0x10cc02584530aae 0x13a025c0910aaa) (w 0x15a402580918ab2 0x15a405180908097 0xc2c3d2404b8096 0x1e9204ac00900fa)))))) (q (q (q (q (q (w 0xbf4375815f0f56 0x2404a84bf00f6 0x328c43b8053114e 0x15a402785c51192) (w 0x155446885571166 0x2ce2ac848d0826 0xaac37a845104d9 0x36a063c2310a62)) (q (w 0x25422940b38166 0x155c459833b050a 0x156c41c855511a2 0x2562ac848d0166) (w 0x23242e88b2b006d 0x20e404a88771946 0x104c2aa88d10ab6 0x155c004848d1166))) (q (q (w 0x2562b48559009e 0x114c4578b0d04b9 0x89c2b4804f0aae 0x328c3c940b38012) (w 0x24282849b056e 0x13c01884ad0166 0x1f400481b10ad2 0x2542e0855b12ea)) (q (w 0x2a0401b40b38ab2 0x155400480b310f2 0xde2b48559009e 0xdc45a818f0f35) (w 0x13c2ab80090362 0xde2aa85690ab2 0xc32059c8550b35 0x87409140db92e2)))) (q (q (q (w 0x28da07ac59909fa 0xa9c14f849502ba 0x31436280f50b3a 0x17bc22380db07de) (w 0x2412b8aad0166 0x104c2ac85570542 0x2542aa85c10ab6 0x20d4651882e81b7)) (q (w 0xdc25688271076 0x13c2ab80db0062 0x25d42ad85690ab2 0xc604a85550b82) (w 0xd543a283ab0a7d 0x2fac3648073065a 0x20bc2aa883b0826 0x253407d40378aae))) (q (q (w 0x2417487b10da6 0x20bc01b882d0846 0x114c17e855b0aae 0x4c142807d0676) (w 0x2cc211854505fe 0x104c01886ab00a6 0x2f3a01bc0950b82 0x1ad42f1822503ea)) (q (w 0xd541d5845f0d82 0x2fac3358073065a 0xbf44ba85550012 0xbfc009833b08a6) (w 0x14c05984230a8a 0xdc0b384130d56 0x1704018828500fa 0x1b343e64013812a))))) (q (q (q (q (w 0x33413386430e3e 0xba4233834f01f2 0x25d42aa85570026 0x14c059833b08a6) (w 0x6c411384130d56 0x1f401b81670012 0x2542e08031050a 0x1b0430487528027)) (q (w 0x22ac44e877709ea 0x1f421180370026 0x14c14284530166 0x104c018833b0d56) (w 0x156402785570012 0x4e04a85c10ad2 0x1f40fa80430c69 0x245446080c910fa))) (q (q (w 0x13c0048ca310ce 0x15a41fe85c10ab2 0x4c04a855b1052 0x12c00980e30096) (w 0xdf41ef80668063 0x103c370827b03aa 0x146c0d986d703ca 0xde18d807d0362)) (q (w 0x1e5406c86270d4d 0x119401b84bb0446 0xcec18d81af10fa 0x20a40188453110a) (w 0x4c44083fd0ab6 0x156402780950b82 0x4e02585690012 0x1974018ca890ee1)))) (q (q (q (w 0x15a402580130012 0x50410a80a4806f 0x1ac036828d0c3e 0x93c0d986e101a6) (w 0x89c18d851b0fc2 0x794274813b02ce 0x104c170801280cf 0x25601b807b097e)) (q (w 0x2404a830117f1 0xdc02985050026 0x2394677876e812b 0x246518bf90e5e) (w 0x24400980950a0a 0x14c41340918ad2 0x14c3ba4095905a 0x2394677876f006e))) (q (q (w 0x2fe4651872f031a 0x24403e8559009e 0x4c2b480090a0a 0x1c7447f83dc8123) (w 0x20bc009800919de 0x1ddc04885570ab6 0x1dda048c0910aae 0x1284113813b1266)) (q (w 0x1f44ba882f04de 0x22bc0cf85c50ab6 0x15ec01b85570012 0x2b8a052c0910026) (w 0x2a243af87690362 0x17442ac807d009e 0x4c2b480090ab6 0x24422980370826))))))) (q (q (q (q (q (q (w 0x3043c2404f814a 0xcec02780090efa 0x13e009809108a6 0x6c425680671151) (w 0x17444ba883b00fa 0x114c46585c50ab6 0x22d446180130012 0x104c2aa8557009e)) (q (w 0x24634d8067806e 0x1554027805310f2 0x164a052c6bb006e 0x1e0c064c2950876) (w 0x22a426d87250012 0x19c2aa804f014a 0xb5c14240a58026 0x268a06dc879154e))) (q (q (w 0xf5c1ea816906f6 0xd0c02e8a390a92 0x237c1de88d3158a 0x24435b86b511ca) (w 0xc6c33d88c30cfa 0x2a5c454805310f2 0x29436880090026 0x155c02788b500ce)) (q (w 0x4e03e80370aaa 0x19c2ab86f71169 0x13c2aa87a701b2 0x1554027803901b6) (w 0x4e009804b006e 0x4c2aa804f1791 0x209a009c04f12e6 0x2aac4f640379872)))) (q (q (q (w 0xcf41be854b00c6 0x271c3d881a119be 0x78c0ae805100fa 0x1b34004867d036e) (w 0x111423380548097 0x3c027c623097a 0x24d40af81851aaa 0xac441c804b0b72)) (q (w 0x23944d988ff19de 0x1c5438587090bc6 0x3e405483f5020e 0xcec04a8769105e) (w 0xdc4c6840500a6 0x20dc3c687450012 0xa843e080e70026 0x2d7c2d04055953e))) (q (q (w 0x141411284230dea 0x13c41a83c30c12 0x1804584405d892a 0xae439483b30776) (w 0x240467787850876 0x18e3b488390296 0x1d142dc89bb00b9 0x6dc0ae805080bb)) (q (w 0x114435a40518012 0x13c02e8935106a 0x271c03180510b72 0x263420280550ada) (w 0x1e343a2803700a6 0x7642b38837105e 0x39c07c80a90abe 0x2433e82a10f82))))) (q (q (q (q (w 0xfd40838a9f0026 0x13141e640378ac6 0x154634846080ab 0x9c42b68713129a) (w 0x18e60e873880bb 0x8140d184791931 0x18e4282807d137e 0x233c15b820d118e)) (q (w 0x241b2844f061a 0x1d6443a83bf0f46 0xea422a85530026 0x233c3c288cd00be) (w 0x21d41df877f0abe 0x4c07380090eb2 0x14b424a896e80cf 0x89403e86f502ee))) (q (q (w 0x83446386390a0a 0x5c00484550d62 0x4c3d188cf056e 0x8945fb409182be) (w 0x136427988c70a0a 0x233c1f5830d065e 0x231c2828154812b 0x8d423740a5919e)) (q (w 0x18043668a01057a 0x1b0435b8511146a 0x119415b845f1302 0x614052827d114a) (w 0x13642ca85990d2a 0x22c445d82530cfa 0x233c3c288cd0f46 0x4c0048875077e)))) (q (q (q (w 0x642052c42302be 0x30bc46340db8b86 0x25421180a501b6 0x57c048838f073e) (w 0xadc3c288cd00ce 0x100c2af82f9119e 0x2a400b80370012 0x158c458877f01f2)) (q (w 0x1d6443a83bf0f46 0x1f2033c0e70026 0x11d423d8167034e 0xcbc1c58c01012a) (w 0x24044668cfd07d6 0x214c19a88cf056e 0x21d41df80670abe 0x1dfc45887a30eb2))) (q (q (w 0x158c01b80130012 0x304620856c80cf 0x4240e0805d0c46 0x5c1c580190842) (w 0xcbc00482710152 0x24600480a900ba 0x2563a9818310d9 0x3e42af83350121)) (q (w 0xfac01b806701ce 0x10e413e84628123 0x24a44db8ac300fa 0x2433e82b716a6) (w 0x177c45e81b5117a 0x16d433c8009044e 0x25344a4867503a2 0x28d42f189b311fe)))))) (q (q (q (q (q (w 0x1c5438487130e22 0x24138880b0ada 0x17402a830d012a 0x24138856305f2) (w 0x3e405480370abe 0x2441f5806701ce 0x2401b80671982 0x111c222801880ab)) (q (w 0x1f402885b88033 0x33c0af843100be 0x19f415b81211a66 0x1c5451a803f0012) (w 0x3a02ec70911fe 0x16e4027893508a2 0x1e640f8804b00fa 0x19d402e879b0e76))) (q (q (w 0x178c4d988ff1292 0xa2c38a870b0e12 0x2a4405856d0522 0x2413880530676) (w 0x2a7c4c6855f080a 0x162407380f9002e 0x1cc4082842a8097 0x1c5451a85e31402)) (q (w 0x202c2b6815f0522 0x19f402885b9126a 0x2a401f822707ea 0x2634202805301f2) (w 0x9c40738017153e 0x1dac03e405f8012 0x230c3d388a900be 0x2402980a90096)))) (q (q (q (w 0x12e07380f90abe 0x1df402fc9cf00f9 0x34cc3df82cf02be 0x1ddc3af82b70ada) (w 0x9c412980130f06 0x178c4a440678012 0x22fc468805d0123 0xa5414587150f4a)) (q (w 0x19c025880b0ada 0x2413880530152 0x2a7c4c6855f080a 0x12e07380f9002e) (w 0x231c49a815f0f55 0x3e4028804f0b72 0x24044668053114a 0x243bf87a3056e))) (q (q (w 0x26342af88cf080a 0x4c0738017153e 0x13c046807c809f 0x1e8c45288cf056e) (w 0x157c025877f1162 0x242b1805500a6 0x2822025c0370026 0xab4159861d13da)) (q (w 0x24ec2c4837d0c76 0x2a4226815b19be 0x9c411383ef07d6 0x1f40b381e50276) (w 0xd8c1b78359097a 0xa8437782e505ce 0x6fc335879108fe 0x14c54f804b0d5a))))) (q (q (q (q (w 0x13e20583f50012 0xebc0f583f71679 0x72434e86650e62 0x4e409d82f30b8e) (w 0x1c4437d8713143e 0x336c38a8a3516b6 0xf541eb8271044e 0x1ae41a34051851a)) (q (w 0x18a4035802d076e 0x1444a481410176 0xf5c1ea8087051a 0x1c2c472867d0a92) (w 0x28d45ad8713143e 0x336c38a85e30b7e 0x1612028c271044e 0x2f2c324405581b2))) (q (q (w 0x14ea02ec8fb01b2 0xac19b406782e6 0x20ac00285ca810f 0x2dc30d81c4811b) (w 0x19a40f282f709b2 0x13dc36387c10ac6 0x4ec1b1836f06d2 0x2564e3807d0d5a)) (q (w 0x89c054899519bd 0x1acc20487c107de 0x13dc36389c7012a 0x25603e86ad05ca) (w 0xb92052c79f05c9 0x6fc22940e385a6 0x294199830f0676 0xa84252865081eb)))) (q (q (q (w 0x1c2c3da871681f7 0x3ec03e82750ae2 0x1af417486ad0cd6 0x4c42e80050d7e) (w 0x29617280f5014a 0xa8207ac0fb00f9 0x1c2c1ae84d90972 0xa82083c4330ad6)) (q (w 0xb9405281098c62 0xba433586b3020e 0x294071885d1766 0x274022410785ca) (w 0xeb4119835f012e 0x282c69f8437084e 0x12e42bd845709b2 0x2e415086bd0bea))) (q (q (w 0x1c2447f870b11ca 0x11a42b58713143e 0xb6c35481bf0cd6 0x1ea43578bb305d2) (w 0x294071885d020e 0x1e2c4c3404585ca 0x282c2c78437084e 0x15ec0e9845709b2)) (q (w 0x1af42fa84b9138e 0x11405c82a101f6 0x178c47288ff143e 0x1c5438587090e26) (w 0xb6c354866b0ad6 0x1ea43578bb305d2 0x217405282e5020e 0x294172810901c6))))))))) (q (q (q (q (q (q (q (q (w 0x25e07d866a808b 0x1b241f780a9132d 0x2174291870f0812 0x1ab435e80130276) (w 0x1f0c03e80450e8e 0x1e7a04bc6bf012e 0x4b204bc0970146 0x256415580f318ca)) (q (w 0x4cc2f1823f0512 0x88c65d89970e2a 0x19ac2e18097012a 0x4c42e82710d7e) (w 0x2560548009044e 0x120c04ec133132d 0xfbc054809509e6 0x1436384090f82))) (q (q (w 0x19ac004801310ba 0x1f204ac6bf008a 0x297400f40a5897a 0x1acc2b58713129a) (w 0x156439640e3812a 0xdbc04a85a301c6 0x25c1b483630d7e 0x25e0518406812b)) (q (w 0x17ca071c39f0ef5 0x9bc69440fb8586 0x42620882fc820f 0x277a098c5570d11) (w 0x9bc1c94137899e 0x55625380a28293 0xbca070c42701c1 0x13741ba41598272)))) (q (q (q (w 0x2e33e800a82b7 0xf82065c0cb03fd 0x88c03e416984de 0x5de258807c82e7) (w 0x1f20bcc4a500f9 0x1ec03e417f8956 0x1de03b807c80f7 0x1f203ac07500f9)) (q (w 0x5f403e417582ea 0x5ee0bd807c82fb 0x1f20c1c1a300f9 0x62c0c3407d8352) (w 0x55e0c58156830b 0x1d9a0c3c18b0985 0x24a42df82ad0566 0xf4c1408273044e))) (q (q (w 0x28d42f188ff129a 0x15c438a87090e26 0x1e442b386c904e6 0x2541fa82db0d52) (w 0x12b442e86af0dde 0x19ac25781770932 0x63619484808317 0x55a0c8c55910b9)) (q (w 0x55e23e848103be 0x6660c580450012 0x21720cdc17300f9 0x632075c55901d6) (w 0x6440c580450f96 0x67e13a8008831b 0x3ae0758191031a 0x636205807b06b1))))) (q (q (q (q (w 0x62c0cc80eb0d5e 0x632075c2e7008a 0x19ac02286af014a 0x2941ac418b85ce) (w 0x10ec05d418d80f6 0x15ac6ab87088323 0x2394677801e8333 0x1b0c13a856d0e16)) (q (w 0x7a0d0c0950ac2 0x7e3808095153a 0x1aba0c6c4110319 0x3d4173818d003e) (w 0x1d8a0c6c0450cd6 0x1c2436689b30992 0x1ab42b687150e16 0x9d400f86af00a6))) (q (q (w 0x7e36387c1031a 0x8ac016809f0321 0x1c5c31682450aa2 0xf6c04a813b144a) (w 0x6840cc86c88323 0x1140ab84990dde 0x63433580530d5e 0x1ed40c84157803e)) (q (w 0x1c54385861f0bc6 0x9d404a88df0ade 0x6340ab86ad003e 0x240c68275194a) (w 0x126424282ec803f 0x4bc05c82a10bea 0x10cc00186c701d6 0x1acc04a80450cd6)))) (q (q (q (w 0x1ab40048275003e 0x4b4020800a808b 0x1f040ca851d02d2 0x187c55e864103aa) (w 0x1c5438580b7015e 0x1b1c21985731456 0x9d4022813b03f6 0x7c35980950d52)) (q (w 0x8ec64240418012 0x10cc4a081c31496 0x3ac3568af705de 0x1b1a022c0950316) (w 0x7c35980450006 0x19ac02080f50012 0x7c009885c803f 0xc542a8809e803f))) (q (q (w 0x57c02a4041847a 0x1cd436f83f0808b 0x34208830480ab 0x40358660812b) (w 0x1efa000c61301a2 0x1c4025406b856e 0x1c605f801e8097 0xfba04fc07718a9)) (q (w 0x10fc3c440af8612 0xcd400c859a816f 0x11541d38d6a8033 0x66279820b0032) (w 0x66a025c00d0095 0x5e403e40b982f6 0xb44a440d182fa 0xa340ac402d805e)))))) (q (q (q (q (q (w 0x178c51a899716ca 0x266a017ccbb0e2a 0x10bc0c140eb851a 0x13a409f846e81eb) (w 0x55e1ce8538825f 0x9d405a84351a19 0x29405c41698276 0x14c453407580ea)) (q (w 0x1a0bcc8770173 0xa9c091400784e2 0x13cc1cd85368247 0xa2429b88a882fb) (w 0x1c2c4a083e7190a 0x62e13888791976 0x29403d809d0711 0x2462984350316))) (q (q (w 0x13a04ec78302e6 0x1cc2027c07b0212 0x7c0af809f019a 0x62e2048a9f0306) (w 0x2fc1df8b0707dd 0x18403b801f0eba 0x1c4c51a8a1f0316 0x13c43c8cbb0e2a)) (q (w 0xe444584090096 0x5cc2b3883b013a 0x12640be40398012 0x5c00f40618416) (w 0x24a2008c01b0022 0x22cc41c87a5056e 0xc74437401791a2 0x20a4001882a8037)))) (q (q (q (w 0x2760e68a3c80ef 0x13fa0becc1d0eb5 0x8c4cb418b816a 0x8e0168ad3004a) (w 0x21a44a68a630c19 0x157c2b580030e26 0xddc1ea8356804b 0x2fec3d081f90be2)) (q (w 0xc6c42088810f2a 0x1c4c4a688df10ce 0x21fc43d856b0e12 0x96004855f004a) (w 0x28a20c6c1271859 0x646219894111ca 0x157c3b984490e9d 0xc2b58713129a))) (q (q (w 0x656012833b001e 0x1c4c4a6834b08b9 0x66e510874c8333 0x66a0d0c4db0191) (w 0x15ac0cdc713129a 0x654012833b001e 0x25244eb8266832b 0xe2403e813302be)) (q (w 0x89c138807b0816 0x10940a584408347 0x52e181807b0712 0xd405182710065) (w 0x52c65d870911be 0x157c01a80a30052 0x5cc01280a50a4e 0x68a019c561032a))))) (q (q (q (q (w 0x15b438a8a350bc6 0x6540b98025014a 0x52e019882904e2 0x1ec03e80450f29) (w 0x52c43d8cbb0e12 0x6540b98025014a 0x1584019882904e2 0xce2ae80258012)) (q (w 0xa6014855f0655 0xca022c46b0eed 0x6642b940298052 0x288423587388297) (w 0x9d42b98713129a 0x17dc3be41958066 0x9d401481951192 0xc641a440298066))) (q (q (w 0x7b2032c3af00ca 0x58432d82090566 0x15cc38a8a350e22 0x220cac22704ea) (w 0x66c2b940298052 0xcc442800904ea 0x50404d40298052 0x15b438a85e3044e)) (q (w 0x97c4a4419984e6 0x59c067800b0272 0x178c30f89290f0e 0x28d4113827302ca) (w 0x303c2c588508017 0x199c59c8007064e 0x1894315815900a2 0x1e1c0fc8d1507f6)))) (q (q (q (w 0x6540a8833f1a1e 0x1bec38488df01b2 0x16fc51a8b5b0e22 0x9d42b787150bc6) (w 0x2ec0174195844e 0x1c5451a822716b6 0x1ba05dc2750ade 0x1bc5a3419b8272)) (q (w 0x149c2af803480df 0x16fa014c0030052 0xa345b941a3844e 0x10609d8040834f) (w 0x6a601485a50c15 0x67c0048a910f0d 0xcc38a8a350052 0x158441481a910f6))) (q (q (w 0xcc0cf887f0ae6 0xea014c55d0052 0x1942e94033852a 0x2dd42f480ab0c52) (w 0xa5421d85350192 0x42400f403b91ca 0x67e062801e80cb 0x5f6389894d02f9)) (q (w 0x202a0d4cc3d0ed1 0x1ce20d5c997168a 0x25342308a5d077e 0x139a0d7c56b0e26) (w 0x6bc2b58713129a 0x5d424a41af893a 0x6ce46c875e8363 0x151c08741b599de))))))) (q (q (q (q (q (q (w 0x43e698850f062e 0x6de11f8b770481 0x76668801d1205 0x51a0dcc19d01ad) (w 0x9a0a3c6d90e5e 0x1520ddc1e50fa2 0x52206bc22501ae 0x22d441d88a908ca)) (q (w 0x6fe2e18c20837b 0x15415883b10371 0x23fc2828465044a 0x137c0f380d680ab) (w 0x334435a894d0b06 0x11841c18a4d040e 0x12c03840d78a0a 0x221c5dd8575191a))) (q (q (w 0x108c52c807187ea 0x70e2af88ce8373 0x159c41b87a30616 0x6e446385631162) (w 0x170c2118c20838b 0x11940a488368393 0x158c17488b10ace 0x2eec2ba83eb0152)) (q (w 0x296421183f5110e 0x7140dc81c9114a 0x35a0a4cae5119a 0x4c0a440fd81fa) (w 0x13cc66e8cfc8293 0x170c0b981bf02ee 0x9b40d882d882ef 0xa4c31241b18022)))) (q (q (q (w 0x4424a41b9851a 0x716008884e837f 0x188a0e4c01112d1 0x4410541cd8022) (w 0x74e00886c4839f 0x18206dc01101b5 0x4400c40618022 0x6606280ae8023)) (q (w 0x221c0258a9f00c9 0x53a032c07b0816 0x158c458850516a6 0x117c35a88ff0f46) (w 0x231c0a181c30292 0x21c409f8088815f 0x190c32486cd0c0a 0x60c0af875904d6))) (q (q (w 0x27c174803d019a 0x2f441f7802109aa 0x33f445282b703a6 0x12c03881770f46) (w 0x1dfc42d88bb02e6 0x221c5dd8227015e 0xc1c452402187ea 0xf622381bb07d6)) (q (w 0xb2420280e30a81 0x13cc05081570b36 0xf644528019039e 0x1cb43d182b71252) (w 0x8340108b29007a 0x20dc057877f0b86 0xfd44438bbb1162 0x233405e8cee8043))))) (q (q (q (q (w 0x8641b877f0042 0xdfc04085491a45 0xf94506810101fe 0x250447f81190236) (w 0x1b0435b86b50c02 0xf605a83bf08b6 0x8d41148af91149 0x170c3bf80b50512)) (q (w 0x33c17888ee80e3 0x9041f28c8502da 0x178c4a0826304ca 0x1c436086b7146a) (w 0xf422d82910516 0x1e8c15b8759077e 0x2bc42d88bb0292 0xf63bf80b5044e))) (q (q (w 0x15340b6831f0925 0x25542368a0d0226 0x64439186b70db2 0xf4466829519de) (w 0x1dfc05a88bb0292 0x22c441b88750042 0x131a010c5630386 0x159c010403d99fa)) (q (w 0x18a40f181888043 0x3fc07c85d30d1e 0x46406680d5019e 0x1fc30185ff10b2) (w 0x18d431e80810106 0x1c611382430bfa 0xb640ae800d03f9 0x1d6403882890a6e)))) (q (q (q (w 0x19409183db016a 0xadc48088cd0b86 0x22ec42d8149106e 0x5cc1c4813300fa) (w 0x233c3bf80af014a 0x84205807b0f46 0x1e8a032c55f0ace 0x1fe4948071856e)) (q (w 0x1dfc02988a507b2 0x1fa041c8370042 0xa24390863511c6 0x2d448288a50a6e) (w 0x2bc3bf8083110e 0x2ca441b88b1119e 0x1c84443407f80ca 0x1ca445285e300a6))) (q (q (w 0x233414a8cef004e 0x1dfc41b8b2900fe 0x233c03288b10042 0x862b1855f0ace) (w 0x9e06a80cf0b99 0x28d436687370205 0x19fa032c2650c86 0x4c010407f856e)) (q (w 0x5cc2e181b08043 0x1bdc2ae88b08107 0x2be58f87a28143 0x237c47f8565106e) (w 0x328c45884610d6a 0x225c46383bd119e 0x225c05088750042 0x28646388750042)))))) (q (q (q (q (q (w 0x110a05ec26f031d 0xf5408f898701fe 0x12241d8816b0c0e 0x1cdc1dc86cb0dea) (w 0x14bc02d85051916 0x22c42328c5701fa 0x142405188bb10b6 0x28843ac405b856e)) (q (w 0xadc44b89cb0d6a 0x29dc20040c58f46 0x9ac16385ad02be 0x35647188df11fe) (w 0x38e16b82d10b3d 0x4c40ae81df065d 0x18242118d0b01c6 0x233434680530eb2))) (q (q (w 0x5fc06a86b50042 0xadc1138897118e 0x16c01080a10f46 0x225c02988a5118e) (w 0x233434680a10f46 0x137c0eb405b8042 0x44411c81cb01ab 0x180c08f88fb0112)) (q (w 0x632044c0b111c6 0x2e6c23884df0472 0x22415683ef05d2 0xaf405480ab0162) (w 0x1b0435b86010d9a 0xf0c059842308be 0x1e8c45d885b0eb2 0x2334346877f044e)))) (q (q (q (w 0x8444b862111c6 0x229423289b30b66 0x1ad43044089918e 0x2cc04487590846) (w 0x233c493855d1162 0x104402988c700b6 0x84466868d0142 0x22ec0a180d680b7)) (q (w 0xcba044c053114a 0x1824296842309b2 0x1bd435a87590786 0x22c4044867281af) (w 0x231c02d88370aca 0x84466868d0142 0x1c42ae88ce80b7 0x238c3c382651162))) (q (q (w 0x89c13781070c6a 0x1a340508053114a 0x1c602d8021119a 0x1d641e18211018d) (w 0x141434680950e92 0x125c1f740c79162 0x19ac0a380bf0d9a 0x31c03c80730e92)) (q (w 0x229420888b1030e 0x8434688c700a6 0x19cc063c565119a 0x28402d8071106e) (w 0x1ad460e875880b7 0x28643a89cb00e3 0x3bc07680f500f9 0x6fc041817501e2))))) (q (q (q (q (w 0xaac15b82d9106e 0x1e8c0b985c30142 0x574386809e8143 0x4a40ae40e38246) (w 0xe2407180d1012a 0x284208807b014a 0x5cc2e188970b4a 0x286010868d02ee)) (q (w 0x18dc36e83b50125 0x71c18d85d90d46 0x225c42d88750256 0x25401e815c8127) (w 0x1ec052851f0712 0x233c2ae88b10126 0x5dc452877f0142 0x149c010868d02e6))) (q (q (w 0x2f43d1403d8b86 0x4e405882428127 0x178c46f86ed11ee 0x18dc36086b50636) (w 0x1d643bf83bf183a 0x225c293885b10ea 0x4843d140a18042 0x41c31a88e311fe)) (q (w 0x1a3402988a504de 0xf1c5aa40bd8042 0x1f142cf8b5708ce 0x1d2407c80bf003e) (w 0x1a3420880530212 0x61413640d18042 0xfb439f81c1057e 0x3cc077885d014e)))) (q (q (q (w 0x1044068807900e6 0x20dc2b280210d1a 0x28605080bd00f3 0x276445280530255) (w 0x2ca43c3864907b2 0x1dfc4588561106e 0xf405088cf0aba 0x2334346805b0b86)) (q (w 0x278c467405b8042 0x4ac46f80708143 0x3182038c02110ea 0x8444b877f0876) (w 0x364542405b80b6 0x2bb444b40bd8f46 0x22c438d80d18042 0x233c43a88c71946))) (q (q (w 0x3b60108897017a 0xaac2b285ed1161 0x20dc60e80830d6a 0x3b43d180d90eb2) (w 0x33446680bd119e 0x8444b887500b6 0x1d6421d89448107 0x233c3c7877f02be)) (q (w 0x20dc06688b113c6 0x1594010889701b2 0x20c3d180d9106e 0x16c010889710ea) (w 0x315c47f80d68107 0x231c45882ab0a0a 0x5ec03a856504da 0x2fc06c885d106e)))))))) (q (q (q (q (w 0x233c19c80f90f46 0x28c05e868d122e 0x3340108897119a 0x28206bc07b0676) (w 0x1e8c06c88370ac2 0x8444b808301ae 0x328c3e9408380b6 0x21d44638897119e)) (q (w 0xefc4f587d28143 0x20dc036c75900da 0x16c041887501a2 0x21d2068c021112e) (w 0x31c41b406d80da 0x225c46787a301b2 0x55444340ed8042 0x9bc3b688a500a6))) (q (q (w 0x34404188bb10b6 0x1f4a077c021112e 0x164438e88ff1556 0x15ec077883715ca) (w 0x20c02d88c701da 0x34b2076c8cf01a2 0x7340e4826d0302 0x136406d40ef898e)) (q (w 0x117435b86cd190e 0x108c67e83c70fa6 0x4ec06c883701de 0x14c19c88a50f46) (w 0x2334051868d122e 0x8444b833b019a 0x233c5728bd681df 0x20c02d80ed01de)))) (q (q (q (w 0x2f444b408381a2 0x16e041805b0042 0x118431783990d69 0xef453484390852) (w 0x10a415a801c8107 0xa2c14880830872 0x22ec42d877f077a 0x8444b88c700b6)) (q (w 0x2ba00ec875119e 0x285c35a88df11fe 0x8444b88c7003a 0x233200ec875119e) (w 0x2bb401e4083829a 0x740418021112e 0x72200ec8cf04a6 0x23342e182d91782))) (q (w 0xa543bf408382e6 0x20dc0508083015f 0x8402d8289003a 0x225c04988ce803b) (w 0x20da041c01d0042 0x225c00e808300da 0x1d8042 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,540425229171115893879144230902156354723871),(1,8120885333),(2,139102516093015),(3,544968543952085028),(4,52),(5,71946919705895034814483257532501794847),(7,16107044936),(8,42540448223627141565834398276957937799),(9,249),(10,9372085500763611988040),(11,767599600444676240517840150569),(12,125908578640005),(13,202326247276651),(14,1144050658216706101),(15,9798992004),(16,14429388853),(17,812181757523940799511748059141),(18,1148544363044741160),(19,14647012062339440762884),(20,17114497145),(22,11363739322896838205445),(23,170161290184056315065168550072900196139026),(24,954832948380205109),(25,4612235524106139115549),(26,140202094755926),(27,7969961830869527199798),(28,76776124683515965779943464),(29,312066407754212780309746636071009801616859302895788036),(30,76473708761119339688820758),(32,38094200269642665573419764360568516571852700033065),(33,15237582624166085320745),(34,1035894441594495032),(35,107602810147447198309589033),(36,93696215411453565665189895),(37,972895731307307048),(39,7933059328924776325160),(40,1393961290351249271869179787538116998861234204),(41,15369674953),(42,39099774403439946965206969528390857974024329560095),(43,15237834833441799725129),(44,51510140682737276699028744038772883478),(45,136347495399477),(46,26296424225115143793795086),(47,1085478022256066600),(48,1153060609002889445),(49,23622918172),(50,172882219789963998170519936953501165543446),(51,49187399172077680070286258318508105764),(53,38387859393793700508655647),(55,20106033908402108520542733054332944388),(56,9150485846463022014486),(58,1085478023396909096),(59,963886880704634934),(60,5192923331156999082989631545188393),(61,13490004008),(62,1044931881714384936),(63,38386789333992799060877334),(66,14647106643980540108804),(67,3099219652964123844614),(68,5030565004915558286259948205031464),(70,1139528365683712054),(71,4686017978109652295711),(72,15975425333627510358036),(74,70126184003809830262341765),(75,68177841971287),(77,51177732271744540592822693277680771078),(78,1657386790648520749),(79,972894627567804456),(81,8322211925),(82,132506789158952),(86,17614340000011127101951973209923690502),(87,1116961435118182453),(89,77380587588826833874518229),(91,309521582963605150555464507412),(92,1135024217575620708),(93,1393961289187789402338502962178493801658728452),(96,16107765841),(97,1585403416330248284),(98,74961296594593687477346326),(99,5030631853679745763662294073909289),(100,1711436585125715997),(101,8458299659199629918006480000688169),(106,1072090229902055976595097944076),(107,74960816965736968120238103),(109,1139543212715278543),(110,17113636966),(111,4464494902046164852741),(112,8389492827),(113,2854841154338171726537830150706087921742946344),(114,100615448461398),(116,940940819941210057763899949085),(117,11363757331797856657428),(123,1144030862041358423),(125,1139537163924963430),(129,7748761920290473484528563232473119),(130,93091014604860055328366597),(131,11363649245956488470569),(132,14295834757),(133,1139536064412590180),(134,9335034389929716252819),(135,115457101791183993473409080),(142,4416064799278120771187452292907041683348176900),(144,115463853326510728799313942),(146,126035128934836854311002157),(147,886458763679823073326479589383),(150,4464391319804625461286),(151,13134644785966536368173),(155,277332120254960645426268094510),(158,13577366650331427348521),(160,130868286256345334082248740),(162,37783396366866407129153565),(165,954863184681304118),(168,93694961019345754533568543),(169,139102583947292),(172,51509734987502575441508606129801043986),(173,911231467481404650877782196265),(178,93693817303195486557298695),(180,4464566976132877197341),(183,10846928735012546469894),(184,419245489656327940694835022077740082954246),(185,16174686248),(188,1135024212408041544),(189,100616522227752),(190,207274854285385),(191,128108608430120),(193,792724804889280552),(195,9150666052579048063017),(197,563016479579480093),(199,572004985190408223),(201,11363757331797856657444),(202,170161290326080233382468159212372143448095),(203,89463204128345290686382087),(204,2454434025279486026118708108435462),(205,178279385437004310549113151494),(206,1657386790648406055),(207,117107988775046),(208,14020088508101865938973),(209,93091900048576693099929641),(210,138554572243065),(211,1711436584052023349),(212,100063947726902),(213,2515318404380988484423327835979796),(214,812186592452325406393152118854),(215,14228717689),(217,1720444885032951836),(218,14095023909999875645493),(219,51177793118972444890362744494667038740),(220,14610384314609596538926),(222,5152301560661082462976688659963924),(226,70125667436412475209220228),(242,3984960646211910934569),(252,4464503917491891118111),(257,13208377720165357707305),(265,7464206541842064321420503518871568),(266,33853833920188962826453008),(268,6752080354658409570391),(271,583966582812657681413605243471072804134965),(274,1860056472676524070),(279,67797889734451844021960479879211876418),(296,9445872508401712857260),(300,1711561380836884557),(303,10920724715757725982725),(319,1032478867289171909012273487901),(327,193521630543951),(338,963840147634962485),(344,210015244214303),(349,117661972242518),(353,1139537163924217958),(378,76774685319492786333327410),(380,17047478477),(402,1720444884026253343),(405,77078356016770753403199529),(414,93089354384378223936118804),(416,1585317651268804617),(425,1144053407936053374),(431,15053020595190753755202),(438,25569468472),(441,1031444175731146949),(443,2883661),(448,37783396389383304949039133),(450,139102583947280),(452,1044931881580167208),(456,140202094542902),(465,544994385696587814),(466,139646433468537),(480,7464738912278545694688134027354129),(486,1144024264971624569),(495,8782545832198088725157469804109853),(497,15237834846087794270311),(504,14094924830807268581446),(527,18740416487088477054386198),(534,188022595969094),(536,421971238626495623837783361260723659489286),(549,2150098843603716459575852614696964),(565,66526158192669),(569,1603336998922854436),(582,138552828133500),(583,66526628151352),(604,1085497268072390820),(612,8783169831047500055721520677691433),(613,23622967313),(617,139102583947294),(619,1720444885033148487),(630,32704555895081564170815726277061713687105902002180),(631,13429734148748914294828),(650,118761551200377),(651,7821991492239919349815),(666,15385147538217069944852),(667,139104396026044),(670,262471398731796003369947332637),(699,2576145827664243249198766473297964),(727,4464503913093844607007),(733,2576175541247500647363036500647989),(742,1787965337157812228),(746,1842008532686258180),(748,50033617772566),(750,11437526295343385714710),(751,8620910540316525219484444471476271),(753,3547445),(757,15385539390422146252853),(772,193521630543889),(775,8620969961438410917737639629439023),(776,89462761406485872389701668),(777,3252519),(779,3350823),(781,140754468831293),(783,3547433),(786,1783483730447679532),(789,1842030525603495980),(790,1032479775422526773471734046761),(802,846777284107077443972833001476),(812,27039163081117694591207198538888223282490434011142),(815,10920724719606218006533),(826,25637666923),(830,67),(838,1139547059529613432),(839,116558232870965),(846,911160443089407703726965514281),(856,139652943814862),(870,3416421),(871,193528408490057),(881,6936846558568128991572803021537352),(893,3481969),(894,193522435727433),(897,77380587593325485431103688),(898,881506399244252696448139075604),(912,93090424327065744735379485),(920,11437526291494960676886),(927,14832582811),(933,1531274456545533971),(950,37783101282014371540017193),(963,93695551301644764466978838),(983,11437553313092724973609),(984,13134545706772720951337),(987,207272303837257),(990,13208364209366475923529),(994,1139514621855711367),(996,117655865049161),(999,139650258681942),(1015,93696437038111870624899103),(1028,126458266435638),(1029,544968543952085012),(1062,141299526451350),(1118,210015244214327),(1132,1720444885032951839),(1135,3383639),(1138,3416445),(1149,93694961032856553415680031),(1151,3383679),(1165,69827377963070),(1167,140204712886460),(1172,11437445230550093045801),(1184,3416405),(1188,11363739315200122454036),(1190,3514721),(1219,262470492037476332793191841836),(1224,28135088598328521798953154800358904207786746552338),(1225,23624130640),(1231,11437373169657520111635),(1241,3383655),(1243,210015244476478),(1277,11363464596172743024676),(1280,11437260579666835972134),(1286,1531270608053510173),(1295,3514697),(1296,23623245841),(1306,3547447),(1316,12618716929997757128759),(1326,23623016477),(1333,1080933737073991735),(1348,69827377405981),(1354,544979540276445192),(1358,563016478773977105),(1365,1720444884832100455),(1367,2150128559605231334346751075393563),(1378,1860043276791914534),(1379,1540278906819895315),(1391,563016480049487932),(1397,66526292623382),(1404,1153060609002873020),(1407,900789752851660853),(1428,1116992766971650089),(1429,1135007169977704471),(1436,15053052129185043718210),(1443,4464364293807875080200),(1446,1153060605445120093),(1449,1720444884026318879),(1451,77380587624847383616520312),(1453,93694961005834405560000519),(1462,208924121587772),(1470,140204713017532),(1471,307042983687519092713074475052),(1474,118209714831414),(1486,14611406631725815054365),(1489,1157525168114761782),(1491,15089819494550180372486),(1502,1135026967362052244),(1512,8412688192242478907524),(1517,2883805),(1518,193522435727377),(1528,574473094970082794893887996036),(1532,210015244755054),(1533,23622967369),(1535,93091900341310668878880788),(1550,23622918161),(1565,8121098257),(1566,8389599261),(1571,8120868893),(1575,8121098313),(1594,55313042283380487756636233),(1595,8389599317),(1603,1603340847884836900),(1629,206716306645045),(1647,93091014604860055328464916),(1655,1711437685778194461),(1656,14020088513049064284205),(1663,103374594950220451957587975),(1664,262463237855265752723526688774),(1665,66528037380152),(1669,120960574890117),(1671,188022595969046),(1674,188022327271443),(1689,13909417022818296979494),(1690,1603336999258267693),(1694,23623344213),(1703,17614339905927684190041041413173665798),(1705,1612356293946564646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1e8c45880d900e1 0x225c2b088370aba 0x15da00ec01d0042 0x18240ad85310852) (w 0x231a036c2110786 0x35c01088cf018a 0x2244584071803a 0x233434688370aca)) (q (w 0x233c038801d0042 0x45420f4071918e 0x9bc06c82b700fe 0x31c00e407f844e) (w 0x192041c071119e 0x2ca411380d9056e 0x1c409d8083106e 0x225c463885b119e))) (q (q (w 0x1a3402988a50f46 0x19600e8021119a 0x1d64324894d0c11 0xb640af82ab04d6) (w 0x108c463807b0306 0x9440ed81df123e 0x158441b8b7d00a6 0x1c6466868d0b6e)) (q (w 0x2ca41ef86c10185 0x20dc11380d900e2 0x247c3bf84230ac2 0x1a3402988a500ca) (w 0x16c14488bb119a 0x8444b88c7003a 0x19602d80af0f46 0x19400e80d70079)))) (q (q (q (w 0x22c557403d919a 0x1fc20f805d0776 0x1d6406c82b70522 0x22ec42d87a30efe) (w 0x1942e18b57071e 0x2334346805b0512 0x89c0108897119e 0xf403c803d04de)) (q (w 0x233403285c3003a 0x22c40f28836803b 0x2df42ae856109b2 0x14dc452803d003a) (w 0x19402d8289119a 0x67a00ec05b015e 0x34041204021817e 0x4c00e403d847a))) (q (q (w 0x1e940c788388027 0x16e0d78012803b 0x9d411381b71251 0xb0c459405d8026) (w 0x1e04002877280cb 0x2ec0288ac680e3 0x19f4011869d0076 0x237c38a85e30e16)) (q (w 0x9d43898a1f0e12 0x1c4437d83bd027a 0x2022011c0130ad6 0xd444d403b8ac6) (w 0x1465c2882a806b 0x1e645a855f111d 0x1fe468855f1131 0x11e26684d1008d))))) (q (q (q (q (w 0x1e9a041c4cf17f1 0x20e2044c7970abe 0x744048408b811a 0x4c2b6880b0e2a) (w 0x9940248086811b 0x9c411382af0326 0x10b411740918026 0x26cc46f8003035a)) (q (w 0x15ac3898a1f0e12 0x18ac336831b0026 0xd0c1a083488127 0x19f404983b5086e) (w 0x15ac389894d143e 0x2232049c31b0026 0x20aa050c8a90abe 0x157c46540af802a))) (q (q (w 0x5441440bb912a 0x2fe00a882c817b 0x169a04bc0971121 0x30e28881631aa6) (w 0x316434855f10f1 0x31e3c1855f0ee5 0x346472812519e1 0x187c31684730081)) (q (w 0x1c2c36687150bc6 0x4ec2b7870911be 0x9c31240d78026 0x8f4043823e804f) (w 0x158c2ae889a810f 0x3be2ae88d081db 0x3c600980ed000a 0x237c51a8cff0c89)))) (q (q (q (w 0x8fc11e802b0e12 0x1c542f18271044e 0x514015c0131976 0x1a454a40f38026) (w 0x1cc2034c013077e 0x9c406c88fb1a9e 0x4c65d8715146a 0x28d4113827119fe)) (q (w 0x32ec38488df0e2a 0x51407ac75f0026 0x4c079828d0526 0x3c424383db01da) (w 0x3b407881450ef2 0x1de407a40ed8026 0x5140798293051a 0x1e0a078c01307b6))) (q (q (w 0x3bc0098c3d0aba 0x1f3a077c013000a 0x3b407780510aba 0x63c0a2875e81db) (w 0x74077c01304e2 0x14076825304e2 0x15943b440f38026 0x3d60768a8901e6)) (q (w 0x3cc07a85651071 0x6ca079c013000a 0x4c65d870911fe 0x4c138803301da) (w 0x1c207ac0ed0af6 0x3f600980f50ac6 0x10e45fd81ef026d 0x2d4c22e8a01136e)))))) (q (q (q (q (q (w 0x28d447f894d056e 0x1c5438487130f2e 0x9c433e88691976 0x3f42b185270026) (w 0x3f624380ed01e6 0x21a444a8c4f0025 0xfb207ec0fd01e6 0x32ec389894d17b6)) (q (w 0x102402580210026 0x38c1c440fd81fa 0x2b2071c1730b86 0x40c0248d330a1a) (w 0x1e5c15b8b530562 0x1c2451a86cd11fe 0x3c2b687150e16 0x2234448889901c6))) (q (q (w 0x14c2b1807b02fe 0x3d407e833b0822 0x121c33e825304e2 0x3cc00980ed0b4a) (w 0x2b654487688093 0x3cc02485651055 0xee02484870076 0x9c401482f51115)) (q (w 0x12601d8013044e 0x23fc38588e50369 0x38e0098cbb0e12 0xec02d40ed8092) (w 0x33bc00e879681e7 0xadc16c875f0b86 0x27ec50082890556 0xe2403e813302be)))) (q (q (q (w 0x28d4138825302e6 0x1c2c47287150bc6 0x145a00ec0131976 0xec02482710146) (w 0xe1203ec01301da 0x1c4c4a684350c12 0x12400e800f1976 0xcec009807b02fe)) (q (w 0x21ec076848d01e6 0x12340a9803b00fa 0x762b1803b01da 0x7401d85651051) (w 0xec15d80130006 0x1dda00ec5630026 0x7400988b3028a 0x1260fc80128077))) (q (q (w 0x32ec389894d00c5 0x5143b78013028a 0x1243d2407d8026 0xec03e88770636) (w 0xd201dc013000a 0x4c01d80c5189e 0x7407888b28077 0x261a03ec013000a)) (q (w 0xc84097854904b2 0x25345758d0f055a 0xacc36688e511be 0x119406c85af0092) (w 0x1de438587090e26 0x5142b787750ebe 0x28e00982710cfa 0x34542ec83771321))))) (q (q (q (q (w 0x1242f188df129a 0x1e0438a87090e26 0x25c05c87a51656 0x1403e80a31976) (w 0x89c009827104a6 0x2ca024c03b00a6 0x68444c85b71326 0x1dcc293874f0786)) (q (w 0x1c4c472894d006a 0x226c050856d0e16 0xec20880530092 0x3e201dc01304e2) (w 0x6a400940498042 0x22c2b088d080fb 0x2ce61e80128147 0xec03e85610749))) (q (q (w 0x4c00280a30026 0xe4444d407d8076 0x2b201dc03b00fa 0x1e9203ec03b01de) (w 0x15b438a8a350fde 0xec03e808b04e2 0x18a03ec013000a 0x1c4c472894d19de)) (q (w 0x21b4009856b0e16 0x31d457f40a3803a 0x122051c0130146 0x29403a8095038a) (w 0x1ddc10c800f0093 0xcec208807b1512 0xec009801d0146 0x1ec024407580fa)))) (q (q (q (w 0x232402b88770822 0x1942b582190e12 0x74002807d00ea 0xea024c03b0026) (w 0x15b203ac049054a 0x9c402488690f6e 0x4fc013407d8026 0x26c08282b10242)) (q (w 0x183c09387730f2e 0x28d42f189b311fe 0x15b438a87090e22 0x1f4029888d08ca) (w 0x4c33e8271044e 0x7444788910076 0x1f2443440278092 0x2d3203ec0130092))) (q (q (w 0x1f14304852d109a 0x8435a86f502f6 0xf0c28280f907c6 0x1b3437d8054812b) (w 0x1adc35a86bb129a 0x394685842308be 0x1e5c3a783c3012a 0x14c03d888d015e)) (q (w 0x22c03e833b0822 0x223c03a8899004e 0xec2d280491122 0x2922013c01d0026) (w 0x20ec65d870911be 0x7401380251116 0x3bc03b403b8026 0x12601d80270026))))))) (q (q (q (q (q (q (w 0x22c138818f09a5 0x4c01d8049091a 0x9407b403b804e 0x126009801d004e) (w 0xc02480270061 0x15c38440318026 0x19410c80150ad6 0xec0248031091a)) (q (w 0x4c00e8027004a 0x21ec0c58772802b 0xc60098027002a 0x87a01dc4d30919) (w 0x21ec012889b0cfa 0xc4246801d1122 0x9c00a8cbb0e26 0x30741c240498026))) (q (q (w 0x2ce202ac013015e 0x1604026816f0c2e 0xfc411283250426 0x1542828a211556) (w 0x253437d87970562 0x1c4c38889b311fe 0x226c33e856b0e12 0x744478891004a)) (q (w 0x1240138015091a 0x17a00ac0130062 0x1ac500800f02be 0x15b438a8a35056e) (w 0x1ec19d801304e2 0x540278012804b 0x49c01685cc804f 0x1d2c2a683e50c4a)))) (q (q (q (w 0x283405a808d0516 0x9c3ca8721086a 0x177c012879d0ebe 0x28d438882270cfa) (w 0x1c2c4a087150bc6 0x9c42b687091366 0x11443f40258026 0x741388025004e)) (q (w 0x165406d401d8026 0xdcc1d580c115f2 0x107422f8283177a 0xfbc05384230e7e) (w 0x27c00f83ed17a2 0x9c415b8265019a 0x10240258021044e 0x960098015035e))) (q (q (w 0x108c24783bf0e75 0x84012879307da 0x740d784090096 0x1c543898a35129a) (w 0x4c13880150ada 0x9c4235888a803b 0x541fa80c70abe 0x9600e80270026)) (q (w 0x123c1de80390175 0x157c1fa83ed0846 0x102402580210026 0xf3403f4027802a) (w 0x940d780c5004e 0x9c400a855f07ea 0xda00ec01d0026 0x1da462388290212))))) (q (q (q (q (w 0x5400e840b00f6 0x8428a401d8026 0x740d784090096 0x542b38013002a) (w 0x160c145827e802b 0x9940cc80cf0862 0x19f411382b702ca 0x15b438a8a350e16)) (q (w 0x76009801504ea 0x14c012c68f01f1 0x9e20580e700e6 0x20bc018c01d0eed) (w 0xe63cd88b5006f 0x2fc3cc801d0ee9 0x106c174844d0f62 0xcec00a83ed07de))) (q (q (w 0x4c2af82f90816 0x236400e805c808b 0x1c542f18a35002a 0x186a024c70911fe) (w 0x5c426c80171746 0x1da409d8c8719de 0x5413a867d105a 0x1e62025c0130abe)) (q (w 0x2a402584c90092 0x239436685e3008a 0xfc38a8a350e16 0x23fc06180270cea) (w 0x9d42b687091366 0x39c202855f002a 0x94009840b0662 0x149c20580e700e6)))) (q (q (q (w 0x2842648050804b 0x1b3438a83f5004a 0x15b438489b30e16 0x9c009801504ea) (w 0x1c2447f86750072 0x157c00a82750ada 0x10c41640258026 0x1e6a01cc0150f62)) (q (w 0x2a40de8039006e 0xe7c17486b107da 0x61c1ad835917e2 0x19d40138025001e) (w 0x39c0398331080a 0x102c19d8569001a 0x1c2447f870b0d9a 0x5413a855f0ada))) (q (q (w 0xcf4276400d8026 0x1d7c06f8a0d016a 0x24a41d182b70f2a 0x178c51a867d02ce) (w 0x26cc38589410e2a 0x5413a856d0e12 0x9d4029814b0026 0x3e00983f5002a)) (q (w 0x24a426482b70f31 0x28d4009801504ea 0x26cc38586cd0e2a 0x841f740258e12) (w 0xba43b481691052 0x3c012882d0f62 0x15b438586cd0816 0x3e009801504ea)))))) (q (q (q (q (q (w 0x9d42b680430e11 0x27ea013c013002a 0x2c0b381350c22 0x3c461808900a2) (w 0x1c542f1861f07ea 0x5413a855f0ada 0x22ac018400f8026 0x1e6c45a882f006f)) (q (w 0x158c2af800d001e 0x43457c400d8ace 0x4400c8021003e 0x9d43c38025019a) (w 0x28d4009855f002a 0x342e187030e2a 0x3c01b879a801f 0x4c00a82750ada))) (q (q (w 0x46006805a801f 0x5c0088409001d 0x157c2b68715146a 0x3e009801504ea) (w 0x2c15981350135 0x24a4063808902ca 0x19f400788c3116a 0x1c542f18a3507ea)) (q (w 0x5413a855f0ada 0x38c007c2270026 0x22d40058088802f 0x3c0d180171186) (w 0x15b438a85e307ea 0x4c00a82750abe 0x24a40138a6a801f 0x9d42b68715146a)))) (q (q (q (w 0x1e6a00bc013002a 0x3400d80170062 0x9d42b687110df6 0x5e0078013002a) (w 0x157c43c82751a05 0x232c00a800d0026 0x3e2af800f002e 0x14f41f680a90679)) (q (w 0x19f43b4845d0846 0x20c4009801504ea 0xac406180110812 0x26cc38a85e3021e) (w 0x1c4c4a6870911fe 0x20ec00a82750ada 0x3441380130abe 0x158c007878d105e))) (q (q (w 0x33c32c8086801b 0x236415881ab0bba 0x187c00e82b702ca 0x89c38488ff0bc6) (w 0x15b438a8a350f5e 0x3e009801504ea 0x1e92006c5670019 0x340098797000a)) (q (w 0x25c00e80708023 0x196200bc013001a 0x5640038949007a 0x54415980199a2a) (w 0x5413a867d11f6 0x1c542f1861f146a 0x3404b870911be 0x226a00dc2270026))))) (q (q (q (q (w 0x6c44c801f8656 0x28d40068165002e 0x5413a856d0e2a 0x5e11383db0026) (w 0x19f45ad88bd0031 0x237c2f1861f04ea 0x3404b870911fe 0x543d782270026)) (q (w 0x4200cc715146a 0x34009808b002e 0x2c2ae8078802f 0x224438a85e30346) (w 0x1c2447f88d91136 0x4c00a82750ada 0x244075400b801a 0x6e009801504ea))) (q (q (w 0x2e006800b0f2d 0x343c1ff84d70b75 0xbc2e6825f04c2 0x20c00d8d150c4a) (w 0x19f43d78cef1236 0x237c38588e50c3e 0x178c0d1870911fe 0x1c5451a822716b6)) (q (w 0x4c00a82750ada 0x85426589868037 0x1524017865f04b2 0x343c1fd8d150896) (w 0x5440ca82b30e62 0x28d433e88fb01b2 0x237c38588e50c3e 0x68c389894d0e12)))) (q (q (q (w 0x9d42b687150bc6 0x1d7c010c013002a 0x1ba012c3db0016 0x4b427781e717ba) (w 0x5642ea844b0dd2 0x66405580b1034e 0xf7c5ff843b0192 0x1c2c472867d004a)) (q (w 0x178c0d18713129a 0x28d4113800b16b6 0x5413a856d0e2a 0x1a410a40278026) (w 0x214017802d0cbe 0xa340dc805901a6 0x89c30f8a350cfa 0x15b438a85e30346))) (q (q (w 0xb6009801504ea 0xae010801b0056 0x2fec27780e106bd 0x4e42ea86e90dfa) (w 0xac0b08141133e 0x68c389894d0cfa 0x28d41138b5b0bc6 0x5413a856d0e2a)) (q (w 0x504016402b8026 0x1c542f1813b020e 0x4c00a82750ada 0xde422c402d844e) (w 0x2c42ea86e909de 0x2ffc21d80c90156 0x19f4013802d0056 0x1c4c4a6870b11ca)))))))) (q (q (q (q (q (q (w 0x89c5ad85e30346 0x9d42b68715146a 0x8400d8013002a 0x66a010c3db0016) (w 0x5045a383c3133e 0x1bec104869d02c2 0x28d41138b5b0e22 0x5413a856d0e2a)) (q (w 0xa5407440278026 0x253438588e50cfa 0x9c012802b8e26 0x9d42b680210046) (w 0xf6c0058013002a 0x21bc3de80dc8043 0x1344461804700a6 0x2c00d8021099e))) (q (q (w 0x1c244d9870b0d9a 0x4c00a82750ada 0x173408e400b87b6 0x2c00b40218cfa) (w 0x2e00b80b30ed2 0x112c0858d35000d 0x33c2a380610862 0x17742d585c301f6)) (q (w 0x225406f8929025a 0x23c00782b70562 0x1c5451a867d02ca 0x1c2447f870b0d9a) (w 0x89c00a82750ada 0x12341a9809700ee 0x4c0058029001a 0x2c006803a801f)))) (q (q (q (w 0x21ea007c00f002f 0x3c389894d1a7a 0x9d4006856d0016 0x222a011c013002a) (w 0x3c01180030036 0x3400580770052 0x274003400f8026 0x2e9c218844b1672)) (q (w 0x17744db81ab0132 0xadc00e82b1025a 0x1c2447f867d02ca 0x3c11387110df6) (w 0x1ebc43d80df1122 0x2c03b80291136 0x342b68715146a 0x5c009801504ea))) (q (q (w 0x34005887b18ee 0x6c00c40078026 0x15b400380031116 0x1dc014801504ea) (w 0x1e009800d0016 0x1c4c4a686cf015d 0x5413a85a50ada 0x226400382530026)) (q (w 0x2e0068035001a 0x169c309852b00cd 0x1c142a586251556 0x1c1298cdf067a) (w 0x1b3438a85e30c3e 0x15b438488ff0e16 0x5409d801304ea 0x20408b80d4801f))))) (q (q (q (q (w 0x1d3c304806d0422 0xac408182b9001e 0x1b3438a88910cfa 0x253438488ff0e16) (w 0x15b438886fb0e26 0x4c00a813b04ea 0x1d3a007c011001a 0x187c02988690782)) (q (w 0x1bec3898a1f0e2a 0x5413a856d0e22 0x42a008c00d0026 0x4c3b98011001e) (w 0x2c00f800d1132 0x21ec44c8013002a 0x54c44c400b801a 0x2974006800b07b6))) (q (q (w 0x2c2b68713129a 0x2e009801504ea 0x33ba007c00d0ee5 0x5413a803506da) (w 0x34007800b0026 0x21a41de848e8023 0x443b6888d00a6 0x4c00a82750876)) (q (w 0x2c0078295001a 0x21ec05a80b68023 0x2c00782950022 0x34009801504ea) (w 0x32c2c5845c8017 0x1044029877501ae 0x253438580030ede 0x5413a856d0e26)))) (q (q (q (w 0x4c00680710016 0x15b4389894d00c6 0x3e009801504ea 0xa4408b8b7f0e09) (w 0xddc21483b30082 0x5e43ad845d08c2 0x178c30f80030cfa 0x237c38586cd0e2a)) (q (w 0x15b4389894d0e12 0x3c002801504ea 0x3c61e80130016 0x140d240118026) (w 0x4429380130016 0x15f410186e2802f 0xa3c56f84e10a8e 0x324019802b16da))) (q (q (w 0x4400b82950876 0x26cc46f870b11ca 0x15b4389894d0e12 0x3c002801504ea) (w 0x82008c0130016 0x13840ce8209032e 0x5e1de802b051e 0x94c33e80011739)) (q (w 0x237c38a861f000e 0x15b4389894d0e12 0x4c005801504ea 0x9d40be856c8003) (w 0x440058005002a 0x58c04940198026 0x1d4425c8753158a 0x2db40088a9d0e12)))))) (q (q (q (w 0x34414a862d000a 0x239406484d9034e 0x4cc13a856d0e16 0x5400c843b0702) (w 0x1d5c009800b001e 0x3c00c8011153a 0x2c405580170026 0x10ec29a80c916da)) (q (w 0x187c0088019052a 0x253438588e50e2a 0x15b438886fb0e26 0x2c002801504ea) (w 0x1e52002c00f0026 0x2f402b81530002 0x9d42b6870904a6 0x22240038881002a))) (q (q (w 0x14014888b001a 0x600580130006 0x44448c3b0709 0x34002800b0006) (w 0x17ac38540018026 0x222c00a82750ada 0xc00280010052 0x480130016)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h44 h47 h48 h52 h58 h59 h64 h76 h80 h92 h96 h122 h123
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4031,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1171 85),(R (R Z2196 u47 47) u59 59),Z3458⟩,⟨⟨Z261,Z4118,Z261,Z261⟩,(R u85 Z1475 85),(R (R Z2591 u113 113) u122 122),Z3661⟩,⟨Z622,Z1750,Z2804,Z3835⟩,⟨Z979,(R u37 Z1913 37),(R u57 Z3117 57),(R Z3959 u78 78)⟩⟩,⟨⟨⟨Z35,Z4049,Z35,Z35⟩,(R u96 Z1223 96),(R (R Z2325 u105 105) u125 125),Z3517⟩,⟨⟨(R u65 Z434 65),Z4143,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1533,Z2678,Z3719⟩,⟨(R (R Z748 u16 16) u47 47),Z1782,Z2841,Z3875⟩,⟨Z1031,(R u101 Z1987 101),(R (R Z3209 u122 122) u125 125),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4081,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1312 u58 58),Z2349,Z3572⟩,⟨⟨Z495,Z4159,Z495,Z495⟩,(R u96 Z1583 96),Z2694,Z3764⟩,⟨Z903,Z1831,Z2909,(R Z3900 u72 72)⟩,⟨(R u85 Z1066 85),Z2030,(R u96 Z3303 96),Z3995⟩⟩,⟨⟨⟨Z141,Z4100,Z141,Z141⟩,Z1358,(R (R u48 (R (R (R Z2460 u16 16) u44 44) u47 47) 48) u64 64),Z3613⟩,⟨(R u76 Z541 76),(R u37 (R u1 Z1677 1) 37),Z2767,Z3792⟩,⟨Z941,(R u101 Z1889 101),(R u123 (R u121 Z3038 121) 123),(R Z3941 u78 78)⟩,⟨(R u85 Z1111 85),(R (R Z2140 u44 44) u58 58),Z3337,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4036,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1189,(R u76 Z2253 76),Z3488⟩,⟨⟨Z305,Z4122,Z305,Z305⟩,Z1500,Z2607,Z3668⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1758,Z2813,Z3858⟩,⟨Z988,(R u101 Z1936 101),Z3158,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4054,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u57 Z1242 57),(R u48 Z2333 48),Z3524⟩,⟨⟨Z459,Z4147,Z459,Z459⟩,Z1544,Z2682,Z3733⟩,⟨(R u21 (R u1 Z842 1) 21),Z1796,Z2862,Z3879⟩,⟨(R Z1040 u92 92),(R u101 Z1999 101),(R (R Z3233 u59 59) u64 64),Z3981⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4087,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R Z2377 u78 78) u112 112),Z3578⟩,⟨⟨Z505,Z4163,Z505,Z505⟩,(R Z1605 u79 79),Z2698,Z3774⟩,⟨Z920,(R (R Z1843 u44 44) u52 52),(R u57 Z2924 57),(R Z3905 u72 72)⟩,⟨Z1076,Z2049,Z3318,Z4001⟩⟩,⟨⟨⟨Z154,Z4104,Z154,Z154⟩,(R Z1366 u59 59),Z2541,Z3637⟩,⟨(R u76 Z548 76),Z1712,Z2771,Z3817⟩,⟨Z946,(R u101 Z1894 101),Z3052,(R Z3945 u78 78)⟩,⟨(R u21 Z1133 21),Z2161,Z3390,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4040,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1201,(R u76 Z2264 76),Z3500⟩,⟨⟨Z345,Z4127,Z345,Z345⟩,Z1517,(R (R Z2616 u52 52) u59 59),Z3707⟩,⟨Z676,Z1763,Z2824,Z3862⟩,⟨(R Z1011 u52 52),(R u37 Z1959 37),(R (R Z3181 u58 58) u64 64),(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z61,Z4059,Z61,Z61⟩,Z1288,(R u48 Z2340 48),Z3540⟩,⟨⟨Z476,Z4151,Z476,Z476⟩,Z1569,Z2686,Z3746⟩,⟨(R u85 (R u65 Z868 65) 85),Z1800,(R (R Z2884 u52 52) u64 64),Z3883⟩,⟨(R u21 Z1049 21),(R u48 Z2019 48),(R Z3261 u125 125),Z3985⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4092,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1340 u92 92) u122 122),(R (R Z2430 u79 79) u112 112),Z3587⟩,⟨⟨Z525,Z4167,Z525,Z525⟩,(R u96 (R u80 Z1646 80) 96),(R u37 (R u21 Z2719 21) 37),Z3780⟩,⟨Z925,Z1861,(R u57 Z2928 57),(R Z3910 u72 72)⟩,⟨(R u21 Z1081 21),(R u57 Z2070 57),Z3323,Z4005⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4109,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1398,(R (R Z2565 u52 52) u58 58),Z3645⟩,⟨(R u80 (R u76 Z598 76) 80),Z1727,Z2777,Z3824⟩,⟨Z959,(R u101 Z1901 101),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R Z3950 u78 78)⟩,⟨(R u21 Z1143 21),(R (R Z2168 u105 105) u122 122),Z3424,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4045,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1215,(R Z2299 u47 47),Z3508⟩,⟨⟨(R u1 Z408 1),Z4131,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1521 u32 32),Z2674,Z3713⟩,⟨(R Z694 u16 16),Z1772,Z2832,Z3868⟩,⟨(R Z1015 u52 52),(R u37 Z1974 37),Z3204,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4063,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1302,(R u48 Z2344 48),Z3566⟩,⟨⟨(R Z480 u12 12),Z4155,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1573,Z2690,Z3760⟩,⟨Z897,Z1817,Z2900,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u85 Z1061 85),(R u48 Z2025 48),Z3295,Z3991⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4096,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1347,(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3602⟩,⟨Z531,(R u96 (R Z1654 u92 92) 96),Z2753,Z3786⟩,⟨Z932,Z1868,(R u123 (R u121 Z3028 121) 123),(R Z3915 u72 72)⟩,⟨(R u85 Z1103 85),(R u57 Z2083 57),Z3329,Z4009⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4113,(R u76 Z182 76),(R u76 Z182 76)⟩,(R (R Z1420 u12 12) u32 32),Z2583,Z3654⟩,⟨(R (R u76 Z615 76) u92 92),Z1734,Z2796,Z3828⟩,⟨Z969,(R u37 Z1908 37),(R (R Z3104 u92 92) u122 122),(R Z3955 u78 78)⟩,⟨(R u85 Z1156 85),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3449,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4032,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1180,(R u123 Z2213 123),Z3460⟩,⟨⟨Z262,Z4119,Z262,Z262⟩,(R u85 Z1481 85),(R (R Z2592 u113 113) u122 122),Z3663⟩,⟨Z625,Z1752,Z2806,Z3840⟩,⟨Z981,(R u101 Z1932 101),(R u57 Z3118 57),(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4051,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u96 Z1226 96),Z2329,Z3519⟩,⟨⟨(R u65 Z437 65),Z4144,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1537 96),Z2679,Z3721⟩,⟨(R (R Z749 u16 16) u47 47),Z1785,Z2842,Z3876⟩,⟨(R Z1036 u92 92),(R u101 Z1988 101),(R Z3210 u122 122),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4082,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1313 u58 58),Z2354,Z3574⟩,⟨⟨(R u76 Z499 76),Z4160,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u96 Z1584 96),Z2695,Z3765⟩,⟨Z904,(R (R Z1839 u44 44) u52 52),Z2910,(R Z3901 u72 72)⟩,⟨(R u85 Z1068 85),(R u48 Z2031 48),(R u96 Z3305 96),Z3996⟩⟩,⟨⟨⟨Z147,Z4101,Z147,Z147⟩,(R Z1363 u59 59),(R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64),Z3620⟩,⟨(R u76 Z542 76),(R u37 (R u1 Z1678 1) 37),Z2768,Z3810⟩,⟨Z943,(R u101 Z1890 101),(R u123 (R u121 Z3039 121) 123),(R Z3942 u78 78)⟩,⟨Z1129,(R (R Z2141 u44 44) u58 58),Z3339,Z4014⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4037,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1194,(R u76 Z2258 76),Z3491⟩,⟨⟨Z308,Z4123,Z308,Z308⟩,Z1506,Z2610,Z3670⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1760,Z2814,Z3859⟩,⟨Z989,(R u101 Z1937 101),Z3178,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4055,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u57 Z1245 57),Z2335,Z3525⟩,⟨⟨Z465,Z4148,Z465,Z465⟩,Z1553,Z2683,Z3735⟩,⟨(R u21 (R u1 Z847 1) 21),Z1797,Z2863,Z3880⟩,⟨(R Z1041 u92 92),Z2011,(R (R (R Z3234 u47 47) u59 59) u64 64),Z3982⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4088,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2378 u78 78) u112 112),Z3579⟩,⟨⟨(R Z510 u78 78),Z4164,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u96 (R u80 Z1635 80) 96),Z2700,Z3775⟩,⟨Z922,(R (R Z1844 u44 44) u52 52),(R u57 Z2925 57),(R Z3906 u72 72)⟩,⟨(R u21 Z1077 21),(R (R Z2059 u72 72) u112 112),Z3319,Z4002⟩⟩,⟨⟨⟨Z157,Z4106,Z157,Z157⟩,(R Z1367 u59 59),Z2560,Z3639⟩,⟨(R Z564 u79 79),Z1723,Z2773,Z3820⟩,⟨Z954,(R u101 Z1895 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3947 u78 78)⟩,⟨(R u21 Z1140 21),(R (R Z2164 u105 105) u122 122),Z3399,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4042,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1203 u32 32),(R u76 Z2265 76),Z3501⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u79 79),Z4128,(R (R (R Z348 u69 69) u72 72) u79 79),(R (R (R Z348 u69 69) u72 72) u79 79)⟩,Z1518,(R (R Z2618 u52 52) u59 59),Z3708⟩,⟨Z677,Z1765,Z2826,Z3863⟩,⟨(R Z1012 u52 52),(R u37 Z1961 37),(R (R Z3184 u58 58) u64 64),(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4060,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1294,(R u48 Z2341 48),Z3545⟩,⟨⟨Z477,Z4152,Z477,Z477⟩,Z1570,Z2687,Z3756⟩,⟨Z883,Z1801,(R (R Z2885 u52 52) u64 64),Z3884⟩,⟨(R u21 Z1053 21),(R u48 Z2020 48),Z3291,Z3986⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4093,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1341,(R (R Z2431 u79 79) u112 112),Z3591⟩,⟨Z528,(R u96 Z1647 96),(R u37 (R u21 Z2720 21) 37),Z3782⟩,⟨Z927,Z1865,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3911 u72 72)⟩,⟨(R u21 Z1083 21),(R u57 Z2074 57),Z3325,Z4006⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4110,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1403,(R (R Z2567 u52 52) u58 58),Z3651⟩,⟨(R u80 (R u76 Z602 76) 80),Z1728,Z2790,Z3825⟩,⟨Z962,(R u101 (R Z1904 u69 69) 101),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R Z3951 u78 78)⟩,⟨(R u21 Z1144 21),(R Z2169 u122 122),Z3427,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4046,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1217 96),(R u101 Z2304 101),Z3509⟩,⟨⟨(R u1 Z411 1),Z4132,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1524 u32 32),Z2675,Z3715⟩,⟨(R Z697 u16 16),Z1773,Z2838,Z3871⟩,⟨Z1018,(R Z1983 u47 47),(R (R Z3205 u122 122) u125 125),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4064,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1305,(R u48 Z2345 48),Z3568⟩,⟨⟨(R Z481 u12 12),Z4156,(R Z481 u12 12),(R Z481 u12 12)⟩,(R Z1574 u32 32),Z2691,Z3761⟩,⟨Z898,Z1818,Z2906,(R (R Z3897 u72 72) u79 79)⟩,⟨(R u85 Z1062 85),(R u48 Z2026 48),(R u96 Z3297 96),Z3992⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4097,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1349,(R u48 (R (R (R Z2457 u16 16) u44 44) u47 47) 48),Z3604⟩,⟨Z532,Z1659,Z2764,Z3787⟩,⟨Z933,Z1869,(R u123 (R u121 Z3029 121) 123),(R Z3916 u72 72)⟩,⟨(R u85 Z1106 85),Z2117,Z3331,Z4010⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4114,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u21 Z1449 21),Z2586,Z3656⟩,⟨Z618,Z1735,Z2797,Z3829⟩,⟨Z970,(R u37 Z1910 37),(R u57 Z3106 57),(R Z3956 u78 78)⟩,⟨(R u85 Z1159 85),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3452,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4033,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1182,(R Z2218 u105 105),Z3465⟩,⟨⟨Z264,Z4120,Z264,Z264⟩,(R u85 Z1487 85),(R Z2593 u122 122),Z3665⟩,⟨(R Z639 u5 5),Z1753,Z2811,Z3841⟩,⟨Z984,(R u101 Z1933 101),(R u57 Z3124 57),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4052,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1231 u72 72),(R u48 Z2330 48),Z3521⟩,⟨⟨(R u65 Z443 65),Z4145,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1539 96),Z2680,Z3722⟩,⟨Z830,Z1787,Z2858,Z3877⟩,⟨(R Z1037 u92 92),(R u101 Z1996 101),Z3211,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4083,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1314 u58 58),Z2361,Z3575⟩,⟨⟨(R u76 Z500 76),Z4161,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u96 Z1586 96),Z2696,Z3769⟩,⟨Z906,(R Z1840 u44 44),Z2911,(R Z3902 u72 72)⟩,⟨(R u85 Z1069 85),Z2034,(R u96 Z3308 96),Z3997⟩⟩,⟨⟨⟨Z151,Z4102,Z151,Z151⟩,(R Z1364 u59 59),(R u57 Z2490 57),Z3632⟩,⟨(R u76 Z546 76),(R u101 (R u65 Z1692 65) 101),Z2769,Z3813⟩,⟨Z944,(R u101 Z1891 101),(R u123 (R u121 Z3040 121) 123),(R Z3943 u78 78)⟩,⟨(R u21 Z1130 21),(R (R Z2143 u44 44) u58 58),Z3341,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4038,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1195,(R u76 Z2259 76),Z3495⟩,⟨⟨Z309,Z4125,Z309,Z309⟩,Z1507,Z2613,Z3680⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1761,Z2815,Z3860⟩,⟨Z990,(R u101 Z1939 101),(R (R Z3179 u58 58) u64 64),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4057,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u57 Z1248 57),Z2336,Z3530⟩,⟨⟨Z466,Z4149,Z466,Z466⟩,Z1565,Z2684,Z3737⟩,⟨(R u21 (R u1 Z849 1) 21),Z1798,(R (R Z2880 u52 52) u64 64),Z3881⟩,⟨(R u21 Z1044 21),(R u48 Z2016 48),(R (R (R Z3236 u47 47) u59 59) u64 64),Z3983⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4089,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z2379 u78 78) u112 112),Z3582⟩,⟨⟨Z512,Z4165,Z512,Z512⟩,(R u96 (R u80 Z1640 80) 96),(R u37 (R u21 Z2710 21) 37),Z3776⟩,⟨Z923,Z1855,(R u57 Z2926 57),(R Z3907 u72 72)⟩,⟨(R u21 Z1078 21),(R (R Z2061 u72 72) u112 112),Z3321,Z4003⟩⟩,⟨⟨⟨Z160,Z4107,Z160,Z160⟩,(R (R Z1388 u89 89) u92 92),(R (R Z2562 u52 52) u58 58),Z3641⟩,⟨(R u80 (R u76 Z592 76) 80),Z1724,Z2774,Z3821⟩,⟨Z956,(R u101 Z1896 101),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R Z3948 u78 78)⟩,⟨(R u21 Z1141 21),(R (R Z2166 u105 105) u122 122),Z3412,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1206 u32 32),(R u76 Z2269 76),Z3503⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u79 79),Z4129,(R (R (R Z350 u69 69) u72 72) u79 79),(R (R (R Z350 u69 69) u72 72) u79 79)⟩,Z1519,(R (R Z2619 u52 52) u59 59),Z3710⟩,⟨Z681,Z1770,Z2829,Z3864⟩,⟨(R Z1013 u52 52),(R u37 Z1970 37),Z3198,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4061,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1299,(R u48 Z2342 48),Z3563⟩,⟨⟨Z478,Z4153,Z478,Z478⟩,Z1571,Z2688,Z3758⟩,⟨Z894,Z1809,Z2886,Z3885⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u48 Z2022 48),Z3292,Z3989⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4094,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1342,(R (R Z2432 u79 79) u112 112),Z3598⟩,⟨Z529,(R u96 (R u80 Z1648 80) 96),(R u101 (R u85 Z2736 85) 101),Z3783⟩,⟨Z929,Z1866,(R u123 (R u121 Z3026 121) 123),(R Z3913 u72 72)⟩,⟨(R u21 Z1085 21),(R u57 Z2076 57),Z3327,Z4007⟩⟩,⟨⟨⟨Z177,Z4111,Z177,Z177⟩,Z1409,Z2579,Z3652⟩,⟨(R u80 (R u76 Z604 76) 80),Z1729,Z2793,Z3826⟩,⟨Z967,(R u37 Z1906 37),(R u123 Z3083 123),(R Z3953 u78 78)⟩,⟨(R u21 Z1145 21),Z2170,Z3430,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4047,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1219 96),(R u101 Z2311 101),Z3512⟩,⟨⟨(R u1 Z415 1),Z4141,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u96 Z1527 96),Z2676,Z3716⟩,⟨Z741,Z1774,Z2839,Z3873⟩,⟨Z1019,(R u101 Z1985 101),(R (R Z3206 u122 122) u125 125),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4079,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1310 u58 58),Z2346,Z3569⟩,⟨⟨(R u76 Z488 76),Z4157,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1577 u32 32),Z2692,Z3762⟩,⟨Z899,Z1819,Z2907,(R Z3898 u72 72)⟩,⟨(R u85 Z1064 85),(R u48 Z2028 48),(R u96 Z3299 96),Z3993⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4098,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1353,(R (R u48 (R (R (R Z2458 u16 16) u44 44) u47 47) 48) u64 64),Z3610⟩,⟨(R Z533 u12 12),(R u37 (R u1 Z1666 1) 37),Z2765,Z3789⟩,⟨Z934,Z1870,(R u123 (R u121 Z3036 121) 123),(R Z3917 u72 72)⟩,⟨(R u85 Z1107 85),Z2135,Z3333,Z4011⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4116,(R Z190 u72 72),(R Z190 u72 72)⟩,(R u21 Z1456 21),(R (R Z2588 u113 113) u122 122),Z3658⟩,⟨Z619,Z1737,Z2802,Z3830⟩,⟨Z971,(R u37 Z1911 37),(R u57 Z3111 57),(R Z3957 u78 78)⟩,⟨(R u85 Z1166 85),(R (R Z2194 u44 44) u59 59),Z3454,Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4034,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1188,Z2251,Z3467⟩,⟨⟨Z300,Z4121,Z300,Z300⟩,(R (R Z1496 u89 89) u125 125),Z2594,Z3666⟩,⟨(R Z643 u5 5),Z1755,Z2812,Z3854⟩,⟨Z985,(R u101 Z1934 101),Z3129,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4053,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1239 57),(R u48 Z2332 48),Z3522⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4146,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u96 Z1541 96),Z2681,Z3724⟩,⟨(R u21 (R u1 Z836 1) 21),Z1788,Z2859,Z3878⟩,⟨(R Z1039 u92 92),(R u101 Z1998 101),(R (R (R Z3232 u47 47) u59 59) u64 64),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4084,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1331,Z2372,Z3577⟩,⟨⟨(R u76 Z501 76),Z4162,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u96 Z1588 96),Z2697,Z3773⟩,⟨Z908,(R (R Z1842 u44 44) u52 52),(R u57 Z2923 57),(R Z3904 u72 72)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2043,Z3317,Z3998⟩⟩,⟨⟨⟨Z153,Z4103,Z153,Z153⟩,(R Z1365 u59 59),Z2511,Z3635⟩,⟨(R u76 Z547 76),(R u101 (R u65 Z1698 65) 101),Z2770,Z3816⟩,⟨Z945,(R u101 Z1892 101),(R u123 (R u121 Z3041 121) 123),(R Z3944 u78 78)⟩,⟨(R u21 Z1131 21),Z2156,Z3351,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4039,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1198,Z2263,Z3496⟩,⟨⟨(R Z323 u5 5),Z4126,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1510,(R (R Z2615 u52 52) u59 59),Z3689⟩,⟨(R (R Z669 u69 69) u78 78),Z1762,Z2823,Z3861⟩,⟨Z992,Z1958,(R (R Z3180 u58 58) u64 64),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4058,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 Z1251 57),Z2339,Z3534⟩,⟨⟨Z469,Z4150,Z469,Z469⟩,Z1566,Z2685,Z3739⟩,⟨(R u85 (R u65 Z862 65) 85),Z1799,(R (R Z2881 u52 52) u64 64),Z3882⟩,⟨(R u21 Z1045 21),Z2017,(R (R Z3237 u47 47) u59 59),Z3984⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4090,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1339 u89 89) u122 122),Z2420,Z3583⟩,⟨⟨Z524,Z4166,Z524,Z524⟩,(R u96 (R u80 Z1642 80) 96),(R u37 (R u21 Z2716 21) 37),Z3778⟩,⟨Z924,Z1860,(R u57 Z2927 57),(R Z3908 u72 72)⟩,⟨(R u21 Z1080 21),(R u57 Z2067 57),Z3322,Z4004⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4108,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1396,(R (R Z2563 u52 52) u58 58),Z3644⟩,⟨(R u80 (R u76 Z596 76) 80),Z1726,Z2776,Z3823⟩,⟨Z957,(R u101 Z1898 101),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z3949 u78 78)⟩,⟨(R u21 Z1142 21),(R (R Z2167 u105 105) u122 122),Z3415,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4044,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 Z1213 96),(R u37 Z2284 37),Z3506⟩,⟨⟨(R Z374 u16 16),Z4130,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1520,(R Z2643 u113 113),Z3712⟩,⟨Z690,Z1771,Z2830,Z3866⟩,⟨(R Z1014 u52 52),(R u37 Z1971 37),Z3199,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4062,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1300,(R u48 Z2343 48),Z3564⟩,⟨⟨Z479,Z4154,Z479,Z479⟩,Z1572,Z2689,Z3759⟩,⟨Z896,Z1812,Z2898,Z3886⟩,⟨(R u85 Z1060 85),Z2023,(R u96 Z3294 96),Z3990⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4095,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1346,(R (R Z2433 u79 79) u112 112),Z3601⟩,⟨Z530,(R u96 (R u80 Z1652 80) 96),(R u101 (R u85 Z2742 85) 101),Z3784⟩,⟨Z930,Z1867,(R u123 (R u121 Z3027 121) 123),(R Z3914 u72 72)⟩,⟨Z1102,(R u57 Z2080 57),Z3328,Z4008⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4112,(R u76 Z181 76),(R u76 Z181 76)⟩,(R (R Z1415 u12 12) u32 32),Z2580,Z3653⟩,⟨(R u80 (R u76 Z609 76) 80),Z1732,Z2794,Z3827⟩,⟨Z968,(R u37 Z1907 37),(R u123 Z3086 123),(R Z3954 u78 78)⟩,⟨Z1154,Z2185,Z3447,Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4048,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1221,(R u101 Z2317 101),Z3515⟩,⟨⟨(R u1 Z420 1),Z4142,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u96 Z1530 96),Z2677,Z3718⟩,⟨(R (R Z747 u16 16) u47 47),Z1775,Z2840,Z3874⟩,⟨Z1028,(R u101 Z1986 101),(R (R Z3207 u122 122) u125 125),(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z88,Z4080,Z88,Z88⟩,(R Z1311 u58 58),Z2348,Z3570⟩,⟨⟨(R u76 Z489 76),Z4158,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u96 Z1580 96),Z2693,Z3763⟩,⟨Z901,Z1822,Z2908,(R Z3899 u72 72)⟩,⟨(R u85 Z1065 85),(R u48 Z2029 48),Z3301,Z3994⟩⟩,⟨⟨⟨Z139,Z4099,Z139,Z139⟩,Z1355,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3612⟩,⟨(R Z534 u12 12),(R u37 (R u1 Z1672 1) 37),Z2766,Z3791⟩,⟨Z936,(R u37 (R Z1888 u5 5) 37),(R u123 (R u121 Z3037 121) 123),(R (R Z3940 u78 78) u79 79)⟩,⟨(R u85 Z1109 85),(R (R Z2138 u44 44) u58 58),Z3335,Z4012⟩⟩,⟨⟨⟨Z258,Z4117,Z258,Z258⟩,Z1470,(R (R Z2589 u113 113) u122 122),Z3660⟩,⟨Z621,Z1749,Z2803,Z3833⟩,⟨Z972,(R u37 Z1912 37),(R u57 Z3112 57),(R Z3958 u78 78)⟩,⟨(R u85 Z1168 85),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3456,Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
