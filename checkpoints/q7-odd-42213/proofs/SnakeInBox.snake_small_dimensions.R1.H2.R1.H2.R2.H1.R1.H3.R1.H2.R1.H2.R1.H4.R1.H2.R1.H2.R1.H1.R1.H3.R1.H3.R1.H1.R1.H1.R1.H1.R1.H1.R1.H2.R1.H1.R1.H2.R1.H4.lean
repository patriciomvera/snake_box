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
private def s2570404 : Store4 := (node (node (node (node (node (lf 57349) (lf 12685107381) (lf 139104396091621) (lf 876572)) (node (lf 29139004465157) (lf 127007083520135) (lf 8523833403) (lf 139650191573046)) (node (lf 8412526040113556504708) (lf 7583965201) (lf 3457321) (lf 8412526040113556504708)) (node (lf 11879702695) (lf 8523538511) (lf 3457381) (lf 11879702695))) (node (node (lf 2483200005) (lf 17114325179) (lf 110621361578709332567834702) (lf 15435874334)) (node (lf 30238650327047) (lf 8560262142083443769480) (lf 2089087) (lf 13422649416)) (node (lf 1384489) (lf 1531274456545656852) (lf 3506485) (lf 1384489)) (node (lf 11879686313) (lf 130307766132901) (lf 3482023) (lf 11879686313))) (node (node (lf 10134560903) (lf 46734412161093) (lf 141303419347121) (lf 16644333688)) (node (lf 32437673631771) (lf 5436448837) (lf 3195139) (lf 15772336214)) (node (lf 1044931881915957384) (lf 16711885001) (lf 3342661) (lf 1044931881915957384)) (node (lf 11363446580124630417428) (lf 128108608659625) (lf 3375485) (lf 11363446580124630417428))) (node (node (lf 11342520453) (lf 8412634141899923931268) (lf 2089191) (lf 125356405981236)) (node (lf 55528894308389) (lf 909391) (lf 3227925) (lf 16107044971)) (node (lf 7315365933) (lf 68725718556749) (lf 3473749) (lf 7315365933)) (node (lf 66524279119913) (lf 893035) (lf 15301640208) (lf 66524279119913)))) (node (node (node (lf 1204357) (lf 16980091061) (lf 139104127590573) (lf 17046683676)) (node (lf 10182836931262867980292) (lf 1646665) (lf 68727731888189) (lf 14362001475)) (node (lf 56628003282983) (lf 131955422773452) (lf 3244331) (lf 56628003282983)) (node (lf 8781505959783715618958) (lf 23623073872) (lf 3457383) (lf 8781505959783715618958))) (node (node (lf 13221568645) (lf 1564861) (lf 140203907735727) (lf 16643981342)) (node (lf 10256632915856606773254) (lf 745551) (lf 141304359002361) (lf 139651399532616)) (node (lf 10920724719606218145828) (lf 120960574849172) (lf 3522871) (lf 10920724719606218145828)) (node (lf 3691421747) (lf 129757943210148) (lf 3252619) (lf 3691421747))) (node (node (lf 11208417415) (lf 55531042086981) (lf 9445818463007429755056) (lf 98967321215016)) (node (lf 10478164998020038606860) (lf 5167947789) (lf 3293443) (lf 139652339056726)) (node (lf 483375) (lf 1007707) (lf 3408201) (lf 483375)) (node (lf 12617949348) (lf 132506789388489) (lf 3539325) (lf 12617949348))) (node (node (lf 9887797121271134789636) (lf 56630151028807) (lf 1892535) (lf 136351522422836)) (node (lf 88253503491431971867082756) (lf 1712209) (lf 3326231) (lf 17046683755)) (node (lf 15906349229) (lf 138553297944780) (lf 3318163) (lf 15906349229)) (node (lf 8254906427) (lf 1941739) (lf 17046683664) (lf 8254906427)))) (node (node (node (lf 1597575) (lf 34638576148511) (lf 1957999) (lf 12080021534)) (node (lf 117110136283283) (lf 44535120437257) (lf 14020088513050138345532) (lf 15436636262)) (node (lf 56628540203047) (lf 6107619411) (lf 3457327) (lf 56628540203047)) (node (lf 26941055115281) (lf 59930162520133) (lf 3244399) (lf 26941055115281))) (node (node (lf 7231862348606289805445) (lf 140750240579760) (lf 62129856946225) (lf 12080930868)) (node (lf 963870385950048390) (lf 1794253) (lf 17249067257) (lf 14227955796)) (node (lf 10920724719606218129416) (lf 1540278906820018198) (lf 3211583) (lf 10920724719606218129416)) (node (lf 3691405331) (lf 1892455) (lf 3449251) (lf 3691405331))) (node (node (lf 1122313) (lf 97926681115943859833552900) (lf 811091) (lf 117659019165736)) (node (lf 417827) (lf 15906513101) (lf 3449251) (lf 131956697071716)) (node (lf 1532077) (lf 68725718605909) (lf 3162443) (lf 1532077)) (node (lf 1499191) (lf 128108474212521) (lf 245776) (lf 1499191))) (node (node (lf 1543675923) (lf 56629748359175) (lf 25233924152) (lf 116560447045686)) (node (lf 125905692598437) (lf 5436465169) (lf 3227941) (lf 139654083887216)) (node (lf 4228259887) (lf 712783) (lf 3490145) (lf 4228259887)) (node (lf 68723570860085) (lf 62129722662957) (lf 12080021532) (lf 68723570860085)))) (node (node (node (lf 1089541) (lf 69823216672799) (lf 69826572574799) (lf 13422362654)) (node (lf 117110136283269) (lf 1477224663142137864) (lf 140754468831420) (lf 116561655005256)) (node (lf 96218610196615) (lf 51132995510293) (lf 3326259) (lf 96218610196615)) (node (lf 11216124826914795126800) (lf 1603340847750594596) (lf 3375473) (lf 11216124826914795126800))) (node (node (lf 1543626759) (lf 811075) (lf 1657386792661942320) (lf 14362001443)) (node (lf 1220745) (lf 1794243) (lf 17249050865) (lf 139652204838996)) (node (lf 128104447385737) (lf 14564384981) (lf 3547567) (lf 128104447385737)) (node (lf 29140480991253) (lf 1612349146650951718) (lf 3187075) (lf 29140480991253))) (node (node (lf 40134926016521) (lf 125907571875973) (lf 2089209) (lf 13087703092)) (node (lf 1351717) (lf 15906480269) (lf 3178761) (lf 131956831289446)) (node (lf 4094042157) (lf 6241820701) (lf 3178833) (lf 4094042157)) (node (lf 11437260579666835849238) (lf 9150666052579048063176) (lf 1597456) (lf 11437260579666835849238))) (node (node (lf 1220629) (lf 98531217785703672605851654) (lf 140754200363224) (lf 12214689846)) (node (lf 125906229436549) (lf 5436448785) (lf 3309863) (lf 125906229436549)) (node (lf 7449468967) (lf 647199) (lf 3342691) (lf 7449468967)) (node (lf 68723570810909) (lf 68726792429613) (lf 14227767324) (lf 68723570810909))))) (node (node (node (node (lf 155655) (lf 16980091067) (lf 139104396091597) (lf 16107044892)) (node (lf 46731190509573) (lf 118211393151111) (lf 8255135803) (lf 13423370312)) (node (lf 1368103) (lf 101553901283135817486237712) (lf 3522857) (lf 1368103)) (node (lf 12819243183) (lf 5839118367) (lf 3539301) (lf 12819243183))) (node (node (lf 4630683653) (lf 17114325175) (lf 110621361578709332567638062) (lf 876574)) (node (lf 47830836371463) (lf 8560262142083443753096) (lf 8523735103) (lf 131954818023496)) (node (lf 26940786663461) (lf 120960776315076) (lf 3522869) (lf 26940786663461)) (node (lf 132503030833321) (lf 128108474179749) (lf 3359091) (lf 132503030833321))) (node (node (lf 11208302727) (lf 55530505183301) (lf 9445818464107210014896) (lf 16912769148)) (node (lf 10404369013426501148690) (lf 7315529805) (lf 3227907) (lf 131955757547606)) (node (lf 1044931881915941000) (lf 1794139) (lf 3211591) (lf 1044931881915941000)) (node (lf 11363464594523139899412) (lf 132506789404841) (lf 3391869) (lf 11363464594523139899412))) (node (node (lf 13490004101) (lf 8412670172895966150788) (lf 2089175) (lf 126455917625396)) (node (lf 55528088969221) (lf 647183) (lf 3326229) (lf 16644923512)) (node (lf 15906250925) (lf 68725718556701) (lf 3490133) (lf 15906250925)) (node (lf 4228358203) (lf 909419) (lf 15435874320) (lf 4228358203)))) (node (node (node (lf 1335429) (lf 16980091053) (lf 8855504637150434525356) (lf 286750)) (node (lf 10182981046450943836164) (lf 44535120453701) (lf 1711436586065690716) (lf 14362894422)) (node (lf 30239321546759) (lf 5839167571) (lf 3260715) (lf 30239321546759)) (node (lf 1450033) (lf 6913040483) (lf 3178861) (lf 1450033))) (node (node (lf 11074183301) (lf 1548465) (lf 132507191861423) (lf 16912449566)) (node (lf 10256777031044682629126) (lf 12175328519692063703106) (lf 141304359002353) (lf 117661971955796)) (node (lf 10920688686960707141640) (lf 1761367) (lf 3391803) (lf 10920688686960707141640)) (node (lf 3959857203) (lf 127558718357668) (lf 3375481) (lf 3959857203))) (node (node (lf 13355901063) (lf 55531042021381) (lf 1007715) (lf 100066832859176)) (node (lf 4228112407) (lf 7315628109) (lf 3326211) (lf 126459138850916)) (node (lf 876603) (lf 14832853147) (lf 3424585) (lf 876603)) (node (lf 12617949332) (lf 132506789388457) (lf 3359103) (lf 12617949332))) (node (node (lf 13691617421) (lf 43435608825863) (lf 1761463) (lf 139650057355316)) (node (lf 88255274378863047984037892) (lf 5436465225) (lf 3277083) (lf 17047576702)) (node (lf 15906218125) (lf 745559) (lf 3408225) (lf 15906218125)) (node (lf 94905178124558541550665754) (lf 1941613) (lf 245788) (lf 94905178124558541550665754)))) (node (node (node (lf 1335443) (lf 69823216705591) (lf 69826572574823) (lf 12214255646)) (node (lf 12147925125) (lf 1477224663142154308) (lf 1711436585126035516) (lf 16644595832)) (node (lf 56628540137479) (lf 5839151123) (lf 3522863) (lf 56628540137479)) (node (lf 62125695672361) (lf 55531981545509) (lf 3285391) (lf 62125695672361))) (node (node (lf 1105927) (lf 565315) (lf 1657386792662171728) (lf 12215148598)) (node (lf 1237141) (lf 1925325) (lf 17249067249) (lf 131955623329876)) (node (lf 97318121824421) (lf 14430036119) (lf 3277119) (lf 97318121824421)) (node (lf 92484965266054652776169490) (lf 1612349146651181126) (lf 3473785) (lf 92484965266054652776169490))) (node (node (lf 40134925950983) (lf 117111747322053) (lf 811059) (lf 131952670539816)) (node (lf 811043) (lf 14832738501) (lf 3514795) (lf 136354743648356)) (node (lf 1532067) (lf 68725718605853) (lf 3244363) (lf 1532067)) (node (lf 11437260579666835947558) (lf 136905372803273) (lf 1335312) (lf 11437260579666835947558))) (node (node (lf 3422724115) (lf 56630687948871) (lf 25233924152) (lf 117659958689846)) (node (lf 99517145063557) (lf 5436448841) (lf 3309861) (lf 138555109113976)) (node (lf 7449485359) (lf 1040471) (lf 3514795) (lf 7449485359)) (node (lf 68723570860061) (lf 68727060930637) (lf 12214255644) (lf 68723570860061)))) (node (node (node (lf 1409359877) (lf 11732696719070832541726) (lf 69826572574767) (lf 14227767326)) (node (lf 1237015) (lf 8560262142083443769540) (lf 140754468700348) (lf 117661166649416)) (node (lf 127005338443943) (lf 1531274456545771588) (lf 3391797) (lf 127005338443943)) (node (lf 11879702697) (lf 1603336999258325028) (lf 3408241) (lf 11879702697))) (node (node (lf 2617434119) (lf 1614019) (lf 1657386792527724592) (lf 14362632278)) (node (lf 1777813) (lf 1925339) (lf 17249018097) (lf 125358687682646)) (node (lf 792726454291169416) (lf 14564384969) (lf 3178821) (lf 792726454291169416)) (node (lf 33538661720085) (lf 1071984270166769830) (lf 3219847) (lf 33538661720085))) (node (node (lf 9740205138888510980100) (lf 125907840311429) (lf 2040039) (lf 109963242962996)) (node (lf 29140078370853) (lf 663631) (lf 3178765) (lf 136354877866086)) (node (lf 7315267629) (lf 8389369933) (lf 3375445) (lf 7315267629)) (node (lf 31339772813353) (lf 9150666052579048063144) (lf 13422362640) (lf 31339772813353))) (node (node (lf 29139004465171) (lf 98531217821735768159698950) (lf 8523849851) (lf 131953610063926)) (node (lf 6641602578041397330052) (lf 7583965257) (lf 3326247) (lf 6641602578041397330052)) (node (lf 4228243471) (lf 1040415) (lf 3375461) (lf 4228243471)) (node (lf 68723570745373) (lf 110016382146554406048989228) (lf 14362001436) (lf 68723570745373))))) (node (node (node (node (lf 9518817198302440767492) (lf 139100906021045) (lf 139104396091565) (lf 16643981340)) (node (lf 46732801187861) (lf 8486466157489772093634) (lf 114248139091603012690067514) (lf 14227767363)) (node (lf 30239724216359) (lf 132505178595529) (lf 3162411) (lf 30239724216359)) (node (lf 16040452263) (lf 8523538463) (lf 3359079) (lf 16040452263))) (node (node (lf 4630814725) (lf 17114325167) (lf 110621361574202983892762670) (lf 1925150)) (node (lf 47832447049751) (lf 647245) (lf 1720444884832075838) (lf 136352864600136)) (node (lf 22542605918217) (lf 120960776315028) (lf 3359031) (lf 22542605918217)) (node (lf 16174686381) (lf 130307497435301) (lf 3391859) (lf 16174686381))) (node (node (lf 13355786375) (lf 55531042054213) (lf 9445818464107209818288) (lf 17046683683)) (node (lf 14631256219) (lf 6241755205) (lf 3252619) (lf 136353804124246)) (node (lf 385069) (lf 761947) (lf 3227975) (lf 385069)) (node (lf 11363464596172608667668) (lf 128108608430249) (lf 3416479) (lf 11363464596172608667668))) (node (node (lf 13490266249) (lf 1630279) (lf 2089143) (lf 12080472116)) (node (lf 55528894341157) (lf 14027448519) (lf 3211543) (lf 16912449643)) (node (lf 12684992677) (lf 139103053766869) (lf 3359063) (lf 12684992677)) (node (lf 4094124083) (lf 876643) (lf 16107044880) (lf 4094124083)))) (node (node (node (lf 1597573) (lf 139100905971885) (lf 9298240007368015970476) (lf 1335326)) (node (lf 12147925139) (lf 40136939708425) (lf 1711436586065690684) (lf 15301640259)) (node (lf 56628540153895) (lf 6107603027) (lf 3309867) (lf 56628540153895)) (node (lf 26941189333009) (lf 106993846205060452603936802) (lf 3309933) (lf 26941189333009))) (node (node (lf 13221666949) (lf 2105533) (lf 140203773255855) (lf 17046683678)) (node (lf 14429642899) (lf 1695949) (lf 17249067261) (lf 125358553464916)) (node (lf 10920724715757726105608) (lf 47834326425623) (lf 3277117) (lf 10920724715757726105608)) (node (lf 3557187603) (lf 129757741613220) (lf 3408249) (lf 3557187603))) (node (node (lf 13356032135) (lf 97926090784102505085681668) (lf 1007699) (lf 13087604776)) (node (lf 303139) (lf 14027432133) (lf 3350935) (lf 15301697636)) (node (lf 10994736881380318609442) (lf 1810525) (lf 3457353) (lf 10994736881380318609442)) (node (lf 12148048020) (lf 136904835899593) (lf 3383707) (lf 12148048020))) (node (node (lf 13825597574) (lf 56630687899719) (lf 2039929) (lf 13087719478)) (node (lf 88255274414894044026257412) (lf 62127843434569) (lf 3522845) (lf 136355548954736)) (node (lf 1433647) (lf 1040475) (lf 3440993) (lf 1433647)) (node (lf 1548349) (lf 68727060930661) (lf 1335324) (lf 1548349)))) (node (node (node (lf 1597587) (lf 34638307647519) (lf 62129856897103) (lf 548894)) (node (lf 14295408773) (lf 1477220814650114056) (lf 139104127525053) (lf 17046683715)) (node (lf 88858040197222780681601030) (lf 6107586579) (lf 3178801) (lf 88858040197222780681601030)) (node (lf 62125695639569) (lf 59930162274341) (lf 3309935) (lf 62125695639569))) (node (node (lf 1543577607) (lf 581699) (lf 1657386792662171696) (lf 13423108168)) (node (lf 1237129) (lf 1695939) (lf 141304224751857) (lf 136353669906516)) (node (lf 92919941079177) (lf 118761685827734) (lf 3326271) (lf 92919941079177)) (node (lf 1482805) (lf 1612349146651181094) (lf 3506553) (lf 1482805))) (node (node (lf 40133315338245) (lf 125908377215173) (lf 679987) (lf 139649252048936)) (node (lf 1351843) (lf 15906480325) (lf 3547567) (lf 139653278580836)) (node (lf 1053944579064430754) (lf 6241820749) (lf 3293515) (lf 1053944579064430754)) (node (lf 11437260579666835947542) (lf 132506789159081) (lf 11274616848) (lf 11437260579666835947542))) (node (node (lf 3422740499) (lf 56630687883271) (lf 25233924152) (lf 125356540198966)) (node (lf 125906229469349) (lf 62127843418185) (lf 3326245) (lf 139654620758136)) (node (lf 4228243495) (lf 712735) (lf 3228003) (lf 4228243495)) (node (lf 33538661785629) (lf 68727060930605) (lf 1597468) (lf 33538661785629)))) (node (node (node (lf 2483101701) (lf 11732696719070832476190) (lf 69826438291535) (lf 14362001438)) (node (lf 30238650327059) (lf 7969930299079227113608) (lf 139104060407996) (lf 125357748158536)) (node (lf 127004935774343) (lf 1531274456545771540) (lf 3424565) (lf 127004935774343)) (node (lf 132503030849705) (lf 1603340847750348836) (lf 3441009) (lf 132503030849705))) (node (node (lf 4764917767) (lf 1630403) (lf 132507192107241) (lf 15302156388)) (node (lf 1777801) (lf 1053962173398220994) (lf 3162371) (lf 126458199326806)) (node (lf 1044931881915957412) (lf 14564368585) (lf 3227973) (lf 1044931881915957412)) (node (lf 11363464596172608782372) (lf 132506789404901) (lf 3309947) (lf 11363464596172608782372))) (node (node (lf 11342520455) (lf 125908377182341) (lf 2040023) (lf 116560312827956)) (node (lf 55528357437477) (lf 647239) (lf 3522833) (lf 138553901154406)) (node (lf 4094009381) (lf 6241755165) (lf 3391829) (lf 4094009381)) (node (lf 66524279136309) (lf 9150666052579047833768) (lf 14227767312) (lf 66524279136309))) (node (node (lf 46731190509587) (lf 113812943986823) (lf 8389615707) (lf 136351656640566)) (node (lf 8412490009117514285188) (lf 5436416017) (lf 3375401) (lf 8412490009117514285188)) (node (lf 7449600047) (lf 8523571287) (lf 3391845) (lf 7449600047)) (node (lf 11658617006051033448476) (lf 110016824881924623630434348) (lf 15301640220) (lf 11658617006051033448476))))) (node (node (node (node (lf 1106053) (lf 12685058221) (lf 139104127590605) (lf 16912449564)) (node (lf 46732801122309) (lf 8486466157489704943750) (lf 2072701) (lf 14228676692)) (node (lf 25841275035655) (lf 132505178579145) (lf 3195179) (lf 25841275035655)) (node (lf 16040452239) (lf 761937) (lf 3408231) (lf 16040452239))) (node (node (lf 11074084997) (lf 1144019321196298414) (lf 140203907735783) (lf 16107044894)) (node (lf 47832446984199) (lf 745549) (lf 140754603065534) (lf 138551887888456)) (node (lf 26940786647049) (lf 118761551593620) (lf 3506487) (lf 26940786647049)) (node (lf 16174686377) (lf 129757943210180) (lf 3539315) (lf 16174686377))) (node (node (lf 10134610055) (lf 46734143692805) (lf 9445818464106941382832) (lf 17046986878)) (node (lf 33537050976269) (lf 7315497029) (lf 3260675) (lf 138552827412566)) (node (lf 483373) (lf 745555) (lf 3342663) (lf 483373)) (node (lf 103915996881045) (lf 136905372803301) (lf 3441021) (lf 103915996881045))) (node (node (lf 9887797121270329483268) (lf 47834058006599) (lf 1892567) (lf 131953475846196)) (node (lf 55528894275589) (lf 16040730831) (lf 3277079) (lf 16913358972)) (node (lf 15906218149) (lf 139103053717709) (lf 3490135) (lf 15906218149)) (node (lf 8254890043) (lf 1007723) (lf 16912449552) (lf 8254890043)))) (node (node (node (lf 1335431) (lf 1564735) (lf 9298226494919463764140) (lf 11274616862)) (node (lf 14295408787) (lf 44535120453641) (lf 1711436586065559612) (lf 15302418532)) (node (lf 56627600613383) (lf 5704933395) (lf 3326251) (lf 56627600613383)) (node (lf 62125695688745) (lf 1876069) (lf 3342701) (lf 62125695688745))) (node (node (lf 13221798021) (lf 2105521) (lf 1974385) (lf 11275624488)) (node (lf 14429642887) (lf 1679555) (lf 141304358969585) (lf 126458065109076)) (node (lf 10920724719606218145800) (lf 5839052823) (lf 3326269) (lf 10920724719606218145800)) (node (lf 3959873587) (lf 1062977070777794724) (lf 3424633) (lf 3959873587))) (node (node (lf 7305658333200028598407) (lf 97926681079912863791333380) (lf 1007667) (lf 116559507521576)) (node (lf 319523) (lf 14832771277) (lf 3416479) (lf 15772450916)) (node (lf 1433773) (lf 6241869909) (lf 3490121) (lf 1433773)) (node (lf 103366241058964) (lf 136904835899561) (lf 229392) (lf 103366241058964))) (node (node (lf 10035389090457605750796) (lf 47833655336967) (lf 3080313) (lf 109963377180726)) (node (lf 99517413531813) (lf 7583965263) (lf 3178789) (lf 138554572243056)) (node (lf 3288719399) (lf 745503) (lf 3473761) (lf 3288719399)) (node (lf 33539064504349) (lf 62129722662989) (lf 11274616860) (lf 33539064504349)))) (node (node (node (lf 873787397950718084) (lf 69823216672815) (lf 62129856897071) (lf 1597470)) (node (lf 14295670933) (lf 1477224663142154248) (lf 140754468831452) (lf 17047249022)) (node (lf 88859811120685952352403462) (lf 1744981) (lf 3326257) (lf 88859811120685952352403462)) (node (lf 11215841098488869093392) (lf 1603340847750594628) (lf 3342703) (lf 11215841098488869093392))) (node (node (lf 4764803079) (lf 680003) (lf 13577312605488510795824) (lf 14228414548)) (node (lf 1777815) (lf 1794255) (lf 17249050873) (lf 138552693194836)) (node (lf 128104447402149) (lf 119311441764553) (lf 3350935) (lf 128104447402149)) (node (lf 33538661834773) (lf 1612345298024710182) (lf 3539321) (lf 33538661834773))) (node (node (lf 40134925950981) (lf 117111478853765) (lf 1666398938913718322) (lf 100067638165556)) (node (lf 1368227) (lf 15906611405) (lf 3383707) (lf 15435915366)) (node (lf 3288703013) (lf 8389369941) (lf 3342667) (lf 3288703013)) (node (lf 11437233557518980268054) (lf 136904835670185) (lf 12214255632) (lf 11437233557518980268054))) (node (node (lf 84672462880915) (lf 98530627489893313900199942) (lf 25233924152) (lf 126456051843126)) (node (lf 125905424130181) (lf 7583965261) (lf 3211559) (lf 139654889193596)) (node (lf 3154436111) (lf 1040463) (lf 3309923) (lf 3154436111)) (node (lf 68723570810925) (lf 68726792429645) (lf 13422362652) (lf 68723570810925)))) (node (node (node (lf 4630585349) (lf 11732696719070564040734) (lf 69826438291503) (lf 15301640222)) (node (lf 47832446984211) (lf 8560262138234951729288) (lf 1153060608667254972) (lf 126457259802696)) (node (lf 8486322024707295297670) (lf 1531270608053633044) (lf 3473717) (lf 8486322024707295297670)) (node (lf 16174686383) (lf 130307766132933) (lf 3457393) (lf 16174686383))) (node (node (lf 4765048839) (lf 1613893) (lf 132507192107185) (lf 15436374118)) (node (lf 118757323341960) (lf 1679437) (lf 3187075) (lf 14362173526)) (node (lf 1044928033423917192) (lf 16711885013) (lf 3293509) (lf 1044928033423917192)) (node (lf 11363464596172608782356) (lf 128108608659657) (lf 3342715) (lf 11363464596172608782356))) (node (node (lf 13490004103) (lf 7822338331541218279556) (lf 2039991) (lf 117659824472116)) (node (lf 29139809902597) (lf 7449731143) (lf 3178773) (lf 139653412798566)) (node (lf 7315234853) (lf 8389369885) (lf 3424597) (lf 7315234853)) (node (lf 66524279136297) (lf 9150666052578913616040) (lf 14362001424) (lf 66524279136297))) (node (node (lf 46732801122323) (lf 118210990497927) (lf 8389615675) (lf 138550679928886)) (node (lf 8412526037914533249156) (lf 62127843385361) (lf 3408169) (lf 8412526037914533249156)) (node (lf 91277957943850287122137102) (lf 6107619359) (lf 3424613) (lf 91277957943850287122137102)) (node (lf 11658900734477227884572) (lf 110016824868412175078228012) (lf 15435874332) (lf 11658900734477227884572))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6a242c3e70909 0x55237cc48b089a 0x15f2110c221044a 0x17342b246fb8b8a) (w 0xedc22981d68acb 0x1bfe2e685248dfb 0x15ac380c5c50b85 0x85c08281d28e07)) (q (w 0x13bc28480eb029a 0x12f426184bf098a 0xb413044ef800a 0x125c19183250802) (w 0x1c1e0d481d48e0b 0xc9a384c5cd0b95 0x166a385c09904ae 0x1c36219848b0e02))) (q (q (w 0x1c3e19f83410d31 0x1c3c352833d0d69 0x196c19e865c8d4b 0x172c2e685aa8cbb) (w 0x12b424d45cb88e6 0x1c4604b83248e1f 0x115a389c2090e1d 0x11e22d1c4d70b46)) (q (w 0x11441cd471587ae 0x1c662e2855c8e2f 0x15c238dc1dd0381 0x16c42af471d8ae6) (w 0x94e12983228abf 0x2a238fc27f0669 0x25c2fc472189ca 0x6840aa47238be2)))) (q (q (q (w 0x196c1a086688e4b 0x5ec0bb81d28e4f 0x149629281d282f7 0x127238dc1a90e35) (w 0x1b22394c34d07d6 0x196a395c45908ba 0x1662396c699012e 0x1ae22ccc5850b9a)) (q (w 0x16d2397c66b012e 0x15c62b8847309a6 0xaac28685690aa9 0x69c1184731829a) (w 0x1cd613f80168e67 0x143a39bc2090935 0x16b2287c14d099a 0x11cc39cc51b0b8a))) (q (q (w 0x1cf60ee871b0e77 0xa8239fc4530735 0x13a23a0c29f059a 0x171428d44e9899a) (w 0x190434980168e87 0x158c2b985208c83 0x16042d085608d27 0x1cd23a2c39b063e)) (q (w 0x69c0a14735847a 0x35406b813e8e8f 0x1d2e2d885ae8e93 0x16123a6c7190b59) (w 0x14340a645858b9a 0x17363a6846e8a1b 0x6860d080ef0285 0x185e3068617002d))))) (q (q (q (q (w 0x1d3e1ea81a70281 0x123a3a8c5b10b8d 0x1e405f475386be 0xb5420647558136) (w 0x1d5e12a83aa881b 0x152a3acc455037d 0x130a2a5c56d0b62 0x14284875b8b52)) (q (w 0x81410681548ebb 0x143ad8552840b 0x6a40de475b8556 0x1d862d485528ebf) (w 0x72a203c4070751 0x6a40e9476383da 0x1d9e070839a8ecb 0x1032265c4cd0995))) (q (q (w 0x50c1d581630882 0xe5a206c0f50752 0x15742be831b08a2 0x15cc2b34441899e) (w 0x38409444cd8a4e 0x159e23d848a8a4f 0x15f61ac80850639 0xe223b4c47b091d)) (q (w 0x13340eb47038e06 0x153e2b9854e899b 0x171a2b9c2450635 0x122c190855f8abe) (w 0xea41d583eb047e 0x123c226831c8ed7 0x134426985c70ac6 0x12268c51d0a42)))) (q (q (q (w 0x1492261c4c50986 0x115418e44c589ae 0xb4420744d38382 0x1982168c443088e) (w 0x122a207c65b048a 0x135428144d7858e 0x147626a85288a07 0x148a290c2fb052d)) (q (w 0x91c34e44d589aa 0x1d740a645238496 0x14a62a583888a4b 0x5322a5c4d1037d) (w 0x114c0e945098a12 0x1d762af831c8ac7 0x1db618e844d0915 0x5522a9c5530555))) (q (q (w 0x1134247476f8402 0x133c2ae85c30636 0x167e2d0859e8abb 0x15be1c4843b0ade) (w 0x12a625484af0ddd 0x12a437b84b50de1 0x5960b281ca8953 0x176a257c5a10a99)) (q (w 0xc6a25ac2fb0602 0x12f4002454d86aa 0xd6418e44bd897e 0x14062d08500897f) (w 0x17ca266c4cd0661 0xd642fd45db86b2 0x1dce0d481d68ee3 0x189a3bac25d0755)))))) (q (q (q (q (q (w 0x113c24747778432 0x146c2e181bf0ef3 0x1e419444cf899e 0x19441b986548a37) (w 0x1dee1a084788b87 0x152a3bec0a50c59 0x17e22a5c1f9010a 0x122a3bfc35706be)) (q (w 0x7dc246478187da 0xdcc335478387ea 0x1e1e1ba862c8f0b 0xdec30e478986e6) (w 0x1dbe103876e8f17 0x1e363c4878b0d91 0x4a23c7c3730d71 0xd8c2a547918a06))) (q (q (w 0x1e4e22983988a97 0xe840e447958382 0xc721d0c4790932 0x1d442bf479786c6) (w 0x824373876e8f33 0x1d763ae848e8dcf 0x1e6e0a880fd0391 0x1cc23cec0d9039d)) (q (w 0x167220ec41d083e 0x16c42bf459d8b62 0x16262d085888aff 0x16c634081db0cd5) (w 0x16ba2c0c5a10b01 0x1e7e24787518ea2 0x1e8e23d87a188de 0x1d36237874d0639)))) (q (q (q (w 0x12623d2c5ad08dd 0x104c35747a78802 0x25c19347a98d66 0x1eb611f82988f57) (w 0x123d7c2ff0531 0x16414c44cb8996 0x166e2cd84328f63 0x1ece33d80a50c4d)) (q (w 0xed23dac26d0771 0x5940e647b78716 0x16762ce85ae82cb 0x2c600480070161) (w 0xeda2d7c1ed0f39 0x1ee6136879d8716 0x1eee2ee81950d65 0x5523dec3ed0c4d))) (q (q (w 0x1e5a3dfc20b0406 0xa419347c1810a 0x19a40ef86568f87 0x7840ed867c8f8b) (w 0x1d8429e467d8f8a 0x19fa3b0c24f0556 0xa1a052c62b014a 0x8f41424287847a)) (q (w 0x98e11d8262850b 0x98212fc23b04bd 0x35c08f42618476 0x47e1f4840a81af) (w 0x3ea07ec0d501f9 0x35407f40fb81aa 0x40606a810081ff 0xffa1f4c3390f55))))) (q (q (q (q (w 0xf841fe43ff87c2 0xfee1f083fa87fb 0x45a08ac0cf0229 0x3440d940cf819e) (w 0x45e119825081a3 0x9da0d9c233049d 0x8d413d424f846a 0x8d611a827884a3)) (q (w 0x108a074c0cd01d1 0x8cc126427787c6 0x9e61f18424849b 0xe3213dc3e30841) (w 0x334075438d87ca 0x3b606680ec81d7 0x1c120a9c1530f35 0xf8c20e440b8572))) (q (q (w 0x33606684ee883b 0x12210c4c90009 0x131c00244238982 0x1096282814c800b) (w 0x532260c5070299 0x14440bf414d8a16 0x5fe289817e898f 0x7aa068c51901a1)) (q (w 0x154415541eb8a56 0x13be2aa82aa8993 0xe32155c5570555 0x15e41c645058aea) (w 0xe362bb838c8a0f 0x115a285c5a508ad 0x16fc24244578b4e 0x12162de84848a23)))) (q (q (q (w 0x142a0f5c5c503d5 0x1684263450b8b8a 0x13b629c84ec898f 0x5fa26ec53909b9) (w 0x16e4212417f8a72 0x13262dc84c8884b 0x1302211c5bb0845 0x16a427044c18b76)) (q (w 0x13c62d484f089c3 0x1512289c5a90a79 0x16a428245198b52 0x162c980048a0b) (w 0x14fa0a6c5930299 0x15a4210452b8ad2 0x13be2b484ee8843 0x13d229ac5370a69))) (q (q (w 0x14dc27d44f58a6e 0x138e29b84e289f7 0x145a297c5370a5d 0x14dc06845178a6e) (w 0xad615a801681a3 0x5a11dc23b002d 0xabc00b423d847a 0xae615c8016855f)) (q (w 0x5a29bc64d002d 0x1a0c00b45398d1e 0x14fe34380168a7b 0x5a2a2c697002d) (w 0x19b400b45518d16 0x155e34880168aab 0x5a2b4c659002d 0x17d400b45758bb2))))))) (q (q (q (q (q (q (w 0x5600a82bc802f 0xaf2006c00d0579 0x34c28340118022 0xe36069838c857b) (w 0x14da069c0d30a09 0x18f429c45058c5e 0x14de31a853c8a0f 0x151229cc6370a7d)) (q (w 0x18ec2a8453d8c8e 0x151631985548a7f 0x15a22a8c63f0aad 0x174c2ba45558c62) (w 0x5e2f680168aaf 0x1032205c2b10815 0x3843ca440d879e 0x15d6070839c8ad3))) (q (q (w 0x15de070873f0379 0x15e60d681ab0a49 0x7340b2802701f9 0x1d0c37d85768b27) (w 0x15fc3c981bc8aef 0x12342e485c709aa 0x126a2bfc0e107da 0x6fa2d0c11f02d2)) (q (w 0x7740d484710e72 0x169e07a81cc8b4b 0xf840ad82c70e61 0x198a2d4c3990736) (w 0x1aa22dcc6670826 0x7322ddc6d5048a 0x168424b45bd81e6 0x16762ce843a8b43)))) (q (q (q (w 0x112c28f85810731 0xfb4070857f037a 0x72228fc57f089e 0x54e0a9857f8056) (w 0x122a2dfc53b0499 0x1bec38083990896 0xc3c186875a8b8b 0x172617d82988b8f)) (q (w 0xe6a294c5290531 0x1e422881cf01b2 0x47a2e9c3210636 0x1bec2e945d982ce) (w 0xb5c2ec45d38e32 0x126424d81c90bb3 0x42408785248bdb 0x54e0a981ca8beb))) (q (q (w 0xed231ac2190c35 0x18fe1c58413021a 0xbbe17782f70555 0x1eda326c3ef0865) (w 0x1ca421d4659821a 0x16341ff466d8712 0x6c40ea43ff89de 0x140628085b28d07)) (q (w 0x1262343c34f0635 0x8e4346839707d6 0x52410f468b8466 0x88c316421b8436) (w 0xe442d1421f8c26 0x1a3e08683b68d1b 0x75a129c36704a5 0x4429e46918216))))) (q (q (q (q (w 0xeca34bc6eb001a 0xe22382c38b0826 0x1234372472985ee 0x171239cc3e107ce) (w 0x14ca39fc3ed06ae 0x14ce0f1821d029a 0x123a3adc3e70915 0x1e6e0f9879588fe)) (q (w 0x1f160b881730949 0xff23e3c4ad0931 0x1f261f084c90b16 0x6660cc84250a29) (w 0x156228ac0230739 0xff2181c3030992 0x132c2a043fd82b6 0x15661198023049a))) (q (q (w 0xe623e5c4630d01 0x5c40e947cd87ca 0x1d6e1f0875a8f9f 0x11023e8c1590925) (w 0xeda220c3f70492 0x5bc3db47d3807a 0x16042d947d582e6 0x1f5e1c584750732)) (q (w 0x72a3ecc2e10765 0xec3e947db8412 0x1f76160824c8fa7 0x8723efc4670dbd) (w 0xe2c1cb47e183d2 0x38e07185148fc7 0xe7228ac2090391 0x1bc21cec2c50596)))) (q (q (q (w 0x1bda3f2c4ad0972 0x1f963f286ef0966 0x1f323f3c2cb072d 0x101407e47cd87c2) (w 0x1fae010812c8fd3 0x3400a80110a0d 0x1f460ad87d08a0f 0x1fb614c854f0b69)) (q (w 0x190e10486430dcd 0x1b9e04d82650669 0x1fbe1f083e5072d 0x3223f8c4810949) (w 0xb4c1b440c38186 0x16242d940c9864e 0x83420284988b13 0xb0416186f8841b))) (q (q (w 0x13bc2c683fa8587 0x1fce23e848e8df3 0x5400680110a7d 0xc3418d453f8d82) (w 0x196416f83b68feb 0x98216fc10d0716 0x1fde192832705a6 0x1ae2004c0090122)) (q (w 0x1bda3fcc61b06f6 0x13ba3fdc62b06f6 0x154a3fec37706da 0x1a1a3ffc37706da) (w 0x131427e4687861a 0x1bac00a8696898b 0x200613c84348d2f 0x552401c2f90711)))))) (q (q (q (q (q (w 0x17720d2c1a5033e 0x834110480585fa 0x201e1ab867e841b 0x15762e981ed0ab9) (w 0x174e3a08263053d 0xa8615087410611 0x1eda2bfc57f0395 0xd9c24b47418822)) (q (w 0x1fa40e444038806 0x1f623f4c4990afe 0xfdc1cb47d984d2 0xb5413042438486) (w 0x202e01f824e9013 0xfec0d9852b0b19 0x203e08981d6901b 0x1e8208ac2710229))) (q (q (w 0x1d2c23747a1889a 0xdd4307456d8ada 0x194423186548e97 0x72a408c37506f6) (w 0x11ec3864813812e 0xc2c3a648158826 0x20662008496902f 0x10ea408c8110c1d)) (q (w 0x9a41d9481b8602 0x15b41c44415882a 0x17b240ec2fd0adb 0xe8c07e45ed8fd2) (w 0x1e6424947e9805e 0x12f429d81b28f33 0x1c0e3818492903f 0x1fa207ec16501f9)))) (q (q (q (w 0x9143a2416582ca 0x208612283208fd3 0x1292411c38b0731 0xc722e5c47b0b96) (w 0x16aa1a3c345068e 0x10a425348258dfe 0x20a604281be904f 0x1a22415c1dd08e5)) (q (w 0x118c34a482d86ea 0x185630a882d06f6 0x1d9a416c2fd0a51 0x3ea417c2390466) (w 0x19405f483182ce 0x20d612a83269067 0x20de204820b0931 0xc9a41cc4d50b05))) (q (q (w 0xc92169c32505a6 0xa0c19a40c98192 0x101c12f83aa8507 0x20ee02e8140880f) (w 0x1c7a41ec82508e5 0x7e40df471f815e 0x2106140829e907f 0x6fa421c1a90a15)) (q (w 0x77441f48458352 0x69c224483f8352 0x2b404680768893 0x21260ef8474908f) (w 0x129a141c0af0505 0xb3419142e785ce 0x164e0328592859b 0x12ee1e984bb0ef5))))) (q (q (q (q (w 0xc6a385c33d0e15 0x7323bdc3570b9a 0xce4192484b812e 0x20c41d3484d812e) (w 0x23c41a48318756 0x2146032874e909f 0x2fa429c339064d 0x2fa014c029005a)) (q (w 0x24c29c45938b26 0x3d40e44855811a 0x66e0cd872490af 0x67608d819d0281) (w 0x1ee413681250529 0xb2c1a282aa824b 0x84c10b87308e4b 0x1fc04384ca90b3))) (q (q (w 0x246048807690b7 0x1d4a2bcc579037d 0x123a3a9c47b03f2 0x1a44075485d83ee) (w 0x142421084f1014e 0x57c249485f8a1a 0x1c043a181f7037a 0x75c01f833090c3)) (q (w 0x16dc2d5851d0aca 0xdec3054863814e 0x219e13683b690cb 0xed204cc0990b79) (w 0x16b22c4c4710b12 0x16f623783ed0b8a 0x20d2305c3750c15 0x10442534869866e)))) (q (q (q (w 0x9142ae87a490d7 0x12cc21382d08f4b 0x21b61008856884f 0x1ca2437c0650285) (w 0x118c31c472986aa 0x1d92305c6450c16 0x21943054639907a 0x19160ee873a8c17)) (q (w 0x34a1c6c2390719 0x8e415e40d38472 0x1cee2568836857b 0x213a41bc09710a9) (w 0xb3c166483d867a 0x6761e1819c859b 0x102a392c3e10e49 0xd84220440b86ca))) (q (q (w 0xffe1f083fe8883 0xb0a106c4b30419 0xb42e942c386c2 0x38439e402d853e) (w 0xd3c1aa82aa909f 0x1d9e1c5876690ab 0x78c03887d30a49 0x4a40e081bd02e2)) (q (w 0x140c26a876503ae 0x182c08681a90a3a 0x4a40ac81bc8a4b 0x6a428184d50a4a) (w 0x13140944525821a 0x196408687d502fa 0x1f4c0388420898b 0x7041cd81d70046)))))))) (q (q (q (q (q (q (q (w 0x13f43a186fb0dfe 0xe2c30a81a909fe 0x13f6305810d01c2 0x1354292801b0381) (w 0x115a27fc6150352 0x1084126847d061e 0xa34163843107fa 0xe6c1cc85a9003e)) (q (w 0x4a401b84ff0b06 0x14ac2c584fd025a 0xb7c30a850d084a 0x13141c5810d076e) (w 0x19641f180e10352 0xc5422b43fd8c16 0x171c22b43158906 0x1f24289847f049a))) (q (q (w 0x93630582c70aa6 0x115c25e830d0b7d 0xff41268483062a 0xa34163843102b6) (w 0x13fc2c1839b0732 0x19641f182df0c2a 0xedc09680370252 0x936305838b021a)) (q (w 0xf8c28483f104ed 0x70218ac60b0b22 0x182c40f40e781ce 0xc7434981c48863) (w 0x125c24c834d03da 0x1604092839a88af 0x156c2b08585095e 0x4961c5830b0ae6)))) (q (q (q (w 0x25c3d581651095 0x20e41cd4165867e 0x157c3cb44838382 0x13162278455091e) (w 0x13f60f181e503a5 0x5cc0b885630769 0xbc1d182608a4b 0xb4e04b87ab05a6)) (q (w 0xe8e17d83ed0e05 0xe2c2b1c26d0765 0x141e36785068b23 0x14f22d4c4510e99) (w 0x8c22dfc0af015a 0x9b41984227844e 0x27c0d881d68d27 0xd8426b831a8363))) (q (q (w 0x222367c7010e32 0x1d3630584bd09be 0x212a3e4c15701d9 0x1b2207ec09701fa) (w 0xe1430f47d586f6 0xdec30c43858daa 0xdec310481f8d52 0x2072432c6df1073)) (q (w 0xda4194481d86be 0xabc15c823b10e3 0xca6130832890e7 0xfb4381c35f0e05) (w 0x181436986a505f6 0x1a6a352c6ed0de6 0xdd435d86c30746 0xdd42fd43a386be))))) (q (q (q (q (w 0xd7c2de43a38746 0xe8c30f85eb0c4e 0x18ac1ba86c68747 0xe8e35283a30b7b) (w 0x21c2352c0970b4d 0x25c15982bb04c2 0x1bd2159c209067a 0x21d6314887186f6)) (q (w 0x61c2158285009d 0x13c253878c809f 0xe8a027c11907b2 0x46441d804f033a) (w 0xce419e831710e6 0x36410481ed067e 0x264159819b0ede 0x1a9442580d50402))) (q (q (w 0x25c05b822d0452 0xac41a58328809f 0x25c0278091018a 0x2dc100833d0132) (w 0x25c439404f8d4a 0x1fb4237409181aa 0x13e05e804e816f 0x72a08cc34d0ad9)) (q (w 0x1e32027c097009e 0x1c5416941878966 0x8ac11681410276 0x18a41ba86c4833b) (w 0xfb43cc8822850b 0xf541e286ed0db6 0x1bcc302835f05a6 0x4dc09c819d0da6)))) (q (q (q (w 0x204c06c820903da 0x2420cec0f5009e 0x24610480991076 0x50404880650011) (w 0x246027822b01ea 0xadc150c2870541 0x61408d80c905a2 0x19040aa8009015a)) (q (w 0x8b402484790dc6 0x8ac0488135017e 0x25c06a80f5033a 0x204c1008209040e) (w 0x25c0e68099009e 0x46c16882a0833b 0xaec15b8155030a 0x21cc00480ad0192))) (q (q (w 0x2641048201045a 0x4cc07780f501aa 0x4d405f8049026e 0x72c02780971096) (w 0x17142cd411b812e 0x1b0c2ef830107da 0xdd43de85c48267 0x4ce099846f0b5a)) (q (w 0x62209ac3750c3d 0x1b1c0aa81330822 0x189a099c6bb0d82 0x15b41ba85d10602) (w 0xd3438841338266 0x1d3c16941378266 0x3540578047026e 0x8ac10080ef01b2)))))) (q (q (q (q (q (w 0x8a407a819d0412 0x204c0488139017e 0x13c04b884b0236 0xadc0368132808f) (w 0x2405680c90e9e 0x11c3888873069a 0x24409c80bf0452 0x204c10482010456)) (q (w 0x36407a80ef0236 0x13c0ce884b01aa 0x1a8a004c0970132 0x1d32023c30105fa) (w 0x10e2027c09f014e 0x15a2036c16f02f2 0x56c1ff40918df6 0x11ca04cc4330872))) (q (q (w 0xec05540c98f3e 0xcd208dc1d503a6 0xcd2024c049009a 0x1cc2020c041008a) (w 0xe6c1cc82c707e2 0x151c11a40458c16 0x4de305841c8267 0x12f209cc60b0be9)) (q (w 0x182c00241558c16 0x6163058422800b 0x132a0c4c60b0b8d 0x182c261419d8c16) (w 0xa8630584208457 0x143a158c60b0a19 0x182c28442b38c16 0xb4e30584248577)))) (q (q (q (w 0x532194c60b0981 0x182c398414d8c16 0x66630581988747 0x14ca1e2c60b0ab1) (w 0x182c42c43d98c16 0x1076305857887e3 0x217a210c60b10b5 0xce436244238c16)) (q (w 0x3843284425867e 0xf5c437442b8d76 0x13060aa84d8897b 0x3ae07582a109e5) (w 0x130e22f84590d01 0x1fa2265c2fb0871 0x116c36f45098716 0x674155450d88b2))) (q (q (w 0xbac13382928a1f 0x15660f084748a67 0xed22bcc2fb0ec1 0x14742c281d708a6) (w 0x7022cdc5b70b56 0xfdc1d145c781c2 0x9c09e45f588fa 0x8407540278282)) (q (w 0x10ca075c1bd037e 0x16cc2cf841905b6 0x9bc21082bc8833 0x614390460584da) (w 0xdc41b585528c17 0x5ae0b5806a8d4b 0x134a369c2410a1d 0x16dc2d684d50e32))))) (q (q (q (q (w 0x8d236dc47509a7 0x16da371c5530a32 0x1bb642481df0f22 0x140623a8501025d) (w 0x15b2379c10d0ec9 0xfd41d1471186b2 0x77c086812e8e43 0x1bac1bd86248e63)) (q (w 0x16cc2cf881a8dd7 0x4ca3c8c3ed08e2 0x23c05f4133833a 0xdd43124799815a) (w 0x5740b083988c4b 0x1ef60ce85468f3f 0x9143b347e9849e 0x1306260805a8fdb))) (q (q (w 0x20ee23e83510915 0x216613b82b30b2d 0x15ca31fc5850c7d 0x3840de455f8abe) (w 0x217e1ab87a490b7 0x1fd612283510fe9 0x1e72169c2d30b15 0x8aa13ac10f04ea)) (q (w 0x122a437c2bb0216 0x1232439c47d068a 0xe8c246c47f03e2 0x10e40ad843290ef) (w 0x21ee1aa838890f3 0x73a367c30b0d9d 0x40c433487d83da 0x21fe22583b490cf)))) (q (q (q (w 0x200a440c3d50885 0x29c115480386b6 0x5d40be83b49107 0x221e04a80be910b) (w 0x222608d800509cd 0x4b2419c33b1065 0x13fe070838b09fe 0x1b0238bc2450e2d)) (q (w 0x1896375862508c6 0x4ba360c1030ec9 0x1bae11a8037007e 0x222e17082db0871) (w 0x1a1a446c2dd0661 0x223e2a082ab0366 0x1f9e12487e70635 0x22461a8847d0191))) (q (q (w 0x151c15587f50469 0x1fd6124831a8a8f 0x19640d883e30a1d 0x11a436f4893821a) (w 0x5bc067446988ca 0x4b244ac12d0262 0x14c410e403f807e 0x4bc0a280ce8a63)) (q (w 0x33e44a87c901da 0x168a076c4330dc1 0x13cc0674145890a 0x12160c282a109ee) (w 0x1f2609687c9025d 0x5360ff814d0a59 0xe0423d86cf0555 0x99c28741ff86fa))))))) (q (q (q (q (q (q (w 0x4241d14381848e 0x79c2d1427384e6 0x181c38986088a5b 0x1faa44bc5f10d9f) (w 0x8409847eb8036 0xf942d148998036 0x63415d489b87ce 0x8c1228484913b)) (q (w 0xa341368894890b 0x228603784c0913f 0x3840d480db0199 0x5660ac8128819b) (w 0x9b4451c4ef0719 0x13bc0a248a584ce 0xaea0a2c267114a 0x154a453c193031e))) (q (q (w 0x22721a8c36106a2 0xf241d7489d8322 0x130409643af8802 0x8ac15d889d02de) (w 0xa34242489d8c2a 0x7cc248448584da 0x228409741f388fe 0x4e444e81289143)) (q (w 0x185445048a98c2a 0x13f445381289143 0x21c06f871a89fb 0x22ae1638492914f) (w 0x168a456c1710575 0x122a457c1d303d2 0x22ce0e988b1889e 0x6b40a2852d037d)))) (q (q (q (w 0x51618588a50702 0x225a1d7c3af0bed 0x1f6c335452d86b2 0x190e32181ce912f) (w 0x1bda296c34d0a59 0x9bc0a24897912e 0x9041378380828b 0xcc405184208703)) (q (w 0xc2c12083810556 0x22d61c1837f00fe 0xcc401fc037007d 0xdfc15584210146) (w 0x4b2051c30b0706 0xfc198803b006a 0x22de04285ea807f 0x1e3245cc3750c55))) (q (q (w 0x119430948bb895a 0xcac45ec3750f1a 0x36c0fa81c4917f 0x1c940d6819c9183) (w 0xc7c2b481c10496 0xcc22b4c0e1063a 0x6b416e83830c16 0xc7c0e085690496)) (q (w 0x70607086150616 0xcc22b4c1ab1151 0x1d841158145013e 0xb141b883730d4a) (w 0x1c6418e831f068e 0x135445385650b5a 0x218c2d5889b0b6e 0x78418584750352))))) (q (q (q (q (w 0x75c0868132828b 0xee40be8276868f 0x18141c6810d0de6 0xa9c1a4888f0b46) (w 0x6a444d85850552 0xd1a153c5970616 0xebc3d94347865e 0x48c21b80a50c3e)) (q (w 0x9e40de876501b2 0x14440a481e703d2 0x6a40e882bd0b46 0x1ca413b40a58b2e) (w 0x43437983b902fa 0xb1c1a38331014a 0xc6c11f82410582 0xdcc1b586a510aa))) (q (q (w 0x8ac2cb837506e2 0x514042807f0842 0x16b438c851d0c2a 0x16d438e85850aca) (w 0x135445385b30b3e 0x218c2d5889b0b6e 0x78418584750352 0x11842ff40a5917e)) (q (w 0x1a9442a87f4828b 0x1fc210822b06e2 0x218c05280e10e36 0x22fc0d488a71136) (w 0x13542d586150616 0x11d42d687190b6e 0x222c1fd40a583c2 0x1c641ab831c8293)))) (q (q (q (w 0xc2c0f084750b5a 0x182c44f833083cf 0xf8416380a30862 0x6dc22783190922) (w 0x6e401f818509ee 0x185403f80870616 0xd44305888c836f 0xc2c01f822b0146)) (q (w 0xd8430a807f010e 0x7a61ab831a8373 0x1c042db8503036e 0x16b438c85ab0aca) (w 0x79c18581e108ea 0x18141a485a2836f 0x22d430583310702 0x1fc04385650c2a))) (q (q (w 0x124a13bc30b1136 0x5dc03742798376 0x227444a812900b6 0x7c40fb82b11152) (w 0xa840f08279037a 0x61427b815509b2 0xb0416382c90c2a 0x10842a082770366)) (q (w 0x137426a85030c2a 0x21c2d687010b6e 0x16ac0db889b00fe 0xc6418581e108ea) (w 0x14841fd405b83ce 0x13bc13780530b1a 0xdac24982c70ec2 0xfc06d81bb06e2)))))) (q (q (q (q (q (w 0x140c30a831900b6 0x15942d687010b6e 0x79c04385b50a9e 0x16ac05281b71136) (w 0x16e18581e108ea 0xb741c180a90661 0x108400282ab09ce 0x1fc04386150616)) (q (w 0x29402d81e880df 0x78423a85ad0e32 0xfe42b4405b8616 0x4cc1c587d70b46) (w 0x15cc15483490662 0x28c0dc806f0c16 0xfc0e0808700fe 0x16c07084410f9a))) (q (q (w 0x135428186150616 0x16b437d87190b6e 0x78423a85ab0aca 0x4341dc405b814a) (w 0x1d940b888a080df 0x36c0348423020a 0x18540aa84db0352 0x1a424481bc80d3)) (q (w 0x1bc15e85a308fe 0xb6c17182e10526 0xc641b0835105ba 0x161426e85030a3a) (w 0x1c643e085b50a9e 0x10842d5889b0b5a 0x218c0f3807f0456 0x229c30a830b0352)))) (q (q (q (w 0x78423a85b709aa 0x4340dd84fc80d3 0xa9c2d182bd1122 0x1c64281851d0692) (w 0x229c03f822b0542 0x10840ff85b709aa 0x6a444d886303ce 0x11d42d6830b0b56)) (q (w 0xb041c440a383c2 0x4ce30a82ab0153 0x36c09381490925 0x6a426a81e1037a) (w 0x5c40944127854a 0x7dc15881050eca 0x168c23f81270376 0x6cc14b806f057a))) (q (q (w 0xa9416e82db05c2 0x1a418d80a30266 0x108415085410b1e 0x147430a81e700fe) (w 0x153c2c287010a06 0x16cc2cf85b50e3a 0x229c2d68719014a 0x16ac44d85b709aa)) (q (w 0xc2c23a81a910c6 0x1d92034c05b03c2 0xac4082852702e2 0x1fc0f881f70542) (w 0x1a4070871b037a 0x6a4453889b10c6 0x140c26a80a500b6 0x11d42db85ab0a3a))))) (q (q (q (q (w 0x16e30a830b03c2 0xcc4349828d019d 0x16c1b9852c80d3 0x14ac27940a3902e) (w 0xec14b87c90366 0xb7416d8331006a 0xec19840a58002 0x13cc13780530f92)) (q (w 0x405284ef0ec2 0x13cc27c80688003 0x1214198406980e2 0x8c30a830b0c16) (w 0x19ac2328656814b 0x13bc03480a4819f 0xc2c01182410002 0x8c30a87610c2a))) (q (q (w 0x2961ba861080d3 0xdd431580790fb6 0x1a0a051c05b0146 0x7c0964127813e) (w 0x4ce0d8819d004a 0x88207dc40901f5 0x189420641498c4a 0x6ce31282d082ef)) (q (w 0x1efa0dbc6250edd 0x189410241b98c4a 0x36312800c8383 0x52008c6250021) (w 0x18940d240158c4a 0x79e312820c834b 0x109a0cdc6250335 0x6bc2d141e98c4a)))) (q (q (q (w 0x8360d788ae840b 0x168a110c4870145 0x41403981270fc2 0x14d40118133033a) (w 0x1a9406980010267 0xdcc1b883750556 0x2a2000c56506d6 0x9de2da871d0632)) (q (w 0x1d6c372427988ea 0xc2c13c8000851b 0x14742d5861500b6 0x16d42a785b70a06) (w 0x11d42d68701051a 0x1a2000c2210632 0x1c7414680010152 0x140c38085650a9e))) (q (q (w 0x16dc2d685ab0b6a 0xdd4110805b08ea 0x618c836b06e2 0xe22034c27708dd) (w 0x67403883310516 0x1c742d585650616 0xaac01187610b6a 0x16b4380828d00d2)) (q (w 0xdac110831908de 0x175a13bc61506e2 0x14c14b82fd08d2 0x1a43b0827704de) (w 0x16d4380854f051a 0x40ef846f0b5a 0x88430a83190046 0x61b5837306e2))))))))) (q (q (q (q (q (q (q (q (w 0xdd4000877b0c55 0xcc2000c2210616 0x1d8c2484069846a 0x1c041f083e70cca) (w 0x11fc10242358b5a 0x123c0fd83fa840b 0x1f4c290844b0916 0x1a4c13680530b16)) (q (w 0xaac3b084c9033a 0xdc430a807d0152 0x1dec011835706d6 0x15942d687010616) (w 0x1c742a785ab0b0a 0x22213bc46f0b6a 0x1d84271869300e2 0x2a401186150556))) (q (q (w 0x8d42b2871d04ee 0x1dec23785ab0b6a 0x16c18580a306ae 0xdac1b8800100f2) (w 0x41ab88168003 0x28e00685548003 0x611080011171 0x2a60c7818d0605)) (q (w 0x4ac06c81cf0c21 0x8d628180350443 0x8d419880370441 0xe8c1c481070152) (w 0x1e430a81ed03f6 0x2a41c442218a06 0x86c01c817f0153 0x165413d82ab0a6a)))) (q (q (q (w 0xe6083861509de 0x4aa0bfc4650a89 0xe419880370152 0xfe41f683a3020e) (w 0x18541108493072a 0x8ac13a879b0a06 0xdd41b8836b0d4a 0x16142b285b70c2a)) (q (w 0x1c042da871d0b56 0x124a01cc46f0b5a 0x4ae2e280a98b5e 0x20c03e805b0071) (w 0xc6c00085730882 0x11bc2d6830b0e32 0x159c068868c8073 0x1e6c01c847b03fe))) (q (q (w 0x16ac38c87010636 0x16c185846f0b5a 0xe603e80010c2a 0x189a068c79f03f9) (w 0x87c30484a70966 0xfb413987b70822 0x11fc068849307f2 0xcc4371838b0b46)) (q (w 0x224001807100e6 0x15942c284e10a5e 0x1a9415586fb0e02 0x91412485ad0b56) (w 0xdac3bd846f0496 0xc2c1ba837106e6 0xe4000861500b6 0x188a01cc357102e))))) (q (q (q (q (w 0xe601c80d186ea 0x8741c881e30921 0xd241be85350266 0x434371854706fe) (w 0xc0d88127020a 0x14742d581df0c2a 0x110438085b70a06 0x1c6418d8573063a)) (q (w 0x401c88490b5a 0x4ba093c2dd0616 0x6bc0ec80dd115a 0x218c085803f006e) (w 0x49c044874d09c2 0xc6c125804f0662 0x185402d830b063a 0x16dc281851d03be))) (q (q (w 0x16ac2b285ad0e32 0xd5c00080391092 0xaec08286ec809f 0xfe41028089913a) (w 0x140c2d581df0722 0x185411588490b6e 0x140c0ef8088824f 0x185411588490b6e)) (q (w 0x112c0fd84908113 0x49c0f983990112 0x16dc28181df007e 0x15942d687010df6) (w 0x154a044c8490b56 0x1104380839510e6 0x20c04486150456 0x15cc18d879700fa)))) (q (q (q (w 0xd8c42485ad0e32 0xe4000830b009e 0x4ce1b18492824f 0x31c45081711165) (w 0x49c16d82e30266 0x185411582bb020a 0x1374281851d03be 0xe4c10280dd0b6e)) (q (w 0x20c04483950b56 0xc6c2b9879700fa 0x13c1b1830b0e32 0xe442485ad0e02) (w 0x22c443140c78002 0x20c0448395018e 0x1e5c2b9831b00fa 0x77c185804f06c6))) (q (q (w 0x21242d687010e32 0x21f2027c0010072 0xd8c3cb849100f2 0x19943e680d90c02) (w 0xc2c02783e107ce 0x1c0437d871900b6 0x401c88490b5a 0x82425685ec8073)) (q (w 0xdcc44b862b019e 0x16c40b807906ea 0xe4000838f0242 0x1f603c8816809f) (w 0xc04f889300d1 0x1bac0b882b08007 0xcc40d781d901ba 0x218c085803f04ea)))))) (q (q (q (q (q (w 0x1464001822b014e 0xdc41b586a509de 0x16dc281851d03be 0x21242d585850aca) (w 0xc6c12486150496 0xc2c2d687190ae6 0x602780011092 0xdcc1ac86cf0c21)) (q (w 0xd3401c805b06ea 0x542a240018002 0x442a84003801a 0x201cc00d002a) (w 0x574074400181a2 0x1c041f6873f0926 0x16e21481b6809f 0x183a034c7010255))) (q (q (w 0x1d0431040838002 0x6840f481030366 0x186403283d50e9e 0x161431384b3034e) (w 0xe3c237885f0b56 0x13c31540898c56 0x92c12486a509e2 0x11bc2d687190636)) (q (w 0x6d430a830b0112 0x16b2027c0010106 0x1a61f6846f00d2 0x13c041c8b70c21) (w 0x8c2027c62d102e 0xdd4027405b80b6 0x15b43948578809f 0x11bc2da871d0466)))) (q (q (q (w 0x3d41e583aa8113 0x5400880a2818f 0x6000874a8147 0x31a093c5a70da1) (w 0x18ac30f877b047e 0x222063c30b06ea 0x16b438c831b0046 0xc2c1b8836b08de)) (q (w 0x22406381268113 0xdd4041408980f2 0x602780010112 0x4c005800f02fd) (w 0x600088168017 0x4e00680150a09 0x205a027c07d0fb5 0x13c30885eb010a))) (q (q (w 0x6f2000c00106ea 0xcc2027c48f089e 0x17aa03ec0a704de 0x41ba808386b2) (w 0x226232864a8003 0x4a063c3010bad 0x4400140138022 0x49e1ac86088007)) (q (w 0x50a095c4170871 0x3d443683d10336 0x61b980008267 0x4fa0bfc2470da5) (w 0x1f9a08ec11d0782 0x66e37d87190716 0x17ca0d0c41b0869 0x34400041af810a))))) (q (q (q (q (w 0x3461ba86288003 0x1bd20d9c37b0c2d 0x41b9845f08ca 0x7ce225876a83d3) (w 0x12cc0d3805b094d 0x7f600080d080b7 0x7fe20083cb0751 0x50c0c081c110ad)) (q (w 0x27c0bf421b827e 0x87e2af848e843b 0x87e10f81ed0391 0x7414a826d0a19) (w 0xaac1fc84f501d2 0x11f41cb82430736 0x1854090821f0896 0x15cc2b0858103fa))) (q (q (w 0x15742a485330616 0x1432074c24506ae 0x3a406c839b0716 0xd5c2b985610b02) (w 0x3a60fe830b048a 0xdcc07484590d51 0x116437b40e983fa 0x7f4074821f86e6)) (q (w 0xdcc22c86d481d3 0x4fc43386de8443 0x1aa429e805d023a 0x156c2c281f308b2) (w 0xf3c1b98357063a 0x1e404680930442 0x7f4074830b039a 0x47407a8220823b)))) (q (q (q (w 0x7f410f80e903fa 0x47613182a281d3 0x604016804d01ad 0xf5c25e813f039a) (w 0xb622d834100ca 0x174c15682e50239 0x1341178140823b 0x3cc2e9811d050e)) (q (w 0x116c23c8177005a 0x3a41eb80650682 0x7f40f4832b062e 0xa4c1b5821c81d3) (w 0x1f413683710d26 0x1f6c074407d8616 0x6061ba861882ef 0x14240f9c3750c41))) (q (q (w 0x1e40c0845b0616 0x3a428a80d902ee 0x86a09ac13503fa 0x101a0bbc0f50e92) (w 0xf3c07a817700c2 0x3a40fe8317026a 0x15ac174866c826b 0x158438c82a30b3e)) (q (w 0xd643a2831d047e 0x1b7c25486090716 0xe14243830b06e6 0x164c0c58079038e) (w 0xa1c026804b0282 0x36407985d3023a 0x11640bb8479005a 0xf5c032834108b6))))))) (q (q (q (q (q (q (w 0xcac18b80e9026a 0x682016c1fd03d2 0x4441da404b8f8a 0xfcc39040e9882e) (w 0xdcc22c866a823b 0xb601680010cd2 0x7fa09ac4110131 0x2c4014417781ea)) (q (w 0x2c61a087148053 0x15842b284af00f9 0x5d41ec407d8ab6 0xb4c1fd417583ae) (w 0x6863cd83a28303 0x1bc40e3c37b0c4d 0x7f4258878883d3 0x8761ba86268437))) (q (q (w 0x17f210fc0850bed 0xbf42f44221810a 0x1b7c304857d00fa 0xb418584590986) (w 0x2c4354402d83fa 0xdcc22d802d08b2 0xb630a81fd0436 0x182203ec15d0299)) (q (w 0x161412640b1810a 0x33606f80cc829b 0x160c2bd85030299 0x6a41c580e10732) (w 0x86e39d8148829b 0x1482117c4590c11 0x214117423580b2 0x92c1f5814c845f)))) (q (q (q (w 0xe2c070874508ae 0xd0423c83cd0daa 0x195435486810b62 0xc2c22c845f0a1a) (w 0x1df4266414d836a 0x16c413681a9021a 0x117c28686550d02 0xc2c117814d08b2)) (q (w 0x5361b981b5005a 0x89a106c6ff0419 0x47c0a7815102c6 0xb5c23c83cd07a6) (w 0x126c24c865b0e4e 0x1e120a8c46d0396 0x117c0a881638412 0x199a113c14d00f2))) (q (q (w 0xc741e9855b0c7e 0x198c32d872708f2 0x17b433086490cae 0xd3422f845b08da) (w 0xd041d0422f8936 0xd041e684788487 0x2ee05d83a08493 0xc2c11782490cb6)) (q (w 0x1aa412185ec845f 0x117c0a8822f0cd6 0x161c38c84be82a3 0xf4c1c585b9076a) (w 0x43412484790cc2 0x198c32d866b0e4e 0x8242f886490cae 0x89c22d845f02a2))))) (q (q (q (q (w 0x534016846d0616 0x58c0e5878482a3 0x19240928662844f 0xa242f68661081e) (w 0x49405d8784824b 0x58c22d849b069a 0x5340168151044e 0x189a016c4b708b2)) (q (w 0x8cc0bf40bb8826 0x11641b986e8824b 0x10140a4402d805a 0xb601681fc829b) (w 0x3ee1d380fb0755 0x21120a8c1e11021 0x40c1dd416383ba 0xef41d4417f8822))) (q (q (w 0x8be0298520844f 0x4ba121c0db0379 0xb640b5424980a6 0x92e19c879882d7) (w 0x10c20c4c2370311 0x1854260424d8466 0x9be0ed83fc84c7 0x1d82139c3630989)) (q (w 0x8e445242338466 0x4761f0811c8473 0x33213bc1110a49 0x1f3402240cd83b6) (w 0x9e60ed86f2808b 0xc7a11cc3e50471 0x15c287427b848a 0xa2e149829505ea)))) (q (q (q (w 0x129a153c2fb0c05 0x10041e484430306 0x12ac3d381c10852 0x70604285fe8307) (w 0x242140c2810479 0xd9c00940918e86 0xefc3ab401386ca 0x57c0ab843a8553)) (q (w 0x9c0b3810082af 0x3dc3ba4027827a 0x7bc0fa82b081ef 0x38406d84228203) (w 0x22a0afc6150352 0x22e30a815509be 0xb2604580210379 0xb4610b81050ec9))) (q (q (w 0x216a053c0a70d21 0xb5e07082d38f26 0xa8216cc0e10731 0xb76080807b0102) (w 0xa8a170c1a910b5 0x86c12a83d105ce 0x5960b2847885c7 0xc22073c08101cd)) (q (w 0x95417182a3059a 0x7140d683c4859b 0xb8e1b28322835b 0x8c2173c1f507b1) (w 0x9820a6c7c7029a 0x7fc01484951102 0x1e406c8327064a 0x6a40e88163037a)))))) (q (q (q (q (q (w 0x10a432281ed03ba 0x100c0d3814d0372 0x1e9c137861e8053 0x7460f681f503de) (w 0x1e9c0ffc8270371 0x83c0e8885b0c3e 0x147426a858504f2 0x183c23a85b70b56)) (q (w 0x6a419583750052 0x17aa014c1f303ba 0xa601481d186ea 0xa40f9c3750c19) (w 0x7fe11481fe8053 0x98623283750c25 0x209a014c4610052 0x10fc253426f8292))) (q (q (w 0x1f1c2028149029a 0x11d20a6c1f303fe 0xc042f041f38b36 0xc0e0f6849883ff) (w 0x1ee20b2c33f02c9 0x35428a430b821a 0x94e19e8252867f 0x53c0b380970c85)) (q (w 0x146c0b1414f823e 0x59e41585b709aa 0xd06281810d09fd 0x1ee40bc87d90629) (w 0x8c1e2822b0b22 0x216c0e280730356 0xb1c1f587c703da 0x38413a87670732)))) (q (q (q (w 0x1284016882f0716 0x16b437d85b709aa 0x1ce23885ab0b0a 0x9d607087cd0681) (w 0xe2218ac14d0f11 0xd1e179834186ba 0x125c0f683eb05a5 0x222169c0e10936)) (q (w 0x7b432a864902ce 0x2260b4811f05aa 0xb4c23281670ce9 0x13540f682d70daa) (w 0x11dc2d686fb0b6e 0x5a408f82d507d6 0xc2c32e832285a7 0x161401684650cae))) (q (q (w 0x118433184770b56 0x22416986610cd6 0xdcc0b4811f05aa 0x22618a8209092e) (w 0x89408fc42d094d 0x18bc00981b90b86 0x118401c40138656 0x141c051869700e6)) (q (w 0x6e40a4811e8073 0xb8431940738416 0x1194039863d0c62 0x5b4022411f83da) (w 0x216c0dc84530356 0x1a5433586f101c2 0xe408f86d50c8e 0xdcc1b8836b03da))))) (q (q (q (q (w 0x16b437d85b709aa 0xd9c009820908ee 0x4e18a808906ca 0x82433e84650cd5) (w 0xdec30840399022 0xe41048151008b 0x4e236801302a2 0x6743ee807b054d)) (q (w 0x1a94155803f0a26 0xe6407182c108a2 0x38404885750f9a 0x18441b583710df6) (w 0x12641f583750c3e 0x16dc28185ad005a 0x1a2c23785ab0aca 0x15b423785ad0df6))) (q (q (w 0x5440ef80ce8073 0x1d2c24d834d0072 0xd9c0a784988073 0xdcc24d8039090e) (w 0x75a009c3150026 0x19ec0d4810d0f66 0x11cc2db851d0db2 0x1184333815108ca)) (q (w 0xe618a86f10412 0x86a044c33d0645 0x10cc20884a70c1a 0x19c0a580c28123) (w 0x67426d84eb05de 0x1ec06d8155000a 0x16940de80a70102 0x13b426a851d0352)))) (q (q (q (w 0xc0417b84770b6e 0xe1c18085d700cf 0x16cc2cf81ed0122 0x18541ba836b08ee) (w 0xcbc0f9409188ca 0x434253841100de 0x82404880a48187 0xcac3c6849707d6)) (q (w 0x4340d8808a8123 0x16943f581a9014e 0x8242f840cf821a 0x51406785f281c7) (w 0x38c0f6802d08ca 0x147428180910c12 0x19f2048c4770b6e 0x225a071c20908ca))) (q (q (w 0x544071811f8e5e 0x11b401684870122 0x24600988110072 0x185403380cf0289) (w 0x140c28e81ed005a 0xdd41b583890b6e 0x19e23b85b50e3a 0x119431980730005)) (q (w 0x18c403980a28007 0xc03380738412 0x47a001c32b0f1a 0xd9c001815100e6) (w 0xe4048834d06ca 0xe01684871022 0xd342b683010ba9 0xe632986550e1e)))))))) (q (q (q (q (q (q (q (w 0x1882033c3150439 0x1834230821b0186 0x11dc2d585850c26 0xc01c837508ca) (w 0x31a039c3150026 0x8c40c5856f08ca 0x1cc0ef800b0436 0x126c1a6849907d6)) (q (w 0x4c001803900ce 0xe1b98787062a 0xd02005c2550111 0x6b42bb401385ee) (w 0x22ea01cc0e110b6 0xeb2001c0030656 0x4c411f83eb01b2 0x65402c87b10876))) (q (q (w 0x1e2425c814c80cf 0x7b416a816680e7 0x22624b870f0b42 0x50a048c2c90b49) (w 0x12e422440a387aa 0x1941e882a28187 0x1842063c255067a 0x46440c40cf8012)) (q (w 0xf2c25c80c305d2 0x27c44140c38802 0x1e34256808881c7 0x46603980898656) (w 0xe2417d80730c4d 0x1c741ba8119069a 0xc067846f0b6a 0xf8c076407386ea)))) (q (q (q (w 0x30c00140ed87c2 0x4d425340c380e6 0x17ac10d82fb068e 0x121c3068627095a) (w 0x45a08cc38f0c2a 0x7e14b8293003e 0xdd41b583710231 0x167c061832b0f1a)) (q (w 0x20ac2da85b30e3a 0xdd400180cf00e6 0x1ec2d24073917e 0x2241e882cc8187) (w 0x189c180856d069a 0x19425680290ba2 0xc30c860d067a 0xc067807306ea))) (q (q (w 0x984195878d06ea 0x242001c32b0f1a 0xa0414f40298352 0xcf4032883d04aa) (w 0x1ce15480d501ee 0xb9414382530021 0x19406382e3053e 0x18c2044c255067a)) (q (w 0xc1c0064091867e 0x1c404540cf860a 0x171c16e885a80e3 0x19e423286e881ef) (w 0x47e16c86cc8233 0x4c637082fb01d9 0x188a09ac75108e1 0xf8c2c4414586f6))))) (q (q (q (q (w 0x9143f7414b87ca 0x4660a28118829b 0x21ba0a2c7590639 0xd4c045414f820a) (w 0x1854115855306a2 0x30606081ea82cf 0x5a6202820b093d 0x90a0d5c2450fc5)) (q (w 0xb433841ad83ee 0xbfc03341eb8ce6 0x7ce17b864c80cf 0x472105c3750c35) (w 0x1e6c247822588fa 0x11fc112424386be 0x94e1e38830844b 0x374411815b0251))) (q (q (w 0x16b437d85b70a06 0xdc03a87e881bb 0x221439881d903a6 0x147408681df04ee) (w 0x35442540758a06 0x1fc043888881ab 0xc3c18e415b8352 0x191a140c07f04c3)) (q (w 0x118c29e428786f6 0xaa60658278854f 0x18ea143c463050d 0xa1e306828706ea) (w 0x1fc2164c7a10639 0x77438342cd8426 0xed440583b285a7 0x1c64380876c85ab)))) (q (q (q (w 0x151216bc4730b5a 0x6cc15342d988d6 0x14fc1ba86168367 0xae415782b50366) (w 0x25419341b3850e 0x113c22a875c854f 0x120a0e1c4d10386 0x216a157c6810352)) (q (w 0xad63a187010ef2 0x13e3a18701009d 0x1c6437d87170635 0x99e13384ee85c7) (w 0xbfe179835b0711 0x1b22182c10d0ee5 0x11743c6430788d6 0xc5616783088617))) (q (q (w 0x11cc185c30b0de9 0xd062358680867f 0x36439783478e36 0x1ae443480790616) (w 0xd1e03c83468693 0xcfc2db84d50691 0xd460ee83408693 0xd2435c88690e5e)) (q (w 0x16b419f43498616 0x1a040ee871b0e86 0x36403c872f08d6 0x14a4354433f8616) (w 0x1aa42f482fd00a2 0xc941a6823f017e 0xce4193802f0b7e 0xcfe35c8349067e)))))) (q (q (q (q (q (w 0x1ae419f80fd01fd 0xac017885281fb 0x1fda015c6b901fa 0xbc2df802f1066) (w 0xac39780fd8672 0xaba07fc6b9067e 0x36436f846b0716 0x3f403c823f0daa)) (q (w 0x3fc35c833f0056 0xd4407f402b88ce 0x1cba015c02b0616 0x11c42db84d5068e) (w 0xc2c01580d9064e 0x3f635c83390d72 0xd040ee83e90cd5 0xc2c35c802b01fa))) (q (q (w 0x3f60f8814e8057 0xae01587890d91 0x1fca07fc17503a9 0x45a0b3c55302ce) (w 0x95c15341178582 0x95e2b8838882eb 0xda2153c3570586 0xc92156c2ad056e)) (q (w 0xc5c1a6835f0e46 0xade28c87fe855f 0x197a022c0450cd5 0xbec21940a5814a) (w 0xade15b82d48587 0x64c21d42d58b0a 0x67c0dc87a68327 0x6e6174856c833f)))) (q (q (q (w 0x1154187814f03ad 0xb262e682c88617 0x67a19fc7d3101d 0x8c119419f8972) (w 0x127411684968467 0xd1e13283b28683 0x1532022c4630089 0xdc12843498482)) (q (w 0x1c7a128c2930532 0x2543e14337866e 0xd4e2cc843286a3 0x96e07c825b0759) (w 0x9ce2a5808504e5 0x1a64353854b0bed 0x11c441281d886c3 0xa1c0a441d98432))) (q (q (w 0x1ce1e8807286fb 0xb421bfc4b90f4d 0x7e413942d183b6 0x1ce039808884e7) (w 0x57a044c24505c5 0x1d0c01c415f83b6 0x56e30a815a8073 0x8ca11bc2370615)) (q (w 0x8ce18d831d0eb6 0x6ca171c37d094d 0x228c285400d801a 0xd5c064430b9136) (w 0xe0e179887a8703 0x177a094c7cf0251 0x1a6c2fd8385903a 0x7521c6c00108c6))))) (q (q (q (q (w 0x1aba0f1c1e503c6 0x1bf20f2c02d0006 0x16dc2d5851d0b0a 0xe4e1ac86068723) (w 0x1c6a1cbc3010bcd 0xb760ee875f05ba 0xe5e37783970ad9 0xc74186830f0249)) (q (w 0x118c36341258642 0xe863fd88b90737 0xc8413d82cb0311 0x13a408d427b848a) (w 0xc3418782ab07e2 0xc041c442cb88aa 0x105c08483b48757 0xb6e16d82aa875b))) (q (q (w 0x2920c9c3f50325 0x10c06b4045808a 0x3c4021c13d0286 0x692052c1a30796) (w 0x69c104819f02a6 0x8c40f3878c81af 0x18ec10484b901ae 0x2e4051838c81af)) (q (w 0x1e340a480ef039e 0x35c1d081a70c76 0x1caa051c0090d56 0x28c077c6c506f6) (w 0x1b22051c7330c3a 0x8a430e837b00b6 0x16e0c380a30c76 0x41428e85030251)))) (q (q (q (w 0x3c60db80448147 0x11206bc0d70089 0xb1426b41298412 0x5261bb8124827b) (w 0x18240c3c37b0bd5 0x44413b84c6833f 0x5ee10b817b083e 0x68e0f8847f0191)) (q (w 0x1bc4231821d0d85 0xe5440641b7838e 0x1cf416b8321004a 0x77423985ad0e32) (w 0x79e23186f0838f 0x85e04680ad1065 0x73a114c33b0e3d 0x8243e387130bb2))) (q (q (w 0x4d609a85668413 0xaaa162c1f90591 0x12843c642c986de 0xe56235878c871b) (w 0x79435e43af88ca 0x117422c878c83cb 0xee63c188768767 0x7540e9803b02b5)) (q (w 0x2bc0d9415b8352 0x28c05380f68777 0x6a430a851d09aa 0x72c02240f781c2) (w 0x18540fb80fc8397 0xef61bd861e81fb 0x3f21c9c3930d6d 0x1cfa1e0c07f010e))))))) (q (q (q (q (q (q (w 0xd5c1f687010152 0x54008800c8153 0x561f6881a801b 0x32023c0470bc9) (w 0xb52006c36506ce 0x1e0438685c105ee 0x11ec1c5841307da 0xe1c1a982b685ab)) (q (w 0xe2c1bb82d506b6 0x11215bc41307da 0x1054092416582ca 0x3ac1fb855285ab) (w 0x1ec04088630456 0x58c249844d08fa 0x6a40fc88610192 0x16b438085b709aa))) (q (q (w 0xbde19f818881d7 0x10e21a9c57f0089 0x1ac21c3c41b0f8a 0x5a21e2c6e50006) (w 0xbd414c41698972 0x72402242f5827a 0x7360e680448393 0x112100c2010089)) (q (w 0x25c0224207840e 0x73e0e78044812f 0x112046c08d0089 0x3cc02240938126) (w 0x3d607a804481e7 0x11207cc0f90089 0xfa402243c78f56 0x54e0a98044879f)))) (q (q (q (w 0x1121e9c5a70089 0x17b402243d78fb6 0xfa639b804487b3 0x1121fac8470089) (w 0x164c02243f7906e 0xff6385804487f3 0x112201c84d0089 0x1e9402240098012)) (q (w 0x1a60348044880b 0x112099c1330089 0x6d407d417782ee 0x101e409804481f7) (w 0x9a0c1c1830089 0x6d41294027836a 0x35606a8044836b 0x112129c25b0089))) (q (q (w 0x85c022405b80b6 0x8261048044842f 0x20a2022c0a90089 0x12c1dc40a98352) (w 0x11ec1f684191076 0x16ac38485ad0e02 0xb12025c5b30b3e 0x1104025425b86c6)) (q (w 0x1cf41e0812c8097 0x84410a82b0858b 0x1415084e70156 0x21c06f873c8423) (w 0x16dc28180668773 0x16cc2cf85b50a9e 0x3ac415406788ee 0xf9c1b8835f03ba))))) (q (q (q (q (w 0x77430a835f0192 0xb430e40eb83f2 0xd2c06243c18c36 0x11c426785ac8697) (w 0x74c229868e87cf 0x16dc2d5851d0b0a 0x186c1ba86aa8813 0xadc23186b8881b)) (q (w 0xa2434286b10d66 0x174a15bc6ad0656 0x50c079853904fe 0x85c15b81a707aa) (w 0xfe215bc33b00ca 0x21621fcc33b015a 0x1e6c16f865900ea 0x16ac06e87010b0a))) (q (q (w 0x7641c885b70b5a 0x1dfc2fc809b08e2 0x14e400c8063017e 0x8a41fb861b07f2) (w 0xe2c32781df021a 0x1a1435886ad056e 0x10bc14483af0ce2 0x12ec35a833b0656)) (q (w 0x5ac129806a83b3 0x9640e78031040e 0x16b2018c0f900c6 0x7e40f08471009e) (w 0x4dc1f885ca809f 0x1e8c2b3836d02c2 0x18e23885ad0e02 0x1ae0d481dd03ad)))) (q (q (q (w 0x71a07cc02d1171 0x11ec1ab8321027a 0x74c19f8210827b 0x5ae22a830f03ae) (w 0xa7414f80cf07b5 0xe8c1a18687047e 0x1d40b5820d0336 0x1c642c2879d05be)) (q (w 0x16b42d580dd0a3a 0x6414484750b6e 0x4341d8838f0242 0x43420440198716) (w 0x1d0c38c814480eb 0x42c05081d6819f 0xc8416382ca828b 0x25c41a419b863a))) (q (q (w 0x71c40e869a838f 0x17ec22c86c50bbe 0x1a6a0e3c1290d8e 0x71c212833d070a) (w 0x72c09485fb0d8e 0x20742fd41c7812e 0x94e3d186c8841b 0x94c362822d02c9)) (q (w 0x7b40e3800906be 0x101c09486c70bf6 0xe2417e85de838f 0x70e06c81c284a7) (w 0x5aa077c0ef0c39 0x5f431c416b88a2 0x10e40bcc1dd02f2 0x11bc077417d831e)))))) (q (q (q (q (q (w 0x122c0fd86f884b3 0x1b1c119844d091e 0x1a6c17c86c30306 0xe241b783ab06f2) (w 0x1c64380871d04a6 0x1b2412c85ad0b6a 0x17ec30e83590f16 0x1afc0e386ab0bbe)) (q (w 0x60e1c786890c76 0x6f43f580db0421 0x71e0ee81a90b4a 0x22c41f581b90889) (w 0x1b1c118820f03a6 0x1c042db851d01ae 0x6e607784710b5a 0x18ec0dc81530349))) (q (q (w 0x3bc32881df0966 0x5b42fa41538306 0x7b4078848f0926 0x1edc16f841102a6) (w 0x16ac38085850f36 0xd7c23880dd0b5a 0x35c0c186c70d76 0x77c344863b0d7e)) (q (w 0x35e328810d01de 0xb7406d80df0421 0x1ac0a28215013a 0x16dc28e84d504f2) (w 0x43406b81a908e2 0x1a2435f84610d7a 0x19440ef85fb0c3a 0x1c0a06bc0ef0ce6)))) (q (q (q (w 0x84206ec6c703f2 0x3943b2806b013a 0xfac01383990206 0xb8a013c1dd0886) (w 0x94c363834d02d2 0x9c1ea869b041a 0x161438e80e7067e 0x16d428e84d50df6)) (q (w 0x11c42db85ad0b56 0x1a2435f86bb0716 0x69c2ef861d0966 0x3bc02d81dd0352) (w 0x9e2fd84610d7a 0xfac20082e901b9 0x9c1e58443088e 0x16c0d385fb0966))) (q (q (w 0x7b4322875e804f 0x10c1be80d90e66 0x69c25983cb014a 0x19cc077805b03ba) (w 0x10f424b40a588c2 0x94c02186c7069a 0xb7434d80d9041a 0xcfc081811110a2)) (q (w 0x13542c2871d0f6e 0x16dc2d585b50a3a 0x29435d838b08e2 0x1af401384110852) (w 0x69c0d481dd08c2 0x17ec2ef80d700b6 0x1afc07784650ce6 0x9e36184b30d12))))) (q (q (q (q (w 0x10e2f981f90cfd 0x107202dc3cd01a1 0x36c06f8453075a 0x4aa052c1c5037e) (w 0xdac08e40d7831e 0x7e41af84ce81bb 0x11c40ca859c8223 0x54432886c30bbe)) (q (w 0x104c364411d8006 0x6540f684390f8e 0x1b0c2ef83eb014a 0xc0f2811d0ca2) (w 0xb3c0768309055a 0x16142db84d505d2 0x11c42d9859f0b56 0x44436340a582a2))) (q (q (w 0x37421d40ed8bf6 0xdc4180819501ae 0x17fc2f786030b9e 0xe5c267811103e2) (w 0x11c42d9859f0b5a 0x9f400680ed02a2 0xcc1a680a5053a 0xcf40a884710b5a)) (q (w 0x3602f80790c2a 0x32052c3bf1081 0xab418a400d866e 0x341e88073018e) (w 0x17c0528835078e 0x5d441e81b3066e 0x3612a800b067a 0x2c16782e50611)))) (q (q (w 0x1cc02d829e80e7 0xcdc00680ef00be 0xcf40ba883d0366 0x16c151407384aa) (w 0xcdc00680ef00e6 0x95441e81b300be 0x8f2006c33d02ea 0x16e151829b00be)) (w 0x190414f80650369 0xf1c41e8287047a 0xf2419e817504aa 0x73801a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8120885333),(1,139102516093015),(2,1805979735667294212),(4,14295572532),(5,125908847075529),(6,131956765008073),(8,119860593524871),(9,193521630421021),(10,13577366650332836659217),(11,80273342496796),(12,12455094069578626863815402695273791738992357436309211498078249),(15,812186592452325406393152118854),(19,140202094755926),(20,51177732217273365512439038432784826374),(21,139649050722388),(22,16979255381),(24,1031434825519636532),(28,69288058011655607540941719208565481478),(31,846840450591954385373912924167),(32,118761685328007),(33,1135007165749575733),(34,126035977494082992097370164),(35,131954818023505),(36,118761685573767),(37,69293656063183869634651915866836844597),(39,37783396389383304949039133),(45,574469467897426503479915069572),(49,1416267481396878665427545717025765493496545335),(51,69215467793950251789131793),(52,44734867556757390949580852),(53,11437526291494960676886),(54,1657386790648406055),(55,13208364209364596613161),(56,3099179117818564100100),(57,1031441426146181240),(58,113945058843244046418632745),(62,37480611392548597034950684),(65,6241820702),(68,15385039471619370197028),(69,3099179116718851145732),(70,10000425012),(72,16979877940),(73,10000310324),(75,14295408692),(76,61147003104704680988997221355635703874),(81,130868286256345334082248740),(83,93694961005834405560000519),(84,93090424327065744735379485),(88,1143983580289343509),(91,544979540276445192),(93,1080933737007210526),(96,1032478867289171909012273487901),(97,4464382312055480492051),(100,4612235524108555092024),(102,421971238626495623837783361260723659489286),(103,126033911278573611454472212),(104,16643981399),(105,218259904036963),(106,14295523380),(113,14647106643980540108804),(115,93091014604860055328366597),(116,13208377720165357772847),(117,37783396366866407129153565),(119,14362280022),(120,103915527094324),(121,92919806599220),(122,125905424130100),(123,8782545832198088725157469804109853),(124,8322211925),(125,76473118411307574614851637),(126,2535563662182935433296210846433284),(127,51510140682737276699028744038772883478),(128,14905446626656480772125),(136,15385147538217069944852),(138,727939875633203098366972854311),(139,11953940565911451246596),(140,876598),(141,6288235297788053273067978110517266),(143,107602810147447198309589033),(146,841831266642862133021270769670),(147,139646433206357),(148,16980090932),(152,202326246514761),(153,8449514102203681407028),(154,4686036011203349413944),(155,314470321470415540720478142508),(156,2150190453584585897409895756611588),(158,4237604392843860907103435168702244465666261012),(162,93693817303195486557298695),(164,841837614019955472933987713030),(165,544994385696587814),(166,1603340297994674249),(167,2150098843603716459575852614696964),(168,92367097372725),(170,1751936540138848260),(171,1657386790648389669),(172,89462761406485872389701668),(173,6287759928510736232138759754465301),(175,421967749017621098016838501415330152333316),(177,11363739317949035880468),(178,1153058408100069428),(179,4416064799278120771187452292907041683348176900),(181,32704555895081564170815726277061713687105902002180),(186,118761551634565),(187,1139543212245196852),(188,544996581498593327),(189,8620910540316525219484444471476271),(190,911160443089407703726965514281),(191,1044962120431427623),(192,277331515939669825596911108140),(193,125908443381812),(194,1769950938648330244),(195,1040412),(196,32039670540121858879045636),(201,13577366650331427348521),(204,33853833920188962826453008),(205,2084425916719370789500902518911165612713824173280591069204),(206,1842008532686258180),(207,2080796),(208,517249969057423829932858075905108409155613),(209,4612231004563794493493),(213,13134568225872584286281),(214,93091900048575593386975273),(215,819701865049923605),(216,11437373169657520111635),(217,9798992004),(219,1966192),(224,1035883995092918293),(225,49872802159499779833765908),(227,1888256010896704035375120213943248119635185141608412758022),(228,12617809972),(229,12617678900),(230,11007066164),(231,103365100077108),(232,712732),(236,4888625280125551834642464042025012),(241,11437256077716543168534),(242,1139537163924217958),(243,131955824771184),(244,17047617648),(245,1139528367697477686),(249,1657386792662114381),(254,16643711061),(255,125351909687377),(256,12685107252),(258,15237573608719084118071),(259,12684992564),(260,9408979020254293426228),(261,14227791956),(264,17614015394803177156301048845757890564),(267,968384432145850420),(269,1148557008569884834),(270,16107044951),(271,900766659550552085),(272,1026875696326549525),(274,37783470270965980770877486),(275,1085497268072390820),(276,14430052487),(277,1787965337157812228),(279,12101573059248231096327),(282,12101573059248231096337),(283,421967748977118176718304515290640926556164),(284,30226798351064124178899015),(285,887298196832829572),(286,896305396087570564),(289,7707625168553632251807081982967837),(292,89463204128345290686382087),(293,118211795378312),(294,30225949719762040749342724),(295,12027664488512367419398),(296,812187196989031197201966637124),(297,1585384722753306697),(299,66526628151352),(301,4612231000715100921876),(303,954875284611965060),(304,1531274456545263635),(305,2656412220204165152772),(307,1002763471676183598563062243394),(311,9445881516147166511266),(313,562996686424023069),(314,8783169831047500055721520677691433),(315,108210298300736562694332463),(316,11437445230550093045801),(317,56494400865979539472231711412655800324),(320,1531274456545533971),(321,118761685901447),(322,16644751480),(323,163),(325,3657476037802967013552518815928230494878187526),(326,208924121587804),(336,1823994134176776196),(339,114860497212376373671862328),(340,93695551297140064522592279),(341,15053020595190753755202),(343,972894625889755188),(344,1819512527466643500),(345,1842030525603495980),(346,1032479775422526773471734046761),(348,986377388634980484),(349,1783483730447679532),(350,224307217989731),(353,1657386792662171721),(354,3300680450672716276312102509937526784917798920),(356,15053020588593549688863),(357,28318010464900365234408815439863890167744854065182),(358,1720444884026351671),(360,11437553313092724973609),(361,11437526295343385714710),(362,487340843912779498238573939459720185282566),(363,37783396461462342416662548),(364,968354193227153462),(365,15053020595190955081794),(366,51177732271744540592822693277680771078),(368,93091014622876103441031209),(371,311992928758700118952527511581),(375,15053052129185043718210),(378,940933566386332928225162371080),(379,32704555895081564414204641521324570704784988192772),(383,193522435727433),(385,140754468831293),(386,93695551301644764466978838),(387,139650258681942),(389,567659611894114294978831787170373013356594),(404,1769972931565568044),(415,886458763679823073326479589383),(416,16980476124),(419,1612398075388420194),(420,1531270608053706825),(421,14832582811),(424,118761551110277),(425,12617556020),(432,76170148955968402507604018),(447,139104396026044),(448,4612235524108085329976),(449,193519751372873),(451,115465993148859566883733551),(454,1753215),(456,113945058843240747816501270),(457,138552693194845),(458,2080951),(461,140204644991062),(462,1603336998922854436),(464,2064508),(465,262470492037476332793191841836),(469,193521630543889),(473,249),(476,4464494902046164852741),(477,118207634620548),(478,15301861476),(480,139102583947294),(482,558512881428783188),(483,118761551593524),(487,118211795779636),(489,125905423990836),(491,16979755060),(492,9445872501801958572084),(499,37783396389387154246508564),(500,140754468700212),(504,2576128490155799620174094440783916),(506,118207835955252),(509,13429734148748914294828),(510,117111478329396),(511,307042076661112988414421516332),(513,120960709206068),(514,37783396429937145025208372),(515,14295728180),(517,77380587593325485431103688),(518,14363033684),(533,8412679160296561352741),(544,1878069770868924493),(582,1711436585125765173),(602,13422698577),(605,16712081609),(607,1531270608053313556),(613,1657386792661884976),(617,113944653082425120482689044),(618,3547445),(637,3350823),(640,4464364293807875080200),(641,3547433),(645,1878068121400131634),(651,3350833),(654,3547447),(655,37783101282014371540017193),(657,1026930671908069381),(664,14462814841979846115358),(667,900800198816596040),(679,3514697),(681,14610298737421724516418),(683,80273342496784),(684,206716306628649),(689,13208364209366475923529),(690,3383639),(694,8120926288),(697,12544240884268099321929),(702,1531270608053510173),(706,3383655),(719,3481969),(722,544968543952085012),(724,544989986912116756),(733,9371972920119111884869),(734,16913186940),(740,1477242805083996168),(742,2793593),(745,574473094970082794893887996036),(749,100061799948342),(778,67),(794,954832945628569655),(796,4464391319804625461286),(835,186923084324932),(864,11437733460926311882805),(877,36573400627088853301493780),(883,118761684787223),(892,2271899778577775274351287710793772),(893,3416421),(896,3416445),(898,13208440776058035019846),(900,3383679),(903,140204712886460),(904,66526158389277),(908,3416405),(909,11363739315200122454036),(910,3514721),(913,81919253839900),(914,1837528577592639554),(916,193521630486605),(918,900801844728102964),(920,89464975227449398050234376),(922,7933005284632488460420),(924,208924121587772),(926,544965795038658580),(931,1085495064887853192),(935,1085478022457639048),(937,1711437685778194461),(938,118756382793749),(943,11363464596172743024676),(946,11437260579666835972134),(947,13134545706772720951337),(948,1711437685778513980),(952,117653986000981),(955,1080933737073991735),(959,14228103261),(963,17046683735),(964,2080855),(965,14362337366),(966,2080982),(967,139652204519508),(968,37783396483985286409617425),(970,1711436584052031547),(973,1711436584052023325),(976,563016480049487932),(977,572025880273715260),(979,1153060609002873020),(980,8855473099851636269140),(982,1477288985042165768),(983,12101573059248096681992),(986,13208364209365737611302),(987,1612349146651205670),(989,1080980464439009321),(990,1472713363241877508),(994,1720444884831576111),(997,118209714831414),(1000,1711436584051941421),(1002,139652338728991),(1007,139652406165606),(1010,141295700902000),(1013,10920724715757725982725),(1014,107598198429891477224464425),(1020,17047388244),(1021,17047715964),(1022,1824027675187576898),(1024,7464832944337904382840132078010414),(1025,193522435727377),(1026,116553870352457),(1027,1135007167897313334),(1028,1067478469435760772),(1032,1376296),(1034,38388006967749042118557776),(1038,563016478773977105),(1039,17047289928),(1040,12544240884268099248148),(1045,206716306645045),(1046,414371302456041480),(1049,968384432145875092),(1052,15436079206),(1054,125908377215123),(1055,93091900341310668878880788),(1057,15385134050509878386741),(1058,11363464596172743024660),(1063,4464566959640202780692),(1064,132504641413286),(1066,15053020596840490975298),(1070,14020088513049064284205),(1072,126035128795205474451865645),(1074,17047535718),(1077,140754602672239),(1080,139654620708895),(1081,208915598770267),(1082,17047683192),(1084,1657386792661942317),(1087,1612356293946564646),(1090,1612345298024652847),(1091,972894627567829125),(1094,1540278906820091926),(1100,10920724719606218006533),(1109,14020088496555383365692),(1116,16912449623),(1118,14362009654),(1120,93089354384378223936118804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x9fc14284bb0019 0xf24039805f053e 0x1ce0068255067a 0xf2414f804d10a1) (w 0x95419e805f001a 0x1340a88256809b 0x16c00582e9069a 0xa1c41e81750792)) (q (w 0xcf41e38073001a 0x19407d404d84aa 0x8f415c829f06d2 0xf2402d82cf009a) (w 0xf1c0058175001a 0x954143883d067a 0x3601b819c8017 0x104c1c3806d10fd))) (q (q (w 0x167c2d587090b0a 0xbcc149404d8b66 0x5bc43f405b8482 0xec16940738f8a) (w 0x113c430403b8eca 0xdc04387bc814b 0xc842e48251061e 0xbec120834900b6)) (q (w 0x1dc10180c4806f 0x1a840a686cc80ef 0x31607981ce810f 0xa64149801b0019) (w 0x31e4038670801b 0x19c206bc77f0725 0xb436440dd8bb6 0x51430e40ed8d72)))) (q (q (q (w 0x75c03d81c701f7 0x6a40b1810d04f2 0x1a2435f84650ce6 0x1354281851d03c2) (w 0x7942fd81ed0b6e 0x4760f0847108c2 0xd3400582530d35 0x3ec16e412b8e1e)) (q (w 0x1afc095842b0146 0x6a42fd81210d12 0x16dc26a851d0ce6 0x119423885b50e3a) (w 0xed207dc1e1023a 0x104433981e5029e 0x86c253846508c2 0xc3c06f842b03de))) (q (q (w 0x230426980cf08a2 0x1afc2fd8359097e 0x12b4090863b0d12 0x1c642db84d50d56) (w 0x11dc2d585850b5a 0x17ea08ec1e101f6 0x3ec355811d010a 0x47606785ac81f7)) (q (w 0x1b1c0ca81df0f21 0x25c00482091022 0x3bc0c186bb085e 0x4ac38886aa8257) (w 0x177c18084650ce6 0x3bc36480270bf6 0xd2c1fa40ef871a 0x3540e5823b0402))))) (q (q (q (q (w 0x4ae04b83cf0806 0x25c0578041017d 0x50c40840418672 0x5361a8812a8287) (w 0x1aa42f4881d0c11 0x174440e861882a3 0x5440a9c37b0bd6 0x95c17882c882c7)) (q (w 0x5a6159835f1006 0x5a20b1c46302c5 0x178c310879b031a 0x1f44243828d0bfe) (w 0xdec2e841698efe 0x18220b7c5e902db 0xdbc12b82f10342 0x1ba435c8357054e))) (q (q (w 0x1c0438c861506f6 0x18a0c1c4710b5a 0x17ac0b482a70f36 0x186c1ab846706ee) (w 0x6340c1862d0c46 0x1c6430a816f0322 0x16d438e85ad0e02 0x53423181df08e2)) (q (w 0x3bc0b1833b00be 0x119c432405f9022 0x16dc281873108c6 0x204402881df08e2) (w 0x1f2a02fc0ef00be 0x11ac031c61306f6 0x17e077805f029b 0x1f7a0b1c46b01dd)))) (q (q (q (w 0x1ab20b4c62106f6 0x562ee87bb002a 0x5402281ff04ad 0x167c2d68811036e) (w 0x1b5200ac4710b66 0x640f680458f46 0x5a4199835303b2 0xa34236861508c6)) (q (w 0x121c23885ad0e02 0xcec018877f002a 0x20440ef809307fa 0x3bc02f816300c6) (w 0xa741748256802b 0x4ac11e823b0efe 0x77c19d8287002a 0x204402f816300c6))) (q (q (w 0x119c07780af015a 0x1cd419a401581de 0x234018c2870033 0xcec00a80bf0126) (w 0xb6200ac05f01de 0x15b202fc08d0126 0x16b438c812505d6 0x1e408c803308de)) (q (w 0x11ac33780970efe 0xb2a02fc0ef00be 0x147430a837b06ee 0x1aa2056c4730b6e) (w 0x78c11b416388c6 0x141bc84e70156 0xcc0b18247024a 0xc3c19083e10c2a)))))) (q (q (q (q (q (w 0x155a002c161063a 0x1400b8537103a 0x14741f080ef015a 0x58419082c70b6e) (w 0x1c6418e844d091e 0xb5c23985ad0e02 0x24c03c805f03be 0x1604b877f011a)) (q (w 0x1a64391881d0bb9 0x544088005012e 0x5e2358670800b 0xbc0e640418082) (w 0x5c1e780410256 0x5443808768802f 0x7b423884630b5a 0x77c19c81cb055e))) (q (q (w 0x20142b640419022 0x10434c80d700bf 0x11a00bc487002e 0xbf440f4041896a) (w 0x77c12b846302de 0x5e00b83571022 0x1a04023c37b0c25 0x1400b814c8157)) (q (w 0x1b52002c0ef002a 0x2341eb4015877a 0x4a420387f8802f 0xf62095c0050742) (w 0x58609484b906fe 0x18240b4c3590755 0xc042e8416f8bd2 0x61c1ac856d06f6)))) (q (q (q (w 0x11bc2da871d02de 0xe840958161036e 0x160778463000a 0xc2020c0410ad9) (w 0xcec10b80930166 0x3cc39a85d28063 0xf5414387470266 0x4ae10b833b00ca)) (q (w 0x1aa20b0c46301dd 0x1e8436a86b90ae6 0x1dfc3d185cd02df 0x3143a381ed0796) (w 0x3ce004809301e6 0x4da0b7c7a302dd 0x9041da879b03f6 0x17f436a86cb061a))) (q (q (w 0x101418e83210b52 0x16142d687010e32 0x185402f846f0b56 0x148c0c4405f8efe) (w 0xc8422083770066 0x1aa434e8537063a 0x1e4046805f0e5a 0xa340b781ed039e)) (q (w 0x11bc2d687190e02 0x4ec1e183cb0206 0x3cc24381a70e8e 0x1dfc0b080ef0256) (w 0x52019c0050012 0x1dfc40f87f9080a 0x24095803301ea 0xce002816101de))))) (q (q (q (q (w 0x16b417e80890bb9 0x5440f846f0ada 0xe8400481770256 0xfa41a681c901b2) (w 0xcc1d081290972 0x56002816101de 0x24400b823d0669 0x16ec41685e88067)) (q (w 0xf4c0a986b90d52 0x2d405e80330742 0x144004812b0172 0x14077806100ba) (w 0xfa200ac01502c2 0x541a680d70972 0x17da00ac0050012 0x67a019c69906b2))) (q (q (w 0x17e00487f906b2 0x22606283bb1065 0x22404980b30031 0x5c09482870676) (w 0x23602f8040802f 0x1ea42654017802e 0x112048c6b90d66 0x6dc04481ed00d2)) (q (w 0x85c03281330062 0x17c00b83a1011a 0x140b08015050e 0x117443a400581de) (w 0x3bc23180ef000a 0x143c38373000b 0x3440008004802b 0x3c200bc3b3000a)))) (q (q (q (w 0xc60e5820704de 0x5c01880d50c6d 0x11610580048063 0x17ac2e8835f0755) (w 0x11bc2da871d06ea 0xc409483a1043a 0x59406880050396 0x5c00280450012)) (q (w 0x124c1b882428013 0x2400a401786be 0x112004c1cb045a 0x1e22004c009012e) (w 0x2200ac00508b2 0x1600a800503fa 0x17aa004c05d1021 0x17aa00ac37504e6))) (q (q (w 0xc61bd87010ea6 0x1160fc835f0925 0xecc314846310e1 0x1bc05d862c80bb) (w 0x1d41c885850196 0x2044238810d0b56 0xe7c1d28401027e 0x61a02fc3411012)) (q (w 0x1fec2d2815103f2 0x77403c805f00d3 0xcd41328865000a 0x2fc23384630092) (w 0xc8c0a6805d015e 0xd9c1b280108093 0xa0c02480690023 0x534002805d08c6))))))) (q (q (q (q (q (q (w 0x12605780bf00f2 0x1c6a02fc74f1021 0x92c00c406989aa 0x3e02480af001e) (w 0x6619d824b0366 0xbb408b832d0515 0x3f40be853b00d6 0x37c070815f02aa)) (q (w 0x16cc2cf85b50a9e 0x15642db851d014e 0xc4418981dd0352 0x99c14a404983e2) (w 0xac402b802305ea 0x12438d80a30116 0xc4c188802903e2 0x16b43808615089a))) (q (q (w 0x147405385b50a9e 0x15642db84d5035a 0x2002014c1dd0352 0x48c285847b044a) (w 0xacc0d880d30b2e 0x37c0d4815f0576 0xd1411c404981c2 0x123410280c907e6)) (q (w 0x16b438081f108fe 0x1d60ee85590b56 0x4140c7828f0a01 0x9b403a804902fa) (w 0x167c28e85ad0c2a 0x16dc26a81ad0b66 0xa40ee81a90ab2 0xd6c40a404981c2)))) (q (q (q (w 0x84038407587e6 0x19cc00181ea8043 0x1e613d81aa80e3 0x2042044c0d90e79) (w 0x3e41e2408d87aa 0x25e0ed82e08127 0x602057c33d02e9 0xf8437c40b387c2)) (q (w 0x1ce0b98072816b 0x84205cc0df02bd 0x69c40840bb8c2a 0x1960328810817b) (w 0x2042030c0611021 0x50440840bf8276 0x32609083de818b 0x1292065c12107b9))) (q (q (w 0x1c242c2841f110a 0xe422a803e81a3 0x9a403c4039837a 0x1e61c383a2807f) (w 0x26c22583470669 0x147410c82d3094a 0x16ac38485850b6e 0x3a069c41308e2)) (q (w 0x18444340098012 0x35612e8326801f 0x125a06bc36307cd 0x4620082830022) (w 0x1c6a003c0070011 0x14c2004c0250046 0x7c405c40238652 0x135428e873d108a))))) (q (q (q (q (w 0x11d2012c82b0b6e 0x1b6a077c1e1023a 0x3840f0808506b2 0xedc152824e81e3) (w 0x114409c824d0a86 0x15f41908261030a 0x134c38c858501be 0x7d40f785ad0b56)) (q (w 0x2140f080ef08ea 0x7b41bf86d481e7 0x16b438c80cf1042 0x3d60ee86a91056) (w 0x23403280890285 0x14058835901ea 0x62044c609017a 0x1aa00cc065015e))) (q (q (w 0x6cc081800f0136 0x3e19c824b017e 0x23c17e87ad064d 0x14403081b30bd2) (w 0x16d428e854f001e 0x64354882b0b6e 0xac35c8339000e 0x2f423586810112)) (q (w 0xc0c077400f800a 0xd6404286d50802 0x86413c402b81e2 0x1bdc36e867f0c56) (w 0x18609886a080a3 0x22633880010ce5 0x3603f83190019 0xe42057c08504b5)))) (q (q (q (w 0x28613880a10226 0x1cf207ac0550f5d 0x242e4801d0036 0x1c743b882528037) (w 0x11bc00085b50d36 0x76231840d08c6 0x118c2fd81690bbd 0x423785b50e3a)) (q (w 0x118c20640fd836e 0x30c11540fd81fa 0x30e1d1855303de 0x75a089c3ed0089) (w 0x364081871b0eaa 0x19419d8143018a 0x70a062c1a903ba 0x1940a181af0086))) (q (q (w 0x77400a4043818e 0xb4021802701f2 0x10bc231802701f2 0x3f405e801d011a) (w 0x1354062401588ca 0x23423885b70a3a 0x77407e80bd003a 0x5420680150ce2)) (q (w 0x8ba00ac00508ca 0x118c07d401d84e2 0x17ea016c015005a 0xb423185bd04e6) (w 0xb600a800103c2 0xbb4029826b052d 0x37c17d824c8087 0xc84140856d0e52)))))) (q (q (q (q (q (w 0x2141ac80f10e7a 0x16d438e85ad0e32 0x11dc2db851d028a 0x18e2046c1a903c2) (w 0xbec0a7817d05ce 0x11dc2d9859f0262 0xe0205ec1ef03c2 0xaea062c1f108fe)) (q (w 0x1854140822b0346 0xb60168004818f 0xb7207cc0530259 0x16dc26a81a90146) (w 0x1c6a07ec1df08e2 0x27405d80df0fd6 0x140c13c8305021a 0x6a40ef814509aa))) (q (q (w 0xb420640bb8a3a 0x22c012402d88c6 0x16dc28e81a9014e 0x98a045c1e108e6) (w 0x98c280411781be 0x4861488388823b 0x1e52091c1a90359 0x38401c412983e2)) (q (w 0x51c05a848c8073 0xac402182a0816b 0x1143cd824300f6 0x1c040fc835f0222) (w 0x4ae04a81b28087 0xfa093c1270d71 0x91438280f504e2 0x132c43c8099032e)))) (q (q (q (w 0x145c0068413009a 0xe0c1ac88550bfe 0x16142d686fb0e32 0x16d438e854f0b56) (w 0xfe17d85b30b3e 0x1c143db82cd0229 0x1c941ff83a309f6 0x1cc161887906ba)) (q (w 0x24435787a90bf2 0x15b40938377007e 0x16ac384858505f6 0x11bc2d9859f0262) (w 0x15b41a2877f08ce 0xfe30a846305f6 0x1acc30183590081 0xfe231881f007e))) (q (q (w 0x10639e807d0b49 0x1824057800f0ded 0x20c1c4404d88c6 0x11bc2da871d06f6) (w 0x1cc17e816c80e7 0x1fe201fc03f009a 0x118c40f803f08c6 0xc840048184807f)) (q (w 0xec08d815b09ca 0xa040d481dd0c2a 0x1ce12082ca809b 0xaac18d800d063d) (w 0xafc13480570312 0x97c34382930532 0xea41d3802f047e 0x7420982c307d6))))) (q (q (q (q (w 0x153c2d687190c2a 0x11dc2d9859f0b6a 0xb52006c2fb03c2 0x1bc436f85a9003a) (w 0x1c6435481270162 0x153c2d585850b5a 0xbe0f084770b6a 0xc340f7824100f1)) (q (w 0x33c1908377089a 0x7041ac88c10afa 0x185417d800d0bfe 0x16b438c85b709aa) (w 0x16cc2cf85ab0e12 0x11b406581e108ee 0x3441d1400d805e 0x113418681ef0482))) (q (q (w 0xddc07783210b52 0xd6404288c10afa 0x185400686030db2 0x1c642db84d50b56) (w 0xbc0f084770b5a 0x114408783b4801b 0x1a7c2be80f30826 0x342fb80330d46)) (q (w 0x16b438c8615071e 0x78423b85ab0b0a 0xfc1958119005e 0xd640a4400d88c6) (w 0x743f685fd0442 0x153c2d686fb0e32 0x3c4365401d8b6a 0x7436840578bfe)))) (q (q (q (w 0x762d686fb0fda 0x742fb80f10d39 0x118c017800d00ae 0x46401f81e108ee) (w 0x9940bf812e801b 0x65411a80590996 0x1c740938388803b 0x7bc03c402f8b6a)) (q (w 0x33c226830d006e 0x214460857d06ee 0xde17d871906b2 0xec401b80670b9d) (w 0x16d42a785b30b3e 0x16dc26a85ab0e12 0x3417d802f0b5a 0x1854195811908ee))) (q (q (w 0x15e231803f03c2 0x15c064801d0b9d 0x11b417d802f006e 0x1354281861508c6) (w 0x16ac38485ad0b6e 0x16cc2cf85b50a9e 0x46401f81e108ee 0x7a400683b10656)) (q (w 0x36231881f08c6 0x37200ec7c5025d 0x1f94015402f88d6 0x10bc30480af0dee) (w 0xde0f6837e8057 0x14c1d181070039 0x494226824103de 0x23042be8321019e)))))))) (q (q (q (q (q (q (q (w 0xdb41bd85eb010a 0x135428183770e32 0x4642d587090b6e 0xbc0f084770b5a) (w 0xfc006802b0c2a 0xdc353401d88c6 0x3c405780cf0d3a 0x742fb8033043e)) (q (w 0x78423b85ad001a 0x624185400d807e 0x84c1bb82790076 0x16ac2d680410902) (w 0xd3c1ab83b90352 0x16dc28e82d106aa 0x3e200ec1e108ee 0x215406d819d0216))) (q (q (w 0xbe1aa834f07e2 0xba00ec84f0039 0xdec03f815b06ee 0x49c1ac8601003a) (w 0x147430a84630656 0x78423b85b70a06 0x7601f800d0772 0x2a4378808d0179)) (q (w 0x1824058802b1182 0x78423b85b709aa 0x1cc190402b8772 0x78404288c10afa) (w 0x1c642db84d50a3a 0xdec2f583770b5a 0x2a2017c1e108ee 0x1804043828d006e)))) (q (q (q (w 0xa04015802f0262 0x1854231832b003a 0x1bec38c85b709aa 0x16cc2cf85ad0e02) (w 0xfc00681e108ee 0xdfc21986a2803b 0x128c3fe819b0582 0x1a7402681ed06ee)) (q (w 0x2a41bd81010642 0xd8416880f11182 0x1aa42fb8033043e 0x340d4801d0d42) (w 0x147430a84630656 0x16b438c85b709aa 0x78423b85b30b3e 0x7dc15d400d807e))) (q (q (w 0x25406a401d83e2 0x1ff417780748057 0x174142402f86da 0xde047812a8067) (w 0x1b52019c3b30065 0x132a020c6a90016 0x14740ee817904ee 0x167c2d585850b6e)) (q (w 0x136019882b0b66 0x14e30380030bf5 0xcc407f80490ebd 0x22c014809f111a) (w 0xdd400d817d0086 0x14742d686150352 0x16ac2b285b709aa 0x64c0f085b50a9e))))) (q (q (q (q (w 0x11bc2d9859f05f6 0x9c36440298066 0x10e3e58672804f 0x12636f84630d79) (w 0x1aba02bc39b0ded 0x47a02cc033001a 0x18b202ec3e107ca 0x19fa033c61d08c6)) (q (w 0x574034407180e2 0xcc23885a50b6e 0xd6c455829280d3 0x21cc16d407385e6) (w 0x1c0400080b3003e 0x11bc2da854f0b5a 0xacc2a0826d0066 0xa4c0908296803f))) (q (q (w 0x185400f82f306b6 0x11bc2da871d0a9e 0x1ed200fc26d0066 0x1aea03ac58510d6) (w 0x1b0a03cc6d508c6 0x24c35f407d83ce 0x20e01680ec80ff 0x17ea043c1630d35)) (q (w 0x2172045c60908c6 0x16b2046c701014a 0xe7401c404b8096 0x16dc26a8503056a) (w 0x16ac2b285ad0df6 0xe601980e108e6 0x23e15886150ff9 0x1be18286e700dd)))) (q (q (q (w 0x860de8021037d 0x24623384610d91 0xcc04880031171 0xbf402a80b68127) (w 0x3ac0e840558066 0x24c04880958066 0xcac230878c8123 0x10c23083068127)) (q (w 0xdcc048c0910126 0x24c233878a8127 0xc42d640918122 0x1e32018c0331056) (w 0x119c0198091005a 0xc04a88b88123 0x55c16e40938066 0x4c1bc80a10186))) (q (q (w 0x6c30e836f009a 0x167c01385fb05f6 0x16cc26a854f0e3a 0x21c23885b70b6a) (w 0x185404986bf0092 0x4e01981dd0122 0x62c10786c1017d 0xfbc208843b094e)) (q (w 0xde41b780c303e6 0xc0408986c7095a 0xb742ef80d901ca 0x17ec074861d01ce) (w 0x16142cf833f004e 0x16cc28e84d50e02 0x11c42db85ad0b56 0x1afc02480790716)))))) (q (q (q (q (q (w 0x2c03280930d92 0x18540ee81a90026 0x22f4009c0330122 0x19cc23286c88037) (w 0xdcc009c01b0026 0x6c3c580128037 0x4c00a87888027 0x2bc2fd401b8066)) (q (w 0xcc009801b0d56 0x1e61e085bc809b 0x1b241bd8013009a 0xcc009801b002a) (w 0x6dc081805e8027 0x147410c80d30eca 0xcc0ee84710b6e 0x5603280130676))) (q (q (w 0x8aa00cc0190025 0xc8415d833f0012 0x1a40f7828108a2 0x2a41ac857d010a) (w 0x188c2f580190c36 0x6a430a817b002a 0x16dc26a851d0b66 0x16ac2c285ad0e32)) (q (w 0x20e401981dd08e2 0xbf42e840158122 0x1864192834d04ae 0xce4003803706f6) (w 0x7740098015007e 0xb0417b40158066 0xde419084510012 0x49c042857d04ae)))) (q (q (q (w 0x1ba436f81a90d72 0x1c642db84d50a3a 0x11c42d585850b5a 0x22c048846303ba) (w 0x6401980130656 0x4c00a832b00ce 0xbec007807c8033 0xcac192834d04ae)) (q (w 0x1c01b803308c6 0x15a003c0130672 0xfc043800702a2 0x4c231832b0032) (w 0x2ac00a803303ba 0x4c235801308c6 0x12040f780c0800f 0x75407e809d019a))) (q (q (w 0x18540d48219028a 0x11c42db851d0b5a 0x3e019800703c2 0x23040b540138bfe) (w 0x17ac1dc857d010a 0x9e40a582190c36 0x135428e8615021a 0x16142d687190b6e)) (q (w 0x1c0f084710b56 0xcac00580470066 0x9d410c861e802b 0xcc00381e104f2) (w 0x16b437d85b70a3a 0xc9a00cc5ab0b0a 0x17cc0788671006e 0x6433a8767047e))))) (q (q (q (q (w 0x16b437d833b002a 0xcc00381e108e2 0x16dc28e806e802b 0x78423885ab0b0a) (w 0x6e2098033000e 0x43406d81590ebd 0x1ba403380430176 0x1354281832b002a)) (q (w 0x78423184710b6e 0x4a00ac033000e 0x1b7c33b803f8dae 0x118c11480150c42) (w 0x56231839508ce 0xdc0d980770f4d 0x6404d80110056 0xcc00381e1060a))) (q (q (w 0x12e420585b70a3a 0xfc3104011802a 0x1c0f084710022 0x18d413c40118066) (w 0x1c0198059001a 0xce4008400d802a 0x16dc28e8051001a 0x1c0f0846308e2)) (q (w 0x36c16e40118066 0x19c0a280bb042a 0x1ba436f82790116 0x147419586150022) (w 0x118c23885b709aa 0x6a4019800703c2 0x3200cc0310023 0x78423885b70a3a)))) (q (q (q (w 0x19a006c033000e 0x6437486df0176 0x135419580110246 0x78423184710b6e) (w 0x1dda008c033000e 0x16dc28e82790036 0xcc00381e108e2 0x6400986208033)) (q (w 0x16cc2cf801500c2 0xcc00381e108e2 0xce400640118022 0x1474154400d8022) (w 0x1b7c1828067000e 0x16dc28e832b001a 0x1c0f0846308e2 0x11ac23380630066))) (q (q (w 0x1874001862a801b 0x14a008c00d0066 0xcc006807f001e 0x4e07d86c8801f) (w 0x3400783750d8e 0x1c40088033000e 0x122007c00d0066 0x135409180bb08c2)) (q (w 0xdec36486bf0b6e 0xcc00381e108e2 0xec0104015801a 0xcc00381e105a6) (w 0x660d484d50a3a 0x5600680150c39 0x200c08e401b83a2 0x163c31c83fb02e2))))))) (q (q (q (q (q (w 0x4a405c819d029e 0x11407e807b0102 0x6c07b883f06be 0x1c742d687010c2a) (w 0x29c26a81230b6a 0x16dc28e81a9002a 0xcc00381e108e2 0x226402a81988043)) (q (w 0x27c07180250012 0x18540f8801d01fe 0x48c0d485030a3a 0x78423885b709aa) (w 0x2d2004c033000e 0x8c1b8812906b6 0x1854004801906d6 0x135409185ad0e02))) (q (q (w 0x1c0f084710b6e 0x661ba83730066 0xbfc1b8836b0555 0x28c0d880df033a) (w 0x1c7430a8019020a 0x14740d480a70b6a 0x1c0f084710b6e 0x28c00440198066)) (q (w 0x16dc26a80e1012e 0xcc00381e108e2 0xcbc03940098352 0x53c2c7806b07f6) (w 0x1ec0408129033a 0x20fc1af81f9008a 0x185401080090032 0x16d42a785ad0e02)))) (q (q (q (w 0x6a405384d50246 0x78423885b70a3a 0xdd41b98033000e 0x45a004c317002a) (w 0x28c28083010362 0x167c0c7817d020a 0x14740d480a70b66 0x1c0f084710b6e)) (q (w 0x7e400b40198066 0x5e2d687010c2a 0x2401480190036 0xcc00381e108e2) (w 0x2618b801506e6 0x1a842b184610dad 0xf94374805d0016 0x541b9800907c6))) (q (q (w 0x16ac2c285ad0df6 0xcc00381e108e2 0x185411581668013 0x26004800e802b) (w 0x3400483750ce5 0x3b2004c0090c26 0xb400685bd06f6 0x1e2007c0330012)) (q (w 0x3c00cc009001a 0x6ec02d813c801f 0xd401e82c5011e 0xa040a780c700d6) (w 0x3141dc82d10f46 0x1afc35586c906ae 0x1c64281851d0c2a 0x16d42a785ad0e02))))) (q (q (q (q (w 0x16dc26a8123005a 0x11c40048089001e 0xcc00381e1001a 0x6e000878e801f) (w 0xcc004802d001e 0x2401687d4801f 0x6600c8033001a 0xaf41f980ad1085)) (q (w 0xac41598135005e 0x11ec1ab80c50096 0x1b2416880190246 0x16b430a86bf0d56) (w 0x11c42db84d50a3a 0x224016800703c2 0xcc0068009001e 0xcc004802d0036))) (q (q (w 0x9c006838c8013 0xdec008400f801a 0x1b1c01980070026 0xf02009c00d0d56) (w 0xc5c363808306f6 0x4e019800d0026 0x95a00cc00d0bf5 0x1aec005869b05f6)) (q (w 0x7841af800f0a3e 0x7e40068033000e 0x35a005c0130032 0x7e400586ab010a) (w 0x1c0f080130032 0x744005c00d0066 0x2c1ba8010801b 0xe42328040801f)))) (q (q (q (w 0x2400781f90ea6 0x11c42d687010002 0x2c006800703c2 0x92400a40118066) (w 0xdc41f9806d031e 0x7a009c2fb002e 0x88c2f180750212 0x17842f482270966)) (q (w 0x20743a985ab0012 0xad400187390022 0xfac094808d03f2 0x11c42d68701008a) (w 0xd7c02780d903c2 0x2c0068007001e 0x4440e85e50066 0x4c019800d001e))) (q (q (w 0x11439c808100f6 0x4400781f90222 0x16b438085b70a06 0x78423885b30b3e) (w 0xcc0058003000e 0xb43c74003801a 0x2c01980010006 0xa)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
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
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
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
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 Z1527 96),Z2790,(R Z3955 u78 78)⟩,⟨Z476,Z1801,(R u57 Z3118 57),Z4064⟩,⟨Z934,(R u48 Z2031 48),Z3512,Z934⟩,⟨(R u85 Z1156 85),(R u47 Z2399 47),Z3780,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z43 1),(R u96 Z1583 96),Z2827,(R Z3974 u79 79)⟩,⟨Z529,Z1869,Z3211,Z4108⟩,⟨Z989,(R (R Z2143 u44 44) u58 58),Z3569,Z989⟩,⟨(R u96 Z1219 96),Z2580,Z3830,(R u96 Z1219 96)⟩⟩,⟨⟨(R u65 Z116 65),Z1723,Z2900,Z4012⟩,⟨Z621,(R u37 Z1906 37),Z3319,Z4128⟩,⟨(R Z1040 u92 92),(R u76 Z2269 76),Z3641,(R Z1040 u92 92)⟩,⟨(R Z1312 u58 58),Z2677,Z3873,(R Z1312 u58 58)⟩⟩,⟨⟨(R u76 Z181 76),Z1761,(R u123 (R u121 Z3036 121) 123),Z4042⟩,⟨Z898,(R u47 (R u37 Z1972 37) 47),Z3415,Z4154⟩,⟨(R u21 Z1085 21),Z2346,Z3712,(R u21 Z1085 21)⟩,⟨Z1409,(R u37 (R u21 Z2710 21) 37),(R Z3910 u72 72),Z1409⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u96 Z1539 96),Z2797,(R Z3960 u78 78)⟩,⟨(R Z480 u12 12),Z1818,Z3168,Z4083⟩,⟨Z943,(R (R Z2061 u72 72) u112 112),Z3521,Z943⟩,⟨Z1180,(R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64),Z3789,Z1180⟩⟩,⟨⟨(R u65 Z65 65),(R u96 (R u80 Z1635 80) 96),Z2841,(R Z3978 u79 79)⟩,⟨(R Z533 u12 12),(R u37 Z1879 37),Z3291,Z4113⟩,⟨(R Z1011 u52 52),(R (R Z2168 u105 105) u122 122),Z3579,(R Z1011 u52 52)⟩,⟨(R u57 Z1239 57),(R (R Z2589 u113 113) u122 122),Z3854,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z128 65),Z1729,Z2911,Z4017⟩,⟨(R Z695 u16 16),(R u37 Z1912 37),Z3325,Z4132⟩,⟨(R u21 Z1050 21),(R u47 (R u37 Z2290 37) 47),Z3653,(R u21 Z1050 21)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z2685,Z3879,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R Z272 u5 5),Z1771,(R u123 (R u121 Z3040 121) 123),Z4047⟩,⟨Z904,Z2011,Z3430,Z4160⟩,⟨(R u85 Z1111 85),(R (R Z2379 u78 78) u112 112),Z3756,(R u85 Z1111 85)⟩,⟨(R u21 Z1462 21),(R u101 (R u85 Z2736 85) 101),(R Z3917 u72 72),(R u21 Z1462 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1565,Z2806,(R Z3964 u79 79)⟩,⟨Z495,Z1831,(R Z3183 u58 58),Z4090⟩,⟨Z954,(R u57 Z2076 57),Z3540,Z954⟩,⟨Z1194,Z2547,Z3821,Z1194⟩⟩,⟨⟨Z87,(R u96 (R Z1654 u92 92) 96),Z2863,Z3984⟩,⟨(R Z564 u79 79),(R u101 Z1891 101),(R u96 Z3297 96),Z4118⟩,⟨(R Z1015 u52 52),(R (R Z2194 u44 44) u59 59),Z3608,(R Z1015 u52 52)⟩,⟨(R u57 Z1251 57),Z2594,Z3861,(R u57 Z1251 57)⟩⟩,⟨⟨Z141,Z1737,(R u57 Z2926 57),Z4024⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1934 101),Z3333,Z4144⟩,⟨(R u85 Z1062 85),Z2335,Z3661,(R u85 Z1062 85)⟩,⟨Z1341,Z2689,(R (R Z3897 u72 72) u79 79),Z1341⟩⟩,⟨⟨(R u1 Z408 1),Z1775,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4054⟩,⟨Z922,(R u48 Z2020 48),Z3491,Z4164⟩,⟨(R u21 Z1131 21),(R u48 (R u47 Z2387 47) 48),Z3762,(R u21 Z1131 21)⟩,⟨Z1507,Z2766,(R Z3944 u78 78),Z1507⟩⟩⟩,⟨⟨⟨Z35,Z1572,Z2814,(R Z3969 u79 79)⟩,⟨Z505,(R (R Z1844 u44 44) u52 52),(R (R Z3206 u122 122) u125 125),Z4103⟩,⟨Z968,Z2135,Z3561,Z968⟩,⟨(R Z1206 u32 32),(R (R Z2563 u52 52) u58 58),Z3826,(R Z1206 u32 32)⟩⟩,⟨⟨(R u1 Z99 1),(R u37 (R u1 Z1678 1) 37),(R (R Z2884 u52 52) u64 64),Z3997⟩,⟨(R u80 (R u76 Z602 76) 80),(R u101 Z1898 101),(R u96 Z3305 96),Z4123⟩,⟨Z1031,(R u76 Z2253 76),Z3620,Z1031⟩,⟨Z1296,(R (R Z2619 u52 52) u59 59),Z3866,Z1296⟩⟩,⟨⟨Z160,Z1754,(R u123 (R u121 Z3026 121) 123),Z4037⟩,⟨Z883,(R u101 Z1941 101),Z3351,Z4150⟩,⟨(R u21 Z1078 21),(R u48 Z2342 48),Z3689,(R u21 Z1078 21)⟩,⟨(R Z1366 u59 59),Z2694,(R Z3905 u72 72),(R Z1366 u59 59)⟩⟩,⟨⟨Z459,Z1788,(R (R Z3104 u92 92) u122 122),Z4059⟩,⟨Z929,(R u48 Z2026 48),Z3505,Z929⟩,⟨(R u21 Z1142 21),(R u48 (R u47 Z2391 47) 48),Z3774,(R u21 Z1142 21)⟩,⟨Z1519,Z2771,(R Z3950 u78 78),Z1519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u96 Z1530 96),Z2793,(R Z3957 u78 78)⟩,⟨Z477,Z1809,(R u57 Z3124 57),Z4080⟩,⟨Z936,Z2034,Z3515,Z936⟩,⟨(R u85 Z1157 85),(R u47 Z2400 47),Z3783,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z44 1),(R u96 Z1586 96),Z2830,(R Z3975 u79 79)⟩,⟨Z530,Z1870,(R u47 Z3231 47),Z4110⟩,⟨Z990,(R (R Z2164 u105 105) u122 122),Z3570,Z990⟩,⟨Z1221,Z2583,Z3833,Z1221⟩⟩,⟨⟨(R u65 Z117 65),Z1724,Z2907,Z4014⟩,⟨(R Z644 u5 5),(R u37 Z1908 37),Z3321,Z4129⟩,⟨(R Z1041 u92 92),Z2276,Z3644,(R Z1041 u92 92)⟩,⟨(R Z1313 u58 58),Z2680,Z3874,(R Z1313 u58 58)⟩⟩,⟨⟨(R u76 Z182 76),Z1763,(R u123 (R u121 Z3037 121) 123),Z4043⟩,⟨Z899,(R u47 (R u37 Z1973 37) 47),Z3420,Z4157⟩,⟨(R u85 Z1106 85),Z2348,Z3713,(R u85 Z1106 85)⟩,⟨(R u21 Z1449 21),(R u37 (R u21 Z2716 21) 37),(R Z3911 u72 72),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u96 Z1541 96),Z2802,(R Z3961 u79 79)⟩,⟨(R Z481 u12 12),Z1819,(R (R Z3179 u58 58) u64 64),Z4084⟩,⟨Z944,(R u57 Z2067 57),Z3522,Z944⟩,⟨Z1182,(R u57 Z2490 57),Z3810,Z1182⟩⟩,⟨⟨(R u65 Z69 65),(R u96 (R u80 Z1646 80) 96),Z2842,(R Z3979 u79 79)⟩,⟨(R Z534 u12 12),(R u37 (R Z1888 u5 5) 37),Z3292,Z4114⟩,⟨(R Z1012 u52 52),Z2170,Z3591,(R Z1012 u52 52)⟩,⟨(R u57 Z1242 57),(R (R Z2591 u113 113) u122 122),Z3858,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z129 65),Z1732,(R u57 Z2923 57),Z4018⟩,⟨(R u47 Z743 47),(R u37 Z1913 37),Z3327,Z4141⟩,⟨(R u21 Z1057 21),(R u101 Z2311 101),Z3654,(R u21 Z1057 21)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z2686,Z3880,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z1772,(R u123 (R u121 Z3041 121) 123),Z4049⟩,⟨Z906,(R u48 Z2016 48),Z3446,Z4161⟩,⟨(R u85 Z1112 85),(R u48 (R u47 Z2383 47) 48),Z3759,(R u85 Z1112 85)⟩,⟨Z1470,Z2753,(R (R Z3940 u78 78) u79 79),Z1470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1566,Z2811,(R Z3965 u79 79)⟩,⟨(R u76 Z499 76),(R (R Z1839 u44 44) u52 52),(R (R Z3184 u58 58) u64 64),Z4098⟩,⟨Z956,(R u57 Z2080 57),Z3543,Z956⟩,⟨Z1195,Z2551,Z3823,Z1195⟩⟩,⟨⟨Z88,(R u37 (R u1 Z1666 1) 37),(R (R Z2880 u52 52) u64 64),Z3986⟩,⟨(R u80 (R u76 Z592 76) 80),(R u101 Z1892 101),(R u96 Z3299 96),Z4120⟩,⟨Z1016,(R u123 Z2216 123),Z3610,Z1016⟩,⟨Z1256,(R (R Z2615 u52 52) u59 59),Z3862,Z1256⟩⟩,⟨⟨Z151,Z1749,(R u57 Z2927 57),Z4030⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1936 101),Z3337,Z4145⟩,⟨(R u85 Z1069 85),Z2339,Z3665,(R u85 Z1069 85)⟩,⟨(R Z1363 u59 59),Z2690,(R Z3899 u72 72),(R Z1363 u59 59)⟩⟩,⟨⟨(R u1 Z414 1),Z1782,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4055⟩,⟨Z923,(R u48 Z2022 48),Z3495,Z4165⟩,⟨(R u21 Z1133 21),(R u48 (R u47 Z2388 47) 48),Z3763,(R u21 Z1133 21)⟩,⟨Z1510,Z2767,(R Z3945 u78 78),Z1510⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1576 u32 32),Z2815,(R Z3970 u79 79)⟩,⟨Z512,Z1865,(R (R Z3207 u122 122) u125 125),Z4104⟩,⟨Z969,(R (R Z2138 u44 44) u58 58),Z3564,Z969⟩,⟨(R u96 Z1213 96),(R (R Z2565 u52 52) u58 58),Z3827,(R u96 Z1213 96)⟩⟩,⟨⟨(R u1 Z102 1),(R u101 (R u65 Z1692 65) 101),(R (R Z2885 u52 52) u64 64),Z3998⟩,⟨(R u80 (R u76 Z604 76) 80),(R u101 Z1901 101),(R u96 Z3308 96),Z4125⟩,⟨(R Z1036 u92 92),(R u76 Z2258 76),Z3632,(R Z1036 u92 92)⟩,⟨Z1305,(R Z2643 u113 113),Z3868,Z1305⟩⟩,⟨⟨(R Z163 u12 12),Z1757,(R u123 (R u121 Z3027 121) 123),Z4038⟩,⟨Z894,(R u47 (R u37 Z1960 37) 47),Z3372,Z4151⟩,⟨(R u21 Z1080 21),(R u48 Z2343 48),Z3707,(R u21 Z1080 21)⟩,⟨Z1396,Z2695,(R Z3906 u72 72),Z1396⟩⟩,⟨⟨Z465,Z1791,(R u57 Z3106 57),Z4061⟩,⟨Z930,(R u48 Z2028 48),Z3506,Z930⟩,⟨(R u21 Z1143 21),(R u48 (R u47 Z2392 47) 48),Z3775,(R u21 Z1143 21)⟩,⟨Z1520,Z2776,(R Z3951 u78 78),Z1520⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1533,Z2794,(R Z3958 u78 78)⟩,⟨Z478,Z1812,Z3129,Z4081⟩,⟨Z941,Z2043,Z3517,Z941⟩,⟨(R u85 Z1168 85),(R u47 Z2401 47),Z3784,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z45 1),(R u96 Z1588 96),Z2832,(R Z3976 u79 79)⟩,⟨Z531,(R u37 Z1873 37),(R (R Z3233 u59 59) u64 64),Z4111⟩,⟨Z992,(R (R Z2166 u105 105) u122 122),Z3572,Z992⟩,⟨(R u96 Z1223 96),Z2586,Z3835,(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z118 65),Z1726,Z2909,Z4015⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R u37 Z1910 37),Z3322,Z4130⟩,⟨(R u21 Z1044 21),(R u47 (R u37 Z2278 37) 47),Z3645,(R u21 Z1044 21)⟩,⟨(R Z1314 u58 58),Z2683,Z3875,(R Z1314 u58 58)⟩⟩,⟨⟨(R u76 Z187 76),Z1765,(R u123 (R u121 Z3038 121) 123),Z4044⟩,⟨Z901,(R u101 Z1985 101),Z3424,Z4158⟩,⟨(R u85 Z1107 85),Z2361,Z3716,(R u85 Z1107 85)⟩,⟨(R u21 Z1452 21),(R u37 (R u21 Z2719 21) 37),(R Z3914 u72 72),(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1544,Z2803,(R Z3962 u79 79)⟩,⟨(R u76 Z488 76),Z1822,(R (R Z3180 u58 58) u64 64),Z4087⟩,⟨Z945,(R u57 Z2070 57),Z3524,Z945⟩,⟨Z1188,Z2511,Z3816,Z1188⟩⟩,⟨⟨(R u65 Z70 65),(R u96 (R u80 Z1648 80) 96),Z2852,(R Z3980 u79 79)⟩,⟨(R u76 Z542 76),(R u101 Z1889 101),(R u96 Z3294 96),Z4116⟩,⟨(R Z1013 u52 52),Z2185,Z3602,(R Z1013 u52 52)⟩,⟨(R u57 Z1245 57),(R (R Z2592 u113 113) u122 122),Z3859,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z130 65),Z1734,(R u57 Z2924 57),Z4021⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1932 101),Z3328,Z4142⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2329,Z3656,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z2687,Z3881,(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u79 79),Z1773,Z3052,Z4052⟩,⟨Z908,Z2017,Z3458,Z4162⟩,⟨Z1129,(R u48 (R u47 Z2385 47) 48),Z3760,Z1129⟩,⟨Z1500,Z2764,(R Z3942 u78 78),Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1570,Z2812,(R Z3967 u79 79)⟩,⟨(R u76 Z500 76),(R (R Z1842 u44 44) u52 52),Z3204,Z4101⟩,⟨Z957,(R u57 Z2083 57),Z3545,Z957⟩,⟨Z1201,Z2560,Z3824,Z1201⟩⟩,⟨⟨(R u1 Z90 1),(R u37 (R u1 Z1672 1) 37),(R (R Z2881 u52 52) u64 64),Z3994⟩,⟨(R u80 (R u76 Z596 76) 80),(R u101 Z1894 101),Z3301,Z4121⟩,⟨Z1018,(R (R Z2218 u105 105) u111 111),Z3612,Z1018⟩,⟨Z1288,(R (R Z2616 u52 52) u59 59),Z3863,Z1288⟩⟩,⟨⟨Z154,Z1752,(R u57 Z2928 57),Z4033⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1937 101),Z3339,Z4147⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u48 Z2340 48),Z3668,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z1364 u59 59),Z2692,(R Z3900 u72 72),(R Z1364 u59 59)⟩⟩,⟨⟨(R u1 Z420 1),Z1785,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4057⟩,⟨Z924,Z2023,Z3496,Z4166⟩,⟨(R u21 Z1140 21),(R u48 (R u47 Z2389 47) 48),Z3769,(R u21 Z1140 21)⟩,⟨Z1517,Z2768,(R Z3948 u78 78),Z1517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1577 u32 32),Z2823,(R Z3971 u79 79)⟩,⟨Z524,Z1866,(R (R Z3209 u122 122) u125 125),Z4106⟩,⟨Z972,(R (R Z2140 u44 44) u58 58),Z3566,Z972⟩,⟨Z1215,(R (R Z2567 u52 52) u58 58),Z3828,Z1215⟩⟩,⟨⟨(R u1 Z103 1),(R u101 (R u65 Z1698 65) 101),Z2886,Z4002⟩,⟨(R u80 (R u76 Z609 76) 80),(R u101 (R Z1904 u69 69) 101),Z3317,Z4126⟩,⟨(R Z1037 u92 92),(R u76 Z2264 76),Z3635,(R Z1037 u92 92)⟩,⟨(R Z1310 u58 58),Z2674,Z3871,(R Z1310 u58 58)⟩⟩,⟨⟨(R u76 Z175 76),Z1758,(R u123 (R u121 Z3028 121) 123),Z4039⟩,⟨Z896,(R u47 (R u37 Z1969 37) 47),Z3399,Z4152⟩,⟨(R u21 Z1081 21),(R u48 Z2344 48),Z3708,(R u21 Z1081 21)⟩,⟨Z1398,Z2698,(R Z3907 u72 72),Z1398⟩⟩,⟨⟨Z466,Z1798,(R u57 Z3111 57),Z4062⟩,⟨Z932,(R u48 Z2029 48),Z3508,Z932⟩,⟨(R u21 Z1144 21),(R u47 Z2394 47),Z3776,(R u21 Z1144 21)⟩,⟨(R Z1521 u32 32),Z2777,(R Z3953 u78 78),(R Z1521 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1537 96),Z2796,(R Z3959 u78 78)⟩,⟨Z479,Z1817,Z3158,Z4082⟩,⟨Z942,Z2049,Z3519,Z942⟩,⟨(R u85 Z1171 85),(R u48 (R u47 Z2437 47) 48),Z3786,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1605 u79 79),Z2837,(R Z3977 u79 79)⟩,⟨Z532,(R u37 Z1875 37),(R (R Z3261 u111 111) u125 125),Z4112⟩,⟨Z1001,(R (R Z2167 u105 105) u122 122),Z3578,Z1001⟩,⟨(R u96 Z1226 96),(R (R Z2588 u113 113) u122 122),Z3841,(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z125 65),Z1727,Z2910,Z4016⟩,⟨Z688,(R u37 Z1911 37),Z3323,Z4131⟩,⟨(R u21 Z1046 21),(R u47 (R u37 Z2287 37) 47),Z3651,(R u21 Z1046 21)⟩,⟨Z1331,Z2684,Z3876,Z1331⟩⟩,⟨⟨(R Z270 u5 5),Z1770,(R u123 (R u121 Z3039 121) 123),Z4046⟩,⟨Z903,(R u101 Z1987 101),Z3427,Z4159⟩,⟨(R u85 Z1109 85),Z2372,Z3722,(R u85 Z1109 85)⟩,⟨(R u21 Z1456 21),(R u37 (R u21 Z2720 21) 37),(R Z3916 u72 72),(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1553,Z2804,(R Z3963 u79 79)⟩,⟨(R u76 Z489 76),Z1825,(R (R Z3181 u58 58) u64 64),Z4088⟩,⟨Z946,(R u57 Z2074 57),Z3525,Z946⟩,⟨Z1189,Z2541,Z3817,Z1189⟩⟩,⟨⟨(R u65 Z71 65),(R u96 (R u80 Z1652 80) 96),Z2859,Z3982⟩,⟨(R u76 Z547 76),(R u101 Z1890 101),Z3295,Z4117⟩,⟨(R Z1014 u52 52),(R u47 Z2188 47),Z3604,(R Z1014 u52 52)⟩,⟨(R u57 Z1248 57),(R Z2593 u122 122),Z3860,(R u57 Z1248 57)⟩⟩,⟨⟨Z139,Z1735,(R u57 Z2925 57),Z4023⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1933 101),Z3331,Z4143⟩,⟨(R u85 Z1060 85),(R u48 Z2330 48),Z3658,(R u85 Z1060 85)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2688,(R (R Z3896 u72 72) u78 78),(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R Z377 u16 16),Z1774,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4053⟩,⟨Z920,(R u48 Z2019 48),Z3488,Z4163⟩,⟨(R u21 Z1130 21),(R u48 (R u47 Z2386 47) 48),Z3761,(R u21 Z1130 21)⟩,⟨Z1506,Z2765,(R Z3943 u78 78),Z1506⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1571,Z2813,(R Z3968 u79 79)⟩,⟨(R u76 Z501 76),(R (R Z1843 u44 44) u52 52),(R (R Z3205 u122 122) u125 125),Z4102⟩,⟨Z962,Z2117,Z3551,Z962⟩,⟨(R Z1203 u32 32),(R (R Z2562 u52 52) u58 58),Z3825,(R Z1203 u32 32)⟩⟩,⟨⟨(R u1 Z92 1),(R u37 (R u1 Z1677 1) 37),(R Z2882 u52 52),Z3996⟩,⟨(R u80 (R u76 Z598 76) 80),(R u101 Z1895 101),(R u96 Z3303 96),Z4122⟩,⟨Z1019,Z2251,Z3613,Z1019⟩,⟨Z1294,(R (R Z2618 u52 52) u59 59),Z3864,Z1294⟩⟩,⟨⟨Z157,Z1753,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4034⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1939 101),Z3341,Z4148⟩,⟨(R u21 Z1077 21),(R u48 Z2341 48),Z3670,(R u21 Z1077 21)⟩,⟨(R Z1365 u59 59),Z2693,(R Z3902 u72 72),(R Z1365 u59 59)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z1787,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4058⟩,⟨Z925,(R u48 Z2025 48),Z3500,Z4167⟩,⟨(R u21 Z1141 21),(R u48 (R u47 Z2390 47) 48),Z3773,(R u21 Z1141 21)⟩,⟨Z1518,Z2770,(R Z3949 u78 78),Z1518⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1578 u32 32),Z2824,(R Z3973 u79 79)⟩,⟨Z528,Z1868,(R Z3210 u122 122),Z4107⟩,⟨Z988,(R (R Z2141 u44 44) u58 58),Z3568,Z988⟩,⟨(R u96 Z1217 96),Z2579,Z3829,(R u96 Z1217 96)⟩⟩,⟨⟨(R u1 Z104 1),Z1712,Z2889,Z4004⟩,⟨(R (R u76 Z615 76) u92 92),Z1905,Z3318,Z4127⟩,⟨(R Z1039 u92 92),(R u76 Z2265 76),Z3639,(R Z1039 u92 92)⟩,⟨(R Z1311 u58 58),Z2676,Z3872,(R Z1311 u58 58)⟩⟩,⟨⟨(R u76 Z176 76),Z1760,(R u123 (R u121 Z3029 121) 123),Z4040⟩,⟨Z897,(R u37 Z1970 37),Z3412,Z4153⟩,⟨(R u21 Z1083 21),(R u48 Z2345 48),Z3710,(R u21 Z1083 21)⟩,⟨Z1403,Z2699,(R Z3908 u72 72),Z1403⟩⟩,⟨⟨Z469,Z1800,(R u57 Z3112 57),Z4063⟩,⟨Z933,Z2030,Z3509,Z933⟩,⟨Z1154,(R u47 Z2395 47),Z3778,Z1154⟩,⟨(R Z1524 u32 32),Z2778,(R Z3954 u78 78),(R Z1524 u32 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
