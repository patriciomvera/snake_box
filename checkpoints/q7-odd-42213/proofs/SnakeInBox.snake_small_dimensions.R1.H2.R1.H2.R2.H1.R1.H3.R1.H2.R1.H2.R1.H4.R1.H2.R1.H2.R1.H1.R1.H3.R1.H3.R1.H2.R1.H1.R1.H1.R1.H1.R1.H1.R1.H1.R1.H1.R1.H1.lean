import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2613987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85772107743256) (lf 57349) (lf 57349)) (lf 792726454291169416) (lf 14631420108) (lf 8389615707)) (node (node (lf 110512261111941) (lf 126456051843126) (lf 110512261111941) (lf 110512261111941)) (lf 106114751783057) (lf 14430134419) (lf 3547567)) (node (lf 117110136316053) (lf 12685107355) (lf 68725718556701) (lf 3522871)) (node (lf 53328528744465) (lf 1441187619047702576) (lf 16980517101) (lf 3539297))) (node (node (node (lf 4630814725) (lf 98966515908636) (lf 4630814725) (lf 4630814725)) (lf 4094009381) (lf 15906611405) (lf 14020088513050138345532)) (node (node (lf 113809185431687) (lf 131954818023496) (lf 113809185431687) (lf 113809185431687)) (lf 3691405331) (lf 52232641372183) (lf 3293463)) (node (lf 100615582834835) (lf 35738221912093) (lf 69825364418639) (lf 3227973)) (node (lf 1315079681447600132) (lf 13490495621) (lf 13503521126143398363182) (lf 3211631))) (node (node (node (lf 4764917767) (lf 1736788) (lf 4764917767) (lf 4764917767)) (lf 4228259887) (lf 16040714439) (lf 17114718399)) (node (node (lf 10134659219) (lf 138553498501216) (lf 10134659219) (lf 10134659219)) (lf 103915996995749) (lf 1843413) (lf 3178789)) (node (lf 1261025489527668744) (lf 106115557138589) (lf 1892579) (lf 3293515)) (node (lf 56627600613383) (lf 127008023060679) (lf 62129856913457) (lf 3252619))) (node (node (node (lf 40134925950983) (lf 138549740404776) (lf 40134925950983) (lf 40134925950983)) (lf 35737416622121) (lf 101553310987325458780586000) (lf 1144052859925168320)) (node (lf 29138736029701) (lf 105015642841255) (lf 14967070931) (lf 3260715)) (node (lf 85837127663781805736280084) (lf 69823216705591) (lf 131407143297191) (lf 3539287)) (node (lf 819750800968704134) (lf 12101424440460528091144) (lf 1007715) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 100065759117336) (lf 1106053) (lf 1106053)) (lf 385069) (lf 7315529805) (lf 16980599003)) (node (node (lf 7379382255801213173892) (lf 109964048269376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106114751766673) (lf 51132995510293) (lf 3211529)) (node (lf 7822122132367603810436) (lf 16845856923) (lf 139103053766813) (lf 3309885)) (node (lf 10625756950164750401552) (lf 1441187618913386528) (lf 16980484269) (lf 3359079))) (node (node (node (lf 11074084997) (lf 116558702215196) (lf 11074084997) (lf 11074084997)) (lf 7315234829) (lf 5436465223) (lf 139105067180221)) (node (node (lf 6493974569610265067656) (lf 123159530176596) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550856883) (lf 1540282755446259734) (lf 3473689)) (node (lf 118209782145159) (lf 68723570810925) (lf 53332690051105) (lf 3293511)) (node (lf 99517145063557) (lf 954875284611965060) (lf 132507192058031) (lf 3375473))) (node (node (node (lf 11208302727) (lf 1966192) (lf 11208302727) (lf 11208302727)) (lf 4228243471) (lf 1712209) (lf 1148555359906676926)) (node (node (lf 14161207443) (lf 139653412798566) (lf 14161207443) (lf 14161207443)) (lf 103366241173652) (lf 1843353) (lf 3227943)) (node (lf 10268876937) (lf 139100905971885) (lf 15168209060) (lf 3244369)) (node (lf 10846928735012546469894) (lf 127008023044231) (lf 62129722499121) (lf 3375485))) (node (node (node (lf 22541666230281) (lf 109963242962996) (lf 22541666230281) (lf 22541666230281)) (lf 35737416605737) (lf 123709085524113) (lf 3219847)) (node (lf 46732801187861) (lf 104465887019158) (lf 1810525) (lf 3211569)) (node (lf 8117288054694580748428) (lf 106115691405495) (lf 130857387475110) (lf 3178845)) (node (lf 26940786663461) (lf 13490512069) (lf 811059) (lf 1179664)))) (node (node (node (node (lf 1089541) (lf 117657945423896) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 5167947789) (lf 16846119099)) (node (node (lf 42333143965709) (lf 126456722931776) (lf 42333143965709) (lf 42333143965709)) (lf 7084346957107568115856) (lf 1531274456545656852) (lf 3211535)) (node (lf 30238247673863) (lf 35738222026781) (lf 9298167940976811278492) (lf 3408193)) (node (lf 106113677893777) (lf 12953559201) (lf 69826572574823) (lf 3506535))) (node (node (node (lf 11074183301) (lf 131951865233436) (lf 11074183301) (lf 11074183301)) (lf 12684992677) (lf 7449731143) (lf 2089087)) (node (node (lf 7674638256168252850312) (lf 139652204838996) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1482805) (lf 14967038103) (lf 3244315)) (node (lf 18143619768341) (lf 95509714816837451367415836) (lf 1585320401457348640) (lf 3424585)) (node (lf 11611185285) (lf 56630687899719) (lf 1080995317645164718) (lf 3482023))) (node (node (node (lf 13355835527) (lf 100066832859176) (lf 13355835527) (lf 13355835527)) (lf 11879702671) (lf 53331750395977) (lf 2089185)) (node (lf 1220629) (lf 1499191) (lf 6376104027) (lf 3408169)) (node (lf 1270064576834273307) (lf 9298023808194401697964) (lf 57731273252903) (lf 3473749)) (node (lf 96218610196615) (lf 1646665) (lf 13577312605488242360368) (lf 3473789))) (node (node (node (lf 79790579942186610048679940) (lf 131953475846196) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 35737416572945) (lf 5839167571) (lf 3293443)) (node (lf 86321931657363) (lf 1531963) (lf 68725718605909) (lf 3473717)) (node (lf 1318945) (lf 1144019871287689398) (lf 62129453998121) (lf 3211615)) (node (lf 10920688686960707141640) (lf 936859236700815496) (lf 2056403) (lf 109960827043856)))) (node (node (node (node (lf 4630585349) (lf 138548666662936) (lf 4630585349) (lf 4630585349)) (lf 3288703013) (lf 15906513101) (lf 68727732019261)) (node (node (lf 95118293082253) (lf 116561655005256) (lf 95118293082253) (lf 95118293082253)) (lf 3691421747) (lf 14295802005) (lf 3277077)) (node (lf 47832446984199) (lf 68723570860061) (lf 53332690001999) (lf 3522881)) (node (lf 24741763391493) (lf 46734143692805) (lf 69826572574767) (lf 3244397))) (node (node (node (lf 1543577607) (lf 1474612) (lf 1543577607) (lf 1543577607)) (lf 15906218125) (lf 100949364644900102929432590) (lf 1720444884831944766)) (node (node (lf 1812111379) (lf 138552827412566) (lf 1812111379) (lf 1812111379)) (lf 1387141674136125460) (lf 1761493) (lf 3522845)) (node (lf 10330320810210796666888) (lf 103916399665309) (lf 1843421) (lf 3162443)) (node (lf 30239724216359) (lf 56630687883271) (lf 62129856946281) (lf 3391859))) (node (node (node (lf 1122313) (lf 117659019165736) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 62128917192777) (lf 2072769)) (node (lf 46732801122323) (lf 1396149973036711958) (lf 6107586587) (lf 3522857)) (node (lf 1286173) (lf 69823350956091) (lf 13208337187768711561254) (lf 3408215)) (node (lf 127004935774343) (lf 57729796874309) (lf 16175194289) (lf 3383707))) (node (node (node (lf 92919001325703) (lf 109963377180726) (lf 92919001325703) (lf 92919001325703)) (lf 91882494582086001678942224) (lf 5839151123) (lf 3416479)) (node (lf 86321931657349) (lf 8254873627) (lf 68725987057741) (lf 3408183)) (node (lf 35736342732817) (lf 35738356260913) (lf 68727060930605) (lf 3440993)) (node (lf 10920940892388331913224) (lf 181425459019852) (lf 1728691) (lf 126453501706256))))) (node (node (node (node (node (lf 155653) (lf 1245208) (lf 155653) (lf 155653)) (lf 92919873962120) (lf 1679437) (lf 8389615675)) (node (node (lf 92919001391241) (lf 131953610063926) (lf 92919001391241) (lf 92919001391241)) (lf 106114751766697) (lf 14698569875) (lf 3383707)) (node (lf 99516339626117) (lf 16845873339) (lf 105180088500219139439820828) (lf 3391803)) (node (lf 53330676293657) (lf 1441187619047702560) (lf 16175177933) (lf 3228003))) (node (node (node (lf 78582687194285503361908741) (lf 100066027552796) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3020201997) (lf 15906480269) (lf 1711436585126035516)) (node (node (lf 113261375774854) (lf 138551887888456) (lf 113261375774854) (lf 113261375774854)) (lf 12282405043) (lf 1540282755446358086) (lf 3375385)) (node (lf 100615582834823) (lf 68723839311917) (lf 12913288357932669026382) (lf 3293509)) (node (lf 99517413531813) (lf 14295867589) (lf 13503584176538181550126) (lf 3285391))) (node (node (node (lf 4765048839) (lf 1753174) (lf 4765048839) (lf 4765048839)) (lf 7449485359) (lf 13893165199) (lf 17114587327)) (node (node (lf 12013707411) (lf 139653010145376) (lf 12013707411) (lf 12013707411)) (lf 99517816152213) (lf 1745097) (lf 3227941)) (node (lf 10268893333) (lf 139101174472885) (lf 15906414757) (lf 3342667)) (node (lf 30239724199943) (lf 127007083520135) (lf 62129856716849) (lf 3449251))) (node (node (node (lf 22541666164741) (lf 139649252048936) (lf 22541666164741) (lf 22541666164741)) (lf 62125695688745) (lf 101553901283135817486237712) (lf 3162371)) (node (lf 46730922074117) (lf 100617327796375) (lf 14698569883) (lf 3309867)) (node (lf 85837127663781805736230924) (lf 69823216672815) (lf 130857387704518) (lf 3391835)) (node (lf 1035923583082487942) (lf 12101532526851584983048) (lf 1007699) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 105563317338136) (lf 1204357) (lf 1204357)) (lf 483375) (lf 5436448781) (lf 16980598971)) (node (node (lf 7379454317793297612932) (lf 116561118134336) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 106114751733905) (lf 1531274456545771588) (lf 3293449)) (node (lf 1237015) (lf 9224227824150620029082) (lf 139103053717661) (lf 3277119)) (node (lf 10625756967207516209168) (lf 12953575601) (lf 15906480301) (lf 3408231))) (node (node (node (lf 13221568645) (lf 117658213859356) (lf 13221568645) (lf 13221568645)) (lf 11879686309) (lf 6376005711) (lf 16980484317)) (node (node (lf 7674566190327676371080) (lf 126458065109076) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282388627) (lf 14430134471) (lf 3490073)) (node (lf 819738705199775878) (lf 68723570810909) (lf 53332689952801) (lf 3342663)) (node (lf 12148088997) (lf 1630279) (lf 140203773452495) (lf 3408241))) (node (node (node (lf 13355786375) (lf 2064508) (lf 13355786375) (lf 13355786375)) (lf 7449600047) (lf 53331750412361) (lf 2089213)) (node (node (lf 12013756563) (lf 138554572243056) (lf 12013756563) (lf 12013756563)) (lf 99517749035156) (lf 1646745) (lf 3309863)) (node (lf 720660063086346376) (lf 139100905971869) (lf 129757540286628) (lf 3375445)) (node (lf 10847144907794660253702) (lf 963883583378350214) (lf 13577312605488510992464) (lf 3391869))) (node (node (node (lf 40133852274697) (lf 116560312827956) (lf 40133852274697) (lf 40133852274697)) (lf 62125695672361) (lf 132506252353681) (lf 3227907)) (node (lf 46732801122309) (lf 100617260679318) (lf 53332555817045) (lf 3375413)) (node (lf 8117414157133615939732) (lf 106115691372719) (lf 62129454243913) (lf 3244381)) (node (lf 22542605918217) (lf 110514274869385) (lf 679987) (lf 92368640737296)))) (node (node (node (node (lf 872488965) (lf 123155503644696) (lf 872488965) (lf 872488965)) (lf 1532079) (lf 7315628109) (lf 1144052860663316666)) (node (node (lf 9887797121270329483268) (lf 131954281152576) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8855301943827497320616) (lf 14295916741) (lf 3358995)) (node (lf 47830433718279) (lf 68723839311931) (lf 1826911) (lf 3440961)) (node (lf 1008911880453062808) (lf 869299194305052832) (lf 62129856897103) (lf 3539303))) (node (node (node (lf 13221666949) (lf 138548935098396) (lf 13221666949) (lf 13221666949)) (lf 11611185293) (lf 5302181903) (lf 69826438225983)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 33538661834773) (lf 14430036119) (lf 3277083)) (node (lf 13745439023113) (lf 95509714830349899516968988) (lf 1585320401457250336) (lf 3457353)) (node (lf 12148056197) (lf 47833655336967) (lf 1144046262788145326) (lf 3506545))) (node (node (node (lf 11208417415) (lf 105564391079976) (lf 11208417415) (lf 11208417415)) (lf 16040468655) (lf 62127843418185) (lf 2089153)) (node (lf 15944596496403) (lf 34638307680279) (lf 6241869907) (lf 3424553)) (node (lf 1270064576834265106) (lf 9298023808194401632412) (lf 61029808136231) (lf 3490133)) (node (lf 127005338443943) (lf 44535120453701) (lf 13577312604388730732592) (lf 3506557))) (node (node (node (lf 79791760605864921497911300) (lf 138550545711156) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62126769446953) (lf 6107603027) (lf 3318163)) (node (lf 99516071190675) (lf 4228358203) (lf 53332555767885) (lf 3506485)) (node (lf 18143888220177) (lf 1144019871287689390) (lf 1621353597059530792) (lf 3318163)) (node (lf 10920940892388331929636) (lf 647245) (lf 2056371) (lf 116557896908816)))) (node (node (node (node (lf 2483134469) (lf 139648178307096) (lf 2483134469) (lf 2483134469)) (lf 4094042157) (lf 14832738501) (lf 1711436586065690716)) (node (node (lf 112710479126669) (lf 117661166649416) (lf 112710479126669) (lf 112710479126669)) (lf 3959857203) (lf 990909030104334484) (lf 3211543)) (node (lf 10256632912558071889926) (lf 35738221977645) (lf 69825498701911) (lf 3547567)) (node (lf 29139809902597) (lf 1459208065542299652) (lf 69826438291535) (lf 3309933))) (node (node (node (lf 2617319431) (lf 1490998) (lf 2617319431) (lf 2617319431)) (lf 8707709976289488437388) (lf 14027448519) (lf 1720444884026638398)) (node (node (lf 1812127763) (lf 139652339056726) (lf 1812127763) (lf 1812127763)) (lf 1387137825643986964) (lf 1843415) (lf 3211553)) (node (lf 1261025489527685140) (lf 139100906021045) (lf 1843361) (lf 3195211)) (node (lf 56628003282983) (lf 12027736546106405347334) (lf 62129856946257) (lf 3424627))) (node (node (node (lf 13745036271623) (lf 123156577386536) (lf 13745036271623) (lf 13745036271623)) (lf 16040583343) (lf 53331750363153) (lf 1974497)) (node (lf 15944596496389) (lf 1396146124410372118) (lf 8255135771) (lf 3162411)) (node (lf 33537051025429) (lf 35738356211759) (lf 13208364209916567142438) (lf 3424599)) (node (lf 127005875364007) (lf 44535120437257) (lf 16175177937) (lf 3408255))) (node (node (node (lf 110512261111943) (lf 116560447045686) (lf 110512261111943) (lf 110512261111943)) (lf 106114751783081) (lf 14698586323) (lf 3449251)) (node (lf 99516339658901) (lf 94905178124558541550665754) (lf 53332555702301) (lf 3424567)) (node (lf 53328528777233) (lf 35738356260897) (lf 68726792233005) (lf 3473761)) (node (lf 97318121824421) (lf 1695949) (lf 137454121795762) (lf 131951059927056))))) (node (node (node (node (node (lf 155655) (lf 92369177608216) (lf 155655) (lf 155655)) (lf 96768366002312) (lf 5436448837) (lf 8523833435)) (node (node (lf 110512261177481) (lf 138550679928886) (lf 110512261177481) (lf 110512261177481)) (lf 97318390276241) (lf 981902380739747986) (lf 3408135)) (node (lf 117110136348821) (lf 16845889723) (lf 105181121531399715726917660) (lf 3178813)) (node (lf 53330676293649) (lf 11806208975238779502624) (lf 16175177901) (lf 3309923))) (node (node (node (lf 9463472261) (lf 105563585773596) (lf 9463472261) (lf 9463472261)) (lf 7315234853) (lf 8707854109071898083468) (lf 16980599021)) (node (node (lf 44533509398537) (lf 139651399532616) (lf 44533509398537) (lf 44533509398537)) (lf 12550840499) (lf 1540282755446358038) (lf 3408153)) (node (lf 118209782161559) (lf 68723839311901) (lf 1843297) (lf 3342661)) (node (lf 95119098552453) (lf 13758931077) (lf 140203907735783) (lf 3309935))) (node (node (node (lf 79187223900077411688054791) (lf 1835104) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 4228243495) (lf 16040845519) (lf 140204578824415)) (node (node (lf 14161191059) (lf 131956831289446) (lf 14161191059) (lf 14161191059)) (lf 103915996881045) (lf 1745049) (lf 3309861)) (node (lf 10805780631) (lf 106115557073053) (lf 15839543492) (lf 3359055)) (node (lf 56628540203047) (lf 127008023109831) (lf 62129722695761) (lf 3187075))) (node (node (node (lf 40133852209157) (lf 100067638165556) (lf 40133852209157) (lf 40133852209157)) (lf 35737416622097) (lf 101553901350691461298487312) (lf 3187075)) (node (lf 46732801155093) (lf 105015642742935) (lf 16846119067) (lf 3326251)) (node (lf 88521223348365) (lf 11732696719620923932718) (lf 130857387704486) (lf 3440987)) (node (lf 1035927981531652230) (lf 12101532530700077023240) (lf 1007667) (lf 83572547584016)))) (node (node (node (node (lf 1204359) (lf 109961363914776) (lf 1204359) (lf 1204359)) (lf 163831125229612) (lf 6241755205) (lf 17114816731)) (node (node (lf 1155085) (lf 117660629778496) (lf 1155085) (lf 1155085)) (lf 132504104607913) (lf 1531274456545771540) (lf 3293453)) (node (lf 30238247673875) (lf 1548349) (lf 139103053652125) (lf 3350935)) (node (lf 88521223381137) (lf 12953575585) (lf 1135039063399170220) (lf 3424615))) (node (node (node (lf 11074117765) (lf 123155772080156) (lf 11074117765) (lf 11074117765)) (lf 12685025453) (lf 7449747535) (lf 16980484285)) (node (node (lf 7674638247921714299016) (lf 131955623329876) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550824083) (lf 14430134423) (lf 3522841)) (node (lf 963853893275631750) (lf 95507501207548606221221916) (lf 1585320401457348688) (lf 3375433)) (node (lf 11342749829) (lf 47834058006599) (lf 140203773452463) (lf 3441009))) (node (node (node (lf 10134610055) (lf 2080894) (lf 10134610055) (lf 10134610055)) (lf 11879702695) (lf 62127843434569) (lf 17114833089)) (node (node (lf 14161240211) (lf 139654083887216) (lf 14161240211) (lf 14161240211)) (lf 846776247694688404) (lf 1008923978503880856) (lf 3326247)) (node (lf 1270046982634954770) (lf 139100905906333) (lf 15839297700) (lf 3391829)) (node (lf 10847144912193109417990) (lf 1035941177416278150) (lf 13577312605488510992432) (lf 3416479))) (node (node (node (lf 40134926016521) (lf 117659824472116) (lf 40134926016521) (lf 40134926016521)) (lf 35737416605713) (lf 8855446076609906966728) (lf 3252619)) (node (lf 83417800140907063963435012) (lf 104465886920854) (lf 68725987057755) (lf 3391797)) (node (lf 8117414155484147122316) (lf 140200551866551) (lf 62129454243881) (lf 3277149)) (node (lf 26940786663433) (lf 13490512009) (lf 1666398938913718322) (lf 100065222246416)))) (node (node (node (node (lf 1409359877) (lf 126454038577176) (lf 1409359877) (lf 1409359877)) (lf 12483674284) (lf 14027432133) (lf 2072701)) (node (node (lf 9887797121271134814221) (lf 138551351017536) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 8855301943827497320592) (lf 117112149942421) (lf 3178773)) (node (lf 47832447000599) (lf 33539064504349) (lf 53332690034775) (lf 3473729)) (node (lf 1351717) (lf 1613893) (lf 62129856897071) (lf 3228009))) (node (node (node (lf 13221798021) (lf 139648446742556) (lf 13221798021) (lf 13221798021)) (lf 15906218149) (lf 7449862223) (lf 1720444884832075870)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 33538661720085) (lf 118211661586583) (lf 3293467)) (node (lf 18143619768329) (lf 106115557187765) (lf 1585320401323032608) (lf 3490121)) (node (lf 810742502202318980) (lf 56629748359175) (lf 1144045712428351662) (lf 3539313))) (node (node (node (lf 13355901063) (lf 109962437656616) (lf 13355901063) (lf 13355901063)) (lf 12819226791) (lf 62128917192781) (lf 2072817)) (node (lf 29138736029715) (lf 34638307581975) (lf 6376087635) (lf 3457321)) (node (lf 102814874558611) (lf 1564735) (lf 13208364209916567371846) (lf 3539285)) (node (lf 100616656707719) (lf 57729259987013) (lf 16175194349) (lf 3539325))) (node (node (node (lf 92918464454791) (lf 139650057355316) (lf 92918464454791) (lf 92918464454791)) (lf 62125695639569) (lf 5704933395) (lf 3326211)) (node (lf 99516339626131) (lf 4094124083) (lf 68725987057749) (lf 3522869)) (node (lf 35736342732825) (lf 1144019871287656622) (lf 1941613) (lf 3375457)) (node (lf 10920940888539839889416) (lf 745549) (lf 1859795) (lf 117657408552976)))) (node (node (node (node (lf 2483200005) (lf 1277980) (lf 2483200005) (lf 2483200005)) (lf 3288702989) (lf 15906480325) (lf 1711436586065690684)) (node (node (lf 918828892453707908) (lf 123158724870216) (lf 918828892453707908) (lf 918828892453707908)) (lf 3557187603) (lf 1761367) (lf 3227927)) (node (lf 10256777027746147745798) (lf 35738221977629) (lf 69825498701903) (lf 3178821)) (node (lf 29140078338053) (lf 1459212463857246212) (lf 69826438291503) (lf 3342701))) (node (node (node (lf 4764803079) (lf 1572928) (lf 4764803079) (lf 4764803079)) (lf 1433647) (lf 16040730831) (lf 17114816751)) (node (node (lf 5570224147) (lf 126458870415456) (lf 5570224147) (lf 5570224147)) (lf 11363464594523139899412) (lf 1761481) (lf 3293473)) (node (lf 1261021641035644936) (lf 139100906021021) (lf 1859683) (lf 3244363)) (node (lf 30239321546759) (lf 12027736550504854511622) (lf 62129856946225) (lf 3506547))) (node (node (node (lf 22541666164743) (lf 126455112319016) (lf 22541666164743) (lf 22541666164743)) (lf 16040452239) (lf 62127843385361) (lf 1974465)) (node (lf 29139004497941) (lf 1396149973036613654) (lf 104576584825608357357961242) (lf 3195179)) (node (lf 33537319477269) (lf 69823350956087) (lf 13208364209366475784230) (lf 3473751)) (node (lf 127005338427527) (lf 57729259970569) (lf 16175177905) (lf 3441023))) (node (node (node (lf 84122371432581) (lf 117659958689846) (lf 84122371432581) (lf 84122371432581)) (lf 97318524493969) (lf 14295916691) (lf 3457285)) (node (lf 117108525703317) (lf 12819341499) (lf 68725987057693) (lf 3473719)) (node (lf 53330676293661) (lf 35738356162593) (lf 1639371844329504812) (lf 3490145)) (node (lf 792726454291169416) (lf 1794253) (lf 2056315) (lf 138548129792016))))) (node (node (node (node (node (lf 141838207991812) (lf 98966247473176) (lf 141838207991812) (lf 141838207991812)) (lf 96768365985928) (lf 6241787981) (lf 8523833403)) (node (node (lf 110512261243017) (lf 139650191573046) (lf 110512261243017) (lf 110512261243017)) (lf 132503030833321) (lf 1744981) (lf 3178761)) (node (lf 117110136283269) (lf 12550824091) (lf 105181121517887267174711324) (lf 3277117)) (node (lf 10625612834976674545680) (lf 1441187619047604256) (lf 16980484301) (lf 3342691))) (node (node (node (lf 10000343173) (lf 109961632350236) (lf 10000343173) (lf 10000343173)) (lf 7315365933) (lf 1695823) (lf 16980598973)) (node (node (lf 97317584773261) (lf 117661971955796) (lf 97317584773261) (lf 97317584773261)) (lf 12148170899) (lf 1540278906820018198) (lf 3424537)) (node (lf 118209782145171) (lf 33538661785629) (lf 53332690051153) (lf 3227975)) (node (lf 11611218085) (lf 14295801989) (lf 132507192058063) (lf 3342703))) (node (node (node (lf 10134560903) (lf 1884262) (lf 10134560903) (lf 10134560903)) (lf 7449468967) (lf 16040714383) (lf 140204578824383)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 103366241173668) (lf 1843401) (lf 3211559)) (node (lf 10805780629) (lf 103915996946589) (lf 15839543460) (lf 3178833)) (node (lf 56628540137479) (lf 127007486173319) (lf 62129722695729) (lf 3219847))) (node (node (node (lf 40134925950981) (lf 105565196386356) (lf 40134925950981) (lf 40134925950981)) (lf 62126769446959) (lf 114912724066449) (lf 3195139)) (node (lf 46731190509573) (lf 104465887019174) (lf 9224371956933029675162) (lf 3178801)) (node (lf 6936696433977169445004) (lf 11732696719070832541742) (lf 127008761233574) (lf 3490139)) (node (lf 1384489) (lf 12101532530700077006856) (lf 811091) (lf 85771570872336)))) (node (node (node (node (lf 9798992004) (lf 116558433779736) (lf 9798992004) (lf 9798992004)) (lf 1433773) (lf 7315497029) (lf 17114816699)) (node (node (lf 15944059559941) (lf 123158187999296) (lf 15944059559941) (lf 15944059559941)) (lf 132503030800529) (lf 1531270608053633044) (lf 3326221)) (node (lf 47830433718291) (lf 35738222026805) (lf 9298167940976811344076) (lf 3375425)) (node (lf 106113677893785) (lf 12953559217) (lf 1957999) (lf 3457383))) (node (node (node (lf 13221601413) (lf 126454307012636) (lf 13221601413) (lf 13221601413)) (lf 15906250925) (lf 6375989319) (lf 1139548160517701820)) (node (node (lf 7674638256168252850316) (lf 138552693194836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 837769598330101906) (lf 14967038151) (lf 3195163)) (node (lf 1253401) (lf 95509714830349899919622172) (lf 12986944728738600452128) (lf 3408201)) (node (lf 12148121765) (lf 56630151028807) (lf 131407143362735) (lf 3457393))) (node (node (node (lf 11208351879) (lf 98967321215016) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 62128917192783) (lf 2089201)) (node (node (lf 7748434236364146507923) (lf 139654889193596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103366241058964) (lf 1794139) (lf 3375401)) (node (lf 1270064574820999186) (lf 7084401006900703232156) (lf 1892455) (lf 3424597)) (node (lf 100617059377319) (lf 1035945575865442438) (lf 13577312605488510795824) (lf 3441021))) (node (node (node (lf 40134926082057) (lf 123157382692916) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446957) (lf 1728595) (lf 3260675)) (node (lf 83418980840616371454885892) (lf 855784546461073558) (lf 53332555816989) (lf 3424565)) (node (lf 8117414157133615890572) (lf 140200551833775) (lf 57731273269289) (lf 3342685)) (node (lf 57727112241161) (lf 13490495625) (lf 2056419) (lf 105562780467216)))) (node (node (node (node (lf 2483101701) (lf 131951596797976) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 14832771277) (lf 68727732019293)) (node (node (lf 86321394720901) (lf 139650862661696) (lf 86321394720901) (lf 86321394720901)) (lf 1466419) (lf 14832804037) (lf 3227925)) (node (lf 47832446984211) (lf 68723570860085) (lf 69825498701915) (lf 3506497)) (node (lf 29140078370853) (lf 46734412161093) (lf 69826572574799) (lf 3178861))) (node (node (node (lf 1105927) (lf 1376296) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 7449731087) (lf 1720444884832075838)) (node (node (lf 1543675923) (lf 131955757547606) (lf 1543675923) (lf 1543675923)) (lf 1387141674136125476) (lf 999917328870719638) (lf 3490077)) (node (lf 18143619751945) (lf 106115557187741) (lf 15101305041) (lf 3539273)) (node (lf 1368103) (lf 56630687948871) (lf 1974385) (lf 3359091))) (node (node (node (lf 13356032135) (lf 116559507521576) (lf 13356032135) (lf 13356032135)) (lf 11745419407) (lf 53331750395921) (lf 2072801)) (node (lf 46730922074131) (lf 1396149973036711974) (lf 6376087579) (lf 3506473)) (node (lf 119859250946194) (lf 35738356244535) (lf 13208364209916567371814) (lf 3359063)) (node (lf 127005875314855) (lf 40136939708425) (lf 132507192107185) (lf 3359103))) (node (node (node (lf 110510650499207) (lf 105565330604086) (lf 110510650499207) (lf 110510650499207)) (lf 62126769446929) (lf 6107619411) (lf 3350935)) (node (lf 117110136283283) (lf 4228341787) (lf 53332555767837) (lf 3359031)) (node (lf 53328528777241) (lf 1581121) (lf 68727060930637) (lf 3408225)) (node (lf 10920940892388331929608) (lf 745551) (lf 1859763) (lf 123154966773776)))) (node (node (node (node (lf 4630683653) (lf 92369446043676) (lf 4630683653) (lf 4630683653)) (lf 7315267629) (lf 13758931085) (lf 1711436586065559612)) (node (node (lf 1216014783430656015) (lf 126457259802696) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 3959873587) (lf 52232641470535) (lf 3277079)) (node (lf 10256777044238822162438) (lf 68723839311925) (lf 69825364451415) (lf 3195205)) (node (lf 1315075283132653572) (lf 13758963909) (lf 69826438094895) (lf 3162479))) (node (node (node (lf 2617434119) (lf 1638472) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 14966972615) (lf 17114816703)) (node (node (lf 82814444134824463330082835) (lf 131956428636256) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1387141674136010772) (lf 1761433) (lf 3326241)) (node (lf 1261025489527685128) (lf 106115557138605) (lf 23757373539) (lf 3260747)) (node (lf 56628540153895) (lf 127007486189767) (lf 62129856913489) (lf 3539315))) (node (node (node (lf 40133852209159) (lf 131952670539816) (lf 40133852209159) (lf 40133852209159)) (lf 1450033) (lf 62128917192721) (lf 1843393)) (node (lf 46731190542357) (lf 11437260579116744491030) (lf 14832853147) (lf 3244331)) (node (lf 51131384602653) (lf 69823350956079) (lf 127008828350631) (lf 3490135)) (node (lf 127005875298439) (lf 12101532530700077023300) (lf 1085498367919390896) (lf 3473791))) (node (node (node (lf 92919001325701) (lf 123157516910646) (lf 92919001325701) (lf 92919001325701)) (lf 132503030849705) (lf 14698602707) (lf 3514795)) (node (lf 99516071190661) (lf 12685107379) (lf 68725718556749) (lf 3506487)) (node (lf 35736342700049) (lf 35738221944865) (lf 1639378441399271468) (lf 3514795)) (node (lf 96768366002340) (lf 1794255) (lf 8523849851) (lf 139647641436176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128a468c3b10945 0xfe2469c3b70a32 0x14d429884550a2a 0x235e3e1877891ab) (w 0x236e29888d98d4e 0xb3a46ec2a305d1 0x18e246fc1030352 0x11c425248e18bfe)) (q (w 0x186c2f1848a91c7 0x239e2f1863891cb 0x1a8c34187570951 0xae2475c13f11d3) (w 0x23be14c88ed81ca 0x1cb4478c7d90ead 0x15bc1f188f38952 0x1f6437b48f58762))) (q (q (w 0xb6447cc6a311ef 0x23ee07282990276 0x1ddc47ec7cd0f95 0x14c4480c61b11ff) (w 0xd8c0dc82d69207 0x1b0436f819f041a 0x198c33586650cda 0x17dc2b24905800e)) (q (w 0x242608a813a920f 0x55a485c5910c6d 0x24360b4816f0602 0x1294487c8f10d45) (w 0x18e42f282d89223 0x19ec33f87dd0dfe 0x1292489c75b0ebe 0x11c424649158bd6)))) (q (q (q (w 0x3cc07f800e922f 0x246e3ec87d69233 0x23f43d5491d8f92 0xae248fc5cb0c36) (w 0x17ac18e892181ba 0x196432b888e9247 0x230432f8894924b 0x130c4354925924a)) (q (w 0x130c445492790d2 0x132c44c49299112 0x130c407492b898a 0x2272495c92b101a) (w 0x204a496c4cb0992 0x24be496880d098e 0x1d5c498c7d90e95 0x24d63e687109267))) (q (q (w 0x24de329864b1129 0x24dc4678659112d 0x24e63e3873a926f 0x1f5c49dc7d90ee9) (w 0x17b249fc533127b 0x1bba3dbc6830f6e 0x1ec43ae49418f86 0x23dc37549438f1e)) (q (w 0x251e3e6874c928b 0x24ec3ab49498eee 0x1baa4a6c4a31297 0x1dfc3be494f8d06) (w 0x14cc4a9c71712a3 0x255e49a86ec92ab 0xbe626d82f902a5 0x136e33c86ed0575))))) (q (q (q (q (w 0x18d24acc7c30e9d 0x2576251895b8bc6 0x187a4afc7c50e09 0xd7431c49618fa6) (w 0x25963ec870e92c7 0x1f22357c7c70d5d 0x1a6c08d49678fb2 0x1a6e47b870e8237)) (q (w 0x25ae1c3896985ae 0x20a24b6c1a30429 0x20e2080c8210202 0xa0c10a496f81f6) (w 0x25c626588688507 0x1ea24b9c2990575 0x19cc35049758fb2 0x1ade33f86b68d43))) (q (q (w 0x1d024bbc7750a65 0x8341fc86e30ee6 0x25ee0ea82ea92f3 0x3a4bec2a70591) (w 0x10dc4ae497f81ee 0x19dc37244338866 0x239c2514437841a 0x25763bb85348dcb)) (q (w 0x21aa34ec7c10d39 0x3f608080fb01fa 0x1bb2080c22b0429 0x1dfc37949818f9a) (w 0xaec4c2c7531307 0x262614c8987891e 0x262e26584bf1135 0xb224c6c9490a69)))) (q (q (q (w 0xdb410a498f8696 0x25964b287d69323 0x1d4a4c9c98d0921 0x1f643c449958efe) (w 0x26663028638932f 0x10024cdc60909cd 0x17ac247499d8a12 0x1b8e371820c933f)) (q (w 0x1f5a339c2170ce6 0x2594485497592ea 0x268e47384a49343 0x263a4d2c4fd02c5) (w 0x484007498f8546 0xefc44d49a78246 0x84c15749a9878a 0x26b634d83829357))) (q (q (w 0xae44a0c9410f9d 0x13f4195861f135f 0x41c4bf49b181ba 0x26ce1d1840092ff) (w 0x25aa4dac4fd0c3d 0x22ec45b835d04e6 0x151a4dbc64b0caa 0x1f224dcc1950aea)) (q (w 0xd7430f82d711ee 0x10642a249bb8bfe 0xb5a4dec46d082a 0x1c3c1c149bf86ba) (w 0x95412683929383 0x3e4078800e9387 0x222c32988b081e3 0xd744d682d681f3)))))) (q (q (q (q (q (w 0x24d649a87ca938b 0x1f3436849c78706 0x193c45849c98dda 0x1b4c3e187129397) (w 0x273e20e858c939b 0x1f524e8c6110bf5 0x17ac15c49d38d02 0x275e109861293ab)) (q (w 0x16841fc89390f41 0x1b924ecc35f1273 0x19ec33f87dd0ebe 0x146c16b86fb0dfe) (w 0x1f0c3ad46e586ba 0x128c4eec7dd13b7 0x17942f5896313bf 0x1cc2372c51b0dca))) (q (q (w 0x278e3bc89e18f86 0x279e29989e587ca 0x274e38089d30c39 0x1f7437dc7c30df5) (w 0x27ae31c82d713d3 0x19aa4f6c06d0fc9 0x1c36f89ef8f82 0x27ce38e839c93e3)) (q (w 0x27d61fc87390cca 0x15142a482350b19 0x8bc11a820693ef 0x5540b649f98b1a) (w 0x18b424c82ce82ab 0x27ee0d585470a92 0x1b4a1a4c3490429 0x27fe3d689fd8f86)))) (q (q (q (w 0x15d40ca85d303e6 0xd22500c5450a92 0x280e16483498676 0xfe400389ef0e79) (w 0x28162ba861c93df 0x1c33386690235 0xba418286128237 0x14b2334c2ab0bf6)) (q (w 0x18fc17449019202 0x187a503c2ab0bf6 0x187a504c6790f96 0x283629a8a0b91fe) (w 0xb6a507c96d0595 0x27da508c6830dee 0xa6415b4a13874e 0x285e3e0873c942b))) (q (q (w 0x128a50cc2a30595 0x15d42a24a1b8a36 0x1d343e6872e943b 0x28861178546943f) (w 0x8524b5c35d12d5 0x161c2a34a23854a 0xab430585fa944b 0x69c0078215144f)) (q (w 0x161c2a28547074a 0x28ae14c82d69453 0x852516c1af058d 0x267219ec33d069a) (w 0x95c051434d8a1a 0x28be49e8638933b 0xb3a33ac6770ce9 0x17744e74677861a))))) (q (q (q (q (w 0x151c1038549045e 0x5c44c94a318356 0x1984067839301a2 0x183c18283090606) (w 0x12ac25982ad0bf6 0x15240fd81ad001e 0x27e42c5841d042a 0x3a519c0570a4a)) (q (w 0x28de0818a3581ea 0x14b251cc2a90bf5 0x1f2251dc7e112a2 0x1dfc3af4a3d91e2) (w 0xe6a520c6ff147f 0x1ce4521c6650e3a 0x3d44be4a4587f2 0x237c523c00f12fb))) (q (q (w 0x292e07a898e9493 0x263a526c2a90429 0xdec4704a4f8206 0x1f243ee85310c3e) (w 0x1d6c341867b0eea 0x17fc23884a30eae 0xd745154a5189ea 0x29560ca854894a7)) (q (w 0x123252bc6090bf5 0x186a52cc4f701d2 0xe542a44a1d943a 0x29762ff861e94b7) (w 0x14d252fc1950575 0x254c1c14a6191fe 0x14c2532c53114c7 0x17ac245494d929a)))) (q (q (q (w 0x19ec3e7861a94cf 0x29ae2468a698e9e 0x128a536c0b10fdd 0x271c30f4a6f88e2) (w 0x29c64ab8382938f 0x116429a4a738572 0x282e505853094eb 0xe1a53bc94b0a61)) (q (w 0x183c10a4a7984e6 0xe2449a861c94f7 0x45441d4a7d863e 0x1cb434187570952) (w 0x1164037857107ca 0x290416d4a7f8756 0x45414c84a91503 0x29fe28d8a7e9507))) (q (q (w 0x224a542c51b1505 0x1872543c8830dca 0x97c1c44a898af2 0x2a3647e86a49517) (w 0x1b5c547c77f0e69 0x2a4e0fb83e51523 0x2a56139857108b2 0x1ab254bc5bd0c39)) (q (w 0x2a660a086ad8d02 0x208254dc45f0a65 0x112429a4a9d81be 0x25643e74a9f8eee) (w 0xe5430d84911543 0x2a8e2a385490aea 0x2a9630f85e30919 0x19ec33f87cf0ea6))))))) (q (q (q (q (q (q (w 0x1a553c6ef0de6 0x2a8a554c66d0cd6 0xafc2f28aab832a 0x13d418f8aa70572) (w 0x19ec3a7848c955b 0xae43e785eb155f 0x1512558caa70c3e 0x2ad62ba8ab3872a)) (q (w 0x2ade2488a1f07c1 0x2ae62ba81950a99 0x19ec3778aab0575 0x286a555c61b0f9e) (w 0x2aee238848d1266 0x1d3415d85eb0919 0x236c0a04abd8dda 0x2afe0c0853491b7))) (q (q (w 0x22840c1835d14f1 0x29e642a888910f2 0x210a560c069027d 0x299c16b4ac38a36) (w 0x1a0c33d86f70e9e 0xea2533c7c90f9e 0x151c2ef8035082a 0x274623f89d0958b)) (q (w 0x16142c182150802 0x2b165628544958f 0x2ac2564c0350369 0x1e9a565c0e5063e) (w 0x15d42ef4acd886e 0x14d430d8449159f 0x19ec3bb87cf15a3 0x13d43a6874f0cf2)))) (q (q (q (w 0x2b56085813a95a7 0x13d43ba87c915a1 0x1e843e3866695af 0x44428e85a1000e) (w 0x2b6616e89630c6e 0x1f2c56dc40f0c35 0x1c4439e867907f2 0x19ac28b83870cda)) (q (w 0x18dc31c82430b3e 0x38c3eb8ad9000e 0x2b4c56b848d0d06 0x16dc0c184f50bfe) (w 0x17ac16e810d0222 0x7ec2a6459f85ae 0x9342ee81e115a7 0xddc33081b70b3e))) (q (q (w 0xe5429286310c2a 0x97c1c3459f85a2 0x15f256bc70f15ae 0x1ce43328ad98f2e) (w 0x145c28e8add87f2 0x186c2988323081e 0x19fc3e5877d0c3e 0xe1c38887170cf2)) (q (w 0x2b4256fc4f50bfe 0x19e433f87cb0efa 0x2b4627a87110e2e 0x2b8640f806f104d) (w 0xc40a0800f01ea 0xa8c16482c701a2 0x3c4be882295c7 0x2b8e0d581b315c6))))) (q (q (q (q (w 0xf641ed81f5109d 0x2b8c432886903ae 0x1ddc29a8549032a 0x1f2c33c86a50da2) (w 0xc9455985750c36 0x97c5688383061a 0x1a0c37b859f15be 0x60c0db854f15ae)) (q (w 0x18541bb86610b6e 0x2b2c1ca85250c62 0xba22cfc5ff09ea 0x2142568c1db149a) (w 0x6ac1ec83db03ea 0x14d4568886510f2 0x1f2c33c86d10eee 0x15d425981950c36))) (q (q (w 0x6dc2a285850a92 0xe5427a83c10abe 0x2b2c2cf835506ba 0x17fc2af856100ae) (w 0x19840c184f50782 0x1494318861506ee 0x2b441708ac687b3 0x7822cfc58503b6)) (q (w 0x151c562824d03f6 0xd74533861b0aea 0x158402b81b71076 0x121c1e085ff0abe) (w 0x18541bb866109ea 0x19a2533c5250c62 0xd400783a907fa 0x167c334c5450a8e)))) (q (q (q (w 0x15c25984ab14ce 0x121c1e283c10abe 0x18c430a83770cc2 0xb1a1ecc3d90a4a) (w 0x235c3694a678546 0xc142fd46d38a6a 0x76c10a8ad10552 0x1b6634086d891af)) (q (w 0xf82380c6810e01 0x3a562c53513c6 0xb2446f8ac7854e 0x2b7e0e9821495af) (w 0xf8a1ecc3d91005 0x213c438806f0ae2 0x19e4072872f10d2 0x186c11a87cb1546))) (q (q (w 0x19a42ba859f11ae 0x15c1d5846f0966 0x17fc31886150abe 0x75c24383c50782) (w 0x12cc25586688b3f 0x1f3c30d85750cd3 0x167c245874f0cf6 0x18c430a855f00ae)) (q (w 0x167e24383c10bfe 0x2b8e22c857107c9 0x12ac46b4ae580de 0x15142a482350966) (w 0x13d42af859f072a 0x25ce07289728b3f 0x19ec377883b1072 0x15d40ca861b0f9e)))))) (q (q (q (q (q (w 0x13d42ff85450a92 0x17ac09982da8ddf 0x1a0437a4ae787c2 0x6543aa89730deb) (w 0x20e40728aa30922 0x1bbc1ca84f50bfe 0x214414580b295d3 0x1bc20a841f0fda)) (q (w 0xea40b8818100b2 0x116401a8993156e 0x197407288831546 0x2ba443b886510f2) (w 0x17fc1d586ef072a 0x2ada377c4f5090e 0x27c41064ae988b2 0x2bae39783de93e3))) (q (q (w 0xf042af859f0ddd 0x1fea2cfc3d91006 0x116422d841f015a 0x14d41d4808b0892) (w 0x15142a38171006a 0x186c18685751386 0x95c3bc87cf0c3e 0x6cc56346ef849a)) (q (w 0x344576c2cf0592 0xe460b883910282 0x20740bb80df0281 0x15c1c889c30682) (w 0x19ec353883700de 0x13d424385ff0dde 0xe4602b81e10cba 0xea2377c1af14cd)))) (q (q (q (w 0x2bc60158aef883a 0x6ac51885470a92 0x84c33481e095e7 0xa9c1fe85fb0c26) (w 0xd400783a90902 0x19a602b85450a8e 0x1fbc12b824d0159 0xbc50c839103c2)) (q (w 0x112422d80d10056 0x10741f084910752 0x15c1d583950a86 0x1cbc03781e7090e) (w 0x19ec3a787cb0cf2 0x13d42ba861b0f9e 0x197441e43918bfe 0x184c1fe89f715eb))) (q (q (w 0x18c430a81e10426 0x2bdc09388d695ef 0x3c24082a70bf6 0x2bde2a481af0366) (w 0x1974444839110a5 0x28640f0820f0b1a 0x150c20e849101a2 0x19ec3a78af7072a)) (q (w 0x15d4579861b0f9e 0x121c401855f00ae 0x17fc27a86150782 0x19a21c8c59f07b2) (w 0x167c1c885470356 0xf04243855f0c62 0x278c29a43918c2a 0x11640c08ac487b3))))) (q (q (q (q (w 0x214c44987ef00de 0x1b4c0f8459f9112 0x1fec138845b0da7 0x2bde0c1806f152a) (w 0x9cc034845f0da5 0x60c57b88a10fe2 0x11640358ac48da7 0x1b4c42a885f0fd6)) (q (w 0x934056859f0306 0x194c327821504ae 0x107c2fd86690c1e 0x22c24082a7082a) (w 0x6ac0d7800f0752 0x151c1ca8035032a 0x15c0db83ab0a8a 0x215422c885e8b3f))) (q (q (w 0x19a60c186d30a6a 0x224c3f78459157d 0x93405686691112 0x854211841904ae) (w 0x194c327860f0b1a 0x42c0674669836e 0x13940a0813f01a2 0x160c44b84010306)) (q (w 0x1bc57188cd0cba 0x1ddc33488a510c6 0x1f2c33c86a50e5e 0xa9c2fd85fd0c36) (w 0x6cc007808b0902 0x15c1d58195035e 0x2b12067c5750c2a 0x60c03787ff08b6)))) (q (q (q (w 0x225c4528863015a 0x163432e864f0bb6 0x7841078257049a 0xac019802f1432) (w 0x15241ca841d0752 0xeac2cf8af3019e 0x2af2067c61500ae 0xe5433c8549032a)) (q (w 0x23345718ae90e5e 0x39455688970cba 0x2294431887500de 0x39455e44e589ea) (w 0x219c54a88708b3f 0x65452d45db80de 0x3943a6859f0922 0x2b8c0c188928b3f))) (q (q (w 0x19e4352872f0282 0x1bc2ed80e50b3e 0x2a9c15c459f89ea 0x3943f7c5e50cd3) (w 0x213c52dcacb063e 0x296c4444aad90a6 0x193c556859f10d2 0x139627a84e50ca6)) (q (w 0x21e418f82990cd1 0x28ca2cfc0e51112 0x15241ca8ab700b2 0x17ea519c3ab0a8e) (w 0x1204556c60f055a 0x6b40d3800f042a 0x198444984591466 0x225a55bc0570a4a)))))))) (q (q (q (q (q (q (q (w 0x167c52d8ab70c9e 0x167e27a861501ca 0x12341ca85e31439 0x19e43e5874d1326) (w 0x2ade27a85350eee 0x854007830d02a9 0x6b421084230c46 0x15244fb8575046a)) (q (w 0x122a55fc6150a8a 0x208455f839515ce 0x1cc455b80d101be 0x19ec37b874d0f96) (w 0x1ddc3bc86830cf2 0x21c422c85350eea 0x21d443281830c9e 0x15c2cf886910ce))) (q (q (w 0xeac0db84e509ea 0xc140b883928b3f 0xab43bb85fb0a6a 0x2af400782150cf2) (w 0x6b40fd81a7061a 0x12ac5198669032a 0x2334072829908b2 0x19744528875110e)) (q (w 0x75c0e9859f0ca6 0xeac1c880cf09ca 0x200c2af8057036e 0x18541e283c1090e) (w 0x1b7c10640cf89ea 0xe462f482d683f7 0x167e2f285eb14d5 0x1b7e42a81d710f1)))) (q (q (q (w 0xfe2410c06f07c5 0xcd410a4a338e7a 0xd1c19c8214956f 0x2b1a55fcad7157b) (w 0x2b1616782c90352 0x188a565cabd1049 0xc0c5074ad7926a 0x116c3ff4a0f8be6)) (q (w 0x2ba62f1861e95cf 0x19e43a687cb0916 0x1164037885e95ef 0x1ebe3d887ae95f3) (w 0x14d42e98afb8ef6 0x192c32788ca95fb 0x233c32a88cc95ff 0xa1410a4aff95fe))) (q (q (w 0x2c0e0378a949603 0x3440728ac510e9 0x2c1e2c58546960b 0xea4584c02b13f1) (w 0x2c2e2a38549083a 0x69c0078aad0429 0x74c2558b0b035a 0x2bfc3278b0310c2)) (q (w 0xeac45188cf126e 0xf042af8057036e 0x8542408a26955b 0x289e0d681a7001e) (w 0x5b441a84f71325 0xcc01785fb060e 0x85420083a908fe 0x16242c38395160a))))) (q (q (q (q (w 0x1524316862b0c4a 0x218c0e98a270a8e 0x60c45284591606 0xeac49b8aff0c96) (w 0xf042af8057036e 0x2ab62438aad078a 0x2c1637687cd0d49 0x7d2585c0350751)) (q (w 0x15c457187370db2 0x2224429889300de 0x1d344cf82ba961b 0x50435286790dda) (w 0x176e03785db01ca 0x105420f808b0159 0x37c4134b0f806a 0x2c4e06f88309623))) (q (q (w 0x1c642e986810f69 0x1c4c37d89be8d03 0xa5c37dc87914f2 0x189411a85fb11ae) (w 0x222258ac889036e 0x6c400746fb8df6 0xa5c37d88d70556 0xdcc1744b17836e)) (q (w 0x2acc2474b1983b6 0x21a43a682c901a2 0x1c442f582990cf2 0x2c6443c8a790df6) (w 0x2c5c2fd86270c16 0x196431881b7162a 0xc416446fb8caa 0x2c56581883694f3)))) (q (q (q (w 0x6540db83ab161a 0x12ac37d86550cb2 0xf040678aad0966 0x1bee02b855f1006) (w 0x17ea58bc2310591 0x235c31281e11356 0xd40d885450366 0x8d455949ab8016)) (q (w 0x176e0ca81b50bb6 0x2c3c41884f70da5 0x100412b824d01ea 0x18240f085450592) (w 0x17ec46b86250c4e 0x3c2ed82a7035e 0x224c42f81831356 0x6dc1d586fb1142))) (q (q (w 0xf04401855f00ae 0x195432c8195078a 0x289a2edc4ab0966 0x176c0e9855f00ae) (w 0x1b4e07282ba8bb7 0x199437dc6c1033d 0xb1a4d5c0070cc6 0x26fc1c18297061a)) (q (w 0x1a0c33d86f70e26 0x289e1ae86a30d4e 0x189e16386270bf5 0x1cca559c1831079) (w 0x2c3e35487338f62 0xaba54ec0e51539 0xc1c10a40cb8196 0x18942c484e70bf6)))))) (q (q (q (q (q (w 0x28a42a384010c56 0x28a62af81d300ae 0x28a258ccb0f0281 0x28a61e284af0956) (w 0x123a58dca250801 0x11fc58d4b1d943e 0x2c7e4f185329637 0x26fc590c5e512c5)) (q (w 0x1dd434186f70fae 0x1fc2591c1830a66 0x28a2592c45908be 0xeac58a4a298bb6) (w 0x2142593c83d162b 0x2c9a594c8771606 0x1c4c1c34b27836e 0x28a459388029657))) (q (q (w 0x1bc03587ea964f 0x1bc58c8ae2965b 0x2c9e32c8b269633 0x2cbe0a088d90a69) (w 0x123a598c5890a8d 0x2c9c41f4b33872a 0xf0441f4b278782 0x157c59888d6966b)) (q (w 0xf142af8b1b0966 0x28ac47c8140966f 0x19dc4e248f981ca 0x189c0a0829701a2) (w 0x1bc47c8871144e 0x220c42f818306ba 0x6dc32c86551126 0x60c0bb88248c4f)))) (q (q (q (w 0x2cd459b86268cef 0x2ab42ed8a29164e 0x189e2af8803019e 0x189a47cc5e50c71) (w 0xf142af85db1636 0x189e4a386a48bb7 0x1a513caf303c1 0x444332c6650cc6)) (q (w 0x33c2ed884a9453 0x19e43a6848c819f 0xb240188a348bb7 0x28d61518abd14ce) (w 0x1b52556c8f10dd5 0x2c6e35486d58f62 0x198e0038a430cc5 0x454484890f094d))) (q (q (w 0x13dc2984a4388e2 0x2cd60bb8530964f 0xa6459bca81094d 0x146c5284b39822a) (w 0x2cee08584a894a3 0x2aec43b8653110d 0x13d40728a5b1672 0x89c4bc4b3d88e2)) (q (w 0xa7c1ad861b0c3e 0x146428a84050bca 0x14c429a82db05ba 0x1dd43e486ff0916) (w 0x1d7c341867f0e96 0x13d408a84a70eae 0x14d259fc18308e2 0x1b443bb81f30b8a))))) (q (q (q (q (w 0x21443a682730cf2 0xe540ca81ab0916 0x13d42ba85450a8e 0x74c55f4b419106) (w 0x44c09f805d10a2 0x1cf4336866b000e 0x38c06f88d51046 0x123422780d101ae)) (q (w 0x1a943bb874f0a6a 0x1f2c3e786790cf6 0x144c4a648d588e2 0x29240f082550c92) (w 0xc3419285fd1046 0x2d0446a86230c36 0x158402b88651106 0x60c23884f50abe))) (q (q (w 0x193c1d581b7167e 0x3140608a0691ab 0x299c1648031001e 0xd5446e4a078546) (w 0x4ec1c18a498216 0x1d3433c86a50e22 0x264446e4b41891a 0x32427084849687)) (q (w 0xb9453d85fb0c92 0x34450c82311686 0xa8c503830d1682 0x23540ed8839090e) (w 0x11c42af856100ae 0x2d02270c18309ea 0x28d441a80df064a 0x138443a888703b6)))) (q (q (q (w 0x6dc1d58183167e 0x138623884f500ae 0x123446ac6270275 0x2d06313848c967f) (w 0x21345a1c6531079 0x1e7a270c4e1168b 0x16ec2d0832d12be 0x89c179824b085a)) (q (w 0x187c30d88e10c6a 0x1dd43e487dd0a5a 0x1d5c3ad86830cf6 0x2aec5288a1b01be) (w 0xeac27085ff0a36 0x138623884f50a9e 0x15d42a283e909c9 0xac42af81b70756))) (q (q (w 0x120c2fd479f83ae 0xe7c00784010556 0x13942a483a1077e 0x157c02b81b70756) (w 0x1b4c2fe819503ae 0x1bcc3cf859f0c36 0x1d4c33d867f0f9e 0x2cf455d848d0e9e)) (q (w 0x11c427082b101ca 0x210c27a81b70756 0x138640180cf1096 0x782272c1db1469) (w 0xe54245459f957e 0x187c2ba85e30a8a 0x1d363e5874d0c46 0x20f23cfc111027d))))))) (q (q (q (q (q (q (w 0x28d6270895f8cb2 0x66c0f885c103e9 0x1cf4336866b000e 0x210a335c59707f2) (w 0x213407283ab1576 0x192c426466d8c96 0x43c08986628e7b 0x50400c84f30276)) (q (w 0x1d2c24781830d46 0x14cc1ed847101ca 0x1d2c3ba8141091e 0x286c3ab86830d46) (w 0xeac238873d0a36 0xf6e33680e50306 0x1c4c336c7c30d4d 0x210a55fc13b1577))) (q (q (w 0x293c00743db87b6 0x34409d4a4b9496 0xc3446e82c90216 0x1c3c1c3838906aa) (w 0x286c3ab86830d46 0x207c41a883104e6 0xeac0eb82a31496 0x20ea525c18300ae)) (q (w 0x21341d58a4f8dca 0xf6c41c81b71496 0x13843258655146a 0xf6e2388803019e) (w 0x292e28d8a771435 0x11c41ed84f7109a 0x192c51a81830756 0x33c421880309c2)))) (q (q (q (w 0xf6e2388a1a819f 0x92c2d083591599 0x20fa270c6350c72 0x2c1415d4a35877e) (w 0x2cf6032814094ef 0x21025a3c4b91085 0x29244734b49819e 0x1d5c3eb8a1b0952)) (q (w 0x12e45614a498a36 0x2164581889a9587 0x235a5a5c88d116e 0x2c5451a4b4d842e) (w 0x15c1e581d7036e 0x8543128a38946b 0x2cc42a38493162b 0x1964586819514aa))) (q (q (w 0x21225a7c4c30caa 0x12e42618b4f146a 0x19542af81b70756 0x76c0eb88031692) (w 0x2d3e2e18532946b 0x226c5a8c459116d 0xeac41d86e51646 0x219c542888c96a7)) (q (w 0x12e42618b5310ee 0x6dc1d58ac3146a 0x2d2432a86591006 0xd245624a358e7a) (w 0x130c4524ac383a6 0x2b0c4318b0316a7 0x6dc1d5893715fe 0x15c4bf864b0c2a))))) (q (q (q (q (w 0x2d5625c83ca9607 0xeac0ed8a7f150d 0xa8c5014a7f836e 0x1b9443c4a0383c2) (w 0x280c0ed8a7f1252 0x130c5aa83c51696 0x196406781b70756 0x2c0c02b897f0caa)) (q (w 0x79c4018b49146a 0x1dd43ec8a4894ff 0x146c59185331652 0x2d5422c83c51696) (w 0x217c0c184c310aa 0x15c0db83ab10a6 0x25fc5818a7f1586 0x196432a8b49146a))) (q (q (w 0x3a51ac80300ae 0x17e4153849b0056 0x68c11682cb040e 0x3a524c97f158a) (w 0xb2c2fd81a908fa 0x14445248a2312fe 0xf2c1fd83ff0b3e 0x2b1450784b90986)) (q (w 0x25fc2af81d703a6 0x6cc007451180ae 0x283e2fd847d0b3f 0x20da524c7750a61) (w 0x29fe51a85250a22 0x2a1e25385eb05b5 0x3c562c3a70a91 0x25fc16582a71607)))) (q (q (q (w 0x2c8c1608a0e9647 0x129a594c0570abe 0x1d5c5434b558bd6 0x9cc4504a878dee) (w 0x1c3c09f838900de 0x45454386830d46 0x193c5868b4b0306 0x65459486130ca6)) (q (w 0x157c0db83ab1646 0x149451a85111006 0xffc186821314fe 0x20ec02b84c30796) (w 0x3a53fc4b903b6 0x25fc5764b0d806a 0x4fa53fc05714fe 0x2ca61c48b239576))) (q (q (w 0x283a5abc9cd03e1 0xb2411882150606 0x29fc0f082a31432 0x15c292897f0a22) (w 0x2a1a288ca350abe 0xd744e34a0f822a 0x33c288884094ff 0x14462ff8a7e819f)) (q (w 0x29260bb84fd1491 0x28aa53fc0e10281 0x12e45a44b59935a 0xadc4dc861c96b7) (w 0x2d6c54288429373 0x2a161d581b71006 0x2d7602b84c30795 0x187a542ca851075)))))) (q (q (q (q (q (w 0x1f2c5afc2b90bca 0x2d725b0c6790dda 0xc7c5ac4b638972 0xf145a889a896b3) (w 0x19e43bb8535141e 0x187c3e487cb0d06 0x1f244dc49a98756 0x45454386830dd6)) (q (w 0x29ea4dcc31f0532 0xfe40e987410ce6 0x13e427689b91696 0xd5c32485fd1352) (w 0x193c5ac835506b6 0x157c2b081b70756 0x109c18f88030306 0x19ce21f83bf078a))) (q (q (w 0xe2430e825f159d 0x2a1c341870f0f92 0x198459c81150bc6 0x10ec1e286731176) (w 0x6dc29283ab16c6 0x2a145a48a350ac2 0xc7c40181831076 0x1aac4c182b88ce7)) (q (w 0x28d4339884a9307 0x17c27c89ee8ce7 0x4ec09f853501c2 0x4dc52f85469353) (w 0x186c1ca857507c2 0x11644d48529143a 0x1f245b183bf1112 0x1a8c375872d0eea)))) (q (q (q (w 0x11e428c8a870d06 0x2a0c08a85150bc6 0x157c0db83ab1672 0x225414c8b491006) (w 0x12e444649b9946a 0x225c32788931372 0x20ec5428b490ce6 0x2a1c49d85348ce7)) (q (w 0x22ec452811508b2 0xeac5b183c5077e 0x24ee5a48803036e 0x1a0c35187751351) (w 0x45422c8479150e 0xefc45d88a51672 0x13b45b18427078a 0x200c0db83ab1276))) (q (q (w 0x4dc15d493b9692 0x151c1ca819507c2 0x1f2430d857513ee 0x2a1c34186eb0e5a) (w 0x45422c85e30a52 0x22ec4528b391506 0x2d8c1fd83c5077e 0x197449b88cd1276)) (q (w 0xa6433983770ca6 0x6dc1d58a851076 0x2d2451a88030abe 0x16e41f2883e8ce7) (w 0x12a431a861b026a 0x1d5c3eb87cb0e62 0x1de434186790cf6 0x17fc29687750eee))))) (q (q (q (q (w 0x44c335493b8a36 0x286c254863508f2 0x19fc3ab87d70dae 0x2b9439687350d06) (w 0x13e4276883700de 0x6dc1d584591276 0x210c28d883f0bfe 0x14ca335c849109a)) (q (w 0x24ee254867f9296 0x2c7a4d4cb0f027d 0x20dc4268ae50a36 0xeac41f884308b2) (w 0x12e4261866b1092 0x2d2440186530cba 0x286a335c67303ae 0x19ac41e49b99296))) (q (q (w 0x212a335ca351096 0x18fc3094a0f946a 0x17c446b82e90422 0x177c5a5463f8be6) (w 0x17ac2ba825f094e 0x1c4c15c861d0712 0x19ec3ab86ed0f96 0x1a9435386830cf2)) (q (w 0x18fc085813b0d46 0xddc2af81b70756 0xffc2fe831f0306 0x2d6c5ae83bf0876) (w 0x19cc0eb866b141e 0x15844018a351692 0x235e0b6881c8ddb 0x3c1198231018e)))) (q (q (q (w 0x198453d83a70a8e 0xe2412f85df143b 0x1494353867b0e26 0x13a424d818306ee) (w 0x149450e467b8be2 0x17c62f8849b0aea 0x2b840b680a702d5 0x84418483030522)) (q (w 0x17c432785df0c26 0x13a42ba867b027e 0x60c1bb861f0c3a 0x20da053c10b0bfa) (w 0x1a9409f883f00de 0x42c05387cb0cf2 0x34431f831f0306 0xffc21d83bf0dda))) (q (q (w 0x157c2b0805716ba 0x76c0eb8b49146a 0x19ac50788030ce6 0x124c4fb40a796b6) (w 0x198432482e10bf6 0x1382148c3770a4a 0x12a4237810b169a 0x17fc421851b1436)) (q (w 0xeac3ab87d7109a 0xb86213855f0a9e 0x15d430e85ff1099 0x1f241c4825f0bbe) (w 0x158417086830e1e 0x16dc21d831f0306 0x19843398803078a 0x283c2928a3506ee))))))))) (q (q (q (q (q (q (q (q (w 0x18fc3528ad485c3 0x13f430f87cb0f9a 0xa442fe80a701ba 0x15842af82e10c9e) (w 0xffc1fd8b49146a 0x19cc4018183087e 0x218a053ca0f063e 0x17ea148c8590a36)) (q (w 0x1382170c47d0556 0x282c3bf83230fc2 0x146c2ff85310efa 0x33c053883888fb) (w 0x29c3358838814f 0xe544fb40a7819e 0x124e54c8780819f 0x15c0538b5b0795))) (q (q (w 0x13862f282b8814f 0x17c63e986f316bd 0x29e5a484c3014d 0x254c29a463f898a) (w 0xf7c1ca8a008cd7 0x1cb442782730ae2 0x1d5c43287d903ae 0x21d450d84590dca)) (q (w 0x192c238887110ce 0x21cc43686550cb2 0xeac0db897110d6 0x29c25f863f0abe) (w 0x2c40b885328ce7 0x1b43ec87ed0eea 0x116454a875700b2 0x21e4441885107b6)))) (q (q (q (w 0x2134372851b10f6 0x26dc14b82ca8cf3 0x5c40c6809d005a 0x1b43fa80b1015a) (w 0x22dc43e8a9500b2 0x12fc33c898b10b2 0x19e632586550996 0x164036817114d9)) (q (w 0x1cb43ba8ae30a66 0x146c22c87570fb2 0x2234444889307b6 0x19e4445893710a6) (w 0x280c107824d03b6 0x6dc32a86591586 0x110c21d83fb0756 0x246426584bf0796))) (q (q (w 0x270a33cc0a700ae 0x2bcc41981e10682 0x14b429984f702e2 0xf6c3ab87d90eea) (w 0x22bc49b88950a36 0x2c233dc8a308b2 0xd4c3fe8683831a 0x2a54576805900da)) (q (w 0x21841078213049a 0xddc48c81b703c2 0x15c1d5867b15e6 0x19ee45180a70abe) (w 0x2bfc32e86e51129 0x6dc442867b1196 0x484242467b8756 0xbf418188dd0bf6))))) (q (q (q (q (w 0x28641648231042a 0x22e433d82a303b6 0x110c33989190cf2 0x132c1e583ff0876) (w 0x29c2af8057097e 0x116449d463f8c7e 0x19e625f80a68ce7 0x2c5233dc07d0155)) (q (w 0x2c2a38b31090a 0x17ea353c3a9006a 0x6d4154800b090a 0x15243128589042a) (w 0x1b454a46ed8a8a 0x212c35386ec8f97 0xffc1fd81db0562 0x157c33c80570796))) (q (q (w 0x29a31fc63f03ae 0x131431f86a78996 0x2b242a2463f814e 0x1bdc3ec86ce8ddb) (w 0xeac0db8a4e8def 0x257c33c863f1086 0x8dc2c6463f8e7a 0x18fe31f884a90e7)) (q (w 0x11c427b898d14b1 0x225c32e88cc92e3 0xcac0748668936f 0x280653882b68cd3) (w 0x146c507c4bf1085 0x2b342d04a1d814e 0x16ec18b842d0496 0x14b431a88e1044e)))) (q (q (q (w 0x1dd43ee861b0c3e 0x1d6c3ec87c30f92 0x13d42ff83db0eae 0x153c50e8a0f0eb7) (w 0x287631f80a70756 0x29c51ac4c51081 0x17ea50eca1d149f 0x1d6a184c309060e)) (q (w 0xca430e475b8a36 0x28744264a5f8af2 0x29b64a5852c943b 0x1d4e3a9877f0be1) (w 0x262a538ca5901d2 0x2a1627a853508b2 0xea433dc0970cf5 0xfec21d844313ee))) (q (q (w 0x1fd44c583d10796 0x5c40be81851056 0x1d343e68777150a 0x15c45b888d063e) (w 0x1d3627a84870c2a 0x8b4180c30106a1 0xd46057816f02d2 0x183c0f0836d0c91)) (q (w 0x16342a2436d8426 0x19ec1d483510132 0x193c158861501e2 0xf441a8c4870ca6) (w 0x1fa40be8171103a 0xffc21d84430a1e 0x15c1e883cb07f6 0x61424386150a4a)))))) (q (q (q (q (q (w 0x19ee0c287e88c1f 0x287430786a7107d 0x183e31f855f014e 0x20fc40e845912e1) (w 0x29c2542c18d1092 0x29c618f847109ea 0x10ec1fd805706a1 0x2a14538881d0886)) (q (w 0xf2c1fd83ff0a1e 0x185429280570d4e 0x193c329874d090e 0x18fc2af80a7143a) (w 0x2ad424543518c1e 0x1dfc38b83888d4f 0x2a1629a8a718efa 0x1fa2543c2710711))) (q (q (w 0x13d43be853508be 0xe1413b87e88efb 0x2534289864906aa 0x1c5c3e9861f0bfa) (w 0xd44424877d0efe 0x15841d5831f0c1e 0x194c3a6847109ea 0x29c31f8a1d0c9e)) (q (w 0x290425343518abe 0xd4441e42df85be 0x29ba1a8ca1d0ca6 0x293a307c7d90eae) (w 0x20e405384bf06a2 0x1d2c067848a86a3 0x183c2db84f50c2a 0x146c42640cf88e2)))) (q (q (q (w 0xfec1d580cf0c1f 0x33e02b84cb0796 0x1f243a586a70c35 0x17fc50d87570fb2) (w 0xeac23880cf136e 0xcfc55b40cf89ea 0x157c06788428d4f 0x33e31f8679014e)) (q (w 0xdb43a6c23106a5 0x13940eb8a19140e 0x194c2b0855f00ae 0x13960d982ca86db) (w 0x13144208b43019d 0x16434140cf814e 0x22b43e58a950fe6 0x21ec37288b10c9e))) (q (q (w 0x74c0ed835310ae 0x6dc1078213049a 0xdb4513468386ee 0x14942af85b70cc2) (w 0x1a0c1bb843f1232 0x10ec22188a71132 0xf2c1d5863f0c2a 0xd4402b86790996)) (q (w 0xdb606780a7098a 0xdb4456847d1395 0x2af441484fd02fa 0x18541d5854f0d06) (w 0x110c21d84270c7e 0x229c06780570796 0x132c26288990cf2 0x21f21b6c0a706a2))))) (q (q (q (q (w 0x122c23888bb1376 0x1f3c1ca87c30e9e 0x177c2ba86230a92 0x17cc16086490cc2) (w 0xc341bb8615052e 0x24642cf82ca8583 0x210c528884c88fb 0x2c1d489f70c9e)) (q (w 0x9540ed82c108fa 0x157c1d581b7049a 0x2bb41b684f5098a 0xfec21f843b019e) (w 0x246433c84cb0796 0x149430a8351014e 0x33e31f80570ac2 0x2b44160c0c90909))) (q (q (w 0x85418182fd0bf6 0x157c1518a190462 0xffc57680cf144e 0xd4448c84cb0796) (w 0x157c02b8679098a 0x29e31f8615014e 0xae2067cb0b0a8d 0x1a6c16e4351928a)) (q (w 0x162c0da436d870e 0x11f620e8546887f 0x16344fb8ac90a8d 0x18fe54883e28abf) (w 0x211233cc9ff03ed 0x1a0e4268651014e 0xe223a7cabf0711 0x19a23abc32502ea)))) (q (q (q (w 0x2a8430f46698a02 0x3a428089170efb 0x2c6c0a047cb8656 0x21f6037857103ee) (w 0xefe1e283bf0999 0x26de2b8806f03ed 0x129c4e5c5e70aa9 0x281e06f882293ff)) (q (w 0x287606f8501122d 0x14043bec77d0919 0x18d2527c5ff144f 0x14042464a998b22) (w 0x2ade4ba85d0956b 0xa4a561c7c30fb9 0x2b3612783730422 0x852567c5410acd))) (q (q (w 0x4b21b4c36906d6 0xf9a56ac00b0012 0x29e45334ae1943e 0x49c0074a798546) (w 0x238c499848c95e7 0x1bc03487f09617 0x2c7e3bf8790962b 0xcde19b83450429)) (q (w 0x1e2209ccb410271 0x1f1c38f434592ce 0x156c4a184a68e3f 0x1cd658f873492cf) (w 0xbaa58fc0df149d 0x16ca59cc05500ae 0x16744bc4b418882 0x179c2ac4b498b36))))))) (q (q (q (q (q (q (w 0x2d362a085649697 0x25e25a8c7c30f59 0x15e41b083630a3e 0x18dc31a842b0812) (w 0x1ea43ee85d10b9a 0x1e243c687d90f86 0x16442ff81bf0ab6 0x2d663d485d08f13)) (q (w 0xec448b8933094d 0x1e442ac493388e2 0x1d7e3af85e90efe 0xb7a5adc5e10aa9) (w 0x1f5a3afc4a70ebe 0x2b0c3c6494f929e 0x1f5e49887d69587 0x78a3c7c7b10f1d))) (q (q (w 0xb9c174824d0246 0x6dc08582ea9263 0xb2417e874c96bb 0x2d44398474d8596) (w 0x11741f385d30e63 0xeac2b34b5180da 0x2d2c2534b5f836e 0x9c01482ce9697)) (q (w 0x22ac23888b496c7 0x22dc1d888a096cb 0x406127810096cf 0x122a5b4c04b0acd) (w 0x17dc1634a6994d2 0x2db61ca83e696d7 0xb2a5b7c45d07cd 0x19d40034b718bee)))) (q (q (q (w 0x2dce3c585568ceb 0xdca5bac3b10ab5 0xdbc4c8437385fa 0x2646109835286df) (w 0xbaa5bbc25905cd 0x2de615188dd04aa 0xdca5bdc9650c75 0xb2a1b9c8dd16f2)) (q (w 0xd541764b17962e 0x16442e64b7d836e 0x9cc13887fa96ff 0x1c6638d87189703) (w 0xa4a5c1c36f11b9 0xdcc1644b858456 0x9d440b43738546 0xec44b34b878fca))) (q (q (w 0x11c45274b898b22 0x240844b8b81be 0x14c1734b8d801a 0x156c561863a80a7) (w 0x1e325c7c3b10b22 0x11743f2478d8f86 0x2e4e0748ab49723 0x2c2a5cac5410ac5)) (q (w 0x17fc31b4b0b88e2 0x228c1928826972f 0xfe450b87209733 0x2676027899c942f) (w 0x10ca065c3070195 0x9d45a843078a42 0x2d462b58b8e8867 0x1e225c4c56b1711))))) (q (q (q (q (w 0x19c400347898ada 0x199e33380068ce3 0x8a003c66f000d 0x1a1402240238cfa) (w 0x2fe34980be808b 0x832337c6db0419 0x1b84106467d8dba 0xbee38182fa841b)) (q (w 0xfe2342c73907f1 0x1cfc1fc46938e76 0x1b763a083f88db7 0x10e21fcc74307f1) (w 0x1d8c26e44398e8a 0x1c0e3b384dc8dc3 0x14fa26ec76509b9 0x1e1c29f47398f06))) (q (q (w 0x14fe3c2853e8e77 0x17b239fc7b90bd9 0x1efc2f647418f76 0x17b63de85ec8e87) (w 0x10e205fc7d9017d 0x1f3417d44398fb2 0x1b863e686e085f7 0x8a39fc7cd0e7d)) (q (w 0x1f0c3a040238f62 0x1aae3bf86aa8e83 0x1ae2381c77f0e05 0x1f1433746b98e36) (w 0x1a163e286848cdf 0x19f2333c7c70ccd 0x1f1c349467d8f8e 0x1a5e3e086968d27)))) (q (q (q (w 0x1b22361c7c10d85 0x1f0439046c98f82 0x1c863e087268e37 0x1ce2393c7c10f29) (w 0x1e8c00347398f82 0x8363d1820c800f 0x1a2a36dc7a30db5 0x1dcc346468b8ee6)) (q (w 0x1ad63b986b48d1b 0x1c8a35ec7730d79 0x1dcc39447238ee6 0x19c63b986708e53) (w 0x1b3236ec7730db9 0x1c3434746cd8e1a 0x1afe38686be8d1f 0x10ca386cad105d9))) (q (q (w 0x1d4c5c944338ae2 0x27c23a2c0e90a02 0xae40cd829d0536 0x75c2b34753857e) (w 0x1d9638082d88ec7 0x16141a947678fc6 0xb3c1658547054a 0xb2a3b9c1ab16e2)) (q (w 0xba23bfc1ab054e 0xecc554478386de 0x1e1625284a908f2 0x1e1e15181a90595) (w 0x238a3cac1d5001d 0x60c53a47a39226 0x1ee601882c68f63 0x1eee23a847313dd)))))) (q (q (q (q (q (w 0x12423dec45907cd 0x1efe0a086278c4e 0xf9a3e0c4f701be 0x267c15c43d987b2) (w 0x2ac23e1c981128e 0xa0410a47c58fde 0x43455442818512 0x1f1e1aa83928513)) (q (w 0xfe23e6c5171331 0x5023ecc44f08aa 0xcc08447ef81b6 0x4fc16a81f69333) (w 0x174431985329563 0x2b4613983888c67 0x2ac25c7c037001d 0x18ca558c6d90d5a))) (q (q (w 0x1a7a319c7810f6a 0x2e6e08f869f800e 0x1e6e36e879b0afd 0x14c25cec51d07f1) (w 0x13ac28b87cd127a 0x2e8615082d8973f 0x13ac2454ba3821a 0x2e9e28b8530974b)) (q (w 0x239c2464ba989d6 0x1ddc3ba89471236 0x17ac16c4bab8a62 0x2ebe1298b84975b) (w 0xcc4383c20d0e0d 0x1a6600386988663 0x2725d3c4ef174d 0x6fc2ac4bb1883e)))) (q (q (q (w 0x2ed606986709767 0xb6a5dbc0970165 0x15d42e54bb9837a 0x2ef622a85349777) (w 0x4fa144c1110511 0x6443f44bbf80de 0x2f0e094800e9783 0xcb25e2c4f50a69)) (q (w 0x1c2a382c66f0e0a 0xd961798365041a 0x2bca5e3c6030c3d 0x90c31b4af38252) (w 0x19bc3734bc98482 0x2f2e34287468dcf 0xa8c1644bcd88c6 0x2f4612c8348979f))) (q (q (w 0x2f1a5e9c21b0c45 0x1a640774bd58626 0x1a66020855881df 0x2f5e03180e30281) (w 0x2f661a183411065 0x1a625edc343179d 0x112c5194699807e 0x2f7e1a18a6697bb)) (q (w 0x1db406b80d30a0d 0x2f8651986db1552 0x158a5f1c6070c71 0x1bc1f24be58782) (w 0x14cc216863497cf 0xd641c1442d8a3a 0x2fae22583e497d3 0x1e7a5f6c0b701dd))))) (q (q (q (q (w 0x2f4246479f80ba 0x87c5e940bd81ae 0x50458d81f897a7 0x2fc6303863697df) (w 0x4fa5f9c32313e1 0xc4c5f44bf591b2 0x98413486e297d3 0x16a40ed856497ef)) (q (w 0x14cc4f183e697f3 0xd9e385836693c7 0x1c2e1c389cd03ed 0xe0a5fdc5ef0c91) (w 0x279429a4bfd8e32 0x7060e0855893cb 0x2ffe33687130705 0x18ea600cabb0281))) (q (q (w 0x2dec1c34c039236 0x246c59082d896f7 0x4145e74b2191ee 0x246c31c4c058682) (w 0x30261b186e2980f 0xf8a605c78b0ab1 0x17fc5054c0d872a 0x30463808792981f)) (q (w 0xc944e34c1385ae 0x145c36e49c789fa 0x145c5194c158a3a 0x251c2474c178a3a) (w 0x2e962398ba49833 0x18ea601cc030ee9 0x254c2984c1b8fc6 0x2c6e58d813e92a7)))) (q (q (q (w 0x13d42984c1d83ee 0x115e22b8534983f 0x504610c8d90a65 0x30961a082ce9847) (w 0x309e38788f705b1 0xc8c2bc8ad70711 0x2c861ae8b2095af 0x159c2b1825903c1)) (q (w 0x2cae3368b2a9853 0xd74590870f070d 0x1c2e0df870a9857 0x14c4616c9490919) (w 0x1ee63dc82c8985f 0xe1a618c91b0c6d 0x211a4d0c5ff1342 0x24f431a4c338b22))) (q (q (w 0x17fc31a4c358a62 0x41455e82c8986f 0x30ee21e85b29873 0xef261ec72b0779) (w 0xef61f383df00be 0x30fe1ad81c505ad 0x960588025015d 0x1592620c1cf05cd)) (q (w 0x18c4621c5630d06 0x311e18f861c988b 0x2b62624c4590a59 0x116c2994ad98cde) (w 0x5f45934c4b8302 0x313608582ec964f 0x247a627c0fb0591 0xdd2628c5910bfe)))))))) (q (q (q (q (q (q (q (w 0x18ea1b8c3710426 0x15d42a643758fc2 0x2da60248b6898a7 0x129262ac5e30949) (w 0x253262bc5311296 0x178c5054c598762 0x1ddc4a38b930656 0x78a62dc4f50a62)) (q (w 0x317602b82590ac2 0x1552049c68f0125 0x18ea347c593075e 0x2bec29a4c5f8b22) (w 0x2dc42a44c618ba2 0x2986530862298c7 0x10c42cc860712f1 0x246c251863b0c72))) (q (q (w 0x6bc2a34c6591e2 0x150c24d4c678b0a 0xb242f985f90c5e 0x31a60be89708a87) (w 0x31ae2b180a70ac9 0x23442c88a3f06e9 0x31b62a0854686eb 0x15d4637c5410a89)) (q (w 0x188c639c39518e3 0x2dda63ac8fd15ee 0x41c2724b7784b6 0x31e60ef8ace98ef) (w 0x14e151805311b9 0x31aa517ca2f0a61 0x165c31a4c7b8a82 0x43c089867498fb)))) (q (q (q (w 0x28cc1fc878518ff 0xeb418384389903 0xc1e48d88f10b2e 0x12a421cc9430aa9) (w 0x32164a185589907 0x13924bac9750b95 0xcfc5164c878206 0x23c44cb89fe945b)) (q (w 0x322639683e493ff 0x315a645c3470ddd 0x13b428a8c8d88ee 0x29d447f8622991f) (w 0xe2247fc4f90aee 0x32461918bd397a6 0x324e26884d50919 0x17ea64ac115094d))) (q (q (w 0xa6415c4c978a82 0x1f060bb87c09933 0x14d2313c6270275 0x60c09d4c9b82ee) (w 0x37c27b8490993b 0x146c1ae8912993f 0xe0454b86369943 0x328e2c78c7a952f)) (q (w 0xae2593c51b164d 0x6ac1674ca5930a 0x32a607482b8994f 0x1d82655c2350369) (w 0x1bd415c47658eca 0x129c487813a995b 0x32c64a48c9e995f 0x32ce3888947193d))))) (q (q (q (q (w 0xe0a65ac7c30eb1 0x32e618f8cb7984e 0x17b24b1c5ff12c5 0xc7c4774cbb947e) (w 0x32fe035813e997b 0x258a372c1bf0dc9 0x60454d4cc18a36 0x331611c858c9987)) (q (w 0x123a663c5410a91 0xc8c5444cc9994a 0xa641ae82d89513 0x1742666c1151997) (w 0x1742667c27708ba 0x1ebc2e74cd184e6 0x306e3808c1a99a7 0xea43168033059d))) (q (q (w 0x12e42a48547144a 0x24fc31d4cd58356 0x336624c82ca99af 0x151266dc17d0705) (w 0x33762fa85491956 0x2dea66fc1d70405 0xbaa670c2730b22 0x3cc1654ce383ae)) (q (w 0x8cc0da4ce58356 0x33a60d58a1899cf 0xe0a675c4990a91 0x3944844ced863e) (w 0x33c648a82da99df 0xb6c1ab80b713e1 0x27aa679c2d7187e 0x17fc4e289bb0a52)))) (q (q (q (w 0x94c2d949bb86ba 0x6ac15282c6938b 0xa0e13d828299eb 0x33de20984d107f1) (w 0x33e61b0836312f1 0x240e27a85ff1205 0x8c62a282311591 0x722564c34b1049)) (q (w 0x33ee2aa8559048e 0x223267ec5410ec5 0xf4425e892908e2 0xa8c08282ca99ff) (w 0x13d42ff8c349a03 0x1a3e2b5868e9a07 0x19d2682c1831005 0x2bda683c0d901d6))) (q (q (w 0x245416c4d0989ea 0x342e47888f7022a 0x26d2686c7010ea9 0x187a4dac5ff0656) (w 0x162c2a54d0f8652 0x4645dc819e9a23 0x1b8c0fd86710d86 0x345611286229a27)) (q (w 0x16c612e84470b61 0x26041948d15056d 0x10a41dd4d1591fa 0xd7428d89a29a2f) (w 0x13f41928a0a9a33 0x3476139887c9a37 0x27925ffcbff0275 0xdac6204d1f88b2)))))) (q (q (q (q (q (w 0x348601382069883 0x59605881650159 0x25ea691c3b10ab1 0x3fc3c3497b8252) (w 0x6a401382029a4b 0x2d360ed8b4c9a4f 0xb2a4adc95b0949 0x2a042524d298bf2)) (q (w 0x34ae0d78b309503 0x18da696c1710a69 0x2a8a697c35d13d2 0x146c31a4d3181a2) (w 0x13f429a4d338bfe 0x245e27a89169a6b 0x33d269bc45b0a69 0x11041e54d39866a))) (q (q (w 0x1b3a69ec5651a77 0x16946224d3f9422 0x2ef62798bbc9a83 0x141a6a1c6050e7d) (w 0x178c50d4507880e 0x1f126a2c42d0852 0x108c6624d4789ea 0x271e0be89c6998b)) (q (w 0x2b5a6a4c32b0e89 0x14841834ad784de 0x33961538ce4860f 0x3a183c44d060d) (w 0x13cc1fc4d4b80f6 0x36c5da4d4d89d6 0x2c544f6880c81b7 0x7ec5a4873893db)))) (q (q (q (w 0x18d4113824b05e6 0x1b843f0861b11c2 0x1d6451f88fd0e7e 0xa8408b80b911c6) (w 0xbcc0fd40b988e2 0x238431a82270496 0x28fc47e87e10c36 0xecc08c84a70eb2)) (q (w 0x1a5e34a86970cca 0x238411382f31811 0x28fc47e87e10c36 0x89c0fd46e18eb2) (w 0xd8c3db87c90c36 0x1c0a58ac2d305e6 0xacc1fc80ed02b6 0x18e43ed87e10e7e))) (q (q (w 0xeb41d8873b162a 0x19c433a86e10946 0x1a5c08c81151552 0x13740ad814c8567) (w 0x1e5c2be85970dba 0x89c17983630cde 0x1ad430d88e10c6a 0x276c37088fd0fc2)) (q (w 0xacc4718759147e 0xe5c1cc84710172 0x19d439d87b68173 0xecc1d8811705a6) (w 0x246c25184a511c2 0x2e4246414d91e2 0x5343e4874b0c3e 0x1cea05cc4710732))))) (q (q (q (q (w 0xd8c11385ed086e 0x187c1d882d305e6 0x128c25288e10c36 0x2654478891b0fa6) (w 0x11c405c848b0e96 0x5364c282be8173 0x56e47b88f119e1 0xec423c810f094d)) (q (w 0x4ec48788e28567 0x137607f89a685a7 0x17ac30f8aa11569 0x93458045ed8bca) (w 0x6ac67a8203040e 0xbcc17a82d68d2f 0xe461c885568dc3 0x4f2381c3b10aa9))) (q (q (w 0xec0e4490f822a 0x2c5608784a49603 0x2ed603c81d50405 0x148a604c3b713dd) (w 0x129a291c6930ee2 0x13c424547718762 0x353e33a866307f2 0x354608b82a105b5)) (q (w 0x251c27f8adb0915 0x7c5f94d5391fa 0x251c246848b0c3e 0x91c2d14bf391fa) (w 0x199434a80ec9aab 0x1a5610c81a081db 0x2b120d0c6c10341 0x183c4214d5796e2)))) (q (q (q (w 0x18f631e85fa9ab3 0x356e3f4817b1039 0x26ee14c831f1375 0x13d4296894b11c5) (w 0x45c08c80ec9297 0x91c2e840ed822a 0x178c63e4d5d847e 0x174410f879a98fb)) (q (w 0x24fc54c4d5f8b96 0xa6461383809ac3 0xfc08e4c2786ba 0x18ea08ec2d905ae) (w 0x147c31a4ab7956e 0x1cac1dd4d638c0a 0x147c29089789acb 0x23b614d88ec9acf))) (q (q (w 0x14c26b4c5f50935 0x20426b5c533080e 0x1fe26b6c4b9098a 0x22b26b7c8150106) (w 0x22b26b8c8af0caa 0x72a6b9c817098a 0x1db26bac6710d96 0xada283c5070db6)) (q (w 0x9b44bc4d7792ae 0x241c175426d979a 0x35ee0728a729af3 0x20546bec4cb113d) (w 0x15040eb85649aff 0x16d62da85de9b03 0x1a1a2efcbfd0fc5 0x7225fec0730cca))))))) (q (q (q (q (q (q (w 0x18ea6c1c1fb0d92 0x116455b4d858a42 0x362622c85d09b0f 0x30ba5d5c51b1755) (w 0xb4a6c5c51509d6 0xd5c5fb4d8d822a 0xf7a6c7c3830712 0x2b1a6c8c44b075a)) (q (w 0x155a563c2c716c6 0x1c044cb82db0bd2 0x81401481fe96c7 0x205c5c8880c9b27) (w 0x365606e88289723 0x17943344d9781ca 0x8dc0b747cb8f96 0x1da428142398472))) (q (q (w 0x744d546858d0a 0x15324d5c2b70572 0x341c39d4d998362 0xd9a6cdc3b10766) (w 0xf242b34367841a 0x14545194d9d83b2 0x73c5264d9f8a32 0x368617682e9149b)) (q (w 0x29361768a4d0f05 0x32a26d1c0ff09c9 0xe5c4f74ca9863a 0xa6408a82d89b4b) (w 0x12e02583ca9b4f 0x36a651987210775 0x2e62ff851b0171 0x242a6d5c1bf1455)))) (q (q (q (w 0x39409e4dad8bfe 0x15341ca84909b5f 0x36ce356813c9b63 0x1c0a6dac57912f1) (w 0xec41ef4db78bd2 0x291401082be9b73 0x36f608a815a9b77 0x2db26dfc1150951)) (q (w 0x19d46b24b6d80de 0xbbc1d58b3a9acb 0x370601983a89677 0x370e16d85eb1929) (w 0x1292376c6ed0a8d 0x7c0764dc5822e 0x4546154dc78916 0x12a2615c51b0306))) (q (q (w 0xf2a6e4c51b1942 0xb1a6e5c4bb098e 0xc6c21b4dcd854e 0x239c4684dcf861e) (w 0x374638788f11236 0x296a4abc9570701 0x2aa460b4dd389ea 0xc4c19189789bab)) (q (w 0xee408c8b4a9baf 0x37660c183869697 0x186a6edc6c303f5 0x7e26eec60109e2) (w 0x36408d4ddf80de 0x31361aa8c4c9bc3 0xe226f1c59512f1 0x26b46d342b5856a))))) (q (q (q (q (w 0x17844cb8702935b 0x15ac2998d610eea 0x358628d859108b2 0x328448a87670c75) (w 0x379628d811506ba 0xae416c80b71355 0x2a240e382991b56 0x1c042ff831f14a6)) (q (w 0x1f6c47e87e30dea 0x294a05bc35d1b5a 0x23c43b84a89836e 0x19c43654dab8e1e) (w 0x154c4f54de799f6 0x146c6508dc9122a 0x27ae08a835d1bca 0x1c0a6e4c195057d))) (q (q (w 0x276c3c688d10bce 0x37a628d8d330fba 0x11646f5c51b0a59 0x37be07287c29bdb) (w 0xe224a9c9530711 0x24543b34df19802 0x4544b187679226 0x277c54c4df386ba)) (q (w 0x179c3c687029beb 0x164454c8df50fba 0x27340fc4df78762 0x124c53a49cd8712) (w 0x36b44b283809bf3 0x37f602883cc9bf7 0x4ea6dfc51b1b7d 0xa6c15b4dff821a)))) (q (q (q (w 0x14742cd86349c03 0x38163388bf69c07 0x4ea232cbcb08c9 0x2f45cd4bcb8512) (w 0x382603783e69c0f 0x2aa2705c4370fb1 0x1f62706c1fb037a 0x383e298853309da)) (q (w 0x384630183170c39 0x33e2709c5ff1531 0x9bc1c04e158af2 0x1f642994e178646) (w 0x174410f85ca9c33 0x33b60c18cec9c37 0x14d259ac4fd1669 0xec6e14e1d89e6))) (q (q (w 0x1b1a6e1c115007a 0x101c2e94e1f8cfa 0x10ac21783de9c43 0x387e70f81ca9c47) (w 0x38961af83590dc5 0x348a713c4711aa5 0xfac2a64d23836e 0x38a61ad8d1287d7)) (q (w 0x2a64715c5e10aad 0x13e422b4e2d8b22 0x38be08c8aa888af 0xada5a5c1c71695) (w 0x1bd41c08a2b03d2 0x4720f4c7190e02 0xac1d4411d8d3e 0x38c61cc84908d3f)))))) (q (q (q (q (q (w 0x2aa2719c2270ba5 0x44c09e4e3581d6 0x10c0fb4e3780ba 0x17421ddc3bb007a) (w 0x122a71cc4350856 0xee42534e3b8cc6 0x141271ecc7f0cea 0x2b22282c6db0eda)) (q (w 0x8fc0e6476d8686 0x7d2564c1f503f2 0xd7431b4e3f8086 0x390e28f83f89c83) (w 0x1a560fa869503ed 0x391600c83d70cc5 0x10bc00c83d71489 0x238c64984a7027a))) (q (q (w 0x11c4246848f081a 0xcbe383832e87af 0xfe2383c0e51071 0x147c29085ff1c4e) (w 0x392607d898e9c8f 0x392e1cc83ad13dd 0x2df67168b7d18bd 0xba2726c1df0acd)) (q (w 0x740fc4e4f86d2 0xa8c1754e51802a 0x10a421885ca9ca7 0x65c18d82be9cab) (w 0x37860758de09caf 0x10c472cc60507f1 0x7e2218c63b0c72 0x18143db4e5b843e)))) (q (q (q (w 0x11c41cb8e4b1b36 0xd845f1460581b2 0xa640cb890497c7 0x39762d28b949b37) (w 0x397e135826303f5 0x28ca730c4130afd 0x3802731c4ff09e2 0x10343314e01862e)) (q (w 0x186a732c48d091e 0x341c6a64e678bca 0xe5c1d98e4a9cd3 0x38fe01e8e3e9c97) (w 0x129c01f803903e9 0x104c7104e3f9c7e 0xb46734e218a0a 0x38e42688e20805b))) (q (q (w 0x15042d2856499cf 0xecc03083e29c43 0x2e8608b8ba09c73 0x1eda735c5890369) (w 0x5ec29a4e6d853e 0x39b63018e6c82f7 0x21fc4168341179d 0x39c61ad86e29cdf)) (q (w 0x151a383c7071005 0x26aa739c1a70b0a 0x1ebc2e64e759a2a 0x219407288089cef) (w 0x33ee34c8cfa90cb 0x318a73cc31f0c45 0x179415b4c638356 0x39f604187f09cf7))))) (q (q (q (q (w 0xadc4d582190701 0xc3c18d86e29cff 0x3a0e192881e9d03 0x3a1640980e510dd) (w 0x129a73dce7b0c3d 0x3944384e878766 0x3a44034e89902e 0x3a1a403ca9d1002)) (q (w 0x6343f44e878232 0x6ac5334e8b903a 0x3a3e0d58cc69d1b 0x134427a84ff0a45) (w 0x16e02d813e9d23 0x3a4e13f82870429 0x293274ac34b194d 0x847324a4d86de))) (q (q (w 0x2a6e0c28a9a9d2f 0x2002503ca071011 0x3a5c15d4e99946e 0x11c0fe4e9b891e) (w 0x3a7e67e88469d3b 0x28aa750c2ab19c5 0x35562d18d5506b6 0x20d274bce97057d)) (q (w 0x263c41a4ea389ee 0x1742752c0d101be 0xa8c6714ea78b2a 0x338c2fb87629d53) (w 0x3ab612281ca9d57 0xfe2757cd511742 0x2ea46b58c7f0852 0x146c09880e30a66)))) (q (q (q (w 0x151c1868a048853 0x3ac67498204940b 0x6ac69c8283040d 0x3ad612381ca9d67) (w 0x19d26d2c3991b49 0x281275bc0d701c6 0x200a502c2cf16e2 0xd247464eb9822a)) (q (w 0x1c0c2f0890a9d77 0x7660ec82029d7b 0x281a6a1c73b1a85 0x2d046c04a079d2a) (w 0xeac74f4e9599fa 0x3ac274fc4a70ee2 0x3aac67183ed0552 0x89415b4eb183ae))) (q (q (w 0x18dc2de8380844b 0xc7c30e8a5f1c4a 0x2f241c04ebf8bfe 0x3ac5548e629d83) (w 0x3b0e247848b01b2 0x722762c079001d 0x8840cf41c9848a 0x3b2620383de9d8f)) (w 0x3ad65158eb50c75 0xe646d286751a85 0x1a87 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(17,128450877253388956818538501),(18,7674638256168252850309),(22,98967322140813),(34,125730867955240634914242567),(37,963883583378350217),(41,104465887043719),(45,10330320810210796642311),(73,15089778950056423038980),(83,127006949040225),(91,38388006967746290789048373),(92,314474552489432276285918879799),(94,12544200348019135275027),(95,124824616366432827151122451),(101,100067639189659),(103,8707881132868618485957),(109,1823973793681547270),(118,26296165952668867930267652),(119,25389360799403214108672004),(120,86321931657350),(124,116556688949312),(126,689132662241525788),(128,105015844151461),(141,1992356458997280194564),(142,6287759921559154487898967522721796),(156,227806659927586938473215590408),(166,1535760461839237140),(170,66497856896835771314626700),(173,15237433991081509568534),(178,62870636581021727692275848),(189,12986944727638283100177),(208,1747425245675167748),(224,108202698242201285109817351),(228,10846969271807239315462),(236,1040424433662099591),(244,1072075721353374567144484126761),(253,217707194990636),(262,220455974060076),(274,11363685274753373192237),(280,8707881120222623891621),(284,8744747577974843482260),(310,18611017558423014092934938014148599854),(320,106115355779217),(321,106115355779241),(324,1787959290313760772),(328,9371909852130196578344),(345,12618036865012607426579),(346,96716463884617087231197205),(352,981902380739747991),(361,28412966877236173258014740),(367,215426352397781691466688806934),(368,1126024165952250003),(380,155039394127890),(381,126035017979635242799349786),(384,9298023808193998979227),(387,15237582624165011775561),(388,124258908332187),(407,37479061866046405432672284),(408,37478951172067865758367772),(411,106115557081245),(414,139100905914525),(418,3121511),(420,139100905971886),(422,139103053660317),(424,1400652473018236948),(434,4648867771589669011500),(435,4648863265240792809516),(436,106115691372716),(438,19647332212727234408218646),(439,140200551833772),(440,139650863194294),(441,9371810781190369230996),(442,314470925933343368481962795070),(456,886458763938104537795170590758),(477,6612798422729536300421297610293289),(478,54504960150234700186573878032471719961),(479,8523404684932469547160),(491,846853755896435892686703214612),(492,257520848017045989605989679112),(493,12618144956902162473030),(501,1062960026334036105),(508,224306412503116),(532,7139722646575027717787842446024725),(534,115465402853049207104331808),(536,123324527485173324740878398),(537,4169450589554852831249),(539,224854020571180),(540,12654961887705280823366),(543,8744680027829260558468),(555,12987070831176427241489),(562,33853465129440271045066768),(574,124258572869796),(585,1589788262325714952),(621,1878030185027371028),(622,824258247880007829),(624,1387176309222187028),(626,99517748904069),(642,37480242601799905253621788),(643,307037240588872628475169177628),(648,38388006873149807557795872),(657,4649011904371877331020),(671,27112816739),(673,76472675617387814373859476),(687,76171182090802696644034728),(719,99516876472454),(728,131957436235919),(730,628946386445504106124769886382),(749,1878051627853299732),(751,1724914395572043808),(758,37782326446705681365180436),(760,15790975927630359339028),(770,562167573412603534570866997347470645829638),(775,139644487065687),(787,27808430103891370167156756),(793,8762315419703491873508791253598240),(798,1148549311787319474),(799,10957834394281592782856),(817,2804229396311381688324),(818,213856219611140),(819,216055242866692),(820,562996686222671901),(821,1445708812874547232),(822,3449113),(823,213858904293420),(824,222652312633348),(825,279803768798001336046537932822),(826,224851335888900),(827,864776896871931929),(828,13614165527149926465544),(829,79171347292193),(830,216057927548972),(831,1544788004810915872),(832,11843318661460032880688),(833,127006949040254),(834,29017651170518961356374044),(837,3318025),(838,3318029),(839,13208377720165357969481),(841,216060075294796),(842,732948758678933967724783665156),(843,846776247090552968),(844,13208337187768711176199),(845,2629943),(846,3252503),(847,954875284611965065),(848,3318039),(851,106115557138606),(853,3514649),(854,3547417),(855,3219739),(858,3318043),(859,3514653),(860,3547421),(862,3318049),(863,3350817),(865,3252517),(868,3252519),(870,3350823),(873,11363577184513824161817),(874,3481897),(876,3547433),(877,220458121805900),(878,222657145061452),(879,8523296573793340145704),(880,1396149423549374502),(881,222105241501740),(882,314467903397401868480129982505),(883,167679415926828),(886,1062973768954380456),(887,103366375415981),(890,3547445),(891,2548009),(893,1747420847360221188),(896,3547447),(897,108202919607636519910301769),(898,19345063877848428137775132),(899,98966247743509),(901,2109625634075198725154377962881032),(902,1040435979809554582),(908,3547457),(909,3252549),(911,3219781),(912,3252551),(913,3318085),(915,3252585),(916,3318087),(920,3023177),(921,3481929),(922,2941257),(924,26643054691),(925,27381252195),(926,2072702),(927,1878068121400131634),(928,1896082519909613618),(929,1945622115810689074),(930,4612068869479718101021),(934,76169411045732989051043988),(935,19647258394216945212899348),(937,762589200042650530363560067078),(939,11806479192864883712025),(941,314474552673922235021151223861),(943,2109625640725028670359478737354774),(945,1040455772025577641),(946,1544768760739938326),(947,115759333124481663594061846),(950,1139514621720789020),(952,12618036865013211799574),(953,76171218831155811610493076),(958,37783433282889047305846804),(959,99517144924307),(961,1148518522240204950),(962,119998505593084561550655492),(963,824258248953725061),(964,2576175538829538314154138227048489),(966,3449191),(967,3481959),(970,824251651749724292),(973,4575283472122610548780),(975,10330424401798990340103),(977,38386863152510234679238678),(983,3481969),(984,106389641527147772022104089),(987,1860053722890649650),(988,103366241173637),(989,3136320334185749331972),(990,99136086640987943144554504),(991,27808430103891370167140360),(992,3579051193653321211912),(993,15384967400829514850324),(994,4612100396326377136148),(995,869298093987987519),(997,562997787881807901),(998,1720444883154198590),(1003,3137877),(1004,1837530776884428881),(1015,10330320812410021150725),(1027,810733705034899477),(1040,99135754459968184181399577),(1074,6715425574331791884309),(1081,1135039063399170237),(1086,279796513545776008663348224020),(1128,12618036868861838114889),(1129,12618036870511105556559),(1130,1535745066797285396),(1131,8117414153834476961820),(1132,2892057),(1133,29319919527889374464344072),(1134,104465887043734),(1135,846776247090651269),(1136,1720444885033271358),(1137,1540282755446382614),(1138,114860497212369227316109380),(1139,1720444882952806462),(1140,1265563178176659478),(1141,28412966809682178847457288),(1142,11363577188362718978073),(1143,11363577188362450542617),(1144,3383639),(1145,1481735960290443286),(1146,255044061059611549399232200712),(1147,3383607),(1148,1720444882952634419),(1149,25691961310803128658108438),(1150,3416445),(1151,37783101264009320020279328),(1152,37783433354953239219109968),(1153,38388006945224996063715360),(1154,51510160846302822969162764022959882244),(1155,130857387319462),(1156,10330568524683647590420),(1157,14093884496544566927422),(1158,66498963579883003948712076),(1159,10330568524683177787400),(1160,1265563178176757782),(1161,12655038443398636167190),(1162,1540282755446104086),(1163,12544348973408069525524),(1164,99516071190662),(1165,3383679),(1166,3137917),(1167,309521886228302930912586989648),(1168,11363464594523139842073),(1169,11363568183911840456729),(1170,8322285632),(1171,98961684234292),(1172,105558754000960),(1173,5637734424),(1174,10268442696),(1175,6443040792),(1176,69520245214845787398537369),(1177,31133234447846165530722324),(1178,3121473),(1179,8456732736),(1180,33854018585810625662386222),(1181,29319919505397767626555414),(1182,3137889),(1183,1724931989905735712),(1184,3121461),(1185,2941271),(1186,2548021),(1187,3416405),(1188,2892117),(1189,37782510954693660796125206),(1190,29319919527919614859722784),(1191,3137845),(1192,3514721),(1193,29319919527907518755242016),(1194,1445708813008764960),(1195,1391648023146627120),(1196,3449173),(1197,115465033918161135642271766),(1198,1873550777474744352),(1199,2072640),(1200,1927609368179343420),(1201,14093884498192558989367),(1202,3137857),(1203,272378244514514778272773226518),(1204,1445689568937787430),(1205,38385793097219529056239648),(1206,837769048171552933),(1207,86321931657268),(1208,29319661241973535297241117),(1209,11363577185613537116185),(1210,14130714927699797540944),(1211,1855536379099480096),(1212,3320765255823988736044),(1213,968374537145360519),(1214,103366241001619),(1215,117110136283270),(1216,3416373),(1217,1265544484197122068),(1218,2793781),(1219,25692699239112873404039188),(1220,25692699239113973116993556),(1221,10268360776),(1222,1535780805421957152),(1223,1139511323186667668),(1224,9298023808193663434908),(1225,29319845709414273399390228),(1226,3514709),(1227,3383655),(1228,7822306782151550607506),(1229,9335052421375286984858),(1230,13825794191),(1231,1531270607113969684),(1232,314474553079777614144353992736),(1233,115465033918152339079282710),(1234,703187724824897537175839735820),(1235,100615582834820),(1236,1481701871268839432),(1237,762589200042668544762002423814),(1238,215421214167891416914290016281),(1239,1715904446934171668),(1240,37783433305389451108917273),(1241,119861063303365),(1242,14020097521897922011165),(1243,89464679944432381115809817),(1244,13023973326523772584006),(1245,38388006895667805359087654),(1246,8855455092055700259016),(1247,11437553318590417354790),(1248,1855518784765788192),(1249,869298093920936096),(1250,1144046262788145329),(1251,4612235510912603635741),(1252,2531625),(1253,13208364209916567248966),(1254,257511175429753319072771342344),(1255,1135039063399112876),(1256,1017933926738911410),(1257,1400688211777126460),(1258,1387154318989631508),(1259,1144052860663316655),(1260,2576143351784017104486727181410367),(1261,3449175),(1262,3137879),(1263,1724930340168548422),(1264,3449161),(1265,257520848090832965900827885576),(1266,257520848017045989606123896840),(1267,257520848090832965900962103304),(1268,3137847),(1269,314473646016451012195346997273),(1270,900803498021822473),(1271,3320765255821304053764),(1272,2140029502323630850052),(1273,1747442840008957956),(1274,3320792278522472734724),(1275,1135039062660972740),(1276,9298240007366002417800),(1277,1139534964834345129),(1278,3449129),(1279,124825649627337670324174870),(1280,19647332235247982129479712),(1281,76471236595698683505442950),(1282,14020340737721699901562),(1283,5131900294608301517366114765946901),(1284,1878069772278267964),(1285,37783433305411993916112928),(1286,37783433305410893599178784),(1287,1253462),(1288,1860016886029533206),(1289,9298240001319292731525),(1290,1387141674270367780),(1291,178676679950412),(1292,100617461989524),(1293,12618144956902162448454),(1294,12544348967910376710169),(1295,2793801),(1296,124256693624996),(1297,99517816225964),(1298,139103389196452),(1299,37783433251362199170162708),(1300,14351814601070975533060),(1301,1396149973036736550),(1302,106115020243117),(1303,38387896215219308503482400),(1304,1135031363059392648),(1305,217709342736460),(1306,1253460),(1307,99516339626118),(1308,1126024165750956215),(1309,1724931989905834064),(1310,3121495),(1311,3514711),(1312,2810167),(1313,26297272838392927807021076),(1314,3320765255824928448516),(1315,846776246285156484),(1316,15200680120022714261529),(1317,38386973855493775927328800),(1318,1148518521837527190),(1319,38388006841633956014825492),(1320,38388006895679902000398401),(1321,11437553318590417379366),(1322,15168208933),(1323,1139534965237235890),(1324,12544222866021097578525),(1325,4612100396326712680473),(1326,1711437685778513980),(1327,14020088513050473570349),(1328,37782916796576829731733536),(1329,1589806406750928928),(1330,29319919527907518889558048),(1331,103366375415972),(1332,37783433354950489835978820),(1333,37783433354950489835978772),(1334,1544788004811014224),(1335,1540282755446382662),(1336,1589806406616612896),(1337,19647332235247982129446932),(1338,12987016787981905764384),(1339,1265540635704983572),(1340,103366375415941),(1341,140204578291884),(1342,37783433354935644281241632),(1343,10330415389651463372805),(1344,28412966863738020437475350),(1345,28412966809694825110355993),(1346,29319845686888028388589600),(1347,11806208974137992675345),(1348,11437733496661043765301),(1349,1441249191900184608),(1350,3121433),(1351,3514697),(1352,2695465),(1353,257515709381291302889053274120),(1354,279803768023161519357078847496),(1355,63478344906699133715569547204308222012),(1356,14093884496544566927454),(1357,12987016787982039916561),(1358,810733700538114069),(1359,1873612350461542432),(1360,3121493),(1361,68310359903299754909147156),(1362,114860497212360430753120276),(1363,11400650838089163833364),(1364,218254266122244),(1365,4584134092311321270224813182828564),(1366,2810165),(1367,1896066026362781716),(1368,8782540868951955669640180626825224),(1369,105559626096665),(1370,12544348966810663755796),(1371,314470926191642825358326612016),(1372,13154230309),(1373,2629913),(1374,103915996954781),(1375,1445673074249875476),(1376,10330361346455935041553),(1377,3137895),(1378,124259109470341),(1379,846776246754943110),(1380,6004321182859828938078344638955526),(1381,7084401004151520624668),(1382,9372026958920956649640),(1383,15503769766),(1384,11806425149670160670752),(1385,1062957276078612647),(1386,117657945956485),(1387,4612194975767178092576),(1388,4132561606655657492524),(1389,14020088513049064480837),(1390,4132561614353581309996),(1391,1040433780048076967),(1392,12581147876616525348872),(1393,99136086609449551411879944),(1394,99136086609449551411879961),(1395,9371594577066536345673),(1396,1711436584052219964),(1397,15348159487672958107716),(1398,103366240927878),(1399,1067469673342738564),(1400,1067469673342738569),(1401,118209782145156),(1402,1974336),(1403,15385147558010427047996),(1404,72541747719780215866728457),(1405,3023201),(1406,279807093712985204193264795680),(1407,8456732784),(1408,10846928735012546469897),(1409,1017930624781140102),(1410,2531609),(1411,124258572673188),(1412,76171182140342293685936261),(1413,3468402264857574031380),(1414,108312969494662),(1415,2695449),(1416,7379400237759766667285),(1417,8855139778500810186773),(1418,12617996332616565071891),(1419,99517749108884),(1420,279803768023161506162335227924),(1421,1337586683192983560),(1422,1481731012152557588),(1423,38388006841633956014825497),(1424,15237582613718174720022),(1425,1445673074249875464),(1426,900799097895395409),(1427,106390158035979087915786269),(1428,19647258394216945212899336),(1429,1265547233580154912),(1430,756683907134595081),(1431,29319845686869884097691656),(1432,139103388934308),(1433,1531332180906229780),(1434,12987070831177568067609),(1435,26297162157928486757777430),(1436,109413689344135),(1437,846811137941312940441556729943),(1438,10330505461644010881029),(1439,27808430166941764950343700),(1440,1144046262788087982),(1441,2089024),(1442,1032256),(1443,1744982),(1444,38387490413869084560539692),(1445,108211478896886720403791879),(1446,130857387352239),(1447,106389641590200916993515552),(1448,314470925933343368481358725158),(1449,139652271947848),(1450,1540278906014556182),(1451,11843025890646184722440),(1452,15200626083974682902576),(1453,13208422760010325221446),(1454,100617259638807),(1455,127008760193063),(1456,15385147558008749203476),(1457,1072180899670766655730818007062),(1458,1035945576267300947),(1459,8855401035659521876039),(1460,127008760733831),(1461,124807187701924),(1462,99139185693982980500168729),(1463,99136086640974748669059080),(1464,124806717800596),(1465,15348186522466875359270),(1466,108202919607636519171989542),(1467,131403921899695),(1468,100617462079638),(1469,38387453479834795660148768),(1470,7748766888976957276835357435682910),(1471,111225861386506744800010288),(1472,1080943079768596521),(1473,1148518522441531542),(1474,8855301943827497287845),(1475,8855121781692070961176),(1476,314470925933311840535187865622),(1477,38388006850642804537008153),(1478,954848893111279751),(1479,9798975495),(1480,8855337958878606925848),(1481,12544348966810663952413),(1482,15973802182),(1483,1720444885033402430),(1484,9298059818841827450941),(1485,3173083187703512612868),(1486,15053115174632360198220),(1487,4685909893919564873760),(1488,1396163717401862163),(1489,1396149973036507155),(1490,1531277205727518788),(1491,12987079838376621506589),(1492,12987079838376621940768),(1493,314466089824205014045408100372),(1494,1396161518378606614),(1495,8855513621256522236069),(1496,887303695062114436),(1497,108202698242201285109932073),(1498,824251651548455047),(1499,62870636594536924620849285),(1500,11437229051169969717255),(1501,13577871053491706593360),(1502,12987016787981436035104),(1503,10330505466592283009046),(1504,106113677893648),(1505,968374535333232772),(1506,12987070831176964505632),(1507,1711436584052031547),(1508,1720444884831576111),(1509,119996218021148796307800068),(1510,33853243727977340482420752),(1511,103366375415956),(1512,1139542110049312935),(1513,940931148534558564588571697184),(1514,1711436584052072507),(1515,10330559509787811454981),(1516,869298644079050780),(1517,1139516820879220884),(1518,14610258205025279508553),(1519,1139516820879220900),(1520,2515249074903823188992562502352900),(1521,1720444882952609847),(1522,1071983720075550921),(1523,99135754491495030974652441),(1524,11806488233050628382752),(1525,99135754568059523376398344),(1526,25389360799404313821626372),(1527,257506036793989633953746812936),(1528,1720444884026376251),(1529,567611759686241274672854494478475385257990),(1530,1589788262325731336),(1531,1819489987478298665),(1532,1085494518957400239),(1533,1148548762098712766),(1534,21762140573662811898560516),(1535,19647332235236435579551764),(1536,1445673074249859080),(1537,1589840494832894014),(1538,959372835784401053),(1539,1860056473280430142),(1540,255042852133805447216663412740),(1541,15348159500319019548710),(1542,12101951378659562012680),(1543,38388006895683750760775712),(1544,2941239),(1545,1616826354777866278),(1546,1824027674583752780),(1547,1783495277937418316),(1548,1878047779361161236),(1549,1400689310483333182),(1550,257506036793998641153001570312),(1551,12987070831177568526368),(1552,1265564827913945120),(1553,29319919473846178935898120),(1554,869294244891959444),(1555,38385793119740276307787798),(1556,8523413684433464918150),(1557,38386973832963681350451225),(1558,1589821251701587988),(1559,29319919527918515347783700),(1560,1860056473280561214),(1561,126452360945775),(1562,38387896273767753061204000),(1563,1720444885033402462),(1564,959366238379032733),(1565,1144046262788169902),(1566,15053002578593220976646),(1567,11437445232199360462895),(1568,869295345343258793),(1569,130857387704446),(1570,140203706343650),(1571,14020088513050138124341),(1572,12987016787982040137801),(1573,12986944728737324933137),(1574,100616454529047),(1575,846776247694631065),(1576,314474553079800153585719410768),(1577,13154680941),(1578,1540298698834763798),(1579,29319919527919614859411478),(1580,255044968012316256244079337504),(1581,37782510954692559136620573),(1582,131404995559591),(1583,14093884491596093440062),(1584,279807698175895011507852148768),(1585,107764287611028),(1586,68623971428218807656865558221071826988),(1587,132506319233197),(1588,29319661241973536102719517),(1589,130857387704417),(1590,15839584420),(1591,15839584452),(1592,15503753325),(1593,15503040581),(1594,15385624957713340080188),(1595,117110136520837),(1596,127006882062471),(1597,15973802081),(1598,14093884491595489370191),(1599,1842020078028251140),(1600,6936816844380297962602180143947780),(1601,272378244514564324466885181462),(1602,12654934865557425012774),(1603,99517748977797),(1604,15200585535083281694728),(1605,100617462063261),(1606,29319919527921814218211350),(1607,4612122917624860639254),(1608,114859759342597481028755488),(1609,1531276106215890964),(1610,12617964804669589348377),(1611,137454457340082),(1612,1387141674270367764),(1613,12986944727638283100185),(1614,10330613566177009647636),(1615,12544222866020157857817),(1616,103670074941846170930438166),(1617,15503056993),(1618,1535760461839351828),(1619,103366241099924),(1620,11363577191111095369757),(1621,1067452079008948356),(1622,1950091627557437460),(1623,26297162157915840696205332),(1624,13023838211936606199833),(1625,11843246591219194896409),(1626,12654849277920501211156),(1627,19647332235249081641074710),(1628,309504657153557798708773650454),(1629,1544801748974714930),(1630,93091900179186579986096153),(1631,10330505461644010897425),(1632,115457101809195093984813111),(1633,12987016787982039588881),(1634,138554573168781),(1635,15503753380),(1636,25692699239116721896177684),(1637,11437553318590417379350),(1638,93696436884977388666396697),(1639,111225344864159680946511889),(1640,111225344864159681416273961),(1641,15680241429891399680048),(1642,9335070433023742091433),(1643,38387453493361538668937248),(1644,959375034673414308),(1645,11806353092076257116189),(1646,950367285595668612),(1647,1040432130579267720),(1648,314470925933343356385992450080),(1649,1040432131183288470),(1650,99517144965267),(1651,7464233777429549249599166499651612),(1652,100617462030484),(1653,124259109470357),(1654,96718677692073663508422681),(1655,84628017489329076144701465),(1656,103374594981762691779313686),(1657,51509674085803495879067913687473897476),(1658,103366643851433),(1659,1837528577726980174),(1660,38386715538020300621275180),(1661,7261830578286269596025549368918039),(1662,127006882062505),(1663,110513804173376),(1664,959367338091905181),(1665,38388006954232195318456352),(1666,83569393803297),(1667,1842018980395655174),(1668,15385147560759206117436),(1669,15237433991081979469849),(1670,2793783),(1671,14020088513049064284205),(1672,1017926228882333860),(1673,51509349549918676902354817181729046532),(1674,15385147558008279416877),(1675,12027736547755672788998),(1676,945889557857517472536567668758),(1677,37783433305411992103944221),(1678,279796514172965307169472978964),(1679,279805884528888644087987830792),(1680,792726454156828805),(1681,108205022536460922799185993),(1682,824258248953766021),(1683,815244452427899013),(1684,116010624778388),(1685,139103388999853),(1686,1585355586030764112),(1687,11474446838077608960055),(1688,68310360011387797246804053),(1689,14093884498193632993367),(1690,12987070831176628568093),(1691,12986944727637813362705),(1692,106115422920873),(1693,1076477972109123718),(1694,69823804974946436332699782),(1695,1337599329254555670),(1696,140203907670242),(1697,567612091587574696761397413998729885794310),(1698,7748752081750438496603893685411872),(1699,4612122914324513988628),(1700,562996688168853533),(1701,905316443633033348),(1702,1837521980522930254),(1703,56494725332533973593065928753254809604),(1704,1396163716931960851),(1705,15385147574503101579341),(1706,7424129475846127265390361259204661),(1707,959366237439295621),(1708,139652338819167),(1709,85771571437601),(1710,13577312602188096593959),(1711,7464233777429770646554098381996108),(1712,38387564200849228427763744),(1713,1720444884026613847),(1714,30830486416546749686530052),(1715,38386900045993434027507756),(1716,1022438075987951764),(1717,1585320401457225760),(1718,14294892568),(1719,8486263457566811160592),(1720,116556554960980),(1721,131948912214040),(1722,30829305680793252013326340),(1723,1445688469291941924),(1724,1071983717189468310),(1725,210469454010749894714980565017),(1726,126454105686088),(1727,126450682888216),(1728,130857387352233),(1729,17531416839961858464342022),(1730,14093884489945752133694),(1731,2576145827361938038853907807453232),(1732,111225344864159682557190192),(1733,29319808824936074953621524),(1734,28412966877248818111520788),(1735,122113313990051685577596960),(1736,99135754568063921825587268),(1737,96768366002309),(1738,7822122094977765023765),(1739,954848886466486293),(1740,129755526832261),(1741,51510160846302823079829717666335080452),(1742,1040455773166313607),(1743,1783478785128718412),(1744,855784546058444950),(1745,99517748945029),(1746,27203967239142594794635270),(1747,11437373172956055117849),(1748,30830929165428868883472390),(1749,11843273613917410631702),(1750,14093884498193834369086),(1751,10330559516384411435016),(1752,12544848909800682725396),(1753,1950072384023330824),(1754,309519165997544756920166334510),(1755,108202919607636519171989555),(1756,99135754595085519656919108),(1757,6247205010708643570906818345869332),(1758,15237433991081509568537),(1759,103367843486942513972305945),(1760,954875284611965077),(1761,103374594950219900188172295),(1762,12617996332616565317651),(1763,56494056017969720086927536568496480277),(1764,1387199398966370324),(1765,123708884181126),(1766,103366241058963),(1767,1842007985816510510),(1768,97020982960991158001016894),(1769,4612122914324849532953),(1770,38386973868998523199995908),(1771,37782252628212986168188974),(1772,11806353092076257017881),(1773,161082346160172),(1774,1711436585126027349),(1775,89464347903039054343864345),(1776,25691666153874806527926278),(1777,279808000370424894123485380652),(1778,38387453493357689371549721),(1779,59485062437019034444325738196334854148),(1780,314474552969101674194794111049),(1781,12987079838376689066064),(1782,106390158108042179981795401),(1783,15384967400829514850329),(1784,19647258394216945212882952),(1785,38388006882169101775986713),(1786,314473646385412919117069566022),(1787,314473646385417427664969064521),(1788,279803768724151286813908172808),(1789,314474553079777614144354091056),(1790,1035941177416278159),(1791,10330424396850718212115),(1792,1387177408666705956),(1793,14093884496543895789647),(1794,19647184611749197334495236),(1795,6896247072203837765527830072967172),(1796,99135754491495030840434713),(1797,34155733477832074415423532),(1798,143617668984422448746939432964),(1799,123323420671532149682978848),(1800,1711436585125765173),(1801,14093884498193834369118),(1802,2576175538829759688598221079699511),(1803,11806479219254303899693),(1804,123323420617480157860151328),(1805,13577312605488242360365),(1806,12986944723789992796192),(1807,30829748429675369062522886),(1808,140203907670182),(1809,12101532538946816909380),(1810,1819524072808636460),(1811,15385147574503235821645),(1812,421964591654930477868464629052785945624580),(1813,13208422760010325221414),(1814,945894393560867997995703713830),(1815,14647106637931078631428),(1816,12544200348022356475909),(1817,111225344837124888237309997),(1818,14647097629632178044934),(1819,10330568516986596392967),(1820,99135754523020228232028167),(1821,6896247071901495729264760511840260),(1822,1012738319093439253095324467204),(1823,846840451219166216171825692679),(1824,14093884496544365289527),(1825,15053115173532311601228),(1826,2804224892711754342406),(1827,126045569810015116986081365),(1828,1139511323186667673),(1829,27204041057644087159070738),(1830,1040455772025577607),(1831,869295345343234198),(1832,10920940892388331790341),(1833,100617462005910),(1834,13577312604388730724423),(1835,11363487112520941248532),(1836,1837538475210555468),(1837,89464532510089730620424200),(1838,140203907670214),(1839,1783487578738401321),(1840,1639378441399410732),(1841,1783494178157273166),(1842,841824919413315696059228405764),(1843,1711436585126035507),(1844,29319882602901320300142598),(1845,9335119953376042066052),(1846,15237573608719084118071),(1847,67706967156864588527878172),(1848,14905261980171605827628),(1849,132506319167657),(1850,69292256571959481918645731082180378630),(1851,15680241429891399876656),(1852,14020088505352482988085),(1853,114859316620739711664037924),(1854,7379458821942680289296),(1855,53175366974505505301794327769575997446),(1856,1819489987679658030),(1857,6198808639032118452264),(1858,8264952076524132671509),(1859,12617964804669790674951),(1860,8855247886883912065045),(1861,88520953921552),(1862,103366375415977),(1863,127006747828393),(1864,4649142508761272459342),(1865,132503634845865),(1866,9372026980360896495785),(1867,462835196014521889811341725070238482055174),(1868,6678405983748827086872),(1869,56498437013491441627288987329802420230),(1870,6494015113553259978887),(1871,103369909846537943418216470),(1872,1040432130579153043),(1873,9371648620262064889941),(1874,628950011267387356729242230805),(1875,111225344837137533896097839),(1876,1040432131384615062),(1877,1040440377856041110),(1878,10847144917140509089798),(1879,767611684168205080125381959686),(1880,8892371085555127361686),(1881,106115020169352),(1882,520002970203373528736757681221962320642054),(1883,1842018978516606982),(1884,83568722632727),(1885,1139511323186806953),(1886,63477898215838766420811390550945636414),(1887,8195039380925048233427537897201717),(1888,945882908765622169971961856047),(1889,841837008782237374678699515910),(1890,761192459464155268),(1891,1315084628981489668),(1892,99135754550044025355288644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613987,get4 s2613987 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613987 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159269ecd3d0acd 0x1cbc1f14ecb9682 0x34467488389d9b 0x3b4606f88029d9f) (w 0x17424a1c9430ee1 0x37c40d4ed395f6 0x37c4094ed5906a 0x96c5a04ed7905a)) (q (w 0x3aac671890705da 0x10a42514eab83ae 0x11c451f895111c6 0xb241a0883c8853) (w 0x3b4440e4ed98546 0x2c5c72783729da3 0x89c3824edb8546 0x186c179824b044f))) (q (q (w 0x13d44708c370c3e 0x31043534edd8bfe 0x2c9c27b8c2c9883 0x289a76fc471185b) (w 0x422513c5ff064a 0x269c5bc4ee195aa 0x313c50c8abd0352 0x2eaa627c2a301f6)) (q (w 0x4b25d5c18309ea 0x73c173824f1d3a 0xb1474ec2a3157a 0x3b8e74680f5093a) (w 0x3b8c3cac79505d5 0x313c67480f50206 0x13747704c4f8546 0x12742438ce90182)))) (q (q (q (w 0x156a770cc4f09bb 0x2b0e2c88dad1586 0x209c1d8865b1062 0x20bc5d5882d098e) (w 0x2eae2388a271002 0x43c772cda5091d 0x14842ad878b128e 0x2d442c881130a3e)) (q (w 0x228c46583b11712 0x3b7c46084c70cb6 0x11c44198819118e 0x3b6c48c8ebb1756) (w 0xbac1aa81b703aa 0x3b8475488dd16f2 0x313c1518ecf0c62 0x24091810896a3))) (q (q (w 0xd243a64bab8182 0x90c106474d8592 0xbe42f086b30aae 0xe140b0861f17aa) (w 0x1c6435c89970fa6 0x2ad43aa874b132a 0x233c46481750a02 0xd54238881b106a)) (q (w 0xfbc266420d842e 0x3aee328854d040e 0x121c05a80f3041a 0x34843ca420d893a) (w 0x8541168237041a 0xc3416282fd0692 0xbac3a681b71d52 0xa8c1bb88dd16f2))))) (q (q (q (q (w 0x313c5a88ee11d1a 0x3ec771420d9d9e 0x3b6407a81030f2a 0x3102162c20d0546) (w 0x68c533474d8546 0x137441e874d1c9e 0x20e4151820d058a 0x1e3c3f08e2c841b)) (q (w 0x812162c75d147e 0x8541438eb10096 0x1d8c12d8b410882 0xaa42fb82ed120e) (w 0x14f455144dd85d6 0x1e562ac874d8bc2 0x2d460d58e9d1d19 0x31063288657119d))) (q (q (w 0xfec23383cf07e1 0xd2411682950b1a 0x73c0eb820715a6 0x42469380810066) (w 0x2d442db84cd1756 0x3a340608aff0286 0xf3e6208ce90356 0x8dc10381491d75)) (q (w 0x2af41a988cf045a 0x6ac74682fd0692 0xf3c46e8b7919d2 0x2b4e0d38b30879f) (w 0x187c4b1815d1db9 0x1d6451f88fd0fc2 0x13d458588e318ae 0x5762ff84710a36)))) (q (q (q (w 0x34da5a8c5a90ac9 0x9fc1034bab830a 0x313e6428c949883 0x23560ba88d51569) (w 0x321628d8ca111c5 0x251c3558a3f07ad 0x3222674c6f90dfe 0x2662690c307075a)) (q (w 0x2dac163854b054e 0x187c2ba830d059e 0x2d6a2a5c48714d6 0xa5c16349998b22) (w 0x2dac598821496b7 0x81c126834919ea 0x6ac0438cf58406 0x34de08b8da49a4f))) (q (q (w 0x3a760ba835d17fd 0x2e2754c1910725 0x16b462240b989ea 0x3a4c76282069d63) (w 0x3aee03f8ec49d27 0x151a762c0b9107d 0x31024e7c549139e 0x2baa620ce9300fe)) (q (w 0x31044e74aeb9a12 0x2af419c8347054e 0x3ec1678b710596 0x19742c649cf8356) (w 0xa9411b841d06a6 0x2dc416585490a8e 0x1e52620c1ab194e 0x80c44081b70762)))))) (q (q (q (q (q (w 0x1d2c03c899703b2 0x34407f8ab5001e 0x6ac67285011882 0x1e5623888791046) (w 0x2daa749caef0a8d 0x2a8c4478207071e 0x3c2808a2700f2 0x11c476285ff105a)) (q (w 0xec429e8558871f 0x265c45e81b71462 0x1e43a581d90406 0x2274416800f156a) (w 0x348c4644ec588e2 0x3c03c81d90406 0x2ec420a80aa9a47 0xa542ba854d0752))) (q (q (w 0x13c186822d0c46 0x80c5b5800f03a2 0x5240a38a31040e 0x3fc079864f0ca6) (w 0x3b3c69188a49d9f 0x26544cb87d30e9a 0x3b1427a848d0e96 0x3cc07f84c9071e)) (q (w 0x11c42438c4101a2 0x6ac10689cf0f2a 0x3ec55e82ce871f 0x156429e8a3081f7) (w 0x13dc246874b132e 0x231c1d884c91182 0x34407f800f03b2 0x93407d88331882)))) (q (q (q (w 0x3aec1038203036e 0xe3c45181ab19ca 0x34da07fc4cb08e2 0x234c3b883df0a2a) (w 0x11c474383b111a2 0xe3e38c87b483b3 0x37b23cac9491bd9 0x18b42a349b99372)) (q (w 0x33d24e7c2cf16e2 0x339475d8c418356 0x37a207fc0ff19cb 0x21fc44188810b22) (w 0x242a67ac88510f2 0x35d2691c77113ba 0x3a1c31b80650b32 0x1ab4478891b027a))) (q (q (w 0x3aee08a87550e96 0x3aea6d9cdb30ec1 0x2e8c16c82dd0bca 0x1d54380811506ba) (w 0x28c457885469d77 0x2bc60d585411d1e 0x8dc20e865b0b19 0x2dc416785490a8e)) (q (w 0xcc5774ec58356 0x36b2577c5490a8e 0x1c0c1ae878f0fbe 0x205440b85911016) (w 0x3b3e40488191036 0x148428f8b8f1b49 0x2e8c2478c8701ea 0x3aec4178df319d2))))) (q (q (q (q (w 0x224408a8a4f06ba 0x220446388c9118a 0x36925c7c0d108e2 0x28fc01b848f0566) (w 0x1e2c3c8800f128e 0x148428f8c8701ea 0x16446fb88230e06 0x221c44185ff149e)) (q (w 0x293e0688471110a 0x6dc10180590279 0x1d74356878f0ab2 0x293c08a8c950ec2) (w 0x11c47678b8f0762 0x293e06881ab03ce 0x37ec0db825f03fd 0xd7408a8ce905ba))) (q (q (w 0x21e440688a3114a 0x293c44f88a11112 0x2dac32d830d0cbe 0x34457785f70a7a) (w 0x2bc40d586511d8a 0x121c2668657090e 0x293e07f820d093a 0x1d7e1dc81c70ebd)) (q (w 0x246c5f9835f11c1 0x1dd4089810f0626 0x307c62b8a0b0eee 0x17fc27a84710306) (w 0xa944b64af18a36 0x25b655e82c9059e 0x2cfa5c7cdc3027d 0x194c4644bf389ea)))) (q (q (q (w 0x3445024ebb9122 0x1f6c4a388fd091a 0xd742ff851b11c2 0x28c2502c4f508e2) (w 0x318c5b88ec587de 0x3b147474ecf8356 0x7142ab4ed98a82 0x15dc6da4edd8b2a)) (q (w 0x3a6403d8a309b6b 0x6ac186832516d6 0x18046da4ee19032 0x234c311861f1dc7) (w 0x3b6440a8edd1dc2 0x23c44cb8e6d0fa6 0x1d34246874b132a 0x193c40b8ecf01a2))) (q (q (w 0x204c27a8a051036 0x6ac23888091032 0x2af45ad4a05898e 0x80c0db81d105b6) (w 0x3d4081800f00f6 0x45467488d5105a 0x34423888c110fe 0x188c2dd855691ab)) (q (w 0x1a5c101830d036e 0x220422f87ed010a 0x1ddc3e98ed90a6a 0x251c4ca8883132e) (w 0x1d34246864f0e96 0x221457884f5110e 0x23540c180d108e2 0x1a5e0d584c71d9e))))))) (q (q (q (q (q (q (w 0x1ec1aa8bfb1461 0x163c2a9800f05ba 0x20cc6af80f50206 0x144e28984f70a4e) (w 0xfc43fec0850ff9 0x14d41ca844908be 0x2ef446385130c4e 0x1e0432788cb1db2)) (q (w 0x14541d588f70f5e 0x1aa435688cf0a32 0x2fcc6c68a430d46 0x1a5c08a8c9d190a) (w 0x11c450288d50306 0x3b3c06884c70356 0x1f4c07a854a8a27 0x206c4ca800f0bfe))) (q (q (w 0x194c246807b0102 0x204c40584f51d66 0x34426381ab1032 0x5cc09c454b9d9e) (w 0x1fdc07a882d0a02 0x1ec0408085001e 0x223c08a8eb300b2 0x34423888c110fe)) (q (w 0x237c4be8d4a82e7 0x22545ec88331d66 0x307a313c4f509ee 0x1fb428d87770302) (w 0x12340428887128e 0x221443b8eb30ca6 0x5cc31380d108e2 0x1ff234bc4c71d9e)))) (q (q (q (w 0x225462b8eb30302 0x454238815d0a36 0x4e40c087fe82bb 0x225c7598059010a) (w 0x2dac76285488ffb 0x3b746da8623061a 0x14544cb8e6d0fa6 0x2c2c3a589950a32)) (q (w 0x3b643a68891091a 0x193c3298893112a 0x1a5c08a815d0ffa 0x144c2a581730c4e) (w 0x11c42638ecf01a2 0x6ac52780ff041a 0x146c27b8a6482bb 0x202c1ae81791026))) (q (q (w 0x1dfc18683431d32 0x206c0078ac70fca 0x223a0b9c1ab1012 0xc341a1882d1d3a) (w 0x1dfc16380d101ea 0x230c0078115054e 0x3a0bcc1ab10fe 0x3d441145138efe)) (q (w 0x3d441a454b801e 0x152c08a8c85001e 0x24404786628a97 0x1ae44a381630922) (w 0x315c3c087770226 0x221c3f6851b164e 0x24627b818308e2 0x24408a8c851099))))) (q (q (q (q (w 0x2d415382c7061a 0x121c2a581590212 0x291c412409181a2 0x2d627b86590eda) (w 0xd0e00783431b99 0x291c3f3462790ee 0x1a5e0bb81810eda 0x315c28d8343112d)) (q (w 0x2d431381150d2e 0x5cc0bc85130122 0x1ec04080850cae 0x6ac0ae8c410c96) (w 0x8342388a4f07a2 0xe1a05ac83901fe 0x163c5dd40ff871e 0x18da0aecc7b18de))) (q (q (w 0x99c1c3420d848e 0xd0e1d489f6848f 0x2322313c73307c9 0x2b7c5a846978ca2) (w 0x36dc16c474d842a 0x1d843ae87010f1e 0x3a1c761476d8ee2 0x1bfc2908947147e)) (q (w 0xd7416c87a30df2 0x277453747ed8532 0x1ff629083ad12c6 0x3b023f6c4710fd9) (w 0x395474848cf86be 0x23c43d784a711c6 0x1bc615c86eb0de2 0x129c4718e550a45)))) (q (q (q (w 0x1f243e888f10f5e 0x179437848d588e2 0xc7c23888d5188e 0x296c27884ff01ca) (w 0x17c09e46f1816a 0x23bc4a28da691ab 0x233440b888306ba 0x25162c7856891bf)) (q (w 0x320a4eec1d709b9 0x311a502c521076e 0xd6429088fd1b6a 0x348c6fb875906be) (w 0x369a523c5ff0ee2 0x314a527c11519d2 0x37bc6238ac7872a 0x3724578c31f11fa))) (q (q (w 0xc7c3b087590dea 0xec4b34b5b81ca 0xf8c22685bb1d86 0x311c30f848907be) (w 0x23f44a383b1063e 0x1dc43ae87330eb2 0x1a3c6d2496788e2 0x69c51082009777)) (q (w 0x2fee48a82b89443 0x28fc51987710e71 0xe5c290851f0e7e 0x1fb43d186f90dfe) (w 0x17fc14c847105b2 0x1a3c761473986ba 0x17840e389470f1e 0x259c59b87590eba)))))) (q (q (q (q (q (w 0xa6423883b10ee2 0x71c3c78bba8fdb 0x2cdc3ae85e10c02 0xec43b889670fda) (w 0x1fb606c829908e2 0x38a24b3c9811ce9 0x345416c82b717aa 0x1d6438086f511fa)) (q (w 0x2eee14c831f0ec2 0x314e38c86f51cfd 0x3b0c52e84f11b49 0x1ff462987550faa) (w 0xd7439c8119022e 0x1ce614c831f08e2 0x1d843ac86f51ce9 0x14fc5a58d068ffb))) (q (q (w 0x1e3c51f86dd0572 0x2604723873f1c4e 0x1bf437f85210a3e 0xd7416c87a30df2) (w 0xa6418f84710bfe 0x1aac4ca83d68e7f 0xf5e37586f311e2 0x75c69e4b4b91de)) (q (w 0x291a691c5411907 0x36de40a8df70a3e 0x42c2ff8b5b1d3d 0x200c05a883f08e2) (w 0x1cfc41d4dc98992 0x372608580b51b92 0x1dc42a385410d2d 0x185c15f8b5b032a)))) (q (q (q (w 0x11c437883d70aea 0x296c072831f0a4a 0x1546914617816a 0x185c40d469799fa) (w 0x185e452810b0992 0x2332378c4c91035 0x311a30bcdc90c2e 0xe542ba848f1542)) (q (w 0x4f2550c5490a8e 0x8400b87c30d4a 0x38f45228cb49b93 0x164450283f91b92) (w 0x65455085411102 0xae415f85e9053a 0x296c1eb84ff09e2 0x185a502c80910ca))) (q (q (w 0x27746db4617898e 0x32d62ff849d102e 0xecc14e8dc913dd 0x129c15c82bf075a) (w 0x2d6c1eb84ff09e2 0x11c465a80e514b6 0x20fc2ff80b5063e 0x1f7c36e8ebe96b7)) (q (w 0x1e3c38c88fd1c4e 0xfc2ad87930f16 0x37dc290851f1bc2 0x277440a85910762) (w 0xac424e80e51d12 0x1e4e2ff82d1016a 0x170c09a8da507cd 0x18dc1c083830a42))))) (q (q (q (q (w 0x17dc174835511c2 0x2a84388872f0fb6 0x13c42ff847115e2 0x44c087831f0f8a) (w 0x1bac1aa8c3095e3 0x69c2c882bf1b42 0x27745788847032a 0x12743c988031092)) (q (w 0x20fc2ff80b5063e 0x131c264884d16b6 0x2a823c9c65b0ca2 0xafc44081950a82) (w 0xc7c23883d7148e 0x291e52d84f10bfe 0x2aa46f780651d99 0x37dc2908e631b4a))) (q (q (w 0x13c42ff831f0762 0x26547724af194b6 0xafc37586f3060e 0x22042a08aa1032a) (w 0x291c087811315e2 0x20244328a5b09e2 0xac40f384710e72 0x1ce62ff80b5063e)) (q (w 0xac4238873f1409 0x1d0a39fc5ff063e 0x4646298d070e76 0x219414c835d016e) (w 0xc7c158847101b2 0x1c4454b47438bfe 0x314c4c087d50fc6 0xd7408c81170572)))) (q (q (q (w 0x20ec2ff831f0532 0x237c39c873f0e86 0x2d418f81e70992 0x39408a8b4a8e73) (w 0x1ce444384c91036 0x2d418f86170f26 0x185e425865b0ca2 0x146c52e8a3d11c5)) (q (w 0x3784557473989ea 0x294452e80410f9e 0x1cfe27a831f08e2 0x1d0e1768641120d) (w 0x1ce23c9c1d719c6 0x3b7a39cc31f0e7e 0x2614654473f81d2 0x185e30b884490cb))) (q (q (w 0x23f46848ac71cf1 0x3a7c0078759035a 0x132c0918121107e 0x11c418f84f50216) (w 0x211a46fcdd31006 0x261626581231a46 0x3c20e807f13f1 0x17dc15585490a8e)) (q (w 0xd1473c49f9976a 0x153429e85750ab2 0xec457583950a92 0x211c424883f08b2) (w 0x29340d384f5063e 0x69c4fc82eb036e 0x21343278a4d0f26 0xb4439c88df0996)))))))) (q (q (q (q (q (q (q (w 0x200c05a86171ba6 0xd1605a86171ba6 0x221a46fc24d03c9 0x314c3f147398e72) (w 0x32141ae8cc1007e 0x1f1406c82991376 0x1ce442684f5063e 0x76239ccdd303ce)) (q (w 0x4644b387fd0e5e 0x20fc42384590fda 0x36414c81e71092 0x2d427a831f0f8a) (w 0x1fb60db82da83b3 0xeac4b38acf0df2 0xc7c5dd84a71d0e 0x15dc6cf47fd8532))) (q (q (w 0x1ddc3d5852d0b96 0x1ff408c89671552 0x163c424883f08b2 0x36407581d918f6) (w 0x132c41d82990f8a 0x79c23887390c9e 0x200c27a80b5063e 0x2d41a286171ba6)) (q (w 0x197c41e41d99096 0x185e0ec8845068b 0x16441d889ff1911 0x1ff62cb89788e73) (w 0x259e16d824506c9 0x23424fcc1d91079 0x2eda502c45914da 0x19744244a3d8516)))) (q (q (q (w 0x1fc403f8a3c948f 0x4842658827001e 0x16ec30d47f18246 0x1fc440d85ff1a66) (w 0x116422f88fd0fc2 0x1d6451f81710892 0x238c62b894b01d2 0x12740858d591616)) (q (w 0x183a3f8c4f508e2 0x132c73e4a3d8ca6 0x2a6440a4a4d8296 0x293440d89dd0bfe) (w 0x5c422c845f0fc2 0x315c4a580d1147e 0x127451e8b0b11c6 0x29b627a865308e2))) (q (q (w 0x281454bc9dd108d 0x2a8627a8471093a 0x29aa557c4cb107d 0x11c42ff8d330b76) (w 0x2a845574ac789ea 0x2a8630b89f90ca6 0x123406c80eb1a9d 0x1f6c02089471c4e)) (q (w 0x2a646fb8df5076e 0x206c4ee85ff102a 0x1fc45368a3d1542 0x2d4238849d148e) (w 0x185c27a89f90ca6 0x61c35e86e28fe3 0xd843ac845f1a2a 0x238c62b894b06c6))))) (q (q (q (q (w 0x163c69946bd8f46 0x33d43ba8c7b1236 0x14941e880b91bda 0x251c71d47a389ea) (w 0x14b448087770aee 0x1ddc563852c9203 0x12343a589471236 0x2aba4a5c4f508e2)) (q (w 0x31cc2e547a38f46 0x194c3d1884c947b 0x1e8e30b89f90cba 0x146c27a84710d79) (w 0x345a35ec2990cd2 0x61c5258d030b22 0x146c27a847108be 0x199c39586bb1202))) (q (q (w 0x3ac35e81191a0e 0x146c4a5866901b2 0x206c14c80b90bfe 0x1fc442487a31012) (w 0x76405a847109ea 0x27e432e86530c2e 0x178421c41879096 0x7666fb83b111a2)) (q (w 0x252a21cc5910a36 0x117c29a46bd8a36 0x1af442647a38302 0x61c42580e51092) (w 0x2d44fc86530cba 0x21945c941878c2e 0x247466046178532 0x252429647f194ba)))) (q (q (q (w 0x30041c14865891a 0x247626488029203 0x367a4a4c5011001 0xfb4102494b8d92) (w 0x21324fcc1d70ec6 0xee46044a6d8c9e 0x25161d589449543 0x3ad2563cb1d0f79)) (q (w 0x199c47b891b0d8e 0x262415d83990dd6 0x3a6a575c35d0532 0xe1a578c981128e) (w 0x357258ec18504ee 0x3ad46ba87df0f5e 0x199c363835d14a6 0xaec18d819e9697))) (q (q (w 0x13ac7254b5b8572 0xa1413e8214976f 0xf6c279843084fb 0x251c51f87e30916) (w 0x11c437c86ff0e02 0x1d963b288e28863 0x117c0c289551639 0x10dc6c58e189777)) (q (w 0x3006238831b06f6 0x19fa604c6711c49 0x391463f84a30fb2 0x19fe089810f0032) (w 0x314e0e383b9166d 0x165c6c289e91695 0x79c2758d4d0fb2 0x322633a835d016a)))))) (q (q (q (q (q (w 0x1f0a65ac3571ce1 0x33d64c089471d2e 0x23ba6c2c3890e22 0x1d941bd87610dea) (w 0xa640728d8d11c6 0x2c146774db7822a 0x33be14c81751952 0xcbe1798221065d)) (q (w 0x61c6e4c6571089 0x348e0918d229b9b 0x61c6e6864b0c1d 0x261621c89848c1f) (w 0x61c6f7c6551091 0x20fc21c8a969c53 0x261441f4a97893a 0x132c54b8471093a))) (q (q (w 0x38a441d880308e2 0x26166e681870c96 0x117c13b8ed31535 0x192c4c2884c952f) (w 0x332c41e4985830e 0x196447187610e02 0x2d44c2860f030e 0x1be46a184309c77)) (q (w 0x116421c8d211696 0x1c4683829908e2 0x46408b86650d0e 0x37343078bbb1c76) (w 0x3ac0f3898506ba 0x42c0688a4d016a 0x183c7148bbb1d16 0x2d46e6873f06ba)))) (q (q (q (w 0x2412218c9851c76 0xc6c18780170e02 0x123c6648ac70eaa 0x373421c8aeb0532) (w 0x10c430781171c52 0x2d44c28e3b0232 0x1be2343c47103ce 0xe645a58c890bb6)) (q (w 0x11c422c84390d0e 0x4643078dcd03ce 0x2d44c28e3b022e 0x132c41f84311c52) (w 0x2a2410144319006 0x26243aa81950e02 0x10c441e45db891e 0x192c42681870cb2))) (q (q (w 0xc1c7724431830e 0x14cc3bb8775128e 0x1a1e2388d8b08b2 0x36a471681c918bd) (w 0x35ac3ec844f0d9a 0x246c3bb83db0a66 0x1d2c4a388f1132e 0x23e41af8c008393)) (q (w 0x2bc448d8781061e 0x1a9435186ad19ea 0x123c73280190282 0x362c6db81e70392) (w 0x44c714868708e2 0x3940c182d3021e 0x2d46e6860f0862 0x257c0c3864b109a))))) (q (q (q (q (w 0x114c2824187830e 0x7662c881d88393 0x10c62388439108d 0x14162e58afb0a65) (w 0x366a307c4c91089 0x46462946878336 0x12345db848e8e7f 0x1bcc47889951436)) (q (w 0x2df2482c4710dd6 0x265c48d84a50216 0x1b45b7498591e2 0x11c43ca848c949b) (w 0x2a260368ae28f2b 0x3622563cd3b1851 0x6045604af18f5e 0x1ab40f5813c9583))) (q (q (w 0xf5c540876112e6 0x11c408a829911c6 0x36cc47141eb81ca 0x2a060db8ace87af) (w 0x36cc3b84afb8756 0x2dbe28f8da49697 0x19fa5a5c06f1695 0x113c5f04135826a)) (q (w 0x14cc5de8ba900ba 0x38c238813f18ae 0x23c43ba87610d5a 0xaea33fc51b11c6) (w 0x2c1409e4b7d8d0e 0x314e2b58848976f 0x32262a28e6b0a91 0x33261d081b30a91)))) (q (q (q (w 0x159269dc2830409 0x6b46634d438b5a 0x1ddc2964d9b8742 0x36de3f18e2c9b67) (w 0x37364cb891b1c59 0x159a714c2531699 0x3b1c4774e2d9d96 0x2c1415f4e3b92e6)) (q (w 0x85456f8d429c8b 0x3940c18c2e9a87 0x39564b288f89c8f 0x151a735c1751059) (w 0x18ba738c6ed0456 0x2512284c6090a12 0xd645a44945836e 0x1b925a4c6390c6a))) (q (q (w 0x6dc2b446e58762 0x18ec1d589bf0b1e 0x23c448d8a1b11f2 0x146c3aa874b0e02) (w 0x23c471f4e7586ba 0xa4a71fcd070db2 0x94605980ab04a2 0x39f6034817f17dd)) (q (w 0x361273fc5990ff9 0x11c43a78113021e 0x3a2626588029b0b 0x163c2c88c7b1029) (w 0x15b42c88e769d23 0xe1c5eb8c089cef 0x3026356871904e6 0xf5e089805d07ad))))))) (q (q (q (q (q (q (w 0x3a2274bc35d1075 0x15b46d44e9b81ca 0x4d40cd844f17de 0x123c7328a1b0a66) (w 0x30243aa87610f02 0x3614279810f0636 0x391c1eb8d8b05a6 0x9cc28d84710306)) (q (w 0x1dec7308cd287af 0x362c61787970fb2 0xdec33784371802 0x146c30a847106be) (w 0x1e5e4af830f0636 0x257c42483d71d11 0x50409a848e87af 0x11c46c586a30e96))) (q (q (w 0xc6c539413585a6 0x2fbe48d8c6511f2 0xc6c1bc87fd0f2d 0xde64af835f06b2) (w 0x9bc3bb84371c31 0xd7c1bc8d8519ea 0x43c09a8bef06b2 0x362c16984f30226)) (q (w 0x257c23881831c8e 0xf5c41b41358a36 0x10243cd4379907e 0x195c1bc884487af) (w 0x1e5e74d883e86f3 0x163c2c88c7b1101 0x1cf43cb83788ffb 0x4fa1bcc8390caa)))) (q (q (q (w 0x15b40e64bef80ba 0x389411081f103f2 0xe24338835f0d96 0x1b5c0898133070e) (w 0x35c071867f0e2e 0x18540c184291856 0x73628d895f04e6 0x8860c1806f1845)) (q (w 0x39a2600c009158d 0x30262448e391b22 0x2c62611c0611b49 0xa6c4bc4b198306) (w 0xc1c72b897898cb 0x15c421c4cf58dea 0x32261d48c889b0b 0x5d46f84d918012))) (q (q (w 0xa646f04df180de 0x23c424588e30c0a 0x1ddc3ba83b3128e 0x3942388ded1372) (w 0x135c0a846058a36 0x6dc56788c882a3 0x2c6443e83ab0762 0x2b8a4dcc2730306)) (q (w 0x14546d28e4b00c2 0x3024245852d0a32 0x1ecc4a389e112a2 0x15c423887ab0f5a) (w 0x33d26f0c0d908b2 0x1ed43d4835906be 0x9cc2b88d89156e 0x13ac65184590a36))))) (q (q (q (q (w 0x211c4af879509e6 0x211423885710872 0x38fa21cc6570e7a 0xfe439b872d032e) (w 0x13ac60485970f36 0x181466885d309e6 0x15c430a84711bc2 0x18164af845904e6)) (q (w 0x1134183859716b1 0x10e430288448f2b 0x10e632b873d1092 0x20da302c2671d01) (w 0x19541bc88390872 0x394454887bc8873 0x16b45a64a91802a 0x2d662c98de2956f))) (q (q (w 0x1434233809b0849 0xe2204dc587073e 0x65c15b442592aa 0x143672a8a7288cf) (w 0x138e06684e30909 0x246c4c088f90571 0x23e61c0870f0e22 0xae2604c06103ed)) (q (w 0x255e14c835d12ae 0x368a5d8c02f1761 0x15c45264cf58546 0x17b628085ec949b) (w 0x362a3afc1190ebd 0x15ac6fb4d8b88ee 0x160028eae9b47 0x34820ecc56b03b1)))) (q (q (q (w 0x1eec6a74d21889a 0x37861a5897c9a9f 0x414167850b0a85 0x2ce463c45438696) (w 0x243e037890e9bc7 0x30ba6fbc3551bb1 0x13dc40e4e1988e2 0x28e4062800e9c73)) (q (w 0x2f4410a8a790c16 0x2d0463c8acf1406 0x150463d8d2b16ee 0x372432a82a30c62) (w 0x21225e8c4390e7a 0xd5432a884719c2 0x60c169810b11ba 0x2c9a169c95f0a36))) (q (q (w 0x592670c9850eea 0x14c03b80a1159a 0x26c2848e990802 0x15d4224834b131e) (w 0x2c9c2e68cd11002 0x2a5c3ba87a90fca 0x15b41398e91130a 0xddc238880d102e)) (q (w 0x19544af851b0c62 0x209c2b68ce080ef 0x1dc2658e491142 0x146c16986551afe) (w 0x2f446e4895f08e2 0x372203bc73d0872 0x257c41d8115190a 0x28612982148137)))))) (q (q (q (q (q (w 0x1cf403b809b1d11 0x133203bc837107e 0x4bc1e8849d090e 0x30b4418409b8cae) (w 0xba20b2c471117e 0x159c1aa8a030286 0x2ddc5a08d8718f2 0x18c428d8c7b0b1e)) (q (w 0x9cc42285410546 0x133472481650ae2 0x257c1e8849d090e 0x20546c288168287) (w 0x13dc62c41659026 0x20c4462851b02fa 0x10c4169c471117e 0x39241698571108a))) (q (q (w 0x1954238814302ca 0x50e41d895f0136 0x50c0b2c09b1239 0x146c6518d868287) (w 0x21242b88273108a 0xf5c2e842d392be 0x12443a887af0b9a 0xe041c3832102be)) (q (w 0x57c60c871082bf 0x19541ae82d282bf 0x23121ebc95f0286 0x211a218c8bf0dca) (w 0x1242284c95f0dca 0x251c3d4815f19ce 0x45c3c589971b4a 0x16445c4855b0a3e)))) (q (q (q (w 0x6fc1d8875f06ea 0x15c43ca8509117a 0x19541eb843104e6 0x50c1ae84710c2a) (w 0x23120a1c16512be 0x20da0afc5710ade 0x10e439e80770286 0x195409a884880ef)) (q (w 0x4d632b8839108a 0x1cf409a8e89107d 0x18541e78886826b 0x192c1bb849d090e) (w 0x16fc05a414392be 0x1dd43f085330c76 0xd5447188f1147e 0x75c75582e70216))) (q (q (w 0x59628d82b10546 0x18b41bac3ef0a99 0xf3e7468c410356 0x1ec040854b0a25) (w 0xf3c61784f71882 0x60c28d864b08e2 0xf3c43f43d792be 0x4bc0a184cd07ae)) (q (w 0x50e32b849d090e 0xf3e69383cf1011 0x269c76d81491881 0xf3c43c880d1a4a) (w 0x1dc09a864b0286 0xf3e30a8afe8287 0xb2a1ebc1e70ae5 0x21403d80810122))))) (q (q (q (q (w 0xb6c62081ab052e 0x367c39383d70aa2 0x23dc3c083cf177a 0x290c6c686a30d5a) (w 0x4bc08a8183193a 0xac405a814305a2 0x192c45286571186 0x24603b895f026a)) (q (w 0x22940488d271035 0x24603b81350c96 0x310403d808102f1 0x3214168864b0cae) (w 0x227205ac11512be 0x45464280b50cae 0x2040b940b592be 0x3104042808700f6))) (q (q (w 0x2032043c5250c96 0x2d4497808719ca 0x4d40a182d10122 0x195c266408780ee) (w 0x2d669189dc8123 0x4d60bf806b0281 0xf4431880b5108d 0x13346f7856b093a)) (q (w 0x20ec24383d1093a 0x331a0a1c1870cae 0x5ce2388e751666 0xe6433286c116b5) (w 0x5cc6b789050bb6 0x46408b8aeb032a 0x11c414c87651776 0x20e428d835d03ce)))) (q (q (q (w 0xea401585da82e7 0x121c6638a25072a 0x2dbc53741798a82 0x23c41838ba11d0e) (w 0xaec1ea86eb11ee 0xa640bc81951312 0x15ac0b9886f117a 0x26c1e884711bde)) (q (w 0x1cf44af814306ba 0x1dc0c38077010e 0x524048409b8cae 0x24662081ab139e) (w 0x1dc04383d10136 0x359203bc49d090e 0x1562043c5970b22 0x15b40f9409b9822))) (q (q (w 0x5260ba813a8287 0x269a0b9ca110d45 0x66c15d417999ea 0xf3e2868382860f) (w 0x37c418867f103d 0x3444c786151d4a 0x146c27b8c5687ab 0x11c41ea881b1002)) (q (w 0x20021eac0d1131e 0xf541ebc17d0306 0x19544c7810b1dae 0x257c03b80d11db6) (w 0x32121eac3d106f2 0x38c411883501da 0x45464240ed81be 0x21440e688828863))))))))) (q (q (q (q (q (q (q (q (w 0x17a459b41cd910e 0x2b3a286c115189e 0x7ca289c3c303ba 0x6fc2b682db0dee) (w 0x85400785131192 0xa940ca81af0366 0x25f416482cf052e 0x321443188cd04e6)) (q (w 0x3b41a581cd022a 0x257c32a82b101a2 0xde41ea88451006 0x127426683d100ee) (w 0x73626580ed890e 0x10e41bb817906e5 0x3b403b80d112be 0x20fc169850881db))) (q (q (w 0x20dc4af883b06ba 0x3b4422884d0caa 0x2c72076c64b039a 0x5e60c2845f0cd6) (w 0x7362a085ab1889 0x3b2169cb111019 0x16645bd40ed8cae 0xf56715890a86f3)) (q (w 0x23dc478866d171d 0x30fa21cc70f0e26 0x14261ae859d1836 0x9f21dcc3b90235) (w 0x9f617382050552 0x132c289c70700ed 0x154632588a48a97 0x20ea2acc54b107d)))) (q (q (q (w 0x3b4289849d016a 0x211c39e86310a96 0x61c2ac865518a6 0x20c3f440b581da) (w 0x2eec0858e8b0296 0x21141ae851b190a 0x257c32a884901d2 0x2d403b80d101da)) (q (w 0x132441c85130e7a 0x3a9444340b58a26 0x263c58945139036 0x152e0688883102e) (w 0x317c0b280850ff1 0x1f8468282051536 0x28fc1aa824f0eea 0x146c25282e711e2))) (q (q (w 0xd2476b810b039e 0x2f3c151898f06e6 0xddc03b80d108e2 0x3b405a864b12be) (w 0x144c32a854b140e 0x344243849d099a 0x3b405a864b00ee 0x31041d08d4a82cb)) (q (w 0x1dc0688c630efe 0x154203bc0ed016a 0x1dc406889d0862 0x24203bc95f02ca) (w 0x1274243807707a2 0x24203bc0ed016a 0x3b4243849d1a4e 0x20ba03bc077016a))))) (q (q (q (q (w 0x1da048c81501be 0x99c21b40778cae 0x146c21440b584de 0x5961bd84e081db) (w 0x31b21bdc5f705d1 0x18ea118c5410462 0x17dc2c782ef06aa 0xeac08585670ad2)) (q (w 0x23c448d8a1b094a 0xaa46a144298a36 0x75c1b782e70bee 0x144e12d8e9489c3) (w 0x239c31a842d13b1 0x178c3c087e31ad6 0x1546488813a8a97 0xde671283790dc5))) (q (q (w 0x154623c810f0aa1 0x1566187831b06f1 0x128a2dfc8e90275 0x1ca436e8d1709a6) (w 0x156630285588bb7 0x176c26981130949 0x195c42d44d38dba 0x19fe03b88408bb7)) (q (w 0x2bec43e46e58986 0x1bde13981831632 0x1b9432a8849107e 0x1c1e1d58c0c8dcb) (w 0xae2372c6e51b91 0x17941af86711d02 0x18d431d811300ca 0x1bd448d813b0282)))) (q (q (q (w 0x15443c087750d5a 0x127443182910a66 0x217c22c864b0306 0x31ac42a86550b1e) (w 0x1b9442b85db0986 0x21c2148c54100ee 0x21a432a886f0dee 0x21ac42784c30cae)) (q (w 0xa4640180770522 0x4ea2edced30a65 0x1bde29986e591b2 0x124a148c29112bd) (w 0x3514299449380de 0xe0c30283868ebf 0x3a023b2ce250c0b 0x14cc15c859909a6))) (q (q (w 0x256c63e85311ad6 0x246c2148781122a 0x1a8c356898111e2 0x146c085813b0d4a) (w 0x133445883d11d56 0x19540c1864b115a 0x153c24e88a91116 0x1372269c1d700ee)) (q (w 0x1d8a3bfc1d70f26 0x1a5a3c5cc8300aa 0x127434bc77f0986 0x134e14884d3109f) (w 0x1bda428c24f0429 0x21d408584590a36 0x192c43884dd124e 0x219c43786550306)))))) (q (q (q (q (q (w 0x75c03b849d09a6 0x11642a542918522 0x146c252853308ee 0xa4441d44d38f02) (w 0x13761e585688523 0x11742a5c6270d51 0xa4209ac13500d6 0x3892148c6590cae)) (q (w 0x6b4562462784de 0x241c59d46f78a82 0x18d41aa858f0ad2 0x146c21485e311ce) (w 0x3602214c91b11e2 0xc8437145138a26 0x189c1c445698622 0x82474046278706))) (q (q (w 0x19c43b2c7650c4e 0xa46148880290c7 0x35d2434c29b0571 0x25144ad486b88f2) (w 0x2112438cdbf02b6 0x21aa473c115193a 0x342c0ad84a506c6 0xf82435c11511e2)) (q (w 0x72c29a83b3081a 0x7ec4bc86c908a2 0xe22474c5150a32 0x241618d82bf0432) (w 0x46e188e90f09 0x4540fd86c90396 0xb6c2a78183120a 0xd6c1ab8299022a)))) (q (q (q (w 0x239a474c8451b4e 0x2d6a473c2910cae 0x1b0c36481cb0002 0x45414c82db03f6) (w 0x24146d3835b06ae 0x1c5c32b88450306 0x1a8c355898111ee 0x79c2a788e70d4a)) (q (w 0x246c43848e78522 0x21c628d811511e2 0x239e32c88e71079 0x1a8c438864b10e9) (w 0x195c433886f193a 0xa4408a88e70cb2 0x192c4dc8afe90cf 0x1a944c0861511d2))) (q (q (w 0x1c5c354873311e2 0x332c35687810d56 0x45464e86a311ee 0x21d63258b5290df) (w 0x21bc43a864b1161 0x327435188f71996 0xa4432b8115108a 0x2bec572486f80ee)) (q (w 0x1aa447b873305b6 0xa6408a890f0d46 0x214c44788931252 0xa4432a865710de) (w 0x2df2148c86700ee 0x146c1b084a508f2 0x219e14c82db037a 0x342a148c6590521))))) (q (q (q (q (w 0x260447b88f110ce 0x12a2433c6a50d46 0xa4441c486f95f6 0xc6c13789568523) (w 0xa46148880290eb 0x12473c0430951 0x23a60fd86710d92 0x218a488cb81106d)) (q (w 0x354070813700ba 0x249e0eb8428826f 0x384089813110c5 0x154176486381aa) (w 0x17c1d988ea928b 0x262601e8d6492af 0x28cc24d845316d9 0x12943c2846f08ee))) (q (q (w 0x199420689f288a7 0x26e60898bee931f 0x34624abc11312ad 0x65c68949cf822a) (w 0x21ac0218dbe93b3 0x146c08a88f102b6 0x56c473886a93bb 0x220a435c8f1022a)) (q (w 0x146c493895b0ffa 0x1ff648d88f11b92 0x1ff4085877f1075 0x1a5c43f47fd893a) (w 0x130c43c46978cae 0x60c299845911cf 0x146c42788771106 0x12743fe87750d2e)))) (q (q (q (w 0x37da34bc6550cb2 0x1fcc102827d04be 0x1dd409f8a9b00b2 0x146c0c1870f0d46) (w 0x35c445484290216 0x222c32b81d70efe 0x185424e869710f6 0x7e213ec65900ee)) (q (w 0x1b5438b82b5856a 0x9cc09f86a90d56 0x146c651895a8853 0x255234bc91b11e2) (w 0x215436ac86308b2 0x4c428d885310be 0x4c428d86d48ffb 0x2b2236ac849107e))) (q (q (w 0xe5436c8d6914aa 0x1b1c29989e30f02 0x199c28584590ae2 0x1b5441288931112) (w 0x374068854f0ffa 0x44c28d80d501c2 0x130c34b81310266 0x228409b88548dab)) (q (w 0x4fc2998af90986 0x1dd4351870f0306 0x37b41d9898e826f 0x1bc2b88ae50f7a) (w 0x214c49487750e5a 0x38403b81371126 0x4de36a851b01aa 0x212422c88631111))))))) (q (q (q (q (q (q (w 0x4dc09885330986 0x146c36a870f0eea 0x19546e4827d0522 0x14ca09bc67f0cb2) (w 0x1dd432c84591566 0x146c2a781e713ba 0x60c38084d284fb 0x9f44498ccb1942)) (q (w 0x196408a80e10a9e 0x32844f489a284fb 0x134e28d835d1996 0x1dc32c827d1251) (w 0x7e213ec11509a6 0x1c041b086871cbe 0x114c55487611226 0x15c45728d210766))) (q (q (w 0x142c367872d00de 0x2094449869710a6 0x35407080dd01a2 0x9f408a84d30a36) (w 0x1964494427d8cb2 0x1dc6e484d304fa 0x195409b81150522 0x15c470441378cfe)) (q (w 0xc84188837884fb 0x20e2148c62704e6 0xd645fb4137826e 0x2762188c3890706) (w 0x4dc42643798532 0x1bc2b88428826f 0x129c28c89888853 0x1b6415a4453894a)))) (q (q (q (w 0x128429942b58e32 0xad439b878115ca 0x11640c182730852 0x4da214c57100de) (w 0x11dc25241378c96 0x142e09b880289a7 0x2f72313c4791b89 0x19fe6b58533174e)) (q (w 0x1a1e2b8801f1521 0x109622c82730849 0x1faa34bc07f001d 0x3a8236ac27304ee) (w 0x4645dc47eb8242 0x4ec5828c988233 0x213e4c1813a8ffb 0xa6408a817701ba))) (q (q (w 0x26044788bfa90c7 0x244e09d86a50d46 0x2b020a2c1450e19 0x11ec2fd4927822a) (w 0x260e2f58a1a92ab 0x5022a5c54b0281 0x26a41f249899c8a 0xb6c2f3809a931f)) (q (w 0x1fb42b3409b966e 0x146c433890e8fdb 0x17ac04d4867822a 0xec4286c1150a1a) (w 0xd446d349a3837e 0x26a653b890e86a3 0x227a4ecc3b11179 0x57e0af88a10ada))))) (q (q (q (q (w 0x217c42a856b10b9 0x15ac448485d82be 0x8124eec8931112 0x15bc4d149e3851e) (w 0x20bc0bb88149347 0x27ce2b48d8e93d3 0x1144501c4fb0a69 0x28461308386940f)) (q (w 0x20724f9c9f306b6 0xd7c5084a1b82ee 0x289612f80b09423 0x1b7252ac17d1039) (w 0xa466b58291174e 0x261654c85e31309 0x7666d185e303b1 0x32d2537c1bf1b99))) (q (q (w 0x29de1c4838304de 0x31fa501c4551405 0x18c3f74a9180c6 0x2a5e0318a7e8fdf) (w 0x1d7e48d88f10ebd 0xc8619082690711 0x2a6e31a824b0b41 0x14cc29884ef0fb1)) (q (w 0x2b2622883f8958b 0x91a566c5911ac5 0x1b7453b856906b6 0x45e08b8e2e95d7) (w 0x29da57cc03b1551 0x641ce45698ad2 0x1fb2588c3e507be 0x20e2250c3ab0942)))) (q (q (q (w 0x280c57547ed8a86 0x38406a867495d7 0x179c24f85549627 0x261648d8984893f) (w 0x2c52410c3b11041 0xacc6f34b1588f2 0xb542ad4b1d8762 0x3af216ac99713fe)) (q (w 0x2c9e2c889971236 0x1b2c33380db1679 0x6ac41c4b338d8e 0x36c59e8670966f) (w 0x23c44cb8b1c9677 0x10a62148b18963b 0xb62373c6e704f1 0x127e2f5849f1822))) (q (q (w 0x4544f58ca118a9 0xecc08d49eb8a36 0x14dc26f850e8237 0x2cc0b78167082e) (w 0x105e2d38b9482cf 0x4ea26fc9d50919 0x36d430e453781ca 0x2d6e0dc8e0c967b)) (q (w 0x15f25b6c5711b11 0x614299457d881e 0x12cc59c83ca96df 0x15942b382eb0b4e) (w 0x2d6c14482da96fb 0x2e3e14c80d501c2 0x15942b1805703c1 0xae44a0862083c3)))))) (q (q (q (q (q (w 0x188619580e90a02 0x25060748ca51725 0x210a1c7c38f0b9d 0x1b43f94b9380ee) (w 0x2e5601c814080db 0x1bb25d3c17f0fd1 0x2fd25dcc5470466 0x165c31d4bbb80de)) (q (w 0x642484bd18a3a 0x1e0435680e30282 0x36e25eec777128e 0xcac4314bef8ad6) (w 0x4fc00a813a90c7 0x9a419189cc97eb 0xc4c6b349cd8306 0x2fd433a4bfb8646))) (q (q (w 0x1c4c47b866d1746 0x2942994c0d8e1e 0x342c3518775027e 0x2be409f40a5822a) (w 0x1ab45d182dd17ea 0xfe422b87810e02 0x7ec21b80a50a32 0xe1c191831304ca)) (q (w 0x29608a8c8f0706 0x4fc22b803b13dd 0x2e8c16e851917ea 0x23dc685866d12a2) (w 0x29438787130e2e 0x7ea052c115191e 0x388222bcc9117aa 0x119a02bce5d00ae)))) (q (q (q (w 0x6cc6ab44678652 0x304627683f895f3 0x123401c80190f75 0x306609d81410922) (w 0x99613282671799 0x15fe21b879d0afd 0x1c3a60dc51b03b1 0x27845444c07980e)) (q (w 0x1c3412d8d789513 0x3b8a616c20f03b6 0xc7c1c04c4f8c06 0x19ce1d886728703) (w 0x4b2629c2731bf5 0x147c468412d8182 0x10542da4c5588ee 0xa641a845b587f6))) (q (q (w 0x80c5da869686a3 0x1dc234bc7eb03ae 0x1a8c4c088f11246 0x1fae06e81490d4a) (w 0x248e2808471167d 0x1a125dac40d1d91 0x3ac08e4c598826 0x38d208ec29901b2)) (q (w 0x11d42464c6381b2 0x320e22c8d3498db 0x27fa1e6c43b0799 0x246c2c88dad189a) (w 0x3fe07f8d8893ff 0x357a626c36117e1 0xd8c6da4ca38f5e 0xe5c2bb88e4994b))))) (q (q (q (q (w 0x4ae09584b699c3 0x1a6e16c869b1bb1 0x187a556caad1929 0xc8c65a4ce589e2) (w 0x32e2685ca7719cf 0x13fc6704cb98532 0x35c071867099c3 0x158c12c85b29a27)) (q (w 0x15b45374d178ace 0x1c043c78db694df 0x1bc6d74d198dfa 0x348e2c887029a43) (w 0x2552692c5e3094d 0x287c5f749558c1a 0xfc2693c4710916 0x8d420c81b50052))) (q (q (w 0x39b21f8c9f70a8a 0x3a44cf4d3588ee 0x267e4a389811952 0x3ba654c0d50ccd) (w 0x23ba6a2cba11b4e 0x2b42556c471155a 0x1df249ac623126a 0x2a9c15e85e50bd6)) (q (w 0x1df60c28a86857b 0x2a1e4c088fd1cf5 0x2502553c5e10c3d 0x252c31349418656) (w 0x2cec2b4494b800a 0x19402f8b1c8ad3 0x352e2ea8c6e963b 0x23aa0fccb1b03f1)))) (q (q (q (w 0x14d258dc519075a 0x35a62288d5789f2 0x26a26b5c3c5082d 0x2c1409f49a98532) (w 0x1512582c115142a 0x65450a4d6f8b06 0x50e13981429aff 0x3fa500c31f1401)) (q (w 0x26a6c2c2730ae2 0x186a04dc1bf0762 0x1bd447887d51a4a 0x112c49d4da38dd6) (w 0x5cc09f4daf8a32 0x15720b9c05f038e 0x1a6c2f3878f0486 0x30fc1ad82df0dfa))) (q (q (w 0x16ca0e3c115038a 0xfc09f42df841e 0x10bc6d4455d80be 0x15dc6cf84608d37) (w 0x1d242d185cd0ba2 0xeec39487210f4a 0x129c0df81ed085e 0x2c5423c8d51048a)) (q (w 0x17408a80ef1a8a 0x16c13c41ed80c6 0x19f433886e90226 0xe241c182410dc6) (w 0x5a4180816e80b7 0xc06202839c82df 0x7fa0e4c44d0391 0x104433143bb851a)))))))) (q (q (q (q (q (q (q (w 0x124405e805d00de 0x4ec3f7814102c6 0x37c35586b7132a 0x11362a08c428823) (w 0xa640ba80dd14e5 0x2ec4211854c88c3 0x9846ec44a7813a 0x284460a86e284c3)) (q (w 0x1ca628d8c0e8e43 0x23c46de8b5f0951 0xd746fd4749822a 0x28e12e80a28f4b) (w 0x15b41628d1919e1 0xe5c24542c5837e 0x242c5f885e312f2 0x1ddc3ba89471236))) (q (q (w 0x318429a826f04ce 0x335c28e8b9f0ad6 0x5725afc4590b22 0x35e20aec39507ba) (w 0x2ec62598c2d1682 0xe46380878d0721 0x151c2a4841d1611 0x1cd42ad478d835a)) (q (w 0x2c2a2adc56f15ca 0x13d470c4b098a36 0x2b0422f8c209617 0x2d8c3e44ac18302) (w 0xa7c5ad4b638faa 0x124e2498a7497e3 0x303e1b083630e09 0x18dc3f183910fb9)))) (q (q (q (w 0x1d9e3b388e08723 0x30862b8826b0ba5 0x1d9a61fc3ad1b7d 0x1a52621c51b022a) (w 0x160c6374cf18732 0x1b9637285348b07 0x2aa2051c4470145 0xf2a68cc06500be)) (q (w 0x369202bce5d00ae 0x303a6a2c3b5075e 0x60c0524c0f86ba 0x35e64698978814b) (w 0x122c246801f1489 0x36de6cd800e9b53 0x36e62fc82e3096d 0x14b254dca9b0c71))) (q (q (w 0x36726e2c51d0896 0x1eec2454dc98a82 0x49c1754de781c6 0x60465f4ded8556) (w 0xf9418083e2997f 0x5ae19b816a8603 0x1bd407489d514b1 0xcde3bb89470f02)) (q (w 0x2b4058818d0139 0x275612d85b2813b 0x2b4a6fbc35d070d 0x107c1d44ad38a82) (w 0x104c36e4e0d805e 0x187430f85211c4a 0x1f546b18c370c6e 0x17fc37586f51236))))) (q (q (q (q (w 0x32a60708ca89ac7 0x21423afc51b0ebd 0x7f4428c2fd045a 0x346e0be8d1a83fb) (w 0x33ea041c08313c5 0x23c425484a30bce 0xf0c72649e3932e 0x2d3412d82ee8787)) (q (w 0xbf45e74e1983b6 0x388406488dc9c43 0x30446e4e21818a 0x17ec1818305179e) (w 0x388615185411c42 0x38be44583251051 0x6bc2a3823714cd 0x38842a081db042a))) (q (q (w 0xa8c06082ea9c6b 0x8dc1664e3f9c6a 0x852722c1af0a8e 0x159471f8e4516ee) (w 0xa8c2a08e211c6a 0x332457784e49c43 0xf0c0074e358366 0x39142a4803315de)) (q (w 0x38841518541035e 0x3c1518de29c7f 0xa8c2a08e351c42 0x26cc6b784009c6b) (w 0xbbc18285fb08f6 0xa8c2b083cb00aa 0x15045fc8c67042a 0x2c0a182c5a71c6a)))) (q (q (q (w 0x2c0e0ef85618b3e 0x150471083050ace 0x2c0c2b243059c6a 0x2c0e71a8e210a82) (w 0x6bc72284950a91 0x2d04323836f0bf6 0x159c02a8e1905de 0xa8c2a0856103be)) (q (w 0x12565818e351c42 0xc141e18cc9001d 0x38842a08b03092a 0x15047108560860b) (w 0x15861e48e4c892b 0x100419d85a70b19 0x2c341d282cd0a8e 0xcee2a0800f0066))) (q (q (w 0x274419d859f0a91 0x158c0ed8e3f042a 0x125471082a30ace 0xcee2a083050ac2) (w 0x76c5a886290b19 0x274423f82150bf6 0x2bbc1d282cd0802 0x3c0d985490a8e)) (q (w 0x125471082a31c7e 0xf141e085410ac2 0x295a166c3050676 0x2c8c568430588fe) (w 0x184c1ff85b28677 0x99c13783668783 0x167e0d78d10892b 0x18a61b486a70ddd)))))) (q (q (q (q (q (w 0x16ae2d589550801 0xa8c58b878306e5 0x203c03b881086e7 0x215c03b88588ddf) (w 0x295e5c9884092ab 0x191e2fd864705dd 0x2c0e42d8cd1117d 0x17b633480e90bd9)) (q (w 0x151258bc79d0af9 0x19a44154b239366 0x21b6453886d1172 0x215c4308669103d) (w 0x22dc23889408cd3 0x2d4645688cb1062 0x26cc6638cab18dd 0x77c3a18b389957))) (q (q (w 0x394420474380aa 0x2c8c21f8cc69673 0x31ba21fc5411366 0x2db220fc423083e) (w 0x27b45c38ae30e62 0x2b2211c80d102e 0x163c4028423175e 0x1cc64eb8b408847)) (q (w 0x25e24ebc2a90201 0xe0c31182410812 0x2b8e6488bd50712 0x89e30f82f3044d) (w 0x26e45544b238c36 0x74c55e4b878fde 0x2bbc65387730aca 0xb6a3b9c5410356)))) (q (q (q (w 0x12425d7c2d91d5a 0x15fc2e54ca79bce 0x23841258c368aff 0x5360a6848e9993) (w 0x18a2083c10715f1 0x15bc410436b86d6 0x20862b58d228c53 0x2c9a2f6c32b0bd9)) (q (w 0x10742da4af98ad6 0x2c9e1d68dae8b6b 0x39f239cc56b0e71 0x101c283427184e2) (w 0x26e2b7809a880f 0x5ca283c0df1245 0x1bc58e41738222 0x996132826c9247))) (q (q (w 0xa42136c17d15d5 0x2ae4543429182fa 0x23f41ca84891cf2 0x8e40b74ab9863e) (w 0x1dc4254239998a 0x2c761558db695d7 0x6ac69c8adf0775 0x212a1ddc54118ce)) (q (w 0x344623880771a92 0x150474781ab1d25 0x1e9c7218a9a9a47 0xac2eb82068f4f) (w 0x6ac69187730a8e 0xeee1dd85411d1e 0x26422ebce590f4d 0x134430f4773841e))))) (q (q (q (q (w 0x276c25247a78c02 0x2a6461a87dd0262 0x3ada4c8c51b0b22 0x2a6e0a0813f0222) (w 0x147460b83f91a32 0x35262288e1c9a73 0x17c1448be11939 0x28cc1fc8a9b00ca)) (q (w 0x13cc27584f50306 0x19d475b8dfe97c3 0x36be54d806500be 0x36de0c1811518ad) (w 0x24826f3c36905cd 0xe842a449218656 0x204c7428d1c9bff 0x5c40c8818d111e))) (q (q (w 0x59e454885b02ce 0x64617a82f305b1 0x35bc20083c7082d 0x177c72042f38a82) (w 0x129217ac17506ba 0xf1e08a8c950d36 0x2fdc6c78ce7070d 0x1c644dc89091a26)) (q (w 0x38c09e44178d5a 0x34640fd45df80c6 0xaa473982148d37 0x2c3c09e49098bee) (w 0x339e2b58186961f 0x127e1ae849f0ed9 0xe4268ec42118dd 0x345a6b7c1bf0b22)))) (q (q (q (w 0x15b45bf4d8f8796 0x2c1fe848496ff 0x33762fa8cdd13ee 0x2df270ec55312b5) (w 0x12a5bec1d713f2 0x34ec22089f91762 0xaa448387630506 0xa0e0eb86530bee)) (q (w 0x1a8c35687810ebd 0x241e2028a448ec7 0x30a41fd80090685 0x5aa4fcc5411a2e) (w 0xfec1ff85af0a1e 0x34ee08b8e5e82d7 0x114a710c3cb1851 0x327409f8bbf01ae))) (q (q (w 0x60c08a84710bbe 0x45428d82c488a7 0x38d61668838858b 0x151c70681a702dd) (w 0x38fe2a0823918de 0x33a452184a11b19 0x36366cf8ac49487 0x123423984751b49)) (q (w 0x11cc0e44e438922 0x391e06f8c189c8b 0x50246dc06f11b5 0x355a548c13b1522) (w 0x146428a83f90fb2 0x146c6644d579c1e 0x1c0e5ac87029993 0x2faa707c1831789))))))) (q (q (q (w 0x146c6f94beb875a 0xc4c14f8cb69c93 0x25446068d569c97 0xdb438b81c3181b) (w 0x60c08a82671bb2 0x45460687168387 0x10e608a843886db 0x23dc4788b5505b1)) (q (w 0x2b3c3838cc696ab 0x7dc6ef81b7032a 0x1c1e03789e113fa 0x19c422b8d0b048d) (w 0x4fc06b805f1a32 0x1c6435688fd193a 0x91e53a87810eee 0x342c3d884f90db9))) (q (q (w 0x115e0c187130ef2 0x1c3c38b89510ebd 0x6660cc89cc8ebf 0x5f419284fd1509) (w 0x17ac4a18bb2939b 0x30a204dc09b0bd2 0x122a4a1c04b16d2 0x2822542c4f508e2)) (w 0x504c7770bc6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,93702598165064096694992915),(3,220453289377796),(17,128450877253388956818538501),(18,7674638256168252850309),(22,98967322140813),(34,125730867955240634914242567),(37,963883583378350217),(41,104465887043719),(43,9408924972110023606472),(45,29233155003406809704853298819714185436689856610308),(54,7822068051783578886153),(59,16979255381),(65,1085460430070161553),(67,314470926228392185669124931588),(72,8486204919017993052181),(73,15089778950056423038980),(77,257522661221276443965124845590),(78,4219246330294658315468693994274948),(80,131404123218092),(81,16040190086),(82,309514329482496960372060397585),(83,127006949040225),(90,1842034374364053553),(91,38388006967746290789048373),(92,38388006895679902000422967),(94,12544200348019135275027),(95,124824616366432827151122451),(101,100067639189659),(103,8707881132868618485957),(109,1823973793681547270),(118,129661980063560699528552469),(119,25389360799403214108672004),(120,86321931657350),(124,116556688949312),(125,815247201072816281),(126,689132662241525788),(127,2292184663456931848695686485114912),(128,105015844151461),(131,14295670917),(139,1787976884513071108),(140,11437373169107428777991),(141,215423632351545000857203523588),(142,6287759928510736227634058669236230),(149,549710364954037452123342520454),(150,963853893275656326),(154,279805883643345844957060694033),(155,9335092931777203462169),(156,227806659927586938473215590408),(161,89464680079549715785760804),(162,8523251546599871226009),(164,10330469431197724491796),(166,25692699239116721896062996),(168,1270067325613342747),(170,66497856896835771314626700),(173,15237433991081509568534),(174,911193688549523680968172937225),(175,1080990367828746281),(178,93091826302137192954470420),(179,12656010373198572630300859589953681632611370010283948506685478),(181,343044341228471325194626584726679651041428),(183,5111711971772587458231506138464396),(185,31132533327436932286980103),(188,4169401060404111065105),(189,12986944727638283100177),(195,92915712581717),(200,1396149423549374486),(204,2535558721303479567159450054754309),(208,1747425245675167748),(224,108202698242201285109817351),(225,2535581004224998450827180892348441),(227,2089328375840462830992616904319001),(228,307043285439372167850207289372),(230,17114652879),(236,4685981958111276752969),(240,8781690634856698331304),(244,1072075721353374567144484126761),(245,28412966877248819520938009),(246,10160523287737198726729345595437859584187582927135378358926605049237995529),(252,257506036793989633953746829320),(253,217707194990636),(254,7047507509406495703176),(262,14093884496541143916583),(272,240188780329932567419241570324),(274,11363685274753373192237),(275,63140865403074276630440289066939695132),(280,1062976518337495208),(284,5111761502976050173715964948095124),(291,1393950398656767851578980723047804377273384964),(296,4868293345967529398097962876371080),(304,96717644530288697423503385),(306,2271852729299684337516471925555249),(310,7140200496266264110435793509998621),(312,31434469571377318393446417),(318,99136086532888357612363801),(320,106115355779217),(321,8855477593009661829289),(324,1787959290313760772),(328,58492522500080392654285608421251424285),(345,12618036865012607426579),(346,8782540869556344792471200375939080),(350,37782326446705681499455508),(352,981902380739747991),(354,314470925933356879279032705049),(358,15503646901),(361,7379400274594278998037),(362,1022571721747150195295640870967),(367,1144046262788145325),(368,1126024165952250003),(377,1085494518420635783),(378,314473646274561299195126587417),(380,155039394127890),(381,126035017979635242799349786),(384,812186592599899355134134648836),(386,1139534965237276850),(387,11363433067675876753413),(388,124258908332187),(392,122113314269277611589181472),(400,11806208965891655467037),(407,37479061875055253954797596),(408,37478951172067865758367772),(411,13023838211936069525533),(413,279794096136858633875023380488),(414,139100905914525),(417,76171182090807096301387908),(418,1843264),(420,139100905971886),(422,139103053660317),(424,26296424243129542303227924),(434,4648867771589669011500),(435,4648863265240792809516),(436,106115691372716),(437,106115691372725),(438,53337808911873974398702570825924681734),(439,140200551833772),(440,139650863194294),(441,864791745917010068),(442,129755862302857),(444,51509349549918677013035279974718914564),(445,124807321936022),(448,11806479192865823432752),(455,11843318662559812943920),(456,314473646274736963220564008998),(476,255041944849045820856086970372),(477,76171219006813241588752553),(478,54504960150234700186573878032471719961),(479,8523404684932469547160),(480,76776087835077566113726638),(481,1040455772226904199),(483,56826565848440230270574403359164538886),(486,1035942826683719814),(487,314465182133603519358027694100),(490,7748766872050630666602952947908646),(491,702645111263600673),(492,257520848017045989605989679112),(493,12618144956902162473030),(501,1062960026334036105),(504,5111761499650803220531328954204325),(508,224306412503116),(515,37480131907821365780660252),(520,1062180362136924143384868921369),(523,71947000788486286987382497846445211673),(527,15503827085),(529,179611154695478739396810769494402772123636977503879192),(530,279803768797938281253037219872),(532,2292152471877090238220027570757657),(534,115465402853049207104331808),(536,38386973832974677137874969),(537,4169450589554852831249),(539,224854020571180),(540,11843201538727830822919),(543,571994192466255513928947007620),(550,15973802110),(553,56830176147063263709815998425860481049),(555,571695147906763230712952546353223576248345),(560,19647332235249081842376729),(562,33853465129440271045066768),(563,11363757328498919055401),(574,124258572869796),(585,279803768724151291762180300820),(586,38085332574790091650023473),(591,21103725755664602682581972468791435286),(592,767592648161374726387134816306),(595,774709306331340932),(617,1540282755714834454),(621,1878030185027371028),(622,71939609626716073085943942),(623,102770058275970783923052564),(624,1148544910854815913),(625,117661972979867),(626,99517748904069),(642,279807698323500492044639010848),(643,37782141979249549630447638),(644,38387195225417763256680495),(645,1139537711398584407),(646,31435871731111196889497625),(648,38388006873149807557795872),(649,9372026980361433440425),(657,4649011904371877331020),(667,10330559516384881221654),(671,27112816739),(673,139102516584605),(677,257515709381291294091886362632),(680,3468379716618840866835),(684,1000293939306747561356342763552),(685,2292184663154700393794776561139737),(686,10330505465492771381255),(687,76171182090802696644034728),(688,1040455773166428295),(692,3568500366792677371036626714255007099146878982),(702,1639371844329447468),(703,61147003104704681136526135748672733228),(705,132506654974148),(719,1017926228882399405),(725,77077839584555616085573810),(728,131957436235919),(730,76775681912113108056670382),(735,28412966809682178847457300),(747,1010274529158620955365293539404),(749,279807698175895012607363776544),(751,10330559509787341668357),(758,68725181423645),(760,15790975927630359339028),(770,122113314206227216940310560),(775,1253472),(779,37782068178780599597047837),(784,37783433354946639397535773),(787,1540282755446136851),(788,99135717629532080812924953),(793,8762315419703491873508791253598240),(798,1148549311787319474),(799,10957834394281592782856),(803,631421661692140092147467862166),(817,2804229396311381688324),(818,213856219611140),(819,216055242866692),(820,76170148811899393718763560),(821,1445708812874547232),(822,3449113),(823,213858904293420),(824,222652312633348),(825,279805582297442755326731616278),(826,224851335888900),(827,864776896871931929),(828,13614165527149926465544),(829,79171347292193),(830,216057927548972),(831,980554901272057160655507292189),(832,11843318661460032880688),(833,127006949040254),(834,29017651170518961356374044),(835,34155733401252737667211269),(837,3318025),(838,3318029),(839,13208377720165357969481),(841,216060075294796),(842,732948758678933967724783665156),(843,1040432130579267737),(844,13208337187768711176199),(845,22065036237469306539098121),(846,3252503),(847,954875284611965065),(848,3318039),(851,106115557138606),(853,3514649),(854,3547417),(855,3219739),(858,3318043),(859,3514653),(860,3547421),(862,38388006967742993730805780),(863,3350817),(865,3252517),(868,3252519),(870,3350823),(873,11363577184513824161817),(874,756683909819277361),(876,3547433),(877,220458121805900),(878,222657145061452),(879,8523296573793340145704),(880,1396149423549374502),(881,222105241501740),(882,29319845686869884097708052),(883,33852062992223840661471248),(886,1062973768954380456),(887,1139528367697231896),(888,139653077254168),(890,3547445),(891,127007888580741),(893,1747420847360221188),(896,3547447),(897,487303126885849985666127102890798314111020),(898,19345063877848428137775132),(899,127247965378616271093178393),(901,2109625634075198725154377962881032),(902,1040435979809554582),(908,3547457),(909,3252549),(911,3219781),(912,53171695937605381092073609553877737504),(913,3318085),(915,3252585),(916,38388006895682650913603616),(920,76776087835077566113988807),(921,3481929),(922,2941257),(924,314470925933311839435676106760),(925,27381252195),(926,2072702),(927,3800421137435417001991),(928,1896082519909613618),(929,1148544911928647815),(930,4612068869479718101021),(932,124830114288837714772418585),(934,8892371099299224060073),(935,19647258394216945212899348),(937,762589200042650530363560067078),(939,11806479192864883712025),(941,314474552673922235021151223861),(943,11843381705806361255968),(945,10367642179909597126688),(946,122113314269304000203890720),(947,38388006882169101574660118),(950,2231322579062905063612209149960214),(952,12618036865013211799574),(953,1135012671898640540),(958,11806353092076122742801),(959,1040449173949063318),(961,1148518522240204950),(962,119998505593084561550655492),(963,824258248953725061),(964,2576175538829538314154138227048489),(965,69823804974946435258982551),(966,1135039062660685957),(967,3481959),(969,1148544910854791318),(970,38387564205347329960124464),(971,46734076452885),(973,4575283472122610548780),(975,10330424401798990340103),(977,12987016787981905371153),(978,314474553079777614144219832368),(979,1711436584253612092),(983,3481969),(984,106389641527147772022104089),(987,1860053722890649650),(988,103366241173637),(989,3136320334185749331972),(990,99136086640987943144554504),(991,27808430103891370167140360),(992,3579051193653321211912),(993,15384967400829514850324),(994,4612100396326377136148),(995,869298093987987519),(997,562997787881807901),(998,1720444883154198590),(1003,3137877),(1004,1837530776884428881),(1013,255041944922882352690147565590),(1014,139102516387892),(1015,10330361346456203501573),(1016,314474552489432276284576596023),(1022,18135916674775919785852948),(1027,810733705034899477),(1040,108203546837467422681391177),(1063,18135842874288826065534996),(1064,12819341489),(1070,1080990367829262441),(1073,37782510923150869070585881),(1074,29319919527918515348176916),(1075,2576106206328213556594696803000340),(1076,1387141674538803220),(1077,8376949633909195151582347344945156),(1078,76170222797047273213313074),(1079,12618613329614141186070),(1080,124830113842983000930181145),(1081,1135039063399170237),(1082,38387564029689350561570836),(1086,279796513545776008663348224020),(1127,115464222261428487545389103),(1128,12618036868861838114889),(1129,12618036870511105556559),(1130,10330505457795518857223),(1131,8117414153834476961820),(1132,2892057),(1133,240188780772654411993527296020),(1134,104465887043734),(1135,1035927981732978822),(1136,1720444885033271358),(1137,1540282755446382614),(1138,114860497212369227316109380),(1139,117110202761270),(1140,551308944065778174971501659423508327874564),(1141,28412966809682178847457288),(1142,11363577188362718978073),(1143,11363577188362450542617),(1144,3383639),(1145,1481735960290443286),(1146,255044061059611549399232200712),(1147,3383607),(1148,314465182133603519358027825172),(1149,25691961310803128658108438),(1150,3416445),(1151,37783101264009320020279328),(1152,19647332235236435579535368),(1153,38388006945224996063715360),(1154,96725429056282854917668884),(1155,3320778767723322187780),(1156,1085468127524143273),(1157,14093884496544566927422),(1158,66498963579883003948712076),(1159,84628017435285879810891796),(1160,1080956279209861169),(1161,232759023736076107084845989908),(1162,1540282755446104086),(1163,12544348973408069525524),(1164,99516071190662),(1165,3383679),(1166,1843224),(1167,309521886228302930912586989648),(1168,11363757328498918924313),(1169,8376892688969767052955845499494409),(1170,8322285632),(1171,84628386433217748785111057),(1172,105558754000960),(1173,5637734424),(1174,10268442696),(1175,6443040792),(1176,69520245214845787398537369),(1177,31133234447846165530722324),(1178,309519165960660268824102510624),(1179,8456732736),(1180,33854018585810625662386222),(1181,29319919505397767626555414),(1182,3137889),(1183,1724931989905735712),(1184,4612068869479248314397),(1185,571996610354788228586070671497),(1186,896320791733649543),(1187,3416405),(1188,5756068766866458976280),(1189,6937351638104415681138693719261203),(1190,29319919527919614859722784),(1191,3137845),(1192,3514721),(1193,29319919527907518755242016),(1194,1139528367697362984),(1195,3468379739159299039239),(1196,3449173),(1197,115465033918161135642271766),(1198,1873550777474744352),(1199,2072640),(1200,1927609368179343420),(1201,14093884498192558989367),(1202,3137857),(1203,6287858957367055425590093871939606),(1204,1445689568937787430),(1205,38385793097219529056239648),(1206,815247201408360596),(1207,86321931657268),(1208,29319661241973535297241117),(1209,11363577185613537116185),(1210,14130714927699797540944),(1211,1855536379099480096),(1212,3320765255823988736044),(1213,968374537145360519),(1214,103366241001619),(1215,117110136283270),(1216,3416373),(1217,12618144956902162350131),(1218,1022593785491953435013056020567),(1219,25692699239112873404039188),(1220,18135842811238431282331656),(1221,10268360776),(1222,1535780805421957152),(1223,257515709381291294091886379016),(1224,21103969166862767283573406774688161813),(1225,29319845709414273399390228),(1226,3514709),(1227,3383655),(1228,108203546882508916916019270),(1229,9335052421375286984858),(1230,13825794191),(1231,15384967400829850394653),(1232,314474553079777614144353992736),(1233,3800421132487614603289),(1234,703187724824897537175839735820),(1235,100615582834820),(1236,215423631761244696245591810068),(1237,762589200042668544762002423814),(1238,215421214167891416914290016281),(1239,1715904446934171668),(1240,37783433305389451108917273),(1241,119861063303365),(1242,14020097521897922011165),(1243,89464679944432381115809817),(1244,10330568516987066195975),(1245,38388006895667805359087654),(1246,8855455092055700259016),(1247,11437553318590417354790),(1248,1855518784765788192),(1249,869298093920936096),(1250,1144046262788145329),(1251,4612235510912603635741),(1252,2531625),(1253,13208364209916567248966),(1254,4612122911576070422557),(1255,945889557857517472536567668761),(1256,1017933926738911410),(1257,1400688211777126460),(1258,1144046262788145343),(1259,860288146155643045),(1260,8486511133005321936967),(1261,3449175),(1262,8855473093258928529472),(1263,1724930340168548422),(1264,3449161),(1265,8377363106487111451337596602859560),(1266,257520848017045989606123896840),(1267,257520848090832965900962103304),(1268,8486204919017993150497),(1269,38387195238940657437827097),(1270,900803498021822473),(1271,3320765255821304053764),(1272,2140029502323630850052),(1273,122113313990048935858929693),(1274,3320792278522472734724),(1275,1135039062660972740),(1276,5152356033651396646854040734843048),(1277,1139534964834345129),(1278,3449129),(1279,68625107374388231244060619943562633286),(1280,37781330218939061262123040),(1281,12987016787980898795549),(1282,279805582297442758076450619465),(1283,12986944719391476154397),(1284,1589839394113216572),(1285,37783433305411993916112928),(1286,37783433305410893599178784),(1287,1253462),(1288,11806488200064071442464),(1289,9298240001319292731525),(1290,1387141674270367780),(1291,178676679950412),(1292,100617461989524),(1293,85768416796697),(1294,12544348967910376710169),(1295,2793801),(1296,1017908634884292744),(1297,99517816225964),(1298,7674566190327676338225),(1299,38388006841633956350369812),(1300,14351814601070975533060),(1301,1396149973036736550),(1302,106115020243117),(1303,38387896215219308503482400),(1304,1135031363059392648),(1305,217709342736460),(1306,1253460),(1307,99516339626118),(1308,1126024165750956215),(1309,1724931989905834064),(1310,111229698309275175898185797),(1311,3514711),(1312,2810167),(1313,38386042418287129646303265330078859284),(1314,3320765255824928448516),(1315,1581168),(1316,15200680120022714261529),(1317,38386973855493775927328800),(1318,12101573059248096878609),(1319,26297272802364132197343252),(1320,38388006895679902000398401),(1321,11437553318590417379366),(1322,85768417058849),(1323,16980295892),(1324,12544222866021097578525),(1325,4612100396326712680473),(1326,1711437685778513980),(1327,14020088513050473570349),(1328,37782916796576829731733536),(1329,1589806406750928928),(1330,29319919527907518889558048),(1331,103366375415972),(1332,37783433354950489835978820),(1333,37783433354950489835978772),(1334,1974398),(1335,124826276857168573564903465),(1336,1589806406616612896),(1337,19647332235247982129446932),(1338,12987016787981905764384),(1339,122113314206227216806109216),(1340,103366375415941),(1341,140204578291884),(1342,37783433354935644281241632),(1343,10330415389651463372805),(1344,15503769639),(1345,28412966809694825110355993),(1346,12544348973408069525572),(1347,15385147558008749203492),(1348,127243611915489679723798545),(1349,1441249191900184608),(1350,3121433),(1351,3514697),(1352,123622995624112820179902484),(1353,257515709381291302889053274120),(1354,279803768023161519357078847496),(1355,10330415394599735599109),(1356,14093884496544566927454),(1357,123622995615113317506555912),(1358,810733700538114069),(1359,1873612350461542432),(1360,31133160660864922755940356),(1361,68310359903299754909147156),(1362,114860497212360430753120276),(1363,1711436584522055740),(1364,218254266122244),(1365,4584134092311321270224813182828564),(1366,26297272838395678129823769),(1367,1253448),(1368,8782540868951955669640180626825224),(1369,105559626096665),(1370,12544348966810663755796),(1371,140203236188335),(1372,126035128763687424691183637),(1373,2629913),(1374,103915996954781),(1375,1445673074249875476),(1376,34155733495824480477560849),(1377,314474553079782138635239276582),(1378,123323420617480157859676189),(1379,591805162583386717836973244550),(1380,15052980062794308763721),(1381,7084401004151520624668),(1382,14093884491596093415511),(1383,15503769766),(1384,11806425149670160670752),(1385,139103724478633),(1386,117657945956485),(1387,4612194975767178092576),(1388,4132561606655657492524),(1389,14020088513049064480837),(1390,4132561614353581309996),(1391,1040433780048076967),(1392,12581147876616525348872),(1393,63144820480369490933441471402379542560),(1394,99136086609449551411879961),(1395,9371594577066536345673),(1396,1711436584052219964),(1397,8322211925),(1398,103366240927878),(1399,1017930077441392789),(1400,128452537793668148296753200),(1401,118209782145156),(1402,1974336),(1403,15385147558010427047996),(1404,124826276857168573095288894),(1405,15502729255),(1406,279807093712985204193264795680),(1407,8456732784),(1408,10846928735012546469897),(1409,7464521013068716198425680304275521),(1410,215419702752330945951726510088),(1411,124258572673188),(1412,38386973855493776128262164),(1413,37782510954693660795731988),(1414,108312969494662),(1415,1481698022776799240),(1416,812186592599899358982828531782),(1417,1842001386330562566),(1418,1540282755445891091),(1419,1837530227933749292),(1420,279803768023161519357078741012),(1421,240186664672854735527751106568),(1422,8523301086196242129030),(1423,38388006841633956014825497),(1424,15237582613718174720022),(1425,7707625171273088093589446913802268),(1426,900799097895395409),(1427,3579060206902842753046),(1428,19647258394216945212899336),(1429,1265547233580154912),(1430,756683907134595081),(1431,29319845686869884097691656),(1432,139103388934308),(1433,730469250679116152126979588102),(1434,12987070831177568067609),(1435,11342749748),(1436,116551789518869),(1437,1002816059321899812604786917382),(1438,7707625171273862973942379900780590),(1439,27808430166941764950343700),(1440,1144046262788087982),(1441,2089024),(1442,1032256),(1443,1744982),(1444,7748194942240954539450896461865004),(1445,255041945254959768216600231956),(1446,130857387352239),(1447,106389641590200916993515552),(1448,623994323245169848737755209778),(1449,139652271947848),(1450,15237402456538739040278),(1451,11843025890646184722440),(1452,34156250045217882449068076),(1453,17531453724441157293981700),(1454,100617259638807),(1455,21103786600415720059603590175472992288),(1456,15385147558008749203476),(1457,115154243070420634778779670),(1458,1035945576267300947),(1459,8855401035659521876039),(1460,127008760733831),(1461,124807187701924),(1462,111225344864155832655675433),(1463,12986944728737795022865),(1464,124806717800596),(1465,15348186522466875359270),(1466,108202919607636519171989542),(1467,131403921899695),(1468,100617462079638),(1469,38387453479834795660148768),(1470,72846304045457594635387049),(1471,111225861386506744732450857),(1472,1080943079768596521),(1473,1148518522441531542),(1474,8855301943827497287845),(1475,983009019209883096316450643986),(1476,314470925933311840535187865622),(1477,38388006850642804537008153),(1478,954848893111279751),(1479,8052884153005523859052699559600149),(1480,8855337958878606925848),(1481,16980295765),(1482,10330320810210863775751),(1483,1720444885033402430),(1484,9298059818841827450941),(1485,3173083187703512612868),(1486,15053115174632360198220),(1487,4685909893919564873760),(1488,1396163717401862163),(1489,1396149973036507155),(1490,1531277205727518788),(1491,79169199546393),(1492,12987079838376621940768),(1493,12986944727637813633041),(1494,1396161518378606614),(1495,767611684168060962188527058950),(1496,76775645023134057957351590),(1497,108202698242201285109932073),(1498,12101532537847171063878),(1499,1391626030229389320),(1500,1062973768954347661),(1501,13023730101353877544982),(1502,12987016787981436035104),(1503,10330505466592283009046),(1504,106113677893648),(1505,968374535333232772),(1506,12987070831176964505632),(1507,1711436584052031547),(1508,1720444884831576111),(1509,119996218021148796307800068),(1510,33853243727977340482420752),(1511,103366375415956),(1512,14093884491595690663998),(1513,940931148534558564588571697184),(1514,1711436584052072507),(1515,10330559509787811454981),(1516,869298644079050780),(1517,1139516820879220884),(1518,13023815693936053395461),(1519,1139516820879220900),(1520,5679314877500750686332127197716505),(1521,1720444882952609847),(1522,1071983720075550921),(1523,99135754491495030974652441),(1524,11806488233050628382752),(1525,99135754568063921825587208),(1526,25389360799404313821626372),(1527,99136086636478846428848196),(1528,16624611785777595736539140),(1529,309514329408786528776199782420),(1530,1261025489527685125),(1531,1819489987478298665),(1532,1085494518957400239),(1533,314474552415622775944287592494),(1534,21762140573662811898560516),(1535,19647332235236435579551764),(1536,591805162583386717836973244549),(1537,1589840494832894014),(1538,959372835784401053),(1539,1445725307562344510),(1540,89464347903039054343880711),(1541,15348159500319019548710),(1543,38385719337267581029810204),(1544,15053106167432971141196),(1545,1616826354777866278),(1546,1824027674583752780),(1547,1783495277937418316),(1548,6896712539471997906047565113270292),(1549,4685981958111478079561),(1550,257506036793998641153001570312),(1551,12987070831177568526368),(1552,111225344855139287552073769),(1553,222854899623056136559195734025),(1554,869294244891959444),(1555,38385793119740276307787798),(1556,8523413684433464918150),(1557,38386973832963681350451225),(1558,127005875363990),(1559,29319919527918515347783700),(1560,1860056473280561214),(1561,126452360945775),(1562,38387896273767753061204000),(1563,1720444885033402462),(1564,959366238379032733),(1565,1144046262788169902),(1566,15053002578593220976646),(1567,846789373845033079410140831769),(1568,139100369002632),(1569,38388006895679900456771609),(1570,140203706343650),(1571,14020088513050138124341),(1572,12987016787982040137801),(1573,12986944728737324933137),(1574,1720444884026351671),(1575,4612240023311276949550),(1576,314474553079800153585719410768),(1577,314474553079777614144354091049),(1578,12618144960200965808201),(1579,29319919527919614859411478),(1580,32946770778245046251143196),(1581,37782510954692559136620573),(1582,131404995559591),(1583,14093884491596093440062),(1584,279807698175895011507852148768),(1585,1787975784867209222),(1586,27203708975707367282163756),(1587,132506319233197),(1588,29319661241973536102719517),(1589,130857387704417),(1590,1531274456545263635),(1591,15839584452),(1592,15503753325),(1593,15503040581),(1594,15385624957713340080188),(1595,117110136520837),(1596,127006882062471),(1597,15973802081),(1598,14093884491595489370191),(1599,1842020078028251140),(1600,6936816844380297962602180143947780),(1601,106390084321065883868069917),(1602,38386973832974677137874966),(1603,99517748977797),(1604,626465972009548977187404972164),(1605,100617462063261),(1606,29319919527921814218211350),(1607,4612122917624860639254),(1608,114859759342597481028755488),(1609,1531276106215890964),(1610,12617964804669589348377),(1611,137454457340082),(1612,1387141674270367764),(1613,12986944727638283100185),(1614,10330613566177009647636),(1615,12544222866020157857817),(1616,103670074941846170930438166),(1617,8620331124837915860719091705299020),(1618,2576175538829759688598220207243319),(1619,841827035144207538489986850822),(1620,1769943792292634630),(1621,69823509822540954612334724),(1622,1950091627557437460),(1623,26297162157915840696205332),(1624,13023838211936606199833),(1625,11843246591219194896409),(1626,1819489987813892140),(1627,19647332235249081641074710),(1628,37781330218940160975044630),(1629,1544801748974714930),(1630,93091900179186579986096153),(1631,10330613570575056158737),(1632,115457101809195093984813111),(1633,12987016787982039588881),(1634,138554573168781),(1635,15503753380),(1636,14093884498192760496175),(1637,11437553318590417379350),(1638,93696436884977388666396697),(1639,111225344864159680946511889),(1640,111225344864159681416273961),(1641,15680241429891399680048),(1642,9335070433023742091433),(1643,38387453493361538668937248),(1644,959375034673414308),(1645,11806353092076257116189),(1646,623994323245169878979963158696),(1647,1040432130579267720),(1648,114860497212371975625351241),(1649,1040432131183288470),(1650,14020088513048997437500),(1651,6235508460302409310281),(1652,11474266673745844420628),(1653,124259109470357),(1654,96718677692073663508422681),(1655,26297272815874931079487513),(1656,49187358565163374123765973602665807880),(1657,51509674085803495879067913687473897476),(1658,100617461899397),(1659,1837528577726980174),(1660,38386715538020300621275180),(1661,7261830578286269596025549368918039),(1662,127006882062505),(1663,110513804173376),(1664,959367338091905181),(1665,38388006954232195318456352),(1666,83569393803297),(1667,1842018980395655174),(1668,15385147560759206117436),(1670,2793783),(1671,14020088513049064284205),(1672,47834460495901),(1673,1824004580007124998),(1674,15385147558008279416877),(1675,9372026980363782439110),(1676,1787969185918369801),(1677,4612235510914549817373),(1678,127008425746628),(1679,279805884528888644087987830792),(1680,84627943648308485461057558),(1681,8523350635138126258308),(1682,1540298698364862486),(1683,279805582112943788293202976836),(1684,116010624778388),(1685,139103388999853),(1686,1585355586030764112),(1687,11474446838077608960055),(1688,68310360011387797246804053),(1689,14093884498193632993367),(1690,124826203002631686776643639),(1691,1825632291588037682010163356295174),(1692,3122277207355499577213791369389434111032238098),(1693,279800745155142597782351831044),(1694,8523413693230765883526),(1695,1337599329254555670),(1696,140203907670242),(1697,9408879933363091505321),(1698,31133160651856074234175506),(1699,4612122914324513988628),(1700,12986944723789791436832),(1701,132507192058052),(1702,1837521980522930254),(1703,6896328775943940990410314177626116),(1704,1396163716931960851),(1705,15385147574503101579341),(1706,7424129475846127265390361259204661),(1707,123323420671532149682921504),(1708,139652338819167),(1709,85771571437601),(1710,13577312602188096593959),(1711,7464233777429770646554098381996108),(1712,38387564200849228427763744),(1713,765085332285319236583472726060),(1714,30830486416546749686530052),(1715,38386900045993434027507756),(1716,12987070831176427577376),(1717,132506655056079),(1718,14294892568),(1719,314473646385417427662821318697),(1720,116556554960980),(1721,131948912214040),(1722,30829305680793252013326340),(1723,1445688469291941924),(1724,56826586148181901351099326660969087020),(1725,210469454010749894714980565017),(1726,126454105686088),(1727,1387199398966386741),(1728,130857387352233),(1729,17531416839961858464342022),(1730,279807697917532493240246542368),(1731,2576145827361938038853907807453232),(1732,111225344864159682557190192),(1733,3579078225700204052500),(1734,8276203673190637081293222075170845),(1735,628946084029563750630406291590),(1736,626465972009548977187404972167),(1737,96768366002309),(1738,7822122094977765023765),(1739,954848886466486293),(1740,129755526832261),(1741,127007083274373),(1742,1040455773166313607),(1743,1783478785128718412),(1744,855784546058444950),(1745,93394131737687874263891990),(1746,27203967239142594794635270),(1747,11437373172956055117849),(1748,841827035328706507723680350280),(1749,11843273613917410631702),(1750,14093884498193834369086),(1751,123622995615123214654767129),(1752,12544848909800682725396),(1753,1873550777609060432),(1754,37783101318059662709833774),(1755,240188780772717484930513690649),(1756,8191322751510859112615),(1757,6247205010708643570906818345869332),(1758,15237433991081509568537),(1759,103367843486942513972305945),(1760,954875284611965077),(1761,103374594950219900188172295),(1762,12987079838376689000521),(1763,56494056017969720086927536568496480277),(1764,127008022798471),(1765,123708884181126),(1766,124826276857169123925016614),(1767,1842007985816510510),(1768,97020982960991158001016894),(1769,4612122914324849532953),(1770,38386973868998523199995908),(1771,37782252628212986168188974),(1772,11806353092076257017881),(1773,161082346160172),(1774,1711436585126027349),(1775,89464347903039054343864345),(1776,139100368904339),(1777,127005875388551),(1778,38387453493357689371549721),(1779,869295345343234214),(1780,314474552969101674194794111049),(1781,12987079838376689066064),(1782,118209782268051),(1783,2072688),(1784,180758892994059742028555821076),(1785,38388006882169101775986713),(1786,314473646385412919117069566022),(1787,11806488200064608370720),(1788,279803768724151286813908172808),(1789,314474553079777614144354091056),(1790,1035941177416278159),(1791,124258304163973),(1792,1387177408666705956),(1793,14093884496543895789647),(1794,19647184611749197334495236),(1795,6896247072203837765527830072967172),(1796,99135754491495030840434713),(1797,34155733477832074415423532),(1798,116561655931021),(1799,106390084249001693230407705),(1800,1711436585125765173),(1801,14093884498193834369118),(1802,2576175538829759688598221079699511),(1803,11806479219254303899693),(1804,1040432131183337622),(1805,13577312605488242360365),(1806,7748727257969004527485739950465046),(1807,30829748429675369062522886),(1808,571996610354788228586070671494),(1809,12101532538946816909380),(1810,1819524072808636460),(1811,15385147574503235821645),(1812,127005875380399),(1813,13208422760010325221414),(1814,9372026980363782176934),(1815,7822284264151601283133),(1816,12544200348022356475909),(1817,111225344837124888237309997),(1818,15503646772),(1819,10330568516986596392967),(1820,85768417288277),(1821,762659318920820336917485920260),(1822,1012738319093439253095324467204),(1823,2810220604473023650107704571909958480944144532),(1824,14093884496544365289527),(1825,102762089251001896586608646),(1826,2515298594319336776512000026550300),(1827,6896712539471997906047565113303065),(1828,38388006895679900658098201),(1829,37781330218942360132517910),(1831,869295345343234198),(1832,10920940892388331790341),(1833,100617462005910),(1835,11363487112520941248532),(1837,89464532510089730620424200),(1839,1783487578738401321),(1841,1783494178157273166),(1843,1711436585126035507),(1845,8264843959344669401113),(1846,15237573608719084118071),(1847,67706967156864588527878172),(1848,1062973768954421416),(1851,128453054316015210472013865),(1852,14020088505352482988085),(1855,38387564236874176417710124),(1856,1819489987679658030),(1857,6198808639032118452264),(1860,1646616),(1862,103366375415977),(1863,127006747828393),(1867,100064081485887),(1868,6678405983748827086872),(1873,9371648620262064889941),(1875,111225344837137533896097839),(1876,7121298999746992775313),(1880,140203236540591),(1883,1842018978516606982),(1884,83568722632727),(1885,126452293746752),(1887,8195039380925048233427537897201717),(1890,9298176937179540267177),(1891,1315084628981489668),(1896,85772108210197),(1898,9371648634557662142485),(1901,1144014922813980820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613987 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a606c35d19b5 0x1c1c3d64057839a 0x31ec2c78cd11a17 0x39362b8827308b2) (w 0x33f258bc437162d 0x3762259c7930966 0xa240fd826706b6 0x1c6456b8bdd048e)) (q (w 0x1ddc47e8bd50f02 0x279a123c18314ea 0x25323c9c44b075a 0x1dd272ac51508ee) (w 0x69c34b49239246 0x2240158d988d2f 0x337c142822f07d6 0x13840d3869703fe))) (q (q (w 0x1560eb8cfd00aa 0x1164142c4fd1935 0x85453d8a3887d7 0x14b4204861a89c3) (w 0xd6c337469789f2 0x30862bc8c2094f7 0x19d423c87711295 0x1240f24c9b822e)) (q (w 0x366603283e683cb 0x7ea46ac11111a9 0x2e8c68c81330322 0x37f62218dfc9cb3) (w 0x397641880df102d 0x20e2185c6110615 0x103456d46118d4e 0x2b6e36c86948d4f)))) (q (q (q (w 0xbea633c54118cd 0x3986303829f06c2 0x33ae5b58ceb059d 0x32da732c4f7115d) (w 0x60c650851b122a 0x25e41338adc922b 0x60c53187b09943 0x251c2dd8db2996f)) (q (w 0x16ee27a848d14d6 0xb9c67180550a25 0x266454c405583ae 0x26661508bf08a27) (w 0xcac52c85e31419 0x13d429a8777128e 0x2fc62a98dbe94b3 0x351a671c4f50919))) (q (q (w 0x2c244b34d4781ca 0x326408a8da70652 0x1bd438084f50532 0x259e07289170eaa) (w 0x1132584cb931095 0x131c422444d8b4a 0x1a942f584da8b4b 0x136e072853717e6)) (q (w 0x27c25c9c51b1615 0xca418b824b0082 0x315c06c80eb145e 0x292c2ff87291a06) (w 0x13d4238851b1726 0x315c2f18a2e8497 0x1c045d64a2f8a36 0x20e454e8d949497))))) (q (q (q (q (w 0x12402382ec953b 0x30166028838975b 0x315e27a84fd1051 0x365632e86530b65) (w 0x331c2a383a30b19 0x5ba6d9c1b50a82 0x163449a842102e2 0xc7c3768575198a)) (q (w 0x104438b416f9072 0x342e6858d889cd3 0x39ce2d9820f0dd9 0xea42a381b30dd9) (w 0xf2c1fd89f70b1a 0x15942b1820f03ba 0x30da0eec54103c2 0x34b471f49df93be))) (q (q (w 0xea4684841b0eee 0x106e69184f5072a 0x15047478ec51a45 0xe3e1c783889a5b) (w 0x1bd44ed8983056d 0x260e69987e30fba 0x365250fca1f0921 0xd410783a907f6)) (q (w 0x1ef273ac5450dda 0x163c22c8571147a 0x88251ec54118d6 0x284439089790896) (w 0xc3c47642218306 0x35245d482211cf7 0x260438b87811cae 0x50435286ab0d5a)))) (q (q (q (w 0x886037818301ca 0xc465088e810621 0x2fe42ec890916f9 0x251463c45d98a82) (w 0x2c341aa890983be 0x20e414b82ab1402 0x235a4a2c195059a 0x35644208d1b092e)) (q (w 0x30609380c1018e 0xd546768c310e1d 0x378c00780c105d2 0xd442685ff128a) (w 0x15142a382311772 0x17646a0858f0baa 0x60c6e9854118d6 0x229a060c2cd1072))) (q (q (w 0x200a063c91b1a66 0x125e4208231898a 0x34243ed8d331099 0x163c2ea8545072a) (w 0xc7c2a08d4118d6 0x200a2a2c2cd1072 0x1514507884b0182 0x30642580c1092e)) (q (w 0x226422c8273071d 0xe9c1d08857115a 0x15167268858874f 0x212441b8e4d107d) (w 0x251655c8af691af 0x20345b687c50f56 0x203c27a8273063e 0x31e43a186609403)))))) (q (q (q (q (q (w 0x1d0e06083770a4a 0x48417486410cc1 0xaac2a08c6b0a4a 0x18340e68caa9573) (w 0x2ae411884cc95ef 0xddc2928743001e 0x1e2c3bf47438182 0xb8457b83c08eff)) (q (w 0x36cc108820f0a82 0x235c3a1478b859a 0x1d0e06085410efe 0x120e3068483192d) (w 0x13840da80c91b41 0x31bc663858b06de 0x2adc2418401073e 0xaac1668541039a))) (q (q (w 0x14940608660873f 0xf0c007839f06ee 0x12da1cfc5410e86 0x16cc3238645014e) (w 0x38642fd834307f6 0x2bcc00782ab0902 0xe7c25e84b90ac2 0x29e060854118d6)) (q (w 0xdbc2fc84ad05d1 0xe7e2a08ab709c2 0x120e4658dd31159 0x374c53e85ff1161) (w 0x3934451460d8306 0x1b54306864590c2 0xeac05684230906 0x16cc68b89c504ba)))) (q (q (q (w 0x31ac25f84b9073e 0xfec4de841f06ee 0x15d406085410a4a 0x6b40148c6f0b16) (w 0x20e405383a5198e 0x17946bb4423859a 0x191418f8a7d0712 0x6141c746478306)) (q (w 0x212c3f28b91063e 0x31ac2c786d50c8e 0x331c0d681950aea 0x121426282cd1072) (w 0x31bc2c58d1709c2 0xf2c2b381db074a 0x3042a0800907f6 0x29c005842307fa))) (q (q (w 0x2e045ab877c871f 0x217c3fd831f13da 0x6b40ca838f1196 0x6dc1668839198e) (w 0x345c2708485098a 0x76c1d28c6f0b16 0x241fd83cb0ace 0x108c1fe80c10a82)) (q (w 0x2b21c7c0a70016 0x76c5c2838f133a 0xa421183cb0ace 0xe944de8cc7035a) (w 0x14942a083fb083e 0x29c00480c106ee 0x15040518c6a871f 0x10f423640a38012))))) (q (q (q (q (w 0x108c05180ac8847 0x28e292854118d6 0x2012236c483102d 0xe9a241c84b1402) (w 0x60c322831f1ba6 0x31ac2c7846d0906 0x337c2a385751426 0xe3c4fb8b0d0056)) (q (w 0x2400580c10a82 0xe9e1668839014e 0x216444d86d516d9 0x25642458471116e) (w 0x342473c87ab0f9e 0x212c420831f09ea 0x8bc05183a7097e 0x151c66f85750b1a))) (q (q (w 0xe54586802b005e 0x20e41c789f71426 0x1504635858f059a 0x29c004800b0182) (w 0x20140b78800871f 0xddc27a8dd30bda 0x2adc270416f9072 0x203c42b82730c1a)) (q (w 0x6c4018857502de 0x11b466e884b18de 0x366c25e83a11bfe 0x29c1c784cb0986) (w 0xb3441c85410182 0x29e25e88428063 0x30616680310a16 0x33f43bf84b31761)))) (q (q (q (w 0x2ec20b7c54103ae 0x2c942e741b198ba 0xd541c387150f5e 0x12b436a870d1a0a) (w 0xa4c0ebcc970146 0x151c59885750c4a 0x163c586802b005e 0x13342b0837718d6)) (q (w 0xb34644800b0a4a 0xbe2a0803102de 0xb40148b8503ad 0x331c2ba85890c4a) (w 0x32246dc802f18de 0x345c0ed83fb088a 0x149426681b10ace 0xddc2a08c6b0b1e))) (q (q (w 0x192c166816f0062 0x217a017c0310182 0x20e40b788a10442 0x192c46684bd059a) (w 0xbc45b8817115a 0x20ec01882cd0a16 0xbc25f8a56805f 0x226a017c83b0062)) (q (w 0x204445b816f0a8a 0x12e416680310a16 0x20ec01784c50986 0xbe41d80310caa) (w 0x2c341558481192d 0x20f2018c5410ac2 0x75e32e80c1805e 0x28f2110c0e5122d))))))) (q (q (q (q (q (q (w 0x1f7c4f082938f5e 0x1ccc149438f8fba 0x284c3c5800e8527 0x36545a083fb18f2) (w 0xe9e32986590a82 0x96c56789090795 0x130c1d381db0b5e 0x60426d43a78972)) (q (w 0x1b4a241c8a70fea 0x2b02256c4f51b46 0x3e442b87f30a36 0x291c0568483095a) (w 0x331c42583ed032a 0x33141d58bb10796 0x42c2ba841d0832 0x157c5678909052e))) (q (q (w 0x9745bb8c2d0dda 0x38a40ed85af04b6 0x20e43298659041e 0x150463583a7059a) (w 0xfb648d8d3284b7 0x30bc3ba80c701f1 0x356c62b8a9d0a62 0xe2c6ac816b0162)) (q (w 0x33406282e9071a 0xaac2fd846f0192 0x212c1d083ef001e 0x163c29282cd099a) (w 0x111c09786530cb2 0x2262063c54118d6 0x215c45687f30866 0x2cb44f686de8193)))) (q (q (q (w 0x123c3aa86ad0282 0x5b46ad8a9d0192 0x15d411b822f0146 0x2c015815708de) (w 0x38346e085fb0a8e 0x12f46dc80310686 0x8441ca83c1018e 0x31e42af89f70a1e)) (q (w 0xfec1ff84450ace 0x96c6ca8b411876 0x31ac29282cd074e 0x19640eb802f0a82) (w 0x4bc060883b0ca6 0xc61418054805f 0x92a051c4bf1005 0x24ac40d88111ab6))) (q (q (w 0x132c1f7816b0162 0xd0c1c6838b07a2 0x138c00580c505d2 0x17ec05184850582) (w 0x157c4fb82110782 0x30ec1fd83ff088e 0xb3441c8b771b2a 0xc41d386530a4a)) (q (w 0x1964425854118d6 0x37fc1d583f0818b 0x2044007875b0742 0x153c26583c31036) (w 0x212c16688390a82 0xfec0048d8e818f 0x331c4fb8235036a 0x20d2066c54118de))))) (q (q (q (q (w 0x63c6ac890318b6 0x159c171814b02e2 0x151c10785751682 0xd4019802b0abe) (w 0x31ac1668839074a 0xc432986590a82 0xfec61685b28297 0x3340a58343134e)) (q (w 0x149416680c7099a 0x31ac01883a70ca6 0xaac32c884b0a82 0x11146dc40c7818a) (w 0x31c0d885671a2e 0xe9c01780c51082 0x75c06086530062 0xbe41d854118d6))) (q (q (w 0x1f3a018c65f1089 0x9cc62385710e0e 0x204c44e88c10bfe 0x230c42d88bf111e) (w 0x20e401884bf0976 0xb3463784bd0aea 0x2b409a87f68183 0x22744de80e50ae2)) (q (w 0x22fc44788131152 0x2d3412e865710b6 0x11fc51c82151c52 0x15042c384010c12) (w 0xb441c8031097e 0x6d401484bd0972 0x331c1668c6f046a 0xbba062c3c50756)))) (q (q (q (w 0xdbc34185f9096a 0x3043188ab709c2 0x331c11a8541018a 0x15c413840c198de) (w 0x22a444e87f701ca 0x216c45f888f1026 0x30ec22380ad0976 0x76c5c2839f1a2e)) (q (w 0x12f406085670ac6 0x8d40da84b90052 0x31bc6638195005a 0xc416688390a82) (w 0x12ec4224029897e 0x15c431f89b6805b 0x204c44e827300de 0x12ec42d88bf111e))) (q (q (w 0x15942b181b70756 0xc425f854117ca 0x2c0a060c029072a 0x124418f84730392) (w 0x251c4cf87c3091e 0x216c2b880e50e5e 0xc7c72240c5917e 0x251c3e1848f0922)) (q (w 0x21f44db81750da2 0xf8c1d58567036e 0x1c1c3d680c504fa 0x9cc072806f0ae2) (w 0x223c40988a9113a 0x12f425c885b117e 0x3042c785410976 0x20e425f8029072a)))))) (q (q (q (q (q (w 0x20ec0178031059a 0x3062f28c468053 0x1f4c2a382b90aea 0x1d544ca81950dea) (w 0x394238848f029a 0x195c45940c5863e 0x31442040c78a16 0x24342f688251006)) (q (w 0x2b429d85390192 0xac2a38575045e 0x38342af800b006a 0x110c1ca83a91b82) (w 0x3341fd83ff0876 0x20e426084c71b96 0x15940ef8563059a 0x31601888450a82))) (q (q (w 0x2d4209ac4411b95 0x20fc3f386690866 0x14e4064890d0bda 0x8bc14b80ad0a76) (w 0x12142a38c970aea 0x2c01a802b0782 0x157c1a18dc10422 0xfec1ff843d088e)) (q (w 0x15042b38d1703b6 0x33470683951072 0x32626384c1059a 0x83c376841d0abd) (w 0x131c06680c91682 0x31433082cd0a82 0x2112062c0311096 0xa406280c98ca2)))) (q (q (q (w 0xa4421883b005e 0x10840a28238818b 0xb3463789f70b16 0x19842a08c450c82) (w 0xaac17440cd8992 0x1fda0a2c9a7001e 0x8dc2ba81670866 0xac2af8547045e)) (q (w 0x38340a283a5006a 0x159c0db80cd072a 0x190448480f10796 0x1f2c0e68c45105a) (w 0x216c45f88b30cc2 0x132426284cb1082 0x150442580c5125a 0xa401882cd1072))) (q (q (w 0x22ca01ac83b005e 0x1324262884100ee 0xb340148035018e 0x2112014c83b005e) (w 0x196c42240358982 0xa60178029018b 0x5bc02a83c31639 0x20ec0148d810bb2)) (q (w 0x2afc6ec40298a82 0x15660a8764805f 0x10da063cb15170d 0x30415c40cd8646) (w 0x3c60858bbe8183 0x4cc68c8b271465 0x9cc0fc413381aa 0x21a0a2c06f0306))))) (q (q (q (q (w 0xf6c69988e30082 0x16ec1f640418a36 0x11c411080e50e96 0x34ca043c5ff0a36) (w 0x225c44689170fae 0x23820a5cdd301ca 0x259a0abcced12ca 0xa846b241679ba6)) (q (w 0x177c64a842f0942 0x1ab447887491c6e 0x33a424787550e96 0x5ae08a84710a9e) (w 0x5b60ca8395198d 0x5be03b89171095 0x16cc61483fb1b21 0x28c20c7c5411682))) (q (q (w 0x348c7478cd50056 0x145426941b18a82 0x7262ea8546836b 0x20e40ebc1051849) (w 0x77e5fb8dd883b7 0x33aa0a4c1150291 0x151c66383a310e6 0x355c02d42218a82)) (q (w 0xadc1c48219086e 0x260435589510e1e 0x60c37c86ff11ee 0x16e18f80e101aa) (w 0x10dc6238cf70c3d 0x146447e88f11a4a 0x23ac35286a30432 0x10c09f8b051652)))) (q (q (q (w 0x16c16d8d750076 0xc7c4d6835b06ae 0x35414c8183022a 0x79c41e884b01c2) (w 0xac409b854f0052 0x4dc425403b825e 0x326202dc12f0562 0x1a944c0805b063e)) (q (w 0xa408a803b193a 0x6ac110403b907a 0x22b421b8d5680b7 0xe0c1ad835700b6) (w 0x1e0435587170306 0x1a944a3816f0d5a 0x8660148115193a 0x355c21b835b0385))) (q (q (w 0x17dc75842398306 0x96e082896d0592 0x210412d82391061 0x86418683250626) (w 0x1ab43c0864b0c9e 0x3274352894702de 0x212210cc029022a 0x864191874f04de)) (q (w 0x193c0c18029022a 0x23f438b8bd28433 0x96e19186a50d56 0x19d2138c64f1091) (w 0x188c6ab84f91296 0x23dc47888fd12a2 0x1c4438b8439002a 0x15e41c48b290e1e)))))))) (q (q (q (q (q (q (q (w 0x153c191827104de 0x60c014811503ce 0x25441ab823884fb 0x60c38b843906da) (w 0xb061ab8e4a8507 0xe0c5d08e5917f9 0x2fd414181c3014a 0x1c04356813f1b86)) (q (w 0x8e43ba88f10f02 0x29608a81830582 0x2941ad88e91969 0x23c409f8bf51b86) (w 0x1e043ba87010d5a 0x4540c182c10472 0xa40f3827d014b 0x20e410c82710a9e))) (q (q (w 0x20f401d864b1096 0xee4268653109a 0x70e2a0878d1a59 0x189c245801f0081) (w 0x1f3c478891b12b2 0x6ac675401f8f92 0x8660db89ba8083 0x1af423884f5003d)) (q (w 0x34ca00fc0b90a36 0x17142dc8deb127a 0x17fc00f861b030e 0x13d40148653109a) (w 0x19644258843092e 0x197c409401f948e 0x211200fc01f0c1e 0x25143e2427d923a)))) (q (q (q (w 0x36d2141c4f5063e 0xe04296835b0a32 0x171414187110eee 0x188c0c386010b8e) (w 0xc7c27a861f17aa 0xadc0b6848a859b 0x1f543e786f512b2 0x1fc44268271059a)) (q (w 0xa427a8299063e 0x70a0b6c49708e2 0x2e415bc84d0c9e 0x125c30a84870052) (w 0x132c0b68839107e 0xb3600f883d04fa 0x193c1c48277116d 0x14443c0884d0e32))) (q (q (w 0xc7c01481851756 0x16dc2a0878c84ef 0x86442642e38c2a 0x20e014864f0106) (w 0xd0c71f841b1a39 0xa6443682e30a82 0x1f140688615090e 0x223441c831f0052)) (q (w 0x63445b845909ea 0x21b413b87f50106 0x121c01488390532 0x20e44684f50c2a) (w 0xeec30a84870385 0x1854166898b0106 0x9f400f8497090e 0xfc08e40838996))))) (q (q (q (q (w 0x125c0418b08823b 0x86618d8e7e8107 0x251c6428dc7122d 0x33043f887db063e) (w 0xadc13bc4f508e2 0xa400f880b02b2 0x125c24386ef1032 0xade041881104fa)) (q (w 0x202c15b816d1071 0x1bbc40c8811003e 0x9f424b84870106 0x185c0e1883882db) (w 0x1fc442682710b6e 0x13d40b68801064a 0x1bbc408881908e2 0x7c13e80831016))) (q (q (w 0x7e24b84870052 0xa6416c811d05ad 0x182c1568c968107 0x7e051801e823b) (w 0x5b649c820915b9 0x82616c899905b9 0x5b20f4c29903d1 0x18dc2688413086a)) (q (w 0x1f8c52e861d12c6 0xc7c2ff81e90faa 0x2cc2c58e7082db 0x6bc58340b384a2) (w 0x94632c884a83d3 0x2b40364271907a 0x35cc1c789c5137a 0x1104028841f10ae)))) (q (q (q (w 0x27e41a180b91a66 0x194c0048b69109a 0x31ec32e858f158e 0xa41688a0f0a82) (w 0x12fc13e8525003e 0x132c1388615107a 0x200c265883f098a 0x16ac1fe843e80db)) (q (w 0xab610882af04e3 0xb440e685af031d 0x352c1a1418f8052 0x150430a84c50752) (w 0x18f215bc27d18f6 0x331a166c5ad1446 0x24441c442e388fa 0x26046bf42ef8e32))) (q (q (w 0xe242ba87110a8e 0x212436a8b250b9e 0xbbe33d82ef0f6a 0x210423886171039) (w 0xc7c17780b3031a 0x7c0148839087e 0x31ec2c7806d06ee 0xfec4de841f07fa)) (q (w 0x2ce2a0827d0a4a 0x198424281e90599 0xadc1fe80b3098a 0x2b1c006800916d2) (w 0x7c01482d11d12 0x185403683770a4a 0x9f463d85411006 0x3440b780fc8167)))))) (q (q (q (q (q (w 0x121464b83030592 0x3400482b707fa 0x85456382a51a36 0xac463384cb098a) (w 0x16a4401801f05a2 0x1f6c4a385ff18f6 0x15046a0884d1982 0x3f6014827d00da)) (q (w 0x3f441c816d106d 0x35044268d5906ba 0x153c2a080b30b6e 0x1b413e801f0052) (w 0x2132059c0a31086 0x192c42540fd889a 0x2a0416b416d8166 0x1c0448d86370bca))) (q (q (w 0x15c46c487b50f52 0x9f4139844106ba 0xa4036816d109a 0x7c41b883f0b1e) (w 0x2741198b30831b 0x7a612f8b81015a 0x31ec2d3818d1091 0x195416f418d84fa)) (q (w 0x2b433d42338dda 0x271445b825d1b0a 0x226c20a86550b66 0x161c03b841f18de) (w 0x250c425840112aa 0xd74059801f05a2 0x1b4014816d109a 0x31ec2c78541031a)))) (q (q (q (w 0x28c24b848704fa 0x1fd2056c8030996 0x1c4c44d88b71512 0x19ec5bd83870a36) (w 0xeac028809d03d2 0x160468b89c50846 0xea46448c6f1a56 0x24262884b12aa)) (q (w 0xb447448e211286 0xd74059801f0a4a 0x1b4014816d109a 0x2b41fe83ff1006) (w 0x9f463d858f0a82 0x89a00fc803097e 0xd8c27a861b166a 0x1d9c44587c90eea))) (q (q (w 0x17fc724851b10e2 0x23c41e34051822a 0x24d423c870f09f2 0xc8c2bc867515a2) (w 0x323c16082391aae 0x17403181150306 0x7b40f78d5080db 0x1ebc3ab8c9d01de)) (q (w 0x1c0435686d911e2 0x1e043ba877b0e32 0x18c02e806900da 0x8e2034c273022a) (w 0x1ab4191806d8f02 0xb04034813f0676 0xc945c540698306 0x2b60ba8506813b))))) (q (q (q (q (w 0x28ba059c32505e9 0x3a0c43040ef86ba 0x6365fb838882db 0x6360c68a7710bd) (w 0x216442f80a510c1 0x169c4d982f2814b 0x20ac059888c83d3 0x5b442940b38bfe)) (q (w 0x4540c180ee82db 0x1b620b806c81df 0x15040ee8c010685 0x7be27a824683db) (w 0x7c45b8e4d1119 0x184c10981e0844f 0xa9c1fe8c970e62 0x27e42a0800f0686))) (q (q (w 0x335a123c02905a2 0x305c519825d8b2e 0x1e7c5de89ee856f 0x14745d182d797ae) (w 0x2dec47b866d12a2 0x163c38787130e2e 0x9cc63d8b9f1bb2 0x226444e835d0306)) (q (w 0x7c44488551142 0x112c66b42df8052 0x2e7c6d78d3907f2 0x3764134872085df) (w 0x246c38b8c4d0c76 0x60c1ae86a30d56 0x2efc08682ee85e7 0xbbe0c1835d05e6)))) (q (q (q (w 0xc0e41e88371082 0x276c16e8afb1929 0x39043f187dd0e02 0xa400f811506ba) (w 0xcec52587e28677 0x7c08a835d1c82 0x196c266433b8052 0xb8a1b6c01f025e)) (q (w 0xcec41e42e38a82 0x325c161890d0166 0xb8c0068731090a 0x4d42c783fd083e) (w 0x17fc4fc81dd03da 0x14e4426884b0386 0xdb432886570a76 0x4bc01482d1099a))) (q (q (w 0xb42d28839003e 0x1e7c5eb89f0826b 0x1ab45f48a111746 0x7761ae87190e02) (w 0x7b644784bb1119 0x336209ac0350269 0x3a3c0d5874d05fe 0x1062a08c670082)) (q (w 0x3112161c54113f5 0x2dc46948347059a 0x270c0f042cd859e 0x197402d42ff8aca) (w 0x21cc167405b9072 0x6cc57782e30a8e 0x27e425583c9048e 0x4d60188134848f))))))) (q (q (q (q (q (q (w 0xa416882470999 0x4d4292801f025e 0x196432985410cba 0x79c5a382479072) (w 0x12e4123433b87a2 0xcee19d83d110b2 0x18e42cb8e47181d 0xdb627a85ff1a06)) (q (w 0xdb428e851707f1 0x36bc670861b0af2 0x1ab44a388fd1236 0x28343c087770eea) (w 0x13d42ff8459178a 0x196432e81c286db 0xcec32c805b1072 0x133432c805a8677))) (q (q (w 0x7c097833b093a 0x16e1e881350a4a 0x17dc15280a105fd 0x75c1c982c90456) (w 0x28601482d10682 0x3440508a3d1061 0x1bc5df890f02e2 0x1ea41aa8b35106e)) (q (w 0x1d9c351872d0eea 0x2134425851b10e2 0x20e432e86530cb2 0xcec24e84cd022a) (w 0xf4409a8525025e 0x16e014801f00b6 0x355c27c8c9b1b3d 0x23c447b85350a66)))) (q (q (q (w 0x193c438884c8143 0x2efc14986a883af 0x224c429829380de 0x7c08a813500b6) (w 0x115c70b42ff8052 0x1aac38b866d0472 0x28211cc6ad0f02 0x17c191826f14e2)) (q (w 0x2efc09f8bf5014a 0x127422c82390276 0x4541608c8f164e 0x150c2a782ff1092) (w 0xa4438884d0c9e 0x149400f812f099a 0x20e424e83d1026a 0x22542b881448143))) (q (q (w 0x65405088611196 0x21c4426864f059a 0x414014811500b6 0x127426688390a86) (w 0x4d4292801f025e 0x2efc41b40a187a2 0xa408a80a10d46 0x23cc5f540a1803e)) (q (w 0x2820a2c519075a 0x16c00f81351566 0x18c402086608143 0x13342a1805b0076) (w 0x149400f812f093a 0x28441c83d1026a 0xa94184830a8083 0x7a455e821508f6))))) (q (q (q (q (w 0x319c63d8ac70b52 0xa416884b90a82 0xc0a050c1351072 0xa402d84010806) (w 0xa944e8858f1ad6 0x7c09780a1099a 0x319c10a83d10a4a 0x4d463d85a91072)) (q (w 0x313419840a18a82 0xef4133826f0b82 0xe5c38c89e11bee 0x1cac1fc87810ef2) (w 0x2f846d78a75196e 0x2f4422c8183173e 0x4440e541e986ba 0x25e436681910dc2))) (q (q (w 0x3524133826f07f2 0x1c5c3c08df70706 0x2f440f486ab0d5a 0xd745cf88f71236) (w 0x2e7429941918306 0x1a8c3ba8daf1a92 0x217c5cf84590322 0x6461ae818310ae)) (q (w 0x36bc3cf8c3d07c1 0x1e043bc86ad13c2 0xfcc6a48451072e 0x39342c788ad05de) (w 0x60c0c8806f18f6 0x4d4014801f0a9e 0x15c4685801e8323 0x72e09a8c7b0b1e)))) (q (q (q (w 0x18542a181911079 0x64602d81591072 0x247c37185771829 0x9ac61b8c4d09ea) (w 0xe3c445858f04c6 0x11642b88c7b0396 0x224c03785ff0972 0x7c4298895111a)) (q (w 0x72e09a805b0052 0x17fc6a4893d1c81 0x163c46588ad05de 0x89c63d8e4d0972) (w 0x72c0c1805b0052 0x215a0f4c01f026a 0x218442f84b906da 0x72c0c181e910b2))) (q (q (w 0x10409a80a10322 0x2182050c029003e 0x12e442b81ef0c96 0x7c09a885910be) (w 0x393400f41918052 0x4d40c888490397 0x106050884d0082 0x20f20c8cc750d49)) (q (w 0x2134327805b0082 0x72463d40418142 0x20e409a85410356 0x13320e4c0410143) (w 0x7a60828a371b3a 0x19841e48de1001d 0x364c2b382050096 0x74c12985af0b5a)))))) (q (q (q (q (q (w 0x150463d81e912da 0x4d4292801f025e 0x10441c805b07a2 0x19041b840418392) (w 0x4d401482d118f6 0x1a8a020c04100b6 0x10433b8bbf03ae 0x7c08a813500b6)) (q (w 0x19dc149404b8052 0xa400f81150082 0x1b720e4c13500b6 0x20c44f98a07036a) (w 0x1e0402581c91126 0x1aac35688f10e2e 0x1bc5df8b1b0d46 0x4d402d80410cee))) (q (q (w 0x12e014801f022a 0x1c5c429826d10bd 0x193c35687810d56 0x273c68c884d027e) (w 0x23dc478891b000a 0x45409a86770a9e 0x16c4298029003e 0x163648041103e)) (q (w 0x52409f80d31a31 0x19dc51980050d46 0xa400f8115026a 0x10440f805b10a6) (w 0x14542778c8c800b 0x634325816c836b 0x2ccc5d7829f0c9e 0x4fc069805f1676)))) (q (q (q (w 0x1c6438086ad0292 0x281c0778781109a 0x2c9c0da800509f6 0x4540258853103e) (w 0x10433b80290a9e 0x1609a801f00b6 0x195442680b31171 0x72c2c788b700ae)) (q (w 0x14446885918f6 0xf4409a801f0052 0xbba002c04100b6 0xe0c29a8e2f08a2) (w 0x1f8c3f0871912a2 0x19dc2ff8c571c82 0xe5c177404b86ba 0x12c41988af0f82))) (q (q (w 0x6440a0404b80de 0x232c72e84f5064a 0x213422688ad1062 0x19dc09780290096) (w 0x7c037805b0082 0x4d40e58c7b0b1e 0xe5c177873c8097 0x195445688310f82)) (q (w 0x1bc25c80410096 0x140e58c7b0b1e 0x12e09a8029003e 0x100410a82a513a1) (w 0x224c2d385a90b06 0x1ccc3d781af147a 0x5041ca86a9198e 0x209444580df0f82))))) (q (q (q (q (w 0x1bc2a08c7b0096 0x16c02086771072 0x1425c8135003e 0x21342ff82f48097) (w 0x35042c7886102da 0xa42a08c7b0caa 0x16c40f8853003e 0x2ce02581350082)) (q (w 0x1ebc0a0815d0921 0x1ddc3bd86ad128e 0x217c22c8a750f02 0x13dc02d86770166) (w 0x10440f80df026a 0x12e40258857003e 0x1060508005800a 0x15041618cd50999))) (q (q (w 0x149400f812f0cc2 0x20e402d83d1026a 0x70a025c041000a 0x16e41c81ab0442) (w 0x14020804b0c96 0x228426188ac800b 0x228c724889a8083 0x7c01484c30972)) (q (w 0x229a025c005026a 0x226445784bd1c92 0x193c32a884d0096 0x1409a801f0052) (w 0x1452389290082 0x228425e88b68083 0x1403b86550097 0x7743f140b38082)))) (q (q (q (w 0x17fc28886370646 0x163c42c884d06ba 0x150463d80a11a82 0x7c0c1802909ea) (w 0x4d402080b31096 0x12e25e80050096 0x1b7447b8cb50411 0x14d420286a304b6)) (q (w 0x1d843c0848b08a6 0x193c42f84170eaa 0x213401d80e30a32 0xb046478b3f1b6e) (w 0x153c08a84710862 0x7c0c1802909ea 0x4d402080b31096 0x284025883e8143))) (q (q (w 0x14407e404b800a 0x224c44484bd111a 0x121c059884b0096 0x7c0148a470082) (w 0x292020c005026a 0xb0459f8ad700da 0x13d42388b450306 0x10430a85b70a9e)) (q (w 0x7c08a849d026a 0x1a442b404b8052 0x142a7804b1252 0x7c08a81350082) (w 0x12e42686530052 0x130c494806910a9 0x153c329804b090e 0x45409a8041000a))))))))) (q (q (q (q (q (q (q (q (w 0x12e4268029003e 0x31aa034c005107d 0x17dc152821504a6 0x4d461282c90456) (w 0x2102036c8390682 0xe4c03680d102de 0x130c09a83411782 0x315c591406d9072)) (q (w 0x1a4261805100da 0x1d2c3ba8b351986 0xd541b188710f92 0x146c72485ff1886) (w 0x7c09a80410096 0x18542db805b0052 0x12e444d404b8082 0x16dc02d40518986))) (q (q (w 0x1d5a02dc0410c2a 0x9cc5cc80699cd2 0x226412381771112 0x10430a8855104e) (w 0x14462b805b003e 0x1b609a80050096 0x1a6139832500d1 0x18da050c41112c1)) (q (w 0x1f4c3f0861b194a 0x280c60c40a58bfe 0x294355899512a2 0x147428b80a10632) (w 0x194c42685ff1a06 0x37c0bb8069111a 0x12f4453882b10b2 0x1440208c5700da)))) (q (q (q (w 0x163c014801f000a 0x4d4025805b18f6 0x1e7c5eb87ba80d3 0x3764389866d1b52) (w 0x1b60c186dd196a 0x11542bb8cd30ef5 0x1c646ec40a1977a 0x1b740368cb50eaa)) (q (w 0x60c1398ad70142 0x10442a82471112 0x163c014801f00a2 0x12c09a805b18f6) (w 0x3adc5e5406d800a 0x292050c79f17ae 0x1d2c48d8995189a 0x12c053806c814b))) (q (q (w 0x215425e885880db 0x171c1cd8a688167 0x1a440f881f50e3e 0x924171809f032a) (w 0xeac22080450802 0x1740de8c2905ba 0xb4401b80010222 0x2cc63d85410052)) (q (w 0xfd4002804b00b6 0x1b43008473099e 0x1ddc3d186d10df2 0x609a8041003e) (w 0x353a022c3e9107d 0x27e67180d701c6 0x1b8c196835b04c1 0x17140f940ef8e12))))) (q (q (q (q (w 0x1c1429681b904c6 0x43405f8c9d09ae 0x3f607786710542 0x313410a85ad1099) (w 0x5262c7802905e2 0x25407e80630045 0xfd43d180ef0d1a 0x5240778d13032a)) (q (w 0x31bc2a38395035e 0x377430f85750af2 0x1d2c3a889950fa6 0x1ddc3ed8001013e) (w 0x20e438886a50da2 0x1504014801f0082 0x1a40ac813518f6 0x14025805b0166))) (q (q (w 0x1b4300847307ea 0x2e946398ddc8003 0x1b4000894711fa 0x1146144001826a) (w 0x25a2011c2d1006e 0x1b8c077832d06b6 0x2b3a036c70916b6 0xbc410a8259008a)) (q (w 0x38c0118d1300da 0x122c24885eb08ea 0x31bc2a38395035e 0x7c41c85750af2) (w 0x56463d85410052 0x251c00280b300d2 0x104025805b18ea 0x5540074023826a)))) (q (q (q (w 0xdc0d98cc50842 0x31bc4fb859f042a 0xe542d68663198e 0x213406880d701c6) (w 0x178c2ff8ce30916 0x31d418680230c36 0x20e400f894711fa 0x10430a85b7000a)) (q (w 0x1a409a8c7b0a82 0x2232011c00107e6 0x21343298889097a 0x1ddc707852d0a3a) (w 0x7c000844f0046 0x12c09a8041000a 0x226425e88a68003 0x13d4000402380a2))) (q (q (w 0x1409a804b0046 0x170c62689788003 0x37dc5e8826f04ce 0xd745d48bbd0a6a) (w 0x1f6c3bb87110306 0x91c16f873c808b 0x1042db81350a4a 0x1400084871096)) (q (w 0x300c298404b897a 0x20e40d8804a80b7 0x329a034c4bd090e 0x1e7c5eb8bbd0cc6) (w 0x23dc33689511746 0x1c3c38987170a3a 0x9cc2c78df716f6 0xd740c180b318f6)))))) (q (q (q (q (q (w 0x19644468045128e 0x4425807700d2 0x7c09a8041000a 0x214620406d8052) (w 0xd740bc87f500da 0x10444d864b109a 0x20e432c888d0052 0x14000884b00ee)) (q (w 0x2102034c13500d2 0x1441f80690986 0x1dc6f2892880d3 0x30ac3ba8b4e80db) (w 0x1b44948b210306 0x1b608a80770a36 0x147460b80a11a99 0xd7413982f316f6))) (q (q (w 0x31ec446858f0306 0x8c05984f30096 0x1400f802900da 0x196409a804100d2) (w 0xac1f78d228047 0x140288c411d1e 0x196403688390046 0x1409a801f0052)) (q (w 0x4425873d0082 0x1625e883e8003 0x14011c1371085 0x4158801f025e) (w 0x12e18e84608083 0x4bc00082b10045 0x33c6374023803e 0x1bdc71040698a82)))) (q (q (q (w 0x2b3a036c5410012 0x3224257858915be 0xf441fe899b00d2 0x150401184b90082) (w 0xabc00580cb0bf2 0xa416880010562 0x5c459c89888017 0xd3c102816900b2)) (q (w 0x19645698adf061a 0x8cc3178195138a 0x161c171841f0c96 0xabc061800b0802) (w 0xac416885f30196 0x12e400f80290002 0x2e63d85410046 0x246c3698e411115))) (q (q (w 0xa6435286a31302 0xc3c2ae8e1e812b 0x37dc1c189bf0436 0x39043f187190e02) (w 0x2acc41e829906ba 0x12ac64b85fd012a 0x345c0f38659047a 0x8cc0ca884d0b66)) (q (w 0x10042c382e30c96 0xa42a7800b060a 0x12e400082b1003e 0x1042a08c7b0b1e) (w 0xc546ed400b8046 0xcdc37a8e3b064e 0x19dc53a878117ba 0xd344458893104a))))) (q (q (q (q (w 0x251c721409589d2 0x12c0888831008a 0x1161ae818311f6 0x22b4414831d196d) (w 0xd7402d851d008a 0x213411e80950306 0x19645698d43042a 0x1504020802903ce)) (q (w 0x2a742748c7b0b1e 0xac400f800b069a 0x11601184b90002 0xac4325862b1ce5) (w 0x2c02285410002 0x12ec32a884518f6 0x192c2d9400b8046 0x150401482d103c2))) (q (q (w 0x12c41640458426 0x139c447834d06ba 0x345c2d984af18f6 0x11fc3258309109a) (w 0x12ec000801f0052 0x196430582130a82 0x12e01186550016 0x6b400784810239)) (q (w 0x3724025840105c6 0x1954011800b008a 0x294c686848e8017 0x116454888f01ca) (w 0x60c4b5825f040d 0xe54022802b0532 0x120400781ad198e 0x2b3c0db846f1b92)))) (q (q (q (w 0x63c32c8029109a 0x4bc25d83bf0ac6 0x1041e88541003e 0x415880230972) (w 0x20f432a800b039a 0x47409540458cb2 0x111410a8dc9008a 0x158c2c48259031e)) (q (w 0xfec1df8069159e 0xb442a086550016 0xa400082b1025e 0x12ec02083d1003e) (w 0x29ca005c0230972 0x34bc6654023861e 0x12843a440418bfe 0x2ab447786eb11ee))) (q (q (w 0x10341e340458532 0x4646498987091a 0x39414c81eb08e2 0x265437588f111ee) (w 0xb6a025c9730de6 0x1f7438089db10de 0x163c28d8d330fc6 0x22a442b8c7b0076)) (q (w 0x130c26380010532 0x7c08a800b1096 0x15cc0c3405b8052 0xca418b81fb0e4e) (w 0x150416d8245008a 0x59c42d8ce9149e 0x153c08a805b01ca 0x131c00f80290532))))))) (q (q (q (q (q (q (w 0x41e8800b1096 0x5aa022c4bd1086 0x6546638541072a 0x42a780e50096) (w 0x1141e8801f0052 0x1162618841014e 0x26c2025ca471111 0x4c00386b305f2)) (q (w 0x26940b0810d0222 0x1aac35b81410276 0x248419584fd0de6 0x406e80290532) (w 0x1882003c01f02ee 0x12442f1839518e2 0x37442085011282 0x212c49086f3132a))) (q (q (w 0xa400082990016 0x12e4459405b803e 0x22e2034c05b0982 0x12e4034800b000e) (w 0x2c425400780b6 0x7c6e9883c80b7 0x2102034c05b0002 0x1a603480958972)) (q (w 0x207204fc8d90f45 0x5c40a0806b1782 0xac473a85468143 0x2ce2a080450002) (w 0x2cc2ff85751555 0x15040148299109a 0x400f80e518f6 0x2841c940b389ea)))) (q (q (q (w 0x1bcc4ea89c50d56 0xc341a182bb07f6 0x2a8c6a3878d032a 0x194c42680b30bfe) (w 0xa414c80e509ea 0x12e4000805b0016 0x31ec2a0801f008a 0x28632e84b91082)) (q (w 0x284059c045107d 0x210c016800700d2 0x38b42208270800f 0x844157820f159e) (w 0xac400580091b66 0x114563800d0002 0xb442a08007093a 0x146c4bb40698052))) (q (q (w 0x7c014803b10e2 0x13e409940a1800e 0x254409f813b14ea 0x6dc16d86ff0d56) (w 0x28442b8c7b00d2 0xa6422c8c8f02ce 0x16dc01481150002 0x1a600f80070166)) (q (w 0x215c050c0e51485 0xa6442d85410982 0x7c00381150002 0xa6405040c38052) (w 0xca433e40a1822a 0x260448d8c990292 0x32a409d86a50d46 0x2da45d78a210d8e))))) (q (q (q (q (w 0x91469e8565006e 0x153c6d382db036e 0x127402280010532 0xa400f8007022a) (w 0x197c44540cb8a82 0x418f88450982 0xb8c2c68546819f 0x26ac50a8217032a)) (q (w 0x4ec02f80d5019e 0x1bfc4c086ab027e 0xa6405080cb0df2 0x16dc01481150016) (w 0x30c00f80070166 0x1a62a0800100d2 0x1e1423c8151017d 0x1ad44d4819b06f2))) (q (q (w 0x23c40fd86e3171e 0x45447b82db0372 0x34d428140a18532 0x19d43b5853f1aae) (w 0x15dc06a8aa90ce2 0x38443fe819b0c3e 0xc5c700860311da 0x248423381190142)) (q (w 0x260447e88f70f02 0x4fc35286a30d5a 0x153c059806900de 0x7c00381150532) (w 0x1a12034c0010052 0xc0423b87bd075a 0x14fc38e8e6d073a 0x15dc06a86710cca)))) (q (q (q (w 0x384464c819b0c3e 0xc5c700860311da 0x1ccc23381190142 0x1aa44c088fd11ee) (w 0x1bc14c86a50d46 0x103c1ce40bf8ae2 0x1ccc3d78a4d0ba6 0x30e13a845d0ae2)) (q (w 0x384430f85770a05 0xc5c0c580c30fa2 0x15dc48f40c38c06 0x5142d18a3309f2) (w 0x39b423b80c308b2 0x1e843b5853f0e3a 0x2aa433886650d76 0x4641b083571952))) (q (q (w 0x1bc14c88f71b4e 0x35408a8d210ae2 0x82c05f890f01c2 0x27d43de40c38c06) (w 0x32ea065c14509da 0x1e9c33884a50a7e 0xc0428183b308ee 0x33e30f871d0ed2)) (q (w 0x6f45f385c903ed 0x32c06786650766 0x1cb4708861f0aee 0x180c06187c90d9e) (w 0x15c40378299062e 0x38406a81151a42 0xc02061c0bf121e 0x397c38d8aa90766)))))) (q (q (q (q (q (w 0x2d6c367872d03ee 0x2862b8806f0142 0x65c23389c91bbd 0x2482065c57104d6) (w 0x282067c0dd176e 0x243c0708d2101aa 0x33c06580bf0186 0x153c14c811500de)) (q (w 0x4003801f0052 0x276c61f406980d2 0x1f7452f84ed12f2 0x1dd4296869706c2) (w 0x310c1b18d330f92 0x11642ff88710a36 0x28401d88368143 0x40348c7b0b1e))) (q (q (w 0x1a600f80070052 0x333402085bd13a5 0x17fc08a831f184e 0x2fe329884c8143) (w 0x20f405080c91099 0x401480690062 0xc6059801f000e 0x38846d9800d0559)) (q (w 0x212a034c1cd00da 0x1e12018c00b0062 0x4540fd8b8f1482 0x29045d7406d81c2) (w 0x454032805f0f0a 0x163c21384dc8143 0x2a0c69985d7036e 0x28fc01b83b30fc2)))) (q (q (q (w 0x10dc0fd87851552 0xd8408a849d0a9e 0x1f2434b8c4306c6 0x21c43ba851b0bfe) (w 0x1872059c0e101aa 0x4f2061c329044a 0x4542a780b30142 0x1b1c0fd86a30a36)) (q (w 0x1f2437580c30cfa 0xd8c14c85ff10e2 0x219a050cc4306c2 0x1bac05080c300da) (w 0x21c41b083630f92 0x17fc14c851b1886 0x11400f8001108a 0x21340188029000e))) (q (q (w 0x2222036c65b00b6 0x1b4523889d1c92 0x11400f80290cb6 0x213402d8031000e) (w 0x31ea036c0311092 0xb44456854100d2 0x1274022800b0562 0xa400081670062)) (q (w 0x18c400f803b00b6 0x11402b800700da 0x6003806d093a 0x1b424e804500ad) (w 0x194445f4007800e 0x1b40188001000e 0x1e2ff8a7c8003 0x32e2005c001108d))))) (q (q (q (q (w 0x264435e401f86ba 0xa62ff84f508e2 0x16442848e0b19ad 0x6fc0a1403186ba) (w 0x1161ab8a7a8077 0x384a02bc3411071 0x15dc588405b9476 0x1b62f18c3480d3)) (q (w 0x22a050c7b91071 0x3062012c0b1004a 0x1e9c571408b81ca 0x32e1d889e28167) (w 0x3952067c1051071 0x9046bc40ef89da 0x33b41c485eb0536 0x1c5c15c890509da))) (q (q (w 0x1aac4c08b6111e2 0x60c18f86a50d46 0x41639f8c6281fb 0x20e208cc31f0f89) (w 0x13e45b0411d91ba 0x2982095c6a501fa 0x20e2099c4550aee 0x3f40a04135854e)) (q (w 0x319415c40fd8306 0xe0c1c48241120a 0x18042768a0a826f 0x51653c88388287) (w 0x271c0be85e514e5 0x3744824149863a 0x1f54552415182ea 0xbdc1b341558eaa)))) (q (q (q (w 0x55435c816282bb 0xd1c41c41638a02 0x5a60d1883882cf 0x20e20b5c2c71071) (w 0xb2441c416d8596 0x61e19a883882f3 0x20e20c5c33f1071 0x40c41c418d859e)) (q (w 0x3d607a88388207 0x20e2079c0f31071 0x6a441c40f781ee 0x6461518838831f) (w 0x20e20d1c2a51071 0x6cc41c41a98672 0x6b61a588388357 0x20e20d7ca671071))) (q (q (w 0x2af441c41b19596 0x6d650c88388367 0x20e20dcc3491071 0x2de441c41bd9706) (w 0x72627288388387 0x20e20e5cb6b1071 0x1e1c41c41cd96e2 0x75e5ed883883a7)) (q (w 0x20e20f0cbdf1071 0x2f6441c41e9979e 0x7c64bf883883d7 0x20e20f9cc391071) (w 0x28dc41c405380a6 0x82e64588388413 0x20e2108cc871071 0x340441c42219232)))))))) (q (q (q (q (w 0x89e67a8838844b 0x20e2115ce531071 0xac440342339db6 0x91e74c88388473) (w 0x20e2124ce8d1071 0x3ec41c42539cde 0x9664be883881f7 0x20e2130cde11071)) (q (w 0xdac41c4107820e 0x9c61b9883884db 0x20e213acaed1071 0x33ac41c429398ee) (w 0xa9651688388547 0x5c24785eb0da5 0x445542a78032 0xabe0708306855b))) (q (q (w 0x7160e2826712d5 0x30546a68bdd1779 0x373c33880310a3a 0x44443a8e81061e) (w 0x2e7c0728d7b021a 0x1c6402a403191f6 0xab403b88b48563 0xb1e06f881c8587)) (q (w 0x269a164c1cd0a91 0xc4c06642cb844e 0x2d6c6048670819b 0x4ce27c8132859b) (w 0x187a167ca6f0ee9 0x19b406342db864a 0x31e387871311e2 0x31c66d83211c49)))) (q (q (q (w 0x146c0be86dd1466 0x1542063c4fb09de 0x7ec4dc8aa901b6 0x28443f783591c4a) (w 0x1d7c3b18cdb0642 0x31e28d817d018e 0x346a069c0d30aa1 0x23f406040db8bc6)) (q (w 0x11ac01240c19302 0x26044a384de85bf 0xbbe0cb8e5a85c7 0xbc60df835d0721) (w 0x2d7a179c0450df5 0x164466842f589ee 0x208c195888485f3 0xc061318ea685ff))) (q (q (w 0xc0e19584fd16c1 0x5ee3bb845f02f5 0x21aa182c1150ff9 0x4546de8dbf1c3a) (w 0xc1e48d88f10a36 0x472184c79b0ba5 0x26e4589430b95e6 0x128a18acd571522)) (w 0xedc47889971396 0x18cc5190b26 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(2,1761352),(3,38388006945207401125904416),(5,102),(15,38388006751547119590703126),(17,19647332230744382502076436),(18,4219236426774196490002951008534662),(20,314474553079777631738218061849),(22,1761376),(23,240180014953544966570481205268),(24,11601929378630212678490551435515868087823087435801),(26,1744992),(29,89464680079549716725309476),(32,38388006954214600514904086),(34,1751935993403334700),(37,109958679560256),(40,14294892616),(41,104465886666804),(42,6490685544094246522600269032103968),(43,106115556941876),(45,314474553079777631738687881296),(52,54504919637412299927881258994663759942),(54,38387453493361539474415648),(59,16979255381),(65,767548819398283230912360677397),(67,314474553079750604642761220121),(69,6896712539471997906047566522613785),(72,8486204919017993052181),(73,15089778950056423038980),(74,1761364),(77,257522661221276443965124845590),(78,38388006850642804872552473),(79,10367579129515149041681),(80,103366039478324),(81,1761304),(82,6916616149398299423720199720386615),(83,1646678),(86,37782141979267691572305942),(89,63144820480370397701593158669098778656),(90,1842034374364053553),(91,38388006967746290789048373),(92,38388006895679902000422967),(94,12544200348019135275027),(95,1581182),(96,126035128867268016761905172),(97,114859316620756203868667949),(98,1974368),(99,2576106208142118839890548996939801),(100,2089056),(101,8377363106487111451337596804186152),(102,1842040971433844782),(103,117108525670452),(105,3468379716619109343251),(109,4612122919273859915805),(118,129661980063560699528552469),(119,4612122917624860950560),(120,10330856764956007989273),(121,84122639949876),(122,86321663205428),(123,117107988783156),(124,116556688949312),(125,783716505653289012),(126,20771276762515151198313905717109751816),(127,2292184663456931848695686485114912),(128,105015844151461),(129,86321663090740),(130,8052371654595078839079812725096469),(131,14295277620),(139,1787976884513071108),(140,4612100396326712680468),(141,215423632351545000857203523588),(142,104465886789684),(149,46691668908190594248489443575610941460),(150,963853893275656326),(153,4612194978516762591264),(154,12013690932),(155,53175367036407343559691659083895799828),(156,227806659927586938473215590408),(161,4612122919274396745760),(162,103366375022644),(164,37782510824075525559132180),(165,5152261935697389953410177455005721),(166,25692699239116721896062996),(168,96725429056282854917644313),(170,15938549880221713530900),(171,314474552489441271389002047513),(173,15237433991081509568534),(174,4648863263041232666651),(175,1080990367828746281),(177,37782068079683264107937804),(178,93091826302137192954470420),(179,103915459944500),(180,95119098552372),(181,103366039732276),(182,97867541938228),(183,1531277205459083284),(185,31132533327436932286980103),(188,103366039601204),(189,15348200029416728010769),(195,106115557187636),(197,106115557072948),(198,103365100077108),(199,92919806599220),(200,12282388532),(204,2535558721303479567159450054754309),(208,1747425245675167748),(209,12550823988),(212,103916399468596),(213,11074052148),(214,139100905775156),(215,103366375276596),(216,7084401000295847854108),(217,103915527053364),(218,100616321007668),(220,139100905914420),(222,1148518521837371444),(224,108202698242201285109817351),(225,100617059221556),(226,314470925933212746498435309600),(227,2089328375840462830992616904319001),(228,97866468073524),(229,124807187562548),(230,124805576818740),(233,824251650474549300),(235,1139516820878950452),(236,4685981958111276752969),(237,959372834509135924),(238,71947041447388937276398729787085160473),(239,1000352269387117550816654073881),(240,1139516820879081524),(242,1035927981531652233),(244,103366375145524),(245,869298640253255708),(246,105559559422016),(247,309519165554800378403482951705),(248,117107988676660),(249,959364588843016244),(252,257506036793989633953746829320),(253,217707194990636),(254,7047507509406495703176),(260,86321663098932),(261,100616925061172),(262,14093884496541143916583),(264,97867072053300),(268,2576145827663652890331965334962229),(272,84122639843380),(274,959367336950997044),(275,100615582687284),(277,100616455241780),(280,1744920),(281,1144014920733589556),(284,702645110458195989),(291,5608481308422950846488),(292,103366375317556),(293,38388006895679902000259104),(296,1581180),(297,67706967008217210703740956),(300,103364630306868),(301,10367633169960086642720),(302,314470925711982435748956061728),(304,139098758209588),(306,2271852729299684337516471925555249),(310,106115691372596),(312,864791743836618804),(314,103364026220596),(315,314474552489409757186928074780),(318,786456),(320,106115355779217),(321,15385147560759206092853),(322,12987070831176628543513),(324,1787959290313760772),(328,58492522500080392654285608421251424285),(329,117109934825524),(337,117110606168116),(338,106114818875444),(339,841892317138354110433968857093),(342,14227914836),(343,11363433067675876794373),(344,8782597829306885280506308427423776),(345,12618036865012607426579),(346,8782540869556344792471200375939080),(347,8032148673971773452304461754515488),(350,37782326446705681499455508),(352,4611978784842451255318),(353,1139537163924963430),(354,314470925933356879279032705049),(355,85767611424789),(356,107763146588212),(357,100615582834740),(358,551306617957315708254927436968549486313476),(359,106692389562949135944310825),(361,7379400274594278998037),(362,1022571721747150195295640870967),(363,3925312289969654181037755935318889187420348434),(365,14020088513049064382493),(367,40047557410410626946114397745225777286),(368,1126024165952250003),(369,15384998935372755279892),(375,89464532510094128935411720),(376,314473646274736963220765335593),(377,19647369106213182938324996),(378,21103786600415719801295125549762740253),(380,911162256478245238451875618857),(381,126035017979635242799349786),(383,9297978754047796494389),(384,111225344837137533896089641),(385,15385147560757058314260),(386,26296350433634148407255060),(387,1022576859423557065249462099972),(388,61147003104702867231287880841762832428),(389,968378385771298868),(392,122113314269277611119419424),(394,58491711198744486430295590488705859609),(396,124825760307802113252712527),(407,37479061875055253954797596),(414,139100905914525),(418,1843264),(424,26296424243129542303227924),(434,4648867771589669011500),(435,4648863265240792809516),(436,106115691372716),(439,140200551833772),(442,129755862302857),(445,124807321936022),(456,314473646274736963220564008998),(476,255041944849045820856086970372),(486,1035942826683719814),(487,314465182133603519358027694100),(490,7748766872050630666602952947908646),(491,702645111263600673),(492,257520848017045989605989679112),(493,12618144956902162473030),(501,106390084321065883868045337),(508,224306412503116),(515,37480131907821365780660252),(523,71947000788486286987382497846445211673),(530,279803768797938281253037219872),(532,2292152471877090238220027570757657),(534,115465402853049207104331808),(536,38386973832974677137874969),(539,224854020571180),(562,33853465129440271045066768),(563,11363757328498919055401),(566,623994323171112632275012427829),(585,279803768724151291762180300820),(586,38085332574790091650023473),(591,21103725755664602682581972468791435286),(595,774709306331340932),(642,279807698323500492044639010848),(646,31435871731111196889497625),(648,38388006873149807557795872),(649,945894393560867997995703713862),(657,4649011904371877331020),(667,10330559516384881221654),(677,257515709381291294091886362632),(684,1000293939306747561356342763552),(685,2292184663154700393794776561139737),(692,3568500366792677371036626714255007099146878982),(702,1639371844329447468),(703,61147003104704681136526135748672733228),(728,131957436235919),(730,76775681912113108056670382),(735,28412966809682178847457300),(749,279807698175895012607363776544),(758,68725181423645),(760,15790975927630359339028),(770,122113314206227216940310560),(775,1253472),(776,106115557081140),(788,99135717629532080812924953),(793,8762315419703491873508791253598240),(819,216055242866692),(821,1445708812874547232),(822,3449113),(823,213858904293420),(824,222652312633348),(825,279805582297442755326731616278),(826,224851335888900),(827,864776896871931929),(828,13614165527149926465544),(830,216057927548972),(831,980554901272057160655507292189),(832,11843318661460032880688),(835,34155733401252737667211269),(837,3318025),(839,13208377720165357969481),(841,216060075294796),(842,732948758678933967724783665156),(844,13208337187768711176199),(845,22065036237469306539098121),(846,3252503),(847,954875284611965065),(848,3318039),(851,1711436586065436741),(853,3514649),(854,3547417),(855,3219739),(859,3514653),(860,3547421),(862,38388006967742993730805780),(863,3350817),(865,3252517),(868,3252519),(873,11363577184513824161817),(876,3547433),(877,220458121805900),(878,222657145061452),(881,222105241501740),(882,29319845686869884097708052),(883,33852062992223840661471248),(888,139653077254168),(890,3547445),(897,487303126885849985666127102890798314111020),(901,2109625634075198725154377962881032),(908,3547457),(913,3318085),(916,38388006895682650913603616),(921,3481929),(922,2941257),(924,314470925933311839435676106760),(925,27381252195),(926,2072702),(927,3800421137435417001991),(928,1896082519909613618),(930,4612068869479718101021),(935,19647258394216945212899348),(937,762589200042650530363560067078),(939,11806479192864883712025),(943,11843381705806361255968),(946,122113314269304000203890720),(950,2231322579062905063612209149960214),(952,12618036865013211799574),(953,1135012671898640540),(961,1148518522240204950),(964,2576175538829538314154138227048489),(967,3481959),(969,257520848090864494397089906696),(970,38387564205347329960124464),(971,46734076452885),(973,4575283472122610548780),(975,10330424401798990340103),(977,12987016787981905371153),(978,314474553079777614144219832368),(983,3481969),(984,106389641527147772022104089),(987,1860053722890649650),(990,99136086640987943144554504),(991,27808430103891370167140360),(993,15384967400829514850324),(994,4612100396326377136148),(995,869298093987987519),(998,1720444883154198590),(1004,1837530776884428881),(1013,255041944922882352690147565590),(1014,139102516387892),(1016,314474552489432276284576596023),(1040,108203546837467422681391177),(1063,18135842874288826065534996),(1064,12819341489),(1070,1080990367829262441),(1073,37782510923150869070585881),(1074,29319919527918515348176916),(1076,1387141674538803220),(1081,1135039063399170237),(1082,38387564029689350561570836),(1086,279796513545776008663348224020),(1127,115464222261428487545389103),(1128,12618036868861838114889),(1129,12618036870511105556559),(1130,10330505474288394600455),(1132,2892057),(1133,240188780772654411993527296020),(1135,1035927981732978822),(1136,1720444885033271358),(1137,1540282755446382614),(1138,114860497212369227316109380),(1139,117110202761270),(1141,28412966809682178847457288),(1144,3383639),(1146,255044061059611549399232200712),(1147,3383607),(1148,314465182133603519358027825172),(1150,3416445),(1151,37783101264009320020279328),(1152,19647332235236435579535368),(1154,96725429056282854917668884),(1155,3320778767723322187780),(1157,14093884496544566927422),(1161,232759023736076107084845989908),(1162,2576106206327918440218564071989270),(1165,3383679),(1167,309521886228302930912586989648),(1169,7159948112750666827519010422333449),(1170,8322285632),(1171,84628386433217748785111057),(1172,105558754000960),(1173,5637734424),(1175,6443040792),(1176,69520245214845787398537369),(1177,31133234447846165530722324),(1179,8456732736),(1181,29319919505397767626555414),(1182,3137889),(1183,1724931989905735712),(1187,3416405),(1188,5756068766866458976280),(1190,29319919527919614859722784),(1191,3137845),(1192,3514721),(1193,29319919527907518755242016),(1195,3468379739159299039239),(1196,3449173),(1197,115465033918161135642271766),(1198,1873550777474744352),(1199,2072640),(1205,38385793097219529056239648),(1207,86321931657268),(1208,29319661241973535297241117),(1210,14130714927699797540944),(1211,1855536379099480096),(1212,3320765255823988736044),(1213,968374537145360519),(1216,3416373),(1217,2576175537922622588514282166984740),(1218,1022593785491953435013056020567),(1219,25692699239112873404039188),(1220,18135842811238431282331656),(1222,1535780805421957152),(1223,257515709381291294091886379016),(1225,29319845709414273399390228),(1226,3514709),(1227,3383655),(1232,314474553079777614144353992736),(1233,3800421132487614603289),(1234,703187724824897537175839735820),(1235,100615582834820),(1239,1715904446934171668),(1242,14020097521897922011165),(1248,1855518784765788192),(1254,4612122911576070422557),(1259,860288146155643045),(1260,8486511133005321936967),(1262,8855473093258928529472),(1263,38388006954230545581228102),(1264,3449161),(1266,257520848017045989606123896840),(1267,257520848090832965900962103304),(1268,8486204919017993150497),(1269,38387195238940657437827097),(1278,3449129),(1279,68625107374388231244060619943562633286),(1281,12987016787980898795549),(1282,279805582297442758076450619465),(1283,12986944719391476154397),(1284,1589839394113216572),(1285,37783433305411993916112928),(1286,37783433305410893599178784),(1287,1253462),(1288,11806488200064071442464),(1291,178676679950412),(1293,85768416796697),(1294,12544348967910376710169),(1295,1481734860644581396),(1298,7674566190327676338225),(1299,38388006841633956350369812),(1300,14351814601070975533060),(1301,1396149973036736550),(1305,217709342736460),(1306,1253460),(1311,3514711),(1314,3320765255824928448516),(1315,1581168),(1316,15200680120022714261529),(1320,38388006895679902000398401),(1322,85768417058849),(1323,16980295892),(1324,37782510914157413711216669),(1325,4612100396326712680473),(1326,1711437685778513980),(1327,14020088513050473570349),(1328,37782916796576829731733536),(1329,1589806406750928928),(1330,29319919527907518889558048),(1333,37783433354950489835978772),(1334,1974398),(1337,19647332235247982129446932),(1338,12987016787981905764384),(1343,10330415389651463372805),(1346,12544348973408069525572),(1347,15385147558008749203492),(1349,1441249191900184608),(1350,3121433),(1351,3514697),(1353,257515709381291302889053274120),(1354,279803768023161519357078847496),(1355,10330415394599735599109),(1356,14093884496544566927454),(1357,123622995615113317506555912),(1359,1873612350461542432),(1360,31133160660864922755940356),(1363,1711436584522055740),(1364,218254266122244),(1366,26297272838395678129823769),(1367,1253448),(1368,8782540868951955669640180626825224),(1370,12544348966810663755796),(1373,2629913),(1377,314474553079782138635239276582),(1378,123323420617480157859676189),(1380,15052980062794308763721),(1382,14093884491596093415511),(1384,11806425149670160670752),(1386,117657945956485),(1387,4612194975767178092576),(1388,4132561606655657492524),(1389,1072144329443128163047143702532),(1390,4132561614353581309996),(1392,12581147876616525348872),(1394,99136086609449551411879961),(1395,9371594577066536345673),(1396,1711436584052219964),(1397,8322211925),(1399,1017930077441392789),(1400,128452537793668148296753200),(1401,118209782145156),(1402,1974336),(1404,124826276857168573095288894),(1406,279807093712985204193264795680),(1407,8456732784),(1408,10846928735012546469897),(1412,14362312789),(1413,37782510954693660795731988),(1415,1481698022776799240),(1417,1842001386330562566),(1419,4132561602807366795308),(1420,279803768023161519357078741012),(1423,38388006841633956014825497),(1427,3579060206902842753046),(1429,1265547233580154912),(1431,29319845686869884097691656),(1435,11342749748),(1436,116551789518869),(1438,7707625171273862973942379900780590),(1441,2089024),(1442,1032256),(1443,1744982),(1444,7748194942240954539450896461865004),(1445,255041945254959768216600231956),(1448,623994323245169848737755209778),(1449,139652271947848),(1450,15237402456538739040278),(1452,34156250045217882449068076),(1454,100617259638807),(1456,15385147558008749203476),(1457,115154243070420634778779670),(1458,1035945576267300947),(1459,8855401035659521876039),(1462,111225344864155832655675433),(1463,12986944728737795022865),(1465,15348186522466875359270),(1466,108202919607636519171989542),(1469,38387453479834795660148768),(1471,111225861386506744732450857),(1474,8855301943827497287845),(1476,314470925933311840535187865622),(1477,38388006850642804537008153),(1478,954848893111279751),(1481,38388006895679902000087060),(1482,10330320810210863775751),(1483,1720444885033402430),(1485,3173083187703512612868),(1487,4685909893919564873760),(1489,1396149973036507155),(1490,1531277205727518788),(1491,79169199546393),(1492,12987079838376621940768),(1493,12986944727637813633041),(1494,104465886683271),(1497,108202698242201285109932073),(1498,12101532537847171063878),(1501,13023730101353877544982),(1502,12987016787981436035104),(1503,10330505466592283009046),(1504,106113677893648),(1505,968374535333232772),(1506,12987070831176964505632),(1507,1711436584052031547),(1508,1720444884831576111),(1510,33853243727977340482420752),(1512,14093884491595690663998),(1514,1711436584052072507),(1518,13023815693936053395461),(1521,1720444882952609847),(1523,99135754491495030974652441),(1524,11806488233050628382752),(1526,25389360799404313821626372),(1527,99136086636478846428848196),(1528,6936898554770341732061924385153049),(1529,309514329408786528776199782420),(1530,1261025489527685125),(1531,1819489987478298665),(1533,314474552415622775944287592494),(1535,19647332235236435579551764),(1538,959372835784204340),(1539,1445725307562344510),(1541,15348159500319019548710),(1542,96718751479049958212427805),(1544,15053106167432971141196),(1545,1616826354777866278),(1546,1824027674583752780),(1547,1783495277937418316),(1548,6896712539471997906047565113270292),(1549,4685981958111478079561),(1550,257506036793998641153001570312),(1551,12987070831177568526368),(1552,111225787599515054718165033),(1553,222854899623056136559195734025),(1555,38385793119740276307787798),(1559,29319919527918515347783700),(1561,126452360945775),(1562,38387896273767753061204000),(1563,1720444885033402462),(1571,14020088513050138124341),(1572,12987016787982040137801),(1573,12986944728737324933137),(1574,1720444884026351671),(1575,4612240023311276949550),(1576,314474553079800153585719410768),(1577,314474553079777614144354091049),(1578,12618144960200965808201),(1579,954848891298914397),(1580,32946770778245046251143196),(1583,14093884491596093440062),(1584,279807698175895011507852148768),(1585,1787975784867209222),(1588,29319661241973536102719517),(1590,1531274456545263635),(1598,14093884491595489370191),(1599,1842020078028251140),(1600,6936816844380297962602180143947780),(1601,106390084321065883868069917),(1607,4612122917624860639254),(1608,114859759342597481028755488),(1610,12617964804669589348377),(1614,10330613566177009647636),(1615,12544222866020157857817),(1616,269898132273188613892830797868),(1617,8620331124837915860719091705299020),(1620,1769943792292634630),(1622,1950091627557437460),(1623,26297162157915840696205332),(1624,13023838211936606199833),(1625,11843246591219194896409),(1626,1819489987813892140),(1630,93091900179186579986096153),(1631,10330613570575056158737),(1636,14093884498192760496175),(1638,93696436884977388666396697),(1639,111225344864159680946511889),(1640,111225344864159681416273961),(1643,38387453493361538668937248),(1645,11806353092076257116189),(1648,114860497212371975625351241),(1649,12544348973407935283220),(1650,14020088513048997437500),(1651,6235508460302409310281),(1655,26297272815874931079487513),(1656,49187358565163374123765973602665807880),(1657,51509674085803495879067913687473897476),(1659,1837528577726980174),(1660,38386715538020300621275180),(1661,7261830578286269596025549368918039),(1663,110513804173376),(1666,83569393803297),(1667,1842018980395655174),(1668,15385147560759206117436),(1671,14020088513049064284205),(1672,47834460495901),(1673,1824004580007124998),(1674,15385147558008279416877),(1676,1787969185918369801),(1679,279805884528888644087987830792),(1682,1540298698364862486),(1683,279805582112943788293202976836),(1688,68310360011387797246804053),(1691,1825632291588037682010163356295174),(1693,279800745155142597782351831044),(1695,1337599329254555670),(1698,31133160651856074234175506),(1699,4612122914324513988633),(1700,12986944723789791436832),(1702,1837521980522930254),(1705,15385147574503101579341),(1706,7424129475846127265390361259204661),(1710,13577312602188096593959),(1711,7464233777429770646554098381996108),(1712,38387564200849228427763744),(1713,765085332285319236583472726060),(1715,38386900045993434027507756),(1716,12987070831176427577376),(1718,14294892568),(1719,314473646385417427662821318697),(1720,116556554960980),(1721,131948912214040),(1725,210469454010749894714980565017),(1726,126454105686088),(1729,17531416839961858464342022),(1730,279807697917532493240246542368),(1731,2576145827361938038853907807453232),(1732,111225344864159682557190192),(1733,3579078225700204052500),(1734,8276203673190637081293222075170845),(1739,954848886466486293),(1740,99135754491495030840303621),(1743,1783478785128718412),(1746,27203967239142594794635270),(1749,11843273613917410631702),(1750,14093884498193834369086),(1751,123622995615123214654767129),(1752,12544848909800682725396),(1754,37783101318059662709833774),(1755,240188780772717484930513690649),(1757,6247205010708643570906818345869332),(1759,103367843486942513972305945),(1762,12987079838376689000521),(1766,124826276857169123925016614),(1767,1842007985816510510),(1768,97020982960991158001016894),(1769,4612122914324849532953),(1770,38386973868998523199995908),(1771,37782252628212986168188974),(1779,869295345343234214),(1780,314474552969101674194794111049),(1782,118209782268051),(1783,2072688),(1784,180758892994059742028555821076),(1785,38388006882169101775986713),(1786,314473646385412919117069566022),(1787,11806488200064608370720),(1788,279803768724151286813908172808),(1789,314474553079777614144354091056),(1790,126457260597391),(1793,14093884496543895789647),(1794,19647184611749197334495236),(1795,6896247072203837765527830072967172),(1796,99135754491495030840434713),(1799,106390084249001693230407705),(1801,14093884498193834369118),(1802,2576175538829759688598221079699511),(1805,13577312605488242360365),(1809,12101532538946816909380),(1810,1819524072808636460),(1811,15385147574503235821645),(1813,13208422760010325221414),(1816,12544200348022356475909),(1817,111225344837124888237309997),(1818,15503646772),(1820,85768417288277),(1821,762659318920820336917485920260),(1822,1012738319093439253095324467204),(1825,102762089251001896586608646),(1831,869295345343234198),(1832,10920940892388331790341),(1835,11363487112520941248532),(1840,15385156547615750807578),(1841,1783494178157273166),(1842,9298113844446847803421),(1843,1711436585126035507),(1845,8264843959344669401113),(1851,128453054316015210472013865),(1852,14020088505352482988085),(1853,11363577191111498047513),(1860,1646616),(1867,100064081485887),(1873,9371648620262064889941),(1876,7121298999746992775313),(1883,1842018978516606982),(1884,83568722632727),(1885,126452293746752),(1887,8195039380925048233427537897201717),(1891,1315084628981489668),(1896,85772108210197),(1898,9371648634557662142485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613987 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246c478851b12b5 0xc9e01e86748643 0x335a196c45b16dd 0x1f5452f433188b2) (w 0xcd62ff86f51ac6 0xb6a198c1830661 0x39404142db8a02 0xcde58083e48107)) (q (w 0x8fe5e4823f1c55 0x291219cccb31819 0x122c246840501c6 0x12442028c188677) (w 0x9de13b8aea867f 0x2ce215831f0165 0x1a24711832d00e1 0x36463186671466))) (q (q (w 0x1ef427983df007a 0x203a01ec459174a 0x1b8a11ccd970472 0x4542df42cd859a) (w 0xd6c1ab82cc8683 0x164424f81d8859b 0x8345154343822a 0x8361b188f71236)) (q (w 0xc4205cc0b915d5 0x2b421a3ca970ce2 0x202c40b8819063e 0x7f60fe82e68693) (w 0x16444cb891b07a9 0xd3612488368697 0xc9a1a7c60119c9 0x561f383df002a)))) (q (q (q (w 0x20ca193c10d1451 0x22ea1abcc571cca 0x224a1b5c8b100ee 0x23f4472436d88da) (w 0xd2c3674371928e 0x384031898886e7 0x13cc1cd898680c7 0xa7405e84750e46)) (q (w 0x17403183470622 0x1c444ca898900de 0x1bcc355813b1302 0x20da1bcc183057e) (w 0xac43da4381966e 0xe2e1398cd10bb6 0x38942ac819706f1 0x113c29386dd16f6))) (q (q (w 0x15b427984eb0716 0x3942c8818304e6 0x1b60368c2e86f3 0x5042a98af10d51) (w 0x15b40378b1910fa 0x7fa1c6c18304e6 0x25d431b438f966e 0x14c096811c8727)) (q (w 0x7141ae80308737 0x20da018c1830532 0x9b418541c5840e 0xc2e27a8840840f) (w 0x3cc1cfc13502d9 0xe861b4811c81e7 0xe9644c84f7104d 0x1dd462789970d1d))))) (q (q (q (q (w 0x283429a8a610bc2 0xea65428aea874f 0x2abc5078c1b0015 0x194c424884d108a) (w 0x20da1d5c65d0992 0x6fc549407980f2 0xece60d883e875b 0x20da1ddc3030eed)) (q (w 0x9a421b42038406 0x373c1c1838906b2 0x5dc50643bd9422 0x13e462843bf89fa) (w 0x445a43c18aee 0x6e40e781fc8787 0x6440e980a1004e 0x73c0d940a1831e))) (q (q (w 0x2a20c7c19105ce 0x95c007809700fa 0x24c417381230242 0x6cc1b781bd031e) (w 0x6440bc819102ce 0x341440e896f0fd2 0x183c0b8817d030a 0x60c064407d9006)) (q (w 0x5d4401407d80fa 0x34144224097903a 0xf5c73588128153 0x1f671a807c8193) (w 0x2952090c471144d 0xb2c307823312de 0x60c3fb412380fa 0x61440941678fca)))) (q (q (q (w 0x48c05441d382fe 0x131c5a5883e83fb 0x3440008847106e 0x924165c19102f2) (w 0x3c094884308e2 0x42c0fe884104b2 0x7ce0d9819103e6 0xb2c4248ce7107d)) (q (w 0x2c4238846b08d2 0x14c42081011086 0x84c094804d008e 0x9640f9800f019e) (w 0x6440a281af02f2 0x7f400088470216 0x196c424404782e2 0x93c1c7883718a6))) (q (q (w 0x1f4426835504aa 0x1ce2026c001108e 0x9403788490892 0x210c263883f05be) (w 0x211c085800f024e 0x2b52012c8370002 0x93412b80250976 0x13402982e7031e)) (q (w 0xc340d981ad1096 0x7f40c8884d008e 0x200c091817100fa 0x48c40140258246) (w 0x960128047974e 0x2be42c887a919a1 0x213442388491086 0x11a425d885d107e)))))) (q (q (q (q (q (w 0x20dc5c280b10892 0x3c024804f03aa 0x403e817106ee 0x6bc07a810306aa) (w 0xbac0e1865b0366 0x1f40c8811d0466 0x25c023802503fa 0x98400740258246)) (q (w 0x11e0c8897b0142 0x34435680f10465 0x11641c68d850c66 0x9cc2b684bd107e) (w 0x211c4268591004a 0xbd4420404d8002 0x20fc08e84b906aa 0x11c25e8af3103a))) (q (q (w 0x213402688370142 0x94000864b108e 0x11e42584bb108a 0x3584026c4c3107d) (w 0x195c423884d108a 0x210c52b80010c96 0x37bc4258025008e 0x99c2bf40479096)) (q (w 0x25e397862880fb 0x2baa050c0011d75 0x74c0b340b1943a 0x4065288aea81e3) (w 0x2baa081cb9315d5 0x307c57541239716 0x5c67138aea82cf 0x379a0c7cb0b15d5)))) (q (q (q (w 0x21c57541af8322 0x27604e8aea810f 0x24520e1c56d0601 0x14643c941d386ba) (w 0x2b60568aea83e7 0x3020fec243047d 0x92c57540c1863e 0x8ce2ff88ce8427)) (q (w 0x3282017c183005d 0x38c153423f843e 0x92e14388368493 0x20da0d2c1a5106d) (w 0x9ec41b416982d2 0x95e1458836849f 0x20da12cc28d106d 0x9fc41b4261851e))) (q (q (w 0x216042883684f7 0x20da03fc07f106d 0x1ec41b407580ea 0x73e0e7883680f7) (w 0x20da0e8c1d1106d 0x20441b41a7834e 0x7560ea88368103 0x20da0ffc1ff106d)) (q (w 0x80441b4205840a 0x78e0f381e28403 0x472095c31f0255 0xe042a441e784da) (w 0xa1e0ea800e84ff 0xa2e13b83250fe1 0x114427c857b14c1 0x2f142028aa0851b))))) (q (q (q (q (w 0x1d843c083a9192a 0x105c06b80e30eaa 0x323c23882c117e6 0x1b9a147c183022a) (w 0xb8414342a79792 0x19c2143c37b05da 0x2a6a165cd1318da 0x54a16fc35b1656)) (q (w 0x14746a6415389b2 0x2242170c5350a66 0xbd600088150756 0xc06125827b0429) (w 0xdee3f087910a25 0x1f1a1c7c4f51cf1 0xa5c0d182d90502 0xa6426a87b68503))) (q (q (w 0x10c6c1842f1b6a 0x2a642ab8555048a 0x246c4cb85911b5a 0x10e30c83170652) (w 0x91606a829d0575 0x206040807b001d 0x15ac03782730e15 0x1f545538bb285b3)) (q (w 0xea637586f5132e 0x37b4174825503c5 0x7da1e2c2ab024e 0xdce139856d06e6) (w 0xf1e0e288df0405 0xbb417589d70409 0xbae0e78214840b 0x11921e4c56b1585)))) (q (q (q (w 0x164419a43cb880a 0xf5e1c081b487ab 0x2b621f3c24f0429 0x48441643e98826) (w 0x1ec102820287db 0x21440ff420583aa 0x16745cb43f185ce 0x130c44e43f386be)) (q (w 0x18440e781ae87eb 0x5a40e2418b8316 0x5a60e88049042a 0x7fa0d7c3810a99) (w 0xabc640416982d2 0xfee46885eb08ee 0x8be11782350389 0x4a60ea81290455))) (q (q (w 0xf205ac0b507f1 0x122400a403d8912 0x86c719422b81b2 0x7600e82f28437) (w 0x2dd211ac5e70d1d 0xa7c17d42f3836e 0x1abc33e814f0c06 0x7fa13cc2790dd2)) (q (w 0x15dc311429f836e 0xbee731834f1466 0x251c47e8ae919c5 0x95c75443fd89ea) (w 0x95c04281c487ff 0x10060d1816a810b 0xdc62ba839506e1 0xd92201ca571095))))))) (q (q (q (q (q (q (w 0x72c57743658436 0x9d61048274881b 0x1ec41c684891c11 0x15c13a440f88b2) (w 0x10467288e3084eb 0xeac40442cd859a 0x1140d0441390ee 0x34242be8622808b)) (q (w 0x2c5a0d0c4f511fa 0x13d41c78d0917aa 0x2f1a20ac31f11fa 0x43464e4419862e) (w 0x80220dc6711a26 0x295441e42018702 0x107e75188b0883b 0x1b0c68c8ec70489))) (q (q (w 0x29d2122c249182e 0x8ea210c8cd083e 0x59431d423b834e 0x116417c41658c6a) (w 0x14a41de8d4c85f3 0xef41fc44238a3a 0xef628b84510a56 0xf7e1ef8c2307c9)) (q (w 0xaee15c832f0575 0xbaa011c29b0045 0xba417682170552 0xcbe39e884a85d7) (w 0x165c198442789ea 0x30cc07f43318a3a 0x8c198842f816a 0x165c28244338306)))) (q (q (q (w 0x15d47128979182a 0xcf410a862f042e 0xbb42f982a9039e 0xd7c1ac835505d2) (w 0x1e0402a8532867b 0x14dc35586ad0e2e 0x4219833d0216 0x10ce0c180e508b2)) (q (w 0x10ba12ec51d04b9 0x1c4c4f0822b0046 0x9746a686dd0eca 0x8ae22c84f309d6) (w 0x361c3d7826f00f9 0x11645e885970fbe 0x23e42cc8dce80fb 0x1f46a680b51b0e))) (q (q (w 0x1f629484f309d6 0x3ac01e442f90d2 0x251c4f08951085e 0x1f743f0837f0dea) (w 0x317c6c387e30fb6 0xdfe294800b0b22 0x8aa092c1251005 0x3622115c00106fe)) (q (w 0x2c6e685910f52 0xbb4294837d036e 0x13a41158355067a 0x116427984eb0c2a) (w 0x13ac2748433024a 0xdea092c42709e6 0x14741d782e112a2 0x116413780b5086e))))) (q (q (q (q (w 0x18cc15885da8457 0xd6422c85910456 0x494424422b86be 0x2dec22780b4824b) (w 0x8c1e7821919ae 0x49609280048433 0x278401ec9510079 0x1c443898717128e)) (q (w 0x164407f426f81d6 0x3fa158c881016a 0x3fe05a89790b32 0x3fc43a80010561) (w 0xac60c183310046 0xd7411580011101 0xac607281830562 0x9bc011887501fd))) (q (q (w 0x13ac12e86dd0eca 0x1f8a07fc45909e6 0x1f45f1830f195a 0xf203ec5290532) (w 0x1bf437f89470e66 0x1f404180eb0df2 0x13cc158883b01fe 0x1cf474b849d09d6)) (q (w 0xf642481250c2a 0xa244c089470491 0x181401782df0e22 0x1b7451980b512f2) (w 0x8c27984eb1a9a 0x60c6bd831b01ca 0xf400240238532 0x26046dd87c2800b)))) (q (q (q (w 0x8c28e8218805f 0x60c07284f309d6 0x1c5c09b402386ba 0xf635286ab1302) (w 0x2e52002c6550009 0xa74389811f0cda 0x1f6539838317fe 0x251c33682450281)) (q (w 0x1f438887131302 0xadc10c869d00aa 0x39422c84f309d6 0x20fc2b5884680fb) (w 0x1432a80011092 0x1625c8841097a 0x20e40a856b1019 0xe942b5822b00f9))) (q (q (w 0x3244008023097a 0x13cc4178831097e 0x149424e84eb09ee 0x1954325841f0002) (w 0x1625c80051082 0x212c011c4b90615 0x3892002c00500fb 0x1e0207fc35505d6)) (q (w 0x1ab41a34125856a 0x395c18441378e32 0x1c4438a89810f5e 0x164c668421984e6) (w 0x15b438a82190f5e 0x541d78d4c8433 0x265c48d89e10a26 0xe2c3d487ad0a52)))))) (q (q (q (q (q (w 0x364279845905f2 0x1e5c2c8856d0912 0x12fc40b4015865e 0x59200ac0e5002a) (w 0xe2c21186f51236 0xbe410c87b50f52 0x13cc2c8856d08b2 0xde4401416589d6)) (q (w 0x540b28aaf065e 0x1404a8849065e 0x212a002c00b0046 0x8c00280158caa) (w 0xf12002c4bb108a 0xe0a006c001001a 0x1f44224023980e 0x596002895e80fb))) (q (q (w 0x22b210cc5910725 0x22aa115c8cb09ea 0x1f2122c8c709ea 0x24fc701407d82ca) (w 0xe646cc41658896 0x2074280884084bb 0x20f432f807c84df 0x25244074005800a)) (q (w 0xa261d5883c80fb 0xac623a84731a89 0x43438c86ad0ad1 0x2ec34d410d8222) (w 0x1b940a0824105ee 0x336c0a881610712 0x2ee0c1831d01ba 0x1d945de8c150a61)))) (q (q (q (w 0x1aac35687170f02 0x251c3bb87a282a3 0x47c00180bd00e6 0xe01c868b0d42) (w 0x26044a382491c0d 0xe400187650e22 0x60c0a881410a6e 0x2cc29a400381ca)) (q (w 0x23f438b87810a62 0x1ce35286ab0d5a 0x1f5422587190779 0x17fc52e8a0d1416) (w 0x287c12e40b3863e 0xe64165411f8732 0x8344ca86e30922 0x54607286eb0de6))) (q (q (w 0x123430d85e70085 0x1a94351894711fa 0x10e35681550bfe 0x2db204cc0990475) (w 0x15c42c881bf0cf2 0x8ee167852c841b 0x926701893d1b89 0x97654381970341)) (q (w 0x23f420c8ce112f1 0xc5c6da42b5928e 0x147428b8ca2856f 0xb3e03683970ef6) (w 0x2ee37a86b90175 0x123460c805518f9 0x16443478d5e80ab 0x11cc02a88150106))))) (q (q (q (q (w 0x246c3d7848d0bce 0x1c643568947132e 0x1e043bb87750ef6 0x11644c98535072e) (w 0x200c02ac0e50306 0xa16fc6150002 0xb7c406889f0062 0x2544248001093a)) (q (w 0x22a001c02d000a 0x265c1cb848d046a 0x1dd44c986ad128e 0x60c22c87810eee) (w 0x229445887b101ca 0x206c46488c3119a 0x4002895f0006 0xefa001c4bb0972))) (q (q (w 0x296446340318656 0x357a045c9e9105e 0x1ebc0fe8e1b056a 0x145c1cb89971236) (w 0x1ddc3ba877b0a3a 0x29d4036899318c2 0x2562b5859108b2 0x422c808b1436)) (q (w 0x6544ac8db083fb 0x26d415e85750f9e 0x200440c832b18a2 0x1164045856b03fa) (w 0x327a045c001000a 0x11544ac801b148a 0xaf40b1842b0a2e 0xcac61a80310f9e)))) (q (q (q (w 0x16442ff89b502ee 0x203444f88a3104e 0x212400080050116 0x22e25c88410472) (w 0x39471d88d502a1 0xffc04c836882a3 0x20f441d87e904ae 0xaf4186831702a2)) (q (w 0x15e460a86c5033e 0xf0462880430aea 0x60442585ff00b6 0x2c2b58095023e) (w 0x2104401845901ca 0x22c424883f0972 0x296c02a4043800a 0x10c1bb866080ab))) (q (q (w 0x12ec42280030976 0x6ec33c4003909a 0x1e6a021c1c304c6 0x386c2e583970a2e) (w 0x1eac7048dc50a5a 0x22e22c872f0eee 0x65c3cd82bb0431 0x178c23986d30492)) (q (w 0x124424683970bd6 0x10c0458981128e 0x57c30a800b0b22 0x5dc000805508b2) (w 0x2104072806f1bf2 0x145c15b40558972 0x16c62887c50492 0x2c021884b0bfe)))))))) (q (q (q (q (q (q (q (w 0x57c072806f00aa 0x422c84b91082 0x14d4167899280ab 0x154401409588b2) (w 0x2aec1de4055907e 0x11d41da8dd48133 0x1e042468be70a5e 0x1aa435689470e66)) (q (w 0x1efc0a083970d4a 0x7020a8c11f00de 0x265c2468e430bce 0x1a94351844b128e) (w 0x1efc0a0815107a6 0x154424415180de 0x706570849080ab 0x2f9a02ac0550059))) (q (q (w 0x251c399848d0562 0x1bc0e086a50d52 0x1a6439a83de8383 0x390c2f38473076a) (w 0x213205ec48d017a 0xe002800300aa 0x17ac362819f0da5 0x1ebc24682cb0436)) (q (w 0xf7437a894705c6 0x1e043bb877b00be 0x264c53a8b2f0732 0x60c5a1405588b2) (w 0x1402a88408387 0xc25c81c31092 0x20fc40184b91672 0x9cc092402d805a)))) (q (q (q (w 0x60c6fc4055871a 0x152092c891118a 0x22ac44587b10306 0xe3441e405580de) (w 0x1bc02a80e5024a 0x19ac1a4405586da 0x318c47e82fa824b 0x7dc1da83af0da2)) (q (w 0x70e139831f152a 0x1544058d050249 0x192c329836d08b2 0x20fc000815f0972) (w 0x12ec001802d108a 0x741c14003800a 0x1ddc38c8b61150e 0xc7c56b85350f02))) (q (q (w 0xb652d88a8803b 0xa02ac3fd0eed 0x2102001c4bd097e 0x7f642581f79ba6) (w 0x1a7a10cc9470595 0x69c0e2854d0b6a 0x69e107824b0b0a 0x712107caf50005)) (q (w 0x7f20f2c1ff03ca 0x212a0fec4b90caa 0x7f4454865514b6 0x7f640184bb0972) (w 0x2ce46480b3118d 0x60c46d80990281 0x60c597844b00de 0x140fe409980de))))) (q (q (q (q (w 0x231a001c20f0006 0xa002c8ab1ba6 0xbcc4ff4003897e 0x7f61d88591132e) (w 0x83e1db85211be9 0xbc0ce87591c79 0x2d414e8dfb1c4a 0xf5473d82b9057e)) (q (w 0x1b7423880e5063e 0x2c4c48940b587f2 0x6764ab8b2707f2 0x2b1436580cb0ee9) (w 0x346463f86711b3e 0x44c087854b00ca 0x60c06e87eb09f6 0x86e1d8842908b2))) (q (q (w 0x2c4c11ac12b0275 0x2c9c4c783f900be 0x17e1d8818301de 0xfe468c8b1301f9) (w 0x60c07785191b3e 0x113c4bb40fd8762 0xa6c24a42398632 0x92e4278bff0e9e)) (q (w 0x238a12bc6810711 0x1bac1db88f10a46 0x2bac18f8cbd155a 0x32fc46c8c4a84c7) (w 0x7e608581f88537 0x2c4c032812b14fd 0x13e41fc819d18fe 0x146c394816512ae)))) (q (q (q (w 0x19618f81830bfe 0x236a095c1830469 0x114420383f91626 0x315409b8760846b) (w 0x23ac4f3810f046a 0xec4575851b12ae 0x60c037856f03e6 0x13f40398140826f)) (q (w 0x10da039c18301ba 0x2fa41c48cf7043e 0x1c5c52e861d07e6 0x1a8c35588fd1236) (w 0x9e211ac5ff0d4a 0x260447e80d50186 0x10437c83510486 0x454666835d184e))) (q (q (w 0x1062ff831f0532 0x17fc52e8c590c39 0x1c5c48283e88187 0x1aac4c08b610182) (w 0x90e18f81410d4a 0x168213cc3591c09 0x140c61b862907ee 0x246c4f0839d150e)) (q (w 0x1c4438981970af6 0xc4471280070e1e 0x1e84392876f17ee 0x3546548b130ce2) (w 0xd6412180e501c2 0xc7c4ab802306be 0xbc35240078bfe 0xf2017c0e50282)))))) (q (q (q (q (q (w 0x640a6403d863e 0xf409d8c7f002e 0x11c4072831f005e 0x5e52d84ff07f2) (w 0x17440348593142d 0x3694693402f8ba6 0x14b45048a04807b 0x298c196406988b2)) (q (w 0x374466d414d830a 0x116400e41858a36 0x355200ec4fd02fa 0x1e6c3d081970076) (w 0x25445b68a070d26 0x95c47b89fd0f5e 0x1c4c38a8717139a 0x2b4413985710e1e))) (q (q (w 0x90e18e817d08b2 0x5f427e80db1299 0x904134841481b7 0x59c53289530eee) (w 0x59e575831f09ea 0x95e2b783b10759 0x3afc670834f0db9 0x1c543e887510fbe)) (q (w 0x13f45064269863e 0x306c413429d8656 0xac6418882f106a 0x213400583b31091) (w 0xad60018843108a 0x212215bc56b0685 0x2ea15dc00b1836 0x1ec43c087190d5a)))) (q (q (q (w 0x178449140bb8436 0x192c15a421b9a3e 0xb2e0018842857f 0xb3e40a8863118d) (w 0x218c08a87eb1129 0x13f4092801c85bf 0x194c16f88191016 0x49622c8001059e)) (q (w 0x25c41d584c51115 0x7442542df88b2 0x1464121401d85be 0xc7400e84250a2a) (w 0x76318812505be 0x5dc40183ab0839 0xb2c15a801d024b 0x131440b401d857e))) (q (q (w 0x744658b5110c6 0xafc16580030532 0xa1410d8030803b 0x15ac1d8845902ee) (w 0x2d642e8403189fa 0x15e42bb823f0f5e 0xa74530877b0c06 0xeac43b817d0a6a)) (q (w 0x145428c80311012 0x11642b584fd00d2 0x220c440888505fe 0xafc00082cb003a) (w 0x13f41dd8a74803b 0x440a88c701ba 0xc601888948437 0xc42b584590175))))) (q (q (q (q (w 0x155a018c2d10ca6 0x2d644cb87af1aba 0x1dd43bd85191b6a 0x178430185790aee) (w 0x3bc530853500d2 0x206419584fd053a 0x86c1d8856b0062 0x194c405403188b2)) (q (w 0xc6018817702fa 0x13f44f289230509 0x281c07e406982ee 0xc0c08781130eee) (w 0x194c44987eb01b6 0x4462800316ce 0x232c40b817701ba 0xb2c00e82b50062))) (q (q (w 0x31a451a401d857e 0xc622c812f05ea 0xba05dc2bf1095 0x15dc11f89e10f5e) (w 0x180c28c87790ef6 0x3bc06d853514c2 0xc7405d84fd053a 0xec422c82df12e2)) (q (w 0xb2c00e80310ad6 0x212400e83ab083a 0x76422883f103a 0x206a017c19b00c5) (w 0x24aa018c8970756 0x295c457406387a2 0x2ee57580030986 0x43c63f8aa91b19)))) (q (q (q (w 0x206a0cdca030226 0x2ec00e421b8996 0x130c43d40bb8596 0x8fe19588631a8e) (w 0x1f6400d82230125 0x58c15e845f08aa 0xcac07489711b16 0xeac445401b89fa)) (q (w 0x6c049c4c3101e 0x1982074c849047e 0x66a111c3770c2a 0x220c12589a50026) (w 0x218c03987770d6e 0xcac06e83030be2 0x6c031401389fa 0xa642628b5080c7))) (q (q (w 0xc0318883102e 0x3a431880130c2a 0x2ec00e80e90446 0x11c43a240138596) (w 0x4c0bb817d0126 0x2ec19582cb003a 0x6c26180f88027 0xcac27e87291092)) (q (w 0x90410e815c80c7 0x1adc3ab89a502c2 0xc0c2f881490e22 0xcac06e872900c6) (w 0x24aa031c2d109fa 0x18c1e888490036 0x4c05d82cb003a 0x6e1d588028027))))))) (q (q (q (q (q (q (w 0x211440e81250025 0x7632b884a8027 0x164448d82d51b59 0x1ce2908db480c7) (w 0x210200dc01b1079 0x210c00984c11a22 0x27446440138006 0x4c40e40939156)) (q (w 0x36d473b82688027 0xd7c1ac87950a3e 0x9cc18f81d918a6 0xecc42240bb8ada) (w 0x210c39e80e98016 0x3e6261884b0006 0x2fbc23c80190ccd 0x32c4f088d10d8e))) (q (q (w 0xe43ba877911e2 0x15ac1d889e70a66 0x192c464401988b2 0x496261889e8197) (w 0x212407c80030805 0x3a416540f9803a 0x6433940e98986 0x3a607480be8033)) (q (w 0x20f20a4c6531149 0x44c07e40e981d2 0x116447f805f021e 0x60c07c831f0ad6) (w 0x3a4165800b107e 0x19cc08a801880bf 0xb2c02f800b107e 0x211426180e90306)))) (q (q (q (w 0x24ec5898ac88033 0x4541a08173164e 0x194c466405f8532 0x3f414681fa81d3) (w 0xb0407080d51552 0x4541828173038e 0x3f60c1831f0532 0x2aa200cc0191091)) (q (w 0x399c69282af0226 0x10640fd8db50c36 0x57628a83150a52 0x57462484f907f5) (w 0x1ecc3bd82b31842 0x1bd447e88f10632 0x1cb454787330d5a 0x2b9402187370e5e))) (q (q (w 0x57c1d8845900de 0x3e4005883f0002 0x211426180190596 0x13e422889e48033) (w 0x8c400c884882bb 0x20341d588888033 0x5f647e80c282e7 0x10200cc4c10031)) (q (w 0x37cc00f851f02fe 0x4bc2664041822a 0x24ca0cdc0190006 0x11c414c8117020a) (w 0x45e0cd801a820b 0xe3a002c0051179 0x26540cf87d30af2 0x13d418f816f057a))))) (q (q (q (q (w 0x15e42f087028337 0x1e3c1c7861f0832 0xc7c3ac875d11fa 0x116469383970ad6) (w 0x13d42388a050a2a 0x187c2f08cfa833f 0x1cbc39688fd132e 0x67c3b8803907ca)) (q (w 0x1b24082819b1a0e 0x14646cf83f90d86 0x28141cb83990a2a 0x210423884f51a4e) (w 0xc7c2b583b108b2 0x3e408b8019107e 0x2c0018843108a 0x71e00c88408337))) (q (q (w 0xf401c803f0385 0x234c3b880d90a2a 0x13d40cf8119140a 0x210c22c81c708e2) (w 0x3e4000815f0006 0x21140cd883f0016 0x21c5a24039822e 0x211416580191082)) (q (w 0x640fb403d8036 0x98a01ec03d01f2 0xf4422403f822a 0xe601c84cb1006) (w 0xf625283b90945 0xf8201cc0391091 0x367c6d2807108a2 0x23444698bab0a2a)))) (q (q (q (w 0x11c439787590eee 0x682038c6670d12 0x318c3ce80711a2a 0x11c414c873f1a0e) (w 0x3ac06c8dd3063e 0x1e6412e86f880e3 0xea4082846719e6 0x11c414c873f037e)) (q (w 0x21e08c80eb063e 0xf92082c3450071 0x1e3c4104117961e 0x2d415c82690bd2) (w 0x13fc072831f066a 0x83c2c88a5b09e2 0x213205ac4710bfe 0x2c05a819b8ca2))) (q (q (w 0x3e40828039038e 0x172419b40b58596 0x38941e4838504ce 0x15ac17d86c90dba) (w 0x333c67b86bf0312 0x29746238a5f176a 0x1c3c3e4872d0f52 0x83c28f883b03fa)) (q (w 0x5642b583b103b2 0x2dc238831f0a4a 0x149449785910bfe 0xb2c05a81c70016) (w 0x4c07c8039020a 0x2d432886f08027 0xfa009c0130072 0xfe52d84f109fe)))))) (q (q (q (q (q (w 0x2c42080bb107d 0x4c08280f90032 0xe40cd80031086 0x2b340398b7e8027) (w 0x1f4448d87af1c26 0x131c00940198f92 0x592009c8490072 0x2fc40ad40398a3a)) (q (w 0x1ce28d88f10642 0x4a05ac4c31111 0x323c02f40b795ea 0x230c1d880fd0306) (w 0xfa02fc1151192 0x21fc0028cef0082 0x1dc24380130b6e 0xb2c05b8aeb1ba6))) (q (q (w 0xb3c020403f8002 0x4bc2db88bd1102 0x195432d884b0002 0x1de16580b70026) (w 0x19200fc115003d 0x239c032c3b101de 0xfc00f887b10fe 0x4c32a865b1096)) (q (w 0x7e03b80b70596 0x60c0ba804110fd 0x2dc2db884b003e 0xb2c009865b0caa) (w 0x221c02f8b52803f 0xfc00f8aff1162 0x193c05b85b70002 0x7e16580130cb6)))) (q (q (q (w 0xa1a01fc0150025 0xba433885f30022 0x42c087804181fe 0x255c27c8355033a) (w 0x146c39481570286 0x17e18f8001117a 0x1bac10b891b1691 0xaa40e782b9042a)) (q (w 0x42c17482ed052e 0xa9a03bc51b0b7e 0x1f841c48c47043e 0x1d6451f871911fa) (w 0xc7c254829b0ec2 0x55c1ac83b10bfe 0xac0e240bb8a36 0x126c1808215034a))) (q (q (w 0x17e415481cf050e 0x42c17482ed0be6 0xd5403b80d10176 0x3bc0ab84e909f2) (w 0xc7c2db851b0e52 0xfc02f83b10bfe 0x2dc009865b003e 0x4c32d88450596)) (q (w 0x4bc00183d1099a 0x12015c0130cb6 0x16000889f0986 0x1f841c48e0304c9) (w 0x12a43b08a3f0e32 0x38406a8aa11276 0x13e40a185ff0256 0x55c1ac831f0e52))))) (q (q (q (q (w 0x44c020405f8a36 0x16dc02f810b021e 0x196c00f802b000a 0x55c1aa80130caa) (w 0xb2c05b803f0a36 0xaac008800e8083 0x81407f82e90ce2 0x17c085810f0226)) (q (w 0x55c1aa8041099a 0x4bc2db80030a36 0xac002803f0596 0x4c32a865b003e) (w 0xedc4ef4011816e 0x13c400b85210b36 0x130c454802d08e2 0xac0028011113a))) (q (q (w 0x4c32d8655016e 0x4bc054803f0596 0x2134009865b016e 0x2d4a002c0130c9e) (w 0x197444840118c9e 0x26200bc0010026 0x7e06e831d018e 0xc42015c6550025)) (q (w 0x43c1fc86710ebe 0x13b4017819d18fe 0x231c059831f09f2 0x60c28d89570056) (w 0xb2c0008631000a 0x196c45e4017802e 0x4940098001002e 0x7c09b40178002)))) (q (q (q (w 0x1b7200fc18300ca 0x1c5c3148311080a 0x4fc35486ab0e66 0xec42b7806f131e) (w 0x2402016c5210a3e 0xc746f8802f04f2 0x1c4201fc06f01ba 0x44c1a3803f02fa)) (q (w 0x14840168235021e 0xb618f801f0a3e 0x23ac003810f007d 0xec4037802d12ae) (w 0xf2c5f34007803e 0x30c3e789e10c52 0xec42b7851f0a42 0xbbc1ac8ad8805b))) (q (q (w 0x311c353823311c2 0x1c6436c88fd0fc2 0x12a43b08759147e 0xc7c1d8856f11ea) (w 0x17ac4d7403f8bfe 0xc7c62a88d10186 0xbbc11987528083 0x1b6437a80c10fc2)) (q (w 0x1d843ac8a3f0e32 0x253c61b4065863e 0x1042f5859b0572 0x44c098806511a2) (w 0xc7c00f856f00de 0x5fc016803f02ea 0x212c18f800702ea 0x121c00985b70056))))))))) (q (q (q (q (q (q (q (q (w 0x5c05b801f00de 0x2d2003c2cb000a 0x4c2db8007148e 0x65c2cd8982803f) (w 0x19c43718aa107f2 0xd7c1ac84f918fe 0x50c017810f0226 0xc7c02f81570e52)) (q (w 0x146c0c188a3005b 0x146c0c1802c805f 0xac261802e805b 0x5c00280130b6e) (w 0x5e00f82cb000e 0x5c261865b1139 0x1332003c013000e 0xc003812f07a2))) (q (q (w 0x19bc3a340178a4a 0x102423183170652 0x6042ce859b1a8e 0x52c2ff8a6b10ca) (w 0x11c4072821309ea 0xc448888b15d6 0x146c00386310002 0x16dc00b8a470596)) (q (w 0xb46b8401f8026 0x1c00088ab002e 0x4c2db818302ce 0xb2c00f80050a36) (w 0x140628012800b 0x50a002c64f109a 0x1400940078a2a 0x5e4208231000b)))) (q (q (q (w 0x4a00fc0051005 0x1c408c402b8c9e 0x401888c90762 0x2bac27a80130b6e) (w 0xc00288430172 0xb6009864f002e 0x23241d8856f010d 0x4c2db80010062)) (q (w 0x210c05c8aeb09ea 0xb40158003000a 0x332456c402d802e 0x1f8420c8d0f0c36) (w 0x1d6451f88fd1aa6 0x193c01883db0bfe 0x13d423880130b6e 0xc002884315d6))) (q (q (w 0x210c17a83b1002e 0x238a017c003000a 0x1d6428d81010236 0x432782831192) (w 0x3ac06c802d0026 0x210c57584f50232 0x5c0178003000a 0xec4080884c805b)) (q (w 0x210c00b802f005a 0x1413e802b0006 0xac0008d7c8057 0x1d6401e402d803e) (w 0x229414182770a36 0x17b4016802b08e2 0x13d408c80eb01b2 0xc002884315d6))))) (q (q (q (q (w 0x193c00f84cb002e 0x132442280b70026 0x147431a4003803e 0x112451240058b2e) (w 0x19fa009c5cb0b9a 0xaac72740179a32 0x13e4608401f824e 0x7c41cf800e8057)) (q (w 0x41c0ff81c50092 0x802016c38104b2 0xc13d81d100ea 0x7840d58206805f) (w 0x7540f840318006 0x6441a683d707e2 0x80a01ec0030702 0xfc201fc1b700b2))) (q (q (w 0xf5c1cd81b904aa 0xc1c08191069a 0x27ac32c88888083 0x444f889d10f2) (w 0x23ac3ba80168093 0x220c6df811511e2 0x5dc06981d90762 0x2fd418340178a36)) (q (w 0x14cc3c087750d5a 0x2204462811508b2 0x146c1588177002e 0xd0c49240178c62) (w 0x22fc45e887f0ad6 0x130c0208049002e 0x426286550fda 0x195c25c88430462)))) (q (q (q (w 0x21e2020c0031096 0x12644f889d13d6 0xa4202fc2c51091 0x8e44c2870f0eea) (w 0x19dc158815f1142 0x19643f684c31252 0x18c4000848711ce 0x494001805f0a36)) (q (w 0x17e32b83f50002 0x195402f82bb1089 0x12e442182310082 0x212c39e884b0cae) (w 0x75c136839a8083 0x72c2a3405f8006 0x1c62c882f080cb 0x5b2016c0030059))) (q (q (w 0x375a03ac13501ee 0xfcc3e683831ad2 0x1ab448d87170f02 0x17fc01c86a30d56) (w 0x1d6001807480ef 0x211a043cb551381 0x102456e40999346 0x80c4288bac8167)) (q (w 0x2f0a05ac1d503fe 0xa941d0801f0526 0xc0c8882b104a 0x20540388816803f) (w 0x21cc2a340b79012 0x185416481cd0746 0x79205dc0030082 0x3063b989cd04be)))))) (q (q (q (q (q (w 0x61c308824f02d1 0x1f9401781b28187 0x6140a68d731002 0x121c1ae8c1b0a36) (w 0xc340838075001e 0x440a83810546 0x211426284c3101a 0x2002062c0030982)) (q (w 0x2ec22c80cf0182 0x31440d864f102e 0x1854404880d108a 0x13145a380010082) (w 0x13041c082a30986 0x2ea060c00306ee 0x3c406781b3005e 0x1d400784c50192))) (q (q (w 0xbe00181070702 0x74c02489d9010d 0x5a2024c11506ba 0xc0d981a904f6) (w 0x98457389cc810f 0x20d43b981e504be 0x193c00888c3010e 0xa8c00080410c2a)) (q (w 0x1d400783770982 0x4600181070702 0x1aac0f287171515 0x344067813b0ee6) (w 0x45402480110176 0x2d1c00080410c2a 0xbc060830d0986 0xddc1c082a30982)))) (q (q (q (w 0x21c411402f8006 0x306c28d888301b6 0x14f403440498762 0x15ac22c882304fe) (w 0x2ec44180cf0932 0x21fc1d880490022 0x304017888110f2 0xa8c08384c1001e)) (q (w 0x1041c084c300ea 0x460018001168e 0x3ae4017c3b10135 0x131449588150ade) (w 0x440008b47090e 0x130c4d1883e8093 0x2d1c008804900d3 0x4641d8001108e))) (q (q (w 0x33401181991c49 0x167436e83f918fe 0xe4077815d11d6 0x1bc0c1851b1bd2) (w 0x8e2ff856f0762 0x1a1c4c78c7f0055 0xe3422c81f313ca 0x15b4139806f0762)) (q (w 0x841f1402b8306 0x1cb4367806703ea 0xe6008801a8043 0x21c0398a491049) (w 0x225c00782a30a36 0x193c03a81071122 0x40208381005a 0x2d1c01c81150022))))) (q (q (q (q (w 0x264025402d8006 0x42db84c3005a 0xb65a380390022 0x209c039851b1491) (w 0x222432981db114a 0xe408a80110082 0xc2618381168e 0x12e07488928093)) (q (w 0x1164286803f022d 0xec400b804b0ad6 0x45400880010092 0x3442618b470072) (w 0xb415180bb019e 0x227a01fc0030702 0x33c01f80a1002e 0xe0426182a30176))) (q (q (w 0x2d1c01c80110002 0xe200bc003005a 0x5e00b8b4700d2 0x2a016cbbb1905) (w 0x30c447400b802e 0xa8c08384c1001e 0x5e001838100ea 0x5c5a380690035)) (q (w 0x442380110016 0x8c426400b9076 0xf41188843009a 0x104005864f0972) (w 0x197441e8001108e 0x9c40ca81f88023 0xe3406881b5002f 0x12e445a88b704e6)))) (q (q (q (w 0x40af8377004a 0x44261805100de 0xc0058d6d007a 0x42c0bb802c8073) (w 0x223460281e7003e 0x14401c84b9116e 0x4401e80411ada 0x5a00fc0030016)) (q (w 0x20740018225019e 0x21241398459139a 0x94026823100de 0xf40af804106ee) (w 0x2c00884c30002 0xfac40e40178006 0x7d442486d712a2 0xb9c0da81b7032a))) (q (q (w 0x20f4602826d0736 0x5c026823100de 0x130c0af801f093a 0x131400080410022) (w 0xc005803d0322 0x1fc1e3400b806a 0x2c4204011801e 0x7e2b68070802f)) (q (w 0xb657584f50515 0x5bc24580e7120d 0xd657584f508e2 0x714116822f00c9) (w 0x34da01cc0030702 0x349c28c851500c2 0x11c45028257005e 0x11642b88aeb09ea))))))) (q (q (q (q (q (q (w 0x14d428b80b2807b 0xfe201fc42d0a62 0xf9a020cba91b5e 0x1ec0d181c50072) (w 0xe0402b827502d6 0x72c69840498006 0xfc30d404b831a 0x7743c087d50fc6)) (q (w 0x60c2ff85110646 0x12e001804a807f 0x2f546488cb503bd 0x1ab447e879f0836) (w 0x1e043bb8bdd0e32 0xdc42a3404d8306 0x27c49340518a92 0x22b425f8b0880c3))) (q (q (w 0x212c0058655102e 0x19e2ee81c480cb 0x213405c802d02e5 0x210c74480170c9e) (w 0xec4080402d897e 0x104c4408879110e 0x210c3278017005a 0x200c7448001097e)) (q (w 0x6a4200402d9092 0x10340c640698006 0x213427a803e80e3 0x1444186804a807f) (w 0xe04327884d0bfe 0xc00b84f50306 0x1cc327803e80e7 0xb400a8af5002e)))) (q (q (q (w 0x96c7128076802b 0x8c5cd8d13177e 0x15bc0a880d701c6 0x5441d40238306) (w 0x25446a48040802b 0x60c38987170cda 0x5600a8848805b 0xfe00183810095)) (q (w 0x106001800b00e1 0xe5427b80d11325 0x151c2a68801039a 0x1164020862d035a) (w 0x212c1c084bf101a 0x12e0018aeb1086 0x211c1ae81bf0695 0x57c13983870e1e))) (q (q (w 0x41ae84bd0096 0x2bac42180150b6e 0x192c40d404b802e 0x2bac421804b097e) (w 0xb22025c0171096 0xe0403d83ef0412 0x251c01a40718006 0x27341c4844f0e22)) (q (w 0xd4a01ac325000e 0x68c2a383ef045e 0x5b40c681cd0592 0x2aa039c0030702) (w 0x3440a383fd153e 0xa5425381a302da 0x93402780fb042a 0x1e40e280390406))))) (q (q (q (q (w 0x407980110012 0x13d400a83770b6e 0x732004c0030702 0x1ddc02883fd01a2) (w 0x2440684590a6a 0x541c08041061a 0x211a004c00309ea 0xf6421883f007a)) (q (w 0x11d401d873b0e81 0xb3402284370542 0x10445ea861906b6 0x251c47e8ad1070e) (w 0x1ddc3bc87190db2 0x116429a8afd0f02 0xc27a8ad704e6 0x42db815f107e))) (q (q (w 0x540258e890012 0x132c0544009802e 0x10201dc0090a4a 0x1072020c0030702) (w 0x714101824d01f6 0xe04079801100f2 0xf2008c0030002 0x40088273097e)) (q (w 0xec004801506ee 0x149400480a9002e 0x33c41ec40098036 0xc29a87810db2) (w 0x26004883a8023 0x9cc00f85e512d5 0x2f4416b401b837e 0x246c33689511746)))) (q (q (q (w 0x1c3c389871711ee 0x60c1ae8df7173e 0x10c4421401f84e6 0x2c1b586608077) (w 0x85201ec3770a4a 0x71401c8203049a 0xc1c0806900e2 0x5ac18683fc808b)) (q (w 0x2040a081350d4a 0x3445c683c700b2 0x192c425804500e6 0xe0400b803b007a) (w 0x4bc2db80010016 0x2425e818306ee 0x210a01dc003002a 0xec00b8b09051e))) (q (q (w 0xcea01dc009097a 0x13420b8e0f0eaa 0xb0428c882f008a 0x4546478db7015a) (w 0x22d45b28b09048a 0x12f401d88ab0586 0x60c000800b07a2 0xb4413403b8012)) (q (w 0x246c1ca8bd10672 0x18b40d6870f0a9a 0x18c41ae86610706 0x60c1bb85b70a4a) (w 0x212a016c003061a 0xf60018041035a 0x5401e81ef107d 0xf600b803b0012)))))) (q (q (q (q (q (w 0x1b943c0823d0219 0x20d422c84210372 0x2294330841f1daa 0xddc09785b70a4a) (w 0x228a025c0030306 0x5b43d880d102aa 0x1c5c38c81a312a2 0x97c116838906a6)) (q (w 0x192c1ab877303ca 0x5c016803d0096 0x41c08041061a 0xec00a818306ee) (w 0xf6001800b0012 0x22bc08889cd17d9 0x1bc3258687183a 0x22644588459071a))) (q (q (w 0x9cc2db800102be 0xc0c1801b037e 0x1cdc3c0840e8037 0x60c16c806f1562) (w 0x57c00d883f04e6 0x542db8001007a 0x6e00580090076 0x104325802d1191)) (q (w 0x227c0f788c70702 0xc000800b1156 0xb400f80ca805b 0x22ac44f81ef118e) (w 0x4005803b0036 0x6e41d80150012 0x23f41c38bd506cd 0x1e043bb85950e32)))) (q (q (q (w 0x15b41398e0f18c2 0x7e0c184f515ae 0x153453a83951961 0x1fd422f83be805b) (w 0x124042830d1056 0xa42ff888d007e 0x12f458484f50702 0x251c0bd403b8006)) (q (w 0x20d404280b10ffe 0xf1a01ec8971176 0x37c5c6813900b2 0x20940398cff022a) (w 0xf4329888d0cee 0x4bc000800b008a 0x2c2427a86150702 0x2400d8017097a))) (q (q (w 0x20ba01ec003002a 0x2d941868057163e 0x17fc01d803f1122 0x12f458484f5007a) (w 0x6c00b80010016 0xee0018009002a 0xc02b81ad0cc1 0x13dc316802c807b)) (q (w 0x19dc41286611112 0x14942db8631007a 0x5dc2b58094805b 0x16440f588a301be) (w 0x11d40a9403f8006 0x1b6c19d81610d66 0x4cc506882705a6 0x1f5435c812f14ea))))) (q (q (q (q (w 0x1f4c4a887cf12b2 0x3142024c5ff0c3e 0x5dc29588270ad6 0x1428b8db50092) (w 0x1f2448d8e13189a 0x8f401f85ff0c3e 0xb432c861106ae 0x14943188591007a)) (q (w 0x10418680170b6e 0x16001800b0702 0x20f2016c459074d 0xf6001804100ae) (w 0x222453a80df00a9 0xfe27a8677104a 0x20d411e81770059 0xfc3298611114a))) (q (q (w 0x1449b84f5007a 0xc020830d002e 0x20bc2ff83be800b 0x196402b8459118e) (w 0x140508891113e 0x401d8041061a 0xc00480150036 0xee16280a6800b)) (q (w 0x34437f828102f1 0x1af40768bc10ff2 0x22d427a811500c2 0x224402b84bd1612) (w 0xc00b80010076 0x3144546833e8077 0x145c6da80a50c36 0xd841b1806d0a3a)))) (q (q (q (w 0x20ac1c880df02ee 0x6fc2b682c50b22 0x22d201ec5ff09ea 0xf404889e90206) (w 0x401d84bd1612 0xee5a28017025e 0x33e44bc86070721 0x398201ec4eb09e6)) (q (w 0x1b8c3588333029e 0x35c6898aa90e12 0x251c28b8e4301c6 0x9ac01e808b0476) (w 0x10c10683af076a 0x222422c806f0ab6 0x9440018591037e 0xec000815f02b2))) (q (q (w 0x385201ec0170b6e 0x16c1e0891f0a2e 0x17fc2c884590492 0xfe2ff8391107e) (w 0x6fc2c8803d09ea 0x401d815f002e 0xf600088470b6e 0x37c024c4f70925)) (q (w 0x12e33b88251112 0xed44a38ed11c85 0x20fc2ad808b075e 0xf42c88e39025e) (w 0x16dc000803b02be 0x38e401f81bf002e 0x40af81bf0b22 0x5c01d803d0b6e)))))))) (q (q (q (q (q (q (w 0x2444f48048807f 0xf401f889f105e 0xec00b812f0002 0x1d543608ada807b) (w 0x70409e80bd064e 0xc03781bf023e 0xed410c86c4807f 0x29d468f80110eee)) (q (w 0xb72008c06f08b2 0x23dc3da82fb06ca 0x4c436786d916c6 0x1b140088aa90d2a) (w 0xfc68980e301ae 0x6fc2ad83af076a 0xc22c806f0086 0x12627a89368087))) (q (q (w 0x136425864d1099 0xa5c0988d3f0d29 0x344c0bc80110d8a 0x1bc0df80d101c6) (w 0x164c01f40118006 0x4401fc4590086 0xdc0248149009a 0x5c41e805704ea)) (q (w 0x16dc000803b02be 0xd5a008c003007a 0xfa021c41f0c9a 0x10c41f804d058e) (w 0x5c00580110096 0x16dc000803b02be 0x40028847007a 0x20ec00d8009002a)))) (q (q (q (w 0x260018178800b 0x472008c0030321 0xc0d840158006 0xee00181b28037) (w 0x6e201ec0030289 0xc0e4403f8006 0x12600181e88087 0x82a025c00300a5)) (q (w 0xc108404d8006 0x1460018226809f 0x94a029c003048d 0xc13640558006) (w 0x16e001827080b3 0x882030c0031c69 0xc07a40698006 0x15e001805680db))) (q (q (w 0xe02038c0030411 0xc0f340738006 0x1de001839a80eb 0x92023c003008d) (w 0xc0de40258006 0x1ee00180f280f3 0xf5a03fc0030699 0xc10340818006)) (q (w 0x21e00181ae810b 0x62a045c0030251 0xc13a40918006 0x25600288448007) (w 0x196c04a409b8976 0x2860008890813f 0x25a04fc09f1091 0x133204bc1710d4e))))) (q (q (q (q (w 0x304c71540a58016 0x252053c3910bca 0x97c14f401d803a 0x20fc26380948153) (w 0xd7405480a68157 0x202c2c880a78f4a 0x29a041c083102a 0xf0c0f685910ad6)) (q (w 0xab415b888a814f 0x2b615b88468153 0x18c1b087c91679 0x83c3b6823d0a3e) (w 0x6c2c881d90762 0x48c05680a113ba 0x29c08a80a908e2 0x197c42585ff0106))) (q (q (w 0x10418684c90cae 0x1400580730002 0x26c04a809f0b6e 0x2da002c0ab07a2) (w 0x42b885b70992 0x142ff80950156 0x34ea00dc01d013e 0x1e24031802106c2)) (q (w 0x6fc1d8802f1ade 0x210c2b8801b05ea 0x17fc04d80ab000a 0x210c04c809f003a) (w 0x2ac04d80050002 0x40cd80948003 0x5c46b340019076 0x1f6c19183130376)))) (q (q (q (w 0x17fc4858c5306e6 0x187404b8bfa800b 0xd7c1ac8db50032 0x7643ca851f000a) (w 0x1bc139856d0bfe 0x203c05a8068800b 0x20403f80730016 0x11c00040198002)) (q (w 0x1ec007401b80ca 0x76000807300a2 0x86000808b1006 0x193c513821b0999) (w 0x7440b80530cb6 0x844218471016a 0x1fc039800b0032 0x6c000808101a2))) (q (q (w 0x9c03380868033 0x5409381090066 0x193c0d3821505fa 0xfc40e7803b097a) (w 0x1cc03080110016 0x64097808100fe 0x2912010c8490002 0x25645e68c9f011e)) (q (w 0x145c0b187cf0816 0x282c4158a5d0856 0xc3408184f5141a 0x9404080d100fe) (w 0x8400b80190002 0x22ca017c01b0bfe 0x204068802f07da 0xec09780a507a2)))))) (q (q (q (w 0x5c01083f1039e 0x44039801b0032 0x2b72017c00100fe 0x102c31180418452) (w 0x265428c8e0f0fa6 0x1c0c781630eee 0x107c41a83fd02de 0xec01788c31176)) (q (w 0x2c32783f1039e 0x1fc18680730022 0x4012808101a2 0x6400b80210036) (w 0x58c2048040805f 0x383c3e988310c46 0x1ddc4ca80450a32 0x5bc00380a5031e))) (q (w 0x22fc45b822b07fa 0x1fc186800b005e 0x4012808101a2 0x5c00c812f0c2a) (w 0x3c0210036 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,182),(1,12953297030),(2,21104030014091577869618264247137280025),(3,123152819036200),(4,12617924756),(5,213),(6,118209782112297),(8,1499315),(9,7464322918785186486599476400980072),(10,12752183446),(11,84),(13,8322416705),(14,10268753960),(15,171523084407754455076373902844592726024217),(16,118205016711208),(17,1416267478405933105988255468978705502560264198),(18,12281454625),(20,314474553079777631738218061849),(21,2535581006038756214215838632583193),(22,2535581006038756236733836433932320),(24,139102650900663),(26,20771479586611188047091070312399503389),(28,11610947624),(30,12617965701),(31,16980091054),(33,11946590341),(35,100613635973145),(36,12617965716),(37,12752183431),(38,12282339485),(39,11946664069),(40,12282175621),(41,684629065969401880),(42,8265010621120264978460),(43,12953559197),(44,12953575607),(45,105565398417556),(47,1139528366422417560),(48,1892535),(54,10537312403),(56,10537312390),(57,1351720),(58,12953510038),(59,963874786144092309),(60,140200014872726),(62,7822122132365992763416),(63,12617965608),(64,12282134568),(66,118210453495940),(69,118209782013992),(72,106115557154856),(73,628943061013479923074260508697),(78,4685864854623413837849),(81,1761304),(82,123159665246360),(90,851280945893924904),(95,1581182),(129,4685909891720541372436),(144,38388006850642804872552468),(145,4685864854623078293529),(150,963853893275656326),(168,172880724449110320697915593921335784579092),(170,15938549880221713530900),(177,37782068079683264107937804),(231,100617059360808),(241,1035923583015108649),(311,116558702551133),(324,1253440),(365,14020088513048594620445),(439,140200551833772),(442,129755862302857),(454,279805582297348167637781389332),(469,1581209),(481,14362132566),(484,314474553079777618542937489446),(486,1035942826683719814),(504,6973693516461695598632),(510,15385147560759206051860),(728,131957436235919),(854,3547417),(961,1148518522240204950),(1004,1837530776884428881),(1064,12819341489),(1086,279796513545776008663348224020),(1150,3416445),(1187,3416405),(1198,1873550777474744352),(1222,1535780805421957152),(1232,314474553079777614144353992736),(1235,100615582834820),(1285,37783433305411993916112928),(1299,38388006841633956350369812),(1315,1581168),(1334,1974398),(1338,12987016787981905764384),(1370,12544348966810663755796),(1384,11806425149670160670752),(1397,8322211925),(1399,1017930077441392789),(1401,118209782145156),(1412,14362312789),(1454,100617259638807),(1465,15348186522466875359270),(1476,314470925933311840535187865622),(1529,309514329408786528776199782420),(1541,15348159500319019548710),(1550,257506036793998641153001570312),(1607,4612122917624860639254),(1623,26297162157915840696205332),(1749,11843273613917410631702),(1790,126457260597391),(1883,1842018978516606982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613987 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x44027806d001d 0x20c200cc0010102 0x23340388471144e 0x196c32880b5116e) (w 0x6c00b8021000e 0x204068807f00e6 0x24441e40078002 0x1c000807f0037)) (q (w 0x73c01f884a800f 0x1fc008807307e2 0x11644ae40218002 0x204c03e880d07fa) (w 0x1ddc53a883e805f 0xb6a01dc4f507fa 0x251c47e8ab50bc6 0x37f41e680ae8083))) (q (q (w 0xe425b80270112 0x5403c88510c86 0x22c00e807f00c2 0x20425e8aef0bea) (w 0x116039800b0002 0x16c43fb85750025 0x1924035854d0b1e 0x12c409f8033004e)) (q (w 0x1140858af305ca 0x23435680410f56 0x14040b1856b02aa 0xec41688bd113a) (w 0x19840c98021005e 0x2bbc0e785ef007e 0x2c00b84bd07e2 0xc3403980610022)))) (q (q (q (w 0x16dc04080d100fe 0x740128377000e 0x12ec000808b0032 0xe411b83748027) (w 0x86000807f00e6 0x86010836f00ed 0x9e00b80131611 0x20433080210149)) (q (w 0x4c1bb80070b6e 0x2d400e80270c2a 0x86000807f00e6 0x210c02981211035) (w 0x5c009808101a2 0x1fc05a801d004e 0x4010865100e6 0x1042b58b72803b))) (q (q (w 0x22ec415889b0b22 0x561aa8014805f 0xec45c483c90216 0xce238809d104e) (w 0x1042b583b11815 0xbc0198835114a 0xf0c049882e805f 0x2bbc29e801d005e)) (q (w 0x6dc01084c70ca2 0x9c05a83f10032 0x440058013002e 0x34403f807300c2) (w 0x6c00380010102 0x16a003c00100fe 0x4008804315e6 0xdc021800e8027))))) (q (q (q (q (w 0x21340a8802301a2 0x20fc27a864f0ade 0x11c4228849108e 0x9403080110146) (w 0x3425e801705a2 0x3625d80070002 0x2114423838d107d 0x12f400380610146)) (q (w 0x4006801301a2 0x2b42006c4bb06ee 0x16c186810b1b56 0xddc00380110012) (w 0x22007c001004a 0x210a004c0d1061a 0x24505400d801a 0x4428d810309ea))) (q (q (w 0x2657585ff0002 0x4012865b108a 0x29b4424800d002e 0x544d040139092) (w 0x200c4238051134e 0x5c575827300c2 0x4012800d0026 0x1441f4015800e)) (q (w 0x1844228847098e 0x40128aeb0012 0x3400b8015000e 0x263424640058026) (w 0x16c27a845901a2 0x13244d38845107e 0xddc40180510996 0x4c2388001004a)))) (q (q (q (w 0x2600b800d15d6 0x1f6460e805d1d6d 0xb9c6478bf3036e 0x1343c1836f0216) (w 0x7c0158035103a 0x9cc012801105a2 0x5c0048aeb08e2 0x4c2b68005109a)) (q (w 0x40308847000e 0x2d7443e4005801a 0xec400780d1195e 0x1442284c7107e) (w 0x940308011108e 0x11c4000801304e6 0x3400b8009000e 0x264018289000b))) (q (q (w 0x291c002c0051079 0x210c018884a801b 0xb2007c001000a 0x5dc41f803d061a) (w 0x207413784bd010a 0x3c4218847108a 0x2c00680030012 0x4417381e3047a)) (q (w 0x164025800700c2 0x1432f8001000a 0x154014882e8007 0x5c00680090246) (w 0x17c425806105a2 0x4b40248057061a 0x12c001849d0756 0x14000807500b2)))))) (w 0x12000c0050cbe 0x1017e 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h79 h92 h114 h116 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u124 := (R (R (R Z3978 u15 15) u60 60) u79 79)
  have u122 := (R u124 (R u121 (R u114 Z2974 114) 121) 124)
  have u128 := (R u124 (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) 124)
  have u108 := (R u124 (R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123) 124)
  have good : Claims4 f s2613987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3918,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1038 u116 116),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3111 57)⟩,⟨⟨Z183,Z4058,Z183,Z183⟩,Z1216,(R u121 Z2106 121),Z3339⟩,⟨Z501,(R u85 Z1481 85),Z2348,Z3579⟩,⟨Z795,(R (R Z1628 u28 28) u64 64),(R u114 Z2790 114),Z3764⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3944,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1081 21),(R u101 Z1939 101),(R Z3183 u58 58)⟩,⟨⟨Z333,Z4110,Z333,Z333⟩,(R u57 Z1251 57),Z2188,Z3428⟩,⟨Z541,Z1514,Z2399,Z3635⟩,⟨(R (R Z908 u17 17) u50 50),(R u114 Z1754 114),(R Z2829 u53 53),Z3820⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3970 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R u128 Z3246 128)⟩,⟨⟨(R u65 Z434 65),Z4139,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1319,(R u124 (R u108 Z2261 108) 124),Z3488⟩,⟨(R (R Z591 u28 28) u44 44),Z1538,(R u121 (R u114 Z2516 114) 121),Z3668⟩,⟨Z946,Z1799,Z2866,Z3854⟩⟩,⟨⟨⟨Z151,Z4032,Z151,Z151⟩,Z1187,Z2033,(R u128 Z3314 128)⟩,⟨Z473,Z1378,(R u101 Z2313 101),Z3522⟩,⟨Z694,Z1566,Z2639,Z3724⟩,⟨(R Z983 u81 81),(R Z1840 u44 44),(R u57 Z2923 57),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3924,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1044 21),(R u37 Z1908 37),(R u121 Z3137 121)⟩,⟨⟨Z189,Z4067,Z189,Z189⟩,Z1222,Z2135,Z3352⟩,⟨Z507,(R u85 Z1493 85),Z2365,Z3603⟩,⟨(R Z799 u15 15),(R (R Z1632 u28 28) u64 64),(R u114 Z2797 114),Z3784⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3950,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1086 21),(R u37 Z1959 37),Z3193⟩,⟨⟨Z400,Z4115,Z400,Z400⟩,(R u121 Z1274 121),(R (R Z2195 u44 44) u59 59),Z3436⟩,⟨Z558,Z1518,Z2439,Z3649⟩,⟨Z923,(R Z1760 u97 97),Z2839,Z3826⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3977 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1143 21),Z2011,(R Z3263 u123 123)⟩,⟨⟨(R u65 Z447 65),Z4153,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1337 u92 92) u122 122),(R u124 (R u108 Z2268 108) 124),Z3501⟩,⟨(R u108 Z606 108),Z1544,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3691⟩,⟨(R Z957 u17 17),Z1811,Z2875,Z3873⟩⟩,⟨⟨⟨Z158,Z4038,Z158,Z158⟩,Z1193,Z2055,Z3320⟩,⟨Z478,(R (R Z1390 u92 92) u123 123),Z2329,Z3546⟩,⟨Z719,Z1580,(R (R Z2645 u116 116) u123 123),Z3742⟩,⟨Z990,(R u108 Z1846 108),(R u57 Z2927 57),(R (R Z3897 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3930,Z35,Z35⟩,(R u85 Z1062 85),(R u37 Z1912 37),(R u121 Z3150 121)⟩,⟨⟨Z262,Z4072,Z262,Z262⟩,Z1229,(R (R Z2143 u44 44) u58 58),Z3384⟩,⟨Z520,Z1503,Z2379,Z3615⟩,⟨Z817,(R u128 Z1648 128),Z2811,Z3791⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3957,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1107 85),(R u37 Z1970 37),Z3211⟩,⟨⟨Z404,Z4123,Z404,Z404⟩,Z1288,(R u108 Z2203 108),Z3445⟩,⟨Z566,Z1525,(R (R Z2458 u44 44) u64 64),Z3654⟩,⟨(R u114 Z928 114),Z1773,(R Z2855 u117 117),Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4018,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1158 85),Z2022,(R u128 (R u124 Z3296 124) 128)⟩,⟨Z459,Z1341,(R u37 Z2278 37),Z3509⟩,⟨(R (R Z642 u5 5) u15 15),Z1548,Z2604,Z3712⟩,⟨Z968,Z1818,(R Z2884 u64 64),Z3877⟩⟩,⟨⟨⟨Z162,Z4046,Z162,Z162⟩,Z1199,(R u57 Z2067 57),Z3325⟩,⟨Z486,Z1447,Z2335,Z3568⟩,⟨Z777,(R Z1602 u79 79),Z2666,Z3752⟩,⟨(R Z1010 u28 28),(R Z1867 u116 116),(R u121 Z2940 121),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3938,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1077 21),(R u101 Z1934 101),Z3167⟩,⟨⟨Z287,Z4103,Z287,Z287⟩,(R u57 Z1239 57),(R u108 Z2158 108),Z3417⟩,⟨Z532,Z1510,Z2387,Z3619⟩,⟨Z895,Z1727,Z2815,Z3813⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3964 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1112 85),Z1983,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4131,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1311 u28 28) u58 58),(R u124 (R u108 Z2252 108) 124),Z3458⟩,⟨(R Z587 u44 44),Z1532,(R u128 (R u108 Z2473 108) 128),Z3661⟩,⟨Z941,Z1785,Z2860,Z3835⟩⟩,⟨⟨⟨Z141,Z4024,Z141,Z141⟩,(R u85 Z1168 85),Z2028,(R u128 (R u124 Z3303 124) 128)⟩,⟨Z469,(R (R Z1364 u28 28) u59 59),(R u37 Z2294 37),Z3515⟩,⟨Z671,Z1557,(R Z2618 u59 59),Z3718⟩,⟨Z972,Z1830,(R u128 Z2894 128),Z3881⟩⟩,⟨⟨⟨Z175,Z4053,Z175,Z175⟩,Z1205,(R u57 Z2080 57),Z3331⟩,⟨Z496,(R u21 Z1467 21),Z2343,Z3574⟩,⟨Z791,Z1608,Z2768,Z3760⟩,⟨(R Z1015 u28 28),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2944 121),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3919 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1039 u92 92) u116 116),Z1905,(R u57 Z3112 57)⟩,⟨⟨Z184,Z4061,Z184,Z184⟩,Z1219,(R u121 Z2109 121),Z3341⟩,⟨Z502,(R u85 Z1482 85),Z2351,Z3591⟩,⟨Z796,(R (R Z1629 u28 28) u64 64),(R u114 Z2791 114),Z3769⟩⟩,⟨⟨⟨Z61,Z3945,Z61,Z61⟩,(R u21 Z1082 21),(R u101 Z1941 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4112,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u121 Z1265 121),(R (R Z2191 u44 44) u59 59),Z3432⟩,⟨Z546,Z1515,(R Z2406 u15 15),Z3639⟩,⟨Z920,(R u114 Z1755 114),(R Z2832 u53 53),Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3971 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1133 21),(R u101 Z1997 101),(R u128 Z3247 128)⟩,⟨⟨(R u65 Z440 65),Z4140,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1322,(R u124 (R u108 Z2263 108) 124),Z3491⟩,⟨(R u108 Z595 108),Z1539,(R u114 Z2586 114),Z3670⟩,⟨Z953,Z1801,Z2869,Z3861⟩⟩,⟨⟨⟨Z155,Z4033,Z155,Z155⟩,Z1189,Z2034,Z3317⟩,⟨Z474,Z1381,(R u101 Z2320 101),Z3524⟩,⟨Z697,Z1571,(R (R Z2641 u116 116) u123 123),Z3735⟩,⟨(R Z985 u81 81),(R Z1842 u44 44),(R u57 Z2924 57),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3925,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1050 21),(R u37 Z1909 37),(R u121 Z3138 121)⟩,⟨⟨Z191,Z4068,Z191,Z191⟩,Z1225,(R (R Z2138 u44 44) u58 58),Z3357⟩,⟨Z512,Z1496,Z2374,Z3610⟩,⟨(R Z801 u15 15),(R u128 Z1641 128),(R u114 Z2798 114),Z3786⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3951,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1103 85),(R u37 Z1960 37),(R u128 Z3198 128)⟩,⟨⟨Z401,Z4117,Z401,Z401⟩,(R u121 Z1277 121),(R u108 Z2198 108),Z3437⟩,⟨(R Z559 u79 79),Z1519,Z2444,Z3651⟩,⟨(R u114 Z924 114),Z1765,Z2849,Z3827⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3979 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1144 21),Z2016,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R u65 Z449 65),Z4163,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1338 u92 92) u122 122),(R u124 (R u108 Z2269 108) 124),Z3505⟩,⟨(R Z612 u92 92),Z1545,(R (R u114 Z2592 114) u122 122),Z3707⟩,⟨(R Z959 u17 17),(R Z1813 u97 97),(R Z2880 u64 64),Z3874⟩⟩,⟨⟨⟨Z159,Z4039,Z159,Z159⟩,Z1195,Z2057,Z3321⟩,⟨Z479,(R (R Z1391 u92 92) u123 123),Z2330,Z3563⟩,⟨Z720,Z1584,Z2653,Z3745⟩,⟨Z992,Z1848,(R u57 Z2928 57),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3931,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1066 85),(R u37 Z1913 37),(R Z3155 u117 117)⟩,⟨⟨(R Z270 u5 5),Z4075,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1230,(R u108 Z2145 108),Z3401⟩,⟨Z521,Z1504,Z2382,Z3616⟩,⟨(R Z826 u79 79),(R Z1653 u92 92),Z2812,Z3792⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3959,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1108 85),(R u37 Z1971 37),Z3231⟩,⟨⟨Z405,Z4124,Z405,Z405⟩,Z1294,(R u108 Z2205 108),Z3446⟩,⟨Z567,Z1526,(R (R Z2460 u44 44) u64 64),Z3656⟩,⟨(R u114 Z929 114),Z1774,(R Z2856 u117 117),Z3831⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4019,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1159 85),Z2023,(R u128 (R u124 Z3297 124) 128)⟩,⟨Z460,Z1353,(R u37 Z2281 37),Z3510⟩,⟨(R (R Z644 u5 5) u15 15),Z1550,Z2613,Z3713⟩,⟨Z969,Z1819,(R Z2885 u64 64),Z3878⟩⟩,⟨⟨⟨Z164,Z4048,Z164,Z164⟩,Z1200,(R u57 Z2070 57),Z3326⟩,⟨Z488,(R u21 Z1449 21),Z2340,Z3569⟩,⟨Z788,(R Z1603 u79 79),(R (R Z2671 u50 50) u60 60),Z3756⟩,⟨(R Z1011 u28 28),(R u37 Z1873 37),(R u121 Z2941 121),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3939,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1078 21),(R u101 Z1936 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z288,Z4104,Z288,Z288⟩,(R u57 Z1242 57),(R Z2168 u122 122),Z3424⟩,⟨(R Z533 u15 15),Z1511,Z2388,Z3620⟩,⟨Z897,(R (R Z1735 u33 33) u50 50),Z2823,Z3816⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3965 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1128,(R u101 Z1985 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4132,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1312 u28 28) u58 58),(R u124 (R u108 Z2255 108) 124),Z3470⟩,⟨(R (R Z588 u28 28) u44 44),Z1533,(R u128 (R u108 Z2480 108) 128),Z3663⟩,⟨Z943,(R Z1788 u33 33),Z2862,Z3837⟩⟩,⟨⟨⟨Z146,Z4025,Z146,Z146⟩,(R u85 Z1170 85),Z2029,(R u128 (R u124 Z3307 124) 128)⟩,⟨Z470,(R (R Z1365 u28 28) u59 59),(R u37 Z2296 37),Z3517⟩,⟨Z677,Z1558,(R Z2619 u59 59),Z3719⟩,⟨Z980,Z1831,(R u128 Z2899 128),Z3882⟩⟩,⟨⟨⟨Z177,Z4054,Z177,Z177⟩,Z1213,(R u121 Z2096 121),Z3333⟩,⟨Z497,Z1470,Z2344,Z3575⟩,⟨Z792,Z1609,Z2773,Z3761⟩,⟨Z1016,(R u101 Z1889 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3922,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1040 u92 92) u116 116),(R u37 Z1906 37),(R u57 Z3117 57)⟩,⟨⟨Z186,Z4063,Z186,Z186⟩,Z1220,(R Z2112 u97 97),Z3342⟩,⟨Z504,(R u85 Z1488 85),Z2353,Z3598⟩,⟨Z797,(R Z1630 u64 64),(R u114 Z2792 114),Z3773⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3946,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1083 21),Z1957,(R u128 Z3186 128)⟩,⟨⟨Z372,Z4113,Z372,Z372⟩,(R u121 Z1268 121),(R (R Z2193 u44 44) u59 59),Z3433⟩,⟨Z548,Z1516,Z2435,Z3641⟩,⟨Z921,(R u114 Z1757 114),Z2837,Z3824⟩⟩,⟨⟨⟨Z113,(R (R Z3972 u15 15) u79 79),Z113,Z113⟩,(R u21 Z1140 21),(R u101 Z1998 101),Z3251⟩,⟨⟨(R u65 Z441 65),Z4150,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1331,(R u124 (R u108 Z2265 108) 124),Z3495⟩,⟨(R u108 Z598 108),Z1540,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3680⟩,⟨Z954,Z1808,Z2871,Z3866⟩⟩,⟨⟨⟨Z156,Z4034,Z156,Z156⟩,Z1190,Z2035,Z3318⟩,⟨Z475,Z1384,(R u101 Z2322 101),Z3525⟩,⟨Z708,(R Z1577 u15 15),(R (R Z2642 u116 116) u123 123),Z3737⟩,⟨(R Z988 u81 81),(R Z1843 u44 44),(R u57 Z2925 57),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3928,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1910 37),(R u121 Z3143 121)⟩,⟨⟨Z247,Z4069,Z247,Z247⟩,Z1226,(R (R Z2140 u44 44) u58 58),Z3378⟩,⟨Z515,Z1500,Z2375,Z3613⟩,⟨Z814,(R u128 Z1642 128),(R Z2803 u117 117),Z3787⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3952,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1104 85),(R u37 Z1961 37),(R u128 Z3199 128)⟩,⟨⟨Z402,Z4120,Z402,Z402⟩,(R u121 Z1280 121),(R u108 Z2200 108),Z3439⟩,⟨(R Z560 u79 79),Z1521,(R (R Z2456 u44 44) u64 64),Z3652⟩,⟨(R u114 Z925 114),Z1770,Z2850,Z3828⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3980 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1156 85),Z2017,(R u128 Z3294 128)⟩,⟨⟨(R u65 Z450 65),Z4164,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1339 u122 122),(R u108 Z2271 108),Z3506⟩,⟨(R (R Z639 u5 5) u15 15),Z1546,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3708⟩,⟨(R Z962 u17 17),(R Z1814 u97 97),(R Z2881 u64 64),Z3875⟩⟩,⟨⟨⟨Z160,Z4040,Z160,Z160⟩,Z1196,Z2058,Z3322⟩,⟨Z480,(R (R Z1392 u92 92) u123 123),Z2332,Z3564⟩,⟨Z722,Z1592,Z2654,Z3746⟩,⟨Z995,(R u108 Z1853 108),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3933,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1932 101),Z3158⟩,⟨⟨(R Z271 u5 5),Z4077,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1232,Z2152,Z3412⟩,⟨Z522,Z1506,Z2383,Z3617⟩,⟨Z883,Z1712,Z2813,Z3795⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3960,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1109 85),(R u37 Z1972 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z406,Z4126,Z406,Z406⟩,Z1305,Z2211,Z3447⟩,⟨Z570,Z1527,(R (R Z2461 u44 44) u64 64),Z3658⟩,⟨(R Z930 u81 81),Z1775,(R Z2858 u117 117),Z3832⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4022,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1166 85),Z2025,(R u128 (R u124 Z3301 124) 128)⟩,⟨Z462,Z1358,(R u37 Z2287 37),Z3512⟩,⟨Z650,Z1553,(R Z2615 u59 59),Z3715⟩,⟨Z970,Z1821,(R u128 Z2887 128),Z3879⟩⟩,⟨⟨⟨Z173,Z4049,Z173,Z173⟩,Z1201,(R u57 Z2074 57),Z3327⟩,⟨Z491,(R u21 Z1452 21),Z2341,Z3570⟩,⟨Z789,(R Z1604 u79 79),Z2753,Z3758⟩,⟨(R Z1013 u28 28),(R u37 Z1875 37),(R u121 Z2942 121),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z3940 u15 15) u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1079 21),(R u101 Z1937 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4105,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1245 57),Z2170,Z3425⟩,⟨(R Z534 u15 15),Z1512,Z2390,Z3632⟩,⟨Z900,(R (R Z1737 u33 33) u50 50),Z2824,Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3966 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1129,(R u101 Z1987 101),(R u128 Z3239 128)⟩,⟨⟨(R u1 Z421 1),Z4134,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1313 u58 58),(R u124 (R u108 Z2257 108) 124),Z3473⟩,⟨(R (R Z589 u28 28) u44 44),Z1536,Z2488,Z3665⟩,⟨Z944,(R Z1791 u33 33),Z2863,Z3840⟩⟩,⟨⟨⟨Z149,Z4027,Z149,Z149⟩,(R u85 Z1171 85),Z2030,(R u128 (R u124 Z3308 124) 128)⟩,⟨Z471,(R (R Z1366 u28 28) u59 59),Z2299,Z3519⟩,⟨Z683,Z1560,(R Z2620 u59 59),Z3721⟩,⟨Z981,Z1834,(R u128 Z2900 128),Z3883⟩⟩,⟨⟨⟨Z178,Z4055,Z178,Z178⟩,Z1214,(R u121 Z2100 121),Z3334⟩,⟨Z498,(R u85 Z1475 85),Z2345,Z3577⟩,⟨Z793,Z1614,(R (R Z2776 u50 50) u53 53),Z3762⟩,⟨(R Z1036 u92 92),(R u101 Z1891 101),Z3105,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3923,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R Z1041 u92 92) u116 116),(R u37 Z1907 37),(R u57 Z3118 57)⟩,⟨⟨Z187,Z4064,Z187,Z187⟩,Z1221,Z2117,Z3351⟩,⟨Z505,(R u85 Z1490 85),Z2354,Z3602⟩,⟨(R Z798 u15 15),(R (R Z1631 u28 28) u64 64),(R u114 Z2796 114),Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3949,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1085 21),Z1958,(R u128 Z3188 128)⟩,⟨⟨Z393,Z4114,Z393,Z393⟩,(R u121 Z1271 121),(R (R Z2194 u44 44) u59 59),Z3434⟩,⟨Z554,Z1517,Z2437,Z3645⟩,⟨(R u114 Z922 114),(R u114 Z1758 114),Z2838,Z3825⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3974 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1142 21),(R u101 Z2000 101),Z3252⟩,⟨⟨(R u65 Z443 65),Z4152,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1336 u92 92) u122 122),(R u124 (R u108 Z2266 108) 124),Z3500⟩,⟨(R u108 Z604 108),Z1543,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3689⟩,⟨Z956,Z1810,Z2872,Z3868⟩⟩,⟨⟨⟨Z157,Z4035,Z157,Z157⟩,Z1191,Z2050,Z3319⟩,⟨Z477,(R (R Z1389 u92 92) u123 123),Z2325,Z3545⟩,⟨Z718,(R Z1579 u15 15),(R (R Z2644 u116 116) u123 123),Z3739⟩,⟨Z989,(R Z1844 u44 44),(R u57 Z2926 57),Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3929,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1060 85),(R u37 Z1911 37),(R u121 Z3144 121)⟩,⟨⟨Z258,Z4070,Z258,Z258⟩,Z1227,(R (R Z2141 u44 44) u58 58),Z3380⟩,⟨Z516,Z1501,Z2376,Z3614⟩,⟨Z815,(R u128 Z1647 128),Z2806,Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3954,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1106 85),(R u37 Z1969 37),(R Z3209 u122 122)⟩,⟨⟨Z403,Z4122,Z403,Z403⟩,(R Z1282 u81 81),(R u108 Z2201 108),Z3443⟩,⟨Z565,Z1524,(R Z2457 u44 44),Z3653⟩,⟨(R u114 Z927 114),Z1771,Z2851,Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4017,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),Z2019,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨Z455,Z4167,Z455,Z455⟩,(R (R Z1340 u92 92) u122 122),Z2276,Z3508⟩,⟨(R (R Z640 u5 5) u15 15),Z1547,Z2594,Z3710⟩,⟨Z967,(R Z1817 u97 97),(R Z2883 u64 64),Z3876⟩⟩,⟨⟨⟨Z161,Z4041,Z161,Z161⟩,Z1197,Z2064,Z3323⟩,⟨Z484,(R Z1393 u123 123),Z2333,Z3566⟩,⟨Z723,Z1597,Z2657,Z3749⟩,⟨Z999,(R u108 Z1859 108),(R u121 Z2939 121),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3936,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R u101 Z1933 101),Z3166⟩,⟨⟨Z284,Z4078,Z284,Z284⟩,Z1235,(R u108 Z2154 108),Z3415⟩,⟨Z528,Z1507,Z2385,Z3618⟩,⟨Z894,Z1723,Z2814,Z3810⟩⟩,⟨⟨⟨Z88,(R (R Z3963 u15 15) u79 79),Z88,Z88⟩,(R u85 Z1111 85),(R u37 Z1974 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4129,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1310 u28 28) u58 58),(R Z2222 u123 123),Z3456⟩,⟨Z576,Z1529,(R u108 Z2472 108),Z3660⟩,⟨Z936,Z1782,Z2859,Z3833⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4023,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1167 85),Z2026,(R u128 (R u124 Z3302 124) 128)⟩,⟨Z463,(R (R Z1363 u28 28) u59 59),(R u37 Z2291 37),Z3514⟩,⟨(R (R Z670 u69 69) u79 79),Z1554,(R Z2616 u59 59),Z3716⟩,⟨Z971,Z1822,Z2889,Z3880⟩⟩,⟨⟨⟨Z174,Z4050,Z174,Z174⟩,Z1202,(R u57 Z2076 57),Z3328⟩,⟨Z495,(R u21 Z1461 21),Z2342,Z3572⟩,⟨Z790,Z1606,Z2767,Z3759⟩,⟨(R Z1014 u28 28),(R u37 Z1879 37),(R u121 Z2943 121),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3943,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1080 21),(R u101 Z1938 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z4107,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u57 Z1248 57),Z2181,Z3427⟩,⟨(R Z538 u15 15),Z1513,Z2394,Z3633⟩,⟨(R (R Z906 u17 17) u50 50),(R u114 Z1750 114),Z2826,Z3818⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3969 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1130 21),(R u101 Z1995 101),(R u128 Z3241 128)⟩,⟨⟨Z429,Z4137,Z429,Z429⟩,(R (R Z1314 u28 28) u58 58),(R u124 (R u108 Z2259 108) 124),Z3475⟩,⟨(R (R Z590 u28 28) u44 44),Z1537,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3666⟩,⟨Z945,Z1797,Z2865,Z3841⟩⟩,⟨⟨⟨Z150,Z4030,Z150,Z150⟩,Z1182,Z2031,(R u128 (R u124 Z3309 124) 128)⟩,⟨Z472,(R Z1367 u59 59),(R u101 Z2311 101),Z3521⟩,⟨Z687,Z1562,Z2636,Z3722⟩,⟨Z982,(R Z1839 u44 44),(R Z2908 u116 116),Z3884⟩⟩,⟨⟨⟨Z181,Z4056,Z181,Z181⟩,Z1215,(R u121 Z2102 121),Z3337⟩,⟨Z499,(R u85 Z1478 85),Z2346,Z3578⟩,⟨Z794,Z1620,(R (R Z2778 u50 50) u53 53),Z3763⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1895 101),(R u57 Z3106 57),Z3917⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
