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
private def s2590408 : Store4 := (node (node (node (node (node (lf 155653) (lf 1396149972701069334) (lf 1612349146718289958) (lf 138551351017536)) (node (lf 29138736029715) (lf 1441187619047604256) (lf 210014103650366) (lf 29138736029715)) (node (lf 6936696433977169445004) (lf 6375989319) (lf 3522871) (lf 6936696433977169445004)) (node (lf 15906250925) (lf 6376087635) (lf 3252619) (lf 15906250925))) (node (node (lf 11074183301) (lf 1548349) (lf 925807) (lf 11074183301)) (node (lf 117108257235091) (lf 14295834821) (lf 3252619) (lf 117108257235091)) (node (lf 106113677893777) (lf 62128917192781) (lf 3424585) (lf 106113677893777)) (node (lf 1450033) (lf 68725718556701) (lf 83572547584016) (lf 1450033))) (node (node (lf 22541666230281) (lf 95507501207548606221221916) (lf 1153054011731837136) (lf 22541666230281)) (node (lf 1677910035) (lf 44535120437257) (lf 3473689) (lf 1677910035)) (node (lf 3154452519) (lf 5704933395) (lf 3424599) (lf 3154452519)) (node (lf 132504104607919) (lf 139103053652125) (lf 123155503644696) (lf 132504104607919))) (node (node (lf 6198790635083801870468) (lf 139100905906333) (lf 1007675) (lf 6198790635083801870468)) (node (lf 101715631349909) (lf 5436448837) (lf 3195179) (lf 101715631349909)) (node (lf 101716705222793) (lf 6375923735) (lf 3539297) (lf 101716705222793)) (node (lf 1387141674136125460) (lf 1585320401323032608) (lf 1736788) (lf 1387141674136125460)))) (node (node (node (lf 1204359) (lf 101716973658265) (lf 7584161833) (lf 138551887888456)) (node (lf 29139004497941) (lf 141300197728417) (lf 17249050817) (lf 29139004497941)) (node (lf 53328528777241) (lf 100949364644900102929432590) (lf 3408193) (lf 53328528777241)) (node (lf 15906349229) (lf 122060556427418) (lf 3375485) (lf 15906349229))) (node (node (lf 2617434119) (lf 68723570860085) (lf 909359) (lf 2617434119)) (node (lf 99516339658901) (lf 14295801989) (lf 3416479) (lf 99516339658901)) (node (lf 1351717) (lf 62128917192721) (lf 3260747) (lf 1351717)) (node (lf 35737416605737) (lf 123709890978005) (lf 105562780467216) (lf 35737416605737))) (node (node (lf 84122371432583) (lf 103916399665309) (lf 1153054011597390000) (lf 84122371432583)) (node (lf 188435) (lf 12101532530700077006856) (lf 3195163) (lf 188435)) (node (lf 385063) (lf 51132995510293) (lf 3391835) (lf 385063)) (node (lf 106114751733905) (lf 6510338139) (lf 92369446043676) (lf 106114751733905))) (node (node (lf 96216999387271) (lf 4362592315) (lf 1711436586065559612) (lf 96216999387271)) (node (lf 7969822190145161576584) (lf 7315497029) (lf 3178801) (lf 7969822190145161576584)) (node (lf 828755251310133384) (lf 188022797156374) (lf 3457383) (lf 828755251310133384)) (node (lf 103916265447589) (lf 9445746397715736690848) (lf 98967321215016) (lf 103916265447589)))) (node (node (node (lf 4630585349) (lf 12953526425) (lf 68727060930637) (lf 131956428636256)) (node (lf 46732801155093) (lf 9445602263833815416992) (lf 17248952545) (lf 46732801155093)) (node (lf 35736342700049) (lf 16040714439) (lf 3522881) (lf 35736342700049)) (node (lf 7449485359) (lf 53332555816989) (lf 3506557) (lf 7449485359))) (node (node (lf 13355786375) (lf 68723839311925) (lf 62129856946225) (lf 13355786375)) (node (lf 117110136316053) (lf 598087) (lf 3547567) (lf 117110136316053)) (node (lf 99517413531813) (lf 123709085556937) (lf 3375445) (lf 99517413531813)) (node (lf 62126769446953) (lf 123709890928845) (lf 138548129792016) (lf 62126769446953))) (node (node (lf 110512261111943) (lf 106115557138589) (lf 811091) (lf 110512261111943)) (node (lf 10134634630) (lf 972888033719779464) (lf 3178789) (lf 10134634630)) (node (lf 1384489) (lf 1531274456545656852) (lf 3277149) (lf 1384489)) (node (lf 434227) (lf 778319) (lf 116558702215196) (lf 434227))) (node (node (lf 1812111379) (lf 516155) (lf 140754468831420) (lf 1812111379)) (node (lf 1270064576834273307) (lf 15906513101) (lf 3424565) (lf 1270064576834273307)) (node (lf 1433773) (lf 14564368585) (lf 3309933) (lf 1433773)) (node (lf 103366442524820) (lf 1933476) (lf 109963242962996) (lf 103366442524820)))) (node (node (node (lf 10000343173) (lf 94905178124558541550665754) (lf 16980517101) (lf 10000343173)) (node (lf 46732801122309) (lf 1459208065542299652) (lf 3162371) (lf 46732801122309)) (node (lf 10625612834976674545680) (lf 62127843434569) (lf 3260741) (lf 10625612834976674545680)) (node (lf 12819243183) (lf 68725987057749) (lf 3408255) (lf 12819243183))) (node (node (lf 40133852209159) (lf 33538661785629) (lf 13577312604388730732592) (lf 40133852209159)) (node (lf 117110136283269) (lf 113812943986823) (lf 3178773) (lf 117110136283269)) (node (lf 12148056197) (lf 132505178546321) (lf 3490133) (lf 12148056197)) (node (lf 106114751783081) (lf 139103322218653) (lf 98966247473176) (lf 106114751783081))) (node (node (lf 92919001391241) (lf 139101174472861) (lf 17181638840) (lf 92919001391241)) (node (lf 10330320810210796666888) (lf 1695949) (lf 3424553) (lf 10330320810210796666888)) (node (lf 10920940888539839889416) (lf 120960776315028) (lf 3408225) (lf 10920940888539839889416)) (node (lf 417811) (lf 1585320401457348688) (lf 1376296) (lf 417811))) (node (node (lf 10403111059) (lf 1581121) (lf 7449862207) (lf 10403111059)) (node (lf 33537319477269) (lf 15906611405) (lf 3408183) (lf 33537319477269)) (node (lf 7315267629) (lf 15101272217) (lf 3441009) (lf 7315267629)) (node (lf 170428463464486) (lf 7047012391) (lf 109964048269376) (lf 170428463464486))))) (node (node (node (node (lf 141838207991812) (lf 106115288703145) (lf 1612345847780524070) (lf 116561655005256)) (node (lf 46730922074131) (lf 1441187618913386528) (lf 1720442135247568958) (lf 46730922074131)) (node (lf 1318945) (lf 5302181903) (lf 3391803) (lf 1318945)) (node (lf 12684992677) (lf 104576584825608357357961242) (lf 3449251) (lf 12684992677))) (node (node (lf 13221666949) (lf 35738222026805) (lf 7584211023) (lf 13221666949)) (node (lf 99516339626131) (lf 117111478853765) (lf 3293443) (lf 99516339626131)) (node (lf 123708011454621) (lf 53331750395921) (lf 3457353) (lf 123708011454621)) (node (lf 35737416622121) (lf 68725718491165) (lf 85771570872336) (lf 35737416622121))) (node (node (lf 40133852274697) (lf 106115557187765) (lf 1153054011731837104) (lf 40133852274697)) (node (lf 1677910023) (lf 12101532530700077023300) (lf 3490073) (lf 1677910023)) (node (lf 2751782919) (lf 745555) (lf 3473751) (lf 2751782919)) (node (lf 106114751766697) (lf 9298167940976811278492) (lf 131951596797976) (lf 106114751766697))) (node (node (lf 7379454313395251101828) (lf 9298023808194401632412) (lf 2072701) (lf 7379454313395251101828)) (node (lf 6789122479188201341064) (lf 6241787981) (lf 3244331) (lf 6789122479188201341064)) (node (lf 6789194545579406164104) (lf 188022797254726) (lf 3359079) (lf 6789194545579406164104)) (node (lf 1387137825643986964) (lf 123710025212065) (lf 1835104) (lf 1387137825643986964)))) (node (node (node (lf 9798992004) (lf 12416622761) (lf 7047028777) (lf 123159530176596)) (node (lf 46731190542357) (lf 9445602264933595545776) (lf 141304224686305) (lf 46731190542357)) (node (lf 35736342732817) (lf 14027448519) (lf 3440961) (lf 35736342732817)) (node (lf 1433647) (lf 1810525) (lf 3391869) (lf 1433647))) (node (node (lf 4764917767) (lf 68723570860061) (lf 16040706222) (lf 4764917767)) (node (lf 117108525703317) (lf 954875284611965060) (lf 3449251) (lf 117108525703317)) (node (lf 29140078370853) (lf 123709085573321) (lf 3293515) (lf 29140078370853)) (node (lf 26941055115281) (lf 139103322218715) (lf 116557896908816) (lf 26941055115281))) (node (node (lf 92918464454791) (lf 139100906021045) (lf 1007715) (lf 92918464454791)) (node (lf 188423) (lf 114912455614601) (lf 3293467) (lf 188423)) (node (lf 319495) (lf 1531274456545771588) (lf 3440987) (lf 319495)) (node (lf 132504104607913) (lf 794719) (lf 98966515908636) (lf 132504104607913))) (node (node (lf 1187857) (lf 4362592303) (lf 14020088513050138345532) (lf 1187857)) (node (lf 7969822190145161560200) (lf 7315628109) (lf 3211569) (lf 7969822190145161560200)) (node (lf 828759099802173576) (lf 123709622493385) (lf 3506535) (lf 828759099802173576)) (node (lf 103916265447573) (lf 9445746396616225063072) (lf 105564391079976) (lf 103916265447573)))) (node (node (node (lf 2483200005) (lf 12416524441) (lf 68727060930605) (lf 138553498501216)) (node (lf 29139004465157) (lf 1613893) (lf 17248952513) (lf 29139004465157)) (node (lf 53328528744465) (lf 16040845519) (lf 3547567) (lf 53328528744465)) (node (lf 4228243495) (lf 68725718605909) (lf 3539325) (lf 4228243495))) (node (node (lf 13356032135) (lf 35738221912093) (lf 13577312605488510992464) (lf 13356032135)) (node (lf 99516339626117) (lf 4899528711) (lf 3383707) (lf 99516339626117)) (node (lf 11611218085) (lf 132505178579145) (lf 3391829) (lf 11611218085)) (node (lf 62125695639569) (lf 139103322218709) (lf 85772107743256) (lf 62125695639569))) (node (node (lf 92918464454789) (lf 139101174472885) (lf 811059) (lf 92918464454789)) (node (lf 1253401) (lf 972891882211819656) (lf 3227941) (lf 1253401)) (node (lf 26940786663461) (lf 121510599237829) (lf 3342685) (lf 26940786663461)) (node (lf 3959857203) (lf 1843297) (lf 123155772080156) (lf 3959857203))) (node (node (lf 82814444134824463330082835) (lf 516143) (lf 140754468700348) (lf 82814444134824463330082835)) (node (lf 102265051635858) (lf 14832738501) (lf 3506485) (lf 102265051635858)) (node (lf 1532079) (lf 119311307448473) (lf 3285391) (lf 1532079)) (node (lf 101167217803412) (lf 1605796) (lf 123157382692916) (lf 101167217803412)))) (node (node (node (lf 11074084997) (lf 12819341499) (lf 16980484301) (lf 11074084997)) (node (lf 83417800140907063963435012) (lf 1459212463857246212) (lf 3187075) (lf 83417800140907063963435012)) (node (lf 88521223381137) (lf 62128917192783) (lf 3342661) (lf 88521223381137)) (node (lf 12819226791) (lf 53332555767837) (lf 3441023) (lf 12819226791))) (node (node (lf 40134925950983) (lf 68723570810925) (lf 141303419347153) (lf 40134925950983)) (node (lf 6641530511650192507012) (lf 13826056326) (lf 3375385) (lf 6641530511650192507012)) (node (lf 810742502202318980) (lf 8855378520966094717072) (lf 3539285) (lf 810742502202318980)) (node (lf 97318524493969) (lf 139103053717709) (lf 105563317338136) (lf 97318524493969))) (node (node (lf 110511187435657) (lf 103915996946589) (lf 1024123) (lf 110511187435657)) (node (lf 1261025489527685140) (lf 1794253) (lf 3457321) (lf 1261025489527685140)) (node (lf 10920940892388331929608) (lf 118761551593620) (lf 3440993) (lf 10920940892388331929608)) (node (lf 1482805) (lf 1585320401457348640) (lf 1474612) (lf 1482805))) (node (node (lf 84672462880915) (lf 35738356260897) (lf 210014909087838) (lf 84672462880915)) (node (lf 51131384602653) (lf 5436465223) (lf 3424567) (lf 51131384602653)) (node (lf 7315234853) (lf 14564270233) (lf 3457393) (lf 7315234853)) (node (lf 170428463464470) (lf 7449894951) (lf 116561118134336) (lf 170428463464470))))) (node (node (node (node (lf 1106053) (lf 106115288703129) (lf 1612349146718060582) (lf 123158724870216)) (node (lf 29139004465171) (lf 106115557171361) (lf 17249050865) (lf 29139004465171)) (node (lf 18143888220177) (lf 7449862223) (lf 3178813) (lf 18143888220177)) (node (lf 15906218149) (lf 14967087323) (lf 3187075) (lf 15906218149))) (node (node (lf 13221798021) (lf 68723839311931) (lf 7584210991) (lf 13221798021)) (node (lf 117108525670547) (lf 13490495621) (lf 3326211) (lf 117108525670547)) (node (lf 106113677861009) (lf 62128917192777) (lf 3162443) (lf 106113677861009)) (node (lf 26941189333009) (lf 105180088500219139439820828) (lf 1179664) (lf 26941189333009))) (node (node (lf 40134926082057) (lf 106115557187741) (lf 9445818464107209818288) (lf 40134926082057)) (node (lf 1677910023) (lf 12101532526851584983048) (lf 3522841) (lf 1677910023)) (node (lf 335911) (lf 679955) (lf 3490135) (lf 335911)) (node (lf 132503030833321) (lf 1826911) (lf 138548666662936) (lf 132503030833321))) (node (node (lf 918828891648401540) (lf 1564735) (lf 1711436586065690716) (lf 918828891648401540)) (node (lf 7969822190145161576596) (lf 7315529805) (lf 3309867) (lf 7969822190145161576596)) (node (lf 828759099802173604) (lf 188022797254678) (lf 3408231) (lf 828759099802173604)) (node (lf 11363464594523139899412) (lf 9445746397716005191888) (lf 1966192) (lf 11363464594523139899412)))) (node (node (node (lf 1409359877) (lf 12416622745) (lf 62129453998121) (lf 131955623329876)) (node (lf 29138736029701) (lf 9445602264933595545760) (lf 141304224686273) (lf 29138736029701)) (node (lf 53328528777233) (lf 14966989007) (lf 3473729) (lf 53328528777233)) (node (lf 3288719399) (lf 53332555817045) (lf 3416479) (lf 3288719399))) (node (node (lf 10134560903) (lf 35738221977645) (lf 1974385) (lf 10134560903)) (node (lf 99516071190661) (lf 1630279) (lf 3482023) (lf 99516071190661)) (node (lf 29139809902597) (lf 132505178595529) (lf 3342667) (lf 29139809902597)) (node (lf 62125695672361) (lf 139103053766869) (lf 123154966773776) (lf 62125695672361))) (node (node (lf 92919001325703) (lf 139100906021021) (lf 1007699) (lf 92919001325703)) (node (lf 10201784466) (lf 119311039013001) (lf 3211553) (lf 10201784466)) (node (lf 96218610196615) (lf 1531274456545771540) (lf 3178845) (lf 96218610196615)) (node (lf 132503030800529) (lf 6510338127) (lf 105563585773596) (lf 132503030800529))) (node (node (lf 6493974569610265067656) (lf 532543) (lf 1711436585126035516) (lf 6493974569610265067656)) (node (lf 1270046982634954770) (lf 14027432133) (lf 3375413) (lf 1270046982634954770)) (node (lf 828759099802157192) (lf 15101272277) (lf 3539303) (lf 828759099802157192)) (node (lf 101716973625493) (lf 15906414757) (lf 109962437656616) (lf 101716973625493)))) (node (node (node (lf 4630683653) (lf 864792845361676440) (lf 1639371844329504812) (lf 138554572243056)) (node (lf 46731190509573) (lf 46734412161093) (lf 17248821441) (lf 46731190509573)) (node (lf 53330676293657) (lf 1712209) (lf 3178821) (lf 53330676293657)) (node (lf 7449600047) (lf 68725718605853) (lf 3359103) (lf 7449600047))) (node (node (lf 1122313) (lf 68723839311917) (lf 13577312605488510992432) (lf 1122313)) (node (lf 117108525670533) (lf 647239) (lf 3178761) (lf 117108525670533)) (node (lf 99517145063557) (lf 114912724066449) (lf 3424597) (lf 99517145063557)) (node (lf 62126769446929) (lf 123709890928797) (lf 1245208) (lf 62126769446929))) (node (node (lf 92919001325701) (lf 106115557073053) (lf 679987) (lf 92919001325701)) (node (lf 18143619768341) (lf 972891882211803272) (lf 3375401) (lf 18143619768341)) (node (lf 57727112241189) (lf 119311307415701) (lf 3318163) (lf 57727112241189)) (node (lf 3557187603) (lf 53332690051105) (lf 131951865233436) (lf 3557187603))) (node (node (lf 10134659219) (lf 12886466746) (lf 1153060608667254972) (lf 10134659219)) (node (lf 1286173) (lf 15906480325) (lf 3522869) (lf 1286173)) (node (lf 12483674284) (lf 14564368537) (lf 3375473) (lf 12483674284)) (node (lf 846777897163456660) (lf 7047241767) (lf 131953475846196) (lf 846777897163456660)))) (node (node (node (lf 13221568645) (lf 12685107355) (lf 1135039063399170220) (lf 13221568645)) (node (lf 83418980732527781374738436) (lf 117111747322053) (lf 3195139) (lf 83418980732527781374738436)) (node (lf 106113677893785) (lf 53331750395977) (lf 3375433) (lf 106113677893785)) (node (lf 16040452263) (lf 68725987057693) (lf 3506559) (lf 16040452263))) (node (node (lf 40133852209157) (lf 68723570810909) (lf 141303419347121) (lf 40133852209157)) (node (lf 1237015) (lf 1646665) (lf 3408153) (lf 1237015)) (node (lf 1368103) (lf 696403) (lf 3359063) (lf 1368103)) (node (lf 132503030849705) (lf 121510330736797) (lf 109961363914776) (lf 132503030849705))) (node (node (lf 110512261177481) (lf 139100905971885) (lf 8389615675) (lf 110512261177481)) (node (lf 1261021641035644936) (lf 1794255) (lf 3522857) (lf 1261021641035644936)) (node (lf 101716705222821) (lf 990910679573102740) (lf 3490145) (lf 101716705222821)) (node (lf 33538661720085) (lf 12986944728738600452128) (lf 1572928) (lf 33538661720085))) (node (node (lf 1220629) (lf 1441187619047702576) (lf 210014909087806) (lf 1220629)) (node (lf 88521223397525) (lf 6376005711) (lf 3473719) (lf 88521223397525)) (node (lf 7315365933) (lf 1008925627771322520) (lf 3482023) (lf 7315365933)) (node (lf 170427658059798) (lf 7449665575) (lf 123158187999296) (lf 170427658059798))))) (node (node (node (node (lf 1204357) (lf 12953526453) (lf 7584161865) (lf 131954818023496)) (node (lf 46732801122323) (lf 141300197728433) (lf 17249050849) (lf 46732801122323)) (node (lf 35736342732825) (lf 7449731087) (lf 3375425) (lf 35736342732825)) (node (lf 12684992653) (lf 14967070875) (lf 3219847) (lf 12684992653))) (node (node (lf 4764803079) (lf 33539064504349) (lf 909391) (lf 4764803079)) (node (lf 117110136283283) (lf 14295867589) (lf 3350935) (lf 117110136283283)) (node (lf 123708011454617) (lf 53331750363153) (lf 3244363) (lf 123708011454617)) (node (lf 62125695688745) (lf 105181121531399715726917660) (lf 98965710602256) (lf 62125695688745))) (node (node (lf 79791760533807327459983364) (lf 139101174472891) (lf 1153054011731607728) (lf 79791760533807327459983364)) (node (lf 204823) (lf 12101532530700077023240) (lf 3162395) (lf 204823)) (node (lf 2751782919) (lf 1744981) (lf 3539287) (lf 2751782919)) (node (lf 106114751766673) (lf 6510338139) (lf 1277980) (lf 106114751766673))) (node (node (lf 918828892453707908) (lf 4362592315) (lf 1711436586065690684) (lf 918828892453707908)) (node (lf 7969822186296669536392) (lf 6241755205) (lf 3326251) (lf 7969822186296669536392)) (node (lf 792726454291169416) (lf 188021991850006) (lf 3424615) (lf 792726454291169416)) (node (lf 1387141674136010772) (lf 9445746397716005191840) (lf 2064508) (lf 1387141674136010772)))) (node (node (node (lf 2483101701) (lf 12953526441) (lf 1941613) (lf 138552693194836)) (node (lf 46730922074117) (lf 9445602264933327044768) (lf 141304224555201) (lf 46730922074117)) (node (lf 53330676293661) (lf 14966972615) (lf 3506497) (lf 53330676293661)) (node (lf 4228259887) (lf 68725987057755) (lf 3441021) (lf 4228259887))) (node (node (lf 11208302727) (lf 35738221977629) (lf 62129856946257) (lf 11208302727)) (node (lf 117108257235077) (lf 5302198343) (lf 3514795) (lf 117108257235077)) (node (lf 1315075283132653572) (lf 114912858284177) (lf 3359055) (lf 1315075283132653572)) (node (lf 35737416572945) (lf 121510733455517) (lf 131951059927056) (lf 35737416572945))) (node (node (lf 110511187370119) (lf 106115557138605) (lf 1007667) (lf 110511187370119)) (node (lf 10201784454) (lf 972891882211819716) (lf 3293473) (lf 10201784454)) (node (lf 11678310534) (lf 1531270608053633044) (lf 3244381) (lf 11678310534)) (node (lf 132504104607889) (lf 778331) (lf 109961632350236) (lf 132504104607889))) (node (node (lf 1543675923) (lf 4362592303) (lf 140754468831452) (lf 1543675923)) (node (lf 1270064574820999186) (lf 14832771277) (lf 3391797) (lf 1270064574820999186)) (node (lf 163831125229612) (lf 123709622493337) (lf 3178861) (lf 163831125229612)) (node (lf 103366442524836) (lf 1933508) (lf 131952670539816) (lf 103366442524836)))) (node (node (node (lf 4630814725) (lf 4228358203) (lf 1639378441399271468) (lf 4630814725)) (node (lf 46732801187861) (lf 46734143692805) (lf 1157563658807279808) (lf 46732801187861)) (node (lf 53330676293649) (lf 53331750412361) (lf 3227973) (lf 53330676293649)) (node (lf 11879702695) (lf 53332555767885) (lf 3383707) (lf 11879702695))) (node (node (lf 22541666164743) (lf 68723839311901) (lf 13577312605488242360368) (lf 22541666164743)) (node (lf 117110136348821) (lf 581639) (lf 3391763) (lf 117110136348821)) (node (lf 12148088997) (lf 132506252353737) (lf 3473749) (lf 12148088997)) (node (lf 91882494582086001678942224) (lf 139103322218701) (lf 92369177608216) (lf 91882494582086001678942224))) (node (node (lf 110512261111941) (lf 139101174472877) (lf 1666398938913718322) (lf 110512261111941)) (node (lf 10330320810210796666888) (lf 181425459019852) (lf 3408169) (lf 10330320810210796666888)) (node (lf 10920940892388331929636) (lf 120960776315076) (lf 3375457) (lf 10920940892388331929636)) (node (lf 483379) (lf 53332555735073) (lf 138548935098396) (lf 483379))) (node (node (lf 10403094675) (lf 12886466734) (lf 8255168575) (lf 10403094675)) (node (lf 33537051025429) (lf 13758931085) (lf 3359031) (lf 33537051025429)) (node (lf 3288703013) (lf 15101272265) (lf 3408241) (lf 3288703013)) (node (lf 4228177943) (lf 7449944135) (lf 138550545711156) (lf 4228177943)))) (node (node (node (lf 13221601413) (lf 104466222637210) (lf 1957999) (lf 13221601413)) (node (lf 99516071190675) (lf 13758963909) (lf 3227907) (lf 99516071190675)) (node (lf 123705863938201) (lf 62127843418185) (lf 3408201) (lf 123705863938201)) (node (lf 16040583343) (lf 68725718556749) (lf 3539327) (lf 16040583343))) (node (node (lf 40134925950981) (lf 68723570745373) (lf 141303419117745) (lf 40134925950981)) (node (lf 1677910035) (lf 40136939708425) (lf 3424537) (lf 1677910035)) (node (lf 3154452519) (lf 6107603027) (lf 3408215) (lf 3154452519)) (node (lf 106114751783057) (lf 139103053717661) (lf 116558433779736) (lf 106114751783057))) (node (node (lf 110512261243017) (lf 139100905971869) (lf 1007707) (lf 110512261243017)) (node (lf 1261025489527685128) (lf 14631420108) (lf 3162411) (lf 1261025489527685128)) (node (lf 101716168319113) (lf 6376022087) (lf 3514795) (lf 101716168319113)) (node (lf 1387141674136125476) (lf 1585320401457250336) (lf 1638472) (lf 1387141674136125476))) (node (node (lf 15944596496403) (lf 1441187619047702560) (lf 210014908956734) (lf 15944596496403)) (node (lf 103914654638229) (lf 7449747535) (lf 3506487) (lf 103914654638229)) (node (lf 12685025453) (lf 6376104027) (lf 3391859) (lf 12685025453)) (node (lf 170428463366166) (lf 1612349146718289990) (lf 131954281152576) (lf 170428463366166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7d230bc2b106c5 0x11fa30cc0b3026a 0xcf41b2461b88b6 0x187e226847e8c3b) (w 0x12ec259853d06d1 0x192310c0df0967 0x2440f0406585ee 0x165c29e42f783a2)) (q (w 0x100c22981fc8c47 0x12b4257856909fe 0x5141b485430a8a 0x13da256c2b10816) (w 0x7ec25d86258b2e 0x244313c1d101b6 0x18ae2c6858a8c53 0x18be232862d8ab2))) (q (q (w 0x4fc0fc463187b6 0x138c097816f04e6 0x127c24d84a109a2 0x36a09fc0030932) (w 0x108423e4633818e 0x18de20c846e8c6b 0x1de07e807701e5 0xd94079c6230975)) (q (w 0x11fc22781fa81fb 0x12ac257859b09fe 0xd9231cc5410a8a 0x294005463b88aa) (w 0x18fe19e834c8c7b 0x1624320c5970b29 0x191604481e08c87 0x17da2f5c2130bd5)))) (q (q (q (w 0x17f2323c5f50832 0x1802324c489090e 0x19263248613092a 0x192e1ba837b0c05) (w 0x192c2de83710b7d 0xdec1bc86048c97 0x16f41bb85c08c9b 0x84c22c464f8c9a)) (q (w 0x17cc2f485f7090e 0x14f42cb85308bef 0x194e2c685088ca3 0x178a2f5c2110bd5) (w 0x165c2ab4655824e 0x13c232cc5950caf 0x15f42a1465b8b06 0x13b232fc5690cbb))) (q (q (w 0x163429946618c4a 0x14f2332c5590cc7 0x195e1b1853d8cae 0x143c2aec55f0ab9) (w 0x13ba333c3df0a1f 0x83c2dd46698ca6 0x14d22f5c5eb0b6e 0x113423d466b8b06)) (q (w 0xd5a337c3630cdb 0x9b423f429d853a 0x19ce10584588ce3 0x132233ac5970a0d) (w 0x4742e344c98b0e 0x19e631285068cef 0x5d233dc0a90bb5 0xdec2f841c38386))))) (q (q (q (q (w 0x19fe0e881e28cfb 0x11d2340c5970ae9 0x4dc0f746838832 0x15de2c685768d0b) (w 0xb5c27285550a55 0x29c005468782de 0xc0c183866e8d13 0xc1e12984728607)) (q (w 0x139a337c22108e5 0xd8a273c16f094e 0x97c239468b8c3e 0x1a3e1df83588d1b) (w 0x13ca348c58d09dd 0x1a5629c86938abe 0x7441a7869783c6 0x19d633a85948d33))) (q (q (w 0x5b234dc55f0a71 0x47c2f1469d8396 0x1a862cb85628d3f 0xd3a351c45f08fd) (w 0x13940b746a588aa 0x1656340859489cb 0xb7a340c3b90d19 0xfac187838505e6)) (q (w 0x187c1b2468d87d2 0x1aa60e5816a8d4f 0x1aae08e82590521 0x163a356c67904fd) (w 0x1abe234865b8cb6 0xb7a05cc0b90d11 0xe742344689854e 0x1ace150835a8d63)))) (q (q (q (w 0x16221eec10d07b9 0x9b423481f90c4a 0xbc41f746b588b6 0x1ade13681f885e3) (w 0x7e235cc50704fd 0x162a35dc26d0d5a 0x1af613f86538ca6 0x136626c85830a15)) (q (w 0xfca35fc2f50839 0x151434546c18542 0x13fc25584af0b36 0x9b41e581f909f6) (w 0x15062c185408d17 0x1b161b186c38b36 0x1a2c22784550ce2 0x160c290468b8796))) (q (q (w 0x160c27d455b8ab6 0x11fc0fc84fb8b36 0x1b262c0849e8d8f 0x1072365c00309c6) (w 0x1b361f783f3030a 0x92e125825d02e9 0xb5c00186c90a4d 0x1b26207846684bb)) (q (w 0xf62367c01702b1 0x162c234462f8c5e 0x18b4234458b8952 0x1b460e881de8c5b) (w 0xd8a369c5810a4d 0x163428f46d58796 0x7440fc46d78a66 0x93413081748db3)))))) (q (q (q (q (q (w 0x98632c847e849b 0x1afa252c4a70949 0x5b41f98181087a 0x606105813707e2) (w 0x2a253c18302e9 0xf6235fc0b30146 0x151236dc59d0aba 0x1b7e27f86dd8abe)) (q (w 0x145624d85150531 0x7c2370c2d70a4a 0x1b9600586e38146 0xd32373c26d0db1) (w 0x11a2374c39b012e 0x143c13f46eb88b6 0xf6a376c3db0a1f 0x163c23246578cae))) (q (q (w 0x1bbe1a685350956 0x11a2378c33d06c5 0x19a413f46f38d7a 0xf6a37ac1e10cd3) (w 0x194c23346f78c5a 0x7f2329c2310506 0x7441b486f98dbe 0x104c23346fb818e)) (q (w 0x131625884c48dfb 0x172a37fc32907bd 0x19ac2c747018116 0x11a4226834c8cd7) (w 0x12ac257858f0a72 0xa257c4f109e6 0xd3224fc4a1093e 0x163c22a84ab0a6a)))) (q (q (q (w 0x1286257846903c2 0xcf41a686510da9 0x13c602080de8957 0x128229ac0250275) (w 0x119229cc0910462 0x15bc20a42e985d2 0x163e16b85250936 0x140226ec4b109b9)) (q (w 0x1c0e0fc85018962 0x13d233fc0910cfd 0x1b2c0b744b18962 0x1b2e207846489eb) (w 0x1772382c2f50555 0x12bc0f047078926 0x244384c44f095f 0x5ba29cc5390462))) (q (q (w 0x114c0fc44e389c6 0x149e29382d68e17 0x5d2386c24302e9 0x15ea12dc25b0492) (w 0x163425e457b8afa 0x9415544ef89de 0xaae33086b6804b 0x4ba387c09103c5)) (q (w 0xc24c849b09a2 0x148e2be85228e23 0x24438047138982 0x1b5e36b834e8e03) (w 0x1c5608a81090b99 0xa38bc6630979 0xd3224dc49b0932 0x13b2254c4a90a66))))) (q (q (q (q (w 0x15f426d47198c46 0x145424c44c18982 0x3cc1b344998006 0x136e19e80c70c66) (w 0xd9a28ac39b07b5 0x1c5c06d471b8df2 0xd3238fc34d0e3b 0x30c06f47218e2e)) (q (w 0x1c9624485dc8e47 0x195a25fc583097d 0xcf436a47278796 0x1cae0e881fc8e53) (w 0x1cb603e838b06b1 0xeee1dd83ad05bd 0xf6a397c1390015 0xaa41f947318aae))) (q (q (w 0xd9a39ac00b0e67 0x9b4379473788aa 0xe7439846f388b6 0x1ab436c47318212) (w 0x131e2c284c68e73 0x78239cc2310e71 0xd72349c4c30d26 0xa8416a42a98552)) (q (w 0x1cee150835686bb 0x1cf604b839b0955 0x13de27b859709a9 0x12ba20ec1890839) (w 0xb1a257c23d012e 0x19a40ef473f806a 0x104c11d84668cd3 0x84c02f80ea8e83)))) (q (q (q (w 0x1b7c1b3474386f6 0x176a100c2010dbf 0x93c3864745841a 0x198633081e0849f) (w 0x1c36140867903fd 0x11a2257c3a1095d 0x112c24147478cd6 0x11441ff474987fe)) (q (w 0x6fc127474b86ce 0x18fa3a6c28f051a 0x1d46045874f8742 0x116c1d087470699) (w 0x1d4e210847a8e8f 0x10da3aac3a10699 0x160c2cd45958b2a 0x1874328834c8eaf))) (q (q (w 0x91412a81748eb3 0x36639080d8848b 0x956202865f06cd 0x1c8621384290d0d) (w 0x15e23adc4510805 0xf3c34345798b06 0xb94209827104e6 0x10d423e847b05fa)) (q (w 0x160c2ba859b086e 0x10142b185670b2e 0x158e210845b028a 0xd9a3aec575086d) (w 0xcf4158863f0ca2 0x157c2b584028ca3 0xffa2a2c54508a6 0x1514100456b8896))))))) (q (q (q (q (q (q (w 0x1d5c2b3420186ce 0x15f62be85688a8b 0x3923abc31507d5 0x11623afc0e90032) (w 0x15e429047618922 0x15e63ad83668a43 0x11c23adc337088d 0x2c41ad47638832)) (q (w 0x129625280028ecb 0x98a3b3c1c1049d 0x19d4240426382e6 0x10d42bb85328ceb) (w 0x140684533869a 0x1b5c1624007800e 0x6c40d785ae81a3 0x144628985108aef))) (q (q (w 0x95621082b104a9 0x144e2b4865d0c39 0x33606780090199 0x159a067c5450901) (w 0xecc1ac45678b06 0x160e1e283e68ad3 0x197612b824702e9 0x11f236bc33d0eb1)) (q (w 0xddc22c475988b6 0x182411b85ce8ed3 0xb5c36985168ed7 0x7e00f80648a2f) (w 0x17da032c4910ed1 0xf4418145f78c9a 0x95620382548607 0xa2b1c4090ac5)))) (q (q (q (w 0x127400144a38946 0x1ce25b80728007 0x5ba24ec4df02dd 0x140c10c416f89c2) (w 0x12de29282d68433 0xb5a26fc52905ad 0x14b416b44e18a56 0xc26297830885af)) (q (w 0xe0a281c5490705 0x15fc22b43838a96 0xc262cb830888af 0x862039c58d00e5) (w 0x163428142198b1a 0x115e2c684568a07 0x1272261c55f0985 0x161425b449d8b0a))) (q (q (w 0xe2c38002896f 0x134a0b7c58702dd 0x15cc28c44d38b02 0x137e2b984de8a33) (w 0x133a265c5550995 0x155425144cf8aaa 0x13862aa84e08947 0x4b40ea81d309e9)) (q (w 0xd720e9c1e703c2 0x14040fd435d866e 0x7ca294c59f0a4b 0xcdc169452b826e) (w 0x14be21085f48a5b 0x152611882370b95 0x9722a5c6390c39 0x78219fc341067e))))) (q (q (q (q (w 0xd0634886630d4a 0x13d2250c7090941 0x5d20a0c141028e 0x127a0a3c1c7037e) (w 0xf2435140bf817e 0xc6c19082d6837f 0xc6e1c682d6838f 0x105e2708571082d)) (q (w 0x6fc27ac65907b5 0x7ea2aac38d0792 0xf241ed455f83b2 0x51420143c98722) (w 0x15ce05b83588ae3 0x7f22bfc3970d0d 0x30c05f41438286 0x30e1cc83e0817f))) (q (q (w 0x90624e85050481 0x63e0c7819108f9 0x175a1f0c49d09d1 0x149a274c25304a2) (w 0x118423f4505862e 0x11ea2c0c26908ff 0xbfe1e683df05fe 0x56201bc0370e45)) (q (w 0x118423e45858026 0x68c0d484e488c3 0x6a62ad82c88347 0x136614084d902b5) (w 0x1a1a2adc0a70d65 0x142c13f45818b02 0x19d414044bf897e 0x161e13984e48a17)))) (q (q (q (w 0xcce196833305bd 0x186a2c6c6bd0dd5 0x116c37b44f589ea 0x1936280856c8b2f) (w 0x1202351c663069d 0x130406f46a58b3e 0x48414844c182b6 0x6a60d483d88243)) (q (w 0x1af6283862503f5 0x76169801d059d 0xd6a169c1450e19 0x51426c46d3814e) (w 0x1996332834c89b3 0x196423d470987b6 0x116c23d465987b6 0x9ac0a481f88e47))) (q (q (w 0x2fc0a581fc83f3 0x2fe27284e30946 0x14e02580530015 0x11623b6c23108cd) (w 0xdc422c476f8926 0x145608785148ee3 0x5ce13a817304ed 0x2a13ac30f0575)) (q (w 0x16742404277809e 0x1dd622683648ee7 0x1dde1ed853d06c9 0x186c22d858b0b31) (w 0x1de631186168b17 0x11623bdc4210901 0xb4075477d8912 0x11343bb402d81ca)))))) (q (q (q (q (q (w 0x108436e87728eff 0x11123c0c6170ee7 0xf6a222c40f062a 0xc0c184426184c2) (w 0x19043118423055e 0xc2632f83fe8607 0x1cea3c1c65f0805 0x1a843a5478586d6)) (q (w 0xcdc224474b8c46 0x1e2619e82548f0f 0xe3c1e383430eed 0x1e2e19b83e8871f) (w 0xe061bf83810699 0x7823c6c0c706cd 0x12541f3478f83a2 0x1e4e04480da8f23))) (q (q (w 0x1e561e5826d0c71 0xc1a28ac3cb0a29 0x1a540f047978912 0x1e6e01a82c48f33) (w 0x4ea3cec09703c1 0x96423a479f830a 0x1e8612c847288eb 0x1e8e09b820303e9)) (q (w 0x1a02292c5250a8d 0x83c22c4681890e 0xde409380e48f4b 0x81c0f847a78422) (w 0x1eae1b685688f53 0x8c43d6c6bd04fd 0x6be0d782808f5f 0x1162338c45b0ce1)))) (q (q (q (w 0x1ec61bc8211092a 0xfc23d9c1d108ad 0x7a41f847b58832 0x1ede20c845908e2) (w 0x15b43dcc5010d6d 0x1a2e0a2868a8adb 0x1a3a3ddc3cb0ce1 0x41c13f47bd8156)) (q (w 0x1e663cc834e8f7f 0xb3a3e0c26d04f9 0xbb41ab47c38542 0x1bf611a86fc85db) (w 0x1f160e8826d03f5 0x6c421b47c7818e 0x1f2e10884588f93 0x1a0a352c5010d49))) (q (q (w 0x8843b147cd84be 0x1f46087827e8f9f 0x1e7e1f9879f07dd 0x1aca3e9c33705a9) (w 0xecc1ab47d58142 0x1f6605881f28faf 0x27e09b809f03e5 0xfca074c05f01d1)) (q (w 0x31c2f5435586aa 0x1f7604886328fb7 0x1b1a3efc63b03f9 0x116c35d86b507aa) (w 0x6e40e143d584da 0x9c413986868387 0xe6422d86308fc3 0xfbc0c185348c63))))) (q (q (q (q (w 0x97c2e6418387e2 0xe6422d86588fc7 0x21c04c84a48fcb 0x116c11e86b08fcf) (w 0xa761d8829c8d63 0x134c0658143025d 0x134e27284e30946 0x8ec0ef817b08d9)) (q (w 0x1a9a236c62b0d22 0x1bda3f4c26d0796 0x36a37bc39d046e 0x19b41b244bf897e) (w 0x1fae2be84008cdb 0x1a1237cc6f906c9 0x2c43d147ed84a6 0x33e06784008f47))) (q (q (w 0x9b43f7c4fb08f9 0x1fce29f878c8fe3 0x1fd622d83cb08f5 0x1a123fbc3990c7d) (w 0x1162101c2030486 0x122c31b47f986f2 0x1ff61dc84728ff7 0x1b52186c30d07d5)) (q (w 0xbee17f82fb089a 0xbfe22d859308d1 0x1aaa3ffc3b30f09 0x9643b148018342) (w 0x1f561b987d49007 0xbb21aec36b06b9 0x121431b42ed85de 0x27e104809e900b)))) (q (q (q (w 0xc0a3ecc20d0fb1 0xf2c3c0430387a2 0xc0e18c8302900f 0xd2a404c0510015) (w 0xec19f87e70636 0xb0c162831d062e 0xe5c16b403b8132 0xee43e64317871a)) (q (w 0x5f410b87208637 0x1674232861b08f6 0x14fc36e862b0a06 0xcf406480710c3a) (w 0x5f410b858680e3 0x18ac2ce84650c36 0x185c18ec53f0dba 0x3b2281c0cb0946))) (q (q (w 0x108c270838301ee 0x9cc24e856f082a 0x186c23d817d042e 0x18ac2ce84cb08ca) (w 0x14fc36e8541063a 0xcf403885030c3a 0x11a41a68295052e 0xcf43bc85890a62)) (q (w 0xd2c3bc853080e3 0x1b5a038c33d00e2 0x188c3ef40ed818e 0x3cc3c640f78c4a) (w 0x11418ec2b101ba 0xbcc0124383818e 0x106440283ef07e2 0x36c079861c804b)))))))) (q (q (q (q (q (q (q (w 0x1056063865081e7 0x1154234866b0ea9 0x1c2c200449d889e 0x138615883fe8997) (w 0xf92281c0c701b9 0x9722b7c33706d6 0xac41b34587856a 0xb5c1c9834a8ca3)) (q (w 0x7f2335c4a50932 0xd2a0ecc0c903b2 0x18ac331839f05d2 0x126c25c809a8e17) (w 0x4d609a87328137 0x2a0b1c13702c5 0x202e02687cd813e 0x1f320b1c20502c5))) (q (q (w 0x4d44058163029a 0x1e8c12181c3049e 0x169408685c6826b 0x74411883d4821b) (w 0xc3618683e682c7 0xe641ec853d0c39 0x324065809a87ab 0x1af413e409b818e)) (q (w 0x120229ec26d03a2 0xf3c23d45958b2a 0xf4434346bd88be 0xb8c1ed47a3879e) (w 0xdd430647cd87be 0x1f3416b480b8b86 0x12d624d84b4901b 0x22c079c0c701e5)))) (q (q (q (w 0xa0c13381a2901f 0x1fbc36c428384fe 0x5260a4842904e6 0xe923f7c4190891) (w 0x1c421d2c4b70a9a 0x1c460ef81e10026 0x9723cec22f0f39 0x31c0fd4811852a)) (q (w 0xf2c038481383a2 0x51436c407188b6 0x205e22d8634902b 0x1a1a40cc4c501b9) (w 0x114c270481b8826 0x207e15882c2903b 0xda2410c0c701ed 0xd1422b4823818e))) (q (q (w 0x209e0648364904b 0x561a580150135 0x26e1e5879506d1 0x185a0aec15d07e1) (w 0x187e31186410c3e 0x12d402348298a0e 0xadc0658578808f 0x15e63568812896b)) (q (w 0x1e5431d85290901 0x1ab61e580c704da 0x7840fd806f0e21 0x1bf40a581d1102a) (w 0x140422d82310dce 0x1664315859f0962 0x1b1a37ec26d102e 0x1e5404d863b07fa))))) (q (q (q (q (w 0x31c13686ad0796 0x20ae09481e68d5b 0x1e260a280c70f11 0x14a2416c0ab01c9) (w 0x19c4294c6390c76 0x1d4a31cc26d018e 0x159c270463b8d8a 0x1d4c31d859b08a2)) (q (w 0x1362270c2b10842 0xf2c41144d984da 0xf34213847a9047 0x30404180dc879b) (w 0xf3c1e88526905f 0x1141644831893e 0x20ce22d87528593 0x10ca41ac2e30871))) (q (q (w 0x139241bc46505c6 0x18d2134c26f04d2 0x15ae210826f8ad6 0x11d231ac33d0e15) (w 0x100223ac48f0772 0x10843a9870b8896 0x20ee065849e9073 0x77a25ac14b0969)) (q (w 0x12c413e86d902a6 0xf620a9c5110a02 0xee01d83490582 0x6ba160c11d1059) (w 0xbf421b41af822e 0x32c25242fd860a 0x20b624c834a8693 0x137e26f8551074d)))) (q (q (q (w 0xc6a3f1c2530fc5 0x48c2f1431b8916 0x20fe136847c907b 0x210600882bf0931) (w 0xc0400882bf0dc1 0x18741c0836701ba 0xcf41a6834f05ce 0xe061fe8480857f)) (q (w 0xb5a370c0910bb5 0xf3c1e8845b0c6a 0x51436784989087 0x972367c8410562) (w 0x161212ec297055e 0x694271400d801a 0x4ac11681e6834b 0x11fe138847e8b0b))) (q (q (w 0x21060e8812b027d 0x12dc28c82af0531 0xb9c1d3854d0aa2 0x6b40d384e2896f) (w 0xe7c1c98526834f 0x6960d581a48a33 0x6ae30283b90b9d 0x6940c6804702b1)) (q (w 0x5040ab849f09c6 0xd3c17384988283 0x200c2fa418d869a 0xacc12e41a58b96) (w 0xbac41a425d852a 0xbf617e837f09be 0x1266095823903cd 0x51440a84790809)))))) (q (q (q (q (q (w 0x15360a281fc88f3 0x10121bfc37f074d 0xc442204551828a 0x157e064855e8b97) (w 0xb7a21cc1b10871 0x16d21dbc3b70756 0x49c2e946558caa 0x107c2234835823a)) (q (w 0x20f641e85c6908b 0x10d2370c6e10b69 0x9c1b348478af6 0x1c440bb827c804f) (w 0x8b4272417783be 0xacc1b347118446 0x1cfe18a873e8567 0x1c042d980970b71))) (q (q (w 0xace06582b29093 0x169234fc69f0b8d 0x5d208dc5c70236 0x7160b381bd038a) (w 0x1bfa0c6c0170319 0x1afc2d946ff822e 0xd3c0c681e28d7f 0x6360c681e69097)) (q (w 0x79e1f882210d91 0x4dc10181c302d9 0x80e14b88108387 0x16d20f3c1e703e9) (w 0x109423e46c9818e 0x25c34f80e29023 0x5ec0ef484d80fa 0x26424f851882f7)))) (q (q (q (w 0x213e1a7834b010e 0x10aa026c04d0015 0x22c2da442b865a 0x197e32f865090a3) (w 0x902428c8510b8d 0x85c0ca824182fa 0x186c391846908ca 0x137a429c45b0732)) (q (w 0xe6c332485585ce 0x20e2332c33d0a2a 0x150c36e857d0b3a 0x1ff624387fc90af) (w 0x214a074c37b01d1 0x1674234867101f2 0x1ddc29f86dd0c56 0xf2c1cc86d70c3a))) (q (q (w 0x1e6a07cc45b067a 0x1c5c319479b8a46 0x1e3238bc33d069e 0x1c743aa47838f06) (w 0x1e5430e471d820e 0x1b7415f47558796 0x13e427f86630986 0x11a411081ee90a7)) (q (w 0x65c125868490b3 0x17c125c16902da 0x9b425f4685826e 0xe6403844bf820e) (w 0x13602a804c80e3 0xd1c1f9870507e1 0x15609b852b015a 0x17c1bd818108b1))))) (q (q (q (q (w 0x4dc125405580aa 0x13604f804d015b 0x20642a3405580aa 0x6062428458813f) (w 0xfcc1f880230e09 0x92e09b802383e6 0x52c1004705868e 0xe6438f4201856e)) (q (w 0xfc414f841c9033 0x7bc42ec3f310b7 0x79a42fc13700ca 0x198c315834d00fa) (w 0x116c1e5861b0b32 0x79e1cc833d04da 0x170240dc4111035 0x217c09b85c503ce))) (q (q (w 0x53412d81ee83cf 0x2cc005805102d2 0x31c38e85d30146 0x2ce03e833d0c26) (w 0x1d522d8c05d0b61 0x79c059871d818e 0x2ce295885f026e 0x1a6c22d859110b1)) (q (w 0x17142e08399069a 0x14ac03e885f026e 0xe8408280d883cf 0x2c2d680a30ba6) (w 0xd4028805700ba 0x184c2fe80c70386 0x202206cc07d067a 0x175c0e186190dc6)))) (q (q (q (w 0xe641cd860109d2 0x70c08985b089d3 0x3e41e586010eee 0x36427480c7067a) (w 0x217c29580b303ce 0x2ce3828055067a 0x1bb206cc4870ed1 0x42c2e083cb0736)) (q (w 0x94c35f85bb04da 0x7bc2d0852b0442 0x12fc2fe40f9826e 0x28c11082530ba6) (w 0x31c29581ef00fa 0x1732051c1370016 0xe6c3cb87e30dca 0x1b942d1410b8716))) (q (q (w 0x70e08481130fc6 0x31c0e183cb0eed 0x3e4051871d0216 0x14402b805d01b2) (w 0xcf438280b3015a 0x36442f405580aa 0x15602a85da8167 0x152085c4870ff1)) (q (w 0x1d2202ac5db0416 0x150c36e857d0b3a 0xad41e8842706c6 0x79e1bc87608387) (w 0x1162125c20b0495 0x1cfc223439b86f6 0xa3c0cf819b02d6 0x15f440e81fa897f))))))) (q (q (q (q (q (q (w 0x19442a385430a02 0x19c436186f089d3 0xaea157c3d1055e 0x16c616882d50616) (w 0x7ec27f86dd0ca1 0x186613681d1067a 0x5de28884b102ed 0x213c37583930405)) (q (w 0xabc0bb853b0b26 0x9b430c80cb0192 0xabe0e88231067a 0x1b740f084b50fcd) (w 0x13fc34888430afa 0x7ec2a584f909fa 0x12d60e8823104da 0x188c261869b057d))) (q (q (w 0xbdc15fc4ed09e6 0x15437e85e48d7f 0x24406386be8d87 0x179c24886c28d7f) (w 0x1b8e04b86648d87 0x74437486950f39 0x1b0e36185e28d2b 0x1eec01481770b3d)) (q (w 0x7440b1875504da 0xe6411884a1010e 0x1b0c02a81510943 0xc5c1a546c38bce) (w 0x7e40df84e70406 0x198c2ce822d0446 0x14fc36e81770a02 0x70c06480cb0a8e)))) (q (q (q (w 0xcf4136809b0e52 0xac402a81d102a2 0x178c24a85dc8137 0x1d043f0847c837f) (w 0xf3c2c486350b3a 0x1d2c29f86dd07a2 0x108432884e10562 0x11f218bc45b067a)) (q (w 0x1a84320840503ee 0x324101834f0a62 0xac418b83d1079e 0x116c19e842109c2) (w 0x6fe36181be8dcb 0x213c426879b0a6d 0x32406582030dca 0xac418b83d1079e))) (q (q (w 0x1b9622d833d09c2 0x1ba61cf83930d0d 0x1792376c6c30bb9 0x10bc37747058926) (w 0xe6419e845b0fea 0x46426784e4885f 0x9c429f832908da 0x18743bb83d504e6)) (q (w 0x198c41643d58a96 0xf6431785590822 0x156421783d888db 0xd3429886630c82) (w 0xf52217c399067a 0x12bc1e58399067a 0x10843f243d583a2 0x11b41e583290232))))) (q (q (q (q (w 0xf540658003099a 0x10bc25780870132 0x744038845b0796 0x15419e83990bca) (w 0x124c0df86c30007 0xc2208cc5e70dda 0x138415886170896 0xf5621083cb0613)) (q (w 0xf2c217446d867a 0x133604885e5085f 0x1bb424981190bce 0x1eea08cc1bf00aa) (w 0x11120dfc6eb0c86 0x1fd423283d9083e 0x79a1ecc45b0796 0x31c25a44458426))) (q (q (w 0x133e1bb878a896b 0x1afa2a5c4450b69 0x1b0e2ee862f8462 0x1bae2f380550a96) (w 0x464376c2130ff1 0x15437e85c28e53 0x1fe42dd47298e52 0x4640a887290bd6)) (q (w 0x1bb42e246eb8dd6 0x1b0c375c1190dd6 0xb9c1bf46c380aa 0x1c7c38b80f30aa6) (w 0x204c135827b09ce 0x8bc116822310a6 0x1b0c30080c70d7e 0xcf41e986eb0122)))) (q (q (q (w 0x84c1cd437f80aa 0x154c15786048aa7 0x46425081510b82 0x16d2157c15100aa) (w 0x12d415744a18aa6 0x17e2157c37f00aa 0x17ac2dd839b00e2 0xabc2fe811902a2)) (q (w 0xf2c36b44b586fe 0x12d404886c3818e 0x15415785fd0732 0x26c30442af86fe) (w 0x184c08c85c50aa6 0x12d6157860106fe 0x8b4111826b0afd 0x18a438f8301078e))) (q (q (w 0x31c26d80f30d7e 0x180425a8091022a 0xcf41bf82af0c26 0x914148426b80aa) (w 0xdf422c4245823a 0xc062a585e2855f 0xc0403884a10bbd 0x2f437243018232)) (q (w 0x16d43d88611062e 0x1541358301041e 0xdfe3278458862f 0x9ac1078119062e) (w 0x9ac13c8002862f 0xa32001c3170602 0x88411e8265107a 0x31c42986bf03f6)))))) (q (q (q (q (q (w 0x9ac107811903a2 0xc0602a80030122 0xc5e13281030519 0x72c1ec44a18442) (w 0x15642988641099a 0xd3434d85910cc6 0xc0419e80910732 0x9ac08c80550006)) (q (w 0x47425f82448007 0x1cf42a185d70a46 0x18540e582b10c2e 0x1ec430983cb08da) (w 0xcf42e285530c12 0x9ac107811900aa 0x128417b40038006 0x131425888130fba))) (q (q (w 0x916107853b0a02 0x31c09482bf0e1d 0xd3c14983f303a2 0x9ac08c833d048a) (w 0xe02a80030122 0xb1208cc2b70b0d 0x1404291813f001e 0x14ec29b822d0446)) (q (w 0x74434c834f0f32 0xf3c22f84e0827f 0x32c064813f0406 0xac421081c309d2) (w 0x212a122c26d067a 0xa02135c6910cc6 0x13420dac117036a 0x4bc1c680f1098e)))) (q (q (q (w 0x324039822d0446 0x7840f1834d0002 0x744348866304d6 0xb5a000c33d0d2a) (w 0x10ca039c7e7063e 0xbac17182c30a42 0x1f9c10182d70696 0xac421084e90196)) (q (w 0x9b402a833d010e 0x3c633183cf07a2 0xd3c1a6829509bd 0x118c19e866301e2) (w 0x3c61e783d10006 0x80c1618073027d 0x7ec2af82b306c2 0x3c427c851f0a7e))) (q (q (w 0x74419e83d1079e 0x12da039c26d00aa 0xd3c1a68367002e 0x198c36e879d03c6) (w 0x7ec27c84ff0d22 0x1872078c1d1067a 0x199c0da412f8a4a 0x3720dac329022e)) (q (w 0x31425e853f004e 0xd3c42a834c804f 0x52c15b871a8567 0xf3c13680f08297) (w 0x198c0c6834081e3 0x12c417b418d8d22 0x1874097827b0a8e 0x31c0e8809101e6))))) (q (q (q (q (w 0x1e7427787dc84f7 0x178a16bc1d1020e 0xbae00182e3890e 0x1ce02a809700e5) (w 0xbaa180c0c701e1 0x12142f243418796 0x1f142ee43678006 0x122430e85470a02)) (q (w 0xf6602a83410006 0x12861b3846d05d5 0x12d63bd826b0b31 0x12de13681d1067a) (w 0x46c07484a10bbd 0xd041098367036a 0xbac37183d9017a 0x17742da826d00aa))) (q (q (w 0xd0413d80030912 0x6d6001872500aa 0x1a7c07283790bc5 0x16d404b807d0426) (w 0xf2c30c82eb817a 0x181a1a0c0550122 0x84c2a983678302 0xc1a0864f0b6a)) (q (w 0xf2c02a8091036a 0xd2c18f84de8683 0xf66298851d0586 0x1ce1a083cb00e5) (w 0x1a7c30281ab07cd 0x1cc32785b50aa6 0x6d400183c50796 0x1ce02a80970122)))) (q (q (q (w 0x74413682eb025d 0x1ce03980550122 0x1ca0d5c4210611 0x154c2ef40738136) (w 0x2442da8073036a 0x80c09f407380aa 0xbae3278366827f 0x32c0648361027d)) (q (w 0xcf41e883cf01e2 0x1cc001846300aa 0x120c1fd86e68613 0x117c280859d08ae) (w 0x4fc2a3853f0dba 0x32415881c30de2 0xbac184812f0196 0x84c2a981d104da))) (q (q (w 0xc02a833d01a6 0x4fe2da8073036a 0x70e296815f0f69 0x15409f830104f5) (w 0x4fe001807308c6 0xe04378409b8136 0x13e429f85990dce 0xf2c03981510002)) (q (w 0x1d54065826d0136 0x36a04dc055027e 0xc240d5413f8976 0xcf41ea809b067a) (w 0x16642b542eb8136 0x3241b0826b0aca 0x118c19e80f10196 0x74404d80730006))))))))) (q (q (q (q (q (q (q (q (w 0xe175826d00aa 0x4bc06580c90969 0x26c039833d0006 0xbac136805503a2) (w 0x32c06484b68007 0xbac00183cb0eaa 0xe02a80730136 0x1792039c2130b69)) (q (w 0x6d41ea85dd1006 0x15439e85c7067a 0xe6c2ef409b8562 0x17ac04d85b5025f) (w 0x178a04dc1b502a2 0x1fe42fe42eb8f62 0x16d40a885eb05d6 0x5a204dc1b50136))) (q (q (w 0x19fc09e80350252 0x131425881fd01ba 0xcf41b285470a02 0xf2c06381d10122) (w 0x12c433782f682d3 0x1b5c1b2838b0a8e 0x24419e83cb0603 0x24419e83008683)) (q (w 0x5a43ed83408603 0xddc2ef416982a2 0x204a1a0c4590bc6 0x214c26d8221062e) (w 0x6d41a082b10d7e 0xc5e02a80c70122 0x1afc1a0c38b0cdd 0x17f43b485f9082a)))) (q (q (q (w 0x26c0b48091062e 0x177202ac055036a 0x16da02ac055041e 0xd3204dc5ed0736) (w 0x13cc367869b072e 0x74419e81e10f32 0x6d6096884082d3 0x88414581a102ae)) (q (w 0x1b54132827102d2 0x13e426b853f102a 0xcf406480cb04d6 0x3920b4c14503a2) (w 0x21242e7837b0cee 0x13dc40a426b80fa 0xa3401a826502b6 0x1aac08e80e30342))) (q (q (w 0x25c13582590b6a 0x1be405e816900fa 0xcf41e5809b028a 0x52a04dc1d103b6) (w 0x26c1bf40e38196 0x200c2e4409b80aa 0xec0ac411d8bde 0x38c13881b503c6)) (q (w 0x4740a2881503b2 0x12c433185230aae 0x150c311850109ba 0x1cf436a85470a7e) (w 0x74419e83cb07aa 0x11e41b1403b8562 0x47631286230d42 0x52e0f083410699))))) (q (q (q (q (w 0xd42e9880102b5 0x25c03e884d0f4e 0x13b4298814b0b6a 0x1c6c05e811d09aa) (w 0xac401d85d9028a 0x74402a833d0136 0x26e34b834c8077 0x177401d82110b69)) (q (w 0x16d4108812e8077 0x17941ea85e28297 0xcf43b1845906f2 0x94c2ed415b8422) (w 0x52c2da815b02d3 0xee39285dd0076 0xc020a5c11309e1 0x21120adc3cb018e))) (q (q (w 0x169c20081cf0672 0x12ec22985f10296 0x51407b86f9095a 0x1fac2a1414b818e) (w 0x31c37c861d08a6 0x9ae19e852f028a 0x153204fc09f0c39 0x24406381d110a6)) (q (w 0x1e243238474862f 0xd0623185f10e02 0x56a1b3c3830be1 0x14d20adc03b0912) (w 0x1d8c1f783f104ae 0x52a1bfc41904af 0xcf413580c70a26 0x1f4076414b8796)))) (q (q (q (w 0x94c18387a90716 0xec1e584890296 0x52e02a85d902b6 0x1542ec83170075) (w 0x9ae10385da82b7 0xd9a18bc4890ed2 0x177a1a0c33d0682 0x94c3b185e50f12)) (q (w 0x12242f183170682 0x17640ad814b0076 0x214c0fe403b80aa 0x177202ac0c703a2) (w 0x24402a403b8076 0xafc0aa867e80ab 0x15604880c700aa 0x17ac204837f0b85))) (q (q (w 0x1224103820f0422 0x4bc20385e48297 0x11642da837b004a 0x122401d83470296) (w 0x17d403285f0825f 0x191c12b414b8be6 0x118c20480550bea 0x55610782070912)) (q (w 0xfe41fa87b30fe5 0x214c40981fd08ee 0x31c04881d10602 0x81c10781550bd2) (w 0x203a0aac489067a 0x52c0d283cb0212 0xf2c308414b8912 0x1f430380ed06ee)))))) (q (q (q (q (q (w 0x1e5c0f887630716 0x122422c814b04a6 0x554204840b00aa 0xa3408184da80ab) (w 0x7f4110826507f2 0x214c15f81e11026 0x55404880c703a2 0x3b601d812f0912)) (q (w 0x3b42ec87ed0bb5 0xec097815500aa 0x4e41f9403b8bba 0x167c41c4055854a) (w 0x1a84320883881db 0x52e19b87ee825f 0x5560ce81970885 0x121420c81830ec5))) (q (q (w 0x60e08385d282b7 0x7e40ec826709a5 0x4ac0968501102a 0xcf41a6809b0a76) (w 0x1a2a04dc14503a2 0x20c41b141978562 0x13143118027105e 0xcf429d85310cc6)) (q (w 0xe5c1c68580804f 0x6761e584ab0b0a 0x6740f0844f0799 0x6962c281d2833b) (w 0x74e20d83c108dd 0x884239838b0135 0x14243e0409b8076 0x32c06481b1031a)))) (q (q (q (w 0x26c2f281b10a7a 0x17640ad803b067a 0x63602d85a48137 0x205412bc4fb0ef5) (w 0x50215fc26d054b 0x1024071881509ee 0x7440ee822d0446 0x11840da81de8283)) (q (w 0x189432084210d22 0x9f406585070a12 0x74413681410a7a 0xec19e85e50362) (w 0x176404880870132 0x12a204dc15b0136 0x1654285859907ae 0x6c420484210ef6))) (q (q (w 0xec15f85e48283 0x105a0eec5d90796 0x1f2421a822385ca 0x121c0ee85e2845b) (w 0x26e2ed815b0136 0xf620eec24d08e5 0x19bc0ce424d8406 0x12c42ce81dd0316)) (q (w 0x12ac2a386dd0716 0xf2c19e82b10c2e 0xafe20683d4833b 0x17520cec19d0075) (w 0xcf4371819d057e 0x1614116419d8076 0x14ec29b84b10af6 0x6742f1422d8362))))) (q (q (q (q (w 0xf3c11682b2833b 0xf3c3bc422d87a2 0x18fc0d283a709da 0x127c01387110a9e) (w 0x30414a82970946 0x62c18e80d1018a 0x77420582b1008a 0xec231833d0b86)) (q (w 0x8b40d5402781ea 0x118c013840d0842 0x3d41dc833d0076 0x1ee42a3402787a6) (w 0x34630b81d1028a 0xde408f83e7078a 0xcf401d83b9004e 0x474276879c804f))) (q (q (w 0x175420582b103a2 0x1034122418b867a 0xec0ce80270316 0x62e206846c804f) (w 0x178a0cec0e30499 0x6962f2818b8316 0x3441dc811f0b05 0xf3c0ce40d18baa)) (q (w 0x6ac0e8811d07a2 0xde4068840d0562 0x21c0d283d30dc2 0x118c19e8027012e) (w 0x62a013c5d90076 0x108c3ae40d1890e 0x179208ec3190606 0x176c2ec802701a2)))) (q (q (q (w 0x772013c15b0136 0x84c074409b8772 0x3a624884ce81a3 0x1a1208fc48b0295) (w 0xe8424e414b8412 0x67606582008317 0x6aa0d2c40709c1 0xcfc33541ab880e)) (q (w 0x97c05b81f08403 0x121c1b684588413 0x2ce10580b2845b 0x7c2122c0450a05) (w 0x1c22054c25f0152 0x103c423424d867a 0x160a14ac3f10a1a 0x214c0ff42978206))) (q (q (w 0xec063826d028a 0xafe106839a8567 0x1064242825f08e1 0x199432787b684bf) (w 0x121415f825f0b66 0x97e01382b30076 0x50619e83cb0281 0x33c2cf84530e05)) (q (w 0x14ca067c4210ef6 0x11c4239840f0716 0x7a414a827c85cb 0x193c22c82e50442) (w 0x10240d884210282 0x9b419e82bf0b86 0x9c159825f0076 0x170c0a085c083d3))))))) (q (q (q (q (q (q (w 0x50433285d4852b 0x83405485e304da 0x97c0f48487052a 0x9c159803b04da) (w 0x5061a380248153 0xafa054c0a90bbd 0x2a42ec41e9890a 0x1e3412e834e8153)) (q (w 0x198c31286230abe 0x27c25e84bb079e 0x11413680c7048a 0x502022c03b067a) (w 0x88c21b409f857a 0xd4429b857b086a 0x9f4140823301f6 0x3ec351850881f7))) (q (q (w 0x5060cb861081f7 0xd42111c1970075 0x198c2ba80fb05fa 0x3242b286a10406) (w 0x108412a8405079e 0x514158819d0f02 0x103408e822301f7 0x118c04f81410362)) (q (w 0x50601d826d067a 0x10340d8811d01f5 0x3ee136833d0b86 0x3ec08ec20d0ff1) (w 0x5041e98487013e 0x1764022803b08c6 0x9ea022c0270152 0x176c063875501e2)))) (q (q (q (w 0x1b5204fc03b08c6 0x13e429f86d907f2 0x54419e80030002 0xec3aa80cb04da) (w 0x1cc17184588003 0x11404f80010c9e 0x2f408d80d08003 0x15741b285150dfe)) (q (w 0x12042cd859d0a82 0x6041e585f50a5e 0x17c410985f70cfa 0x9b404f80010b72) (w 0x54401d833d08c6 0x15c0514001808a 0x82c06c80ad00a2 0x92c063803b0eaa))) (q (q (w 0x14407c4057868e 0x82c056805d00be 0x1342de405d87a6 0x1702026c20b00ba) (w 0x116424386050296 0x82c02b804d0c9e 0x1792000c0450002 0x101c1a382bd004a)) (q (w 0x11401d80030002 0xe32684028003 0x11608781150b65 0x31c3c184530e35) (w 0x16d438e803a809b 0xfdc28540578bc6 0x16c081857709b2 0x39c072868b006a))))) (q (q (q (q (w 0x8341bd8755017a 0x1f42ec826d0796 0x9c2f1803b03d2 0x177a02bc0570002) (w 0x15c2f185d90446 0x4340885080af 0x121c08e802700ae 0x7e2013c02700ae)) (q (w 0x15e13684290d4a 0x202dc71102ed 0x1d5434f405d8dc2 0x2f43a1803b012e) (w 0x9c109805f01ce 0x1741bd800100fa 0x9b43b9836480e7 0x1cc2f985f50796))) (q (q (w 0x17c24280e7017a 0x1f419e855306f6 0x9c02e82130002 0x16c2a3405f8076) (w 0x18441e586d500ae 0x15e0e880e304da 0x201c3c084070611 0x38c251802500ae)) (q (w 0x54419e83470562 0x404c8087004e 0x177c01d826d03a2 0x84c08585db00be) (w 0x14aa01dc02700ba 0xec000807d0416 0x3f406d4001804e 0x36a013c3450182)))) (q (q (q (w 0x294347403b8966 0x16e17d83de80af 0x139202ec19902e9 0x1fa202fc2270472) (w 0x4ac2694073818e 0x1e5427d86a6813f 0x28e1e5826d0f8a 0xd9204fc1d1013d)) (q (w 0x12e404e40a58686 0xd14413409d8936 0xf7c1e485048153 0x1a403640ad8f9a) (w 0x1b6065814280d3 0x17c04280930945 0x2f6106845880bf 0x1e3a060c3ad06ad))) (q (q (w 0x1a3a068c0db09de 0x1a4c06d40d980fa 0x74406381090112 0x39e1df87a081cb) (w 0x1064402835307dd 0x3e607b813e81e3 0x1c6c0fe84510005 0x2f61ba80bc8007)) (q (w 0x13602684550005 0x13207dc3b30c6d 0x1360a282b1018e 0x126005804900d1) (w 0x1a61b5832b07c9 0x3f61b5833107c9 0x1f2a085c6611025 0x1a243eb411d86ea)))))) (q (q (q (q (q (w 0x4fe1d984728257 0x181a0a0c1030ead 0x17b20a1c40b0812 0x52e0a185ef080e) (w 0x1320bbc4550ca1 0x43c2e3404d8816 0x69422681aa8303 0xa841b983568333)) (q (w 0x6960a2812e833b 0x16a054c0a90691 0x176a02dc6410c46 0x2c42ed41ab840a) (w 0xcd419782de8163 0x7e6081828e83d3 0xf7c1ed8391038d 0x80e21086bc838f))) (q (q (w 0x176a102c0130139 0x32441d4135826a 0xb0c008829a841b 0x8242ed4011858e) (w 0x88e06387928413 0x8ce04680810949 0x92e228835f07fd 0xb3a0aac1550d51)) (q (w 0xb7a12ac2d50062 0xadc1b4406980d2 0x7dc20240c5818a 0x3ea0fbc6a10e96) (w 0x4dc2ed425d8916 0x97e1f081b6826f 0x1154125864d03f5 0x1ab43ca87748497)))) (q (q (q (w 0x1e4213dc3cb018e 0x190c3b641238246 0x14641ca809c852b 0xf7a04ec49f0a4e) (w 0x87403b429b822e 0x17841d585690712 0x41d583e708e6 0x876203881e80ef)) (q (w 0x636075818d0bbd 0x66209cc1390e65 0x74408542b38796 0xe8419e871e8217) (w 0xb0e249839a857f 0x1da2163c27108c1 0x1e32171c495041e 0x16400f42e58e32))) (q (q (w 0x16611a8268803f 0x128a134c1d10f5d 0x69217dc083011e 0x15f407641a58812) (w 0xd5a076c4fd0a02 0xdc41ab42fd876a 0xbc617886cc8603 0xbda184c0af06b5)) (q (w 0x1caa172c33d05ca 0x19a218bc0c7028a 0xac400143198462 0x1e40804003828a) (w 0xa8c184407580ea 0x41c04486f480f3 0xc1423e410183a2 0xa4320809d0ce2))))) (q (q (q (q (w 0xe8c2838013010a 0x9fc18c86f50f5a 0x116c0e886bb0de6 0x4e11b826d0202) (w 0xf0a014c3b506b1 0x165a042c2d905ba 0x1dfc32c42a38796 0xa7415086cc85b3)) (q (w 0x67e0cf8174853b 0x102442b80ed0fbd 0x51406742dd828a 0x2ea067c40904da) (w 0x159c2654005800a 0x6240cf40bb8a02 0x62610d8449088e 0x166a0cfc3990499))) (q (q (w 0x2ee23e859f0176 0xf2c06385290c35 0x70432e8762849b 0xf401c849e8383) (w 0x1a84320826e8073 0xca41ee403d8842 0x70624681c084df 0x2a033c18700cd)) (q (w 0x2d431e41878faa 0x160048004816b 0xa02004c26d035d 0xf2c02d41af84da) (w 0x86c0bf805c80b7 0x5fe08786f680bb 0x16fa184c72f0e69 0x42f043198002)))) (q (q (q (w 0x43608685e2863b 0x25e25780970315 0x6320c5c2170481 0x5e4233418d8c96) (w 0x7fa0bcc23504fa 0x90619e80c70dbe 0x4fa07ec3b101f9 0x83c34e413f890e)) (q (w 0xbf61b682fc8653 0x622197c3710f85 0x8f404b405d80ba 0x6262468636812f) (w 0x3e214ec3710539 0x102c00140f9818e 0x636069818c8007 0x179a045c08b057d))) (q (q (w 0x5c413142bf8002 0x3542a0836482e3 0x10843a986590b36 0x8f432240d58796) (w 0x3ac00d800a84c7 0x18942a6401b805a 0x164140433583a2 0x18cc17d81a30506)) (q (w 0xde2628511006e 0x1660c981950809 0x13a20d1c337065d 0x2ea125c26d0496) (w 0x1e12140c1450842 0xff433642838752 0x13142b0805a85f7 0x8340d3405b8976)))))))) (q (q (q (q (q (q (q (w 0x55c0d98046834f 0xf2c16e404782b2 0x4540614157818e 0x8940eb87ac841b) (w 0x188c39b81fa85bb 0x5843c341fb8c4a 0xbce17982f90fa6 0x262cf85110011)) (q (w 0x114c22a865f0ae1 0xcf41a542f98006 0x243dd433f8732 0xd0613687d08013) (w 0xa3a0a7c02f029d 0xd0e249828d0ece 0xba2127c24f0bb5 0xd540fa42e785ce))) (q (q (w 0x1a1c408858e83eb 0xba630d847d060a 0x1db418284310b1d 0x164c30d847d04fa) (w 0x1a4425886410a12 0xb0c2ef427d89da 0x1872161c2110bca 0x17842cd8541018e)) (q (w 0x178c1e585e70c36 0x94c0e08290860b 0xd0c1328304868b 0x16d41038493068a) (w 0x177c3b7837706e2 0xff44114305840e 0x176c18285e48687 0xa0c16f43058586)))) (q (q (q (w 0xca40cd84a68507 0x86c02e82cd0d52 0x72c22c828f0522 0x1b0a02ec493041e) (w 0xafc0cdc0910732 0x1e7a194c5e10437 0xa8435986c10042 0x76c194834586e2)) (q (w 0x177c18285e500ba 0x1f4a02ec2c30b6a 0xcdc34682750062 0xddc19b832f0653) (w 0x24436b432f81d2 0xfac1c583c50bc2 0x3a41bb8493066e 0x178c249832f018e))) (q (q (w 0xc142f2805d0b6a 0x56a02ec5df0586 0x31c38f415b83b6 0x40c0488399067a) (w 0xe8441e43058bc2 0x244197c33d0e3e 0xc142f080c70206 0x56c0ed83450bce)) (q (w 0x182a0adc05d0bbe 0xc1608180c70116 0x8f4182839d0545 0x66c41e43058206) (w 0x67a0cdc3050bc2 0x10ac221419f8796 0xb8c0cd43058892 0x66e249820f0ee2))))) (q (q (q (q (w 0x112418282cd02a9 0x66c2f384190396 0x56c107845900ba 0xb0c2da84930bbe) (w 0x1f411087a882ab 0x56e1cc819f0546 0x16fc18c864f0bce 0x124c2de87710ede)) (q (w 0x1f4197419b840e 0x174a166c10303e2 0x31c16682510116 0x194081819b02b6) (w 0x1dc42f082070bce 0x982045c2070926 0x9941e58777089a 0xa2c1c580c70c16))) (q (q (w 0x94c0e083070002 0x124c3b880650116 0x40c2ed819b040e 0x554161805d0bbe) (w 0xae4167405d8bca 0x5560ea88248117 0x56e1f4838507d5 0x66e1cc839d0ba1)) (q (w 0x1fd20e0c0010ba1 0xf1c05241d58842 0x81e118878e814b 0x752129c26705b9) (w 0x17920eac5890c82 0x1eb2130c21303ce 0x543fb42678206 0x166411886630eaa)))) (q (q (q (w 0xe6419e87bb037e 0x54e0e88152802b 0x91612287130591 0x806041808f0401) (w 0x1f12080c22f0201 0x17e215cc45b0fe2 0x164c0bc42c980ba 0x1a44258827d0a12)) (q (w 0x8c417b839f0726 0x1e3a0bcc26d08b6 0x22411e84670cb6 0x8ec0bd846684fb) (w 0x82e10585da82f7 0x1772059c0b30bb5 0x1bf405942cd85c6 0x17942f382cd05bb))) (q (q (w 0x95c3e342f78bbe 0x18342fd85bf04da 0x154c2ed80010ffe 0x177c17183770ce6) (w 0x95e1e282f7090e 0x70c19483e30c6d 0x70e248837700ca 0x16ea17bc45b0ca5)) (q (w 0x8842f082f705ca 0x7140b3821f0342 0x179c222840f07da 0x1f4c33985db0386) (w 0x1442968033055a 0x1741bb849102e6 0x11220b9c257085a 0xb7c1c3817302ba)))))) (q (q (q (q (q (w 0x95c248833700ca 0xddc02887d3053e 0xa5423d415d84ae 0x19cc2ed83c508b6) (w 0x95c24881c30bce 0x3cc2fd417386ee 0x1ec03e81730b76 0x2c16f8387019a)) (q (w 0x1e1c20f840f05ea 0xb3c00e81610eb6 0xf140ae82750a5a 0xcdc216805d088a) (w 0xddc12b849100ca 0x14b40b0875a803b 0xb7a03dc30f0626 0x40c1f5815b05e6))) (q (q (w 0x19403d8337003a 0x7612b849106ee 0x68c13a805106b9 0x762ef8257003a) (w 0x1462ef84630539 0x3f4034407b885a 0x179c24383b300ee 0xddc00e807b00d3)) (q (w 0x1bb418c407b8bbe 0xb742ef40cd890e 0x1ee03d80cd0bce 0x1ee03d82cd0bbd) (w 0x3ce2ff84450b75 0x3342f382310b19 0x179c00985b2819b 0xe2c06683b3076a)))) (q (q (q (w 0x40c1f285db04da 0x124407483370ce6 0x1ec07982610b86 0x177c1bb82e3003a) (w 0x1ee1d483568027 0x4a03bc48700ed 0x99a066c5e70c5e 0x1ff41f380c70442)) (q (w 0x74408081c10772 0x74066848704da 0xb3400985df06ee 0x2ce2ef80b30bbe) (w 0x1782066c26d04d1 0x14602880b38166 0x3ce08185490de5 0xd420785cb0a59))) (q (q (w 0x130c2c980d708d6 0x22413184f30962 0x1f6c16f81d1047a 0xea42ed80f30b9a) (w 0x3f4081838b076a 0x1d8419b856f0ce6 0x116c028849101d2 0xddc00982e302a2)) (q (w 0x1a400e85df0166 0x177c1bb801d0166 0xcf406a842e8027 0x179a00ec45b0732) (w 0x176a028c0010e9e 0x1b6c419406984a2 0x4620880108167 0xb6205ec0bd0bb5))))) (q (q (q (q (w 0x3561e580c70212 0x35e198832b0505 0x1ac205bc0b70bb5 0x176a079c8330c86) (w 0x7cc2ed40fd8262 0x4c60f885da8203 0x176a0adc2430bb5 0x7ac2ed40a7814e)) (q (w 0x5860f685da82bb 0x8520b9c2490bb5 0x76c09d41a383b6 0x70e12d85da8277) (w 0x176a0e2c7650bb5 0x156c2ed41eb8e9a 0x2e605c85da83db 0x176a0f8c31b0bb5))) (q (q (w 0x7bc2ed41f38fb2 0x8563cb85da83df 0x176a011c0230bb5 0x4e42ed405580aa) (w 0x87e36985da8273 0x12121c3090bb5 0x7d42ed400583b6 0x7d62b985da83b7)) (q (w 0x90a0dac2710369 0x87c16782d50062 0xa61b780288063 0xaa2097c3cb025d) (w 0x1fc01340af815e 0x1fe226817e804f 0x4ea0bfc3a508d1 0xfbc1ad8021030a)))) (q (q (q (w 0x5140b1402187e6 0x58e19982d48277 0x1c2a003c0070ebd 0x9b405d844f0ada) (w 0x2ec2be870a830b 0x1b9c210824389fa 0x9b405d424984da 0x124c08e4251828a)) (q (w 0x514121881484af 0xc2c1dd86cc8487 0xb440ce82ef0542 0x1e43ea800b009e) (w 0x13c16a82a106e6 0x1e415087d50016 0x9dc16a419d86e6 0xdcc03c818684b7))) (q (q (w 0x84c21f816a830f 0x96c0e280210aa6 0xb4401987d500f2 0xa840ce8373009e) (w 0x57c3b84033830e 0xa841f786c10876 0xce4359801900c2 0xcc15082d1059e)) (q (w 0x6600c86b2809f 0xa8415e80130041 0x106424284408027 0xb2c1888013010a) (w 0xa8402785b10576 0x4c00286b28027 0x1615083570066 0x4e16f832d0115))))))) (q (q (q (q (q (q (w 0xebc009863d0d65 0xa84002873b077a 0x4c00c81628027 0xa84002873b075e) (w 0x58421d8770800b 0x1acc12a86c107de 0x1410f80550016 0x31c06840058542)) (q (w 0x208417d88228027 0x190431183cb018e 0x161b880048033 0x8631186410cd9) (w 0x1584027c4e7038d 0x188c1e5866c80ab 0x108401040618c82 0xc9c14d40218796))) (q (q (w 0x5600a82be80f3 0x4fa042c7ff0639 0x8b41b6830d050a 0x22e18e83b3091e) (w 0xc72068c04d0c05 0x123c0a587a506da 0xedc0c4414b810a 0x1fea0a5c08b0296)) (q (w 0x4aa0afc08b076e 0x4ae04582db06da 0x16f20b0c2450bbd 0x1b2418a8161095a) (w 0xfac1e285d90526 0x1f4107828500f6 0x1eac116836d00ee 0x123c09582df08e6)))) (q (q (q (w 0xecc0a5808b010a 0x11ca03dc31d00ef 0x4ae04583b7091e 0x51c2b480a10091) (w 0x2bc176833b00ce 0x197418e836f07d6 0xedc095824704b2 0x22c0af807b024e)) (q (w 0x1782024c085091e 0x31c01d40678162 0x108412581988077 0x1c415f407b818e) (w 0x14e02985d880e3 0x11a2042c0050b79 0x4dc2ec408b8e5a 0x2be0b685d88143))) (q (q (w 0xafa093c64d0ae1 0x6ac098412b867e 0x138c04a849e8263 0x65410b818b0056) (w 0x1c9c3bb806f02fa 0x67c31887e50546 0xae1cc833d09ea 0x9ba037c0bd0bc1)) (q (w 0x66c22d83cb0c5a 0x88405e85d10b56 0x2560b485e700d2 0x25604a80bd0c15) (w 0x4de22d81d508d1 0x88404a82eb0732 0x4c43d881690bce 0xe641e5858a812b))))) (q (q (q (q (w 0x99403781478bc6 0x6ac04a812503d6 0x4c40b485e70442 0x9940a340958f62) (w 0x6ac2f281cf051e 0x4c40b485e70442 0x1bc09280950f62 0xf2c01585e080df)) (q (w 0x1bc08680bd0bc6 0x5a42f3806904f2 0x6a2015c7b10262 0xa4c035818d064a) (w 0x7b410f814300c6 0xd6400580350716 0x176401680eb000e 0x6ac1a3813506ea))) (q (q (w 0x10b417583cb0512 0x4da003c1310056 0x1a411080070336 0xbac09881690bce) (w 0x1782003c02b0e0a 0x2c403e85e3085e 0x6ac1bd877d0bce 0x1a015c0070f62)) (q (w 0xaf4161402d80ce 0x164174402b8056 0x10443d186a10c82 0x8fc1158531079e) (w 0xac40cc84070dde 0x18141d0874700a2 0xcf422d842f0ba6 0x1c33d807d057e)))) (q (q (q (w 0xae016802b0f62 0x178c15f819b0955 0x1c058867b00fa 0xb0c15887b1005a) (w 0xa6419f40078056 0xc843f386630a36 0x1d4c05982b70b32 0xe6419e82b30c76)) (q (w 0x10bc04c83cb08b6 0x1c4161402b800e 0xae3d885e30056 0x102441985450aa1) (w 0xac15f402d8842 0x14615985de8057 0x17842f384890239 0xac2f040598056))) (q (q (w 0x11c00681e28057 0x13b415b81d9036a 0x4bc01680ed09aa 0x2ec0e882b30796) (w 0x1024210814508b6 0xcc015400d8bb2 0x1f82031c051008f 0x205c41986bd07a2)) (q (w 0x792033c4210c82 0x1d2034c4690e5a 0x2ac00d80eb003e 0x8f441a85d30582) (w 0x162427680690442 0x744094813300ce 0x1e9424a83f107de 0x103c208841300c6)))))) (q (q (q (q (q (w 0xac1ba8211000e 0xd6200dc05908b6 0xa4200fc02b06ea 0x68441a85d3092a) (w 0x101c2198435064a 0xe2c00f80ab0b9e 0x119c2328221047a 0x16410885890aea)) (q (w 0xbaa00fc02b000e 0x7c32088330796 0x116c21080470036 0x15d441b401b80b2) (w 0x6b440d86870c56 0xf441e785650d42 0xac401684050ac6 0x108422d80330c0a))) (q (q (w 0x1e3a00fc1450812 0xb6348862b0116 0x7f42a883611065 0x108427c85650b32) (w 0x88401681450812 0x195400f8495051a 0x524121826504e2 0x1c10880d303a2)) (q (w 0x16422d802b06ea 0x6c2ec84090842 0x6c069800c803f 0x36003801f00b2) (w 0x342f282570055 0x6e0558028801b 0x7e02281830b81 0xa62d081150b59)))) (q (q (q (w 0xae08881170b81 0xa2022c751057d 0x18d415f40298056 0x11e002829c8057) (w 0x176202cc12d013d 0x19e22c80638426 0x1762034c0fd0bb1 0x7242ec406b8372)) (q (w 0x1c60e585d880df 0x176203ac20f0bb1 0x6f42ec407d839a 0x2560dd85d88117) (w 0x1762025c04b0bb1 0x82c2ec409f829a 0x2ee0b285d88167 0x68a075c1670bb1))) (q (q (w 0xcc2fd40fd82a2 0x18c0f3410d8bf2 0x49611b81be823b 0xb8408c4129802a) (w 0x1584095878d0186 0x20c047853b0a8e 0xcf41298819006e 0xde08a80c7071e)) (q (w 0x78a041c18f04bd 0x3e04680dd001e 0xc2047c4850d05 0x2052061c2a105e2) (w 0x1d1422c4119824e 0x4ae2428066824f 0x1162096c0a103e5 0x514124412f892e))))) (q (q (q (q (w 0xa8418041318812 0x4d600286048267 0xbc0ba8069015d 0x1242fd4069813e) (w 0x4de05087b48093 0x862034c0690175 0x5bc077845d03ae 0x3be0db84eb0992)) (q (w 0x54a0a3c31d0bcd 0x284075414b8462 0x5460c085dc829b 0x11620a9c02d0b31) (w 0x586249815f80ea 0x1e3a0b1c00d0bb9 0x14e430541658d5e 0x8c40a582fe82cf))) (q (q (w 0x8bc1a0414b84da 0x5b603a85dc82d7 0x53e05d814f015d 0x46608c844b0d8d) (w 0x13b420983030fc1 0xe8c131827d0216 0x74422d8089072a 0x13ec3ac416f847a)) (q (w 0x1e8c3f084251026 0x5d611d822907a2 0x3c1fd8155017d 0x7440fe847f02f6) (w 0x3e391862b08b6 0x128c27f86dd0189 0x13b40bd84e5017e 0x23404080190b12)))) (q (q (q (w 0x9cc1e5845b03a2 0x93200cc24d04e2 0x5ec077408d84ca 0x644348862b0102) (w 0x14f415c84f90216 0x74406387c704da 0x782040c45b0462 0x12ec348862302ee)) (q (w 0x203205fc0dd097a 0x188c2b08233014a 0x12ec262805b056e 0x46202dc0df0c42) (w 0x744158840b028a 0x316362847a814b 0x1e608b850f00f1 0x3761e588290fa1))) (q (q (w 0x43c1ce807f0cad 0x77c02f81e280ff 0x175415985ce80bf 0x178c02885e481bf) (w 0x17fc15985f881df 0x46615985e4822f 0x8f4044816f02c9 0x64c02a415588b6)) (q (w 0x8e407c8627098a 0x3940638223044e 0x8425d40558112 0x4342dd402181b6) (w 0x17ac22c848901b7 0x39615f82bd0c96 0x1084136867502d5 0x126402740e581ca)))))))))) (q (q (q (w 0x13b42ab827304e2 0x71a027c1a5054a 0x155c0fe80930152 0x6940768857009e) (w 0x13e0a2840903a2 0x18c097409381ca 0x24c2e2804f001a 0xafc15e864b0796)) (q (w 0x179407783cb00aa 0x1562448150809f 0x18e2e2800d0c01 0x1562f5805508b1) (w 0x1b40ec805900bd 0x3b4276827304e2 0x7440a281a5054a 0xf2c03180550812))) (w 0x424087864b0bca 0xafc07782bd009e 0x9f 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2072661),(1,40135530192918),(2,16174981321),(3,12953264180),(4,563003284097671185),(6,1581209),(7,567654464949233719615477110066278257860630),(8,54504919637412299927881258994663759942),(9,270245116848054292),(10,53332018733084),(12,563003283292233749),(13,123709353599129),(14,563012082338537497),(15,1008892088639037473),(16,4169401027416077549588),(17,954873084514697268),(18,139104395886792),(19,423355959105232915),(20,1008889889078911009),(21,229256362369101),(22,126038486647600382283841589),(24,7969952820925855989812),(25,14295834777),(27,4612122914324849434649),(28,1787969185918369801),(29,423376850027487252),(30,1860048775490879550),(34,186922681212953),(35,138553566339273),(36,1139534415010627648),(37,79723788034088),(38,4899282969),(39,72543814020852490462208029),(40,13422698593),(41,80274080735272),(43,1139529467276009619),(45,240188779333623717862695936008),(46,12952928328),(48,227056533905430),(50,132506252288184),(51,140751985123368),(52,56221839806623085169639464),(53,106114751782952),(55,106114751537192),(56,132504104607784),(57,1720563080653971481),(58,12953526312),(59,1139534415078629528),(60,29319919442339125969518609),(61,508963937396989977),(62,132503030603816),(63,4612122919272987500573),(64,2535578526228487984946494849622032),(65,945823066383860684443074494480),(66,1085484618385784856),(69,132503030849576),(70,105011749855257),(71,139104395952316),(74,97318524297256),(75,68725181423645),(77,1153060607928680605),(78,2535531480880623379406947543465988),(79,96218475716648),(80,11073388584),(81,53330676457494),(82,423378501308424233),(83,117107988783156),(86,119696643086577025620901917),(87,828759099466383400),(88,117108257234996),(89,12415565864),(90,117108525670534),(91,117108525670452),(92,117107988676660),(93,828759099600830504),(94,140751783796788),(95,22065110055960353207123976),(96,1139531116745236676),(97,9298239995821734567988),(98,549499633987633222),(102,562985691106246678),(103,62128715735081),(104,954873077802803225),(106,495449291498954777),(107,123709354025161),(108,1139529467276009493),(109,864737312775864344),(110,3578997148810740203549),(111,1080973872201474076),(113,5503336455),(115,1153060607123529885),(116,1085491220154228896),(117,792724804889280552),(120,139104395927765),(121,4612194978517903384605),(123,227055459680278),(125,1153060609002840277),(126,864792843481686057),(128,101166076821556),(133,279256165802778644),(134,864775246732394560),(139,1080973874617393216),(140,16106922057),(141,88520953921552),(142,132506251894824),(143,1139543211977023664),(144,77378373745326615895974033),(145,8302034753247350628509),(146,563003285909807133),(147,140751985123380),(148,563003285909971009),(149,1139543211372650536),(150,117108256440360),(152,62126769479721),(153,14765695177),(154,1085490669793574984),(155,139104394575912),(156,14295277620),(157,563003284097769513),(159,139103322153148),(160,9445746396616224022561),(161,131954817966121),(163,1736828),(164,8187715631),(165,563000535318700073),(166,792724803009544232),(167,828759100137701416),(169,115762617180876034298839093),(170,4612194965321012191257),(171,62128916865049),(173,106115557187636),(174,103916265185332),(175,140751985451048),(176,132505648242728),(177,1253440),(179,554661215280408353074579939353),(180,139101174472756),(181,1441205211435016221),(182,12415664168),(184,1135012671898640540),(185,103916399468596),(186,309519165481035921755780587545),(188,4612104899926340050969),(191,63140865403070347547829645467779039260),(194,60480119382054),(198,55616491349508641578876944),(203,53331213426729),(204,7584071753),(210,227056735207465),(211,4169225396377532686340),(215,175926222913568),(224,139102449270812),(225,103915527053364),(233,140754468577437),(237,8006846298077017702452),(238,1153060607593136285),(244,119860794826897),(247,103366442385460),(248,1139543211976663092),(250,990910679572783156),(251,1860047126223437887),(252,9445602264933327044641),(253,227053849264150),(256,6896328775943940990410314647511046),(257,25636511835),(258,25388807397082652290990086),(259,1387177409069359124),(260,1139527816062410804),(262,106390084249001693230407705),(266,139102986444852),(269,53332018634777),(270,1477242805553799236),(278,139103322153144),(288,382844455394525209),(294,68725986803737),(295,106115557081140),(296,549499634658582569),(302,139104395993301),(309,12953526324),(317,6510092313),(320,549501283925999657),(331,9445746396616224137249),(341,169878908977190),(343,9445741888617477243032),(345,7584096329),(351,1015893),(355,25636487227),(356,109958679560256),(361,2398355979150169473046),(363,382841706011402265),(371,1711436586065436741),(380,468414498118901782),(382,123709353918621),(384,120960574890180),(390,9445746396616225054880),(395,170427859410969),(396,139102449238040),(398,2072788),(410,227052708241430),(417,1540292101965930521),(526,1135039063399170237),(540,111225344855152482161532969),(599,562996686222671901),(600,3547445),(608,257506036793998641153001570312),(640,3547447),(651,178676679950412),(670,292766964685078550),(682,436899197338763296),(689,563012080526295081),(700,2398355985748044546073),(783,227055459967038),(784,3468303155425175584776),(785,3383639),(786,3383607),(787,2287634973514098982932),(789,3416445),(791,562996687028002841),(796,68725785501721),(797,549501283255074886),(800,3383679),(804,141295566454848),(805,119302649348120),(817,3416405),(824,210015110283329),(828,2629943),(837,53331012100137),(839,1139529467276009620),(840,3416373),(845,3514709),(858,4612100385331260833830),(859,170428664791078),(860,1855518784765788192),(864,14295834788),(868,1245207),(869,1711498158918287452),(870,138554572898500),(872,169328817643556),(875,423388948212138004),(878,3514711),(884,37782363340203724858834988),(887,37783433354950489835978772),(889,563000535318757408),(893,423376851436879897),(894,68727060570165),(899,17248952384),(902,2398355979149968146454),(906,864776896871931929),(912,499949041762123820),(920,15200680120022714261529),(924,4611978786491584528416),(925,120960776315081),(930,12416393268),(940,210015110414398),(944,132506252411064),(949,9298059818841827450941),(952,140751784190136),(967,169328817643540),(977,427883749934743596),(981,139103322153108),(990,1139529467276009625),(991,11806208975238779346969),(995,170428664815641),(999,140754468872253),(1023,139103322153161),(1029,1080983215097413656),(1035,210015110438974),(1037,37783101318059662709833774),(1041,188022998482969),(1045,1387199398966370324),(1049,210015110439006),(1054,106113677393948),(1055,210014909087809),(1065,1400666215034306580),(1069,9298239987574323519652),(1070,1135039060983128228)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2590408,get4 s2590408 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2590408 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x170a02ac0330b89 0xf2c07940598066 0x16fc00685fa80bf 0x17e02f85e480c7) (w 0x13a036c37b00cd 0x342da404f80be 0x178c02785c680bf 0x1240b6822c809f)) (q (w 0x24e02785e7057e 0x34c049807701f9 0x179c15f8049045a 0x12540af4093809e) (w 0x17e2072c36d0153 0x3942f040ed82aa 0x13cc34d804501da 0x11611e80890f1e))) (q (q (w 0x31c3c7833509d9 0x16ba076c23d0112 0x40c082828f00de 0x125403a801304ca) (w 0x3b402285ff0216 0x13c0448093047a 0x179c0068076808b 0x116022805e80df)) (q (w 0x108432081f7102d 0x119c1e8881a80ef 0x164c4198203058e 0x78427684b10c82) (w 0x116c21081d10292 0x3be25785fa8127 0x1772022c0450bb9 0x8bc009405f80be)))) (q (q (q (w 0x3ce02281070112 0x15d413f81410865 0x1084136803d0a0e 0xdb41d9846f081e) (w 0x19a01ec407090e 0xac401e831906f2 0x6942ba403d890e 0xf14237840f0872)) (q (w 0x3841f583e7062a 0xecc11687ab01fa 0x1784243827906da 0x179c15f803d0286) (w 0x11402786fd045e 0xf62f285df01e6 0x124022c3b30e75 0x13c2f3800106ee))) (q (q (w 0x41c136857881c3 0x121c03687ff0632 0x13c2f38131045e 0x1832036c03d01c2) (w 0x179c000806d008a 0x116027803d06ee 0x24a036c3770151 0xd1c06d823d0112)) (q (w 0x179403681d101de 0x118c023406d857a 0x3b404b8062808f 0x13c01e806d008e) (w 0x1bf4022403d808a 0xf62e385e5007a 0xacc2f3864901cd 0xefc2448472808b))))) (q (q (q (q (w 0x114304804784b2 0x13e08b85fc808b 0x179a022c03d008a 0x17741b8815f0912) (w 0x11615f85e1008a 0x13c01e80470bcd 0xf41df8132808f 0x18a023c0470bce)) (q (w 0x114023860b02ae 0x178a022c5e5057e 0x254075404780a2 0x364010404f83ba) (w 0x178c1b88115018e 0xf402280470bce 0x192c3de85b48043 0x178c01e82bf0566))) (q (q (w 0x1822010c5e70042 0x840a3404580aa 0x14c02740218bca 0x74c17e833b07da) (w 0x27c237830d07d6 0x1cec09f809b01fe 0xdb402b84870772 0x3f2027c7ab016a)) (q (w 0x1eac027806f0156 0x842f085e7045a 0x145a010c03d057e 0x874219801105ce) (w 0x101c158842108b6 0x16240cc83d1079e 0x5fa008c5750a3a 0x1624008831f02ea)))) (q (q (q (w 0x101c158845b00ee 0x460cc83d1079e 0xa8418083bd0d99 0x8401e804708c6) (w 0x342fc40478bca 0x442fc400d8b7a 0xd1c01080f50246 0x11c1da836d07a6)) (q (w 0x2a42fc4011807a 0xf14023836d0332 0x6c2dd404f8022 0xf402380e5009e) (w 0x16d2027c0210dfa 0x167c419401b8036 0x441e283170a02 0x14f2008c04f0042))) (q (q (w 0x4411881b1018e 0x1b22008c04f0042 0xe0e8800302c6 0xf402380110035) (w 0xf402383b50266 0xf3c08880808023 0x6e0638639019a 0x462f080110bc9)) (q (w 0x1ba43d182b50c75 0xf622d833d073e 0x1b5c37784110f45 0x524114823b007a) (w 0x31c19e845b0126 0x17c00880910042 0x462f280210dfa 0x7440a282ab040d)))))) (q (q (q (q (q (w 0xf606380be8043 0x4f4258882b01d5 0xf2c41186fb0a8e 0x10c2d2807d0bc6) (w 0xac4008803d006a 0x44c1e58620806b 0xf62d185d30086 0xf2c021811300b5)) (q (w 0x179a021c5fd0b52 0x22401e804301ce 0x48201ec2b1018e 0x171c2ee825900ea) (w 0x4401e807d0bce 0xd601a803d8112 0x10e24284930c01 0x11e2fd837d02c1))) (q (q (w 0xf413280c70c4d 0x1d4148828b0206 0x10c01a822100e2 0xefc047404f8022) (w 0xac401e803b0e2a 0x13c2fe86010796 0x4402180350442 0x4406982bd008e)) (q (w 0x1841a180f6806b 0x17ea01dc3cb0c46 0x1742fc803d800a 0x442168035008f) (w 0x179c07d8048806b 0xd60088043006a 0x42c009826503f1 0xa2c046883c8027)))) (q (q (q (w 0x10e110823d0522 0x10c00980190bc5 0x6603a801100e2 0x13b4280859d001d) (w 0x151c29f86dd0976 0x52406388230076 0x642fe83cb0562 0x44216804708b6)) (q (w 0x3e0088707006a 0x440b0836d0bc1 0x4a007c00f0bba 0x1d404882bf0086) (w 0x3c2ee801100e2 0x124c10d85fc8027 0x4400780130922 0x167c03985e2801f))) (q (q (w 0x1f1c27f86dd0a02 0xb427c4013801e 0x8c43e3845b0033 0x179c07d8010805b) (w 0xb201ac0130bc2 0x1784007802d86da 0x6a009c013006a 0xafc008842d05ae)) (q (w 0x18bc15f4035801e 0x4e01a80128087 0x12142f380c70199 0xd600780110026) (w 0x179c01a81070035 0x4c242800f085a 0x4e026800f8022 0x1742fc821b0079))))) (q (q (q (q (w 0x6e008842d0026 0x17e407e80650bf9 0x10b400d801300ba 0x6e00780d30022) (w 0x1dc4302403584f6 0x179c18e8485045a 0xf40168134807b 0x9e407e8013006a)) (q (w 0x44069800f0036 0x182c0bc8166805b 0x1940218602808f 0xd401e802d008e) (w 0x6c13c80fd0026 0x3e00780d30022 0xf4421382b50189 0x6e07884588027))) (q (q (w 0x1b42016c37500cd 0xd60e881e1040a 0x187c06480cb09da 0x1fc118826d0146) (w 0xf600782b10796 0x28a021c00f00bd 0x179a016c02d0d92 0x440168485007a)) (q (w 0x16d2016c5e10086 0x65c016403d801e 0x116c0a9402d8086 0x32023c6710462) (w 0x36008800f000a 0x3c042812b0089 0x11c006404f8022 0x3c32583cb009e)))) (q (q (q (w 0x1162006c5e1005a 0x3c2e2848501fa 0x11e008842d00ba 0x44216805d0219) (w 0x5ac3e78034809f 0x13e431286910a0e 0x28c35b82b70192 0x51400781d10d16)) (q (w 0x13c0088485001a 0x34007864b008e 0xb40078045005a 0x3c09d85ba806b) (w 0x44216805d021a 0x3401680350276 0x4742da400d8bc2 0xb600785e30022))) (q (q (w 0x178c008825d0bcd 0xe2c14b8738806b 0x74413686b5014a 0x124400181450462) (w 0xb401a836d0022 0x212001c00d0bc6 0x4400785e3023a 0x16f407e8064805b)) (q (w 0x44216805d001e 0x11600685e3009e 0xdb422d80190d6d 0x51411885e303a2) (w 0xb401a8045005a 0xe2f08003001a 0xc15f80970029 0x272006c5e30086))))))) (q (q (q (q (q (q (w 0x38c0438099073e 0x4740e880210296 0x4c0068011007a 0xafc22d8043067a) (w 0x183a001c00f0006 0xe4056400d8092 0x46001812c801f 0x5600184850179)) (q (w 0xf2c0cb80cf0c0d 0x560088033002a 0x2c400a87ab0bc5 0x1c2f385dd0006) (w 0x2e408040078006 0x1c405d80af005e 0x12c0a640158142 0x66001808b013e))) (q (q (w 0x1a3a003c0070b69 0x6a010c003016e 0xb600180b3090a 0x1eac116815d027d) (w 0x284360402f8006 0xe2c10a40338006 0x108413d80d50bf2 0xc30386050b9e)) (q (w 0x18842ab800e806b 0xac441180c70c46 0x37c1e58109004e 0x5a40ed8458801f) (w 0x101c03d85fd0c92 0xcc01a800f0c22 0x284059802d0412 0xc2f3802f000e)))) (q (q (q (w 0x9e13d8604801f 0x9ac2ee802d809a 0xbc00284850036 0x55c2f2401b8006) (w 0x6cc02084c0806b 0x31c0a285ad020a 0x8406085d303d2 0x10241b882a10062)) (q (w 0xbc01a86110c0a 0x4642f140218006 0x1c007801b0042 0x942003c5e7005e) (w 0xc00a400f8842 0xc0538100802b 0x860fd86b88037 0x5c420e843d029d))) (q (q (w 0xfcc1f880b7054e 0x2cc0f784590202 0xc00384630142 0xa9c20e83f0805f) (w 0xd6003846307e6 0x7bc143815b00d1 0xe600180b308b2 0x56c127806b00d1)) (q (w 0x168400c81c2807b 0x37403c880b0b66 0xd1c13682b30796 0x88409c801b0016) (w 0x16f405980a103b6 0xdb42f180110066 0x10613c802f0006 0xa40e180190069))))) (q (q (q (q (w 0x6c0058011003e 0xc05981390142 0x9c15880208023 0x1a200cc0c704da) (w 0xc0e181730116 0x8840198018803f 0x76c1b680110082 0x2cc13c802f0142)) (q (w 0x46c0c640118006 0xc0cb85bd0e8a 0x241a380f5016e 0xe7409240098006) (w 0x2600481970b9e 0x6600183b503e9 0x178c24881270b69 0x9a010c0030012))) (q (q (w 0x8402680050032 0x660038011000a 0x1dac0ff86790f7d 0x31c02681450b9e) (w 0x4423180210032 0x66002826d000e 0x8632581970bc5 0x1400c836d005a)) (q (w 0x16200cc011068e 0x1c1e58009019e 0xa8406b80308013 0x3c2f240278006) (w 0x242f180270286 0x64003845b0022 0x241b680208013 0x1842004c011068e)))) (q (q (q (w 0x167c40b8607004e 0x1340a281ff0a02 0x9b4003824d018e 0xdb41b8802c8043) (w 0x4400c80090042 0x4615882f88013 0xfc0ac80170589 0x16ea00bc51d09aa)) (q (w 0x2402f401984d6 0xec39885cc8043 0x2c0ed83cb003e 0x5400d8139005e) (w 0x2400380a10166 0x7e0018021018e 0x1400f804d0591 0x7e0108009085a))) (q (q (w 0x6c0058039005d 0xc05981390142 0x9c01a81da804f 0xc00f80a10166) (w 0x118c1b880c28053 0x1342ef8003000e 0xa400f8021000f 0x9c1b685fc803f)) (q (w 0x5600180b3002a 0x12443b081270031 0x13400185e306da 0x10b400282c9002a) (w 0x2c01e85fc800b 0x6c0ed813906da 0xc05080b3004e 0x17c00280068017)))))) (q (q (q (q (q (w 0x16004801f0016 0x102400740078bc2 0xafc1cc81288013 0x18ac36583f08017) (w 0x20c1918720801f 0x16640d7820d107e 0x155400785090ab2 0x1bcc1368225046a)) (q (w 0xc22d80a1022a 0x1c005805e801f 0x1413d85fa8017 0x2c15f82bd00ba) (w 0x14012860e802b 0x3a00ac015057e 0x1c01b80070732 0xaf402e85dd001f))) (q (q (w 0xaba00cc00b002a 0x1774001826b0926 0x3c00283d301a6 0x17940058019002a) (w 0x5615f8006801f 0x1405080b30045 0x7415f40198006 0x1e005800f000e)) (q (w 0x7c2005c00304d5 0xc0f7400f8006 0x7600187448037 0x28200fc0030165) (w 0xc09b40218006 0x1e00385e28007 0x1c1bc801d0ec1 0x217400d401d8b6a)))) (q (q (q (w 0x7600e85e48047 0xe00280030c1d 0x47c13681a105a5 0x41c001804d0c06) (w 0x3c0e080c70002 0x192001c0050bce 0xac100400f803e 0xadc27c88530cc6)) (q (w 0x96063824103fe 0x1c007c00f0031 0x40c0d0870c804f 0xf1420f80e9088e) (w 0x14042cf86710eb2 0x12440a280c703fe 0x92014c33704da 0xa009c013028a))) (q (q (w 0x9c00e80070052 0xcf40268012804b 0x9b400e800501a2 0xc013802508b6) (w 0x172001c01d000e 0xc2ee800f009a 0xe2f2801d000e 0xfcc00d848710b5)) (q (w 0x180c1bb801f08b2 0x8a007c021000a 0x177c0008021003e 0xc2168007001e) (w 0x360c2800c8003 0x2e24a800b08b1 0x3422d80090bf6 0xddc0a284210812))))) (q (q (w 0x22002c0050c06 0x400282bf08b6 0x1772000c003000e 0x400383770016) (w 0xaf400c40018bbe 0x9c40d340058002 0xa042b18077002e 0x10340a282b10022)) (w 0x5422d8001000a 0x6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h79 h114 h116 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u27 := (R (R (R Z3965 u15 15) u79 79) u91 91)
  have u43 := (R (R (R Z3971 u15 15) u79 79) u107 107)
  have u51 := (R (R (R Z3974 u15 15) u79 79) u115 115)
  have u63 := (R (R (R Z3980 u15 15) u79 79) u127 127)
  have good : Claims4 f s2590408 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u27 Z1367 27) u59 59),(R (R u51 Z2616 51) u59 59),Z4077⟩,⟨Z462,(R (R Z1631 u28 28) u64 64),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z462⟩,⟨Z718,(R u37 Z1969 37),Z3579,Z718⟩,⟨(R u85 Z1106 85),(R u37 Z2287 37),Z3854,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1500,(R u63 (R u51 Z2811 51) 63),(R u65 Z69 65)⟩,⟨Z489,(R u114 Z1752 114),Z3322,Z489⟩,⟨Z817,Z2025,Z3654,Z817⟩,⟨Z1182,Z2348,Z3895,Z1182⟩⟩,⟨⟨Z158,Z1521,(R Z2906 u116 116),Z158⟩,⟨(R u43 Z516 43),Z1831,Z3436,(R u43 Z516 43)⟩,⟨(R u51 Z943 51),(R u57 Z2074 57),Z3719,(R u51 Z943 51)⟩,⟨Z1217,Z2375,Z3931,Z1217⟩⟩,⟨⟨Z188,Z1546,(R u63 (R u57 Z3118 57) 63),Z188⟩,⟨Z603,(R u37 Z1906 37),Z3519,Z603⟩,⟨Z1032,(R u43 Z2188 43),Z3764,Z1032⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R Z2461 u44 44) u64 64),(R (R Z3970 u15 15) u79 79),(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1434,(R u51 Z2654 51),Z4112⟩,⟨Z471,Z1648,(R u124 Z3303 124),Z471⟩,⟨Z790,Z1983,Z3615,Z790⟩,⟨(R u85 Z1111 85),(R (R Z2325 u105 105) u125 125),Z3873,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1507,(R u63 (R u51 Z2824 51) 63),(R u1 Z102 1)⟩,⟨Z497,(R u114 Z1758 114),Z3331,Z497⟩,⟨Z883,Z2031,Z3666,Z883⟩,⟨Z1193,Z2356,Z3903,Z1193⟩⟩,⟨⟨Z172,Z1532,(R Z2911 u116 116),Z172⟩,⟨(R u43 (R u27 Z528 27) 43),(R Z1844 u44 44),Z3443,(R u43 (R u27 Z528 27) 43)⟩,⟨(R u51 (R u27 Z954 27) 51),Z2135,Z3735,(R u51 (R u27 Z954 27) 51)⟩,⟨Z1225,(R u63 Z2385 63),Z3943,Z1225⟩⟩,⟨⟨Z332,(R u63 Z1557 63),(R (R Z3181 u58 58) u64 64),Z332⟩,⟨Z616,(R u37 Z1911 37),Z3545,Z616⟩,⟨(R Z1039 u116 116),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3789,(R Z1039 u116 116)⟩,⟨Z1325,Z2486,Z4017,Z1325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z1439 124),Z2767,Z4137⟩,⟨Z475,Z1658,(R u124 Z3307 124),Z475⟩,⟨Z794,(R u101 Z1996 101),Z3619,Z794⟩,⟨(R u21 Z1133 21),Z2333,Z3878,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1513,Z2863,(R u65 Z118 65)⟩,⟨Z501,(R u51 (R u43 Z1773 43) 51),Z3339,Z501⟩,⟨Z920,Z2048,Z3707,Z920⟩,⟨Z1200,Z2366,Z3916,Z1200⟩⟩,⟨⟨Z177,Z1538,(R u57 Z2926 57),Z177⟩,⟨(R (R (R Z564 u79 79) u91 91) u107 107),(R Z1868 u116 116),Z3488,(R (R (R Z564 u79 79) u91 91) u107 107)⟩,⟨Z989,(R (R Z2143 u44 44) u58 58),Z3746,Z989⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u63 (R u43 Z2399 43) 63),Z3950,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u1 Z411 1),(R u63 (R u27 Z1566 27) 63),(R (R Z3206 u122 122) u125 125),(R u1 Z411 1)⟩,⟨(R (R Z642 u5 5) u15 15),(R u101 Z1934 101),Z3566,(R (R Z642 u5 5) u15 15)⟩,⟨(R u85 Z1060 85),(R u124 Z2263 124),Z3816,(R u85 Z1060 85)⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z4038,(R (R Z1337 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1470,(R u114 Z2790 114),(R u65 Z63 65)⟩,⟨Z479,(R (R Z1735 u33 33) u50 50),Z3317,Z479⟩,⟨(R Z798 u15 15),Z2017,Z3637,(R Z798 u15 15)⟩,⟨(R u85 Z1157 85),Z2341,Z3882,(R u85 Z1157 85)⟩⟩,⟨⟨Z150,Z1517,(R Z2885 u64 64),Z150⟩,⟨Z505,Z1798,Z3412,Z505⟩,⟨(R u114 Z929 114),Z2056,Z3713,(R u114 Z929 114)⟩,⟨Z1213,Z2371,Z3923,Z1213⟩⟩,⟨⟨Z184,Z1542,(R u124 (R (R Z3104 u116 116) u122 122) 124),Z184⟩,⟨(R Z587 u44 44),(R u101 Z1889 101),Z3510,(R Z587 u44 44)⟩,⟨(R Z1013 u28 28),(R (R Z2166 u105 105) u122 122),Z3759,(R Z1013 u28 28)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z2456 u44 44) u64 64),(R (R Z3963 u15 15) u79 79),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u65 Z443 65),Z1606,(R u63 Z3231 63),(R u65 Z443 65)⟩,⟨Z683,(R u101 Z1939 101),Z3574,Z683⟩,⟨(R u21 Z1080 21),(R u124 Z2268 124),Z3828,(R u21 Z1080 21)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u51 Z2604 51),Z4067,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1431,(R (R u51 Z2618 51) u59 59),Z4103⟩,⟨Z463,(R (R Z1632 u28 28) u64 64),(R u63 (R Z3237 u59 59) 63),Z463⟩,⟨Z777,(R u37 Z1971 37),Z3591,Z777⟩,⟨(R u85 Z1107 85),Z2299,Z3861,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1501,(R u63 Z2814 63),(R u65 Z70 65)⟩,⟨Z491,Z1753,Z3325,Z491⟩,⟨Z819,Z2026,Z3656,Z819⟩,⟨Z1187,Z2349,Z3896,Z1187⟩⟩,⟨⟨Z159,Z1527,(R Z2907 u116 116),Z159⟩,⟨(R u27 Z520 27),(R Z1839 u44 44),Z3437,(R u27 Z520 27)⟩,⟨(R u27 Z944 27),(R u57 (R u43 Z2076 43) 57),Z3721,(R u27 Z944 27)⟩,⟨Z1219,Z2379,Z3936,Z1219⟩⟩,⟨⟨Z190,Z1550,Z3158,Z190⟩,⟨Z612,(R u37 Z1907 37),Z3521,Z612⟩,⟨Z1036,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3784,Z1036⟩,⟨(R (R Z1312 u28 28) u58 58),Z2465,(R (R Z3972 u15 15) u79 79),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u124 Z1435 124),(R u51 Z2657 51),Z4115⟩,⟨Z472,Z1654,Z3304,Z472⟩,⟨Z791,(R u101 Z1985 101),Z3616,Z791⟩,⟨Z1129,Z2329,Z3874,Z1129⟩⟩,⟨⟨(R u1 Z103 1),Z1510,(R (R (R Z2858 u115 115) u117 117) u127 127),(R u1 Z103 1)⟩,⟨Z498,(R Z1760 u97 97),Z3333,Z498⟩,⟨Z894,Z2042,Z3668,Z894⟩,⟨Z1194,Z2358,Z3907,Z1194⟩⟩,⟨⟨Z173,Z1533,(R u57 Z2923 57),Z173⟩,⟨(R u43 (R u27 Z532 27) 43),Z1851,Z3447,(R u43 (R u27 Z532 27) 43)⟩,⟨(R u51 (R u27 Z956 27) 51),(R (R Z2138 u44 44) u58 58),Z3737,(R u51 (R u27 Z956 27) 51)⟩,⟨Z1226,(R u63 (R u43 Z2388 43) 63),Z3944,Z1226⟩⟩,⟨⟨Z353,(R u27 Z1558 27),(R Z3183 u58 58),Z353⟩,⟨Z617,(R u37 Z1913 37),Z3546,Z617⟩,⟨(R Z1040 u116 116),Z2260,Z3791,(R Z1040 u116 116)⟩,⟨Z1326,Z2487,Z4019,Z1326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z1440 124),Z2768,Z4139⟩,⟨Z476,Z1712,(R u124 Z3308 124),Z476⟩,⟨Z795,(R u101 Z1998 101),Z3620,Z795⟩,⟨(R u21 Z1140 21),Z2335,Z3879,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1514,(R Z2880 u64 64),(R u65 Z130 65)⟩,⟨Z502,(R u43 Z1774 43),Z3341,Z502⟩,⟨(R u114 Z922 114),Z2049,Z3708,(R u114 Z922 114)⟩,⟨Z1201,Z2367,Z3918,Z1201⟩⟩,⟨⟨Z179,Z1539,(R u57 Z2927 57),Z179⟩,⟨Z565,(R Z1869 u116 116),Z3491,Z565⟩,⟨Z990,Z2154,Z3749,Z990⟩,⟨(R u57 Z1242 57),Z2435,Z3952,(R u57 Z1242 57)⟩⟩,⟨⟨Z429,(R u63 (R u27 Z1571 27) 63),(R (R Z3207 u122 122) u125 125),Z429⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z1936 101),Z3569,(R (R Z665 u69 69) u79 79)⟩,⟨(R u85 Z1066 85),Z2264,Z3823,(R u85 Z1066 85)⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z4041,(R (R Z1338 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1475 85),(R u114 Z2796 114),(R u65 Z64 65)⟩,⟨Z480,(R (R Z1737 u33 33) u50 50),Z3318,Z480⟩,⟨Z814,Z2019,Z3641,Z814⟩,⟨(R u85 Z1166 85),Z2342,Z3883,(R u85 Z1166 85)⟩⟩,⟨⟨Z151,Z1518,Z2899,Z151⟩,⟨Z506,(R (R (R Z1817 u97 97) u107 107) u115 115),Z3432,Z506⟩,⟨(R Z930 u81 81),Z2060,Z3715,(R Z930 u81 81)⟩,⟨Z1214,Z2372,Z3925,Z1214⟩⟩,⟨⟨Z185,Z1543,(R u63 (R u57 Z3106 57) 63),Z185⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1891 101),Z3512,(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1014 u28 28),(R (R Z2167 u105 105) u122 122),Z3760,(R Z1014 u28 28)⟩,⟨Z1288,(R (R Z2458 u44 44) u64 64),(R (R Z3964 u15 15) u79 79),Z1288⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z1609,(R (R u63 (R Z3232 u59 59) 63) u64 64),(R (R Z455 u89 89) u105 105)⟩,⟨Z687,(R u37 Z1959 37),Z3575,Z687⟩,⟨(R u21 Z1083 21),(R u124 Z2269 124),Z3829,(R u21 Z1083 21)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R u51 Z2607 51),Z4068,(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1432,(R (R u51 Z2619 51) u59 59),Z4105⟩,⟨Z465,Z1644,(R u124 Z3301 124),Z465⟩,⟨Z788,(R u37 Z1972 37),Z3598,Z788⟩,⟨(R u85 Z1109 85),(R u101 Z2304 101),Z3866,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1504,(R u63 Z2815 63),(R u65 Z71 65)⟩,⟨Z492,(R u114 Z1754 114),Z3327,Z492⟩,⟨Z820,Z2028,Z3661,Z820⟩,⟨Z1188,Z2351,(R (R Z3897 u15 15) u79 79),Z1188⟩⟩,⟨⟨Z161,Z1529,Z2909,Z161⟩,⟨(R u43 Z521 43),(R Z1842 u44 44),Z3439,(R u43 Z521 43)⟩,⟨(R u51 (R u27 Z945 27) 51),(R u57 (R u43 Z2080 43) 57),Z3722,(R u51 (R u27 Z945 27) 51)⟩,⟨Z1221,Z2382,Z3938,Z1221⟩⟩,⟨⟨(R Z296 u69 69),Z1553,(R (R Z3179 u58 58) u64 64),(R Z296 u69 69)⟩,⟨Z614,(R u37 Z1908 37),Z3524,Z614⟩,⟨(R Z1037 u116 116),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3786,(R Z1037 u116 116)⟩,⟨(R Z1313 u58 58),Z2482,(R (R Z3977 u15 15) u79 79),(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z1436 124),Z2666,Z4120⟩,⟨Z473,Z1655,Z3305,Z473⟩,⟨Z792,(R u101 Z1986 101),Z3617,Z792⟩,⟨(R u21 Z1130 21),Z2330,Z3875,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1511,Z2859,(R u65 Z116 65)⟩,⟨Z499,Z1765,Z3335,Z499⟩,⟨Z897,Z2043,Z3670,Z897⟩,⟨Z1195,Z2361,Z3909,Z1195⟩⟩,⟨⟨Z175,Z1536,(R u57 Z2924 57),Z175⟩,⟨(R (R (R Z561 u79 79) u91 91) u107 107),Z1862,Z3470,(R (R (R Z561 u79 79) u91 91) u107 107)⟩,⟨Z968,(R (R Z2140 u44 44) u58 58),Z3742,Z968⟩,⟨Z1227,(R u63 Z2390 63),Z3946,Z1227⟩⟩,⟨⟨Z400,(R u63 (R u27 Z1560 27) 63),(R (R Z3184 u58 58) u64 64),Z400⟩,⟨(R (R Z639 u5 5) u15 15),(R u101 Z1932 101),Z3563,(R (R Z639 u5 5) u15 15)⟩,⟨(R Z1041 u116 116),(R u124 Z2261 124),Z3792,(R Z1041 u116 116)⟩,⟨Z1328,(R u114 Z2586 114),Z4022,Z1328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1441 u91 91),(R (R Z2776 u50 50) u53 53),Z4163⟩,⟨Z477,Z1723,(R u124 Z3309 124),Z477⟩,⟨Z796,Z2011,Z3632,Z796⟩,⟨(R u21 Z1144 21),Z2339,Z3880,(R u21 Z1144 21)⟩⟩,⟨⟨Z141,Z1515,(R Z2881 u64 64),Z141⟩,⟨Z503,(R u51 (R u43 Z1782 43) 51),Z3351,Z503⟩,⟨Z923,Z2050,Z3710,Z923⟩,⟨Z1202,Z2368,(R (R Z3919 u15 15) u79 79),Z1202⟩⟩,⟨⟨Z181,Z1540,(R u57 Z2928 57),Z181⟩,⟨Z566,(R Z1870 u116 116),Z3508,Z566⟩,⟨Z993,Z2158,Z3756,Z993⟩,⟨(R u57 Z1245 57),Z2439,Z3957,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z1602 u79 79) u91 91) u127 127),(R Z3210 u122 122),(R u65 Z434 65)⟩,⟨Z671,(R u101 Z1937 101),Z3570,Z671⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u124 Z2265 124),Z3826,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1340 u122 122),(R u51 Z2598 51),Z4046,(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1481 85),(R Z2803 u117 117),(R u65 Z65 65)⟩,⟨Z481,Z1749,Z3319,Z481⟩,⟨Z815,Z2022,Z3652,Z815⟩,⟨(R u85 Z1168 85),Z2345,Z3885,(R u85 Z1168 85)⟩⟩,⟨⟨Z156,Z1519,Z2900,Z156⟩,⟨Z512,Z1818,Z3433,Z512⟩,⟨Z936,(R u57 (R u43 Z2067 43) 57),Z3716,Z936⟩,⟨Z1215,Z2373,Z3928,Z1215⟩⟩,⟨⟨Z186,Z1544,(R u57 Z3112 57),Z186⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1895 101),Z3515,(R (R Z589 u28 28) u44 44)⟩,⟨Z1026,(R Z2169 u122 122),Z3762,Z1026⟩,⟨Z1305,(R Z2459 u64 64),(R (R Z3966 u15 15) u79 79),Z1305⟩⟩,⟨⟨Z459,(R (R Z1628 u28 28) u64 64),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z459⟩,⟨Z698,(R u37 Z1960 37),Z3577,Z698⟩,⟨(R u21 Z1085 21),(R Z2271 u107 107),Z3830,(R u21 Z1085 21)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R u51 Z2613 51),Z4070,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z1433 124),(R u51 Z2653 51),Z4110⟩,⟨Z469,Z1647,(R u124 Z3302 124),Z469⟩,⟨Z789,(R u37 Z1974 37),Z3614,Z789⟩,⟨(R u85 Z1110 85),(R u101 Z2317 101),Z3868,(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1506,(R u63 (R u51 Z2823 51) 63),(R u1 Z92 1)⟩,⟨Z495,(R u114 Z1755 114),Z3328,Z495⟩,⟨Z822,Z2029,Z3665,Z822⟩,⟨Z1189,Z2353,Z3901,Z1189⟩⟩,⟨⟨Z163,Z1530,(R Z2910 u116 116),Z163⟩,⟨(R u43 (R u27 Z522 27) 43),(R Z1843 u44 44),Z3441,(R u43 (R u27 Z522 27) 43)⟩,⟨(R u51 Z946 51),Z2117,Z3724,(R u51 Z946 51)⟩,⟨Z1222,(R u43 Z2383 43),(R (R Z3940 u15 15) u79 79),Z1222⟩⟩,⟨⟨(R Z298 u69 69),(R u27 Z1554 27),(R (R Z3180 u58 58) u64 64),(R Z298 u69 69)⟩,⟨Z615,(R u37 Z1910 37),Z3525,Z615⟩,⟨(R Z1038 u116 116),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3787,(R Z1038 u116 116)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2484,(R (R Z3979 u15 15) u79 79),(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z1438 124),Z2753,Z4122⟩,⟨Z474,Z1657,Z3306,Z474⟩,⟨Z793,(R u101 Z1995 101),Z3618,Z793⟩,⟨(R u21 Z1131 21),Z2332,Z3876,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1512,Z2862,(R u65 Z117 65)⟩,⟨Z500,(R u43 Z1770 43),Z3337,Z500⟩,⟨(R (R Z906 u17 17) u50 50),Z2044,Z3680,(R (R Z906 u17 17) u50 50)⟩,⟨Z1199,Z2362,Z3914,Z1199⟩⟩,⟨⟨Z176,Z1537,(R u57 Z2925 57),Z176⟩,⟨(R (R (R Z563 u79 79) u91 91) u107 107),(R Z1865 u116 116),Z3473,(R (R (R Z563 u79 79) u91 91) u107 107)⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),(R (R Z2141 u44 44) u58 58),Z3745,(R (R (R Z988 u81 81) u91 91) u115 115)⟩,⟨Z1228,(R u63 (R u43 Z2394 43) 63),Z3949,Z1228⟩⟩,⟨⟨(R u1 Z408 1),(R u63 Z1562 63),(R (R Z3205 u122 122) u125 125),(R u1 Z408 1)⟩,⟨(R (R Z640 u5 5) u15 15),(R u101 Z1933 101),Z3564,(R (R Z640 u5 5) u15 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2262,Z3810,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z4030,(R (R Z1336 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1449 21),(R (R Z2778 u50 50) u53 53),(R u1 Z45 1)⟩,⟨Z478,Z1727,(R Z3314 u127 127),Z478⟩,⟨Z797,Z2016,Z3635,Z797⟩,⟨(R u85 Z1156 85),Z2340,Z3881,(R u85 Z1156 85)⟩⟩,⟨⟨Z149,Z1516,(R Z2884 u64 64),Z149⟩,⟨Z504,(R u51 (R u43 Z1785 43) 51),Z3403,Z504⟩,⟨(R u114 Z924 114),Z2054,Z3712,(R u114 Z924 114)⟩,⟨Z1205,Z2369,Z3922,Z1205⟩⟩,⟨⟨Z183,Z1541,(R (R (R u57 Z2929 57) u58 58) u59 59),Z183⟩,⟨(R Z586 u28 28),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3509,(R Z586 u28 28)⟩,⟨(R Z1011 u28 28),(R (R Z2164 u105 105) u122 122),Z3758,(R Z1011 u28 28)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2450,Z3959,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z1604 u79 79) u91 91) u127 127),(R u63 Z3227 63),(R u65 Z437 65)⟩,⟨Z677,(R u101 Z1938 101),Z3572,Z677⟩,⟨(R u21 Z1077 21),(R u124 Z2266 124),Z3827,(R u21 Z1077 21)⟩,⟨(R u27 Z1358 27),(R u51 Z2600 51),Z4048,(R u27 Z1358 27)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1496 u89 89) u125 125),Z2806,(R u65 Z68 65)⟩,⟨Z488,(R u114 Z1750 114),Z3321,Z488⟩,⟨Z816,Z2023,Z3653,Z816⟩,⟨(R u85 Z1170 85),Z2346,Z3886,(R u85 Z1170 85)⟩⟩,⟨⟨Z157,Z1520,Z2905,Z157⟩,⟨(R u27 Z515 27),Z1822,Z3434,(R u27 Z515 27)⟩,⟨(R u27 Z941 27),(R u57 Z2070 57),Z3718,(R u27 Z941 27)⟩,⟨Z1216,Z2374,Z3929,Z1216⟩⟩,⟨⟨Z187,Z1545,(R u63 (R u57 Z3117 57) 63),Z187⟩,⟨(R (R Z590 u28 28) u44 44),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3517,(R (R Z590 u28 28) u44 44)⟩,⟨Z1029,(R u43 Z2181 43),Z3763,Z1029⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R Z2460 u44 44) u64 64),(R (R Z3969 u15 15) u79 79),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z460,(R (R Z1629 u28 28) u64 64),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z460⟩,⟨Z709,(R u37 Z1961 37),Z3578,Z709⟩,⟨(R u85 Z1104 85),(R u37 Z2278 37),Z3835,(R u85 Z1104 85)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R u51 Z2615 51) u59 59),Z4075,(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
